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

public import Superlinear.ComputationBridge.CheckT3Subroutines

/-!
# Mode-1 Diagnostic Job Extraction as a `MiniCEK` Subroutine

Provides `extractDiagJobsCode`, a zero-argument `MiniVM` subroutine that parses the Mode-1
payload `pay j = dataBits (1 + j)` exactly like `UniversalNPAndDiag.extractDiagJobs`, and writes
the resulting job list to a freshly allocated heap buffer described by `JobsMemOk`.

Main results:
* `extractDiagJobs_eq_stream`: closed form of `extractDiagJobs` via clamped `0/1` flags.
* `extractDiagJobs_execOk`: `MiniExecBlockOk` for the `appendSubLib` pattern.
-/

@[expose] public section

namespace Superlinear.ComputationBridge.TransferJobs

open Superlinear Superlinear.ComputationBridge Superlinear.ComputationBridge.MiniCEK
open Superlinear.ComputationBridge.MiniLib CoreSubroutines FieldSubroutines

section Semantics

/-! ### Pure semantics of `extractDiagJobs` -/

theorem readBigEndian_mod_two (w : ℕ) (f : ℕ → Bool) (off : ℕ) :
    readBigEndian (w + 1) f off % 2 = if f (off + w) then 1 else 0 := by
  rw [readBigEndian_step_add]
  split_ifs <;> omega

theorem readBigEndian_congr {f g : ℕ → Bool} :
    ∀ (len off : ℕ), (∀ t, t < len → f (off + t) = g (off + t)) →
      readBigEndian len f off = readBigEndian len g off := by
  intro len
  induction len with
  | zero => intro _ _; rfl
  | succ l ih =>
    intro off h
    rw [readBigEndian_step_add, readBigEndian_step_add, ih off (fun t ht => h t (by omega)),
      h l (by omega)]

theorem extractJobStream_succ (w k : ℕ) (f : ℕ → Bool) (tot pos r : ℕ) :
    extractJobStream w k f tot pos (r + 1) =
      if pos < tot ∧ f pos = true ∧ pos + 1 + w ≤ tot then
        if readBigEndian w f (pos + 1) ≤ k ∧ pos + 1 + w + readBigEndian w f (pos + 1) ≤ tot then
          (fun j : Fin k => if j.val < readBigEndian w f (pos + 1) then
            f (pos + 1 + w + j.val) else false) ::
            extractJobStream w k f tot (pos + 1 + w + readBigEndian w f (pos + 1)) r
        else []
      else [] := rfl

theorem extractJobStream_zero (w k : ℕ) (f : ℕ → Bool) (tot pos : ℕ) :
    extractJobStream w k f tot pos 0 = [] := rfl

theorem extractJobStream_congr {w k tot : ℕ} {f g : ℕ → Bool}
    (h : ∀ j, j < tot → f j = g j) :
    ∀ fuel pos, extractJobStream w k f tot pos fuel = extractJobStream w k g tot pos fuel := by
  intro fuel
  induction fuel with
  | zero => intro _; rfl
  | succ r ih =>
    intro pos
    rw [extractJobStream_succ, extractJobStream_succ]
    by_cases h1 : pos < tot ∧ pos + 1 + w ≤ tot
    · have hfp : f pos = g pos := h pos h1.1
      have hrd : readBigEndian w f (pos + 1) = readBigEndian w g (pos + 1) :=
        readBigEndian_congr w (pos + 1) (fun t ht => h _ (by omega))
      rw [hfp, hrd]
      by_cases h2 : readBigEndian w g (pos + 1) ≤ k ∧
          pos + 1 + w + readBigEndian w g (pos + 1) ≤ tot
      · have hjob : (fun j : Fin k => if j.val < readBigEndian w g (pos + 1) then
              f (pos + 1 + w + j.val) else false) =
            (fun j : Fin k => if j.val < readBigEndian w g (pos + 1) then
              g (pos + 1 + w + j.val) else false) := by
          funext j
          split_ifs with hj
          · exact h _ (by omega)
          · rfl
        rw [hjob, ih]
      · simp only [h2, if_false]
    · have hn : ¬ (pos < tot ∧ f pos = true ∧ pos + 1 + w ≤ tot) := fun h' =>
        h1 ⟨h'.1, h'.2.2⟩
      have hn' : ¬ (pos < tot ∧ g pos = true ∧ pos + 1 + w ≤ tot) := fun h' =>
        h1 ⟨h'.1, h'.2.2⟩
      simp only [hn, hn', if_false]

theorem extractJobStream_length_le (w k : ℕ) (f : ℕ → Bool) (tot : ℕ) :
    ∀ fuel pos, (extractJobStream w k f tot pos fuel).length ≤ fuel := by
  intro fuel
  induction fuel with
  | zero => intro _; simp [extractJobStream_zero]
  | succ r ih =>
    intro pos
    rw [extractJobStream_succ]
    split_ifs
    · simp only [List.length_cons]; have := ih (pos + 1 + w + readBigEndian w f (pos + 1))
      omega
    · simp
    · simp

theorem extractJobStream_tot_zero (w k : ℕ) (f : ℕ → Bool) (fuel : ℕ) :
    extractJobStream w k f 0 0 fuel = [] := by
  cases fuel with
  | zero => rfl
  | succ r => rw [extractJobStream_succ]; simp

theorem bitonicSchedule_length (L : ℕ) :
    (bitonicSchedule L).length = Compression.bitonicLayerCount L := by
  have key : 2 * (bitonicSchedule L).length = L * (L + 1) := by
    induction L with
    | zero => rfl
    | succ L ih =>
      have hs : bitonicSchedule (L + 1) = bitonicSchedule L ++
          ((List.range (L + 1)).reverse).map fun strideBit => (L, strideBit) := by
        simp only [bitonicSchedule, List.range_succ, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil]
      rw [hs, List.length_append, Nat.mul_add, ih]
      simp only [List.length_map, List.length_reverse, List.length_range]
      ring
  unfold Compression.bitonicLayerCount
  omega

/-- `0/1` encoding of a decidable proposition. -/
def b2n (p : Prop) [Decidable p] : ℕ := if p then 1 else 0

theorem b2n_le_one (p : Prop) [Decidable p] : b2n p ≤ 1 := by
  unfold b2n; split_ifs <;> omega

theorem b2n_eq_one {p : Prop} [Decidable p] : b2n p = 1 ↔ p := by
  unfold b2n; split_ifs with h <;> simp [h]

theorem b2n_eq_zero {p : Prop} [Decidable p] : b2n p = 0 ↔ ¬ p := by
  unfold b2n; split_ifs with h <;> simp [h]

theorem b2n_mul (p q : Prop) [Decidable p] [Decidable q] :
    b2n p * b2n q = b2n (p ∧ q) := by
  unfold b2n; by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem one_sub_b2n_lt (a b : ℕ) : 1 - b2n (b < a) = b2n (a ≤ b) := by
  unfold b2n; split_ifs <;> omega

theorem b2n_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : b2n p = b2n q := by
  unfold b2n
  by_cases hp : p
  · rw [if_pos hp, if_pos (h.mp hp)]
  · rw [if_neg hp, if_neg (fun hq => hp (h.mpr hq))]

/-- Width of the Mode-1 big-endian fields. -/
def djW (M : ℕ) : ℕ := 64 * Nat.clog 2 (M / 2 + 2)

/-- Payload bits `pay j = dataBits (1 + j)` padded with `false` past `M / 2`. -/
def djBits (M : ℕ) (dataBits : ℕ → Bool) : ℕ → Bool :=
  fun i => if i < M / 2 then dataBits (1 + i) else false

/-- `w`-bit big-endian payload field at bit offset `off`. -/
def djRd (M : ℕ) (dataBits : ℕ → Bool) (off : ℕ) : ℕ :=
  readBigEndian (djW M) (djBits M dataBits) off

theorem djRd_def (M : ℕ) (dataBits : ℕ → Bool) (off : ℕ) :
    djRd M dataBits off = readBigEndian (djW M) (djBits M dataBits) off := rfl

theorem readFinBE_pay_eq (M : ℕ) (dataBits : ℕ → Bool) (len off : ℕ) :
    readFinBE (fun j : Fin (M / 2) => dataBits (1 + j.1)) len off =
      readBigEndian len (djBits M dataBits) off := by
  unfold readFinBE djBits
  congr 1

/-- Clamped Mode-1 header values as computed by the bytecode. -/
structure DJVals where
  n : ℕ
  w : ℕ
  R : ℕ
  A : ℕ
  u : ℕ
  i : ℕ
  c : ℕ
  L : ℕ
  rw : ℕ
  hdr : ℕ
  ok : ℕ
  tot : ℕ

/-- Mode-1 header condition before the trace-size check (as in `extractDiagJobs`). -/
def djCond (M : ℕ) (dataBits : ℕ → Bool) : Prop :=
  let n := M / 2
  let w := djW M
  let R := djRd M dataBits 0
  let A := djRd M dataBits w
  let u := djRd M dataBits (2 * w)
  let i := djRd M dataBits (3 * w)
  (64 ≤ n ∧ 4 * w ≤ n) ∧
    (isPow2Bool R && isPow2Bool A && isPow2Bool u &&
      decide (R ≤ n ∧ A ≤ n ∧ u ≤ n ∧ 16 ≤ u ∧ A ≤ u / 16 ∧ i < R)) = true

instance (M : ℕ) (dataBits : ℕ → Bool) : Decidable (djCond M dataBits) := by
  unfold djCond; infer_instance

/-- Header flag, as the `0/1` product computed by the bytecode. -/
def djC (M : ℕ) (dataBits : ℕ → Bool) : ℕ :=
  let n := M / 2
  let w := djW M
  let R := djRd M dataBits 0
  let A := djRd M dataBits w
  let u := djRd M dataBits (2 * w)
  let i := djRd M dataBits (3 * w)
  1 * (1 - b2n (n < 64)) * (1 - b2n (n < 4 * w)) * b2n (isPow2Bool R = true) *
    b2n (isPow2Bool A = true) * b2n (isPow2Bool u = true) * (1 - b2n (n < R)) *
    (1 - b2n (n < A)) * (1 - b2n (n < u)) * (1 - b2n (u < 16)) * (1 - b2n (u / 16 < A)) *
    b2n (i < R)

theorem conj11_iff {p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} :
    ((((((((((p1 ∧ p2) ∧ p3) ∧ p4) ∧ p5) ∧ p6) ∧ p7) ∧ p8) ∧ p9) ∧ p10) ∧ p11) ↔
      ((p1 ∧ p2) ∧ ((p3 ∧ p4) ∧ p5) ∧ p6 ∧ p7 ∧ p8 ∧ p9 ∧ p10 ∧ p11) := by
  tauto

theorem djC_eq_b2n (M : ℕ) (dataBits : ℕ → Bool) : djC M dataBits = b2n (djCond M dataBits) := by
  unfold djC
  simp only [Nat.one_mul, one_sub_b2n_lt, b2n_mul]
  apply b2n_congr
  rw [conj11_iff]
  unfold djCond
  simp only [Bool.and_eq_true, decide_eq_true_eq]

/-- All clamped header values. -/
def djVals (M : ℕ) (dataBits : ℕ → Bool) : DJVals :=
  let n := M / 2
  let w := djW M
  let c := djC M dataBits
  let R := djRd M dataBits 0 * c
  let A := djRd M dataBits w * c
  let u := djRd M dataBits (2 * w) * c
  let L := Nat.clog 2 R + Nat.clog 2 u
  let rw := 31 + 5 * (L * (L + 1) / 2)
  let hdr := (4 + A) * w
  let ok := c * (1 - b2n (L < 1)) * (1 - b2n (n < hdr + 4 * L * u * rw * w))
  { n := n, w := w, R := R, A := A, u := u, i := djRd M dataBits (3 * w), c := c, L := L,
    rw := rw, hdr := hdr, ok := ok, tot := (u * ok) / 16 }

/-- Bit index read by output position `j` (`readFinBE .. % 2` is the field's last bit). -/
def djQ (V : DJVals) (j : ℕ) : ℕ :=
  V.hdr + ((V.u - V.u / 16 + j) * (4 * V.L) * V.rw + 29) * V.w + V.w - 1

/-- Output bit stream as computed by the bytecode. -/
def djOb (M : ℕ) (dataBits : ℕ → Bool) (j : ℕ) : Bool :=
  let V := djVals M dataBits
  decide (djQ V j < V.n) && dataBits (1 + djQ V j)

theorem djC_le_one (M : ℕ) (dataBits : ℕ → Bool) : djC M dataBits ≤ 1 := by
  rw [djC_eq_b2n]; exact b2n_le_one _

theorem readFinBE_mod_two_pay (M : ℕ) (dataBits : ℕ → Bool) (w off : ℕ) (hw : 1 ≤ w) :
    (readFinBE (fun j : Fin (M / 2) => dataBits (1 + j.1)) w off % 2 = 1) ↔
      (off + w - 1 < M / 2 ∧ dataBits (1 + (off + w - 1)) = true) := by
  rw [readFinBE_pay_eq]
  obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  rw [readBigEndian_mod_two, show off + (w' + 1) - 1 = off + w' by omega]
  unfold djBits
  split_ifs with h1 h2 h2 <;> simp_all

theorem djW_pos (M : ℕ) : 64 ≤ djW M := by
  unfold djW
  have : 1 ≤ Nat.clog 2 (M / 2 + 2) := Nat.clog_pos (by decide) (by omega)
  omega

theorem djVals_tot_of_not (M : ℕ) (dataBits : ℕ → Bool) (h : ¬ djCond M dataBits) :
    (djVals M dataBits).tot = 0 := by
  have hc : djC M dataBits = 0 := by rw [djC_eq_b2n]; exact b2n_eq_zero.mpr h
  simp only [djVals, hc, Nat.zero_mul, Nat.mul_zero, Nat.zero_div]

/-- Closed form of `extractDiagJobs` through the clamped bytecode values. -/
theorem extractDiagJobs_eq_stream (M : ℕ) (dataBits : ℕ → Bool) :
    extractDiagJobs M (fun j => dataBits (1 + j.1)) =
      extractJobStream (djW M) (natRoot200 M) (djOb M dataBits) (djVals M dataBits).tot 0
        ((djVals M dataBits).tot + 1) := by
  unfold extractDiagJobs
  extract_lets n w k R A u i L numLayers rowWords hdrBits traceBits outBits
  have hn : n = M / 2 := rfl
  have hw : w = djW M := rfl
  clear_value n w
  subst hn hw
  by_cases h1 : 64 ≤ M / 2 ∧ 4 * djW M ≤ M / 2
  swap
  · rw [if_neg h1, djVals_tot_of_not M dataBits (fun h => h1 h.1), extractJobStream_tot_zero]
  rw [if_pos h1]
  have hR : R = djRd M dataBits 0 := readFinBE_pay_eq M dataBits _ _
  have hA : A = djRd M dataBits (djW M) := readFinBE_pay_eq M dataBits _ _
  have hu : u = djRd M dataBits (2 * djW M) := readFinBE_pay_eq M dataBits _ _
  have hi : i = djRd M dataBits (3 * djW M) := readFinBE_pay_eq M dataBits _ _
  clear_value R A u i
  by_cases h2 : (isPow2Bool R && isPow2Bool A && isPow2Bool u &&
      decide (R ≤ M / 2 ∧ A ≤ M / 2 ∧ u ≤ M / 2 ∧ 16 ≤ u ∧ A ≤ u / 16 ∧ i < R)) = true
  swap
  · have hnc : ¬ djCond M dataBits := by
      intro h
      apply h2
      have h' := h.2
      simp only [djRd] at h'
      rw [hR, hA, hu, hi]
      exact h'
    rw [if_neg h2, djVals_tot_of_not M dataBits hnc, extractJobStream_tot_zero]
  rw [if_pos h2]
  have hcond : djCond M dataBits := by
    refine ⟨h1, ?_⟩
    rw [hR, hA, hu, hi] at h2
    exact h2
  have hc : djC M dataBits = 1 := by rw [djC_eq_b2n]; exact b2n_eq_one.mpr hcond
  have hVu : (djVals M dataBits).u = u := by
    simp only [djVals, hc, Nat.mul_one]; exact hu.symm
  have hVL : (djVals M dataBits).L = L := by
    simp only [djVals, hc, Nat.mul_one]; rw [← hR, ← hu]
  have hVrw : (djVals M dataBits).rw = rowWords := by
    rw [show rowWords = 31 + 5 * (L * (L + 1) / 2) from rfl, ← hVL]; rfl
  have hVhdr : (djVals M dataBits).hdr = hdrBits := by
    simp only [djVals, hc, Nat.mul_one]; rw [← hA]
  have hVok : (djVals M dataBits).ok =
      b2n (1 ≤ L) * b2n (hdrBits + traceBits ≤ M / 2) := by
    have e1 : (djVals M dataBits).ok = djC M dataBits * (1 - b2n ((djVals M dataBits).L < 1)) *
        (1 - b2n (M / 2 < (djVals M dataBits).hdr + 4 * (djVals M dataBits).L *
          (djVals M dataBits).u * (djVals M dataBits).rw * djW M)) := rfl
    rw [e1, hc, Nat.one_mul, hVL, hVhdr, hVu, hVrw, one_sub_b2n_lt, one_sub_b2n_lt]
  have hVtot : (djVals M dataBits).tot = (u * (djVals M dataBits).ok) / 16 := by
    rw [← hVu]; rfl
  by_cases h3 : 1 ≤ L ∧ hdrBits + traceBits ≤ M / 2
  · rw [if_pos ⟨h3.1, bitonicSchedule_length L, h3.2⟩]
    have hok1 : (djVals M dataBits).ok = 1 := by
      rw [hVok, b2n_eq_one.mpr h3.1, b2n_eq_one.mpr h3.2]
    rw [hVtot, hok1, Nat.mul_one]
    refine extractJobStream_congr (fun j hj => ?_) _ _
    have hrow : u - u / 16 + j < u := by omega
    simp only [outBits, if_pos hj, if_pos hrow]
    have hw1 : 1 ≤ djW M := le_trans (by decide) (djW_pos M)
    have hq : djQ (djVals M dataBits) j =
        hdrBits + ((u - u / 16 + j) * (4 * L) * rowWords + 29) * djW M + djW M - 1 := by
      unfold djQ; rw [hVhdr, hVu, hVL, hVrw]; rfl
    simp only [djOb, hq]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_iff, readFinBE_mod_two_pay M dataBits _ _ hw1, Bool.and_eq_true,
      decide_eq_true_iff]
    rfl
  · rw [if_neg (fun h => h3 ⟨h.1, h.2.2⟩)]
    have hok0 : (djVals M dataBits).ok = 0 := by
      rw [hVok]
      by_cases h31 : 1 ≤ L
      · have h32 : ¬ hdrBits + traceBits ≤ M / 2 := fun h => h3 ⟨h31, h⟩
        rw [b2n_eq_zero.mpr h32, Nat.mul_zero]
      · rw [b2n_eq_zero.mpr h31, Nat.zero_mul]
    rw [hVtot, hok0, Nat.mul_zero, Nat.zero_div, extractJobStream_tot_zero]

/-- Bytecode bit index, with all header values additionally clamped by `ok`. -/
def djQc (V : DJVals) (j : ℕ) : ℕ :=
  V.hdr * V.ok + ((V.u * V.ok - V.tot + j) * (4 * V.L * V.ok) * (V.rw * V.ok) + 29) * V.w +
    V.w - 1

/-- Bytecode output bit. -/
def djObc (M : ℕ) (dataBits : ℕ → Bool) (j : ℕ) : Bool :=
  decide (djQc (djVals M dataBits) j < M / 2) && dataBits (1 + djQc (djVals M dataBits) j)

theorem djOk_cases (M : ℕ) (dataBits : ℕ → Bool) :
    (djVals M dataBits).ok = 0 ∨ (djVals M dataBits).ok = 1 := by
  have h1 : (djVals M dataBits).ok = djC M dataBits * (1 - b2n ((djVals M dataBits).L < 1)) *
      (1 - b2n (M / 2 < (djVals M dataBits).hdr + 4 * (djVals M dataBits).L *
        (djVals M dataBits).u * (djVals M dataBits).rw * djW M)) := rfl
  have h2 : (djVals M dataBits).ok ≤ 1 := by
    rw [h1]
    have hc := djC_le_one M dataBits
    have ha : 1 - b2n ((djVals M dataBits).L < 1) ≤ 1 := by omega
    have hb : 1 - b2n (M / 2 < (djVals M dataBits).hdr + 4 * (djVals M dataBits).L *
        (djVals M dataBits).u * (djVals M dataBits).rw * djW M) ≤ 1 := by omega
    calc _ ≤ 1 * 1 * 1 := Nat.mul_le_mul (Nat.mul_le_mul hc ha) hb
      _ = 1 := rfl
  omega

theorem extractDiagJobs_eq_streamc (M : ℕ) (dataBits : ℕ → Bool) :
    extractDiagJobs M (fun j => dataBits (1 + j.1)) =
      extractJobStream (djW M) (natRoot200 M) (djObc M dataBits) (djVals M dataBits).tot 0
        ((djVals M dataBits).tot + 1) := by
  rw [extractDiagJobs_eq_stream]
  rcases djOk_cases M dataBits with h0 | h1
  · have ht : (djVals M dataBits).tot = 0 := by
      change (djVals M dataBits).u * (djVals M dataBits).ok / 16 = 0
      rw [h0, Nat.mul_zero, Nat.zero_div]
    rw [ht, extractJobStream_tot_zero, extractJobStream_tot_zero]
  · have hob : djObc M dataBits = djOb M dataBits := by
      funext j
      have hq : djQc (djVals M dataBits) j = djQ (djVals M dataBits) j := by
        have ht : (djVals M dataBits).tot = (djVals M dataBits).u / 16 := by
          change (djVals M dataBits).u * (djVals M dataBits).ok / 16 = _
          rw [h1, Nat.mul_one]
        unfold djQc djQ
        rw [h1, ht]
        simp only [Nat.mul_one]
      unfold djObc djOb
      rw [hq]
      rfl
    rw [hob]

end Semantics

section Framework

/-! ### Abstract frame invariant `JI` and statement rules -/

/-- Memory agreement outside a mutable set `Mp` (and the data-length cell `M`). -/
def MemKeep (M : ℕ) (Mp : ℕ → Prop) (mem mem' : List ℕ) : Prop :=
  mem.length ≤ mem'.length ∧ ∀ a, a < mem.length → ¬ Mp a → a ≠ M → mem'[a]? = mem[a]?

/-- Environment built from a list of local values. -/
def envL {K : ℕ} (l : List ℕ) : Fin K → ℕ := fun j => l.getD j.1 0

theorem envL_update {K : ℕ} (l : List ℕ) (i : Fin K) (v : ℕ) (h : i.1 < l.length) :
    Function.update (envL l) i v = envL (l.set i.1 v) := by
  funext j
  unfold envL
  by_cases hj : j = i
  · subst hj
    simp [List.getD_eq_getElem?_getD, h]
  · have hj' : i.1 ≠ j.1 := fun h' => hj (Fin.ext h'.symm)
    rw [Function.update_of_ne hj]
    simp [List.getD_eq_getElem?_getD, hj']

/-- Frame invariant for some environment satisfying `G` (a predicate on locals and memory). -/
def JI (cfg : MiniCfg) (Mut : ℕ → Prop) (dataBits witBits : ℕ → Bool) (fp K : ℕ)
    (s0 : MiniState) (vs cs : List ℕ) (G : (Fin K → ℕ) → List ℕ → Prop) (Δ : ℕ)
    (s : MiniState) : Prop :=
  ∃ env, G env s.mem ∧ FrameInv cfg Mut dataBits witBits fp K s0 env vs cs Δ s

variable {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
  {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}

theorem frameInv_mono_delta {env : Fin K → ℕ} {Δ Δ' : ℕ} {s : MiniState} (h : Δ ≤ Δ')
    (hf : FrameInv cfg Mut dataBits witBits fp K s0 env vs cs Δ s) :
    FrameInv cfg Mut dataBits witBits fp K s0 env vs cs Δ' s :=
  ⟨hf.1, hf.2.1, by have := hf.2.2; omega⟩

theorem ji_mono {G G' : (Fin K → ℕ) → List ℕ → Prop} {Δ Δ' : ℕ}
    (hG : ∀ env mem, G env mem → G' env mem) (hΔ : Δ ≤ Δ') (s : MiniState)
    (h : JI cfg Mut dataBits witBits fp K s0 vs cs G Δ s) :
    JI cfg Mut dataBits witBits fp K s0 vs cs G' Δ' s :=
  let ⟨env, hg, hf⟩ := h
  ⟨env, hG env s.mem hg, frameInv_mono_delta hΔ hf⟩

theorem ji_pc {G : (Fin K → ℕ) → List ℕ → Prop} {Δ : ℕ} (s : MiniState) (p : ℕ)
    (h : JI cfg Mut dataBits witBits fp K s0 vs cs G Δ s) :
    JI cfg Mut dataBits witBits fp K s0 vs cs G Δ { s with pc := p } :=
  let ⟨env, hg, hf⟩ := h
  ⟨env, hg, frameInv_with_pc p hf⟩

theorem ji_safe {G : (Fin K → ℕ) → List ℕ → Prop} {Δ : ℕ}
    (hB : s0.mem.length + Δ + 4 ≤ cfg.maxMem) (s : MiniState)
    (h : JI cfg Mut dataBits witBits fp K s0 vs cs G Δ s) :
    cfg.minAddr ≤ s.mem.length ∧ s.mem.length + 4 ≤ cfg.maxMem :=
  let ⟨_, _, hf⟩ := h
  ⟨hf.1.1.hLen, by have := hf.2.2; omega⟩

theorem miniStateOk_exists {α : Type} {blk : List MiniInstr} {P : α → MiniState → Prop}
    {Q : MiniState → Prop} {c : ℕ}
    (h : ∀ x, MiniStateOk lib blk cfg dataBits witBits (P x) Q c) :
    MiniStateOk lib blk cfg dataBits witBits (fun s => ∃ x, P x s) Q c := by
  intro code hext off ms b remFuel hc hrel hlen hpc hp hcont
  obtain ⟨x, hx⟩ := hp
  exact h x hext hc hrel hlen hpc hx hcont

theorem ji_setVar {G G' : (Fin K → ℕ) → List ℕ → Prop} {i : Fin K} {e : MiniExpr K}
    {Δ Δ' : ℕ} (hB : s0.mem.length + Δ + e.memCost + 14 ≤ cfg.maxMem)
    (hΔ : Δ + e.memCost + 10 ≤ Δ')
    (hS : ∀ env s, G env s.mem → FrameInv cfg Mut dataBits witBits fp K s0 env vs cs Δ s →
      e.safe cfg witBits s.mem env)
    (hG : ∀ env mem mem', G env mem → MemKeep cfg.M (fun a => fp ≤ a ∧ a < fp + K) mem mem' →
      G' (Function.update env i (e.eval cfg witBits mem env)) mem') :
    MiniStateOk lib (seqMini (e.compile 0) (setLocalProg 0 i.1)) cfg dataBits witBits
      (JI cfg Mut dataBits witBits fp K s0 vs cs G Δ)
      (JI cfg Mut dataBits witBits fp K s0 vs cs G' Δ') (e.timeCost + 5) :=
  miniStateOk_setVar (envOf := readEnv fp K)
    (fun s ⟨env, hg, hf⟩ => by
      rw [miniFrameOk_readEnv_eq hf.1]
      exact ⟨hf, hS env s hg hf, by have := hf.2.2; omega⟩)
    (fun s s' ⟨env, hg, hf⟩ hf' hfr => by
      rw [miniFrameOk_readEnv_eq hf.1] at hf'
      exact ⟨_, hG env s.mem s'.mem hg hfr, frameInv_mono_delta hΔ hf'⟩)

theorem ji_callSet {sub : List MiniInstr} {entryOff : ℕ}
    {PreMem : List ℕ → List ℕ → Prop}
    {PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop}
    {MemExtra TimeCost : List ℕ → ℕ}
    (hSub : MiniSubSpec sub lib entryOff cfg dataBits witBits PreMem PostMem MemExtra TimeCost)
    (hPreFrame : ∀ (m0 m1 : MiniState) a, MemFrame cfg.M (fun _ => False) m0 m1 →
      PreMem m0.mem a → PreMem m1.mem a)
    (hPrePush : ∀ (m : MiniState) a vs0 cs0 pc0,
      MiniMachineOk cfg (frameMut Mut fp K) dataBits witBits { m with pc := pc0 } (a ++ vs0) cs0 →
      PreMem m.mem a → PreMem (miniCallPush cfg.M (pc0 + 1) m).mem a)
    (hPostFrame : ∀ (m0 m1 m2 : MiniState) a res,
      MemFrame cfg.M (fun _ => False) m0 m1 → MemFrame cfg.M (fun _ => False) m1 m2 →
      PostMem m1.mem a m2.mem res → PostMem m0.mem a m2.mem res)
    (hPostSet : ∀ (m0 m1 m2 : MiniState) a res, cfg.minAddr ≤ fp → fp + K ≤ m0.mem.length →
      MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + K) m1 m2 →
      PostMem m0.mem a m1.mem res → PostMem m0.mem a m2.mem res)
    (hResOne : ∀ m0 args m1 res, PostMem m0 args m1 res → res.length = 1)
    {G G' : (Fin K → ℕ) → List ℕ → Prop} {i : Fin K} {argEs : List (MiniExpr K)}
    {Δ Δ' maxExtra maxTime : ℕ}
    (hB : s0.mem.length + Δ + argsMemCost argEs + maxExtra + 20 ≤ cfg.maxMem)
    (hΔ : Δ + argsMemCost argEs + maxExtra + 12 ≤ Δ')
    (hS : ∀ env s, G env s.mem → FrameInv cfg Mut dataBits witBits fp K s0 env vs cs Δ s →
      argsSafe cfg witBits s.mem env argEs ∧
      PreMem s.mem (evalArgs cfg witBits s.mem env argEs) ∧
      MemExtra (evalArgs cfg witBits s.mem env argEs) ≤ maxExtra ∧
      TimeCost (evalArgs cfg witBits s.mem env argEs) ≤ maxTime)
    (hG : ∀ env mem mem' rv, G env mem →
      MemKeep cfg.M (fun a => fp ≤ a ∧ a < fp + K) mem mem' →
      PostMem mem (evalArgs cfg witBits mem env argEs) mem' [rv] →
      G' (Function.update env i rv) mem') :
    MiniStateOk lib
      (seqMini (compileArgs 0 argEs) (seqMini [⟨.call, entryOff⟩] (setLocalProg 0 i.1)))
      cfg dataBits witBits
      (JI cfg Mut dataBits witBits fp K s0 vs cs G Δ)
      (JI cfg Mut dataBits witBits fp K s0 vs cs G' Δ') (argsTimeCost argEs + maxTime + 7) :=
  miniStateOk_callSet hSub hPreFrame hPrePush hPostFrame hPostSet hResOne
    (envOf := readEnv fp K) (maxExtra := maxExtra) (maxTime := maxTime)
    (fun s ⟨env, hg, hf⟩ => by
      rw [miniFrameOk_readEnv_eq hf.1]
      obtain ⟨h1, h2, h3, h4⟩ := hS env s hg hf
      exact ⟨hf, h1, h2, h3, h4, by have := hf.2.2; omega⟩)
    (fun s s' rv ⟨env, hg, hf⟩ hf' hfr hpost => by
      rw [miniFrameOk_readEnv_eq hf.1] at hf' hpost
      exact ⟨_, hG env s.mem s'.mem rv hg hfr hpost, frameInv_mono_delta hΔ hf'⟩)

theorem ji_store {G G' : (Fin K → ℕ) → List ℕ → Prop} {addrE valE : MiniExpr K} {Δ Δ' : ℕ}
    (hB : s0.mem.length + Δ + addrE.memCost + valE.memCost + 12 ≤ cfg.maxMem)
    (hΔ : Δ + addrE.memCost + valE.memCost ≤ Δ')
    (hS : ∀ env s, G env s.mem → FrameInv cfg Mut dataBits witBits fp K s0 env vs cs Δ s →
      addrE.safe cfg witBits s.mem env ∧ valE.safe cfg witBits s.mem env ∧
      Mut (addrE.eval cfg witBits s.mem env) ∧
      ¬ (fp ≤ addrE.eval cfg witBits s.mem env ∧ addrE.eval cfg witBits s.mem env < fp + K) ∧
      s0.mem.length ≤ addrE.eval cfg witBits s.mem env ∧
      addrE.eval cfg witBits s.mem env < s.mem.length)
    (hG : ∀ env mem mem', G env mem → mem.length ≤ mem'.length →
      (∀ idx, idx < mem.length → idx ≠ addrE.eval cfg witBits mem env → idx ≠ cfg.M →
        mem'[idx]? = mem[idx]?) →
      mem'[addrE.eval cfg witBits mem env]? = some (valE.eval cfg witBits mem env) →
      G' env mem') :
    MiniStateOk lib (seqMini (addrE.compile 0) (seqMini (valE.compile 1) [⟨.store, 0⟩]))
      cfg dataBits witBits
      (JI cfg Mut dataBits witBits fp K s0 vs cs G Δ)
      (JI cfg Mut dataBits witBits fp K s0 vs cs G' Δ') (addrE.timeCost + valE.timeCost + 1) :=
  miniStateOk_store (envOf := readEnv fp K)
    (fun s ⟨env, hg, hf⟩ => by
      rw [miniFrameOk_readEnv_eq hf.1]
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS env s hg hf
      exact ⟨hf, h1, h2, by have := hf.2.2; omega, h3, h4, h5, h6⟩)
    (fun s s' ⟨env, hg, hf⟩ hf' _ hpres hset => by
      rw [miniFrameOk_readEnv_eq hf.1] at hf' hpres hset
      have hlen : s.mem.length ≤ s'.mem.length := by
        by_contra hcon
        have hlt : s'.mem.length < s.mem.length := by omega
        have hMlt : cfg.M < s'.mem.length := by
          have h1 := hf'.1.1.hLen; have h2 := cfg.minAddr_ge; omega
        by_cases ha : s'.mem.length = addrE.eval cfg witBits s.mem env
        · rw [← ha, List.getElem?_eq_none (le_refl _)] at hset
          exact absurd hset (by simp)
        · have hp := hpres s'.mem.length hlt ha (by omega)
          rw [List.getElem?_eq_none (le_refl _)] at hp
          exact absurd hp.symm (by simp [List.getElem?_eq_getElem hlt])
      exact ⟨env, hG env s.mem s'.mem hg hlen hpres hset, frameInv_mono_delta hΔ hf'⟩)

theorem ji_alloc {G : (Fin K → ℕ) → List ℕ → Prop} {G' : ℕ → (Fin K → ℕ) → List ℕ → Prop}
    {i : Fin K} {lenE : MiniExpr K} {Δ Δ' nA : ℕ}
    (hB : s0.mem.length + Δ + nA + lenE.memCost + 18 ≤ cfg.maxMem)
    (hΔ : Δ + nA + lenE.memCost + 12 ≤ Δ')
    (hS : ∀ env s, G env s.mem → FrameInv cfg Mut dataBits witBits fp K s0 env vs cs Δ s →
      lenE.safe cfg witBits s.mem env ∧ lenE.eval cfg witBits s.mem env = nA)
    (hG : ∀ env mem mem' ptr, G env mem → mem.length ≤ ptr → s0.mem.length ≤ ptr →
      fp + K ≤ ptr → cfg.minAddr ≤ ptr → MemKeep cfg.M (fun a => fp ≤ a ∧ a < fp + K) mem mem' →
      (∀ j, j < nA → mem'[ptr + j]? = some 0) →
      (∀ j, j < cfg.M → mem'[j]? = some (if dataBits j then 1 else 0)) →
      G' ptr (Function.update env i ptr) mem') :
    MiniStateOk lib (seqMini (lenE.compile 0) (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 i.1)))
      cfg dataBits witBits
      (JI cfg Mut dataBits witBits fp K s0 vs cs G Δ)
      (fun s' => ∃ ptr, JI cfg (fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + nA)) dataBits witBits
        fp K s0 vs cs (G' ptr) Δ' s') (lenE.timeCost + 6) :=
  miniStateOk_allocSet (envOf := readEnv fp K)
    (fun s ⟨env, hg, hf⟩ => by
      rw [miniFrameOk_readEnv_eq hf.1]
      obtain ⟨h1, h2⟩ := hS env s hg hf
      exact ⟨hf, h1, by rw [h2]; have := hf.2.2; omega⟩)
    (fun s s' ptr ⟨env, hg, hf⟩ hp1 _ hf' hfr hz => by
      have hev := (hS env s hg hf).2
      rw [miniFrameOk_readEnv_eq hf.1] at hf' hz
      rw [hev] at hf' hz
      have hs0 : s0.mem.length ≤ ptr := le_trans hf.2.1.1 hp1
      have hfpK : fp + K ≤ ptr := le_trans hf.1.2.2.1 hp1
      have hmin : cfg.minAddr ≤ ptr := le_trans hf.1.1.hLen hp1
      exact ⟨ptr, _, hG env s.mem s'.mem ptr hg hp1 hs0 hfpK hmin hfr hz hf'.1.1.hData,
        frameInv_mono_delta hΔ hf'⟩)

theorem ji_if {G GT GE : (Fin K → ℕ) → List ℕ → Prop} {Q : MiniState → Prop}
    {condE : MiniExpr K} {Δ BThen BElse : ℕ} {bThen bElse : List MiniInstr}
    (hB : s0.mem.length + Δ + condE.memCost + 12 ≤ cfg.maxMem)
    (hS : ∀ env s, G env s.mem → FrameInv cfg Mut dataBits witBits fp K s0 env vs cs Δ s →
      condE.safe cfg witBits s.mem env)
    (hT : ∀ env mem mem', G env mem → condE.eval cfg witBits mem env = 0 →
      MemKeep cfg.M (fun _ => False) mem mem' → GT env mem')
    (hE : ∀ env mem mem', G env mem → condE.eval cfg witBits mem env ≠ 0 →
      MemKeep cfg.M (fun _ => False) mem mem' → GE env mem')
    (hThen : MiniStateOk lib bThen cfg dataBits witBits
      (JI cfg Mut dataBits witBits fp K s0 vs cs GT (Δ + condE.memCost)) Q BThen)
    (hElse : MiniStateOk lib bElse cfg dataBits witBits
      (JI cfg Mut dataBits witBits fp K s0 vs cs GE (Δ + condE.memCost)) Q BElse)
    (hQSafe : ∀ s, Q s → cfg.minAddr ≤ s.mem.length ∧ s.mem.length + 4 ≤ cfg.maxMem)
    (hQPc : ∀ s p, Q s → Q { s with pc := p }) :
    MiniStateOk lib (seqMini (condE.compile 0) (ifJzMini bThen bElse)) cfg dataBits witBits
      (JI cfg Mut dataBits witBits fp K s0 vs cs G Δ) Q
      (condE.timeCost + max BThen BElse + 2) := by
  refine miniStateOk_ifExpr (Mut := Mut) (fp := fp) (readEnv fp K) condE vs cs
    (fun s ⟨env, hg, hf⟩ => ?hp) (miniStateOk_mono (fun s h => ?ht) (fun _ h => h) le_rfl hThen)
    (miniStateOk_mono (fun s h => ?he) (fun _ h => h) le_rfl hElse) hQSafe hQPc
  case hp =>
    rw [miniFrameOk_readEnv_eq hf.1]
    exact ⟨hf.1, hS env s hg hf, by have := hf.2.2; omega⟩
  case ht =>
    obtain ⟨sp, ⟨env, hg, hf⟩, hev, hfs, hfr, hml⟩ := h
    rw [miniFrameOk_readEnv_eq hf.1] at hev hfs
    exact ⟨env, hT env sp.mem s.mem hg hev hfr, hfs, memFrame_false_to_frameMut hf.2.1 hfr,
      by have := hf.2.2; omega⟩
  case he =>
    obtain ⟨sp, ⟨env, hg, hf⟩, hev, hfs, hfr, hml⟩ := h
    rw [miniFrameOk_readEnv_eq hf.1] at hev hfs
    exact ⟨env, hE env sp.mem s.mem hg hev hfr, hfs, memFrame_false_to_frameMut hf.2.1 hfr,
      by have := hf.2.2; omega⟩

theorem ji_while {Gi GB : ℕ → (Fin K → ℕ) → List ℕ → Prop}
    {GPost : (Fin K → ℕ) → List ℕ → Prop} {condE : MiniExpr K} {bodyBlk : List MiniInstr}
    {Δ0 step BBody N : ℕ} (VarE : (Fin K → ℕ) → ℕ)
    (hB : s0.mem.length + Δ0 + N * step + condE.memCost + 12 ≤ cfg.maxMem)
    (hR : ∀ r env mem, Gi r env mem → r + VarE env ≤ N)
    (hS : ∀ r env s, Gi r env s.mem →
      FrameInv cfg Mut dataBits witBits fp K s0 env vs cs (Δ0 + r * step) s →
      condE.safe cfg witBits s.mem env)
    (hZ : ∀ r env mem mem', Gi r env mem → condE.eval cfg witBits mem env = 0 →
      MemKeep cfg.M (fun _ => False) mem mem' → GPost env mem')
    (hNz : ∀ r env mem mem', Gi r env mem → condE.eval cfg witBits mem env ≠ 0 →
      MemKeep cfg.M (fun _ => False) mem mem' → GB r env mem')
    (hPos : ∀ r env mem, GB r env mem → 0 < VarE env)
    (hBody : ∀ r v, MiniStateOk lib bodyBlk cfg dataBits witBits
      (fun s => JI cfg Mut dataBits witBits fp K s0 vs cs (GB r)
        (Δ0 + r * step + condE.memCost) s ∧ VarE (readEnv fp K s) = v)
      (fun s' => JI cfg Mut dataBits witBits fp K s0 vs cs (Gi (r + 1))
        (Δ0 + (r + 1) * step) s' ∧ VarE (readEnv fp K s') < v) BBody) :
    MiniStateOk lib (whileMini (condE.compile 0) bodyBlk) cfg dataBits witBits
      (fun s => ∃ r, JI cfg Mut dataBits witBits fp K s0 vs cs (Gi r) (Δ0 + r * step) s)
      (JI cfg Mut dataBits witBits fp K s0 vs cs GPost (Δ0 + N * step + condE.memCost))
      ((N + 1) * (condE.timeCost + BBody + 2)) := by
  have hrN : ∀ r env mem, Gi r env mem → r * step ≤ N * step := fun r env mem h =>
    Nat.mul_le_mul_right _ (by have := hR r env mem h; omega)
  have hw : MiniExecBlockOk lib (whileMini (condE.compile 0) bodyBlk) cfg dataBits witBits
      (fun s => ∃ r, JI cfg Mut dataBits witBits fp K s0 vs cs (Gi r) (Δ0 + r * step) s)
      (fun _ s' => JI cfg Mut dataBits witBits fp K s0 vs cs GPost
        (Δ0 + N * step + condE.memCost) s')
      (fun s => (VarE (readEnv fp K s) + 1) * (condE.timeCost + BBody + 2)) :=
    miniStateOk_whileExpr (lib := lib) (Mut := Mut) (dataBits := dataBits)
    (witBits := witBits) (fp := fp)
    (fun s => ∃ r, JI cfg Mut dataBits witBits fp K s0 vs cs (Gi r) (Δ0 + r * step) s)
    (fun s => ∃ r, JI cfg Mut dataBits witBits fp K s0 vs cs (GB r)
      (Δ0 + r * step + condE.memCost) s)
    (JI cfg Mut dataBits witBits fp K s0 vs cs GPost (Δ0 + N * step + condE.memCost))
    (fun s => VarE (readEnv fp K s)) (readEnv fp K) condE BBody vs cs
    (fun s ⟨r, env, hg, hf⟩ => by
      rw [miniFrameOk_readEnv_eq hf.1]
      have := hrN r env s.mem hg
      exact ⟨hf.1, hS r env s hg hf, by have := hf.2.2; omega⟩)
    (by
      intro code hext off ms b remFuel hc hrel hlen hpc hp hcont
      obtain ⟨r, hji⟩ := hp
      exact hBody r (VarE (readEnv fp K ms)) hext hc hrel hlen hpc ⟨hji, rfl⟩
        (fun ms' hpc' ⟨hji', hlt⟩ => hcont ms' hpc' ⟨⟨r + 1, hji'⟩, hlt⟩))
    (fun s s1 ⟨r, env, hg, hf⟩ hfr hml hfs hev => by
      rw [miniFrameOk_readEnv_eq hf.1] at hfs hev
      have := hrN r env s.mem hg
      exact ⟨env, hZ r env s.mem s1.mem hg hev hfr, hfs,
        memFrame_false_to_frameMut hf.2.1 hfr, by have := hf.2.2; omega⟩)
    (fun s s1 ⟨r, env, hg, hf⟩ hfr hml hfs hev => by
      rw [miniFrameOk_readEnv_eq hf.1] at hfs hev
      refine ⟨⟨r, env, hNz r env s.mem s1.mem hg hev hfr, hfs,
        memFrame_false_to_frameMut hf.2.1 hfr, by have := hf.2.2; omega⟩, ?_⟩
      rw [miniFrameOk_readEnv_eq hfs, miniFrameOk_readEnv_eq hf.1])
    (fun _ s' _ ⟨r, env, hg, hf⟩ => by
      have := hrN r env s'.mem hg
      exact ⟨hf.1.1.hLen, by have := hf.2.2; omega⟩)
    (fun s p ⟨r, h⟩ => ⟨r, ji_pc s p h⟩)
    (fun _ _ => rfl)
    (fun s p ⟨r, h⟩ => ⟨r, ji_pc s p h⟩)
    (fun s p h => ji_pc s p h)
    (fun s ⟨r, env, hg, hf⟩ => by
      rw [miniFrameOk_readEnv_eq hf.1]; exact hPos r env s.mem hg)
  have hc : ∀ s, (∃ r, JI cfg Mut dataBits witBits fp K s0 vs cs (Gi r) (Δ0 + r * step) s) →
      (VarE (readEnv fp K s) + 1) * (condE.timeCost + BBody + 2) ≤
        (N + 1) * (condE.timeCost + BBody + 2) := by
    intro s ⟨r, env, hg, hf⟩
    rw [miniFrameOk_readEnv_eq hf.1]
    have := hR r env s.mem hg
    exact Nat.mul_le_mul_right _ (by omega)
  intro code hext
  exact miniExecBlockOk_mono (fun _ h => h) (fun _ _ _ h => h) hc hw hext

end Framework

section Code

/-! ### The bytecode

Locals (`K = 28`): `0 n, 1 w, 2 k, 3 R, 4 A, 5 u, 6 i, 7 pR, 8 pA, 9 pU, 10 c/ok, 11 L, 12 L4,
13 rw, 14 hdr, 15 u16, 16 tot, 17 ptr, 18 pos, 19 cnt, 20 fuel, 21 go, 22 q, 23 b, 24 t, 25 acc,
26 j, 27 base`. -/

/-- Expressions over the 28 locals. -/
abbrev JE := MiniExpr 28

/-- `[a ≤ b]` as `1 - [b < a]`. -/
abbrev leE (a b : JE) : JE := .bin .sub (.const 1) (.bin .lt b a)
abbrev mulE (a b : JE) : JE := .bin .mul a b
abbrev addE (a b : JE) : JE := .bin .add a b
abbrev subE (a b : JE) : JE := .bin .sub a b
abbrev ltE (a b : JE) : JE := .bin .lt a b
abbrev divE (a b : JE) : JE := .bin .div a b
abbrev vE (i : Fin 28) : JE := .var i
abbrev cE (c : ℕ) : JE := .const c

abbrev setB (i : Fin 28) (e : JE) : List MiniInstr := seqMini (e.compile 0) (setLocalProg 0 i.1)
abbrev callB (off : ℕ) (i : Fin 28) (args : List JE) : List MiniInstr :=
  seqMini (compileArgs 0 args) (seqMini [⟨.call, off⟩] (setLocalProg 0 i.1))
abbrev storeB (a v : JE) : List MiniInstr :=
  seqMini (a.compile 0) (seqMini (v.compile 1) [⟨.store, 0⟩])
abbrev allocB (i : Fin 28) (e : JE) : List MiniInstr :=
  seqMini (e.compile 0) (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 i.1))
abbrev ifB (c : JE) (t e : List MiniInstr) : List MiniInstr := seqMini (c.compile 0) (ifJzMini t e)
abbrev whileB (c : JE) (b : List MiniInstr) : List MiniInstr := whileMini (c.compile 0) b

def nE : JE := divE .dataLen (cE 2)
def wE : JE := mulE (cE 64) (.clog2 (addE (vE 0) (cE 2)))
def rdArgs (off : JE) : List JE := [vE 1, off, cE 1, vE 0]
def lE : JE := addE (.clog2 (vE 3)) (.clog2 (vE 5))
def rwE : JE := addE (cE 31) (mulE (cE 5) (divE (mulE (vE 11) (addE (vE 11) (cE 1))) (cE 2)))
def hdrE : JE := mulE (addE (cE 4) (vE 4)) (vE 1)
def allocE : JE := addE (cE 1) (mulE (addE (vE 16) (cE 1)) (vE 2))

/-- Bit index `q(x)` of output position `x` (matches `djQ`). -/
def qE (x : JE) : JE :=
  subE (addE (addE (vE 14) (mulE (addE (mulE (mulE (addE (subE (vE 5) (vE 15)) x) (vE 12))
    (vE 13)) (cE 29)) (vE 1))) (vE 1)) (cE 1)
/-- Guarded data bit `[q < n] * mem[1 + q * [q < n]]`. -/
def bitE : JE := mulE (ltE (vE 22) (vE 0)) (.load (addE (cE 1) (mulE (vE 22) (ltE (vE 22) (vE 0)))))
def hbE : JE :=
  mulE (mulE (ltE (vE 18) (vE 16)) (vE 23)) (leE (addE (addE (vE 18) (cE 1)) (vE 1)) (vE 16))
def okLenE : JE :=
  mulE (leE (vE 25) (vE 2)) (leE (addE (addE (addE (vE 18) (cE 1)) (vE 1)) (vE 25)) (vE 16))
def jobXE : JE := addE (addE (addE (vE 18) (cE 1)) (vE 1)) (mulE (vE 26) (ltE (vE 26) (vE 25)))

def setupA (natRootOff readBEOff isPow2Off : ℕ) : List MiniInstr :=
  seqListMini [setB 0 nE, setB 1 wE, callB natRootOff 2 [.dataLen],
    callB readBEOff 3 (rdArgs (cE 0)), callB readBEOff 4 (rdArgs (vE 1)),
    callB readBEOff 5 (rdArgs (mulE (cE 2) (vE 1))),
    callB readBEOff 6 (rdArgs (mulE (cE 3) (vE 1))),
    callB isPow2Off 7 [vE 3], callB isPow2Off 8 [vE 4], callB isPow2Off 9 [vE 5]]

def setupB1 : List MiniInstr :=
  seqListMini [setB 10 (cE 1),
    setB 10 (mulE (vE 10) (leE (cE 64) (vE 0))),
    setB 10 (mulE (vE 10) (leE (mulE (cE 4) (vE 1)) (vE 0)))]

def setupB2 : List MiniInstr :=
  seqListMini [setB 10 (mulE (vE 10) (vE 7)),
    setB 10 (mulE (vE 10) (vE 8)),
    setB 10 (mulE (vE 10) (vE 9))]

def setupB3 : List MiniInstr :=
  seqListMini [setB 10 (mulE (vE 10) (leE (vE 3) (vE 0))),
    setB 10 (mulE (vE 10) (leE (vE 4) (vE 0))),
    setB 10 (mulE (vE 10) (leE (vE 5) (vE 0)))]

def setupB4 : List MiniInstr :=
  seqListMini [setB 10 (mulE (vE 10) (leE (cE 16) (vE 5))),
    setB 10 (mulE (vE 10) (leE (vE 4) (divE (vE 5) (cE 16)))),
    setB 10 (mulE (vE 10) (ltE (vE 6) (vE 3)))]

def setupB : List MiniInstr := seqListMini [setupB1, setupB2, setupB3, setupB4]

def traceE : JE := addE (vE 14) (mulE (mulE (mulE (vE 12) (vE 5)) (vE 13)) (vE 1))

def setupC1 : List MiniInstr :=
  seqListMini [setB 3 (mulE (vE 3) (vE 10)), setB 4 (mulE (vE 4) (vE 10)),
    setB 5 (mulE (vE 5) (vE 10))]

def setupC2 : List MiniInstr :=
  seqListMini [setB 11 lE, setB 12 (mulE (cE 4) (vE 11)), setB 13 rwE]

def setupC3 : List MiniInstr :=
  seqListMini [setB 14 hdrE, setB 10 (mulE (vE 10) (leE (cE 1) (vE 11))),
    setB 10 (mulE (vE 10) (leE traceE (vE 0)))]

def setupC4 : List MiniInstr :=
  seqListMini [setB 5 (mulE (vE 5) (vE 10)), setB 12 (mulE (vE 12) (vE 10)),
    setB 13 (mulE (vE 13) (vE 10))]

def setupC5 : List MiniInstr :=
  seqListMini [setB 14 (mulE (vE 14) (vE 10)), setB 15 (divE (vE 5) (cE 16)), setB 16 (vE 15)]

def setupC : List MiniInstr := seqListMini [setupC1, setupC2, setupC3, setupC4, setupC5]

def setupD : List MiniInstr :=
  seqListMini [allocB 17 allocE, setB 20 (addE (vE 16) (cE 1)), setB 21 (cE 1)]

def setupCode (natRootOff readBEOff isPow2Off : ℕ) : List MiniInstr :=
  seqListMini [setupA natRootOff readBEOff isPow2Off, setupB, setupC, setupD]

def readBody : List MiniInstr :=
  seqListMini [setB 22 (qE (addE (addE (vE 18) (cE 1)) (vE 24))), setB 23 bitE,
    setB 25 (addE (mulE (cE 2) (vE 25)) (vE 23)), setB 24 (addE (vE 24) (cE 1))]

def jobBody : List MiniInstr :=
  seqListMini [setB 22 (qE jobXE), setB 23 bitE,
    storeB (addE (vE 27) (vE 26)) (mulE (ltE (vE 26) (vE 25)) (vE 23)),
    setB 26 (addE (vE 26) (cE 1))]

def writeJob : List MiniInstr :=
  seqListMini [setB 26 (cE 0), setB 27 (addE (addE (vE 17) (cE 1)) (mulE (vE 19) (vE 2))),
    whileB (ltE (vE 26) (vE 2)) jobBody, setB 19 (addE (vE 19) (cE 1)),
    setB 18 (addE (addE (addE (vE 18) (cE 1)) (vE 1)) (vE 25))]

def readJob : List MiniInstr :=
  seqListMini [setB 24 (cE 0), setB 25 (cE 0), whileB (ltE (vE 24) (vE 1)) readBody,
    setB 23 okLenE, ifB (vE 23) (setB 21 (cE 0)) writeJob]

def mainBody : List MiniInstr :=
  seqListMini [setB 20 (subE (vE 20) (cE 1)), setB 22 (qE (vE 18)), setB 23 bitE, setB 23 hbE,
    ifB (vE 23) (setB 21 (cE 0)) readJob]

def extractDiagJobsBody (natRootOff readBEOff isPow2Off : ℕ) : List MiniInstr :=
  seqListMini [setupCode natRootOff readBEOff isPow2Off,
    whileB (mulE (vE 21) (vE 20)) mainBody, storeB (vE 17) (vE 19),
    seqMini ((vE 17).compile 0) freeFrameProg]

/-- The zero-argument `extractDiagJobs` subroutine. -/
def extractDiagJobsCode (natRootOff readBEOff isPow2Off : ℕ) : List MiniInstr :=
  seqMini (allocFrameProg 0 28) (extractDiagJobsBody natRootOff readBEOff isPow2Off)

end Code

section Setup

/-! ### Width facts and per-call rules -/

attribute [local irreducible] isPow2Bool djRd natRoot200

theorem lt_two_pow_W_of_le {cfg : MiniCfg} {c : ℕ} (hc : c ≤ 31) : c < 2 ^ cfg.W :=
  lt_of_le_of_lt hc (lt_of_lt_of_le (by decide : 31 < 2 ^ 5)
    (Nat.pow_le_pow_right (by decide) cfg.hW5))

theorem djW_le (M : ℕ) : djW M ≤ 64 * Nat.clog 2 (M + 2) := by
  unfold djW
  exact Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 (by omega))

theorem djW_lt_W {cfg : MiniCfg} (hWw : 64 * Nat.clog 2 (cfg.M + 2) + 2 ≤ cfg.W) :
    djW cfg.M + 2 ≤ cfg.W := le_trans (by have := djW_le cfg.M; omega) hWw

theorem two_pow_djW_lt {cfg : MiniCfg} (hWw : 64 * Nat.clog 2 (cfg.M + 2) + 2 ≤ cfg.W) (j : ℕ)
    (hj : j ≤ 2) : 2 ^ (djW cfg.M + j) ≤ 2 ^ cfg.W :=
  Nat.pow_le_pow_right (by decide) (by have := djW_lt_W hWw; omega)

theorem mul_djW_lt {cfg : MiniCfg} (hWw : 64 * Nat.clog 2 (cfg.M + 2) + 2 ≤ cfg.W) :
    4 * djW cfg.M + 1 < 2 ^ cfg.W := by
  have h1 : djW cfg.M < 2 ^ djW cfg.M := Nat.lt_two_pow_self
  have h2 := two_pow_djW_lt hWw 2 le_rfl
  rw [Nat.pow_add] at h2
  have h3 : 2 ^ djW cfg.M * 2 ^ 2 = 4 * 2 ^ djW cfg.M := by rw [Nat.mul_comm]; rfl
  have h4 : 1 ≤ 2 ^ djW cfg.M := Nat.one_le_two_pow
  omega

theorem djRd_lt (M : ℕ) (dataBits : ℕ → Bool) (off : ℕ) : djRd M dataBits off < 2 ^ djW M := by
  rw [djRd_def]; exact readBigEndian_lt_two_pow _ _ _

theorem one_sub_le_one (x : ℕ) : 1 - x ≤ 1 := by omega

theorem le1_mul {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) : a * b ≤ 1 := by
  interval_cases a <;> interval_cases b <;> simp


/-! ### Polynomial size bounds on the clamped header values -/

theorem clog_le_self (x : ℕ) : Nat.clog 2 x ≤ x :=
  Nat.clog_le_of_le_pow (le_of_lt Nat.lt_two_pow_self)

theorem mul_le_self_of_le1 {a c : ℕ} (hc : c ≤ 1) : a * c ≤ a := by
  rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> simp

theorem djCond_facts {M : ℕ} {dataBits : ℕ → Bool} (h : djCond M dataBits) :
    64 ≤ M / 2 ∧ 4 * djW M ≤ M / 2 ∧ djRd M dataBits 0 ≤ M / 2 ∧
      djRd M dataBits (djW M) ≤ M / 2 ∧ djRd M dataBits (2 * djW M) ≤ M / 2 := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
  exact ⟨h1, h2, h3.2.1, h3.2.2.1, h3.2.2.2.1⟩

theorem djVals_R_eq (M : ℕ) (dataBits : ℕ → Bool) :
    (djVals M dataBits).R = djRd M dataBits 0 * djC M dataBits := rfl
theorem djVals_A_eq (M : ℕ) (dataBits : ℕ → Bool) :
    (djVals M dataBits).A = djRd M dataBits (djW M) * djC M dataBits := rfl
theorem djVals_u_eq (M : ℕ) (dataBits : ℕ → Bool) :
    (djVals M dataBits).u = djRd M dataBits (2 * djW M) * djC M dataBits := rfl
theorem djVals_L_eq (M : ℕ) (dataBits : ℕ → Bool) :
    (djVals M dataBits).L = Nat.clog 2 (djVals M dataBits).R + Nat.clog 2 (djVals M dataBits).u :=
  rfl
theorem djVals_rw_eq (M : ℕ) (dataBits : ℕ → Bool) :
    (djVals M dataBits).rw = 31 + 5 * ((djVals M dataBits).L * ((djVals M dataBits).L + 1) / 2) :=
  rfl
theorem djVals_hdr_eq (M : ℕ) (dataBits : ℕ → Bool) :
    (djVals M dataBits).hdr = (4 + (djVals M dataBits).A) * djW M := rfl
theorem djVals_ok_eq (M : ℕ) (dataBits : ℕ → Bool) :
    (djVals M dataBits).ok = djC M dataBits * (1 - b2n ((djVals M dataBits).L < 1)) *
      (1 - b2n (M / 2 < (djVals M dataBits).hdr + 4 * (djVals M dataBits).L *
        (djVals M dataBits).u * (djVals M dataBits).rw * djW M)) := rfl
theorem djVals_tot_eq (M : ℕ) (dataBits : ℕ → Bool) :
    (djVals M dataBits).tot = (djVals M dataBits).u * (djVals M dataBits).ok / 16 := rfl

theorem djVals_clamp (M : ℕ) (dataBits : ℕ → Bool) :
    (djVals M dataBits).R ≤ M / 2 ∧ (djVals M dataBits).A ≤ M / 2 ∧
      (djVals M dataBits).u ≤ M / 2 := by
  have hc := djC_eq_b2n M dataBits
  rw [djVals_R_eq, djVals_A_eq, djVals_u_eq]
  by_cases h : djCond M dataBits
  · rw [b2n_eq_one.mpr h] at hc
    obtain ⟨-, -, hR, hA, hu⟩ := djCond_facts h
    rw [hc, Nat.mul_one, Nat.mul_one, Nat.mul_one]
    exact ⟨hR, hA, hu⟩
  · rw [b2n_eq_zero.mpr h] at hc
    rw [hc, Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
    exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

theorem djVals_L_le (M : ℕ) (dataBits : ℕ → Bool) : (djVals M dataBits).L ≤ M := by
  rw [djVals_L_eq]
  have h1 := clog_le_self (djVals M dataBits).R
  have h2 := clog_le_self (djVals M dataBits).u
  have h3 := djVals_clamp M dataBits
  omega

theorem djVals_ok_le (M : ℕ) (dataBits : ℕ → Bool) : (djVals M dataBits).ok ≤ 1 := by
  rw [djVals_ok_eq]
  exact le1_mul (le1_mul (djC_le_one M dataBits) (one_sub_le_one _)) (one_sub_le_one _)

/-! ### Power-bound combinators over a base `B` -/

theorem pmul {a b ca cb ka kb B : ℕ} (ha : a ≤ ca * B ^ ka) (hb : b ≤ cb * B ^ kb) :
    a * b ≤ (ca * cb) * B ^ (ka + kb) := by
  calc a * b ≤ (ca * B ^ ka) * (cb * B ^ kb) := Nat.mul_le_mul ha hb
    _ = (ca * cb) * B ^ (ka + kb) := by rw [Nat.pow_add]; ring

theorem padd {a b ca cb k B : ℕ} (ha : a ≤ ca * B ^ k) (hb : b ≤ cb * B ^ k) :
    a + b ≤ (ca + cb) * B ^ k := by
  rw [Nat.add_mul]; omega

theorem pup {a c k k' B : ℕ} (hB : 1 ≤ B) (h : a ≤ c * B ^ k) (hk : k ≤ k') :
    a ≤ c * B ^ k' :=
  le_trans h (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB hk))

theorem pconst (c B : ℕ) : c ≤ c * B ^ 0 := by simp

theorem pW {cfg : MiniCfg} (hPoly : 2 ^ 64 * (cfg.M + 2) ^ 16 < 2 ^ cfg.W) {a c k : ℕ}
    (h : a ≤ c * (cfg.M + 2) ^ k) (hc : c ≤ 2 ^ 64) (hk : k ≤ 16) : a < 2 ^ cfg.W :=
  lt_of_le_of_lt (le_trans h (Nat.mul_le_mul hc
    (Nat.pow_le_pow_right (Nat.le_add_left 1 (cfg.M + 1)) hk))) hPoly

theorem pB1 {x M : ℕ} (h : x ≤ M) : x ≤ 1 * (M + 2) ^ 1 := by
  rw [Nat.pow_one, Nat.one_mul]; omega

theorem djW_le_B (M : ℕ) : djW M ≤ 64 * (M + 2) ^ 1 := by
  rw [Nat.pow_one]
  have h1 := djW_le M
  have h2 := clog_le_self (M + 2)
  omega

theorem djVals_rw_le (M : ℕ) (dataBits : ℕ → Bool) :
    (djVals M dataBits).rw ≤ 36 * (M + 2) ^ 2 := by
  rw [djVals_rw_eq, Nat.pow_two]
  have hL := djVals_L_le M dataBits
  have h1 : (djVals M dataBits).L * ((djVals M dataBits).L + 1) ≤ (M + 2) * (M + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : (djVals M dataBits).L * ((djVals M dataBits).L + 1) / 2 ≤
      (djVals M dataBits).L * ((djVals M dataBits).L + 1) := Nat.div_le_self _ _
  have h3 : 1 ≤ (M + 2) * (M + 2) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  omega

theorem djVals_hdr_le (M : ℕ) (dataBits : ℕ → Bool) :
    (djVals M dataBits).hdr ≤ 320 * (M + 2) ^ 2 := by
  rw [djVals_hdr_eq]
  have hA := (djVals_clamp M dataBits).2.1
  have h1 : 4 + (djVals M dataBits).A ≤ 5 * (M + 2) ^ 1 := by rw [Nat.pow_one]; omega
  exact le_trans (pmul h1 (djW_le_B M)) (by norm_num)


variable {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
  {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ}

/-- `readBEData` call writing `djRd M dataBits offv` into local `i`. -/
theorem ji_readBE {offs : CoreOffsets} (hCore : CoreSpecs lib offs cfg dataBits witBits)
    (hWw : 64 * Nat.clog 2 (cfg.M + 2) + 2 ≤ cfg.W)
    {l : List ℕ} {i : Fin 28} {offE : JE} {offv Δ Δ' : ℕ} (hl : i.1 < l.length)
    (hev : ∀ mem, evalArgs cfg witBits mem (envL l) (rdArgs offE) =
      [djW cfg.M, offv, 1, cfg.M / 2])
    (hsafe : ∀ mem, offE.safe cfg witBits mem (envL l))
    (hoff : offv ≤ 3 * djW cfg.M)
    (hB : s0.mem.length + Δ + 30 + (226 + 140 * djW cfg.M) + 20 ≤ cfg.maxMem)
    (hΔ : Δ + 30 + (226 + 140 * djW cfg.M) + 12 ≤ Δ')
    (hmc : argsMemCost (rdArgs offE) ≤ 30) :
    MiniStateOk lib (callB offs.offReadBEData i (rdArgs offE)) cfg dataBits witBits
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs (fun env _ => env = envL l) Δ)
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs
        (fun env _ => env = envL (l.set i.1 (djRd cfg.M dataBits offv))) Δ')
      (argsTimeCost (rdArgs offE) + (2 + 6 * 4 + (20 + (djW cfg.M + 1) * 80)) + 7) := by
  have h4w := mul_djW_lt hWw
  have h2w : 2 ^ djW cfg.M < 2 ^ cfg.W :=
    lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (by omega)) (two_pow_djW_lt hWw 1 (by decide))
  have hM4 := cfg.hM4
  intro code hext
  refine ji_callSet hCore.specReadBEData (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ ⟨_, _, _, _, _, hres⟩ => by rw [hres]; rfl)
    (maxExtra := 226 + 140 * djW cfg.M) (maxTime := 2 + 6 * 4 + (20 + (djW cfg.M + 1) * 80))
    ?hB ?hΔ (fun env s hg _ => ?_) (fun env mem mem' rv hg _ hpost => ?_) hext
  case hB => omega
  case hΔ => omega
  · subst hg
    rw [hev]
    refine ⟨⟨trivial, hsafe s.mem, lt_two_pow_W_of_le (by decide), trivial, trivial⟩,
      ⟨djW cfg.M, offv, 1, cfg.M / 2, rfl, h2w, by omega, by omega, by omega⟩, ?_, ?_⟩
    · change 6 + 4 + 14 * 4 + (djW cfg.M * 140 + 160) ≤ 226 + 140 * djW cfg.M; omega
    · change 2 + 6 * 4 + (20 + (djW cfg.M + 1) * 80) ≤ _; exact le_rfl
  · subst hg
    obtain ⟨len, off, base, limit, hargs, hres⟩ := hpost
    rw [hev] at hargs
    simp only [List.cons.injEq, and_true] at hargs
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hargs
    have hrv : rv = djRd cfg.M dataBits offv := by rw [djRd_def]; injection hres
    rw [envL_update _ _ _ hl, hrv]

/-- `isPow2` call writing `b2n (isPow2Bool v = true)` into local `i`. -/
theorem ji_isPow2 {offs : CoreOffsets} (hCore : CoreSpecs lib offs cfg dataBits witBits)
    {l : List ℕ} {i j : Fin 28} {v Δ Δ' : ℕ} (hl : i.1 < l.length)
    (hv : l.getD j.1 0 = v) (h2v : 2 * v < 2 ^ cfg.W)
    (hB : s0.mem.length + Δ + 8 + 83 + 20 ≤ cfg.maxMem) (hΔ : Δ + 8 + 83 + 12 ≤ Δ') :
    MiniStateOk lib (callB offs.offIsPow2 i [vE j]) cfg dataBits witBits
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs (fun env _ => env = envL l) Δ)
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs
        (fun env _ => env = envL (l.set i.1 (b2n (isPow2Bool v = true)))) Δ')
      (4 + (2 + 6 * 1 + 30) + 7) := by
  intro code hext
  refine ji_callSet hCore.specIsPow2 (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ ⟨_, _, hres⟩ => by rw [hres]; rfl)
    (maxExtra := 83) (maxTime := 2 + 6 * 1 + 30)
    hB hΔ (fun env s hg _ => ?_) (fun env mem mem' rv hg _ hpost => ?_) hext
  · subst hg
    have he : evalArgs cfg witBits s.mem (envL l) [vE j] = [v] := by
      rw [← hv]; rfl
    rw [he]
    exact ⟨⟨trivial, trivial⟩, ⟨v, rfl, h2v⟩, le_rfl, le_rfl⟩
  · subst hg
    obtain ⟨n, hargs, hres⟩ := hpost
    have he : evalArgs cfg witBits mem (envL l) [vE j] = [v] := by
      rw [← hv]; rfl
    rw [he] at hargs
    obtain rfl : v = n := by injection hargs
    have hrv : rv = b2n (isPow2Bool v = true) := by injection hres
    rw [envL_update _ _ _ hl, hrv]

theorem bop_add : isMiniBinOp .add := Or.inl rfl
theorem bop_sub : isMiniBinOp .sub := Or.inr (Or.inl rfl)
theorem bop_mul : isMiniBinOp .mul := Or.inr (Or.inr (Or.inl rfl))
theorem bop_div : isMiniBinOp .div := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
theorem bop_lt : isMiniBinOp .lt := by unfold isMiniBinOp; decide

/-- Width hypotheses on `cfg` (all implied by `targetW`). -/
def JobsWidthOk (cfg : MiniCfg) : Prop :=
  64 * Nat.clog 2 (cfg.M + 2) + 2 ≤ cfg.W ∧ 2 ^ 64 * (cfg.M + 2) ^ 16 < 2 ^ cfg.W ∧
    2 ^ 200 * (cfg.M + 1) < 2 ^ cfg.W

/-- Per-statement memory allowance during the setup phase. -/
def jD (M : ℕ) : ℕ := 2000 + 140 * djW M + 14000 * (M + 1) + (M + 2) * (M + 2)

/-- Per-statement time allowance during the setup phase. -/
def jT (M : ℕ) : ℕ := 2000 + 80 * (djW M + 2) + 7100 * (M + 3)

def sl0 : List ℕ := List.replicate 28 0
def sl1 (M : ℕ) : List ℕ := sl0.set 0 (M / 2)
def sl2 (M : ℕ) : List ℕ := (sl1 M).set 1 (djW M)
def sl3 (M : ℕ) : List ℕ := (sl2 M).set 2 (natRoot200 M)
def sl4 (M : ℕ) (db : ℕ → Bool) : List ℕ := (sl3 M).set 3 (djRd M db 0)
def sl5 (M : ℕ) (db : ℕ → Bool) : List ℕ := (sl4 M db).set 4 (djRd M db (djW M))
def sl6 (M : ℕ) (db : ℕ → Bool) : List ℕ := (sl5 M db).set 5 (djRd M db (2 * djW M))
def sl7 (M : ℕ) (db : ℕ → Bool) : List ℕ := (sl6 M db).set 6 (djRd M db (3 * djW M))
def sl8 (M : ℕ) (db : ℕ → Bool) : List ℕ :=
  (sl7 M db).set 7 (b2n (isPow2Bool (djRd M db 0) = true))
def sl9 (M : ℕ) (db : ℕ → Bool) : List ℕ :=
  (sl8 M db).set 8 (b2n (isPow2Bool (djRd M db (djW M)) = true))
def sl10 (M : ℕ) (db : ℕ → Bool) : List ℕ :=
  (sl9 M db).set 9 (b2n (isPow2Bool (djRd M db (2 * djW M)) = true))

theorem sl0_len : sl0.length = 28 := by simp [sl0]
theorem sl1_len (M : ℕ) : (sl1 M).length = 28 := by simp [sl1, sl0_len]
theorem sl2_len (M : ℕ) : (sl2 M).length = 28 := by simp [sl2, sl1_len]
theorem sl3_len (M : ℕ) : (sl3 M).length = 28 := by simp [sl3, sl2_len]
theorem sl4_len (M : ℕ) (db : ℕ → Bool) : (sl4 M db).length = 28 := by simp [sl4, sl3_len]
theorem sl5_len (M : ℕ) (db : ℕ → Bool) : (sl5 M db).length = 28 := by simp [sl5, sl4_len]
theorem sl6_len (M : ℕ) (db : ℕ → Bool) : (sl6 M db).length = 28 := by simp [sl6, sl5_len]
theorem sl7_len (M : ℕ) (db : ℕ → Bool) : (sl7 M db).length = 28 := by simp [sl7, sl6_len]
theorem sl8_len (M : ℕ) (db : ℕ → Bool) : (sl8 M db).length = 28 := by simp [sl8, sl7_len]
theorem sl9_len (M : ℕ) (db : ℕ → Bool) : (sl9 M db).length = 28 := by simp [sl9, sl8_len]
theorem sl10_len (M : ℕ) (db : ℕ → Bool) : (sl10 M db).length = 28 := by simp [sl10, sl9_len]

/-- `setVar` between two literal environments (no memory facts). -/
theorem ji_setL {l l' : List ℕ} {i : Fin 28} {e : JE} {Δ Δ' : ℕ} (hl : i.1 < l.length)
    (hmc : e.memCost ≤ 400) (hB : s0.mem.length + Δ + 414 ≤ cfg.maxMem) (hΔ : Δ + 410 ≤ Δ')
    (hS : ∀ mem, e.safe cfg witBits mem (envL l))
    (hv : ∀ mem, l.set i.1 (e.eval cfg witBits mem (envL l)) = l') :
    MiniStateOk lib (setB i e) cfg dataBits witBits
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs (fun env _ => env = envL l) Δ)
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs (fun env _ => env = envL l') Δ')
      (e.timeCost + 5) :=
  ji_setVar (by omega) (by omega) (fun env s hg _ => by subst hg; exact hS s.mem)
    (fun env mem _ hg _ => by subst hg; rw [envL_update _ _ _ hl, hv mem])

/-- `natRoot200` call on `dataLen`. -/
theorem ji_natRoot {offs : CoreOffsets} (hCore : CoreSpecs lib offs cfg dataBits witBits)
    (hNat : 2 ^ 200 * (cfg.M + 1) < 2 ^ cfg.W)
    {l : List ℕ} {i : Fin 28} {Δ Δ' : ℕ} (hl : i.1 < l.length)
    (hB : s0.mem.length + Δ + 2 + (123 + (cfg.M + 1) * 14000) + 20 ≤ cfg.maxMem)
    (hΔ : Δ + 2 + (123 + (cfg.M + 1) * 14000) + 12 ≤ Δ') :
    MiniStateOk lib (callB offs.offNatRoot200 i [.dataLen]) cfg dataBits witBits
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs (fun env _ => env = envL l) Δ)
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs
        (fun env _ => env = envL (l.set i.1 (natRoot200 cfg.M))) Δ')
      (1 + (2 + 6 * 1 + (28 + (cfg.M + 2) * 7100)) + 7) := by
  intro code hext
  refine ji_callSet hCore.specNatRoot200 (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ ⟨_, _, hres⟩ => by rw [hres]; rfl)
    (maxExtra := 123 + (cfg.M + 1) * 14000) (maxTime := 2 + 6 * 1 + (28 + (cfg.M + 2) * 7100))
    hB hΔ (fun env s hg _ => ?_) (fun env mem mem' rv hg _ hpost => ?_) hext
  · subst hg
    refine ⟨⟨trivial, trivial⟩, ⟨cfg.M, rfl, hNat⟩, ?_, ?_⟩
    · change 5 + 4 + 14 * 1 + ((cfg.M + 1) * 14000 + 100) ≤ 123 + (cfg.M + 1) * 14000; omega
    · exact le_rfl
  · subst hg
    obtain ⟨n, hargs, hres⟩ := hpost
    obtain rfl : cfg.M = n := by injection hargs
    have hrv : rv = natRoot200 cfg.M := by injection hres
    rw [envL_update _ _ _ hl, hrv]

theorem small_lt_W {cfg : MiniCfg} (hPoly : 2 ^ 64 * (cfg.M + 2) ^ 16 < 2 ^ cfg.W) {c : ℕ}
    (hc : c ≤ 2 ^ 64) : c < 2 ^ cfg.W := by
  have h1 : 1 ≤ (cfg.M + 2) ^ 16 := Nat.one_le_pow _ _ (by omega)
  have h2 : 2 ^ 64 ≤ 2 ^ 64 * (cfg.M + 2) ^ 16 := Nat.le_mul_of_pos_right _ h1
  omega

theorem setupA_ok {offs : CoreOffsets} (hCore : CoreSpecs lib offs cfg dataBits witBits)
    (hWid : JobsWidthOk cfg) {Δ0 : ℕ}
    (hBud : s0.mem.length + Δ0 + 10 * jD cfg.M + 40 ≤ cfg.maxMem) :
    MiniStateOk lib (setupA offs.offNatRoot200 offs.offReadBEData offs.offIsPow2)
      cfg dataBits witBits
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs (fun env _ => env = envL sl0) Δ0)
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs
        (fun env _ => env = envL (sl10 cfg.M dataBits)) (Δ0 + 10 * jD cfg.M))
      (10 * jT cfg.M) := by
  have hWw := hWid.1
  have h64 : 64 < 2 ^ cfg.W := small_lt_W hWid.2.1 (by decide)
  have hD0 : 1000 ≤ jD cfg.M := by unfold jD; omega
  have hDw : 140 * djW cfg.M + 1000 ≤ jD cfg.M := by unfold jD; omega
  have hDn : (cfg.M + 1) * 14000 + 1000 ≤ jD cfg.M := by unfold jD; omega
  have hM4 := cfg.hM4
  have hMW := cfg.hMW
  have h4w := mul_djW_lt hWw
  have hw1 : 64 ≤ djW cfg.M := djW_pos cfg.M
  have h2R : ∀ off, 2 * djRd cfg.M dataBits off < 2 ^ cfg.W := fun off => by
    have h1 := djRd_lt cfg.M dataBits off
    have h2 := two_pow_djW_lt hWw 1 (by decide)
    rw [Nat.pow_succ] at h2
    omega
  have s1 : MiniStateOk _ _ _ _ _ _ _ _ := ji_setL (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs)
    (cs := cs) (l := sl0) (l' := sl1 cfg.M) (i := 0) (e := nE) (Δ := Δ0)
    (Δ' := Δ0 + 1 * jD cfg.M) (by rw [sl0_len]; decide) (by decide +kernel) (by omega) (by omega)
    (fun _ => ⟨bop_div, trivial, lt_two_pow_W_of_le (by decide), trivial⟩) (fun _ => rfl)
  have s2 : MiniStateOk _ _ _ _ _ _ _ _ := ji_setL (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs)
    (cs := cs) (l := sl1 cfg.M) (l' := sl2 cfg.M) (i := 1) (e := wE) (Δ := Δ0 + 1 * jD cfg.M)
    (Δ' := Δ0 + 2 * jD cfg.M) (by rw [sl1_len]; decide) (by decide +kernel) (by omega) (by omega)
    (fun _ => ⟨bop_mul, h64,
      ⟨bop_add, trivial, lt_two_pow_W_of_le (by decide),
        (by change cfg.M / 2 + 2 < 2 ^ cfg.W; omega)⟩,
      (by change djW cfg.M < 2 ^ cfg.W; omega)⟩) (fun _ => rfl)
  have s3 : MiniStateOk _ _ _ _ _ _ _ _ := ji_natRoot (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (fp := fp) (vs := vs) (cs := cs) hCore hWid.2.2
    (l := sl2 cfg.M) (i := 2) (Δ := Δ0 + 2 * jD cfg.M) (Δ' := Δ0 + 3 * jD cfg.M)
    (by rw [sl2_len]; decide) (by omega) (by omega)
  have s4 : MiniStateOk _ _ _ _ _ _ _ _ := ji_readBE (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (fp := fp) (vs := vs) (cs := cs) hCore hWw
    (l := sl3 cfg.M) (i := 3) (offE := cE 0) (offv := 0) (Δ := Δ0 + 3 * jD cfg.M)
    (Δ' := Δ0 + 4 * jD cfg.M) (by rw [sl3_len]; decide) (fun _ => rfl)
    (fun _ => lt_two_pow_W_of_le (by decide)) (by omega) (by omega) (by omega) (by decide +kernel)
  have s5 : MiniStateOk _ _ _ _ _ _ _ _ := ji_readBE (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (fp := fp) (vs := vs) (cs := cs) hCore hWw
    (l := sl4 cfg.M dataBits) (i := 4) (offE := vE 1) (offv := djW cfg.M)
    (Δ := Δ0 + 4 * jD cfg.M) (Δ' := Δ0 + 5 * jD cfg.M) (by rw [sl4_len]; decide) (fun _ => rfl)
    (fun _ => trivial) (by omega) (by omega) (by omega) (by decide +kernel)
  have s6 : MiniStateOk _ _ _ _ _ _ _ _ := ji_readBE (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (fp := fp) (vs := vs) (cs := cs) hCore hWw
    (l := sl5 cfg.M dataBits) (i := 5) (offE := mulE (cE 2) (vE 1)) (offv := 2 * djW cfg.M)
    (Δ := Δ0 + 5 * jD cfg.M) (Δ' := Δ0 + 6 * jD cfg.M) (by rw [sl5_len]; decide) (fun _ => rfl)
    (fun _ => ⟨bop_mul, lt_two_pow_W_of_le (by decide), trivial,
      (by change 2 * djW cfg.M < 2 ^ cfg.W; omega)⟩) (by omega) (by omega) (by omega)
    (by decide +kernel)
  have s7 : MiniStateOk _ _ _ _ _ _ _ _ := ji_readBE (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (fp := fp) (vs := vs) (cs := cs) hCore hWw
    (l := sl6 cfg.M dataBits) (i := 6) (offE := mulE (cE 3) (vE 1)) (offv := 3 * djW cfg.M)
    (Δ := Δ0 + 6 * jD cfg.M) (Δ' := Δ0 + 7 * jD cfg.M) (by rw [sl6_len]; decide) (fun _ => rfl)
    (fun _ => ⟨bop_mul, lt_two_pow_W_of_le (by decide), trivial,
      (by change 3 * djW cfg.M < 2 ^ cfg.W; omega)⟩) (by omega) (by omega) (by omega)
    (by decide +kernel)
  have s8 : MiniStateOk _ _ _ _ _ _ _ _ := ji_isPow2 (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (fp := fp) (vs := vs) (cs := cs) hCore
    (l := sl7 cfg.M dataBits) (i := 7) (j := 3) (v := djRd cfg.M dataBits 0)
    (Δ := Δ0 + 7 * jD cfg.M) (Δ' := Δ0 + 8 * jD cfg.M) (by rw [sl7_len]; decide) rfl (h2R 0)
    (by omega) (by omega)
  have s9 : MiniStateOk _ _ _ _ _ _ _ _ := ji_isPow2 (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (fp := fp) (vs := vs) (cs := cs) hCore
    (l := sl8 cfg.M dataBits) (i := 8) (j := 4) (v := djRd cfg.M dataBits (djW cfg.M))
    (Δ := Δ0 + 8 * jD cfg.M) (Δ' := Δ0 + 9 * jD cfg.M) (by rw [sl8_len]; decide) rfl (h2R _)
    (by omega) (by omega)
  have s10 : MiniStateOk _ _ _ _ _ _ _ _ := ji_isPow2 (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (fp := fp) (vs := vs) (cs := cs) hCore
    (l := sl9 cfg.M dataBits) (i := 9) (j := 5) (v := djRd cfg.M dataBits (2 * djW cfg.M))
    (Δ := Δ0 + 9 * jD cfg.M) (Δ' := Δ0 + 10 * jD cfg.M) (by rw [sl9_len]; decide) rfl (h2R _)
    (by omega) (by omega)
  intro code hext
  refine miniStateOk_mono (fun _ h => h) (fun _ h => h) ?_
    (miniStateOk_seq s1 (miniStateOk_seq s2 (miniStateOk_seq s3 (miniStateOk_seq s4
      (miniStateOk_seq s5 (miniStateOk_seq s6 (miniStateOk_seq s7 (miniStateOk_seq s8
        (miniStateOk_seq s9 (miniStateOk_seq s10 miniStateOk_nil)))))))))) hext
  have e1 : nE.timeCost ≤ 100 := by decide +kernel
  have e2 : wE.timeCost ≤ 100 := by decide +kernel
  have e3 : argsTimeCost (rdArgs (cE 0)) ≤ 100 := by decide +kernel
  have e4 : argsTimeCost (rdArgs (vE 1)) ≤ 100 := by decide +kernel
  have e5 : argsTimeCost (rdArgs (mulE (cE 2) (vE 1))) ≤ 100 := by decide +kernel
  have e6 : argsTimeCost (rdArgs (mulE (cE 3) (vE 1))) ≤ 100 := by decide +kernel
  unfold jT
  omega

/-! ### Header flags -/

/-- The eleven header factors (as computed by `setupB`). -/
def djFac (M : ℕ) (dataBits : ℕ → Bool) : List ℕ :=
  let n := M / 2
  let w := djW M
  let R := djRd M dataBits 0
  let A := djRd M dataBits w
  let u := djRd M dataBits (2 * w)
  let i := djRd M dataBits (3 * w)
  [1 - b2n (n < 64), 1 - b2n (n < 4 * w), b2n (isPow2Bool R = true), b2n (isPow2Bool A = true),
    b2n (isPow2Bool u = true), 1 - b2n (n < R), 1 - b2n (n < A), 1 - b2n (n < u),
    1 - b2n (u < 16), 1 - b2n (u / 16 < A), b2n (i < R)]

/-- Running product of the first `t` header factors. -/
def cAcc (M : ℕ) (dataBits : ℕ → Bool) (t : ℕ) : ℕ :=
  ((djFac M dataBits).take t).foldl (· * ·) 1

theorem djC_eq_cAcc (M : ℕ) (dataBits : ℕ → Bool) : djC M dataBits = cAcc M dataBits 11 := rfl

theorem foldl_mul_le_one : ∀ (l : List ℕ) (a : ℕ), (∀ x ∈ l, x ≤ 1) → a ≤ 1 →
    l.foldl (· * ·) a ≤ 1 := by
  intro l
  induction l with
  | nil => intro a _ ha; exact ha
  | cons x xs ih =>
    intro a hl ha
    exact ih (a * x) (fun y hy => hl y (List.mem_cons_of_mem _ hy))
      (le1_mul ha (hl x List.mem_cons_self))

theorem djFac_len (M : ℕ) (dataBits : ℕ → Bool) : (djFac M dataBits).length = 11 := rfl

theorem djFac_le (M : ℕ) (dataBits : ℕ → Bool) : ∀ x ∈ djFac M dataBits, x ≤ 1 := by
  intro x hx
  unfold djFac at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact one_sub_le_one _
  · rw [h]; exact one_sub_le_one _
  · rw [h]; exact b2n_le_one _
  · rw [h]; exact b2n_le_one _
  · rw [h]; exact b2n_le_one _
  · rw [h]; exact one_sub_le_one _
  · rw [h]; exact one_sub_le_one _
  · rw [h]; exact one_sub_le_one _
  · rw [h]; exact one_sub_le_one _
  · rw [h]; exact one_sub_le_one _
  · rw [h]; exact b2n_le_one _

theorem cAcc_le_one (M : ℕ) (dataBits : ℕ → Bool) (t : ℕ) : cAcc M dataBits t ≤ 1 :=
  foldl_mul_le_one _ _ (fun x hx => djFac_le M dataBits x (List.mem_of_mem_take hx)) le_rfl

theorem djFac_getD_le (M : ℕ) (dataBits : ℕ → Bool) (t : ℕ) (ht : t < 11) :
    (djFac M dataBits).getD t 0 ≤ 1 := by
  have hlen : t < (djFac M dataBits).length := by rw [djFac_len]; exact ht
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
  exact djFac_le M dataBits _ (List.getElem_mem hlen)

theorem cAcc_succ (M : ℕ) (dataBits : ℕ → Bool) (t : ℕ) (ht : t < 11) :
    cAcc M dataBits (t + 1) = cAcc M dataBits t * (djFac M dataBits).getD t 0 := by
  have hlen : t < (djFac M dataBits).length := by rw [djFac_len]; exact ht
  unfold cAcc
  rw [List.take_add_one, List.foldl_append, List.getElem?_eq_getElem hlen,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
  rfl

def slc (M : ℕ) (dataBits : ℕ → Bool) (t : ℕ) : List ℕ :=
  (sl10 M dataBits).set 10 (cAcc M dataBits t)

theorem slc_len (M : ℕ) (dataBits : ℕ → Bool) (t : ℕ) : (slc M dataBits t).length = 28 := by
  simp [slc, sl10_len]

/-- One header-flag multiplication step. -/
theorem ji_flag {t : ℕ} {F : JE} {Δ Δ' : ℕ}
    (hmc : F.memCost ≤ 300) (hB : s0.mem.length + Δ + 414 ≤ cfg.maxMem) (hΔ : Δ + 410 ≤ Δ')
    (ht : t < 11) (hS : ∀ mem, F.safe cfg witBits mem (envL (slc cfg.M dataBits t)))
    (hfv : ∀ mem, F.eval cfg witBits mem (envL (slc cfg.M dataBits t)) =
      (djFac cfg.M dataBits).getD t 0) :
    MiniStateOk lib (setB 10 (mulE (vE 10) F)) cfg dataBits witBits
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs
        (fun env _ => env = envL (slc cfg.M dataBits t)) Δ)
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs
        (fun env _ => env = envL (slc cfg.M dataBits (t + 1))) Δ')
      ((mulE (vE 10) F).timeCost + 5) := by
  have hmc' : (mulE (vE 10) F).memCost ≤ 400 := by
    change 8 + F.memCost + 2 ≤ 400; omega
  intro code hext
  refine ji_setL (l := slc cfg.M dataBits t) (l' := slc cfg.M dataBits (t + 1)) (i := 10)
    (e := mulE (vE 10) F) (by rw [slc_len]; decide) hmc' hB hΔ
    (fun mem => ?_) (fun mem => ?_) hext
  · have hF := djFac_getD_le cfg.M dataBits t ht
    rw [← hfv mem] at hF
    exact ⟨bop_mul, trivial, hS mem,
      lt_of_le_of_lt (le1_mul (cAcc_le_one _ _ _) hF) (lt_two_pow_W_of_le (by decide))⟩
  · change (slc cfg.M dataBits t).set 10
      (cAcc cfg.M dataBits t * F.eval cfg witBits mem (envL (slc cfg.M dataBits t))) = _
    rw [hfv mem, ← cAcc_succ _ _ _ ht]
    unfold slc
    rw [List.set_set]

example (M : ℕ) (db : ℕ → Bool) (cfg : MiniCfg) (wb : ℕ → Bool) (mem : List ℕ) :
    (vE 7).eval cfg wb mem (envL (slc M db 2)) = (djFac M db).getD 2 0 := rfl

theorem setupB1_ok (hWid : JobsWidthOk cfg) {Δ0 : ℕ}
    (hBud : s0.mem.length + Δ0 + 3 * jD cfg.M + 40 ≤ cfg.maxMem) :
    MiniStateOk lib setupB1 cfg dataBits witBits
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs
        (fun env _ => env = envL (sl10 cfg.M dataBits)) Δ0)
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs
        (fun env _ => env = envL (slc cfg.M dataBits 2)) (Δ0 + 3 * jD cfg.M))
      (3 * jT cfg.M) := by
  have hD0 : 1000 ≤ jD cfg.M := by unfold jD; omega
  have hT0 : 1000 ≤ jT cfg.M := by unfold jT; omega
  have h64 : 64 < 2 ^ cfg.W := small_lt_W hWid.2.1 (by decide)
  have h4w : 4 * djW cfg.M + 1 < 2 ^ cfg.W := mul_djW_lt hWid.1
  have l1 : 1 < 2 ^ cfg.W := lt_two_pow_W_of_le (by decide)
  have l4 : 4 < 2 ^ cfg.W := lt_two_pow_W_of_le (by decide)
  have l16 : 16 < 2 ^ cfg.W := lt_two_pow_W_of_le (by decide)
  have f0 : MiniStateOk _ _ _ _ _ _ _ _ := ji_setL (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (l := sl10 cfg.M dataBits) (l' := slc cfg.M dataBits 0) (i := 10) (e := cE 1) (Δ := Δ0)
    (Δ' := Δ0 + 1 * jD cfg.M) (by rw [sl10_len]; decide) (by decide +kernel) (by omega)
    (by omega) (fun _ => l1) (fun _ => rfl)
  have f1 : MiniStateOk _ _ _ _ _ _ _ _ := ji_flag (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (t := 0) (F := leE (cE 64) (vE 0)) (Δ := Δ0 + 1 * jD cfg.M) (Δ' := Δ0 + 2 * jD cfg.M)
    (by decide +kernel) (by omega) (by omega) (by decide)
    (fun _ => ⟨bop_sub, l1, ⟨bop_lt, trivial, h64, trivial⟩, trivial⟩)
    (fun _ => rfl)
  have f2 : MiniStateOk _ _ _ _ _ _ _ _ := ji_flag (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (t := 1) (F := leE (mulE (cE 4) (vE 1)) (vE 0)) (Δ := Δ0 + 2 * jD cfg.M)
    (Δ' := Δ0 + 3 * jD cfg.M) (by decide +kernel) (by omega) (by omega) (by decide)
    (fun _ => ⟨bop_sub, l1, ⟨bop_lt, trivial, ⟨bop_mul, l4, trivial,
      (by change 4 * djW cfg.M < 2 ^ cfg.W; omega)⟩, trivial⟩, trivial⟩)
    (fun _ => rfl)
  intro code hext
  refine miniStateOk_mono (fun _ h => h) (fun _ h => h) ?_
    (miniStateOk_seq f0 (miniStateOk_seq f1 (miniStateOk_seq f2
      miniStateOk_nil))) hext
  have e : ((cE 1)).timeCost + 5
      + (((mulE (vE 10) (leE (cE 64) (vE 0)))).timeCost + 5
      + (((mulE (vE 10) (leE (mulE (cE 4) (vE 1)) (vE 0)))).timeCost + 5 + 0)) ≤ 1000 := by
    decide +kernel
  omega

theorem setupB2_ok (hWid : JobsWidthOk cfg) {Δ0 : ℕ}
    (hBud : s0.mem.length + Δ0 + 3 * jD cfg.M + 40 ≤ cfg.maxMem) :
    MiniStateOk lib setupB2 cfg dataBits witBits
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs
        (fun env _ => env = envL (slc cfg.M dataBits 2)) Δ0)
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs
        (fun env _ => env = envL (slc cfg.M dataBits 5)) (Δ0 + 3 * jD cfg.M))
      (3 * jT cfg.M) := by
  have hD0 : 1000 ≤ jD cfg.M := by unfold jD; omega
  have hT0 : 1000 ≤ jT cfg.M := by unfold jT; omega
  have h64 : 64 < 2 ^ cfg.W := small_lt_W hWid.2.1 (by decide)
  have h4w : 4 * djW cfg.M + 1 < 2 ^ cfg.W := mul_djW_lt hWid.1
  have l1 : 1 < 2 ^ cfg.W := lt_two_pow_W_of_le (by decide)
  have l4 : 4 < 2 ^ cfg.W := lt_two_pow_W_of_le (by decide)
  have l16 : 16 < 2 ^ cfg.W := lt_two_pow_W_of_le (by decide)
  have f3 : MiniStateOk _ _ _ _ _ _ _ _ := ji_flag (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (t := 2) (F := vE 7) (Δ := Δ0) (Δ' := Δ0 + 1 * jD cfg.M)
    (by decide +kernel) (by omega) (by omega) (by decide) (fun _ => trivial) (fun _ => rfl)
  have f4 : MiniStateOk _ _ _ _ _ _ _ _ := ji_flag (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (t := 3) (F := vE 8) (Δ := Δ0 + 1 * jD cfg.M) (Δ' := Δ0 + 2 * jD cfg.M)
    (by decide +kernel) (by omega) (by omega) (by decide) (fun _ => trivial) (fun _ => rfl)
  have f5 : MiniStateOk _ _ _ _ _ _ _ _ := ji_flag (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (t := 4) (F := vE 9) (Δ := Δ0 + 2 * jD cfg.M) (Δ' := Δ0 + 3 * jD cfg.M)
    (by decide +kernel) (by omega) (by omega) (by decide) (fun _ => trivial) (fun _ => rfl)
  intro code hext
  refine miniStateOk_mono (fun _ h => h) (fun _ h => h) ?_
    (miniStateOk_seq f3 (miniStateOk_seq f4 (miniStateOk_seq f5
      miniStateOk_nil))) hext
  have e : ((mulE (vE 10) (vE 7))).timeCost + 5
      + (((mulE (vE 10) (vE 8))).timeCost + 5
      + (((mulE (vE 10) (vE 9))).timeCost + 5 + 0)) ≤ 1000 := by
    decide +kernel
  omega

theorem setupB3_ok (hWid : JobsWidthOk cfg) {Δ0 : ℕ}
    (hBud : s0.mem.length + Δ0 + 3 * jD cfg.M + 40 ≤ cfg.maxMem) :
    MiniStateOk lib setupB3 cfg dataBits witBits
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs
        (fun env _ => env = envL (slc cfg.M dataBits 5)) Δ0)
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs
        (fun env _ => env = envL (slc cfg.M dataBits 8)) (Δ0 + 3 * jD cfg.M))
      (3 * jT cfg.M) := by
  have hD0 : 1000 ≤ jD cfg.M := by unfold jD; omega
  have hT0 : 1000 ≤ jT cfg.M := by unfold jT; omega
  have h64 : 64 < 2 ^ cfg.W := small_lt_W hWid.2.1 (by decide)
  have h4w : 4 * djW cfg.M + 1 < 2 ^ cfg.W := mul_djW_lt hWid.1
  have l1 : 1 < 2 ^ cfg.W := lt_two_pow_W_of_le (by decide)
  have l4 : 4 < 2 ^ cfg.W := lt_two_pow_W_of_le (by decide)
  have l16 : 16 < 2 ^ cfg.W := lt_two_pow_W_of_le (by decide)
  have f6 : MiniStateOk _ _ _ _ _ _ _ _ := ji_flag (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (t := 5) (F := leE (vE 3) (vE 0)) (Δ := Δ0) (Δ' := Δ0 + 1 * jD cfg.M)
    (by decide +kernel) (by omega) (by omega) (by decide)
    (fun _ => ⟨bop_sub, l1, ⟨bop_lt, trivial, trivial, trivial⟩, trivial⟩)
    (fun _ => rfl)
  have f7 : MiniStateOk _ _ _ _ _ _ _ _ := ji_flag (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (t := 6) (F := leE (vE 4) (vE 0)) (Δ := Δ0 + 1 * jD cfg.M) (Δ' := Δ0 + 2 * jD cfg.M)
    (by decide +kernel) (by omega) (by omega) (by decide)
    (fun _ => ⟨bop_sub, l1, ⟨bop_lt, trivial, trivial, trivial⟩, trivial⟩)
    (fun _ => rfl)
  have f8 : MiniStateOk _ _ _ _ _ _ _ _ := ji_flag (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (t := 7) (F := leE (vE 5) (vE 0)) (Δ := Δ0 + 2 * jD cfg.M) (Δ' := Δ0 + 3 * jD cfg.M)
    (by decide +kernel) (by omega) (by omega) (by decide)
    (fun _ => ⟨bop_sub, l1, ⟨bop_lt, trivial, trivial, trivial⟩, trivial⟩)
    (fun _ => rfl)
  intro code hext
  refine miniStateOk_mono (fun _ h => h) (fun _ h => h) ?_
    (miniStateOk_seq f6 (miniStateOk_seq f7 (miniStateOk_seq f8
      miniStateOk_nil))) hext
  have e : ((mulE (vE 10) (leE (vE 3) (vE 0)))).timeCost + 5
      + (((mulE (vE 10) (leE (vE 4) (vE 0)))).timeCost + 5
      + (((mulE (vE 10) (leE (vE 5) (vE 0)))).timeCost + 5 + 0)) ≤ 1000 := by
    decide +kernel
  omega

theorem setupB4_ok (hWid : JobsWidthOk cfg) {Δ0 : ℕ}
    (hBud : s0.mem.length + Δ0 + 3 * jD cfg.M + 40 ≤ cfg.maxMem) :
    MiniStateOk lib setupB4 cfg dataBits witBits
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs
        (fun env _ => env = envL (slc cfg.M dataBits 8)) Δ0)
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs
        (fun env _ => env = envL (slc cfg.M dataBits 11)) (Δ0 + 3 * jD cfg.M))
      (3 * jT cfg.M) := by
  have hD0 : 1000 ≤ jD cfg.M := by unfold jD; omega
  have hT0 : 1000 ≤ jT cfg.M := by unfold jT; omega
  have h64 : 64 < 2 ^ cfg.W := small_lt_W hWid.2.1 (by decide)
  have h4w : 4 * djW cfg.M + 1 < 2 ^ cfg.W := mul_djW_lt hWid.1
  have l1 : 1 < 2 ^ cfg.W := lt_two_pow_W_of_le (by decide)
  have l4 : 4 < 2 ^ cfg.W := lt_two_pow_W_of_le (by decide)
  have l16 : 16 < 2 ^ cfg.W := lt_two_pow_W_of_le (by decide)
  have f9 : MiniStateOk _ _ _ _ _ _ _ _ := ji_flag (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (t := 8) (F := leE (cE 16) (vE 5)) (Δ := Δ0) (Δ' := Δ0 + 1 * jD cfg.M)
    (by decide +kernel) (by omega) (by omega) (by decide)
    (fun _ => ⟨bop_sub, l1, ⟨bop_lt, trivial, l16, trivial⟩, trivial⟩)
    (fun _ => rfl)
  have f10 : MiniStateOk _ _ _ _ _ _ _ _ := ji_flag (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (t := 9) (F := leE (vE 4) (divE (vE 5) (cE 16))) (Δ := Δ0 + 1 * jD cfg.M)
    (Δ' := Δ0 + 2 * jD cfg.M) (by decide +kernel) (by omega) (by omega) (by decide)
    (fun _ => ⟨bop_sub, l1, ⟨bop_lt, ⟨bop_div, trivial, l16, trivial⟩, trivial, trivial⟩,
      trivial⟩)
    (fun _ => rfl)
  have f11 : MiniStateOk _ _ _ _ _ _ _ _ := ji_flag (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (t := 10) (F := ltE (vE 6) (vE 3)) (Δ := Δ0 + 2 * jD cfg.M) (Δ' := Δ0 + 3 * jD cfg.M)
    (by decide +kernel) (by omega) (by omega) (by decide)
    (fun _ => ⟨bop_lt, trivial, trivial, trivial⟩) (fun _ => rfl)
  intro code hext
  refine miniStateOk_mono (fun _ h => h) (fun _ h => h) ?_
    (miniStateOk_seq f9 (miniStateOk_seq f10 (miniStateOk_seq f11
      miniStateOk_nil))) hext
  have e : ((mulE (vE 10) (leE (cE 16) (vE 5)))).timeCost + 5
      + (((mulE (vE 10) (leE (vE 4) (divE (vE 5) (cE 16))))).timeCost + 5
      + (((mulE (vE 10) (ltE (vE 6) (vE 3)))).timeCost + 5 + 0)) ≤ 1000 := by
    decide +kernel
  omega

/-! ### Named local-variable records -/

/-- Values of the 28 locals. -/
structure JS where
  n : ℕ
  w : ℕ
  k : ℕ
  R : ℕ
  A : ℕ
  u : ℕ
  i : ℕ
  pR : ℕ
  pA : ℕ
  pU : ℕ
  c : ℕ
  L : ℕ
  L4 : ℕ
  rwd : ℕ
  hdr : ℕ
  u16 : ℕ
  tot : ℕ
  ptr : ℕ
  pos : ℕ
  cnt : ℕ
  fuel : ℕ
  go : ℕ
  q : ℕ
  b : ℕ
  t : ℕ
  acc : ℕ
  j : ℕ
  base : ℕ

def JS.toL (S : JS) : List ℕ :=
  [S.n, S.w, S.k, S.R, S.A, S.u, S.i, S.pR, S.pA, S.pU, S.c, S.L, S.L4, S.rwd, S.hdr, S.u16,
    S.tot, S.ptr, S.pos, S.cnt, S.fuel, S.go, S.q, S.b, S.t, S.acc, S.j, S.base]

theorem JS.toL_len (S : JS) : S.toL.length = 28 := rfl

/-- `setVar` between two record environments. -/
theorem ji_setS {S S' : JS} {i : Fin 28} {e : JE} {Δ Δ' : ℕ}
    (hmc : e.memCost ≤ 400) (hB : s0.mem.length + Δ + 414 ≤ cfg.maxMem) (hΔ : Δ + 410 ≤ Δ')
    (hS : ∀ mem, e.safe cfg witBits mem (envL S.toL))
    (hv : ∀ mem, S.toL.set i.1 (e.eval cfg witBits mem (envL S.toL)) = S'.toL) :
    MiniStateOk lib (setB i e) cfg dataBits witBits
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs (fun env _ => env = envL S.toL) Δ)
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs (fun env _ => env = envL S'.toL) Δ')
      (e.timeCost + 5) :=
  ji_setL (by rw [JS.toL_len]; exact i.2) hmc hB hΔ hS hv

/-- Locals after the header flag. -/
def jS0 (M : ℕ) (db : ℕ → Bool) : JS :=
  { n := M / 2, w := djW M, k := natRoot200 M, R := djRd M db 0, A := djRd M db (djW M),
    u := djRd M db (2 * djW M), i := djRd M db (3 * djW M),
    pR := b2n (isPow2Bool (djRd M db 0) = true),
    pA := b2n (isPow2Bool (djRd M db (djW M)) = true),
    pU := b2n (isPow2Bool (djRd M db (2 * djW M)) = true), c := djC M db, L := 0, L4 := 0,
    rwd := 0, hdr := 0, u16 := 0, tot := 0, ptr := 0, pos := 0, cnt := 0, fuel := 0, go := 0,
    q := 0, b := 0, t := 0, acc := 0, j := 0, base := 0 }

theorem slc11_eq (M : ℕ) (db : ℕ → Bool) : slc M db 11 = (jS0 M db).toL := rfl

def jC1 (M : ℕ) (db : ℕ → Bool) : JS := { jS0 M db with R := (djVals M db).R }
def jC2 (M : ℕ) (db : ℕ → Bool) : JS := { jC1 M db with A := (djVals M db).A }
def jC3 (M : ℕ) (db : ℕ → Bool) : JS := { jC2 M db with u := (djVals M db).u }
def jC4 (M : ℕ) (db : ℕ → Bool) : JS := { jC3 M db with L := (djVals M db).L }
def jC5 (M : ℕ) (db : ℕ → Bool) : JS := { jC4 M db with L4 := 4 * (djVals M db).L }
def jC6 (M : ℕ) (db : ℕ → Bool) : JS := { jC5 M db with rwd := (djVals M db).rw }
def jC7 (M : ℕ) (db : ℕ → Bool) : JS := { jC6 M db with hdr := (djVals M db).hdr }
def jC8 (M : ℕ) (db : ℕ → Bool) : JS :=
  { jC7 M db with c := djC M db * (1 - b2n ((djVals M db).L < 1)) }
def jC9 (M : ℕ) (db : ℕ → Bool) : JS := { jC8 M db with c := (djVals M db).ok }
def jC10 (M : ℕ) (db : ℕ → Bool) : JS := { jC9 M db with u := (djVals M db).u * (djVals M db).ok }
def jC11 (M : ℕ) (db : ℕ → Bool) : JS :=
  { jC10 M db with L4 := 4 * (djVals M db).L * (djVals M db).ok }
def jC12 (M : ℕ) (db : ℕ → Bool) : JS :=
  { jC11 M db with rwd := (djVals M db).rw * (djVals M db).ok }
def jC13 (M : ℕ) (db : ℕ → Bool) : JS :=
  { jC12 M db with hdr := (djVals M db).hdr * (djVals M db).ok }
def jC14 (M : ℕ) (db : ℕ → Bool) : JS := { jC13 M db with u16 := (djVals M db).tot }
def jC15 (M : ℕ) (db : ℕ → Bool) : JS := { jC14 M db with tot := (djVals M db).tot }

theorem setupC1_ok (hWid : JobsWidthOk cfg) {Δ0 : ℕ}
    (hBud : s0.mem.length + Δ0 + 3 * jD cfg.M + 40 ≤ cfg.maxMem) :
    MiniStateOk lib setupC1 cfg dataBits witBits
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs
        (fun env _ => env = envL (jS0 cfg.M dataBits).toL) Δ0)
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs
        (fun env _ => env = envL (jC3 cfg.M dataBits).toL) (Δ0 + 3 * jD cfg.M))
      (3 * jT cfg.M) := by
  have hD0 : 1000 ≤ jD cfg.M := by unfold jD; omega
  have hT0 : 1000 ≤ jT cfg.M := by unfold jT; omega
  have hw2 : 2 ^ djW cfg.M < 2 ^ cfg.W :=
    lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (by omega))
      (two_pow_djW_lt hWid.1 1 (by decide))
  have hc1 := djC_le_one cfg.M dataBits
  have r1 : MiniStateOk _ _ _ _ _ _ _ _ := ji_setS (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (S := jS0 cfg.M dataBits) (S' := jC1 cfg.M dataBits)
    (i := 3) (e := mulE (vE 3) (vE 10)) (Δ := Δ0) (Δ' := Δ0 + 1 * jD cfg.M)
    (by decide +kernel) (by omega) (by omega)
    (fun _ => ⟨bop_mul, trivial, trivial,
      lt_of_le_of_lt (mul_le_self_of_le1 hc1) (lt_trans (djRd_lt _ _ _) hw2)⟩) (fun _ => rfl)
  have r2 : MiniStateOk _ _ _ _ _ _ _ _ := ji_setS (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (S := jC1 cfg.M dataBits) (S' := jC2 cfg.M dataBits)
    (i := 4) (e := mulE (vE 4) (vE 10)) (Δ := Δ0 + 1 * jD cfg.M) (Δ' := Δ0 + 2 * jD cfg.M)
    (by decide +kernel) (by omega) (by omega)
    (fun _ => ⟨bop_mul, trivial, trivial,
      lt_of_le_of_lt (mul_le_self_of_le1 hc1) (lt_trans (djRd_lt _ _ _) hw2)⟩) (fun _ => rfl)
  have r3 : MiniStateOk _ _ _ _ _ _ _ _ := ji_setS (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (S := jC2 cfg.M dataBits) (S' := jC3 cfg.M dataBits)
    (i := 5) (e := mulE (vE 5) (vE 10)) (Δ := Δ0 + 2 * jD cfg.M) (Δ' := Δ0 + 3 * jD cfg.M)
    (by decide +kernel) (by omega) (by omega)
    (fun _ => ⟨bop_mul, trivial, trivial,
      lt_of_le_of_lt (mul_le_self_of_le1 hc1) (lt_trans (djRd_lt _ _ _) hw2)⟩) (fun _ => rfl)
  intro code hext
  refine miniStateOk_mono (fun _ h => h) (fun _ h => h) ?_
    (miniStateOk_seq r1 (miniStateOk_seq r2 (miniStateOk_seq r3 miniStateOk_nil))) hext
  have e : (mulE (vE 3) (vE 10)).timeCost + 5 + ((mulE (vE 4) (vE 10)).timeCost + 5 +
      ((mulE (vE 5) (vE 10)).timeCost + 5 + 0)) ≤ 1000 := by decide +kernel
  omega

theorem setupC2_ok (hWid : JobsWidthOk cfg) {Δ0 : ℕ}
    (hBud : s0.mem.length + Δ0 + 3 * jD cfg.M + 40 ≤ cfg.maxMem) :
    MiniStateOk lib setupC2 cfg dataBits witBits
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs
        (fun env _ => env = envL (jC3 cfg.M dataBits).toL) Δ0)
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs
        (fun env _ => env = envL (jC6 cfg.M dataBits).toL) (Δ0 + 3 * jD cfg.M))
      (3 * jT cfg.M) := by
  have hD0 : 1000 ≤ jD cfg.M := by unfold jD; omega
  have hT0 : 1000 ≤ jT cfg.M := by unfold jT; omega
  have hP := hWid.2.1
  have hL := djVals_L_le cfg.M dataBits
  have hcl := djVals_clamp cfg.M dataBits
  have hok := djVals_ok_le cfg.M dataBits
  have l1 : 1 < 2 ^ cfg.W := lt_two_pow_W_of_le (by decide)
  have l2 : 2 < 2 ^ cfg.W := lt_two_pow_W_of_le (by decide)
  have l4 : 4 < 2 ^ cfg.W := lt_two_pow_W_of_le (by decide)
  have l5 : 5 < 2 ^ cfg.W := lt_two_pow_W_of_le (by decide)
  have l16 : 16 < 2 ^ cfg.W := lt_two_pow_W_of_le (by decide)
  have l31 : 31 < 2 ^ cfg.W := lt_two_pow_W_of_le (by decide)
  have hL1 : (djVals cfg.M dataBits).L + 1 ≤ 2 * (cfg.M + 2) ^ 1 := by rw [Nat.pow_one]; omega
  have hLL : (djVals cfg.M dataBits).L * ((djVals cfg.M dataBits).L + 1) ≤
      (1 * 2) * (cfg.M + 2) ^ (1 + 1) :=
    pmul (pB1 hL) hL1
  have h5 : 5 * ((djVals cfg.M dataBits).L * ((djVals cfg.M dataBits).L + 1) / 2) ≤
      (5 * (1 * 2)) * (cfg.M + 2) ^ (0 + (1 + 1)) :=
    le_trans (Nat.mul_le_mul_left 5 (Nat.div_le_self _ _)) (pmul (pconst 5 _) hLL)
  have r1 : MiniStateOk _ _ _ _ _ _ _ _ := ji_setS (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (S := jC3 cfg.M dataBits) (S' := jC4 cfg.M dataBits) (i := 11) (e := lE)
    (Δ := Δ0) (Δ' := Δ0 + 1 * jD cfg.M) (by decide +kernel) (by omega) (by omega)
    (fun _ => ⟨bop_add, trivial, trivial, lt_of_le_of_lt hL cfg.hMW⟩) (fun _ => rfl)
  have r2 : MiniStateOk _ _ _ _ _ _ _ _ := ji_setS (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (S := jC4 cfg.M dataBits) (S' := jC5 cfg.M dataBits) (i := 12) (e := mulE (cE 4) (vE 11))
    (Δ := Δ0 + 1 * jD cfg.M) (Δ' := Δ0 + 2 * jD cfg.M) (by decide +kernel) (by omega) (by omega)
    (fun _ => ⟨bop_mul, l4, trivial,
      pW hP (pmul (pconst 4 _) (pB1 hL)) (by norm_num) (by norm_num)⟩) (fun _ => rfl)
  have r3 : MiniStateOk _ _ _ _ _ _ _ _ := ji_setS (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (S := jC5 cfg.M dataBits) (S' := jC6 cfg.M dataBits) (i := 13) (e := rwE)
    (Δ := Δ0 + 2 * jD cfg.M) (Δ' := Δ0 + 3 * jD cfg.M) (by decide +kernel) (by omega) (by omega)
    (fun _ => ⟨bop_add, l31, ⟨bop_mul, l5, ⟨bop_div, ⟨bop_mul, trivial, ⟨bop_add, trivial, l1,
      pW hP hL1 (by norm_num) (by norm_num)⟩, pW hP hLL (by norm_num) (by norm_num)⟩, l2, trivial⟩,
      pW hP h5 (by norm_num) (by norm_num)⟩,
      pW hP (djVals_rw_le cfg.M dataBits) (by norm_num) (by norm_num)⟩) (fun _ => rfl)
  intro code hext
  refine miniStateOk_mono (fun _ h => h) (fun _ h => h) ?_
    (miniStateOk_seq r1 (miniStateOk_seq r2 (miniStateOk_seq r3 miniStateOk_nil))) hext
  have e : (lE).timeCost + 5 +
      ((mulE (cE 4) (vE 11)).timeCost + 5 +
      ((rwE).timeCost + 5 + 0)) ≤ 1000 := by
    decide +kernel
  omega

theorem setupC3_ok (hWid : JobsWidthOk cfg) {Δ0 : ℕ}
    (hBud : s0.mem.length + Δ0 + 3 * jD cfg.M + 40 ≤ cfg.maxMem) :
    MiniStateOk lib setupC3 cfg dataBits witBits
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs
        (fun env _ => env = envL (jC6 cfg.M dataBits).toL) Δ0)
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs
        (fun env _ => env = envL (jC9 cfg.M dataBits).toL) (Δ0 + 3 * jD cfg.M))
      (3 * jT cfg.M) := by
  have hD0 : 1000 ≤ jD cfg.M := by unfold jD; omega
  have hT0 : 1000 ≤ jT cfg.M := by unfold jT; omega
  have hP := hWid.2.1
  have hL := djVals_L_le cfg.M dataBits
  have hcl := djVals_clamp cfg.M dataBits
  have hok := djVals_ok_le cfg.M dataBits
  have l1 : 1 < 2 ^ cfg.W := lt_two_pow_W_of_le (by decide)
  have l2 : 2 < 2 ^ cfg.W := lt_two_pow_W_of_le (by decide)
  have l4 : 4 < 2 ^ cfg.W := lt_two_pow_W_of_le (by decide)
  have l5 : 5 < 2 ^ cfg.W := lt_two_pow_W_of_le (by decide)
  have l16 : 16 < 2 ^ cfg.W := lt_two_pow_W_of_le (by decide)
  have l31 : 31 < 2 ^ cfg.W := lt_two_pow_W_of_le (by decide)
  have h4A : 4 + (djVals cfg.M dataBits).A < 2 ^ cfg.W := by have := cfg.hMW; omega
  have bL4 : 4 * (djVals cfg.M dataBits).L ≤ (4 * 1) * (cfg.M + 2) ^ (0 + 1) :=
    pmul (pconst 4 _) (pB1 hL)
  have t1 := pmul bL4 (pB1 (le_trans hcl.2.2 (Nat.div_le_self _ _)))
  have t2 := pmul t1 (djVals_rw_le cfg.M dataBits)
  have t3 := pmul t2 (djW_le_B cfg.M)
  have t4 := padd (pup (Nat.le_add_left 1 (cfg.M + 1)) (djVals_hdr_le cfg.M dataBits)
    (show 2 ≤ 0 + 1 + 1 + 2 + 1 by norm_num)) t3
  have r1 : MiniStateOk _ _ _ _ _ _ _ _ := ji_setS (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (S := jC6 cfg.M dataBits) (S' := jC7 cfg.M dataBits) (i := 14) (e := hdrE)
    (Δ := Δ0) (Δ' := Δ0 + 1 * jD cfg.M) (by decide +kernel) (by omega) (by omega)
    (fun _ => ⟨bop_mul, ⟨bop_add, l4, trivial, h4A⟩, trivial,
      pW hP (djVals_hdr_le cfg.M dataBits) (by norm_num) (by norm_num)⟩) (fun _ => rfl)
  have r2 : MiniStateOk _ _ _ _ _ _ _ _ := ji_setS (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (S := jC7 cfg.M dataBits) (S' := jC8 cfg.M dataBits)
    (i := 10) (e := mulE (vE 10) (leE (cE 1) (vE 11)))
    (Δ := Δ0 + 1 * jD cfg.M) (Δ' := Δ0 + 2 * jD cfg.M) (by decide +kernel) (by omega) (by omega)
    (fun _ => ⟨bop_mul, trivial, ⟨bop_sub, l1, ⟨bop_lt, trivial, l1, trivial⟩, trivial⟩,
      lt_of_le_of_lt (le1_mul (djC_le_one _ _) (one_sub_le_one _)) l1⟩) (fun _ => rfl)
  have r3 : MiniStateOk _ _ _ _ _ _ _ _ := ji_setS (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (S := jC8 cfg.M dataBits) (S' := jC9 cfg.M dataBits)
    (i := 10) (e := mulE (vE 10) (leE traceE (vE 0)))
    (Δ := Δ0 + 2 * jD cfg.M) (Δ' := Δ0 + 3 * jD cfg.M) (by decide +kernel) (by omega) (by omega)
    (fun _ => ⟨bop_mul, trivial, ⟨bop_sub, l1, ⟨bop_lt, trivial, ⟨bop_add, trivial,
      ⟨bop_mul, ⟨bop_mul, ⟨bop_mul, trivial, trivial, pW hP t1 (by norm_num) (by norm_num)⟩,
      trivial,
      pW hP t2 (by norm_num) (by norm_num)⟩, trivial, pW hP t3 (by norm_num) (by norm_num)⟩,
      pW hP t4 (by norm_num) (by norm_num)⟩, trivial⟩, trivial⟩,
      lt_of_le_of_lt (le1_mul (le1_mul (djC_le_one _ _) (one_sub_le_one _))
        (one_sub_le_one _)) l1⟩) (fun _ => rfl)
  intro code hext
  refine miniStateOk_mono (fun _ h => h) (fun _ h => h) ?_
    (miniStateOk_seq r1 (miniStateOk_seq r2 (miniStateOk_seq r3 miniStateOk_nil))) hext
  have e : (hdrE).timeCost + 5 +
      ((mulE (vE 10) (leE (cE 1) (vE 11))).timeCost + 5 +
      ((mulE (vE 10) (leE traceE (vE 0))).timeCost + 5 + 0)) ≤ 1000 := by
    decide +kernel
  omega

theorem setupC4_ok (hWid : JobsWidthOk cfg) {Δ0 : ℕ}
    (hBud : s0.mem.length + Δ0 + 3 * jD cfg.M + 40 ≤ cfg.maxMem) :
    MiniStateOk lib setupC4 cfg dataBits witBits
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs
        (fun env _ => env = envL (jC9 cfg.M dataBits).toL) Δ0)
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs
        (fun env _ => env = envL (jC12 cfg.M dataBits).toL) (Δ0 + 3 * jD cfg.M))
      (3 * jT cfg.M) := by
  have hD0 : 1000 ≤ jD cfg.M := by unfold jD; omega
  have hT0 : 1000 ≤ jT cfg.M := by unfold jT; omega
  have hP := hWid.2.1
  have hL := djVals_L_le cfg.M dataBits
  have hcl := djVals_clamp cfg.M dataBits
  have hok := djVals_ok_le cfg.M dataBits
  have l1 : 1 < 2 ^ cfg.W := lt_two_pow_W_of_le (by decide)
  have l2 : 2 < 2 ^ cfg.W := lt_two_pow_W_of_le (by decide)
  have l4 : 4 < 2 ^ cfg.W := lt_two_pow_W_of_le (by decide)
  have l5 : 5 < 2 ^ cfg.W := lt_two_pow_W_of_le (by decide)
  have l16 : 16 < 2 ^ cfg.W := lt_two_pow_W_of_le (by decide)
  have l31 : 31 < 2 ^ cfg.W := lt_two_pow_W_of_le (by decide)
  have r1 : MiniStateOk _ _ _ _ _ _ _ _ := ji_setS (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (S := jC9 cfg.M dataBits) (S' := jC10 cfg.M dataBits) (i := 5) (e := mulE (vE 5) (vE 10))
    (Δ := Δ0) (Δ' := Δ0 + 1 * jD cfg.M) (by decide +kernel) (by omega) (by omega)
    (fun _ => ⟨bop_mul, trivial, trivial, lt_of_le_of_lt (mul_le_self_of_le1 hok)
      (lt_of_le_of_lt (le_trans hcl.2.2 (Nat.div_le_self _ _)) cfg.hMW)⟩) (fun _ => rfl)
  have r2 : MiniStateOk _ _ _ _ _ _ _ _ := ji_setS (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (S := jC10 cfg.M dataBits) (S' := jC11 cfg.M dataBits) (i := 12) (e := mulE (vE 12) (vE 10))
    (Δ := Δ0 + 1 * jD cfg.M) (Δ' := Δ0 + 2 * jD cfg.M) (by decide +kernel) (by omega) (by omega)
    (fun _ => ⟨bop_mul, trivial, trivial, lt_of_le_of_lt (mul_le_self_of_le1 hok)
      (pW hP (pmul (pconst 4 _) (pB1 hL)) (by norm_num) (by norm_num))⟩) (fun _ => rfl)
  have r3 : MiniStateOk _ _ _ _ _ _ _ _ := ji_setS (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (S := jC11 cfg.M dataBits) (S' := jC12 cfg.M dataBits) (i := 13) (e := mulE (vE 13) (vE 10))
    (Δ := Δ0 + 2 * jD cfg.M) (Δ' := Δ0 + 3 * jD cfg.M) (by decide +kernel) (by omega) (by omega)
    (fun _ => ⟨bop_mul, trivial, trivial, lt_of_le_of_lt (mul_le_self_of_le1 hok)
      (pW hP (djVals_rw_le cfg.M dataBits) (by norm_num) (by norm_num))⟩) (fun _ => rfl)
  intro code hext
  refine miniStateOk_mono (fun _ h => h) (fun _ h => h) ?_
    (miniStateOk_seq r1 (miniStateOk_seq r2 (miniStateOk_seq r3 miniStateOk_nil))) hext
  have e : (mulE (vE 5) (vE 10)).timeCost + 5 +
      ((mulE (vE 12) (vE 10)).timeCost + 5 +
      ((mulE (vE 13) (vE 10)).timeCost + 5 + 0)) ≤ 1000 := by
    decide +kernel
  omega

theorem setupC5_ok (hWid : JobsWidthOk cfg) {Δ0 : ℕ}
    (hBud : s0.mem.length + Δ0 + 3 * jD cfg.M + 40 ≤ cfg.maxMem) :
    MiniStateOk lib setupC5 cfg dataBits witBits
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs
        (fun env _ => env = envL (jC12 cfg.M dataBits).toL) Δ0)
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs
        (fun env _ => env = envL (jC15 cfg.M dataBits).toL) (Δ0 + 3 * jD cfg.M))
      (3 * jT cfg.M) := by
  have hD0 : 1000 ≤ jD cfg.M := by unfold jD; omega
  have hT0 : 1000 ≤ jT cfg.M := by unfold jT; omega
  have hP := hWid.2.1
  have hL := djVals_L_le cfg.M dataBits
  have hcl := djVals_clamp cfg.M dataBits
  have hok := djVals_ok_le cfg.M dataBits
  have l1 : 1 < 2 ^ cfg.W := lt_two_pow_W_of_le (by decide)
  have l2 : 2 < 2 ^ cfg.W := lt_two_pow_W_of_le (by decide)
  have l4 : 4 < 2 ^ cfg.W := lt_two_pow_W_of_le (by decide)
  have l5 : 5 < 2 ^ cfg.W := lt_two_pow_W_of_le (by decide)
  have l16 : 16 < 2 ^ cfg.W := lt_two_pow_W_of_le (by decide)
  have l31 : 31 < 2 ^ cfg.W := lt_two_pow_W_of_le (by decide)
  have r1 : MiniStateOk _ _ _ _ _ _ _ _ := ji_setS (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (S := jC12 cfg.M dataBits) (S' := jC13 cfg.M dataBits) (i := 14) (e := mulE (vE 14) (vE 10))
    (Δ := Δ0) (Δ' := Δ0 + 1 * jD cfg.M) (by decide +kernel) (by omega) (by omega)
    (fun _ => ⟨bop_mul, trivial, trivial, lt_of_le_of_lt (mul_le_self_of_le1 hok)
      (pW hP (djVals_hdr_le cfg.M dataBits) (by norm_num) (by norm_num))⟩) (fun _ => rfl)
  have r2 : MiniStateOk _ _ _ _ _ _ _ _ := ji_setS (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (S := jC13 cfg.M dataBits) (S' := jC14 cfg.M dataBits) (i := 15) (e := divE (vE 5) (cE 16))
    (Δ := Δ0 + 1 * jD cfg.M) (Δ' := Δ0 + 2 * jD cfg.M) (by decide +kernel) (by omega) (by omega)
    (fun _ => ⟨bop_div, trivial, l16, trivial⟩) (fun _ => rfl)
  have r3 : MiniStateOk _ _ _ _ _ _ _ _ := ji_setS (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (S := jC14 cfg.M dataBits) (S' := jC15 cfg.M dataBits) (i := 16) (e := vE 15)
    (Δ := Δ0 + 2 * jD cfg.M) (Δ' := Δ0 + 3 * jD cfg.M) (by decide +kernel) (by omega) (by omega)
    (fun _ => trivial) (fun _ => rfl)
  intro code hext
  refine miniStateOk_mono (fun _ h => h) (fun _ h => h) ?_
    (miniStateOk_seq r1 (miniStateOk_seq r2 (miniStateOk_seq r3 miniStateOk_nil))) hext
  have e : (mulE (vE 14) (vE 10)).timeCost + 5 +
      ((divE (vE 5) (cE 16)).timeCost + 5 +
      ((vE 15).timeCost + 5 + 0)) ≤ 1000 := by
    decide +kernel
  omega

end Setup

section Loop

/-! ### Record-based rules and loop predicates -/

attribute [local irreducible] isPow2Bool djRd natRoot200

variable {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
  {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ}

/-- Local predicate given by a record predicate. -/
def JG (P : JS → List ℕ → Prop) : (Fin 28 → ℕ) → List ℕ → Prop :=
  fun env mem => ∃ S, env = envL S.toL ∧ P S mem

theorem ji_setJ {P P' : JS → List ℕ → Prop} {i : Fin 28} {e : JE} {Δ Δ' : ℕ}
    (upd : JS → ℕ → JS) (hupd : ∀ S v, S.toL.set i.1 v = (upd S v).toL)
    (hmc : e.memCost ≤ 400) (hB : s0.mem.length + Δ + 414 ≤ cfg.maxMem) (hΔ : Δ + 410 ≤ Δ')
    (hS : ∀ S s, P S s.mem →
      FrameInv cfg Mut dataBits witBits fp 28 s0 (envL S.toL) vs cs Δ s →
      e.safe cfg witBits s.mem (envL S.toL))
    (hG : ∀ S mem mem', P S mem → MemKeep cfg.M (fun a => fp ≤ a ∧ a < fp + 28) mem mem' →
      P' (upd S (e.eval cfg witBits mem (envL S.toL))) mem') :
    MiniStateOk lib (setB i e) cfg dataBits witBits
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs (JG P) Δ)
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs (JG P') Δ') (e.timeCost + 5) :=
  ji_setVar (by omega) (by omega)
    (fun env s ⟨S, h1, h2⟩ hf => by subst h1; exact hS S s h2 hf)
    (fun env mem mem' ⟨S, h1, h2⟩ hk => by
      subst h1
      refine ⟨upd S _, ?_, hG S mem mem' h2 hk⟩
      rw [envL_update _ _ _ (by rw [JS.toL_len]; exact i.2), hupd])

theorem ji_storeJ {P P' : JS → List ℕ → Prop} {addrE valE : JE} {Δ Δ' : ℕ}
    (hB : s0.mem.length + Δ + addrE.memCost + valE.memCost + 12 ≤ cfg.maxMem)
    (hΔ : Δ + addrE.memCost + valE.memCost ≤ Δ')
    (hS : ∀ S s, P S s.mem →
      FrameInv cfg Mut dataBits witBits fp 28 s0 (envL S.toL) vs cs Δ s →
      addrE.safe cfg witBits s.mem (envL S.toL) ∧ valE.safe cfg witBits s.mem (envL S.toL) ∧
      Mut (addrE.eval cfg witBits s.mem (envL S.toL)) ∧
      ¬ (fp ≤ addrE.eval cfg witBits s.mem (envL S.toL) ∧
        addrE.eval cfg witBits s.mem (envL S.toL) < fp + 28) ∧
      s0.mem.length ≤ addrE.eval cfg witBits s.mem (envL S.toL) ∧
      addrE.eval cfg witBits s.mem (envL S.toL) < s.mem.length)
    (hG : ∀ S mem mem', P S mem → mem.length ≤ mem'.length →
      (∀ idx, idx < mem.length → idx ≠ addrE.eval cfg witBits mem (envL S.toL) →
        idx ≠ cfg.M → mem'[idx]? = mem[idx]?) →
      mem'[addrE.eval cfg witBits mem (envL S.toL)]? =
        some (valE.eval cfg witBits mem (envL S.toL)) →
      P' S mem') :
    MiniStateOk lib (storeB addrE valE) cfg dataBits witBits
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs (JG P) Δ)
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs (JG P') Δ')
      (addrE.timeCost + valE.timeCost + 1) :=
  ji_store hB hΔ (fun env s ⟨S, h1, h2⟩ hf => by subst h1; exact hS S s h2 hf)
    (fun env mem mem' ⟨S, h1, h2⟩ hl hp hset => by
      subst h1; exact ⟨S, rfl, hG S mem mem' h2 hl hp hset⟩)

theorem ji_ifJ {P PT PE : JS → List ℕ → Prop} {Q : MiniState → Prop}
    {condE : JE} {Δ BThen BElse : ℕ} {bThen bElse : List MiniInstr}
    (hB : s0.mem.length + Δ + condE.memCost + 12 ≤ cfg.maxMem)
    (hS : ∀ S s, P S s.mem →
      FrameInv cfg Mut dataBits witBits fp 28 s0 (envL S.toL) vs cs Δ s →
      condE.safe cfg witBits s.mem (envL S.toL))
    (hT : ∀ S mem mem', P S mem → condE.eval cfg witBits mem (envL S.toL) = 0 →
      MemKeep cfg.M (fun _ => False) mem mem' → PT S mem')
    (hE : ∀ S mem mem', P S mem → condE.eval cfg witBits mem (envL S.toL) ≠ 0 →
      MemKeep cfg.M (fun _ => False) mem mem' → PE S mem')
    (hThen : MiniStateOk lib bThen cfg dataBits witBits
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs (JG PT) (Δ + condE.memCost)) Q BThen)
    (hElse : MiniStateOk lib bElse cfg dataBits witBits
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs (JG PE) (Δ + condE.memCost)) Q BElse)
    (hQSafe : ∀ s, Q s → cfg.minAddr ≤ s.mem.length ∧ s.mem.length + 4 ≤ cfg.maxMem)
    (hQPc : ∀ s p, Q s → Q { s with pc := p }) :
    MiniStateOk lib (ifB condE bThen bElse) cfg dataBits witBits
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs (JG P) Δ) Q
      (condE.timeCost + max BThen BElse + 2) :=
  ji_if hB (fun env s ⟨S, h1, h2⟩ hf => by subst h1; exact hS S s h2 hf)
    (fun env mem mem' ⟨S, h1, h2⟩ hc hk => by subst h1; exact ⟨S, rfl, hT S mem mem' h2 hc hk⟩)
    (fun env mem mem' ⟨S, h1, h2⟩ hc hk => by subst h1; exact ⟨S, rfl, hE S mem mem' h2 hc hk⟩)
    hThen hElse hQSafe hQPc

theorem ji_whileJ {Pi PB : ℕ → JS → List ℕ → Prop} {PPost : JS → List ℕ → Prop}
    {condE : JE} {bodyBlk : List MiniInstr} {Δ0 step BBody N : ℕ}
    (VarE : (Fin 28 → ℕ) → ℕ)
    (hB : s0.mem.length + Δ0 + N * step + condE.memCost + 12 ≤ cfg.maxMem)
    (hR : ∀ r S mem, Pi r S mem → r + VarE (envL S.toL) ≤ N)
    (hS : ∀ r S s, Pi r S s.mem →
      FrameInv cfg Mut dataBits witBits fp 28 s0 (envL S.toL) vs cs (Δ0 + r * step) s →
      condE.safe cfg witBits s.mem (envL S.toL))
    (hZ : ∀ r S mem mem', Pi r S mem → condE.eval cfg witBits mem (envL S.toL) = 0 →
      MemKeep cfg.M (fun _ => False) mem mem' → PPost S mem')
    (hNz : ∀ r S mem mem', Pi r S mem → condE.eval cfg witBits mem (envL S.toL) ≠ 0 →
      MemKeep cfg.M (fun _ => False) mem mem' → PB r S mem')
    (hPos : ∀ r S mem, PB r S mem → 0 < VarE (envL S.toL))
    (hBody : ∀ r v, MiniStateOk lib bodyBlk cfg dataBits witBits
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs
        (JG (fun S mem => PB r S mem ∧ VarE (envL S.toL) = v)) (Δ0 + r * step + condE.memCost))
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs
        (JG (fun S mem => Pi (r + 1) S mem ∧ VarE (envL S.toL) < v)) (Δ0 + (r + 1) * step))
      BBody) :
    MiniStateOk lib (whileB condE bodyBlk) cfg dataBits witBits
      (fun s => ∃ r, JI cfg Mut dataBits witBits fp 28 s0 vs cs (JG (Pi r)) (Δ0 + r * step) s)
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs (JG PPost) (Δ0 + N * step + condE.memCost))
      ((N + 1) * (condE.timeCost + BBody + 2)) :=
  ji_while (Gi := fun r => JG (Pi r)) (GB := fun r => JG (PB r)) (GPost := JG PPost) VarE hB
    (fun r env mem ⟨S, h1, h2⟩ => by subst h1; exact hR r S mem h2)
    (fun r env s ⟨S, h1, h2⟩ hf => by subst h1; exact hS r S s h2 hf)
    (fun r env mem mem' ⟨S, h1, h2⟩ hc hk => by subst h1; exact ⟨S, rfl, hZ r S mem mem' h2 hc hk⟩)
    (fun r env mem mem' ⟨S, h1, h2⟩ hc hk => by
      subst h1; exact ⟨S, rfl, hNz r S mem mem' h2 hc hk⟩)
    (fun r env mem ⟨S, h1, h2⟩ => by subst h1; exact hPos r S mem h2)
    (fun r v => by
      intro code hext off ms b rem hc hrel hlen hpc hp hcont
      obtain ⟨⟨env, ⟨S, h1, h2⟩, hf⟩, hv⟩ := hp
      have hre := miniFrameOk_readEnv_eq hf.1
      refine hBody r v hext hc hrel hlen hpc ⟨env, ⟨S, h1, h2, ?_⟩, hf⟩
        (fun ms' hpc' hq => ?_)
      · rw [← h1, ← hre]; exact hv
      · obtain ⟨env', ⟨S', h1', h2', h3'⟩, hf'⟩ := hq
        refine hcont ms' hpc' ⟨⟨env', ⟨S', h1', h2'⟩, hf'⟩, ?_⟩
        rw [miniFrameOk_readEnv_eq hf'.1, h1']; exact h3')

/-- The final job list. -/
def jobsAll (M : ℕ) (db : ℕ → Bool) : List (Fin (natRoot200 M) → Bool) :=
  extractJobStream (djW M) (natRoot200 M) (djObc M db) (djVals M db).tot 0
    ((djVals M db).tot + 1)

/-- Size of the output buffer. -/
def jnA (M : ℕ) (db : ℕ → Bool) : ℕ := 1 + ((djVals M db).tot + 1) * natRoot200 M

/-- Bit `b` of a job (`false` past `k`). -/
def jobBit {k : ℕ} (job : Fin k → Bool) (b : ℕ) : Bool := if h : b < k then job ⟨b, h⟩ else false

/-- Data bits are stored in `mem[0 .. M)`. -/
def DataOk (cfg : MiniCfg) (db : ℕ → Bool) (mem : List ℕ) : Prop :=
  ∀ j, j < cfg.M → mem[j]? = some (if db j then 1 else 0)

/-- The output buffer cells exist. -/
def Cells (ptr n : ℕ) (mem : List ℕ) : Prop := ∀ j, j < n → ptr + j < mem.length

/-- The first `done.length` jobs are written to the buffer. -/
def BufOk (ptr k : ℕ) (done : List (Fin k → Bool)) (mem : List ℕ) : Prop :=
  ∀ a, a < done.length → ∀ b, b < k →
    mem[ptr + 1 + a * k + b]? = some (if jobBit (done.getD a (fun _ => false)) b then 1 else 0)

/-- Constant locals during the main loop. -/
def JBase (M : ℕ) (db : ℕ → Bool) (ptr : ℕ) (S : JS) : Prop :=
  S.n = M / 2 ∧ S.w = djW M ∧ S.k = natRoot200 M ∧
    S.u = (djVals M db).u * (djVals M db).ok ∧ S.c = (djVals M db).ok ∧
    S.L4 = 4 * (djVals M db).L * (djVals M db).ok ∧
    S.rwd = (djVals M db).rw * (djVals M db).ok ∧
    S.hdr = (djVals M db).hdr * (djVals M db).ok ∧ S.u16 = (djVals M db).tot ∧
    S.tot = (djVals M db).tot ∧ S.ptr = ptr

theorem JBase.tot_eq {M : ℕ} {db : ℕ → Bool} {ptr : ℕ} {S : JS} (h : JBase M db ptr S) :
    S.tot = (djVals M db).tot := h.2.2.2.2.2.2.2.2.2.1

theorem JBase.ptr_eq {M : ℕ} {db : ℕ → Bool} {ptr : ℕ} {S : JS} (h : JBase M db ptr S) :
    S.ptr = ptr := h.2.2.2.2.2.2.2.2.2.2

private theorem b_add {a b x y c m : ℕ} (h : a + b + c ≤ m) (hd : x + y ≤ c) :
    a + (b + x) + y ≤ m := by omega

private theorem b_step {a x y z : ℕ} (hd : x + y ≤ z) : a + x + y ≤ a + z := by omega

private theorem b_addk {a b k x y z m : ℕ} (h : a + b + k + z ≤ m) (hd : x + y ≤ z) :
    a + (b + x) + k + y ≤ m := by omega

private theorem b_addk3 {a b k x1 x2 y z m : ℕ} (h : a + b + k + z ≤ m)
    (hd : x1 + x2 + y ≤ z) : a + (b + x1 + k + x2) + y ≤ m := by omega

private theorem b_wk_e {a b w k x y z m : ℕ} (h : a + b + (w + k) * 1700 + z ≤ m)
    (hd : x + y ≤ z) : a + (b + x + w * 1700) + k * 1700 + y ≤ m := by omega

private theorem d_wk_e {a w k x1 x2 y z : ℕ} (hd : x1 + x2 + y ≤ z) :
    a + x1 + w * 1700 + x2 + k * 1700 + y ≤ a + (w + k) * 1700 + z := by omega

private theorem d_addk {a k x1 x2 y z : ℕ} (hd : x1 + x2 + y ≤ z) :
    a + x1 + k + x2 + y ≤ a + k + z := by omega

private theorem b_add0 {a b x c m : ℕ} (h : a + b + c ≤ m) (hd : x ≤ c) :
    a + (b + x) ≤ m := by omega

private theorem b_addk0 {a b k x y z m : ℕ} (h : a + b + k + z ≤ m) (hd : x + y ≤ z) :
    a + (b + k + x) + y ≤ m := by omega

private theorem b_w_le_wk {a b w k c m : ℕ} (h : a + b + (w + k) * 1700 + c ≤ m) :
    a + b + w * 1700 + c ≤ m :=
  Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _) _) h

private theorem b_wk_be {a b w k c1 c2 c3 c4 c m : ℕ} (h : a + b + (w + k) * 1700 + c ≤ m)
    (hd : c1 + c2 + c3 + c4 ≤ c) :
    a + (b + c1 + w * 1700 + c2 + c3) + k * 1700 + c4 ≤ m := by
  rw [Nat.add_mul] at h; omega

private theorem d_wk_0 {a k x1 x2 y z : ℕ} (hd : x1 + x2 + y ≤ z) :
    a + x1 + x2 + y ≤ a + k + z := by omega

private theorem d_addk2 {a k x y z : ℕ} (hd : x + y ≤ z) :
    a + x + k + y ≤ a + k + z := by omega

private theorem b_main_step_aux {a b p q s c m : ℕ} (h1 : p + (s + 7000) ≤ q)
    (h : a + b + q + c + 12 ≤ m) (_ : c ≤ 30) :
    a + (b + p + c) + s + 6700 ≤ m := by linarith

private theorem b_main_step {a b r n s c m : ℕ} (hn : r + 1 ≤ n)
    (h : a + b + n * (s + 7000) + c + 12 ≤ m) (hc : c ≤ 30) :
    a + (b + r * (s + 7000) + c) + s + 6700 ≤ m :=
  b_main_step_aux (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hn) h hc

private theorem d_main_step {b r s c : ℕ} (hc : c ≤ 30) :
    b + r * (s + 7000) + c + s + 5500 ≤ b + (r + 1) * (s + 7000) := by
  have h1 : (r + 1) * (s + 7000) = r * (s + 7000) + (s + 7000) := Nat.succ_mul _ _
  omega

theorem dataOk_keep {db : ℕ → Bool} {Mp : ℕ → Prop} {mem mem' : List ℕ}
    (hMp : ∀ a, a < cfg.M → ¬ Mp a) (hd : DataOk cfg db mem)
    (hk : MemKeep cfg.M Mp mem mem') : DataOk cfg db mem' := by
  intro j hj
  have hlt : j < mem.length := by
    have := hd j hj
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at this
    exact absurd this (by simp)
  rw [hk.2 j hlt (hMp j hj) (by omega)]
  exact hd j hj

theorem cells_keep {ptr n : ℕ} {mem mem' : List ℕ} (hc : Cells ptr n mem)
    (hl : mem.length ≤ mem'.length) : Cells ptr n mem' :=
  fun j hj => lt_of_lt_of_le (hc j hj) hl

theorem bufOk_keep {ptr k : ℕ} {done : List (Fin k → Bool)} {Mp : ℕ → Prop}
    {n : ℕ} {mem mem' : List ℕ} (hn : done.length * k ≤ n) (hcell : Cells ptr (1 + n) mem)
    (hM : cfg.M < ptr) (hMp : ∀ j, j < 1 + n → ¬ Mp (ptr + j))
    (hb : BufOk ptr k done mem) (hk : MemKeep cfg.M Mp mem mem') : BufOk ptr k done mem' := by
  intro a ha b hb'
  have hidx : 1 + a * k + b < 1 + n := by
    have : (a + 1) * k ≤ done.length * k := Nat.mul_le_mul_right _ ha
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have hlt := hcell _ hidx
  rw [← Nat.add_assoc, ← Nat.add_assoc] at hlt
  have e : ptr + 1 + a * k + b = ptr + (1 + a * k + b) := by omega
  rw [hk.2 _ (by omega) (by rw [e]; exact hMp _ hidx) (by omega)]
  exact hb a ha b hb'

/-- Memory/record facts shared by all loop predicates. -/
def JMem (cfg : MiniCfg) (db : ℕ → Bool) (ptr : ℕ) (done : List (Fin (natRoot200 cfg.M) → Bool))
    (S : JS) (mem : List ℕ) : Prop :=
  JBase cfg.M db ptr S ∧ DataOk cfg db mem ∧ Cells ptr (jnA cfg.M db) mem ∧
    done.length ≤ (djVals cfg.M db).tot + 1 ∧ BufOk ptr (natRoot200 cfg.M) done mem

theorem jMem_keep {db : ℕ → Bool} {ptr : ℕ} {done : List (Fin (natRoot200 cfg.M) → Bool)}
    {S S' : JS} {Mp : ℕ → Prop} {mem mem' : List ℕ}
    (hMp : ∀ a, (a < cfg.M ∨ ptr ≤ a) → ¬ Mp a) (hM : cfg.M < ptr)
    (hj : JMem cfg db ptr done S mem) (hk : MemKeep cfg.M Mp mem mem')
    (hb : JBase cfg.M db ptr S → JBase cfg.M db ptr S') : JMem cfg db ptr done S' mem' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hj
  refine ⟨hb h1, dataOk_keep (fun a ha => hMp a (Or.inl ha)) h2 hk, cells_keep h3 hk.1, h4,
    bufOk_keep (n := ((djVals cfg.M db).tot + 1) * natRoot200 cfg.M)
      (Nat.mul_le_mul_right _ h4) h3 hM (fun j _ => hMp _ (Or.inr (Nat.le_add_right _ _))) h5 hk⟩

theorem frame_not_low {fp ptr : ℕ} (hMf : cfg.M < fp) (hpf : fp + 28 ≤ ptr) :
    ∀ a, (a < cfg.M ∨ ptr ≤ a) → ¬ (fp ≤ a ∧ a < fp + 28) := by
  intro a ha h; omega

theorem false_not_low {ptr : ℕ} : ∀ a, (a < cfg.M ∨ ptr ≤ a) → ¬ (fun _ : ℕ => False) a :=
  fun _ _ h => h

/-- Core size facts for the bytecode bit index. -/
theorem qc_core (M : ℕ) (db : ℕ → Bool) {x : ℕ} (hx : x ≤ (djVals M db).tot) :
    (djVals M db).u * (djVals M db).ok - (djVals M db).tot + x ≤ M ∧
    ((djVals M db).u * (djVals M db).ok - (djVals M db).tot + x) *
      (4 * (djVals M db).L * (djVals M db).ok) * ((djVals M db).rw * (djVals M db).ok) *
        djW M ≤ M := by
  have hcl := djVals_clamp M db
  have ht : (djVals M db).tot = (djVals M db).u * (djVals M db).ok / 16 := rfl
  rcases djOk_cases M db with h0 | h1
  · rw [ht, h0, Nat.mul_zero, Nat.zero_div] at hx
    rw [h0]; simp only [Nat.mul_zero, Nat.zero_sub, Nat.zero_add, Nat.zero_mul]
    exact ⟨by omega, Nat.zero_le _⟩
  · rw [ht, h1, Nat.mul_one] at hx
    rw [ht, h1]
    simp only [Nat.mul_one]
    have hy : (djVals M db).u - (djVals M db).u / 16 + x ≤ 2 * (djVals M db).u := by omega
    refine ⟨by omega, ?_⟩
    have hok := djVals_ok_eq M db
    rw [h1] at hok
    have htr : (djVals M db).hdr + 4 * (djVals M db).L * (djVals M db).u * (djVals M db).rw *
        djW M ≤ M / 2 := by
      by_contra hcon
      rw [b2n_eq_one.mpr (by omega : M / 2 < _)] at hok
      simp at hok
    calc ((djVals M db).u - (djVals M db).u / 16 + x) * (4 * (djVals M db).L) *
          (djVals M db).rw * djW M
        ≤ (2 * (djVals M db).u) * (4 * (djVals M db).L) * (djVals M db).rw * djW M :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hy))
      _ = 2 * (4 * (djVals M db).L * (djVals M db).u * (djVals M db).rw * djW M) := by ring
      _ ≤ M := by omega

theorem qE_ok (hWid : JobsWidthOk cfg) {db : ℕ → Bool} {ptr : ℕ} {S : JS}
    (hb : JBase cfg.M db ptr S) {xE : JE} {x : ℕ} {mem : List ℕ}
    (hxs : xE.safe cfg witBits mem (envL S.toL))
    (hxe : xE.eval cfg witBits mem (envL S.toL) = x) (hx : x ≤ (djVals cfg.M db).tot) :
    (qE xE).safe cfg witBits mem (envL S.toL) ∧
      (qE xE).eval cfg witBits mem (envL S.toL) = djQc (djVals cfg.M db) x ∧
      djQc (djVals cfg.M db) x < 2 ^ cfg.W := by
  obtain ⟨hn, hw, hk, hu, hc, hL4, hrw, hhdr, hu16, htot, hptr⟩ := hb
  have hP := hWid.2.1
  have hMW := cfg.hMW
  obtain ⟨hy, hyw⟩ := qc_core cfg.M db hx
  have hL := djVals_L_le cfg.M db
  have hok := djVals_ok_le cfg.M db
  have bL4 : 4 * (djVals cfg.M db).L * (djVals cfg.M db).ok ≤ 4 * (cfg.M + 2) ^ 1 := by
    rw [Nat.pow_one]
    have := mul_le_self_of_le1 (a := 4 * (djVals cfg.M db).L) hok
    omega
  have brw : (djVals cfg.M db).rw * (djVals cfg.M db).ok ≤ 36 * (cfg.M + 2) ^ 2 :=
    le_trans (mul_le_self_of_le1 hok) (djVals_rw_le cfg.M db)
  have bhdr : (djVals cfg.M db).hdr * (djVals cfg.M db).ok ≤ 320 * (cfg.M + 2) ^ 2 :=
    le_trans (mul_le_self_of_le1 hok) (djVals_hdr_le cfg.M db)
  have bw := djW_le_B cfg.M
  rw [Nat.pow_one] at bw
  have by1 := pB1 hy
  have b2 := pmul by1 bL4
  have b3 := pmul b2 brw
  have b4 := padd b3 (pup (Nat.le_add_left 1 (cfg.M + 1)) (pconst 29 (cfg.M + 2))
    (show 0 ≤ 1 + 1 + 2 by norm_num))
  set y := (djVals cfg.M db).u * (djVals cfg.M db).ok - (djVals cfg.M db).tot + x with hydef
  set X := y * (4 * (djVals cfg.M db).L * (djVals cfg.M db).ok) *
    ((djVals cfg.M db).rw * (djVals cfg.M db).ok) with hXdef
  have b5 : (X + 29) * djW cfg.M ≤ (1 + 29 * 64) * (cfg.M + 2) ^ 1 := by
    rw [Nat.add_mul, Nat.pow_one]
    have : 29 * djW cfg.M ≤ 29 * 64 * (cfg.M + 2) := by omega
    nlinarith
  have b6 := padd bhdr (pup (Nat.le_add_left 1 (cfg.M + 1)) b5 (show 1 ≤ 2 by norm_num))
  have b7 : (djVals cfg.M db).hdr * (djVals cfg.M db).ok + (X + 29) * djW cfg.M + djW cfg.M ≤
      (320 + (1 + 29 * 64) + 64) * (cfg.M + 2) ^ 2 := by
    have := padd b6 (pup (Nat.le_add_left 1 (cfg.M + 1))
      (show djW cfg.M ≤ 64 * (cfg.M + 2) ^ 1 by rw [Nat.pow_one]; exact bw)
      (show 1 ≤ 2 by norm_num))
    exact this
  have l29 : 29 < 2 ^ cfg.W := lt_two_pow_W_of_le (by decide)
  have l1 : 1 < 2 ^ cfg.W := lt_two_pow_W_of_le (by decide)
  have ev : (qE xE).eval cfg witBits mem (envL S.toL) =
      S.hdr + ((S.u - S.u16 + xE.eval cfg witBits mem (envL S.toL)) * S.L4 * S.rwd + 29) *
        S.w + S.w - 1 := rfl
  have hq : djQc (djVals cfg.M db) x =
      (djVals cfg.M db).hdr * (djVals cfg.M db).ok + (X + 29) * djW cfg.M + djW cfg.M - 1 := rfl
  refine ⟨⟨bop_sub, ⟨bop_add, ⟨bop_add, trivial, ⟨bop_mul, ⟨bop_add, ⟨bop_mul, ⟨bop_mul,
    ⟨bop_add, ⟨bop_sub, trivial, trivial, trivial⟩, hxs, ?a1⟩, trivial, ?a2⟩, trivial, ?a3⟩,
    l29, ?a4⟩, trivial, ?a5⟩, ?a6⟩, trivial, ?a7⟩, l1, trivial⟩, ?_, ?_⟩
  case a1 =>
    change S.u - S.u16 + xE.eval cfg witBits mem (envL S.toL) < 2 ^ cfg.W
    rw [hxe, hu, hu16]; omega
  case a2 =>
    change (S.u - S.u16 + xE.eval cfg witBits mem (envL S.toL)) * S.L4 < 2 ^ cfg.W
    rw [hxe, hu, hu16, hL4]; exact pW hP b2 (by norm_num) (by norm_num)
  case a3 =>
    change (S.u - S.u16 + xE.eval cfg witBits mem (envL S.toL)) * S.L4 * S.rwd < 2 ^ cfg.W
    rw [hxe, hu, hu16, hL4, hrw]; exact pW hP b3 (by norm_num) (by norm_num)
  case a4 =>
    change (S.u - S.u16 + xE.eval cfg witBits mem (envL S.toL)) * S.L4 * S.rwd + 29 <
      2 ^ cfg.W
    rw [hxe, hu, hu16, hL4, hrw]; exact pW hP b4 (by norm_num) (by norm_num)
  case a5 =>
    change ((S.u - S.u16 + xE.eval cfg witBits mem (envL S.toL)) * S.L4 * S.rwd + 29) * S.w <
      2 ^ cfg.W
    rw [hxe, hu, hu16, hL4, hrw, hw]; exact pW hP b5 (by norm_num) (by norm_num)
  case a6 =>
    change S.hdr + ((S.u - S.u16 + xE.eval cfg witBits mem (envL S.toL)) * S.L4 * S.rwd + 29) *
      S.w < 2 ^ cfg.W
    rw [hxe, hu, hu16, hL4, hrw, hw, hhdr]; exact pW hP b6 (by norm_num) (by norm_num)
  case a7 =>
    change S.hdr + ((S.u - S.u16 + xE.eval cfg witBits mem (envL S.toL)) * S.L4 * S.rwd + 29) *
      S.w + S.w < 2 ^ cfg.W
    rw [hxe, hu, hu16, hL4, hrw, hw, hhdr]; exact pW hP b7 (by norm_num) (by norm_num)
  · rw [ev, hxe, hu, hu16, hL4, hrw, hw, hhdr]; rfl
  · rw [hq]
    have := pW hP b7 (by norm_num) (by norm_num)
    omega

/-- Value of the guarded data-bit expression. -/
def obVal (cfg : MiniCfg) (db : ℕ → Bool) (q : ℕ) : ℕ :=
  if (decide (q < cfg.M / 2) && db (1 + q)) = true then 1 else 0

theorem bitE_ok {db : ℕ → Bool} {S : JS} (hn : S.n = cfg.M / 2) {mem : List ℕ}
    (hd : DataOk cfg db mem) (hq : S.q < 2 ^ cfg.W) :
    bitE.safe cfg witBits mem (envL S.toL) ∧
      bitE.eval cfg witBits mem (envL S.toL) = obVal cfg db S.q := by
  have hM4 := cfg.hM4
  have hMW := cfg.hMW
  have hlen : cfg.M ≤ mem.length := by
    have := hd (cfg.M - 1) (by omega)
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at this
    exact absurd this (by simp)
  have ev : bitE.eval cfg witBits mem (envL S.toL) =
      b2n (S.q < S.n) * mem.getD (1 + S.q * b2n (S.q < S.n)) 0 := rfl
  have hval : b2n (S.q < S.n) * mem.getD (1 + S.q * b2n (S.q < S.n)) 0 = obVal cfg db S.q := by
    unfold obVal
    rw [hn]
    by_cases h : S.q < cfg.M / 2
    · rw [b2n_eq_one.mpr h, Nat.mul_one, Nat.one_mul, List.getD_eq_getElem?_getD,
        hd (1 + S.q) (by omega)]
      simp [h]
    · rw [b2n_eq_zero.mpr h, Nat.zero_mul]
      simp [h]
  have haddr : 1 + S.q * b2n (S.q < S.n) ≤ cfg.M / 2 := by
    rw [hn]
    by_cases h : S.q < cfg.M / 2
    · rw [b2n_eq_one.mpr h]; omega
    · rw [b2n_eq_zero.mpr h]; omega
  have hle1 : obVal cfg db S.q ≤ 1 := by unfold obVal; split_ifs <;> omega
  refine ⟨⟨bop_mul, ⟨bop_lt, trivial, trivial, trivial⟩,
    ⟨⟨bop_add, lt_two_pow_W_of_le (by decide), ⟨bop_mul, trivial,
      ⟨bop_lt, trivial, trivial, trivial⟩, ?m1⟩, ?m2⟩, ?m3, ?m4⟩, ?m5⟩, ?_⟩
  case m1 =>
    change S.q * b2n (S.q < S.n) < 2 ^ cfg.W
    exact lt_of_le_of_lt (mul_le_self_of_le1 (b2n_le_one _)) hq
  case m2 => change 1 + S.q * b2n (S.q < S.n) < 2 ^ cfg.W; omega
  case m3 => change 1 + S.q * b2n (S.q < S.n) < mem.length; omega
  case m4 => change 1 + S.q * b2n (S.q < S.n) ≠ cfg.M; omega
  case m5 =>
    change b2n (S.q < S.n) * mem.getD (1 + S.q * b2n (S.q < S.n)) 0 < 2 ^ cfg.W
    rw [hval]; exact lt_of_le_of_lt hle1 (lt_two_pow_W_of_le (by decide))
  · rw [ev, hval]

theorem obVal_eq (cfg : MiniCfg) (db : ℕ → Bool) (j : ℕ) :
    obVal cfg db (djQc (djVals cfg.M db) j) = if djObc cfg.M db j then 1 else 0 := rfl

theorem tot_le_M (M : ℕ) (db : ℕ → Bool) : (djVals M db).tot ≤ M := by
  have := (djVals_clamp M db).2.2
  have h1 : (djVals M db).tot = (djVals M db).u * (djVals M db).ok / 16 := rfl
  have h2 := mul_le_self_of_le1 (a := (djVals M db).u) (djVals_ok_le M db)
  omega

theorem djQc_lt (hWid : JobsWidthOk cfg) {db : ℕ → Bool} {ptr : ℕ} {S : JS}
    (hb : JBase cfg.M db ptr S) {x : ℕ} (hx : x ≤ (djVals cfg.M db).tot) :
    djQc (djVals cfg.M db) x < 2 ^ cfg.W := by
  have htot := tot_le_M cfg.M db
  have hMW := cfg.hMW
  exact (qE_ok (xE := cE x) (x := x) (witBits := fun _ => false) (mem := []) hWid hb
    (by change x < 2 ^ cfg.W; omega) rfl hx).2.2

theorem cells_add_le {ptr n : ℕ} {mem : List ℕ} (hn : 0 < n) (hc : Cells ptr n mem) :
    ptr + n ≤ mem.length := by
  have := hc (n - 1) (by omega)
  omega

theorem M_le_two_mul_pow_djW (M : ℕ) : M ≤ 2 * 2 ^ djW M := by
  have h1 : M / 2 + 2 ≤ 2 ^ Nat.clog 2 (M / 2 + 2) := Nat.le_pow_clog (by decide) _
  have h2 : Nat.clog 2 (M / 2 + 2) ≤ djW M := by
    have : djW M = 64 * Nat.clog 2 (M / 2 + 2) := rfl
    omega
  have h3 : 2 ^ Nat.clog 2 (M / 2 + 2) ≤ 2 ^ djW M := Nat.pow_le_pow_right (by decide) h2
  omega

/-! ### The inner length-reading loop -/

/-- Read-loop invariant after `r` iterations. -/
def PRd (cfg : MiniCfg) (db : ℕ → Bool) (ptr p0 c0 f0 : ℕ)
    (done : List (Fin (natRoot200 cfg.M) → Bool)) (r : ℕ) (S : JS) (mem : List ℕ) : Prop :=
  JMem cfg db ptr done S mem ∧ S.go = 1 ∧ S.pos = p0 ∧ S.cnt = c0 ∧ S.fuel = f0 ∧ S.t = r ∧
    r ≤ djW cfg.M ∧ S.acc = readBigEndian r (djObc cfg.M db) (p0 + 1)

/-- Read-loop body stages. -/
def RdS (cfg : MiniCfg) (db : ℕ → Bool) (ptr p0 c0 f0 : ℕ)
    (done : List (Fin (natRoot200 cfg.M) → Bool)) (r v : ℕ) : ℕ → JS → List ℕ → Prop
  | 0 => fun S mem => PRd cfg db ptr p0 c0 f0 done r S mem ∧ r < djW cfg.M ∧ S.w - S.t = v
  | 1 => fun S mem => PRd cfg db ptr p0 c0 f0 done r S mem ∧ r < djW cfg.M ∧ S.w - S.t = v ∧
      S.q = djQc (djVals cfg.M db) (p0 + 1 + r)
  | 2 => fun S mem => PRd cfg db ptr p0 c0 f0 done r S mem ∧ r < djW cfg.M ∧ S.w - S.t = v ∧
      S.b = (if djObc cfg.M db (p0 + 1 + r) then 1 else 0)
  | 3 => fun S mem => JMem cfg db ptr done S mem ∧ S.go = 1 ∧ S.pos = p0 ∧ S.cnt = c0 ∧
      S.fuel = f0 ∧ S.t = r ∧ r < djW cfg.M ∧ S.w - S.t = v ∧
      S.acc = readBigEndian (r + 1) (djObc cfg.M db) (p0 + 1)
  | _ => fun S mem => PRd cfg db ptr p0 c0 f0 done (r + 1) S mem ∧ S.w - S.t < v

theorem readBody_ok (hWid : JobsWidthOk cfg) {db : ℕ → Bool} {ptr p0 c0 f0 : ℕ}
    {done : List (Fin (natRoot200 cfg.M) → Bool)} (hMf : cfg.M < fp) (hpf : fp + 28 ≤ ptr)
    (hp0 : p0 + 1 + djW cfg.M ≤ (djVals cfg.M db).tot) {Δ : ℕ} (r v : ℕ)
    (hB : s0.mem.length + Δ + 1700 ≤ cfg.maxMem) :
    MiniStateOk lib readBody cfg dataBits witBits
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs (JG (RdS cfg db ptr p0 c0 f0 done r v 0)) Δ)
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs (JG (RdS cfg db ptr p0 c0 f0 done r v 4))
        (Δ + 1640)) 400 := by
  have hM : cfg.M < ptr := by omega
  have hMW := cfg.hMW
  have htotM := tot_le_M cfg.M db
  have l1 : 1 < 2 ^ cfg.W := lt_two_pow_W_of_le (by decide)
  have l2 : 2 < 2 ^ cfg.W := lt_two_pow_W_of_le (by decide)
  have hB1 : s0.mem.length + Δ + 414 ≤ cfg.maxMem := b_add (x := 0) hB (by decide)
  have hB2 : s0.mem.length + (Δ + 410) + 414 ≤ cfg.maxMem := b_add hB (by decide)
  have hB3 : s0.mem.length + (Δ + 820) + 414 ≤ cfg.maxMem := b_add hB (by decide)
  have hB4 : s0.mem.length + (Δ + 1230) + 414 ≤ cfg.maxMem := b_add hB (by decide)
  have hD2 : Δ + 410 + 410 ≤ Δ + 820 := b_step (by decide)
  have hD3 : Δ + 820 + 410 ≤ Δ + 1230 := b_step (by decide)
  have hD4 : Δ + 1230 + 410 ≤ Δ + 1640 := b_step (by decide)
  have hqOK : ∀ (S : JS) (mem : List ℕ), JBase cfg.M db ptr S → S.pos = p0 → S.t = r →
      r < djW cfg.M →
      let xE := addE (addE (vE 18) (cE 1)) (vE 24)
      (qE xE).safe cfg witBits mem (envL S.toL) ∧
      (qE xE).eval cfg witBits mem (envL S.toL) = djQc (djVals cfg.M db) (p0 + 1 + r) ∧
      djQc (djVals cfg.M db) (p0 + 1 + r) < 2 ^ cfg.W := by
    intro S mem hb hpos ht hr
    exact qE_ok hWid hb (xE := addE (addE (vE 18) (cE 1)) (vE 24)) (x := p0 + 1 + r)
      (witBits := witBits) (mem := mem)
      ⟨bop_add, ⟨bop_add, trivial, l1, by change S.pos + 1 < 2 ^ cfg.W; omega⟩, trivial,
        by change S.pos + 1 + S.t < 2 ^ cfg.W; omega⟩
      (by change S.pos + 1 + S.t = _; rw [hpos, ht]) (by omega)
  have hst3 : ∀ (S : JS), r < djW cfg.M → S.acc = readBigEndian r (djObc cfg.M db) (p0 + 1) →
      S.b = (if djObc cfg.M db (p0 + 1 + r) then 1 else 0) →
      2 * S.acc < 2 ^ cfg.W ∧ 2 * S.acc + S.b < 2 ^ cfg.W := by
    intro S hr hacc hb
    have h1 := readBigEndian_lt_two_pow r (djObc cfg.M db) (p0 + 1)
    have h2 : 2 ^ r ≤ 2 ^ djW cfg.M := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : S.b ≤ 1 := by rw [hb]; split_ifs <;> omega
    have hwW : 2 ^ (djW cfg.M + 1) ≤ 2 ^ cfg.W := two_pow_djW_lt hWid.1 1 (by decide)
    rw [Nat.pow_succ] at hwW
    rw [hacc]; omega
  have hmc1 : (qE (addE (addE (vE 18) (cE 1)) (vE 24))).memCost ≤ 400 := by decide +kernel
  have hmc2 : bitE.memCost ≤ 400 := by decide +kernel
  have hmc3 : (addE (mulE (cE 2) (vE 25)) (vE 23)).memCost ≤ 400 := by decide +kernel
  have hmc4 : (addE (vE 24) (cE 1)).memCost ≤ 400 := by decide +kernel
  have htc : (qE (addE (addE (vE 18) (cE 1)) (vE 24))).timeCost + 5 + (bitE.timeCost + 5 +
      ((addE (mulE (cE 2) (vE 25)) (vE 23)).timeCost + 5 +
      ((addE (vE 24) (cE 1)).timeCost + 5 + 0))) ≤ 400 := by decide +kernel
  have hrW : r < djW cfg.M → r + 1 < 2 ^ cfg.W := by
    intro hr
    have := djW_lt_W hWid.1
    have : cfg.W < 2 ^ cfg.W := Nat.lt_two_pow_self
    omega
  have hrT : r < djW cfg.M → p0 + 1 + r ≤ (djVals cfg.M db).tot := by omega
  have s1 : MiniStateOk _ _ _ _ _ _ _ _ := ji_setJ (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (P := RdS cfg db ptr p0 c0 f0 done r v 0) (P' := RdS cfg db ptr p0 c0 f0 done r v 1)
    (i := 22) (e := qE (addE (addE (vE 18) (cE 1)) (vE 24))) (Δ := Δ) (Δ' := Δ + 410)
    (fun S x => { S with q := x }) (fun _ _ => rfl) hmc1 hB1 le_rfl
    (fun S s ⟨⟨hj, _, hpos, _, _, ht, _, _⟩, hr, _⟩ _ => (hqOK S s.mem hj.1 hpos ht hr).1)
    (fun S mem _ ⟨⟨hj, hgo, hpos, hcnt, hfuel, ht, hrw, hacc⟩, hr, hv⟩ hk =>
      ⟨⟨jMem_keep (frame_not_low hMf hpf) hM hj hk id, hgo, hpos, hcnt, hfuel, ht, hrw, hacc⟩,
        hr, hv, (hqOK S mem hj.1 hpos ht hr).2.1⟩)
  have s2 : MiniStateOk _ _ _ _ _ _ _ _ := ji_setJ (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (P := RdS cfg db ptr p0 c0 f0 done r v 1) (P' := RdS cfg db ptr p0 c0 f0 done r v 2)
    (i := 23) (e := bitE) (Δ := Δ + 410) (Δ' := Δ + 820)
    (fun S x => { S with b := x }) (fun _ _ => rfl) hmc2 hB2 hD2
    (fun S _ ⟨⟨hj, _, _, _, _, _, _, _⟩, hr, _, hq⟩ _ =>
      (bitE_ok (witBits := witBits) hj.1.1 hj.2.1 (hq ▸ djQc_lt hWid hj.1 (hrT hr))).1)
    (fun S mem _ ⟨⟨hj, hgo, hpos, hcnt, hfuel, ht, hrw, hacc⟩, hr, hv, hq⟩ hk =>
      ⟨⟨jMem_keep (frame_not_low hMf hpf) hM hj hk id, hgo, hpos, hcnt, hfuel, ht, hrw, hacc⟩,
        hr, hv, (bitE_ok (witBits := witBits) hj.1.1 hj.2.1
          (hq ▸ djQc_lt hWid hj.1 (hrT hr))).2.trans (hq ▸ obVal_eq cfg db (p0 + 1 + r))⟩)
  have s3 : MiniStateOk _ _ _ _ _ _ _ _ := ji_setJ (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (P := RdS cfg db ptr p0 c0 f0 done r v 2) (P' := RdS cfg db ptr p0 c0 f0 done r v 3)
    (i := 25) (e := addE (mulE (cE 2) (vE 25)) (vE 23)) (Δ := Δ + 820) (Δ' := Δ + 1230)
    (fun S x => { S with acc := x }) (fun _ _ => rfl) hmc3 hB3 hD3
    (fun S _ ⟨⟨_, _, _, _, _, _, _, hacc⟩, hr, _, hb⟩ _ =>
      let ⟨ha, hb'⟩ := hst3 S hr hacc hb
      ⟨bop_add, ⟨bop_mul, l2, trivial, ha⟩, trivial, hb'⟩)
    (fun S _ _ ⟨⟨hj, hgo, hpos, hcnt, hfuel, ht, _, hacc⟩, hr, hv, hb⟩ hk =>
      ⟨jMem_keep (frame_not_low hMf hpf) hM hj hk id, hgo, hpos, hcnt, hfuel, ht, hr, hv, by
        change 2 * S.acc + S.b = _; rw [hacc, hb, readBigEndian_step_add]⟩)
  have s4 : MiniStateOk _ _ _ _ _ _ _ _ := ji_setJ (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (P := RdS cfg db ptr p0 c0 f0 done r v 3) (P' := RdS cfg db ptr p0 c0 f0 done r v 4)
    (i := 24) (e := addE (vE 24) (cE 1)) (Δ := Δ + 1230) (Δ' := Δ + 1640)
    (fun S x => { S with t := x }) (fun _ _ => rfl) hmc4 hB4 hD4
    (fun S _ ⟨_, _, _, _, _, ht, hr, _⟩ _ =>
      ⟨bop_add, trivial, l1, by change S.t + 1 < 2 ^ cfg.W; rw [ht]; exact hrW hr⟩)
    (fun S _ _ ⟨hj, hgo, hpos, hcnt, hfuel, ht, hr, hv, hacc⟩ hk =>
      ⟨⟨jMem_keep (frame_not_low hMf hpf) hM hj hk id, hgo, hpos, hcnt, hfuel,
          by change S.t + 1 = r + 1; rw [ht], hr, hacc⟩,
        by
          have hw := hj.1.2.1
          change S.w - (S.t + 1) < v
          clear s1 s2 s3; omega⟩)
  intro code hext
  exact miniStateOk_mono (fun _ h => h) (fun _ h => h) htc
    (miniStateOk_seq s1 (miniStateOk_seq s2 (miniStateOk_seq s3 (miniStateOk_seq s4
      miniStateOk_nil)))) hext

theorem miniStateOk_vacuous {blk : List MiniInstr} {P Q : MiniState → Prop} {c : ℕ}
    (h : ∀ s, P s → False) : MiniStateOk lib blk cfg dataBits witBits P Q c := by
  intro code hext off ms b remFuel hc hrel hlen hpc hp hcont
  exact absurd hp (h ms)

theorem readLoop_ok (hWid : JobsWidthOk cfg) {db : ℕ → Bool} {ptr p0 c0 f0 : ℕ}
    {done : List (Fin (natRoot200 cfg.M) → Bool)} (hMf : cfg.M < fp) (hpf : fp + 28 ≤ ptr)
    (hp0 : p0 + 1 + djW cfg.M ≤ (djVals cfg.M db).tot) {Δ0 : ℕ}
    (hB : s0.mem.length + Δ0 + djW cfg.M * 1700 + 1730 ≤ cfg.maxMem) :
    MiniStateOk lib (whileB (ltE (vE 24) (vE 1)) readBody) cfg dataBits witBits
      (fun s => ∃ r, JI cfg Mut dataBits witBits fp 28 s0 vs cs
        (JG (PRd cfg db ptr p0 c0 f0 done r)) (Δ0 + r * 1700) s)
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs
        (JG (PRd cfg db ptr p0 c0 f0 done (djW cfg.M))) (Δ0 + djW cfg.M * 1700 + 18))
      ((djW cfg.M + 1) * (9 + 400 + 2)) := by
  have hM : cfg.M < ptr := by omega
  have hB' : s0.mem.length + Δ0 + djW cfg.M * 1700 + (ltE (vE 24) (vE 1)).memCost + 12 ≤
      cfg.maxMem := by
    have : (ltE (vE 24) (vE 1)).memCost = 18 := by decide +kernel
    omega
  intro code hext
  refine (ji_whileJ (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
    (witBits := witBits) (fp := fp) (s0 := s0) (vs := vs) (cs := cs)
    (Pi := PRd cfg db ptr p0 c0 f0 done)
    (PB := fun r S mem => PRd cfg db ptr p0 c0 f0 done r S mem ∧ r < djW cfg.M)
    (PPost := PRd cfg db ptr p0 c0 f0 done (djW cfg.M)) (condE := ltE (vE 24) (vE 1))
    (N := djW cfg.M) (step := 1700) (BBody := 400) (Δ0 := Δ0) (fun env => env 1 - env 24)
    hB' ?_ ?_ ?_ ?_ ?_ ?_) hext
  · intro r S _ ⟨hj, _, _, _, _, ht, hr, _⟩
    change r + (S.w - S.t) ≤ _; rw [hj.1.2.1, ht]; omega
  · intro _ _ _ _ _; exact ⟨bop_lt, trivial, trivial, trivial⟩
  · intro r S _ _ ⟨hj, hgo, hpos, hcnt, hfuel, ht, hr, hacc⟩ hc hk
    have hw := hj.1.2.1
    change b2n (S.t < S.w) = 0 at hc
    rw [b2n_eq_zero] at hc
    have hrw : r = djW cfg.M := by omega
    subst hrw
    exact ⟨jMem_keep false_not_low hM hj hk id, hgo, hpos, hcnt, hfuel, ht, hr, hacc⟩
  · intro r S _ _ ⟨hj, hgo, hpos, hcnt, hfuel, ht, hr, hacc⟩ hc hk
    have hw := hj.1.2.1
    change b2n (S.t < S.w) ≠ 0 at hc
    have hlt : S.t < S.w := by by_contra hne; exact hc (b2n_eq_zero.mpr hne)
    exact ⟨⟨jMem_keep false_not_low hM hj hk id, hgo, hpos, hcnt, hfuel, ht, hr, hacc⟩,
      by omega⟩
  · intro r S _ ⟨⟨hj, _, _, _, _, ht, _, _⟩, hr⟩
    change 0 < S.w - S.t; rw [hj.1.2.1, ht]; omega
  · intro r v
    by_cases hr : r < djW cfg.M
    · have hb : MiniStateOk _ _ _ _ _ _ _ _ := readBody_ok (lib := lib) (Mut := Mut)
        (dataBits := dataBits) (witBits := witBits) (vs := vs) (cs := cs) (s0 := s0) hWid
        (db := db) (ptr := ptr) (p0 := p0) (c0 := c0) (f0 := f0) (done := done) hMf hpf hp0
        (Δ := Δ0 + r * 1700 + 18) r v
        (by have : (r + 1) * 1700 ≤ djW cfg.M * 1700 := Nat.mul_le_mul_right _ hr; omega)
      exact miniStateOk_mono
        (ji_mono (fun _ _ ⟨S, h1, ⟨hp, hr'⟩, hv⟩ => ⟨S, h1, hp, hr', hv⟩) le_rfl)
        (ji_mono (fun _ _ h => h) (by omega)) le_rfl hb
    · exact miniStateOk_vacuous (fun _ ⟨_, ⟨_, _, ⟨_, hr'⟩, _⟩, _⟩ => hr hr')

/-! ### The inner job-writing loop -/

/-- The job extracted at position `p0` with length `len0`. -/
def jobAt (M : ℕ) (db : ℕ → Bool) (p0 len0 : ℕ) : Fin (natRoot200 M) → Bool :=
  fun jj => if jj.val < len0 then djObc M db (p0 + 1 + djW M + jj.val) else false

/-- Job-loop invariant after `r` iterations. -/
def PJb (cfg : MiniCfg) (db : ℕ → Bool) (ptr p0 c0 f0 len0 : ℕ)
    (done : List (Fin (natRoot200 cfg.M) → Bool)) (r : ℕ) (S : JS) (mem : List ℕ) : Prop :=
  JMem cfg db ptr done S mem ∧ S.go = 1 ∧ S.pos = p0 ∧ S.cnt = c0 ∧ S.fuel = f0 ∧
    S.acc = len0 ∧ S.base = ptr + 1 + c0 * natRoot200 cfg.M ∧ S.j = r ∧
    r ≤ natRoot200 cfg.M ∧
    ∀ b, b < r → mem[ptr + 1 + c0 * natRoot200 cfg.M + b]? =
      some (if jobBit (jobAt cfg.M db p0 len0) b then 1 else 0)

/-- Job-loop body stages. -/
def JbS (cfg : MiniCfg) (db : ℕ → Bool) (ptr p0 c0 f0 len0 : ℕ)
    (done : List (Fin (natRoot200 cfg.M) → Bool)) (r v : ℕ) : ℕ → JS → List ℕ → Prop
  | 0 => fun S mem => PJb cfg db ptr p0 c0 f0 len0 done r S mem ∧ r < natRoot200 cfg.M ∧
      S.k - S.j = v
  | 1 => fun S mem => PJb cfg db ptr p0 c0 f0 len0 done r S mem ∧ r < natRoot200 cfg.M ∧
      S.k - S.j = v ∧
      S.q = djQc (djVals cfg.M db) (p0 + 1 + djW cfg.M + r * b2n (r < len0))
  | 2 => fun S mem => PJb cfg db ptr p0 c0 f0 len0 done r S mem ∧ r < natRoot200 cfg.M ∧
      S.k - S.j = v ∧
      S.b = (if djObc cfg.M db (p0 + 1 + djW cfg.M + r * b2n (r < len0)) then 1 else 0)
  | 3 => fun S mem => PJb cfg db ptr p0 c0 f0 len0 done (r + 1) { S with j := r + 1 } mem ∧
      S.j = r ∧ r < natRoot200 cfg.M ∧ S.k - S.j = v
  | _ => fun S mem => PJb cfg db ptr p0 c0 f0 len0 done (r + 1) S mem ∧ S.k - S.j < v

theorem jobSlot_lt_jnA (M : ℕ) (db : ℕ → Bool) {c0 r : ℕ}
    (hc0 : c0 ≤ (djVals M db).tot) (hr : r < natRoot200 M) :
    1 + c0 * natRoot200 M + r < jnA M db := by
  have h1 : (c0 + 1) * natRoot200 M ≤ ((djVals M db).tot + 1) * natRoot200 M :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h1
  unfold jnA; omega

theorem jobBit_eval (M : ℕ) (db : ℕ → Bool) {p0 len0 r : ℕ} (hr : r < natRoot200 M) :
    b2n (r < len0) * (if djObc M db (p0 + 1 + djW M + r * b2n (r < len0)) then 1 else 0) =
      if jobBit (jobAt M db p0 len0) r then 1 else 0 := by
  unfold jobBit jobAt
  rw [dif_pos hr]
  by_cases h : r < len0
  · rw [if_pos h, b2n_eq_one.mpr h, Nat.one_mul, Nat.mul_one]
  · rw [if_neg h, b2n_eq_zero.mpr h, Nat.zero_mul]; rfl

theorem jobBody_store_step {db : ℕ → Bool} {ptr p0 c0 f0 len0 r : ℕ}
    {done : List (Fin (natRoot200 cfg.M) → Bool)} {S : JS} {mem mem' : List ℕ}
    (hM : cfg.M < ptr) (hc0 : c0 = done.length) (hc0t : c0 ≤ (djVals cfg.M db).tot)
    (hp : PJb cfg db ptr p0 c0 f0 len0 done r S mem) (hr : r < natRoot200 cfg.M)
    (hb : S.b = (if djObc cfg.M db (p0 + 1 + djW cfg.M + r * b2n (r < len0)) then 1 else 0))
    (hl : mem.length ≤ mem'.length)
    (hpres : ∀ idx, idx < mem.length → idx ≠ ptr + 1 + c0 * natRoot200 cfg.M + r →
      idx ≠ cfg.M → mem'[idx]? = mem[idx]?)
    (hset : mem'[ptr + 1 + c0 * natRoot200 cfg.M + r]? = some (b2n (r < len0) * S.b)) :
    PJb cfg db ptr p0 c0 f0 len0 done (r + 1) { S with j := r + 1 } mem' := by
  obtain ⟨⟨hjb, hdata, hcell, hdl, hbuf⟩, hgo, hpos, hcnt, hfuel, hacc, hbase, _, _, hrow⟩ := hp
  have hdata' : DataOk cfg db mem' := fun j hj => by
    have hlt : j < mem.length := by
      have := hdata j hj
      by_contra h; rw [List.getElem?_eq_none (by omega)] at this; exact absurd this (by simp)
    rw [hpres j hlt (by omega) (by omega), hdata j hj]
  have hbuf' : BufOk ptr (natRoot200 cfg.M) done mem' := fun a ha b hb' => by
    have h1 : (a + 1) * natRoot200 cfg.M ≤ c0 * natRoot200 cfg.M :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    have hlt : ptr + 1 + a * natRoot200 cfg.M + b < mem.length := by
      have := hcell (1 + a * natRoot200 cfg.M + b) (by
        have := jobSlot_lt_jnA cfg.M db (by omega : a ≤ (djVals cfg.M db).tot) hb'; omega)
      omega
    rw [hpres _ hlt (by omega) (by omega), hbuf a ha b hb']
  have hrow' : ∀ b, b < r + 1 → mem'[ptr + 1 + c0 * natRoot200 cfg.M + b]? =
      some (if jobBit (jobAt cfg.M db p0 len0) b then 1 else 0) := by
    intro b hb'
    by_cases heq : b = r
    · subst heq; rw [hset, hb, jobBit_eval _ _ hr]
    · have hlt : ptr + 1 + c0 * natRoot200 cfg.M + b < mem.length := by
        have := hcell (1 + c0 * natRoot200 cfg.M + b) (jobSlot_lt_jnA cfg.M db hc0t (by omega))
        omega
      rw [hpres _ hlt (by omega) (by omega), hrow b (by omega)]
  exact ⟨⟨hjb, hdata', cells_keep hcell hl, hdl, hbuf'⟩, hgo, hpos, hcnt, hfuel, hacc, hbase,
    rfl, hr, hrow'⟩

theorem jobBody_ok (hWid : JobsWidthOk cfg) {db : ℕ → Bool} {ptr p0 c0 f0 len0 : ℕ}
    {done : List (Fin (natRoot200 cfg.M) → Bool)} (hMf : cfg.M < fp) (hpf : fp + 28 ≤ ptr)
    (hs0ptr : s0.mem.length ≤ ptr) (hMut : ∀ j, j < jnA cfg.M db → Mut (ptr + j))
    (hc0 : c0 = done.length) (hc0t : c0 ≤ (djVals cfg.M db).tot)
    (hp0 : p0 + 1 + djW cfg.M + len0 ≤ (djVals cfg.M db).tot) {Δ : ℕ} (r v : ℕ)
    (hB : s0.mem.length + Δ + 1700 ≤ cfg.maxMem) :
    MiniStateOk lib jobBody cfg dataBits witBits
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs
        (JG (JbS cfg db ptr p0 c0 f0 len0 done r v 0)) Δ)
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs
        (JG (JbS cfg db ptr p0 c0 f0 len0 done r v 4)) (Δ + 1640)) 400 := by
  have hM : cfg.M < ptr := by omega
  have hMW := cfg.hMW
  have htotM := tot_le_M cfg.M db
  have hkM : natRoot200 cfg.M ≤ cfg.M := natRoot200_le cfg.M
  have l1 : 1 < 2 ^ cfg.W := lt_two_pow_W_of_le (by decide)
  have hB1 : s0.mem.length + Δ + 414 ≤ cfg.maxMem := b_add (x := 0) hB (by decide)
  have hB2 : s0.mem.length + (Δ + 410) + 414 ≤ cfg.maxMem := b_add hB (by decide)
  have hB4 : s0.mem.length + (Δ + 1230) + 414 ≤ cfg.maxMem := b_add hB (by decide)
  have hD2 : Δ + 410 + 410 ≤ Δ + 820 := b_step (by decide)
  have hD4 : Δ + 1230 + 410 ≤ Δ + 1640 := b_step (by decide)
  have hmc1 : (qE jobXE).memCost ≤ 400 := by decide +kernel
  have hmc2 : bitE.memCost ≤ 400 := by decide +kernel
  have hmc3 : (addE (vE 27) (vE 26)).memCost +
      (mulE (ltE (vE 26) (vE 25)) (vE 23)).memCost ≤ 400 := by decide +kernel
  have hB3 : s0.mem.length + (Δ + 820) + (addE (vE 27) (vE 26)).memCost +
      (mulE (ltE (vE 26) (vE 25)) (vE 23)).memCost + 12 ≤ cfg.maxMem := by
    rw [Nat.add_assoc (s0.mem.length + _), Nat.add_assoc (s0.mem.length + _)]
    exact b_add hB (by decide +kernel)
  have hD3 : Δ + 820 + (addE (vE 27) (vE 26)).memCost +
      (mulE (ltE (vE 26) (vE 25)) (vE 23)).memCost ≤ Δ + 1230 := by
    rw [Nat.add_assoc (Δ + 820)]; exact b_step (by decide +kernel)
  have hB820 : s0.mem.length + (Δ + 820) ≤ cfg.maxMem := b_add0 hB (by decide)
  have hmc4 : (addE (vE 26) (cE 1)).memCost ≤ 400 := by decide +kernel
  have htc : (qE jobXE).timeCost + 5 + (bitE.timeCost + 5 +
      (((addE (vE 27) (vE 26)).timeCost + (mulE (ltE (vE 26) (vE 25)) (vE 23)).timeCost + 1) +
      ((addE (vE 26) (cE 1)).timeCost + 5 + 0))) ≤ 400 := by decide +kernel
  have hrb : r * b2n (r < len0) ≤ len0 := by
    by_cases h : r < len0
    · rw [b2n_eq_one.mpr h, Nat.mul_one]; omega
    · rw [b2n_eq_zero.mpr h, Nat.mul_zero]; exact Nat.zero_le _
  have hxT : p0 + 1 + djW cfg.M + r * b2n (r < len0) ≤ (djVals cfg.M db).tot := by omega
  have hqOK : ∀ S mem, JBase cfg.M db ptr S → S.pos = p0 → S.acc = len0 → S.j = r →
      (qE jobXE).safe cfg witBits mem (envL S.toL) ∧
      (qE jobXE).eval cfg witBits mem (envL S.toL) =
        djQc (djVals cfg.M db) (p0 + 1 + djW cfg.M + r * b2n (r < len0)) ∧
      djQc (djVals cfg.M db) (p0 + 1 + djW cfg.M + r * b2n (r < len0)) < 2 ^ cfg.W := by
    intro S mem hb hpos hacc hjr
    have hw := hb.2.1
    exact qE_ok hWid hb (xE := jobXE) (x := p0 + 1 + djW cfg.M + r * b2n (r < len0))
      (witBits := witBits) (mem := mem)
      ⟨bop_add, ⟨bop_add, ⟨bop_add, trivial, l1, by change S.pos + 1 < 2 ^ cfg.W; omega⟩,
          trivial, by change S.pos + 1 + S.w < 2 ^ cfg.W; omega⟩,
        ⟨bop_mul, trivial, ⟨bop_lt, trivial, trivial, trivial⟩,
          by change S.j * b2n (S.j < S.acc) < 2 ^ cfg.W; rw [hjr, hacc]; omega⟩,
        by change S.pos + 1 + S.w + S.j * b2n (S.j < S.acc) < 2 ^ cfg.W
           rw [hpos, hw, hjr, hacc]; omega⟩
      (by change S.pos + 1 + S.w + S.j * b2n (S.j < S.acc) = _; rw [hpos, hw, hjr, hacc]) hxT
  have hstOK : ∀ (S : JS) (s : MiniState),
      PJb cfg db ptr p0 c0 f0 len0 done r S s.mem → r < natRoot200 cfg.M →
      S.b = (if djObc cfg.M db (p0 + 1 + djW cfg.M + r * b2n (r < len0)) then 1 else 0) →
      s.mem.length ≤ s0.mem.length + (Δ + 820) →
      (addE (vE 27) (vE 26)).safe cfg witBits s.mem (envL S.toL) ∧
      (mulE (ltE (vE 26) (vE 25)) (vE 23)).safe cfg witBits s.mem (envL S.toL) ∧
      Mut (S.base + S.j) ∧ ¬ (fp ≤ S.base + S.j ∧ S.base + S.j < fp + 28) ∧
      s0.mem.length ≤ S.base + S.j ∧ S.base + S.j < s.mem.length := by
    intro S s hp hr hb hml
    obtain ⟨hj, _, _, _, _, _, hbase, hjr, _, _⟩ := hp
    have hslot := jobSlot_lt_jnA cfg.M db hc0t hr
    have hlt := hj.2.2.1 _ hslot
    have hMaxW := cfg.hMaxW
    have hb1 : S.b ≤ 1 := by rw [hb]; split_ifs <;> decide
    have hv1 : b2n (S.j < S.acc) * S.b ≤ 1 := le1_mul (b2n_le_one _) hb1
    have heq : S.base + S.j = ptr + (1 + c0 * natRoot200 cfg.M + r) := by
      rw [hbase, hjr, Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc 1]
    have hltS : S.base + S.j < s.mem.length := heq ▸ hlt
    have hltW : S.base + S.j < 2 ^ cfg.W :=
      lt_of_lt_of_le (lt_of_lt_of_le hltS hml) (le_of_lt (lt_of_le_of_lt hB820 hMaxW))
    refine ⟨⟨bop_add, trivial, trivial, hltW⟩,
      ⟨bop_mul, ⟨bop_lt, trivial, trivial, trivial⟩, trivial, lt_of_le_of_lt hv1 l1⟩,
      heq ▸ hMut _ hslot, by rw [heq]; omega, by rw [heq]; omega, hltS⟩
  have s1 : MiniStateOk _ _ _ _ _ _ _ _ := ji_setJ (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (P := JbS cfg db ptr p0 c0 f0 len0 done r v 0)
    (P' := JbS cfg db ptr p0 c0 f0 len0 done r v 1)
    (i := 22) (e := qE jobXE) (Δ := Δ) (Δ' := Δ + 410)
    (fun S x => { S with q := x }) (fun _ _ => rfl) hmc1 hB1 le_rfl
    (fun S s ⟨⟨hj, _, hpos, _, _, hacc, _, hjr, _, _⟩, _, _⟩ _ =>
      (hqOK S s.mem hj.1 hpos hacc hjr).1)
    (fun S mem _ ⟨⟨hj, hgo, hpos, hcnt, hfuel, hacc, hbase, hjr, hrk, hrow⟩, hr, hv⟩ hk =>
      ⟨⟨jMem_keep (frame_not_low hMf hpf) hM hj hk id, hgo, hpos, hcnt, hfuel, hacc, hbase,
          hjr, hrk, fun b hb' => by
            have hlt := hj.2.2.1 _ (jobSlot_lt_jnA cfg.M db hc0t (lt_trans hb' hr))
            rw [hk.2 _ (by omega) (by dsimp; omega) (by omega), hrow b hb']⟩,
        hr, hv, (hqOK S mem hj.1 hpos hacc hjr).2.1⟩)
  have s2 : MiniStateOk _ _ _ _ _ _ _ _ := ji_setJ (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (P := JbS cfg db ptr p0 c0 f0 len0 done r v 1)
    (P' := JbS cfg db ptr p0 c0 f0 len0 done r v 2)
    (i := 23) (e := bitE) (Δ := Δ + 410) (Δ' := Δ + 820)
    (fun S x => { S with b := x }) (fun _ _ => rfl) hmc2 hB2 hD2
    (fun S _ ⟨hp, _, _, hq⟩ _ =>
      (bitE_ok (witBits := witBits) hp.1.1.1 hp.1.2.1 (hq ▸ djQc_lt hWid hp.1.1 hxT)).1)
    (fun S _ _ ⟨⟨hj, hgo, hpos, hcnt, hfuel, hacc, hbase, hjr, hrk, hrow⟩, hr, hv, hq⟩ hk =>
      ⟨⟨jMem_keep (frame_not_low hMf hpf) hM hj hk id, hgo, hpos, hcnt, hfuel, hacc, hbase,
          hjr, hrk, fun b hb' => by
            have hlt := hj.2.2.1 _ (jobSlot_lt_jnA cfg.M db hc0t (lt_trans hb' hr))
            rw [hk.2 _ (by omega) (by dsimp; omega) (by omega), hrow b hb']⟩,
        hr, hv, (bitE_ok (witBits := witBits) hj.1.1 hj.2.1
          (hq ▸ djQc_lt hWid hj.1 hxT)).2.trans (hq ▸ obVal_eq cfg db _)⟩)
  have s3 : MiniStateOk _ _ _ _ _ _ _ _ := ji_storeJ (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (P := JbS cfg db ptr p0 c0 f0 len0 done r v 2)
    (P' := JbS cfg db ptr p0 c0 f0 len0 done r v 3)
    (addrE := addE (vE 27) (vE 26)) (valE := mulE (ltE (vE 26) (vE 25)) (vE 23))
    (Δ := Δ + 820) (Δ' := Δ + 1230) hB3 hD3
    (fun S s ⟨hp, hr, _, hb⟩ hf => hstOK S s hp hr hb hf.2.2)
    (fun S _ _ ⟨hp, hr, hv, hb⟩ hl hpres hset => by
      have hacc := hp.2.2.2.2.2.1
      have hbase := hp.2.2.2.2.2.2.1
      have hjr := hp.2.2.2.2.2.2.2.1
      change ∀ idx, idx < _ → idx ≠ S.base + S.j → idx ≠ cfg.M → _ at hpres
      change _[S.base + S.j]? = some (b2n (S.j < S.acc) * S.b) at hset
      rw [hbase, hjr] at hpres
      rw [hbase, hjr, hacc] at hset
      exact ⟨jobBody_store_step hM hc0 hc0t hp hr hb hl hpres hset, hjr, hr, hv⟩)
  have s4 : MiniStateOk _ _ _ _ _ _ _ _ := ji_setJ (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (P := JbS cfg db ptr p0 c0 f0 len0 done r v 3)
    (P' := JbS cfg db ptr p0 c0 f0 len0 done r v 4)
    (i := 26) (e := addE (vE 26) (cE 1)) (Δ := Δ + 1230) (Δ' := Δ + 1640)
    (fun S x => { S with j := x }) (fun _ _ => rfl) hmc4 hB4 hD4
    (fun S _ ⟨_, hjr, hr, _⟩ _ => ⟨bop_add, trivial, l1, by
      change S.j + 1 < 2 ^ cfg.W; clear s1 s2 s3; omega⟩)
    (fun S _ _ ⟨⟨hj, hgo, hpos, hcnt, hfuel, hacc, hbase, _, hrk, hrow⟩, hjr, hr, hv⟩ hk =>
      ⟨⟨jMem_keep (frame_not_low hMf hpf) hM hj hk id, hgo, hpos, hcnt, hfuel, hacc, hbase,
          by change S.j + 1 = r + 1; rw [hjr], hrk, fun b hb' => by
            have hlt := hj.2.2.1 _ (jobSlot_lt_jnA cfg.M db hc0t (lt_of_lt_of_le hb' hrk))
            rw [hk.2 _ (by omega) (by dsimp; omega) (by omega), hrow b hb']⟩,
        by
          have hk' : S.k = natRoot200 cfg.M := hj.1.2.2.1
          change S.k - (S.j + 1) < v
          clear s1 s2 s3; omega⟩)
  intro code hext
  exact miniStateOk_mono (fun _ h => h) (fun _ h => h) htc
    (miniStateOk_seq s1 (miniStateOk_seq s2 (miniStateOk_seq s3 (miniStateOk_seq s4
      miniStateOk_nil)))) hext

theorem jobLoop_ok (hWid : JobsWidthOk cfg) {db : ℕ → Bool} {ptr p0 c0 f0 len0 : ℕ}
    {done : List (Fin (natRoot200 cfg.M) → Bool)} (hMf : cfg.M < fp) (hpf : fp + 28 ≤ ptr)
    (hs0ptr : s0.mem.length ≤ ptr) (hMut : ∀ j, j < jnA cfg.M db → Mut (ptr + j))
    (hc0 : c0 = done.length) (hc0t : c0 ≤ (djVals cfg.M db).tot)
    (hp0 : p0 + 1 + djW cfg.M + len0 ≤ (djVals cfg.M db).tot) {Δ0 : ℕ}
    (hB : s0.mem.length + Δ0 + natRoot200 cfg.M * 1700 + 1730 ≤ cfg.maxMem) :
    MiniStateOk lib (whileB (ltE (vE 26) (vE 2)) jobBody) cfg dataBits witBits
      (fun s => ∃ r, JI cfg Mut dataBits witBits fp 28 s0 vs cs
        (JG (PJb cfg db ptr p0 c0 f0 len0 done r)) (Δ0 + r * 1700) s)
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs
        (JG (PJb cfg db ptr p0 c0 f0 len0 done (natRoot200 cfg.M)))
        (Δ0 + natRoot200 cfg.M * 1700 + 18))
      ((natRoot200 cfg.M + 1) * (9 + 400 + 2)) := by
  have hM : cfg.M < ptr := by omega
  have hB' : s0.mem.length + Δ0 + natRoot200 cfg.M * 1700 + (ltE (vE 26) (vE 2)).memCost + 12 ≤
      cfg.maxMem := by
    have : (ltE (vE 26) (vE 2)).memCost = 18 := by decide +kernel
    omega
  intro code hext
  refine (ji_whileJ (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
    (witBits := witBits) (fp := fp) (s0 := s0) (vs := vs) (cs := cs)
    (Pi := PJb cfg db ptr p0 c0 f0 len0 done)
    (PB := fun r S mem => PJb cfg db ptr p0 c0 f0 len0 done r S mem ∧ r < natRoot200 cfg.M)
    (PPost := PJb cfg db ptr p0 c0 f0 len0 done (natRoot200 cfg.M))
    (condE := ltE (vE 26) (vE 2)) (N := natRoot200 cfg.M) (step := 1700) (BBody := 400)
    (Δ0 := Δ0) (fun env => env 2 - env 26) hB' ?_ ?_ ?_ ?_ ?_ ?_) hext
  · intro r S _ ⟨hj, _, _, _, _, _, _, hjr, hrk, _⟩
    change r + (S.k - S.j) ≤ _; rw [hj.1.2.2.1, hjr]; omega
  · intro _ _ _ _ _; exact ⟨bop_lt, trivial, trivial, trivial⟩
  · intro r S _ _ ⟨hj, hgo, hpos, hcnt, hfuel, hacc, hbase, hjr, hrk, hrow⟩ hc hk
    have hk' := hj.1.2.2.1
    change b2n (S.j < S.k) = 0 at hc
    rw [b2n_eq_zero] at hc
    have hrw : r = natRoot200 cfg.M := by omega
    subst hrw
    exact ⟨jMem_keep false_not_low hM hj hk id, hgo, hpos, hcnt, hfuel, hacc, hbase, hjr, hrk,
      fun b hb' => by
        have hlt := hj.2.2.1 _ (jobSlot_lt_jnA cfg.M db hc0t hb')
        rw [hk.2 _ (by omega) id (by omega), hrow b hb']⟩
  · intro r S _ _ ⟨hj, hgo, hpos, hcnt, hfuel, hacc, hbase, hjr, hrk, hrow⟩ hc hk
    have hk' := hj.1.2.2.1
    change b2n (S.j < S.k) ≠ 0 at hc
    have hlt : S.j < S.k := by by_contra hne; exact hc (b2n_eq_zero.mpr hne)
    exact ⟨⟨jMem_keep false_not_low hM hj hk id, hgo, hpos, hcnt, hfuel, hacc, hbase, hjr, hrk,
      fun b hb' => by
        have hlt' := hj.2.2.1 _ (jobSlot_lt_jnA cfg.M db hc0t (lt_of_lt_of_le hb' hrk))
        rw [hk.2 _ (by omega) id (by omega), hrow b hb']⟩, by omega⟩
  · intro r S _ ⟨⟨hj, _, _, _, _, _, _, hjr, _, _⟩, hr⟩
    change 0 < S.k - S.j; rw [hj.1.2.2.1, hjr]; omega
  · intro r v
    by_cases hr : r < natRoot200 cfg.M
    · have hb : MiniStateOk _ _ _ _ _ _ _ _ := jobBody_ok (lib := lib) (Mut := Mut)
        (dataBits := dataBits) (witBits := witBits) (vs := vs) (cs := cs) (s0 := s0) hWid
        (db := db) (ptr := ptr) (p0 := p0) (c0 := c0) (f0 := f0) (len0 := len0) (done := done)
        hMf hpf hs0ptr hMut hc0 hc0t hp0 (Δ := Δ0 + r * 1700 + 18) r v
        (by have : (r + 1) * 1700 ≤ natRoot200 cfg.M * 1700 := Nat.mul_le_mul_right _ hr; omega)
      exact miniStateOk_mono
        (ji_mono (fun _ _ ⟨S, h1, ⟨hp, hr'⟩, hv⟩ => ⟨S, h1, hp, hr', hv⟩) le_rfl)
        (ji_mono (fun _ _ h => h) (by omega)) le_rfl hb
    · exact miniStateOk_vacuous (fun _ ⟨_, ⟨_, _, ⟨_, hr'⟩, _⟩, _⟩ => hr hr')

/-! ### Main loop -/

theorem bufOk_append {ptr k : ℕ} {done : List (Fin k → Bool)} {job : Fin k → Bool}
    {mem : List ℕ} (hb : BufOk ptr k done mem)
    (hnew : ∀ b, b < k → mem[ptr + 1 + done.length * k + b]? =
      some (if jobBit job b then 1 else 0)) :
    BufOk ptr k (done ++ [job]) mem := by
  intro a ha b hb'
  rw [List.length_append, List.length_singleton] at ha
  rw [List.getD_eq_getElem?_getD]
  by_cases h : a < done.length
  · rw [List.getElem?_append_left h, ← List.getD_eq_getElem?_getD]
    exact hb a h b hb'
  · have heq : a = done.length := by omega
    subst heq
    rw [List.getElem?_append_right le_rfl, Nat.sub_self]
    exact hnew b hb'

/-- Main-loop invariant after `r` iterations. -/
def PMain (cfg : MiniCfg) (db : ℕ → Bool) (ptr r : ℕ) (S : JS) (mem : List ℕ) : Prop :=
  ∃ done, JMem cfg db ptr done S mem ∧ S.go ≤ 1 ∧ S.pos ≤ (djVals cfg.M db).tot ∧
    S.cnt = done.length ∧ S.cnt + S.fuel ≤ (djVals cfg.M db).tot + 1 ∧
    r + S.fuel ≤ (djVals cfg.M db).tot + 1 ∧
    (S.go = 1 → done ++ extractJobStream (djW cfg.M) (natRoot200 cfg.M) (djObc cfg.M db)
      (djVals cfg.M db).tot S.pos S.fuel = jobsAll cfg.M db) ∧
    (S.go = 0 → done = jobsAll cfg.M db)

/-- Main-loop exit predicate. -/
def PMainExit (cfg : MiniCfg) (db : ℕ → Bool) (ptr : ℕ) (S : JS) (mem : List ℕ) : Prop :=
  JMem cfg db ptr (jobsAll cfg.M db) S mem ∧ S.cnt = (jobsAll cfg.M db).length

/-- Stop the main loop by setting `go := 0`. -/
theorem ji_stopGo {P : JS → List ℕ → Prop} {db : ℕ → Bool} {ptr r v : ℕ}
    (hMf : cfg.M < fp) (hpf : fp + 28 ≤ ptr) {Δ : ℕ}
    (hB : s0.mem.length + Δ + 414 ≤ cfg.maxMem)
    (hP : ∀ S mem, P S mem → ∃ done, JMem cfg db ptr done S mem ∧
      S.pos ≤ (djVals cfg.M db).tot ∧ S.cnt = done.length ∧
      S.cnt + S.fuel ≤ (djVals cfg.M db).tot + 1 ∧
      r + 1 + S.fuel ≤ (djVals cfg.M db).tot + 1 ∧ S.fuel < v ∧ done = jobsAll cfg.M db) :
    MiniStateOk lib (setB 21 (cE 0)) cfg dataBits witBits
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs (JG P) Δ)
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs
        (JG (fun S mem => PMain cfg db ptr (r + 1) S mem ∧ S.fuel < v)) (Δ + 410)) 20 := by
  have hM : cfg.M < ptr := by omega
  have l0 : 0 < 2 ^ cfg.W := Nat.pos_of_ne_zero (by positivity)
  have hmc : (cE 0).memCost ≤ 400 := by decide +kernel
  have htc : (cE 0).timeCost + 5 ≤ 20 := by decide +kernel
  intro code hext
  exact miniStateOk_mono (fun _ h => h) (fun _ h => h) htc
    (ji_setJ (lib := lib) (cfg := cfg) (s0 := s0) (witBits := witBits) (Mut := Mut)
      (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs) (P := P)
      (P' := fun S mem => PMain cfg db ptr (r + 1) S mem ∧ S.fuel < v)
      (i := 21) (e := cE 0) (Δ := Δ) (Δ' := Δ + 410)
      (fun S x => { S with go := x }) (fun _ _ => rfl) hmc hB le_rfl
      (fun _ _ _ _ => l0)
      (fun S mem _ hp hk => by
        obtain ⟨done, hj, hpos, hcnt, hcf, hrf, hfv, hdone⟩ := hP S mem hp
        exact ⟨⟨done, jMem_keep (frame_not_low hMf hpf) hM hj hk id,
          by change 0 ≤ 1; decide, hpos, hcnt, hcf, hrf,
          fun h => absurd (show 0 = 1 from h) (by decide), fun _ => hdone⟩, hfv⟩)) hext

/-- Stages of `writeJob`. -/
def WjS (cfg : MiniCfg) (db : ℕ → Bool) (ptr p0 c0 f0 len0 : ℕ)
    (done : List (Fin (natRoot200 cfg.M) → Bool)) : ℕ → JS → List ℕ → Prop
  | 0 => fun S mem => JMem cfg db ptr done S mem ∧ S.go = 1 ∧ S.pos = p0 ∧ S.cnt = c0 ∧
      S.fuel = f0 ∧ S.acc = len0
  | 1 => fun S mem => JMem cfg db ptr done S mem ∧ S.go = 1 ∧ S.pos = p0 ∧ S.cnt = c0 ∧
      S.fuel = f0 ∧ S.acc = len0 ∧ S.j = 0
  | 2 => fun S mem => JMem cfg db ptr (done ++ [jobAt cfg.M db p0 len0]) S mem ∧ S.go = 1 ∧
      S.pos = p0 ∧ S.cnt = c0 ∧ S.fuel = f0 ∧ S.acc = len0
  | _ => fun S mem => JMem cfg db ptr (done ++ [jobAt cfg.M db p0 len0]) S mem ∧ S.go = 1 ∧
      S.pos = p0 ∧ S.cnt = c0 + 1 ∧ S.fuel = f0 ∧ S.acc = len0

theorem writeJob_ok (hWid : JobsWidthOk cfg) {db : ℕ → Bool} {ptr p0 c0 f0 len0 r v : ℕ}
    {done : List (Fin (natRoot200 cfg.M) → Bool)} (hMf : cfg.M < fp) (hpf : fp + 28 ≤ ptr)
    (hs0ptr : s0.mem.length ≤ ptr) (hMut : ∀ j, j < jnA cfg.M db → Mut (ptr + j))
    (hc0 : c0 = done.length) (hcf : c0 + 1 + f0 ≤ (djVals cfg.M db).tot + 1)
    (hrf : r + 1 + f0 ≤ (djVals cfg.M db).tot + 1) (hfv : f0 < v)
    (hp0 : p0 + 1 + djW cfg.M + len0 ≤ (djVals cfg.M db).tot)
    (hextJ : (done ++ [jobAt cfg.M db p0 len0]) ++
      extractJobStream (djW cfg.M) (natRoot200 cfg.M) (djObc cfg.M db)
        (djVals cfg.M db).tot (p0 + 1 + djW cfg.M + len0) f0 = jobsAll cfg.M db)
    {Δ : ℕ} (hB : s0.mem.length + Δ + natRoot200 cfg.M * 1700 + 3000 ≤ cfg.maxMem) :
    MiniStateOk lib writeJob cfg dataBits witBits
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs
        (JG (WjS cfg db ptr p0 c0 f0 len0 done 0)) Δ)
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs
        (JG (fun S mem => PMain cfg db ptr (r + 1) S mem ∧ S.fuel < v))
        (Δ + natRoot200 cfg.M * 1700 + 2000))
      ((natRoot200 cfg.M + 1) * 420 + 200) := by
  have hM : cfg.M < ptr := by omega
  have hMW := cfg.hMW
  have hMaxW := cfg.hMaxW
  have htotM := tot_le_M cfg.M db
  have hM1W : cfg.M + 1 < 2 ^ cfg.W :=
    pW hWid.2.1 (by rw [Nat.pow_one, one_mul]; omega) (by norm_num) (by norm_num)
  have hc0t : c0 ≤ (djVals cfg.M db).tot := by omega
  have l0 : 0 < 2 ^ cfg.W := Nat.pos_of_ne_zero (by positivity)
  have l1 : 1 < 2 ^ cfg.W := lt_two_pow_W_of_le (by decide)
  let K := natRoot200 cfg.M
  let baseE := addE (addE (vE 17) (cE 1)) (mulE (vE 19) (vE 2))
  let posE := addE (addE (addE (vE 18) (cE 1)) (vE 1)) (vE 25)
  have hB0 : s0.mem.length + Δ + 3000 ≤ cfg.maxMem := Nat.le_trans (by omega) hB
  have hB1 : s0.mem.length + Δ + 414 ≤ cfg.maxMem := b_add (x := 0) hB0 (by decide)
  have hB2 : s0.mem.length + (Δ + 410) + 414 ≤ cfg.maxMem := b_add hB0 (by decide)
  have hB3 : s0.mem.length + (Δ + 820) + K * 1700 + 1730 ≤ cfg.maxMem := b_addk hB (by decide)
  have hB4 : s0.mem.length + (Δ + 820 + K * 1700 + 18) + 414 ≤ cfg.maxMem :=
    b_addk3 hB (by decide)
  have hB5 : s0.mem.length + (Δ + 820 + K * 1700 + 428) + 414 ≤ cfg.maxMem :=
    b_addk3 hB (by decide)
  have hD2 : Δ + 410 + 410 ≤ Δ + 820 := b_step (by decide)
  have hD4 : Δ + 820 + K * 1700 + 18 + 410 ≤ Δ + 820 + K * 1700 + 428 := b_step (by decide)
  have hD5 : Δ + 820 + K * 1700 + 428 + 410 ≤ Δ + K * 1700 + 2000 := d_addk (by decide)
  have hB410 : s0.mem.length + (Δ + 410) ≤ cfg.maxMem := b_add0 hB0 (by decide)
  have hmc1 : (cE 0).memCost ≤ 400 := by decide +kernel
  have hmc2 : baseE.memCost ≤ 400 := by decide +kernel
  have hmc4 : (addE (vE 19) (cE 1)).memCost ≤ 400 := by decide +kernel
  have hmc5 : posE.memCost ≤ 400 := by decide +kernel
  have htc : (cE 0).timeCost + 5 + (baseE.timeCost + 5 +
      ((addE (vE 19) (cE 1)).timeCost + 5 + (posE.timeCost + 5 + 0))) ≤ 200 := by decide +kernel
  have s1 : MiniStateOk _ _ _ _ _ _ _ _ := ji_setJ (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (P := WjS cfg db ptr p0 c0 f0 len0 done 0) (P' := WjS cfg db ptr p0 c0 f0 len0 done 1)
    (i := 26) (e := cE 0) (Δ := Δ) (Δ' := Δ + 410)
    (fun S x => { S with j := x }) (fun _ _ => rfl) hmc1 hB1 le_rfl (fun _ _ _ _ => l0)
    (fun _ _ _ ⟨hj, hgo, hpos, hcnt, hfuel, hacc⟩ hk =>
      ⟨jMem_keep (frame_not_low hMf hpf) hM hj hk id, hgo, hpos, hcnt, hfuel, hacc, rfl⟩)
  have s2 : MiniStateOk _ _ _ _ _ _ _ _ := ji_setJ (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (P := WjS cfg db ptr p0 c0 f0 len0 done 1) (P' := PJb cfg db ptr p0 c0 f0 len0 done 0)
    (i := 27) (e := baseE) (Δ := Δ + 410) (Δ' := Δ + 820)
    (fun S x => { S with base := x }) (fun _ _ => rfl) hmc2 hB2 hD2
    (fun S _ ⟨hj, _, _, hcnt, _, _, _⟩ hf => by
      have hptr := hj.1.ptr_eq
      have hk' := hj.1.2.2.1
      have hle := cells_add_le (by unfold jnA; omega) hj.2.2.1
      have hck : c0 * K ≤ (djVals cfg.M db).tot * K := Nat.mul_le_mul_right _ hc0t
      have hjn : 1 + (djVals cfg.M db).tot * K ≤ jnA cfg.M db := by
        change 1 + (djVals cfg.M db).tot * natRoot200 cfg.M ≤ _
        unfold jnA; rw [Nat.add_mul, Nat.one_mul]; omega
      have hml : ptr + jnA cfg.M db < 2 ^ cfg.W :=
        lt_of_le_of_lt (le_trans (le_trans hle hf.2.2) hB410) hMaxW
      have hptW : ptr + 1 + c0 * natRoot200 cfg.M < 2 ^ cfg.W := by
        change c0 * natRoot200 cfg.M ≤ (djVals cfg.M db).tot * natRoot200 cfg.M at hck
        change 1 + (djVals cfg.M db).tot * natRoot200 cfg.M ≤ jnA cfg.M db at hjn
        clear s1; omega
      refine ⟨bop_add, ⟨bop_add, trivial, l1,
          by change S.ptr + 1 < 2 ^ cfg.W; rw [hptr]; clear s1; omega⟩,
        ⟨bop_mul, trivial, trivial,
          by change S.cnt * S.k < 2 ^ cfg.W; rw [hcnt, hk']; clear s1; omega⟩,
        by change S.ptr + 1 + S.cnt * S.k < 2 ^ cfg.W
           rw [hptr, hcnt, hk']; exact hptW⟩)
    (fun S _ _ ⟨hj, hgo, hpos, hcnt, hfuel, hacc, hj0⟩ hk =>
      ⟨jMem_keep (frame_not_low hMf hpf) hM hj hk id, hgo, hpos, hcnt, hfuel, hacc,
        by change S.ptr + 1 + S.cnt * S.k = _; rw [hj.1.ptr_eq, hcnt, hj.1.2.2.1],
        hj0, Nat.zero_le _, fun _ hb => absurd hb (Nat.not_lt_zero _)⟩)
  have s3 : MiniStateOk lib _ cfg dataBits witBits
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs (JG (PJb cfg db ptr p0 c0 f0 len0 done 0))
        (Δ + 820))
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs (JG (WjS cfg db ptr p0 c0 f0 len0 done 2))
        (Δ + 820 + K * 1700 + 18))
      ((K + 1) * (9 + 400 + 2)) :=
    miniStateOk_mono
      (fun _ h => ⟨0, by rw [Nat.zero_mul, Nat.add_zero]; exact h⟩)
      (ji_mono (fun _ _ ⟨S, h1, hp⟩ => ⟨S, h1,
        ⟨hp.1.1, hp.1.2.1, hp.1.2.2.1, by simp [← hc0]; omega,
          bufOk_append hp.1.2.2.2.2 (hc0 ▸ hp.2.2.2.2.2.2.2.2.2)⟩,
        hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩) le_rfl)
      le_rfl (jobLoop_ok (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
        (witBits := witBits) (fp := fp) (s0 := s0) (vs := vs) (cs := cs)
        hWid hMf hpf hs0ptr hMut hc0 hc0t hp0 hB3)
  have s4 : MiniStateOk _ _ _ _ _ _ _ _ := ji_setJ (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (P := WjS cfg db ptr p0 c0 f0 len0 done 2) (P' := WjS cfg db ptr p0 c0 f0 len0 done 3)
    (i := 19) (e := addE (vE 19) (cE 1))
    (Δ := Δ + 820 + K * 1700 + 18) (Δ' := Δ + 820 + K * 1700 + 428)
    (fun S x => { S with cnt := x }) (fun _ _ => rfl) hmc4 hB4 hD4
    (fun S _ ⟨_, _, _, hcnt, _, _⟩ _ =>
      ⟨bop_add, trivial, l1, by change S.cnt + 1 < 2 ^ cfg.W; clear s1 s2 s3; omega⟩)
    (fun S _ _ ⟨hj, hgo, hpos, hcnt, hfuel, hacc⟩ hk =>
      ⟨jMem_keep (frame_not_low hMf hpf) hM hj hk id, hgo, hpos,
        by change S.cnt + 1 = c0 + 1; rw [hcnt], hfuel, hacc⟩)
  have s5 : MiniStateOk _ _ _ _ _ _ _ _ := ji_setJ (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (P := WjS cfg db ptr p0 c0 f0 len0 done 3)
    (P' := fun S mem => PMain cfg db ptr (r + 1) S mem ∧ S.fuel < v)
    (i := 18) (e := posE)
    (Δ := Δ + 820 + K * 1700 + 428) (Δ' := Δ + K * 1700 + 2000)
    (fun S x => { S with pos := x }) (fun _ _ => rfl) hmc5 hB5 hD5
    (fun S _ ⟨hj, _, hpos, _, _, hacc⟩ _ => by
      have hw := hj.1.2.1
      refine ⟨bop_add, ⟨bop_add, ⟨bop_add, trivial, l1,
          by change S.pos + 1 < 2 ^ cfg.W; clear s1 s2 s3 s4; omega⟩, trivial,
          by change S.pos + 1 + S.w < 2 ^ cfg.W; clear s1 s2 s3 s4; omega⟩, trivial,
        by change S.pos + 1 + S.w + S.acc < 2 ^ cfg.W; clear s1 s2 s3 s4; omega⟩)
    (fun S _ _ ⟨hj, hgo, hpos, hcnt, hfuel, hacc⟩ hk => by
      have hp' : S.pos + 1 + S.w + S.acc = p0 + 1 + djW cfg.M + len0 := by
        rw [hpos, hj.1.2.1, hacc]
      refine ⟨⟨done ++ [jobAt cfg.M db p0 len0],
        jMem_keep (frame_not_low hMf hpf) hM hj hk id,
        by change S.go ≤ 1; omega,
        by change S.pos + 1 + S.w + S.acc ≤ _; omega,
        by change S.cnt = _; simp [hcnt, hc0],
        by change S.cnt + S.fuel ≤ _; clear s1 s2 s3 s4; omega,
        by change r + 1 + S.fuel ≤ _; clear s1 s2 s3 s4; omega,
        fun _ => by
          change _ ++ extractJobStream _ _ _ _ (S.pos + 1 + S.w + S.acc) _ = _
          rw [hp', hfuel]; exact hextJ,
        fun h => absurd (hgo.symm.trans (show S.go = 0 from h)) (by decide)⟩,
        by change S.fuel < v; rw [hfuel]; exact hfv⟩)
  intro code hext
  exact miniStateOk_mono (fun _ h => h) (fun _ h => h)
    (by have : (K + 1) * (9 + 400 + 2) ≤ (K + 1) * 420 := Nat.mul_le_mul_left _ (by decide)
        clear s1 s2 s3 s4 s5; omega)
    (miniStateOk_seq s1 (miniStateOk_seq s2 (miniStateOk_seq s3 (miniStateOk_seq s4
      (miniStateOk_seq s5 miniStateOk_nil))))) hext

/-- Stages of `readJob`. -/
def RjS (cfg : MiniCfg) (db : ℕ → Bool) (ptr p0 c0 f0 : ℕ)
    (done : List (Fin (natRoot200 cfg.M) → Bool)) : ℕ → JS → List ℕ → Prop
  | 0 => fun S mem => JMem cfg db ptr done S mem ∧ S.go = 1 ∧ S.pos = p0 ∧ S.cnt = c0 ∧
      S.fuel = f0
  | 1 => fun S mem => JMem cfg db ptr done S mem ∧ S.go = 1 ∧ S.pos = p0 ∧ S.cnt = c0 ∧
      S.fuel = f0 ∧ S.t = 0
  | _ => fun S mem => JMem cfg db ptr done S mem ∧ S.go = 1 ∧ S.pos = p0 ∧ S.cnt = c0 ∧
      S.fuel = f0 ∧ S.acc = readBigEndian (djW cfg.M) (djObc cfg.M db) (p0 + 1) ∧
      S.b = (1 - b2n (natRoot200 cfg.M < readBigEndian (djW cfg.M) (djObc cfg.M db) (p0 + 1))) *
        (1 - b2n ((djVals cfg.M db).tot <
          p0 + 1 + djW cfg.M + readBigEndian (djW cfg.M) (djObc cfg.M db) (p0 + 1)))

theorem readJob_ok (hWid : JobsWidthOk cfg) {db : ℕ → Bool} {ptr p0 c0 f0 r v : ℕ}
    {done : List (Fin (natRoot200 cfg.M) → Bool)} (hMf : cfg.M < fp) (hpf : fp + 28 ≤ ptr)
    (hs0ptr : s0.mem.length ≤ ptr) (hMut : ∀ j, j < jnA cfg.M db → Mut (ptr + j))
    (hc0 : c0 = done.length) (hcf : c0 + 1 + f0 ≤ (djVals cfg.M db).tot + 1)
    (hrf : r + 1 + f0 ≤ (djVals cfg.M db).tot + 1) (hfv : f0 < v)
    (hp0lt : p0 < (djVals cfg.M db).tot) (hb0 : djObc cfg.M db p0 = true)
    (hp0 : p0 + 1 + djW cfg.M ≤ (djVals cfg.M db).tot)
    (hextJ : done ++ extractJobStream (djW cfg.M) (natRoot200 cfg.M) (djObc cfg.M db)
      (djVals cfg.M db).tot p0 (f0 + 1) = jobsAll cfg.M db)
    {Δ : ℕ} (hB : s0.mem.length + Δ + (djW cfg.M + natRoot200 cfg.M) * 1700 + 5000 ≤ cfg.maxMem) :
    MiniStateOk lib readJob cfg dataBits witBits
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs (JG (RjS cfg db ptr p0 c0 f0 done 0)) Δ)
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs
        (JG (fun S mem => PMain cfg db ptr (r + 1) S mem ∧ S.fuel < v))
        (Δ + (djW cfg.M + natRoot200 cfg.M) * 1700 + 3500))
      ((djW cfg.M + 1) * 420 + (natRoot200 cfg.M + 1) * 420 + 500) := by
  have hM : cfg.M < ptr := by omega
  have hMW := cfg.hMW
  have htotM := tot_le_M cfg.M db
  have l0 : 0 < 2 ^ cfg.W := Nat.pos_of_ne_zero (by positivity)
  have l1 : 1 < 2 ^ cfg.W := lt_two_pow_W_of_le (by decide)
  let W := djW cfg.M
  let K := natRoot200 cfg.M
  let len0 := readBigEndian W (djObc cfg.M db) (p0 + 1)
  have hlenW : p0 + 1 + W + len0 < 2 ^ cfg.W := by
    have h1 : len0 < 2 ^ W := readBigEndian_lt_two_pow W (djObc cfg.M db) (p0 + 1)
    have h2 : cfg.M ≤ 2 * 2 ^ W := M_le_two_mul_pow_djW cfg.M
    have h3 : 2 ^ (W + 2) ≤ 2 ^ cfg.W := two_pow_djW_lt hWid.1 2 (by decide)
    rw [Nat.pow_succ, Nat.pow_succ] at h3
    omega
  have hB0 : s0.mem.length + Δ + 5000 ≤ cfg.maxMem := Nat.le_trans (by omega) hB
  have hBW : s0.mem.length + Δ + W * 1700 + 5000 ≤ cfg.maxMem := b_w_le_wk hB
  have hB1 : s0.mem.length + Δ + 414 ≤ cfg.maxMem := b_add (x := 0) hB0 (by decide)
  have hB2 : s0.mem.length + (Δ + 410) + 414 ≤ cfg.maxMem := b_add hB0 (by decide)
  have hB3 : s0.mem.length + (Δ + 820) + W * 1700 + 1730 ≤ cfg.maxMem := b_addk hBW (by decide)
  have hB4 : s0.mem.length + (Δ + 820 + W * 1700 + 18) + 414 ≤ cfg.maxMem :=
    b_addk3 hBW (by decide)
  have hvc : (vE 23).memCost ≤ 20 := by decide +kernel
  have hB5 : s0.mem.length + (Δ + 820 + W * 1700 + 428) + (vE 23).memCost + 12 ≤ cfg.maxMem := by
    rw [Nat.add_assoc (s0.mem.length + _)]; exact b_addk3 hBW (by decide +kernel)
  have hBt : s0.mem.length + (Δ + 820 + W * 1700 + 428 + (vE 23).memCost) + 414 ≤ cfg.maxMem := by
    rw [Nat.add_assoc (Δ + 820 + W * 1700)]; exact b_addk3 hBW (by decide +kernel)
  have hBe : s0.mem.length + (Δ + 820 + W * 1700 + 428 + (vE 23).memCost) + K * 1700 + 3000 ≤
      cfg.maxMem := b_wk_be hB (by decide +kernel)
  have hBq : s0.mem.length + (Δ + (W + K) * 1700 + 3500) + 4 ≤ cfg.maxMem :=
    b_addk0 hB (by decide)
  have hD2 : Δ + 410 + 410 ≤ Δ + 820 := b_step (by decide)
  have hD4 : Δ + 820 + W * 1700 + 18 + 410 ≤ Δ + 820 + W * 1700 + 428 := b_step (by decide)
  have hDt : Δ + 820 + W * 1700 + 428 + (vE 23).memCost + 410 ≤ Δ + (W + K) * 1700 + 3500 := by
    rw [Nat.add_assoc (Δ + 820 + W * 1700) 428]
    exact Nat.le_trans (d_addk (by decide +kernel))
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _)
        _)
  have hDe : Δ + 820 + W * 1700 + 428 + (vE 23).memCost + K * 1700 + 2000 ≤
      Δ + (W + K) * 1700 + 3500 := by
    rw [Nat.add_assoc (Δ + 820 + W * 1700) 428]
    exact d_wk_e (by decide +kernel)
  have hmc0 : (cE 0).memCost ≤ 400 := by decide +kernel
  have hmc4 : okLenE.memCost ≤ 400 := by decide +kernel
  have htc : (cE 0).timeCost + 5 + ((cE 0).timeCost + 5 + (okLenE.timeCost + 5 +
      ((vE 23).timeCost + 2))) ≤ 250 := by decide +kernel
  have hsucc : done ++ (if len0 ≤ K ∧ p0 + 1 + W + len0 ≤ (djVals cfg.M db).tot then
      jobAt cfg.M db p0 len0 :: extractJobStream W K (djObc cfg.M db)
        (djVals cfg.M db).tot (p0 + 1 + W + len0) f0 else []) = jobsAll cfg.M db := by
    rw [extractJobStream_succ, if_pos ⟨hp0lt, hb0, hp0⟩] at hextJ
    exact hextJ
  have hcond : ∀ h : len0 ≤ K ∧ p0 + 1 + W + len0 ≤ (djVals cfg.M db).tot,
      (done ++ [jobAt cfg.M db p0 len0]) ++ extractJobStream W K (djObc cfg.M db)
        (djVals cfg.M db).tot (p0 + 1 + W + len0) f0 = jobsAll cfg.M db := by
    intro h; rw [if_pos h] at hsucc; simpa [List.append_assoc] using hsucc
  have hcondN : ¬ (len0 ≤ K ∧ p0 + 1 + W + len0 ≤ (djVals cfg.M db).tot) →
      done = jobsAll cfg.M db := by
    intro h; rw [if_neg h, List.append_nil] at hsucc; exact hsucc
  have s1 : MiniStateOk _ _ _ _ _ _ _ _ := ji_setJ (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (P := RjS cfg db ptr p0 c0 f0 done 0) (P' := RjS cfg db ptr p0 c0 f0 done 1)
    (i := 24) (e := cE 0) (Δ := Δ) (Δ' := Δ + 410)
    (fun S x => { S with t := x }) (fun _ _ => rfl) hmc0 hB1 le_rfl (fun _ _ _ _ => l0)
    (fun _ _ _ ⟨hj, hgo, hpos, hcnt, hfuel⟩ hk =>
      ⟨jMem_keep (frame_not_low hMf hpf) hM hj hk id, hgo, hpos, hcnt, hfuel, rfl⟩)
  have s2 : MiniStateOk _ _ _ _ _ _ _ _ := ji_setJ (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (P := RjS cfg db ptr p0 c0 f0 done 1) (P' := PRd cfg db ptr p0 c0 f0 done 0)
    (i := 25) (e := cE 0) (Δ := Δ + 410) (Δ' := Δ + 820)
    (fun S x => { S with acc := x }) (fun _ _ => rfl) hmc0 hB2 hD2 (fun _ _ _ _ => l0)
    (fun _ _ _ ⟨hj, hgo, hpos, hcnt, hfuel, ht0⟩ hk =>
      ⟨jMem_keep (frame_not_low hMf hpf) hM hj hk id, hgo, hpos, hcnt, hfuel, ht0,
        Nat.zero_le _, rfl⟩)
  have s3 : MiniStateOk lib _ cfg dataBits witBits
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs (JG (PRd cfg db ptr p0 c0 f0 done 0)) (Δ + 820))
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs (JG (PRd cfg db ptr p0 c0 f0 done W))
        (Δ + 820 + W * 1700 + 18))
      ((W + 1) * (9 + 400 + 2)) :=
    miniStateOk_mono (fun _ h => ⟨0, by rw [Nat.zero_mul, Nat.add_zero]; exact h⟩) (fun _ h => h)
      le_rfl (readLoop_ok (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
        (witBits := witBits) (fp := fp) (s0 := s0) (vs := vs) (cs := cs) hWid hMf hpf hp0 hB3)
  have s4 : MiniStateOk _ _ _ _ _ _ _ _ := ji_setJ (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (P := PRd cfg db ptr p0 c0 f0 done W) (P' := RjS cfg db ptr p0 c0 f0 done 2)
    (i := 23) (e := okLenE)
    (Δ := Δ + 820 + W * 1700 + 18) (Δ' := Δ + 820 + W * 1700 + 428)
    (fun S x => { S with b := x }) (fun _ _ => rfl) hmc4 hB4 hD4
    (fun S _ ⟨hj, _, hpos, _, _, _, _, hacc⟩ _ => by
      have hw := hj.1.2.1
      refine ⟨bop_mul, ⟨bop_sub, l1, ⟨bop_lt, trivial, trivial, trivial⟩, trivial⟩,
        ⟨bop_sub, l1, ⟨bop_lt, trivial, ⟨bop_add, ⟨bop_add, ⟨bop_add, trivial, l1,
          by change S.pos + 1 < 2 ^ cfg.W; clear s1 s2 s3; omega⟩, trivial,
          by change S.pos + 1 + S.w < 2 ^ cfg.W; clear s1 s2 s3; omega⟩, trivial,
          by change S.pos + 1 + S.w + S.acc < 2 ^ cfg.W; clear s1 s2 s3; omega⟩, trivial⟩,
          trivial⟩,
        by
          change (1 - b2n (S.k < S.acc)) * (1 - b2n (S.tot < S.pos + 1 + S.w + S.acc)) < 2 ^ cfg.W
          exact lt_of_le_of_lt (le1_mul (one_sub_le_one _) (one_sub_le_one _))
            (lt_two_pow_W_of_le (by decide))⟩)
    (fun S _ _ ⟨hj, hgo, hpos, hcnt, hfuel, _, _, hacc⟩ hk =>
      ⟨jMem_keep (frame_not_low hMf hpf) hM hj hk id, hgo, hpos, hcnt, hfuel, hacc,
        by
          change (1 - b2n (S.k < S.acc)) * (1 - b2n (S.tot < S.pos + 1 + S.w + S.acc)) = _
          rw [hj.1.2.2.1, hj.1.2.1, hj.1.tot_eq, hpos, hacc]⟩)
  let QPost : JS → List ℕ → Prop := fun S mem => PMain cfg db ptr (r + 1) S mem ∧ S.fuel < v
  let PIfT : JS → List ℕ → Prop := fun S mem => RjS cfg db ptr p0 c0 f0 done 2 S mem ∧ S.b = 0
  let PIfE : JS → List ℕ → Prop := fun S mem => RjS cfg db ptr p0 c0 f0 done 2 S mem ∧ S.b ≠ 0
  let Δif := Δ + 820 + W * 1700 + 428 + (vE 23).memCost
  have sThen : MiniStateOk lib _ cfg dataBits witBits
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs (JG PIfT) Δif)
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs (JG QPost)
        (Δ + (W + K) * 1700 + 3500)) 20 :=
    miniStateOk_mono (fun _ h => h) (ji_mono (fun _ _ h => h) hDt) le_rfl
      (ji_stopGo (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
        (witBits := witBits) (fp := fp) (s0 := s0) (vs := vs) (cs := cs) (P := PIfT)
        (r := r) (v := v) hMf hpf hBt (fun _ _ ⟨⟨hj, _, hpos, hcnt, hfuel, _, hb⟩, hz⟩ =>
        ⟨done, hj, hpos ▸ Nat.le_of_lt hp0lt, hcnt.trans hc0,
          by clear s1 s2 s3 s4; omega, by clear s1 s2 s3 s4; omega, hfuel ▸ hfv,
          hcondN (fun ⟨h1, h2⟩ => by
            rw [b2n_eq_zero.mpr (Nat.not_lt.mpr h1), b2n_eq_zero.mpr (Nat.not_lt.mpr h2)] at hb
            exact absurd (hb.symm.trans hz) (by decide))⟩))
  have sElse : MiniStateOk lib writeJob cfg dataBits witBits
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs (JG PIfE) Δif)
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs (JG QPost)
        (Δ + (W + K) * 1700 + 3500)) ((K + 1) * 420 + 200) := by
    by_cases hok : len0 ≤ K ∧ p0 + 1 + W + len0 ≤ (djVals cfg.M db).tot
    · exact miniStateOk_mono
        (ji_mono (fun _ _ ⟨S, h1, ⟨⟨hj, hgo, hpos, hcnt, hfuel, hacc, _⟩, _⟩⟩ =>
          ⟨S, h1, hj, hgo, hpos, hcnt, hfuel, hacc⟩) le_rfl)
        (ji_mono (fun _ _ h => h) hDe) le_rfl
        (writeJob_ok (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
          (witBits := witBits) (fp := fp) (s0 := s0) (vs := vs) (cs := cs)
          hWid hMf hpf hs0ptr hMut hc0 hcf hrf hfv hok.2 (hcond hok) hBe)
    · exact miniStateOk_vacuous (fun _ ⟨_, ⟨_, _, ⟨_, _, _, _, _, _, hb⟩, hnz⟩, _⟩ => by
        apply hnz; rw [hb]
        by_cases h1 : K < len0
        · rw [b2n_eq_one.mpr h1]; simp
        · have h2 : (djVals cfg.M db).tot < p0 + 1 + djW cfg.M + len0 :=
            Nat.lt_of_not_ge (fun h => hok ⟨Nat.le_of_not_lt h1, h⟩)
          rw [b2n_eq_one.mpr h2]; simp)
  have s5 : MiniStateOk _ _ _ _ _ _ _ _ := ji_ifJ (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (P := RjS cfg db ptr p0 c0 f0 done 2) (PT := PIfT) (PE := PIfE)
    (condE := vE 23) (Δ := Δ + 820 + W * 1700 + 428)
    hB5 (fun _ _ _ _ => trivial)
    (fun S _ _ ⟨hj, hgo, hpos, hcnt, hfuel, hacc, hb⟩ hc hk =>
      ⟨⟨jMem_keep false_not_low hM hj hk id, hgo, hpos, hcnt, hfuel, hacc, hb⟩, hc⟩)
    (fun S _ _ ⟨hj, hgo, hpos, hcnt, hfuel, hacc, hb⟩ hc hk =>
      ⟨⟨jMem_keep false_not_low hM hj hk id, hgo, hpos, hcnt, hfuel, hacc, hb⟩, hc⟩)
    sThen sElse (ji_safe hBq) ji_pc
  intro code hext
  exact miniStateOk_mono (fun _ h => h) (fun _ h => h)
    (by
      have h1 : (W + 1) * (9 + 400 + 2) ≤ (W + 1) * 420 := Nat.mul_le_mul_left _ (by decide)
      clear s1 s2 s3 s4 sThen sElse s5; omega)
    (miniStateOk_seq s1 (miniStateOk_seq s2 (miniStateOk_seq s3 (miniStateOk_seq s4
      (miniStateOk_seq s5 miniStateOk_nil))))) hext

/-- Stages of `mainBody`. -/
def MbS (cfg : MiniCfg) (db : ℕ → Bool) (ptr p0 c0 f0 : ℕ)
    (done : List (Fin (natRoot200 cfg.M) → Bool)) : ℕ → JS → List ℕ → Prop
  | 0 => fun S mem => JMem cfg db ptr done S mem ∧ S.go = 1 ∧ S.pos = p0 ∧ S.cnt = c0 ∧
      S.fuel = f0 + 1
  | 1 => fun S mem => JMem cfg db ptr done S mem ∧ S.go = 1 ∧ S.pos = p0 ∧ S.cnt = c0 ∧
      S.fuel = f0
  | 2 => fun S mem => JMem cfg db ptr done S mem ∧ S.go = 1 ∧ S.pos = p0 ∧ S.cnt = c0 ∧
      S.fuel = f0 ∧ S.q = djQc (djVals cfg.M db) p0
  | 3 => fun S mem => JMem cfg db ptr done S mem ∧ S.go = 1 ∧ S.pos = p0 ∧ S.cnt = c0 ∧
      S.fuel = f0 ∧ S.b = (if djObc cfg.M db p0 then 1 else 0)
  | _ => fun S mem => JMem cfg db ptr done S mem ∧ S.go = 1 ∧ S.pos = p0 ∧ S.cnt = c0 ∧
      S.fuel = f0 ∧ S.b = b2n (p0 < (djVals cfg.M db).tot) *
        (if djObc cfg.M db p0 then 1 else 0) *
        (1 - b2n ((djVals cfg.M db).tot < p0 + 1 + djW cfg.M))

/-- Per-iteration memory budget of the main loop. -/
def mainStepD (M : ℕ) : ℕ := (djW M + natRoot200 M) * 1700 + 7000

/-- Per-iteration time budget of the main loop. -/
def mainStepT (M : ℕ) : ℕ := (djW M + natRoot200 M + 2) * 420 + 1000

theorem mainBody_step_ok (hWid : JobsWidthOk cfg) {db : ℕ → Bool} {ptr p0 c0 f0 r : ℕ}
    {done : List (Fin (natRoot200 cfg.M) → Bool)} (hMf : cfg.M < fp) (hpf : fp + 28 ≤ ptr)
    (hs0ptr : s0.mem.length ≤ ptr) (hMut : ∀ j, j < jnA cfg.M db → Mut (ptr + j))
    (hp0le : p0 ≤ (djVals cfg.M db).tot) (hc0 : c0 = done.length)
    (hcf : c0 + 1 + f0 ≤ (djVals cfg.M db).tot + 1)
    (hrf : r + 1 + f0 ≤ (djVals cfg.M db).tot + 1)
    (hextJ : done ++ extractJobStream (djW cfg.M) (natRoot200 cfg.M) (djObc cfg.M db)
      (djVals cfg.M db).tot p0 (f0 + 1) = jobsAll cfg.M db)
    {Δ : ℕ} (hB : s0.mem.length + Δ + (djW cfg.M + natRoot200 cfg.M) * 1700 + 6700 ≤ cfg.maxMem) :
    MiniStateOk lib mainBody cfg dataBits witBits
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs (JG (MbS cfg db ptr p0 c0 f0 done 0)) Δ)
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs
        (JG (fun S mem => PMain cfg db ptr (r + 1) S mem ∧ S.fuel < f0 + 1))
        (Δ + (djW cfg.M + natRoot200 cfg.M) * 1700 + 5500))
      (mainStepT cfg.M) := by
  have hM : cfg.M < ptr := by omega
  have hMW := cfg.hMW
  have htotM := tot_le_M cfg.M db
  have l1 : 1 < 2 ^ cfg.W := lt_two_pow_W_of_le (by decide)
  have l2 : 2 < 2 ^ cfg.W := lt_two_pow_W_of_le (by decide)
  let W := djW cfg.M
  let K := natRoot200 cfg.M
  have hpwW : p0 + 1 + W < 2 ^ cfg.W := by
    have h1 : W ≤ 64 * (cfg.M + 2) := by
      have := djW_le_B cfg.M; rw [Nat.pow_one] at this; exact this
    have h2 : p0 + 1 + W ≤ 66 * (cfg.M + 2) ^ 1 := by rw [Nat.pow_one]; omega
    exact pW hWid.2.1 h2 (by norm_num) (by norm_num)
  have hB0 : s0.mem.length + Δ + 6700 ≤ cfg.maxMem := Nat.le_trans (by omega) hB
  have hB1 : s0.mem.length + Δ + 414 ≤ cfg.maxMem := b_add (x := 0) hB0 (by decide)
  have hB2 : s0.mem.length + (Δ + 410) + 414 ≤ cfg.maxMem := b_add hB0 (by decide)
  have hB3 : s0.mem.length + (Δ + 820) + 414 ≤ cfg.maxMem := b_add hB0 (by decide)
  have hB4 : s0.mem.length + (Δ + 1230) + 414 ≤ cfg.maxMem := b_add hB0 (by decide)
  have hvc : (vE 23).memCost ≤ 20 := by decide +kernel
  have hB5 : s0.mem.length + (Δ + 1640) + (vE 23).memCost + 12 ≤ cfg.maxMem := by
    rw [Nat.add_assoc (s0.mem.length + _)]; exact b_add hB0 (by decide +kernel)
  have hBt : s0.mem.length + (Δ + 1640 + (vE 23).memCost) + 414 ≤ cfg.maxMem := by
    rw [Nat.add_assoc Δ]; exact b_add hB0 (by decide +kernel)
  have hBe : s0.mem.length + (Δ + 1640 + (vE 23).memCost) + (W + K) * 1700 + 5000 ≤ cfg.maxMem := by
    rw [Nat.add_assoc Δ]; exact b_addk hB (by decide +kernel)
  have hBq : s0.mem.length + (Δ + (W + K) * 1700 + 5500) + 4 ≤ cfg.maxMem :=
    b_addk0 hB (by decide)
  have hD2 : Δ + 410 + 410 ≤ Δ + 820 := b_step (by decide)
  have hD3 : Δ + 820 + 410 ≤ Δ + 1230 := b_step (by decide)
  have hD4 : Δ + 1230 + 410 ≤ Δ + 1640 := b_step (by decide)
  have hDt : Δ + 1640 + (vE 23).memCost + 410 ≤ Δ + (W + K) * 1700 + 5500 :=
    d_wk_0 (by decide +kernel)
  have hDe : Δ + 1640 + (vE 23).memCost + (W + K) * 1700 + 3500 ≤
      Δ + (W + K) * 1700 + 5500 := by
    rw [Nat.add_assoc Δ]; exact d_addk2 (by decide +kernel)
  have hmc1 : (subE (vE 20) (cE 1)).memCost ≤ 400 := by decide +kernel
  have hmc2 : (qE (vE 18)).memCost ≤ 400 := by decide +kernel
  have hmc3 : bitE.memCost ≤ 400 := by decide +kernel
  have hmc4 : hbE.memCost ≤ 400 := by decide +kernel
  have htc : (subE (vE 20) (cE 1)).timeCost + 5 + ((qE (vE 18)).timeCost + 5 +
      (bitE.timeCost + 5 + (hbE.timeCost + 5 + ((vE 23).timeCost + 2)))) ≤ 400 := by
    decide +kernel
  have hstop : ¬ (p0 < (djVals cfg.M db).tot ∧ djObc cfg.M db p0 = true ∧
      p0 + 1 + W ≤ (djVals cfg.M db).tot) → done = jobsAll cfg.M db := by
    intro h
    rw [extractJobStream_succ, if_neg h, List.append_nil] at hextJ
    exact hextJ
  have s1 : MiniStateOk _ _ _ _ _ _ _ _ := ji_setJ (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (P := MbS cfg db ptr p0 c0 f0 done 0) (P' := MbS cfg db ptr p0 c0 f0 done 1)
    (i := 20) (e := subE (vE 20) (cE 1)) (Δ := Δ) (Δ' := Δ + 410)
    (fun S x => { S with fuel := x }) (fun _ _ => rfl) hmc1 hB1 le_rfl
    (fun _ _ _ _ => ⟨bop_sub, trivial, l1, trivial⟩)
    (fun S _ _ ⟨hj, hgo, hpos, hcnt, hfuel⟩ hk =>
      ⟨jMem_keep (frame_not_low hMf hpf) hM hj hk id, hgo, hpos, hcnt,
        by change S.fuel - 1 = f0; rw [hfuel]; exact Nat.add_sub_cancel f0 1⟩)
  have s2 : MiniStateOk _ _ _ _ _ _ _ _ := ji_setJ (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (P := MbS cfg db ptr p0 c0 f0 done 1) (P' := MbS cfg db ptr p0 c0 f0 done 2)
    (i := 22) (e := qE (vE 18)) (Δ := Δ + 410) (Δ' := Δ + 820)
    (fun S x => { S with q := x }) (fun _ _ => rfl) hmc2 hB2 hD2
    (fun S s ⟨hj, _, hpos, _, _⟩ _ =>
      (qE_ok hWid hj.1 (xE := vE 18) (x := p0) (witBits := witBits) (mem := s.mem)
        trivial hpos hp0le).1)
    (fun S mem _ ⟨hj, hgo, hpos, hcnt, hfuel⟩ hk =>
      ⟨jMem_keep (frame_not_low hMf hpf) hM hj hk id, hgo, hpos, hcnt, hfuel,
        (qE_ok hWid hj.1 (xE := vE 18) (x := p0) (witBits := witBits) (mem := mem)
          trivial hpos hp0le).2.1⟩)
  have s3 : MiniStateOk _ _ _ _ _ _ _ _ := ji_setJ (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (P := MbS cfg db ptr p0 c0 f0 done 2) (P' := MbS cfg db ptr p0 c0 f0 done 3)
    (i := 23) (e := bitE) (Δ := Δ + 820) (Δ' := Δ + 1230)
    (fun S x => { S with b := x }) (fun _ _ => rfl) hmc3 hB3 hD3
    (fun _ _ ⟨hj, _, _, _, _, hq⟩ _ =>
      (bitE_ok (witBits := witBits) hj.1.1 hj.2.1 (hq ▸ djQc_lt hWid hj.1 hp0le)).1)
    (fun _ _ _ ⟨hj, hgo, hpos, hcnt, hfuel, hq⟩ hk =>
      ⟨jMem_keep (frame_not_low hMf hpf) hM hj hk id, hgo, hpos, hcnt, hfuel,
        (bitE_ok (witBits := witBits) hj.1.1 hj.2.1
          (hq ▸ djQc_lt hWid hj.1 hp0le)).2.trans (hq ▸ obVal_eq cfg db p0)⟩)
  have s4 : MiniStateOk _ _ _ _ _ _ _ _ := ji_setJ (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (P := MbS cfg db ptr p0 c0 f0 done 3) (P' := MbS cfg db ptr p0 c0 f0 done 4)
    (i := 23) (e := hbE) (Δ := Δ + 1230) (Δ' := Δ + 1640)
    (fun S x => { S with b := x }) (fun _ _ => rfl) hmc4 hB4 hD4
    (fun S _ ⟨hj, _, hpos, _, _, hb⟩ _ => by
      have hw := hj.1.2.1
      have hb1 : S.b ≤ 1 := by rw [hb]; split_ifs <;> decide
      have hm1 : b2n (S.pos < S.tot) * S.b ≤ 1 := le1_mul (b2n_le_one _) hb1
      have hm2 : b2n (S.pos < S.tot) * S.b * (1 - b2n (S.tot < S.pos + 1 + S.w)) ≤ 1 :=
        le1_mul hm1 (one_sub_le_one _)
      refine ⟨bop_mul, ⟨bop_mul, ⟨bop_lt, trivial, trivial, trivial⟩, trivial,
          lt_of_le_of_lt hm1 l1⟩,
        ⟨bop_sub, l1, ⟨bop_lt, trivial, ⟨bop_add, ⟨bop_add, trivial, l1,
          by change S.pos + 1 < 2 ^ cfg.W; clear s1 s2 s3; omega⟩, trivial,
          by change S.pos + 1 + S.w < 2 ^ cfg.W; clear s1 s2 s3; omega⟩, trivial⟩, trivial⟩,
        lt_of_le_of_lt hm2 l1⟩)
    (fun S _ _ ⟨hj, hgo, hpos, hcnt, hfuel, hb⟩ hk =>
      ⟨jMem_keep (frame_not_low hMf hpf) hM hj hk id, hgo, hpos, hcnt, hfuel,
        by
          change b2n (S.pos < S.tot) * S.b * (1 - b2n (S.tot < S.pos + 1 + S.w)) = _
          rw [hpos, hj.1.tot_eq, hb, hj.1.2.1]⟩)
  let QPost : JS → List ℕ → Prop := fun S mem => PMain cfg db ptr (r + 1) S mem ∧ S.fuel < f0 + 1
  let PIfT : JS → List ℕ → Prop := fun S mem => MbS cfg db ptr p0 c0 f0 done 4 S mem ∧ S.b = 0
  let PIfE : JS → List ℕ → Prop := fun S mem => MbS cfg db ptr p0 c0 f0 done 4 S mem ∧ S.b ≠ 0
  let Δif := Δ + 1640 + (vE 23).memCost
  have sThen : MiniStateOk lib _ cfg dataBits witBits
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs (JG PIfT) Δif)
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs (JG QPost)
        (Δ + (W + K) * 1700 + 5500)) 20 :=
    miniStateOk_mono (fun _ h => h) (ji_mono (fun _ _ h => h) hDt) le_rfl
      (ji_stopGo (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
        (witBits := witBits) (fp := fp) (s0 := s0) (vs := vs) (cs := cs) (P := PIfT)
        (r := r) (v := f0 + 1) hMf hpf hBt (fun _ _ ⟨⟨hj, _, hpos, hcnt, hfuel, hb⟩, hz⟩ =>
        ⟨done, hj, hpos ▸ hp0le, hcnt.trans hc0, by clear s1 s2 s3 s4; omega,
          by clear s1 s2 s3 s4; omega, hfuel ▸ Nat.lt_succ_self f0,
          hstop (fun ⟨h1, h2, h3⟩ => by
            rw [b2n_eq_one.mpr h1, if_pos h2, b2n_eq_zero.mpr (Nat.not_lt.mpr h3)] at hb
            exact absurd (hb.symm.trans hz) (by decide))⟩))
  have sElse : MiniStateOk lib readJob cfg dataBits witBits
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs (JG PIfE) Δif)
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs (JG QPost)
        (Δ + (W + K) * 1700 + 5500)) ((W + 1) * 420 + (K + 1) * 420 + 500) := by
    by_cases hok : p0 < (djVals cfg.M db).tot ∧ djObc cfg.M db p0 = true ∧
        p0 + 1 + W ≤ (djVals cfg.M db).tot
    · exact miniStateOk_mono
        (ji_mono (fun _ _ ⟨S, h1, ⟨⟨hj, hgo, hpos, hcnt, hfuel, _⟩, _⟩⟩ =>
          ⟨S, h1, hj, hgo, hpos, hcnt, hfuel⟩) le_rfl)
        (ji_mono (fun _ _ h => h) hDe) le_rfl
        (readJob_ok (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
          (witBits := witBits) (fp := fp) (s0 := s0) (vs := vs) (cs := cs)
          hWid hMf hpf hs0ptr hMut hc0 hcf hrf (Nat.lt_succ_self f0)
          hok.1 hok.2.1 hok.2.2 hextJ hBe)
    · exact miniStateOk_vacuous (fun _ ⟨_, ⟨_, _, ⟨_, _, _, _, _, hb⟩, hnz⟩, _⟩ => by
        apply hnz; rw [hb]
        by_cases h1 : p0 < (djVals cfg.M db).tot
        · by_cases h2 : djObc cfg.M db p0 = true
          · have h3 : (djVals cfg.M db).tot < p0 + 1 + djW cfg.M :=
              Nat.lt_of_not_ge (fun h => hok ⟨h1, h2, h⟩)
            rw [b2n_eq_one.mpr h3]; simp
          · rw [if_neg h2]; simp
        · rw [b2n_eq_zero.mpr h1]; simp)
  have s5 : MiniStateOk _ _ _ _ _ _ _ _ := ji_ifJ (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (P := MbS cfg db ptr p0 c0 f0 done 4) (PT := PIfT) (PE := PIfE)
    (condE := vE 23) (Δ := Δ + 1640)
    hB5 (fun _ _ _ _ => trivial)
    (fun _ _ _ ⟨hj, hgo, hpos, hcnt, hfuel, hb⟩ hc hk =>
      ⟨⟨jMem_keep false_not_low hM hj hk id, hgo, hpos, hcnt, hfuel, hb⟩, hc⟩)
    (fun _ _ _ ⟨hj, hgo, hpos, hcnt, hfuel, hb⟩ hc hk =>
      ⟨⟨jMem_keep false_not_low hM hj hk id, hgo, hpos, hcnt, hfuel, hb⟩, hc⟩)
    sThen sElse (ji_safe hBq) ji_pc
  intro code hext
  exact miniStateOk_mono (fun _ h => h) (fun _ h => h)
    (by unfold mainStepT; clear s1 s2 s3 s4 sThen sElse s5; omega)
    (miniStateOk_seq s1 (miniStateOk_seq s2 (miniStateOk_seq s3 (miniStateOk_seq s4
      (miniStateOk_seq s5 miniStateOk_nil))))) hext

theorem mainLoop_ok (hWid : JobsWidthOk cfg) {db : ℕ → Bool} {ptr : ℕ}
    (hMf : cfg.M < fp) (hpf : fp + 28 ≤ ptr) (hs0ptr : s0.mem.length ≤ ptr)
    (hMut : ∀ j, j < jnA cfg.M db → Mut (ptr + j)) {Δ0 : ℕ}
    (hB : s0.mem.length + Δ0 + (cfg.M + 2) * mainStepD cfg.M + 100 ≤ cfg.maxMem) :
    MiniStateOk lib (whileB (mulE (vE 21) (vE 20)) mainBody) cfg dataBits witBits
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs (JG (PMain cfg db ptr 0)) Δ0)
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs (JG (PMainExit cfg db ptr))
        (Δ0 + (cfg.M + 2) * mainStepD cfg.M))
      ((cfg.M + 2) * (mainStepT cfg.M + 50)) := by
  have hM : cfg.M < ptr := by omega
  have hMW := cfg.hMW
  have htotM := tot_le_M cfg.M db
  set N := (djVals cfg.M db).tot + 1
  set condE := mulE (vE 21) (vE 20)
  have hmc : condE.memCost ≤ 30 := by decide +kernel
  have htc : condE.timeCost + 2 ≤ 50 := by decide +kernel
  have hNM : N * mainStepD cfg.M ≤ (cfg.M + 1) * mainStepD cfg.M :=
    Nat.mul_le_mul_right _ (by omega)
  have hM1W : cfg.M + 1 < 2 ^ cfg.W :=
    pW hWid.2.1 (by rw [Nat.pow_one, one_mul]; omega) (by norm_num) (by norm_num)
  have hM2 : (cfg.M + 2) * mainStepD cfg.M = (cfg.M + 1) * mainStepD cfg.M + mainStepD cfg.M :=
    by ring
  have hSD : 7000 ≤ mainStepD cfg.M := by unfold mainStepD; omega
  have hBw : s0.mem.length + Δ0 + N * mainStepD cfg.M + condE.memCost + 12 ≤ cfg.maxMem := by omega
  have hDw : Δ0 + N * mainStepD cfg.M + condE.memCost ≤ Δ0 + (cfg.M + 2) * mainStepD cfg.M := by
    omega
  have hw : MiniStateOk _ _ _ _ _ _ _ _ := ji_whileJ (lib := lib) (cfg := cfg) (Mut := Mut)
    (dataBits := dataBits) (witBits := witBits) (fp := fp) (s0 := s0) (vs := vs) (cs := cs)
    (Pi := PMain cfg db ptr)
    (PB := fun r S mem => PMain cfg db ptr r S mem ∧ S.go = 1 ∧ 0 < S.fuel)
    (PPost := PMainExit cfg db ptr) (condE := condE) (N := N) (step := mainStepD cfg.M)
    (BBody := mainStepT cfg.M) (Δ0 := Δ0) (fun env => env 20) hBw
    (fun _ _ _ ⟨_, _, _, _, _, _, hrf, _, _⟩ => hrf)
    (fun _ S _ ⟨_, _, hgo, _, _, hcf, _, _, _⟩ _ => ⟨bop_mul, trivial, trivial, by
      change S.go * S.fuel < 2 ^ cfg.W
      have := mul_le_self_of_le1 (a := S.fuel) hgo
      rw [Nat.mul_comm]; omega⟩)
    (fun _ S _ _ ⟨done, hj, hgo, _, hcnt, _, _, hg1, hg0⟩ hc hk => by
      change S.go * S.fuel = 0 at hc
      have hdone : done = jobsAll cfg.M db := by
        rcases Nat.mul_eq_zero.mp hc with h0 | hf0
        · exact hg0 h0
        · rcases Nat.eq_zero_or_pos S.go with h0 | hp
          · exact hg0 h0
          · have h1 := hg1 (by omega)
            rw [hf0, extractJobStream_zero, List.append_nil] at h1
            exact h1
      subst hdone
      exact ⟨jMem_keep false_not_low hM hj hk id, hcnt⟩)
    (fun _ S _ _ ⟨done, hj, hgo, hpos, hcnt, hcf, hrf, hg1, hg0⟩ hc hk => by
      change S.go * S.fuel ≠ 0 at hc
      have hgo1 : S.go = 1 := by
        by_contra hne
        have : S.go = 0 := by omega
        rw [this, Nat.zero_mul] at hc; exact hc rfl
      have hfp : 0 < S.fuel := by
        by_contra hne
        have : S.fuel = 0 := by omega
        rw [this, Nat.mul_zero] at hc; exact hc rfl
      exact ⟨⟨done, jMem_keep false_not_low hM hj hk id, hgo, hpos, hcnt, hcf, hrf, hg1, hg0⟩,
        hgo1, hfp⟩)
    (fun _ _ _ ⟨_, _, hfp⟩ => hfp)
    (fun r v => by
      intro code hext off ms b remFuel hc hrel hlen hpc hp hcont
      obtain ⟨env, ⟨S, h1, ⟨⟨done, hj, _, hpos, hcnt, hcf, hrf, hg1, _⟩, hgo1, hfp⟩, hv⟩, hf⟩ :=
        hp
      change S.fuel = v at hv
      cases v with
      | zero => exact absurd hv (Nat.ne_of_gt hfp)
      | succ f0 =>
        have hstep : MiniStateOk _ _ _ _ _ _ _ _ := mainBody_step_ok (lib := lib) (Mut := Mut)
          (dataBits := dataBits) (witBits := witBits) (vs := vs) (cs := cs) (s0 := s0) hWid
          (db := db) (ptr := ptr) (p0 := S.pos) (c0 := S.cnt) (f0 := f0) (r := r) (done := done)
          hMf hpf hs0ptr hMut hpos hcnt (by omega) (by omega) (by rw [← hv]; exact hg1 hgo1)
          (Δ := Δ0 + r * mainStepD cfg.M + condE.memCost)
          (b_main_step (by omega) hBw hmc)
        refine hstep hext hc hrel hlen hpc
          ⟨env, ⟨S, h1, hj, hgo1, rfl, rfl, hv⟩, hf⟩
          (fun ms' hpc' hq => hcont ms' hpc' (ji_mono (fun _ _ h => h)
            (d_main_step hmc) ms' hq)))
  have hTw : (N + 1) * (condE.timeCost + mainStepT cfg.M + 2) ≤
      (cfg.M + 2) * (mainStepT cfg.M + 50) :=
    Nat.mul_le_mul (by clear hw; omega) (by clear hw; omega)
  intro code hext
  exact miniStateOk_mono (fun _ h => ⟨0, by rw [Nat.zero_mul, Nat.add_zero]; exact h⟩)
    (ji_mono (fun _ _ h => h) hDw) hTw hw hext

end Loop

section Main

/-! ### Chaining setup and exporting `extractDiagJobs_execOk` -/

attribute [local irreducible] isPow2Bool djRd natRoot200

/-- Output layout of `extractDiagJobsCode`: `mem[ptr] = jobs.length`, followed by `jobs.length`
contiguous blocks of `k` zero/one words. -/
def JobsMemOk (cfg : MiniCfg) (mem : List ℕ) (ptr k : ℕ) (jobs : List (Fin k → Bool)) : Prop :=
  ptr < mem.length ∧ ptr ≠ cfg.M ∧ mem[ptr]? = some jobs.length ∧
    ptr + 1 + jobs.length * k ≤ mem.length ∧ ptr + 1 + jobs.length * k < 2 ^ cfg.W ∧
    ∀ a, a < jobs.length → ∀ b (hb : b < k), ptr + 1 + a * k + b ≠ cfg.M ∧
      mem[ptr + 1 + a * k + b]? = some (if (jobs.getD a (fun _ => false)) ⟨b, hb⟩ then 1 else 0)

/-- Body memory overhead of `extractDiagJobsCode`. -/
def jobsBodyMem (M : ℕ) : ℕ := 3000000 * (M + 2) ^ 3

/-- Body time bound of `extractDiagJobsCode`. -/
def jobsBodyTime (M : ℕ) : ℕ := 1500000 * (M + 2) ^ 3

/-- Total memory overhead of `extractDiagJobsCode`. -/
def jobsMem (M : ℕ) : ℕ := 4000000 * (M + 2) ^ 3

/-- Total time bound of `extractDiagJobsCode`. -/
def jobsTime (M : ℕ) : ℕ := 2000000 * (M + 2) ^ 3

variable {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
  {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ}

theorem setupB_ok (hWid : JobsWidthOk cfg) {Δ0 : ℕ}
    (hBud : s0.mem.length + Δ0 + 12 * jD cfg.M + 40 ≤ cfg.maxMem) :
    MiniStateOk lib setupB cfg dataBits witBits
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs
        (fun env _ => env = envL (sl10 cfg.M dataBits)) Δ0)
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs
        (fun env _ => env = envL (slc cfg.M dataBits 11)) (Δ0 + 12 * jD cfg.M))
      (12 * jT cfg.M) := by
  have b1 : MiniStateOk _ _ _ _ _ _ _ _ := setupB1_ok (lib := lib) (cfg := cfg) (Mut := Mut)
    (dataBits := dataBits) (witBits := witBits) (fp := fp) (s0 := s0) (vs := vs) (cs := cs)
    hWid (Δ0 := Δ0) (by omega)
  have b2 : MiniStateOk _ _ _ _ _ _ _ _ := setupB2_ok (lib := lib) (cfg := cfg) (Mut := Mut)
    (dataBits := dataBits) (witBits := witBits) (fp := fp) (s0 := s0) (vs := vs) (cs := cs)
    hWid (Δ0 := Δ0 + 3 * jD cfg.M) (by omega)
  have b3 : MiniStateOk _ _ _ _ _ _ _ _ := setupB3_ok (lib := lib) (cfg := cfg) (Mut := Mut)
    (dataBits := dataBits) (witBits := witBits) (fp := fp) (s0 := s0) (vs := vs) (cs := cs)
    hWid (Δ0 := Δ0 + 3 * jD cfg.M + 3 * jD cfg.M) (by omega)
  have b4 : MiniStateOk _ _ _ _ _ _ _ _ := setupB4_ok (lib := lib) (cfg := cfg) (Mut := Mut)
    (dataBits := dataBits) (witBits := witBits) (fp := fp) (s0 := s0) (vs := vs) (cs := cs)
    hWid (Δ0 := Δ0 + 3 * jD cfg.M + 3 * jD cfg.M + 3 * jD cfg.M) (by omega)
  intro code hext
  exact miniStateOk_mono (fun _ h => h) (ji_mono (fun _ _ h => h) (by omega)) (by omega)
    (miniStateOk_seq b1 (miniStateOk_seq b2 (miniStateOk_seq b3 (miniStateOk_seq b4
      miniStateOk_nil)))) hext

theorem setupC_ok (hWid : JobsWidthOk cfg) {Δ0 : ℕ}
    (hBud : s0.mem.length + Δ0 + 15 * jD cfg.M + 40 ≤ cfg.maxMem) :
    MiniStateOk lib setupC cfg dataBits witBits
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs
        (fun env _ => env = envL (jS0 cfg.M dataBits).toL) Δ0)
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs
        (fun env _ => env = envL (jC15 cfg.M dataBits).toL) (Δ0 + 15 * jD cfg.M))
      (15 * jT cfg.M) := by
  have c1 : MiniStateOk _ _ _ _ _ _ _ _ := setupC1_ok (lib := lib) (cfg := cfg) (Mut := Mut)
    (dataBits := dataBits) (witBits := witBits) (fp := fp) (s0 := s0) (vs := vs) (cs := cs)
    hWid (Δ0 := Δ0) (by omega)
  have c2 : MiniStateOk _ _ _ _ _ _ _ _ := setupC2_ok (lib := lib) (cfg := cfg) (Mut := Mut)
    (dataBits := dataBits) (witBits := witBits) (fp := fp) (s0 := s0) (vs := vs) (cs := cs)
    hWid (Δ0 := Δ0 + 3 * jD cfg.M) (by omega)
  have c3 : MiniStateOk _ _ _ _ _ _ _ _ := setupC3_ok (lib := lib) (cfg := cfg) (Mut := Mut)
    (dataBits := dataBits) (witBits := witBits) (fp := fp) (s0 := s0) (vs := vs) (cs := cs)
    hWid (Δ0 := Δ0 + 3 * jD cfg.M + 3 * jD cfg.M) (by omega)
  have c4 : MiniStateOk _ _ _ _ _ _ _ _ := setupC4_ok (lib := lib) (cfg := cfg) (Mut := Mut)
    (dataBits := dataBits) (witBits := witBits) (fp := fp) (s0 := s0) (vs := vs) (cs := cs)
    hWid (Δ0 := Δ0 + 3 * jD cfg.M + 3 * jD cfg.M + 3 * jD cfg.M) (by omega)
  have c5 : MiniStateOk _ _ _ _ _ _ _ _ := setupC5_ok (lib := lib) (cfg := cfg) (Mut := Mut)
    (dataBits := dataBits) (witBits := witBits) (fp := fp) (s0 := s0) (vs := vs) (cs := cs)
    hWid (Δ0 := Δ0 + 3 * jD cfg.M + 3 * jD cfg.M + 3 * jD cfg.M + 3 * jD cfg.M) (by omega)
  intro code hext
  exact miniStateOk_mono (fun _ h => h) (ji_mono (fun _ _ h => h) (by omega)) (by omega)
    (miniStateOk_seq c1 (miniStateOk_seq c2 (miniStateOk_seq c3 (miniStateOk_seq c4
      (miniStateOk_seq c5 miniStateOk_nil))))) hext

/-- Predicate right after `allocB` in `setupD`. -/
def SdS (cfg : MiniCfg) (db : ℕ → Bool) (ptr : ℕ) : ℕ → JS → List ℕ → Prop
  | 0 => fun S mem => S = { jC15 cfg.M db with ptr := ptr } ∧ DataOk cfg db mem ∧
      Cells ptr (jnA cfg.M db) mem
  | _ => fun S mem => S = { jC15 cfg.M db with ptr := ptr, fuel := (djVals cfg.M db).tot + 1 } ∧
      DataOk cfg db mem ∧ Cells ptr (jnA cfg.M db) mem

theorem jnA_le_sq (M : ℕ) (db : ℕ → Bool) : jnA M db ≤ (M + 2) * (M + 2) := by
  have ht := tot_le_M M db
  have hk := natRoot200_le M
  unfold jnA; nlinarith

theorem setupD_ok (hWid : JobsWidthOk cfg) (hMf : cfg.M < fp) {Δ0 : ℕ}
    (hBud : s0.mem.length + Δ0 + 3 * jD cfg.M + 40 ≤ cfg.maxMem) :
    MiniStateOk lib setupD cfg dataBits witBits
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs
        (fun env _ => env = envL (jC15 cfg.M dataBits).toL) Δ0)
      (fun s' => ∃ ptr, s0.mem.length ≤ ptr ∧ fp + 28 ≤ ptr ∧
        JI cfg (fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + jnA cfg.M dataBits)) dataBits witBits
          fp 28 s0 vs cs (JG (PMain cfg dataBits ptr 0)) (Δ0 + 3 * jD cfg.M) s')
      (3 * jT cfg.M) := by
  have hMW := cfg.hMW
  have htot := tot_le_M cfg.M dataBits
  have hsq := jnA_le_sq cfg.M dataBits
  have hD0 : (cfg.M + 2) * (cfg.M + 2) + 2000 ≤ jD cfg.M := by unfold jD; omega
  have hD1 : 1000 ≤ jD cfg.M := by omega
  have hT0 : 1000 ≤ jT cfg.M := by unfold jT; omega
  have hjnW : jnA cfg.M dataBits < 2 ^ cfg.W :=
    pW hWid.2.1 (by rw [one_mul, Nat.pow_two]; exact hsq) (by norm_num) (by norm_num)
  have hM1W : cfg.M + 1 < 2 ^ cfg.W :=
    pW hWid.2.1 (by rw [Nat.pow_one, one_mul]; omega) (by norm_num) (by norm_num)
  have l1 : 1 < 2 ^ cfg.W := lt_two_pow_W_of_le (by decide)
  have hmcA : allocE.memCost ≤ 400 := by decide +kernel
  have hmc2 : (addE (vE 16) (cE 1)).memCost ≤ 400 := by decide +kernel
  have hmc3 : (cE 1).memCost ≤ 400 := by decide +kernel
  have htc : allocE.timeCost + 6 + ((addE (vE 16) (cE 1)).timeCost + 5 +
      ((cE 1).timeCost + 5 + 0)) ≤ 1000 := by decide +kernel
  have hBA : s0.mem.length + Δ0 + jnA cfg.M dataBits + allocE.memCost + 18 ≤ cfg.maxMem := by omega
  have hDA : Δ0 + jnA cfg.M dataBits + allocE.memCost + 12 ≤ Δ0 + 1 * jD cfg.M := by omega
  have hB2 : s0.mem.length + (Δ0 + 1 * jD cfg.M) + 414 ≤ cfg.maxMem := by omega
  have hD2 : Δ0 + 1 * jD cfg.M + 410 ≤ Δ0 + 2 * jD cfg.M := by omega
  have hB3 : s0.mem.length + (Δ0 + 2 * jD cfg.M) + 414 ≤ cfg.maxMem := by omega
  have hD3 : Δ0 + 2 * jD cfg.M + 410 ≤ Δ0 + 3 * jD cfg.M := by omega
  have s1 : MiniStateOk _ _ _ _ _ _ _ _ := ji_alloc (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut) (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (G := fun env _ => env = envL (jC15 cfg.M dataBits).toL)
    (i := 17) (lenE := allocE) (Δ := Δ0) (Δ' := Δ0 + 1 * jD cfg.M) (nA := jnA cfg.M dataBits)
    (G' := fun ptr env mem => s0.mem.length ≤ ptr ∧ fp + 28 ≤ ptr ∧
      JG (SdS cfg dataBits ptr 0) env mem) hBA hDA
    (fun env _ he _ => by
      subst he
      refine ⟨⟨bop_add, l1, ⟨bop_mul, ⟨bop_add, trivial, l1,
          by change (djVals cfg.M dataBits).tot + 1 < 2 ^ cfg.W; omega⟩, trivial,
          by change ((djVals cfg.M dataBits).tot + 1) * natRoot200 cfg.M < 2 ^ cfg.W
             unfold jnA at hjnW; omega⟩,
        by change jnA cfg.M dataBits < 2 ^ cfg.W; exact hjnW⟩, rfl⟩)
    (fun env _ mem' ptr he _ hs0 hpf _ _ hz hdata => by
      subst he
      refine ⟨hs0, hpf, { jC15 cfg.M dataBits with ptr := ptr }, ?_, rfl, hdata, fun j hj => by
        have := hz j hj
        by_contra h; rw [List.getElem?_eq_none (by omega)] at this; exact absurd this (by simp)⟩
      rw [envL_update _ _ _ (by rw [JS.toL_len]; decide)]; rfl)
  have stail : ∀ ptr : ℕ, MiniStateOk lib
      (seqMini (setB 20 (addE (vE 16) (cE 1))) (seqMini (setB 21 (cE 1)) []))
      cfg dataBits witBits
      (fun s => s0.mem.length ≤ ptr ∧ fp + 28 ≤ ptr ∧
        JI cfg (fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + jnA cfg.M dataBits)) dataBits witBits
          fp 28 s0 vs cs (JG (SdS cfg dataBits ptr 0)) (Δ0 + 1 * jD cfg.M) s)
      (fun s' => ∃ p, s0.mem.length ≤ p ∧ fp + 28 ≤ p ∧
        JI cfg (fun a => Mut a ∨ (p ≤ a ∧ a < p + jnA cfg.M dataBits)) dataBits witBits
          fp 28 s0 vs cs (JG (PMain cfg dataBits p 0)) (Δ0 + 3 * jD cfg.M) s')
      ((addE (vE 16) (cE 1)).timeCost + 5 + ((cE 1).timeCost + 5 + 0)) := by
    intro ptr
    let Mut' := fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + jnA cfg.M dataBits)
    have r2 : MiniStateOk _ _ _ _ _ _ _ _ := ji_setJ (lib := lib) (cfg := cfg) (s0 := s0)
      (witBits := witBits) (Mut := Mut') (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
      (P := SdS cfg dataBits ptr 0) (P' := SdS cfg dataBits ptr 1)
      (i := 20) (e := addE (vE 16) (cE 1)) (Δ := Δ0 + 1 * jD cfg.M) (Δ' := Δ0 + 2 * jD cfg.M)
      (fun S x => { S with fuel := x }) (fun _ _ => rfl) hmc2 hB2 hD2
      (fun S _ ⟨hS, _, _⟩ _ => ⟨bop_add, trivial, l1, by
        subst hS; change (djVals cfg.M dataBits).tot + 1 < 2 ^ cfg.W; clear s1; omega⟩)
      (fun S _ _ ⟨hS, hd, hc⟩ hk => ⟨by subst hS; rfl,
        dataOk_keep (fun _ ha h => by clear s1; omega) hd hk, cells_keep hc hk.1⟩)
    have r3 : MiniStateOk _ _ _ _ _ _ _ _ := ji_setJ (lib := lib) (cfg := cfg) (s0 := s0)
      (witBits := witBits) (Mut := Mut') (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
      (P := SdS cfg dataBits ptr 1) (P' := PMain cfg dataBits ptr 0)
      (i := 21) (e := cE 1) (Δ := Δ0 + 2 * jD cfg.M) (Δ' := Δ0 + 3 * jD cfg.M)
      (fun S x => { S with go := x }) (fun _ _ => rfl) hmc3 hB3 hD3 (fun _ _ _ _ => l1)
      (fun S _ _ ⟨hS, hd, hc⟩ hk => by
        subst hS
        exact ⟨[], ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          dataOk_keep (fun _ ha h => by clear s1 r2; omega) hd hk, cells_keep hc hk.1,
          Nat.zero_le _, fun _ ha => absurd ha (Nat.not_lt_zero _)⟩,
          by change 1 ≤ 1; decide, Nat.zero_le _, rfl, Nat.zero_add _ ▸ le_rfl,
          Nat.zero_add _ ▸ le_rfl, fun _ => rfl,
          fun h => absurd (show 1 = 0 from h) (by decide)⟩)
    intro code hext off ms b remFuel hc hrel hlen hpc ⟨hs0p, hpfp, hji⟩ hcont
    exact (miniStateOk_seq r2 (miniStateOk_seq r3 miniStateOk_nil)) hext hc hrel hlen hpc hji
      (fun ms' hpc' hq => hcont ms' hpc' ⟨ptr, hs0p, hpfp, hq⟩)
  have s1' : MiniStateOk lib _ cfg dataBits witBits
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs
        (fun env _ => env = envL (jC15 cfg.M dataBits).toL) Δ0)
      (fun s => ∃ ptr : ℕ, s0.mem.length ≤ ptr ∧ fp + 28 ≤ ptr ∧
        JI cfg (fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + jnA cfg.M dataBits)) dataBits witBits
          fp 28 s0 vs cs (JG (SdS cfg dataBits ptr 0)) (Δ0 + 1 * jD cfg.M) s)
      (allocE.timeCost + 6) :=
    miniStateOk_mono (fun _ h => h)
      (fun _ ⟨ptr, env, ⟨h1, h2, h3⟩, hf⟩ => ⟨ptr, h1, h2, env, h3, hf⟩) le_rfl s1
  intro code hext
  exact miniStateOk_mono (fun _ h => h) (fun _ h => h) (by clear s1 s1' stail; omega)
    (miniStateOk_seq s1' (miniStateOk_exists stail)) hext

theorem setupCode_ok {offs : CoreOffsets} (hCore : CoreSpecs lib offs cfg dataBits witBits)
    (hWid : JobsWidthOk cfg) (hMf : cfg.M < fp)
    (hBud : s0.mem.length + 40 * jD cfg.M + 40 ≤ cfg.maxMem) :
    MiniStateOk lib (setupCode offs.offNatRoot200 offs.offReadBEData offs.offIsPow2)
      cfg dataBits witBits
      (JI cfg Mut dataBits witBits fp 28 s0 vs cs (fun env _ => env = envL sl0) 0)
      (fun s' => ∃ ptr, s0.mem.length ≤ ptr ∧ fp + 28 ≤ ptr ∧
        JI cfg (fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + jnA cfg.M dataBits)) dataBits witBits
          fp 28 s0 vs cs (JG (PMain cfg dataBits ptr 0)) (40 * jD cfg.M) s')
      (40 * jT cfg.M) := by
  have sa : MiniStateOk _ _ _ _ _ _ _ _ := setupA_ok (Mut := Mut) (fp := fp) (s0 := s0)
    (vs := vs) (cs := cs) hCore hWid (Δ0 := 0) (by omega)
  have sb : MiniStateOk _ _ _ _ _ _ _ _ := setupB_ok (lib := lib) (cfg := cfg) (Mut := Mut)
    (dataBits := dataBits) (witBits := witBits) (fp := fp) (s0 := s0) (vs := vs) (cs := cs)
    hWid (Δ0 := 0 + 10 * jD cfg.M) (by omega)
  have sc : MiniStateOk _ _ _ _ _ _ _ _ := miniStateOk_mono
    (ji_mono (fun _ _ h => slc11_eq cfg.M dataBits ▸ h) le_rfl) (fun _ h => h) le_rfl
    (setupC_ok (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
      (fp := fp) (s0 := s0) (vs := vs) (cs := cs)
      hWid (Δ0 := 0 + 10 * jD cfg.M + 12 * jD cfg.M) (by omega))
  have sd : MiniStateOk _ _ _ _ _ _ _ _ := setupD_ok (lib := lib) (cfg := cfg) (Mut := Mut)
    (dataBits := dataBits) (witBits := witBits) (fp := fp) (s0 := s0) (vs := vs) (cs := cs)
    hWid hMf (Δ0 := 0 + 10 * jD cfg.M + 12 * jD cfg.M + 15 * jD cfg.M) (by omega)
  intro code hext
  exact miniStateOk_mono (fun _ h => h)
    (fun s ⟨ptr, h1, h2, hji⟩ => ⟨ptr, h1, h2, ji_mono (fun _ _ h => h) (by omega) s hji⟩)
    (by clear sa sb sc sd; omega)
    (miniStateOk_seq sa (miniStateOk_seq sb (miniStateOk_seq sc (miniStateOk_seq sd
      miniStateOk_nil)))) hext

theorem jobs_mem_budget (M : ℕ) :
    40 * jD M + (M + 2) * mainStepD M + 1000 ≤ jobsBodyMem M := by
  have hB1 : 1 ≤ M + 2 := by omega
  have hB2 : M + 2 ≤ (M + 2) ^ 2 := by rw [Nat.pow_two]; nlinarith
  have hB3 : (M + 2) ^ 2 ≤ (M + 2) ^ 3 := by rw [Nat.pow_succ]; nlinarith
  have hw := djW_le_B M
  rw [Nat.pow_one] at hw
  have hk := natRoot200_le M
  have h1sq : 1 ≤ (M + 2) ^ 2 := le_trans hB1 hB2
  have hjD : jD M ≤ 25000 * (M + 2) ^ 2 := by
    have : (M + 2) * (M + 2) = (M + 2) ^ 2 := (Nat.pow_two _).symm
    unfold jD; omega
  have hSD : mainStepD M ≤ 120000 * (M + 2) := by
    unfold mainStepD; omega
  have hMSD : (M + 2) * mainStepD M ≤ 120000 * (M + 2) ^ 2 := by
    have : (M + 2) * (M + 2) = (M + 2) ^ 2 := (Nat.pow_two _).symm
    nlinarith
  unfold jobsBodyMem; omega

theorem jobs_time_budget (M : ℕ) :
    40 * jT M + (M + 2) * (mainStepT M + 50) + 1000 ≤ jobsBodyTime M := by
  have hB1 : 1 ≤ M + 2 := by omega
  have hB2 : M + 2 ≤ (M + 2) ^ 2 := by rw [Nat.pow_two]; nlinarith
  have hB3 : (M + 2) ^ 2 ≤ (M + 2) ^ 3 := by rw [Nat.pow_succ]; nlinarith
  have hw := djW_le_B M
  rw [Nat.pow_one] at hw
  have hk := natRoot200_le M
  have hjT : jT M ≤ 22000 * (M + 2) := by unfold jT; omega
  have hST : mainStepT M + 50 ≤ 30000 * (M + 2) := by unfold mainStepT; omega
  have hMST : (M + 2) * (mainStepT M + 50) ≤ 30000 * (M + 2) ^ 2 := by
    have : (M + 2) * (M + 2) = (M + 2) ^ 2 := (Nat.pow_two _).symm
    nlinarith
  unfold jobsBodyTime; omega

/-- Store `mem[ptr] := cnt` and return `[ptr]`, shrinking the mutable region back to `Mut`. -/
theorem finish_ok {ptr Δf : ℕ} (hMf : cfg.M < fp) (hpf : fp + 28 ≤ ptr)
    (hs0ptr : s0.mem.length ≤ ptr) (hMutB : ∀ a, Mut a → cfg.minAddr ≤ a ∧ a < fp)
    (hB : s0.mem.length + Δf + 50 ≤ cfg.maxMem) (hΔ : Δf + 50 ≤ jobsBodyMem cfg.M) :
    MiniStateOk lib (seqMini (storeB (vE 17) (vE 19))
        (seqMini (seqMini ((vE 17).compile 0) freeFrameProg) []))
      cfg dataBits witBits
      (JI cfg (fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + jnA cfg.M dataBits)) dataBits witBits
        fp 28 s0 vs cs (JG (PMainExit cfg dataBits ptr)) Δf)
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 28) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + jobsBodyMem cfg.M ∧
        ∃ p, res = [p] ∧ JobsMemOk cfg s'.mem p (natRoot200 cfg.M)
          (extractDiagJobs cfg.M (fun j => dataBits (1 + j.1)))) 200 := by
  let Mut' := fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + jnA cfg.M dataBits)
  have hM : cfg.M < ptr := by omega
  have hmc : (vE 17).memCost + (vE 19).memCost ≤ 20 := by decide +kernel
  have hmcR : (vE 17).memCost ≤ 10 := by decide +kernel
  have htc : (vE 17).timeCost + (vE 19).timeCost + 1 + ((vE 17).timeCost + 2 + 0) ≤ 200 := by
    decide +kernel
  have hBs : s0.mem.length + Δf + (vE 17).memCost + (vE 19).memCost + 12 ≤ cfg.maxMem := by omega
  have hDs : Δf + (vE 17).memCost + (vE 19).memCost ≤ Δf + 20 := by omega
  have sst : MiniStateOk _ _ _ _ _ _ _ _ := ji_storeJ (lib := lib) (cfg := cfg) (s0 := s0)
    (witBits := witBits) (Mut := Mut') (dataBits := dataBits) (fp := fp) (vs := vs) (cs := cs)
    (P := PMainExit cfg dataBits ptr)
    (P' := fun S mem => JMem cfg dataBits ptr (jobsAll cfg.M dataBits) S mem ∧
      mem[ptr]? = some (jobsAll cfg.M dataBits).length)
    (addrE := vE 17) (valE := vE 19) (Δ := Δf) (Δ' := Δf + 20) hBs hDs
    (fun S _ ⟨hj, _⟩ _ => by
      have hptr := hj.1.ptr_eq
      have hjn0 : 0 < jnA cfg.M dataBits := by unfold jnA; omega
      have hlt := hj.2.2.1 0 hjn0
      refine ⟨trivial, trivial, Or.inr ⟨by change ptr ≤ S.ptr; omega,
          by change S.ptr < ptr + jnA cfg.M dataBits; omega⟩,
        by change ¬ (fp ≤ S.ptr ∧ S.ptr < fp + 28); omega,
        by change s0.mem.length ≤ S.ptr; omega,
        by change S.ptr < _; omega⟩)
    (fun S mem mem' ⟨hj, hcnt⟩ hl hpres hset => by
      have hptr := hj.1.ptr_eq
      change ∀ idx, idx < _ → idx ≠ S.ptr → idx ≠ cfg.M → _ at hpres
      change _[S.ptr]? = some S.cnt at hset
      rw [hptr] at hpres hset
      obtain ⟨hjb, hd, hc, hdl, hbuf⟩ := hj
      have hd' : DataOk cfg dataBits mem' := fun j hj' => by
        have hlt : j < mem.length := by
          have := hd j hj'; by_contra h
          rw [List.getElem?_eq_none (by omega)] at this; exact absurd this (by simp)
        rw [hpres j hlt (by omega) (by omega), hd j hj']
      have hbuf' : BufOk ptr (natRoot200 cfg.M) (jobsAll cfg.M dataBits) _ := fun a ha b hb => by
        have h1 : (a + 1) * natRoot200 cfg.M ≤
            ((djVals cfg.M dataBits).tot + 1) * natRoot200 cfg.M :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1
        have hlt := hc (1 + a * natRoot200 cfg.M + b) (by unfold jnA; omega)
        rw [hpres _ (by omega) (by omega) (by omega), hbuf a ha b hb]
      exact ⟨⟨hjb, hd', cells_keep hc hl, hdl, hbuf'⟩, hset.trans (by rw [hcnt])⟩)
  have sret : MiniStateOk _ _ _ _ _ _ _ _ :=
    CircuitAndRAMSubroutines.miniStateOk_returnExpr_shrink_pres (lib := lib) (cfg := cfg)
      (Mut := Mut') (OrigMut := Mut) (dataBits := dataBits) (witBits := witBits) (fp := fp)
      (K := 28) (s0 := s0) (vs := vs) (cs := cs) (e := vE 17) (envOf := readEnv fp 28)
      (Δ := Δf + 20) (args := [])
      (PostMem := fun _ _ mem' res => ∃ p, res = [p] ∧ JobsMemOk cfg mem' p (natRoot200 cfg.M)
        (extractDiagJobs cfg.M (fun j => dataBits (1 + j.1))))
      (P := JI cfg Mut' dataBits witBits fp 28 s0 vs cs
        (JG (fun S mem => JMem cfg dataBits ptr (jobsAll cfg.M dataBits) S mem ∧
          mem[ptr]? = some (jobsAll cfg.M dataBits).length)) (Δf + 20))
      (fun _ h => Or.inl h) hMutB
      (fun _ ⟨_, _, hf⟩ => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have := hf.2.2
        exact ⟨hf, trivial, by clear sst; omega⟩)
      (fun s s' ⟨env, ⟨S, h1, ⟨⟨hjb, _, hc, hdl, hbuf⟩, hlen⟩⟩, hf⟩ _ hfr hml' => by
        have hre : readEnv fp 28 s = envL S.toL := (miniFrameOk_readEnv_eq hf.1).trans h1
        have hev : (vE 17).eval cfg witBits s.mem (readEnv fp 28 s) = ptr := by
          rw [hre]; exact hjb.ptr_eq
        rw [hev, extractDiagJobs_eq_streamc]
        change ∃ p, [ptr] = [p] ∧ JobsMemOk cfg s'.mem p (natRoot200 cfg.M) (jobsAll cfg.M dataBits)
        have hjn0 : 0 < jnA cfg.M dataBits := by unfold jnA; omega
        have hle := cells_add_le hjn0 hc
        have hdlk : (jobsAll cfg.M dataBits).length * natRoot200 cfg.M ≤
            ((djVals cfg.M dataBits).tot + 1) * natRoot200 cfg.M :=
          Nat.mul_le_mul_right _ hdl
        have hle' : ptr + 1 + (jobsAll cfg.M dataBits).length * natRoot200 cfg.M ≤ s'.mem.length :=
          by unfold jnA at hle; have := hfr.1; clear sst; omega
        have hMaxW := cfg.hMaxW
        refine ⟨ptr, rfl, by clear sst; omega, by omega,
          (hfr.2 ptr (by clear sst; omega) id (by omega)).trans hlen, hle',
          by clear sst; omega, fun a ha b hb => ⟨by omega, ?_⟩⟩
        have h1' : (a + 1) * natRoot200 cfg.M ≤
            (jobsAll cfg.M dataBits).length * natRoot200 cfg.M := Nat.mul_le_mul_right _ ha
        rw [Nat.add_mul, Nat.one_mul] at h1'
        have hlt : ptr + 1 + a * natRoot200 cfg.M + b < s.mem.length := by
          unfold jnA at hle; clear sst; omega
        rw [hfr.2 _ hlt id (by omega), hbuf a ha b hb, jobBit, dif_pos hb])
  intro code hext
  exact miniStateOk_mono (fun _ h => h)
    (fun _ ⟨res, h1, h2, h3, h4⟩ => ⟨res, h1, h2, by clear sst sret; omega, h4⟩) htc
    (miniStateOk_seq sst (miniStateOk_seq sret miniStateOk_nil)) hext

/-- Verified specification of `extractDiagJobsCode` for `miniSubSpec_appendSubLib`. -/
theorem extractDiagJobs_execOk {lib : List MiniInstr} {offs : CoreOffsets} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool}
    (hCore : CoreSpecs lib offs cfg dataBits witBits) (hWid : JobsWidthOk cfg) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib
        (extractDiagJobsCode offs.offNatRoot200 offs.offReadBEData offs.offIsPow2)
        cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          args = [] ∧ s.mem.length + jobsMem cfg.M + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + jobsMem cfg.M ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          ∃ ptr, res = [ptr] ∧ JobsMemOk cfg s'.mem ptr (natRoot200 cfg.M)
            (extractDiagJobs cfg.M (fun j => dataBits (1 + j.1))))
        (fun _ => jobsTime cfg.M) := by
  have hf := miniExecBlockOk_frameSubBody (lib := lib) (nArgs := 0) (K := 28)
    (body := extractDiagJobsBody offs.offNatRoot200 offs.offReadBEData offs.offIsPow2)
    (cfg := cfg) (dataBits := dataBits) (witBits := witBits)
    (PreMem := fun _ args => args = [])
    (PostMem := fun _ _ mem' res => ∃ ptr, res = [ptr] ∧
      JobsMemOk cfg mem' ptr (natRoot200 cfg.M)
        (extractDiagJobs cfg.M (fun j => dataBits (1 + j.1))))
    (fun _ => jobsBodyMem cfg.M) (fun _ => jobsBodyTime cfg.M)
    (Nat.zero_le 28) (fun _ _ h => h ▸ rfl) (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
    (fun Mut args vs cs fp s0 hlen hfp _ hMutB => by
      have hargs : args = [] := List.eq_nil_of_length_eq_zero hlen
      subst hargs
      have hMf : cfg.M < fp := by unfold MiniCfg.minAddr at hfp; omega
      have hMB := jobs_mem_budget cfg.M
      have hTB := jobs_time_budget cfg.M
      intro code hext off ms b remFuel hc hrel hcl hpc ⟨hfi, _, hmsB⟩ hcont
      have hs0eq : s0.mem.length = ms.mem.length := le_antisymm hfi.2.1.1 hfi.2.2
      have hB0 : s0.mem.length + jobsBodyMem cfg.M ≤ cfg.maxMem := by omega
      have sSetup : MiniStateOk _ _ _ _ _ _ _ _ := setupCode_ok (s0 := s0) (fp := fp) (vs := vs)
        (cs := cs) (Mut := Mut) hCore hWid hMf (by omega)
      have sRest : ∀ ptr : ℕ, MiniStateOk lib
          (seqMini (whileB (mulE (vE 21) (vE 20)) mainBody)
            (seqMini (storeB (vE 17) (vE 19))
              (seqMini (seqMini ((vE 17).compile 0) freeFrameProg) [])))
          cfg dataBits witBits
          (fun s => s0.mem.length ≤ ptr ∧ fp + 28 ≤ ptr ∧
            JI cfg (fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + jnA cfg.M dataBits)) dataBits witBits
              fp 28 s0 vs cs (JG (PMain cfg dataBits ptr 0)) (40 * jD cfg.M) s)
          (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
            MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 28) s0 s' ∧
            s'.mem.length ≤ s0.mem.length + jobsBodyMem cfg.M ∧
            ∃ p, res = [p] ∧ JobsMemOk cfg s'.mem p (natRoot200 cfg.M)
              (extractDiagJobs cfg.M (fun j => dataBits (1 + j.1))))
          ((cfg.M + 2) * (mainStepT cfg.M + 50) + 200) := by
        intro ptr c' he' off' ms' b' rem' hc' hrel' hcl' hpc' ⟨hs0p, hpfp, hji⟩ hcont'
        have hMut : ∀ j, j < jnA cfg.M dataBits →
            Mut (ptr + j) ∨ (ptr ≤ ptr + j ∧ ptr + j < ptr + jnA cfg.M dataBits) :=
          fun j hj => Or.inr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hj _⟩
        have sloop : MiniStateOk _ _ _ _ _ _ _ _ := mainLoop_ok (lib := lib) (cfg := cfg)
          (Mut := fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + jnA cfg.M dataBits))
          (dataBits := dataBits) (witBits := witBits) (db := dataBits) (s0 := s0) (fp := fp)
          (vs := vs) (cs := cs) hWid hMf hpfp hs0p hMut (Δ0 := 40 * jD cfg.M)
          (by clear sSetup; omega)
        have sfin : MiniStateOk _ _ _ _ _ _ _ _ := finish_ok (lib := lib) (cfg := cfg)
          (dataBits := dataBits) (witBits := witBits) (s0 := s0) (fp := fp) (vs := vs)
          (cs := cs) (Mut := Mut) (ptr := ptr) (Δf := 40 * jD cfg.M + (cfg.M + 2) * mainStepD cfg.M)
          hMf hpfp hs0p hMutB (by clear sSetup sloop; omega) (by clear sSetup sloop; omega)
        exact (miniStateOk_seq sloop sfin) he' hc' hrel' hcl' hpc' hji hcont'
      have htc : 40 * jT cfg.M + ((cfg.M + 2) * (mainStepT cfg.M + 50) + 200) ≤
          jobsBodyTime cfg.M := by clear sSetup sRest; omega
      refine miniStateOk_mono (fun _ h => h) (fun _ h => h) htc
        (miniStateOk_seq sSetup (miniStateOk_exists sRest)) hext hc hrel hcl hpc
        ⟨_, ?_, hfi⟩ hcont
      funext j; fin_cases j <;> rfl)
  have hB3 : 1 ≤ (cfg.M + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hMle : 28 + 4 + 14 * 0 + jobsBodyMem cfg.M ≤ jobsMem cfg.M := by
    unfold jobsBodyMem jobsMem; omega
  have hTle : 2 + 6 * 0 + jobsBodyTime cfg.M ≤ jobsTime cfg.M := by
    unfold jobsBodyTime jobsTime; omega
  intro Mut args vs r cs
  exact miniExecBlockOk_mono
    (fun s ⟨h1, h2, h3⟩ => ⟨h1, h2, by omega⟩)
    (fun s s' _ ⟨res, h1, h2, h3, h4, h5⟩ => ⟨res, h1, h2, by omega, h4, h5⟩)
    (fun _ _ => hTle) (hf Mut args vs r cs)

end Main

end Superlinear.ComputationBridge.TransferJobs
