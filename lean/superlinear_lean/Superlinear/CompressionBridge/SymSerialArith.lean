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

public import Superlinear.CompressionBridge.SymUniform

/-!
# Bit-Serial Arithmetic for the Rational-Grid Counter Rule (`compression.md §§1, 8`)
-/

@[expose] public section

namespace Superlinear.CompressionBridge

/-! ## Generic Bit-Sum, Fixed-Width Encoding, and Serial Linear-Combination Lemmas -/

/-- Little-endian natural number value of the first `n` bits of a Boolean stream. -/
def bitsSum (f : ℕ → Bool) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, if f i then 2 ^ i else 0

@[simp] lemma bitsSum_zero (f : ℕ → Bool) : bitsSum f 0 = 0 := by
  simp [bitsSum]

lemma bitsSum_succ (f : ℕ → Bool) (n : ℕ) :
    bitsSum f (n + 1) = bitsSum f n + if f n then 2 ^ n else 0 := by
  simp [bitsSum, Finset.sum_range_succ]

lemma bitsSum_lt (f : ℕ → Bool) (n : ℕ) : bitsSum f n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [bitsSum_succ, Nat.pow_succ]
    cases f n <;> simp <;> omega

lemma bitsSum_congr {f g : ℕ → Bool} {n : ℕ} (h : ∀ i < n, f i = g i) :
    bitsSum f n = bitsSum g n := by
  unfold bitsSum
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h i (Finset.mem_range.mp hi)]

lemma bitsSum_eq_of_lt_pow {f : ℕ → Bool} {M W : ℕ}
    (hMW : M ≤ W) (hlt : bitsSum f W < 2 ^ M) :
    bitsSum f M = bitsSum f W := by
  induction W with
  | zero =>
    obtain rfl : M = 0 := by omega
    rfl
  | succ W ih =>
    rcases eq_or_lt_of_le hMW with rfl | hltW
    · rfl
    · have hle : M ≤ W := by omega
      have hW_lt : bitsSum f W < 2 ^ M := by
        rw [bitsSum_succ] at hlt
        omega
      have hfW : f W = false := by
        by_contra hne
        have htrue : f W = true := Bool.eq_true_of_not_eq_false hne
        rw [bitsSum_succ, htrue, if_pos rfl] at hlt
        have hpow : 2 ^ M ≤ 2 ^ W := Nat.pow_le_pow_right (by omega) hle
        omega
      rw [bitsSum_succ, hfW, if_neg Bool.false_ne_true, Nat.add_zero]
      exact ih hle hW_lt

lemma bitsSum_delay {x del : ℕ → Bool} {d W : ℕ}
    (hdW : d ≤ W)
    (hdel : ∀ i < W, del i = if d ≤ i then x (i - d) else false)
    (hlt : bitsSum x W < 2 ^ (W - d)) :
    bitsSum del W = 2 ^ d * bitsSum x W := by
  have hsub : bitsSum x (W - d) = bitsSum x W :=
    bitsSum_eq_of_lt_pow (Nat.sub_le W d) hlt
  have hsplit : W = d + (W - d) := (Nat.add_sub_of_le hdW).symm
  conv_lhs => unfold bitsSum; rw [hsplit, Finset.sum_range_add]
  have hzero : (∑ i ∈ Finset.range d, if del i then 2 ^ i else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' : i < d := Finset.mem_range.mp hi
    have hdi : ¬ d ≤ i := Nat.not_le_of_gt hi'
    simp [hdel i (by omega), hdi]
  rw [hzero, Nat.zero_add]
  have hrhs : (∑ j ∈ Finset.range (W - d), if del (d + j) then 2 ^ (d + j) else 0) =
      2 ^ d * bitsSum x (W - d) := by
    unfold bitsSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < W - d := Finset.mem_range.mp hj
    rw [hdel (d + j) (by omega), if_pos (Nat.le_add_right d j), Nat.add_sub_cancel_left,
      Nat.pow_add]
    by_cases hxj : x j <;> simp [hxj]
  rw [hrhs, hsub]

/-- Little-endian natural number value of `Fin k → Bool`. -/
def fnVal {k : ℕ} (f : Fin k → Bool) : ℕ :=
  ∑ i : Fin k, if f i then 2 ^ (i : ℕ) else 0

/-- Bit representation of `n` in `Fin k → Bool` (LSB first). -/
def natToFn (k n : ℕ) : Fin k → Bool :=
  fun i => n.testBit i.1

lemma fnVal_succ {k : ℕ} (f : Fin (k + 1) → Bool) :
    fnVal f = (if f 0 then 1 else 0) + 2 * fnVal (fun i : Fin k => f i.succ) := by
  unfold fnVal
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.pow_zero, Fin.val_succ, Nat.pow_succ, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : f i.succ <;> simp [hi, Nat.mul_comm]

lemma fnVal_lt {k : ℕ} (f : Fin k → Bool) : fnVal f < 2 ^ k := by
  induction k with
  | zero => simp [fnVal]
  | succ k ih =>
    rw [fnVal_succ, Nat.pow_succ]
    have hlt := ih (fun i : Fin k => f i.succ)
    cases f 0 <;> simp <;> omega

lemma testBit_fnVal {k : ℕ} (f : Fin k → Bool) (i : ℕ) :
    (fnVal f).testBit i = if h : i < k then f ⟨i, h⟩ else false := by
  induction k generalizing i with
  | zero => simp [fnVal]
  | succ k ih =>
    rw [fnVal_succ]
    cases i with
    | zero =>
      simp only [Nat.zero_lt_succ, ↓reduceDIte, Fin.zero_eta]
      rw [Nat.testBit_zero]
      by_cases h0 : f 0
      · simp [h0]
      · simp [h0]
    | succ i =>
      rw [Nat.testBit_succ]
      have hdiv : ((if f 0 then 1 else 0) + 2 * fnVal (fun j : Fin k => f j.succ)) / 2 =
          fnVal (fun j : Fin k => f j.succ) := by
        by_cases h0 : f 0 <;> simp [h0]
        omega
      rw [hdiv, ih]
      by_cases hi : i < k
      · have hi1 : i + 1 < k + 1 := by omega
        simp [hi, hi1]
      · have hi1 : ¬ i + 1 < k + 1 := by omega
        simp [hi, hi1]

lemma fnVal_natToFn {k n : ℕ} (hn : n < 2 ^ k) : fnVal (natToFn k n) = n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_fnVal]
  by_cases hi : i < k
  · simp [hi, natToFn]
  · have hlt : n < 2 ^ i := lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) (by omega))
    simp [hi, Nat.testBit_lt_two_pow hlt]

lemma natToFn_fnVal {k : ℕ} (f : Fin k → Bool) : natToFn k (fnVal f) = f := by
  funext i
  simp [natToFn, testBit_fnVal, i.isLt]

lemma bitsSum_testBit {m k : ℕ} (hm : m < 2 ^ k) :
    bitsSum (fun i => m.testBit i) k = m := by
  have h : bitsSum (fun i => m.testBit i) k = fnVal (natToFn k m) := by
    unfold bitsSum fnVal natToFn
    rw [← Fin.sum_univ_eq_sum_range]
  rw [h, fnVal_natToFn hm]

lemma bitsSum_testBit_of_le {m k W : ℕ} (hm : m < 2 ^ k) (hkW : k ≤ W) :
    bitsSum (fun i => m.testBit i) W = m := by
  have hmW : m < 2 ^ W := lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) hkW)
  exact bitsSum_testBit hmW

/-- Generic bit-serial linear-combination identity (natural-number streams). -/
lemma serial_linComb {ι : Type*} (J : Finset ι) (c : ι → ℕ) (x : ι → ℕ → ℕ)
    (out cy : ℕ → ℕ) (N : ℕ)
    (hstep : ∀ i < N,
      out i = (∑ j ∈ J, c j * x j i + cy i) % 2 ∧
      cy (i + 1) = (∑ j ∈ J, c j * x j i + cy i) / 2) :
    ∀ n ≤ N, (∑ i ∈ Finset.range n, out i * 2 ^ i) + cy n * 2 ^ n =
      (∑ j ∈ J, c j * ∑ i ∈ Finset.range n, x j i * 2 ^ i) + cy 0 := by
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    have hnN : n < N := by omega
    obtain ⟨hout, hcy⟩ := hstep n hnN
    have ih' := ih (by omega)
    have hsplit : out n * 2 ^ n + cy (n + 1) * 2 ^ (n + 1) =
        (out n + 2 * cy (n + 1)) * 2 ^ n := by
      rw [Nat.pow_succ]
      ring
    have hdiv : out n + 2 * cy (n + 1) = (∑ j ∈ J, c j * x j n) + cy n := by
      rw [hout, hcy]
      omega
    calc (∑ i ∈ Finset.range (n + 1), out i * 2 ^ i) + cy (n + 1) * 2 ^ (n + 1)
        = (∑ i ∈ Finset.range n, out i * 2 ^ i) +
            (out n * 2 ^ n + cy (n + 1) * 2 ^ (n + 1)) := by
          rw [Finset.sum_range_succ, Nat.add_assoc]
      _ = (∑ i ∈ Finset.range n, out i * 2 ^ i) +
            ((∑ j ∈ J, c j * x j n) + cy n) * 2 ^ n := by rw [hsplit, hdiv]
      _ = ((∑ i ∈ Finset.range n, out i * 2 ^ i) + cy n * 2 ^ n) +
            (∑ j ∈ J, c j * x j n) * 2 ^ n := by ring
      _ = (∑ j ∈ J, c j * ∑ i ∈ Finset.range n, x j i * 2 ^ i) + cy 0 +
            (∑ j ∈ J, c j * (x j n * 2 ^ n)) := by
          rw [ih', Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = (∑ j ∈ J, c j * ∑ i ∈ Finset.range (n + 1), x j i * 2 ^ i) + cy 0 := by
          rw [Nat.add_right_comm, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_range_succ, Nat.mul_add]

/-- Boolean-stream specialization of `serial_linComb` with zero initial carry and `< 2^W`
overflow-free cancellation. -/
lemma serial_linComb_bool {ι : Type*} (J : Finset ι) (c : ι → ℕ)
    (x : ι → ℕ → Bool) (out : ℕ → Bool) (cy : ℕ → ℕ) (W : ℕ)
    (hcy0 : cy 0 = 0)
    (hstep : ∀ i < W,
      let s := (∑ j ∈ J, if x j i then c j else 0) + cy i
      out i = decide (s % 2 = 1) ∧ cy (i + 1) = s / 2)
    (hlt : (∑ j ∈ J, c j * bitsSum (x j) W) < 2 ^ W) :
    bitsSum out W = ∑ j ∈ J, c j * bitsSum (x j) W := by
  let xN : ι → ℕ → ℕ := fun j i => if x j i then 1 else 0
  let outN : ℕ → ℕ := fun i => if out i then 1 else 0
  have hstepN : ∀ i < W,
      outN i = (∑ j ∈ J, c j * xN j i + cy i) % 2 ∧
      cy (i + 1) = (∑ j ∈ J, c j * xN j i + cy i) / 2 := by
    intro i hi
    obtain ⟨ho, hc⟩ := hstep i hi
    have hsum : (∑ j ∈ J, c j * xN j i) = ∑ j ∈ J, if x j i then c j else 0 := by
      refine Finset.sum_congr rfl fun j _ => by by_cases hx : x j i <;> simp [xN, hx]
    rw [hsum]
    refine ⟨?_, hc⟩
    dsimp only [outN]
    rw [ho]
    set s := (∑ j ∈ J, if x j i then c j else 0) + cy i
    rcases Nat.mod_two_eq_zero_or_one s with hs | hs <;> simp [hs]
  have hlin := serial_linComb J c xN outN cy W hstepN W le_rfl
  have houtSum : (∑ i ∈ Finset.range W, outN i * 2 ^ i) = bitsSum out W := by
    unfold bitsSum
    refine Finset.sum_congr rfl fun i _ => by by_cases ho : out i <;> simp [outN, ho]
  have hxSum : ∀ j, (∑ i ∈ Finset.range W, xN j i * 2 ^ i) = bitsSum (x j) W := by
    intro j
    unfold bitsSum
    refine Finset.sum_congr rfl fun i _ => by by_cases hx : x j i <;> simp [xN, hx]
  rw [houtSum, hcy0, Nat.add_zero] at hlin
  simp_rw [hxSum] at hlin
  have hcyW : cy W = 0 := by
    by_contra hne
    have hge : 2 ^ W ≤ cy W * 2 ^ W := Nat.le_mul_of_pos_left (2 ^ W) (Nat.pos_of_ne_zero hne)
    omega
  rw [hcyW, Nat.zero_mul, Nat.add_zero] at hlin
  exact hlin

/-- Generic bounded-carry invariant: if per-step input sum `S i ≤ M + 1` and `cy 0 ≤ M`, then
`cy n ≤ M` for all `n ≤ N`. -/
lemma serial_carry_le (S cy : ℕ → ℕ) (N M : ℕ)
    (h0 : cy 0 ≤ M) (hS : ∀ i < N, S i ≤ M + 1)
    (hcy : ∀ i < N, cy (i + 1) = (S i + cy i) / 2) :
    ∀ n ≤ N, cy n ≤ M := by
  intro n hn
  induction n with
  | zero => exact h0
  | succ n ih =>
    have hnN : n < N := by omega
    rw [hcy n hnN]
    have h1 := hS n hnN
    have h2 := ih (by omega)
    omega

/-- Non-circular bounded-carry invariant for fixed-width `natToFn` carry registers. -/
lemma serial_carry_fn_eq (S cy : ℕ → ℕ) (N M B : ℕ)
    (h0 : cy 0 = 0) (hS : ∀ i < N, S i ≤ M + 1) (hMB : M < B)
    (hcy : ∀ i < N, (S i + cy i) / 2 < B → cy (i + 1) = (S i + cy i) / 2) :
    ∀ n ≤ N, cy n ≤ M ∧ ∀ i < n, cy (i + 1) = (S i + cy i) / 2 := by
  intro n hn
  induction n with
  | zero => exact ⟨by omega, fun i hi => by omega⟩
  | succ n ih =>
    have hnN : n < N := by omega
    obtain ⟨hcy_n, hprev⟩ := ih (by omega)
    have hSn := hS n hnN
    have hdiv_le : (S n + cy n) / 2 ≤ M := by omega
    have hdiv_lt : (S n + cy n) / 2 < B := lt_of_le_of_lt hdiv_le hMB
    have hnext := hcy n hnN hdiv_lt
    refine ⟨by omega, fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
    · exact hprev i hlt
    · exact hnext

/-- Generic LSB-first right-shift register for a `k`-bit constant `v < 2 ^ k`. -/
lemma shiftRight_spec (k W v : ℕ) (hv : v < 2 ^ k) (reg : ℕ → Fin k → Bool)
    (h0 : ∀ j : Fin k, reg 0 j = v.testBit j.1)
    (hstep : ∀ i, i + 1 < W → ∀ j : Fin k,
      reg (i + 1) j = if h : j.1 + 1 < k then reg i ⟨j.1 + 1, h⟩ else false) :
    ∀ i < W, ∀ j : Fin k, reg i j = v.testBit (i + j.1) := by
  intro i hi
  induction i with
  | zero =>
    intro j
    simpa using h0 j
  | succ i ih =>
    intro j
    rw [hstep i hi j]
    by_cases hjk : j.1 + 1 < k
    · rw [dif_pos hjk, ih (by omega) ⟨j.1 + 1, hjk⟩]
      dsimp only
      congr 1
      omega
    · rw [dif_neg hjk]
      have hlt : v < 2 ^ (i + 1 + j.1) :=
        lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega))
      exact (Nat.testBit_lt_two_pow hlt).symm

/-- Generic delay-line recurrence `del i d = if d ≤ i then x (i - d) else false`. -/
lemma delayLine_spec (D W : ℕ) (x : ℕ → Bool) (del : ℕ → Fin D → Bool)
    (h0 : ∀ d : Fin D, del 0 d = if d.1 = 0 then x 0 else false)
    (hstep : ∀ i, i + 1 < W → ∀ d : Fin D,
      del (i + 1) d = if d.1 = 0 then x (i + 1) else del i ⟨d.1 - 1, by omega⟩) :
    ∀ i < W, ∀ d : Fin D, del i d = if d.1 ≤ i then x (i - d.1) else false := by
  intro i hi
  induction i with
  | zero =>
    intro d
    rcases eq_or_ne d.1 0 with hd | hd
    · simp [h0 d, hd]
    · simp [h0 d, hd, Nat.not_le_of_gt (Nat.pos_of_ne_zero hd)]
  | succ i ih =>
    intro d
    rw [hstep i hi d]
    rcases eq_or_ne d.1 0 with hd | hd
    · simp [hd]
    · have hd1 : 1 ≤ d.1 := Nat.pos_of_ne_zero hd
      rw [if_neg hd, ih (by omega) ⟨d.1 - 1, by omega⟩]
      dsimp only
      by_cases hle : d.1 ≤ i + 1
      · rw [if_pos (by omega), if_pos hle]
        congr 1
        omega
      · rw [if_neg (by omega), if_neg hle]

/-- Generic LSB-first `≤` comparison state machine. -/
lemma serial_cmp_lsb (W : ℕ) (l r cmp : ℕ → Bool)
    (h0 : cmp 0 = if l 0 = r 0 then true else r 0)
    (hstep : ∀ i, i + 1 < W → cmp (i + 1) = if l (i + 1) = r (i + 1) then cmp i else r (i + 1)) :
    ∀ n < W, cmp n = decide (bitsSum l (n + 1) ≤ bitsSum r (n + 1)) := by
  intro n hn
  induction n with
  | zero =>
    rw [h0, bitsSum_succ, bitsSum_succ, bitsSum_zero, bitsSum_zero]
    cases l 0 <;> cases r 0 <;> decide
  | succ n ih =>
    rw [hstep n hn, ih (by omega), bitsSum_succ l (n + 1), bitsSum_succ r (n + 1)]
    have hl := bitsSum_lt l (n + 1)
    have hr := bitsSum_lt r (n + 1)
    cases hl1 : l (n + 1) <;> cases hr1 : r (n + 1) <;> simp <;> omega

/-- Generic prefix-OR (`nz`) state machine. -/
lemma serial_nz_spec (W : ℕ) (anyV nz : ℕ → Bool)
    (h0 : nz 0 = anyV 0)
    (hstep : ∀ i, i + 1 < W → nz (i + 1) = (nz i || anyV (i + 1))) :
    ∀ n < W, nz n = true ↔ ∃ i ≤ n, anyV i = true := by
  intro n hn
  induction n with
  | zero =>
    rw [h0]
    constructor
    · intro h
      exact ⟨0, le_rfl, h⟩
    · rintro ⟨i, hi, ha⟩
      obtain rfl : i = 0 := by omega
      exact ha
  | succ n ih =>
    rw [hstep n hn, Bool.or_eq_true, ih (by omega)]
    constructor
    · rintro (⟨i, hi, ha⟩ | ha)
      · exact ⟨i, by omega, ha⟩
      · exact ⟨n + 1, le_rfl, ha⟩
    · rintro ⟨i, hi, ha⟩
      rcases lt_or_eq_of_le hi with hlt | rfl
      · exact Or.inl ⟨i, by omega, ha⟩
      · exact Or.inr ha

/-! ## Bit-Packing Helpers for Fixed-Width State Vectors -/

/-- Concatenate two bit-vectors `Fin a → Bool` and `Fin b → Bool`. -/
def joinBits {a b : ℕ} (f : Fin a → Bool) (g : Fin b → Bool) : Fin (a + b) → Bool :=
  fun i => if h : i.1 < a then f ⟨i.1, h⟩
    else g ⟨i.1 - a, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp h) i.2⟩

/-- Left slice of `Fin (a + b) → Bool`. -/
def fstBits {a b : ℕ} (h : Fin (a + b) → Bool) : Fin a → Bool :=
  fun i => h ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right a b)⟩

/-- Right slice of `Fin (a + b) → Bool`. -/
def sndBits {a b : ℕ} (h : Fin (a + b) → Bool) : Fin b → Bool :=
  fun i => h ⟨a + i.1, Nat.add_lt_add_left i.2 a⟩

@[simp] lemma fstBits_joinBits {a b : ℕ} (f : Fin a → Bool) (g : Fin b → Bool) :
    fstBits (joinBits f g) = f := by
  funext i
  simp [fstBits, joinBits, i.isLt]

@[simp] lemma sndBits_joinBits {a b : ℕ} (f : Fin a → Bool) (g : Fin b → Bool) :
    sndBits (joinBits f g) = g := by
  funext i
  have hlt : ¬ a + i.1 < a := by omega
  simp [sndBits, joinBits, hlt]

lemma joinBits_lt {a b : ℕ} (f : Fin a → Bool) (g : Fin b → Bool) (i : Fin (a + b))
    (hi : i.1 < a) : joinBits f g i = f ⟨i.1, hi⟩ :=
  dif_pos hi

/-- Pack a 2D array `Fin m → Fin k → Bool` into `Fin (m * k) → Bool`. -/
def packArr {m k : ℕ} (f : Fin m → Fin k → Bool) : Fin (m * k) → Bool :=
  fun p =>
    have hk : 0 < k := Nat.pos_of_ne_zero fun h =>
      Nat.not_lt_zero p.1 (Nat.lt_of_lt_of_eq p.2 ((congrArg (m * ·) h).trans (Nat.mul_zero m)))
    f ⟨p.1 / k, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.2 (Nat.mul_comm m k))⟩
      ⟨p.1 % k, Nat.mod_lt p.1 hk⟩

/-- Unpack `Fin (m * k) → Bool` into `Fin m → Fin k → Bool`. -/
def unpackArr {m k : ℕ} (v : Fin (m * k) → Bool) : Fin m → Fin k → Bool :=
  fun i j => v ⟨i.1 * k + j.1,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.2 (i.1 * k))
      (Nat.le_trans (Nat.le_of_eq (Nat.succ_mul i.1 k).symm) (Nat.mul_le_mul_right k i.2))⟩

lemma packArr_mk {m k : ℕ} (f : Fin m → Fin k → Bool) (i : Fin m) (j : Fin k)
    (h : i.1 * k + j.1 < m * k) :
    packArr f ⟨i.1 * k + j.1, h⟩ = f i j := by
  dsimp only [packArr]
  have hk : 0 < k := Nat.zero_lt_of_lt j.2
  have hdiv : (i.1 * k + j.1) / k = i.1 := by
    rw [Nat.mul_comm i.1 k, Nat.mul_add_div hk, Nat.div_eq_of_lt j.2, Nat.add_zero]
  have hmod : (i.1 * k + j.1) % k = j.1 := by
    rw [Nat.mul_comm i.1 k, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
  exact congr (congrArg f (Fin.ext hdiv)) (Fin.ext hmod)

@[simp] lemma unpackArr_packArr {m k : ℕ} (f : Fin m → Fin k → Bool) :
    unpackArr (packArr f) = f := by
  funext i j
  exact packArr_mk f i j _

/-! ## Rational-Grid Counter Specification and Bit-Serial State Rule -/

/-- Fixed constants for the bit-serial rational-grid counter rule. -/
structure PickConsts where
  nE : ℕ
  ib : ℕ
  KE : ℕ
  D₁ : ℕ
  D₂ : ℕ
  A : Fin nE → ℕ
  B : Fin nE → ℕ
  hKE : 0 < KE

/-- Pure integer-inequality grid index selected for `v : Fin c.nE → ℕ`. -/
def serialPickG (c : PickConsts) (v : Fin c.nE → ℕ) (e : Fin c.nE) : ℕ :=
  let S_B := ∑ e' : Fin c.nE, c.B e' * (v e') ^ 2
  (List.range c.KE).foldl (fun acc g =>
    if g ^ 2 * c.A e * S_B ≤ c.D₁ * c.D₂ * (v e) ^ 2 then g else acc) 0

/-- Suffix sum of increments `inc b' e` over `b' ∈ [b, R - 1)`. -/
def vSum (c : PickConsts) (inc : ℕ → Fin c.nE → ℕ) (R b : ℕ) (e : Fin c.nE) : ℕ :=
  ∑ b' ∈ Finset.Ico b (R - 1), inc b' e

/-- Counter pick for block `b` and edge `e`: `0` when `vSum = 0`, else `serialPickG`. -/
def cntPick (c : PickConsts) (inc : ℕ → Fin c.nE → ℕ) (R b : ℕ) (e : Fin c.nE) : ℕ :=
  if (fun e => vSum c inc R b e) = 0 then 0 else serialPickG c (fun e => vSum c inc R b e) e

/-- Output bit-width for `pickOut`, satisfying `c.KE ≤ 2 ^ pickKB c` and `0 < pickKB c`. -/
def pickKB (c : PickConsts) : ℕ :=
  max 1 (Nat.clog 2 c.KE)

lemma pickKB_pos (c : PickConsts) : 0 < pickKB c := by
  unfold pickKB
  omega

lemma pickKB_le (c : PickConsts) : c.KE ≤ 2 ^ pickKB c :=
  le_trans (Nat.le_pow_clog (by decide) c.KE)
    (Nat.pow_le_pow_right (by omega) (le_max_right 1 _))

/-- Delay-line depth for `P_e = v_e^2` (covers all `c.B e'` and `c.D₁ * c.D₂`). -/
def pickWP (c : PickConsts) : ℕ :=
  max 1 (max (Finset.univ.sup fun e : Fin c.nE => Nat.clog 2 (c.B e + 1))
    (Nat.clog 2 (c.D₁ * c.D₂ + 1)))

lemma pickWP_pos (c : PickConsts) : 0 < pickWP c := by
  unfold pickWP
  omega

lemma B_lt_two_pow_pickWP (c : PickConsts) (e : Fin c.nE) : c.B e < 2 ^ pickWP c := by
  have h1 : c.B e + 1 ≤ 2 ^ Nat.clog 2 (c.B e + 1) := Nat.le_pow_clog (by decide) _
  have h2 : Nat.clog 2 (c.B e + 1) ≤
      Finset.univ.sup fun e' : Fin c.nE => Nat.clog 2 (c.B e' + 1) :=
    Finset.le_sup (f := fun e' : Fin c.nE => Nat.clog 2 (c.B e' + 1)) (Finset.mem_univ e)
  have h3 : Finset.univ.sup (fun e' : Fin c.nE => Nat.clog 2 (c.B e' + 1)) ≤ pickWP c :=
    le_trans (le_max_left _ _) (le_max_right 1 _)
  have hpow : 2 ^ Nat.clog 2 (c.B e + 1) ≤ 2 ^ pickWP c :=
    Nat.pow_le_pow_right (by omega) (le_trans h2 h3)
  omega

lemma DD_lt_two_pow_pickWP (c : PickConsts) : c.D₁ * c.D₂ < 2 ^ pickWP c := by
  have h1 : c.D₁ * c.D₂ + 1 ≤ 2 ^ Nat.clog 2 (c.D₁ * c.D₂ + 1) := Nat.le_pow_clog (by decide) _
  have h2 : Nat.clog 2 (c.D₁ * c.D₂ + 1) ≤ pickWP c :=
    le_trans (le_max_right _ _) (le_max_right 1 _)
  have hpow : 2 ^ Nat.clog 2 (c.D₁ * c.D₂ + 1) ≤ 2 ^ pickWP c :=
    Nat.pow_le_pow_right (by omega) h2
  omega

/-- Delay-line depth for `S_B` (covers all `g^2 * c.A e` for `g < c.KE`). -/
def pickWL (c : PickConsts) : ℕ :=
  max 1 (Finset.univ.sup fun e : Fin c.nE => Nat.clog 2 (c.KE ^ 2 * c.A e + 1))

lemma pickWL_pos (c : PickConsts) : 0 < pickWL c := by
  unfold pickWL
  omega

lemma g_sq_A_lt_two_pow_pickWL (c : PickConsts) (g : Fin c.KE) (e : Fin c.nE) :
    g.1 ^ 2 * c.A e < 2 ^ pickWL c := by
  have hg : g.1 ^ 2 ≤ c.KE ^ 2 := Nat.pow_le_pow_left g.2.le 2
  have hmul : g.1 ^ 2 * c.A e ≤ c.KE ^ 2 * c.A e := Nat.mul_le_mul_right _ hg
  have h1 : c.KE ^ 2 * c.A e + 1 ≤ 2 ^ Nat.clog 2 (c.KE ^ 2 * c.A e + 1) :=
    Nat.le_pow_clog (by decide) _
  have h2 : Nat.clog 2 (c.KE ^ 2 * c.A e + 1) ≤
      Finset.univ.sup fun e' : Fin c.nE => Nat.clog 2 (c.KE ^ 2 * c.A e' + 1) :=
    Finset.le_sup (f := fun e' : Fin c.nE => Nat.clog 2 (c.KE ^ 2 * c.A e' + 1))
      (Finset.mem_univ e)
  have h3 : Finset.univ.sup (fun e' : Fin c.nE => Nat.clog 2 (c.KE ^ 2 * c.A e' + 1)) ≤
      pickWL c := le_max_right 1 _
  have hpow : 2 ^ Nat.clog 2 (c.KE ^ 2 * c.A e + 1) ≤ 2 ^ pickWL c :=
    Nat.pow_le_pow_right (by omega) (le_trans h2 h3)
  omega

def pickCyPBits (c : PickConsts) : ℕ := Nat.clog 2 (c.ib + 2)
def pickCySBits (c : PickConsts) : ℕ := Nat.clog 2 (c.nE * pickWP c + 1)
def pickCyRtBits (c : PickConsts) : ℕ := Nat.clog 2 (pickWP c + 1)
def pickCyLBits (c : PickConsts) : ℕ := Nat.clog 2 (pickWL c + 1)

lemma lt_two_pow_pickCyPBits (c : PickConsts) : c.ib + 1 < 2 ^ pickCyPBits c := by
  have h : c.ib + 2 ≤ 2 ^ pickCyPBits c := Nat.le_pow_clog (by decide) (c.ib + 2)
  omega

lemma lt_two_pow_pickCySBits (c : PickConsts) : c.nE * pickWP c < 2 ^ pickCySBits c := by
  have h : c.nE * pickWP c + 1 ≤ 2 ^ pickCySBits c :=
    Nat.le_pow_clog (by decide) (c.nE * pickWP c + 1)
  omega

lemma lt_two_pow_pickCyRtBits (c : PickConsts) : pickWP c < 2 ^ pickCyRtBits c := by
  have h : pickWP c + 1 ≤ 2 ^ pickCyRtBits c := Nat.le_pow_clog (by decide) (pickWP c + 1)
  omega

lemma lt_two_pow_pickCyLBits (c : PickConsts) : pickWL c < 2 ^ pickCyLBits c := by
  have h : pickWL c + 1 ≤ 2 ^ pickCyLBits c := Nat.le_pow_clog (by decide) (pickWL c + 1)
  omega

/-- Polynomial-in-`R` upper bound for the column-width condition `pickWidthOK`. -/
def pickWidthBound (c : PickConsts) (R : ℕ) : ℕ :=
  let vMax := R * 2 ^ c.ib
  max (R * 2 ^ (2 * c.ib))
    (max (2 ^ pickWP c) (2 ^ pickWL c * (∑ e' : Fin c.nE, c.B e' + 1)) * vMax ^ 2)

/-- Sufficient column width `W` for `pickRule` on `R` blocks. -/
def pickWidthOK (c : PickConsts) (R W : ℕ) : Prop :=
  pickWidthBound c R < 2 ^ W

/-- Per-edge state stored in each grid cell. -/
structure EdgeState (c : PickConsts) where
  out : Fin (pickKB c) → Bool
  incConst : Fin c.ib → Bool
  incShift : Fin c.ib → Bool
  incSqShift : Fin (2 * c.ib) → Bool
  vBit : Bool
  cyV : Bool
  vUpDel : Fin (c.ib + 1) → Bool
  cyP : Fin (pickCyPBits c) → Bool
  pDel : Fin (pickWP c) → Bool
  cyRt : Fin (pickCyRtBits c) → Bool
  cyL : Fin c.KE → Fin (pickCyLBits c) → Bool
  cmp : Fin c.KE → Bool

/-- Full state of one grid cell `(b, i)`. -/
structure PickState (c : PickConsts) where
  edge : Fin c.nE → EdgeState c
  cyS : Fin (pickCySBits c) → Bool
  sDel : Fin (pickWL c) → Bool
  nz : Bool

def edgeIncsCS (c : PickConsts) : ℕ := c.ib + (c.ib + 2 * c.ib)
def edgeVCS (c : PickConsts) : ℕ := 1 + (1 + (c.ib + 1))
def edgePCS (c : PickConsts) : ℕ := pickCyPBits c + (pickWP c + pickCyRtBits c)
def edgeGCS (c : PickConsts) : ℕ := c.KE * pickCyLBits c + c.KE
def edgeRestCS (c : PickConsts) : ℕ := edgeIncsCS c + (edgeVCS c + (edgePCS c + edgeGCS c))
def edgeCS (c : PickConsts) : ℕ := pickKB c + edgeRestCS c
def globalCS (c : PickConsts) : ℕ := pickCySBits c + (pickWL c + 1)

/-- Total cell-state bit width for `pickRule`. -/
def pickCS (c : PickConsts) : ℕ := c.nE * edgeCS c + globalCS c

/-- Encode an `EdgeState` into `Fin (edgeCS c) → Bool`. -/
def encodeEdge (c : PickConsts) (s : EdgeState c) : Fin (edgeCS c) → Bool :=
  let incs := joinBits s.incConst (joinBits s.incShift s.incSqShift)
  let vs := joinBits (fun _ : Fin 1 => s.vBit) (joinBits (fun _ : Fin 1 => s.cyV) s.vUpDel)
  let ps := joinBits s.cyP (joinBits s.pDel s.cyRt)
  let gs := joinBits (packArr s.cyL) s.cmp
  joinBits s.out (joinBits incs (joinBits vs (joinBits ps gs)))

/-- Decode `Fin (edgeCS c) → Bool` into an `EdgeState`. -/
def decodeEdge (c : PickConsts) (v : Fin (edgeCS c) → Bool) : EdgeState c :=
  let out := fstBits v
  let rest : Fin (edgeRestCS c) → Bool := sndBits v
  let incs : Fin (edgeIncsCS c) → Bool := fstBits rest
  let r1 : Fin (edgeVCS c + (edgePCS c + edgeGCS c)) → Bool := sndBits rest
  let vs : Fin (edgeVCS c) → Bool := fstBits r1
  let r2 : Fin (edgePCS c + edgeGCS c) → Bool := sndBits r1
  let ps : Fin (edgePCS c) → Bool := fstBits r2
  let gs : Fin (edgeGCS c) → Bool := sndBits r2
  { out := out
    incConst := fstBits incs
    incShift := fstBits (sndBits incs)
    incSqShift := sndBits (sndBits incs)
    vBit := (fstBits vs) ⟨0, Nat.zero_lt_one⟩
    cyV := (fstBits (sndBits vs)) ⟨0, Nat.zero_lt_one⟩
    vUpDel := sndBits (sndBits vs)
    cyP := fstBits ps
    pDel := fstBits (sndBits ps)
    cyRt := sndBits (sndBits ps)
    cyL := unpackArr (fstBits gs)
    cmp := sndBits gs }

@[simp] lemma decodeEdge_encodeEdge (c : PickConsts) (s : EdgeState c) :
    decodeEdge c (encodeEdge c s) = s := by
  cases s
  dsimp only [decodeEdge, encodeEdge, edgeIncsCS, edgeVCS, edgePCS, edgeGCS, edgeRestCS, edgeCS]
  simp only [fstBits_joinBits, sndBits_joinBits, unpackArr_packArr]

/-- Encode a `PickState` into `Fin (pickCS c) → Bool`. -/
def encodeState (c : PickConsts) (s : PickState c) : Fin (pickCS c) → Bool :=
  let edges := packArr (fun e => encodeEdge c (s.edge e))
  let glob := joinBits s.cyS (joinBits s.sDel (fun _ : Fin 1 => s.nz))
  joinBits edges glob

/-- Decode `Fin (pickCS c) → Bool` into a `PickState`. -/
def decodeState (c : PickConsts) (v : Fin (pickCS c) → Bool) : PickState c :=
  let edges := unpackArr (fstBits v)
  let glob : Fin (globalCS c) → Bool := sndBits v
  { edge := fun e => decodeEdge c (edges e)
    cyS := fstBits glob
    sDel := fstBits (sndBits glob)
    nz := (sndBits (sndBits glob)) ⟨0, Nat.zero_lt_one⟩ }

@[simp] lemma decodeState_encodeState (c : PickConsts) (s : PickState c) :
    decodeState c (encodeState c s) = s := by
  cases s
  dsimp only [decodeState, encodeState, globalCS, pickCS]
  simp only [fstBits_joinBits, sndBits_joinBits, unpackArr_packArr, decodeEdge_encodeEdge]

/-- All-false `EdgeState`. -/
def zeroEdge (c : PickConsts) : EdgeState c where
  out := fun _ => false
  incConst := fun _ => false
  incShift := fun _ => false
  incSqShift := fun _ => false
  vBit := false
  cyV := false
  vUpDel := fun _ => false
  cyP := fun _ => false
  pDel := fun _ => false
  cyRt := fun _ => false
  cyL := fun _ _ => false
  cmp := fun _ => false

/-- All-false `PickState`. -/
def zeroState (c : PickConsts) : PickState c where
  edge := fun _ => zeroEdge c
  cyS := fun _ => false
  sDel := fun _ => false
  nz := false

@[simp] lemma decodeState_false (c : PickConsts) :
    decodeState c (fun _ => false) = zeroState c := rfl

/-- Wire index in `Fin (pickCS c)` carrying bit `t` of the output pick for edge `e`. -/
def pickOut (c : PickConsts) (e : Fin c.nE) (t : Fin (pickKB c)) : Fin (pickCS c) :=
  ⟨e.1 * edgeCS c + t.1,
    Nat.lt_of_lt_of_le
      (Nat.lt_of_lt_of_le
        (Nat.add_lt_add_left (Nat.lt_of_lt_of_le t.2 (Nat.le_add_right _ _)) (e.1 * edgeCS c))
        (Nat.le_trans (Nat.le_of_eq (Nat.succ_mul e.1 (edgeCS c)).symm)
          (Nat.mul_le_mul_right (edgeCS c) e.2)))
      (Nat.le_add_right _ _)⟩

@[simp] lemma encodeState_pickOut (c : PickConsts) (s : PickState c)
    (e : Fin c.nE) (t : Fin (pickKB c)) :
    encodeState c s (pickOut c e t) = (s.edge e).out t := by
  have ht_edge : t.1 < edgeCS c := lt_of_lt_of_le t.2 (Nat.le_add_right _ _)
  have hlt1 : e.1 * edgeCS c + t.1 < c.nE * edgeCS c := by
    calc e.1 * edgeCS c + t.1 < e.1 * edgeCS c + edgeCS c := Nat.add_lt_add_left ht_edge _
      _ = (e.1 + 1) * edgeCS c := by ring
      _ ≤ c.nE * edgeCS c := Nat.mul_le_mul_right _ e.2
  dsimp only [encodeState, pickOut, globalCS, pickCS]
  rw [joinBits_lt _ _ _ hlt1, packArr_mk _ e ⟨t.1, ht_edge⟩ hlt1]
  dsimp only [encodeEdge, edgeRestCS, edgeIncsCS, edgeVCS, edgePCS, edgeGCS, edgeCS]
  rw [joinBits_lt _ _ _ t.2]

/-- One column transition of `pickRule` (when `lastBlock = false`). -/
def pickStep (c : PickConsts) (firstCol : Bool) (ls us : PickState c)
    (rowIn : Fin (c.nE * c.ib) → Bool) : PickState c :=
  let rowArr : Fin c.nE → Fin c.ib → Bool := unpackArr rowIn
  let incConst' : Fin c.nE → Fin c.ib → Bool := fun e =>
    if firstCol then rowArr e else (ls.edge e).incConst
  let incShift' : Fin c.nE → Fin c.ib → Bool := fun e =>
    if firstCol then rowArr e
    else fun t => if h : t.1 + 1 < c.ib then (ls.edge e).incShift ⟨t.1 + 1, h⟩ else false
  let incSqShift' : Fin c.nE → Fin (2 * c.ib) → Bool := fun e =>
    if firstCol then natToFn (2 * c.ib) ((fnVal (rowArr e)) ^ 2)
    else fun t => if h : t.1 + 1 < 2 * c.ib then (ls.edge e).incSqShift ⟨t.1 + 1, h⟩ else false
  let incBit : Fin c.nE → Bool := fun e =>
    if h : 0 < c.ib then incShift' e ⟨0, h⟩ else false
  let incSqBit : Fin c.nE → Bool := fun e =>
    if h : 0 < 2 * c.ib then incSqShift' e ⟨0, h⟩ else false
  let sumV : Fin c.nE → ℕ := fun e =>
    (if (us.edge e).vBit then 1 else 0) + (if incBit e then 1 else 0) +
      (if (if firstCol then false else (ls.edge e).cyV) then 1 else 0)
  let vBit' : Fin c.nE → Bool := fun e => decide (sumV e % 2 = 1)
  let cyV' : Fin c.nE → Bool := fun e => decide (sumV e / 2 = 1)
  let vUpDel' : Fin c.nE → Fin (c.ib + 1) → Bool := fun e d =>
    if hd : d.1 = 0 then (us.edge e).vBit
    else if firstCol then false
    else (ls.edge e).vUpDel ⟨d.1 - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hd)
      Nat.one_pos) d.2⟩
  let sumP : Fin c.nE → ℕ := fun e =>
    (if (us.edge e).pDel ⟨0, pickWP_pos c⟩ then 1 else 0) +
      (if incSqBit e then 1 else 0) +
      (∑ d : Fin c.ib, if incConst' e d && vUpDel' e ⟨d.1 + 1, Nat.add_lt_add_right d.2 1⟩
        then 1 else 0) +
      (if firstCol then 0 else fnVal (ls.edge e).cyP)
  let PBit' : Fin c.nE → Bool := fun e => decide (sumP e % 2 = 1)
  let cyP' : Fin c.nE → Fin (pickCyPBits c) → Bool := fun e =>
    natToFn (pickCyPBits c) (sumP e / 2)
  let pDel' : Fin c.nE → Fin (pickWP c) → Bool := fun e d =>
    if hd : d.1 = 0 then PBit' e
    else if firstCol then false
    else (ls.edge e).pDel ⟨d.1 - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hd)
      Nat.one_pos) d.2⟩
  let sumS : ℕ :=
    (∑ e : Fin c.nE, ∑ d : Fin (pickWP c),
      if (c.B e).testBit d.1 && pDel' e d then 1 else 0) +
    (if firstCol then 0 else fnVal ls.cyS)
  let SBit' : Bool := decide (sumS % 2 = 1)
  let cyS' : Fin (pickCySBits c) → Bool := natToFn (pickCySBits c) (sumS / 2)
  let sDel' : Fin (pickWL c) → Bool := fun d =>
    if hd : d.1 = 0 then SBit'
    else if firstCol then false
    else ls.sDel ⟨d.1 - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hd) Nat.one_pos) d.2⟩
  let sumRt : Fin c.nE → ℕ := fun e =>
    (∑ d : Fin (pickWP c), if (c.D₁ * c.D₂).testBit d.1 && pDel' e d then 1 else 0) +
    (if firstCol then 0 else fnVal (ls.edge e).cyRt)
  let RtBit' : Fin c.nE → Bool := fun e => decide (sumRt e % 2 = 1)
  let cyRt' : Fin c.nE → Fin (pickCyRtBits c) → Bool := fun e =>
    natToFn (pickCyRtBits c) (sumRt e / 2)
  let sumL : Fin c.nE → Fin c.KE → ℕ := fun e g =>
    (∑ d : Fin (pickWL c), if (g.1 ^ 2 * c.A e).testBit d.1 && sDel' d then 1 else 0) +
    (if firstCol then 0 else fnVal ((ls.edge e).cyL g))
  let LBit' : Fin c.nE → Fin c.KE → Bool := fun e g => decide (sumL e g % 2 = 1)
  let cyL' : Fin c.nE → Fin c.KE → Fin (pickCyLBits c) → Bool := fun e g =>
    natToFn (pickCyLBits c) (sumL e g / 2)
  let cmp' : Fin c.nE → Fin c.KE → Bool := fun e g =>
    let prev := if firstCol then true else (ls.edge e).cmp g
    if LBit' e g = RtBit' e then prev else RtBit' e
  let anyV : Bool := (List.finRange c.nE).any (fun e => vBit' e)
  let nz' : Bool := (if firstCol then false else ls.nz) || anyV
  let outVal : Fin c.nE → ℕ := fun e =>
    if !nz' then 0
    else (List.range c.KE).foldl (fun acc g =>
      if h : g < c.KE then if cmp' e ⟨g, h⟩ then g else acc else acc) 0
  let out' : Fin c.nE → Fin (pickKB c) → Bool := fun e => natToFn (pickKB c) (outVal e)
  { edge := fun e =>
      { out := out' e
        incConst := incConst' e
        incShift := incShift' e
        incSqShift := incSqShift' e
        vBit := vBit' e
        cyV := cyV' e
        vUpDel := vUpDel' e
        cyP := cyP' e
        pDel := pDel' e
        cyRt := cyRt' e
        cyL := cyL' e
        cmp := cmp' e }
    cyS := cyS'
    sDel := sDel'
    nz := nz' }

/-- Bit-serial counter rule `pickRule`. -/
def pickRule (c : PickConsts) (firstCol lastBlock : Bool)
    (left up : Fin (pickCS c) → Bool) (rowIn : Fin (c.nE * c.ib) → Bool) :
    Fin (pickCS c) → Bool :=
  if lastBlock then fun _ => false
  else encodeState c (pickStep c firstCol (decodeState c left) (decodeState c up) rowIn)

/-! ## `pickStep` Field Projections (`rfl`) -/

private lemma pickStep_incConst_true (c : PickConsts) (ls us : PickState c)
    (rowIn : Fin (c.nE * c.ib) → Bool) (e : Fin c.nE) :
    ((pickStep c true ls us rowIn).edge e).incConst = unpackArr rowIn e := rfl

private lemma pickStep_incConst_false (c : PickConsts) (ls us : PickState c)
    (rowIn : Fin (c.nE * c.ib) → Bool) (e : Fin c.nE) :
    ((pickStep c false ls us rowIn).edge e).incConst = (ls.edge e).incConst := rfl

private lemma pickStep_incShift_true (c : PickConsts) (ls us : PickState c)
    (rowIn : Fin (c.nE * c.ib) → Bool) (e : Fin c.nE) :
    ((pickStep c true ls us rowIn).edge e).incShift = unpackArr rowIn e := rfl

private lemma pickStep_incShift_false (c : PickConsts) (ls us : PickState c)
    (rowIn : Fin (c.nE * c.ib) → Bool) (e : Fin c.nE) (t : Fin c.ib) :
    ((pickStep c false ls us rowIn).edge e).incShift t =
      if h : t.1 + 1 < c.ib then (ls.edge e).incShift ⟨t.1 + 1, h⟩ else false := rfl

private lemma pickStep_incSqShift_true (c : PickConsts) (ls us : PickState c)
    (rowIn : Fin (c.nE * c.ib) → Bool) (e : Fin c.nE) :
    ((pickStep c true ls us rowIn).edge e).incSqShift =
      natToFn (2 * c.ib) ((fnVal (unpackArr rowIn e)) ^ 2) := rfl

private lemma pickStep_incSqShift_false (c : PickConsts) (ls us : PickState c)
    (rowIn : Fin (c.nE * c.ib) → Bool) (e : Fin c.nE) (t : Fin (2 * c.ib)) :
    ((pickStep c false ls us rowIn).edge e).incSqShift t =
      if h : t.1 + 1 < 2 * c.ib then (ls.edge e).incSqShift ⟨t.1 + 1, h⟩ else false := rfl

private lemma pickStep_vBit (c : PickConsts) (fc : Bool) (ls us : PickState c)
    (rowIn : Fin (c.nE * c.ib) → Bool) (e : Fin c.nE) :
    ((pickStep c fc ls us rowIn).edge e).vBit =
      decide (((if (us.edge e).vBit then 1 else 0) +
        (if (if h : 0 < c.ib then ((pickStep c fc ls us rowIn).edge e).incShift ⟨0, h⟩
          else false) then 1 else 0) +
        (if (if fc then false else (ls.edge e).cyV) then 1 else 0)) % 2 = 1) := rfl

private lemma pickStep_cyV (c : PickConsts) (fc : Bool) (ls us : PickState c)
    (rowIn : Fin (c.nE * c.ib) → Bool) (e : Fin c.nE) :
    ((pickStep c fc ls us rowIn).edge e).cyV =
      decide (((if (us.edge e).vBit then 1 else 0) +
        (if (if h : 0 < c.ib then ((pickStep c fc ls us rowIn).edge e).incShift ⟨0, h⟩
          else false) then 1 else 0) +
        (if (if fc then false else (ls.edge e).cyV) then 1 else 0)) / 2 = 1) := rfl

private lemma pickStep_vUpDel (c : PickConsts) (fc : Bool) (ls us : PickState c)
    (rowIn : Fin (c.nE * c.ib) → Bool) (e : Fin c.nE) (d : Fin (c.ib + 1)) :
    ((pickStep c fc ls us rowIn).edge e).vUpDel d =
      if hd : d.1 = 0 then (us.edge e).vBit
      else if fc then false
      else (ls.edge e).vUpDel ⟨d.1 - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hd)
        Nat.one_pos) d.2⟩ := rfl

private lemma pickStep_pDel_zero (c : PickConsts) (fc : Bool) (ls us : PickState c)
    (rowIn : Fin (c.nE * c.ib) → Bool) (e : Fin c.nE) :
    ((pickStep c fc ls us rowIn).edge e).pDel ⟨0, pickWP_pos c⟩ =
      decide (((if (us.edge e).pDel ⟨0, pickWP_pos c⟩ then 1 else 0) +
        (if (if h : 0 < 2 * c.ib then ((pickStep c fc ls us rowIn).edge e).incSqShift ⟨0, h⟩
          else false) then 1 else 0) +
        (∑ d : Fin c.ib, if ((pickStep c fc ls us rowIn).edge e).incConst d &&
          ((pickStep c fc ls us rowIn).edge e).vUpDel ⟨d.1 + 1, Nat.add_lt_add_right d.2 1⟩
          then 1 else 0) +
        (if fc then 0 else fnVal (ls.edge e).cyP)) % 2 = 1) := rfl

private lemma pickStep_cyP (c : PickConsts) (fc : Bool) (ls us : PickState c)
    (rowIn : Fin (c.nE * c.ib) → Bool) (e : Fin c.nE) :
    ((pickStep c fc ls us rowIn).edge e).cyP =
      natToFn (pickCyPBits c) (((if (us.edge e).pDel ⟨0, pickWP_pos c⟩ then 1 else 0) +
        (if (if h : 0 < 2 * c.ib then ((pickStep c fc ls us rowIn).edge e).incSqShift ⟨0, h⟩
          else false) then 1 else 0) +
        (∑ d : Fin c.ib, if ((pickStep c fc ls us rowIn).edge e).incConst d &&
          ((pickStep c fc ls us rowIn).edge e).vUpDel ⟨d.1 + 1, Nat.add_lt_add_right d.2 1⟩
          then 1 else 0) +
        (if fc then 0 else fnVal (ls.edge e).cyP)) / 2) := rfl

private lemma pickStep_pDel (c : PickConsts) (fc : Bool) (ls us : PickState c)
    (rowIn : Fin (c.nE * c.ib) → Bool) (e : Fin c.nE) (d : Fin (pickWP c)) :
    ((pickStep c fc ls us rowIn).edge e).pDel d =
      if hd : d.1 = 0 then ((pickStep c fc ls us rowIn).edge e).pDel ⟨0, pickWP_pos c⟩
      else if fc then false
      else (ls.edge e).pDel ⟨d.1 - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hd)
        Nat.one_pos) d.2⟩ := rfl

private lemma pickStep_sDel_zero (c : PickConsts) (fc : Bool) (ls us : PickState c)
    (rowIn : Fin (c.nE * c.ib) → Bool) :
    (pickStep c fc ls us rowIn).sDel ⟨0, pickWL_pos c⟩ =
      decide (((∑ e : Fin c.nE, ∑ d : Fin (pickWP c),
        if (c.B e).testBit d.1 && ((pickStep c fc ls us rowIn).edge e).pDel d then 1 else 0) +
        (if fc then 0 else fnVal ls.cyS)) % 2 = 1) := rfl

private lemma pickStep_cyS (c : PickConsts) (fc : Bool) (ls us : PickState c)
    (rowIn : Fin (c.nE * c.ib) → Bool) :
    (pickStep c fc ls us rowIn).cyS =
      natToFn (pickCySBits c) (((∑ e : Fin c.nE, ∑ d : Fin (pickWP c),
        if (c.B e).testBit d.1 && ((pickStep c fc ls us rowIn).edge e).pDel d then 1 else 0) +
        (if fc then 0 else fnVal ls.cyS)) / 2) := rfl

private lemma pickStep_sDel (c : PickConsts) (fc : Bool) (ls us : PickState c)
    (rowIn : Fin (c.nE * c.ib) → Bool) (d : Fin (pickWL c)) :
    (pickStep c fc ls us rowIn).sDel d =
      if hd : d.1 = 0 then (pickStep c fc ls us rowIn).sDel ⟨0, pickWL_pos c⟩
      else if fc then false
      else ls.sDel ⟨d.1 - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hd)
        Nat.one_pos) d.2⟩ := rfl

private lemma pickStep_cyRt (c : PickConsts) (fc : Bool) (ls us : PickState c)
    (rowIn : Fin (c.nE * c.ib) → Bool) (e : Fin c.nE) :
    ((pickStep c fc ls us rowIn).edge e).cyRt =
      natToFn (pickCyRtBits c) (((∑ d : Fin (pickWP c),
        if (c.D₁ * c.D₂).testBit d.1 && ((pickStep c fc ls us rowIn).edge e).pDel d
        then 1 else 0) + (if fc then 0 else fnVal (ls.edge e).cyRt)) / 2) := rfl

private lemma pickStep_cyL (c : PickConsts) (fc : Bool) (ls us : PickState c)
    (rowIn : Fin (c.nE * c.ib) → Bool) (e : Fin c.nE) (g : Fin c.KE) :
    ((pickStep c fc ls us rowIn).edge e).cyL g =
      natToFn (pickCyLBits c) (((∑ d : Fin (pickWL c),
        if (g.1 ^ 2 * c.A e).testBit d.1 && (pickStep c fc ls us rowIn).sDel d
        then 1 else 0) + (if fc then 0 else fnVal ((ls.edge e).cyL g))) / 2) := rfl

private lemma pickStep_cmp (c : PickConsts) (fc : Bool) (ls us : PickState c)
    (rowIn : Fin (c.nE * c.ib) → Bool) (e : Fin c.nE) (g : Fin c.KE) :
    ((pickStep c fc ls us rowIn).edge e).cmp g =
      let lB := decide (((∑ d : Fin (pickWL c),
        if (g.1 ^ 2 * c.A e).testBit d.1 && (pickStep c fc ls us rowIn).sDel d
        then 1 else 0) + (if fc then 0 else fnVal ((ls.edge e).cyL g))) % 2 = 1)
      let rB := decide (((∑ d : Fin (pickWP c),
        if (c.D₁ * c.D₂).testBit d.1 && ((pickStep c fc ls us rowIn).edge e).pDel d
        then 1 else 0) + (if fc then 0 else fnVal (ls.edge e).cyRt)) % 2 = 1)
      let prev := if fc then true else (ls.edge e).cmp g
      if lB = rB then prev else rB := rfl

private lemma pickStep_nz (c : PickConsts) (fc : Bool) (ls us : PickState c)
    (rowIn : Fin (c.nE * c.ib) → Bool) :
    (pickStep c fc ls us rowIn).nz =
      ((if fc then false else ls.nz) ||
        (List.finRange c.nE).any (fun e => ((pickStep c fc ls us rowIn).edge e).vBit)) := rfl

private lemma pickStep_out (c : PickConsts) (fc : Bool) (ls us : PickState c)
    (rowIn : Fin (c.nE * c.ib) → Bool) (e : Fin c.nE) :
    ((pickStep c fc ls us rowIn).edge e).out =
      natToFn (pickKB c) (if !(pickStep c fc ls us rowIn).nz then 0
        else (List.range c.KE).foldl (fun acc g =>
          if h : g < c.KE then
            if ((pickStep c fc ls us rowIn).edge e).cmp ⟨g, h⟩ then g else acc
          else acc) 0) := rfl

/-! ## Correctness Proof Helpers -/

private lemma pickWidthOK_two_ib_lt {c : PickConsts} {R W : ℕ}
    (hR : 1 ≤ R) (hW : pickWidthOK c R W) : 2 * c.ib < W := by
  have h1 : 2 ^ (2 * c.ib) ≤ R * 2 ^ (2 * c.ib) := Nat.le_mul_of_pos_left _ hR
  have h2 : R * 2 ^ (2 * c.ib) ≤ pickWidthBound c R := le_max_left _ _
  have hlt : 2 ^ (2 * c.ib) < 2 ^ W := lt_of_le_of_lt (le_trans h1 h2) hW
  exact (Nat.pow_lt_pow_iff_right (by omega)).mp hlt

private lemma pickWidthOK_one_le_W {c : PickConsts} {R W : ℕ}
    (hR : 1 ≤ R) (hW : pickWidthOK c R W) : 1 ≤ W := by
  have h := pickWidthOK_two_ib_lt hR hW
  omega

private lemma pickWidthOK_wP_lt {c : PickConsts} {R W : ℕ}
    (hR : 1 ≤ R) (hW : pickWidthOK c R W) : pickWP c < W := by
  have hvPos : 0 < (R * 2 ^ c.ib) ^ 2 := by positivity
  have h1 : 2 ^ pickWP c ≤ 2 ^ pickWP c * (R * 2 ^ c.ib) ^ 2 := Nat.le_mul_of_pos_right _ hvPos
  have h2 : 2 ^ pickWP c * (R * 2 ^ c.ib) ^ 2 ≤ pickWidthBound c R := by
    refine le_trans ?_ (le_max_right _ _)
    exact Nat.mul_le_mul_right _ (le_max_left _ _)
  have hlt : 2 ^ pickWP c < 2 ^ W := lt_of_le_of_lt (le_trans h1 h2) hW
  exact (Nat.pow_lt_pow_iff_right (by omega)).mp hlt

private lemma pickWidthOK_wL_lt {c : PickConsts} {R W : ℕ}
    (hR : 1 ≤ R) (hW : pickWidthOK c R W) : pickWL c < W := by
  have hPos : 0 < (∑ e' : Fin c.nE, c.B e' + 1) * (R * 2 ^ c.ib) ^ 2 := by positivity
  have h1 : 2 ^ pickWL c ≤
      (2 ^ pickWL c * (∑ e' : Fin c.nE, c.B e' + 1)) * (R * 2 ^ c.ib) ^ 2 := by
    rw [Nat.mul_assoc]
    exact Nat.le_mul_of_pos_right _ hPos
  have h2 : (2 ^ pickWL c * (∑ e' : Fin c.nE, c.B e' + 1)) * (R * 2 ^ c.ib) ^ 2 ≤
      pickWidthBound c R := by
    refine le_trans ?_ (le_max_right _ _)
    exact Nat.mul_le_mul_right _ (le_max_right _ _)
  have hlt : 2 ^ pickWL c < 2 ^ W := lt_of_le_of_lt (le_trans h1 h2) hW
  exact (Nat.pow_lt_pow_iff_right (by omega)).mp hlt

private lemma vSum_succ {c : PickConsts} (inc : ℕ → Fin c.nE → ℕ) {R b : ℕ}
    (hb : b < R - 1) (e : Fin c.nE) :
    vSum c inc R b e = vSum c inc R (b + 1) e + inc b e := by
  unfold vSum
  rw [Finset.sum_eq_sum_Ico_succ_bot hb, Nat.add_comm]

private lemma vSum_lt_vMax {c : PickConsts} {R : ℕ} (hR : 1 ≤ R)
    {inc : ℕ → Fin c.nE → ℕ} (hinc : ∀ b e, inc b e < 2 ^ c.ib)
    (b : ℕ) (e : Fin c.nE) : vSum c inc R b e < R * 2 ^ c.ib := by
  unfold vSum
  have hle : ∑ b' ∈ Finset.Ico b (R - 1), inc b' e ≤
      ∑ _b' ∈ Finset.Ico b (R - 1), (2 ^ c.ib - 1) :=
    Finset.sum_le_sum fun b' _ => Nat.le_sub_one_of_lt (hinc b' e)
  rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul] at hle
  have hcard : R - 1 - b ≤ R - 1 := Nat.sub_le _ _
  have h1 : (R - 1 - b) * (2 ^ c.ib - 1) ≤ (R - 1) * 2 ^ c.ib :=
    Nat.mul_le_mul hcard (Nat.sub_le _ _)
  have h2 : (R - 1) * 2 ^ c.ib < R * 2 ^ c.ib :=
    Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos c.ib)
  exact lt_of_le_of_lt (le_trans hle h1) h2

private lemma vSum_lt_shift_ib {c : PickConsts} {R W : ℕ} (hR : 1 ≤ R) (hW : pickWidthOK c R W)
    {inc : ℕ → Fin c.nE → ℕ} (hinc : ∀ b e, inc b e < 2 ^ c.ib)
    (b : ℕ) (e : Fin c.nE) : vSum c inc R b e < 2 ^ (W - c.ib) := by
  have hibW : c.ib ≤ W := by have := pickWidthOK_two_ib_lt hR hW; omega
  have hlt1 : 2 ^ c.ib * vSum c inc R b e < 2 ^ c.ib * (R * 2 ^ c.ib) :=
    Nat.mul_lt_mul_of_pos_left (vSum_lt_vMax hR hinc b e) (Nat.two_pow_pos c.ib)
  have heq : 2 ^ c.ib * (R * 2 ^ c.ib) = R * 2 ^ (2 * c.ib) := by
    rw [Nat.two_mul, Nat.pow_add]
    ring
  have hlt2 : R * 2 ^ (2 * c.ib) < 2 ^ W :=
    lt_of_le_of_lt (le_max_left _ _) hW
  have hpow : 2 ^ W = 2 ^ c.ib * 2 ^ (W - c.ib) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hibW]
  rw [heq] at hlt1
  have hlt3 : 2 ^ c.ib * vSum c inc R b e < 2 ^ c.ib * 2 ^ (W - c.ib) := by
    rw [← hpow]
    exact lt_trans hlt1 hlt2
  exact Nat.lt_of_mul_lt_mul_left hlt3

private lemma vSum_lt_pow {c : PickConsts} {R W : ℕ} (hR : 1 ≤ R) (hW : pickWidthOK c R W)
    {inc : ℕ → Fin c.nE → ℕ} (hinc : ∀ b e, inc b e < 2 ^ c.ib)
    (b : ℕ) (e : Fin c.nE) : vSum c inc R b e < 2 ^ W :=
  lt_of_lt_of_le (vSum_lt_shift_ib hR hW hinc b e)
    (Nat.pow_le_pow_right (by omega) (Nat.sub_le W c.ib))

private lemma vSum_sq_lt_shift_wP {c : PickConsts} {R W : ℕ} (hR : 1 ≤ R) (hW : pickWidthOK c R W)
    {inc : ℕ → Fin c.nE → ℕ} (hinc : ∀ b e, inc b e < 2 ^ c.ib)
    (b : ℕ) (e : Fin c.nE) : (vSum c inc R b e) ^ 2 < 2 ^ (W - pickWP c) := by
  have hwP : pickWP c ≤ W := (pickWidthOK_wP_lt hR hW).le
  have hsq : (vSum c inc R b e) ^ 2 < (R * 2 ^ c.ib) ^ 2 :=
    Nat.pow_lt_pow_left (vSum_lt_vMax hR hinc b e) (by omega)
  have h1 : 2 ^ pickWP c * (vSum c inc R b e) ^ 2 < 2 ^ pickWP c * (R * 2 ^ c.ib) ^ 2 :=
    Nat.mul_lt_mul_of_pos_left hsq (Nat.two_pow_pos (pickWP c))
  have h2 : 2 ^ pickWP c * (R * 2 ^ c.ib) ^ 2 ≤ pickWidthBound c R :=
    le_trans (Nat.mul_le_mul_right _ (le_max_left _ _)) (le_max_right _ _)
  have hpow : 2 ^ W = 2 ^ pickWP c * 2 ^ (W - pickWP c) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hwP]
  have hlt : 2 ^ pickWP c * (vSum c inc R b e) ^ 2 < 2 ^ pickWP c * 2 ^ (W - pickWP c) := by
    rw [← hpow]
    exact lt_trans h1 (lt_of_le_of_lt h2 hW)
  exact Nat.lt_of_mul_lt_mul_left hlt

private lemma vSum_sq_lt_pow {c : PickConsts} {R W : ℕ} (hR : 1 ≤ R) (hW : pickWidthOK c R W)
    {inc : ℕ → Fin c.nE → ℕ} (hinc : ∀ b e, inc b e < 2 ^ c.ib)
    (b : ℕ) (e : Fin c.nE) : (vSum c inc R b e) ^ 2 < 2 ^ W :=
  lt_of_lt_of_le (vSum_sq_lt_shift_wP hR hW hinc b e)
    (Nat.pow_le_pow_right (by omega) (Nat.sub_le W (pickWP c)))

private lemma DD_mul_vSum_sq_lt_pow {c : PickConsts} {R W : ℕ} (hR : 1 ≤ R)
    (hW : pickWidthOK c R W) {inc : ℕ → Fin c.nE → ℕ} (hinc : ∀ b e, inc b e < 2 ^ c.ib)
    (b : ℕ) (e : Fin c.nE) : c.D₁ * c.D₂ * (vSum c inc R b e) ^ 2 < 2 ^ W := by
  have hwP : pickWP c ≤ W := (pickWidthOK_wP_lt hR hW).le
  by_cases hz : vSum c inc R b e = 0
  · simp [hz]
  · calc c.D₁ * c.D₂ * (vSum c inc R b e) ^ 2
        < 2 ^ pickWP c * (vSum c inc R b e) ^ 2 :=
          Nat.mul_lt_mul_of_pos_right (DD_lt_two_pow_pickWP c) (by positivity)
      _ < 2 ^ pickWP c * 2 ^ (W - pickWP c) :=
          Nat.mul_lt_mul_of_pos_left (vSum_sq_lt_shift_wP hR hW hinc b e) (Nat.two_pow_pos _)
      _ = 2 ^ W := by rw [← Nat.pow_add, Nat.add_sub_of_le hwP]

private lemma SB_lt_shift_wL {c : PickConsts} {R W : ℕ} (hR : 1 ≤ R) (hW : pickWidthOK c R W)
    {inc : ℕ → Fin c.nE → ℕ} (hinc : ∀ b e, inc b e < 2 ^ c.ib) (b : ℕ) :
    (∑ e' : Fin c.nE, c.B e' * (vSum c inc R b e') ^ 2) < 2 ^ (W - pickWL c) := by
  have hwL : pickWL c ≤ W := (pickWidthOK_wL_lt hR hW).le
  have hvPos : 0 < (R * 2 ^ c.ib) ^ 2 := by positivity
  have hS1 : (∑ e' : Fin c.nE, c.B e' * (vSum c inc R b e') ^ 2) ≤
      ∑ e' : Fin c.nE, c.B e' * (R * 2 ^ c.ib) ^ 2 :=
    Finset.sum_le_sum fun e' _ =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (vSum_lt_vMax hR hinc b e').le 2)
  rw [← Finset.sum_mul] at hS1
  have hS2 : (∑ e' : Fin c.nE, c.B e') * (R * 2 ^ c.ib) ^ 2 <
      (∑ e' : Fin c.nE, c.B e' + 1) * (R * 2 ^ c.ib) ^ 2 :=
    Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hvPos
  have hlt1 : 2 ^ pickWL c * (∑ e' : Fin c.nE, c.B e' * (vSum c inc R b e') ^ 2) <
      (2 ^ pickWL c * (∑ e' : Fin c.nE, c.B e' + 1)) * (R * 2 ^ c.ib) ^ 2 := by
    rw [Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt hS1 hS2) (Nat.two_pow_pos (pickWL c))
  have h2 : (2 ^ pickWL c * (∑ e' : Fin c.nE, c.B e' + 1)) * (R * 2 ^ c.ib) ^ 2 ≤
      pickWidthBound c R :=
    le_trans (Nat.mul_le_mul_right _ (le_max_right _ _)) (le_max_right _ _)
  have hpow : 2 ^ W = 2 ^ pickWL c * 2 ^ (W - pickWL c) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hwL]
  have hlt2 : 2 ^ pickWL c * (∑ e' : Fin c.nE, c.B e' * (vSum c inc R b e') ^ 2) <
      2 ^ pickWL c * 2 ^ (W - pickWL c) := by
    rw [← hpow]
    exact lt_trans hlt1 (lt_of_le_of_lt h2 hW)
  exact Nat.lt_of_mul_lt_mul_left hlt2

private lemma SB_lt_pow {c : PickConsts} {R W : ℕ} (hR : 1 ≤ R) (hW : pickWidthOK c R W)
    {inc : ℕ → Fin c.nE → ℕ} (hinc : ∀ b e, inc b e < 2 ^ c.ib) (b : ℕ) :
    (∑ e' : Fin c.nE, c.B e' * (vSum c inc R b e') ^ 2) < 2 ^ W :=
  lt_of_lt_of_le (SB_lt_shift_wL hR hW hinc b)
    (Nat.pow_le_pow_right (by omega) (Nat.sub_le W (pickWL c)))

private lemma L_lt_pow {c : PickConsts} {R W : ℕ} (hR : 1 ≤ R) (hW : pickWidthOK c R W)
    {inc : ℕ → Fin c.nE → ℕ} (hinc : ∀ b e, inc b e < 2 ^ c.ib)
    (b : ℕ) (e : Fin c.nE) (g : Fin c.KE) :
    g.1 ^ 2 * c.A e * (∑ e' : Fin c.nE, c.B e' * (vSum c inc R b e') ^ 2) < 2 ^ W := by
  have hwL : pickWL c ≤ W := (pickWidthOK_wL_lt hR hW).le
  set S_B := ∑ e' : Fin c.nE, c.B e' * (vSum c inc R b e') ^ 2
  by_cases hz : S_B = 0
  · simp [hz]
  · calc g.1 ^ 2 * c.A e * S_B
        < 2 ^ pickWL c * S_B :=
          Nat.mul_lt_mul_of_pos_right (g_sq_A_lt_two_pow_pickWL c g e)
            (Nat.pos_of_ne_zero hz)
      _ < 2 ^ pickWL c * 2 ^ (W - pickWL c) :=
          Nat.mul_lt_mul_of_pos_left (SB_lt_shift_wL hR hW hinc b) (Nat.two_pow_pos _)
      _ = 2 ^ W := by rw [← Nat.pow_add, Nat.add_sub_of_le hwL]

private lemma list_any_finRange {n : ℕ} (p : Fin n → Bool) :
    (List.finRange n).any p = true ↔ ∃ e : Fin n, p e = true := by
  simp [List.any_eq_true, List.mem_finRange]

private lemma foldl_range_congr {α : Type*} (f₁ f₂ : α → ℕ → α) (init : α) (n : ℕ)
    (h : ∀ acc g, g < n → f₁ acc g = f₂ acc g) :
    (List.range n).foldl f₁ init = (List.range n).foldl f₂ init := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_concat, List.foldl_concat,
      ih (fun acc g hg => h acc g (Nat.lt_succ_of_lt hg)), h _ n (Nat.lt_succ_self n)]

private lemma foldl_range_lt_aux (f : ℕ → ℕ → ℕ) (init n : ℕ) (h0 : init < n)
    (hf : ∀ acc < n, ∀ g < n, f acc g < n) :
    ∀ m ≤ n, (List.range m).foldl f init < n := by
  intro m hm
  induction m with
  | zero => exact h0
  | succ m ih =>
    rw [List.range_succ, List.foldl_concat]
    exact hf _ (ih (by omega)) m (by omega)

private lemma cntPick_lt_KE (c : PickConsts) (inc : ℕ → Fin c.nE → ℕ) (R b : ℕ)
    (e : Fin c.nE) : cntPick c inc R b e < c.KE := by
  unfold cntPick
  split_ifs
  · exact c.hKE
  · unfold serialPickG
    refine foldl_range_lt_aux _ 0 c.KE c.hKE (fun acc hacc g hg => ?_) c.KE le_rfl
    split_ifs <;> assumption

private lemma cell_lastBlock {c : PickConsts} {R W : ℕ} (hR : 1 ≤ R)
    {rowIn : ℕ → Fin (c.nE * c.ib) → Bool} {cell : ℕ → ℕ → Fin (pickCS c) → Bool}
    (hcell : ∀ b < R, ∀ i < W, cell b i = pickRule c (decide (i = 0)) (decide (b = R - 1))
      (if i = 0 then fun _ => false else cell b (i - 1))
      (if b = R - 1 then fun _ => false else cell (b + 1) i)
      (if i = 0 ∧ b ≠ R - 1 then rowIn b else fun _ => false))
    {i : ℕ} (hi : i < W) : cell (R - 1) i = fun _ => false := by
  have hb : R - 1 < R := by omega
  have h := hcell (R - 1) hb i hi
  simpa [pickRule] using h

private lemma cell_step {c : PickConsts} {R W : ℕ}
    {rowIn : ℕ → Fin (c.nE * c.ib) → Bool} {cell : ℕ → ℕ → Fin (pickCS c) → Bool}
    (hcell : ∀ b < R, ∀ i < W, cell b i = pickRule c (decide (i = 0)) (decide (b = R - 1))
      (if i = 0 then fun _ => false else cell b (i - 1))
      (if b = R - 1 then fun _ => false else cell (b + 1) i)
      (if i = 0 ∧ b ≠ R - 1 then rowIn b else fun _ => false))
    {b : ℕ} (hb : b < R - 1) :
    (∀ i < W, cell b i = encodeState c (decodeState c (cell b i))) ∧
    (0 < W → decodeState c (cell b 0) =
      pickStep c true (zeroState c) (decodeState c (cell (b + 1) 0)) (rowIn b)) ∧
    (∀ i, i + 1 < W → decodeState c (cell b (i + 1)) =
      pickStep c false (decodeState c (cell b i))
        (decodeState c (cell (b + 1) (i + 1))) (fun _ => false)) := by
  have hbR : b < R := by omega
  have hbne : b ≠ R - 1 := by omega
  have h0 : 0 < W → cell b 0 =
      encodeState c (pickStep c true (zeroState c)
        (decodeState c (cell (b + 1) 0)) (rowIn b)) := by
    intro hW0
    have h := hcell b hbR 0 hW0
    simpa [pickRule, hbne] using h
  have hs : ∀ i, i + 1 < W → cell b (i + 1) =
      encodeState c (pickStep c false (decodeState c (cell b i))
        (decodeState c (cell (b + 1) (i + 1))) (fun _ => false)) := by
    intro i hi
    have h := hcell b hbR (i + 1) hi
    simpa [pickRule, hbne] using h
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    cases i with
    | zero =>
      rw [h0 hi, decodeState_encodeState]
    | succ i =>
      rw [hs i hi, decodeState_encodeState]
  · intro hW0
    rw [h0 hW0, decodeState_encodeState]
  · intro i hi
    rw [hs i hi, decodeState_encodeState]

private lemma row_inc_spec {c : PickConsts} {W : ℕ} (hib2 : 2 * c.ib < W)
    {inc : ℕ → Fin c.nE → ℕ} (hinc : ∀ b e, inc b e < 2 ^ c.ib)
    {rowIn : ℕ → Fin (c.nE * c.ib) → Bool}
    (hrowArr : ∀ r (e' : Fin c.nE), unpackArr (rowIn r) e' = natToFn c.ib (inc r e'))
    {st : ℕ → PickState c} {us : ℕ → PickState c} {r : ℕ}
    (h0 : st 0 = pickStep c true (zeroState c) (us 0) (rowIn r))
    (hs : ∀ i, i + 1 < W → st (i + 1) = pickStep c false (st i) (us (i + 1)) (fun _ => false)) :
    (∀ e' : Fin c.nE, ∀ i < W, ((st i).edge e').incConst = natToFn c.ib (inc r e')) ∧
    (∀ e' : Fin c.nE,
      bitsSum (fun i => if h : 0 < c.ib then ((st i).edge e').incShift ⟨0, h⟩ else false) W =
        inc r e') ∧
    (∀ e' : Fin c.nE,
      bitsSum (fun i =>
        if h : 0 < 2 * c.ib then ((st i).edge e').incSqShift ⟨0, h⟩ else false) W =
          (inc r e') ^ 2) := by
  have hIncConst : ∀ e' : Fin c.nE, ∀ i < W,
      ((st i).edge e').incConst = natToFn c.ib (inc r e') := by
    intro e' i hi
    induction i with
    | zero =>
      rw [h0, pickStep_incConst_true, hrowArr]
    | succ i ihi =>
      rw [hs i hi, pickStep_incConst_false, ihi (by omega)]
  have hIncShift : ∀ e' : Fin c.nE, ∀ i < W, ∀ t : Fin c.ib,
      ((st i).edge e').incShift t = (inc r e').testBit (i + t.1) := by
    intro e'
    refine shiftRight_spec c.ib W (inc r e') (hinc r e')
      (fun i => ((st i).edge e').incShift)
      (fun t => by rw [h0, pickStep_incShift_true, hrowArr]; rfl)
      (fun i hi t => by rw [hs i hi, pickStep_incShift_false])
  have hsq : ∀ e' : Fin c.nE, (inc r e') ^ 2 < 2 ^ (2 * c.ib) := fun e' => by
    calc (inc r e') ^ 2 < (2 ^ c.ib) ^ 2 := Nat.pow_lt_pow_left (hinc r e') (by omega)
      _ = 2 ^ (2 * c.ib) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have hIncSqShift : ∀ e' : Fin c.nE, ∀ i < W, ∀ t : Fin (2 * c.ib),
      ((st i).edge e').incSqShift t = ((inc r e') ^ 2).testBit (i + t.1) := by
    intro e'
    refine shiftRight_spec (2 * c.ib) W ((inc r e') ^ 2) (hsq e')
      (fun i => ((st i).edge e').incSqShift)
      (fun t => by rw [h0, pickStep_incSqShift_true, hrowArr, fnVal_natToFn (hinc r e')]; rfl)
      (fun i hi t => by rw [hs i hi, pickStep_incSqShift_false])
  refine ⟨hIncConst, ?_, ?_⟩
  · intro e'
    have hcongr : ∀ i < W,
        (if h : 0 < c.ib then ((st i).edge e').incShift ⟨0, h⟩ else false) =
          (inc r e').testBit i := by
      intro i hi
      by_cases hpos : 0 < c.ib
      · simp [hpos, hIncShift e' i hi ⟨0, hpos⟩]
      · have hib0 : c.ib = 0 := by omega
        have hlt1 : inc r e' < 1 := by simpa [hib0] using hinc r e'
        have h0v : inc r e' = 0 := by omega
        simp [hpos, h0v]
    rw [bitsSum_congr hcongr]
    exact bitsSum_testBit_of_le (hinc r e') (by omega)
  · intro e'
    have hcongr : ∀ i < W,
        (if h : 0 < 2 * c.ib then ((st i).edge e').incSqShift ⟨0, h⟩ else false) =
          ((inc r e') ^ 2).testBit i := by
      intro i hi
      by_cases hpos : 0 < 2 * c.ib
      · simp [hpos, hIncSqShift e' i hi ⟨0, hpos⟩]
      · have hib0 : 2 * c.ib = 0 := by omega
        have hlt1 : (inc r e') ^ 2 < 1 := by simpa [hib0] using hsq e'
        have h0v : (inc r e') ^ 2 = 0 := by omega
        simp [hpos, h0v]
    rw [bitsSum_congr hcongr]
    exact bitsSum_testBit_of_le (hsq e') (by omega)

private lemma row_vBit_spec {c : PickConsts} {R W : ℕ} (hR : 1 ≤ R) (hW : pickWidthOK c R W)
    {inc : ℕ → Fin c.nE → ℕ} (hinc : ∀ b e, inc b e < 2 ^ c.ib)
    {rowIn : ℕ → Fin (c.nE * c.ib) → Bool}
    {st up : ℕ → PickState c} {r : ℕ} (hr : r < R - 1)
    (h0 : st 0 = pickStep c true (zeroState c) (up 0) (rowIn r))
    (hs : ∀ i, i + 1 < W → st (i + 1) = pickStep c false (st i) (up (i + 1)) (fun _ => false))
    {e' : Fin c.nE}
    (hIncSum : bitsSum (fun i =>
      if h : 0 < c.ib then ((st i).edge e').incShift ⟨0, h⟩ else false) W = inc r e')
    (hUpSum : bitsSum (fun i => ((up i).edge e').vBit) W = vSum c inc R (r + 1) e') :
    bitsSum (fun i => ((st i).edge e').vBit) W = vSum c inc R r e' := by
  let upV : ℕ → Bool := fun i => ((up i).edge e').vBit
  let incB : ℕ → Bool := fun i =>
    if h : 0 < c.ib then ((st i).edge e').incShift ⟨0, h⟩ else false
  let cyV : ℕ → ℕ := fun i =>
    if i = 0 then 0 else if ((st (i - 1)).edge e').cyV then 1 else 0
  have hstepV : ∀ i < W,
      let s := (∑ j : Fin 2, if (if j = 0 then upV i else incB i) then 1 else 0) + cyV i
      ((st i).edge e').vBit = decide (s % 2 = 1) ∧ cyV (i + 1) = s / 2 := by
    intro i hi
    have hfin2 : (∑ j : Fin 2, if (if j = 0 then upV i else incB i) then 1 else 0) =
        (if upV i then 1 else 0) + (if incB i then 1 else 0) := by
      rw [Fin.sum_univ_two]
      simp
    dsimp only
    rw [hfin2]
    have hv_eq : ((st i).edge e').vBit =
        decide (((if upV i then 1 else 0) + (if incB i then 1 else 0) + cyV i) % 2 = 1) := by
      cases i with
      | zero => rw [h0, pickStep_vBit, ← h0]; rfl
      | succ i => rw [hs i hi, pickStep_vBit, ← hs i hi]; rfl
    have hcy_bit : ((st i).edge e').cyV =
        decide (((if upV i then 1 else 0) + (if incB i then 1 else 0) + cyV i) / 2 = 1) := by
      cases i with
      | zero => rw [h0, pickStep_cyV, ← h0]; rfl
      | succ i => rw [hs i hi, pickStep_cyV, ← hs i hi]; rfl
    have hle3 : (if upV i then 1 else 0) + (if incB i then 1 else 0) + cyV i ≤ 3 := by
      have hcy_le : cyV i ≤ 1 := by
        by_cases hi0 : i = 0
        · simp [cyV, hi0]
        · simp only [cyV, hi0, ↓reduceIte]
          split_ifs <;> decide
      by_cases hu : upV i <;> by_cases hb : incB i <;> simp [hu, hb] <;> omega
    refine ⟨hv_eq, ?_⟩
    dsimp only [cyV] at hcy_bit hle3 ⊢
    rw [if_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel]
    set sV := (if upV i then 1 else 0) + (if incB i then 1 else 0) +
      (if i = 0 then 0 else if ((st (i - 1)).edge e').cyV then 1 else 0)
    have hsV_div : sV / 2 = 0 ∨ sV / 2 = 1 := by omega
    rcases hsV_div with hd | hd <;> simp [hcy_bit, hd]
  have hrhs : (∑ j : Fin 2, 1 * bitsSum (fun i => if j = 0 then upV i else incB i) W) =
      vSum c inc R r e' := by
    rw [Fin.sum_univ_two]
    have h0' : bitsSum (fun i => if (0 : Fin 2) = 0 then upV i else incB i) W = bitsSum upV W :=
      bitsSum_congr fun i _ => if_pos rfl
    have h1' : bitsSum (fun i => if (1 : Fin 2) = 0 then upV i else incB i) W = bitsSum incB W :=
      bitsSum_congr fun i _ => if_neg (by decide)
    rw [Nat.one_mul, Nat.one_mul, h0', h1', hUpSum, hIncSum, ← vSum_succ inc hr e']
  have hlin := serial_linComb_bool Finset.univ (fun _ : Fin 2 => 1)
    (fun j i => if j = 0 then upV i else incB i) (fun i => ((st i).edge e').vBit)
    cyV W rfl hstepV (by rw [hrhs]; exact vSum_lt_pow hR hW hinc r e')
  rw [hlin, hrhs]

private lemma row_PBit_spec {c : PickConsts} {R W : ℕ} (hR : 1 ≤ R) (hW : pickWidthOK c R W)
    {inc : ℕ → Fin c.nE → ℕ} (hinc : ∀ b e, inc b e < 2 ^ c.ib)
    {rowIn : ℕ → Fin (c.nE * c.ib) → Bool}
    {st up : ℕ → PickState c} {r : ℕ} (hr : r < R - 1)
    (h0 : st 0 = pickStep c true (zeroState c) (up 0) (rowIn r))
    (hs : ∀ i, i + 1 < W → st (i + 1) = pickStep c false (st i) (up (i + 1)) (fun _ => false))
    {e' : Fin c.nE}
    (hIncConst : ∀ i < W, ((st i).edge e').incConst = natToFn c.ib (inc r e'))
    (hIncSqSum : bitsSum (fun i =>
      if h : 0 < 2 * c.ib then ((st i).edge e').incSqShift ⟨0, h⟩ else false) W = (inc r e') ^ 2)
    (hUpVSum : bitsSum (fun i => ((up i).edge e').vBit) W = vSum c inc R (r + 1) e')
    (hUpPSum : bitsSum (fun i => ((up i).edge e').pDel ⟨0, pickWP_pos c⟩) W =
      (vSum c inc R (r + 1) e') ^ 2) :
    bitsSum (fun i => ((st i).edge e').pDel ⟨0, pickWP_pos c⟩) W =
      (vSum c inc R r e') ^ 2 := by
  have hibW : c.ib + 1 ≤ W := by have := pickWidthOK_two_ib_lt hR hW; omega
  have hvUpDel : ∀ i < W, ∀ d : Fin (c.ib + 1),
      ((st i).edge e').vUpDel d = if d.1 ≤ i then ((up (i - d.1)).edge e').vBit else false :=
    delayLine_spec (c.ib + 1) W (fun i => ((up i).edge e').vBit)
      (fun i => ((st i).edge e').vUpDel)
      (fun d => by
        rw [h0, pickStep_vUpDel]
        by_cases hd : d.1 = 0 <;> simp [hd])
      (fun i hi d => by
        rw [hs i hi, pickStep_vUpDel]
        by_cases hd : d.1 = 0 <;> simp [hd])
  let upP : ℕ → Bool := fun i => ((up i).edge e').pDel ⟨0, pickWP_pos c⟩
  let incSqB : ℕ → Bool := fun i =>
    if h : 0 < 2 * c.ib then ((st i).edge e').incSqShift ⟨0, h⟩ else false
  let delV : Fin c.ib → ℕ → Bool := fun d i =>
    ((st i).edge e').vUpDel ⟨d.1 + 1, Nat.add_lt_add_right d.2 1⟩
  let POut : ℕ → Bool := fun i => ((st i).edge e').pDel ⟨0, pickWP_pos c⟩
  let cyP : ℕ → ℕ := fun i => if i = 0 then 0 else fnVal ((st (i - 1)).edge e').cyP
  let idxJ := Fin 2 ⊕ Fin c.ib
  let coeff : idxJ → ℕ := Sum.elim (fun _ => 1) (fun d => if (inc r e').testBit d.1 then 1 else 0)
  let stream : idxJ → ℕ → Bool := Sum.elim (fun j i => if j = 0 then upP i else incSqB i) delV
  let S : ℕ → ℕ := fun i => ∑ j : idxJ, if stream j i then coeff j else 0
  have hS_eq : ∀ i < W, S i =
      (if upP i then 1 else 0) + (if incSqB i then 1 else 0) +
        ∑ d : Fin c.ib, if ((st i).edge e').incConst d && delV d i then 1 else 0 := by
    intro i hi
    dsimp only [S]
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    have hne : (1 : Fin 2) ≠ 0 := by decide
    simp only [Sum.elim_inl, Sum.elim_inr, coeff, stream, ↓reduceIte, hne]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hIncConst i hi]
    by_cases hbit : (inc r e').testBit d.1 <;> by_cases hd : delV d i <;>
      simp [natToFn, hbit, hd]
  have hS_le : ∀ i < W, S i ≤ (c.ib + 1) + 1 := by
    intro i hi
    rw [hS_eq i hi]
    have hsum_le : (∑ d : Fin c.ib,
        if ((st i).edge e').incConst d && delV d i then 1 else 0) ≤ c.ib := by
      have h1 : (∑ d : Fin c.ib,
          if ((st i).edge e').incConst d && delV d i then 1 else 0) ≤
          ∑ _d : Fin c.ib, (1 : ℕ) :=
        Finset.sum_le_sum fun d _ => by split_ifs <;> decide
      simpa using h1
    have h1 : (if upP i then 1 else 0) ≤ 1 := by split_ifs <;> decide
    have h2 : (if incSqB i then 1 else 0) ≤ 1 := by split_ifs <;> decide
    omega
  have hcy_cond : ∀ i < W, (S i + cyP i) / 2 < 2 ^ pickCyPBits c →
      cyP (i + 1) = (S i + cyP i) / 2 := by
    intro i hi hlt
    have hcy_val : cyP (i + 1) = fnVal ((st i).edge e').cyP := by simp [cyP]
    rw [hcy_val]
    have hcy_eq : ((st i).edge e').cyP = natToFn (pickCyPBits c) ((S i + cyP i) / 2) := by
      rw [hS_eq i hi]
      cases i with
      | zero => rw [h0, pickStep_cyP, ← h0]; rfl
      | succ i => rw [hs i hi, pickStep_cyP, ← hs i hi]; rfl
    rw [hcy_eq, fnVal_natToFn hlt]
  have hcy_all := (serial_carry_fn_eq S cyP W (c.ib + 1) (2 ^ pickCyPBits c) rfl hS_le
    (lt_two_pow_pickCyPBits c) hcy_cond) W le_rfl
  have hstepP : ∀ i < W,
      let s := (∑ j : idxJ, if stream j i then coeff j else 0) + cyP i
      POut i = decide (s % 2 = 1) ∧ cyP (i + 1) = s / 2 := by
    intro i hi
    refine ⟨?_, hcy_all.2 i hi⟩
    change ((st i).edge e').pDel ⟨0, pickWP_pos c⟩ = decide ((S i + cyP i) % 2 = 1)
    rw [hS_eq i hi]
    cases i with
    | zero => rw [h0, pickStep_pDel_zero, ← h0]; rfl
    | succ i => rw [hs i hi, pickStep_pDel_zero, ← hs i hi]; rfl
  have hDelSum : ∀ d : Fin c.ib, bitsSum (delV d) W = 2 ^ (d.1 + 1) * vSum c inc R (r + 1) e' := by
    intro d
    have hlt_shift : bitsSum (fun i => ((up i).edge e').vBit) W < 2 ^ (W - (d.1 + 1)) := by
      rw [hUpVSum]
      have hsub_le : W - c.ib ≤ W - (d.1 + 1) := by omega
      exact lt_of_lt_of_le (vSum_lt_shift_ib hR hW hinc (r + 1) e')
        (Nat.pow_le_pow_right (by omega) hsub_le)
    have hdel_eq : ∀ i < W, delV d i =
        if d.1 + 1 ≤ i then ((up (i - (d.1 + 1))).edge e').vBit else false :=
      fun i hi => hvUpDel i hi ⟨d.1 + 1, Nat.add_lt_add_right d.2 1⟩
    rw [bitsSum_delay (by omega) hdel_eq hlt_shift, hUpVSum]
  have hrhs : (∑ j : idxJ, coeff j * bitsSum (stream j) W) = (vSum c inc R r e') ^ 2 := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    simp only [Sum.elim_inl, Sum.elim_inr, coeff, stream, ↓reduceIte, Nat.one_mul]
    have h1 : bitsSum (fun i => if (1 : Fin 2) = 0 then upP i else incSqB i) W =
        bitsSum incSqB W := by
      refine bitsSum_congr fun i _ => ?_
      have hne : (1 : Fin 2) ≠ 0 := by decide
      simp [hne]
    rw [h1, hUpPSum, hIncSqSum]
    have hcross : (∑ d : Fin c.ib, (if (inc r e').testBit d.1 then 1 else 0) * bitsSum (delV d) W) =
        2 * inc r e' * vSum c inc R (r + 1) e' := by
      have hrew : (∑ d : Fin c.ib, (if (inc r e').testBit d.1 then 1 else 0) * bitsSum (delV d) W) =
          (∑ d : Fin c.ib, if (inc r e').testBit d.1 then 2 ^ d.1 else 0) *
            (2 * vSum c inc R (r + 1) e') := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [hDelSum d, Nat.pow_succ']
        by_cases hbit : (inc r e').testBit d.1
        · simp [hbit]; ring
        · simp [hbit]
      have hbits : (∑ d : Fin c.ib, if (inc r e').testBit d.1 then 2 ^ d.1 else 0) = inc r e' := by
        rw [Fin.sum_univ_eq_sum_range (fun d => if (inc r e').testBit d then 2 ^ d else 0)]
        exact bitsSum_testBit (hinc r e')
      rw [hrew, hbits]
      ring
    rw [hcross, vSum_succ inc hr e']
    ring
  have hlin := serial_linComb_bool Finset.univ coeff stream POut cyP W rfl hstepP
    (by rw [hrhs]; exact vSum_sq_lt_pow hR hW hinc r e')
  rw [hlin, hrhs]

private lemma row_SBit_spec {c : PickConsts} {R W : ℕ} (hR : 1 ≤ R) (hW : pickWidthOK c R W)
    {inc : ℕ → Fin c.nE → ℕ} (hinc : ∀ b e, inc b e < 2 ^ c.ib)
    {rowIn : ℕ → Fin (c.nE * c.ib) → Bool}
    {st up : ℕ → PickState c} {b : ℕ}
    (h0 : st 0 = pickStep c true (zeroState c) (up 0) (rowIn b))
    (hs : ∀ i, i + 1 < W → st (i + 1) = pickStep c false (st i) (up (i + 1)) (fun _ => false))
    (hpSum : ∀ e' : Fin c.nE,
      bitsSum (fun i => ((st i).edge e').pDel ⟨0, pickWP_pos c⟩) W = (vSum c inc R b e') ^ 2) :
    (∀ e' : Fin c.nE, ∀ i < W, ∀ d : Fin (pickWP c),
      ((st i).edge e').pDel d =
        if d.1 ≤ i then ((st (i - d.1)).edge e').pDel ⟨0, pickWP_pos c⟩ else false) ∧
    (∀ e' : Fin c.nE, ∀ d : Fin (pickWP c),
      bitsSum (fun i => ((st i).edge e').pDel d) W = 2 ^ d.1 * (vSum c inc R b e') ^ 2) ∧
    bitsSum (fun i => (st i).sDel ⟨0, pickWL_pos c⟩) W =
      ∑ e' : Fin c.nE, c.B e' * (vSum c inc R b e') ^ 2 := by
  have hwP : pickWP c ≤ W := (pickWidthOK_wP_lt hR hW).le
  have hpDel : ∀ e' : Fin c.nE, ∀ i < W, ∀ d : Fin (pickWP c),
      ((st i).edge e').pDel d =
        if d.1 ≤ i then ((st (i - d.1)).edge e').pDel ⟨0, pickWP_pos c⟩ else false := by
    intro e'
    refine delayLine_spec (pickWP c) W (fun i => ((st i).edge e').pDel ⟨0, pickWP_pos c⟩)
      (fun i => ((st i).edge e').pDel)
      (fun d => by
        rw [h0, pickStep_pDel, ← h0]
        by_cases hd : d.1 = 0 <;> simp [hd])
      (fun i hi d => by
        rw [hs i hi, pickStep_pDel, ← hs i hi]
        by_cases hd : d.1 = 0 <;> simp [hd])
  have hpDelSum : ∀ e' : Fin c.nE, ∀ d : Fin (pickWP c),
      bitsSum (fun i => ((st i).edge e').pDel d) W = 2 ^ d.1 * (vSum c inc R b e') ^ 2 := by
    intro e' d
    have hlt : bitsSum (fun i => ((st i).edge e').pDel ⟨0, pickWP_pos c⟩) W < 2 ^ (W - d.1) := by
      rw [hpSum e']
      exact lt_of_lt_of_le (vSum_sq_lt_shift_wP hR hW hinc b e')
        (Nat.pow_le_pow_right (by omega) (by omega))
    rw [bitsSum_delay (by omega) (fun i hi => hpDel e' i hi d) hlt, hpSum e']
  let SOut : ℕ → Bool := fun i => (st i).sDel ⟨0, pickWL_pos c⟩
  let cyS : ℕ → ℕ := fun i => if i = 0 then 0 else fnVal (st (i - 1)).cyS
  let idxJ := Fin c.nE × Fin (pickWP c)
  let coeff : idxJ → ℕ := fun p => if (c.B p.1).testBit p.2.1 then 1 else 0
  let stream : idxJ → ℕ → Bool := fun p i => ((st i).edge p.1).pDel p.2
  let S : ℕ → ℕ := fun i => ∑ p : idxJ, if stream p i then coeff p else 0
  have hS_eq : ∀ i, S i =
      ∑ e' : Fin c.nE, ∑ d : Fin (pickWP c),
        if (c.B e').testBit d.1 && ((st i).edge e').pDel d then 1 else 0 := by
    intro i
    dsimp only [S]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e' _ => Finset.sum_congr rfl fun d _ => ?_
    by_cases h1 : (c.B e').testBit d.1 <;> by_cases h2 : ((st i).edge e').pDel d <;>
      simp [coeff, stream, h1, h2]
  have hS_le : ∀ i < W, S i ≤ c.nE * pickWP c + 1 := by
    intro i _
    rw [hS_eq i]
    have h1 : (∑ e' : Fin c.nE, ∑ d : Fin (pickWP c),
        if (c.B e').testBit d.1 && ((st i).edge e').pDel d then 1 else 0) ≤
        ∑ _e' : Fin c.nE, ∑ _d : Fin (pickWP c), (1 : ℕ) :=
      Finset.sum_le_sum fun e' _ => Finset.sum_le_sum fun d _ => by split_ifs <;> decide
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Nat.mul_one] at h1
    omega
  have hcy_cond : ∀ i < W, (S i + cyS i) / 2 < 2 ^ pickCySBits c →
      cyS (i + 1) = (S i + cyS i) / 2 := by
    intro i hi hlt
    have hcy_val : cyS (i + 1) = fnVal (st i).cyS := by simp [cyS]
    rw [hcy_val]
    have hcy_eq : (st i).cyS = natToFn (pickCySBits c) ((S i + cyS i) / 2) := by
      rw [hS_eq i]
      cases i with
      | zero => rw [h0, pickStep_cyS, ← h0]; rfl
      | succ i => rw [hs i hi, pickStep_cyS, ← hs i hi]; rfl
    rw [hcy_eq, fnVal_natToFn hlt]
  have hcy_all := (serial_carry_fn_eq S cyS W (c.nE * pickWP c) (2 ^ pickCySBits c) rfl hS_le
    (lt_two_pow_pickCySBits c) hcy_cond) W le_rfl
  have hstepS : ∀ i < W,
      let s := (∑ p : idxJ, if stream p i then coeff p else 0) + cyS i
      SOut i = decide (s % 2 = 1) ∧ cyS (i + 1) = s / 2 := by
    intro i hi
    refine ⟨?_, hcy_all.2 i hi⟩
    change (st i).sDel ⟨0, pickWL_pos c⟩ = decide ((S i + cyS i) % 2 = 1)
    rw [hS_eq i]
    cases i with
    | zero => rw [h0, pickStep_sDel_zero, ← h0]; rfl
    | succ i => rw [hs i hi, pickStep_sDel_zero, ← hs i hi]; rfl
  have hrhs : (∑ p : idxJ, coeff p * bitsSum (stream p) W) =
      ∑ e' : Fin c.nE, c.B e' * (vSum c inc R b e') ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e' _ => ?_
    have hrew : (∑ d : Fin (pickWP c), coeff (e', d) * bitsSum (stream (e', d)) W) =
        (∑ d : Fin (pickWP c), if (c.B e').testBit d.1 then 2 ^ d.1 else 0) *
          (vSum c inc R b e') ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      dsimp only [coeff, stream]
      rw [hpDelSum e' d]
      by_cases hbit : (c.B e').testBit d.1 <;> simp [hbit]
    have hbits : (∑ d : Fin (pickWP c), if (c.B e').testBit d.1 then 2 ^ d.1 else 0) =
        c.B e' := by
      rw [Fin.sum_univ_eq_sum_range (fun d => if (c.B e').testBit d then 2 ^ d else 0)]
      exact bitsSum_testBit (B_lt_two_pow_pickWP c e')
    rw [hrew, hbits]
  have hlin := serial_linComb_bool Finset.univ coeff stream SOut cyS W rfl hstepS
    (by rw [hrhs]; exact SB_lt_pow hR hW hinc b)
  exact ⟨hpDel, hpDelSum, by rw [hlin, hrhs]⟩

private lemma row_cmp_nz_out_spec {c : PickConsts} {R W : ℕ} (hR : 1 ≤ R)
    (hW : pickWidthOK c R W) {inc : ℕ → Fin c.nE → ℕ} (hinc : ∀ b e, inc b e < 2 ^ c.ib)
    {rowIn : ℕ → Fin (c.nE * c.ib) → Bool}
    {st up : ℕ → PickState c} {b : ℕ}
    (h0 : st 0 = pickStep c true (zeroState c) (up 0) (rowIn b))
    (hs : ∀ i, i + 1 < W → st (i + 1) = pickStep c false (st i) (up (i + 1)) (fun _ => false))
    (hvSum : ∀ e' : Fin c.nE, bitsSum (fun i => ((st i).edge e').vBit) W = vSum c inc R b e')
    (hpDelSum : ∀ e' : Fin c.nE, ∀ d : Fin (pickWP c),
      bitsSum (fun i => ((st i).edge e').pDel d) W = 2 ^ d.1 * (vSum c inc R b e') ^ 2)
    (hSSum : bitsSum (fun i => (st i).sDel ⟨0, pickWL_pos c⟩) W =
      ∑ e' : Fin c.nE, c.B e' * (vSum c inc R b e') ^ 2)
    (e : Fin c.nE) :
    fnVal ((st (W - 1)).edge e).out = cntPick c inc R b e := by
  have hW1 : 1 ≤ W := pickWidthOK_one_le_W hR hW
  have hwL : pickWL c ≤ W := (pickWidthOK_wL_lt hR hW).le
  set S_B := ∑ e' : Fin c.nE, c.B e' * (vSum c inc R b e') ^ 2
  have hsDel : ∀ i < W, ∀ d : Fin (pickWL c),
      (st i).sDel d = if d.1 ≤ i then (st (i - d.1)).sDel ⟨0, pickWL_pos c⟩ else false :=
    delayLine_spec (pickWL c) W (fun i => (st i).sDel ⟨0, pickWL_pos c⟩) (fun i => (st i).sDel)
      (fun d => by
        rw [h0, pickStep_sDel, ← h0]
        by_cases hd : d.1 = 0 <;> simp [hd])
      (fun i hi d => by
        rw [hs i hi, pickStep_sDel, ← hs i hi]
        by_cases hd : d.1 = 0 <;> simp [hd])
  have hsDelSum : ∀ d : Fin (pickWL c), bitsSum (fun i => (st i).sDel d) W = 2 ^ d.1 * S_B := by
    intro d
    have hlt : bitsSum (fun i => (st i).sDel ⟨0, pickWL_pos c⟩) W < 2 ^ (W - d.1) := by
      rw [hSSum]
      exact lt_of_lt_of_le (SB_lt_shift_wL hR hW hinc b)
        (Nat.pow_le_pow_right (by omega) (by omega))
    rw [bitsSum_delay (by omega) (fun i hi => hsDel i hi d) hlt, hSSum]
  let rtBit : ℕ → Bool := fun i =>
    decide (((∑ d : Fin (pickWP c),
      if (c.D₁ * c.D₂).testBit d.1 && ((st i).edge e).pDel d then 1 else 0) +
      (if i = 0 then 0 else fnVal ((st (i - 1)).edge e).cyRt)) % 2 = 1)
  let cyRt : ℕ → ℕ := fun i => if i = 0 then 0 else fnVal ((st (i - 1)).edge e).cyRt
  let coeffRt : Fin (pickWP c) → ℕ := fun d => if (c.D₁ * c.D₂).testBit d.1 then 1 else 0
  let streamRt : Fin (pickWP c) → ℕ → Bool := fun d i => ((st i).edge e).pDel d
  let SRt : ℕ → ℕ := fun i => ∑ d : Fin (pickWP c), if streamRt d i then coeffRt d else 0
  have hSRt_eq : ∀ i, SRt i = ∑ d : Fin (pickWP c),
      if (c.D₁ * c.D₂).testBit d.1 && ((st i).edge e).pDel d then 1 else 0 := by
    intro i
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases h1 : (c.D₁ * c.D₂).testBit d.1 <;> by_cases h2 : ((st i).edge e).pDel d <;>
      simp [coeffRt, streamRt, h1, h2]
  have hSRt_le : ∀ i < W, SRt i ≤ pickWP c + 1 := by
    intro i _
    rw [hSRt_eq i]
    have h1 : (∑ d : Fin (pickWP c),
        if (c.D₁ * c.D₂).testBit d.1 && ((st i).edge e).pDel d then 1 else 0) ≤
        ∑ _d : Fin (pickWP c), (1 : ℕ) :=
      Finset.sum_le_sum fun d _ => by split_ifs <;> decide
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Nat.mul_one] at h1
    omega
  have hcyRt_cond : ∀ i < W, (SRt i + cyRt i) / 2 < 2 ^ pickCyRtBits c →
      cyRt (i + 1) = (SRt i + cyRt i) / 2 := by
    intro i hi hlt
    have hval : cyRt (i + 1) = fnVal ((st i).edge e).cyRt := by simp [cyRt]
    rw [hval]
    have hcy_eq : ((st i).edge e).cyRt = natToFn (pickCyRtBits c) ((SRt i + cyRt i) / 2) := by
      rw [hSRt_eq i]
      cases i with
      | zero => rw [h0, pickStep_cyRt, ← h0]; rfl
      | succ i => rw [hs i hi, pickStep_cyRt, ← hs i hi]; rfl
    rw [hcy_eq, fnVal_natToFn hlt]
  have hcyRt_all := (serial_carry_fn_eq SRt cyRt W (pickWP c) (2 ^ pickCyRtBits c) rfl hSRt_le
    (lt_two_pow_pickCyRtBits c) hcyRt_cond) W le_rfl
  have hstepRt : ∀ i < W,
      let s := (∑ d : Fin (pickWP c), if streamRt d i then coeffRt d else 0) + cyRt i
      rtBit i = decide (s % 2 = 1) ∧ cyRt (i + 1) = s / 2 := by
    intro i hi
    refine ⟨?_, hcyRt_all.2 i hi⟩
    change rtBit i = decide ((SRt i + cyRt i) % 2 = 1)
    rw [hSRt_eq i]
  have hrhsRt : (∑ d : Fin (pickWP c), coeffRt d * bitsSum (streamRt d) W) =
      c.D₁ * c.D₂ * (vSum c inc R b e) ^ 2 := by
    have hrew : (∑ d : Fin (pickWP c), coeffRt d * bitsSum (streamRt d) W) =
        (∑ d : Fin (pickWP c), if (c.D₁ * c.D₂).testBit d.1 then 2 ^ d.1 else 0) *
          (vSum c inc R b e) ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      dsimp only [coeffRt, streamRt]
      rw [hpDelSum e d]
      by_cases hbit : (c.D₁ * c.D₂).testBit d.1 <;> simp [hbit]
    have hbits : (∑ d : Fin (pickWP c), if (c.D₁ * c.D₂).testBit d.1 then 2 ^ d.1 else 0) =
        c.D₁ * c.D₂ := by
      rw [Fin.sum_univ_eq_sum_range (fun d => if (c.D₁ * c.D₂).testBit d then 2 ^ d else 0)]
      exact bitsSum_testBit (DD_lt_two_pow_pickWP c)
    rw [hrew, hbits]
  have hRtSum : bitsSum rtBit W = c.D₁ * c.D₂ * (vSum c inc R b e) ^ 2 := by
    have hlin := serial_linComb_bool Finset.univ coeffRt streamRt rtBit cyRt W rfl hstepRt
      (by rw [hrhsRt]; exact DD_mul_vSum_sq_lt_pow hR hW hinc b e)
    rw [hlin, hrhsRt]
  have hcmp : ∀ g : Fin c.KE,
      ((st (W - 1)).edge e).cmp g =
        decide (g.1 ^ 2 * c.A e * S_B ≤ c.D₁ * c.D₂ * (vSum c inc R b e) ^ 2) := by
    intro g
    let lBit : ℕ → Bool := fun i =>
      decide (((∑ d : Fin (pickWL c),
        if (g.1 ^ 2 * c.A e).testBit d.1 && (st i).sDel d then 1 else 0) +
        (if i = 0 then 0 else fnVal (((st (i - 1)).edge e).cyL g))) % 2 = 1)
    let cyL : ℕ → ℕ := fun i => if i = 0 then 0 else fnVal (((st (i - 1)).edge e).cyL g)
    let coeffL : Fin (pickWL c) → ℕ := fun d => if (g.1 ^ 2 * c.A e).testBit d.1 then 1 else 0
    let streamL : Fin (pickWL c) → ℕ → Bool := fun d i => (st i).sDel d
    let SL : ℕ → ℕ := fun i => ∑ d : Fin (pickWL c), if streamL d i then coeffL d else 0
    have hSL_eq : ∀ i, SL i = ∑ d : Fin (pickWL c),
        if (g.1 ^ 2 * c.A e).testBit d.1 && (st i).sDel d then 1 else 0 := by
      intro i
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases h1 : (g.1 ^ 2 * c.A e).testBit d.1 <;> by_cases h2 : (st i).sDel d <;>
        simp [coeffL, streamL, h1, h2]
    have hSL_le : ∀ i < W, SL i ≤ pickWL c + 1 := by
      intro i _
      rw [hSL_eq i]
      have h1 : (∑ d : Fin (pickWL c),
          if (g.1 ^ 2 * c.A e).testBit d.1 && (st i).sDel d then 1 else 0) ≤
          ∑ _d : Fin (pickWL c), (1 : ℕ) :=
        Finset.sum_le_sum fun d _ => by split_ifs <;> decide
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        Nat.mul_one] at h1
      omega
    have hcyL_cond : ∀ i < W, (SL i + cyL i) / 2 < 2 ^ pickCyLBits c →
        cyL (i + 1) = (SL i + cyL i) / 2 := by
      intro i hi hlt
      have hval : cyL (i + 1) = fnVal (((st i).edge e).cyL g) := by simp [cyL]
      rw [hval]
      have hcy_eq : ((st i).edge e).cyL g = natToFn (pickCyLBits c) ((SL i + cyL i) / 2) := by
        rw [hSL_eq i]
        cases i with
        | zero => rw [h0, pickStep_cyL, ← h0]; rfl
        | succ i => rw [hs i hi, pickStep_cyL, ← hs i hi]; rfl
      rw [hcy_eq, fnVal_natToFn hlt]
    have hcyL_all := (serial_carry_fn_eq SL cyL W (pickWL c) (2 ^ pickCyLBits c) rfl hSL_le
      (lt_two_pow_pickCyLBits c) hcyL_cond) W le_rfl
    have hstepL : ∀ i < W,
        let s := (∑ d : Fin (pickWL c), if streamL d i then coeffL d else 0) + cyL i
        lBit i = decide (s % 2 = 1) ∧ cyL (i + 1) = s / 2 := by
      intro i hi
      refine ⟨?_, hcyL_all.2 i hi⟩
      change lBit i = decide ((SL i + cyL i) % 2 = 1)
      rw [hSL_eq i]
    have hrhsL : (∑ d : Fin (pickWL c), coeffL d * bitsSum (streamL d) W) =
        g.1 ^ 2 * c.A e * S_B := by
      have hrew : (∑ d : Fin (pickWL c), coeffL d * bitsSum (streamL d) W) =
          (∑ d : Fin (pickWL c), if (g.1 ^ 2 * c.A e).testBit d.1 then 2 ^ d.1 else 0) * S_B := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => ?_
        dsimp only [coeffL, streamL]
        rw [hsDelSum d]
        by_cases hbit : (g.1 ^ 2 * c.A e).testBit d.1 <;> simp [hbit]
      have hbits : (∑ d : Fin (pickWL c), if (g.1 ^ 2 * c.A e).testBit d.1 then 2 ^ d.1 else 0) =
          g.1 ^ 2 * c.A e := by
        rw [Fin.sum_univ_eq_sum_range (fun d => if (g.1 ^ 2 * c.A e).testBit d then 2 ^ d else 0)]
        exact bitsSum_testBit (g_sq_A_lt_two_pow_pickWL c g e)
      rw [hrew, hbits]
    have hLSum : bitsSum lBit W = g.1 ^ 2 * c.A e * S_B := by
      have hlin := serial_linComb_bool Finset.univ coeffL streamL lBit cyL W rfl hstepL
        (by rw [hrhsL]; exact L_lt_pow hR hW hinc b e g)
      rw [hlin, hrhsL]
    have hcmp_spec := serial_cmp_lsb W lBit rtBit (fun i => ((st i).edge e).cmp g)
      (by rw [h0, pickStep_cmp, ← h0]; rfl)
      (fun i hi => by rw [hs i hi, pickStep_cmp, ← hs i hi]; rfl) (W - 1) (by omega)
    have hW_eq : W - 1 + 1 = W := by omega
    rw [hW_eq, hLSum, hRtSum] at hcmp_spec
    exact hcmp_spec
  have hnz : (st (W - 1)).nz = decide ((fun e' => vSum c inc R b e') ≠ 0) := by
    let anyV : ℕ → Bool := fun i => (List.finRange c.nE).any (fun e' => ((st i).edge e').vBit)
    have hnz_spec := serial_nz_spec W anyV (fun i => (st i).nz)
      (by rw [h0, pickStep_nz, ← h0]; rfl)
      (fun i hi => by rw [hs i hi, pickStep_nz, ← hs i hi]; rfl) (W - 1) (by omega)
    apply Bool.eq_iff_iff.mpr
    rw [hnz_spec]
    simp only [decide_eq_true_eq, ne_eq, funext_iff, not_forall]
    constructor
    · rintro ⟨i, hi, ha⟩
      obtain ⟨e', he'⟩ := (list_any_finRange _).mp ha
      refine ⟨e', ?_⟩
      intro hzero
      have hsum := hvSum e'
      rw [hzero] at hsum
      have hle : 2 ^ i ≤ bitsSum (fun j => ((st j).edge e').vBit) W := by
        unfold bitsSum
        have hiW : i ∈ Finset.range W := Finset.mem_range.mpr (by omega)
        calc 2 ^ i = if ((st i).edge e').vBit then 2 ^ i else 0 := by simp [he']
          _ ≤ ∑ j ∈ Finset.range W, if ((st j).edge e').vBit then 2 ^ j else 0 :=
            Finset.single_le_sum (f := fun j => if ((st j).edge e').vBit then 2 ^ j else 0)
              (fun _ _ => Nat.zero_le _) hiW
      exact absurd (lt_of_lt_of_le (Nat.two_pow_pos i) hle) (by rw [hsum]; exact Nat.not_lt_zero 0)
    · rintro ⟨e', hne⟩
      have hpos : 0 < bitsSum (fun i => ((st i).edge e').vBit) W := by
        rw [hvSum e']
        exact Nat.pos_of_ne_zero hne
      have hex : ∃ i ∈ Finset.range W, ((st i).edge e').vBit = true := by
        by_contra hnone
        have hall : ∀ i ∈ Finset.range W, ((st i).edge e').vBit = false := fun i hi =>
          Bool.eq_false_iff.mpr fun h => hnone ⟨i, hi, h⟩
        have hz : bitsSum (fun i => ((st i).edge e').vBit) W = 0 := by
          unfold bitsSum
          exact Finset.sum_eq_zero fun i hi => by simp [hall i hi]
        omega
      obtain ⟨i, hi, he'⟩ := hex
      refine ⟨i, by rw [Finset.mem_range] at hi; omega, (list_any_finRange _).mpr ⟨e', he'⟩⟩
  have hout_eq : ((st (W - 1)).edge e).out = natToFn (pickKB c) (cntPick c inc R b e) := by
    have hfold : (List.range c.KE).foldl (fun acc g =>
        if h : g < c.KE then if ((st (W - 1)).edge e).cmp ⟨g, h⟩ then g else acc else acc) 0 =
        serialPickG c (fun e' => vSum c inc R b e') e := by
      unfold serialPickG
      refine foldl_range_congr _ _ 0 c.KE fun acc g hg => ?_
      rw [dif_pos hg, hcmp ⟨g, hg⟩]
      simp [S_B]
    have hout_val : ((st (W - 1)).edge e).out =
        natToFn (pickKB c) (if !(st (W - 1)).nz then 0 else
          (List.range c.KE).foldl (fun acc g =>
            if h : g < c.KE then if ((st (W - 1)).edge e).cmp ⟨g, h⟩ then g else acc
            else acc) 0) := by
      rcases eq_or_ne (W - 1) 0 with hW0 | hW0
      · rw [hW0, h0, pickStep_out, ← h0]
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hW0
        have hkW : k + 1 < W := by omega
        rw [hk, hs k hkW, pickStep_out, ← hs k hkW]
    rw [hout_val, hfold, hnz]
    unfold cntPick
    by_cases hv0 : (fun e' => vSum c inc R b e') = 0 <;> simp [hv0]
  rw [hout_eq, fnVal_natToFn (lt_of_lt_of_le (cntPick_lt_KE c inc R b e) (pickKB_le c))]

/-! ## Main Theorem `pickRule_correct` -/

/-- Exact correctness of `pickRule`: column `W - 1` of block `b` spells `cntPick c inc R b e`
in `pickOut c e`. -/
theorem pickRule_correct (c : PickConsts) (R W : ℕ) (hR : 1 ≤ R) (hW : pickWidthOK c R W)
    (inc : ℕ → Fin c.nE → ℕ) (hinc : ∀ b e, inc b e < 2 ^ c.ib)
    (rowIn : ℕ → Fin (c.nE * c.ib) → Bool)
    (hrow : ∀ b (e : Fin c.nE) (t : Fin c.ib),
      rowIn b ⟨e.1 * c.ib + t.1,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left t.2 (e.1 * c.ib))
          (Nat.le_trans (Nat.le_of_eq (Nat.succ_mul e.1 c.ib).symm)
            (Nat.mul_le_mul_right c.ib e.2))⟩ = (inc b e).testBit t.1)
    (cell : ℕ → ℕ → Fin (pickCS c) → Bool)
    (hcell : ∀ b < R, ∀ i < W, cell b i = pickRule c (decide (i = 0)) (decide (b = R - 1))
        (if i = 0 then fun _ => false else cell b (i - 1))
        (if b = R - 1 then fun _ => false else cell (b + 1) i)
        (if i = 0 ∧ b ≠ R - 1 then rowIn b else fun _ => false))
    (b : ℕ) (hb : b < R) (e : Fin c.nE) :
    (∑ t : Fin (pickKB c), if cell b (W - 1) (pickOut c e t) then 2 ^ (t : ℕ) else 0) =
      cntPick c inc R b e := by
  have hW1 : 1 ≤ W := pickWidthOK_one_le_W hR hW
  have hib2 : 2 * c.ib < W := pickWidthOK_two_ib_lt hR hW
  let st : ℕ → ℕ → PickState c := fun r i => decodeState c (cell r i)
  have hrowArr : ∀ r (e' : Fin c.nE), unpackArr (rowIn r) e' = natToFn c.ib (inc r e') := by
    intro r e'
    funext t
    exact hrow r e' t
  have hStep : ∀ r < R - 1,
      (st r 0 = pickStep c true (zeroState c) (st (r + 1) 0) (rowIn r)) ∧
      (∀ i, i + 1 < W → st r (i + 1) =
        pickStep c false (st r i) (st (r + 1) (i + 1)) (fun _ => false)) := by
    intro r hr
    have hc := cell_step hcell hr
    exact ⟨hc.2.1 hW1, hc.2.2⟩
  have hRowOK : ∀ d, d < R →
      (∀ e' : Fin c.nE, bitsSum (fun i => ((st (R - 1 - d) i).edge e').vBit) W =
        vSum c inc R (R - 1 - d) e') ∧
      (∀ e' : Fin c.nE,
        bitsSum (fun i => ((st (R - 1 - d) i).edge e').pDel ⟨0, pickWP_pos c⟩) W =
          (vSum c inc R (R - 1 - d) e') ^ 2) := by
    intro d
    induction d with
    | zero =>
      intro _
      rw [Nat.sub_zero]
      constructor
      · intro e'
        have hz : ∀ i < W, ((st (R - 1) i).edge e').vBit = false := by
          intro i hi
          simp [st, cell_lastBlock hR hcell hi, zeroState, zeroEdge]
        have hsum : bitsSum (fun i => ((st (R - 1) i).edge e').vBit) W = 0 := by
          unfold bitsSum
          exact Finset.sum_eq_zero fun i hi => by simp [hz i (Finset.mem_range.mp hi)]
        rw [hsum]
        simp [vSum]
      · intro e'
        have hz : ∀ i < W, ((st (R - 1) i).edge e').pDel ⟨0, pickWP_pos c⟩ = false := by
          intro i hi
          simp [st, cell_lastBlock hR hcell hi, zeroState, zeroEdge]
        have hsum :
            bitsSum (fun i => ((st (R - 1) i).edge e').pDel ⟨0, pickWP_pos c⟩) W = 0 := by
          unfold bitsSum
          exact Finset.sum_eq_zero fun i hi => by simp [hz i (Finset.mem_range.mp hi)]
        rw [hsum]
        simp [vSum]
    | succ d ih =>
      intro hd
      have ih' := ih (by omega)
      set r := R - 1 - (d + 1)
      have hr : r < R - 1 := by omega
      have hr1 : r + 1 = R - 1 - d := by omega
      obtain ⟨h0, hs⟩ := hStep r hr
      obtain ⟨hIncConst, hIncSum, hIncSqSum⟩ :=
        row_inc_spec (st := st r) (us := st (r + 1)) hib2 hinc hrowArr h0 hs
      have hv : ∀ e' : Fin c.nE, bitsSum (fun i => ((st r i).edge e').vBit) W =
          vSum c inc R r e' := fun e' =>
        row_vBit_spec (st := st r) (up := st (r + 1)) hR hW hinc hr h0 hs (hIncSum e')
          (by rw [hr1]; exact ih'.1 e')
      have hp : ∀ e' : Fin c.nE,
          bitsSum (fun i => ((st r i).edge e').pDel ⟨0, pickWP_pos c⟩) W =
            (vSum c inc R r e') ^ 2 := fun e' =>
        row_PBit_spec (st := st r) (up := st (r + 1)) hR hW hinc hr h0 hs (hIncConst e')
          (hIncSqSum e') (by rw [hr1]; exact ih'.1 e') (by rw [hr1]; exact ih'.2 e')
      exact ⟨hv, hp⟩
  rcases eq_or_lt_of_le (Nat.le_pred_of_lt hb) with rfl | hb_lt
  · have hlast := cell_lastBlock hR hcell (by omega : W - 1 < W)
    have hv0 : (fun e' => vSum c inc R (R - 1) e') = 0 := by
      funext e'
      simp [vSum]
    rw [Nat.pred_eq_sub_one]
    unfold cntPick
    rw [if_pos hv0]
    simp [hlast]
  · have hb_lt' : b < R - 1 := by omega
    obtain ⟨henc, h0, hs⟩ := cell_step hcell hb_lt'
    have h0' := h0 hW1
    obtain ⟨hv, hp⟩ := hRowOK (R - 1 - b) (by omega)
    have hrb : R - 1 - (R - 1 - b) = b := by omega
    rw [hrb] at hv hp
    obtain ⟨_, hpDelSum, hSSum⟩ :=
      row_SBit_spec (st := st b) (up := st (b + 1)) hR hW hinc h0' hs hp
    have hout :=
      row_cmp_nz_out_spec (st := st b) (up := st (b + 1)) hR hW hinc h0' hs hv hpDelSum hSSum e
    have hcell_out : ∀ t : Fin (pickKB c),
        cell b (W - 1) (pickOut c e t) = ((st b (W - 1)).edge e).out t := by
      intro t
      conv_lhs => rw [henc (W - 1) (by omega)]
      exact encodeState_pickOut c (st b (W - 1)) e t
    change fnVal (fun t : Fin (pickKB c) => cell b (W - 1) (pickOut c e t)) =
      cntPick c inc R b e
    simp_rw [hcell_out]
    exact hout

end Superlinear.CompressionBridge
