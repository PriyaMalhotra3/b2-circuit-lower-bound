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

public import Superlinear.CompressionBridge.CompressionDiagBridgePure

/-!
# Compression-to-Diag Choice-Tape Framing and Schedule Bridge

Provides `MemStmt`-independent pure bridge lemmas connecting the `§4B` execution result on
choice bits `b : Fin N → Bool` to `CompMemStmtData` / `CompMemStmtSpec`:
1. Little-endian bit decoding (`leBitsVal`, `leBitsTuple`), slice-family bijections, and the
   `ExplicitS1Realization` substitution-index bijection (`substIdxEquiv`).
2. Dependent choice-tape framing (`StepTapeDecoder`), sequential step decoding over
   `CanonHistory`, terminal arc-assignment slice bijections (`termAssignEquiv`,
   `termAssignConstEquiv`), and the job-sum bridge (`bridge_hJobs_of_history_decoder`).
3. Schedule and parameter instantiation (`bridge_exists_explicitParams`,
   `bridge_schedule_package`, `mkCompMemStmtData_of_sched`, and `bridge_canonWChain_compression`).
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

section LEBitsAndSubst

/-! ### 1. Bit-slice primitives and little-endian bit decoding -/

/-- Zero-extend a finite bit array `Fin N → Bool` to `ℕ → Bool`. -/
def leBitsExtend {N : ℕ} (s : Fin N → Bool) (i : ℕ) : Bool :=
  if h : i < N then s ⟨i, h⟩ else false

/-- Extract the contiguous slice `[ptr, ptr + len)` from `bits : ℕ → Bool`. -/
def leBitsSlice (bits : ℕ → Bool) (ptr len : ℕ) : Fin len → Bool :=
  fun j => bits (ptr + j.val)

/-- Take the first `m` bits of a length-`rem` bit array (`m ≤ rem`). -/
def leBitsTake {m rem : ℕ} (h : m ≤ rem) (s : Fin rem → Bool) : Fin m → Bool :=
  fun j => s ⟨j.val, Nat.lt_of_lt_of_le j.isLt h⟩

/-- Drop the first `m` bits of a length-`rem` bit array (`m ≤ rem`). -/
def leBitsDrop {m rem : ℕ} (h : m ≤ rem) (s : Fin rem → Bool) : Fin (rem - m) → Bool :=
  fun j => s ⟨m + j.val, by omega⟩

/-- Concatenate a length-`m` prefix and a length-`(rem - m)` suffix (`m ≤ rem`). -/
def leBitsAppend {m rem : ℕ} (h : m ≤ rem) (u : Fin m → Bool)
    (v : Fin (rem - m) → Bool) : Fin rem → Bool :=
  fun j => if hj : j.val < m then u ⟨j.val, hj⟩ else v ⟨j.val - m, by omega⟩

lemma leBitsTake_append {m rem : ℕ} (h : m ≤ rem) (u : Fin m → Bool)
    (v : Fin (rem - m) → Bool) : leBitsTake h (leBitsAppend h u v) = u := by
  funext j; simp [leBitsTake, leBitsAppend, j.isLt]

lemma leBitsDrop_append {m rem : ℕ} (h : m ≤ rem) (u : Fin m → Bool)
    (v : Fin (rem - m) → Bool) : leBitsDrop h (leBitsAppend h u v) = v := by
  funext j
  simp [leBitsDrop, leBitsAppend, show ¬ m + j.val < m by omega]

lemma leBitsAppend_take_drop {m rem : ℕ} (h : m ≤ rem) (s : Fin rem → Bool) :
    leBitsAppend h (leBitsTake h s) (leBitsDrop h s) = s := by
  funext j
  by_cases hj : j.val < m
  · simp [leBitsAppend, leBitsTake, hj]
  · simp only [leBitsAppend, leBitsDrop, dif_neg hj]
    exact congrArg s (Fin.ext (by dsimp only; omega))

lemma leBitsTake_slice (bits : ℕ → Bool) {ptr m rem : ℕ} (h : m ≤ rem) :
    leBitsTake h (leBitsSlice bits ptr rem) = leBitsSlice bits ptr m := rfl

lemma leBitsDrop_slice (bits : ℕ → Bool) {ptr m rem : ℕ} (h : m ≤ rem) :
    leBitsDrop h (leBitsSlice bits ptr rem) = leBitsSlice bits (ptr + m) (rem - m) := by
  funext j; simp [leBitsDrop, leBitsSlice, Nat.add_assoc]

lemma leBitsSlice_extend_zero {N : ℕ} (s : Fin N → Bool) :
    leBitsSlice (leBitsExtend s) 0 N = s := by
  funext j; simp [leBitsSlice, leBitsExtend, j.isLt]

lemma leBitsExtend_of_lt {N : ℕ} (s : Fin N → Bool) {i : ℕ} (hi : i < N) :
    leBitsExtend s i = s ⟨i, hi⟩ := dif_pos hi

/-- Bijection between zero-padded length-`rem` slices and their length-`tBits` prefixes. -/
def paddedSliceEquiv {tBits rem : ℕ} (h : tBits ≤ rem) :
    {s : Fin rem → Bool // ∀ i : Fin rem, tBits ≤ i.val → s i = false} ≃ (Fin tBits → Bool) where
  toFun p := leBitsTake h p.1
  invFun u := ⟨leBitsAppend h u (fun _ => false), fun i hi => by
    simp [leBitsAppend, show ¬ i.val < tBits by omega]⟩
  left_inv p := Subtype.ext <| funext fun i => by
    by_cases hi : i.val < tBits
    · simp [leBitsAppend, leBitsTake, hi]
    · simp only [leBitsAppend, dif_neg hi]; exact (p.2 i (by omega)).symm
  right_inv u := leBitsTake_append h u (fun _ => false)

/-- Bounds `i * n + j < m * n` for `i < m` and `j < n`. -/
lemma leBits_mul_add_lt {m n i j : ℕ} (hi : i < m) (hj : j < n) : i * n + j < m * n := by
  have h1 : (i + 1) * n ≤ m * n := Nat.mul_le_mul_right n hi
  rw [Nat.add_mul, Nat.one_mul] at h1; omega

/-- Row-major equivalence `Fin (m * n) ≃ Fin m × Fin n` (`i * n + j ↔ (i, j)`). -/
def leBitsMulEquiv (m n : ℕ) : Fin (m * n) ≃ Fin m × Fin n where
  toFun k :=
    have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at k; exact k.elim0
    (⟨k.val / n, (Nat.div_lt_iff_lt_mul hn).mpr k.isLt⟩, ⟨k.val % n, Nat.mod_lt _ hn⟩)
  invFun p := ⟨p.1.val * n + p.2.val, leBits_mul_add_lt p.1.isLt p.2.isLt⟩
  left_inv k := Fin.ext <| by
    dsimp only; have h := Nat.div_add_mod k.val n; rw [Nat.mul_comm] at h; exact h
  right_inv p := by
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) p.2.isLt
    have hr : p.1.val * n + p.2.val = p.2.val + n * p.1.val := by rw [Nat.mul_comm, Nat.add_comm]
    ext <;> simp only [hr, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt p.2.isLt, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.2.isLt]

/-- Decode `len` little-endian bits of `bits` starting at `ptr` into `ℕ`. -/
def leBitsVal (bits : ℕ → Bool) (ptr len : ℕ) : ℕ :=
  ∑ j : Fin len, (if bits (ptr + j.val) then 1 else 0) * 2 ^ j.val

lemma leBitsVal_eq_sum_nat (bits : ℕ → Bool) (ptr len : ℕ) :
    leBitsVal bits ptr len =
      ∑ j : Fin len, (if bits (ptr + j.val) then 1 else 0) * 2 ^ j.val := rfl

lemma leBitsVal_eq_mem_sum (bits : ℕ → Bool) (wm : ℕ → ℕ) (ptr len : ℕ)
    (h : ∀ j : Fin len, wm (ptr + j.val) = if bits (ptr + j.val) then 1 else 0) :
    leBitsVal bits ptr len = ∑ j : Fin len, wm (ptr + j.val) * 2 ^ j.val :=
  Finset.sum_congr rfl fun j _ => by rw [h j]

lemma leBitsVal_zero (bits : ℕ → Bool) (ptr : ℕ) : leBitsVal bits ptr 0 = 0 := by
  simp [leBitsVal]

lemma leBitsVal_succ_left (bits : ℕ → Bool) (ptr len : ℕ) :
    leBitsVal bits ptr (len + 1) =
      (if bits ptr then 1 else 0) + 2 * leBitsVal bits (ptr + 1) len := by
  unfold leBitsVal
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, add_zero, pow_zero, mul_one, Fin.val_succ, pow_succ',
    ← Nat.mul_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by
    simp only [show ptr + (j.val + 1) = ptr + 1 + j.val by omega]
    rw [Nat.mul_comm 2]

lemma leBitsVal_lt_two_pow (bits : ℕ → Bool) (ptr len : ℕ) :
    leBitsVal bits ptr len < 2 ^ len := by
  induction len generalizing ptr with
  | zero => simp [leBitsVal_zero]
  | succ len ih =>
    rw [leBitsVal_succ_left, pow_succ']
    have hlt := ih (ptr + 1)
    cases bits ptr <;> simp <;> omega

lemma leBitsVal_congr {bits₁ bits₂ : ℕ → Bool} {ptr₁ ptr₂ len : ℕ}
    (h : ∀ j < len, bits₁ (ptr₁ + j) = bits₂ (ptr₂ + j)) :
    leBitsVal bits₁ ptr₁ len = leBitsVal bits₂ ptr₂ len :=
  Finset.sum_congr rfl fun j _ => by rw [h j.val j.isLt]

lemma leBitsVal_testBit_of_lt (bits : ℕ → Bool) (ptr len k : ℕ) (hk : k < len) :
    (leBitsVal bits ptr len).testBit k = bits (ptr + k) := by
  induction len generalizing ptr k with
  | zero => omega
  | succ len ih =>
    rw [leBitsVal_succ_left]
    cases k with
    | zero =>
      rw [Nat.testBit_zero, add_zero]; cases bits ptr <;> simp [Nat.add_mod]
    | succ k =>
      rw [Nat.testBit_succ]
      have hdiv : ((if bits ptr then 1 else 0) + 2 * leBitsVal bits (ptr + 1) len) / 2 =
          leBitsVal bits (ptr + 1) len := by
        cases bits ptr
        · simp
        · simp only [↓reduceIte]; omega
      rw [hdiv, ih (ptr + 1) k (by omega), show ptr + 1 + k = ptr + (k + 1) by omega]

lemma leBitsVal_encode_at (bits : ℕ → Bool) (ptr len v : ℕ) (hv : v < 2 ^ len)
    (h : ∀ j < len, bits (ptr + j) = v.testBit j) : leBitsVal bits ptr len = v := by
  induction len generalizing ptr v with
  | zero => rw [leBitsVal_zero]; simp only [pow_zero] at hv; omega
  | succ len ih =>
    rw [leBitsVal_succ_left]
    have hv' : v / 2 < 2 ^ len := by rw [pow_succ'] at hv; omega
    have hlo : (if bits ptr then 1 else 0) = v % 2 := by
      have h0 : bits ptr = v.testBit 0 := by simpa using h 0 (Nat.succ_pos len)
      rw [h0, Nat.testBit_zero]
      by_cases hp : v % 2 = 0
      · simp [hp]
      · simp [show v % 2 = 1 by omega]
    have hhi : leBitsVal bits (ptr + 1) len = v / 2 :=
      ih (ptr + 1) (v / 2) hv' fun j hj => by
        rw [Nat.testBit_div_two, show ptr + 1 + j = ptr + (j + 1) by omega]
        exact h (j + 1) (Nat.succ_lt_succ hj)
    omega

lemma leBitsVal_testBit (v len : ℕ) (hv : v < 2 ^ len) :
    leBitsVal (fun j => v.testBit j) 0 len = v :=
  leBitsVal_encode_at _ 0 len v hv fun j _ => by simp

lemma leBitsVal_inj {bits₁ bits₂ : ℕ → Bool} {ptr len : ℕ}
    (h : leBitsVal bits₁ ptr len = leBitsVal bits₂ ptr len)
    (i : ℕ) (hlo : ptr ≤ i) (hhi : i < ptr + len) : bits₁ i = bits₂ i := by
  have hk : i - ptr < len := by omega
  have h1 := leBitsVal_testBit_of_lt bits₁ ptr len (i - ptr) hk
  have h2 := leBitsVal_testBit_of_lt bits₂ ptr len (i - ptr) hk
  rw [show ptr + (i - ptr) = i by omega] at h1 h2
  rw [← h1, ← h2, h]

/-! ### 2. Fixed-stride tuple decoding and slice-family bijections -/

/-- Decode the `γ`-th fixed-stride substitution tuple `(valS, valSep)` from `bits` at `cp`. -/
def leBitsTuple (bits : ℕ → Bool) (cp bS bE nE : ℕ) (γ : ℕ) : ℕ × (Fin nE → ℕ) :=
  let base := cp + γ * (bS + nE * bE)
  (leBitsVal bits base bS, fun e => leBitsVal bits (base + bS + e.val * bE) bE)

lemma leBitsTuple_lt (bits : ℕ → Bool) (cp bS bE nE γ : ℕ) :
    (leBitsTuple bits cp bS bE nE γ).1 < 2 ^ bS ∧
      ∀ e : Fin nE, (leBitsTuple bits cp bS bE nE γ).2 e < 2 ^ bE :=
  ⟨leBitsVal_lt_two_pow _ _ _, fun _ => leBitsVal_lt_two_pow _ _ _⟩

lemma leBitsTuple_congr {bits₁ bits₂ : ℕ → Bool} {cp₁ cp₂ bS bE nE γ₁ γ₂ : ℕ}
    (h : ∀ j < bS + nE * bE,
      bits₁ (cp₁ + γ₁ * (bS + nE * bE) + j) = bits₂ (cp₂ + γ₂ * (bS + nE * bE) + j)) :
    leBitsTuple bits₁ cp₁ bS bE nE γ₁ = leBitsTuple bits₂ cp₂ bS bE nE γ₂ :=
  Prod.ext (leBitsVal_congr fun j hj => h j (by omega)) <| funext fun e =>
    leBitsVal_congr fun j hj => by
      have hlt := leBits_mul_add_lt e.isLt hj
      simpa [Nat.add_assoc] using h (bS + (e.val * bE + j)) (by omega)

lemma leBitsTuple_eq_slice (bits : ℕ → Bool) (cp bS bE nE numΓ : ℕ) (γ : Fin numΓ) :
    let stride := bS + nE * bE
    leBitsTuple bits cp bS bE nE γ.val =
      leBitsTuple (leBitsExtend (leBitsSlice bits cp (numΓ * stride))) 0 bS bE nE γ.val := by
  refine leBitsTuple_congr fun j hj => ?_
  rw [Nat.zero_add, leBitsExtend_of_lt _ (leBits_mul_add_lt γ.isLt hj)]
  simp [leBitsSlice, Nat.add_assoc]

/-- Encode a tuple `(valS, valSep)` into a fixed-stride slice of length `bS + nE * bE`. -/
def leBitsEncodeTuple (bS bE nE : ℕ) (p : ℕ × (Fin nE → ℕ)) : Fin (bS + nE * bE) → Bool :=
  fun k =>
    if hk : k.val < bS then p.1.testBit k.val
    else
      let q := leBitsMulEquiv nE bE ⟨k.val - bS, by have := k.isLt; omega⟩
      (p.2 q.1).testBit q.2.val

lemma leBitsTuple_encode_left (bS bE nE : ℕ) (p : ℕ × (Fin nE → ℕ))
    (hp1 : p.1 < 2 ^ bS) (hp2 : ∀ e, p.2 e < 2 ^ bE) :
    leBitsTuple (leBitsExtend (leBitsEncodeTuple bS bE nE p)) 0 bS bE nE 0 = p :=
  Prod.ext
    (leBitsVal_encode_at _ _ _ p.1 hp1 fun j hj => by
      rw [leBitsExtend_of_lt _ (by omega)]; simp [leBitsEncodeTuple, hj])
    (funext fun e => leBitsVal_encode_at _ _ _ (p.2 e) (hp2 e) fun j hj => by
      have hm := leBits_mul_add_lt e.isLt hj
      rw [leBitsExtend_of_lt _ (by omega)]
      simp only [leBitsEncodeTuple, zero_add, Nat.zero_mul, Nat.add_assoc,
        dif_neg (by omega : ¬ bS + (e.val * bE + j) < bS)]
      have harg : (⟨bS + (e.val * bE + j) - bS, by omega⟩ : Fin (nE * bE)) =
          (leBitsMulEquiv nE bE).symm (e, ⟨j, hj⟩) := Fin.ext (by dsimp [leBitsMulEquiv]; omega)
      rw [harg, (leBitsMulEquiv nE bE).apply_symm_apply])

lemma leBitsTuple_encode_right (bS bE nE : ℕ) (s : Fin (bS + nE * bE) → Bool) :
    leBitsEncodeTuple bS bE nE (leBitsTuple (leBitsExtend s) 0 bS bE nE 0) = s := funext fun k => by
  dsimp only [leBitsEncodeTuple, leBitsTuple]
  by_cases hk : k.val < bS
  · rw [dif_pos hk, leBitsVal_testBit_of_lt _ _ _ _ hk]; simp [leBitsExtend, k.isLt]
  · rw [dif_neg hk]
    set k' : Fin (nE * bE) := ⟨k.val - bS, by have := k.isLt; omega⟩
    rw [leBitsVal_testBit_of_lt _ _ _ _ (leBitsMulEquiv nE bE k').2.isLt]
    have hinv := congrArg Fin.val ((leBitsMulEquiv nE bE).symm_apply_apply k')
    change (leBitsMulEquiv nE bE k').1.val * bE + (leBitsMulEquiv nE bE k').2.val =
      k.val - bS at hinv
    rw [show 0 + 0 * (bS + nE * bE) + bS + (leBitsMulEquiv nE bE k').1.val * bE +
        (leBitsMulEquiv nE bE k').2.val = k.val by omega,
      leBitsExtend_of_lt _ k.isLt]

/-- Bijection between a single fixed-stride slice and bounded `(valS, valSep)` tuples. -/
def leBitsTupleEquiv (bS bE nE : ℕ) :
    (Fin (bS + nE * bE) → Bool) ≃
      {p : ℕ × (Fin nE → ℕ) // p.1 < 2 ^ bS ∧ ∀ e : Fin nE, p.2 e < 2 ^ bE} where
  toFun s := ⟨leBitsTuple (leBitsExtend s) 0 bS bE nE 0, leBitsTuple_lt _ _ _ _ _ _⟩
  invFun p := leBitsEncodeTuple bS bE nE p.1
  left_inv := leBitsTuple_encode_right bS bE nE
  right_inv p := Subtype.ext (leBitsTuple_encode_left bS bE nE p.1 p.2.1 p.2.2)

/-- Round-trip inversion identity for `leBitsTuple` and `leBitsEncodeTuple`. -/
lemma leBitsTuple_encode_inv (bS bE nE : ℕ) :
    (∀ (p : ℕ × (Fin nE → ℕ)), p.1 < 2 ^ bS → (∀ e, p.2 e < 2 ^ bE) →
      leBitsTuple (leBitsExtend (leBitsEncodeTuple bS bE nE p)) 0 bS bE nE 0 = p) ∧
    (∀ s : Fin (bS + nE * bE) → Bool,
      leBitsEncodeTuple bS bE nE (leBitsTuple (leBitsExtend s) 0 bS bE nE 0) = s) :=
  ⟨leBitsTuple_encode_left bS bE nE, leBitsTuple_encode_right bS bE nE⟩

/-- Bijection between `Fin (numΓ * (bS + nE * bE)) → Bool` and `Fin numΓ`-indexed bounded tuples.
-/
def leBitsFamilyEquiv (numΓ bS bE nE : ℕ) :
    (Fin (numΓ * (bS + nE * bE)) → Bool) ≃
      (Fin numΓ → {p : ℕ × (Fin nE → ℕ) // p.1 < 2 ^ bS ∧ ∀ e : Fin nE, p.2 e < 2 ^ bE}) where
  toFun s γ := ⟨leBitsTuple (leBitsExtend s) 0 bS bE nE γ.val, leBitsTuple_lt _ _ _ _ _ _⟩
  invFun f k :=
    let q := leBitsMulEquiv numΓ (bS + nE * bE) k
    leBitsEncodeTuple bS bE nE (f q.1).1 q.2
  left_inv s := funext fun k => by
    let stride := bS + nE * bE
    set q := leBitsMulEquiv numΓ stride k
    let sl : Fin stride → Bool := fun j =>
      s ⟨q.1.val * stride + j.val, leBits_mul_add_lt q.1.isLt j.isLt⟩
    have hEq : leBitsTuple (leBitsExtend s) 0 bS bE nE q.1.val =
        leBitsTuple (leBitsExtend sl) 0 bS bE nE 0 := leBitsTuple_congr fun j hj => by
      simp [leBitsExtend, leBits_mul_add_lt q.1.isLt hj, hj, sl, stride]
    dsimp only; rw [hEq, leBitsTuple_encode_right]
    exact congrArg s ((leBitsMulEquiv numΓ stride).symm_apply_apply k)
  right_inv f := funext fun γ => Subtype.ext <| by
    let stride := bS + nE * bE
    have hEq : leBitsTuple (leBitsExtend fun k : Fin (numΓ * stride) =>
          let q := leBitsMulEquiv numΓ stride k
          leBitsEncodeTuple bS bE nE (f q.1).1 q.2) 0 bS bE nE γ.val =
        leBitsTuple (leBitsExtend (leBitsEncodeTuple bS bE nE (f γ).1)) 0 bS bE nE 0 :=
      leBitsTuple_congr fun j hj => by
        rw [Nat.zero_add, Nat.zero_add, Nat.zero_mul, Nat.zero_add,
          leBitsExtend_of_lt _ (leBits_mul_add_lt γ.isLt hj), leBitsExtend_of_lt _ hj]
        change leBitsEncodeTuple bS bE nE
            (f (leBitsMulEquiv numΓ stride ((leBitsMulEquiv numΓ stride).symm (γ, ⟨j, hj⟩))).1).1
            (leBitsMulEquiv numΓ stride ((leBitsMulEquiv numΓ stride).symm (γ, ⟨j, hj⟩))).2 = _
        rw [(leBitsMulEquiv numΓ stride).apply_symm_apply]
    exact hEq.trans (leBitsTuple_encode_left bS bE nE (f γ).1 (f γ).2.1 (f γ).2.2)

/-- Restrict `leBitsFamilyEquiv` to slices satisfying a per-index predicate `Adm`. -/
def leBitsFamilySubEquiv (numΓ bS bE nE : ℕ)
    (Adm : Fin numΓ → ℕ × (Fin nE → ℕ) → Prop) :
    {s : Fin (numΓ * (bS + nE * bE)) → Bool //
      ∀ γ : Fin numΓ, Adm γ (leBitsTuple (leBitsExtend s) 0 bS bE nE γ.val)} ≃
    ((γ : Fin numΓ) →
      {p : ℕ × (Fin nE → ℕ) // p.1 < 2 ^ bS ∧ (∀ e : Fin nE, p.2 e < 2 ^ bE) ∧ Adm γ p}) where
  toFun sp γ :=
    ⟨leBitsTuple (leBitsExtend sp.1) 0 bS bE nE γ.val,
      (leBitsTuple_lt _ _ _ _ _ _).1, (leBitsTuple_lt _ _ _ _ _ _).2, sp.2 γ⟩
  invFun g :=
    let f : Fin numΓ →
        {p : ℕ × (Fin nE → ℕ) // p.1 < 2 ^ bS ∧ ∀ e : Fin nE, p.2 e < 2 ^ bE} :=
      fun γ => ⟨(g γ).1, (g γ).2.1, (g γ).2.2.1⟩
    ⟨(leBitsFamilyEquiv numΓ bS bE nE).symm f, fun γ => by
      have hd := congrArg Subtype.val
        (congrFun ((leBitsFamilyEquiv numΓ bS bE nE).apply_symm_apply f) γ)
      change Adm γ (leBitsFamilyEquiv numΓ bS bE nE
        ((leBitsFamilyEquiv numΓ bS bE nE).symm f) γ).1
      rw [hd]; exact (g γ).2.2.2⟩
  left_inv sp := Subtype.ext <| (leBitsFamilyEquiv numΓ bS bE nE).symm_apply_apply sp.1
  right_inv g := funext fun γ => Subtype.ext <| by
    dsimp only
    exact congrArg Subtype.val
      (congrFun ((leBitsFamilyEquiv numΓ bS bE nE).apply_symm_apply
        (fun j => ⟨(g j).1, (g j).2.1, (g j).2.2.1⟩)) γ)

/-! ### 3. `ExplicitS1Realization` substitution-index bijection -/

/-- Pure bit-slice validity predicate matching `substIterGood` for `ExplicitS1Realization`. -/
def substIdxGood {N : WireNetworkSpec} {H' : ℝ} {S_rn : ExactRatNormSpec N H'}
    (E : ExplicitS1Realization N H' S_rn)
    {Γ : Type*} {numΓ : ℕ} (cΓ : Fin numΓ ≃ Γ) (eIdx : N.E ≃ Fin (Fintype.card N.E))
    (a : Γ → N.I → ℕ) (bS bE : ℕ)
    (s : Fin (numΓ * (bS + Fintype.card N.E * bE)) → Bool) : Prop :=
  ∀ γ : Fin numΓ,
    let p := leBitsTuple (leBitsExtend s) 0 bS bE (Fintype.card N.E) γ.val
    let valSepN := fun e => p.2 (eIdx e)
    p.1 ≤ detDepth E.T (a (cΓ γ)) * E.P.W.sm ∧
    (∀ e, valSepN e ≤ detDepth E.T (a (cΓ γ)) * E.P.W.Sm) ∧
    S_rn.natEnergyOK E.C0_nat (a (cΓ γ)) (p.1, valSepN) = true

lemma substIdx_mem_admitted {N : WireNetworkSpec} {H' : ℝ}
    {S_rn : ExactRatNormSpec N H'} (E : ExplicitS1Realization N H' S_rn)
    (a : N.I → ℕ) (ι : ℕ × (N.E → ℕ)) :
    ι ∈ (E.R a).admitted ↔
      ι.1 ≤ detDepth E.T a * E.P.W.sm ∧
      (∀ e, ι.2 e ≤ detDepth E.T a * E.P.W.Sm) ∧
      S_rn.natEnergyOK E.C0_nat a ι = true := by
  rw [E.hR_admitted a, mem_boxAdmitted_iff]

/-- Bijection between valid `substIdxGood` bit slices and dependent families of admitted tuples
`(γ : Γ) → {ι // ι ∈ (E.R (a γ)).admitted}`. -/
def substIdxEquiv {N : WireNetworkSpec} {H' : ℝ} {S_rn : ExactRatNormSpec N H'}
    (E : ExplicitS1Realization N H' S_rn)
    {Γ : Type*} {numΓ : ℕ} (cΓ : Fin numΓ ≃ Γ) (eIdx : N.E ≃ Fin (Fintype.card N.E))
    (a : Γ → N.I → ℕ) {bS bE : ℕ}
    (hbS : ∀ γ : Γ, detDepth E.T (a γ) * E.P.W.sm < 2 ^ bS)
    (hbE : ∀ γ : Γ, detDepth E.T (a γ) * E.P.W.Sm < 2 ^ bE) :
    {s : Fin (numΓ * (bS + Fintype.card N.E * bE)) → Bool //
      substIdxGood E cΓ eIdx a bS bE s} ≃
      ((γ : Γ) → {ι // ι ∈ (E.R (a γ)).admitted}) :=
  let Adm : Fin numΓ → ℕ × (Fin (Fintype.card N.E) → ℕ) → Prop := fun j p =>
    let valSepN := fun e => p.2 (eIdx e)
    p.1 ≤ detDepth E.T (a (cΓ j)) * E.P.W.sm ∧
    (∀ e, valSepN e ≤ detDepth E.T (a (cΓ j)) * E.P.W.Sm) ∧
    S_rn.natEnergyOK E.C0_nat (a (cΓ j)) (p.1, valSepN) = true
  (leBitsFamilySubEquiv numΓ bS bE (Fintype.card N.E) Adm).trans
    { toFun := fun g γ =>
        let j := cΓ.symm γ
        ⟨((g j).1.1, fun e => (g j).1.2 (eIdx e)), by
          have hj := (g j).2.2.2
          have hγ : cΓ j = γ := cΓ.apply_symm_apply γ
          exact (substIdx_mem_admitted E (a γ) _).mpr
            ⟨by rw [← hγ]; exact hj.1, fun e => by rw [← hγ]; exact hj.2.1 e,
             by rw [← hγ]; exact hj.2.2⟩⟩
      invFun := fun f j =>
        let q := f (cΓ j)
        have hq := (substIdx_mem_admitted E (a (cΓ j)) q.1).mp q.2
        ⟨(q.1.1, fun i => q.1.2 (eIdx.symm i)),
          Nat.lt_of_le_of_lt hq.1 (hbS (cΓ j)),
          fun i => Nat.lt_of_le_of_lt (hq.2.1 (eIdx.symm i)) (hbE (cΓ j)),
          by simpa [Adm, eIdx.symm_apply_apply] using hq⟩
      left_inv := fun g => funext fun j => Subtype.ext <| by
        dsimp only; rw [cΓ.symm_apply_apply]
        exact Prod.ext rfl (funext fun i => congrArg _ (eIdx.apply_symm_apply i))
      right_inv := fun f => funext fun γ => Subtype.ext <| by
        dsimp only
        have hsep : (fun e => (f (cΓ (cΓ.symm γ))).1.2 (eIdx.symm (eIdx e))) =
            (f (cΓ (cΓ.symm γ))).1.2 := funext fun e => congrArg _ (eIdx.symm_apply_apply e)
        rw [hsep]
        have h : ∀ (γ' : Γ), γ' = γ → ((f γ').1.1, (f γ').1.2) = (f γ).1 := by
          rintro _ rfl; rfl
        exact h _ (cΓ.apply_symm_apply γ) }

lemma substIdxEquiv_apply {N : WireNetworkSpec} {H' : ℝ} {S_rn : ExactRatNormSpec N H'}
    (E : ExplicitS1Realization N H' S_rn)
    {Γ : Type*} {numΓ : ℕ} (cΓ : Fin numΓ ≃ Γ) (eIdx : N.E ≃ Fin (Fintype.card N.E))
    (a : Γ → N.I → ℕ) {bS bE : ℕ}
    (hbS : ∀ γ : Γ, detDepth E.T (a γ) * E.P.W.sm < 2 ^ bS)
    (hbE : ∀ γ : Γ, detDepth E.T (a γ) * E.P.W.Sm < 2 ^ bE)
    (s : Fin (numΓ * (bS + Fintype.card N.E * bE)) → Bool)
    (hs : substIdxGood E cΓ eIdx a bS bE s) (γ : Γ) :
    let p := leBitsTuple (leBitsExtend s) 0 bS bE (Fintype.card N.E) (cΓ.symm γ).val
    (substIdxEquiv E cΓ eIdx a hbS hbE ⟨s, hs⟩ γ).1 = (p.1, fun e => p.2 (eIdx e)) := rfl

/-- `substIdxEquiv` specialized to `bS := Nat.clog 2 (maxValS + 1)` and
`bE := Nat.clog 2 (maxValE + 1)`. -/
def substIdxEquiv_clog {N : WireNetworkSpec} {H' : ℝ} {S_rn : ExactRatNormSpec N H'}
    (E : ExplicitS1Realization N H' S_rn)
    {Γ : Type*} {numΓ : ℕ} (cΓ : Fin numΓ ≃ Γ) (eIdx : N.E ≃ Fin (Fintype.card N.E))
    (a : Γ → N.I → ℕ) {maxValS maxValE : ℕ}
    (hS : ∀ γ : Γ, detDepth E.T (a γ) * E.P.W.sm ≤ maxValS)
    (hE : ∀ γ : Γ, detDepth E.T (a γ) * E.P.W.Sm ≤ maxValE) :
    let bS := Nat.clog 2 (maxValS + 1)
    let bE := Nat.clog 2 (maxValE + 1)
    {s : Fin (numΓ * (bS + Fintype.card N.E * bE)) → Bool //
      substIdxGood E cΓ eIdx a bS bE s} ≃
      ((γ : Γ) → {ι // ι ∈ (E.R (a γ)).admitted}) :=
  substIdxEquiv E cΓ eIdx a
    (fun γ => Nat.lt_of_le_of_lt (hS γ) (Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) _)))
    (fun γ => Nat.lt_of_le_of_lt (hE γ) (Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) _)))

/-- Transport a `SymOuterWireRealization`'s `.admitted` finset across a `HEq` equality. -/
lemma substIdx_admitted_eq_of_heq {N : WireNetworkSpec} {a : N.I → ℕ}
    {H₁ H₂ C₁ C₂ : ℝ} {Cs₁ Cs₂ : ℕ}
    {l₁ l₂ : List TermCircuit} {t₁ t₂ : List PrefixTrieNode}
    (R₁ : SymOuterWireRealization N a H₁ C₁ Cs₁ l₁ t₁)
    (R₂ : SymOuterWireRealization N a H₂ C₂ Cs₂ l₂ t₂)
    (hH : H₁ = H₂) (hC : C₁ = C₂) (hCs : Cs₁ = Cs₂) (hl : l₁ = l₂) (ht : t₁ = t₂)
    (hR : HEq R₁ R₂) :
    R₁.toOuterWireRealization.admitted = R₂.admitted := by
  subst hH; subst hC; subst hCs; subst hl; subst ht; cases eq_of_heq hR; rfl

end LEBitsAndSubst

section ChoiceTapeFraming

/-! ### 4. Dependent choice-tape framing over `CanonHistory` -/

/-- Abstract per-step choice-tape decoder for a `CanonWidthStep` chain `τ`. -/
structure StepTapeDecoder {Shp : ℕ → CanonCfg → Prop}
    (τ : (k : ℕ) → CanonWidthStep (Shp k) (Shp (k + 1))) where
  stepBits : (k : ℕ) → (cf : CanonCfg) → Shp k cf → (cf.G.Arc → ℕ) → ℕ
  stepGood : (k : ℕ) → (cf : CanonCfg) → (hcf : Shp k cf) → (b : cf.G.Arc → ℕ) →
    (Fin (stepBits k cf hcf b) → Bool) → Prop
  stepEquiv : (k : ℕ) → (cf : CanonCfg) → (hcf : Shp k cf) → (b : cf.G.Arc → ℕ) →
    {s : Fin (stepBits k cf hcf b) → Bool // stepGood k cf hcf b s} ≃ (τ k).Idx cf hcf b

namespace StepTapeDecoder

variable {Shp : ℕ → CanonCfg → Prop}
variable {τ : (k : ℕ) → CanonWidthStep (Shp k) (Shp (k + 1))}

/-- Total choice bits consumed along a `CanonHistory`. -/
def histUsedBits (D : StepTapeDecoder τ) :
    ∀ {n k : ℕ} {cf : CanonCfg} {hcf : Shp k cf} {b : cf.G.Arc → ℕ},
      CanonHistory τ n k cf hcf b → ℕ
  | 0, _, _, _, _, _ => 0
  | _ + 1, k, cf, hcf, b, h => D.stepBits k cf hcf b + D.histUsedBits h.2

/-- `h` matches the contiguous slices of `bits` starting at cursor `ptr`. -/
def histMatchesTape (D : StepTapeDecoder τ) :
    ∀ {n k : ℕ} {cf : CanonCfg} {hcf : Shp k cf} {b : cf.G.Arc → ℕ},
      CanonHistory τ n k cf hcf b → (ℕ → Bool) → ℕ → Prop
  | 0, _, _, _, _, _, _, _ => True
  | _ + 1, k, cf, hcf, b, h, bits, ptr =>
    let m := D.stepBits k cf hcf b
    ∃ hs : D.stepGood k cf hcf b (leBitsSlice bits ptr m),
      D.stepEquiv k cf hcf b ⟨leBitsSlice bits ptr m, hs⟩ = h.1 ∧
      D.histMatchesTape h.2 bits (ptr + m)

/-- A matching history is uniquely determined by the tape `bits` and starting cursor `ptr`. -/
lemma histMatchesTape_unique (D : StepTapeDecoder τ) :
    ∀ {n k : ℕ} {cf : CanonCfg} {hcf : Shp k cf} {b : cf.G.Arc → ℕ}
      {h₁ h₂ : CanonHistory τ n k cf hcf b} {bits : ℕ → Bool} {ptr : ℕ},
      D.histMatchesTape h₁ bits ptr → D.histMatchesTape h₂ bits ptr → h₁ = h₂
  | 0, _, _, _, _, (), (), _, _, _, _ => rfl
  | _ + 1, _, _, _, _, ⟨ι₁, t₁⟩, ⟨ι₂, t₂⟩, _, _, ⟨_, he₁, hm₁⟩, ⟨_, he₂, hm₂⟩ => by
    dsimp only at he₁ he₂
    have hι : ι₁ = ι₂ := by rw [← he₁, ← he₂]
    subst hι
    exact congrArg (Sigma.mk ι₁) (D.histMatchesTape_unique hm₁ hm₂)

/-- Sequential validity predicate on a length-`rem` bit array for `n` steps plus terminal slice.
-/
def seqGood (D : StepTapeDecoder τ)
    (termGood : (cf' : CanonCfg) → (cf'.G.Arc → ℕ) → (rem : ℕ) → (Fin rem → Bool) → Prop) :
    (n k : ℕ) → (cf : CanonCfg) → Shp k cf → (cf.G.Arc → ℕ) →
      (rem : ℕ) → (Fin rem → Bool) → Prop
  | 0, _, cf, _, b, rem, s => termGood cf b rem s
  | n + 1, k, cf, hcf, b, rem, s =>
    D.stepBits k cf hcf b ≤ rem ∧
      ∀ hlen : D.stepBits k cf hcf b ≤ rem,
        D.stepGood k cf hcf b (leBitsTake hlen s) ∧
          ∀ hs : D.stepGood k cf hcf b (leBitsTake hlen s),
            let ι := D.stepEquiv k cf hcf b ⟨leBitsTake hlen s, hs⟩
            D.seqGood termGood n (k + 1) ((τ k).next cf hcf b ι) ((τ k).hnext cf hcf b ι)
              ((τ k).b' cf hcf b ι) (rem - D.stepBits k cf hcf b) (leBitsDrop hlen s)

lemma seqGood_congr_step {k : ℕ}
    {P : (cf : CanonCfg) → Shp (k + 1) cf → (cf.G.Arc → ℕ) → Prop}
    {cf : CanonCfg} {hcf : Shp k cf} {b : cf.G.Arc → ℕ}
    {ι₁ ι₂ : (τ k).Idx cf hcf b} (h : ι₁ = ι₂) :
    P ((τ k).next cf hcf b ι₁) ((τ k).hnext cf hcf b ι₁) ((τ k).b' cf hcf b ι₁) →
    P ((τ k).next cf hcf b ι₂) ((τ k).hnext cf hcf b ι₂) ((τ k).b' cf hcf b ι₂) := by
  subst h; exact id

private lemma seqSigma_congr {n k : ℕ}
    {TermVal : (cf' : CanonCfg) → (cf'.G.Arc → ℕ) → Type}
    {cf : CanonCfg} {hcf : Shp k cf} {b : cf.G.Arc → ℕ}
    {ι₁ ι₂ : (τ k).Idx cf hcf b} (hι : ι₁ = ι₂)
    {r₁ : Σ t : CanonHistory τ n (k + 1) ((τ k).next cf hcf b ι₁)
      ((τ k).hnext cf hcf b ι₁) ((τ k).b' cf hcf b ι₁),
      TermVal (t.terminal τ).1 (t.terminal τ).2}
    {r₂ : Σ t : CanonHistory τ n (k + 1) ((τ k).next cf hcf b ι₂)
      ((τ k).hnext cf hcf b ι₂) ((τ k).b' cf hcf b ι₂),
      TermVal (t.terminal τ).1 (t.terminal τ).2}
    (hr : HEq r₁ r₂) :
    (⟨⟨ι₁, r₁.1⟩, r₁.2⟩ : Σ h : CanonHistory τ (n + 1) k cf hcf b,
      TermVal (h.terminal τ).1 (h.terminal τ).2) = ⟨⟨ι₂, r₂.1⟩, r₂.2⟩ := by
  subst hι; cases eq_of_heq hr; rfl

lemma histUsed_tail (D : StepTapeDecoder τ)
    {termBits : (cf' : CanonCfg) → (cf'.G.Arc → ℕ) → ℕ}
    {n k rem : ℕ} {cf : CanonCfg} {hcf : Shp k cf} {b : cf.G.Arc → ℕ}
    (hused : ∀ h : CanonHistory τ (n + 1) k cf hcf b,
      D.histUsedBits h + termBits (h.terminal τ).1 (h.terminal τ).2 ≤ rem)
    (ι : (τ k).Idx cf hcf b)
    (t : CanonHistory τ n (k + 1) ((τ k).next cf hcf b ι)
      ((τ k).hnext cf hcf b ι) ((τ k).b' cf hcf b ι)) :
    D.histUsedBits t + termBits (t.terminal τ).1 (t.terminal τ).2 ≤
      rem - D.stepBits k cf hcf b := by
  have ht := hused ⟨ι, t⟩; dsimp only [histUsedBits, CanonHistory.terminal] at ht; omega

lemma histUsed_head (D : StepTapeDecoder τ)
    {termBits : (cf' : CanonCfg) → (cf'.G.Arc → ℕ) → ℕ}
    {n k rem : ℕ} {cf : CanonCfg} {hcf : Shp k cf} {b : cf.G.Arc → ℕ}
    (hused : ∀ h : CanonHistory τ (n + 1) k cf hcf b,
      D.histUsedBits h + termBits (h.terminal τ).1 (h.terminal τ).2 ≤ rem)
    (h : CanonHistory τ (n + 1) k cf hcf b) : D.stepBits k cf hcf b ≤ rem := by
  have ht := hused h; dsimp only [histUsedBits] at ht; omega

/-- Sequential decoding bijection on a length-`rem` slice. -/
noncomputable def seqEquiv (D : StepTapeDecoder τ)
    (termBits : (cf' : CanonCfg) → (cf'.G.Arc → ℕ) → ℕ)
    (termGood : (cf' : CanonCfg) → (cf'.G.Arc → ℕ) → (rem : ℕ) → (Fin rem → Bool) → Prop)
    (TermVal : (cf' : CanonCfg) → (cf'.G.Arc → ℕ) → Type)
    (termEquiv : ∀ cf' b' rem, termBits cf' b' ≤ rem →
      {s : Fin rem → Bool // termGood cf' b' rem s} ≃ TermVal cf' b') :
    ∀ (n k : ℕ) (cf : CanonCfg) (hcf : Shp k cf) (b : cf.G.Arc → ℕ) (rem : ℕ),
      (∀ h : CanonHistory τ n k cf hcf b,
        D.histUsedBits h + termBits (h.terminal τ).1 (h.terminal τ).2 ≤ rem) →
      {s : Fin rem → Bool // D.seqGood termGood n k cf hcf b rem s} ≃
        Σ h : CanonHistory τ n k cf hcf b, TermVal (h.terminal τ).1 (h.terminal τ).2
  | 0, _, cf, _, b, rem, hused =>
    have hb : termBits cf b ≤ rem := by simpa [histUsedBits, CanonHistory.terminal] using hused ()
    (termEquiv cf b rem hb).trans
      ⟨fun v => ⟨(), v⟩, fun p => p.2, fun _ => rfl, fun ⟨(), _⟩ => rfl⟩
  | n + 1, k, cf, hcf, b, rem, hused =>
    let recEq (ι : (τ k).Idx cf hcf b) := D.seqEquiv termBits termGood TermVal termEquiv
      n (k + 1) _ _ _ (rem - D.stepBits k cf hcf b) (D.histUsed_tail hused ι)
    { toFun := fun ⟨s, hlen, hbody⟩ =>
        let hs := (hbody hlen).1
        let ι := D.stepEquiv k cf hcf b ⟨leBitsTake hlen s, hs⟩
        let r := recEq ι ⟨leBitsDrop hlen s, (hbody hlen).2 hs⟩
        ⟨⟨ι, r.1⟩, r.2⟩
      invFun := fun ⟨⟨ι, t⟩, val⟩ =>
        have hlen := D.histUsed_head hused ⟨ι, t⟩
        let u := (D.stepEquiv k cf hcf b).symm ι
        let v := (recEq ι).symm ⟨t, val⟩
        ⟨leBitsAppend hlen u.1 v.1, hlen, fun hlen' =>
          have hu : D.stepGood k cf hcf b (leBitsTake hlen' (leBitsAppend hlen u.1 v.1)) := by
            rw [leBitsTake_append]; exact u.2
          ⟨hu, fun hs => by
            have hι : D.stepEquiv k cf hcf b
                ⟨leBitsTake hlen' (leBitsAppend hlen u.1 v.1), hs⟩ = ι := by
              have : (⟨leBitsTake hlen' (leBitsAppend hlen u.1 v.1), hs⟩ :
                  {x // D.stepGood k cf hcf b x}) = u :=
                Subtype.ext (leBitsTake_append hlen u.1 v.1)
              rw [this]; exact (D.stepEquiv k cf hcf b).apply_symm_apply ι
            have hv : D.seqGood termGood n (k + 1) ((τ k).next cf hcf b ι)
                ((τ k).hnext cf hcf b ι) ((τ k).b' cf hcf b ι) (rem - D.stepBits k cf hcf b)
                (leBitsDrop hlen' (leBitsAppend hlen u.1 v.1)) := by
              rw [leBitsDrop_append]; exact v.2
            exact seqGood_congr_step (P := fun cf' hcf' b' =>
              D.seqGood termGood n (k + 1) cf' hcf' b' (rem - D.stepBits k cf hcf b)
                (leBitsDrop hlen' (leBitsAppend hlen u.1 v.1))) hι.symm hv⟩⟩
      left_inv := fun ⟨s, hlen, hbody⟩ => Subtype.ext <| by
        dsimp only
        let hs := (hbody hlen).1
        have hu : ((D.stepEquiv k cf hcf b).symm
            (D.stepEquiv k cf hcf b ⟨leBitsTake hlen s, hs⟩)).1 = leBitsTake hlen s :=
          congrArg Subtype.val ((D.stepEquiv k cf hcf b).symm_apply_apply _)
        let ι := D.stepEquiv k cf hcf b ⟨leBitsTake hlen s, hs⟩
        have hv : ((recEq ι).symm (recEq ι ⟨leBitsDrop hlen s, (hbody hlen).2 hs⟩)).1 =
            leBitsDrop hlen s := congrArg Subtype.val ((recEq ι).symm_apply_apply _)
        rw [hu, hv]; exact leBitsAppend_take_drop hlen s
      right_inv := fun ⟨⟨ι, t⟩, val⟩ => by
        dsimp only
        have hlen := D.histUsed_head hused ⟨ι, t⟩
        let u := (D.stepEquiv k cf hcf b).symm ι
        let v := (recEq ι).symm ⟨t, val⟩
        have hι : D.stepEquiv k cf hcf b
            ⟨leBitsTake hlen (leBitsAppend hlen u.1 v.1),
              by rw [leBitsTake_append]; exact u.2⟩ = ι := by
          have : (⟨leBitsTake hlen (leBitsAppend hlen u.1 v.1),
              by rw [leBitsTake_append]; exact u.2⟩ : {x // D.stepGood k cf hcf b x}) = u :=
            Subtype.ext (leBitsTake_append hlen u.1 v.1)
          rw [this]; exact (D.stepEquiv k cf hcf b).apply_symm_apply ι
        have haux : ∀ (ι₁ : (τ k).Idx cf hcf b) (he : ι₁ = ι)
            (v₁ : Fin (rem - D.stepBits k cf hcf b) → Bool) (hv₁ : v₁ = v.1) (hg₁ : _),
            HEq (recEq ι₁ ⟨v₁, hg₁⟩) (⟨t, val⟩ : Sigma fun t' : CanonHistory τ n (k + 1) _ _ _ =>
              TermVal (t'.terminal τ).1 (t'.terminal τ).2) := by
          rintro ι₁ rfl v₁ rfl _; exact heq_of_eq ((recEq ι₁).apply_symm_apply ⟨t, val⟩)
        exact seqSigma_congr hι (haux _ hι _ (leBitsDrop_append hlen u.1 v.1) _) }

/-- Padded terminal-slice predicate on `Fin rem → Bool`. -/
def paddedTermGood (termBits : (cf' : CanonCfg) → (cf'.G.Arc → ℕ) → ℕ)
    (termGood : (cf' : CanonCfg) → (b' : cf'.G.Arc → ℕ) → (Fin (termBits cf' b') → Bool) → Prop)
    (cf' : CanonCfg) (b' : cf'.G.Arc → ℕ) (rem : ℕ) (u : Fin rem → Bool) : Prop :=
  termBits cf' b' ≤ rem ∧
    (∀ hlen : termBits cf' b' ≤ rem, termGood cf' b' (leBitsTake hlen u)) ∧
    ∀ i : Fin rem, termBits cf' b' ≤ i.val → u i = false

/-- Lift a terminal-slice decoder `termEquiv` across zero-padding to `Fin rem → Bool`. -/
noncomputable def paddedTermEquiv (termBits : (cf' : CanonCfg) → (cf'.G.Arc → ℕ) → ℕ)
    (termGood : (cf' : CanonCfg) → (b' : cf'.G.Arc → ℕ) → (Fin (termBits cf' b') → Bool) → Prop)
    (TermVal : (cf' : CanonCfg) → (cf'.G.Arc → ℕ) → Type)
    (termEquiv : ∀ cf' b',
      {s : Fin (termBits cf' b') → Bool // termGood cf' b' s} ≃ TermVal cf' b')
    (cf' : CanonCfg) (b' : cf'.G.Arc → ℕ) (rem : ℕ) (hlen : termBits cf' b' ≤ rem) :
    {s : Fin rem → Bool // paddedTermGood termBits termGood cf' b' rem s} ≃ TermVal cf' b' where
  toFun p := termEquiv cf' b' ⟨leBitsTake hlen p.1, p.2.2.1 hlen⟩
  invFun v :=
    let p := (termEquiv cf' b').symm v
    ⟨((paddedSliceEquiv hlen).symm p.1).1, hlen,
      fun _ => by simpa [paddedSliceEquiv, leBitsTake_append] using p.2,
      ((paddedSliceEquiv hlen).symm p.1).2⟩
  left_inv p := Subtype.ext <| by
    dsimp only
    rw [congrArg Subtype.val ((termEquiv cf' b').symm_apply_apply _)]
    exact congrArg Subtype.val ((paddedSliceEquiv hlen).symm_apply_apply ⟨p.1, p.2.2.2⟩)
  right_inv v := by
    dsimp only
    have heq : (⟨leBitsTake hlen ((paddedSliceEquiv hlen).symm
        ((termEquiv cf' b').symm v).1).1,
        by simpa [paddedSliceEquiv, leBitsTake_append] using ((termEquiv cf' b').symm v).2⟩ :
        {x // termGood cf' b' x}) = (termEquiv cf' b').symm v :=
      Subtype.ext (by
        dsimp only [paddedSliceEquiv, Equiv.coe_fn_symm_mk]
        exact leBitsTake_append hlen _ _)
    rw [heq]; exact (termEquiv cf' b').apply_symm_apply v

/-- Full fixed-length choice-tape predicate: `n` valid sequential steps, a valid terminal slice
of length `termBits`, and trailing zeros up to `N`. -/
def choiceTapeGood (D : StepTapeDecoder τ)
    (termBits : (cf' : CanonCfg) → (cf'.G.Arc → ℕ) → ℕ)
    (termGood : (cf' : CanonCfg) → (b' : cf'.G.Arc → ℕ) → (Fin (termBits cf' b') → Bool) → Prop)
    (n k : ℕ) (cf : CanonCfg) (hcf : Shp k cf) (b : cf.G.Arc → ℕ)
    {N : ℕ} (s : Fin N → Bool) : Prop :=
  D.seqGood (paddedTermGood termBits termGood) n k cf hcf b N s

private lemma seqGood_slice_iff_exists (D : StepTapeDecoder τ)
    (termBits : (cf' : CanonCfg) → (cf'.G.Arc → ℕ) → ℕ)
    (termGood : (cf' : CanonCfg) → (b' : cf'.G.Arc → ℕ) → (Fin (termBits cf' b') → Bool) → Prop) :
    ∀ {n k : ℕ} {cf : CanonCfg} {hcf : Shp k cf} {b : cf.G.Arc → ℕ}
      (bits : ℕ → Bool) (ptr rem : ℕ),
      D.seqGood (paddedTermGood termBits termGood) n k cf hcf b rem (leBitsSlice bits ptr rem) ↔
      ∃ h : CanonHistory τ n k cf hcf b,
        D.histUsedBits h + termBits (h.terminal τ).1 (h.terminal τ).2 ≤ rem ∧
        D.histMatchesTape h bits ptr ∧
        termGood (h.terminal τ).1 (h.terminal τ).2
          (leBitsSlice bits (ptr + D.histUsedBits h)
            (termBits (h.terminal τ).1 (h.terminal τ).2)) ∧
        ∀ j : ℕ, D.histUsedBits h + termBits (h.terminal τ).1 (h.terminal τ).2 ≤ j →
          j < rem → bits (ptr + j) = false
  | 0, _, cf, _, b, bits, ptr, rem => by
    dsimp only [seqGood, paddedTermGood]
    constructor
    · rintro ⟨hlen, ht, hpad⟩
      refine ⟨(), ?_, trivial, ?_, fun j hj hlt => ?_⟩
      · dsimp only [histUsedBits, CanonHistory.terminal]; omega
      · dsimp only [histUsedBits, CanonHistory.terminal]
        rw [Nat.add_zero]; exact ht hlen
      · dsimp only [histUsedBits, CanonHistory.terminal] at hj
        exact hpad ⟨j, hlt⟩ (by dsimp only; omega)
    · rintro ⟨u0, hlen, _, ht, hpad⟩
      cases u0
      dsimp only [histUsedBits, CanonHistory.terminal] at hlen ht hpad
      refine ⟨by omega, fun _ => ?_, fun i hi => hpad i.val (by omega) i.isLt⟩
      rw [Nat.add_zero] at ht; exact ht
  | n + 1, k, cf, hcf, b, bits, ptr, rem => by
    let m := D.stepBits k cf hcf b
    constructor
    · rintro ⟨hlen, hbody⟩
      obtain ⟨hs, hrest⟩ := hbody hlen
      have hrest' := hrest hs
      rw [leBitsDrop_slice] at hrest'
      obtain ⟨t, hlen', hm, ht, hpad⟩ :=
        (D.seqGood_slice_iff_exists termBits termGood bits (ptr + m) (rem - m)).mp hrest'
      refine ⟨⟨D.stepEquiv k cf hcf b ⟨leBitsTake hlen (leBitsSlice bits ptr rem), hs⟩, t⟩,
        by dsimp only [histUsedBits, CanonHistory.terminal]; omega, ⟨hs, rfl, hm⟩,
        by simpa [histUsedBits, CanonHistory.terminal, Nat.add_assoc, m] using ht,
        fun j hj hlt => ?_⟩
      dsimp only [histUsedBits, CanonHistory.terminal] at hj
      have := hpad (j - m) (by omega) (by omega)
      rwa [show ptr + m + (j - m) = ptr + j by omega] at this
    · rintro ⟨⟨ι, t⟩, hlen, ⟨hs, hι, hm⟩, ht, hpad⟩
      dsimp only [histUsedBits, CanonHistory.terminal] at hlen ht hpad
      have hm_le : m ≤ rem := by omega
      refine ⟨hm_le, fun _ => ⟨hs, fun _ => ?_⟩⟩
      rw [leBitsDrop_slice]
      dsimp only at hι
      refine seqGood_congr_step (P := fun cf' hcf' b' =>
        D.seqGood (paddedTermGood termBits termGood) n (k + 1) cf' hcf' b' (rem - m)
          (leBitsSlice bits (ptr + m) (rem - m))) hι.symm <|
        (D.seqGood_slice_iff_exists termBits termGood bits (ptr + m) (rem - m)).mpr
          ⟨t, by omega, hm, by simpa [Nat.add_assoc, m] using ht, fun j hj hlt => ?_⟩
      have := hpad (m + j) (by omega) (by omega)
      rwa [← Nat.add_assoc] at this

/-- Existential characterization of `choiceTapeGood` in terms of `histMatchesTape`,
the terminal slice at offset `histUsedBits h`, and zero-padding on `[used + term, N)`. -/
lemma choiceTapeGood_iff_exists (D : StepTapeDecoder τ)
    (termBits : (cf' : CanonCfg) → (cf'.G.Arc → ℕ) → ℕ)
    (termGood : (cf' : CanonCfg) → (b' : cf'.G.Arc → ℕ) → (Fin (termBits cf' b') → Bool) → Prop)
    {n k N : ℕ} {cf : CanonCfg} {hcf : Shp k cf} {b : cf.G.Arc → ℕ} (s : Fin N → Bool) :
    D.choiceTapeGood termBits termGood n k cf hcf b s ↔
      ∃ h : CanonHistory τ n k cf hcf b,
        D.histUsedBits h + termBits (h.terminal τ).1 (h.terminal τ).2 ≤ N ∧
        D.histMatchesTape h (leBitsExtend s) 0 ∧
        termGood (h.terminal τ).1 (h.terminal τ).2
          (leBitsSlice (leBitsExtend s) (D.histUsedBits h)
            (termBits (h.terminal τ).1 (h.terminal τ).2)) ∧
        ∀ i : Fin N, D.histUsedBits h + termBits (h.terminal τ).1 (h.terminal τ).2 ≤ i.val →
          s i = false := by
  unfold choiceTapeGood
  conv_lhs => rw [← leBitsSlice_extend_zero s]
  rw [D.seqGood_slice_iff_exists]
  constructor <;> rintro ⟨h, hlen, hm, ht, hpad⟩
  · refine ⟨h, hlen, hm, by simpa using ht, fun i hi => ?_⟩
    have := hpad i.val hi i.isLt; rwa [Nat.zero_add, leBitsExtend_of_lt _ i.isLt] at this
  · refine ⟨h, hlen, hm, by simpa using ht, fun j hj hlt => ?_⟩
    rw [Nat.zero_add, leBitsExtend_of_lt _ hlt]; exact hpad ⟨j, hlt⟩ hj

/-- Bijection between valid fixed-length choice tapes and `(CanonHistory, terminal value)`. -/
noncomputable def choiceTapeEquiv (D : StepTapeDecoder τ)
    (termBits : (cf' : CanonCfg) → (cf'.G.Arc → ℕ) → ℕ)
    (termGood : (cf' : CanonCfg) → (b' : cf'.G.Arc → ℕ) → (Fin (termBits cf' b') → Bool) → Prop)
    (TermVal : (cf' : CanonCfg) → (cf'.G.Arc → ℕ) → Type)
    (termEquiv : ∀ cf' b',
      {s : Fin (termBits cf' b') → Bool // termGood cf' b' s} ≃ TermVal cf' b')
    {n k N : ℕ} {cf : CanonCfg} {hcf : Shp k cf} {b : cf.G.Arc → ℕ}
    (hused : ∀ h : CanonHistory τ n k cf hcf b,
      D.histUsedBits h + termBits (h.terminal τ).1 (h.terminal τ).2 ≤ N) :
    {s : Fin N → Bool // D.choiceTapeGood termBits termGood n k cf hcf b s} ≃
      Σ h : CanonHistory τ n k cf hcf b, TermVal (h.terminal τ).1 (h.terminal τ).2 :=
  D.seqEquiv termBits (paddedTermGood termBits termGood) TermVal
    (paddedTermEquiv termBits termGood TermVal termEquiv) n k cf hcf b N hused

private lemma seqEquiv_slice_spec (D : StepTapeDecoder τ)
    (termBits : (cf' : CanonCfg) → (cf'.G.Arc → ℕ) → ℕ)
    (termGood : (cf' : CanonCfg) → (b' : cf'.G.Arc → ℕ) → (Fin (termBits cf' b') → Bool) → Prop)
    (TermVal : (cf' : CanonCfg) → (cf'.G.Arc → ℕ) → Type)
    (termEquiv : ∀ cf' b',
      {s : Fin (termBits cf' b') → Bool // termGood cf' b' s} ≃ TermVal cf' b') :
    ∀ {n k : ℕ} {cf : CanonCfg} {hcf : Shp k cf} {b : cf.G.Arc → ℕ}
      (bits : ℕ → Bool) (ptr rem : ℕ)
      (hused : ∀ h : CanonHistory τ n k cf hcf b,
        D.histUsedBits h + termBits (h.terminal τ).1 (h.terminal τ).2 ≤ rem)
      (hs : D.seqGood (paddedTermGood termBits termGood) n k cf hcf b rem
        (leBitsSlice bits ptr rem)),
      let y := D.seqEquiv termBits (paddedTermGood termBits termGood) TermVal
        (paddedTermEquiv termBits termGood TermVal termEquiv) n k cf hcf b rem hused
        ⟨leBitsSlice bits ptr rem, hs⟩
      D.histMatchesTape y.1 bits ptr ∧
      ∃ ht : termGood (y.1.terminal τ).1 (y.1.terminal τ).2
          (leBitsSlice bits (ptr + D.histUsedBits y.1)
            (termBits (y.1.terminal τ).1 (y.1.terminal τ).2)),
        y.2 = termEquiv _ _ ⟨_, ht⟩ ∧
      ∀ j : ℕ, D.histUsedBits y.1 + termBits (y.1.terminal τ).1 (y.1.terminal τ).2 ≤ j →
        j < rem → bits (ptr + j) = false
  | 0, _, cf, _, b, bits, ptr, rem, _, ⟨hlen, ht, hpad⟩ => by
    refine ⟨trivial, by simpa [histUsedBits, CanonHistory.terminal, leBitsTake_slice] using ht hlen,
      ?_, fun j hj hlt => hpad ⟨j, hlt⟩ (by simpa [histUsedBits, CanonHistory.terminal] using hj)⟩
    dsimp only [seqEquiv, paddedTermEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, histUsedBits,
      CanonHistory.terminal]
    congr 1
  | n + 1, k, cf, hcf, b, bits, ptr, rem, hused, ⟨hlen, hbody⟩ => by
    let m := D.stepBits k cf hcf b
    let hstep := (hbody hlen).1
    let hrest := (hbody hlen).2 hstep
    let ι := D.stepEquiv k cf hcf b ⟨leBitsTake hlen (leBitsSlice bits ptr rem), hstep⟩
    have hused' := D.histUsed_tail hused ι
    have hdrop := leBitsDrop_slice bits (ptr := ptr) hlen
    have hrest' : D.seqGood (paddedTermGood termBits termGood) n (k + 1) _ _ _ (rem - m)
        (leBitsSlice bits (ptr + m) (rem - m)) := hdrop ▸ hrest
    obtain ⟨hm, ht, hval, hpad⟩ :=
      D.seqEquiv_slice_spec termBits termGood TermVal termEquiv bits (ptr + m) (rem - m)
        hused' hrest'
    have hreq : D.seqEquiv termBits (paddedTermGood termBits termGood) TermVal
          (paddedTermEquiv termBits termGood TermVal termEquiv) n (k + 1) _ _ _ (rem - m) hused'
          ⟨leBitsDrop hlen (leBitsSlice bits ptr rem), hrest⟩ =
        D.seqEquiv termBits (paddedTermGood termBits termGood) TermVal
          (paddedTermEquiv termBits termGood TermVal termEquiv) n (k + 1) _ _ _ (rem - m) hused'
          ⟨leBitsSlice bits (ptr + m) (rem - m), hrest'⟩ := by
      congr 1; exact Subtype.ext hdrop
    dsimp only [seqEquiv, Equiv.coe_fn_mk]
    rw [hreq]
    refine ⟨⟨hstep, rfl, hm⟩,
      by simpa [histUsedBits, CanonHistory.terminal, Nat.add_assoc, m] using ht, ?_, ?_⟩
    · refine hval.trans ?_; congr 1; apply Subtype.ext; funext j
      simp [leBitsSlice, histUsedBits, CanonHistory.terminal, Nat.add_assoc, m]
    · intro j hj hlt
      dsimp only [histUsedBits, CanonHistory.terminal] at hj
      have := hpad (j - m) (by omega) (by omega)
      rwa [show ptr + m + (j - m) = ptr + j by omega] at this

/-- Explicit characterization of the pair `(h, val)` returned by `choiceTapeEquiv`. -/
lemma choiceTapeEquiv_spec (D : StepTapeDecoder τ)
    (termBits : (cf' : CanonCfg) → (cf'.G.Arc → ℕ) → ℕ)
    (termGood : (cf' : CanonCfg) → (b' : cf'.G.Arc → ℕ) → (Fin (termBits cf' b') → Bool) → Prop)
    (TermVal : (cf' : CanonCfg) → (cf'.G.Arc → ℕ) → Type)
    (termEquiv : ∀ cf' b',
      {s : Fin (termBits cf' b') → Bool // termGood cf' b' s} ≃ TermVal cf' b')
    {n k N : ℕ} {cf : CanonCfg} {hcf : Shp k cf} {b : cf.G.Arc → ℕ}
    (hused : ∀ h : CanonHistory τ n k cf hcf b,
      D.histUsedBits h + termBits (h.terminal τ).1 (h.terminal τ).2 ≤ N)
    (s : Fin N → Bool) (hs : D.choiceTapeGood termBits termGood n k cf hcf b s) :
    let y := D.choiceTapeEquiv termBits termGood TermVal termEquiv hused ⟨s, hs⟩
    D.histMatchesTape y.1 (leBitsExtend s) 0 ∧
    (∃ ht : termGood (y.1.terminal τ).1 (y.1.terminal τ).2
        (leBitsSlice (leBitsExtend s) (D.histUsedBits y.1)
          (termBits (y.1.terminal τ).1 (y.1.terminal τ).2)),
      y.2 = termEquiv _ _ ⟨_, ht⟩) ∧
    ∀ i : Fin N, D.histUsedBits y.1 + termBits (y.1.terminal τ).1 (y.1.terminal τ).2 ≤ i.val →
      s i = false := by
  have hs' : D.seqGood (paddedTermGood termBits termGood) n k cf hcf b N
      (leBitsSlice (leBitsExtend s) 0 N) := by rwa [leBitsSlice_extend_zero]
  obtain ⟨hm, ht, hval, hpad⟩ :=
    D.seqEquiv_slice_spec termBits termGood TermVal termEquiv (leBitsExtend s) 0 N hused hs'
  have heq : D.choiceTapeEquiv termBits termGood TermVal termEquiv hused ⟨s, hs⟩ =
      D.seqEquiv termBits (paddedTermGood termBits termGood) TermVal
        (paddedTermEquiv termBits termGood TermVal termEquiv) n k cf hcf b N hused
        ⟨leBitsSlice (leBitsExtend s) 0 N, hs'⟩ := by
    unfold choiceTapeEquiv; congr 1; exact Subtype.ext (leBitsSlice_extend_zero s).symm
  rw [heq]
  refine ⟨hm, ⟨by simpa using ht, ?_⟩, fun i hi => ?_⟩
  · refine hval.trans ?_; congr 1; apply Subtype.ext; funext j; simp [leBitsSlice]
  · have := hpad i.val hi i.isLt; rwa [Nat.zero_add, leBitsExtend_of_lt _ i.isLt] at this

/-- Variant of `choiceTapeEquiv` for a Boolean predicate `good` equivalent to `choiceTapeGood`. -/
noncomputable def choiceTapeEquiv_of_iff (D : StepTapeDecoder τ)
    (termBits : (cf' : CanonCfg) → (cf'.G.Arc → ℕ) → ℕ)
    (termGood : (cf' : CanonCfg) → (b' : cf'.G.Arc → ℕ) → (Fin (termBits cf' b') → Bool) → Prop)
    (TermVal : (cf' : CanonCfg) → (cf'.G.Arc → ℕ) → Type)
    (termEquiv : ∀ cf' b',
      {s : Fin (termBits cf' b') → Bool // termGood cf' b' s} ≃ TermVal cf' b')
    {n k N : ℕ} {cf : CanonCfg} {hcf : Shp k cf} {b : cf.G.Arc → ℕ}
    (hused : ∀ h : CanonHistory τ n k cf hcf b,
      D.histUsedBits h + termBits (h.terminal τ).1 (h.terminal τ).2 ≤ N)
    (good : (Fin N → Bool) → Bool)
    (hgood : ∀ s, good s = true ↔ D.choiceTapeGood termBits termGood n k cf hcf b s) :
    {s : Fin N → Bool // good s = true} ≃
      Σ h : CanonHistory τ n k cf hcf b, TermVal (h.terminal τ).1 (h.terminal τ).2 :=
  (Equiv.subtypeEquivRight hgood).trans
    (D.choiceTapeEquiv termBits termGood TermVal termEquiv hused)

end StepTapeDecoder

/-! ### 5. Terminal arc-assignment slice bijections and `hJobs` bridge -/

/-- Packed terminal-assignment bijection over an enumerated arc set `cA : Fin numA ≃ G.Arc`
and widths `b : G.Arc → ℕ`, with slice length `∑ e : Fin numA, b (cA e)`. -/
def termAssignEquiv {G : LaneBaseGraph} {numA : ℕ} (cA : Fin numA ≃ G.Arc) (b : G.Arc → ℕ) :
    (Fin (∑ e : Fin numA, b (cA e)) → Bool) ≃ ((f : G.Arc) → Fin (b f) → ZMod 2) :=
  let hsum : (∑ e : Fin numA, b (cA e)) = ∑ f : G.Arc, b f :=
    Fintype.sum_equiv cA _ _ fun _ => rfl
  { toFun := fun s => canonEquivVia cA b hsum (fun k => zmod2EquivBool.symm (s k))
    invFun := fun g k => zmod2EquivBool ((canonEquivVia cA b hsum).symm g k)
    left_inv := fun s => funext fun k => by
      have h := congrFun ((canonEquivVia cA b hsum).symm_apply_apply
        (fun i => zmod2EquivBool.symm (s i))) k
      dsimp only at h ⊢; rw [h, zmod2EquivBool.apply_symm_apply]
    right_inv := fun g => by
      have h : (fun k => zmod2EquivBool.symm
          (zmod2EquivBool ((canonEquivVia cA b hsum).symm g k))) =
          (canonEquivVia cA b hsum).symm g := funext fun _ => zmod2EquivBool.symm_apply_apply _
      dsimp only; rw [h, (canonEquivVia cA b hsum).apply_symm_apply] }

lemma termAssignEquiv_apply {G : LaneBaseGraph} {numA : ℕ} (cA : Fin numA ≃ G.Arc)
    (b : G.Arc → ℕ) (s : Fin (∑ e : Fin numA, b (cA e)) → Bool)
    (e : Fin numA) (j : Fin (b (cA e))) :
    termAssignEquiv cA b s (cA e) j =
      zmod2EquivBool.symm (s ⟨finPrefixOff (fun i => b (cA i)) e + j.val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _)
          (finPrefixOff_add_le (fun i => b (cA i)) e)⟩) := by
  simp only [termAssignEquiv, canonEquivVia, Equiv.coe_fn_mk, Fin.val_cast,
    Equiv.symm_apply_apply]

/-- Fixed-stride (`numA * wMax`) terminal-assignment bijection, requiring unused trailing bits
within each arc slot to be `false`. -/
def termAssignConstEquiv {G : LaneBaseGraph} {numA wMax : ℕ} (cA : Fin numA ≃ G.Arc)
    (b : G.Arc → ℕ) (hb : ∀ f, b f ≤ wMax) :
    {s : Fin (numA * wMax) → Bool //
      ∀ (e : Fin numA) (j : Fin wMax), b (cA e) ≤ j.val →
        s ⟨e.val * wMax + j.val, leBits_mul_add_lt e.isLt j.isLt⟩ = false} ≃
    ((f : G.Arc) → Fin (b f) → ZMod 2) where
  toFun sp f j :=
    zmod2EquivBool.symm (sp.1 ((leBitsMulEquiv numA wMax).symm
      (cA.symm f, ⟨j.val, Nat.lt_of_lt_of_le j.isLt (hb f)⟩)))
  invFun g :=
    ⟨fun k =>
      let q := leBitsMulEquiv numA wMax k
      if hj : q.2.val < b (cA q.1) then zmod2EquivBool (g (cA q.1) ⟨q.2.val, hj⟩) else false,
      fun e j hge => by
        change (let q := leBitsMulEquiv numA wMax ((leBitsMulEquiv numA wMax).symm (e, j))
          if hj : q.2.val < b (cA q.1) then zmod2EquivBool (g (cA q.1) ⟨q.2.val, hj⟩)
          else false) = false
        rw [(leBitsMulEquiv numA wMax).apply_symm_apply]
        dsimp only
        exact dif_neg (by omega)⟩
  left_inv sp := Subtype.ext <| funext fun k => by
    dsimp only
    set q := leBitsMulEquiv numA wMax k
    by_cases hj : q.2.val < b (cA q.1)
    · rw [dif_pos hj, zmod2EquivBool.apply_symm_apply, cA.symm_apply_apply]
      exact congrArg sp.1 ((leBitsMulEquiv numA wMax).symm_apply_apply k)
    · rw [dif_neg hj, ← (leBitsMulEquiv numA wMax).symm_apply_apply k]
      exact (sp.2 q.1 q.2 (by omega)).symm
  right_inv g := funext fun f => funext fun j => by
    dsimp only
    rw [(leBitsMulEquiv numA wMax).apply_symm_apply]
    dsimp only
    have hj : j.val < b (cA (cA.symm f)) := by rw [cA.apply_symm_apply]; exact j.isLt
    rw [dif_pos hj, zmod2EquivBool.symm_apply_apply]
    have hcast : ∀ (f' : G.Arc) (hf : f' = f) (hr : j.val < b f'), g f' ⟨j.val, hr⟩ = g f j := by
      rintro _ rfl _; rfl
    exact hcast _ (cA.apply_symm_apply f) hj

/-- Evaluating `laneOfFG F` on an arc assignment matches evaluating `F` directly. -/
lemma bridge_laneOfFG_eval {G : LaneBaseGraph} {b : G.Arc → ℕ}
    (F : (laneShape G b).Factors) (w : G.Pos)
    (assign : (f : G.Arc) → Fin (b f) → ZMod 2) :
    laneOfFG F w (fun e => assign (G.outArc w e)) (fun e => assign (G.inArc w e)) =
      F w (fun e => assign e.1) (fun e => assign e.1) := by
  have hcast : ∀ {a₁ a₂ : G.Arc} (h : a₁ = a₂), labelCast b h (assign a₁) = assign a₂ := by
    rintro _ _ rfl; rfl
  exact congrArg₂ (F w)
    (funext fun e => hcast (G.outArc_eq_of_arcSrc e.2))
    (funext fun e => hcast (G.inArc_eq_of_arcDst e.2))

/-- Tight `Q_k` job bitstring for a compiled `CanonSymFactors` position `w` at arc assignment
`assign`. -/
noncomputable def bridgeSymJobBits {G : LaneBaseGraph} {b : G.Arc → ℕ}
    {F : (laneShape G b).Factors} {lib : List TermCircuit}
    (C : CanonSymFactors (laneCanonSlots G b) F lib) (k : ℕ) (w : G.Pos)
    (assign : (f : G.Arc) → Fin (b f) → ZMod 2)
    (opsArg0 : Fin (C.p w).ops.length → ℕ) : List Bool :=
  memSymProgBitsTight (Nat.clog 2 (k + 2)) vSymTM (C.p w).numHid (symTableBits k)
    (memSymData (Nat.clog 2 (k + 2)) (C.p w).numHid (C.p w).numIn
      ((laneCanonSlots G b).enc w (fun e => assign e.1, fun e => assign e.1) ∘
        Fin.cast (C.numIn w))
      (C.p w).trie.length (symNodesOf (C.p w)) (C.p w).lib.length (symLibNG (C.p w))
      (symLibGates (C.p w)) (C.p w).ops.length (symOpsOf (C.p w) opsArg0)
      (symOpArgsOf (C.p w) opsArg0))

/-- Generic job-sum bridge using an abstract terminal-slice decoder `termEquiv`. -/
theorem bridge_hJobs_of_tape_decoder {Shp : ℕ → CanonCfg → Prop}
    (τ : (k : ℕ) → CanonWidthStep (Shp k) (Shp (k + 1)))
    (D : StepTapeDecoder τ) {nSteps k0 : ℕ} {cf0 : CanonCfg} {hcf0 : Shp k0 cf0}
    {b0 : cf0.G.Arc → ℕ} (F0 : LaneFactors cf0.G b0)
    {lib : List TermCircuit}
    (Cterm : ∀ h : CanonHistory τ nSteps k0 cf0 hcf0 b0,
      CanonSymFactors (laneCanonSlots (h.terminal τ).1.G (h.terminal τ).2)
        ((h.local τ).apply (laneToFG F0)) lib)
    (termBits : (cf' : CanonCfg) → (cf'.G.Arc → ℕ) → ℕ)
    (termGood : (cf' : CanonCfg) → (b' : cf'.G.Arc → ℕ) → (Fin (termBits cf' b') → Bool) → Prop)
    (termEquiv : ∀ cf' b',
      {s : Fin (termBits cf' b') → Bool // termGood cf' b' s} ≃
        ((f : cf'.G.Arc) → Fin (b' f) → ZMod 2))
    {N kQ : ℕ}
    (hused : ∀ h : CanonHistory τ nSteps k0 cf0 hcf0 b0,
      D.histUsedBits h + termBits (h.terminal τ).1 (h.terminal τ).2 ≤ N)
    (good : (Fin N → Bool) → Bool)
    (jobsOf : (Fin N → Bool) → List (List Bool))
    (hgood : ∀ x : Fin N → Bool, good x = true ↔
      D.choiceTapeGood termBits termGood nSteps k0 cf0 hcf0 b0 x)
    (hjobs : ∀ x : Fin N → Bool, ∀ h : CanonHistory τ nSteps k0 cf0 hcf0 b0,
      let cfT := (h.terminal τ).1
      let bT := (h.terminal τ).2
      let u := D.histUsedBits h
      D.histMatchesTape h (leBitsExtend x) 0 →
      ∀ ht : termGood cfT bT (leBitsSlice (leBitsExtend x) u (termBits cfT bT)),
      (∀ i : Fin N, u + termBits cfT bT ≤ i.val → x i = false) →
      ∃ (numP : ℕ) (cP : Fin numP ≃ cfT.G.Pos)
        (opsArg0 : ∀ w : cfT.G.Pos, Fin ((Cterm h).p w).ops.length → ℕ),
        let assign := termEquiv cfT bT ⟨leBitsSlice (leBitsExtend x) u (termBits cfT bT), ht⟩
        (∀ w, symTotalLen ((Cterm h).p w) kQ ≤ kQ) ∧
        (∀ w, symWorkCells ((Cterm h).p w) kQ ≤ kQ) ∧
        (∀ w, ((Cterm h).p w).maxCount ≤ kQ) ∧
        jobsOf x = (List.finRange numP).map fun i =>
          bridgeSymJobBits (Cterm h) kQ (cP i) assign (opsArg0 (cP i))) :
    (∑ x : Fin N → Bool, if good x = true then
      (if (jobsOf x).all (fun jb => qLang kQ (padJobToK kQ jb))
        then (1 : ZMod 2) else 0) else 0) =
    (⟨b0, F0⟩ : LaneState cf0.G).closedValue := by
  let TermVal : (cf' : CanonCfg) → (cf'.G.Arc → ℕ) → Type :=
    fun cf' b' => (f : cf'.G.Arc) → Fin (b' f) → ZMod 2
  refine sum_good_jobs_eq_closedValue_of_history τ F0 (fun x => good x = true)
    (fun x => (jobsOf x).all (fun jb => qLang kQ (padJobToK kQ jb)))
    (D.choiceTapeEquiv_of_iff termBits termGood TermVal termEquiv hused good hgood) ?_
  intro x hx
  have hx' := (hgood x).mp hx
  obtain ⟨hm, ⟨ht, hval⟩, hpad⟩ :=
    D.choiceTapeEquiv_spec termBits termGood TermVal termEquiv hused x hx'
  set y := D.choiceTapeEquiv termBits termGood TermVal termEquiv hused ⟨x, hx'⟩
  obtain ⟨numP, cP, opsArg0, hlen, hwork, hcnt, hlist⟩ := hjobs x y.1 hm ht hpad
  let assign := termEquiv (y.1.terminal τ).1 (y.1.terminal τ).2
    ⟨leBitsSlice (leBitsExtend x) (D.histUsedBits y.1)
      (termBits (y.1.terminal τ).1 (y.1.terminal τ).2), ht⟩
  let F' := (y.1.local τ).apply (laneToFG F0)
  have hjobs_y : (jobsOf x).all (fun jb => qLang kQ (padJobToK kQ jb)) = true ↔
      (∏ w : (y.1.terminal τ).1.G.Pos,
        laneOfFG F' w (fun e => y.2 ((y.1.terminal τ).1.G.outArc w e))
          (fun e => y.2 ((y.1.terminal τ).1.G.inArc w e))) = 1 := by
    rw [hlist]
    have hq := jobs_all_qLang_iff_prod cP
      (fun w => bridgeSymJobBits (Cterm y.1) kQ w assign (opsArg0 w))
      (fun w => F' w (fun e => assign e.1) (fun e => assign e.1))
      (fun w => qLang_canonSymJob (Cterm y.1) kQ w (fun e => assign e.1) (fun e => assign e.1)
        (opsArg0 w) (hlen w) (hwork w) (hcnt w))
    refine hq.trans (Iff.of_eq (congrArg (· = 1) (Finset.prod_congr rfl fun w _ => ?_)))
    rw [hval]
    exact (bridge_laneOfFG_eval F' w assign).symm
  exact hjobs_y

/-- Specialized job-sum bridge using packed terminal-assignment slices `termAssignEquiv cA b`.
-/
theorem bridge_hJobs_of_history_decoder {Shp : ℕ → CanonCfg → Prop}
    (τ : (k : ℕ) → CanonWidthStep (Shp k) (Shp (k + 1)))
    (D : StepTapeDecoder τ) {nSteps k0 : ℕ} {cf0 : CanonCfg} {hcf0 : Shp k0 cf0}
    {b0 : cf0.G.Arc → ℕ} (F0 : LaneFactors cf0.G b0)
    {lib : List TermCircuit}
    (Cterm : ∀ h : CanonHistory τ nSteps k0 cf0 hcf0 b0,
      CanonSymFactors (laneCanonSlots (h.terminal τ).1.G (h.terminal τ).2)
        ((h.local τ).apply (laneToFG F0)) lib)
    (numA : CanonCfg → ℕ) (cA : ∀ cf, Fin (numA cf) ≃ cf.G.Arc)
    {N kQ : ℕ}
    (hused : ∀ h : CanonHistory τ nSteps k0 cf0 hcf0 b0,
      D.histUsedBits h + ∑ e : Fin (numA (h.terminal τ).1), (h.terminal τ).2 (cA _ e) ≤ N)
    (good : (Fin N → Bool) → Bool)
    (jobsOf : (Fin N → Bool) → List (List Bool))
    (hgood : ∀ x : Fin N → Bool, good x = true ↔
      D.choiceTapeGood (fun cf b => ∑ e : Fin (numA cf), b (cA cf e))
        (fun _ _ _ => True) nSteps k0 cf0 hcf0 b0 x)
    (hjobs : ∀ x : Fin N → Bool, ∀ h : CanonHistory τ nSteps k0 cf0 hcf0 b0,
      let cfT := (h.terminal τ).1
      let bT := (h.terminal τ).2
      let u := D.histUsedBits h
      let tLen := ∑ e : Fin (numA cfT), bT (cA cfT e)
      D.histMatchesTape h (leBitsExtend x) 0 →
      (∀ i : Fin N, u + tLen ≤ i.val → x i = false) →
      ∃ (numP : ℕ) (cP : Fin numP ≃ cfT.G.Pos)
        (opsArg0 : ∀ w : cfT.G.Pos, Fin ((Cterm h).p w).ops.length → ℕ),
        let assign := termAssignEquiv (cA cfT) bT (leBitsSlice (leBitsExtend x) u tLen)
        (∀ w, symTotalLen ((Cterm h).p w) kQ ≤ kQ) ∧
        (∀ w, symWorkCells ((Cterm h).p w) kQ ≤ kQ) ∧
        (∀ w, ((Cterm h).p w).maxCount ≤ kQ) ∧
        jobsOf x = (List.finRange numP).map fun i =>
          bridgeSymJobBits (Cterm h) kQ (cP i) assign (opsArg0 (cP i))) :
    (∑ x : Fin N → Bool, if good x = true then
      (if (jobsOf x).all (fun jb => qLang kQ (padJobToK kQ jb))
        then (1 : ZMod 2) else 0) else 0) =
    (⟨b0, F0⟩ : LaneState cf0.G).closedValue :=
  bridge_hJobs_of_tape_decoder τ D F0 Cterm
    (fun cf b => ∑ e : Fin (numA cf), b (cA cf e)) (fun _ _ _ => True)
    (fun cf b => (Equiv.subtypeUnivEquiv fun _ => trivial).trans (termAssignEquiv (cA cf) b))
    hused good jobsOf hgood (fun x h hm _ hpad => hjobs x h hm hpad)

end ChoiceTapeFraming

section ScheduleAndCompMemStmt

/-! ### 6. Explicit block parameters, schedule package, and `CompMemStmtData` constructor -/

/-- Wrap `exists_explicitLaneSymBlockParams` with `GeometryBridge.wireGeometryAssumptions_proved`.
-/
theorem bridge_exists_explicitParams :
    ComparisonFamily → Nonempty ExplicitLaneSymBlockParams := fun hcf =>
  exists_explicitLaneSymBlockParams
    (GeometryBridge.wireGeometryAssumptions_proved six_site_net) hcf
    (fun _ Dg hD => GeometryBridge.wireGeometryAssumptions_proved (deg4_matrix_net Dg hD))

/-- Rebuild an `ExplicitLaneSymBlockParams` so that `C₀ = Esix.C0_nat`, `C₀' = ED.C0_nat`,
`trie₆ = []`, `trieD = []`, `Rs = Esix.R`, and `Rzs = ED.R` hold definitionally. -/
noncomputable def bridge_normalizeExplicitParams (EB : ExplicitLaneSymBlockParams) :
    ExplicitLaneSymBlockParams :=
  ⟨⟨⟨EB.s₀, EB.kD, (EB.Esix.C0_nat : ℝ), fun a => (EB.Esix.R a).toOuterWireRealization,
      EB.Dg, (EB.H_nat : ℝ), (EB.ED.C0_nat : ℝ), fun a => (EB.ED.R a).toOuterWireRealization,
      EB.hs₀, EB.hkD, Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _,
      by simpa only [← EB.hH'_nat] using EB.hρ⟩,
    EB.Esix.Csym, compileLib (S1Inst.s1Lib EB.Esix.P), [], EB.Esix.R, rfl,
    EB.ED.Csym, compileLib (S1Inst.s1Lib EB.ED.P), [], EB.ED.R, rfl⟩,
   EB.Γ_nat, EB.H_nat, EB.hΓ_pos, rfl, EB.Esix, EB.ED,
   HEq.rfl, HEq.rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma bridge_normalizeExplicitParams_eq (EB : ExplicitLaneSymBlockParams) :
    let EB' := bridge_normalizeExplicitParams EB
    EB'.C₀ = (EB'.Esix.C0_nat : ℝ) ∧ EB'.C₀' = (EB'.ED.C0_nat : ℝ) ∧
    EB'.trie₆ = [] ∧ EB'.trieD = [] ∧
    (∀ a, (EB'.htrie6_eq ▸ EB'.Rs a).toOuterWireRealization.admitted = (EB'.Esix.R a).admitted) ∧
    (∀ a, (EB'.htrieD_eq ▸ EB'.Rzs a).toOuterWireRealization.admitted = (EB'.ED.R a).admitted) :=
  ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

/-- Fixed scalar, power-of-2, and layout obligations of `CompMemStmtData` induced by
`DiagScheduleBounds p M K_sym d_sym`. -/
structure BridgeSchedScalars (p : CompressionBlockParams) (M : ℕ) : Prop where
  hB0_eq : diagSchedB0 M = 2 ^ diagSchedEBeta M
  hR_eq : diagSchedR p M = 2 ^ (diagSchedEBeta M + p.b₀ * diagSchedT p M)
  hu_eq : diagSchedU p M = 2 ^ diagSchedEU p M
  hn : 64 ≤ M / 2
  hw : diagSchedW M = 64 * Nat.clog 2 (M / 2 + 2)
  h4w : 4 * diagSchedW M ≤ M / 2
  hR_pow : isPow2Bool (2 ^ (diagSchedEBeta M + p.b₀ * diagSchedT p M)) = true
  hA_pow : isPow2Bool (diagSchedA M) = true
  hu_pow : isPow2Bool (2 ^ diagSchedEU p M) = true
  hRn : 2 ^ (diagSchedEBeta M + p.b₀ * diagSchedT p M) ≤ M / 2
  hAn : diagSchedA M ≤ M / 2
  hun : 2 ^ diagSchedEU p M ≤ M / 2
  hu16 : 16 ≤ 2 ^ diagSchedEU p M
  hAu : diagSchedA M ≤ 2 ^ diagSchedEU p M / 16
  hL_pos : 1 ≤ diagSchedL p M
  hL_sum : diagSchedEBeta M + p.b₀ * diagSchedT p M + diagSchedEU p M = diagSchedL p M
  hRu : 2 ^ (diagSchedEBeta M + p.b₀ * diagSchedT p M) * 2 ^ diagSchedEU p M =
    2 ^ diagSchedL p M
  hL_eq : diagSchedL p M =
    Nat.clog 2 (2 ^ (diagSchedEBeta M + p.b₀ * diagSchedT p M)) +
      Nat.clog 2 (2 ^ diagSchedEU p M)
  hL_Lfin : diagSchedL p M = (diagSchedEBeta M + diagSchedEU p M) + diagSchedT p M * p.b₀
  hfit : (4 + diagSchedA M) * diagSchedW M +
    4 * diagSchedL p M * 2 ^ diagSchedEU p M *
      (31 + 5 * Compression.bitonicLayerCount (diagSchedL p M)) * diagSchedW M ≤ M / 2
  hw2 : 2 ≤ diagSchedW M

/-- Extract all fixed `CompMemStmtData` scalar obligations from `DiagScheduleBounds`. -/
lemma bridgeSchedScalars_of_bounds {p : CompressionBlockParams} {M K_sym d_sym : ℕ}
    (hs : DiagScheduleBounds p M K_sym d_sym) : BridgeSchedScalars p M := by
  have hR_eq : diagSchedR p M = 2 ^ (diagSchedEBeta M + p.b₀ * diagSchedT p M) := by
    dsimp only [diagSchedR, diagSchedB0]; rw [pow_add]
  have hL_eq : diagSchedL p M =
      Nat.clog 2 (2 ^ (diagSchedEBeta M + p.b₀ * diagSchedT p M)) +
        Nat.clog 2 (2 ^ diagSchedEU p M) := by
    dsimp only [diagSchedL, diagSchedU]; rw [hR_eq]
  have hL_sum : diagSchedEBeta M + p.b₀ * diagSchedT p M + diagSchedEU p M = diagSchedL p M := by
    rw [hL_eq, Nat.clog_pow _ _ (by decide), Nat.clog_pow _ _ (by decide)]
  have hclog : 1 ≤ Nat.clog 2 (M / 2 + 2) := Nat.clog_pos (by decide) (by have := hs.hn64; omega)
  exact ⟨rfl, hR_eq, rfl, hs.hn64, rfl, hs.h4w, hR_eq ▸ hs.hR_pow, hs.hA_pow, hs.hu_pow,
    hR_eq ▸ hs.hRn, hs.hAn, hs.hun, hs.hu16, hs.hAu, hs.hL_pos, hL_sum,
    by rw [← pow_add, hL_sum], hL_eq, by rw [← hL_sum, Nat.mul_comm p.b₀]; omega,
    hs.hfit, by dsimp only [diagSchedW]; omega⟩

lemma bridge_pairedLaneBaseGraph_d_L {n : ℕ} (eBeta eHigh eu w A L : ℕ) (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) :
    (pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).d = 64 ∧
      (pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).L = eHigh :=
  ⟨rfl, rfl⟩

/-- `p := canonBlockParams EB.toLaneSymBlockParams` satisfies `p.C₂ ≤ 2 ^ p.D0`, giving an
asymptotic threshold `M₀` for `DiagScheduleBounds`, `BridgeSchedScalars`, and the
`pairedLaneBaseGraph` degree/lane-bit identities. -/
theorem bridge_schedule_package (EB : ExplicitLaneSymBlockParams) (K_sym d_sym : ℕ) :
    let p := canonBlockParams EB.toLaneSymBlockParams
    0 < p.nu ∧
    p.C₂ ≤ (2 : ℝ) ^ p.D0 ∧
    ∃ M₀ : ℕ, ∀ M ≥ M₀,
      ∃ hs : DiagScheduleBounds p M K_sym d_sym,
        let sc := bridgeSchedScalars_of_bounds hs
        let Lfin := diagSchedEBeta M + diagSchedEU p M
        let t := diagSchedT p M
        BridgeSchedScalars p M ∧
        diagSchedL p M = Lfin + t * p.b₀ ∧
        ∀ C : ModelTransfer.B2Circuit (M / 2),
          let G0 := pairedLaneBaseGraph (diagSchedEBeta M) (p.b₀ * t)
            (diagSchedEU p M) (diagSchedW M) (diagSchedA M) (diagSchedL p M)
            sc.hL_pos sc.hfit C
          G0.d = 64 ∧
          G0.L = t * p.b₀ ∧
          G0.L = t * (p.b₀ - EB.toLaneBlockParams.b₀) + t * EB.toLaneBlockParams.b₀ := by
  intro p
  have hC2 := canonBlockParams_C2_le EB.toLaneSymBlockParams
  have hb0 := canonBlockParams_b0_ge EB.toLaneSymBlockParams
  obtain ⟨M₀, hM₀⟩ := diagSchedule_asymptotic_bounds p hC2 K_sym d_sym
  refine ⟨p.nu_pos, hC2, M₀, fun M hM => ?_⟩
  have hs := hM₀ M hM
  have sc := bridgeSchedScalars_of_bounds hs
  refine ⟨hs, sc, sc.hL_Lfin, fun C => ⟨rfl, Nat.mul_comm _ _, ?_⟩⟩
  change p.b₀ * diagSchedT p M = _
  rw [Nat.mul_comm p.b₀, ← Nat.mul_add, Nat.sub_add_cancel hb0]

/-- Concrete scratch register indices for `rCollectChoices`, distinct from `rZeroReg = 15`,
`rTmpReg = 14`, and `0` (for `rVal`). -/
def bridgeRegIdx : Fin 16 := 1
def bridgeRegBound : Fin 16 := 2
def bridgeRegAddr : Fin 16 := 3
def bridgeRegVal : Fin 16 := 4
def bridgeRegOne : Fin 16 := 5

/-- Shorthand for `p.b₀ * diagSchedT p M` (reducible to its definition). -/
noncomputable abbrev bridgeEHigh (p : CompressionBlockParams) (M : ℕ) : ℕ :=
  p.b₀ * diagSchedT p M

/-- Shorthand for the wrapped `RStmt` used in `mkCompMemStmtData_of_sched`. -/
noncomputable abbrev bridgeWrappedProg (w N base : ℕ) (ms : MemStmt) : RStmt :=
  diagProgWrapper
    (.seq (rCollectChoices N base bridgeRegIdx bridgeRegBound bridgeRegAddr bridgeRegVal
        bridgeRegOne)
      (.seq (compileMemStmt w ms) rAccept))

/-- Construct `CompMemStmtData M C` from `DiagScheduleBounds p M K_sym d_sym` and only the
dynamic compiled-program fields, using registers `1, 2, 3, 4, 5`. -/
noncomputable def mkCompMemStmtData_of_sched (p : CompressionBlockParams) (M K_sym d_sym : ℕ)
    (hs : DiagScheduleBounds p M K_sym d_sym) (C : ModelTransfer.B2Circuit (M / 2))
    (N base : ℕ) (ms : MemStmt)
    (Dc : Fin (2 ^ (diagSchedEBeta M + bridgeEHigh p M) * diagSchedA M) → ℕ)
    (good : (Fin N → Bool) → Bool) (jobsOf : (Fin N → Bool) → List (List Bool))
    (hDc : ∀ a, Dc a < 2 ^ diagSchedW M) (hms_lt : ms.AllSlotsLt (2 ^ diagSchedW M))
    (hN : N < 2 ^ diagSchedW M) (hBase : base + N < 2 ^ diagSchedW M)
    (hsteps : 48 + 42 * N ≤ ramSeqNumSteps (2 ^ (diagSchedEBeta M + bridgeEHigh p M))
      (diagSchedA M) (2 ^ diagSchedEU p M))
    (hprog : ProgramLoaded (2 ^ (diagSchedEBeta M + bridgeEHigh p M)) (diagSchedA M) 0
      (fun a => if h : a < 2 ^ (diagSchedEBeta M + bridgeEHigh p M) * diagSchedA M
        then Dc ⟨a, h⟩ else 0)
      (compileRStmt 0 (bridgeWrappedProg (diagSchedW M) N base ms)))
    (hw_pc : 5 * (bridgeWrappedProg (diagSchedW M) N base ms).instrCount < 2 ^ diagSchedW M)
    (hGood : ∀ b, good b = true →
      ∃ wm' om' rem',
        evalMemStmt (diagSchedW M) (2 ^ (diagSchedEBeta M + bridgeEHigh p M)) (diagSchedA M)
          (2 ^ diagSchedEU p M)
          (fun a => if h : a < 2 ^ (diagSchedEBeta M + bridgeEHigh p M) * diagSchedA M
            then Dc ⟨a, h⟩ else 0) ms
          (fun a => if h : base ≤ a ∧ a < base + N then
            if b ⟨a - base, by omega⟩ then 1 else 0 else 0)
          (fun _ => 0) (ramSeqNumSteps (2 ^ (diagSchedEBeta M + bridgeEHigh p M))
            (diagSchedA M) (2 ^ diagSchedEU p M) - (48 + 42 * N)) = some (wm', om', rem') ∧
        6 ≤ rem' ∧
        (∀ jb ∈ jobsOf b, jb.length ≤ natRoot200 M ∧ jb.length < 2 ^ diagSchedW M ∧
          1 + diagSchedW M + jb.length ≤ (2 ^ diagSchedEU p M / 16) / 2) ∧
        ((jobsOf b |>.map (fun jb => 1 + diagSchedW M + jb.length)).sum +
            (2 ^ diagSchedEU p M / 16) / 2 <
            2 ^ (diagSchedEBeta M + bridgeEHigh p M) *
              (2 ^ diagSchedEU p M / 16 - (2 ^ diagSchedEU p M / 16) / 2) ∨ jobsOf b = []) ∧
        (∀ i : Fin (2 ^ (diagSchedEBeta M + bridgeEHigh p M)), ∀ j < 2 ^ diagSchedEU p M / 16,
          om' (i.val + 2 ^ (diagSchedEBeta M + bridgeEHigh p M) * j) =
            if (packJobs (diagSchedW M) (2 ^ diagSchedEU p M / 16) (jobsOf b)).2.2 i.val j
              then 1 else 0))
    (hBad : ∀ b, ¬ good b = true → ∀ (m : SeqMachine) (r : ℕ),
      m.padded = false → m.halted = none → m.regs rZeroReg = 0 →
      m.pc = 10 + 5 * (rCollectChoices N base bridgeRegIdx bridgeRegBound bridgeRegAddr
        bridgeRegVal bridgeRegOne).instrCount →
      m.workMem = (fun a => if h : base ≤ a ∧ a < base + N then
        if b ⟨a - base, by omega⟩ then 1 else 0 else 0) →
      m.outMem = (fun _ => 0) →
      evalRStmt (diagSchedW M) (2 ^ (diagSchedEBeta M + bridgeEHigh p M)) (diagSchedA M)
        (2 ^ diagSchedEU p M)
        (fun a => if h : a < 2 ^ (diagSchedEBeta M + bridgeEHigh p M) * diagSchedA M
          then Dc ⟨a, h⟩ else 0)
        (fun _ => false) (compileMemStmt (diagSchedW M) ms) m r
        (ramSeqNumSteps (2 ^ (diagSchedEBeta M + bridgeEHigh p M))
          (diagSchedA M) (2 ^ diagSchedEU p M) - (48 + 42 * N)) = none)
    (hJobs : (∑ b : Fin N → Bool, if good b = true then
        (if (jobsOf b).all (fun jb => qLang (natRoot200 M) (padJobToK (natRoot200 M) jb))
          then (1 : ZMod 2) else 0) else 0) =
      (⟨pairedInitWidths (diagSchedEBeta M) (bridgeEHigh p M) (diagSchedEU p M)
          (diagSchedW M) (diagSchedA M) (diagSchedL p M) hs.hL_pos hs.hfit C,
        pairedInitFactors M (diagSchedW M) (diagSchedEBeta M) (bridgeEHigh p M)
          (diagSchedEU p M) (diagSchedA M) (diagSchedL p M) hs.hL_pos
          (bridgeSchedScalars_of_bounds hs).hRu hs.hfit C Dc⟩ :
        LaneState (pairedLaneBaseGraph (diagSchedEBeta M) (bridgeEHigh p M)
          (diagSchedEU p M) (diagSchedW M) (diagSchedA M) (diagSchedL p M)
          hs.hL_pos hs.hfit C)).closedValue) : CompMemStmtData M C :=
  let sc := bridgeSchedScalars_of_bounds hs
  ⟨diagSchedW M, diagSchedEBeta M, bridgeEHigh p M, diagSchedEU p M, diagSchedA M, diagSchedL p M,
    N, base, bridgeRegIdx, bridgeRegBound, bridgeRegAddr, bridgeRegVal, bridgeRegOne, ms, Dc, good,
    jobsOf, sc.hn, sc.hw, sc.h4w, sc.hR_pow, sc.hA_pow, sc.hu_pow, sc.hRn, sc.hAn, sc.hun, sc.hu16,
    sc.hAu, sc.hL_pos, sc.hRu, sc.hL_eq, sc.hfit, hDc, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, hms_lt, sc.hw2, hN, hBase, hsteps, hprog, hw_pc,
    hGood, hBad, hJobs⟩

/-- `canonWChain_compression` instantiated with `EB : ExplicitLaneSymBlockParams` and `initLib`
(`19` circuits, `initLibMaxWires`, equality checker at index `2`). -/
theorem bridge_canonWChain_lib_bounds (EB : ExplicitLaneSymBlockParams) :
    LibTrieOK (EB.toLaneSymBlockParams.combLibOf initLib) [] ∧
    (EB.toLaneSymBlockParams.combLibOf initLib).length ≤
      19 + EB.toLaneSymBlockParams.libLenAdded ∧
    ((EB.toLaneSymBlockParams.combLibOf initLib).map fun c => c.gates.length).sum ≤
      (initLib.map fun c => c.gates.length).sum + EB.toLaneSymBlockParams.libGatesAdded ∧
    ∀ c ∈ EB.toLaneSymBlockParams.combLibOf initLib,
      c.numIn + c.gates.length ≤ max initLibMaxWires EB.toLaneSymBlockParams.libWiresConst := by
  let B := EB.toLaneSymBlockParams
  refine ⟨B.combLibOf_libTrieOK initLib_trieOK, ?_,
    combLib_gates_le initLib B.lib₆ B.libD B.lib₆_gates_le B.libD_gates_le,
    combLib_wires_le initLib B.lib₆ B.libD initLib_wires_le B.lib₆_wires_le B.libD_wires_le⟩
  exact initLib_length ▸ combLib_length_le initLib B.lib₆ B.libD B.lib₆_len_le B.libD_len_le

end ScheduleAndCompMemStmt

end Superlinear.CompressionBridge
