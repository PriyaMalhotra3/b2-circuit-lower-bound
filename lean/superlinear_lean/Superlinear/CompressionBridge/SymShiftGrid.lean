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
# Shift-Register Alignment Grid Gadget (`compression.md §§1, 8`)

Fixed-library strided constraints (`gridLib`, `gridCons`) enforcing a shift-register alignment
grid over `R` blocks of `S` cells followed by `smax` padding cells, together with the canonical
grid assignment `gridFill` and its closed-form shifted `val`/`mark` lemmas.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

/-! ## Parameters and Bit Helpers -/

/-- Layout and fixed-library parameters for the shift-register alignment grid. -/
structure GridParams where
  srcOff : ℕ
  srcLen : ℕ
  R : ℕ
  S : ℕ
  gOff : ℕ
  shOff : ℕ
  shStr : ℕ
  sb : ℕ
  smax : ℕ
  deriving DecidableEq

/-- Number of bits per grid cell: `val` (0), `mark` (1), `flag` (2), and `sb` shift-counter bits. -/
def GridParams.cs (P : GridParams) : ℕ := P.sb + 3

/-- Total bit length of the grid region `[P.gOff, P.gOff + P.size)`. -/
def GridParams.size (P : GridParams) : ℕ := (P.R * P.S + P.smax) * P.cs

/-- Block `b`'s shift amount decoded in little-endian from `P.sb` wires at `P.shOff + b * P.shStr`.
-/
def GridParams.sh (P : GridParams) (w : List Bool) (b : ℕ) : ℕ :=
  bitsVal w (P.shOff + b * P.shStr) P.sb

lemma GridParams.cs_pos (P : GridParams) : 0 < P.cs := by
  simp [GridParams.cs]

lemma GridParams.three_le_cs (P : GridParams) : 3 ≤ P.cs := by
  simp [GridParams.cs]

/-- Little-endian natural number encoded by `f : Fin n → Bool`. -/
def bitsNat (n : ℕ) (f : Fin n → Bool) : ℕ :=
  ∑ t : Fin n, if f t then 2 ^ t.1 else 0

private lemma bitsNat_zero {n : ℕ} (hn : n = 0) (f : Fin n → Bool) : bitsNat n f = 0 := by
  subst hn
  simp [bitsNat]

private lemma bitsNat_congr {n : ℕ} {f₁ f₂ : Fin n → Bool} (h : ∀ t : Fin n, f₁ t = f₂ t) :
    bitsNat n f₁ = bitsNat n f₂ := by
  congr 1
  funext t
  exact h t

private lemma bitsNat_eq_bitsVal (w : List Bool) (off n : ℕ) (f : Fin n → Bool)
    (h : ∀ t : Fin n, f t = w.getD (off + t.1) false) :
    bitsNat n f = bitsVal w off n := by
  have hcongr : bitsNat n f = ∑ t : Fin n, if w.getD (off + t.1) false then 2 ^ t.1 else 0 :=
    Finset.sum_congr rfl fun t _ => by rw [h t]
  rw [hcongr, Fin.sum_univ_eq_sum_range (fun i => if w.getD (off + i) false then 2 ^ i else 0)]
  rfl

private lemma bitsNat_eq_of_testBit {n x : ℕ} {f : Fin n → Bool} (hx : x < 2 ^ n)
    (h : ∀ t : Fin n, f t = x.testBit t.1) : bitsNat n f = x := by
  let w : List Bool := List.ofFn (fun t : Fin n => x.testBit t.1)
  have hw : ∀ t : Fin n, f t = w.getD (0 + t.1) false := by
    intro t
    have ht : t.1 < n := t.isLt
    simp only [w, Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos ht,
      Option.getD_some]
    exact h t
  rw [bitsNat_eq_bitsVal w 0 n f hw]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_bitsVal]
  by_cases hi : i < n
  · simp only [decide_eq_true hi, Bool.true_and, w, Nat.zero_add, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, dif_pos hi, Option.getD_some]
  · have hpow : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [decide_eq_false hi, Bool.false_and, Nat.testBit_lt_two_pow (lt_of_lt_of_le hx hpow)]

/-! ## Fixed Check-Function Library and Constraints -/

/-- `1`-bit constraint requiring wire `off + r * stride` to be `true`. -/
def bitTrueFCon (count off stride : ℕ) : FCon where
  n := 1
  f x := x 0
  count := count
  off _ := off
  stride _ := stride
  tag := 0

/-- `1`-bit constraint requiring wire `off + r * stride` to be `false`. -/
def bitFalseFCon (count off stride : ℕ) : FCon where
  n := 1
  f x := !(x 0)
  count := count
  off _ := off
  stride _ := stride
  tag := 1

/-- `2`-bit equality constraint between wires `off₀ + r * stride₀` and `off₁ + r * stride₁`. -/
def bitsEq2FCon (count off₀ stride₀ off₁ stride₁ : ℕ) : FCon where
  n := 2
  f x := x 0 == x 1
  count := count
  off j := if j.1 = 0 then off₀ else off₁
  stride j := if j.1 = 0 then stride₀ else stride₁
  tag := 2

/-- Source-prefix check: `val = src` and `mark = false`. -/
def srcPrefixFn (x : Fin 3 → Bool) : Bool :=
  (x 0 == x 2) && !(x 1)

/-- Source-mark check: `val = false` and `mark = true`. -/
def srcMarkFn (x : Fin 2 → Bool) : Bool :=
  !(x 0) && x 1

/-- Source-tail check: `val = false` and `mark = false`. -/
def srcTailFn (x : Fin 2 → Bool) : Bool :=
  !(x 0) && !(x 1)

/-- Shift-copy check for candidate shift `c`: `sc ≠ c` or `(val, mark)` match. -/
def shiftCopyFn (sb c : ℕ) (x : Fin (sb + 4) → Bool) : Bool :=
  let scVal := bitsNat sb (fun t => x ⟨4 + t.1, by omega⟩)
  decide (scVal ≠ c) || ((x 0 == x 2) && (x 1 == x 3))

/-- Shift-counter column-0 seed check for `0 < sb`. -/
def scSeedFn (sb : ℕ) (x : Fin (2 * sb) → Bool) : Bool :=
  decide (∀ t : Fin sb, x ⟨t.1, by omega⟩ = x ⟨sb + t.1, by omega⟩)

/-- Shift-counter row-propagation check for `0 < sb`. -/
def scPropFn (sb : ℕ) (x : Fin (2 * sb + 1) → Bool) : Bool :=
  x 0 || decide (∀ t : Fin sb, x ⟨1 + t.1, by omega⟩ = x ⟨1 + sb + t.1, by omega⟩)

/-- Shift-counter zeroing check on block `R - 1` and padding for `0 < sb`. -/
def scZeroFn (sb : ℕ) (x : Fin sb → Bool) : Bool :=
  decide (∀ t : Fin sb, x t = false)

/-- Base check-function library (tags `0 .. smax + 6`). -/
def gridBaseLib (sb smax : ℕ) : FLib :=
  [ ⟨1, fun x => x 0⟩
  , ⟨1, fun x => !(x 0)⟩
  , ⟨2, fun x => x 0 == x 1⟩
  , ⟨3, srcPrefixFn⟩
  , ⟨2, srcMarkFn⟩
  , ⟨2, srcTailFn⟩
  ] ++ (List.range (smax + 1)).map (fun c => ⟨sb + 4, shiftCopyFn sb c⟩)

/-- Shift-counter check-function library (empty when `sb = 0`). -/
def gridScLib (sb : ℕ) : FLib :=
  if 0 < sb then
    [ ⟨2 * sb, scSeedFn sb⟩
    , ⟨2 * sb + 1, scPropFn sb⟩
    , ⟨sb, scZeroFn sb⟩
    ]
  else []

/-- Fixed check-function library for the shift-register alignment grid. -/
def gridLib (sb smax : ℕ) : FLib :=
  gridBaseLib sb smax ++ gridScLib sb

/-- Upper bound on `(gridCons P).length`, depending only on `smax`. -/
def gridNumOps (smax : ℕ) : ℕ := smax + 11

/-- Source-prefix constraint (`k < min srcLen (S + smax)`). -/
def srcPrefixFCon (P : GridParams) : FCon where
  n := 3
  f := srcPrefixFn
  count := min P.srcLen (P.S + P.smax)
  off j :=
    if j.1 = 0 then P.gOff + (P.R - 1) * P.S * P.cs
    else if j.1 = 1 then P.gOff + (P.R - 1) * P.S * P.cs + 1
    else P.srcOff
  stride j := if j.1 < 2 then P.cs else 1
  tag := 3

/-- Source-mark constraint (`k = srcLen`, active when `srcLen < S + smax`). -/
def srcMarkFCon (P : GridParams) : FCon where
  n := 2
  f := srcMarkFn
  count := if P.srcLen < P.S + P.smax then 1 else 0
  off j := P.gOff + ((P.R - 1) * P.S + P.srcLen) * P.cs + j.1
  stride _ := 0
  tag := 4

/-- Source-tail constraint (`srcLen + 1 ≤ k < S + smax`). -/
def srcTailFCon (P : GridParams) : FCon where
  n := 2
  f := srcTailFn
  count := (P.S + P.smax) - (P.srcLen + 1)
  off j := P.gOff + ((P.R - 1) * P.S + (P.srcLen + 1)) * P.cs + j.1
  stride _ := P.cs
  tag := 5

/-- Shift-copy constraint for candidate shift `c ≤ smax` across `m < (R - 1) * S`. -/
def shiftCopyFCon (P : GridParams) (c : ℕ) : FCon where
  n := P.sb + 4
  f := shiftCopyFn P.sb c
  count := (P.R - 1) * P.S
  off j :=
    if j.1 = 0 then P.gOff
    else if j.1 = 1 then P.gOff + 1
    else if j.1 = 2 then P.gOff + (P.S + c) * P.cs
    else if j.1 = 3 then P.gOff + (P.S + c) * P.cs + 1
    else P.gOff + 3 + (j.1 - 4)
  stride _ := P.cs
  tag := 6 + c

/-- Column-0 shift-counter seed constraint (`b < R - 1`, active when `0 < sb` and `0 < S`). -/
def scSeedFCon (P : GridParams) : FCon where
  n := 2 * P.sb
  f := scSeedFn P.sb
  count := if 0 < P.S then P.R - 1 else 0
  off j := if j.1 < P.sb then P.gOff + 3 + j.1 else P.shOff + (j.1 - P.sb)
  stride j := if j.1 < P.sb then P.S * P.cs else P.shStr
  tag := 0

/-- Row-wise shift-counter propagation constraint (`m < (R - 1) * S`). -/
def scPropFCon (P : GridParams) : FCon where
  n := 2 * P.sb + 1
  f := scPropFn P.sb
  count := (P.R - 1) * P.S
  off j :=
    if j.1 = 0 then P.gOff + P.cs + 2
    else if j.1 < 1 + P.sb then P.gOff + 3 + (j.1 - 1)
    else P.gOff + P.cs + 3 + (j.1 - (1 + P.sb))
  stride _ := P.cs
  tag := 1

/-- Shift-counter zeroing constraint on block `R - 1` and padding (`k < S + smax`). -/
def scZeroFCon (P : GridParams) : FCon where
  n := P.sb
  f := scZeroFn P.sb
  count := P.S + P.smax
  off j := P.gOff + (P.R - 1) * P.S * P.cs + 3 + j.1
  stride _ := P.cs
  tag := 2

/-- Unfiltered base constraints (flags, source seeds, shift copies). -/
def gridBaseCons (P : GridParams) : List FCon :=
  [ bitTrueFCon (if 0 < P.S then 1 else 0) (P.gOff + 2) 0
  , bitFalseFCon (P.S - 1) (P.gOff + P.cs + 2) P.cs
  , bitsEq2FCon ((P.R - 1) * P.S) (P.gOff + 2) P.cs (P.gOff + P.S * P.cs + 2) P.cs
  , bitFalseFCon P.smax (P.gOff + P.R * P.S * P.cs + 2) P.cs
  , srcPrefixFCon P
  , srcMarkFCon P
  , srcTailFCon P
  ] ++ (List.range (P.smax + 1)).map (shiftCopyFCon P)

/-- Unfiltered shift-counter constraints (empty when `P.sb = 0`). -/
def gridScCons (P : GridParams) : List FCon :=
  if 0 < P.sb then [scSeedFCon P, scPropFCon P, scZeroFCon P] else []

/-- Unfiltered full constraint list before dropping empty-count entries. -/
def gridRawCons (P : GridParams) : List FCon :=
  gridBaseCons P ++ (gridScCons P).map (FCon.shiftTag (gridBaseLib P.sb P.smax).length)

/-- Constraints for the shift-register alignment grid (`count = 0` entries omitted). -/
def gridCons (P : GridParams) : List FCon :=
  (gridRawCons P).filter (fun C => decide (0 < C.count))

/-! ## Library Tagging, Positivity, Length, and In-Bounds -/

lemma gridLib_pos (sb smax : ℕ) : ∀ p ∈ gridLib sb smax, 0 < p.1 := by
  intro p hp
  unfold gridLib gridBaseLib gridScLib at hp
  rcases List.mem_append.mp hp with hp | hp
  · rcases List.mem_append.mp hp with hp | hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hp
      simp
  · by_cases hsb : 0 < sb
    · simp only [hsb, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> dsimp only <;> omega
    · simp [hsb] at hp

private lemma gridBaseCons_tagged (P : GridParams) :
    FCons.Tagged (gridBaseLib P.sb P.smax) (gridBaseCons P) := by
  intro C hC
  unfold gridBaseCons at hC
  rcases List.mem_append.mp hC with hC | hC
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [gridBaseLib, bitTrueFCon, bitFalseFCon, bitsEq2FCon,
        srcPrefixFCon, srcMarkFCon, srcTailFCon]
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hC
    rw [List.mem_range] at hc
    refine ⟨by simp [shiftCopyFCon], ?_⟩
    simp only [shiftCopyFCon, gridBaseLib]
    rw [List.getElem?_append_right (by simp)]
    simp [hc]

private lemma gridScCons_tagged (P : GridParams) :
    FCons.Tagged (gridScLib P.sb) (gridScCons P) := by
  intro C hC
  by_cases hsb : 0 < P.sb
  · simp only [gridScCons, hsb, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl <;>
      refine ⟨by dsimp only [scSeedFCon, scPropFCon, scZeroFCon]; omega, ?_⟩ <;>
      simp [gridScLib, hsb, scSeedFCon, scPropFCon, scZeroFCon]
  · simp [gridScCons, hsb] at hC

lemma gridCons_tagged (P : GridParams) :
    FCons.Tagged (gridLib P.sb P.smax) (gridCons P) := by
  have hraw : FCons.Tagged (gridLib P.sb P.smax) (gridRawCons P) :=
    FCons.tagged_append (FCons.tagged_append_left _ (gridBaseCons_tagged P))
      (FCons.tagged_shift _ (gridScCons_tagged P))
  intro C hC
  exact hraw C (List.mem_filter.mp hC).1

lemma gridCons_length (P : GridParams) : (gridCons P).length ≤ gridNumOps P.smax := by
  have hfilt : (gridCons P).length ≤ (gridRawCons P).length :=
    List.length_filter_le _ _
  have hsc : (gridScCons P).length ≤ 3 := by
    by_cases hsb : 0 < P.sb <;> simp [gridScCons, hsb]
  have hbase : (gridBaseCons P).length = P.smax + 8 := by
    simp [gridBaseCons]
  have hraw : (gridRawCons P).length ≤ P.smax + 11 := by
    unfold gridRawCons
    rw [List.length_append, List.length_map, hbase]
    omega
  exact le_trans hfilt hraw

private lemma cellBit_lt_size (P : GridParams) {m c : ℕ}
    (hm : m < P.R * P.S + P.smax) (hc : c < P.cs) :
    m * P.cs + c < P.size := by
  have h1 : m * P.cs + c < (m + 1) * P.cs := by
    rw [Nat.add_one_mul]
    omega
  exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right P.cs hm)

private lemma cs_le_size {P : GridParams} (h : 0 < P.R * P.S + P.smax) :
    P.cs ≤ P.size := by
  simpa [GridParams.size] using Nat.le_mul_of_pos_left P.cs h

private lemma inBounds_of_pos {n : ℕ} {f : (Fin n → Bool) → Bool} {count : ℕ}
    {off stride : Fin n → ℕ} {tag N : ℕ} (hpos : 0 < count)
    (hstr : ∀ j, stride j ≤ N) (hlt : ∀ j, ∀ r < count, off j + r * stride j < N) :
    FCon.InBounds ⟨n, f, count, off, stride, tag⟩ N := by
  intro j
  have h0 := hlt j 0 hpos
  simp only [Nat.zero_mul, Nat.add_zero] at h0
  exact ⟨Nat.le_of_lt h0, hstr j, hlt j⟩

private lemma gridBaseCons_inBounds (P : GridParams) (N : ℕ) (hR : 1 ≤ P.R)
    (hg : P.gOff + P.size ≤ N) (hsrc : P.srcOff + P.srcLen ≤ N) :
    ∀ C ∈ gridBaseCons P, 0 < C.count → C.InBounds N := by
  intro C hC hpos
  have hcs := P.three_le_cs
  have hR_split : (P.R - 1) * P.S + P.S = P.R * P.S := by
    have h1 : P.R - 1 + 1 = P.R := by omega
    conv_rhs => rw [← h1, Nat.add_one_mul]
  unfold gridBaseCons at hC
  rcases List.mem_append.mp hC with hC | hC
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp only [bitTrueFCon] at hpos ⊢
      have hS : 0 < P.S := by
        by_contra h0
        simp [h0] at hpos
      have hm0 : 0 < P.R * P.S + P.smax :=
        Nat.lt_of_lt_of_le (Nat.mul_pos hR hS) (Nat.le_add_right _ _)
      refine inBounds_of_pos hpos (fun _ => Nat.zero_le N) fun _ _ _ => ?_
      have hcell := cellBit_lt_size P hm0 (by omega : 2 < P.cs)
      omega
    · dsimp only [bitFalseFCon] at hpos ⊢
      have hm0 : 0 < P.R * P.S + P.smax :=
        Nat.lt_of_lt_of_le (Nat.mul_pos hR (by omega : 0 < P.S)) (Nat.le_add_right _ _)
      refine inBounds_of_pos hpos (fun _ => le_trans (cs_le_size hm0) (by omega)) fun _ r hr => ?_
      have hS_le : P.S ≤ P.R * P.S := Nat.le_mul_of_pos_left P.S hR
      have hcell := cellBit_lt_size P (m := 1 + r) (c := 2) (by omega) (by omega)
      have hre : P.gOff + P.cs + 2 + r * P.cs = P.gOff + ((1 + r) * P.cs + 2) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hre]
      omega
    · dsimp only [bitsEq2FCon] at hpos ⊢
      have hR2 : 2 ≤ P.R := by
        by_contra hlt
        have : P.R - 1 = 0 := by omega
        simp [this] at hpos
      have hS1 : 1 ≤ P.S := by
        by_contra hlt
        have : P.S = 0 := by omega
        simp [this] at hpos
      have hm0 : 0 < P.R * P.S + P.smax :=
        Nat.lt_of_lt_of_le (Nat.mul_pos hR hS1) (Nat.le_add_right _ _)
      refine inBounds_of_pos hpos
        (fun _ => by split_ifs <;> exact le_trans (cs_le_size hm0) (by omega))
        fun j r hr => ?_
      by_cases hj : j.1 = 0
      · simp only [hj, ↓reduceIte]
        have hm : r < P.R * P.S + P.smax := by
          have : (P.R - 1) * P.S ≤ P.R * P.S := Nat.mul_le_mul_right P.S (by omega)
          omega
        have hcell := cellBit_lt_size P hm (by omega : 2 < P.cs)
        omega
      · simp only [hj, ↓reduceIte]
        have hm : r + P.S < P.R * P.S + P.smax := by omega
        have hcell := cellBit_lt_size P hm (by omega : 2 < P.cs)
        have hre : P.gOff + P.S * P.cs + 2 + r * P.cs = P.gOff + ((r + P.S) * P.cs + 2) := by
          rw [Nat.add_mul]; omega
        rw [hre]
        omega
    · dsimp only [bitFalseFCon] at hpos ⊢
      have hm0 : 0 < P.R * P.S + P.smax := by omega
      refine inBounds_of_pos hpos (fun _ => le_trans (cs_le_size hm0) (by omega)) fun _ r hr => ?_
      have hcell := cellBit_lt_size P (m := P.R * P.S + r) (c := 2) (by omega) (by omega)
      have hre : P.gOff + P.R * P.S * P.cs + 2 + r * P.cs =
          P.gOff + ((P.R * P.S + r) * P.cs + 2) := by
        rw [Nat.add_mul]; omega
      rw [hre]
      omega
    · dsimp only [srcPrefixFCon] at hpos ⊢
      have hlen : 0 < P.srcLen := lt_of_lt_of_le hpos (min_le_left _ _)
      have hsum : 0 < P.S + P.smax := lt_of_lt_of_le hpos (min_le_right _ _)
      have hm0 : 0 < P.R * P.S + P.smax := by
        rcases Nat.eq_zero_or_pos P.S with hS | hS
        · omega
        · exact Nat.lt_of_lt_of_le (Nat.mul_pos hR hS) (Nat.le_add_right _ _)
      refine inBounds_of_pos hpos (fun j => ?_) fun j r hr => ?_
      · split_ifs
        · exact le_trans (cs_le_size hm0) (by omega)
        · omega
      · have hr1 : r < P.srcLen := lt_of_lt_of_le hr (min_le_left _ _)
        have hr2 : r < P.S + P.smax := lt_of_lt_of_le hr (min_le_right _ _)
        have hm : (P.R - 1) * P.S + r < P.R * P.S + P.smax := by omega
        by_cases hj0 : j.1 = 0
        · rw [if_pos hj0, if_pos (by omega : j.1 < 2)]
          have hcell := cellBit_lt_size P hm (by omega : 0 < P.cs)
          have hre : P.gOff + (P.R - 1) * P.S * P.cs + r * P.cs =
              P.gOff + (((P.R - 1) * P.S + r) * P.cs + 0) := by
            conv_rhs => rw [Nat.add_mul]
            omega
          rw [hre]
          omega
        · by_cases hj1 : j.1 = 1
          · rw [if_neg hj0, if_pos hj1, if_pos (by omega : j.1 < 2)]
            have hcell := cellBit_lt_size P hm (by omega : 1 < P.cs)
            have hre : P.gOff + (P.R - 1) * P.S * P.cs + 1 + r * P.cs =
                P.gOff + (((P.R - 1) * P.S + r) * P.cs + 1) := by
              conv_rhs => rw [Nat.add_mul]
              omega
            rw [hre]
            omega
          · rw [if_neg hj0, if_neg hj1, if_neg (by omega : ¬ j.1 < 2)]
            omega
    · dsimp only [srcMarkFCon] at hpos ⊢
      have hlt : P.srcLen < P.S + P.smax := by
        by_contra hge
        simp [hge] at hpos
      refine inBounds_of_pos hpos (fun _ => Nat.zero_le N) fun j _ _ => ?_
      have hm : (P.R - 1) * P.S + P.srcLen < P.R * P.S + P.smax := by omega
      have hcell := cellBit_lt_size P hm (by omega : j.1 < P.cs)
      omega
    · dsimp only [srcTailFCon] at hpos ⊢
      have hsum : 0 < P.S + P.smax := by omega
      have hm0 : 0 < P.R * P.S + P.smax := by
        rcases Nat.eq_zero_or_pos P.S with hS | hS
        · omega
        · exact Nat.lt_of_lt_of_le (Nat.mul_pos hR hS) (Nat.le_add_right _ _)
      refine inBounds_of_pos hpos (fun _ => le_trans (cs_le_size hm0) (by omega)) fun j r hr => ?_
      have hm : (P.R - 1) * P.S + (P.srcLen + 1) + r < P.R * P.S + P.smax := by omega
      have hcell := cellBit_lt_size P hm (by omega : j.1 < P.cs)
      have hre : P.gOff + ((P.R - 1) * P.S + (P.srcLen + 1)) * P.cs + j.1 + r * P.cs =
          P.gOff + (((P.R - 1) * P.S + (P.srcLen + 1) + r) * P.cs + j.1) := by
        conv_rhs => rw [Nat.add_mul]
        omega
      rw [hre]
      omega
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hC
    rw [List.mem_range] at hc
    dsimp only [shiftCopyFCon] at hpos ⊢
    have hR2 : 2 ≤ P.R := by
      by_contra hlt
      have : P.R - 1 = 0 := by omega
      simp [this] at hpos
    have hS1 : 1 ≤ P.S := by
      by_contra hlt
      have : P.S = 0 := by omega
      simp [this] at hpos
    have hm0 : 0 < P.R * P.S + P.smax :=
      Nat.lt_of_lt_of_le (Nat.mul_pos hR hS1) (Nat.le_add_right _ _)
    refine inBounds_of_pos hpos (fun _ => le_trans (cs_le_size hm0) (by omega)) fun j r hr => ?_
    have hm1 : r < P.R * P.S + P.smax := by
      have : (P.R - 1) * P.S ≤ P.R * P.S := Nat.mul_le_mul_right P.S (by omega)
      omega
    have hm2 : r + (P.S + c) < P.R * P.S + P.smax := by omega
    by_cases hj0 : j.1 = 0
    · rw [if_pos hj0]
      have hcell := cellBit_lt_size P hm1 (by omega : 0 < P.cs)
      omega
    · by_cases hj1 : j.1 = 1
      · rw [if_neg hj0, if_pos hj1]
        have hcell := cellBit_lt_size P hm1 (by omega : 1 < P.cs)
        omega
      · by_cases hj2 : j.1 = 2
        · rw [if_neg hj0, if_neg hj1, if_pos hj2]
          have hcell := cellBit_lt_size P hm2 (by omega : 0 < P.cs)
          have hre : P.gOff + (P.S + c) * P.cs + r * P.cs =
              P.gOff + ((r + (P.S + c)) * P.cs + 0) := by
            conv_rhs => rw [Nat.add_mul]
            omega
          rw [hre]
          omega
        · by_cases hj3 : j.1 = 3
          · rw [if_neg hj0, if_neg hj1, if_neg hj2, if_pos hj3]
            have hcell := cellBit_lt_size P hm2 (by omega : 1 < P.cs)
            have hre : P.gOff + (P.S + c) * P.cs + 1 + r * P.cs =
                P.gOff + ((r + (P.S + c)) * P.cs + 1) := by
              conv_rhs => rw [Nat.add_mul]
              omega
            rw [hre]
            omega
          · rw [if_neg hj0, if_neg hj1, if_neg hj2, if_neg hj3]
            have hjc : 3 + (j.1 - 4) < P.cs := by
              have : j.1 < P.sb + 4 := j.isLt
              simp only [GridParams.cs]
              omega
            have hcell := cellBit_lt_size P hm1 hjc
            omega

private lemma gridScCons_inBounds (P : GridParams) (N : ℕ) (hR : 1 ≤ P.R)
    (hg : P.gOff + P.size ≤ N) (hsh : P.shOff + P.R * P.shStr + P.sb ≤ N) :
    ∀ C ∈ gridScCons P, 0 < C.count → C.InBounds N := by
  intro C hC hpos
  by_cases hsb : 0 < P.sb
  · simp only [gridScCons, hsb, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hC
    have hR_split : (P.R - 1) * P.S + P.S = P.R * P.S := by
      have h1 : P.R - 1 + 1 = P.R := by omega
      conv_rhs => rw [← h1, Nat.add_one_mul]
    rcases hC with rfl | rfl | rfl
    · dsimp only [scSeedFCon] at hpos ⊢
      have hS : 0 < P.S := by
        by_contra h0
        simp [h0] at hpos
      have hR2 : 2 ≤ P.R := by
        by_contra hlt
        have : P.R - 1 = 0 := by omega
        simp [this] at hpos
      have hm0 : 0 < P.R * P.S + P.smax :=
        Nat.lt_of_lt_of_le (Nat.mul_pos hR hS) (Nat.le_add_right _ _)
      refine inBounds_of_pos hpos (fun j => ?_) fun j r hr => ?_
      · split_ifs
        · have hScs : P.S * P.cs ≤ P.size := by
            have h1 : P.S * P.cs ≤ P.R * P.S * P.cs :=
              Nat.mul_le_mul_right P.cs (Nat.le_mul_of_pos_left P.S hR)
            have h2 : P.R * P.S * P.cs ≤ P.size :=
              Nat.mul_le_mul_right P.cs (Nat.le_add_right _ _)
            omega
          omega
        · have hStr : P.shStr ≤ P.R * P.shStr := Nat.le_mul_of_pos_left P.shStr hR
          omega
      · have hrR : r < P.R - 1 := by
          simpa [hS] using hr
        by_cases hj : j.1 < P.sb
        · simp only [hj, ↓reduceIte]
          have hmul : r * P.S < (P.R - 1) * P.S := Nat.mul_lt_mul_of_pos_right hrR hS
          have hm : r * P.S < P.R * P.S + P.smax := by omega
          have hcell := cellBit_lt_size P hm (by simp [GridParams.cs]; omega : 3 + j.1 < P.cs)
          have hre : P.gOff + 3 + j.1 + r * (P.S * P.cs) =
              P.gOff + ((r * P.S) * P.cs + (3 + j.1)) := by
            rw [Nat.mul_assoc]; omega
          rw [hre]
          omega
        · simp only [hj, ↓reduceIte]
          have hmul : r * P.shStr ≤ P.R * P.shStr := Nat.mul_le_mul_right P.shStr (by omega)
          have hjt : j.1 - P.sb < P.sb := by
            have : j.1 < 2 * P.sb := j.isLt
            omega
          omega
    · dsimp only [scPropFCon] at hpos ⊢
      have hR2 : 2 ≤ P.R := by
        by_contra hlt
        have : P.R - 1 = 0 := by omega
        simp [this] at hpos
      have hS1 : 1 ≤ P.S := by
        by_contra hlt
        have : P.S = 0 := by omega
        simp [this] at hpos
      have hm0 : 0 < P.R * P.S + P.smax :=
        Nat.lt_of_lt_of_le (Nat.mul_pos hR hS1) (Nat.le_add_right _ _)
      refine inBounds_of_pos hpos (fun _ => le_trans (cs_le_size hm0) (by omega)) fun j r hr => ?_
      have hm : r < P.R * P.S + P.smax := by
        have : (P.R - 1) * P.S ≤ P.R * P.S := Nat.mul_le_mul_right P.S (by omega)
        omega
      have hm1 : r + 1 < P.R * P.S + P.smax := by omega
      by_cases hj0 : j.1 = 0
      · rw [if_pos hj0]
        have hcell := cellBit_lt_size P hm1 (by simp [GridParams.cs] : 2 < P.cs)
        have hre : P.gOff + P.cs + 2 + r * P.cs = P.gOff + ((r + 1) * P.cs + 2) := by
          rw [Nat.add_one_mul r P.cs]; omega
        rw [hre]
        omega
      · by_cases hj1 : j.1 < 1 + P.sb
        · rw [if_neg hj0, if_pos hj1]
          have hcell := cellBit_lt_size P hm (by simp [GridParams.cs]; omega : 3 + (j.1 - 1) < P.cs)
          omega
        · rw [if_neg hj0, if_neg hj1]
          have hjlt : j.1 < 2 * P.sb + 1 := j.isLt
          have hcell := cellBit_lt_size P hm1
            (by simp [GridParams.cs]; omega : 3 + (j.1 - (1 + P.sb)) < P.cs)
          have hre : P.gOff + P.cs + 3 + (j.1 - (1 + P.sb)) + r * P.cs =
              P.gOff + ((r + 1) * P.cs + (3 + (j.1 - (1 + P.sb)))) := by
            rw [Nat.add_one_mul r P.cs]; omega
          rw [hre]
          omega
    · dsimp only [scZeroFCon] at hpos ⊢
      have hm0 : 0 < P.R * P.S + P.smax := by
        rcases Nat.eq_zero_or_pos P.S with hS | hS
        · omega
        · exact Nat.lt_of_lt_of_le (Nat.mul_pos hR hS) (Nat.le_add_right _ _)
      refine inBounds_of_pos hpos (fun _ => le_trans (cs_le_size hm0) (by omega)) fun j r hr => ?_
      have hm : (P.R - 1) * P.S + r < P.R * P.S + P.smax := by omega
      have hcell := cellBit_lt_size P hm (by simp [GridParams.cs]; omega : 3 + j.1 < P.cs)
      have hre : P.gOff + (P.R - 1) * P.S * P.cs + 3 + j.1 + r * P.cs =
          P.gOff + (((P.R - 1) * P.S + r) * P.cs + (3 + j.1)) := by
        conv_rhs => rw [Nat.add_mul]
        omega
      rw [hre]
      omega
  · simp [gridScCons, hsb] at hC

lemma gridCons_inBounds (P : GridParams) (N : ℕ) (hR : 1 ≤ P.R)
    (hg : P.gOff + P.size ≤ N) (hsrc : P.srcOff + P.srcLen ≤ N)
    (hsh : P.shOff + P.R * P.shStr + P.sb ≤ N) :
    FCons.InBounds (gridCons P) N := by
  intro C hC
  obtain ⟨hraw, hpos⟩ := List.mem_filter.mp hC
  simp only [decide_eq_true_eq] at hpos
  rcases List.mem_append.mp hraw with hC | hC
  · exact gridBaseCons_inBounds P N hR hg hsrc C hC hpos
  · obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
    rw [FCon.inBounds_shiftTag]
    exact gridScCons_inBounds P N hR hg hsh C₀ hC₀ hpos

/-! ## Canonical Grid Assignment `gridFill` and Closed Forms -/

/-- Fuel-based `(val, mark)` evaluator for cell `m`. -/
def gridVMGo (P : GridParams) (src : ℕ → Bool) (sh : ℕ → ℕ) : ℕ → ℕ → Bool × Bool
  | 0, m =>
    let k := m - (P.R - 1) * P.S
    (decide (k < P.srcLen) && src k, decide (k = P.srcLen))
  | rem + 1, m =>
    if (P.R - 1) * P.S ≤ m then
      let k := m - (P.R - 1) * P.S
      (decide (k < P.srcLen) && src k, decide (k = P.srcLen))
    else
      gridVMGo P src sh rem (m + P.S + sh (m / P.S))

/-- Canonical `(val, mark)` pair at cell `m`. -/
def gridVM (P : GridParams) (src : ℕ → Bool) (sh : ℕ → ℕ) (m : ℕ) : Bool × Bool :=
  gridVMGo P src sh P.R m

private lemma mul_add_div_of_lt {a b c : ℕ} (hc : c < b) : (a * b + c) / b = a := by
  rw [Nat.mul_comm a b, Nat.mul_add_div (Nat.lt_of_le_of_lt (Nat.zero_le c) hc),
    Nat.div_eq_of_lt hc, Nat.add_zero]

private lemma gridVMGo_of_ge (P : GridParams) (src : ℕ → Bool) (sh : ℕ → ℕ)
    (f m : ℕ) (hm : (P.R - 1) * P.S ≤ m) :
    gridVMGo P src sh f m =
      (decide (m - (P.R - 1) * P.S < P.srcLen) && src (m - (P.R - 1) * P.S),
       decide (m - (P.R - 1) * P.S = P.srcLen)) := by
  cases f <;> simp [gridVMGo, hm]

private lemma gridVMGo_eq_of_le (P : GridParams) (src : ℕ → Bool) (sh : ℕ → ℕ) :
    ∀ {f₁ f₂ m : ℕ}, (P.R - 1) - m / P.S ≤ f₁ → (P.R - 1) - m / P.S ≤ f₂ →
      gridVMGo P src sh f₁ m = gridVMGo P src sh f₂ m
  | f₁, f₂, m, h₁, h₂ => by
    by_cases hm : (P.R - 1) * P.S ≤ m
    · rw [gridVMGo_of_ge P src sh f₁ m hm, gridVMGo_of_ge P src sh f₂ m hm]
    · have hlt : m < (P.R - 1) * P.S := Nat.lt_of_not_le hm
      have hS : 0 < P.S := by
        by_contra h0
        simp [Nat.eq_zero_of_not_pos h0] at hlt
      have hdiv : m / P.S < P.R - 1 := by
        rw [Nat.div_lt_iff_lt_mul hS]
        exact hlt
      have hsub_pos : 0 < (P.R - 1) - m / P.S := Nat.sub_pos_of_lt hdiv
      have hf1_ne : f₁ ≠ 0 := by omega
      have hf2_ne : f₂ ≠ 0 := by omega
      obtain ⟨f₁', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hf1_ne
      obtain ⟨f₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hf2_ne
      simp only [gridVMGo, hm, ↓reduceIte]
      have hm' : m / P.S + 1 ≤ (m + P.S + sh (m / P.S)) / P.S := by
        have h1 : m + P.S ≤ m + P.S + sh (m / P.S) := Nat.le_add_right _ _
        have h2 := Nat.div_le_div_right (c := P.S) h1
        rw [Nat.add_div_right m hS] at h2
        exact h2
      have h1' : (P.R - 1) - (m + P.S + sh (m / P.S)) / P.S ≤ f₁' := by omega
      have h2' : (P.R - 1) - (m + P.S + sh (m / P.S)) / P.S ≤ f₂' := by omega
      exact gridVMGo_eq_of_le P src sh h1' h2'

lemma gridVM_of_ge (P : GridParams) (src : ℕ → Bool) (sh : ℕ → ℕ)
    {m : ℕ} (hm : (P.R - 1) * P.S ≤ m) :
    gridVM P src sh m =
      (decide (m - (P.R - 1) * P.S < P.srcLen) && src (m - (P.R - 1) * P.S),
       decide (m - (P.R - 1) * P.S = P.srcLen)) :=
  gridVMGo_of_ge P src sh P.R m hm

lemma gridVM_of_lt (P : GridParams) (src : ℕ → Bool) (sh : ℕ → ℕ)
    {m : ℕ} (hm : m < (P.R - 1) * P.S) :
    gridVM P src sh m = gridVM P src sh (m + P.S + sh (m / P.S)) := by
  have hS : 0 < P.S := by
    by_contra h0
    simp [Nat.eq_zero_of_not_pos h0] at hm
  have hdiv : m / P.S < P.R - 1 := (Nat.div_lt_iff_lt_mul hS).mpr hm
  have hR_sub : 0 < P.R - 1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hdiv
  have hR : 0 < P.R := by omega
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hR)
  have hmnot : ¬ (P.R - 1) * P.S ≤ m := by omega
  conv_lhs =>
    unfold gridVM
    rw [hr]
    simp only [gridVMGo, hmnot, ↓reduceIte]
  unfold gridVM
  have hf1 : (P.R - 1) - (m + P.S + sh (m / P.S)) / P.S ≤ r := by
    rw [hr]
    exact Nat.sub_le _ _
  have hf2 : (P.R - 1) - (m + P.S + sh (m / P.S)) / P.S ≤ P.R :=
    le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)
  exact gridVMGo_eq_of_le P src sh hf1 hf2

/-- Canonical bit value at relative index `i < P.size` inside `[P.gOff, P.gOff + P.size)`. -/
def gridFill (P : GridParams) (src : ℕ → Bool) (sh : ℕ → ℕ) (i : ℕ) : Bool :=
  let m := i / P.cs
  let c := i % P.cs
  if c = 0 then (gridVM P src sh m).1
  else if c = 1 then (gridVM P src sh m).2
  else if c = 2 then decide (m < P.R * P.S) && decide (m % P.S = 0)
  else decide (m < (P.R - 1) * P.S) && (sh (m / P.S)).testBit (c - 3)

private lemma gridVM_closed (P : GridParams) (src : ℕ → Bool) (sh : ℕ → ℕ) :
    ∀ d b k : ℕ, d = (P.R - 1) - b → b < P.R →
      k + ∑ b' ∈ Finset.Ico b (P.R - 1), sh b' < P.S →
      gridVM P src sh (b * P.S + k) =
        (decide (k + ∑ b' ∈ Finset.Ico b (P.R - 1), sh b' < P.srcLen) &&
           src (k + ∑ b' ∈ Finset.Ico b (P.R - 1), sh b'),
         decide (k + ∑ b' ∈ Finset.Ico b (P.R - 1), sh b' = P.srcLen))
  | 0, b, k, hd, hb, hk => by
    have hb_eq : b = P.R - 1 := by omega
    subst hb_eq
    have hIco : Finset.Ico (P.R - 1) (P.R - 1) = ∅ := Finset.Ico_self _
    simp only [hIco, Finset.sum_empty, Nat.add_zero] at hk ⊢
    rw [gridVM_of_ge P src sh (Nat.le_add_right _ _)]
    simp
  | d + 1, b, k, hd, hb, hk => by
    have hb_lt : b < P.R - 1 := by omega
    have hIco : Finset.Ico b (P.R - 1) = insert b (Finset.Ico (b + 1) (P.R - 1)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hsum : ∑ b' ∈ Finset.Ico b (P.R - 1), sh b' =
        sh b + ∑ b' ∈ Finset.Ico (b + 1) (P.R - 1), sh b' := by
      rw [hIco, Finset.sum_insert (by simp)]
    have hkS : k < P.S := by omega
    have hm_lt : b * P.S + k < (P.R - 1) * P.S := by
      have h1 : b * P.S + k < (b + 1) * P.S := by
        rw [Nat.add_one_mul]
        omega
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right P.S hb_lt)
    have hm_div : (b * P.S + k) / P.S = b := mul_add_div_of_lt hkS
    rw [gridVM_of_lt P src sh hm_lt, hm_div]
    have hnext : b * P.S + k + P.S + sh b = (b + 1) * P.S + (k + sh b) := by
      rw [Nat.add_one_mul]
      omega
    rw [hnext]
    have ih := gridVM_closed P src sh d (b + 1) (k + sh b) (by omega) (by omega) (by omega)
    simpa [hsum, Nat.add_assoc] using ih

lemma gridFill_val (P : GridParams) (src : ℕ → Bool) (sh : ℕ → ℕ) (b k : ℕ)
    (hb : b < P.R) (hk : k + ∑ b' ∈ Finset.Ico b (P.R - 1), sh b' < P.S)
    (_hsm : ∀ b' < P.R - 1, sh b' ≤ P.smax) :
    gridFill P src sh ((b * P.S + k) * P.cs) =
      (decide (k + ∑ b' ∈ Finset.Ico b (P.R - 1), sh b' < P.srcLen) &&
        src (k + ∑ b' ∈ Finset.Ico b (P.R - 1), sh b')) := by
  have hcs := P.cs_pos
  have hdiv : ((b * P.S + k) * P.cs) / P.cs = b * P.S + k := Nat.mul_div_cancel _ hcs
  have hmod : ((b * P.S + k) * P.cs) % P.cs = 0 := Nat.mul_mod_left _ _
  simp only [gridFill, hdiv, hmod, ↓reduceIte]
  rw [gridVM_closed P src sh ((P.R - 1) - b) b k rfl hb hk]

lemma gridFill_mark (P : GridParams) (src : ℕ → Bool) (sh : ℕ → ℕ) (b k : ℕ)
    (hb : b < P.R) (hk : k + ∑ b' ∈ Finset.Ico b (P.R - 1), sh b' < P.S)
    (_hsm : ∀ b' < P.R - 1, sh b' ≤ P.smax) :
    gridFill P src sh ((b * P.S + k) * P.cs + 1) =
      decide (k + ∑ b' ∈ Finset.Ico b (P.R - 1), sh b' = P.srcLen) := by
  have hcs := P.three_le_cs
  have hdiv : ((b * P.S + k) * P.cs + 1) / P.cs = b * P.S + k :=
    mul_add_div_of_lt (by omega : 1 < P.cs)
  have hmod : ((b * P.S + k) * P.cs + 1) % P.cs = 1 :=
    Nat.mul_add_mod_of_lt (by omega : 1 < P.cs)
  simp only [gridFill, hdiv, hmod, Nat.one_ne_zero, ↓reduceIte]
  rw [gridVM_closed P src sh ((P.R - 1) - b) b k rfl hb hk]

/-! ## Forced-Assignment Equivalence (`gridCons_holds_iff`) -/

private lemma holds_filter_pos (L : List FCon) (w : List Bool) :
    FCons.Holds (L.filter (fun C => decide (0 < C.count))) w ↔ FCons.Holds L w := by
  constructor
  · intro h C hC r hr
    exact h C (List.mem_filter.mpr ⟨hC, decide_eq_true (Nat.lt_of_le_of_lt (Nat.zero_le r) hr)⟩)
      r hr
  · intro h C hC
    exact h C (List.mem_filter.mp hC).1

private lemma bitTrueFCon_holds (count off stride : ℕ) (w : List Bool) :
    (bitTrueFCon count off stride).Holds w ↔
      ∀ r < count, w.getD (off + r * stride) false = true := by
  simp [FCon.Holds, FCon.input, bitTrueFCon]

private lemma bitFalseFCon_holds (count off stride : ℕ) (w : List Bool) :
    (bitFalseFCon count off stride).Holds w ↔
      ∀ r < count, w.getD (off + r * stride) false = false := by
  simp [FCon.Holds, FCon.input, bitFalseFCon]

private lemma bitsEq2FCon_holds (count off₀ stride₀ off₁ stride₁ : ℕ) (w : List Bool) :
    (bitsEq2FCon count off₀ stride₀ off₁ stride₁).Holds w ↔
      ∀ r < count,
        w.getD (off₀ + r * stride₀) false = w.getD (off₁ + r * stride₁) false := by
  simp [FCon.Holds, FCon.input, bitsEq2FCon]

private lemma srcPrefixFn_eq_true (x : Fin 3 → Bool) :
    srcPrefixFn x = true ↔ x 0 = x 2 ∧ x 1 = false := by
  simp [srcPrefixFn]

private lemma srcPrefixFCon_holds (P : GridParams) (w : List Bool) :
    (srcPrefixFCon P).Holds w ↔
      ∀ r < min P.srcLen (P.S + P.smax),
        w.getD (P.gOff + ((P.R - 1) * P.S + r) * P.cs) false = w.getD (P.srcOff + r) false ∧
        w.getD (P.gOff + ((P.R - 1) * P.S + r) * P.cs + 1) false = false := by
  unfold FCon.Holds FCon.input srcPrefixFCon
  dsimp only
  refine forall_congr' fun r => imp_congr_right fun _ => ?_
  rw [srcPrefixFn_eq_true]
  have h0 : P.gOff + (P.R - 1) * P.S * P.cs + r * P.cs =
      P.gOff + ((P.R - 1) * P.S + r) * P.cs := by rw [Nat.add_mul]; omega
  have h1 : P.gOff + (P.R - 1) * P.S * P.cs + 1 + r * P.cs =
      P.gOff + ((P.R - 1) * P.S + r) * P.cs + 1 := by rw [Nat.add_mul]; omega
  simp [h0, h1]

private lemma srcMarkFCon_holds (P : GridParams) (w : List Bool) (hlt : P.srcLen < P.S + P.smax) :
    (srcMarkFCon P).Holds w ↔
      w.getD (P.gOff + ((P.R - 1) * P.S + P.srcLen) * P.cs) false = false ∧
      w.getD (P.gOff + ((P.R - 1) * P.S + P.srcLen) * P.cs + 1) false = true := by
  unfold FCon.Holds FCon.input srcMarkFCon srcMarkFn
  simp [hlt]

private lemma srcTailFCon_holds (P : GridParams) (w : List Bool) :
    (srcTailFCon P).Holds w ↔
      ∀ r < (P.S + P.smax) - (P.srcLen + 1),
        w.getD (P.gOff + ((P.R - 1) * P.S + (P.srcLen + 1 + r)) * P.cs) false = false ∧
        w.getD (P.gOff + ((P.R - 1) * P.S + (P.srcLen + 1 + r)) * P.cs + 1) false = false := by
  unfold FCon.Holds FCon.input srcTailFCon srcTailFn
  dsimp only
  refine forall_congr' fun r => imp_congr_right fun _ => ?_
  have h0 : P.gOff + ((P.R - 1) * P.S + (P.srcLen + 1)) * P.cs + r * P.cs =
      P.gOff + ((P.R - 1) * P.S + (P.srcLen + 1 + r)) * P.cs := by
    conv_rhs => rw [← Nat.add_assoc ((P.R - 1) * P.S) (P.srcLen + 1) r, Nat.add_mul]
    omega
  have h1 : P.gOff + ((P.R - 1) * P.S + (P.srcLen + 1)) * P.cs + 1 + r * P.cs =
      P.gOff + ((P.R - 1) * P.S + (P.srcLen + 1 + r)) * P.cs + 1 := by
    conv_rhs => rw [← Nat.add_assoc ((P.R - 1) * P.S) (P.srcLen + 1) r, Nat.add_mul]
    omega
  simp only [Fin.val_zero, Fin.val_one, Nat.add_zero, h0, h1, Bool.and_eq_true,
    Bool.not_eq_true']

private lemma shiftCopyFCon_holds (P : GridParams) (c : ℕ) (w : List Bool) :
    (shiftCopyFCon P c).Holds w ↔
      ∀ r < (P.R - 1) * P.S,
        bitsNat P.sb (fun t => w.getD (P.gOff + r * P.cs + (3 + t.1)) false) = c →
        w.getD (P.gOff + r * P.cs) false = w.getD (P.gOff + (r + (P.S + c)) * P.cs) false ∧
        w.getD (P.gOff + r * P.cs + 1) false =
          w.getD (P.gOff + (r + (P.S + c)) * P.cs + 1) false := by
  unfold FCon.Holds FCon.input shiftCopyFCon shiftCopyFn
  dsimp only
  refine forall_congr' fun r => imp_congr_right fun _ => ?_
  have hlt1 : 1 < P.sb + 4 := by omega
  have hlt2 : 2 < P.sb + 4 := by omega
  have hlt3 : 3 < P.sb + 4 := by omega
  have hv0 : (0 : Fin (P.sb + 4)).1 = 0 := Nat.zero_mod _
  have hv1 : (1 : Fin (P.sb + 4)).1 = 1 := Nat.mod_eq_of_lt hlt1
  have hv2 : (2 : Fin (P.sb + 4)).1 = 2 := Nat.mod_eq_of_lt hlt2
  have hv3 : (3 : Fin (P.sb + 4)).1 = 3 := Nat.mod_eq_of_lt hlt3
  have hsc : bitsNat P.sb (fun t : Fin P.sb =>
      w.getD ((if (4 + t.1) = 0 then P.gOff else if (4 + t.1) = 1 then P.gOff + 1
        else if (4 + t.1) = 2 then P.gOff + (P.S + c) * P.cs
        else if (4 + t.1) = 3 then P.gOff + (P.S + c) * P.cs + 1
        else P.gOff + 3 + (4 + t.1 - 4)) + r * P.cs) false) =
      bitsNat P.sb (fun t => w.getD (P.gOff + r * P.cs + (3 + t.1)) false) := by
    refine bitsNat_congr fun t => ?_
    have h4 : 4 + t.1 ≠ 0 ∧ 4 + t.1 ≠ 1 ∧ 4 + t.1 ≠ 2 ∧ 4 + t.1 ≠ 3 := by omega
    simp only [h4.1, h4.2.1, h4.2.2.1, h4.2.2.2, ↓reduceIte, Nat.add_sub_cancel_left]
    congr 1; omega
  have h1 : P.gOff + 1 + r * P.cs = P.gOff + r * P.cs + 1 := by omega
  have h2 : P.gOff + (P.S + c) * P.cs + r * P.cs =
      P.gOff + (r + (P.S + c)) * P.cs := by
    conv_rhs => rw [Nat.add_mul]
    omega
  have h3 : P.gOff + (P.S + c) * P.cs + 1 + r * P.cs =
      P.gOff + (r + (P.S + c)) * P.cs + 1 := by
    conv_rhs => rw [Nat.add_mul]
    omega
  simp only [hv0, hv1, hv2, hv3, ↓reduceIte, Nat.one_ne_zero,
    show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
    show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
    show (3 : ℕ) ≠ 2 by decide, hsc, h1, h2, h3]
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro h heq
    rcases h with hne | hpair
    · exact absurd heq hne
    · exact hpair
  · intro h
    by_cases heq : bitsNat P.sb (fun t => w.getD (P.gOff + r * P.cs + (3 + t.1)) false) = c
    · exact Or.inr (h heq)
    · exact Or.inl heq

private lemma scSeedFCon_holds (P : GridParams) (w : List Bool) (hS : 0 < P.S) :
    (scSeedFCon P).Holds w ↔
      ∀ b < P.R - 1, ∀ t : Fin P.sb,
        w.getD (P.gOff + (b * P.S) * P.cs + (3 + t.1)) false = (P.sh w b).testBit t.1 := by
  unfold FCon.Holds FCon.input scSeedFCon scSeedFn
  simp only [hS, ↓reduceIte, decide_eq_true_eq]
  refine forall_congr' fun b => imp_congr_right fun _ => ?_
  refine forall_congr' fun t => ?_
  have hlt1 : t.1 < P.sb := t.isLt
  have hlt2 : ¬ P.sb + t.1 < P.sb := by omega
  have hsh : (P.sh w b).testBit t.1 = w.getD (P.shOff + b * P.shStr + t.1) false := by
    rw [GridParams.sh, testBit_bitsVal, decide_eq_true hlt1, Bool.true_and]
  have hre1 : P.gOff + 3 + t.1 + b * (P.S * P.cs) =
      P.gOff + (b * P.S) * P.cs + (3 + t.1) := by
    rw [← Nat.mul_assoc]; omega
  have hre2 : P.shOff + (P.sb + t.1 - P.sb) + b * P.shStr =
      P.shOff + b * P.shStr + t.1 := by
    omega
  simp only [hlt1, hlt2, ↓reduceIte, hre1, hre2, hsh]

private lemma scPropFCon_holds (P : GridParams) (w : List Bool) :
    (scPropFCon P).Holds w ↔
      ∀ m < (P.R - 1) * P.S,
        w.getD (P.gOff + (m + 1) * P.cs + 2) false = false →
        ∀ t : Fin P.sb,
          w.getD (P.gOff + m * P.cs + (3 + t.1)) false =
            w.getD (P.gOff + (m + 1) * P.cs + (3 + t.1)) false := by
  unfold FCon.Holds FCon.input scPropFCon scPropFn
  dsimp only
  refine forall_congr' fun m => imp_congr_right fun _ => ?_
  have hv0 : (0 : Fin (2 * P.sb + 1)).1 = 0 := Nat.zero_mod _
  have hre0 : P.gOff + P.cs + 2 + m * P.cs = P.gOff + (m + 1) * P.cs + 2 := by
    rw [Nat.add_one_mul]; omega
  simp only [hv0, ↓reduceIte, hre0, Bool.or_eq_true, decide_eq_true_eq]
  have heq : (∀ t : Fin P.sb,
      w.getD ((if 1 + t.1 = 0 then P.gOff + P.cs + 2
        else if 1 + t.1 < 1 + P.sb then P.gOff + 3 + (1 + t.1 - 1)
        else P.gOff + P.cs + 3 + (1 + t.1 - (1 + P.sb))) + m * P.cs) false =
      w.getD ((if 1 + P.sb + t.1 = 0 then P.gOff + P.cs + 2
        else if 1 + P.sb + t.1 < 1 + P.sb then P.gOff + 3 + (1 + P.sb + t.1 - 1)
        else P.gOff + P.cs + 3 + (1 + P.sb + t.1 - (1 + P.sb))) + m * P.cs) false) ↔
      (∀ t : Fin P.sb,
        w.getD (P.gOff + m * P.cs + (3 + t.1)) false =
          w.getD (P.gOff + (m + 1) * P.cs + (3 + t.1)) false) := by
    refine forall_congr' fun t => ?_
    have h1 : 1 + t.1 ≠ 0 ∧ 1 + t.1 < 1 + P.sb := by omega
    have h2 : 1 + P.sb + t.1 ≠ 0 ∧ ¬ (1 + P.sb + t.1 < 1 + P.sb) := by omega
    have hre1 : P.gOff + 3 + (1 + t.1 - 1) + m * P.cs =
        P.gOff + m * P.cs + (3 + t.1) := by omega
    have hre2 : P.gOff + P.cs + 3 + (1 + P.sb + t.1 - (1 + P.sb)) + m * P.cs =
        P.gOff + (m + 1) * P.cs + (3 + t.1) := by
      rw [Nat.add_one_mul]; omega
    simp only [h1.1, h1.2, h2.1, h2.2, ↓reduceIte, hre1, hre2]
  rw [heq]
  constructor
  · intro h hf
    rcases h with ht | heq'
    · exact absurd (hf.symm.trans ht) Bool.false_ne_true
    · exact heq'
  · intro h
    by_cases hf : w.getD (P.gOff + (m + 1) * P.cs + 2) false = false
    · exact Or.inr (h hf)
    · exact Or.inl (Bool.eq_true_of_not_eq_false hf)

private lemma scZeroFCon_holds (P : GridParams) (w : List Bool) :
    (scZeroFCon P).Holds w ↔
      ∀ k < P.S + P.smax, ∀ t : Fin P.sb,
        w.getD (P.gOff + ((P.R - 1) * P.S + k) * P.cs + (3 + t.1)) false = false := by
  unfold FCon.Holds FCon.input scZeroFCon scZeroFn
  dsimp only
  refine forall_congr' fun k => imp_congr_right fun _ => ?_
  simp only [decide_eq_true_eq]
  refine forall_congr' fun t => ?_
  have hre : P.gOff + (P.R - 1) * P.S * P.cs + 3 + t.1 + k * P.cs =
      P.gOff + ((P.R - 1) * P.S + k) * P.cs + (3 + t.1) := by
    rw [Nat.add_mul]; omega
  rw [hre]

private lemma flag_of_holds (P : GridParams) (w : List Bool) (hS : 0 < P.S)
    (hBase : FCons.Holds (gridBaseCons P) w) :
    ∀ m < P.R * P.S + P.smax,
      w.getD (P.gOff + m * P.cs + 2) false =
        (decide (m < P.R * P.S) && decide (m % P.S = 0)) := by
  have h0 : w.getD (P.gOff + 2) false = true := by
    have hc := (bitTrueFCon_holds (if 0 < P.S then 1 else 0) (P.gOff + 2) 0 w).mp
      (hBase _ (by simp [gridBaseCons]))
    simpa [hS] using hc 0 (by simp [hS])
  have h1 : ∀ r < P.S - 1, w.getD (P.gOff + (1 + r) * P.cs + 2) false = false := by
    have hc := (bitFalseFCon_holds (P.S - 1) (P.gOff + P.cs + 2) P.cs w).mp
      (hBase _ (by simp [gridBaseCons]))
    intro r hr
    have hre : P.gOff + P.cs + 2 + r * P.cs = P.gOff + (1 + r) * P.cs + 2 := by
      rw [Nat.add_mul]; omega
    simpa [hre] using hc r hr
  have h2 : ∀ r < (P.R - 1) * P.S,
      w.getD (P.gOff + r * P.cs + 2) false = w.getD (P.gOff + (r + P.S) * P.cs + 2) false := by
    have hc := (bitsEq2FCon_holds ((P.R - 1) * P.S)
      (P.gOff + 2) P.cs (P.gOff + P.S * P.cs + 2) P.cs w).mp
      (hBase _ (by simp [gridBaseCons]))
    intro r hr
    have hre1 : P.gOff + 2 + r * P.cs = P.gOff + r * P.cs + 2 := by omega
    have hre2 : P.gOff + P.S * P.cs + 2 + r * P.cs = P.gOff + (r + P.S) * P.cs + 2 := by
      rw [Nat.add_mul]; omega
    simpa [hre1, hre2] using hc r hr
  have h3 : ∀ r < P.smax, w.getD (P.gOff + (P.R * P.S + r) * P.cs + 2) false = false := by
    have hc := (bitFalseFCon_holds P.smax (P.gOff + P.R * P.S * P.cs + 2) P.cs w).mp
      (hBase _ (by simp [gridBaseCons]))
    intro r hr
    have hre : P.gOff + P.R * P.S * P.cs + 2 + r * P.cs =
        P.gOff + (P.R * P.S + r) * P.cs + 2 := by
      rw [Nat.add_mul]; omega
    simpa [hre] using hc r hr
  have hrow0 : ∀ k < P.S, w.getD (P.gOff + k * P.cs + 2) false = decide (k = 0) := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simpa using h0
    · have hk1 := h1 (k - 1) (by omega)
      have hkeq : 1 + (k - 1) = k := by omega
      rw [hkeq] at hk1
      rw [hk1]
      simp [show k ≠ 0 by omega]
  have hblocks : ∀ b < P.R, ∀ k < P.S,
      w.getD (P.gOff + (b * P.S + k) * P.cs + 2) false = decide (k = 0) := by
    intro b hb
    induction b with
    | zero =>
      intro k hk
      simpa using hrow0 k hk
    | succ b ih =>
      intro k hk
      have hr : b * P.S + k < (P.R - 1) * P.S := by
        have h1 : b * P.S + k < (b + 1) * P.S := by rw [Nat.add_one_mul]; omega
        exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right P.S (by omega))
      have heq := h2 (b * P.S + k) hr
      have hstep : b * P.S + k + P.S = (b + 1) * P.S + k := by
        rw [Nat.add_one_mul]; omega
      rw [hstep] at heq
      rw [← heq]
      exact ih (by omega) k hk
  intro m hm
  by_cases hmRS : m < P.R * P.S
  · have hdiv : m / P.S < P.R := (Nat.div_lt_iff_lt_mul hS).mpr hmRS
    have hmod : m % P.S < P.S := Nat.mod_lt m hS
    have hsplit : m / P.S * P.S + m % P.S = m := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod m P.S
    have hb := hblocks (m / P.S) hdiv (m % P.S) hmod
    rw [hsplit] at hb
    simpa [hmRS] using hb
  · have hm_lt : m - P.R * P.S < P.smax := by omega
    have hr := h3 (m - P.R * P.S) hm_lt
    have hsplit : P.R * P.S + (m - P.R * P.S) = m := by omega
    rw [hsplit] at hr
    rw [hr]
    simp [hmRS]

private lemma sc_of_holds (P : GridParams) (w : List Bool) (hR : 1 ≤ P.R) (hS : 0 < P.S)
    (hsb : 0 < P.sb) (hBase : FCons.Holds (gridBaseCons P) w)
    (hSc : FCons.Holds (gridScCons P) w) :
    ∀ m < P.R * P.S + P.smax, ∀ t : Fin P.sb,
      w.getD (P.gOff + m * P.cs + (3 + t.1)) false =
        (if m < (P.R - 1) * P.S then (P.sh w (m / P.S)).testBit t.1 else false) := by
  have hflag := flag_of_holds P w hS hBase
  have hseed := (scSeedFCon_holds P w hS).mp
    (hSc (scSeedFCon P) (by simp [gridScCons, hsb]))
  have hprop := (scPropFCon_holds P w).mp
    (hSc (scPropFCon P) (by simp [gridScCons, hsb]))
  have hzero := (scZeroFCon_holds P w).mp
    (hSc (scZeroFCon P) (by simp [gridScCons, hsb]))
  have hblocks : ∀ b < P.R - 1, ∀ k < P.S, ∀ t : Fin P.sb,
      w.getD (P.gOff + (b * P.S + k) * P.cs + (3 + t.1)) false = (P.sh w b).testBit t.1 := by
    intro b hb k hk t
    induction k with
    | zero => simpa using hseed b hb t
    | succ k ih =>
      have hm : b * P.S + k < (P.R - 1) * P.S := by
        have h1 : b * P.S + k < (b + 1) * P.S := by rw [Nat.add_one_mul]; omega
        exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right P.S hb)
      have hm1 : b * P.S + k + 1 < P.R * P.S := by
        have h1 : b * P.S + (k + 1) ≤ (b + 1) * P.S := by rw [Nat.add_one_mul]; omega
        have h2 : (b + 1) * P.S ≤ (P.R - 1) * P.S := Nat.mul_le_mul_right P.S hb
        have h3 : (P.R - 1) * P.S < P.R * P.S := by
          have hR1 : P.R - 1 + 1 = P.R := by omega
          conv_rhs => rw [← hR1, Nat.add_one_mul]
          omega
        omega
      have hmod : (b * P.S + k + 1) % P.S = k + 1 := by
        rw [Nat.add_assoc]
        exact Nat.mul_add_mod_of_lt hk
      have hf1 : w.getD (P.gOff + (b * P.S + k + 1) * P.cs + 2) false = false := by
        rw [hflag (b * P.S + k + 1) (lt_of_lt_of_le hm1 (Nat.le_add_right _ _)), hmod]
        simp [hm1]
      have heq := hprop (b * P.S + k) hm hf1 t
      rw [← Nat.add_assoc (b * P.S) k 1, ← heq]
      exact ih (by omega)
  intro m hm t
  by_cases hm_lt : m < (P.R - 1) * P.S
  · have hdiv : m / P.S < P.R - 1 := (Nat.div_lt_iff_lt_mul hS).mpr hm_lt
    have hmod : m % P.S < P.S := Nat.mod_lt m hS
    have hsplit : m / P.S * P.S + m % P.S = m := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod m P.S
    have hb := hblocks (m / P.S) hdiv (m % P.S) hmod t
    rw [hsplit] at hb
    rw [hb]
    simp [hm_lt]
  · have hk : m - (P.R - 1) * P.S < P.S + P.smax := by
      have h1 : (P.R - 1) * P.S + P.S = P.R * P.S := by
        have hR1 : P.R - 1 + 1 = P.R := by omega
        conv_rhs => rw [← hR1, Nat.add_one_mul]
      omega
    have hz := hzero (m - (P.R - 1) * P.S) hk t
    have hsplit : (P.R - 1) * P.S + (m - (P.R - 1) * P.S) = m := by omega
    rw [hsplit] at hz
    rw [hz]
    simp [hm_lt]

private lemma scBitsNat_eq_of_holds (P : GridParams) (w : List Bool) (hR : 1 ≤ P.R)
    (hS : 0 < P.S) (hBase : FCons.Holds (gridBaseCons P) w)
    (hSc : FCons.Holds (gridScCons P) w) :
    ∀ m < (P.R - 1) * P.S,
      bitsNat P.sb (fun t => w.getD (P.gOff + m * P.cs + (3 + t.1)) false) =
        P.sh w (m / P.S) := by
  intro m hm
  by_cases hsb : 0 < P.sb
  · have hsc := sc_of_holds P w hR hS hsb hBase hSc
    refine bitsNat_eq_of_testBit (bitsVal_lt _ _ _) fun t => ?_
    have hm' : m < P.R * P.S + P.smax := by
      have : (P.R - 1) * P.S ≤ P.R * P.S := Nat.mul_le_mul_right P.S (by omega)
      omega
    simpa [hm] using hsc m hm' t
  · have hsb0 : P.sb = 0 := Nat.eq_zero_of_not_pos hsb
    rw [bitsNat_zero hsb0, GridParams.sh, hsb0, bitsVal_zero]

private lemma valMark_ge_of_holds (P : GridParams) (w : List Bool) (hR : 1 ≤ P.R)
    (hsrc : P.srcLen < P.S) (hBase : FCons.Holds (gridBaseCons P) w) :
    ∀ m, (P.R - 1) * P.S ≤ m → m < P.R * P.S + P.smax →
      w.getD (P.gOff + m * P.cs) false =
        (gridVM P (fun k => w.getD (P.srcOff + k) false) (P.sh w) m).1 ∧
      w.getD (P.gOff + m * P.cs + 1) false =
        (gridVM P (fun k => w.getD (P.srcOff + k) false) (P.sh w) m).2 := by
  have hlt : P.srcLen < P.S + P.smax := by omega
  have hp := (srcPrefixFCon_holds P w).mp (hBase _ (by simp [gridBaseCons]))
  have hm := (srcMarkFCon_holds P w hlt).mp (hBase _ (by simp [gridBaseCons]))
  have ht := (srcTailFCon_holds P w).mp (hBase _ (by simp [gridBaseCons]))
  have hR_split : (P.R - 1) * P.S + P.S = P.R * P.S := by
    have h1 : P.R - 1 + 1 = P.R := by omega
    conv_rhs => rw [← h1, Nat.add_one_mul]
  intro m hm_ge hm_lt
  rw [gridVM_of_ge P _ _ hm_ge]
  set k := m - (P.R - 1) * P.S
  have hk_lt : k < P.S + P.smax := by omega
  have hsplit : (P.R - 1) * P.S + k = m := by omega
  rcases lt_trichotomy k P.srcLen with hkl | hke | hkg
  · have hpr := hp k (Nat.lt_min.mpr ⟨hkl, hk_lt⟩)
    rw [hsplit] at hpr
    simpa [k, hkl, show k ≠ P.srcLen by omega] using hpr
  · rw [hke] at hsplit
    rw [hsplit] at hm
    simpa [k, hke] using hm
  · have htl := ht (k - (P.srcLen + 1)) (by omega)
    have hsplit2 : (P.R - 1) * P.S + (P.srcLen + 1 + (k - (P.srcLen + 1))) = m := by omega
    rw [hsplit2] at htl
    simpa [k, show ¬ k < P.srcLen by omega, show k ≠ P.srcLen by omega] using htl

private lemma valMark_all_of_holds (P : GridParams) (w : List Bool) (hR : 1 ≤ P.R)
    (hS : P.smax < P.S) (hsrc : P.srcLen < P.S)
    (hsmax : ∀ b < P.R - 1, P.sh w b ≤ P.smax)
    (hBase : FCons.Holds (gridBaseCons P) w)
    (hSc : FCons.Holds (gridScCons P) w) :
    ∀ d m, m < P.R * P.S + P.smax → (P.R * P.S + P.smax) - m ≤ d →
      w.getD (P.gOff + m * P.cs) false =
        (gridVM P (fun k => w.getD (P.srcOff + k) false) (P.sh w) m).1 ∧
      w.getD (P.gOff + m * P.cs + 1) false =
        (gridVM P (fun k => w.getD (P.srcOff + k) false) (P.sh w) m).2 := by
  have hSpos : 0 < P.S := by omega
  have hscNat := scBitsNat_eq_of_holds P w hR hSpos hBase hSc
  have hge := valMark_ge_of_holds P w hR hsrc hBase
  intro d
  induction d with
  | zero =>
    intro m hm hle
    omega
  | succ d ih =>
    intro m hm hle
    by_cases hm_ge : (P.R - 1) * P.S ≤ m
    · exact hge m hm_ge hm
    · have hm_lt : m < (P.R - 1) * P.S := Nat.lt_of_not_le hm_ge
      have hb : m / P.S < P.R - 1 := (Nat.div_lt_iff_lt_mul hSpos).mpr hm_lt
      have hc : P.sh w (m / P.S) ≤ P.smax := hsmax (m / P.S) hb
      have hmem : shiftCopyFCon P (P.sh w (m / P.S)) ∈ gridBaseCons P := by
        simp only [gridBaseCons, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inr ⟨P.sh w (m / P.S), Nat.lt_succ_of_le hc, rfl⟩
      have hcopy := (shiftCopyFCon_holds P (P.sh w (m / P.S)) w).mp
        (hBase _ hmem) m hm_lt (hscNat m hm_lt)
      have hm_next_lt : m + (P.S + P.sh w (m / P.S)) < P.R * P.S + P.smax := by
        have hR1 : (P.R - 1) * P.S + P.S = P.R * P.S := by
          have h1 : P.R - 1 + 1 = P.R := by omega
          conv_rhs => rw [← h1, Nat.add_one_mul]
        omega
      have ih_next := ih (m + (P.S + P.sh w (m / P.S))) hm_next_lt (by omega)
      have hstep : m + P.S + P.sh w (m / P.S) = m + (P.S + P.sh w (m / P.S)) := by omega
      rw [gridVM_of_lt P _ _ hm_lt, hstep]
      exact ⟨hcopy.1.trans ih_next.1, hcopy.2.trans ih_next.2⟩

private lemma holds_of_regionEq (P : GridParams) (w : List Bool) (hR : 1 ≤ P.R)
    (hS : P.smax < P.S) (hsrc : P.srcLen < P.S)
    (_hsmax : ∀ b < P.R - 1, P.sh w b ≤ P.smax)
    (hReg : RegionEq w P.gOff P.size
      (gridFill P (fun k => w.getD (P.srcOff + k) false) (P.sh w))) :
    FCons.Holds (gridCons P) w := by
  set src : ℕ → Bool := fun k => w.getD (P.srcOff + k) false
  set sh : ℕ → ℕ := P.sh w
  have hSpos : 0 < P.S := by omega
  have hcs := P.three_le_cs
  have hR_split : (P.R - 1) * P.S + P.S = P.R * P.S := by
    have h1 : P.R - 1 + 1 = P.R := by omega
    conv_rhs => rw [← h1, Nat.add_one_mul]
  have hbit : ∀ m < P.R * P.S + P.smax, ∀ c < P.cs,
      w.getD (P.gOff + m * P.cs + c) false = gridFill P src sh (m * P.cs + c) := by
    intro m hm c hc
    have hre : P.gOff + m * P.cs + c = P.gOff + (m * P.cs + c) := by omega
    rw [hre]
    exact hReg (m * P.cs + c) (cellBit_lt_size P hm hc)
  have hval : ∀ m < P.R * P.S + P.smax,
      w.getD (P.gOff + m * P.cs) false = (gridVM P src sh m).1 := by
    intro m hm
    have hb := hbit m hm 0 (by omega)
    rw [Nat.add_zero] at hb
    have hdiv : m * P.cs / P.cs = m := Nat.mul_div_cancel _ P.cs_pos
    have hmod : m * P.cs % P.cs = 0 := Nat.mul_mod_left _ _
    simpa [gridFill, hdiv, hmod] using hb
  have hmark : ∀ m < P.R * P.S + P.smax,
      w.getD (P.gOff + m * P.cs + 1) false = (gridVM P src sh m).2 := by
    intro m hm
    have hb := hbit m hm 1 (by omega)
    have hdiv : (m * P.cs + 1) / P.cs = m := mul_add_div_of_lt (by omega : 1 < P.cs)
    have hmod : (m * P.cs + 1) % P.cs = 1 := Nat.mul_add_mod_of_lt (by omega : 1 < P.cs)
    simpa [gridFill, hdiv, hmod] using hb
  have hflag : ∀ m < P.R * P.S + P.smax,
      w.getD (P.gOff + m * P.cs + 2) false =
        (decide (m < P.R * P.S) && decide (m % P.S = 0)) := by
    intro m hm
    have hb := hbit m hm 2 (by omega)
    have hdiv : (m * P.cs + 2) / P.cs = m := mul_add_div_of_lt (by omega : 2 < P.cs)
    have hmod : (m * P.cs + 2) % P.cs = 2 := Nat.mul_add_mod_of_lt (by omega : 2 < P.cs)
    simpa [gridFill, hdiv, hmod] using hb
  have hsc : ∀ m < P.R * P.S + P.smax, ∀ t : Fin P.sb,
      w.getD (P.gOff + m * P.cs + (3 + t.1)) false =
        (decide (m < (P.R - 1) * P.S) && (sh (m / P.S)).testBit t.1) := by
    intro m hm t
    have hct : 3 + t.1 < P.cs := by simp [GridParams.cs]; omega
    have hb := hbit m hm (3 + t.1) hct
    have hdiv : (m * P.cs + (3 + t.1)) / P.cs = m := mul_add_div_of_lt hct
    have hmod : (m * P.cs + (3 + t.1)) % P.cs = 3 + t.1 := Nat.mul_add_mod_of_lt hct
    have hne : 3 + t.1 ≠ 0 ∧ 3 + t.1 ≠ 1 ∧ 3 + t.1 ≠ 2 := by omega
    simpa [gridFill, hdiv, hmod, hne.1, hne.2.1, hne.2.2] using hb
  rw [gridCons, holds_filter_pos, gridRawCons, FCons.holds_append, FCons.holds_map_shiftTag]
  refine ⟨?_, ?_⟩
  · intro C hC
    unfold gridBaseCons at hC
    rcases List.mem_append.mp hC with hC | hC
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [bitTrueFCon_holds]
        intro r hr
        have hm0 : 0 < P.R * P.S + P.smax :=
          Nat.lt_of_lt_of_le (Nat.mul_pos hR hSpos) (Nat.le_add_right _ _)
        simpa [Nat.mul_pos hR hSpos] using hflag 0 hm0
      · rw [bitFalseFCon_holds]
        intro r hr
        have hm : 1 + r < P.R * P.S + P.smax := by
          have : 1 + r < P.S := by omega
          have : P.S ≤ P.R * P.S := Nat.le_mul_of_pos_left P.S hR
          omega
        have hre : P.gOff + P.cs + 2 + r * P.cs = P.gOff + (1 + r) * P.cs + 2 := by
          rw [Nat.add_mul]; omega
        rw [hre, hflag (1 + r) hm, Nat.mod_eq_of_lt (by omega)]
        simp
      · rw [bitsEq2FCon_holds]
        intro r hr
        have hm1 : r < P.R * P.S + P.smax := by
          have : (P.R - 1) * P.S ≤ P.R * P.S := Nat.mul_le_mul_right P.S (by omega)
          omega
        have hm2 : r + P.S < P.R * P.S + P.smax := by omega
        have hre1 : P.gOff + 2 + r * P.cs = P.gOff + r * P.cs + 2 := by omega
        have hre2 : P.gOff + P.S * P.cs + 2 + r * P.cs =
            P.gOff + (r + P.S) * P.cs + 2 := by
          rw [Nat.add_mul]; omega
        rw [hre1, hre2, hflag r hm1, hflag (r + P.S) hm2]
        have hr1 : r < P.R * P.S := by
          have : (P.R - 1) * P.S ≤ P.R * P.S := Nat.mul_le_mul_right P.S (by omega)
          omega
        have hr2 : r + P.S < P.R * P.S := by omega
        simp [hr1, hr2]
      · rw [bitFalseFCon_holds]
        intro r hr
        have hm : P.R * P.S + r < P.R * P.S + P.smax := by omega
        have hre : P.gOff + P.R * P.S * P.cs + 2 + r * P.cs =
            P.gOff + (P.R * P.S + r) * P.cs + 2 := by
          rw [Nat.add_mul]; omega
        rw [hre, hflag (P.R * P.S + r) hm]
        simp [show ¬ P.R * P.S + r < P.R * P.S by omega]
      · rw [srcPrefixFCon_holds]
        intro r hr
        have hr1 : r < P.srcLen := lt_of_lt_of_le hr (min_le_left _ _)
        have hr2 : r < P.S + P.smax := lt_of_lt_of_le hr (min_le_right _ _)
        have hm : (P.R - 1) * P.S + r < P.R * P.S + P.smax := by omega
        rw [hval _ hm, hmark _ hm, gridVM_of_ge P src sh (Nat.le_add_right _ _)]
        simp [src, hr1, show r ≠ P.srcLen by omega]
      · rw [srcMarkFCon_holds P w (by omega)]
        have hm : (P.R - 1) * P.S + P.srcLen < P.R * P.S + P.smax := by omega
        rw [hval _ hm, hmark _ hm, gridVM_of_ge P src sh (Nat.le_add_right _ _)]
        simp
      · rw [srcTailFCon_holds]
        intro r hr
        have hm : (P.R - 1) * P.S + (P.srcLen + 1 + r) < P.R * P.S + P.smax := by omega
        rw [hval _ hm, hmark _ hm, gridVM_of_ge P src sh (Nat.le_add_right _ _)]
        simp [show ¬ P.srcLen + 1 + r < P.srcLen by omega,
          show P.srcLen + 1 + r ≠ P.srcLen by omega]
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hC
      rw [List.mem_range] at hc
      rw [shiftCopyFCon_holds]
      intro r hr hsc_eq
      have hm1 : r < P.R * P.S + P.smax := by
        have : (P.R - 1) * P.S ≤ P.R * P.S := Nat.mul_le_mul_right P.S (by omega)
        omega
      have hm2 : r + (P.S + c) < P.R * P.S + P.smax := by omega
      have hnat : bitsNat P.sb (fun t => w.getD (P.gOff + r * P.cs + (3 + t.1)) false) =
          sh (r / P.S) := by
        refine bitsNat_eq_of_testBit (bitsVal_lt _ _ _) fun t => ?_
        simpa [hr] using hsc r hm1 t
      rw [hnat] at hsc_eq
      rw [hval r hm1, hmark r hm1, hval _ hm2, hmark _ hm2, gridVM_of_lt P src sh hr]
      have hstep : r + P.S + sh (r / P.S) = r + (P.S + c) := by omega
      rw [hstep]
      exact ⟨rfl, rfl⟩
  · intro C hC
    by_cases hsb : 0 < P.sb
    · simp only [gridScCons, hsb, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl | rfl
      · rw [scSeedFCon_holds P w hSpos]
        intro b hb t
        have hm : b * P.S < (P.R - 1) * P.S := by
          have h1 : b * P.S + P.S = (b + 1) * P.S := by rw [Nat.add_one_mul]
          have h2 : (b + 1) * P.S ≤ (P.R - 1) * P.S := Nat.mul_le_mul_right P.S hb
          omega
        have hm' : b * P.S < P.R * P.S + P.smax := by
          have : (P.R - 1) * P.S ≤ P.R * P.S := Nat.mul_le_mul_right P.S (by omega)
          omega
        have hdiv : (b * P.S) / P.S = b := Nat.mul_div_cancel b hSpos
        simpa [hm, hdiv] using hsc (b * P.S) hm' t
      · rw [scPropFCon_holds]
        intro m hm hf t
        have hm1 : m + 1 < P.R * P.S + P.smax := by omega
        have hm1_RS : m + 1 < P.R * P.S := by omega
        rw [hflag (m + 1) hm1] at hf
        simp only [hm1_RS, decide_true, Bool.true_and, decide_eq_false_iff_not] at hf
        have hmod : m % P.S + 1 < P.S := by
          by_contra hge
          have hmS : m % P.S < P.S := Nat.mod_lt m hSpos
          have heqS : m % P.S + 1 = P.S := by omega
          have hdiv1 : m = (m / P.S) * P.S + m % P.S := by
            rw [Nat.mul_comm]; exact (Nat.div_add_mod m P.S).symm
          have hmul : m + 1 = (m / P.S + 1) * P.S := by
            rw [Nat.add_one_mul]; omega
          rw [hmul, Nat.mul_mod_left] at hf
          exact hf rfl
        have hdiv_eq : (m + 1) / P.S = m / P.S := by
          have h1 : m = (m / P.S) * P.S + m % P.S := by
            rw [Nat.mul_comm]; exact (Nat.div_add_mod m P.S).symm
          have h2 : m + 1 = (m / P.S) * P.S + (m % P.S + 1) := by omega
          rw [h2, mul_add_div_of_lt hmod]
        have hm1_lt : m + 1 < (P.R - 1) * P.S := by
          have hdivm : m / P.S < P.R - 1 := (Nat.div_lt_iff_lt_mul hSpos).mpr hm
          rw [← Nat.div_lt_iff_lt_mul hSpos, hdiv_eq]
          exact hdivm
        have hm' : m < P.R * P.S + P.smax := by omega
        rw [hsc m hm' t, hsc (m + 1) hm1 t]
        simp [hm, hm1_lt, hdiv_eq]
      · rw [scZeroFCon_holds]
        intro k hk t
        have hm : (P.R - 1) * P.S + k < P.R * P.S + P.smax := by omega
        simpa [show ¬ (P.R - 1) * P.S + k < (P.R - 1) * P.S by omega] using
          hsc ((P.R - 1) * P.S + k) hm t
    · simp [gridScCons, hsb] at hC

lemma gridCons_holds_iff (P : GridParams) (w : List Bool) (hR : 1 ≤ P.R)
    (hS : P.smax < P.S) (hsrc : P.srcLen < P.S)
    (hsmax : ∀ b < P.R - 1, P.sh w b ≤ P.smax)
    (_hsrcOut : ∀ k < P.srcLen, P.srcOff + k < P.gOff ∨ P.gOff + P.size ≤ P.srcOff + k)
    (_hshOut : ∀ b < P.R - 1, ∀ t < P.sb,
      P.shOff + b * P.shStr + t < P.gOff ∨ P.gOff + P.size ≤ P.shOff + b * P.shStr + t) :
    FCons.Holds (gridCons P) w ↔
      RegionEq w P.gOff P.size (gridFill P (fun k => w.getD (P.srcOff + k) false) (P.sh w)) := by
  constructor
  · intro h
    rw [gridCons, holds_filter_pos, gridRawCons, FCons.holds_append,
      FCons.holds_map_shiftTag] at h
    have hSpos : 0 < P.S := by omega
    have hflag := flag_of_holds P w hSpos h.1
    have hvm := valMark_all_of_holds P w hR hS hsrc hsmax h.1 h.2
      (P.R * P.S + P.smax)
    intro i hi
    set m := i / P.cs
    set c := i % P.cs
    have hm : m < P.R * P.S + P.smax := (Nat.div_lt_iff_lt_mul P.cs_pos).mpr hi
    have hc : c < P.cs := Nat.mod_lt i P.cs_pos
    have hsplit : m * P.cs + c = i := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod i P.cs
    have hgi : P.gOff + i = P.gOff + m * P.cs + c := by
      rw [← hsplit]; omega
    rw [hgi]
    unfold gridFill
    dsimp only
    change _ = if c = 0 then (gridVM P (fun k => w.getD (P.srcOff + k) false) (P.sh w) m).1
      else if c = 1 then (gridVM P (fun k => w.getD (P.srcOff + k) false) (P.sh w) m).2
      else if c = 2 then decide (m < P.R * P.S) && decide (m % P.S = 0)
      else decide (m < (P.R - 1) * P.S) && (P.sh w (m / P.S)).testBit (c - 3)
    by_cases hc0 : c = 0
    · simp only [hc0, ↓reduceIte, Nat.add_zero]
      exact (hvm m hm (Nat.sub_le _ _)).1
    · by_cases hc1 : c = 1
      · simp only [hc1, ↓reduceIte]
        exact (hvm m hm (Nat.sub_le _ _)).2
      · by_cases hc2 : c = 2
        · simp only [hc2, ↓reduceIte]
          exact hflag m hm
        · simp only [hc0, hc1, hc2, ↓reduceIte]
          have hsb : 0 < P.sb := by
            simp only [GridParams.cs] at hc
            omega
          have ht : c - 3 < P.sb := by
            simp only [GridParams.cs] at hc
            omega
          have hre : P.gOff + m * P.cs + c = P.gOff + m * P.cs + (3 + (c - 3)) := by
            congr 1; omega
          rw [hre]
          have hsc := sc_of_holds P w hR hSpos hsb h.1 h.2 m hm ⟨c - 3, ht⟩
          simpa using hsc
  · exact holds_of_regionEq P w hR hS hsrc hsmax

end Superlinear.CompressionBridge
