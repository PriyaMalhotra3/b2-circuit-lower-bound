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
# Counter / Finite-Automaton Gadget for Running Sums (`compression.md §§1, 8`)

Generic serial tableau gadget with payload width `CS`, per-block input width `q`, and local
transition rule `F : firstCol → lastBlock → left → up → rowIn → payload`.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

/-! ## Layout and Fixed Check Library -/

/-- Local transition rule of a serial tableau:
`(firstCol, lastBlock, left, up, rowIn) ↦ payload`. -/
abbrev SerialRule (CS q : ℕ) : Type :=
  Bool → Bool → (Fin CS → Bool) → (Fin CS → Bool) → (Fin q → Bool) → (Fin CS → Bool)

/-- Layout parameters for a serial tableau of `R` blocks of `W` cells. -/
structure SerialLayout where
  R : ℕ
  W : ℕ
  gOff : ℕ
  inOff : ℕ
  inStr : ℕ
  deriving DecidableEq, Repr

/-- Number of wire bits per cell: `CS` payload bits, then `firstCol` and `lastBlock` flags. -/
def serialCellSize (CS : ℕ) : ℕ := CS + 2

/-- Input vector of width `q` for block `b`, read from `w` at `L.inOff + b * L.inStr`. -/
def serialRowIn (L : SerialLayout) (q : ℕ) (w : List Bool) (b : ℕ) : Fin q → Bool :=
  fun j => w.getD (L.inOff + b * L.inStr + j) false

/-- Check bit `0` is `false`. -/
def serialNotCheck : Σ n : ℕ, (Fin n → Bool) → Bool :=
  ⟨1, fun x => !(x ⟨0, by omega⟩)⟩

/-- Check bit `0` is `true`. -/
def serialIdCheck : Σ n : ℕ, (Fin n → Bool) → Bool :=
  ⟨1, fun x => x ⟨0, by omega⟩⟩

/-- Check bits `0` and `1` are equal. -/
def serialEqCheck : Σ n : ℕ, (Fin n → Bool) → Bool :=
  ⟨2, fun x => x ⟨0, by omega⟩ == x ⟨1, by omega⟩⟩

/-- Check cell `(R - 1, 0)`: `lastBlock` is `true` and payload matches `F true true 0 0 0`. -/
def serialLastCol0Check (CS q : ℕ) (F : SerialRule CS q) :
    Σ n : ℕ, (Fin n → Bool) → Bool :=
  ⟨1 + CS, fun x =>
    let pay : Fin CS → Bool := fun c => x ⟨1 + c.1, by omega⟩
    let rhs := F true true (fun _ => false) (fun _ => false) (fun _ => false)
    x ⟨0, by omega⟩ && decide (∀ c : Fin CS, pay c = rhs c)⟩

/-- Check cell `(R - 1, i)` (`i > 0`): `lastBlock` is `true` and payload matches
`F false true left 0 0`. -/
def serialLastRestCheck (CS q : ℕ) (F : SerialRule CS q) :
    Σ n : ℕ, (Fin n → Bool) → Bool :=
  ⟨1 + CS + CS, fun x =>
    let pay : Fin CS → Bool := fun c => x ⟨1 + c.1, by omega⟩
    let left : Fin CS → Bool := fun c => x ⟨1 + CS + c.1, by omega⟩
    let rhs := F false true left (fun _ => false) (fun _ => false)
    x ⟨0, by omega⟩ && decide (∀ c : Fin CS, pay c = rhs c)⟩

/-- Check cell `(b, 0)` (`b < R - 1`): `firstCol` is `true` and payload matches
`F true false 0 up rowIn`. -/
def serialCol0Check (CS q : ℕ) (F : SerialRule CS q) :
    Σ n : ℕ, (Fin n → Bool) → Bool :=
  ⟨1 + CS + CS + q, fun x =>
    let pay : Fin CS → Bool := fun c => x ⟨1 + c.1, by omega⟩
    let up : Fin CS → Bool := fun c => x ⟨1 + CS + c.1, by omega⟩
    let row : Fin q → Bool := fun j => x ⟨1 + CS + CS + j.1, by omega⟩
    let rhs := F true false (fun _ => false) up row
    x ⟨0, by omega⟩ && decide (∀ c : Fin CS, pay c = rhs c)⟩

/-- Check generic cell `m` (`0 < m < (R - 1) * W`): if `firstCol` is `false`, payload matches
`F false false left up 0`. -/
def serialGenericCheck (CS q : ℕ) (F : SerialRule CS q) :
    Σ n : ℕ, (Fin n → Bool) → Bool :=
  ⟨1 + CS + CS + CS, fun x =>
    let pay : Fin CS → Bool := fun c => x ⟨1 + c.1, by omega⟩
    let left : Fin CS → Bool := fun c => x ⟨1 + CS + c.1, by omega⟩
    let up : Fin CS → Bool := fun c => x ⟨1 + CS + CS + c.1, by omega⟩
    let rhs := F false false left up (fun _ => false)
    x ⟨0, by omega⟩ || decide (∀ c : Fin CS, pay c = rhs c)⟩

/-- Fixed check library for a serial tableau with payload width `CS`, input width `q`, and
rule `F`. -/
def serialLib (CS q : ℕ) (F : SerialRule CS q) : FLib :=
  [ serialNotCheck,
    serialIdCheck,
    serialEqCheck,
    serialLastCol0Check CS q F,
    serialLastRestCheck CS q F,
    serialCol0Check CS q F,
    serialGenericCheck CS q F ]

/-- Every entry in `serialLib` has positive input arity. -/
lemma serialLib_pos (CS q : ℕ) (F : SerialRule CS q) :
    ∀ p ∈ serialLib CS q F, 0 < p.1 := by
  intro p hp
  simp only [serialLib, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [serialNotCheck, serialIdCheck, serialEqCheck,
      serialLastCol0Check, serialLastRestCheck, serialCol0Check, serialGenericCheck]

/-! ## Constraint Constructors and Bounds Helpers -/

/-- Construct an `FCon` from library entry `p`, zeroing offsets when `count = 0` and strides
when `count ≤ 1`. -/
def mkSerialCon (p : Σ n : ℕ, (Fin n → Bool) → Bool) (tag count : ℕ)
    (off stride : Fin p.1 → ℕ) : FCon :=
  { n := p.1
    f := p.2
    count := count
    off := if count = 0 then fun _ => 0 else off
    stride := if count ≤ 1 then fun _ => 0 else stride
    tag := tag }

lemma mkSerialCon_holds_iff (p : Σ n : ℕ, (Fin n → Bool) → Bool) (tag count : ℕ)
    (off stride : Fin p.1 → ℕ) (w : List Bool) :
    (mkSerialCon p tag count off stride).Holds w ↔
      ∀ r < count, p.2 (fun j => w.getD (off j + r * stride j) false) = true := by
  unfold FCon.Holds FCon.input mkSerialCon
  dsimp only
  by_cases h0 : count = 0
  · subst h0; simp
  · by_cases h1 : count ≤ 1
    · rw [if_neg h0, if_pos h1]
      constructor
      · intro h r hr
        have hr0 : r = 0 := by omega
        subst hr0
        simpa using h 0 hr
      · intro h r hr
        have hr0 : r = 0 := by omega
        subst hr0
        simpa using h 0 hr
    · rw [if_neg h0, if_neg h1]

lemma mkSerialCon_inBounds_iff (p : Σ n : ℕ, (Fin n → Bool) → Bool) (tag count : ℕ)
    (off stride : Fin p.1 → ℕ) (N : ℕ) :
    (mkSerialCon p tag count off stride).InBounds N ↔
      ∀ j, ∀ r < count, off j + r * stride j < N := by
  unfold FCon.InBounds mkSerialCon
  dsimp only
  by_cases h0 : count = 0
  · subst h0; simp
  · by_cases h1 : count ≤ 1
    · rw [if_neg h0, if_pos h1]
      constructor
      · intro h j r hr
        have hr0 : r = 0 := by omega
        subst hr0
        simpa using (h j).2.2 0 hr
      · intro h j
        have hj : off j < N := by simpa using h j 0 (by omega)
        refine ⟨by omega, by omega, fun r hr => ?_⟩
        have hr0 : r = 0 := by omega
        subst hr0
        simpa using hj
    · rw [if_neg h0, if_neg h1]
      constructor
      · intro h j r hr
        exact (h j).2.2 r hr
      · intro h j
        have h0' : off j < N := by simpa using h j 0 (by omega)
        have h1' : off j + stride j < N := by simpa using h j 1 (by omega)
        refine ⟨by omega, by omega, h j⟩

/-- Offset selector over four contiguous segments of sizes `1`, `CS`, `CS`, and `M`. -/
def seg4Off (a0 a1 a2 a3 CS k : ℕ) : ℕ :=
  if k = 0 then a0
  else if k < 1 + CS then a1 + (k - 1)
  else if k < 1 + CS + CS then a2 + (k - (1 + CS))
  else a3 + (k - (1 + CS + CS))

@[simp] lemma seg4Off_zero (a0 a1 a2 a3 CS : ℕ) :
    seg4Off a0 a1 a2 a3 CS 0 = a0 := rfl

lemma seg4Off_seg1 (a0 a1 a2 a3 CS : ℕ) {c : ℕ} (hc : c < CS) :
    seg4Off a0 a1 a2 a3 CS (1 + c) = a1 + c := by
  unfold seg4Off; split_ifs <;> omega

lemma seg4Off_seg2 (a0 a1 a2 a3 CS : ℕ) {c : ℕ} (hc : c < CS) :
    seg4Off a0 a1 a2 a3 CS (1 + CS + c) = a2 + c := by
  unfold seg4Off; split_ifs <;> omega

lemma seg4Off_seg3 (a0 a1 a2 a3 CS t : ℕ) :
    seg4Off a0 a1 a2 a3 CS (1 + CS + CS + t) = a3 + t := by
  unfold seg4Off; split_ifs <;> omega

lemma seg4Off_add_lt {a0 a1 a2 a3 CS k r s0 s3 N : ℕ}
    (h0 : k = 0 → a0 + r * s0 < N)
    (h1 : ∀ c < CS, k = 1 + c → a1 + c + r * s0 < N)
    (h2 : ∀ c < CS, k = 1 + CS + c → a2 + c + r * s0 < N)
    (h3 : ∀ t, k = 1 + CS + CS + t → a3 + t + r * s3 < N) :
    seg4Off a0 a1 a2 a3 CS k + r * (if k < 1 + CS + CS then s0 else s3) < N := by
  by_cases hk0 : k = 0
  · subst hk0; simpa using h0 rfl
  · by_cases hk1 : k < 1 + CS
    · rw [if_pos (by omega)]
      have hkeq : k = 1 + (k - 1) := by omega
      rw [hkeq, seg4Off_seg1 _ _ _ _ _ (by omega)]
      exact h1 (k - 1) (by omega) hkeq
    · by_cases hk2 : k < 1 + CS + CS
      · rw [if_pos hk2]
        have hkeq : k = 1 + CS + (k - (1 + CS)) := by omega
        rw [hkeq, seg4Off_seg2 _ _ _ _ _ (by omega)]
        exact h2 (k - (1 + CS)) (by omega) hkeq
      · rw [if_neg hk2]
        have hkeq : k = 1 + CS + CS + (k - (1 + CS + CS)) := by omega
        rw [hkeq, seg4Off_seg3]
        exact h3 (k - (1 + CS + CS)) hkeq

lemma cellBit_lt {L : SerialLayout} {CS N m t : ℕ}
    (hg : L.gOff + L.R * L.W * (CS + 2) ≤ N) (hm : m < L.R * L.W) (ht : t < CS + 2) :
    L.gOff + m * (CS + 2) + t < N := by
  have h1 : m * (CS + 2) + t < (m + 1) * (CS + 2) := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have h2 : (m + 1) * (CS + 2) ≤ L.R * L.W * (CS + 2) :=
    Nat.mul_le_mul_right (CS + 2) hm
  omega

/-! ## Serial Tableau Constraints -/

/-- `lastBlock = false` on all cells with block `< R - 1`. -/
def serialLbFalseCon (CS : ℕ) (L : SerialLayout) : FCon :=
  mkSerialCon serialNotCheck 0 ((L.R - 1) * L.W)
    (fun _ => L.gOff + CS + 1) (fun _ => serialCellSize CS)

/-- `lastBlock = true` on all cells of block `R - 1`. -/
def serialLbTrueCon (CS : ℕ) (L : SerialLayout) : FCon :=
  mkSerialCon serialIdCheck 1 (if L.R = 0 then 0 else L.W)
    (fun _ => L.gOff + (L.R - 1) * L.W * serialCellSize CS + CS + 1)
    (fun _ => serialCellSize CS)

/-- `firstCol = true` at cell `(0, 0)`. -/
def serialFcHeadCon (CS : ℕ) (L : SerialLayout) : FCon :=
  mkSerialCon serialIdCheck 1 (if L.R = 0 ∨ L.W = 0 then 0 else 1)
    (fun _ => L.gOff + CS) (fun _ => 0)

/-- `firstCol = false` at cells `(0, 1 .. W - 1)`. -/
def serialFcRow0Con (CS : ℕ) (L : SerialLayout) : FCon :=
  mkSerialCon serialNotCheck 0 (if L.R = 0 then 0 else L.W - 1)
    (fun _ => L.gOff + serialCellSize CS + CS) (fun _ => serialCellSize CS)

/-- Vertical propagation `firstCol (m + W) = firstCol m` for `m < (R - 1) * W`. -/
def serialFcPropCon (CS : ℕ) (L : SerialLayout) : FCon :=
  mkSerialCon serialEqCheck 2 ((L.R - 1) * L.W)
    (fun j => if j.1 = 0 then L.gOff + CS else L.gOff + L.W * serialCellSize CS + CS)
    (fun _ => serialCellSize CS)

/-- Payload constraint for cell `(R - 1, 0)`. -/
def serialLastCol0Con (CS q : ℕ) (F : SerialRule CS q) (L : SerialLayout) : FCon :=
  let base := L.gOff + (L.R - 1) * L.W * serialCellSize CS
  mkSerialCon (serialLastCol0Check CS q F) 3 (if L.R = 0 ∨ L.W = 0 then 0 else 1)
    (fun j => seg4Off (base + CS + 1) base 0 0 CS j.1) (fun _ => 0)

/-- Payload constraints for cells `(R - 1, 1 .. W - 1)`. -/
def serialLastRestCon (CS q : ℕ) (F : SerialRule CS q) (L : SerialLayout) : FCon :=
  let cs := serialCellSize CS
  let prev := L.gOff + (L.R - 1) * L.W * cs
  let cur := L.gOff + ((L.R - 1) * L.W + 1) * cs
  mkSerialCon (serialLastRestCheck CS q F) 4 (if L.R = 0 then 0 else L.W - 1)
    (fun j => seg4Off (cur + CS + 1) cur prev 0 CS j.1) (fun _ => cs)

/-- Payload constraints for column `0` of blocks `0 .. R - 2`. -/
def serialCol0Con (CS q : ℕ) (F : SerialRule CS q) (L : SerialLayout) : FCon :=
  let cs := serialCellSize CS
  mkSerialCon (serialCol0Check CS q F) 5 (if L.W = 0 then 0 else L.R - 1)
    (fun j => seg4Off (L.gOff + CS) L.gOff (L.gOff + L.W * cs) L.inOff CS j.1)
    (fun j => if j.1 < 1 + CS + CS then L.W * cs else L.inStr)

/-- Generic payload constraint for interior cells `m = 1 .. (R - 1) * W - 1`. -/
def serialGenericCon (CS q : ℕ) (F : SerialRule CS q) (L : SerialLayout) : FCon :=
  let cs := serialCellSize CS
  mkSerialCon (serialGenericCheck CS q F) 6 ((L.R - 1) * L.W - 1)
    (fun j => seg4Off (L.gOff + cs + CS) (L.gOff + cs) L.gOff
      (L.gOff + (L.W + 1) * cs) CS j.1)
    (fun _ => cs)

/-- Constant upper bound on the number of constraints emitted by `serialCons`. -/
def serialNumOps : ℕ := 9

/-- List of `FCon` constraints enforcing the serial tableau on `L`. -/
def serialCons (CS q : ℕ) (F : SerialRule CS q) (L : SerialLayout) : List FCon :=
  [ serialLbFalseCon CS L,
    serialLbTrueCon CS L,
    serialFcHeadCon CS L,
    serialFcRow0Con CS L,
    serialFcPropCon CS L,
    serialLastCol0Con CS q F L,
    serialLastRestCon CS q F L,
    serialCol0Con CS q F L,
    serialGenericCon CS q F L ]

/-- Every constraint in `serialCons` is tagged in `serialLib` with positive arity. -/
lemma serialCons_tagged (CS q : ℕ) (F : SerialRule CS q) (L : SerialLayout) :
    FCons.Tagged (serialLib CS q F) (serialCons CS q F L) := by
  intro C hC
  simp only [serialCons, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [serialLib, serialLbFalseCon, serialLbTrueCon, serialFcHeadCon, serialFcRow0Con,
      serialFcPropCon, serialLastCol0Con, serialLastRestCon, serialCol0Con, serialGenericCon,
      mkSerialCon, serialNotCheck, serialIdCheck, serialEqCheck,
      serialLastCol0Check, serialLastRestCheck, serialCol0Check, serialGenericCheck]

/-- The number of constraints emitted by `serialCons` is at most `serialNumOps`. -/
lemma serialCons_length (CS q : ℕ) (F : SerialRule CS q) (L : SerialLayout) :
    (serialCons CS q F L).length ≤ serialNumOps := by
  simp [serialCons, serialNumOps]

/-- All constraints in `serialCons` stay strictly below `N` when the tableau region and
input slice `[inOff, inOff + (R - 1) * inStr + q)` lie below `N`. -/
lemma serialCons_inBounds (CS q : ℕ) (F : SerialRule CS q) (L : SerialLayout) (N : ℕ)
    (hg : L.gOff + L.R * L.W * (CS + 2) ≤ N)
    (hin : L.inOff + (L.R - 1) * L.inStr + q ≤ N) :
    FCons.InBounds (serialCons CS q F L) N := by
  by_cases hzero : L.R = 0 ∨ L.W = 0
  · intro C hC
    simp only [serialCons, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · dsimp only [serialLbFalseCon, serialLbTrueCon, serialFcHeadCon, serialFcRow0Con,
          serialFcPropCon, serialLastCol0Con, serialLastRestCon, serialCol0Con, serialGenericCon]
        rw [mkSerialCon_inBounds_iff]
        intro j r hr
        rcases hzero with h0 | h0 <;> simp [h0] at hr
  have hR : 1 ≤ L.R := by omega
  have hW : 1 ≤ L.W := by omega
  have hRW_split : (L.R - 1) * L.W + L.W = L.R * L.W := by
    rw [← Nat.succ_mul]
    congr 1
    omega
  intro C hC
  simp only [serialCons, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · dsimp only [serialLbFalseCon]
    rw [mkSerialCon_inBounds_iff]
    intro _ r hr
    have hm : r < L.R * L.W := by omega
    have heq : L.gOff + CS + 1 + r * serialCellSize CS = L.gOff + r * (CS + 2) + (CS + 1) := by
      unfold serialCellSize; omega
    rw [heq]; exact cellBit_lt hg hm (by omega)
  · dsimp only [serialLbTrueCon]
    rw [mkSerialCon_inBounds_iff]
    intro _ r hr
    rw [if_neg (by omega)] at hr
    have hm : (L.R - 1) * L.W + r < L.R * L.W := by omega
    have heq : L.gOff + (L.R - 1) * L.W * serialCellSize CS + CS + 1 + r * serialCellSize CS =
        L.gOff + ((L.R - 1) * L.W + r) * (CS + 2) + (CS + 1) := by
      unfold serialCellSize; rw [Nat.add_mul]; omega
    rw [heq]; exact cellBit_lt hg hm (by omega)
  · dsimp only [serialFcHeadCon]
    rw [mkSerialCon_inBounds_iff]
    intro _ r hr
    rw [if_neg hzero] at hr
    have hm : 0 < L.R * L.W := Nat.mul_pos hR hW
    have heq : L.gOff + CS + r * 0 = L.gOff + 0 * (CS + 2) + CS := by simp
    rw [heq]; exact cellBit_lt hg hm (by omega)
  · dsimp only [serialFcRow0Con]
    rw [mkSerialCon_inBounds_iff]
    intro _ r hr
    rw [if_neg (by omega)] at hr
    have hWle : L.W ≤ L.R * L.W := by
      simpa using Nat.mul_le_mul_right L.W hR
    have hm : r + 1 < L.R * L.W := by omega
    have heq : L.gOff + serialCellSize CS + CS + r * serialCellSize CS =
        L.gOff + (r + 1) * (CS + 2) + CS := by
      unfold serialCellSize; rw [Nat.add_mul, Nat.one_mul]; omega
    rw [heq]; exact cellBit_lt hg hm (by omega)
  · dsimp only [serialFcPropCon]
    rw [mkSerialCon_inBounds_iff]
    intro j r hr
    split_ifs
    · have hm : r < L.R * L.W := by omega
      have heq : L.gOff + CS + r * serialCellSize CS = L.gOff + r * (CS + 2) + CS := by
        unfold serialCellSize; omega
      rw [heq]; exact cellBit_lt hg hm (by omega)
    · have hm : r + L.W < L.R * L.W := by omega
      have heq : L.gOff + L.W * serialCellSize CS + CS + r * serialCellSize CS =
          L.gOff + (r + L.W) * (CS + 2) + CS := by
        unfold serialCellSize; rw [Nat.add_mul]; omega
      rw [heq]; exact cellBit_lt hg hm (by omega)
  · dsimp only [serialLastCol0Con]
    rw [mkSerialCon_inBounds_iff]
    intro j r hr
    rw [if_neg hzero] at hr
    have hm : (L.R - 1) * L.W < L.R * L.W := by omega
    have hj : j.1 < 1 + CS := j.2
    have h0 : L.gOff + (L.R - 1) * L.W * serialCellSize CS + CS + 1 + r * 0 < N := by
      simpa [serialCellSize, Nat.add_assoc] using cellBit_lt hg hm (by omega : CS + 1 < CS + 2)
    have h1 : ∀ c < CS, L.gOff + (L.R - 1) * L.W * serialCellSize CS + c + r * 0 < N := by
      intro c hc
      simpa [serialCellSize] using cellBit_lt hg hm (by omega : c < CS + 2)
    have hlt := seg4Off_add_lt (a2 := 0) (a3 := 0) (k := j.1) (s3 := 0)
      (fun _ => h0) (fun c hc _ => h1 c hc)
      (fun _ _ h => absurd h (by omega)) (fun _ h => absurd h (by omega))
    simpa only [ite_self] using hlt
  · dsimp only [serialLastRestCon]
    rw [mkSerialCon_inBounds_iff]
    intro j r hr
    rw [if_neg (by omega)] at hr
    have hm1 : (L.R - 1) * L.W + (r + 1) < L.R * L.W := by omega
    have hm2 : (L.R - 1) * L.W + r < L.R * L.W := by omega
    have hj : j.1 < 1 + CS + CS := j.2
    have h0 : L.gOff + ((L.R - 1) * L.W + 1) * serialCellSize CS + CS + 1 +
        r * serialCellSize CS < N := by
      have heq : L.gOff + ((L.R - 1) * L.W + 1) * serialCellSize CS + CS + 1 +
          r * serialCellSize CS =
          L.gOff + ((L.R - 1) * L.W + (r + 1)) * (CS + 2) + (CS + 1) := by
        unfold serialCellSize; rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      rw [heq]; exact cellBit_lt hg hm1 (by omega)
    have h1 : ∀ c < CS, L.gOff + ((L.R - 1) * L.W + 1) * serialCellSize CS + c +
        r * serialCellSize CS < N := by
      intro c hc
      have heq : L.gOff + ((L.R - 1) * L.W + 1) * serialCellSize CS + c +
          r * serialCellSize CS =
          L.gOff + ((L.R - 1) * L.W + (r + 1)) * (CS + 2) + c := by
        unfold serialCellSize; rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      rw [heq]; exact cellBit_lt hg hm1 (by omega)
    have h2 : ∀ c < CS, L.gOff + (L.R - 1) * L.W * serialCellSize CS + c +
        r * serialCellSize CS < N := by
      intro c hc
      have heq : L.gOff + (L.R - 1) * L.W * serialCellSize CS + c + r * serialCellSize CS =
          L.gOff + ((L.R - 1) * L.W + r) * (CS + 2) + c := by
        unfold serialCellSize; rw [Nat.add_mul]; omega
      rw [heq]; exact cellBit_lt hg hm2 (by omega)
    have hlt := seg4Off_add_lt (a3 := 0) (k := j.1) (s3 := serialCellSize CS) (fun _ => h0)
      (fun c hc _ => h1 c hc) (fun c hc _ => h2 c hc) (fun _ h => absurd h (by omega))
    simpa only [ite_self] using hlt
  · dsimp only [serialCol0Con]
    rw [mkSerialCon_inBounds_iff]
    intro j r hr
    rw [if_neg (by omega)] at hr
    have hm1 : r * L.W < L.R * L.W := Nat.mul_lt_mul_of_pos_right (by omega) hW
    have hm2 : (r + 1) * L.W < L.R * L.W := Nat.mul_lt_mul_of_pos_right (by omega) hW
    have hj : j.1 < 1 + CS + CS + q := j.2
    have h0 : L.gOff + CS + r * (L.W * serialCellSize CS) < N := by
      have heq : L.gOff + CS + r * (L.W * serialCellSize CS) =
          L.gOff + (r * L.W) * (CS + 2) + CS := by
        unfold serialCellSize; rw [Nat.mul_assoc]; omega
      rw [heq]; exact cellBit_lt hg hm1 (by omega)
    have h1 : ∀ c < CS, L.gOff + c + r * (L.W * serialCellSize CS) < N := by
      intro c hc
      have heq : L.gOff + c + r * (L.W * serialCellSize CS) =
          L.gOff + (r * L.W) * (CS + 2) + c := by
        unfold serialCellSize; rw [Nat.mul_assoc]; omega
      rw [heq]; exact cellBit_lt hg hm1 (by omega)
    have h2 : ∀ c < CS, L.gOff + L.W * serialCellSize CS + c +
        r * (L.W * serialCellSize CS) < N := by
      intro c hc
      have heq : L.gOff + L.W * serialCellSize CS + c + r * (L.W * serialCellSize CS) =
          L.gOff + ((r + 1) * L.W) * (CS + 2) + c := by
        unfold serialCellSize
        rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_assoc]; omega
      rw [heq]; exact cellBit_lt hg hm2 (by omega)
    have h3 : ∀ t < q, L.inOff + t + r * L.inStr < N := by
      intro t ht
      have hmul : r * L.inStr ≤ (L.R - 1) * L.inStr :=
        Nat.mul_le_mul_right L.inStr (by omega)
      omega
    exact seg4Off_add_lt (k := j.1) (fun _ => h0) (fun c hc _ => h1 c hc)
      (fun c hc _ => h2 c hc) (fun t ht => h3 t (by omega))
  · dsimp only [serialGenericCon]
    rw [mkSerialCon_inBounds_iff]
    intro j r hr
    have hm1 : r + 1 < L.R * L.W := by omega
    have hm2 : r < L.R * L.W := by omega
    have hm3 : r + 1 + L.W < L.R * L.W := by omega
    have hj : j.1 < 1 + CS + CS + CS := j.2
    have h0 : L.gOff + serialCellSize CS + CS + r * serialCellSize CS < N := by
      have heq : L.gOff + serialCellSize CS + CS + r * serialCellSize CS =
          L.gOff + (r + 1) * (CS + 2) + CS := by
        unfold serialCellSize; rw [Nat.add_mul, Nat.one_mul]; omega
      rw [heq]; exact cellBit_lt hg hm1 (by omega)
    have h1 : ∀ c < CS, L.gOff + serialCellSize CS + c + r * serialCellSize CS < N := by
      intro c hc
      have heq : L.gOff + serialCellSize CS + c + r * serialCellSize CS =
          L.gOff + (r + 1) * (CS + 2) + c := by
        unfold serialCellSize; rw [Nat.add_mul, Nat.one_mul]; omega
      rw [heq]; exact cellBit_lt hg hm1 (by omega)
    have h2 : ∀ c < CS, L.gOff + c + r * serialCellSize CS < N := by
      intro c hc
      have heq : L.gOff + c + r * serialCellSize CS = L.gOff + r * (CS + 2) + c := by
        unfold serialCellSize; omega
      rw [heq]; exact cellBit_lt hg hm2 (by omega)
    have h3 : ∀ c < CS, L.gOff + (L.W + 1) * serialCellSize CS + c + r * serialCellSize CS < N := by
      intro c hc
      have heq : L.gOff + (L.W + 1) * serialCellSize CS + c + r * serialCellSize CS =
          L.gOff + (r + 1 + L.W) * (CS + 2) + c := by
        unfold serialCellSize
        rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      rw [heq]; exact cellBit_lt hg hm3 (by omega)
    have hlt := seg4Off_add_lt (k := j.1) (s3 := serialCellSize CS) (fun _ => h0)
      (fun c hc _ => h1 c hc) (fun c hc _ => h2 c hc) (fun c hc => h3 c (by omega))
    simpa only [ite_self] using hlt

/-! ## Canonical Tableau Payload and Bit Encoding -/

/-- Left-to-right column recursion for one block of the serial tableau. -/
def serialColFill (CS q : ℕ) (F : SerialRule CS q) (isLast : Bool)
    (up : ℕ → Fin CS → Bool) (row : Fin q → Bool) : ℕ → (Fin CS → Bool)
  | 0 => F true isLast (fun _ => false) (up 0) (if isLast then fun _ => false else row)
  | i + 1 => F false isLast (serialColFill CS q F isLast up row i) (up (i + 1)) (fun _ => false)

/-- Top-down block recursion indexed by `d = (R - 1) - b`. -/
def serialDown (CS q : ℕ) (F : SerialRule CS q) (R : ℕ)
    (rowIn : ℕ → Fin q → Bool) : ℕ → ℕ → (Fin CS → Bool)
  | 0 => serialColFill CS q F true (fun _ _ => false) (fun _ => false)
  | d + 1 =>
    let b := R - 1 - (d + 1)
    serialColFill CS q F false (serialDown CS q F R rowIn d) (rowIn b)

/-- Canonical payload of cell `(b, i)` (`b < L.R`, `i < L.W`). -/
def serialFill (CS q : ℕ) (F : SerialRule CS q) (L : SerialLayout)
    (rowIn : ℕ → Fin q → Bool) (b i : ℕ) : Fin CS → Bool :=
  if b < L.R ∧ i < L.W then serialDown CS q F L.R rowIn (L.R - 1 - b) i
  else fun _ => false

/-- Canonical payload satisfies the local transition rule `F` at every cell `(b, i)` with
`b < L.R` and `i < L.W`. -/
theorem serialFill_eq (CS q : ℕ) (F : SerialRule CS q) (L : SerialLayout)
    (rowIn : ℕ → Fin q → Bool) {b i : ℕ} (hb : b < L.R) (hi : i < L.W) :
    serialFill CS q F L rowIn b i =
      F (decide (i = 0)) (decide (b = L.R - 1))
        (if i = 0 then fun _ => false else serialFill CS q F L rowIn b (i - 1))
        (if b = L.R - 1 then fun _ => false else serialFill CS q F L rowIn (b + 1) i)
        (if i = 0 ∧ b ≠ L.R - 1 then rowIn b else fun _ => false) := by
  rw [serialFill, if_pos ⟨hb, hi⟩]
  by_cases hlast : b = L.R - 1
  · have hd : L.R - 1 - b = 0 := by omega
    rw [hd]
    rcases i with _ | i'
    · simp [serialDown, serialColFill, hlast]
    · have hi' : i' < L.W := by omega
      have hRpos : 0 < L.R := by omega
      simp [serialDown, serialColFill, serialFill, hRpos, hi', hlast]
  · have hlt : b + 1 < L.R := by omega
    have hd : L.R - 1 - b = (L.R - 1 - (b + 1)) + 1 := by omega
    have hb_eq : L.R - 1 - ((L.R - 1 - (b + 1)) + 1) = b := by omega
    rw [hd]
    rcases i with _ | i'
    · simp [serialDown, serialColFill, serialFill, hlast, hlt, hb_eq, hi]
    · have hi' : i' < L.W := by omega
      simp [serialDown, serialColFill, serialFill, hlast, hb, hlt, hi', hi, hd]

/-- Relative bit encoding of payloads and `firstCol`/`lastBlock` flags over `[0, R * W * (CS + 2))`.
-/
def serialEnc (CS q : ℕ) (F : SerialRule CS q) (L : SerialLayout)
    (rowIn : ℕ → Fin q → Bool) (idx : ℕ) : Bool :=
  let cs := serialCellSize CS
  let m := idx / cs
  let r := idx % cs
  let b := m / L.W
  let i := m % L.W
  if h : r < CS then serialFill CS q F L rowIn b i ⟨r, h⟩
  else if r = CS then decide (i = 0)
  else decide (b = L.R - 1)

private lemma cell_div_mod (W cs b i t : ℕ) (hi : i < W) (ht : t < cs) :
    ((b * W + i) * cs + t) / cs = b * W + i ∧
      ((b * W + i) * cs + t) % cs = t ∧
      (b * W + i) / W = b ∧ (b * W + i) % W = i := by
  have hcs : 0 < cs := by omega
  have hW : 0 < W := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hcs, Nat.div_eq_of_lt ht, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt hi, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]

/-- Payload bit `c` of cell `(b, i)` in `serialEnc` equals `serialFill CS q F L rowIn b i c`. -/
lemma serialEnc_payload (CS q : ℕ) (F : SerialRule CS q) (L : SerialLayout)
    (rowIn : ℕ → Fin q → Bool) (b : ℕ) {i : ℕ} (hi : i < L.W) (c : Fin CS) :
    serialEnc CS q F L rowIn ((b * L.W + i) * (CS + 2) + c) =
      serialFill CS q F L rowIn b i c := by
  have hdm := cell_div_mod L.W (CS + 2) b i c.1 hi (by omega)
  dsimp only [serialEnc, serialCellSize]
  simp only [hdm.1, hdm.2.1, hdm.2.2.1, hdm.2.2.2, dif_pos c.2]

/-- `firstCol` flag bit of cell `(b, i)` in `serialEnc` equals `decide (i = 0)`. -/
lemma serialEnc_firstCol (CS q : ℕ) (F : SerialRule CS q) (L : SerialLayout)
    (rowIn : ℕ → Fin q → Bool) (b : ℕ) {i : ℕ} (hi : i < L.W) :
    serialEnc CS q F L rowIn ((b * L.W + i) * (CS + 2) + CS) = decide (i = 0) := by
  have hdm := cell_div_mod L.W (CS + 2) b i CS hi (by omega)
  dsimp only [serialEnc, serialCellSize]
  simp only [hdm.1, hdm.2.1, hdm.2.2.2]
  rw [dif_neg (by omega), ite_true]

/-- `lastBlock` flag bit of cell `(b, i)` in `serialEnc` equals `decide (b = L.R - 1)`. -/
lemma serialEnc_lastBlock (CS q : ℕ) (F : SerialRule CS q) (L : SerialLayout)
    (rowIn : ℕ → Fin q → Bool) (b : ℕ) {i : ℕ} (hi : i < L.W) :
    serialEnc CS q F L rowIn ((b * L.W + i) * (CS + 2) + (CS + 1)) = decide (b = L.R - 1) := by
  have hdm := cell_div_mod L.W (CS + 2) b i (CS + 1) hi (by omega)
  dsimp only [serialEnc, serialCellSize]
  simp only [hdm.1, hdm.2.1, hdm.2.2.1]
  rw [dif_neg (by omega), if_neg (by omega)]

/-! ## Equivalence Between `serialCons` and `RegionEq … serialEnc` -/

private lemma cellIdx_lt {R W CS b i t : ℕ} (hb : b < R) (hi : i < W) (ht : t < CS + 2) :
    (b * W + i) * (CS + 2) + t < R * W * (CS + 2) := by
  have h1 : b * W + i < R * W := by
    have hbw : (b + 1) * W ≤ R * W := Nat.mul_le_mul_right W (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hbw
    omega
  have h2 : (b * W + i + 1) * (CS + 2) ≤ R * W * (CS + 2) :=
    Nat.mul_le_mul_right (CS + 2) h1
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

private lemma div_lt_of_lt_mul_right {a b c : ℕ} (h : a < b * c) : a / c < b := by
  by_contra hge
  have hle : b ≤ a / c := Nat.le_of_not_lt hge
  have hm : b * c ≤ (a / c) * c := Nat.mul_le_mul_right c hle
  have hdm : (a / c) * c ≤ a := Nat.div_mul_le_self a c
  omega

private lemma regionEq_serialEnc_iff (CS q : ℕ) (F : SerialRule CS q) (L : SerialLayout)
    (rowIn : ℕ → Fin q → Bool) (w : List Bool) (hW : 1 ≤ L.W) :
    RegionEq w L.gOff (L.R * L.W * (CS + 2)) (serialEnc CS q F L rowIn) ↔
      (∀ b < L.R, ∀ i < L.W,
        w.getD (L.gOff + (b * L.W + i) * (CS + 2) + CS) false = decide (i = 0) ∧
        w.getD (L.gOff + (b * L.W + i) * (CS + 2) + (CS + 1)) false = decide (b = L.R - 1) ∧
        ∀ c : Fin CS, w.getD (L.gOff + (b * L.W + i) * (CS + 2) + c) false =
          serialFill CS q F L rowIn b i c) := by
  constructor
  · intro hreg b hb i hi
    refine ⟨?_, ?_, ?_⟩
    · have h := hreg ((b * L.W + i) * (CS + 2) + CS) (cellIdx_lt hb hi (by omega))
      rw [← Nat.add_assoc, serialEnc_firstCol CS q F L rowIn b hi] at h
      exact h
    · have h := hreg ((b * L.W + i) * (CS + 2) + (CS + 1)) (cellIdx_lt hb hi (by omega))
      rw [← Nat.add_assoc, serialEnc_lastBlock CS q F L rowIn b hi] at h
      exact h
    · intro c
      have h := hreg ((b * L.W + i) * (CS + 2) + c.1) (cellIdx_lt hb hi (by omega))
      rw [← Nat.add_assoc, serialEnc_payload CS q F L rowIn b hi c] at h
      exact h
  · intro hcell idx hidx
    let m := idx / (CS + 2)
    let t := idx % (CS + 2)
    have ht : t < CS + 2 := Nat.mod_lt idx (by omega)
    have hm : m < L.R * L.W := div_lt_of_lt_mul_right hidx
    let b := m / L.W
    let i := m % L.W
    have hi : i < L.W := Nat.mod_lt m (by omega)
    have hb : b < L.R := div_lt_of_lt_mul_right hm
    have hm_eq : b * L.W + i = m := by
      dsimp [b, i]; rw [Nat.mul_comm]; exact Nat.div_add_mod m L.W
    have hidx_eq : (b * L.W + i) * (CS + 2) + t = idx := by
      rw [hm_eq]; dsimp [m, t]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx (CS + 2)
    rw [← hidx_eq, ← Nat.add_assoc]
    obtain ⟨hfc, hlb, hpay⟩ := hcell b hb i hi
    by_cases ht1 : t < CS
    · rw [serialEnc_payload CS q F L rowIn b hi ⟨t, ht1⟩]
      exact hpay ⟨t, ht1⟩
    · by_cases ht2 : t = CS
      · rw [ht2, serialEnc_firstCol CS q F L rowIn b hi]
        exact hfc
      · have ht3 : t = CS + 1 := by omega
        rw [ht3, serialEnc_lastBlock CS q F L rowIn b hi]
        exact hlb

/-- Payload vector of length `CS` at flat cell index `m`. -/
def serialPayloadAtFlat (L : SerialLayout) (CS : ℕ) (w : List Bool) (m : ℕ) : Fin CS → Bool :=
  fun c => w.getD (L.gOff + m * (CS + 2) + c) false

private lemma ball_congr {n : ℕ} {P Q : ℕ → Prop} (h : ∀ r < n, P r ↔ Q r) :
    (∀ r < n, P r) ↔ (∀ r < n, Q r) :=
  ⟨fun hP r hr => (h r hr).mp (hP r hr), fun hQ r hr => (h r hr).mpr (hQ r hr)⟩

private lemma decide_forall_fin_eq_true {CS : ℕ} (f g : Fin CS → Bool) :
    decide (∀ c : Fin CS, f c = g c) = true ↔ f = g := by
  rw [decide_eq_true_eq, funext_iff]

private lemma serialLbFalseCon_holds_iff (CS : ℕ) (L : SerialLayout) (w : List Bool) :
    (serialLbFalseCon CS L).Holds w ↔
      ∀ m < (L.R - 1) * L.W, w.getD (L.gOff + m * (CS + 2) + (CS + 1)) false = false := by
  dsimp only [serialLbFalseCon]
  rw [mkSerialCon_holds_iff]
  refine ball_congr (fun r _ => ?_)
  dsimp only [serialNotCheck]
  have heq : L.gOff + CS + 1 + r * serialCellSize CS =
      L.gOff + r * (CS + 2) + (CS + 1) := by
    unfold serialCellSize; omega
  rw [heq, Bool.not_eq_true']

private lemma serialLbTrueCon_holds_iff (CS : ℕ) (L : SerialLayout) (w : List Bool)
    (hR : 1 ≤ L.R) :
    (serialLbTrueCon CS L).Holds w ↔
      ∀ i < L.W,
        w.getD (L.gOff + ((L.R - 1) * L.W + i) * (CS + 2) + (CS + 1)) false = true := by
  dsimp only [serialLbTrueCon]
  rw [mkSerialCon_holds_iff, if_neg (by omega)]
  refine ball_congr (fun i _ => ?_)
  dsimp only [serialIdCheck]
  have heq : L.gOff + (L.R - 1) * L.W * serialCellSize CS + CS + 1 + i * serialCellSize CS =
      L.gOff + ((L.R - 1) * L.W + i) * (CS + 2) + (CS + 1) := by
    unfold serialCellSize; rw [Nat.add_mul]; omega
  rw [heq]

private lemma serialFcHeadCon_holds_iff (CS : ℕ) (L : SerialLayout) (w : List Bool)
    (hR : 1 ≤ L.R) (hW : 1 ≤ L.W) :
    (serialFcHeadCon CS L).Holds w ↔ w.getD (L.gOff + CS) false = true := by
  dsimp only [serialFcHeadCon]
  rw [mkSerialCon_holds_iff, if_neg (by omega)]
  constructor
  · intro h
    simpa [serialIdCheck] using h 0 (by omega)
  · intro h r hr
    have hr0 : r = 0 := by omega
    subst hr0
    simpa [serialIdCheck] using h

private lemma serialFcRow0Con_holds_iff (CS : ℕ) (L : SerialLayout) (w : List Bool)
    (hR : 1 ≤ L.R) :
    (serialFcRow0Con CS L).Holds w ↔
      ∀ i < L.W - 1, w.getD (L.gOff + (i + 1) * (CS + 2) + CS) false = false := by
  dsimp only [serialFcRow0Con]
  rw [mkSerialCon_holds_iff, if_neg (by omega)]
  refine ball_congr (fun i _ => ?_)
  dsimp only [serialNotCheck]
  have heq : L.gOff + serialCellSize CS + CS + i * serialCellSize CS =
      L.gOff + (i + 1) * (CS + 2) + CS := by
    unfold serialCellSize; rw [Nat.add_mul, Nat.one_mul]; omega
  rw [heq, Bool.not_eq_true']

private lemma serialFcPropCon_holds_iff (CS : ℕ) (L : SerialLayout) (w : List Bool) :
    (serialFcPropCon CS L).Holds w ↔
      ∀ m < (L.R - 1) * L.W,
        w.getD (L.gOff + m * (CS + 2) + CS) false =
          w.getD (L.gOff + (m + L.W) * (CS + 2) + CS) false := by
  dsimp only [serialFcPropCon]
  rw [mkSerialCon_holds_iff]
  refine ball_congr (fun m _ => ?_)
  dsimp only [serialEqCheck]
  have h0 : L.gOff + CS + m * serialCellSize CS = L.gOff + m * (CS + 2) + CS := by
    unfold serialCellSize; omega
  have h1 : L.gOff + L.W * serialCellSize CS + CS + m * serialCellSize CS =
      L.gOff + (m + L.W) * (CS + 2) + CS := by
    unfold serialCellSize; rw [Nat.add_mul]; omega
  simp only [ite_true, if_neg (by decide : ¬ (1 : ℕ) = 0), h0, h1, beq_iff_eq]

private lemma serialLastCol0Con_holds_iff (CS q : ℕ) (F : SerialRule CS q)
    (L : SerialLayout) (w : List Bool) (hR : 1 ≤ L.R) (hW : 1 ≤ L.W) :
    (serialLastCol0Con CS q F L).Holds w ↔
      w.getD (L.gOff + ((L.R - 1) * L.W) * (CS + 2) + (CS + 1)) false = true ∧
      serialPayloadAtFlat L CS w ((L.R - 1) * L.W) =
        F true true (fun _ => false) (fun _ => false) (fun _ => false) := by
  dsimp only [serialLastCol0Con]
  rw [mkSerialCon_holds_iff, if_neg (by omega)]
  dsimp only [serialLastCol0Check, serialCellSize]
  have hpay : (fun c : Fin CS => w.getD (seg4Off
      (L.gOff + (L.R - 1) * L.W * (CS + 2) + CS + 1)
      (L.gOff + (L.R - 1) * L.W * (CS + 2)) 0 0 CS (1 + c.1)) false) =
      serialPayloadAtFlat L CS w ((L.R - 1) * L.W) := by
    funext c
    simp only [seg4Off_seg1 _ _ _ _ _ c.2, serialPayloadAtFlat]
  constructor
  · intro h
    have h0 := h 0 (by omega)
    simp only [Nat.zero_mul, Nat.add_zero, seg4Off_zero] at h0
    rw [Bool.and_eq_true, decide_forall_fin_eq_true, hpay, Nat.add_assoc] at h0
    exact h0
  · intro h r hr
    have hr0 : r = 0 := by omega
    subst hr0
    simp only [Nat.zero_mul, Nat.add_zero, seg4Off_zero]
    rw [Bool.and_eq_true, decide_forall_fin_eq_true, hpay, Nat.add_assoc]
    exact h

private lemma serialLastRestCon_holds_iff (CS q : ℕ) (F : SerialRule CS q)
    (L : SerialLayout) (w : List Bool) (hR : 1 ≤ L.R) :
    (serialLastRestCon CS q F L).Holds w ↔
      ∀ r < L.W - 1,
        w.getD (L.gOff + ((L.R - 1) * L.W + (r + 1)) * (CS + 2) + (CS + 1)) false = true ∧
        serialPayloadAtFlat L CS w ((L.R - 1) * L.W + (r + 1)) =
          F false true (serialPayloadAtFlat L CS w ((L.R - 1) * L.W + r))
            (fun _ => false) (fun _ => false) := by
  dsimp only [serialLastRestCon]
  rw [mkSerialCon_holds_iff, if_neg (by omega)]
  refine ball_congr (fun r _ => ?_)
  dsimp only [serialLastRestCheck]
  have h0 : L.gOff + ((L.R - 1) * L.W + 1) * serialCellSize CS + CS + 1 +
      r * serialCellSize CS =
      L.gOff + ((L.R - 1) * L.W + (r + 1)) * (CS + 2) + (CS + 1) := by
    unfold serialCellSize; simp only [Nat.add_mul, Nat.one_mul]; omega
  have h1 : ∀ c : Fin CS, L.gOff + ((L.R - 1) * L.W + 1) * serialCellSize CS + c.1 +
      r * serialCellSize CS = L.gOff + ((L.R - 1) * L.W + (r + 1)) * (CS + 2) + c.1 := by
    intro c; unfold serialCellSize; simp only [Nat.add_mul, Nat.one_mul]; omega
  have h2 : ∀ c : Fin CS, L.gOff + (L.R - 1) * L.W * serialCellSize CS + c.1 +
      r * serialCellSize CS = L.gOff + ((L.R - 1) * L.W + r) * (CS + 2) + c.1 := by
    intro c; unfold serialCellSize; simp only [Nat.add_mul]; omega
  have hpay1 : (fun c : Fin CS => w.getD (seg4Off
      (L.gOff + ((L.R - 1) * L.W + 1) * serialCellSize CS + CS + 1)
      (L.gOff + ((L.R - 1) * L.W + 1) * serialCellSize CS)
      (L.gOff + (L.R - 1) * L.W * serialCellSize CS) 0 CS (1 + c.1) +
      r * serialCellSize CS) false) =
      serialPayloadAtFlat L CS w ((L.R - 1) * L.W + (r + 1)) := by
    funext c; simp only [seg4Off_seg1 _ _ _ _ _ c.2, h1 c, serialPayloadAtFlat]
  have hpay2 : (fun c : Fin CS => w.getD (seg4Off
      (L.gOff + ((L.R - 1) * L.W + 1) * serialCellSize CS + CS + 1)
      (L.gOff + ((L.R - 1) * L.W + 1) * serialCellSize CS)
      (L.gOff + (L.R - 1) * L.W * serialCellSize CS) 0 CS (1 + CS + c.1) +
      r * serialCellSize CS) false) =
      serialPayloadAtFlat L CS w ((L.R - 1) * L.W + r) := by
    funext c; simp only [seg4Off_seg2 _ _ _ _ _ c.2, h2 c, serialPayloadAtFlat]
  simp only [seg4Off_zero, h0]
  rw [Bool.and_eq_true, decide_forall_fin_eq_true, hpay1, hpay2]

private lemma serialCol0Con_holds_iff (CS q : ℕ) (F : SerialRule CS q)
    (L : SerialLayout) (w : List Bool) (hW : 1 ≤ L.W) :
    (serialCol0Con CS q F L).Holds w ↔
      ∀ b < L.R - 1,
        w.getD (L.gOff + (b * L.W) * (CS + 2) + CS) false = true ∧
        serialPayloadAtFlat L CS w (b * L.W) =
          F true false (fun _ => false)
            (serialPayloadAtFlat L CS w ((b + 1) * L.W)) (serialRowIn L q w b) := by
  dsimp only [serialCol0Con]
  rw [mkSerialCon_holds_iff, if_neg (by omega)]
  refine ball_congr (fun b _ => ?_)
  dsimp only [serialCol0Check]
  have h0 : L.gOff + CS + b * (L.W * serialCellSize CS) =
      L.gOff + (b * L.W) * (CS + 2) + CS := by
    unfold serialCellSize; rw [Nat.mul_assoc]; omega
  have h1 : ∀ c : Fin CS, L.gOff + c.1 + b * (L.W * serialCellSize CS) =
      L.gOff + (b * L.W) * (CS + 2) + c.1 := by
    intro c; unfold serialCellSize; rw [Nat.mul_assoc]; omega
  have h2 : ∀ c : Fin CS, L.gOff + L.W * serialCellSize CS + c.1 +
      b * (L.W * serialCellSize CS) = L.gOff + ((b + 1) * L.W) * (CS + 2) + c.1 := by
    intro c; unfold serialCellSize; rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_assoc]; omega
  have hpay1 : (fun c : Fin CS => w.getD (seg4Off (L.gOff + CS) L.gOff
      (L.gOff + L.W * serialCellSize CS) L.inOff CS (1 + c.1) +
      b * (if 1 + c.1 < 1 + CS + CS then L.W * serialCellSize CS else L.inStr)) false) =
      serialPayloadAtFlat L CS w (b * L.W) := by
    funext c
    rw [if_pos (by omega), seg4Off_seg1 _ _ _ _ _ c.2, h1 c]
    rfl
  have hpay2 : (fun c : Fin CS => w.getD (seg4Off (L.gOff + CS) L.gOff
      (L.gOff + L.W * serialCellSize CS) L.inOff CS (1 + CS + c.1) +
      b * (if 1 + CS + c.1 < 1 + CS + CS then L.W * serialCellSize CS else L.inStr)) false) =
      serialPayloadAtFlat L CS w ((b + 1) * L.W) := by
    funext c
    rw [if_pos (by omega), seg4Off_seg2 _ _ _ _ _ c.2, h2 c]
    rfl
  have hrow : (fun j : Fin q => w.getD (seg4Off (L.gOff + CS) L.gOff
      (L.gOff + L.W * serialCellSize CS) L.inOff CS (1 + CS + CS + j.1) +
      b * (if 1 + CS + CS + j.1 < 1 + CS + CS then L.W * serialCellSize CS else L.inStr)) false) =
      serialRowIn L q w b := by
    funext j
    rw [if_neg (by omega), seg4Off_seg3, Nat.add_right_comm]
    rfl
  have hfc_idx : seg4Off (L.gOff + CS) L.gOff (L.gOff + L.W * serialCellSize CS) L.inOff CS 0 +
      b * (if (0 : ℕ) < 1 + CS + CS then L.W * serialCellSize CS else L.inStr) =
      L.gOff + (b * L.W) * (CS + 2) + CS := by
    rw [if_pos (by omega), seg4Off_zero, h0]
  rw [hfc_idx, Bool.and_eq_true, decide_forall_fin_eq_true, hpay1, hpay2, hrow]

private lemma serialGenericCon_holds_iff (CS q : ℕ) (F : SerialRule CS q)
    (L : SerialLayout) (w : List Bool) :
    (serialGenericCon CS q F L).Holds w ↔
      ∀ r < (L.R - 1) * L.W - 1,
        w.getD (L.gOff + (r + 1) * (CS + 2) + CS) false = true ∨
        serialPayloadAtFlat L CS w (r + 1) =
          F false false (serialPayloadAtFlat L CS w r)
            (serialPayloadAtFlat L CS w (r + 1 + L.W)) (fun _ => false) := by
  dsimp only [serialGenericCon]
  rw [mkSerialCon_holds_iff]
  refine ball_congr (fun r _ => ?_)
  dsimp only [serialGenericCheck]
  have h0 : L.gOff + serialCellSize CS + CS + r * serialCellSize CS =
      L.gOff + (r + 1) * (CS + 2) + CS := by
    unfold serialCellSize; rw [Nat.add_mul, Nat.one_mul]; omega
  have h1 : ∀ c : Fin CS, L.gOff + serialCellSize CS + c.1 + r * serialCellSize CS =
      L.gOff + (r + 1) * (CS + 2) + c.1 := by
    intro c; unfold serialCellSize; rw [Nat.add_mul, Nat.one_mul]; omega
  have h2 : ∀ c : Fin CS, L.gOff + c.1 + r * serialCellSize CS =
      L.gOff + r * (CS + 2) + c.1 := by
    intro c; unfold serialCellSize; omega
  have h3 : ∀ c : Fin CS, L.gOff + (L.W + 1) * serialCellSize CS + c.1 +
      r * serialCellSize CS = L.gOff + (r + 1 + L.W) * (CS + 2) + c.1 := by
    intro c; unfold serialCellSize
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  have hpay1 : (fun c : Fin CS => w.getD (seg4Off (L.gOff + serialCellSize CS + CS)
      (L.gOff + serialCellSize CS) L.gOff (L.gOff + (L.W + 1) * serialCellSize CS)
      CS (1 + c.1) + r * serialCellSize CS) false) =
      serialPayloadAtFlat L CS w (r + 1) := by
    funext c; simp only [seg4Off_seg1 _ _ _ _ _ c.2, h1 c, serialPayloadAtFlat]
  have hpay2 : (fun c : Fin CS => w.getD (seg4Off (L.gOff + serialCellSize CS + CS)
      (L.gOff + serialCellSize CS) L.gOff (L.gOff + (L.W + 1) * serialCellSize CS)
      CS (1 + CS + c.1) + r * serialCellSize CS) false) =
      serialPayloadAtFlat L CS w r := by
    funext c; simp only [seg4Off_seg2 _ _ _ _ _ c.2, h2 c, serialPayloadAtFlat]
  have hpay3 : (fun c : Fin CS => w.getD (seg4Off (L.gOff + serialCellSize CS + CS)
      (L.gOff + serialCellSize CS) L.gOff (L.gOff + (L.W + 1) * serialCellSize CS)
      CS (1 + CS + CS + c.1) + r * serialCellSize CS) false) =
      serialPayloadAtFlat L CS w (r + 1 + L.W) := by
    funext c; simp only [seg4Off_seg3, h3 c, serialPayloadAtFlat]
  simp only [seg4Off_zero, h0]
  rw [Bool.or_eq_true, decide_forall_fin_eq_true, hpay1, hpay2, hpay3]

/-- The serial tableau constraints hold on `w` iff the tableau region `[L.gOff, L.gOff +
L.R * L.W * (CS + 2))` equals the canonical encoding `serialEnc CS q F L (serialRowIn L q w)`.
-/
theorem serialCons_holds_iff (CS q : ℕ) (F : SerialRule CS q)
    (L : SerialLayout) (w : List Bool) :
    FCons.Holds (serialCons CS q F L) w ↔
      RegionEq w L.gOff (L.R * L.W * (CS + 2))
        (serialEnc CS q F L (serialRowIn L q w)) := by
  by_cases hzero : L.R = 0 ∨ L.W = 0
  · have hreg : RegionEq w L.gOff (L.R * L.W * (CS + 2))
        (serialEnc CS q F L (serialRowIn L q w)) := by
      intro i hi
      rcases hzero with h0 | h0 <;> simp [h0] at hi
    have hcons : FCons.Holds (serialCons CS q F L) w := by
      intro C hC
      simp only [serialCons, List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        · dsimp only [serialLbFalseCon, serialLbTrueCon, serialFcHeadCon, serialFcRow0Con,
            serialFcPropCon, serialLastCol0Con, serialLastRestCon, serialCol0Con, serialGenericCon]
          rw [mkSerialCon_holds_iff]
          intro r hr
          rcases hzero with h0 | h0 <;> simp [h0] at hr
    exact ⟨fun _ => hreg, fun _ => hcons⟩
  have hR : 1 ≤ L.R := by omega
  have hW : 1 ≤ L.W := by omega
  rw [regionEq_serialEnc_iff CS q F L (serialRowIn L q w) w hW]
  simp only [serialCons, FCons.holds_cons, FCons.holds_nil, and_true,
    serialLbFalseCon_holds_iff, serialLbTrueCon_holds_iff CS L w hR,
    serialFcHeadCon_holds_iff CS L w hR hW, serialFcRow0Con_holds_iff CS L w hR,
    serialFcPropCon_holds_iff, serialLastCol0Con_holds_iff CS q F L w hR hW,
    serialLastRestCon_holds_iff CS q F L w hR, serialCol0Con_holds_iff CS q F L w hW,
    serialGenericCon_holds_iff]
  constructor
  · rintro ⟨hLbF, hLbT, hFcH, hFcR, hFcP, hLC0, hLR, hC0, hGen⟩
    have hfc : ∀ b < L.R, ∀ i < L.W,
        w.getD (L.gOff + (b * L.W + i) * (CS + 2) + CS) false = decide (i = 0) := by
      intro b hb
      induction b with
      | zero =>
        intro i hi
        rcases i with _ | i'
        · simpa using hFcH
        · simpa using hFcR i' (by omega)
      | succ b' ihb =>
        intro i hi
        have hm : b' * L.W + i < (L.R - 1) * L.W := by
          have h1 : (b' + 1) * L.W ≤ (L.R - 1) * L.W :=
            Nat.mul_le_mul_right L.W (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1
          omega
        have heq := hFcP (b' * L.W + i) hm
        have hadd : b' * L.W + i + L.W = (b' + 1) * L.W + i := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [hadd] at heq
        rw [← heq]
        exact ihb (by omega) i hi
    have hlb : ∀ b < L.R, ∀ i < L.W,
        w.getD (L.gOff + (b * L.W + i) * (CS + 2) + (CS + 1)) false =
          decide (b = L.R - 1) := by
      intro b hb i hi
      by_cases hlast : b = L.R - 1
      · subst hlast
        simpa using hLbT i hi
      · have hm : b * L.W + i < (L.R - 1) * L.W := by
          have h1 : (b + 1) * L.W ≤ (L.R - 1) * L.W :=
            Nat.mul_le_mul_right L.W (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1
          omega
        simpa [hlast] using hLbF (b * L.W + i) hm
    have hpay : ∀ d, ∀ b < L.R, L.R - 1 - b = d → ∀ i < L.W,
        serialPayloadAtFlat L CS w (b * L.W + i) =
          serialFill CS q F L (serialRowIn L q w) b i := by
      intro d
      induction d with
      | zero =>
        intro b hb hd i hi
        have hlast : b = L.R - 1 := by omega
        subst hlast
        induction i with
        | zero =>
          rw [serialFill_eq CS q F L (serialRowIn L q w) hb hi]
          simpa using hLC0.2
        | succ i' ihi =>
          rw [(hLR i' (by omega)).2, ihi (by omega),
            serialFill_eq CS q F L (serialRowIn L q w) hb hi]
          simp
      | succ d' ihd =>
        intro b hb hd i hi
        have hlt : b < L.R - 1 := by omega
        induction i with
        | zero =>
          have hup : serialPayloadAtFlat L CS w ((b + 1) * L.W + 0) =
              serialFill CS q F L (serialRowIn L q w) (b + 1) 0 :=
            ihd (b + 1) (by omega) (by omega) 0 hW
          rw [Nat.add_zero] at hup ⊢
          rw [(hC0 b hlt).2, hup, serialFill_eq CS q F L (serialRowIn L q w) hb hi]
          simp [Nat.ne_of_lt hlt]
        | succ i' ihi =>
          have hup' : serialPayloadAtFlat L CS w ((b + 1) * L.W + (i' + 1)) =
              serialFill CS q F L (serialRowIn L q w) (b + 1) (i' + 1) :=
            ihd (b + 1) (by omega) (by omega) (i' + 1) hi
          have hr_lt : b * L.W + i' < (L.R - 1) * L.W - 1 := by
            have h1 : (b + 1) * L.W ≤ (L.R - 1) * L.W :=
              Nat.mul_le_mul_right L.W (by omega)
            rw [Nat.add_mul, Nat.one_mul] at h1
            omega
          have hgen := hGen (b * L.W + i') hr_lt
          have hadd1 : b * L.W + i' + 1 = b * L.W + (i' + 1) := by omega
          have hadd2 : b * L.W + i' + 1 + L.W = (b + 1) * L.W + (i' + 1) := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          have hfc_f : w.getD (L.gOff + (b * L.W + i' + 1) * (CS + 2) + CS) false = false := by
            rw [hadd1]
            simpa using hfc b hb (i' + 1) hi
          rcases hgen with htrue | hEq
          · exact absurd hfc_f (by rw [htrue]; decide)
          · rw [hadd2, hadd1] at hEq
            rw [hEq, ihi (by omega), hup',
              serialFill_eq CS q F L (serialRowIn L q w) hb hi]
            simp [Nat.ne_of_lt hlt]
    intro b hb i hi
    refine ⟨hfc b hb i hi, hlb b hb i hi, fun c => ?_⟩
    exact congrFun (hpay (L.R - 1 - b) b hb rfl i hi) c
  · intro hcell
    have hfc : ∀ b < L.R, ∀ i < L.W,
        w.getD (L.gOff + (b * L.W + i) * (CS + 2) + CS) false = decide (i = 0) :=
      fun b hb i hi => (hcell b hb i hi).1
    have hlb : ∀ b < L.R, ∀ i < L.W,
        w.getD (L.gOff + (b * L.W + i) * (CS + 2) + (CS + 1)) false =
          decide (b = L.R - 1) :=
      fun b hb i hi => (hcell b hb i hi).2.1
    have hpay : ∀ b < L.R, ∀ i < L.W,
        serialPayloadAtFlat L CS w (b * L.W + i) =
          serialFill CS q F L (serialRowIn L q w) b i :=
      fun b hb i hi => funext ((hcell b hb i hi).2.2)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro m hm
      have hi : m % L.W < L.W := Nat.mod_lt m hW
      have hb : m / L.W < L.R - 1 := div_lt_of_lt_mul_right hm
      have hm_eq : (m / L.W) * L.W + m % L.W = m := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod m L.W
      have hres := hlb (m / L.W) (by omega) (m % L.W) hi
      rw [hm_eq] at hres
      simpa [Nat.ne_of_lt hb] using hres
    · intro i hi
      simpa using hlb (L.R - 1) (by omega) i hi
    · simpa using hfc 0 hR 0 hW
    · intro i hi
      simpa using hfc 0 hR (i + 1) (by omega)
    · intro m hm
      have hi : m % L.W < L.W := Nat.mod_lt m hW
      have hb : m / L.W < L.R - 1 := div_lt_of_lt_mul_right hm
      have hm_eq : (m / L.W) * L.W + m % L.W = m := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod m L.W
      have hm_up : (m / L.W + 1) * L.W + m % L.W = m + L.W := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_right_comm, hm_eq]
      have h1 := hfc (m / L.W) (by omega) (m % L.W) hi
      have h2 := hfc (m / L.W + 1) (by omega) (m % L.W) hi
      rw [hm_eq] at h1
      rw [hm_up] at h2
      rw [h1, h2]
    · refine ⟨?_, ?_⟩
      · simpa using hlb (L.R - 1) (by omega) 0 hW
      · have h0 := hpay (L.R - 1) (by omega) 0 hW
        rw [Nat.add_zero] at h0
        rw [h0, serialFill_eq CS q F L (serialRowIn L q w) (by omega) hW]
        simp
    · intro r hr
      refine ⟨?_, ?_⟩
      · simpa using hlb (L.R - 1) (by omega) (r + 1) (by omega)
      · rw [hpay (L.R - 1) (by omega) (r + 1) (by omega),
          hpay (L.R - 1) (by omega) r (by omega),
          serialFill_eq CS q F L (serialRowIn L q w) (by omega) (by omega : r + 1 < L.W)]
        simp
    · intro b hb
      refine ⟨?_, ?_⟩
      · simpa using hfc b (by omega) 0 hW
      · have hb0 := hpay b (by omega) 0 hW
        have hb1 := hpay (b + 1) (by omega) 0 hW
        rw [Nat.add_zero] at hb0 hb1
        rw [hb0, hb1, serialFill_eq CS q F L (serialRowIn L q w) (by omega) hW]
        simp [Nat.ne_of_lt hb]
    · intro r hr
      have hm : r + 1 < (L.R - 1) * L.W := by omega
      have hi : (r + 1) % L.W < L.W := Nat.mod_lt (r + 1) hW
      have hb : (r + 1) / L.W < L.R - 1 := div_lt_of_lt_mul_right hm
      have hm_eq : ((r + 1) / L.W) * L.W + (r + 1) % L.W = r + 1 := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod (r + 1) L.W
      by_cases hi0 : (r + 1) % L.W = 0
      · left
        have hres := hfc ((r + 1) / L.W) (by omega) ((r + 1) % L.W) hi
        rw [hm_eq, hi0] at hres
        simpa using hres
      · right
        have hprev : ((r + 1) / L.W) * L.W + ((r + 1) % L.W - 1) = r := by omega
        have hup : ((r + 1) / L.W + 1) * L.W + (r + 1) % L.W = r + 1 + L.W := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_right_comm, hm_eq]
        have hcur := hpay ((r + 1) / L.W) (by omega) ((r + 1) % L.W) hi
        rw [hm_eq] at hcur
        have hleft := hpay ((r + 1) / L.W) (by omega) ((r + 1) % L.W - 1) (by omega)
        rw [hprev] at hleft
        have hup' := hpay ((r + 1) / L.W + 1) (by omega) ((r + 1) % L.W) hi
        rw [hup] at hup'
        rw [hcur, hleft, hup', serialFill_eq CS q F L (serialRowIn L q w) (by omega) hi]
        simp [hi0, Nat.ne_of_lt hb]

end Superlinear.CompressionBridge
