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

public import Superlinear.CompressionBridge.SymbolicQkEvaluatorBase

/-!
# Uniform AND-of-Repeat-Blocks Semantics and Unique-Witness Parity (`compression.md §8`)

Fixed-function strided constraints (`FCon`): a check function `f` from a fixed library, applied
to `count` strided windows of the wire list. A list of such constraints compiles to one
`SymOp.repeatBlock` (AND-fold) per constraint over a fixed compiled library. If every hidden
bit is forced, the parity of the program equals the truth value of the remaining checks.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

/-! ## Fixed-function strided constraints -/

/-- A fixed-function strided constraint: `∀ r < count, f (input r) = true`, where input bit `j`
of copy `r` is the wire at `off j + r * stride j`. `tag` is the index of `⟨n, f⟩` in the fixed
function library. -/
structure FCon where
  n : ℕ
  f : (Fin n → Bool) → Bool
  count : ℕ
  off : Fin n → ℕ
  stride : Fin n → ℕ
  tag : ℕ

namespace FCon

/-- Input window of copy `r` of `C` on the wire list `w`. -/
def input (C : FCon) (w : List Bool) (r : ℕ) : Fin C.n → Bool :=
  fun j => w.getD (C.off j + r * C.stride j) false

/-- `C` holds on `w`: every copy accepts. -/
def Holds (C : FCon) (w : List Bool) : Prop :=
  ∀ r < C.count, C.f (C.input w r) = true

instance (C : FCon) (w : List Bool) : Decidable (C.Holds w) := by
  unfold FCon.Holds; infer_instance

/-- All addresses read by `C` are `< N` (and offsets/strides are `≤ N`). -/
def InBounds (C : FCon) (N : ℕ) : Prop :=
  ∀ j, C.off j ≤ N ∧ C.stride j ≤ N ∧ ∀ r < C.count, C.off j + r * C.stride j < N

/-- Shift the library tag of `C` by `k`. -/
def shiftTag (k : ℕ) (C : FCon) : FCon :=
  { C with tag := C.tag + k }

@[simp] lemma shiftTag_n (k : ℕ) (C : FCon) : (C.shiftTag k).n = C.n := rfl

lemma holds_shiftTag (k : ℕ) (C : FCon) (w : List Bool) :
    (C.shiftTag k).Holds w ↔ C.Holds w := Iff.rfl

lemma inBounds_shiftTag (k : ℕ) (C : FCon) (N : ℕ) :
    (C.shiftTag k).InBounds N ↔ C.InBounds N := Iff.rfl

end FCon

/-- A list of constraints holds when every member holds. -/
def FCons.Holds (L : List FCon) (w : List Bool) : Prop :=
  ∀ C ∈ L, C.Holds w

instance (L : List FCon) (w : List Bool) : Decidable (FCons.Holds L w) := by
  unfold FCons.Holds; infer_instance

@[simp] lemma FCons.holds_nil (w : List Bool) : FCons.Holds [] w := by
  simp [FCons.Holds]

lemma FCons.holds_cons (C : FCon) (L : List FCon) (w : List Bool) :
    FCons.Holds (C :: L) w ↔ C.Holds w ∧ FCons.Holds L w := by
  simp [FCons.Holds]

lemma FCons.holds_append (L₁ L₂ : List FCon) (w : List Bool) :
    FCons.Holds (L₁ ++ L₂) w ↔ FCons.Holds L₁ w ∧ FCons.Holds L₂ w := by
  simp only [FCons.Holds, List.mem_append]
  exact ⟨fun h => ⟨fun C hC => h C (Or.inl hC), fun C hC => h C (Or.inr hC)⟩,
    fun h C hC => hC.elim (h.1 C) (h.2 C)⟩

lemma FCons.holds_map_shiftTag (k : ℕ) (L : List FCon) (w : List Bool) :
    FCons.Holds (L.map (FCon.shiftTag k)) w ↔ FCons.Holds L w := by
  simp only [FCons.Holds, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, FCon.holds_shiftTag]

/-- Every constraint of `L` reads only addresses `< N`. -/
def FCons.InBounds (L : List FCon) (N : ℕ) : Prop :=
  ∀ C ∈ L, C.InBounds N

/-! ## Fixed function libraries -/

/-- A fixed library of check functions. -/
abbrev FLib := List (Σ n : ℕ, (Fin n → Bool) → Bool)

/-- Every constraint of `L` has positive arity and its check function is `lib[tag]`. -/
def FCons.Tagged (lib : FLib) (L : List FCon) : Prop :=
  ∀ C ∈ L, 0 < C.n ∧ lib[C.tag]? = some ⟨C.n, C.f⟩

lemma FCons.tagged_append_left {A : FLib} (B : FLib) {L : List FCon}
    (h : FCons.Tagged A L) : FCons.Tagged (A ++ B) L := by
  intro C hC
  obtain ⟨hn, ht⟩ := h C hC
  refine ⟨hn, ?_⟩
  have hlt : C.tag < A.length := by
    by_contra hge
    rw [List.getElem?_eq_none (by omega)] at ht
    exact absurd ht (by simp)
  rw [List.getElem?_append_left hlt]
  exact ht

lemma FCons.tagged_shift (A : FLib) {B : FLib} {L : List FCon}
    (h : FCons.Tagged B L) :
    FCons.Tagged (A ++ B) (L.map (FCon.shiftTag A.length)) := by
  intro C hC
  obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
  obtain ⟨hn, ht⟩ := h C₀ hC₀
  refine ⟨hn, ?_⟩
  change (A ++ B)[C₀.tag + A.length]? = some ⟨C₀.n, C₀.f⟩
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]
  exact ht

lemma FCons.tagged_append {lib : FLib} {L₁ L₂ : List FCon}
    (h₁ : FCons.Tagged lib L₁) (h₂ : FCons.Tagged lib L₂) :
    FCons.Tagged lib (L₁ ++ L₂) := by
  intro C hC
  rcases List.mem_append.mp hC with h | h
  · exact h₁ C h
  · exact h₂ C h

lemma FCons.inBounds_append {N : ℕ} {L₁ L₂ : List FCon}
    (h₁ : FCons.InBounds L₁ N) (h₂ : FCons.InBounds L₂ N) :
    FCons.InBounds (L₁ ++ L₂) N := by
  intro C hC
  rcases List.mem_append.mp hC with h | h
  · exact h₁ C h
  · exact h₂ C h

lemma FCons.inBounds_map_shiftTag (k : ℕ) {L : List FCon} {N : ℕ}
    (h : FCons.InBounds L N) : FCons.InBounds (L.map (FCon.shiftTag k)) N := by
  intro C hC
  obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
  exact h C₀ hC₀

/-! ## Regions, binary values and the wire list -/

/-- The wires `off, …, off + len - 1` of `w` spell `g 0, …, g (len - 1)`. -/
def RegionEq (w : List Bool) (off len : ℕ) (g : ℕ → Bool) : Prop :=
  ∀ i < len, w.getD (off + i) false = g i

/-- Little-endian value of the `len` wires starting at `off`. -/
def bitsVal (w : List Bool) (off len : ℕ) : ℕ :=
  ∑ i ∈ Finset.range len, if w.getD (off + i) false then 2 ^ i else 0

/-- The base wire list `xIn ++ zHid` read by `SymbolicTermProg.eval`. -/
def wiresOf {a b : ℕ} (x : Fin a → Bool) (z : Fin b → Bool) : List Bool :=
  List.ofFn x ++ List.ofFn z

lemma wiresOf_length {a b : ℕ} (x : Fin a → Bool) (z : Fin b → Bool) :
    (wiresOf x z).length = a + b := by
  simp [wiresOf]

lemma wiresOf_getD_in {a b : ℕ} (x : Fin a → Bool) (z : Fin b → Bool) (i : ℕ)
    (hi : i < a) : (wiresOf x z).getD i false = x ⟨i, hi⟩ := by
  unfold wiresOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega)]
  simp [hi]

lemma wiresOf_getD_hid {a b : ℕ} (x : Fin a → Bool) (z : Fin b → Bool) (i : ℕ)
    (hi : i < b) : (wiresOf x z).getD (a + i) false = z ⟨i, hi⟩ := by
  unfold wiresOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  simp [hi]

lemma wiresOf_getD_out {a b : ℕ} (x : Fin a → Bool) (z : Fin b → Bool) (i : ℕ)
    (hi : a + b ≤ i) : (wiresOf x z).getD i false = false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [wiresOf_length]; omega)]
  rfl

/-- Hidden assignments agreeing with the wires of `wiresOf x z` are equal. -/
lemma hid_eq_of_wiresOf {a b : ℕ} (x : Fin a → Bool) (z z' : Fin b → Bool)
    (h : ∀ i < b, (wiresOf x z).getD (a + i) false = (wiresOf x z').getD (a + i) false) :
    z = z' := by
  funext i
  have := h i.1 i.2
  rwa [wiresOf_getD_hid, wiresOf_getD_hid] at this

/-! ## Unique-witness parity -/

/-- If `p` accepts exactly the hidden assignment `Z` and only when `Φ` holds, its parity is
`[Φ]`. -/
lemma parity_eq_of_forced (p : SymbolicTermProg) (x : Fin p.numIn → Bool)
    (Z : Fin p.numHid → Bool) (Φ : Prop) [Decidable Φ]
    (h : ∀ z, p.eval x z = true ↔ z = Z ∧ Φ) :
    p.parity x = if Φ then 1 else 0 := by
  unfold SymbolicTermProg.parity
  rw [Finset.sum_eq_single Z]
  · by_cases hΦ : Φ
    · rw [if_pos ((h Z).mpr ⟨rfl, hΦ⟩), if_pos hΦ]
    · have hf : ¬ p.eval x Z = true := fun hz => hΦ ((h Z).mp hz).2
      rw [if_neg hf, if_neg hΦ]
  · intro z _ hz
    have hf : ¬ p.eval x z = true := fun he => hz ((h z).mp he).1
    rw [if_neg hf]
  · intro hZ
    exact absurd (Finset.mem_univ Z) hZ

/-! ## Extra helpers for `bitsVal` and `List.set` -/

lemma bitsVal_zero (w : List Bool) (off : ℕ) : bitsVal w off 0 = 0 := by
  simp [bitsVal]

lemma bitsVal_succ (w : List Bool) (off len : ℕ) :
    bitsVal w off (len + 1) =
      bitsVal w off len + if w.getD (off + len) false then 2 ^ len else 0 := by
  simp [bitsVal, Finset.sum_range_succ]

lemma bitsVal_lt (w : List Bool) (off len : ℕ) : bitsVal w off len < 2 ^ len := by
  induction len with
  | zero => simp [bitsVal]
  | succ len ih =>
    rw [bitsVal_succ, Nat.pow_succ]
    cases w.getD (off + len) false <;> simp <;> omega

lemma bitsVal_congr {w₁ w₂ : List Bool} {off len : ℕ}
    (h : ∀ i < len, w₁.getD (off + i) false = w₂.getD (off + i) false) :
    bitsVal w₁ off len = bitsVal w₂ off len := by
  unfold bitsVal
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h i (Finset.mem_range.mp hi)]

lemma bitsVal_congr_shift {w₁ w₂ : List Bool} {off₁ off₂ len : ℕ}
    (h : ∀ i < len, w₁.getD (off₁ + i) false = w₂.getD (off₂ + i) false) :
    bitsVal w₁ off₁ len = bitsVal w₂ off₂ len := by
  unfold bitsVal
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h i (Finset.mem_range.mp hi)]

lemma testBit_bitsVal (w : List Bool) (off len i : ℕ) :
    (bitsVal w off len).testBit i = (decide (i < len) && w.getD (off + i) false) := by
  induction len with
  | zero => simp [bitsVal]
  | succ len ih =>
    rw [bitsVal_succ]
    have hlt : bitsVal w off len < 2 ^ len := bitsVal_lt w off len
    cases hb : w.getD (off + len) false
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ih]
      rcases lt_trichotomy i len with hi | rfl | hi
      · simp [hi, Nat.lt_succ_of_lt hi]
      · have h1 : i < i + 1 := Nat.lt_succ_self i
        simp only [lt_irrefl, decide_false, Bool.false_and, h1, decide_true, Bool.true_and, hb]
      · have h1 : ¬ i < len := by omega
        have h2 : ¬ i < len + 1 := by omega
        simp [h1, h2]
    · simp only [↓reduceIte]
      rcases lt_trichotomy i len with hi | rfl | hi
      · have hpow : 2 ^ len = 2 * 2 ^ (len - 1 - i) * 2 ^ i := by
          have hlen : len = 1 + (len - 1 - i) + i := by omega
          conv_lhs => rw [hlen]
          rw [Nat.pow_add, Nat.pow_add, Nat.pow_one, Nat.mul_assoc]
        rw [Nat.testBit_eq_decide_div_mod_eq, hpow,
          Nat.add_mul_div_right _ _ (Nat.two_pow_pos i), Nat.add_mul_mod_self_left,
          ← Nat.testBit_eq_decide_div_mod_eq, ih, decide_eq_true hi,
          decide_eq_true (Nat.lt_succ_of_lt hi)]
      · have hadd : bitsVal w off i + 2 ^ i = bitsVal w off i + 1 * 2 ^ i := by omega
        rw [Nat.testBit_eq_decide_div_mod_eq, hadd,
          Nat.add_mul_div_right _ _ (Nat.two_pow_pos i), Nat.div_eq_of_lt hlt, hb]
        simp
      · have hlt' : bitsVal w off len + 2 ^ len < 2 ^ i := by
          calc bitsVal w off len + 2 ^ len < 2 ^ len + 2 ^ len := by omega
            _ = 2 ^ (len + 1) := by rw [Nat.pow_succ]; omega
            _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        rw [Nat.testBit_lt_two_pow hlt']
        simp [show ¬ i < len + 1 by omega]

lemma bitsVal_eq_iff {w₁ w₂ : List Bool} {off₁ off₂ len : ℕ} :
    bitsVal w₁ off₁ len = bitsVal w₂ off₂ len ↔
      ∀ i < len, w₁.getD (off₁ + i) false = w₂.getD (off₂ + i) false := by
  constructor
  · intro h i hi
    have ht := congrArg (fun n => n.testBit i) h
    rw [testBit_bitsVal, testBit_bitsVal, decide_eq_true hi, Bool.true_and,
      Bool.true_and] at ht
    exact ht
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [testBit_bitsVal, testBit_bitsVal]
    by_cases hi : i < len
    · rw [decide_eq_true hi, Bool.true_and, Bool.true_and, h i hi]
    · simp [hi]

lemma getD_set_eq {α : Type*} (l : List α) {i : ℕ} (a d : α) (hi : i < l.length) :
    (l.set i a).getD i d = a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi),
    List.getElem_set_self (by simpa using hi), Option.getD_some]

lemma getD_set_ne {α : Type*} (l : List α) {i j : ℕ} (a d : α) (hne : i ≠ j) :
    (l.set i a).getD j d = l.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

lemma getD_set {α : Type*} (l : List α) (i j : ℕ) (a d : α) :
    (l.set i a).getD j d = if i = j ∧ i < l.length then a else l.getD j d := by
  by_cases hij : i = j
  · subst hij
    by_cases hi : i < l.length
    · rw [if_pos ⟨rfl, hi⟩, getD_set_eq l a d hi]
    · rw [if_neg (fun h => hi h.2), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simpa using Nat.not_lt.mp hi),
        List.getElem?_eq_none (Nat.not_lt.mp hi)]
  · rw [if_neg (fun h => hij h.1), getD_set_ne l a d hij]

/-! ## Compiling Boolean functions to `TermCircuit` (`ofFun`, `compileLib`) -/

private lemma evalTermGates_append' (gs₁ gs₂ : List TermGate) (w : List Bool) :
    evalTermGates (gs₁ ++ gs₂) w = evalTermGates gs₂ (evalTermGates gs₁ w) := by
  simp only [evalTermGates, List.foldl_append]

private lemma evalTermGates_getD_lt' (gs : List TermGate) (w : List Bool) (i : ℕ)
    (hi : i < w.length) : (evalTermGates gs w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalTermGates, List.foldl_cons]
    have hlen : i < (w ++ [g.tt (w.getD g.in1 false) (w.getD g.in2 false)]).length := by
      simp only [List.length_append, List.length_singleton]
      omega
    change (evalTermGates gs _).getD i false = _
    rw [ih _ hlen, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left hi]
    rfl

private lemma getLastD_eq_getD' (l : List Bool) :
    l.getLastD false = l.getD (l.length - 1) false := by
  simp [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]

/-- Gates computing `g : (Fin k → Bool) → Bool` from wires `0 .. k - 1`, appended starting at
wire offset `off`, via Shannon expansion on the last variable. -/
def shannonGates : (k : ℕ) → ((Fin k → Bool) → Bool) → ℕ → List TermGate
  | 0, g, _ => [⟨0, 0, fun _ _ => g Fin.elim0⟩]
  | k + 1, g, off =>
    let gs0 := shannonGates k (fun y => g (Fin.snoc y false)) off
    let gs1 := shannonGates k (fun y => g (Fin.snoc y true)) (off + gs0.length)
    let off1 := off + gs0.length
    let off2 := off1 + gs1.length
    gs0 ++ gs1 ++
      [⟨k, off1 - 1, fun s a => !s && a⟩,
       ⟨k, off2 - 1, fun s b => s && b⟩,
       ⟨off2, off2 + 1, fun p q => p || q⟩]

private lemma shannonGates_pos : ∀ (k : ℕ) (g : (Fin k → Bool) → Bool) (off : ℕ),
    0 < (shannonGates k g off).length
  | 0, _, _ => by simp [shannonGates]
  | k + 1, _, _ => by
    simp only [shannonGates, List.length_append, List.length_cons, List.length_nil]
    omega

private def ShannonGatesWF (p : ℕ) (gs : List TermGate) : Prop :=
  ∀ i : ℕ, (hi : i < gs.length) → gs[i].in1 < p + i ∧ gs[i].in2 < p + i

private lemma shannonGatesWF_append {p : ℕ} {gs₁ gs₂ : List TermGate}
    (h1 : ShannonGatesWF p gs₁) (h2 : ShannonGatesWF (p + gs₁.length) gs₂) :
    ShannonGatesWF p (gs₁ ++ gs₂) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases hlt : i < gs₁.length
  · rw [List.getElem_append_left hlt]
    exact h1 i hlt
  · rw [List.getElem_append_right (by omega)]
    have h := h2 (i - gs₁.length) (by omega)
    omega

private lemma shannonGates_wf : ∀ (k : ℕ) (g : (Fin k → Bool) → Bool) (off : ℕ),
    k ≤ off → 0 < off → ShannonGatesWF off (shannonGates k g off)
  | 0, g, off, _, hoff => by
    intro i hi
    simp only [shannonGates, List.length_singleton] at hi
    obtain rfl : i = 0 := by omega
    simpa [shannonGates] using hoff
  | k + 1, g, off, hk, hoff => by
    dsimp only [shannonGates]
    set gs0 := shannonGates k (fun y => g (Fin.snoc y false)) off
    set gs1 := shannonGates k (fun y => g (Fin.snoc y true)) (off + gs0.length)
    have hpos0 : 0 < gs0.length := shannonGates_pos k _ off
    have hpos1 : 0 < gs1.length := shannonGates_pos k _ (off + gs0.length)
    have hwf0 : ShannonGatesWF off gs0 := shannonGates_wf k _ off (by omega) hoff
    have hwf1 : ShannonGatesWF (off + gs0.length) gs1 :=
      shannonGates_wf k _ (off + gs0.length) (by omega) (by omega)
    refine shannonGatesWF_append (shannonGatesWF_append hwf0 hwf1) ?_
    intro i hi
    rw [List.length_append]
    simp only [List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      · simp; omega

private lemma evalTermGates_mux (s a b : ℕ) (w : List Bool)
    (hs : s < w.length) (hb : b < w.length) :
    (evalTermGates
      [⟨s, a, fun sv av => !sv && av⟩,
       ⟨s, b, fun sv bv => sv && bv⟩,
       ⟨w.length, w.length + 1, fun p q => p || q⟩] w).getLastD false =
      if w.getD s false then w.getD b false else w.getD a false := by
  set v1 := !(w.getD s false) && w.getD a false
  set w1 := w ++ [v1]
  have hw1_len : w1.length = w.length + 1 := by simp [w1]
  have hw1_s : w1.getD s false = w.getD s false := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left hs]
  have hw1_b : w1.getD b false = w.getD b false := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left hb]
  have hw1_end : w1.getD w.length false = v1 := by
    simp [w1, List.getD_eq_getElem?_getD]
  set v2 := w.getD s false && w.getD b false
  set w2 := w1 ++ [v2]
  have hw2_end0 : w2.getD w.length false = v1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
      ← List.getD_eq_getElem?_getD, hw1_end]
  have hw2_end1 : w2.getD (w.length + 1) false = v2 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hw1_len]
    simp
  have hev : evalTermGates
      [⟨s, a, fun sv av => !sv && av⟩,
       ⟨s, b, fun sv bv => sv && bv⟩,
       ⟨w.length, w.length + 1, fun p q => p || q⟩] w = w2 ++ [v1 || v2] := by
    have h1 : evalTermGates
        [⟨s, a, fun sv av => !sv && av⟩,
         ⟨s, b, fun sv bv => sv && bv⟩,
         ⟨w.length, w.length + 1, fun p q => p || q⟩] w =
        evalTermGates [⟨s, b, fun sv bv => sv && bv⟩,
          ⟨w.length, w.length + 1, fun p q => p || q⟩] w1 := rfl
    have h2 : evalTermGates
        [⟨s, b, fun sv bv => sv && bv⟩,
         ⟨w.length, w.length + 1, fun p q => p || q⟩] w1 =
        evalTermGates [⟨w.length, w.length + 1, fun p q => p || q⟩] w2 := by
      rw [evalTermGates, List.foldl_cons]
      change evalTermGates [⟨w.length, w.length + 1, fun p q => p || q⟩]
        (w1 ++ [w1.getD s false && w1.getD b false]) = _
      rw [hw1_s, hw1_b]
    have h3 : evalTermGates [⟨w.length, w.length + 1, fun p q => p || q⟩] w2 =
        w2 ++ [v1 || v2] := by
      rw [evalTermGates, List.foldl_cons, List.foldl_nil, hw2_end0, hw2_end1]
    exact h1.trans (h2.trans h3)
  rw [hev, getLastD_eq_getD', List.length_append, List.length_singleton, Nat.add_sub_cancel,
    List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl]
  simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  dsimp only [v1, v2]
  cases w.getD s false <;> simp

private lemma evalTermGates_shannon : ∀ (k : ℕ) (g : (Fin k → Bool) → Bool) (w : List Bool),
    k ≤ w.length →
    (evalTermGates (shannonGates k g w.length) w).getLastD false =
      g (fun j : Fin k => w.getD j.1 false)
  | 0, g, w, _ => by
    simp only [shannonGates, evalTermGates, List.foldl_cons, List.foldl_nil]
    rw [getLastD_eq_getD', List.length_append, List.length_singleton, Nat.add_sub_cancel,
      List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl]
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    congr 1
    exact Subsingleton.elim _ _
  | k + 1, g, w, hk => by
    dsimp only [shannonGates]
    set g0 : (Fin k → Bool) → Bool := fun y => g (Fin.snoc y false)
    set g1 : (Fin k → Bool) → Bool := fun y => g (Fin.snoc y true)
    set gs0 := shannonGates k g0 w.length
    set gs1 := shannonGates k g1 (w.length + gs0.length)
    set w1 := evalTermGates gs0 w
    set w2 := evalTermGates gs1 w1
    have hpos0 : 0 < gs0.length := shannonGates_pos k g0 w.length
    have hpos1 : 0 < gs1.length := shannonGates_pos k g1 (w.length + gs0.length)
    have hw1_len : w1.length = w.length + gs0.length := evalTermGates_length gs0 w
    have hw2_len : w2.length = w.length + gs0.length + gs1.length := by
      have h : w2.length = w1.length + gs1.length := evalTermGates_length gs1 w1
      omega
    have hw1_last : w1.getLastD false = g0 (fun j : Fin k => w.getD j.1 false) :=
      evalTermGates_shannon k g0 w (by omega)
    have hw1_a : w1.getD (w.length + gs0.length - 1) false =
        g0 (fun j : Fin k => w.getD j.1 false) := by
      rw [← hw1_len, ← getLastD_eq_getD', hw1_last]
    have hw2_last : w2.getLastD false = g1 (fun j : Fin k => w1.getD j.1 false) := by
      have h := evalTermGates_shannon k g1 w1 (by rw [hw1_len]; omega)
      rwa [hw1_len] at h
    have hw2_b : w2.getD (w.length + gs0.length + gs1.length - 1) false =
        g1 (fun j : Fin k => w.getD j.1 false) := by
      rw [← hw2_len, ← getLastD_eq_getD', hw2_last]
      congr 1
      funext j
      exact evalTermGates_getD_lt' gs0 w j.1 (by have := j.isLt; omega)
    have hw2_k : w2.getD k false = w.getD k false := by
      change (evalTermGates gs1 w1).getD k false = _
      rw [evalTermGates_getD_lt' gs1 w1 k (by rw [hw1_len]; omega)]
      exact evalTermGates_getD_lt' gs0 w k (by omega)
    have hw2_a : w2.getD (w.length + gs0.length - 1) false =
        g0 (fun j : Fin k => w.getD j.1 false) := by
      change (evalTermGates gs1 w1).getD (w.length + gs0.length - 1) false = _
      rw [evalTermGates_getD_lt' gs1 w1 _ (by rw [hw1_len]; omega), hw1_a]
    rw [evalTermGates_append', evalTermGates_append']
    change (evalTermGates
      [⟨k, w.length + gs0.length - 1, fun s a => !s && a⟩,
       ⟨k, w.length + gs0.length + gs1.length - 1, fun s b => s && b⟩,
       ⟨w.length + gs0.length + gs1.length,
         w.length + gs0.length + gs1.length + 1, fun p q => p || q⟩] w2).getLastD false = _
    have hmux := evalTermGates_mux k (w.length + gs0.length - 1)
      (w.length + gs0.length + gs1.length - 1) w2
      (by rw [hw2_len]; omega) (by rw [hw2_len]; omega)
    rw [hw2_len] at hmux
    rw [hmux, hw2_k, hw2_a, hw2_b]
    have hsnoc : Fin.snoc (fun j : Fin k => w.getD j.1 false) (w.getD k false) =
        fun j : Fin (k + 1) => w.getD j.1 false := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp
      · simp
    rw [← hsnoc]
    dsimp only [g0, g1]
    cases w.getD k false <;> rfl

/-- Compile any Boolean function `f : (Fin n → Bool) → Bool` to a zero-hidden-bit
`TermCircuit`. -/
def ofFun (n : ℕ) (f : (Fin n → Bool) → Bool) : TermCircuit where
  numIn := n
  numHid := 0
  gates := shannonGates n f n

@[simp] lemma ofFun_numIn (n : ℕ) (f : (Fin n → Bool) → Bool) :
    (ofFun n f).numIn = n := rfl

@[simp] lemma ofFun_numHid (n : ℕ) (f : (Fin n → Bool) → Bool) :
    (ofFun n f).numHid = 0 := rfl

lemma ofFun_eval (n : ℕ) (f : (Fin n → Bool) → Bool) (x : Fin n → Bool)
    (z : Fin (ofFun n f).numHid → Bool) : (ofFun n f).eval x z = f x := by
  unfold TermCircuit.eval
  have hzlen : (List.ofFn z).length = 0 := by
    rw [List.length_ofFn]
    rfl
  have hz : List.ofFn z = [] := List.eq_nil_of_length_eq_zero hzlen
  have hlen : (List.ofFn x ++ List.ofFn z).length = n := by
    rw [List.length_append, List.length_ofFn, hzlen, Nat.add_zero]
  have hev := evalTermGates_shannon n f (List.ofFn x ++ List.ofFn z) (by omega)
  have hgate : shannonGates n f n = shannonGates n f (List.ofFn x ++ List.ofFn z).length := by
    rw [hlen]
  change (evalTermGates (shannonGates n f n) (List.ofFn x ++ List.ofFn z)).getLastD false = f x
  rw [hgate, hev]
  congr 1
  funext j
  rw [hz, List.append_nil, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp

lemma ofFun_wellFormed {n : ℕ} {f : (Fin n → Bool) → Bool} (hn : 0 < n) :
    (ofFun n f).WellFormed := by
  refine ⟨shannonGates_pos n f n, ?_⟩
  have hwf := shannonGates_wf n f n le_rfl hn
  intro i hi
  exact hwf i hi

/-- Compile a fixed function library `FLib` into a list of zero-hidden-bit `TermCircuit`s. -/
def compileLib (lib : FLib) : List TermCircuit :=
  lib.map (fun p => ofFun p.1 p.2)

@[simp] lemma compileLib_length (lib : FLib) : (compileLib lib).length = lib.length := by
  simp [compileLib]

lemma compileLib_getElem? (lib : FLib) (i : ℕ) :
    (compileLib lib)[i]? = (lib[i]?).map (fun p => ofFun p.1 p.2) := by
  simp [compileLib]

/-! ## Compiling `FCon` and `List FCon` (`FCon.toSymOp`, `progOfFCons`) -/

namespace FCon

/-- Compile a strided constraint `C` into a `SymOp.repeatBlock` (AND-fold). -/
def toSymOp (C : FCon) : SymOp :=
  .repeatBlock C.count false C.tag (List.ofFn (fun j : Fin C.n => (C.off j, C.stride j)))

private lemma foldl_and_eq_true (f : ℕ → Bool) : ∀ (n : ℕ) (init : Bool),
    (List.range n).foldl (fun acc r => acc && f r) init = true ↔
      init = true ∧ ∀ r < n, f r = true
  | 0, init => by simp
  | n + 1, init => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Bool.and_eq_true, foldl_and_eq_true f n init]
    constructor
    · rintro ⟨⟨hi, hlt⟩, hn⟩
      refine ⟨hi, fun r hr => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hr' | rfl
      · exact hlt r hr'
      · exact hn
    · rintro ⟨hi, h⟩
      exact ⟨⟨hi, fun r hr => h r (Nat.lt_succ_of_lt hr)⟩, h n (Nat.lt_succ_self n)⟩

/-- Evaluating `C.toSymOp` against `compileLib lib` (for any `trie`) checks `C.Holds w`. -/
lemma toSymOp_eval {C : FCon} {lib : FLib} {L : List FCon} {trie : List PrefixTrieNode}
    (hT : FCons.Tagged lib L) (hC : C ∈ L) (w : List Bool) :
    C.toSymOp.eval (compileLib lib) trie w = true ↔ C.Holds w := by
  obtain ⟨_, htag⟩ := hT C hC
  simp only [toSymOp, SymOp.eval, evalRepeat, compileLib_getElem?, htag, Option.map_some]
  have hstep : (fun (acc : Bool) (r : ℕ) =>
      let xSub : Fin (ofFun C.n C.f).numIn → Bool := fun j =>
        let (off, stride) :=
          (List.ofFn (fun j : Fin C.n => (C.off j, C.stride j))).getD j.val (0, 0)
        w.getD (off + r * stride) false
      let bit := (ofFun C.n C.f).eval xSub (fun _ => false)
      if false then Bool.xor acc bit else acc && bit) =
      (fun acc r => acc && C.f (C.input w r)) := by
    funext acc r
    dsimp only
    have hx : (fun j : Fin (ofFun C.n C.f).numIn =>
        let (off, stride) :=
          (List.ofFn (fun j : Fin C.n => (C.off j, C.stride j))).getD j.val (0, 0)
        w.getD (off + r * stride) false) = C.input w r := by
      funext j
      have hj : (j : ℕ) < C.n := j.isLt
      simp only [FCon.input, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hj,
        Option.getD_some]
      rfl
    simp only [Bool.false_eq_true, ↓reduceIte, hx, ofFun_eval]
  rw [hstep]
  simp only [Bool.not_false, foldl_and_eq_true (fun r => C.f (C.input w r)) C.count true]
  simp [FCon.Holds]

end FCon

/-- Compile a list of constraints `L` over library `lib` into a `SymbolicTermProg`. -/
def progOfFCons (numIn numHid : ℕ) (lib : FLib) (L : List FCon) : SymbolicTermProg where
  numIn := numIn
  numHid := numHid
  lib := compileLib lib
  trie := []
  ops := L.map FCon.toSymOp

@[simp] lemma progOfFCons_numIn {numIn numHid : ℕ} {lib : FLib} {L : List FCon} :
    (progOfFCons numIn numHid lib L).numIn = numIn := rfl

@[simp] lemma progOfFCons_numHid {numIn numHid : ℕ} {lib : FLib} {L : List FCon} :
    (progOfFCons numIn numHid lib L).numHid = numHid := rfl

@[simp] lemma progOfFCons_lib {numIn numHid : ℕ} {lib : FLib} {L : List FCon} :
    (progOfFCons numIn numHid lib L).lib = compileLib lib := rfl

@[simp] lemma progOfFCons_trie {numIn numHid : ℕ} {lib : FLib} {L : List FCon} :
    (progOfFCons numIn numHid lib L).trie = [] := rfl

@[simp] lemma progOfFCons_ops {numIn numHid : ℕ} {lib : FLib} {L : List FCon} :
    (progOfFCons numIn numHid lib L).ops = L.map FCon.toSymOp := rfl

@[simp] lemma progOfFCons_ops_length {numIn numHid : ℕ} {lib : FLib} {L : List FCon} :
    (progOfFCons numIn numHid lib L).ops.length = L.length := by
  simp [progOfFCons]

lemma progOfFCons_wellFormed {numIn numHid : ℕ} {lib : FLib} {L : List FCon}
    (hT : FCons.Tagged lib L) (hB : FCons.InBounds L (numIn + numHid))
    (hlib : ∀ p ∈ lib, 0 < p.1) :
    (progOfFCons numIn numHid lib L).WellFormed := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    simp only [progOfFCons_lib, compileLib, List.mem_map] at hc
    obtain ⟨p, hp, rfl⟩ := hc
    exact ⟨ofFun_wellFormed (hlib p hp), rfl⟩
  · simp [progOfFCons_trie]
  · intro op hop
    simp only [progOfFCons_ops, List.mem_map] at hop
    obtain ⟨C, hC, rfl⟩ := hop
    obtain ⟨_, htag⟩ := hT C hC
    have hlt_lib : C.tag < lib.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at htag
      exact absurd htag (by simp)
    have hlt : C.tag < (progOfFCons numIn numHid lib L).lib.length := by
      simpa using hlt_lib
    have hget : lib[C.tag] = ⟨C.n, C.f⟩ := by
      rw [List.getElem?_eq_getElem hlt_lib] at htag
      exact Option.some.inj htag
    refine ⟨hlt, ?_, ?_⟩
    · simp [compileLib, hget]
    · intro a ha
      simp only [List.mem_ofFn] at ha
      obtain ⟨j, rfl⟩ := ha
      exact hB C hC j

private lemma foldl_and_list_eq_true {α : Type*} (p : α → Bool) : ∀ (l : List α) (init : Bool),
    l.foldl (fun acc a => acc && p a) init = true ↔ init = true ∧ ∀ a ∈ l, p a = true
  | [], init => by simp
  | a :: l, init => by
    rw [List.foldl_cons, foldl_and_list_eq_true p l, Bool.and_eq_true]
    constructor
    · rintro ⟨⟨hi, ha⟩, hl⟩
      refine ⟨hi, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact ha
      · exact hl b hb'
    · rintro ⟨hi, h⟩
      exact ⟨⟨hi, h a (List.mem_cons_self ..)⟩, fun b hb => h b (List.mem_cons_of_mem _ hb)⟩

lemma progOfFCons_eval {numIn numHid : ℕ} {lib : FLib} {L : List FCon}
    (hT : FCons.Tagged lib L) (x : Fin numIn → Bool) (z : Fin numHid → Bool) :
    (progOfFCons numIn numHid lib L).eval x z = true ↔ FCons.Holds L (wiresOf x z) := by
  unfold SymbolicTermProg.eval
  change (L.map FCon.toSymOp).foldl
      (fun acc op => acc && op.eval (compileLib lib) [] (wiresOf x z)) true = true ↔
    FCons.Holds L (wiresOf x z)
  rw [foldl_and_list_eq_true]
  simp only [true_and, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro h C hC
    exact (FCon.toSymOp_eval hT hC (wiresOf x z)).mp (h C hC)
  · intro h C hC
    exact (FCon.toSymOp_eval hT hC (wiresOf x z)).mpr (h C hC)

/-! ## Generic wire gadgets over `basicLib` -/

/-- Fixed 3-entry check library: tag `0` checks `false`, tag `1` checks `true`, tag `2` checks
equality of two wires. -/
def basicLib : FLib :=
  [⟨1, fun x => !x 0⟩,
   ⟨1, fun x => x 0⟩,
   ⟨2, fun x => x 0 == x 1⟩]

@[simp] lemma basicLib_length : basicLib.length = 3 := rfl

lemma basicLib_pos : ∀ p ∈ basicLib, 0 < p.1 := by
  intro p hp
  simp only [basicLib, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> simp

/-- Constraint forcing wire `off` to equal `b`. -/
def bitCon (off : ℕ) (b : Bool) : FCon where
  n := 1
  f := if b then (fun x => x 0) else (fun x => !x 0)
  count := 1
  off := fun _ => off
  stride := fun _ => 0
  tag := if b then 1 else 0

lemma bitCon_tagged (off : ℕ) (b : Bool) : FCons.Tagged basicLib [bitCon off b] := by
  intro C hC
  simp only [List.mem_singleton] at hC
  subst hC
  cases b <;> simp [bitCon, basicLib]

lemma bitCon_inBounds {off N : ℕ} (b : Bool) (hoff : off < N) :
    (bitCon off b).InBounds N := by
  intro _
  refine ⟨by simp [bitCon]; omega, by simp [bitCon], fun r hr => ?_⟩
  simp only [bitCon] at hr ⊢
  omega

lemma bitCon_holds_iff (off : ℕ) (b : Bool) (w : List Bool) :
    (bitCon off b).Holds w ↔ w.getD off false = b := by
  cases b <;> simp [FCon.Holds, bitCon, FCon.input]

/-- Constraint forcing `w[off₁ + k] = w[off₂ + k]` for all `k < len`. -/
def eqRangeCon (off₁ off₂ len : ℕ) : FCon where
  n := 2
  f := fun x => x 0 == x 1
  count := len
  off := fun j => if j.1 = 0 then off₁ else off₂
  stride := fun _ => if len = 0 then 0 else 1
  tag := 2

lemma eqRangeCon_tagged (off₁ off₂ len : ℕ) :
    FCons.Tagged basicLib [eqRangeCon off₁ off₂ len] := by
  intro C hC
  simp only [List.mem_singleton] at hC
  subst hC
  simp [eqRangeCon, basicLib]

lemma eqRangeCon_inBounds {off₁ off₂ len N : ℕ}
    (h₁ : off₁ + len ≤ N) (h₂ : off₂ + len ≤ N) :
    (eqRangeCon off₁ off₂ len).InBounds N := by
  intro j
  rcases j with ⟨j, hj⟩
  dsimp only [eqRangeCon] at hj
  by_cases h0 : len = 0
  · subst h0
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
      · simp [eqRangeCon]; omega
  · have hpos : 1 ≤ N := by omega
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · refine ⟨by simp [eqRangeCon]; omega, by simp [eqRangeCon, h0, hpos], fun r hr => ?_⟩
      simp only [eqRangeCon, ↓reduceIte, h0, mul_one] at hr ⊢
      omega
    · refine ⟨by simp [eqRangeCon]; omega, by simp [eqRangeCon, h0, hpos], fun r hr => ?_⟩
      simp only [eqRangeCon, Nat.one_ne_zero, ↓reduceIte, h0, mul_one] at hr ⊢
      omega

lemma eqRangeCon_holds_iff (off₁ off₂ len : ℕ) (w : List Bool) :
    (eqRangeCon off₁ off₂ len).Holds w ↔
      ∀ k < len, w.getD (off₁ + k) false = w.getD (off₂ + k) false := by
  simp only [FCon.Holds, eqRangeCon, FCon.input]
  constructor
  · intro h k hk
    have hne : len ≠ 0 := by omega
    have hk' := h k hk
    simp only [Fin.isValue, Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero,
      hne, mul_one, beq_iff_eq] at hk'
    exact hk'
  · intro h r hr
    have hne : len ≠ 0 := by omega
    simp only [Fin.isValue, Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero,
      hne, mul_one, beq_iff_eq]
    exact h r hr

/-- Constraint forcing `w[off + k] = false` for all `k < len`. -/
def zeroRangeCon (off len : ℕ) : FCon where
  n := 1
  f := fun x => !x 0
  count := len
  off := fun _ => off
  stride := fun _ => if len = 0 then 0 else 1
  tag := 0

lemma zeroRangeCon_tagged (off len : ℕ) :
    FCons.Tagged basicLib [zeroRangeCon off len] := by
  intro C hC
  simp only [List.mem_singleton] at hC
  subst hC
  simp [zeroRangeCon, basicLib]

lemma zeroRangeCon_inBounds {off len N : ℕ} (h : off + len ≤ N) :
    (zeroRangeCon off len).InBounds N := by
  intro _
  by_cases h0 : len = 0
  · subst h0
    simp [zeroRangeCon]
    omega
  · refine ⟨by simp [zeroRangeCon]; omega, by simp [zeroRangeCon, h0]; omega, fun r hr => ?_⟩
    simp only [zeroRangeCon, h0, ↓reduceIte, mul_one] at hr ⊢
    omega

lemma zeroRangeCon_holds_iff (off len : ℕ) (w : List Bool) :
    (zeroRangeCon off len).Holds w ↔ ∀ k < len, w.getD (off + k) false = false := by
  simp only [FCon.Holds, zeroRangeCon, FCon.input]
  constructor
  · intro h k hk
    have hne : len ≠ 0 := by omega
    simpa [hne] using h k hk
  · intro h r hr
    have hne : len ≠ 0 := by omega
    simpa [hne] using h r hr

/-- Constraints forcing `dst[k] = src[k]` for `k < len` and `dst[k] = false` for
`len ≤ k < total`. -/
def copyPadCons (srcOff len dstOff total : ℕ) : List FCon :=
  [eqRangeCon srcOff dstOff len, zeroRangeCon (dstOff + len) (total - len)]

@[simp] lemma copyPadCons_length (srcOff len dstOff total : ℕ) :
    (copyPadCons srcOff len dstOff total).length = 2 := rfl

lemma copyPadCons_tagged (srcOff len dstOff total : ℕ) :
    FCons.Tagged basicLib (copyPadCons srcOff len dstOff total) := by
  intro C hC
  simp only [copyPadCons, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl
  · exact eqRangeCon_tagged srcOff dstOff len _ (List.mem_singleton.mpr rfl)
  · exact zeroRangeCon_tagged (dstOff + len) (total - len) _ (List.mem_singleton.mpr rfl)

lemma copyPadCons_inBounds {srcOff len dstOff total N : ℕ}
    (hlen : len ≤ total) (hsrc : srcOff + len ≤ N) (hdst : dstOff + total ≤ N) :
    FCons.InBounds (copyPadCons srcOff len dstOff total) N := by
  intro C hC
  simp only [copyPadCons, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl
  · exact eqRangeCon_inBounds hsrc (by omega)
  · exact zeroRangeCon_inBounds (by omega)

lemma copyPadCons_holds_iff {srcOff len dstOff total : ℕ}
    (hlen : len ≤ total) (w : List Bool) :
    FCons.Holds (copyPadCons srcOff len dstOff total) w ↔
      RegionEq w dstOff total (fun k => decide (k < len) && w.getD (srcOff + k) false) := by
  simp only [copyPadCons, FCons.holds_cons, FCons.holds_nil, and_true,
    eqRangeCon_holds_iff, zeroRangeCon_holds_iff, RegionEq]
  constructor
  · rintro ⟨heq, hzero⟩ k hk
    by_cases hklen : k < len
    · simp only [hklen, decide_true, Bool.true_and]
      exact (heq k hklen).symm
    · simp only [hklen, decide_false, Bool.false_and]
      have hlt : k - len < total - len := by omega
      have hz := hzero (k - len) hlt
      rwa [show dstOff + len + (k - len) = dstOff + k by omega] at hz
  · intro hreg
    refine ⟨fun k hk => ?_, fun r hr => ?_⟩
    · have hr := hreg k (by omega)
      simp only [hk, decide_true, Bool.true_and] at hr
      exact hr.symm
    · have hr' := hreg (len + r) (by omega)
      have hnot : ¬ len + r < len := by omega
      simp only [hnot, decide_false, Bool.false_and] at hr'
      rwa [← Nat.add_assoc] at hr'

end Superlinear.CompressionBridge
