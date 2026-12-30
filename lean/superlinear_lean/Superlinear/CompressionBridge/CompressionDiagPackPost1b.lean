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

public import Superlinear.CompressionBridge.CompressionDiagPackPost1a

/-!
# Compression-to-Diag `canonPack` Post-Substitution Builders (Part 1b: `St6` Defs and Base Proofs)

Re-exports `CompressionDiagPackPost1a` (`hBuildPackLayout`, `hBuildPackSt7Params`) and defines
`hBuildPackSt6Params`, its clobbers, heap and cost bounds, static checks, and the shared
soundness helpers (pure formulas, `pp1_Emits`/`pp1_Runs`, context, leaf helpers, `Init`, and
`packSt6BuildCD`) under `PackPost1Aux`. `CompressionDiagPackPost1` re-exports this module and
completes `evalMemStmt_hBuildPackSt6Params`.

Because `(finFunctionFinEquiv (m := 2) (n := m) s).val = vecToNat s`, `P.slotEquiv` is the
identity on little-endian `ℕ` words, so `CanonEquivMemOK` is not required and
`hBuildPackSt6Params` depends only on `m : ℕ`.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

/-! ### §1: Pure Bit-Level and List-Level Formulas for `canonPackSt6` -/

namespace PackPost1Aux

section PackSt6Pure

lemma pp1_finFnFin2_val : ∀ (n : ℕ) (s : Fin n → ZMod 2),
    (finFunctionFinEquiv (m := 2) (n := n) s).val = vecToNat s
  | 0, s => by simp [vecToNat]
  | n + 1, s => by
    change (∑ i : Fin (n + 1), (s i : Fin 2).val * 2 ^ i.val) = vecToNat s
    rw [Fin.sum_univ_succ]
    dsimp only [vecToNat, Fin.val_zero, Fin.val_succ]
    rw [pow_zero, Nat.mul_one]
    have h0 : (s 0 : Fin 2).val = if s 0 = 1 then 1 else 0 := by
      generalize s 0 = z
      fin_cases z <;> rfl
    have htail : (∑ i : Fin n, (s i.succ : Fin 2).val * 2 ^ (i.val + 1)) =
        2 * ∑ i : Fin n, (s i.succ : Fin 2).val * 2 ^ i.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ']; ring
    rw [h0, htail]
    exact congrArg (_ + 2 * ·) (pp1_finFnFin2_val n (fun i => s i.succ))

lemma pp1_slotEquiv_val {G : LaneBaseGraph} (P : LanePackSetup G)
    (s : Fin P.m → ZMod 2) : (P.slotEquiv s).val = vecToNat s :=
  (pack_slotEquiv_val P s).trans (pp1_finFnFin2_val P.m s)

lemma pp1_slotEquiv_symm_val {G : LaneBaseGraph} (P : LanePackSetup G) (h : Fin G.d) :
    vecToNat (P.slotEquiv.symm h) = h.val := by
  rw [← pp1_slotEquiv_val P, Equiv.apply_symm_apply]

lemma pp1_zmod2_sub_eq_add {k : ℕ} (a b : Fin k → ZMod 2) : a - b = a + b := by
  have hz : ∀ x y : ZMod 2, x - y = x + y := by decide
  exact funext fun i => hz (a i) (b i)

lemma pp1_vecToNat_add {k : ℕ} (a b : Fin k → ZMod 2) :
    vecToNat (a + b) = vecToNat a ^^^ vecToNat b :=
  finVecEquiv_add a b

lemma pp1_vecToNat_sub {k : ℕ} (a b : Fin k → ZMod 2) :
    vecToNat (a - b) = vecToNat a ^^^ vecToNat b := by
  rw [pp1_zmod2_sub_eq_add, pp1_vecToNat_add]

lemma pp1_vecToNat_zero (k : ℕ) : vecToNat (0 : Fin k → ZMod 2) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  by_cases hi : i < k
  · exact (vecToNat_testBit (0 : Fin k → ZMod 2) ⟨i, hi⟩).trans
      (decide_eq_false (by change (0 : ZMod 2) ≠ 1; decide))
  · exact vecToNat_testBit_ge _ (Nat.le_of_not_lt hi)

lemma pp1_laneEquiv_u {G : LaneBaseGraph} (P : LanePackSetup G) (lw : G.Lane) :
    vecToNat (P.laneEquiv lw).1 = vecToNat lw &&& (2 ^ (P.m + 2) - 1) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases hk : k < P.m + 2
  · rw [decide_eq_true hk, Bool.and_true]
    have hidx : k < G.L := by have := P.hL; omega
    rw [show (vecToNat (P.laneEquiv lw).1).testBit k =
        decide ((P.laneEquiv lw).1 ⟨k, hk⟩ = 1) from vecToNat_testBit _ ⟨k, hk⟩,
      show (vecToNat lw).testBit k = decide (lw ⟨k, hidx⟩ = 1) from vecToNat_testBit _ ⟨k, hidx⟩]
    congr 2
  · rw [decide_eq_false hk, Bool.and_false]
    exact vecToNat_testBit_ge _ (Nat.le_of_not_lt hk)

lemma pp1_laneEquiv_s {G : LaneBaseGraph} (P : LanePackSetup G) (lw : G.Lane) :
    vecToNat (P.laneEquiv lw).2.1 = (vecToNat lw >>> (P.m + 2)) &&& (2 ^ P.m - 1) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases hk : k < P.m
  · rw [decide_eq_true hk, Bool.and_true]
    have hidx : P.m + 2 + k < G.L := by have := P.hL; omega
    rw [show (vecToNat (P.laneEquiv lw).2.1).testBit k =
        decide ((P.laneEquiv lw).2.1 ⟨k, hk⟩ = 1) from vecToNat_testBit _ ⟨k, hk⟩,
      show (vecToNat lw).testBit (P.m + 2 + k) =
        decide (lw ⟨P.m + 2 + k, hidx⟩ = 1) from vecToNat_testBit _ ⟨P.m + 2 + k, hidx⟩]
    congr 2
  · rw [decide_eq_false hk, Bool.and_false]
    exact vecToNat_testBit_ge _ (Nat.le_of_not_lt hk)

lemma pp1_laneEquiv_j {G : LaneBaseGraph} (P : LanePackSetup G) (lw : G.Lane) :
    vecToNat (P.laneEquiv lw).2.2.1 =
      (vecToNat lw >>> (2 * P.m + 2)) &&& (lanePackJ (2 ^ P.m) - 1) := by
  conv_rhs => rw [packColor_lanePackJ_eq_pow]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases hk : k < Nat.log 2 (lanePackJ (2 ^ P.m))
  · rw [decide_eq_true hk, Bool.and_true]
    have hidx : 2 * P.m + 2 + k < G.L := by have := P.hL; omega
    rw [show (vecToNat (P.laneEquiv lw).2.2.1).testBit k =
        decide ((P.laneEquiv lw).2.2.1 ⟨k, hk⟩ = 1) from vecToNat_testBit _ ⟨k, hk⟩,
      show (vecToNat lw).testBit (2 * P.m + 2 + k) =
        decide (lw ⟨2 * P.m + 2 + k, hidx⟩ = 1) from vecToNat_testBit _ ⟨2 * P.m + 2 + k, hidx⟩]
    have hbit : (P.laneEquiv lw).2.2.1 ⟨k, hk⟩ = lw ⟨2 * P.m + 2 + k, hidx⟩ := by
      change lw (Fin.cast P.hL.symm
        (Fin.castAdd P.L' (Fin.natAdd (P.m + 2 + P.m) ⟨k, hk⟩))) = _
      congr 1; apply Fin.ext; simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]; omega
    rw [hbit]
  · rw [decide_eq_false hk, Bool.and_false]
    exact vecToNat_testBit_ge _ (Nat.le_of_not_lt hk)

lemma pp1_laneEquiv_g {G : LaneBaseGraph} (P : LanePackSetup G) (lw : G.Lane) :
    vecToNat (P.laneEquiv lw).2.2.2 = vecToNat lw >>> lanePackBits P.m := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_shiftRight]
  by_cases hk : k < P.L'
  · have hidx : lanePackBits P.m + k < G.L := by
      have := P.hL; unfold lanePackBits; omega
    rw [show (vecToNat (P.laneEquiv lw).2.2.2).testBit k =
        decide ((P.laneEquiv lw).2.2.2 ⟨k, hk⟩ = 1) from vecToNat_testBit _ ⟨k, hk⟩,
      show (vecToNat lw).testBit (lanePackBits P.m + k) =
        decide (lw ⟨lanePackBits P.m + k, hidx⟩ = 1) from vecToNat_testBit _ ⟨_, hidx⟩]
    congr 2
  · rw [vecToNat_testBit_ge _ (Nat.le_of_not_lt hk),
      vecToNat_testBit_ge _ (by have := P.hL; unfold lanePackBits; omega)]

/-- Packs `(u, s, j, g)` into a single little-endian `G.Lane` word via disjoint-slice XOR. -/
def pp1_packLane (m u s j g : ℕ) : ℕ :=
  u ^^^ (s * 2 ^ (m + 2)) ^^^ (j * 2 ^ (2 * m + 2)) ^^^ (g * 2 ^ lanePackBits m)

lemma pp1_testBit_mul_pow (x c k : ℕ) :
    (x * 2 ^ c).testBit k = (decide (c ≤ k) && x.testBit (k - c)) := by
  rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]

lemma pp1_packLane_lt {m L'' u s j g : ℕ}
    (hu : u < 2 ^ (m + 2)) (hs : s < 2 ^ m)
    (hj : j < lanePackJ (2 ^ m)) (hg : g < 2 ^ L'') :
    pp1_packLane m u s j g < 2 ^ (lanePackBits m + L'') := by
  set L := lanePackBits m + L''
  have hpb : lanePackBits m = (m + 2) + m + Nat.log 2 (lanePackJ (2 ^ m)) := rfl
  have h1 : u < 2 ^ L := lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) (by omega))
  have h2 : s * 2 ^ (m + 2) < 2 ^ L := by
    calc s * 2 ^ (m + 2) < 2 ^ m * 2 ^ (m + 2) :=
          Nat.mul_lt_mul_of_pos_right hs (Nat.two_pow_pos _)
      _ = 2 ^ (m + (m + 2)) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : j * 2 ^ (2 * m + 2) < 2 ^ L := by
    rw [packColor_lanePackJ_eq_pow] at hj
    calc j * 2 ^ (2 * m + 2) < 2 ^ Nat.log 2 (lanePackJ (2 ^ m)) * 2 ^ (2 * m + 2) :=
          Nat.mul_lt_mul_of_pos_right hj (Nat.two_pow_pos _)
      _ = 2 ^ (Nat.log 2 (lanePackJ (2 ^ m)) + (2 * m + 2)) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
  have h4 : g * 2 ^ lanePackBits m < 2 ^ L := by
    calc g * 2 ^ lanePackBits m < 2 ^ L'' * 2 ^ lanePackBits m :=
          Nat.mul_lt_mul_of_pos_right hg (Nat.two_pow_pos _)
      _ = 2 ^ L := by rw [← pow_add, Nat.add_comm]
  exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow h1 h2) h3) h4

lemma pp1_laneEquiv_symm_val {G : LaneBaseGraph} (P : LanePackSetup G)
    (U : Fin (P.m + 2) → ZMod 2) (s : Fin P.m → ZMod 2)
    (j : LaneTag (2 ^ P.m)) (g : Fin P.L' → ZMod 2) :
    vecToNat (P.laneEquiv.symm (U, s, j, g)) =
      pp1_packLane P.m (vecToNat U) (vecToNat s) (vecToNat j) (vecToNat g) := by
  set lw := P.laneEquiv.symm (U, s, j, g)
  have hinv : P.laneEquiv lw = (U, s, j, g) := P.laneEquiv.apply_symm_apply _
  have hu := pp1_laneEquiv_u P lw; rw [hinv] at hu
  have hs := pp1_laneEquiv_s P lw; rw [hinv] at hs
  have hj := pp1_laneEquiv_j P lw; rw [hinv] at hj
  have hg := pp1_laneEquiv_g P lw; rw [hinv] at hg
  have hpb : lanePackBits P.m = (P.m + 2) + P.m + Nat.log 2 (lanePackJ (2 ^ P.m)) := rfl
  apply Nat.eq_of_testBit_eq
  intro k
  dsimp only [pp1_packLane]
  simp only [Nat.testBit_xor, pp1_testBit_mul_pow]
  by_cases h1 : k < P.m + 2
  · have htb := congrArg (fun x => x.testBit k) hu
    simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true h1,
      Bool.and_true] at htb
    rw [decide_eq_false (by omega : ¬ P.m + 2 ≤ k),
      decide_eq_false (by omega : ¬ 2 * P.m + 2 ≤ k),
      decide_eq_false (by omega : ¬ lanePackBits P.m ≤ k)]
    simp [htb]
  · by_cases h2 : k < 2 * P.m + 2
    · have htb := congrArg (fun x => x.testBit (k - (P.m + 2))) hs
      have hlt : k - (P.m + 2) < P.m := by omega
      simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
        decide_eq_true hlt, Bool.and_true,
        show P.m + 2 + (k - (P.m + 2)) = k by omega] at htb
      rw [vecToNat_testBit_ge U (by omega), decide_eq_true (by omega : P.m + 2 ≤ k),
        decide_eq_false (by omega : ¬ 2 * P.m + 2 ≤ k),
        decide_eq_false (by omega : ¬ lanePackBits P.m ≤ k)]
      simp [htb]
    · by_cases h3 : k < lanePackBits P.m
      · have htb := congrArg (fun x => x.testBit (k - (2 * P.m + 2))) hj
        have hlt : k - (2 * P.m + 2) < Nat.log 2 (lanePackJ (2 ^ P.m)) := by omega
        conv at htb => rhs; rw [packColor_lanePackJ_eq_pow]
        simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
          decide_eq_true hlt, Bool.and_true,
          show 2 * P.m + 2 + (k - (2 * P.m + 2)) = k by omega] at htb
        rw [vecToNat_testBit_ge U (by omega), vecToNat_testBit_ge s (by omega),
          decide_eq_true (by omega : 2 * P.m + 2 ≤ k),
          decide_eq_false (by omega : ¬ lanePackBits P.m ≤ k)]
        simp [htb]
      · have htb := congrArg (fun x => x.testBit (k - lanePackBits P.m)) hg
        simp only [Nat.testBit_shiftRight,
          show lanePackBits P.m + (k - lanePackBits P.m) = k by omega] at htb
        rw [vecToNat_testBit_ge U (by omega), vecToNat_testBit_ge s (by omega),
          vecToNat_testBit_ge j (by omega), decide_eq_true (by omega : lanePackBits P.m ≤ k)]
        simp [htb]

lemma pp1_cLane_val {G : LaneBaseGraph} (P : LanePackSetup G)
    (β : P.Bundle) (U : Fin (P.m + 2) → ZMod 2) :
    vecToNat (P.cLane β U) =
      pp1_packLane P.m (vecToNat U) β.2.1.val
        (vecToNat β.2.2.1 ^^^ vecToNat (P.phi β.1)) (vecToNat β.2.2.2) := by
  unfold LanePackSetup.cLane
  rw [pp1_laneEquiv_symm_val, pp1_slotEquiv_symm_val, pp1_vecToNat_add]

lemma pp1_xor_assoc_comm (a b c : ℕ) : a ^^^ b ^^^ c = a ^^^ c ^^^ b := by
  rw [Nat.xor_assoc, Nat.xor_comm b c, ← Nat.xor_assoc]

/-- Parity of the lowest `k` bits of `x` (`0` or `1`). -/
def pp1_parity : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x => pp1_parity k x ^^^ ((x >>> k) &&& 1)

lemma pp1_and_one_eq (x k : ℕ) :
    (x >>> k) &&& 1 = if x.testBit k then 1 else 0 := by
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : x / 2 ^ k % 2 = 1
  · simp [h]
  · have h0 : x / 2 ^ k % 2 = 0 := by omega
    simp [h0]

lemma pp1_parity_lt : ∀ (k x : ℕ), pp1_parity k x < 2
  | 0, _ => Nat.zero_lt_succ 1
  | k + 1, x => by
    have ih := pp1_parity_lt k x
    have hb : (x >>> k) &&& 1 < 2 := by rw [pp1_and_one_eq]; split_ifs <;> decide
    exact Nat.xor_lt_two_pow (n := 1) ih hb

lemma pp1_dot_eq_parity : ∀ (k a b : ℕ),
    LanePackSetup.dot (natToVec k a) (natToVec k b) = (pp1_parity k (a &&& b) : ZMod 2)
  | 0, _, _ => by simp [LanePackSetup.dot, pp1_parity]
  | k + 1, a, b => by
    unfold LanePackSetup.dot
    rw [Fin.sum_univ_castSucc]
    have hih : (∑ i : Fin k, natToVec (k + 1) a i.castSucc * natToVec (k + 1) b i.castSucc) =
        (pp1_parity k (a &&& b) : ZMod 2) := pp1_dot_eq_parity k a b
    have hlast : natToVec (k + 1) a (Fin.last k) * natToVec (k + 1) b (Fin.last k) =
        (((a &&& b) >>> k) &&& 1 : ℕ) := by
      dsimp only [natToVec, Fin.val_last]
      rw [pp1_and_one_eq, Nat.testBit_and]
      by_cases ha : a.testBit k = true <;> by_cases hb : b.testBit k = true <;> simp [ha, hb]
    rw [hih, hlast]
    dsimp only [pp1_parity]
    have hp := pp1_parity_lt k (a &&& b)
    have hq : ((a &&& b) >>> k) &&& 1 < 2 := by rw [pp1_and_one_eq]; split_ifs <;> decide
    generalize pp1_parity k (a &&& b) = p at hp ⊢
    generalize ((a &&& b) >>> k) &&& 1 = q at hq ⊢
    rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;>
      rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl <;> decide

lemma pp1_dot_zero_iff (k a b : ℕ) :
    LanePackSetup.dot (natToVec k a) (natToVec k b) = 0 ↔ pp1_parity k (a &&& b) = 0 := by
  rw [pp1_dot_eq_parity]
  have hp := pp1_parity_lt k (a &&& b)
  rcases (show pp1_parity k (a &&& b) = 0 ∨ pp1_parity k (a &&& b) = 1 by omega) with h | h <;>
    simp [h]

lemma pp1_dot_one_iff (k a b : ℕ) :
    LanePackSetup.dot (natToVec k a) (natToVec k b) = 1 ↔ pp1_parity k (a &&& b) ≠ 0 := by
  rw [pp1_dot_eq_parity]
  have hp := pp1_parity_lt k (a &&& b)
  rcases (show pp1_parity k (a &&& b) = 0 ∨ pp1_parity k (a &&& b) = 1 by omega) with h | h <;>
    simp [h]

lemma pp1_dedup_map_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) : ∀ l : List α, (l.map f).dedup = l.dedup.map f
  | [] => rfl
  | a :: xs => by
    simp only [List.map_cons, List.dedup_cons, List.mem_map]
    have hiff : (∃ x ∈ xs, f x = f a) ↔ a ∈ xs :=
      ⟨fun ⟨x, hx, he⟩ => hf he ▸ hx, fun ha => ⟨a, ha, rfl⟩⟩
    by_cases ha : a ∈ xs
    · rw [if_pos (hiff.mpr ha), if_pos ha, pp1_dedup_map_inj f hf xs]
    · rw [if_neg (mt hiff.mp ha), if_neg ha, List.map_cons, pp1_dedup_map_inj f hf xs]

lemma pp1_dedup_eq_range : ∀ l : List ℕ,
    l.dedup = (List.range l.length).flatMap fun i =>
      if l.getD i 0 ∈ l.drop (i + 1) then [] else [l.getD i 0]
  | [] => rfl
  | a :: xs => by
    rw [List.dedup_cons, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map, pp1_dedup_eq_range xs]
    change (if a ∈ xs then _ else a :: _) =
      (if a ∈ xs then [] else [a]) ++
        (List.range xs.length).flatMap fun i =>
          if xs.getD i 0 ∈ xs.drop (i + 1) then [] else [xs.getD i 0]
    by_cases ha : a ∈ xs <;> simp [ha]

lemma pp1_mem_drop_iff (l : List ℕ) (lo x : ℕ) :
    x ∈ l.drop lo ↔ ∃ j, lo ≤ j ∧ j < l.length ∧ l.getD j 0 = x := by
  constructor
  · intro hx
    obtain ⟨k, hk, hke⟩ := List.getElem_of_mem hx
    rw [List.length_drop] at hk
    rw [List.getElem_drop] at hke
    refine ⟨lo + k, by omega, by omega, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some, hke]
  · rintro ⟨j, hlo, hj, hje⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at hje
    have hmem : (l.drop lo)[j - lo]'(by rw [List.length_drop]; omega) ∈ l.drop lo :=
      List.getElem_mem _
    simp only [List.getElem_drop, show lo + (j - lo) = j by omega, hje] at hmem
    exact hmem

lemma pp1_finRange_flatMap {α : Type*} (n : ℕ) (f : Fin n → List α) :
    (List.finRange n).flatMap f =
      (List.range n).flatMap fun k => if hk : k < n then f ⟨k, hk⟩ else [] := by
  have hmap : List.range n = (List.finRange n).map Fin.val := List.map_coe_finRange_eq_range.symm
  rw [hmap, List.flatMap_map]
  refine List.flatMap_congr fun i _ => ?_
  simp [i.isLt]

lemma pp1_finRange_map_eq_range {α : Type*} (n : ℕ) (f : Fin n → α) :
    (List.finRange n).map f =
      (List.range n).flatMap fun k => if hk : k < n then [f ⟨k, hk⟩] else [] := by
  rw [← pp1_finRange_flatMap n (fun i => [f i])]
  induction (List.finRange n) with
  | nil => rfl
  | cons x xs ih => simp [ih]

lemma pp1_finRange_filterMap_eq_range {α : Type*} (n : ℕ) (f : Fin n → Option α) :
    (List.finRange n).filterMap f =
      (List.range n).flatMap fun k =>
        if hk : k < n then (f ⟨k, hk⟩).toList else [] := by
  rw [← pp1_finRange_flatMap n (fun i => (f i).toList)]
  induction (List.finRange n) with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x <;> simp [h, ih]

lemma pp1_range_mul_flatMap {α : Type*} (a b : ℕ) (f : ℕ → List α) :
    (List.range a).flatMap (fun i => (List.range b).flatMap fun j => f (i * b + j)) =
      (List.range (a * b)).flatMap f := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih,
      Nat.succ_mul, List.range_add, List.flatMap_append, List.flatMap_map]

lemma pp1_flatMap_const_len {α : Type*} (s : ℕ) (f : ℕ → List α) :
    ∀ n, (∀ i < n, (f i).length = s) → ((List.range n).flatMap f).length = n * s
  | 0, _ => by simp
  | n + 1, hf => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
      pp1_flatMap_const_len s f n (fun i hi => hf i (Nat.lt_succ_of_lt hi)),
      hf n (Nat.lt_succ_self n), Nat.succ_mul]

lemma pp1_flatMap_const_get {α : Type*} (s : ℕ) (f : ℕ → List α) :
    ∀ n (hf : ∀ i < n, (f i).length = s) (i : ℕ) (hi : i < n) (r : ℕ) (hr : r < s),
      ((List.range n).flatMap f)[i * s + r]'(by
        rw [pp1_flatMap_const_len s f n hf]; exact packPost1_mul_add_lt hi hr) =
      (f i)[r]'(by rw [hf i hi]; exact hr)
  | 0, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, hf, i, hi, r, hr => by
    have hprev : ∀ j < n, (f j).length = s := fun j hj => hf j (Nat.lt_succ_of_lt hj)
    have hlen : ((List.range n).flatMap f).length = n * s := pp1_flatMap_const_len s f n hprev
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · have h1 : i * s + r < ((List.range n).flatMap f).length := by
        rw [hlen]; exact packPost1_mul_add_lt hlt hr
      rw [List.getElem_append_left h1]
      exact pp1_flatMap_const_get s f n hprev i hlt r hr
    · have h1 : ((List.range i).flatMap f).length ≤ i * s + r := by rw [hlen]; omega
      rw [List.getElem_append_right h1]
      congr 1; omega

lemma pp1_list_flatMap_const_len {α β : Type*} (s : ℕ) (f : α → List β) :
    ∀ l : List α, (∀ a ∈ l, (f a).length = s) → (l.flatMap f).length = l.length * s
  | [], _ => by simp
  | a :: xs, hf => by
    rw [List.flatMap_cons, List.length_append, List.length_cons,
      hf a List.mem_cons_self,
      pp1_list_flatMap_const_len s f xs (fun x hx => hf x (List.mem_cons_of_mem _ hx))]
    ring

lemma pp1_list_flatMap_const_get {α β : Type*} (s : ℕ) (f : α → List β) :
    ∀ (l : List α) (hf : ∀ a ∈ l, (f a).length = s) (i : ℕ) (hi : i < l.length)
      (r : ℕ) (hr : r < s),
      (l.flatMap f)[i * s + r]'(by
        rw [pp1_list_flatMap_const_len s f l hf]; exact packPost1_mul_add_lt hi hr) =
      (f (l[i]'hi))[r]'(by rw [hf _ (List.getElem_mem hi)]; exact hr)
  | [], _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | a :: xs, hf, 0, _, r, hr => by
    simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
    exact List.getElem_append_left (by rw [hf a List.mem_cons_self]; exact hr)
  | a :: xs, hf, i + 1, hi, r, hr => by
    have ha : (f a).length = s := hf a List.mem_cons_self
    have hxs : ∀ x ∈ xs, (f x).length = s := fun x hx => hf x (List.mem_cons_of_mem _ hx)
    simp only [List.flatMap_cons, List.getElem_cons_succ]
    have hge : (f a).length ≤ (i + 1) * s + r := by rw [ha, Nat.succ_mul]; omega
    rw [List.getElem_append_right hge]
    have hsub : (i + 1) * s + r - (f a).length = i * s + r := by rw [ha, Nat.succ_mul]; omega
    simp only [hsub]
    exact pp1_list_flatMap_const_get s f xs hxs i (Nat.lt_of_succ_lt_succ hi) r hr

lemma pp1_filterSubList_map_val {A V : Type*} [DecidableEq V] (f : A → V) (v : V) :
    ∀ xs : List A, (∀ a ∈ xs, f a = v) → (filterSubList xs f v).map Subtype.val = xs
  | [], _ => rfl
  | a :: xs, h => by
    have ha : f a = v := h a List.mem_cons_self
    simp only [filterSubList, List.filterMap_cons, dif_pos ha, List.map_cons]
    exact congrArg (a :: ·)
      (pp1_filterSubList_map_val f v xs fun x hx => h x (List.mem_cons_of_mem _ hx))

lemma pp1_filterSubList_flatMap {A B V : Type*} [DecidableEq V]
    (xs : List A) (g : A → List B) (f : B → V) (v : V) :
    filterSubList (xs.flatMap g) f v = xs.flatMap fun a => filterSubList (g a) f v := by
  unfold filterSubList
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.filterMap_append, ih]

/-- `canonPack6Children` keeps every candidate in its five-part concatenation. -/
lemma pp1_pack6Children_map_val {G : LaneBaseGraph} (P : LanePackSetup G)
    (S : LaneState G) (ℓ : Bool) (p : P.NewPos) :
    (canonPack6Children P S ℓ p).map Subtype.val =
      [Sum.inl p] ++
      (((allBoolZModVecs (P.m + 2)).filter fun U =>
          decide (LanePackSetup.dot (P.col p.1.1) U = 1)).flatMap fun U =>
        (allBoolZModVecs P.m).map fun s =>
          (Sum.inr (Sum.inl (p.1.1, P.laneEquiv.symm (U, s, p.1.2, p.2))) : P.Phase1Pos)) ++
      (if ℓ then
        (List.finRange G.d).flatMap fun h' =>
          let bh := G.inBase p.1.1 h'
          (canonThinUList P bh.1).map fun U =>
            (Sum.inr (Sum.inl (P.cPos (bh.1, bh.2, p.1.2 - (P.displParts bh).2.2.1,
              p.2 - (P.displParts bh).2.2.2) U.1)) : P.Phase1Pos)
      else
        (List.finRange G.d).flatMap fun h₀ =>
          (canonThinUList P p.1.1).map fun U =>
            (Sum.inr (Sum.inl (P.cPos (p.1.1, h₀, p.1.2, p.2) U.1)) : P.Phase1Pos)) ++
      ((canonRoleKeys P ℓ 4 p.1).map fun k =>
        (Sum.inr (Sum.inr (P.pieceOf k.1 (p.2 - canonRoleOff P ℓ k.1 4), 0)) : P.Phase1Pos)) ++
      ((canonRoleKeys P ℓ 5 p.1).map fun k =>
        (Sum.inr (Sum.inr (P.pieceOf k.1 (p.2 - canonRoleOff P ℓ k.1 5), 1)) : P.Phase1Pos)) := by
  unfold canonPack6Children
  refine pp1_filterSubList_map_val (canonLayoutHost P S ℓ) p _ fun v hv => ?_
  simp only [List.mem_append, List.mem_singleton] at hv
  rcases hv with (((rfl | h1) | h2) | h3) | h4
  · rfl
  · simp only [List.mem_flatMap, List.mem_filter, decide_eq_true_eq, List.mem_map] at h1
    obtain ⟨U, ⟨_, hU⟩, s, _, rfl⟩ := h1
    have ht : P.thick (p.1.1, P.laneEquiv.symm (U, s, p.1.2, p.2)) := by
      change LanePackSetup.dot (P.col p.1.1)
        (P.laneEquiv (P.laneEquiv.symm (U, s, p.1.2, p.2))).1 = 1
      rw [Equiv.apply_symm_apply]; exact hU
    change (if P.thick _ then P.thickHost _ else _) = p
    rw [if_pos ht]
    dsimp only [LanePackSetup.thickHost]
    rw [Equiv.apply_symm_apply]
  · cases ℓ
    · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, List.mem_map] at h2
      obtain ⟨h₀, _, U, _, rfl⟩ := h2
      have hnt := P.not_thick_cPos (p.1.1, h₀, p.1.2, p.2) U.1 U.2
      change (if P.thick _ then _ else P.bundleA (P.thinBundle _)) = p
      rw [if_neg hnt, P.thinBundle_cPos]
      rfl
    · simp only [↓reduceIte, List.mem_flatMap, List.mem_map] at h2
      obtain ⟨h', _, U, _, rfl⟩ := h2
      let bh := G.inBase p.1.1 h'
      have hnt := P.not_thick_cPos
        (bh.1, bh.2, p.1.2 - (P.displParts bh).2.2.1, p.2 - (P.displParts bh).2.2.2) U.1 U.2
      change (if P.thick _ then _ else P.bundleB (P.thinBundle _)) = p
      rw [if_neg hnt, P.thinBundle_cPos]
      dsimp only [LanePackSetup.bundleB]
      have hdst : G.dst (bh.1, bh.2) = p.1.1 := G.dst_inBase p.1.1 h'
      exact Prod.ext (Prod.ext hdst (sub_add_cancel _ _)) (sub_add_cancel _ _)
  · simp only [List.mem_map] at h3
    obtain ⟨k, _, rfl⟩ := h3
    have hs := canonLayoutHost_packSite P S ℓ (P.pieceOf k.1 (p.2 - canonRoleOff P ℓ k.1 4)) 4
    change canonLayoutHost P S ℓ (Sum.inr (Sum.inr (_, 0))) = _ at hs
    rw [hs, canonRoleHost_eq_pieceOf, k.2, add_sub_cancel]
  · simp only [List.mem_map] at h4
    obtain ⟨k, _, rfl⟩ := h4
    have hs := canonLayoutHost_packSite P S ℓ (P.pieceOf k.1 (p.2 - canonRoleOff P ℓ k.1 5)) 5
    change canonLayoutHost P S ℓ (Sum.inr (Sum.inr (_, 1))) = _ at hs
    rw [hs, canonRoleHost_eq_pieceOf, k.2, add_sub_cancel]

/-- Two-word encoding `[yIdx, u ^^^ disp]` of a `CDIdx` entry at base vertex `x`. -/
noncomputable def pp1_cdPair {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (x : G.X) : P.CDIdx (x, canonZeroSlot P, 0, 0) → ℕ × ℕ
  | Sum.inl (U, h') =>
    ((eX.symm (G.dst (x, h'))).val, vecToNat U.1 ^^^ vecToNat (G.displ (x, h')))
  | Sum.inr ⟨h', U⟩ =>
    ((eX.symm (G.inBase x h').1).val, vecToNat U.1 ^^^ vecToNat (G.displ (G.inBase x h')))

lemma pp1_cdPair_bounds {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (x : G.X) (c : P.CDIdx (x, canonZeroSlot P, 0, 0)) :
    (pp1_cdPair P eX x c).1 < nX ∧ (pp1_cdPair P eX x c).2 < 2 ^ G.L := by
  have hmL : P.m + 2 ≤ G.L := by have := P.hL; omega
  rcases c with ⟨U, h'⟩ | ⟨h', U⟩
  · exact ⟨(eX.symm _).isLt, Nat.xor_lt_two_pow
      (lt_of_lt_of_le (vecToNat_lt U.1) (Nat.pow_le_pow_right (by decide) hmL))
      (vecToNat_lt _)⟩
  · exact ⟨(eX.symm _).isLt, Nat.xor_lt_two_pow
      (lt_of_lt_of_le (vecToNat_lt U.1) (Nat.pow_le_pow_right (by decide) hmL))
      (vecToNat_lt _)⟩

lemma pp1_canonDOld_zero {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (x : G.X) (h₀ : Fin G.d) (j₀ : LaneTag (2 ^ P.m))
    (q : Fin (lanePackQ (2 ^ P.m))) :
    let γ : P.Piece := ((x, h₀, j₀, 0), q)
    let pr := pp1_cdPair P eX x (canonCD P (x, canonZeroSlot P, 0, 0) q)
    (eX.symm (canonDOld P γ).1).val = pr.1 ∧
    vecToNat (canonDOld P γ).2 =
      pr.2 ^^^ ((h₀.val * 2 ^ (P.m + 2)) ^^^
        ((vecToNat j₀ ^^^ vecToNat (P.phi x)) * 2 ^ (2 * P.m + 2))) := by
  intro γ pr
  have hdo : canonDOld P γ = P.dOld (canonPieceEquiv P γ) := canonDOld_eq P γ
  have hpc : P.pieceCD (canonPieceEquiv P γ).1 (canonPieceEquiv P γ).2 =
      canonCD P (x, canonZeroSlot P, 0, 0) q :=
    (pieceCD_canonCdPerm P γ.1 q).trans (canonCD_eq_at P γ.1 q)
  have hcl : ∀ (U : Fin (P.m + 2) → ZMod 2) (disp : G.Lane),
      vecToNat (P.cLane (x, h₀, j₀, 0) U + disp) =
        (vecToNat U ^^^ vecToNat disp) ^^^ ((h₀.val * 2 ^ (P.m + 2)) ^^^
          ((vecToNat j₀ ^^^ vecToNat (P.phi x)) * 2 ^ (2 * P.m + 2))) := fun U disp => by
    rw [pp1_vecToNat_add, pp1_cLane_val, pp1_vecToNat_zero]
    dsimp only [pp1_packLane]
    rw [Nat.zero_mul, Nat.xor_zero, Nat.xor_assoc (vecToNat U),
      pp1_xor_assoc_comm (vecToNat U)]
  cases hc : canonCD P (x, canonZeroSlot P, 0, 0) q with
  | inl p =>
    rcases p with ⟨U, h'⟩
    have hd1 := P.dOld_of_inl (canonPieceEquiv P γ) (U, h') (hpc.trans hc)
    rw [hdo, hd1]
    dsimp only [pr]; rw [hc]
    exact ⟨rfl, hcl U.1 (G.displ (x, h'))⟩
  | inr p =>
    rcases p with ⟨h', U⟩
    have hd1 := P.dOld_of_inr (canonPieceEquiv P γ) ⟨h', U⟩ (hpc.trans hc)
    rw [hdo, hd1]
    dsimp only [pr]; rw [hc]
    exact ⟨rfl, hcl U.1 (G.displ (G.inBase x h'))⟩

lemma pp1_canonDHost_eq_baseHost {G : LaneBaseGraph} (P : LanePackSetup G)
    (ℓ : Bool) (γ : P.Piece) :
    canonDHost P ℓ γ = P.baseHost ℓ (Sum.inr (Sum.inl (canonDOld P γ))) := by
  unfold canonDHost LanePackSetup.phase1Map
  by_cases h : P.thick (canonDOld P γ)
  · rw [if_pos h]
    change P.thickHost (canonDOld P γ) = if P.thick (canonDOld P γ) then _ else _
    rw [if_pos h]
  · rw [if_neg h]

lemma pp1_st6_J_bounds (m : ℕ) :
    let d := 2 ^ m
    let J := lanePackJ d
    12 < J ∧ d < J ∧ 2 ^ (m + 2) < J ∧ lanePackQ d < J ∧
    1 + 2 * d + d * d < J ∧ lanePackBits m < J ∧
    Nat.log 2 J < J ∧ 1 + 2 * d + d * d ≤ lanePackBigK d := by
  have hd : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hgt := lanePackJ_gt (2 ^ m)
  have htb : lanePackTagBound (2 ^ m) =
      2 * (2 ^ m) ^ 3 + 6 * (2 ^ m) ^ 2 + 4 * 2 ^ m := by
    unfold lanePackTagBound; ring
  have hQ := lanePackQ_eq m
  have hK := lanePackBigK_eq m
  have hPB := packPost1_packBits_lt_J m
  have hlog : Nat.log 2 (lanePackJ (2 ^ m)) ≤ lanePackBits m := by
    unfold lanePackBits; omega
  have h4 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
  refine ⟨packColor_twelve_lt_lanePackJ m, ?_, ?_, ?_, ?_, hPB, lt_of_le_of_lt hlog hPB, ?_⟩ <;>
    nlinarith [sq_nonneg (2 ^ m)]

lemma pp1_xor_lt_J {m a b : ℕ}
    (ha : a < lanePackJ (2 ^ m)) (hb : b < lanePackJ (2 ^ m)) :
    a ^^^ b < lanePackJ (2 ^ m) := by
  rw [packColor_lanePackJ_eq_pow] at ha hb ⊢
  exact Nat.xor_lt_two_pow ha hb

lemma pp1_and_J_lt (m x : ℕ) : x &&& (lanePackJ (2 ^ m) - 1) < lanePackJ (2 ^ m) := by
  rw [packColor_lanePackJ_eq_pow, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

lemma pp1_and_pow_lt (k x : ℕ) : x &&& (2 ^ k - 1) < 2 ^ k := by
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos k)

lemma pp1_shr_lt_pow {x a b : ℕ} (hx : x < 2 ^ (a + b)) : x >>> a < 2 ^ b := by
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_lt_of_lt_mul (by rwa [← pow_add])

end PackSt6Pure

end PackPost1Aux

open PackPost1Aux

/-! ### §2: Compositional List-Emission Framework (`pp1_Emits`) -/

section MemStmtDiag

namespace PackPost1Aux

def pp1_writesList (wm : ℕ → ℕ) (base : ℕ) (xs : List ℕ) : Prop :=
  ∀ (i : ℕ) (hi : i < xs.length), wm (base + i) = xs[i]

lemma pp1_writesList_nil (wm : ℕ → ℕ) (base : ℕ) : pp1_writesList wm base [] :=
  fun _ hi => absurd hi (Nat.not_lt_zero _)

lemma pp1_writesList_frame {wm wm' : ℕ → ℕ} {base : ℕ} {xs : List ℕ}
    (h : pp1_writesList wm base xs)
    (hfr : ∀ x, base ≤ x → x < base + xs.length → wm' x = wm x) :
    pp1_writesList wm' base xs := fun i hi =>
  (hfr (base + i) (Nat.le_add_right _ _) (Nat.add_lt_add_left hi _)).trans (h i hi)

lemma pp1_writesList_append {wm : ℕ → ℕ} {base : ℕ} {xs ys : List ℕ}
    (hx : pp1_writesList wm base xs) (hy : pp1_writesList wm (base + xs.length) ys) :
    pp1_writesList wm base (xs ++ ys) := fun i hi => by
  by_cases hlt : i < xs.length
  · rw [List.getElem_append_left hlt]; exact hx i hlt
  · have hge : xs.length ≤ i := Nat.le_of_not_lt hlt
    have hi' : i - xs.length < ys.length := by rw [List.length_append] at hi; omega
    rw [List.getElem_append_right hge]
    have := hy (i - xs.length) hi'
    rwa [show base + xs.length + (i - xs.length) = base + i by omega] at this

lemma pp1_writesList_singleton {wm : ℕ → ℕ} {base v : ℕ} (h : wm base = v) :
    pp1_writesList wm base [v] := fun i hi => by
  have hi0 : i = 0 := Nat.lt_one_iff.mp hi
  subst hi0; simpa using h

lemma pp1_writesList_pair {wm : ℕ → ℕ} {base v0 v1 : ℕ}
    (h0 : wm base = v0) (h1 : wm (base + 1) = v1) :
    pp1_writesList wm base [v0, v1] := fun i hi => by
  rcases (show i = 0 ∨ i = 1 by simp at hi; omega) with rfl | rfl
  · simpa using h0
  · exact h1

lemma pp1_writesList_triple {wm : ℕ → ℕ} {base v0 v1 v2 : ℕ}
    (h0 : wm base = v0) (h1 : wm (base + 1) = v1) (h2 : wm (base + 2) = v2) :
    pp1_writesList wm base [v0, v1, v2] := fun i hi => by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by simp at hi; omega) with rfl | rfl | rfl
  · simpa using h0
  · exact h1
  · exact h2

/-- Statement `s` appends `xs` starting at `p0 = wm curS`, advancing `curS` to `p0 + xs.length`,
clobbering only `curS`, slots in `cl`, and heap cells `[p0, p0 + xs.length)`. -/
def pp1_Emits (w R A u : ℕ) (Dc : ℕ → ℕ) (s : MemStmt)
    (curS : ℕ) (cl : List ℕ) (cost : ℕ) (wm : ℕ → ℕ) (p0 : ℕ) (xs : List ℕ) : Prop :=
  ∀ (om : ℕ → ℕ) (rem : ℕ), cost ≤ rem →
    ∃ wm' rem',
      evalMemStmt w R A u Dc s wm om rem = some (wm', om, rem') ∧
      rem - cost ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧
      wm' curS = p0 + xs.length ∧
      pp1_writesList wm' p0 xs ∧
      (∀ x, 32 ≤ x → x ≠ curS → x ∉ cl → (x < p0 ∨ p0 + xs.length ≤ x) → wm' x = wm x)

lemma pp1_emits_mono {w R A u : ℕ} {Dc : ℕ → ℕ} {s : MemStmt}
    {curS : ℕ} {cl1 cl2 : List ℕ} {c1 c2 : ℕ} {wm : ℕ → ℕ} {p0 : ℕ} {xs ys : List ℕ}
    (h : pp1_Emits w R A u Dc s curS cl1 c1 wm p0 xs)
    (hcl : ∀ x ∈ cl1, x ∈ cl2) (hc : c1 ≤ c2) (hxy : xs = ys) :
    pp1_Emits w R A u Dc s curS cl2 c2 wm p0 ys := by
  subst hxy
  intro om rem hrem
  obtain ⟨wm', rem', he, hr, hm, hcur, hwr, hfr⟩ := h om rem (le_trans hc hrem)
  exact ⟨wm', rem', he, packPost1_rem_mono hr hc, hm, hcur, hwr,
    fun x hx hnc hnl hrg => hfr x hx hnc (fun hm' => hnl (hcl x hm')) hrg⟩

lemma pp1_emits_nop {w R A u : ℕ} {Dc : ℕ → ℕ} {curS : ℕ} {cl : List ℕ}
    {wm : ℕ → ℕ} {p0 : ℕ} (hwm : ∀ a, wm a < 2 ^ w) (hcur : wm curS = p0) :
    pp1_Emits w R A u Dc .nop curS cl 0 wm p0 [] := fun om rem _ =>
  ⟨wm, rem, by rw [evalMemStmt], by omega, hwm, by simpa using hcur, pp1_writesList_nil wm p0,
    fun _ _ _ _ _ => rfl⟩

lemma pp1_emits_seq {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {s1 s2 : MemStmt} {curS : ℕ} {cl : List ℕ} {c1 c2 : ℕ} {wm : ℕ → ℕ} {p0 : ℕ}
    {xs ys : List ℕ} (hcur_lt : curS < 300) (hcl_lt : ∀ x ∈ cl, x < 300)
    (hp300 : 300 ≤ p0) (hwm : ∀ a, wm a < 2 ^ w)
    (h1 : pp1_Emits w R A u Dc s1 curS cl c1 wm p0 xs)
    (h2 : ∀ wm1, (∀ a, wm1 a < 2 ^ w) → wm1 curS = p0 + xs.length →
      (∀ x, 32 ≤ x → x ≠ curS → x ∉ cl → (x < p0 ∨ p0 + xs.length ≤ x) → wm1 x = wm x) →
      pp1_Emits w R A u Dc s2 curS cl c2 wm1 (p0 + xs.length) ys) :
    pp1_Emits w R A u Dc (.seq s1 s2) curS cl (c1 + c2) wm p0 (xs ++ ys) := by
  intro om rem hrem
  obtain ⟨w1, r1, e1, hr1, hm1, hc1, hwr1, hf1⟩ :=
    h1 om rem (le_trans (Nat.le_add_right _ _) hrem)
  obtain ⟨w2, r2, e2, hr2, hm2, hc2, hwr2, hf2⟩ :=
    h2 w1 hm1 hc1 hf1 om r1 (packPost1_rem_step hrem hr1)
  have hwr1' : pp1_writesList w2 p0 xs := pp1_writesList_frame hwr1 fun x hx1 hx2 =>
    hf2 x (packPost1_ge32 (le_trans hp300 hx1))
      (packPost1_ne_300' hcur_lt (le_trans hp300 hx1))
      (packPost1_not_mem_300 hcl_lt (le_trans hp300 hx1)) (Or.inl hx2)
  refine ⟨w2, r2, hMemStmt_seq_eq (le_trans (by decide) hw) hwm e1 e2,
    packPost1_rem_trans hr1 hr2, hm2,
    by rw [hc2, List.length_append, Nat.add_assoc],
    pp1_writesList_append hwr1' hwr2, fun x hx hnc hnl hrg => ?_⟩
  rw [List.length_append] at hrg
  exact (hf2 x hx hnc hnl (by omega)).trans (hf1 x hx hnc hnl (by omega))

lemma pp1_emits_pre {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {s1 s2 : MemStmt} {curS : ℕ} {cl : List ℕ} {c1 c2 : ℕ} {wm : ℕ → ℕ} {p0 : ℕ}
    {xs : List ℕ} (P : (ℕ → ℕ) → Prop) (hwm : ∀ a, wm a < 2 ^ w)
    (h1 : ∀ om rem, c1 ≤ rem → ∃ w1 r1,
      evalMemStmt w R A u Dc s1 wm om rem = some (w1, om, r1) ∧
      rem - c1 ≤ r1 ∧ (∀ a, w1 a < 2 ^ w) ∧ P w1 ∧
      (∀ x, 32 ≤ x → x ≠ curS → x ∉ cl → w1 x = wm x))
    (h2 : ∀ w1, (∀ a, w1 a < 2 ^ w) → P w1 →
      (∀ x, 32 ≤ x → x ≠ curS → x ∉ cl → w1 x = wm x) →
      pp1_Emits w R A u Dc s2 curS cl c2 w1 p0 xs) :
    pp1_Emits w R A u Dc (.seq s1 s2) curS cl (c1 + c2) wm p0 xs := by
  intro om rem hrem
  obtain ⟨w1, r1, e1, hr1, hm1, hP1, hf1⟩ := h1 om rem (le_trans (Nat.le_add_right _ _) hrem)
  obtain ⟨w2, r2, e2, hr2, hm2, hc2, hwr2, hf2⟩ :=
    h2 w1 hm1 hP1 hf1 om r1 (packPost1_rem_step hrem hr1)
  exact ⟨w2, r2, hMemStmt_seq_eq (le_trans (by decide) hw) hwm e1 e2,
    packPost1_rem_trans hr1 hr2, hm2, hc2, hwr2,
    fun x hx hnc hnl hrg => (hf2 x hx hnc hnl hrg).trans (hf1 x hx hnc hnl)⟩

lemma pp1_emits_if_v {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {condS curS : ℕ} {sT sE : MemStmt} {cl : List ℕ} {cB : ℕ} {wm : ℕ → ℕ}
    {p0 val : ℕ} {xsT xsE : List ℕ}
    (hcondS : 32 ≤ condS ∧ condS < 300) (hwm : ∀ a, wm a < 2 ^ w) (hval : wm condS = val)
    (hT : val = 0 → ∀ w1, (∀ a, w1 a < 2 ^ w) → (∀ x, 32 ≤ x → w1 x = wm x) →
      pp1_Emits w R A u Dc sT curS cl cB w1 p0 xsT)
    (hE : val ≠ 0 → ∀ w1, (∀ a, w1 a < 2 ^ w) → (∀ x, 32 ≤ x → w1 x = wm x) →
      pp1_Emits w R A u Dc sE curS cl cB w1 p0 xsE) :
    pp1_Emits w R A u Dc (hIfZero (eV condS) sT sE) curS cl (50 + cB) wm p0
      (if val = 0 then xsT else xsE) := by
  intro om rem hrem
  obtain ⟨w1, r1, e1, hr1, hm1, hf1⟩ := packPost1_if_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw condS sT sE rem hcondS hwm hval (le_trans (Nat.le_add_right _ _) hrem)
  have hr1' : cB ≤ r1 := packPost1_rem_step hrem hr1
  by_cases hv : val = 0
  · rw [if_pos hv] at e1 ⊢
    obtain ⟨w2, r2, e2, hr2, hm2, hc2, hwr2, hf2⟩ := hT hv w1 hm1 hf1 om r1 hr1'
    exact ⟨w2, r2, e1.trans e2, packPost1_rem_trans hr1 hr2, hm2, hc2, hwr2,
      fun x hx hnc hnl hrg => (hf2 x hx hnc hnl hrg).trans (hf1 x hx)⟩
  · rw [if_neg hv] at e1 ⊢
    obtain ⟨w2, r2, e2, hr2, hm2, hc2, hwr2, hf2⟩ := hE hv w1 hm1 hf1 om r1 hr1'
    exact ⟨w2, r2, e1.trans e2, packPost1_rem_trans hr1 hr2, hm2, hc2, hwr2,
      fun x hx hnc hnl hrg => (hf2 x hx hnc hnl hrg).trans (hf1 x hx)⟩

end PackPost1Aux

/-- Emits one word `valS` at cursor `curS` and increments `curS` by `1`. -/
def packSt6Emit1 (curS valS : ℕ) : MemStmt :=
  mSeqList [hStore (eV curS) (eV valS), hAssign curS (eAdd (eV curS) (eC 1))]

/-- Emits two words `(v0S, v1S)` at cursor `curS` and increments `curS` by `2`. -/
def packSt6Emit2 (curS v0S v1S : ℕ) : MemStmt :=
  mSeqList [
    hStore (eV curS) (eV v0S),
    hStore (eAdd (eV curS) (eC 1)) (eV v1S),
    hAssign curS (eAdd (eV curS) (eC 2))
  ]

/-- Emits three words `(v0S, v1S, v2S)` at cursor `curS` and increments `curS` by `3`. -/
def packSt6Emit3 (curS v0S v1S v2S : ℕ) : MemStmt :=
  mSeqList [
    hStore (eV curS) (eV v0S),
    hStore (eAdd (eV curS) (eC 1)) (eV v1S),
    hStore (eAdd (eV curS) (eC 2)) (eV v2S),
    hAssign curS (eAdd (eV curS) (eC 3))
  ]

namespace PackPost1Aux

lemma pp1_emits_1 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {curS valS : ℕ} {cl : List ℕ} {wm : ℕ → ℕ} {p0 v : ℕ}
    (hcS : 32 ≤ curS ∧ curS < 300) (hvS : 32 ≤ valS ∧ valS < 300)
    (hwm : ∀ a, wm a < 2 ^ w) (hp : wm curS = p0) (hv : wm valS = v)
    (hp300 : 300 ≤ p0) (hp_w : p0 + 1 < 2 ^ w) :
    pp1_Emits w R A u Dc (packSt6Emit1 curS valS) curS cl 200 wm p0 [v] := by
  intro om rem hrem
  obtain ⟨w1, r1, e1, hr1, hm1, h1, hf1⟩ := packPost1_s_v_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw curS valS rem hcS hvS hwm hp hv (by omega)
  obtain ⟨w2, r2, e2, hr2, hm2, h2, hf2⟩ := packPost1_a_add_c (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw curS curS 1 r1 hcS hm1
    ((hf1 _ hcS.1 (packPost1_ne_300 hcS.2 hp300)).trans hp) hp_w (by omega)
  exact ⟨w2, r2, hMemStmt_seq_eq (le_trans (by decide) hw) hwm e1 e2, by omega, hm2, h2,
    pp1_writesList_singleton ((hf2 _ (packPost1_ge32 hp300)
      (packPost1_ne_300' hcS.2 hp300)).trans h1),
    fun x hx hnc _ hrg => (hf2 x hx hnc).trans (hf1 x hx (by simp at hrg; omega))⟩

lemma pp1_emits_2 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {curS v0S v1S : ℕ} {cl : List ℕ} {wm : ℕ → ℕ} {p0 v0 v1 : ℕ}
    (hcS : 32 ≤ curS ∧ curS < 300) (h0S : 32 ≤ v0S ∧ v0S < 300) (h1S : 32 ≤ v1S ∧ v1S < 300)
    (hwm : ∀ a, wm a < 2 ^ w) (hp : wm curS = p0) (hv0 : wm v0S = v0) (hv1 : wm v1S = v1)
    (hp300 : 300 ≤ p0) (hp_w : p0 + 2 < 2 ^ w) :
    pp1_Emits w R A u Dc (packSt6Emit2 curS v0S v1S) curS cl 340 wm p0 [v0, v1] := by
  intro om rem hrem
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  obtain ⟨w1, r1, e1, hr1, hm1, h1, hf1⟩ := packPost1_s_v_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw curS v0S rem hcS h0S hwm hp hv0 (by omega)
  have hp1 : w1 curS = p0 := (hf1 _ hcS.1 (packPost1_ne_300 hcS.2 hp300)).trans hp
  obtain ⟨w2, r2, e2, hr2, hm2, h2, hf2⟩ := packPost1_s_add_c_v (R := R) (A := A) (u := u)
    (Dc := Dc) (om := om) hw curS 1 v1S r1 hcS h1S hm1 hp1 (by omega)
    ((hf1 _ h1S.1 (packPost1_ne_300 h1S.2 hp300)).trans hv1) (by omega)
  obtain ⟨w3, r3, e3, hr3, hm3, h3, hf3⟩ := packPost1_a_add_c (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw curS curS 2 r2 hcS hm2
    ((hf2 _ hcS.1 (packPost1_ne_300 hcS.2 (by omega))).trans hp1) hp_w (by omega)
  refine ⟨w3, r3, hMemStmt_seq_eq hw1 hwm e1 (hMemStmt_seq_eq hw1 hm1 e2 e3), by omega, hm3, h3,
    pp1_writesList_pair
      ((hf3 _ (by omega) (packPost1_ne_300' hcS.2 hp300)).trans
        ((hf2 _ (by omega) (by omega)).trans h1))
      ((hf3 _ (by omega) (packPost1_ne_300' hcS.2 (by omega))).trans h2),
    fun x hx hnc _ hrg => by
      simp only [List.length_cons, List.length_nil] at hrg
      exact (hf3 x hx hnc).trans ((hf2 x hx (by omega)).trans (hf1 x hx (by omega)))⟩

lemma pp1_emits_3 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {curS v0S v1S v2S : ℕ} {cl : List ℕ} {wm : ℕ → ℕ} {p0 v0 v1 v2 : ℕ}
    (hcS : 32 ≤ curS ∧ curS < 300) (h0S : 32 ≤ v0S ∧ v0S < 300)
    (h1S : 32 ≤ v1S ∧ v1S < 300) (h2S : 32 ≤ v2S ∧ v2S < 300)
    (hwm : ∀ a, wm a < 2 ^ w) (hp : wm curS = p0)
    (hv0 : wm v0S = v0) (hv1 : wm v1S = v1) (hv2 : wm v2S = v2)
    (hp300 : 300 ≤ p0) (hp_w : p0 + 3 < 2 ^ w) :
    pp1_Emits w R A u Dc (packSt6Emit3 curS v0S v1S v2S) curS cl 480 wm p0 [v0, v1, v2] := by
  intro om rem hrem
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  obtain ⟨w1, r1, e1, hr1, hm1, h1, hf1⟩ := packPost1_s_v_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw curS v0S rem hcS h0S hwm hp hv0 (by omega)
  have hp1 : w1 curS = p0 := (hf1 _ hcS.1 (packPost1_ne_300 hcS.2 hp300)).trans hp
  obtain ⟨w2, r2, e2, hr2, hm2, h2, hf2⟩ := packPost1_s_add_c_v (R := R) (A := A) (u := u)
    (Dc := Dc) (om := om) hw curS 1 v1S r1 hcS h1S hm1 hp1 (by omega)
    ((hf1 _ h1S.1 (packPost1_ne_300 h1S.2 hp300)).trans hv1) (by omega)
  have hp2 : w2 curS = p0 := (hf2 _ hcS.1 (packPost1_ne_300 hcS.2 (by omega))).trans hp1
  obtain ⟨w3, r3, e3, hr3, hm3, h3, hf3⟩ := packPost1_s_add_c_v (R := R) (A := A) (u := u)
    (Dc := Dc) (om := om) hw curS 2 v2S r2 hcS h2S hm2 hp2 (by omega)
    ((hf2 _ h2S.1 (packPost1_ne_300 h2S.2 (by omega))).trans
      ((hf1 _ h2S.1 (packPost1_ne_300 h2S.2 hp300)).trans hv2)) (by omega)
  obtain ⟨w4, r4, e4, hr4, hm4, h4, hf4⟩ := packPost1_a_add_c (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw curS curS 3 r3 hcS hm3
    ((hf3 _ hcS.1 (packPost1_ne_300 hcS.2 (by omega))).trans hp2) hp_w (by omega)
  refine ⟨w4, r4, hMemStmt_seq_eq hw1 hwm e1 (hMemStmt_seq_eq hw1 hm1 e2
    (hMemStmt_seq_eq hw1 hm2 e3 e4)), by omega, hm4, h4,
    pp1_writesList_triple
      ((hf4 _ (by omega) (packPost1_ne_300' hcS.2 hp300)).trans
        ((hf3 _ (by omega) (by omega)).trans ((hf2 _ (by omega) (by omega)).trans h1)))
      ((hf4 _ (by omega) (packPost1_ne_300' hcS.2 (by omega))).trans
        ((hf3 _ (by omega) (by omega)).trans h2))
      ((hf4 _ (by omega) (packPost1_ne_300' hcS.2 (by omega))).trans h3),
    fun x hx hnc _ hrg => by
      simp only [List.length_cons, List.length_nil] at hrg
      exact (hf4 x hx hnc).trans ((hf3 x hx (by omega)).trans
        ((hf2 x hx (by omega)).trans (hf1 x hx (by omega))))⟩

lemma pp1_range_flatMap_len_mono {α : Type*} (f : ℕ → List α) {k n : ℕ} (hk : k ≤ n) :
    ((List.range k).flatMap f).length ≤ ((List.range n).flatMap f).length := by
  induction hk with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append]
    exact le_trans ih (Nat.le_add_right _ _)

lemma pp1_emits_for0_aux {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (idx bnd curS : ℕ) (hiE : HExpr) (body : MemStmt) (bCl : List ℕ) (stepCost : ℕ)
    (hidx : 32 ≤ idx ∧ idx < 300) (hbnd : 32 ≤ bnd ∧ bnd < 300)
    (hcurS : 32 ≤ curS ∧ curS < 300) (hne : idx ≠ bnd)
    (hni : idx ≠ curS) (hnb : bnd ≠ curS) (hbi : idx ∉ bCl) (hbb : bnd ∉ bCl)
    (hbCl_lt : ∀ x ∈ bCl, x < 300) (hnso : body.NoStoreOut = true)
    (hhi_d : hiE.depth ≤ 32) (hhi_v : hiE.VarsIn 32 (2 ^ w)) (hhi_c : hExprCost w hiE ≤ 24)
    {wm : ℕ → ℕ} {hi p0 : ℕ} (f : ℕ → List ℕ)
    (hwm : ∀ a, wm a < 2 ^ w) (hp0 : wm curS = p0) (hp300 : 300 ≤ p0) (hhi_w : hi < 2 ^ w)
    (hhi_ev : ∀ w1, (∀ a, 32 ≤ a → a ≠ idx → w1 a = wm a) →
      hiE.LoadsGe 32 w R A Dc w1 ∧ evalHExpr w R A Dc w1 hiE = some hi)
    (hStep : ∀ k, k < hi → ∀ wk,
      let pk := p0 + ((List.range k).flatMap f).length
      (∀ a, wk a < 2 ^ w) → wk idx = k → wk curS = pk →
      pk + (f k).length ≤ p0 + ((List.range hi).flatMap f).length →
      (∀ x, 32 ≤ x → x ≠ curS → x ∉ idx :: bnd :: bCl → (x < p0 ∨ pk ≤ x) → wk x = wm x) →
      pp1_Emits w R A u Dc body curS bCl stepCost wk pk (f k)) :
    pp1_Emits w R A u Dc (hForRange idx bnd (eC 0) hiE body) curS (idx :: bnd :: bCl)
      (150 + hi * (stepCost + 174)) wm p0 ((List.range hi).flatMap f) := by
  intro om rem hrem
  let tot := ((List.range hi).flatMap f).length
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun k wk =>
    let pref := (List.range k).flatMap f
    wk curS = p0 + pref.length ∧
    pp1_writesList wk p0 pref ∧
    (∀ x, 32 ≤ x → x ≠ curS → x ∉ idx :: bnd :: bCl →
      (x < p0 ∨ p0 + pref.length ≤ x) → wk x = wm x)
  obtain ⟨wm', rem', hev, hr, hwm', hI⟩ := packPost1_for_fwd (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) (rem := rem) hw idx bnd hidx hbnd hne (eC 0) hiE body stepCost hnso
    (by simp [HExpr.depth]) hhi_d trivial hhi_v (by dsimp only [hExprCost]; omega) hhi_c
    hwm trivial (evalHExpr_const (Nat.two_pow_pos w)) hhi_ev (Nat.zero_le hi) hhi_w Inv
    (fun k wa wb hfr ⟨h1, h2, h3⟩ =>
      ⟨(hfr curS hcurS.1 hni.symm hnb.symm).symm.trans h1,
       pp1_writesList_frame h2 fun x hx1 _ =>
         (hfr x (packPost1_ge32 (le_trans hp300 hx1))
           (packPost1_ne_300' hidx.2 (le_trans hp300 hx1))
           (packPost1_ne_300' hbnd.2 (le_trans hp300 hx1))).symm,
       fun x hx hnc hnl hrg =>
         (hfr x hx (fun h => hnl (by simp [h])) (fun h => hnl (by simp [h]))).symm.trans
           (h3 x hx hnc hnl hrg)⟩)
    ⟨by simpa using hp0, pp1_writesList_nil wm p0, fun _ _ _ _ _ => rfl⟩
    (fun k _ hk wk ok rk hki ⟨h1, h2, h3⟩ hwk hrk => by
      let pref := (List.range k).flatMap f
      let pk := p0 + pref.length
      have hsucc : (List.range (k + 1)).flatMap f = pref ++ f k := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have hle_tot : pk + (f k).length ≤ p0 + tot := by
        have hm := pp1_range_flatMap_len_mono f hk
        rw [hsucc, List.length_append] at hm
        dsimp only [pk, tot]; omega
      obtain ⟨w1, r1, e1, hr1, _, hc1, hwr1, hf1⟩ :=
        hStep k hk wk hwk hki h1 hle_tot h3 ok rk hrk
      have hpk300 : 300 ≤ pk := le_trans hp300 (Nat.le_add_right _ _)
      have h2' : pp1_writesList w1 p0 pref := pp1_writesList_frame h2 fun x hx1 hx2 =>
        hf1 x (packPost1_ge32 (le_trans hp300 hx1))
          (packPost1_ne_300' hcurS.2 (le_trans hp300 hx1))
          (packPost1_not_mem_300 hbCl_lt (le_trans hp300 hx1)) (Or.inl hx2)
      refine ⟨w1, r1, e1, hr1,
        (hf1 idx hidx.1 hni hbi (Or.inl (lt_of_lt_of_le hidx.2 hpk300))).trans hki,
        hf1 bnd hbnd.1 hnb hbb (Or.inl (lt_of_lt_of_le hbnd.2 hpk300)), ?_, ?_, ?_⟩
      · rw [hsucc, List.length_append, ← Nat.add_assoc]; exact hc1
      · rw [hsucc]; exact pp1_writesList_append h2' hwr1
      · intro x hx hnc hnl hrg
        rw [hsucc, List.length_append] at hrg
        have hnbCl : x ∉ bCl := fun hm => hnl (by simp [hm])
        have hpl : ((List.range k).flatMap f).length = pref.length := rfl
        exact (hf1 x hx hnc hnbCl (by omega)).trans
          (h3 x hx hnc hnl (by omega)))
    (by simpa using hrem)
  exact ⟨wm', rem', hev, by simpa using hr, hwm', hI.1, hI.2.1, hI.2.2⟩

lemma pp1_emits_for0_c {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (idx bnd curS hi : ℕ) (body : MemStmt) (bCl : List ℕ) (stepCost : ℕ)
    (hidx : 32 ≤ idx ∧ idx < 300) (hbnd : 32 ≤ bnd ∧ bnd < 300)
    (hcurS : 32 ≤ curS ∧ curS < 300) (hne : idx ≠ bnd)
    (hni : idx ≠ curS) (hnb : bnd ≠ curS) (hbi : idx ∉ bCl) (hbb : bnd ∉ bCl)
    (hbCl_lt : ∀ x ∈ bCl, x < 300) (hnso : body.NoStoreOut = true)
    {wm : ℕ → ℕ} {p0 : ℕ} (f : ℕ → List ℕ)
    (hwm : ∀ a, wm a < 2 ^ w) (hp0 : wm curS = p0) (hp300 : 300 ≤ p0) (hhi_w : hi < 2 ^ w)
    (hStep : ∀ k, k < hi → ∀ wk,
      let pk := p0 + ((List.range k).flatMap f).length
      (∀ a, wk a < 2 ^ w) → wk idx = k → wk curS = pk →
      pk + (f k).length ≤ p0 + ((List.range hi).flatMap f).length →
      (∀ x, 32 ≤ x → x ≠ curS → x ∉ idx :: bnd :: bCl → (x < p0 ∨ pk ≤ x) → wk x = wm x) →
      pp1_Emits w R A u Dc body curS bCl stepCost wk pk (f k)) :
    pp1_Emits w R A u Dc (hForRange idx bnd (eC 0) (eC hi) body) curS (idx :: bnd :: bCl)
      (150 + hi * (stepCost + 174)) wm p0 ((List.range hi).flatMap f) :=
  pp1_emits_for0_aux hw idx bnd curS (eC hi) body bCl stepCost hidx hbnd hcurS hne hni hnb
    hbi hbb hbCl_lt hnso (by simp [HExpr.depth]) trivial (by dsimp only [hExprCost]; omega)
    f hwm hp0 hp300 hhi_w (fun _ _ => ⟨trivial, evalHExpr_const hhi_w⟩) hStep

lemma pp1_emits_for0_v {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (idx bnd curS hiS : ℕ) (body : MemStmt) (bCl : List ℕ) (stepCost : ℕ)
    (hidx : 32 ≤ idx ∧ idx < 300) (hbnd : 32 ≤ bnd ∧ bnd < 300)
    (hcurS : 32 ≤ curS ∧ curS < 300) (hhiS : 32 ≤ hiS ∧ hiS < 300)
    (hne : idx ≠ bnd) (hneS : hiS ≠ idx)
    (hni : idx ≠ curS) (hnb : bnd ≠ curS) (hbi : idx ∉ bCl) (hbb : bnd ∉ bCl)
    (hbCl_lt : ∀ x ∈ bCl, x < 300) (hnso : body.NoStoreOut = true)
    {wm : ℕ → ℕ} {hi p0 : ℕ} (f : ℕ → List ℕ)
    (hwm : ∀ a, wm a < 2 ^ w) (hhi : wm hiS = hi) (hp0 : wm curS = p0) (hp300 : 300 ≤ p0)
    (hStep : ∀ k, k < hi → ∀ wk,
      let pk := p0 + ((List.range k).flatMap f).length
      (∀ a, wk a < 2 ^ w) → wk idx = k → wk curS = pk →
      pk + (f k).length ≤ p0 + ((List.range hi).flatMap f).length →
      (∀ x, 32 ≤ x → x ≠ curS → x ∉ idx :: bnd :: bCl → (x < p0 ∨ pk ≤ x) → wk x = wm x) →
      pp1_Emits w R A u Dc body curS bCl stepCost wk pk (f k)) :
    pp1_Emits w R A u Dc (hForRange idx bnd (eC 0) (eV hiS) body) curS (idx :: bnd :: bCl)
      (150 + hi * (stepCost + 174)) wm p0 ((List.range hi).flatMap f) := by
  have h512 := packPost1_512 hw
  exact pp1_emits_for0_aux hw idx bnd curS (eV hiS) body bCl stepCost hidx hbnd hcurS hne hni hnb
    hbi hbb hbCl_lt hnso (by simp [HExpr.depth]) ⟨hhiS.1, by omega⟩
    (by dsimp only [hExprCost]; omega) f hwm hp0 hp300 (hhi ▸ hwm hiS)
    (fun w1 hf1 => ⟨trivial, packPost1_ev_var ((hf1 hiS hhiS.1 hneS).trans hhi)⟩) hStep

/-- Pure-register execution helper (no heap writes, preserves `om` and word bounds). -/
def pp1_Runs (w R A u : ℕ) (Dc : ℕ → ℕ) (s : MemStmt)
    (cl : List ℕ) (cost : ℕ) (wm : ℕ → ℕ) (P : (ℕ → ℕ) → Prop) : Prop :=
  ∀ (om : ℕ → ℕ) (rem : ℕ), cost ≤ rem →
    ∃ wm' rem',
      evalMemStmt w R A u Dc s wm om rem = some (wm', om, rem') ∧
      rem - cost ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ P wm' ∧
      (∀ x, 32 ≤ x → x ∉ cl → wm' x = wm x)

lemma pp1_runs_emit {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {s1 s2 : MemStmt} {curS : ℕ} {cl1 cl : List ℕ} {c1 c2 : ℕ} {wm : ℕ → ℕ}
    {p0 : ℕ} {xs : List ℕ} {P : (ℕ → ℕ) → Prop}
    (hwm : ∀ a, wm a < 2 ^ w) (hsub : ∀ x ∈ cl1, x ∈ cl)
    (h1 : pp1_Runs w R A u Dc s1 cl1 c1 wm P)
    (h2 : ∀ w1, (∀ a, w1 a < 2 ^ w) → P w1 →
      (∀ x, 32 ≤ x → x ∉ cl1 → w1 x = wm x) →
      pp1_Emits w R A u Dc s2 curS cl c2 w1 p0 xs) :
    pp1_Emits w R A u Dc (.seq s1 s2) curS cl (c1 + c2) wm p0 xs := by
  intro om rem hrem
  obtain ⟨w1, r1, e1, hr1, hm1, hP1, hf1⟩ := h1 om rem (le_trans (Nat.le_add_right _ _) hrem)
  obtain ⟨w2, r2, e2, hr2, hm2, hc2, hwr2, hf2⟩ :=
    h2 w1 hm1 hP1 hf1 om r1 (packPost1_rem_step hrem hr1)
  exact ⟨w2, r2, hMemStmt_seq_eq (le_trans (by decide) hw) hwm e1 e2,
    packPost1_rem_trans hr1 hr2, hm2, hc2, hwr2,
    fun x hx hnc hnl hrg => (hf2 x hx hnc hnl hrg).trans (hf1 x hx (fun hm => hnl (hsub x hm)))⟩

lemma pp1_runs_1 {w R A u : ℕ} {Dc : ℕ → ℕ} {s : MemStmt} {dst cost val : ℕ}
    {wm : ℕ → ℕ}
    (h : ∀ om rem, cost ≤ rem → ∃ w1 r1,
      evalMemStmt w R A u Dc s wm om rem = some (w1, om, r1) ∧
      rem - cost ≤ r1 ∧ (∀ a, w1 a < 2 ^ w) ∧ w1 dst = val ∧
      (∀ x, 32 ≤ x → x ≠ dst → w1 x = wm x)) :
    pp1_Runs w R A u Dc s [dst] cost wm (fun w1 => w1 dst = val) := fun om rem hrem => by
  obtain ⟨w1, r1, e, hr, hm, hv, hf⟩ := h om rem hrem
  exact ⟨w1, r1, e, hr, hm, hv, fun x hx hn => hf x hx (fun he => hn (by simp [he]))⟩

end PackPost1Aux

/-! ### §3: `hBuildPackSt6Params` Definitions, Clobbers, Heap/Cost, and Static Checks -/

/-- Length of the un-deduplicated local candidate list in `canonRoleCandX`. -/
def packSt6NCand (m : ℕ) : ℕ := 1 + 2 * 2 ^ m + 2 ^ m * 2 ^ m

/-- Upper bound on `(canonPack6Children P S ℓ p).length`. -/
def packSt6MaxCh (m : ℕ) : ℕ :=
  1 + 2 * lanePackBigK (2 ^ m) + 2 * (2 ^ m * lanePackQ (2 ^ m))

/-- Computes `dst := dvCurGraph + 6 * (ixS * 2 ^ m + hS)`. -/
def packSt6SetEntry (m dst ixS hS : ℕ) : MemStmt :=
  mSeqList [
    hAssign dst (eShl (eV ixS) (eC m)),
    hAssign dst (eAdd (eV dst) (eV hS)),
    hAssign dst (eMul (eV dst) (eC 6)),
    hAssign dst (eAdd (eV dvCurGraph) (eV dst))
  ]

/-- Computes `dst := (src >>> (2 * m + 2)) &&& (lanePackJ (2 ^ m) - 1)`. -/
def packSt6ExtractTag (m dst src : ℕ) : MemStmt :=
  mSeqList [
    hAssign dst (eShr (eV src) (eC (2 * m + 2))),
    hAssign dst (eAnd (eV dst) (eC (lanePackJ (2 ^ m) - 1)))
  ]

/-- Computes `dst := xS * lanePackJ (2 ^ m) + jS` via left shift. -/
def packSt6MkBase (m dst xS jS : ℕ) : MemStmt :=
  mSeqList [
    hAssign dst (eShl (eV xS) (eC (Nat.log 2 (lanePackJ (2 ^ m))))),
    hAssign dst (eAdd (eV dst) (eV jS))
  ]

/-- Single-bit step of `packSt6Dot`. -/
def packSt6DotBody : MemStmt :=
  mSeqList [
    hAssign dvTmp8 (eAnd (eV dvTmp6) (eC 1)),
    hAssign dvTmp7 (eXor (eV dvTmp7) (eV dvTmp8)),
    hAssign dvTmp6 (eShr (eV dvTmp6) (eC 1))
  ]

/-- Computes the `(m + 2)`-bit `F₂` dot product of `aS` and `bS` into `dvTmp7`. -/
def packSt6Dot (m aS bS : ℕ) : MemStmt :=
  mSeqList [
    hAssign dvTmp6 (eAnd (eV aS) (eV bS)),
    hAssign dvTmp7 (eC 0),
    hForRange dvM dvBPtr (eC 0) (eC (m + 2)) packSt6DotBody
  ]

/-- Thin, `ℓ = true` branch of `packSt6PosHost`. -/
def packSt6PosHostThinT (m : ℕ) : MemStmt :=
  mSeqList [
    hAssign dvTmp5 (eShr (eV dvTmp2) (eC (m + 2))),
    hAssign dvTmp5 (eAnd (eV dvTmp5) (eC (2 ^ m - 1))),
    packSt6SetEntry m dvAcc1 dvTmp1 dvTmp5,
    hAssign dvAcc2 (eLoad (eV dvAcc1)),
    hAssign dvAcc1 (eLoad (eAdd (eV dvAcc1) (eC 2))),
    packSt6ExtractTag m dvTmp5 dvAcc1,
    hAssign dvTmp3 (eXor (eV dvTmp3) (eV dvTmp5)),
    hAssign dvTmp5 (eShr (eV dvAcc1) (eC (lanePackBits m))),
    hAssign dvTmp4 (eXor (eV dvTmp4) (eV dvTmp5)),
    packSt6MkBase m dvAcc2 dvAcc2 dvTmp3
  ]

/-- Computes `(hostBase, hostG)` of `P.baseHost ℓ (.inr (.inl (eX dvTmp1, natToVec L dvTmp2)))`
into `(dvAcc2, dvTmp4)`. -/
def packSt6PosHost (m : ℕ) : MemStmt :=
  mSeqList [
    hAssign dvTmp5 (eAnd (eV dvTmp2) (eC (2 ^ (m + 2) - 1))),
    hAssign dvAcc1 (eLoad (eAdd (eV dvColArrPtr) (eV dvTmp1))),
    packSt6Dot m dvAcc1 dvTmp5,
    packSt6ExtractTag m dvTmp3 dvTmp2,
    hAssign dvTmp4 (eShr (eV dvTmp2) (eC (lanePackBits m))),
    hIfZero (eV dvTmp7)
      (mSeqList [
        hAssign dvTmp5 (eLoad (eAdd (eV dvPhiArrPtr) (eV dvTmp1))),
        hAssign dvTmp3 (eXor (eV dvTmp3) (eV dvTmp5)),
        hIfZero (eV dvLayoutL)
          (packSt6MkBase m dvAcc2 dvTmp1 dvTmp3)
          (packSt6PosHostThinT m)
      ])
      (packSt6MkBase m dvAcc2 dvTmp1 dvTmp3)
  ]

/-- Empty-graph branch (`nX = 0`) of `hBuildPackSt6Params`. -/
def packSt6Zero : MemStmt :=
  mSeqList [hAssign dvP2 (eC 0), hAssign dvWorkA (eV dvHeap), hAssign dvWorkB (eV dvHeap)]

/-- Dimension setup of `hBuildPackSt6Params` (`L'', G2, numW, off2, dQ, dJ`). -/
def packSt6InitA (m : ℕ) : MemStmt :=
  mSeqList [
    hAssign dvChildV (eSub (eV dvCurL) (eC (lanePackBits m))),
    hAssign dvChildBase (eC 1),
    hAssign dvChildBase (eShl (eV dvChildBase) (eV dvChildV)),
    hAssign dvP2 (eShl (eV dvCurNX) (eC (Nat.log 2 (lanePackJ (2 ^ m))))),
    hAssign dvP2 (eShl (eV dvP2) (eV dvChildV)),
    hAssign dvOpsDst (eAdd (eV dvP2) (eV dvCurNumPos)),
    hAssign dvOpPtr (eC (lanePackQ (2 ^ m))),
    hAssign dvOpPtr (eShl (eV dvOpPtr) (eC m)),
    hAssign dvOpCnt (eC (lanePackJ (2 ^ m))),
    hAssign dvOpCnt (eShl (eV dvOpCnt) (eC m))
  ]

/-- First half of heap allocation (`piP, chHdrP, cdP, rP`). -/
def packSt6InitB (m : ℕ) : MemStmt :=
  mSeqList [
    hAssign dvWorkA (eV dvHeap),
    hAssign dvTmp1 (eMul (eV dvP2) (eV dvOpPtr)),
    hAssign dvTmp1 (eAdd (eV dvTmp1) (eV dvTmp1)),
    hAssign dvTmp1 (eAdd (eV dvOpsDst) (eV dvTmp1)),
    hAssign dvWorkB (eAdd (eV dvWorkA) (eV dvTmp1)),
    hAssign dvTmp1 (eAdd (eV dvP2) (eV dvP2)),
    hAssign dvCopPtr (eAdd (eV dvWorkB) (eV dvTmp1)),
    hAssign dvTmp1 (eMul (eV dvCurNX) (eC (lanePackQ (2 ^ m)))),
    hAssign dvTmp1 (eAdd (eV dvTmp1) (eV dvTmp1)),
    hAssign dvCopLen (eAdd (eV dvCopPtr) (eV dvTmp1))
  ]

/-- Second half of heap allocation (`rawP, dedP, rk4P, rk5P, dvHeap := ch0P`). -/
def packSt6InitC (m : ℕ) : MemStmt :=
  mSeqList [
    hAssign dvTmp1 (eMul (eV dvCurNX) (eV dvOpCnt)),
    hAssign dvTmp1 (eMul (eV dvTmp1) (eC (lanePackQ (2 ^ m)))),
    hAssign dvTmp1 (eShl (eV dvTmp1) (eC 2)),
    hAssign dvChCnt (eAdd (eV dvCopLen) (eV dvTmp1)),
    hAssign dvChArrPtr (eAdd (eV dvChCnt) (eC (packSt6NCand m))),
    hAssign dvRunPref (eAdd (eV dvChArrPtr) (eC (packSt6NCand m))),
    hAssign dvTmp1 (eMul (eV dvOpPtr) (eC 3)),
    hAssign dvHidSum (eAdd (eV dvRunPref) (eV dvTmp1)),
    hAssign dvHeap (eAdd (eV dvHidSum) (eV dvTmp1))
  ]

/-- Emits outgoing `CD` pair `(dst, u ^^^ disp)` for `(ix = dvI, u = dvE, h' = dvV)`. -/
def packSt6CDOutH (m : ℕ) : MemStmt :=
  mSeqList [
    packSt6SetEntry m dvTmp1 dvI dvV,
    hAssign dvTmp2 (eLoad (eV dvTmp1)),
    hAssign dvTmp3 (eLoad (eAdd (eV dvTmp1) (eC 2))),
    hAssign dvTmp3 (eXor (eV dvE) (eV dvTmp3)),
    packSt6Emit2 dvOpX dvTmp2 dvTmp3
  ]

/-- Outgoing `u`-step of `packSt6CDX`. -/
def packSt6CDOutU (m : ℕ) : MemStmt :=
  mSeqList [
    packSt6Dot m dvOpCkt dvE,
    hIfZero (eV dvTmp7)
      (hForRange dvV dvVBnd (eC 0) (eC (2 ^ m)) (packSt6CDOutH m))
      .nop
  ]

/-- Incoming `u`-step of `packSt6CDInH`. -/
def packSt6CDInU (m : ℕ) : MemStmt :=
  mSeqList [
    packSt6Dot m dvOpCkt dvV,
    hIfZero (eV dvTmp7)
      (mSeqList [
        hAssign dvTmp1 (eXor (eV dvV) (eV dvTmpF)),
        packSt6Dot m dvTmpE dvTmp1,
        hIfZero (eV dvTmp7)
          .nop
          (mSeqList [
            hAssign dvTmp1 (eXor (eV dvV) (eV dvTmpD)),
            packSt6Emit2 dvOpX dvTmpC dvTmp1
          ])
      ])
      .nop
  ]

/-- Incoming `h'`-step of `packSt6CDX`. -/
def packSt6CDInH (m : ℕ) : MemStmt :=
  mSeqList [
    packSt6SetEntry m dvTmp1 dvI dvE,
    hAssign dvTmpC (eLoad (eAdd (eV dvTmp1) (eC 3))),
    hAssign dvTmpD (eLoad (eAdd (eV dvTmp1) (eC 5))),
    hAssign dvTmpE (eLoad (eAdd (eV dvColArrPtr) (eV dvTmpC))),
    hAssign dvTmpF (eAnd (eV dvTmpD) (eC (2 ^ (m + 2) - 1))),
    hForRange dvV dvVBnd (eC 0) (eC (2 ^ (m + 2))) (packSt6CDInU m)
  ]

/-- Emits `2 * Q` words of `canonCDList` for vertex `ix = dvI`. -/
def packSt6CDX (m : ℕ) : MemStmt :=
  mSeqList [
    hAssign dvOpCkt (eLoad (eAdd (eV dvColArrPtr) (eV dvI))),
    hForRange dvE dvEBnd (eC 0) (eC (2 ^ (m + 2))) (packSt6CDOutU m),
    hForRange dvE dvEBnd (eC 0) (eC (2 ^ m)) (packSt6CDInH m)
  ]

/-- Builds `cdTbl` at `dvCopPtr` (`2 * nX * Q` words). -/
def packSt6BuildCD (m : ℕ) : MemStmt :=
  mSeqList [
    hAssign dvOpX (eV dvCopPtr),
    hForRange dvI dvIBnd (eC 0) (eV dvCurNX) (packSt6CDX m)
  ]

/-- Emits 4 words `(r4Base, r4Off, r5Base, r5Off)` for `(ix, h₀, j₀, q = dvE)`. -/
def packSt6RoleQ (m : ℕ) : MemStmt :=
  mSeqList [
    hAssign dvTmp1 (eMul (eV dvI) (eC (lanePackQ (2 ^ m)))),
    hAssign dvTmp1 (eAdd (eV dvTmp1) (eV dvE)),
    hAssign dvTmp1 (eAdd (eV dvTmp1) (eV dvTmp1)),
    hAssign dvTmp1 (eAdd (eV dvCopPtr) (eV dvTmp1)),
    hAssign dvTmp2 (eLoad (eAdd (eV dvTmp1) (eC 1))),
    hAssign dvTmp1 (eLoad (eV dvTmp1)),
    hAssign dvTmp2 (eXor (eV dvTmp2) (eV dvNewOpPtr)),
    packSt6PosHost m,
    hAssign dvScore0 (eC 0),
    hIfZero (eV dvLayoutL)
      (mSeqList [packSt6Emit2 dvOpX dvTmpA dvScore0, packSt6Emit2 dvOpX dvAcc2 dvTmp4])
      (mSeqList [packSt6Emit2 dvOpX dvAcc2 dvTmp4, packSt6Emit2 dvOpX dvTmpB dvNewArgs])
  ]

/-- Tag-loop body (`j₀ = dvQ`) of `packSt6FillRoleTbl`. -/
def packSt6RoleJ (m : ℕ) : MemStmt :=
  mSeqList [
    hAssign dvTmp1 (eShl (eV dvJ) (eC (m + 2))),
    hAssign dvTmp2 (eXor (eV dvQ) (eV dvOpCkt)),
    hAssign dvTmp2 (eShl (eV dvTmp2) (eC (2 * m + 2))),
    hAssign dvNewOpPtr (eXor (eV dvTmp1) (eV dvTmp2)),
    packSt6MkBase m dvTmpA dvI dvQ,
    hAssign dvTmp1 (eXor (eV dvQ) (eV dvOpArgs)),
    packSt6MkBase m dvTmpB dvOpNArgs dvTmp1,
    hForRange dvE dvEBnd (eC 0) (eC (lanePackQ (2 ^ m))) (packSt6RoleQ m)
  ]

/-- Slot-loop body (`h₀ = dvJ`) of `packSt6FillRoleTbl`. -/
def packSt6RoleH (m : ℕ) : MemStmt :=
  mSeqList [
    packSt6SetEntry m dvTmp1 dvI dvJ,
    hAssign dvOpNArgs (eLoad (eV dvTmp1)),
    hAssign dvTmp1 (eLoad (eAdd (eV dvTmp1) (eC 2))),
    packSt6ExtractTag m dvOpArgs dvTmp1,
    hAssign dvNewArgs (eShr (eV dvTmp1) (eC (lanePackBits m))),
    hForRange dvQ dvQBnd (eC 0) (eC (lanePackJ (2 ^ m))) (packSt6RoleJ m)
  ]

/-- Vertex-loop body (`ix = dvI`) of `packSt6FillRoleTbl`. -/
def packSt6RoleX (m : ℕ) : MemStmt :=
  mSeqList [
    hAssign dvOpCkt (eLoad (eAdd (eV dvPhiArrPtr) (eV dvI))),
    hForRange dvJ dvJBnd (eC 0) (eC (2 ^ m)) (packSt6RoleH m)
  ]

/-- Builds interleaved `rTbl` at `dvCopLen` (`4 * nX * d * J * Q` words). -/
def packSt6FillRoleTbl (m : ℕ) : MemStmt :=
  mSeqList [
    hAssign dvOpX (eV dvCopLen),
    hForRange dvI dvIBnd (eC 0) (eV dvCurNX) (packSt6RoleX m)
  ]

/-- Emits `load (entry(srcS, dvE) + off)` at `dvOpX`. -/
def packSt6CandNbr (m srcS off : ℕ) : MemStmt :=
  mSeqList [
    packSt6SetEntry m dvTmp1 srcS dvE,
    hAssign dvTmp1 (eLoad (eAdd (eV dvTmp1) (eC off))),
    packSt6Emit1 dvOpX dvTmp1
  ]

/-- Emits two-step in-neighbors of `dvI` through `h1 = dvQ`. -/
def packSt6CandIn2 (m : ℕ) : MemStmt :=
  mSeqList [
    packSt6SetEntry m dvTmp1 dvI dvQ,
    hAssign dvNewOpPtr (eLoad (eAdd (eV dvTmp1) (eC 3))),
    hForRange dvE dvEBnd (eC 0) (eC (2 ^ m)) (packSt6CandNbr m dvNewOpPtr 3)
  ]

/-- Fills `rawCand` at `dvChCnt` with the `packSt6NCand m` raw candidates of `dvI`. -/
def packSt6BuildRawCand (m : ℕ) : MemStmt :=
  mSeqList [
    hAssign dvOpX (eV dvChCnt),
    packSt6Emit1 dvOpX dvI,
    hForRange dvE dvEBnd (eC 0) (eC (2 ^ m)) (packSt6CandNbr m dvI 3),
    hForRange dvE dvEBnd (eC 0) (eC (2 ^ m)) (packSt6CandNbr m dvI 0),
    hForRange dvQ dvQBnd (eC 0) (eC (2 ^ m)) (packSt6CandIn2 m)
  ]

/-- Inner scan of `packSt6DedupI`: sets `dvTmpA := 1` if `rawCand[dvE] = dvNewOpPtr`. -/
def packSt6DedupJ : MemStmt :=
  mSeqList [
    hAssign dvTmp1 (eLoad (eAdd (eV dvChCnt) (eV dvE))),
    hAssign dvTmp1 (eXor (eV dvNewOpPtr) (eV dvTmp1)),
    hIfZero (eV dvTmp1) (hAssign dvTmpA (eC 1)) .nop
  ]

/-- Outer step of `List.dedup` (keeps rightmost occurrence). -/
def packSt6DedupI (m : ℕ) : MemStmt :=
  mSeqList [
    hAssign dvNewOpPtr (eLoad (eAdd (eV dvChCnt) (eV dvQ))),
    hAssign dvTmpA (eC 0),
    hAssign dvTmpB (eAdd (eV dvQ) (eC 1)),
    hForRange dvE dvEBnd (eV dvTmpB) (eC (packSt6NCand m)) packSt6DedupJ,
    hIfZero (eV dvTmpA) (packSt6Emit1 dvOpX dvNewOpPtr) .nop
  ]

/-- Builds `canonRoleCandX (eX dvI)` indices at `dvChArrPtr`, storing length in `dvOpCkt`. -/
def packSt6BuildCand (m : ℕ) : MemStmt :=
  mSeqList [
    packSt6BuildRawCand m,
    hAssign dvOpX (eV dvChArrPtr),
    hForRange dvQ dvQBnd (eC 0) (eC (packSt6NCand m)) (packSt6DedupI m),
    hAssign dvOpCkt (eSub (eV dvOpX) (eV dvChArrPtr))
  ]

/-- Innermost `q`-step of `packSt6BuildRK`: emits `(bIdx, q, off)` when `rBase = target`. -/
def packSt6RKQ (m sideOff : ℕ) : MemStmt :=
  mSeqList [
    hAssign dvTmp1 (eMul (eV dvTmpC) (eC (lanePackQ (2 ^ m)))),
    hAssign dvTmp1 (eAdd (eV dvTmp1) (eV dvV)),
    hAssign dvTmp1 (eShl (eV dvTmp1) (eC 2)),
    hAssign dvTmp1 (eAdd (eV dvCopLen) (eV dvTmp1)),
    hAssign dvTmp2 (eLoad (eAdd (eV dvTmp1) (eC sideOff))),
    hAssign dvTmp3 (eXor (eV dvTmp2) (eV dvOpNArgs)),
    hIfZero (eV dvTmp3)
      (mSeqList [
        hAssign dvTmp2 (eLoad (eAdd (eV dvTmp1) (eC (sideOff + 1)))),
        packSt6Emit3 dvOpX dvTmpC dvV dvTmp2
      ])
      .nop
  ]

/-- Combined `(h₀, j₀)` step of `packSt6BuildRK`. -/
def packSt6RKHJ (m sideOff : ℕ) : MemStmt :=
  mSeqList [
    hAssign dvTmpC (eMul (eV dvNewOpPtr) (eV dvOpCnt)),
    hAssign dvTmpC (eAdd (eV dvTmpC) (eV dvE)),
    hForRange dvV dvVBnd (eC 0) (eC (lanePackQ (2 ^ m))) (packSt6RKQ m sideOff)
  ]

/-- Candidate-vertex step of `packSt6BuildRK`. -/
def packSt6RKCI (m sideOff : ℕ) : MemStmt :=
  mSeqList [
    hAssign dvNewOpPtr (eLoad (eAdd (eV dvChArrPtr) (eV dvQ))),
    hForRange dvE dvEBnd (eC 0) (eV dvOpCnt) (packSt6RKHJ m sideOff)
  ]

/-- Builds `canonRoleKeys` triples `(bIdx, q, off)` at `dstS` for role offset `sideOff ∈ {0, 2}`. -/
def packSt6BuildRK (m sideOff dstS : ℕ) : MemStmt :=
  mSeqList [
    hAssign dvOpX (eV dstS),
    hForRange dvQ dvQBnd (eC 0) (eV dvOpCkt) (packSt6RKCI m sideOff)
  ]

/-- Slot-step of `packSt6EmitThick`. -/
def packSt6EmitThickS (m : ℕ) : MemStmt :=
  mSeqList [
    hAssign dvTmp1 (eShl (eV dvV) (eC (m + 2))),
    hAssign dvTmp1 (eXor (eV dvE) (eV dvTmp1)),
    hAssign dvTmp1 (eXor (eV dvTmp1) (eV dvTmpD)),
    hAssign dvTmp1 (eAdd (eV dvTmpC) (eV dvTmp1)),
    packSt6Emit1 dvHeap dvTmp1
  ]

/-- `U`-step of `packSt6EmitThick`. -/
def packSt6EmitThickU (m : ℕ) : MemStmt :=
  mSeqList [
    packSt6Dot m dvTmpE dvE,
    hIfZero (eV dvTmp7)
      .nop
      (hForRange dvV dvVBnd (eC 0) (eC (2 ^ m)) (packSt6EmitThickS m))
  ]

/-- Emits `thickCands` of `canonPack6Children` at `dvHeap`. -/
def packSt6EmitThick (m : ℕ) : MemStmt :=
  mSeqList [
    hAssign dvTmpE (eLoad (eAdd (eV dvColArrPtr) (eV dvI))),
    hAssign dvTmpC (eShl (eV dvI) (eV dvCurL)),
    hAssign dvTmpC (eAdd (eV dvP2) (eV dvTmpC)),
    hAssign dvTmp1 (eShl (eV dvJ) (eC (2 * m + 2))),
    hAssign dvTmp2 (eShl (eV dvQ) (eC (lanePackBits m))),
    hAssign dvTmpD (eXor (eV dvTmp1) (eV dvTmp2)),
    hForRange dvE dvEBnd (eC 0) (eC (2 ^ (m + 2))) (packSt6EmitThickU m)
  ]

/-- `U`-step of `packSt6EmitThinPrep`. -/
def packSt6EmitThinU (m : ℕ) : MemStmt :=
  mSeqList [
    packSt6Dot m dvTmpE dvV,
    hIfZero (eV dvTmp7)
      (mSeqList [
        hAssign dvTmp1 (eXor (eV dvV) (eV dvTmpD)),
        hAssign dvTmp1 (eAdd (eV dvTmpC) (eV dvTmp1)),
        packSt6Emit1 dvHeap dvTmp1
      ])
      .nop
  ]

/-- Emits `cPos` thin children for `(y, h, j1, g1) = (dvAux0, dvAux1, dvAux2, dvAux3)`. -/
def packSt6EmitThinPrep (m : ℕ) : MemStmt :=
  mSeqList [
    hAssign dvTmpE (eLoad (eAdd (eV dvColArrPtr) (eV dvAux0))),
    hAssign dvTmpC (eShl (eV dvAux0) (eV dvCurL)),
    hAssign dvTmpC (eAdd (eV dvP2) (eV dvTmpC)),
    hAssign dvTmp1 (eShl (eV dvAux1) (eC (m + 2))),
    hAssign dvTmp2 (eShl (eV dvAux2) (eC (2 * m + 2))),
    hAssign dvTmpD (eXor (eV dvTmp1) (eV dvTmp2)),
    hAssign dvTmp1 (eShl (eV dvAux3) (eC (lanePackBits m))),
    hAssign dvTmpD (eXor (eV dvTmpD) (eV dvTmp1)),
    hForRange dvV dvVBnd (eC 0) (eC (2 ^ (m + 2))) (packSt6EmitThinU m)
  ]

/-- Slot-step of `packSt6EmitThin`. -/
def packSt6EmitThinH (m : ℕ) : MemStmt :=
  mSeqList [
    hIfZero (eV dvLayoutL)
      (mSeqList [
        hAssign dvAux0 (eV dvI),
        hAssign dvAux1 (eV dvE),
        hAssign dvTmp1 (eLoad (eAdd (eV dvPhiArrPtr) (eV dvI))),
        hAssign dvAux2 (eXor (eV dvJ) (eV dvTmp1)),
        hAssign dvAux3 (eV dvQ)
      ])
      (mSeqList [
        packSt6SetEntry m dvTmp1 dvI dvE,
        hAssign dvAux0 (eLoad (eAdd (eV dvTmp1) (eC 3))),
        hAssign dvAux1 (eLoad (eAdd (eV dvTmp1) (eC 4))),
        hAssign dvTmp2 (eLoad (eAdd (eV dvTmp1) (eC 5))),
        packSt6ExtractTag m dvTmp1 dvTmp2,
        hAssign dvAux2 (eXor (eV dvJ) (eV dvTmp1)),
        hAssign dvTmp1 (eLoad (eAdd (eV dvPhiArrPtr) (eV dvAux0))),
        hAssign dvAux2 (eXor (eV dvAux2) (eV dvTmp1)),
        hAssign dvTmp1 (eShr (eV dvTmp2) (eC (lanePackBits m))),
        hAssign dvAux3 (eXor (eV dvQ) (eV dvTmp1))
      ]),
    packSt6EmitThinPrep m
  ]

/-- Emits `thinCands` of `canonPack6Children` at `dvHeap`. -/
def packSt6EmitThin (m : ℕ) : MemStmt :=
  hForRange dvE dvEBnd (eC 0) (eC (2 ^ m)) (packSt6EmitThinH m)

/-- Single-entry step of `packSt6EmitRole`. -/
def packSt6EmitRoleT (m rkS kBit : ℕ) : MemStmt :=
  mSeqList [
    hAssign dvTmp1 (eMul (eV dvE) (eC 3)),
    hAssign dvTmp1 (eAdd (eV rkS) (eV dvTmp1)),
    hAssign dvTmp2 (eLoad (eV dvTmp1)),
    hAssign dvTmp3 (eLoad (eAdd (eV dvTmp1) (eC 1))),
    hAssign dvTmp4 (eLoad (eAdd (eV dvTmp1) (eC 2))),
    hAssign dvTmp4 (eXor (eV dvQ) (eV dvTmp4)),
    hAssign dvTmp2 (eShl (eV dvTmp2) (eV dvChildV)),
    hAssign dvTmp2 (eAdd (eV dvTmp2) (eV dvTmp4)),
    hAssign dvTmp2 (eMul (eV dvTmp2) (eC (lanePackQ (2 ^ m)))),
    hAssign dvTmp2 (eAdd (eV dvTmp2) (eV dvTmp3)),
    hAssign dvTmp2 (eAdd (eV dvTmp2) (eV dvTmp2)),
    hAssign dvTmp2 (eAdd (eV dvTmp2) (eC kBit)),
    hAssign dvTmp2 (eAdd (eV dvOpsDst) (eV dvTmp2)),
    packSt6Emit1 dvHeap dvTmp2
  ]

/-- Emits `role4` (`kBit = 0`) or `role5` (`kBit = 1`) of `canonPack6Children` at `dvHeap`. -/
def packSt6EmitRole (m rkS kBit : ℕ) : MemStmt :=
  hForRange dvE dvEBnd (eC 0) (eV dvOpPtr) (packSt6EmitRoleT m rkS kBit)

/-- Emits all five segments of `canonPack6Children` at `dvHeap`. -/
def packSt6EmitCh (m : ℕ) : MemStmt :=
  mSeqList [
    packSt6Emit1 dvHeap dvNewOpPtr,
    packSt6EmitThick m,
    packSt6EmitThin m,
    packSt6EmitRole m dvRunPref 0,
    packSt6EmitRole m dvHidSum 1
  ]

/-- Remaining-lane loop body (`ig = dvQ`) emitting `ch` and recording `chHdr[wIdx]`. -/
def packSt6GBody (m : ℕ) : MemStmt :=
  mSeqList [
    hAssign dvNewOpPtr (eShl (eV dvOpNArgs) (eV dvChildV)),
    hAssign dvNewOpPtr (eAdd (eV dvNewOpPtr) (eV dvQ)),
    hAssign dvTmpA (eV dvHeap),
    packSt6EmitCh m,
    hAssign dvTmp1 (eSub (eV dvHeap) (eV dvTmpA)),
    hAssign dvTmp2 (eAdd (eV dvNewOpPtr) (eV dvNewOpPtr)),
    hAssign dvTmp2 (eAdd (eV dvWorkB) (eV dvTmp2)),
    hStore (eV dvTmp2) (eV dvTmpA),
    hStore (eAdd (eV dvTmp2) (eC 1)) (eV dvTmp1)
  ]

/-- Tag-loop body (`ij = dvJ`) of `hBuildPackSt6Params`. -/
def packSt6JBody (m : ℕ) : MemStmt :=
  mSeqList [
    packSt6MkBase m dvOpNArgs dvI dvJ,
    packSt6BuildRK m 0 dvRunPref,
    packSt6BuildRK m 2 dvHidSum,
    hForRange dvQ dvQBnd (eC 0) (eV dvChildBase) (packSt6GBody m)
  ]

/-- Base-vertex loop body (`iw = dvI`) of `hBuildPackSt6Params`. -/
def packSt6WBody (m : ℕ) : MemStmt :=
  mSeqList [
    packSt6BuildCand m,
    hForRange dvJ dvJBnd (eC 0) (eC (lanePackJ (2 ^ m))) (packSt6JBody m)
  ]

/-- Inner step of `packSt6FillPi`: writes `pi[chP[i]] := wIdx`. -/
def packSt6FillPiI : MemStmt :=
  mSeqList [
    hAssign dvTmp2 (eLoad (eAdd (eV dvTmp1) (eV dvJ))),
    hStore (eAdd (eV dvWorkA) (eV dvTmp2)) (eV dvI)
  ]

/-- Outer step of `packSt6FillPi` for host `wIdx = dvI`. -/
def packSt6FillPiW : MemStmt :=
  mSeqList [
    hAssign dvTmp3 (eAdd (eV dvI) (eV dvI)),
    hAssign dvTmp3 (eAdd (eV dvWorkB) (eV dvTmp3)),
    hAssign dvTmp1 (eLoad (eV dvTmp3)),
    hAssign dvTmp4 (eLoad (eAdd (eV dvTmp3) (eC 1))),
    hForRange dvJ dvJBnd (eC 0) (eV dvTmp4) packSt6FillPiI
  ]

/-- Populates `piPtr` from the completed `chHdrPtr` child lists. -/
def packSt6FillPi : MemStmt :=
  hForRange dvI dvIBnd (eC 0) (eV dvP2) packSt6FillPiW

/-- Builds `piPtr` (`dvWorkA`), `chHdrPtr` (`dvWorkB`), `numW` (`dvP2`), and child lists in
`[hp0, dvHeap)` for `hBuildMerge` on `canonPackSt6`. Does not require `CanonEquivMemOK`. -/
def hBuildPackSt6Params (m : ℕ) : MemStmt :=
  hIfZero (eV dvCurNX)
    packSt6Zero
    (mSeqList [
      packSt6InitA m,
      packSt6InitB m,
      packSt6InitC m,
      packSt6BuildCD m,
      packSt6FillRoleTbl m,
      hForRange dvI dvIBnd (eC 0) (eV dvCurNX) (packSt6WBody m),
      packSt6FillPi
    ])

/-- Scalar slots clobbered by `hBuildPackSt6Params`. -/
def packSt6Clobs : List ℕ :=
  [dvHeap, dvM, dvBPtr, dvI, dvIBnd, dvJ, dvJBnd, dvQ, dvQBnd, dvE, dvEBnd, dvV, dvVBnd,
    dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8,
    dvAcc1, dvAcc2, dvScore0,
    dvChildV, dvChildBase, dvOpsDst, dvCopPtr, dvCopLen, dvChCnt, dvChArrPtr,
    dvRunPref, dvHidSum, dvOpPtr, dvOpCnt, dvOpX, dvOpCkt, dvOpNArgs, dvOpArgs,
    dvNewArgs, dvNewOpPtr, dvTmpA, dvTmpB, dvTmpC, dvTmpD, dvTmpE, dvTmpF,
    dvAux0, dvAux1, dvAux2, dvAux3, dvP2, dvWorkA, dvWorkB]

/-- Heap upper bound for `hBuildPackSt6Params` (independent of `ℓ`). -/
def packSt6HeapSz (m nX L'' : ℕ) : ℕ :=
  nX * 2 ^ L'' * (lanePackJ (2 ^ m) *
    (4 + 6 * lanePackBigK (2 ^ m) + 16 * (2 ^ m * lanePackQ (2 ^ m))))

/-- Fuel upper bound for `hBuildPackSt6Params` (independent of `ℓ`). -/
def packSt6Cost (m nX L'' w : ℕ) : ℕ :=
  nX * 2 ^ L'' * (lanePackJ (2 ^ m) ^ 5 * (10000 * w + 100000)) + 1000 * w + 10000

lemma packSt6Clobs_bounds : ∀ x ∈ packSt6Clobs, 32 ≤ x ∧ x < 300 := by decide

lemma packSt6Clobs_disjoint :
    ∀ x ∈ packSt6Clobs,
      ¬ ((32 ≤ x ∧ x ≤ 48) ∨ (50 ≤ x ∧ x ≤ 60) ∨ (63 ≤ x ∧ x ≤ 75) ∨
        x = 164 ∨ (200 ≤ x ∧ x ≤ 211) ∨ (218 ≤ x ∧ x ≤ 219) ∨ x = 265 ∨
        (270 ≤ x ∧ x ≤ 273) ∨ x = 276) := by decide

namespace PackPost1Aux

lemma pp1_st6_nso_dotBody : packSt6DotBody.NoStoreOut = true := by
  dsimp only [packSt6DotBody, mSeqList]
  exact packPost1_seq_nso (hAssign_noStoreOut _ _)
    (packPost1_seq_nso (hAssign_noStoreOut _ _) (hAssign_noStoreOut _ _))

lemma pp1_st6_nso_dot (m aS bS : ℕ) : (packSt6Dot m aS bS).NoStoreOut = true :=
  packPost1_seq_nso (hAssign_noStoreOut _ _)
    (packPost1_seq_nso (hAssign_noStoreOut _ _)
      (hForRange_noStoreOut _ _ _ _ pp1_st6_nso_dotBody))

lemma pp1_st6_nso_nop : MemStmt.nop.NoStoreOut = true := rfl

lemma pp1_st6_nso_setEntry (m d i h : ℕ) :
    (packSt6SetEntry m d i h).NoStoreOut = true := by
  dsimp only [packSt6SetEntry, mSeqList]
  repeat' first
    | with_reducible apply packPost1_seq_nso
    | with_reducible exact hAssign_noStoreOut _ _

lemma pp1_st6_nso_extTag (m d s : ℕ) : (packSt6ExtractTag m d s).NoStoreOut = true :=
  packPost1_seq_nso (hAssign_noStoreOut _ _) (hAssign_noStoreOut _ _)

lemma pp1_st6_nso_mkBase (m d x j : ℕ) : (packSt6MkBase m d x j).NoStoreOut = true :=
  packPost1_seq_nso (hAssign_noStoreOut _ _) (hAssign_noStoreOut _ _)

lemma pp1_st6_nso_emit1 (c v : ℕ) : (packSt6Emit1 c v).NoStoreOut = true :=
  packPost1_seq_nso (hStore_noStoreOut _ _) (hAssign_noStoreOut _ _)

lemma pp1_st6_nso_emit2 (c v0 v1 : ℕ) : (packSt6Emit2 c v0 v1).NoStoreOut = true :=
  packPost1_seq_nso (hStore_noStoreOut _ _)
    (packPost1_seq_nso (hStore_noStoreOut _ _) (hAssign_noStoreOut _ _))

lemma pp1_st6_nso_emit3 (c v0 v1 v2 : ℕ) : (packSt6Emit3 c v0 v1 v2).NoStoreOut = true :=
  packPost1_seq_nso (hStore_noStoreOut _ _) (packPost1_seq_nso (hStore_noStoreOut _ _)
    (packPost1_seq_nso (hStore_noStoreOut _ _) (hAssign_noStoreOut _ _)))

lemma pp1_st6_nso_posHost (m : ℕ) : (packSt6PosHost m).NoStoreOut = true := by
  dsimp only [packSt6PosHost, packSt6PosHostThinT, mSeqList]
  repeat' first
    | with_reducible apply packPost1_seq_nso
    | with_reducible apply hIfZero_noStoreOut
    | with_reducible exact hAssign_noStoreOut _ _
    | with_reducible exact pp1_st6_nso_dot _ _ _
    | with_reducible exact pp1_st6_nso_setEntry _ _ _ _
    | with_reducible exact pp1_st6_nso_extTag _ _ _
    | with_reducible exact pp1_st6_nso_mkBase _ _ _ _

lemma pp1_st6_nso_cdOutH (m : ℕ) : (packSt6CDOutH m).NoStoreOut = true := by
  dsimp only [packSt6CDOutH, mSeqList]
  repeat' first
    | with_reducible apply packPost1_seq_nso
    | with_reducible exact hAssign_noStoreOut _ _
    | with_reducible exact pp1_st6_nso_setEntry _ _ _ _
    | with_reducible exact pp1_st6_nso_emit2 _ _ _

lemma pp1_st6_nso_cdOutU (m : ℕ) : (packSt6CDOutU m).NoStoreOut = true :=
  packPost1_seq_nso (pp1_st6_nso_dot _ _ _)
    (hIfZero_noStoreOut _ (hForRange_noStoreOut _ _ _ _ (pp1_st6_nso_cdOutH m)) rfl)

lemma pp1_st6_nso_cdInU (m : ℕ) : (packSt6CDInU m).NoStoreOut = true := by
  dsimp only [packSt6CDInU, mSeqList]
  repeat' first
    | with_reducible apply packPost1_seq_nso
    | with_reducible apply hIfZero_noStoreOut
    | with_reducible exact hAssign_noStoreOut _ _
    | with_reducible exact pp1_st6_nso_dot _ _ _
    | with_reducible exact pp1_st6_nso_emit2 _ _ _
    | with_reducible exact pp1_st6_nso_nop

lemma pp1_st6_nso_cdInH (m : ℕ) : (packSt6CDInH m).NoStoreOut = true := by
  dsimp only [packSt6CDInH, mSeqList]
  repeat' first
    | with_reducible apply packPost1_seq_nso
    | with_reducible exact hAssign_noStoreOut _ _
    | with_reducible exact pp1_st6_nso_setEntry _ _ _ _
    | with_reducible exact hForRange_noStoreOut _ _ _ _ (pp1_st6_nso_cdInU m)

lemma pp1_st6_nso_cdX (m : ℕ) : (packSt6CDX m).NoStoreOut = true :=
  packPost1_seq_nso (hAssign_noStoreOut _ _)
    (packPost1_seq_nso (hForRange_noStoreOut _ _ _ _ (pp1_st6_nso_cdOutU m))
      (hForRange_noStoreOut _ _ _ _ (pp1_st6_nso_cdInH m)))

lemma pp1_st6_nso_roleQ (m : ℕ) : (packSt6RoleQ m).NoStoreOut = true := by
  dsimp only [packSt6RoleQ, mSeqList]
  repeat' first
    | with_reducible apply packPost1_seq_nso
    | with_reducible apply hIfZero_noStoreOut
    | with_reducible exact hAssign_noStoreOut _ _
    | with_reducible exact pp1_st6_nso_posHost m
    | with_reducible exact pp1_st6_nso_emit2 _ _ _

lemma pp1_st6_nso_roleJ (m : ℕ) : (packSt6RoleJ m).NoStoreOut = true := by
  dsimp only [packSt6RoleJ, mSeqList]
  repeat' first
    | with_reducible apply packPost1_seq_nso
    | with_reducible exact hAssign_noStoreOut _ _
    | with_reducible exact pp1_st6_nso_mkBase _ _ _ _
    | with_reducible exact hForRange_noStoreOut _ _ _ _ (pp1_st6_nso_roleQ m)

lemma pp1_st6_nso_roleH (m : ℕ) : (packSt6RoleH m).NoStoreOut = true := by
  dsimp only [packSt6RoleH, mSeqList]
  repeat' first
    | with_reducible apply packPost1_seq_nso
    | with_reducible exact hAssign_noStoreOut _ _
    | with_reducible exact pp1_st6_nso_setEntry _ _ _ _
    | with_reducible exact pp1_st6_nso_extTag _ _ _
    | with_reducible exact hForRange_noStoreOut _ _ _ _ (pp1_st6_nso_roleJ m)

lemma pp1_st6_nso_roleX (m : ℕ) : (packSt6RoleX m).NoStoreOut = true :=
  packPost1_seq_nso (hAssign_noStoreOut _ _)
    (hForRange_noStoreOut _ _ _ _ (pp1_st6_nso_roleH m))

lemma pp1_st6_nso_candNbr (m s o : ℕ) : (packSt6CandNbr m s o).NoStoreOut = true :=
  packPost1_seq_nso (pp1_st6_nso_setEntry _ _ _ _)
    (packPost1_seq_nso (hAssign_noStoreOut _ _) (pp1_st6_nso_emit1 _ _))

lemma pp1_st6_nso_candIn2 (m : ℕ) : (packSt6CandIn2 m).NoStoreOut = true :=
  packPost1_seq_nso (pp1_st6_nso_setEntry _ _ _ _)
    (packPost1_seq_nso (hAssign_noStoreOut _ _)
      (hForRange_noStoreOut _ _ _ _ (pp1_st6_nso_candNbr m _ _)))

lemma pp1_st6_nso_dedupJ : packSt6DedupJ.NoStoreOut = true :=
  packPost1_seq_nso (hAssign_noStoreOut _ _)
    (packPost1_seq_nso (hAssign_noStoreOut _ _)
      (hIfZero_noStoreOut _ (hAssign_noStoreOut _ _) rfl))

lemma pp1_st6_nso_dedupI (m : ℕ) : (packSt6DedupI m).NoStoreOut = true := by
  dsimp only [packSt6DedupI, mSeqList]
  repeat' first
    | with_reducible apply packPost1_seq_nso
    | with_reducible exact hAssign_noStoreOut _ _
    | with_reducible exact hForRange_noStoreOut _ _ _ _ pp1_st6_nso_dedupJ
    | with_reducible exact hIfZero_noStoreOut _ (pp1_st6_nso_emit1 _ _) pp1_st6_nso_nop

lemma pp1_st6_nso_rkQ (m o : ℕ) : (packSt6RKQ m o).NoStoreOut = true := by
  dsimp only [packSt6RKQ, mSeqList]
  repeat' first
    | with_reducible apply packPost1_seq_nso
    | with_reducible apply hIfZero_noStoreOut
    | with_reducible exact hAssign_noStoreOut _ _
    | with_reducible exact pp1_st6_nso_emit3 _ _ _ _
    | with_reducible exact pp1_st6_nso_nop

lemma pp1_st6_nso_rkHJ (m o : ℕ) : (packSt6RKHJ m o).NoStoreOut = true :=
  packPost1_seq_nso (hAssign_noStoreOut _ _) (packPost1_seq_nso (hAssign_noStoreOut _ _)
    (hForRange_noStoreOut _ _ _ _ (pp1_st6_nso_rkQ m o)))

lemma pp1_st6_nso_rkCI (m o : ℕ) : (packSt6RKCI m o).NoStoreOut = true :=
  packPost1_seq_nso (hAssign_noStoreOut _ _)
    (hForRange_noStoreOut _ _ _ _ (pp1_st6_nso_rkHJ m o))

lemma pp1_st6_nso_thickS (m : ℕ) : (packSt6EmitThickS m).NoStoreOut = true := by
  dsimp only [packSt6EmitThickS, mSeqList]
  repeat' first
    | with_reducible apply packPost1_seq_nso
    | with_reducible exact hAssign_noStoreOut _ _
    | with_reducible exact pp1_st6_nso_emit1 _ _

lemma pp1_st6_nso_thickU (m : ℕ) : (packSt6EmitThickU m).NoStoreOut = true :=
  packPost1_seq_nso (pp1_st6_nso_dot _ _ _)
    (hIfZero_noStoreOut _ rfl (hForRange_noStoreOut _ _ _ _ (pp1_st6_nso_thickS m)))

lemma pp1_st6_nso_thinU (m : ℕ) : (packSt6EmitThinU m).NoStoreOut = true :=
  packPost1_seq_nso (pp1_st6_nso_dot _ _ _)
    (hIfZero_noStoreOut _ (packPost1_seq_nso (hAssign_noStoreOut _ _)
      (packPost1_seq_nso (hAssign_noStoreOut _ _) (pp1_st6_nso_emit1 _ _))) rfl)

lemma pp1_st6_nso_thinH (m : ℕ) : (packSt6EmitThinH m).NoStoreOut = true := by
  dsimp only [packSt6EmitThinH, packSt6EmitThinPrep, mSeqList]
  repeat' first
    | with_reducible apply packPost1_seq_nso
    | with_reducible apply hIfZero_noStoreOut
    | with_reducible exact hAssign_noStoreOut _ _
    | with_reducible exact pp1_st6_nso_setEntry _ _ _ _
    | with_reducible exact pp1_st6_nso_extTag _ _ _
    | with_reducible exact hForRange_noStoreOut _ _ _ _ (pp1_st6_nso_thinU m)

lemma pp1_st6_nso_roleT (m r k : ℕ) : (packSt6EmitRoleT m r k).NoStoreOut = true := by
  dsimp only [packSt6EmitRoleT, mSeqList]
  repeat' first
    | with_reducible apply packPost1_seq_nso
    | with_reducible exact hAssign_noStoreOut _ _
    | with_reducible exact pp1_st6_nso_emit1 _ _

lemma pp1_st6_nso_gBody (m : ℕ) : (packSt6GBody m).NoStoreOut = true := by
  dsimp only [packSt6GBody, packSt6EmitCh, packSt6EmitThick, packSt6EmitThin, packSt6EmitRole,
    mSeqList]
  repeat' first
    | with_reducible apply packPost1_seq_nso
    | with_reducible exact hAssign_noStoreOut _ _
    | with_reducible exact hStore_noStoreOut _ _
    | with_reducible exact pp1_st6_nso_emit1 _ _
    | with_reducible exact hForRange_noStoreOut _ _ _ _ (pp1_st6_nso_thickU m)
    | with_reducible exact hForRange_noStoreOut _ _ _ _ (pp1_st6_nso_thinH m)
    | with_reducible exact hForRange_noStoreOut _ _ _ _ (pp1_st6_nso_roleT m _ _)

lemma pp1_st6_nso_jBody (m : ℕ) : (packSt6JBody m).NoStoreOut = true := by
  dsimp only [packSt6JBody, packSt6BuildRK, mSeqList]
  repeat' first
    | with_reducible apply packPost1_seq_nso
    | with_reducible exact hAssign_noStoreOut _ _
    | with_reducible exact pp1_st6_nso_mkBase _ _ _ _
    | with_reducible exact hForRange_noStoreOut _ _ _ _ (pp1_st6_nso_rkCI m _)
    | with_reducible exact hForRange_noStoreOut _ _ _ _ (pp1_st6_nso_gBody m)

lemma pp1_st6_nso_wBody (m : ℕ) : (packSt6WBody m).NoStoreOut = true := by
  dsimp only [packSt6WBody, packSt6BuildCand, packSt6BuildRawCand, mSeqList]
  repeat' first
    | with_reducible apply packPost1_seq_nso
    | with_reducible exact hAssign_noStoreOut _ _
    | with_reducible exact pp1_st6_nso_emit1 _ _
    | with_reducible exact hForRange_noStoreOut _ _ _ _ (pp1_st6_nso_candNbr m _ _)
    | with_reducible exact hForRange_noStoreOut _ _ _ _ (pp1_st6_nso_candIn2 m)
    | with_reducible exact hForRange_noStoreOut _ _ _ _ (pp1_st6_nso_dedupI m)
    | with_reducible exact hForRange_noStoreOut _ _ _ _ (pp1_st6_nso_jBody m)

lemma pp1_st6_nso_fillPiI : packSt6FillPiI.NoStoreOut = true :=
  packPost1_seq_nso (hAssign_noStoreOut _ _) (hStore_noStoreOut _ _)

lemma pp1_st6_nso_fillPiW : packSt6FillPiW.NoStoreOut = true := by
  dsimp only [packSt6FillPiW, mSeqList]
  repeat' first
    | with_reducible apply packPost1_seq_nso
    | with_reducible exact hAssign_noStoreOut _ _
    | with_reducible exact hForRange_noStoreOut _ _ _ _ pp1_st6_nso_fillPiI

end PackPost1Aux

lemma hBuildPackSt6Params_noStoreOut (m : ℕ) : (hBuildPackSt6Params m).NoStoreOut = true := by
  dsimp only [hBuildPackSt6Params, packSt6Zero, packSt6InitA, packSt6InitB, packSt6InitC,
    packSt6BuildCD, packSt6FillRoleTbl, packSt6FillPi, mSeqList]
  repeat' first
    | with_reducible apply packPost1_seq_nso
    | with_reducible apply hIfZero_noStoreOut
    | with_reducible exact hAssign_noStoreOut _ _
    | with_reducible exact hForRange_noStoreOut _ _ _ _ (pp1_st6_nso_cdX m)
    | with_reducible exact hForRange_noStoreOut _ _ _ _ (pp1_st6_nso_roleX m)
    | with_reducible exact hForRange_noStoreOut _ _ _ _ (pp1_st6_nso_wBody m)
    | with_reducible exact hForRange_noStoreOut _ _ _ _ pp1_st6_nso_fillPiW

private lemma pp1_depth_bin_vc (op : MemBinOp) (s c : ℕ) :
    (HExpr.bin op (eV s) (eC c)).depth ≤ 32 := by simp [HExpr.depth]
private lemma pp1_depth_load_vc (s c : ℕ) :
    (eLoad (eAdd (eV s) (eC c))).depth ≤ 32 := by simp [HExpr.depth]

private lemma pp1_st6_slt_a_c {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w)
    {d c : ℕ} (hd : d < 300) : (hAssign d (eC c)).AllSlotsLt (2 ^ w) :=
  packPost1_assign_slt h32 h300 hd (by simp [HExpr.depth]) rfl

private lemma pp1_st6_slt_a_vc {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w)
    {op : MemBinOp} {d s c : ℕ} (hd : d < 300) (hs : 32 ≤ s ∧ s < 300) :
    (hAssign d (HExpr.bin op (eV s) (eC c))).AllSlotsLt (2 ^ w) :=
  packPost1_assign_slt h32 h300 hd (pp1_depth_bin_vc op s c)
    (by simp [packPost1_varsInB, hs])

private lemma pp1_st6_slt_a_lvc {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w)
    {d s c : ℕ} (hd : d < 300) (hs : 32 ≤ s ∧ s < 300) :
    (hAssign d (eLoad (eAdd (eV s) (eC c)))).AllSlotsLt (2 ^ w) :=
  packPost1_assign_slt h32 h300 hd (pp1_depth_load_vc s c)
    (by simp [packPost1_varsInB, hs])

private lemma pp1_st6_slt_for_c {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w)
    {idx bnd hi : ℕ} {body : MemStmt} (hi1 : 32 ≤ idx ∧ idx < 300) (hb : bnd < 300)
    (hB : body.AllSlotsLt (2 ^ w)) :
    (hForRange idx bnd (eC 0) (eC hi) body).AllSlotsLt (2 ^ w) :=
  packPost1_for_slt h32 h300 hi1 hb (by decide) (by simp [HExpr.depth]) rfl rfl hB

private lemma pp1_st6_slt_for_vc {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w)
    {idx bnd loS hi : ℕ} {body : MemStmt} (hi1 : 32 ≤ idx ∧ idx < 300) (hb : bnd < 300)
    (hl : 32 ≤ loS ∧ loS < 300) (hB : body.AllSlotsLt (2 ^ w)) :
    (hForRange idx bnd (eV loS) (eC hi) body).AllSlotsLt (2 ^ w) :=
  packPost1_for_slt h32 h300 hi1 hb (by simp [HExpr.depth]) (by simp [HExpr.depth])
    (by simp [packPost1_varsInB, hl]) rfl hB

private lemma pp1_st6_slt_for_v {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w)
    {idx bnd hiS : ℕ} {body : MemStmt} (hi1 : 32 ≤ idx ∧ idx < 300) (hb : bnd < 300)
    (hh : 32 ≤ hiS ∧ hiS < 300) (hB : body.AllSlotsLt (2 ^ w)) :
    (hForRange idx bnd (eC 0) (eV hiS) body).AllSlotsLt (2 ^ w) :=
  packPost1_for_slt h32 h300 hi1 hb (by decide) (by simp [HExpr.depth])
    rfl (by simp [packPost1_varsInB, hh]) hB

private lemma pp1_st6_slt_if_v {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w)
    {s : ℕ} {s1 s2 : MemStmt} (hs : 32 ≤ s ∧ s < 300)
    (h1 : s1.AllSlotsLt (2 ^ w)) (h2 : s2.AllSlotsLt (2 ^ w)) :
    (hIfZero (eV s) s1 s2).AllSlotsLt (2 ^ w) :=
  packPost1_if_slt h32 h300 (by simp [HExpr.depth]) (by simp [packPost1_varsInB, hs]) h1 h2

private lemma pp1_st6_slt_cd {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w) (m : ℕ) :
    (packSt6BuildCD m).AllSlotsLt (2 ^ w) := by
  dsimp only [packSt6BuildCD, packSt6CDX, packSt6CDOutU, packSt6CDOutH, packSt6CDInH,
    packSt6CDInU, packSt6Dot, packSt6DotBody, packSt6SetEntry, packSt6Emit2, mSeqList]
  repeat' first
    | with_reducible apply packPost1_seq_slt
    | with_reducible exact packPost1_nop_slt
    | (with_reducible apply pp1_st6_slt_a_c h32 h300); decide
    | (with_reducible apply pp1_st6_slt_a_vc h32 h300) <;> decide
    | (with_reducible apply pp1_st6_slt_a_lvc h32 h300) <;> decide
    | (with_reducible apply packPost1_assign_slt h32 h300) <;> decide
    | (with_reducible apply packPost1_store_slt h32 h300) <;> decide
    | (with_reducible apply pp1_st6_slt_if_v h32 h300); decide
    | (with_reducible apply pp1_st6_slt_for_c h32 h300); decide; decide
    | (with_reducible apply pp1_st6_slt_for_v h32 h300); decide; decide; decide

private lemma pp1_st6_slt_role {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w) (m : ℕ) :
    (packSt6FillRoleTbl m).AllSlotsLt (2 ^ w) := by
  dsimp only [packSt6FillRoleTbl, packSt6RoleX, packSt6RoleH, packSt6RoleJ, packSt6RoleQ,
    packSt6PosHost, packSt6PosHostThinT, packSt6Dot, packSt6DotBody, packSt6SetEntry,
    packSt6ExtractTag, packSt6MkBase, packSt6Emit2, mSeqList]
  repeat' first
    | with_reducible apply packPost1_seq_slt
    | (with_reducible apply pp1_st6_slt_a_c h32 h300); decide
    | (with_reducible apply pp1_st6_slt_a_vc h32 h300) <;> decide
    | (with_reducible apply pp1_st6_slt_a_lvc h32 h300) <;> decide
    | (with_reducible apply packPost1_assign_slt h32 h300) <;> decide
    | (with_reducible apply packPost1_store_slt h32 h300) <;> decide
    | (with_reducible apply pp1_st6_slt_if_v h32 h300); decide
    | (with_reducible apply pp1_st6_slt_for_c h32 h300); decide; decide
    | (with_reducible apply pp1_st6_slt_for_v h32 h300); decide; decide; decide

private lemma pp1_st6_slt_gBody {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w) (m : ℕ) :
    (packSt6GBody m).AllSlotsLt (2 ^ w) := by
  dsimp only [packSt6GBody, packSt6EmitCh, packSt6EmitThick, packSt6EmitThickU, packSt6EmitThickS,
    packSt6EmitThin, packSt6EmitThinH, packSt6EmitThinPrep, packSt6EmitThinU,
    packSt6EmitRole, packSt6EmitRoleT, packSt6Dot, packSt6DotBody, packSt6SetEntry,
    packSt6ExtractTag, packSt6Emit1, mSeqList]
  repeat' first
    | with_reducible apply packPost1_seq_slt
    | with_reducible exact packPost1_nop_slt
    | (with_reducible apply pp1_st6_slt_a_c h32 h300); decide
    | (with_reducible apply pp1_st6_slt_a_vc h32 h300) <;> decide
    | (with_reducible apply pp1_st6_slt_a_lvc h32 h300) <;> decide
    | (with_reducible apply packPost1_assign_slt h32 h300) <;> decide
    | (with_reducible apply packPost1_store_slt h32 h300) <;> decide
    | (with_reducible apply pp1_st6_slt_if_v h32 h300); decide
    | (with_reducible apply pp1_st6_slt_for_c h32 h300); decide; decide
    | (with_reducible apply pp1_st6_slt_for_v h32 h300); decide; decide; decide

private lemma pp1_st6_slt_wBody {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w) (m : ℕ) :
    (packSt6WBody m).AllSlotsLt (2 ^ w) := by
  have hG := pp1_st6_slt_gBody h32 h300 m
  dsimp only [packSt6WBody, packSt6BuildCand, packSt6BuildRawCand, packSt6CandNbr,
    packSt6CandIn2, packSt6DedupI, packSt6DedupJ, packSt6JBody, packSt6BuildRK,
    packSt6RKCI, packSt6RKHJ, packSt6RKQ, packSt6SetEntry, packSt6MkBase,
    packSt6Emit1, packSt6Emit3, mSeqList]
  repeat' first
    | with_reducible apply packPost1_seq_slt
    | with_reducible exact packPost1_nop_slt
    | with_reducible exact hG
    | (with_reducible apply pp1_st6_slt_a_c h32 h300); decide
    | (with_reducible apply pp1_st6_slt_a_vc h32 h300) <;> decide
    | (with_reducible apply pp1_st6_slt_a_lvc h32 h300) <;> decide
    | (with_reducible apply packPost1_assign_slt h32 h300) <;> decide
    | (with_reducible apply packPost1_store_slt h32 h300) <;> decide
    | (with_reducible apply pp1_st6_slt_if_v h32 h300); decide
    | (with_reducible apply pp1_st6_slt_for_c h32 h300); decide; decide
    | (with_reducible apply pp1_st6_slt_for_vc h32 h300); decide; decide; decide
    | (with_reducible apply pp1_st6_slt_for_v h32 h300); decide; decide; decide

lemma hBuildPackSt6Params_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w) (m : ℕ) :
    (hBuildPackSt6Params m).AllSlotsLt (2 ^ w) := by
  have hCD := pp1_st6_slt_cd h32 h300 m
  have hR := pp1_st6_slt_role h32 h300 m
  have hW := pp1_st6_slt_wBody h32 h300 m
  dsimp only [hBuildPackSt6Params, packSt6Zero, packSt6InitA, packSt6InitB, packSt6InitC,
    packSt6FillPi, packSt6FillPiW, packSt6FillPiI, mSeqList]
  repeat' first
    | with_reducible apply packPost1_seq_slt
    | with_reducible exact hCD
    | with_reducible exact hR
    | with_reducible exact hW
    | (with_reducible apply pp1_st6_slt_a_c h32 h300); decide
    | (with_reducible apply pp1_st6_slt_a_vc h32 h300) <;> decide
    | (with_reducible apply pp1_st6_slt_a_lvc h32 h300) <;> decide
    | (with_reducible apply packPost1_assign_slt h32 h300) <;> decide
    | (with_reducible apply packPost1_store_slt h32 h300) <;> decide
    | (with_reducible apply pp1_st6_slt_if_v h32 h300); decide
    | (with_reducible apply pp1_st6_slt_for_v h32 h300); decide; decide; decide

private lemma pp1_st6_mc_a_vc {Bnd d s c : ℕ} {op : MemBinOp} (hc : c < Bnd) :
    (hAssign d (HExpr.bin op (eV s) (eC c))).maxConst < Bnd := by
  rw [hAssign_maxConst]; simp only [HExpr.maxConst]; omega

private lemma pp1_st6_mc_a_c {Bnd d c : ℕ} (hc : c < Bnd) :
    (hAssign d (eC c)).maxConst < Bnd := by
  rw [hAssign_maxConst]; exact hc

private lemma pp1_st6_mc_cd {Bnd : ℕ} (m : ℕ) (hJ : lanePackJ (2 ^ m) < Bnd) :
    (packSt6BuildCD m).maxConst < Bnd := by
  obtain ⟨h12, hd, h4d, _, _, hPB, _, _⟩ := pp1_st6_J_bounds m
  have hm2 : m + 2 < Bnd := by unfold lanePackBits at hPB; omega
  have h6 : 6 < Bnd := by omega
  have h1 : 1 < Bnd := by omega
  have h0 : 0 < Bnd := by omega
  dsimp only [packSt6BuildCD, packSt6CDX, packSt6CDOutU, packSt6CDOutH, packSt6CDInH,
    packSt6CDInU, packSt6Dot, packSt6DotBody, packSt6SetEntry, packSt6Emit2, mSeqList]
  repeat' first
    | with_reducible apply packPost1_seq_mc
    | with_reducible exact packPost1_nop_mc h0
    | (with_reducible apply packPost1_assign_mc h6); decide
    | (with_reducible apply packPost1_store_mc h6) <;> decide
    | (with_reducible apply pp1_st6_mc_a_vc); omega
    | (with_reducible apply packPost1_if_mc h6); decide
    | (with_reducible apply packPost1_for_mc_lt h1); exact h0; (simp only [HExpr.maxConst]; omega)

private lemma pp1_st6_mc_role {Bnd : ℕ} (m : ℕ) (hJ : lanePackJ (2 ^ m) < Bnd) :
    (packSt6FillRoleTbl m).maxConst < Bnd := by
  obtain ⟨h12, hd, h4d, hQ, _, hPB, hLog, _⟩ := pp1_st6_J_bounds m
  have hm22 : 2 * m + 2 < Bnd := by unfold lanePackBits at hPB; omega
  have h6 : 6 < Bnd := by omega
  have h1 : 1 < Bnd := by omega
  have h0 : 0 < Bnd := by omega
  dsimp only [packSt6FillRoleTbl, packSt6RoleX, packSt6RoleH, packSt6RoleJ, packSt6RoleQ,
    packSt6PosHost, packSt6PosHostThinT, packSt6Dot, packSt6DotBody, packSt6SetEntry,
    packSt6ExtractTag, packSt6MkBase, packSt6Emit2, mSeqList]
  repeat' first
    | with_reducible apply packPost1_seq_mc
    | (with_reducible apply packPost1_assign_mc h6); decide
    | (with_reducible apply packPost1_store_mc h6) <;> decide
    | (with_reducible apply pp1_st6_mc_a_vc); omega
    | (with_reducible apply packPost1_if_mc h6); decide
    | (with_reducible apply packPost1_for_mc_lt h1); exact h0; (simp only [HExpr.maxConst]; omega)

private lemma pp1_st6_mc_gBody {Bnd : ℕ} (m : ℕ) (hJ : lanePackJ (2 ^ m) < Bnd) :
    (packSt6GBody m).maxConst < Bnd := by
  obtain ⟨h12, hd, h4d, hQ, _, hPB, _, _⟩ := pp1_st6_J_bounds m
  have hm22 : 2 * m + 2 < Bnd := by unfold lanePackBits at hPB; omega
  have h6 : 6 < Bnd := by omega
  have h1 : 1 < Bnd := by omega
  have h0 : 0 < Bnd := by omega
  dsimp only [packSt6GBody, packSt6EmitCh, packSt6EmitThick, packSt6EmitThickU, packSt6EmitThickS,
    packSt6EmitThin, packSt6EmitThinH, packSt6EmitThinPrep, packSt6EmitThinU,
    packSt6EmitRole, packSt6EmitRoleT, packSt6Dot, packSt6DotBody, packSt6SetEntry,
    packSt6ExtractTag, packSt6Emit1, mSeqList]
  repeat' first
    | with_reducible apply packPost1_seq_mc
    | with_reducible exact packPost1_nop_mc h0
    | (with_reducible apply packPost1_assign_mc h6); decide
    | (with_reducible apply packPost1_store_mc h6) <;> decide
    | (with_reducible apply pp1_st6_mc_a_vc); omega
    | (with_reducible apply packPost1_if_mc h6); decide
    | (with_reducible apply packPost1_for_mc_lt h1); exact h0; (simp only [HExpr.maxConst]; omega)

private lemma pp1_st6_mc_wBody {Bnd : ℕ} (m : ℕ) (hJ : lanePackJ (2 ^ m) < Bnd) :
    (packSt6WBody m).maxConst < Bnd := by
  obtain ⟨h12, hd, _, hQ, hNC, hPB, hLog, _⟩ := pp1_st6_J_bounds m
  have hNC' : packSt6NCand m < Bnd := lt_trans hNC hJ
  have hm : m < Bnd := by unfold lanePackBits at hPB; omega
  have h6 : 6 < Bnd := by omega
  have h1 : 1 < Bnd := by omega
  have h0 : 0 < Bnd := by omega
  have hG := pp1_st6_mc_gBody m hJ
  dsimp only [packSt6WBody, packSt6BuildCand, packSt6BuildRawCand, packSt6CandNbr,
    packSt6CandIn2, packSt6DedupI, packSt6DedupJ, packSt6JBody, packSt6BuildRK,
    packSt6RKCI, packSt6RKHJ, packSt6RKQ, packSt6SetEntry, packSt6MkBase,
    packSt6Emit1, packSt6Emit3, mSeqList]
  repeat' first
    | with_reducible apply packPost1_seq_mc
    | with_reducible exact packPost1_nop_mc h0
    | with_reducible exact hG
    | (with_reducible apply packPost1_assign_mc h6); decide
    | (with_reducible apply packPost1_store_mc h6) <;> decide
    | (with_reducible apply pp1_st6_mc_a_vc); omega
    | (with_reducible apply packPost1_if_mc h6); decide
    | (with_reducible apply packPost1_for_mc_lt h1); exact h0; (simp only [HExpr.maxConst]; omega)

lemma hBuildPackSt6Params_maxConst {Bnd : ℕ} (m : ℕ) (hJ : lanePackJ (2 ^ m) < Bnd) :
    (hBuildPackSt6Params m).maxConst < Bnd := by
  obtain ⟨h12, _, _, hQ, hNC, hPB, hLog, _⟩ := pp1_st6_J_bounds m
  have hNC' : packSt6NCand m < Bnd := lt_trans hNC hJ
  have hm : m < Bnd := by unfold lanePackBits at hPB; omega
  have h6 : 6 < Bnd := by omega
  have h1 : 1 < Bnd := by omega
  have h0 : 0 < Bnd := by omega
  have hCD := pp1_st6_mc_cd m hJ
  have hR := pp1_st6_mc_role m hJ
  have hW := pp1_st6_mc_wBody m hJ
  dsimp only [hBuildPackSt6Params, packSt6Zero, packSt6InitA, packSt6InitB, packSt6InitC,
    packSt6FillPi, packSt6FillPiW, packSt6FillPiI, mSeqList]
  repeat' first
    | with_reducible apply packPost1_seq_mc
    | with_reducible exact hCD
    | with_reducible exact hR
    | with_reducible exact hW
    | (with_reducible apply packPost1_assign_mc h6); decide
    | (with_reducible apply packPost1_store_mc h6) <;> decide
    | (with_reducible apply pp1_st6_mc_a_c); omega
    | (with_reducible apply pp1_st6_mc_a_vc); omega
    | (with_reducible apply packPost1_if_mc h6); decide
    | (with_reducible apply packPost1_for_mc_lt h1); exact h0; (simp only [HExpr.maxConst]; omega)

namespace PackPost1Aux

/-! ### §4: Compact `pp1_Runs` Combinators and Static/Memory Context for `St6` -/

lemma pp1_tag_val (m : ℕ) (i : Fin (lanePackJ (2 ^ m))) :
    vecToNat (canonTagEquiv m i) = i.val := by
  rw [← canonTagEquiv_symm_val, Equiv.symm_apply_apply]

lemma pp1_dot_vec_zero_iff {k : ℕ} (a b : Fin k → ZMod 2) :
    LanePackSetup.dot a b = 0 ↔ pp1_parity k (vecToNat a &&& vecToNat b) = 0 := by
  rw [← pp1_dot_zero_iff, natToVec_vecToNat, natToVec_vecToNat]

lemma pp1_dot_vec_one_iff {k : ℕ} (a b : Fin k → ZMod 2) :
    LanePackSetup.dot a b = 1 ↔ pp1_parity k (vecToNat a &&& vecToNat b) ≠ 0 := by
  rw [← pp1_dot_one_iff, natToVec_vecToNat, natToVec_vecToNat]

lemma pp1_runs_mono {w R A u : ℕ} {Dc : ℕ → ℕ} {s : MemStmt}
    {cl1 cl2 : List ℕ} {c1 c2 : ℕ} {wm : ℕ → ℕ} {P Q : (ℕ → ℕ) → Prop}
    (h : pp1_Runs w R A u Dc s cl1 c1 wm P)
    (hcl : ∀ x ∈ cl1, x ∈ cl2) (hc : c1 ≤ c2)
    (hPQ : ∀ w', P w' → (∀ x, 32 ≤ x → x ∉ cl1 → w' x = wm x) → Q w') :
    pp1_Runs w R A u Dc s cl2 c2 wm Q := fun om rem hrem => by
  obtain ⟨w', r', e, hr, hm, hP, hf⟩ := h om rem (le_trans hc hrem)
  exact ⟨w', r', e, packPost1_rem_mono hr hc, hm, hPQ w' hP hf,
    fun x hx hn => hf x hx (fun hm' => hn (hcl x hm'))⟩

lemma pp1_runs_le {w R A u : ℕ} {Dc : ℕ → ℕ} {s : MemStmt}
    {cl : List ℕ} {c1 c2 : ℕ} {wm : ℕ → ℕ} {P : (ℕ → ℕ) → Prop}
    (h : pp1_Runs w R A u Dc s cl c1 wm P) (hc : c1 ≤ c2) :
    pp1_Runs w R A u Dc s cl c2 wm P :=
  pp1_runs_mono h (fun _ hx => hx) hc (fun _ hp _ => hp)

lemma pp1_runs_nop {w R A u : ℕ} {Dc : ℕ → ℕ} {cl : List ℕ} {wm : ℕ → ℕ}
    {Q : (ℕ → ℕ) → Prop} (hwm : ∀ a, wm a < 2 ^ w) (hQ : Q wm) :
    pp1_Runs w R A u Dc .nop cl 0 wm Q := fun om rem _ =>
  ⟨wm, rem, by rw [evalMemStmt], Nat.sub_le _ _, hwm, hQ, fun _ _ _ => rfl⟩

lemma pp1_runs_seq {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {s1 s2 : MemStmt} {cl1 cl : List ℕ} {c1 c2 : ℕ} {wm : ℕ → ℕ} {P Q : (ℕ → ℕ) → Prop}
    (hwm : ∀ a, wm a < 2 ^ w) (hsub : ∀ x ∈ cl1, x ∈ cl)
    (h1 : pp1_Runs w R A u Dc s1 cl1 c1 wm P)
    (h2 : ∀ w1, (∀ a, w1 a < 2 ^ w) → P w1 → (∀ x, 32 ≤ x → x ∉ cl1 → w1 x = wm x) →
      pp1_Runs w R A u Dc s2 cl c2 w1 Q) :
    pp1_Runs w R A u Dc (.seq s1 s2) cl (c1 + c2) wm Q := fun om rem hrem => by
  obtain ⟨w1, r1, e1, hr1, hm1, hP1, hf1⟩ := h1 om rem (le_trans (Nat.le_add_right _ _) hrem)
  obtain ⟨w2, r2, e2, hr2, hm2, hQ2, hf2⟩ :=
    h2 w1 hm1 hP1 hf1 om r1 (packPost1_rem_step hrem hr1)
  exact ⟨w2, r2, hMemStmt_seq_eq (le_trans (by decide) hw) hwm e1 e2,
    packPost1_rem_trans hr1 hr2, hm2, hQ2,
    fun x hx hn => (hf2 x hx hn).trans (hf1 x hx (fun hm => hn (hsub x hm)))⟩

lemma pp1_runs_if_v {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {condS : ℕ} {sT sE : MemStmt} {cl : List ℕ} {cB val : ℕ} {wm : ℕ → ℕ}
    {Q : (ℕ → ℕ) → Prop}
    (hcondS : 32 ≤ condS ∧ condS < 300) (hwm : ∀ a, wm a < 2 ^ w) (hval : wm condS = val)
    (hT : val = 0 → ∀ w1, (∀ a, w1 a < 2 ^ w) → (∀ x, 32 ≤ x → w1 x = wm x) →
      pp1_Runs w R A u Dc sT cl cB w1 Q)
    (hE : val ≠ 0 → ∀ w1, (∀ a, w1 a < 2 ^ w) → (∀ x, 32 ≤ x → w1 x = wm x) →
      pp1_Runs w R A u Dc sE cl cB w1 Q) :
    pp1_Runs w R A u Dc (hIfZero (eV condS) sT sE) cl (50 + cB) wm Q := fun om rem hrem => by
  obtain ⟨w1, r1, e1, hr1, hm1, hf1⟩ := packPost1_if_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw condS sT sE rem hcondS hwm hval (le_trans (Nat.le_add_right _ _) hrem)
  have hr1' : cB ≤ r1 := packPost1_rem_step hrem hr1
  by_cases hv : val = 0
  · rw [if_pos hv] at e1
    obtain ⟨w2, r2, e2, hr2, hm2, hQ2, hf2⟩ := hT hv w1 hm1 hf1 om r1 hr1'
    exact ⟨w2, r2, e1.trans e2, packPost1_rem_trans hr1 hr2, hm2, hQ2,
      fun x hx hn => (hf2 x hx hn).trans (hf1 x hx)⟩
  · rw [if_neg hv] at e1
    obtain ⟨w2, r2, e2, hr2, hm2, hQ2, hf2⟩ := hE hv w1 hm1 hf1 om r1 hr1'
    exact ⟨w2, r2, e1.trans e2, packPost1_rem_trans hr1 hr2, hm2, hQ2,
      fun x hx hn => (hf2 x hx hn).trans (hf1 x hx)⟩

/-- Budget-accumulator wrapper for `pp1_Runs` (eliminates cost metavariables in `seq` chains). -/
def pp1_RB (w R A u : ℕ) (Dc : ℕ → ℕ) (s : MemStmt)
    (cl : List ℕ) (B acc : ℕ) (wm : ℕ → ℕ) (Q : (ℕ → ℕ) → Prop) : Prop :=
  acc ≤ B ∧ pp1_Runs w R A u Dc s cl (B - acc) wm Q

lemma pp1_rb_start {w R A u : ℕ} {Dc : ℕ → ℕ} {s : MemStmt}
    {cl : List ℕ} {B : ℕ} {wm : ℕ → ℕ} {Q : (ℕ → ℕ) → Prop}
    (h : pp1_RB w R A u Dc s cl B 0 wm Q) : pp1_Runs w R A u Dc s cl B wm Q := by
  simpa using h.2

lemma pp1_rb_end {w R A u : ℕ} {Dc : ℕ → ℕ} {s : MemStmt}
    {cl1 cl : List ℕ} {B acc c : ℕ} {wm : ℕ → ℕ} {P Q : (ℕ → ℕ) → Prop}
    (h : pp1_Runs w R A u Dc s cl1 c wm P)
    (hcl : ∀ x ∈ cl1, x ∈ cl) (hc : acc + c ≤ B)
    (hPQ : ∀ w', P w' → (∀ x, 32 ≤ x → x ∉ cl1 → w' x = wm x) → Q w') :
    pp1_RB w R A u Dc s cl B acc wm Q :=
  ⟨by omega, pp1_runs_mono h hcl (by omega) hPQ⟩

lemma pp1_rb_seq {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {s1 s2 : MemStmt} {cl1 cl : List ℕ} {B acc c1 : ℕ} {wm : ℕ → ℕ} {P Q : (ℕ → ℕ) → Prop}
    (hwm : ∀ a, wm a < 2 ^ w) (hsub : ∀ x ∈ cl1, x ∈ cl)
    (h1 : pp1_Runs w R A u Dc s1 cl1 c1 wm P)
    (h2 : ∀ w1, (∀ a, w1 a < 2 ^ w) → P w1 → (∀ x, 32 ≤ x → x ∉ cl1 → w1 x = wm x) →
      pp1_RB w R A u Dc s2 cl B (acc + c1) w1 Q) :
    pp1_RB w R A u Dc (.seq s1 s2) cl B acc wm Q := by
  obtain ⟨w0, _, _, _, hm0, hP0, hf0⟩ := h1 (fun _ => 0) c1 le_rfl
  have hle : acc + c1 ≤ B := (h2 w0 hm0 hP0 hf0).1
  exact ⟨by omega, pp1_runs_le (pp1_runs_seq hw hwm hsub h1
    (fun w1 hm1 hP1 hf1 => (h2 w1 hm1 hP1 hf1).2)) (by omega)⟩

lemma pp1_rb_if {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {condS : ℕ} {sT sE : MemStmt} {cl : List ℕ} {B acc val : ℕ} {wm : ℕ → ℕ}
    {Q : (ℕ → ℕ) → Prop}
    (hcondS : 32 ≤ condS ∧ condS < 300) (hwm : ∀ a, wm a < 2 ^ w) (hval : wm condS = val)
    (hT : val = 0 → ∀ w1, (∀ a, w1 a < 2 ^ w) → (∀ x, 32 ≤ x → w1 x = wm x) →
      pp1_RB w R A u Dc sT cl B (acc + 50) w1 Q)
    (hE : val ≠ 0 → ∀ w1, (∀ a, w1 a < 2 ^ w) → (∀ x, 32 ≤ x → w1 x = wm x) →
      pp1_RB w R A u Dc sE cl B (acc + 50) w1 Q) :
    pp1_RB w R A u Dc (hIfZero (eV condS) sT sE) cl B acc wm Q := by
  obtain ⟨w0, _, _, _, hm0, hf0⟩ := packPost1_if_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := fun _ => 0) hw condS sT sE 50 hcondS hwm hval le_rfl
  have hle : acc + 50 ≤ B := by
    by_cases hv : val = 0
    · exact (hT hv w0 hm0 hf0).1
    · exact (hE hv w0 hm0 hf0).1
  exact ⟨by omega, pp1_runs_le (pp1_runs_if_v hw hcondS hwm hval
    (fun hv w1 hm1 hf1 => (hT hv w1 hm1 hf1).2)
    (fun hv w1 hm1 hf1 => (hE hv w1 hm1 hf1).2)) (by omega)⟩

lemma pp1_ra {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {s1 s2 : MemStmt} {dst B acc c1 val : ℕ} {cl : List ℕ} {wm : ℕ → ℕ} {Q : (ℕ → ℕ) → Prop}
    (hwm : ∀ a, wm a < 2 ^ w) (hd : dst ∈ cl)
    (h1 : ∀ (om : ℕ → ℕ) (rem : ℕ), c1 ≤ rem → ∃ w1 r1,
      evalMemStmt w R A u Dc s1 wm om rem = some (w1, om, r1) ∧
      rem - c1 ≤ r1 ∧ (∀ a, w1 a < 2 ^ w) ∧ w1 dst = val ∧
      (∀ x, 32 ≤ x → x ≠ dst → w1 x = wm x))
    (h2 : ∀ w1, (∀ a, w1 a < 2 ^ w) → w1 dst = val →
      (∀ x, 32 ≤ x → x ≠ dst → w1 x = wm x) →
      pp1_RB w R A u Dc s2 cl B (acc + c1) w1 Q) :
    pp1_RB w R A u Dc (.seq s1 s2) cl B acc wm Q :=
  pp1_rb_seq hw hwm (fun _ hx => (List.mem_singleton.mp hx) ▸ hd) (pp1_runs_1 h1)
    fun w1 hm1 hv1 hf1 => h2 w1 hm1 hv1 (fun x hx hne => hf1 x hx (by simp [hne]))

lemma pp1_rl {w R A u : ℕ} {Dc : ℕ → ℕ}
    {s : MemStmt} {dst B acc c val : ℕ} {cl : List ℕ} {wm : ℕ → ℕ} {Q : (ℕ → ℕ) → Prop}
    (hd : dst ∈ cl)
    (h1 : ∀ (om : ℕ → ℕ) (rem : ℕ), c ≤ rem → ∃ w1 r1,
      evalMemStmt w R A u Dc s wm om rem = some (w1, om, r1) ∧
      rem - c ≤ r1 ∧ (∀ a, w1 a < 2 ^ w) ∧ w1 dst = val ∧
      (∀ x, 32 ≤ x → x ≠ dst → w1 x = wm x))
    (hc : acc + c ≤ B)
    (hQ : ∀ w1, w1 dst = val → (∀ x, 32 ≤ x → x ≠ dst → w1 x = wm x) → Q w1) :
    pp1_RB w R A u Dc s cl B acc wm Q :=
  pp1_rb_end (pp1_runs_1 h1) (fun _ hx => (List.mem_singleton.mp hx) ▸ hd) hc
    fun w1 hv1 hf1 => hQ w1 hv1 (fun x hx hne => hf1 x hx (by simp [hne]))

lemma pp1_emits_le {w R A u : ℕ} {Dc : ℕ → ℕ} {s : MemStmt}
    {curS : ℕ} {cl : List ℕ} {c1 c2 : ℕ} {wm : ℕ → ℕ} {p0 : ℕ} {xs : List ℕ}
    (h : pp1_Emits w R A u Dc s curS cl c1 wm p0 xs) (hc : c1 ≤ c2) :
    pp1_Emits w R A u Dc s curS cl c2 wm p0 xs :=
  pp1_emits_mono h (fun _ hx => hx) hc rfl

/-- Budget-accumulator wrapper for `pp1_Emits` (eliminates cost metavariables in `seq` chains). -/
def pp1_EB (w R A u : ℕ) (Dc : ℕ → ℕ) (s : MemStmt)
    (curS : ℕ) (cl : List ℕ) (B acc : ℕ) (wm : ℕ → ℕ) (p0 : ℕ) (xs : List ℕ) : Prop :=
  acc ≤ B ∧ pp1_Emits w R A u Dc s curS cl (B - acc) wm p0 xs

lemma pp1_eb_start {w R A u : ℕ} {Dc : ℕ → ℕ} {s : MemStmt}
    {curS : ℕ} {cl : List ℕ} {B p0 : ℕ} {wm : ℕ → ℕ} {xs : List ℕ}
    (h : pp1_EB w R A u Dc s curS cl B 0 wm p0 xs) :
    pp1_Emits w R A u Dc s curS cl B wm p0 xs := by
  simpa using h.2

lemma pp1_eb_end {w R A u : ℕ} {Dc : ℕ → ℕ} {s : MemStmt}
    {curS : ℕ} {cl1 cl : List ℕ} {B acc c p0 : ℕ} {wm : ℕ → ℕ} {xs ys : List ℕ}
    (h : pp1_Emits w R A u Dc s curS cl1 c wm p0 xs)
    (hcl : ∀ x ∈ cl1, x ∈ cl) (hc : acc + c ≤ B) (hxy : xs = ys) :
    pp1_EB w R A u Dc s curS cl B acc wm p0 ys :=
  ⟨by omega, pp1_emits_mono h hcl (by omega) hxy⟩

lemma pp1_eb_run {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {s1 s2 : MemStmt} {curS : ℕ} {cl1 cl : List ℕ} {B acc c1 p0 : ℕ} {wm : ℕ → ℕ}
    {xs : List ℕ} {P : (ℕ → ℕ) → Prop}
    (hwm : ∀ a, wm a < 2 ^ w) (hsub : ∀ x ∈ cl1, x ∈ cl)
    (h1 : pp1_Runs w R A u Dc s1 cl1 c1 wm P)
    (h2 : ∀ w1, (∀ a, w1 a < 2 ^ w) → P w1 → (∀ x, 32 ≤ x → x ∉ cl1 → w1 x = wm x) →
      pp1_EB w R A u Dc s2 curS cl B (acc + c1) w1 p0 xs) :
    pp1_EB w R A u Dc (.seq s1 s2) curS cl B acc wm p0 xs := by
  obtain ⟨w0, _, _, _, hm0, hP0, hf0⟩ := h1 (fun _ => 0) c1 le_rfl
  have hle : acc + c1 ≤ B := (h2 w0 hm0 hP0 hf0).1
  exact ⟨by omega, pp1_emits_le (pp1_runs_emit hw hwm hsub h1
    (fun w1 hm1 hP1 hf1 => (h2 w1 hm1 hP1 hf1).2)) (by omega)⟩

lemma pp1_ea {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {s1 s2 : MemStmt} {curS dst B acc c1 val p0 : ℕ} {cl : List ℕ} {wm : ℕ → ℕ} {xs : List ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hd : dst ∈ cl)
    (h1 : ∀ (om : ℕ → ℕ) (rem : ℕ), c1 ≤ rem → ∃ w1 r1,
      evalMemStmt w R A u Dc s1 wm om rem = some (w1, om, r1) ∧
      rem - c1 ≤ r1 ∧ (∀ a, w1 a < 2 ^ w) ∧ w1 dst = val ∧
      (∀ x, 32 ≤ x → x ≠ dst → w1 x = wm x))
    (h2 : ∀ w1, (∀ a, w1 a < 2 ^ w) → w1 dst = val →
      (∀ x, 32 ≤ x → x ≠ dst → w1 x = wm x) →
      pp1_EB w R A u Dc s2 curS cl B (acc + c1) w1 p0 xs) :
    pp1_EB w R A u Dc (.seq s1 s2) curS cl B acc wm p0 xs :=
  pp1_eb_run hw hwm (fun _ hx => (List.mem_singleton.mp hx) ▸ hd) (pp1_runs_1 h1)
    fun w1 hm1 hv1 hf1 => h2 w1 hm1 hv1 (fun x hx hne => hf1 x hx (by simp [hne]))

lemma pp1_eb_seq {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {s1 s2 : MemStmt} {curS : ℕ} {cl1 cl : List ℕ} {B acc c1 p0 : ℕ} {wm : ℕ → ℕ}
    {xs ys : List ℕ} (hcur_lt : curS < 300) (hcl_lt : ∀ x ∈ cl, x < 300)
    (hsub : ∀ x ∈ cl1, x ∈ cl) (hp300 : 300 ≤ p0) (hwm : ∀ a, wm a < 2 ^ w)
    (h1 : pp1_Emits w R A u Dc s1 curS cl1 c1 wm p0 xs)
    (h2 : ∀ w1, (∀ a, w1 a < 2 ^ w) → w1 curS = p0 + xs.length →
      (∀ x, 32 ≤ x → x ≠ curS → x ∉ cl → (x < p0 ∨ p0 + xs.length ≤ x) → w1 x = wm x) →
      pp1_EB w R A u Dc s2 curS cl B (acc + c1) w1 (p0 + xs.length) ys) :
    pp1_EB w R A u Dc (.seq s1 s2) curS cl B acc wm p0 (xs ++ ys) := by
  have h1' := pp1_emits_mono h1 hsub le_rfl rfl
  obtain ⟨w0, _, _, _, hm0, hc0, _, hf0⟩ := h1' (fun _ => 0) c1 le_rfl
  have hle : acc + c1 ≤ B := (h2 w0 hm0 hc0 hf0).1
  exact ⟨by omega, pp1_emits_le (pp1_emits_seq hw hcur_lt hcl_lt hp300 hwm h1'
    (fun w1 hm1 hc1 hf1 => (h2 w1 hm1 hc1 hf1).2)) (by omega)⟩

lemma pp1_eb_if {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {condS curS : ℕ} {sT sE : MemStmt} {cl : List ℕ} {B acc p0 val : ℕ} {wm : ℕ → ℕ}
    {xsT xsE : List ℕ}
    (hcondS : 32 ≤ condS ∧ condS < 300) (hwm : ∀ a, wm a < 2 ^ w) (hval : wm condS = val)
    (hT : val = 0 → ∀ w1, (∀ a, w1 a < 2 ^ w) → (∀ x, 32 ≤ x → w1 x = wm x) →
      pp1_EB w R A u Dc sT curS cl B (acc + 50) w1 p0 xsT)
    (hE : val ≠ 0 → ∀ w1, (∀ a, w1 a < 2 ^ w) → (∀ x, 32 ≤ x → w1 x = wm x) →
      pp1_EB w R A u Dc sE curS cl B (acc + 50) w1 p0 xsE) :
    pp1_EB w R A u Dc (hIfZero (eV condS) sT sE) curS cl B acc wm p0
      (if val = 0 then xsT else xsE) := by
  obtain ⟨w0, _, _, _, hm0, hf0⟩ := packPost1_if_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := fun _ => 0) hw condS sT sE 50 hcondS hwm hval le_rfl
  have hle : acc + 50 ≤ B := by
    by_cases hv : val = 0
    · exact (hT hv w0 hm0 hf0).1
    · exact (hE hv w0 hm0 hf0).1
  exact ⟨by omega, pp1_emits_le (pp1_emits_if_v hw hcondS hwm hval
    (fun hv w1 hm1 hf1 => (hT hv w1 hm1 hf1).2)
    (fun hv w1 hm1 hf1 => (hE hv w1 hm1 hf1).2)) (by omega)⟩

/-- Static (`wm`-independent) parameters and bounds for the `0 < cf.nX` branch of `St6`. -/
structure pp1_St6Ctx (w : ℕ) where
  cf : CanonCfg
  m : ℕ
  L'' : ℕ
  hd : cf.G.d = 2 ^ m
  hL : cf.G.L = lanePackBits m + L''
  ℓ : Bool
  graphP : ℕ
  colP : ℕ
  phiP : ℕ
  hp0 : ℕ
  hw : 9 ≤ w
  hnX : 0 < cf.nX
  h300_g : 300 ≤ graphP
  hg_end : graphP + 6 * (cf.nX * cf.G.d) ≤ hp0
  h300_c : 300 ≤ colP
  hc_end : colP + cf.nX ≤ hp0
  h300_p : 300 ≤ phiP
  hp_end : phiP + cf.nX ≤ hp0
  hEnd_w : hp0 + packSt6HeapSz m cf.nX L'' < 2 ^ w

noncomputable abbrev pp1_St6Ctx.P {w : ℕ} (C : pp1_St6Ctx w) : LanePackSetup C.cf.G :=
  canonPackSetup C.cf.G C.hd C.hL C.cf.eX
abbrev pp1_St6Ctx.nX {w : ℕ} (C : pp1_St6Ctx w) : ℕ := C.cf.nX
abbrev pp1_St6Ctx.d {w : ℕ} (C : pp1_St6Ctx w) : ℕ := 2 ^ C.m
abbrev pp1_St6Ctx.J {w : ℕ} (C : pp1_St6Ctx w) : ℕ := lanePackJ (2 ^ C.m)
abbrev pp1_St6Ctx.Q {w : ℕ} (C : pp1_St6Ctx w) : ℕ := lanePackQ (2 ^ C.m)
abbrev pp1_St6Ctx.K {w : ℕ} (C : pp1_St6Ctx w) : ℕ := lanePackBigK (2 ^ C.m)
abbrev pp1_St6Ctx.G2 {w : ℕ} (C : pp1_St6Ctx w) : ℕ := 2 ^ C.L''
abbrev pp1_St6Ctx.NC {w : ℕ} (C : pp1_St6Ctx w) : ℕ := packSt6NCand C.m
abbrev pp1_St6Ctx.maxCh {w : ℕ} (C : pp1_St6Ctx w) : ℕ := packSt6MaxCh C.m
def pp1_St6Ctx.numW {w : ℕ} (C : pp1_St6Ctx w) : ℕ := C.nX * C.J * C.G2
def pp1_St6Ctx.numPos {w : ℕ} (C : pp1_St6Ctx w) : ℕ := C.nX * 2 ^ C.cf.G.L
def pp1_St6Ctx.dQ {w : ℕ} (C : pp1_St6Ctx w) : ℕ := C.d * C.Q
def pp1_St6Ctx.dJ {w : ℕ} (C : pp1_St6Ctx w) : ℕ := C.d * C.J
def pp1_St6Ctx.numG {w : ℕ} (C : pp1_St6Ctx w) : ℕ := C.numW * C.dQ
def pp1_St6Ctx.off2 {w : ℕ} (C : pp1_St6Ctx w) : ℕ := C.numW + C.numPos
def pp1_St6Ctx.numV1 {w : ℕ} (C : pp1_St6Ctx w) : ℕ := C.numW + (C.numPos + C.numG * 2)
def pp1_St6Ctx.chHdrP {w : ℕ} (C : pp1_St6Ctx w) : ℕ := C.hp0 + C.numV1
def pp1_St6Ctx.cdP {w : ℕ} (C : pp1_St6Ctx w) : ℕ := C.chHdrP + 2 * C.numW
def pp1_St6Ctx.rP {w : ℕ} (C : pp1_St6Ctx w) : ℕ := C.cdP + 2 * (C.nX * C.Q)
def pp1_St6Ctx.rawP {w : ℕ} (C : pp1_St6Ctx w) : ℕ :=
  C.rP + 4 * (C.nX * C.d * C.J * C.Q)
def pp1_St6Ctx.dedP {w : ℕ} (C : pp1_St6Ctx w) : ℕ := C.rawP + C.NC
def pp1_St6Ctx.rk4P {w : ℕ} (C : pp1_St6Ctx w) : ℕ := C.dedP + C.NC
def pp1_St6Ctx.rk5P {w : ℕ} (C : pp1_St6Ctx w) : ℕ := C.rk4P + 3 * C.dQ
def pp1_St6Ctx.ch0P {w : ℕ} (C : pp1_St6Ctx w) : ℕ := C.rk5P + 3 * C.dQ
def pp1_St6Ctx.chEnd {w : ℕ} (C : pp1_St6Ctx w) : ℕ := C.ch0P + C.numW * C.maxCh

lemma pp1_St6Ctx.numPos_eq {w : ℕ} (C : pp1_St6Ctx w) : C.numPos = C.numW * C.K := by
  have h1 := C.P.numPos_eq
  rw [canonCfg_numPos C.cf, packNewPos_card C.P C.cf.eX] at h1
  change C.nX * 2 ^ C.cf.G.L = C.K * (C.nX * C.J * C.G2) at h1
  exact h1.trans (Nat.mul_comm _ _)

lemma pp1_St6Ctx.numG_eq {w : ℕ} (C : pp1_St6Ctx w) :
    C.nX * C.cf.G.d * C.J * C.G2 * C.Q = C.numG := by
  dsimp only [pp1_St6Ctx.numG, pp1_St6Ctx.numW, pp1_St6Ctx.dQ]; rw [C.hd]; ring

lemma pp1_St6Ctx.numW_pos {w : ℕ} (C : pp1_St6Ctx w) : 1 ≤ C.numW :=
  Nat.mul_pos (Nat.mul_pos C.hnX (packJ_pos C.P)) (Nat.two_pow_pos C.L'')

lemma pp1_St6Ctx.Q_pos {w : ℕ} (C : pp1_St6Ctx w) : 1 ≤ C.Q := C.P.lanePackQ_pos

lemma pp1_St6Ctx.h300_hp {w : ℕ} (C : pp1_St6Ctx w) : 300 ≤ C.hp0 :=
  le_trans C.h300_c (le_trans (Nat.le_add_right _ _) C.hc_end)

lemma pp1_St6Ctx.chEnd_le {w : ℕ} (C : pp1_St6Ctx w) :
    C.chEnd ≤ C.hp0 + packSt6HeapSz C.m C.nX C.L'' := by
  have hd1 : 1 ≤ C.d := Nat.one_le_two_pow
  have hG1 : 1 ≤ C.G2 := Nat.one_le_two_pow
  have hJ1 : 1 ≤ C.J := packJ_pos C.P
  have hW1 : 1 ≤ C.numW := C.numW_pos
  have hNC_K : C.NC ≤ C.K := (pp1_st6_J_bounds C.m).2.2.2.2.2.2.2
  have hNP : C.numPos = C.numW * C.K := C.numPos_eq
  have hcd : C.nX * C.Q ≤ C.numG := by
    dsimp only [pp1_St6Ctx.numG, pp1_St6Ctx.numW, pp1_St6Ctx.dQ]
    calc C.nX * C.Q = C.nX * 1 * 1 * (1 * C.Q) := by ring
      _ ≤ C.nX * C.J * C.G2 * (C.d * C.Q) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hJ1) hG1)
          (Nat.mul_le_mul_right _ hd1)
  have hr : C.nX * C.d * C.J * C.Q ≤ C.numG := by
    dsimp only [pp1_St6Ctx.numG, pp1_St6Ctx.numW, pp1_St6Ctx.dQ]
    calc C.nX * C.d * C.J * C.Q = C.nX * C.J * 1 * (C.d * C.Q) := by ring
      _ ≤ C.nX * C.J * C.G2 * (C.d * C.Q) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hG1)
  have hnc : C.NC ≤ C.numW * C.K := le_trans hNC_K (Nat.le_mul_of_pos_left _ hW1)
  have hdq : C.dQ ≤ C.numG := Nat.le_mul_of_pos_left _ hW1
  have hmc : C.numW * C.maxCh = C.numW + 2 * (C.numW * C.K) + 2 * C.numG := by
    dsimp only [pp1_St6Ctx.maxCh, packSt6MaxCh, pp1_St6Ctx.numG, pp1_St6Ctx.dQ]; ring
  have hsz : packSt6HeapSz C.m C.nX C.L'' =
      4 * C.numW + 6 * (C.numW * C.K) + 16 * C.numG := by
    dsimp only [packSt6HeapSz, pp1_St6Ctx.numG, pp1_St6Ctx.numW, pp1_St6Ctx.dQ]; ring
  dsimp only [pp1_St6Ctx.chEnd, pp1_St6Ctx.ch0P, pp1_St6Ctx.rk5P, pp1_St6Ctx.rk4P,
    pp1_St6Ctx.dedP, pp1_St6Ctx.rawP, pp1_St6Ctx.rP, pp1_St6Ctx.cdP,
    pp1_St6Ctx.chHdrP, pp1_St6Ctx.numV1]
  omega

lemma pp1_St6Ctx.chEnd_w {w : ℕ} (C : pp1_St6Ctx w) : C.chEnd < 2 ^ w :=
  lt_of_le_of_lt C.chEnd_le C.hEnd_w

lemma pp1_St6Ctx.chain {w : ℕ} (C : pp1_St6Ctx w) :
    300 ≤ C.hp0 ∧ C.hp0 ≤ C.chHdrP ∧ C.chHdrP ≤ C.cdP ∧ C.cdP ≤ C.rP ∧
    C.rP ≤ C.rawP ∧ C.rawP ≤ C.dedP ∧ C.dedP ≤ C.rk4P ∧ C.rk4P ≤ C.rk5P ∧
    C.rk5P ≤ C.ch0P ∧ C.ch0P ≤ C.chEnd ∧ C.chEnd < 2 ^ w :=
  ⟨C.h300_hp, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
    Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
    Nat.le_add_right _ _, Nat.le_add_right _ _, C.chEnd_w⟩

lemma pp1_St6Ctx.hp0_w {w : ℕ} (C : pp1_St6Ctx w) : C.hp0 < 2 ^ w := by
  have := C.chain; omega

lemma pp1_St6Ctx.two_pow_L_w {w : ℕ} (C : pp1_St6Ctx w) : 2 ^ C.cf.G.L < 2 ^ w := by
  have h1 : 2 ^ C.cf.G.L ≤ C.numPos := Nat.le_mul_of_pos_left _ C.hnX
  have h2 : C.numPos ≤ C.chHdrP := by
    dsimp only [pp1_St6Ctx.chHdrP, pp1_St6Ctx.numV1]; omega
  have := C.chain; omega

lemma pp1_St6Ctx.L_lt_w {w : ℕ} (C : pp1_St6Ctx w) : C.cf.G.L < w :=
  (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp C.two_pow_L_w

lemma pp1_St6Ctx.bits_w {w : ℕ} (C : pp1_St6Ctx w) :
    C.L'' < w ∧ lanePackBits C.m < w ∧ 2 * C.m + 2 < w ∧ C.m + 2 < w ∧
    C.m < w ∧ Nat.log 2 C.J < w := by
  have hL := C.L_lt_w; rw [C.hL] at hL
  have hpb : lanePackBits C.m = (C.m + 2) + C.m + Nat.log 2 C.J := rfl
  omega

lemma pp1_St6Ctx.dJ_half {w : ℕ} (C : pp1_St6Ctx w) : C.dJ < 2 ^ (w - 1) := by
  have hpe := packPost1_two_pow_eq C.hw
  have h1 : C.dJ ≤ C.nX * C.d * C.J * C.Q := by
    dsimp only [pp1_St6Ctx.dJ]
    calc C.d * C.J = 1 * C.d * C.J * 1 := by ring
      _ ≤ C.nX * C.d * C.J * C.Q :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ C.hnX)) C.Q_pos
  have h2 : C.rP + 4 * (C.nX * C.d * C.J * C.Q) = C.rawP := rfl
  have := C.chain; omega

lemma pp1_St6Ctx.dQ_half {w : ℕ} (C : pp1_St6Ctx w) : C.dQ < 2 ^ (w - 1) := by
  have hpe := packPost1_two_pow_eq C.hw
  have h2 : C.rk4P + 3 * C.dQ = C.rk5P := rfl
  have := C.chain; omega

lemma pp1_St6Ctx.J_half {w : ℕ} (C : pp1_St6Ctx w) : C.J < 2 ^ (w - 1) :=
  lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos C.m)) C.dJ_half

lemma pp1_St6Ctx.Q_half {w : ℕ} (C : pp1_St6Ctx w) : C.Q < 2 ^ (w - 1) :=
  lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos C.m)) C.dQ_half

lemma pp1_St6Ctx.J_w {w : ℕ} (C : pp1_St6Ctx w) : C.J < 2 ^ w := by
  have := C.J_half; have := packPost1_two_pow_eq C.hw; omega

lemma pp1_St6Ctx.d_w {w : ℕ} (C : pp1_St6Ctx w) : C.d < 2 ^ w :=
  lt_trans (pp1_st6_J_bounds C.m).2.1 C.J_w

lemma pp1_St6Ctx.d4_w {w : ℕ} (C : pp1_St6Ctx w) : 2 ^ (C.m + 2) < 2 ^ w :=
  lt_trans (pp1_st6_J_bounds C.m).2.2.1 C.J_w

lemma pp1_St6Ctx.Q_w {w : ℕ} (C : pp1_St6Ctx w) : C.Q < 2 ^ w :=
  lt_trans (pp1_st6_J_bounds C.m).2.2.2.1 C.J_w

lemma pp1_St6Ctx.NC_w {w : ℕ} (C : pp1_St6Ctx w) : C.NC < 2 ^ w :=
  lt_trans (pp1_st6_J_bounds C.m).2.2.2.2.1 C.J_w

lemma pp1_St6Ctx.m2_w {w : ℕ} (C : pp1_St6Ctx w) : C.m + 2 < 2 ^ w :=
  lt_trans C.bits_w.2.2.2.1 Nat.lt_two_pow_self

lemma pp1_St6Ctx.entry_bounds {w : ℕ} (C : pp1_St6Ctx w) {ix h : ℕ}
    (hix : ix < C.nX) (hh : h < C.d) :
    300 ≤ C.graphP + 6 * (ix * C.d + h) ∧
    C.graphP + 6 * (ix * C.d + h) + 6 ≤ C.hp0 := by
  have hlt := packPost1_mul_add_lt hix hh
  have he := C.hg_end; rw [C.hd] at he
  change C.graphP + 6 * (C.nX * C.d) ≤ C.hp0 at he
  have h3 := C.h300_g; omega

lemma pp1_St6Ctx.col_lt {w : ℕ} (C : pp1_St6Ctx w) {ix : ℕ} (hix : ix < C.nX) :
    C.colP + ix < 2 ^ w := by
  have hc : C.colP + C.nX ≤ C.hp0 := C.hc_end; have := C.hp0_w; omega

lemma pp1_St6Ctx.phi_lt {w : ℕ} (C : pp1_St6Ctx w) {ix : ℕ} (hix : ix < C.nX) :
    C.phiP + ix < 2 ^ w := by
  have hp : C.phiP + C.nX ≤ C.hp0 := C.hp_end; have := C.hp0_w; omega

lemma pp1_St6Ctx.nB_lt {w : ℕ} (C : pp1_St6Ctx w) {ix j : ℕ}
    (hix : ix < C.nX) (hj : j < C.J) : ix * C.J + j < 2 ^ w := by
  have h1 := packPost1_mul_add_lt hix hj
  have h2 : C.nX * C.J ≤ C.numW := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos C.L'')
  have h3 : C.numW ≤ C.chHdrP := by dsimp only [pp1_St6Ctx.chHdrP, pp1_St6Ctx.numV1]; omega
  have := C.chain; omega

def pp1_st6InSlots : List ℕ :=
  [dvCurNX, dvCurL, dvCurNumPos, dvCurGraph, dvColArrPtr, dvPhiArrPtr, dvLayoutL]

def pp1_st6GlobSlots : List ℕ :=
  pp1_st6InSlots ++ [dvP2, dvWorkA, dvWorkB, dvChildV, dvChildBase, dvOpsDst,
    dvCopPtr, dvCopLen, dvChCnt, dvChArrPtr, dvRunPref, dvHidSum, dvOpPtr, dvOpCnt]

structure pp1_St6In {w : ℕ} (C : pp1_St6Ctx w) (wm : ℕ → ℕ) : Prop where
  nx : wm dvCurNX = C.nX
  l : wm dvCurL = C.cf.G.L
  np : wm dvCurNumPos = C.numPos
  gp : wm dvCurGraph = C.graphP
  cp : wm dvColArrPtr = C.colP
  pp : wm dvPhiArrPtr = C.phiP
  lay : wm dvLayoutL = if C.ℓ then 1 else 0
  gt : PackGraphTblMem wm C.graphP C.cf
  pc : PackColorMem wm C.colP C.phiP C.cf C.hd C.hL

lemma pp1_St6In.frame {w : ℕ} {C : pp1_St6Ctx w} {wm wm' : ℕ → ℕ}
    (h : pp1_St6In C wm)
    (hs : ∀ x ∈ pp1_st6InSlots, wm' x = wm x)
    (hh : ∀ x, 300 ≤ x → x < C.hp0 → wm' x = wm x) : pp1_St6In C wm' where
  nx := (hs _ (by decide)).trans h.nx
  l := (hs _ (by decide)).trans h.l
  np := (hs _ (by decide)).trans h.np
  gp := (hs _ (by decide)).trans h.gp
  cp := (hs _ (by decide)).trans h.cp
  pp := (hs _ (by decide)).trans h.pp
  lay := (hs _ (by decide)).trans h.lay
  gt := packGraphTblMem_frame h.gt fun x h1 h2 =>
    hh x (le_trans C.h300_g h1) (lt_of_lt_of_le h2 C.hg_end)
  pc := packColorMem_frame h.pc
    (fun x h1 h2 => hh x (le_trans C.h300_c h1) (lt_of_lt_of_le h2 C.hc_end))
    (fun x h1 h2 => hh x (le_trans C.h300_p h1) (lt_of_lt_of_le h2 C.hp_end))

lemma pp1_St6In.fr_cl {w : ℕ} {C : pp1_St6Ctx w} {wm wm' : ℕ → ℕ} {cl : List ℕ}
    (h : pp1_St6In C wm) (hcl : ∀ x ∈ cl, x < 300 ∧ x ∉ pp1_st6InSlots)
    (hf : ∀ x, 32 ≤ x → x ∉ cl → wm' x = wm x) : pp1_St6In C wm' :=
  h.frame
    (fun x hx => hf x ((by decide : ∀ y ∈ pp1_st6InSlots, 32 ≤ y) x hx)
      (fun hm => (hcl x hm).2 hx))
    (fun x h1 _ => hf x (packPost1_ge32 h1) (fun hm => Nat.not_lt_of_ge h1 (hcl x hm).1))

lemma pp1_St6In.fr1 {w : ℕ} {C : pp1_St6Ctx w} {wm wm' : ℕ → ℕ} {d : ℕ}
    (h : pp1_St6In C wm) (hd : d < 300 ∧ d ∉ pp1_st6InSlots)
    (hf : ∀ x, 32 ≤ x → x ≠ d → wm' x = wm x) : pp1_St6In C wm' :=
  h.fr_cl (cl := [d]) (fun _ hx => (List.mem_singleton.mp hx) ▸ hd)
    (fun x hx hn => hf x hx (fun he => hn (by simp [he])))

lemma pp1_St6In.fr_all {w : ℕ} {C : pp1_St6Ctx w} {wm wm' : ℕ → ℕ}
    (h : pp1_St6In C wm) (hf : ∀ x, 32 ≤ x → wm' x = wm x) : pp1_St6In C wm' :=
  h.frame (fun x hx => hf x ((by decide : ∀ y ∈ pp1_st6InSlots, 32 ≤ y) x hx))
    (fun x h1 _ => hf x (packPost1_ge32 h1))

lemma pp1_St6In.col_val {w : ℕ} {C : pp1_St6Ctx w} {wm : ℕ → ℕ}
    (h : pp1_St6In C wm) (i : Fin C.nX) :
    wm (C.colP + i.val) = vecToNat (C.P.col (C.cf.eX i)) :=
  (vecToNat_natToVec_of_lt (packColorMem_col_lt h.pc i)).symm.trans
    (congrArg vecToNat (packColorMem_col_eq h.pc i).symm)

lemma pp1_St6In.phi_val {w : ℕ} {C : pp1_St6Ctx w} {wm : ℕ → ℕ}
    (h : pp1_St6In C wm) (i : Fin C.nX) :
    wm (C.phiP + i.val) = vecToNat (C.P.phi (C.cf.eX i)) :=
  (pp1_tag_val C.m ⟨_, packColorMem_phi_lt h.pc i⟩).symm.trans
    (congrArg vecToNat (packColorMem_phi_eq h.pc i).symm)

lemma pp1_St6In.gt_d {w : ℕ} {C : pp1_St6Ctx w} {wm : ℕ → ℕ}
    (h : pp1_St6In C wm) (ix : Fin C.nX) (hs : Fin C.cf.G.d) :
    let x := C.cf.eX ix
    let e := C.graphP + 6 * (ix.val * C.d + hs.val)
    let inA := C.cf.G.inBase x hs
    wm e = (C.cf.eX.symm (C.cf.G.dst (x, hs))).val ∧
    wm (e + 2) = vecToNat (C.cf.G.displ (x, hs)) ∧
    wm (e + 3) = (C.cf.eX.symm inA.1).val ∧
    wm (e + 4) = inA.2.val ∧
    wm (e + 5) = vecToNat (C.cf.G.displ inA) := by
  obtain ⟨g0, _, g2, g3, g4, g5⟩ := h.gt ix hs
  have he : C.graphP + 6 * (ix.val * C.cf.G.d + hs.val) =
      C.graphP + 6 * (ix.val * C.d + hs.val) :=
    congrArg (fun t => C.graphP + 6 * (ix.val * t + hs.val)) C.hd
  rw [he] at g0 g2 g3 g4 g5
  exact ⟨g0, g2, g3, g4, g5⟩

structure pp1_St6State {w : ℕ} (C : pp1_St6Ctx w) (wm : ℕ → ℕ) : Prop where
  inp : pp1_St6In C wm
  p2 : wm dvP2 = C.numW
  wa : wm dvWorkA = C.hp0
  wb : wm dvWorkB = C.chHdrP
  cv : wm dvChildV = C.L''
  cb : wm dvChildBase = C.G2
  od : wm dvOpsDst = C.off2
  cdp : wm dvCopPtr = C.cdP
  rp : wm dvCopLen = C.rP
  rawp : wm dvChCnt = C.rawP
  dedp : wm dvChArrPtr = C.dedP
  rk4p : wm dvRunPref = C.rk4P
  rk5p : wm dvHidSum = C.rk5P
  dq : wm dvOpPtr = C.dQ
  dj : wm dvOpCnt = C.dJ

lemma pp1_St6State.frame {w : ℕ} {C : pp1_St6Ctx w} {wm wm' : ℕ → ℕ}
    (h : pp1_St6State C wm)
    (hs : ∀ x ∈ pp1_st6GlobSlots, wm' x = wm x)
    (hh : ∀ x, 300 ≤ x → x < C.hp0 → wm' x = wm x) : pp1_St6State C wm' where
  inp := h.inp.frame (fun x hx => hs x (List.mem_append_left _ hx)) hh
  p2 := (hs _ (by decide)).trans h.p2
  wa := (hs _ (by decide)).trans h.wa
  wb := (hs _ (by decide)).trans h.wb
  cv := (hs _ (by decide)).trans h.cv
  cb := (hs _ (by decide)).trans h.cb
  od := (hs _ (by decide)).trans h.od
  cdp := (hs _ (by decide)).trans h.cdp
  rp := (hs _ (by decide)).trans h.rp
  rawp := (hs _ (by decide)).trans h.rawp
  dedp := (hs _ (by decide)).trans h.dedp
  rk4p := (hs _ (by decide)).trans h.rk4p
  rk5p := (hs _ (by decide)).trans h.rk5p
  dq := (hs _ (by decide)).trans h.dq
  dj := (hs _ (by decide)).trans h.dj

lemma pp1_St6State.fr_rg {w : ℕ} {C : pp1_St6Ctx w} {wm wm' : ℕ → ℕ}
    {cl : List ℕ} {lo hi : ℕ}
    (h : pp1_St6State C wm) (hlo : C.hp0 ≤ lo)
    (hcl : ∀ x ∈ cl, x < 300 ∧ x ∉ pp1_st6GlobSlots)
    (hf : ∀ x, 32 ≤ x → x ∉ cl → (x < lo ∨ hi ≤ x) → wm' x = wm x) :
    pp1_St6State C wm' :=
  have h300 : 300 ≤ lo := le_trans C.h300_hp hlo
  h.frame
    (fun x hx =>
      have hb := (by decide : ∀ y ∈ pp1_st6GlobSlots, 32 ≤ y ∧ y < 300) x hx
      hf x hb.1 (fun hm => (hcl x hm).2 hx) (Or.inl (lt_of_lt_of_le hb.2 h300)))
    (fun x h1 h2 =>
      hf x (packPost1_ge32 h1) (fun hm => Nat.not_lt_of_ge h1 (hcl x hm).1)
        (Or.inl (lt_of_lt_of_le h2 hlo)))

lemma pp1_St6State.fr_em {w : ℕ} {C : pp1_St6Ctx w} {wm wm' : ℕ → ℕ}
    {curS lo hi : ℕ} {cl : List ℕ}
    (h : pp1_St6State C wm) (hlo : C.hp0 ≤ lo)
    (hc : curS < 300 ∧ curS ∉ pp1_st6GlobSlots)
    (hcl : ∀ x ∈ cl, x < 300 ∧ x ∉ pp1_st6GlobSlots)
    (hf : ∀ x, 32 ≤ x → x ≠ curS → x ∉ cl → (x < lo ∨ hi ≤ x) → wm' x = wm x) :
    pp1_St6State C wm' :=
  h.fr_rg (cl := curS :: cl) hlo
    (fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ hc) (hcl x))
    (fun x hx hn hrg => hf x hx (fun e => hn (by simp [e])) (fun m => hn (by simp [m])) hrg)

lemma pp1_St6State.fr_cl {w : ℕ} {C : pp1_St6Ctx w} {wm wm' : ℕ → ℕ} {cl : List ℕ}
    (h : pp1_St6State C wm) (hcl : ∀ x ∈ cl, x < 300 ∧ x ∉ pp1_st6GlobSlots)
    (hf : ∀ x, 32 ≤ x → x ∉ cl → wm' x = wm x) : pp1_St6State C wm' :=
  h.fr_rg (lo := C.hp0) (hi := C.hp0) le_rfl hcl (fun x hx hn _ => hf x hx hn)

lemma pp1_St6State.fr1 {w : ℕ} {C : pp1_St6Ctx w} {wm wm' : ℕ → ℕ} {d : ℕ}
    (h : pp1_St6State C wm) (hd : d < 300 ∧ d ∉ pp1_st6GlobSlots)
    (hf : ∀ x, 32 ≤ x → x ≠ d → wm' x = wm x) : pp1_St6State C wm' :=
  h.fr_cl (cl := [d]) (fun _ hx => (List.mem_singleton.mp hx) ▸ hd)
    (fun x hx hn => hf x hx (fun e => hn (by simp [e])))

lemma pp1_St6State.fr_all {w : ℕ} {C : pp1_St6Ctx w} {wm wm' : ℕ → ℕ}
    (h : pp1_St6State C wm) (hf : ∀ x, 32 ≤ x → wm' x = wm x) : pp1_St6State C wm' :=
  h.fr_cl (cl := []) (by decide) (fun x hx _ => hf x hx)

/-! ### §5: Leaf Helpers (`SetEntry`, `ExtractTag`, `MkBase`, `Dot`, `PosHost`) and `Init` -/

lemma pp1_runs_setEntry {w R A u : ℕ} {Dc : ℕ → ℕ} (C : pp1_St6Ctx w)
    {dst ixS hS ix h : ℕ} {wm : ℕ → ℕ}
    (hd : 32 ≤ dst ∧ dst < 300) (hixS : 32 ≤ ixS ∧ ixS < 300) (hhS : 32 ≤ hS ∧ hS < 300)
    (hnh : hS ≠ dst) (hng : dvCurGraph ≠ dst)
    (hwm : ∀ a, wm a < 2 ^ w) (hgp : wm dvCurGraph = C.graphP)
    (hixv : wm ixS = ix) (hhv : wm hS = h) (hix : ix < C.nX) (hh : h < C.d) :
    pp1_Runs w R A u Dc (packSt6SetEntry C.m dst ixS hS) [dst] (66 * w + 510) wm
      (fun w' => w' dst = C.graphP + 6 * (ix * C.d + h)) := by
  have heb : C.graphP + 6 * (ix * 2 ^ C.m + h) + 6 ≤ C.hp0 := (C.entry_bounds hix hh).2
  have hhp := C.hp0_w
  have h6h : 6 < 2 ^ (w - 1) := lt_of_lt_of_le (by decide) (packPost1_256_half C.hw)
  have hdm : dst ∈ ([dst] : List ℕ) := List.mem_singleton_self dst
  dsimp only [packSt6SetEntry, mSeqList]
  apply pp1_rb_start
  · apply pp1_ra C.hw hwm hdm
      (fun _ r => packPost1_a_shl_c C.hw dst ixS C.m r hixS hwm hixv
        C.bits_w.2.2.2.2.1 (by omega))
    intro w1 m1 v1 f1
    apply pp1_ra C.hw m1 hdm
      (fun _ r => packPost1_a_add_v C.hw dst dst hS r hd hhS m1 v1
        ((f1 _ hhS.1 hnh).trans hhv) (by omega))
    intro w2 m2 v2 f2
    apply pp1_ra C.hw m2 hdm
      (fun _ r => packPost1_a_mul_c C.hw dst dst 6 r hd m2 v2 h6h (by omega))
    intro w3 m3 v3 f3
    refine pp1_rl hdm
      (fun _ r => packPost1_a_add_v C.hw dst dvCurGraph dst r (by decide) hd m3
        ((f3 _ (by decide) hng).trans ((f2 _ (by decide) hng).trans
          ((f1 _ (by decide) hng).trans hgp))) v3 (by omega))
      (le_of_eq (by ring))
      fun _ v4 _ => by rw [v4, Nat.mul_comm _ 6]

lemma pp1_runs_extTag {w R A u : ℕ} {Dc : ℕ → ℕ} (C : pp1_St6Ctx w)
    {dst src v : ℕ} {wm : ℕ → ℕ}
    (hd : 32 ≤ dst ∧ dst < 300) (hs : 32 ≤ src ∧ src < 300)
    (hwm : ∀ a, wm a < 2 ^ w) (hv : wm src = v) :
    pp1_Runs w R A u Dc (packSt6ExtractTag C.m dst src) [dst] 240 wm
      (fun w' => w' dst = (v >>> (2 * C.m + 2)) &&& (C.J - 1)) := by
  have hdm : dst ∈ ([dst] : List ℕ) := List.mem_singleton_self dst
  dsimp only [packSt6ExtractTag, mSeqList]
  apply pp1_rb_start
  · apply pp1_ra C.hw hwm hdm
      (fun _ r => packPost1_a_shr_c C.hw dst src (2 * C.m + 2) r hs hwm hv C.bits_w.2.2.1)
    intro w1 m1 v1 _
    exact pp1_rl hdm
      (fun _ r => packPost1_a_and_c C.hw dst dst (C.J - 1) r hd m1 v1
        (lt_of_le_of_lt (Nat.sub_le _ _) C.J_w))
      (by decide) fun _ v2 _ => v2

lemma pp1_runs_mkBase {w R A u : ℕ} {Dc : ℕ → ℕ} (C : pp1_St6Ctx w)
    {dst xS jS ix j : ℕ} {wm : ℕ → ℕ}
    (hd : 32 ≤ dst ∧ dst < 300) (hxS : 32 ≤ xS ∧ xS < 300) (hjS : 32 ≤ jS ∧ jS < 300)
    (hnj : jS ≠ dst) (hwm : ∀ a, wm a < 2 ^ w)
    (hxv : wm xS = ix) (hjv : wm jS = j) (hix : ix < C.nX) (hj : j < C.J) :
    pp1_Runs w R A u Dc (packSt6MkBase C.m dst xS jS) [dst] 240 wm
      (fun w' => w' dst = ix * C.J + j) := by
  have hlt := C.nB_lt hix hj
  have hJp : 2 ^ Nat.log 2 C.J = C.J := (packColor_lanePackJ_eq_pow C.d).symm
  have hdm : dst ∈ ([dst] : List ℕ) := List.mem_singleton_self dst
  dsimp only [packSt6MkBase, mSeqList]
  apply pp1_rb_start
  · apply pp1_ra C.hw hwm hdm
      (fun _ r => packPost1_a_shl_c C.hw dst xS (Nat.log 2 C.J) r hxS hwm hxv
        C.bits_w.2.2.2.2.2 (by rw [hJp]; omega))
    intro w1 m1 v1 f1
    rw [hJp] at v1
    exact pp1_rl hdm
      (fun _ r => packPost1_a_add_v C.hw dst dst jS r hd hjS m1 v1
        ((f1 _ hjS.1 hnj).trans hjv) hlt)
      (by decide) fun _ v2 _ => v2

def pp1_dotClobs : List ℕ := [dvM, dvBPtr, dvTmp6, dvTmp7, dvTmp8]
def pp1_dotCost (m : ℕ) : ℕ := 320 + (m + 2) * 534

lemma pp1_runs_dotBody {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {wm : ℕ → ℕ} (x k : ℕ) (hwm : ∀ a, wm a < 2 ^ w)
    (h6 : wm dvTmp6 = x >>> k) (h7 : wm dvTmp7 = pp1_parity k x) :
    pp1_Runs w R A u Dc packSt6DotBody [dvTmp6, dvTmp7, dvTmp8] 360 wm
      (fun w' => w' dvTmp6 = x >>> (k + 1) ∧ w' dvTmp7 = pp1_parity (k + 1) x) := by
  have h1w : 1 < 2 ^ w := lt_of_lt_of_le (by decide) (packPost1_512 hw)
  dsimp only [packSt6DotBody, mSeqList]
  apply pp1_rb_start
  · apply pp1_ra hw hwm (by decide)
      (fun _ r => packPost1_a_and_c hw dvTmp8 dvTmp6 1 r (by decide) hwm h6 h1w)
    intro w1 m1 v1 f1
    apply pp1_ra hw m1 (by decide)
      (fun _ r => packPost1_a_xor_v hw dvTmp7 dvTmp7 dvTmp8 r (by decide) (by decide) m1
        (by (rw [f1, h7]) <;> decide) v1)
    intro w2 m2 v2 f2
    refine pp1_rl (by decide)
      (fun _ r => packPost1_a_shr_c hw dvTmp6 dvTmp6 1 r (by decide) m2
        (by (rw [f2, f1, h6]) <;> decide) (by omega))
      (by decide) fun _ v3 f3 => ⟨by rw [v3, ← Nat.shiftRight_add],
        (f3 _ (by decide) (by decide)).trans v2⟩

lemma pp1_runs_dot {w R A u : ℕ} {Dc : ℕ → ℕ} (C : pp1_St6Ctx w)
    {aS bS a b : ℕ} {wm : ℕ → ℕ}
    (haS : 32 ≤ aS ∧ aS < 300) (hbS : 32 ≤ bS ∧ bS < 300)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm aS = a) (hb : wm bS = b) :
    pp1_Runs w R A u Dc (packSt6Dot C.m aS bS) pp1_dotClobs (pp1_dotCost C.m) wm
      (fun w' => w' dvTmp7 = pp1_parity (C.m + 2) (a &&& b)) := by
  dsimp only [packSt6Dot, mSeqList]
  apply pp1_rb_start
  · apply pp1_ra C.hw hwm (by decide)
      (fun _ r => packPost1_a_and_v C.hw dvTmp6 aS bS r haS hbS hwm ha hb)
    intro w1 m1 v1 _
    apply pp1_ra C.hw m1 (by decide)
      (fun _ r => packPost1_a_c C.hw dvTmp7 0 r m1 (Nat.two_pow_pos w))
    intro w2 m2 v2 f2
    refine pp1_rb_end (cl1 := pp1_dotClobs) (c := 150 + (C.m + 2) * (360 + 174))
      (fun om rem hrem => ?_) (fun _ h => h)
      (by dsimp only [pp1_dotCost]; exact le_of_eq (by ring)) (fun _ h _ => h)
    let Inv : ℕ → (ℕ → ℕ) → Prop := fun k wk =>
      wk dvTmp6 = (a &&& b) >>> k ∧ wk dvTmp7 = pp1_parity k (a &&& b) ∧
      ∀ x, 32 ≤ x → x ∉ pp1_dotClobs → wk x = w2 x
    obtain ⟨w3, r3, e3, hr3, m3, hI⟩ := packPost1_for0_c (R := R) (A := A) (u := u) (Dc := Dc)
      (om := om) C.hw dvM dvBPtr (C.m + 2) (by decide) (by decide) (by decide)
      packSt6DotBody 360 rem pp1_st6_nso_dotBody m2 C.m2_w Inv
      (fun k wa wb hf ⟨i1, i2, i3⟩ =>
        ⟨(hf _ (by decide) (by decide) (by decide)).symm.trans i1,
         (hf _ (by decide) (by decide) (by decide)).symm.trans i2,
         fun x hx hn => (hf x hx (packPost1_ne_of_not_mem (by decide) hn)
           (packPost1_ne_of_not_mem (by decide) hn)).symm.trans (i3 x hx hn)⟩)
      ⟨by rw [Nat.shiftRight_zero]; (rw [f2, v1]) <;> decide, v2, fun _ _ _ => rfl⟩
      (fun k _ wk ok rk hki ⟨i1, i2, i3⟩ hwk hrk => by
        obtain ⟨wn, rn, en, hrn, _, ⟨n1, n2⟩, fn⟩ :=
          pp1_runs_dotBody (R := R) (A := A) (u := u) (Dc := Dc)
            C.hw (a &&& b) k hwk i1 i2 ok rk hrk
        exact ⟨wn, rn, en, hrn, (fn _ (by decide) (by decide)).trans hki,
          fn _ (by decide) (by decide), n1, n2,
          fun x hx hn => (fn x hx (packPost1_not_mem_sub (by decide) hn)).trans (i3 x hx hn)⟩)
      hrem
    exact ⟨w3, r3, e3, hr3, m3, hI.2.1, hI.2.2⟩

def pp1_phThinClobs : List ℕ := [dvTmp3, dvTmp4, dvTmp5, dvAcc1, dvAcc2]
def pp1_phClobs : List ℕ := pp1_phThinClobs ++ pp1_dotClobs
def pp1_posHostCost (m w : ℕ) : ℕ := 66 * w + 2810 + pp1_dotCost m

lemma pp1_runs_posHostThinT {w R A u : ℕ} {Dc : ℕ → ℕ} (C : pp1_St6Ctx w)
    {wm : ℕ → ℕ} (iy : Fin C.nX) (lw : C.cf.G.Lane)
    (hwm : ∀ a, wm a < 2 ^ w) (hIn : pp1_St6In C wm)
    (h1 : wm dvTmp1 = iy.val) (h2 : wm dvTmp2 = vecToNat lw)
    (h3 : wm dvTmp3 = vecToNat ((C.P.laneEquiv lw).2.2.1 + C.P.phi (C.cf.eX iy)))
    (h4 : wm dvTmp4 = vecToNat (C.P.laneEquiv lw).2.2.2) :
    let bh := C.P.bundleB (C.P.thinBundle (C.cf.eX iy, lw))
    pp1_Runs w R A u Dc (packSt6PosHostThinT C.m) pp1_phThinClobs (66 * w + 1810) wm
      (fun w' => w' dvAcc2 = ((canonPackedNewBaseEquiv C.P C.cf.eX).symm bh.1).val ∧
        w' dvTmp4 = vecToNat bh.2) := by
  intro bh
  let y := C.cf.eX iy
  let hs : Fin C.cf.G.d := C.P.slotEquiv (C.P.laneEquiv lw).2.1
  have hhs_val : (vecToNat lw >>> (C.m + 2)) &&& (C.d - 1) = hs.val := by
    rw [pp1_slotEquiv_val, pp1_laneEquiv_s]; rfl
  have hhs_lt : hs.val < C.d := hs.isLt.trans_eq C.hd
  have heb := C.entry_bounds iy.isLt hhs_lt
  have hhp := C.hp0_w
  have hj_lt : vecToNat ((C.P.laneEquiv lw).2.2.1 + C.P.phi y) ^^^
      ((vecToNat (C.cf.G.displ (y, hs)) >>> (2 * C.m + 2)) &&& (C.J - 1)) < C.J :=
    pp1_xor_lt_J (by
      have := vecToNat_lt ((C.P.laneEquiv lw).2.2.1 + C.P.phi y)
      rwa [← packColor_lanePackJ_eq_pow] at this) (pp1_and_J_lt C.m _)
  dsimp only [packSt6PosHostThinT, mSeqList]
  apply pp1_rb_start
  · apply pp1_ra C.hw hwm (by decide)
      (fun _ r => packPost1_a_shr_c C.hw dvTmp5 dvTmp2 (C.m + 2) r (by decide) hwm h2
        C.bits_w.2.2.2.1)
    intro w1 m1 v1 f1
    apply pp1_ra C.hw m1 (by decide)
      (fun _ r => packPost1_a_and_c C.hw dvTmp5 dvTmp5 (C.d - 1) r (by decide) m1 v1
        (lt_of_le_of_lt (Nat.sub_le _ _) C.d_w))
    intro w2 m2 v2 f2
    rw [hhs_val] at v2
    apply pp1_rb_seq C.hw m2 (by decide)
      (pp1_runs_setEntry C (by decide) (by decide) (by decide) (by decide) (by decide) m2
        (by (rw [f2, f1, hIn.gp]) <;> decide) (by (rw [f2, f1, h1]) <;> decide) v2 iy.isLt hhs_lt)
    intro w3 m3 v3 f3
    have hIn3 := ((hIn.fr1 (by decide) f1).fr1 (by decide) f2).fr_cl (by decide) f3
    apply pp1_ra C.hw m3 (by decide)
      (fun _ r => packPost1_a_load_v C.hw dvAcc2 dvAcc1 r (by decide) m3 v3
        (packPost1_ge32 heb.1) (hIn3.gt_d iy hs).1)
    intro w4 m4 v4 f4
    have hIn4 := hIn3.fr1 (by decide) f4
    apply pp1_ra C.hw m4 (by decide)
      (fun _ r => packPost1_a_load_add_c C.hw dvAcc1 dvAcc1 2 r (by decide) m4
        (by (rw [f4, v3]) <;> decide) (packPost1_ge32 heb.1) (by omega)
        (hIn4.gt_d iy hs).2.1)
    intro w5 m5 v5 f5
    apply pp1_rb_seq C.hw m5 (by decide)
      (pp1_runs_extTag C (by decide) (by decide) m5 v5)
    intro w6 m6 v6 f6
    apply pp1_ra C.hw m6 (by decide)
      (fun _ r => packPost1_a_xor_v C.hw dvTmp3 dvTmp3 dvTmp5 r (by decide) (by decide) m6
        (by (rw [f6, f5, f4, f3, f2, f1, h3]) <;> decide) v6)
    intro w7 m7 v7 f7
    apply pp1_ra C.hw m7 (by decide)
      (fun _ r => packPost1_a_shr_c C.hw dvTmp5 dvAcc1 (lanePackBits C.m) r (by decide) m7
        (by (rw [f7, f6, v5]) <;> decide) C.bits_w.2.1)
    intro w8 m8 v8 f8
    apply pp1_ra C.hw m8 (by decide)
      (fun _ r => packPost1_a_xor_v C.hw dvTmp4 dvTmp4 dvTmp5 r (by decide) (by decide) m8
        (by (rw [f8, f7, f6, f5, f4, f3, f2, f1, h4]) <;> decide) v8)
    intro w9 m9 v9 f9
    refine pp1_rb_end
      (pp1_runs_mkBase C (by decide) (by decide) (by decide) (by decide) m9
        (by (rw [f9, f8, f7, f6, f5, v4]) <;> decide)
        (by (rw [f9, f8, v7]) <;> decide) (C.cf.eX.symm _).isLt hj_lt)
      (by decide) (le_of_eq (by ring)) fun w10 v10 f10 => ?_
    refine ⟨?_, ?_⟩
    · rw [v10, canonPackedNewBaseEquiv_symm_val, canonTagEquiv_symm_val]
      dsimp only [bh, LanePackSetup.bundleB, LanePackSetup.thinBundle, LanePackSetup.displParts]
      conv_rhs => rw [pp1_vecToNat_add, pp1_laneEquiv_j]
      rfl
    · rw [f10 _ (by decide) (by decide), v9]
      dsimp only [bh, LanePackSetup.bundleB, LanePackSetup.thinBundle, LanePackSetup.displParts]
      rw [pp1_vecToNat_add, pp1_laneEquiv_g C.P (C.cf.G.displ _)]; rfl

lemma pp1_runs_posHost {w R A u : ℕ} {Dc : ℕ → ℕ} (C : pp1_St6Ctx w)
    {wm : ℕ → ℕ} (iy : Fin C.nX) (lw : C.cf.G.Lane)
    (hwm : ∀ a, wm a < 2 ^ w) (hIn : pp1_St6In C wm)
    (h1 : wm dvTmp1 = iy.val) (h2 : wm dvTmp2 = vecToNat lw) :
    let bh := C.P.baseHost C.ℓ (Sum.inr (Sum.inl (C.cf.eX iy, lw)))
    pp1_Runs w R A u Dc (packSt6PosHost C.m) pp1_phClobs (pp1_posHostCost C.m w) wm
      (fun w' => w' dvAcc2 = ((canonPackedNewBaseEquiv C.P C.cf.eX).symm bh.1).val ∧
        w' dvTmp4 = vecToNat bh.2) := by
  intro bh
  let y := C.cf.eX iy
  let uV := (C.P.laneEquiv lw).1
  let jV := (C.P.laneEquiv lw).2.2.1
  let gV := (C.P.laneEquiv lw).2.2.2
  have hu : vecToNat lw &&& (2 ^ (C.m + 2) - 1) = vecToNat uV := (pp1_laneEquiv_u C.P lw).symm
  have hj : (vecToNat lw >>> (2 * C.m + 2)) &&& (C.J - 1) = vecToNat jV :=
    (pp1_laneEquiv_j C.P lw).symm
  have hg : vecToNat lw >>> lanePackBits C.m = vecToNat gV := (pp1_laneEquiv_g C.P lw).symm
  have hth_iff : C.P.thick (y, lw) ↔
      pp1_parity (C.m + 2) (vecToNat (C.P.col y) &&& vecToNat uV) ≠ 0 :=
    (pack_thick_iff C.P (y, lw)).trans (pp1_dot_vec_one_iff (C.P.col y) uV)
  have hj_lt : vecToNat jV < C.J := by
    have := vecToNat_lt jV; rwa [← packColor_lanePackJ_eq_pow] at this
  have hjp_lt : vecToNat (jV + C.P.phi y) < C.J := by
    have := vecToNat_lt (jV + C.P.phi y); rwa [← packColor_lanePackJ_eq_pow] at this
  dsimp only [packSt6PosHost, mSeqList]
  apply pp1_rb_start
  · apply pp1_ra C.hw hwm (by decide)
      (fun _ r => packPost1_a_and_c C.hw dvTmp5 dvTmp2 (2 ^ (C.m + 2) - 1) r (by decide) hwm h2
        (lt_of_le_of_lt (Nat.sub_le _ _) C.d4_w))
    intro w1 m1 v1 f1
    rw [hu] at v1
    have hIn1 := hIn.fr1 (by decide) f1
    apply pp1_ra C.hw m1 (by decide)
      (fun _ r => packPost1_a_load_add_v C.hw dvAcc1 dvColArrPtr dvTmp1 r (by decide) (by decide)
        m1 hIn1.cp (by (rw [f1, h1]) <;> decide) (packPost1_ge32 C.h300_c)
        (C.col_lt iy.isLt) (hIn1.col_val iy))
    intro w2 m2 v2 f2
    apply pp1_rb_seq C.hw m2 (by decide)
      (pp1_runs_dot C (by decide) (by decide) m2 v2 (by (rw [f2, v1]) <;> decide))
    intro w3 m3 v3 f3
    apply pp1_rb_seq C.hw m3 (by decide)
      (pp1_runs_extTag C (by decide) (by decide) m3 (by (rw [f3, f2, f1, h2]) <;> decide))
    intro w4 m4 v4 f4
    rw [hj] at v4
    apply pp1_ra C.hw m4 (by decide)
      (fun _ r => packPost1_a_shr_c C.hw dvTmp4 dvTmp2 (lanePackBits C.m) r (by decide) m4
        (by (rw [f4, f3, f2, f1, h2]) <;> decide) C.bits_w.2.1)
    intro w5 m5 v5 f5
    rw [hg] at v5
    have hIn5 := (((hIn1.fr1 (by decide) f2).fr_cl (by decide) f3).fr_cl
      (by decide) f4).fr1 (by decide) f5
    have hw5_1 : w5 dvTmp1 = iy.val := by (rw [f5, f4, f3, f2, f1, h1]) <;> decide
    have hw5_2 : w5 dvTmp2 = vecToNat lw := by (rw [f5, f4, f3, f2, f1, h2]) <;> decide
    have hw5_3 : w5 dvTmp3 = vecToNat jV := by (rw [f5, v4]) <;> decide
    refine pp1_rb_end (cl1 := pp1_phClobs) (c := 50 + (66 * w + 2130)) ?_ (fun _ h => h)
      (by dsimp only [pp1_posHostCost]; exact le_of_eq (by ring)) (fun _ h _ => h)
    refine pp1_runs_if_v (cB := 66 * w + 2130) C.hw (by decide) m5
      (by (rw [f5, f4, v3]) <;> decide) ?_ ?_
    · intro hz w6 m6 f6
      have hnt : ¬ C.P.thick (y, lw) := fun ht => hth_iff.mp ht hz
      have hIn6 := hIn5.fr_all f6
      apply pp1_rb_start
      · apply pp1_ra C.hw m6 (by decide)
          (fun _ r => packPost1_a_load_add_v C.hw dvTmp5 dvPhiArrPtr dvTmp1 r
            (by decide) (by decide) m6 hIn6.pp ((f6 _ (by decide)).trans hw5_1)
            (packPost1_ge32 C.h300_p) (C.phi_lt iy.isLt) (hIn6.phi_val iy))
        intro w7 m7 v7 f7
        apply pp1_ra C.hw m7 (by decide)
          (fun _ r => packPost1_a_xor_v C.hw dvTmp3 dvTmp3 dvTmp5 r (by decide) (by decide) m7
            (by (rw [f7, f6, hw5_3]) <;> decide) v7)
        intro w8 m8 v8 f8
        rw [← pp1_vecToNat_add] at v8
        have hIn8 := (hIn6.fr1 (by decide) f7).fr1 (by decide) f8
        refine pp1_rb_end (cl1 := pp1_phClobs) (c := 50 + (66 * w + 1810)) ?_ (fun _ h => h)
          (le_of_eq (by ring)) (fun _ h _ => h)
        refine pp1_runs_if_v (cB := 66 * w + 1810) C.hw (by decide) m8 hIn8.lay ?_ ?_
        · intro hℓ0 w9 m9 f9
          have hℓ : C.ℓ = false := by cases h : C.ℓ <;> simp [h] at hℓ0 ⊢
          refine pp1_runs_mono
            (pp1_runs_mkBase C (by decide) (by decide) (by decide) (by decide) m9
              (by (rw [f9, f8, f7, f6, hw5_1]) <;> decide)
              ((f9 _ (by decide)).trans v8) iy.isLt hjp_lt)
            (by decide) (by omega) fun w10 v10 f10 => ?_
          have hbh : bh = C.P.bundleA (C.P.thinBundle (y, lw)) := by
            dsimp only [bh, LanePackSetup.baseHost]; rw [if_neg hnt, hℓ]; rfl
          rw [hbh]
          refine ⟨?_, ?_⟩
          · rw [v10, canonPackedNewBaseEquiv_symm_val, canonTagEquiv_symm_val]
            dsimp only [LanePackSetup.bundleA, LanePackSetup.thinBundle, y]
            rw [Equiv.symm_apply_apply]; rfl
          · rw [f10 _ (by decide) (by decide), f9 _ (by decide), f8 _ (by decide) (by decide),
              f7 _ (by decide) (by decide), f6 _ (by decide), v5]; rfl
        · intro hℓ1 w9 m9 f9
          have hℓ : C.ℓ = true := by cases h : C.ℓ <;> simp [h] at hℓ1 ⊢
          have hbh : bh = C.P.bundleB (C.P.thinBundle (y, lw)) := by
            dsimp only [bh, LanePackSetup.baseHost]; rw [if_neg hnt, hℓ]; rfl
          rw [hbh]
          exact pp1_runs_mono
            (pp1_runs_posHostThinT C iy lw m9 (hIn8.fr_all f9)
              (by (rw [f9, f8, f7, f6, hw5_1]) <;> decide)
              (by (rw [f9, f8, f7, f6, hw5_2]) <;> decide)
              ((f9 _ (by decide)).trans v8)
              (by (rw [f9, f8, f7, f6, v5]) <;> decide))
            (by decide) le_rfl (fun _ hp _ => hp)
    · intro hnz w6 m6 f6
      have hth : C.P.thick (y, lw) := hth_iff.mpr hnz
      have hbh : bh = C.P.thickHost (y, lw) := by
        dsimp only [bh, LanePackSetup.baseHost]; rw [if_pos hth]
      rw [hbh]
      refine pp1_runs_mono
        (pp1_runs_mkBase C (by decide) (by decide) (by decide) (by decide) m6
          ((f6 _ (by decide)).trans hw5_1) ((f6 _ (by decide)).trans hw5_3) iy.isLt hj_lt)
        (by decide) (by omega) fun w7 v7 f7 => ?_
      refine ⟨?_, ?_⟩
      · rw [v7, canonPackedNewBaseEquiv_symm_val, canonTagEquiv_symm_val]
        dsimp only [LanePackSetup.thickHost, y]; rw [Equiv.symm_apply_apply]; rfl
      · rw [f7 _ (by decide) (by decide), f6 _ (by decide), v5]; rfl

lemma pp1_runs_st6Zero {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {wm : ℕ → ℕ} {hp0 : ℕ} (hwm : ∀ a, wm a < 2 ^ w) (hHp : wm dvHeap = hp0) :
    pp1_Runs w R A u Dc packSt6Zero [dvP2, dvWorkA, dvWorkB] 150 wm
      (fun w' => w' dvP2 = 0 ∧ w' dvWorkA = hp0 ∧ w' dvWorkB = hp0) := by
  dsimp only [packSt6Zero, mSeqList]
  apply pp1_rb_start
  · apply pp1_ra hw hwm (by decide)
      (fun _ r => packPost1_a_c hw dvP2 0 r hwm (Nat.two_pow_pos w))
    intro w1 m1 v1 f1
    apply pp1_ra hw m1 (by decide)
      (fun _ r => packPost1_a_v hw dvWorkA dvHeap r (by decide) m1 (by (rw [f1, hHp]) <;> decide))
    intro w2 m2 v2 f2
    exact pp1_rl (by decide)
      (fun _ r => packPost1_a_v hw dvWorkB dvHeap r (by decide) m2
        (by (rw [f2, f1, hHp]) <;> decide))
      (by decide) fun _ v3 f3 =>
        ⟨by (rw [f3, f2, v1]) <;> decide, by (rw [f3, v2]) <;> decide, v3⟩

def pp1_initAClobs : List ℕ :=
  [dvChildV, dvChildBase, dvP2, dvOpsDst, dvOpPtr, dvOpCnt]
def pp1_initBClobs : List ℕ := [dvWorkA, dvWorkB, dvCopPtr, dvCopLen, dvTmp1]
def pp1_initCClobs : List ℕ :=
  [dvChCnt, dvChArrPtr, dvRunPref, dvHidSum, dvHeap, dvTmp1]

lemma pp1_runs_initA {w R A u : ℕ} {Dc : ℕ → ℕ} (C : pp1_St6Ctx w)
    {wm : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w) (hIn : pp1_St6In C wm) :
    pp1_Runs w R A u Dc (packSt6InitA C.m) pp1_initAClobs 990 wm
      (fun w' => w' dvChildV = C.L'' ∧ w' dvChildBase = C.G2 ∧ w' dvP2 = C.numW ∧
        w' dvOpsDst = C.off2 ∧ w' dvOpPtr = C.dQ ∧ w' dvOpCnt = C.dJ) := by
  have hch := C.chain
  have hpe := packPost1_two_pow_eq C.hw
  have hdQ_w : C.Q * C.d < 2 ^ w := by
    rw [Nat.mul_comm]; have h := C.dQ_half; dsimp only [pp1_St6Ctx.dQ] at h; omega
  have hdJ_w : C.J * C.d < 2 ^ w := by
    rw [Nat.mul_comm]; have h := C.dJ_half; dsimp only [pp1_St6Ctx.dJ] at h; omega
  have hG2_w : 1 * C.G2 < 2 ^ w := by
    rw [Nat.one_mul]; exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr C.bits_w.1
  have hJp : 2 ^ Nat.log 2 C.J = C.J := (packColor_lanePackJ_eq_pow C.d).symm
  have hoff_le : C.numW + C.numPos ≤ C.chHdrP := by
    dsimp only [pp1_St6Ctx.chHdrP, pp1_St6Ctx.numV1]; omega
  have hnB_le : C.nX * C.J ≤ C.numW := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos C.L'')
  have h1w : 1 < 2 ^ w := lt_of_lt_of_le (by decide) (packPost1_512 C.hw)
  have hLsub : C.cf.G.L - lanePackBits C.m = C.L'' := by rw [C.hL]; omega
  have hLge : lanePackBits C.m ≤ C.cf.G.L := by rw [C.hL]; omega
  dsimp only [packSt6InitA, mSeqList]
  apply pp1_rb_start
  · apply pp1_ra C.hw hwm (by decide)
      (fun _ r => packPost1_a_sub_c C.hw dvChildV dvCurL (lanePackBits C.m) r (by decide) hwm
        hIn.l hLge)
    intro w1 m1 v1 f1
    rw [hLsub] at v1
    apply pp1_ra C.hw m1 (by decide)
      (fun _ r => packPost1_a_c C.hw dvChildBase 1 r m1 h1w)
    intro w2 m2 v2 f2
    apply pp1_ra C.hw m2 (by decide)
      (fun _ r => packPost1_a_shl_v C.hw dvChildBase dvChildBase dvChildV r (by decide) (by decide)
        m2 v2 (by (rw [f2, v1]) <;> decide) C.bits_w.1 hG2_w)
    intro w3 m3 v3 f3
    rw [Nat.one_mul] at v3
    apply pp1_ra C.hw m3 (by decide)
      (fun _ r => packPost1_a_shl_c C.hw dvP2 dvCurNX (Nat.log 2 C.J) r (by decide) m3
        (by (rw [f3, f2, f1, hIn.nx]) <;> decide) C.bits_w.2.2.2.2.2
        (by rw [hJp]; omega))
    intro w4 m4 v4 f4
    rw [hJp] at v4
    apply pp1_ra C.hw m4 (by decide)
      (fun _ r => packPost1_a_shl_v C.hw dvP2 dvP2 dvChildV r (by decide) (by decide) m4 v4
        (by (rw [f4, f3, f2, v1]) <;> decide) C.bits_w.1
        (show C.numW < 2 ^ w by omega))
    intro w5 m5 v5 f5
    change w5 dvP2 = C.numW at v5
    apply pp1_ra C.hw m5 (by decide)
      (fun _ r => packPost1_a_add_v C.hw dvOpsDst dvP2 dvCurNumPos r (by decide) (by decide) m5 v5
        (by (rw [f5, f4, f3, f2, f1, hIn.np]) <;> decide) (by omega))
    intro w6 m6 v6 f6
    change w6 dvOpsDst = C.off2 at v6
    apply pp1_ra C.hw m6 (by decide)
      (fun _ r => packPost1_a_c C.hw dvOpPtr C.Q r m6 C.Q_w)
    intro w7 m7 v7 f7
    apply pp1_ra C.hw m7 (by decide)
      (fun _ r => packPost1_a_shl_c C.hw dvOpPtr dvOpPtr C.m r (by decide) m7 v7
        C.bits_w.2.2.2.2.1 hdQ_w)
    intro w8 m8 v8 f8
    have v8' : w8 dvOpPtr = C.dQ := v8.trans (Nat.mul_comm _ _)
    apply pp1_ra C.hw m8 (by decide)
      (fun _ r => packPost1_a_c C.hw dvOpCnt C.J r m8 C.J_w)
    intro w9 m9 v9 f9
    refine pp1_rl (by decide)
      (fun _ r => packPost1_a_shl_c C.hw dvOpCnt dvOpCnt C.m r (by decide) m9 v9
        C.bits_w.2.2.2.2.1 hdJ_w) (by decide) fun _ v10 f10 => ?_
    exact ⟨by (rw [f10, f9, f8, f7, f6, f5, f4, f3, f2, v1]) <;> decide,
      by (rw [f10, f9, f8, f7, f6, f5, f4, v3]) <;> decide,
      by (rw [f10, f9, f8, f7, f6, v5]) <;> decide,
      by (rw [f10, f9, f8, f7, v6]) <;> decide,
      by (rw [f10, f9, v8']) <;> decide,
      v10.trans (Nat.mul_comm _ _)⟩

lemma pp1_runs_initB {w R A u : ℕ} {Dc : ℕ → ℕ} (C : pp1_St6Ctx w)
    {wm : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w) (hIn : pp1_St6In C wm) (hHp : wm dvHeap = C.hp0)
    (hp2 : wm dvP2 = C.numW) (hod : wm dvOpsDst = C.off2) (hdq : wm dvOpPtr = C.dQ) :
    pp1_Runs w R A u Dc (packSt6InitB C.m) pp1_initBClobs (132 * w + 1190) wm
      (fun w' => w' dvWorkA = C.hp0 ∧ w' dvWorkB = C.chHdrP ∧
        w' dvCopPtr = C.cdP ∧ w' dvCopLen = C.rP) := by
  have hch := C.chain
  have e1 : C.off2 + (C.numG + C.numG) = C.numV1 := by
    dsimp only [pp1_St6Ctx.off2, pp1_St6Ctx.numV1]; omega
  have e2 : C.hp0 + C.numV1 = C.chHdrP := rfl
  have e3 : C.chHdrP + (C.numW + C.numW) = C.cdP := by dsimp only [pp1_St6Ctx.cdP]; omega
  have e4 : C.cdP + (C.nX * C.Q + C.nX * C.Q) = C.rP := by dsimp only [pp1_St6Ctx.rP]; omega
  dsimp only [packSt6InitB, mSeqList]
  apply pp1_rb_start
  · apply pp1_ra C.hw hwm (by decide)
      (fun _ r => packPost1_a_v C.hw dvWorkA dvHeap r (by decide) hwm hHp)
    intro w1 m1 v1 f1
    apply pp1_ra C.hw m1 (by decide)
      (fun _ r => packPost1_a_mul_v C.hw dvTmp1 dvP2 dvOpPtr r (by decide) (by decide) m1
        (by (rw [f1, hp2]) <;> decide) (by (rw [f1, hdq]) <;> decide) C.dQ_half
        (show C.numG < 2 ^ w by omega))
    intro w2 m2 v2 f2
    change w2 dvTmp1 = C.numG at v2
    apply pp1_ra C.hw m2 (by decide)
      (fun _ r => packPost1_a_add_v C.hw dvTmp1 dvTmp1 dvTmp1 r (by decide) (by decide) m2
        v2 v2 (by omega))
    intro w3 m3 v3 f3
    apply pp1_ra C.hw m3 (by decide)
      (fun _ r => packPost1_a_add_v C.hw dvTmp1 dvOpsDst dvTmp1 r (by decide) (by decide) m3
        (by (rw [f3, f2, f1, hod]) <;> decide) v3 (by omega))
    intro w4 m4 v4 f4
    rw [e1] at v4
    apply pp1_ra C.hw m4 (by decide)
      (fun _ r => packPost1_a_add_v C.hw dvWorkB dvWorkA dvTmp1 r (by decide) (by decide) m4
        (by (rw [f4, f3, f2, v1]) <;> decide) v4 (by omega))
    intro w5 m5 v5 f5
    rw [e2] at v5
    apply pp1_ra C.hw m5 (by decide)
      (fun _ r => packPost1_a_add_v C.hw dvTmp1 dvP2 dvP2 r (by decide) (by decide) m5
        (by (rw [f5, f4, f3, f2, f1, hp2]) <;> decide)
        (by (rw [f5, f4, f3, f2, f1, hp2]) <;> decide) (by omega))
    intro w6 m6 v6 f6
    apply pp1_ra C.hw m6 (by decide)
      (fun _ r => packPost1_a_add_v C.hw dvCopPtr dvWorkB dvTmp1 r (by decide) (by decide) m6
        (by (rw [f6, v5]) <;> decide) v6 (by omega))
    intro w7 m7 v7 f7
    rw [e3] at v7
    apply pp1_ra C.hw m7 (by decide)
      (fun _ r => packPost1_a_mul_c C.hw dvTmp1 dvCurNX C.Q r (by decide) m7
        (by (rw [f7, f6, f5, f4, f3, f2, f1, hIn.nx]) <;> decide) C.Q_half (by omega))
    intro w8 m8 v8 f8
    apply pp1_ra C.hw m8 (by decide)
      (fun _ r => packPost1_a_add_v C.hw dvTmp1 dvTmp1 dvTmp1 r (by decide) (by decide) m8
        v8 v8 (by omega))
    intro w9 m9 v9 f9
    refine pp1_rl (by decide)
      (fun _ r => packPost1_a_add_v C.hw dvCopLen dvCopPtr dvTmp1 r (by decide) (by decide) m9
        (by (rw [f9, f8, v7]) <;> decide) v9 (by omega)) (le_of_eq (by ring)) fun _ v10 f10 => ?_
    exact ⟨by (rw [f10, f9, f8, f7, f6, f5, f4, f3, f2, v1]) <;> decide,
      by (rw [f10, f9, f8, f7, f6, v5]) <;> decide,
      by (rw [f10, f9, f8, v7]) <;> decide, v10.trans e4⟩

lemma pp1_runs_initC {w R A u : ℕ} {Dc : ℕ → ℕ} (C : pp1_St6Ctx w)
    {wm : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w) (hIn : pp1_St6In C wm)
    (hrp : wm dvCopLen = C.rP) (hdq : wm dvOpPtr = C.dQ) (hdj : wm dvOpCnt = C.dJ) :
    pp1_Runs w R A u Dc (packSt6InitC C.m) pp1_initCClobs (198 * w + 1170) wm
      (fun w' => w' dvChCnt = C.rawP ∧ w' dvChArrPtr = C.dedP ∧ w' dvRunPref = C.rk4P ∧
        w' dvHidSum = C.rk5P ∧ w' dvHeap = C.ch0P) := by
  have hch := C.chain
  have h3h : 3 < 2 ^ (w - 1) := lt_of_lt_of_le (by decide) (packPost1_256_half C.hw)
  have h2w : 2 < w := lt_of_lt_of_le (by decide) C.hw
  have er : C.nX * C.dJ * C.Q = C.nX * C.d * C.J * C.Q := by
    dsimp only [pp1_St6Ctx.dJ]; ring
  have er0 : C.nX * C.dJ ≤ C.nX * C.dJ * C.Q := Nat.le_mul_of_pos_right _ C.Q_pos
  have e1 : C.rP + 4 * (C.nX * C.d * C.J * C.Q) = C.rawP := rfl
  have e2 : C.rawP + C.NC = C.dedP := rfl
  have e3 : C.dedP + C.NC = C.rk4P := rfl
  have e4 : C.rk4P + 3 * C.dQ = C.rk5P := rfl
  have e5 : C.rk5P + 3 * C.dQ = C.ch0P := rfl
  dsimp only [packSt6InitC, mSeqList]
  apply pp1_rb_start
  · apply pp1_ra C.hw hwm (by decide)
      (fun _ r => packPost1_a_mul_v C.hw dvTmp1 dvCurNX dvOpCnt r (by decide) (by decide) hwm
        hIn.nx hdj C.dJ_half (by omega))
    intro w1 m1 v1 f1
    apply pp1_ra C.hw m1 (by decide)
      (fun _ r => packPost1_a_mul_c C.hw dvTmp1 dvTmp1 C.Q r (by decide) m1 v1 C.Q_half
        (by omega))
    intro w2 m2 v2 f2
    rw [er] at v2
    apply pp1_ra C.hw m2 (by decide)
      (fun _ r => packPost1_a_shl_c C.hw dvTmp1 dvTmp1 2 r (by decide) m2 v2 h2w
        (by change _ * 4 < _; omega))
    intro w3 m3 v3 f3
    have v3' : w3 dvTmp1 = 4 * (C.nX * C.d * C.J * C.Q) := by
      rw [v3]; change _ * 4 = _; ring
    apply pp1_ra C.hw m3 (by decide)
      (fun _ r => packPost1_a_add_v C.hw dvChCnt dvCopLen dvTmp1 r (by decide) (by decide) m3
        (by (rw [f3, f2, f1, hrp]) <;> decide) v3' (by omega))
    intro w4 m4 v4 f4
    rw [e1] at v4
    apply pp1_ra C.hw m4 (by decide)
      (fun _ r => packPost1_a_add_c C.hw dvChArrPtr dvChCnt C.NC r (by decide) m4 v4 (by omega))
    intro w5 m5 v5 f5
    rw [e2] at v5
    apply pp1_ra C.hw m5 (by decide)
      (fun _ r => packPost1_a_add_c C.hw dvRunPref dvChArrPtr C.NC r (by decide) m5 v5 (by omega))
    intro w6 m6 v6 f6
    rw [e3] at v6
    apply pp1_ra C.hw m6 (by decide)
      (fun _ r => packPost1_a_mul_c C.hw dvTmp1 dvOpPtr 3 r (by decide) m6
        (by (rw [f6, f5, f4, f3, f2, f1, hdq]) <;> decide) h3h (by omega))
    intro w7 m7 v7 f7
    rw [Nat.mul_comm _ 3] at v7
    apply pp1_ra C.hw m7 (by decide)
      (fun _ r => packPost1_a_add_v C.hw dvHidSum dvRunPref dvTmp1 r (by decide) (by decide) m7
        (by (rw [f7, v6]) <;> decide) v7 (by omega))
    intro w8 m8 v8 f8
    rw [e4] at v8
    refine pp1_rl (by decide)
      (fun _ r => packPost1_a_add_v C.hw dvHeap dvHidSum dvTmp1 r (by decide) (by decide) m8
        v8 (by (rw [f8, v7]) <;> decide) (by omega)) (le_of_eq (by ring)) fun _ v9 f9 => ?_
    exact ⟨by (rw [f9, f8, f7, f6, f5, v4]) <;> decide,
      by (rw [f9, f8, f7, f6, v5]) <;> decide,
      by (rw [f9, f8, f7, v6]) <;> decide,
      by (rw [f9, v8]) <;> decide, v9.trans e5⟩

/-! ### §6: `packSt6BuildCD` and `packSt6FillRoleTbl` Soundness -/

lemma pp1_eb_done {w R A u : ℕ} {Dc : ℕ → ℕ} {s : MemStmt}
    {curS : ℕ} {cl : List ℕ} {B acc c p0 : ℕ} {wm : ℕ → ℕ} {xs : List ℕ}
    (h : pp1_Emits w R A u Dc s curS cl c wm p0 xs) (hc : acc + c ≤ B) :
    pp1_EB w R A u Dc s curS cl B acc wm p0 xs :=
  pp1_eb_end h (fun _ hx => hx) hc rfl

lemma pp1_eb_eq {w R A u : ℕ} {Dc : ℕ → ℕ} {s : MemStmt}
    {curS : ℕ} {cl : List ℕ} {B acc p0 : ℕ} {wm : ℕ → ℕ} {xs ys : List ℕ}
    (hxy : xs = ys) (h : pp1_EB w R A u Dc s curS cl B acc wm p0 xs) :
    pp1_EB w R A u Dc s curS cl B acc wm p0 ys := hxy ▸ h

lemma pp1_emits_setCur {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {curS ptrS p0 c : ℕ} {body : MemStmt} {cl : List ℕ} {wm : ℕ → ℕ} {xs : List ℕ}
    (hptrS : 32 ≤ ptrS ∧ ptrS < 300) (hwm : ∀ a, wm a < 2 ^ w) (hp : wm ptrS = p0)
    (hB : ∀ w1, (∀ a, w1 a < 2 ^ w) → w1 curS = p0 →
      (∀ x, 32 ≤ x → x ≠ curS → w1 x = wm x) →
      pp1_Emits w R A u Dc body curS cl c w1 p0 xs) :
    pp1_Emits w R A u Dc (.seq (hAssign curS (eV ptrS)) body) curS cl (50 + c) wm p0 xs :=
  pp1_emits_pre hw (fun w1 => w1 curS = p0 ∧ ∀ x, 32 ≤ x → x ≠ curS → w1 x = wm x) hwm
    (fun om rem hrem => by
      obtain ⟨w1, r1, e1, hr1, m1, v1, f1⟩ := packPost1_a_v (R := R) (A := A) (u := u)
        (Dc := Dc) (om := om) hw curS ptrS rem hptrS hwm hp hrem
      exact ⟨w1, r1, e1, hr1, m1, ⟨v1, f1⟩, fun x hx hnc _ => f1 x hx hnc⟩)
    (fun w1 m1 ⟨v1, f1⟩ _ => hB w1 m1 v1 f1)

lemma pp1_em_slot {w0 w1 : ℕ → ℕ} {curS p0 p1 s v : ℕ} {cl : List ℕ}
    (hf : ∀ x, 32 ≤ x → x ≠ curS → x ∉ cl → (x < p0 ∨ p1 ≤ x) → w1 x = w0 x)
    (hp : 300 ≤ p0) (hs : 32 ≤ s ∧ s < 300 ∧ s ≠ curS ∧ s ∉ cl) (hv : w0 s = v) :
    w1 s = v :=
  (hf s hs.1 hs.2.2.1 hs.2.2.2 (Or.inl (lt_of_lt_of_le hs.2.1 hp))).trans hv

lemma pp1_em_hp {w0 w1 : ℕ → ℕ} {curS p0 p1 : ℕ} {cl : List ℕ}
    (hf : ∀ x, 32 ≤ x → x ≠ curS → x ∉ cl → (x < p0 ∨ p1 ≤ x) → w1 x = w0 x)
    (hc : curS < 300) (hcl : ∀ x ∈ cl, x < 300)
    {x : ℕ} (hx : 300 ≤ x) (hrg : x < p0 ∨ p1 ≤ x) : w1 x = w0 x :=
  hf x (packPost1_ge32 hx) (packPost1_ne_300' hc hx) (packPost1_not_mem_300 hcl hx) hrg

lemma pp1_fr1_hp {w0 w1 : ℕ → ℕ} {d x : ℕ}
    (hf : ∀ y, 32 ≤ y → y ≠ d → w1 y = w0 y) (hd : d < 300) (hx : 300 ≤ x) : w1 x = w0 x :=
  hf x (packPost1_ge32 hx) (packPost1_ne_300' hd hx)

lemma pp1_fr_cl_hp {w0 w1 : ℕ → ℕ} {cl : List ℕ} {x : ℕ}
    (hf : ∀ y, 32 ≤ y → y ∉ cl → w1 y = w0 y) (hcl : ∀ y ∈ cl, y < 300) (hx : 300 ≤ x) :
    w1 x = w0 x :=
  hf x (packPost1_ge32 hx) (packPost1_not_mem_300 hcl hx)

lemma pp1_finRange_flatMap_eq {α : Type*} {n k : ℕ} (h : n = k) (f : Fin n → List α) :
    (List.finRange n).flatMap f =
      (List.range k).flatMap fun i => if hi : i < n then f ⟨i, hi⟩ else [] := by
  subst h; exact pp1_finRange_flatMap n f

lemma pp1_finRange_map_eq {α : Type*} {n k : ℕ} (h : n = k) (f : Fin n → α) :
    (List.finRange n).map f =
      (List.range k).flatMap fun i => if hi : i < n then [f ⟨i, hi⟩] else [] := by
  subst h; exact pp1_finRange_map_eq_range n f

lemma pp1_allBool_eq_range (k : ℕ) :
    allBoolZModVecs k = (List.range (2 ^ k)).map (natToVec k) := by
  unfold allBoolZModVecs
  rw [← List.map_coe_finRange_eq_range, List.map_map]; rfl

lemma pp1_allBool_flatMap {α : Type*} (k : ℕ) (f : (Fin k → ZMod 2) → List α) :
    (allBoolZModVecs k).flatMap f = (List.range (2 ^ k)).flatMap fun i => f (natToVec k i) := by
  rw [pp1_allBool_eq_range, List.flatMap_map]

lemma pp1_xor_eq_zero_iff {a b : ℕ} : a ^^^ b = 0 ↔ a = b :=
  ⟨fun h => by
    have h1 := congrArg (· ^^^ b) h
    simpa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] using h1,
   fun h => by subst h; exact Nat.xor_self _⟩

lemma pp1_filterMap_flatMap {α β γ : Type*} (l : List α)
    (f : α → Option β) (g : β → List γ) :
    (l.filterMap f).flatMap g = l.flatMap fun a => (f a).elim [] g := by
  induction l with
  | nil => rfl
  | cons a xs ih => cases h : f a <;> simp [h, ih]

lemma pp1_filter_flatMap {α β : Type*} (l : List α)
    (p : α → Bool) (g : α → List β) :
    (l.filter p).flatMap g = l.flatMap fun a => if p a then g a else [] := by
  induction l with
  | nil => rfl
  | cons a xs ih => cases h : p a <;> simp [h, ih]

lemma pp1_list_flatMap_eq_range {α β : Type*} (l : List α) (f : α → List β) :
    l.flatMap f = (List.range l.length).flatMap fun i =>
      if hi : i < l.length then f l[i] else [] := by
  have hl : l = (List.finRange l.length).map fun i => l[i.val] :=
    List.ext_getElem (by simp) (fun i _ _ => by simp)
  conv_lhs => rw [hl, List.flatMap_map]
  exact pp1_finRange_flatMap l.length (fun i => f l[i.val])

lemma pp1_dot_col_nat_zero {k : ℕ} (a : Fin k → ZMod 2) (u : ℕ) :
    LanePackSetup.dot a (natToVec k u) = 0 ↔ pp1_parity k (vecToNat a &&& u) = 0 := by
  rw [← pp1_dot_zero_iff, natToVec_vecToNat]

lemma pp1_dot_col_nat_one {k : ℕ} (a : Fin k → ZMod 2) (u : ℕ) :
    LanePackSetup.dot a (natToVec k u) = 1 ↔ pp1_parity k (vecToNat a &&& u) ≠ 0 := by
  rw [← pp1_dot_one_iff, natToVec_vecToNat]

lemma pp1_St6Ctx.s_shl_lt {w : ℕ} (C : pp1_St6Ctx w) {s : ℕ} (hs : s < C.d) :
    s * 2 ^ (C.m + 2) < 2 ^ C.cf.G.L := by
  have h := pp1_packLane_lt (m := C.m) (L'' := C.L'') (Nat.two_pow_pos _) hs
    (packJ_pos C.P) (Nat.two_pow_pos _)
  simpa [pp1_packLane, ← C.hL] using h

lemma pp1_St6Ctx.j_shl_lt {w : ℕ} (C : pp1_St6Ctx w) {j : ℕ} (hj : j < C.J) :
    j * 2 ^ (2 * C.m + 2) < 2 ^ C.cf.G.L := by
  have h := pp1_packLane_lt (m := C.m) (L'' := C.L'') (Nat.two_pow_pos _)
    (Nat.two_pow_pos _) hj (Nat.two_pow_pos _)
  simpa [pp1_packLane, ← C.hL] using h

lemma pp1_St6Ctx.g_shl_lt {w : ℕ} (C : pp1_St6Ctx w) {g : ℕ} (hg : g < C.G2) :
    g * 2 ^ lanePackBits C.m < 2 ^ C.cf.G.L := by
  have h := pp1_packLane_lt (m := C.m) (L'' := C.L'') (Nat.two_pow_pos _)
    (Nat.two_pow_pos _) (packJ_pos C.P) hg
  simpa [pp1_packLane, ← C.hL] using h

lemma pp1_tag_vec_lt {m : ℕ} (t : LaneTag (2 ^ m)) : vecToNat t < lanePackJ (2 ^ m) := by
  have h := vecToNat_lt t; rwa [← packColor_lanePackJ_eq_pow] at h

lemma pp1_getD_eq {l : List ℕ} {i : ℕ} (hi : i < l.length) : l.getD i 0 = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

lemma pp1_writesList_getD {wm : ℕ → ℕ} {base : ℕ} {l : List ℕ}
    (h : pp1_writesList wm base l) {i : ℕ} (hi : i < l.length) :
    wm (base + i) = l.getD i 0 :=
  (h i hi).trans (pp1_getD_eq hi).symm

/-! #### §6a: `packSt6BuildCD` -/

noncomputable def pp1_cdPairList {w : ℕ} (C : pp1_St6Ctx w) (x : C.cf.G.X)
    (c : C.P.CDIdx (x, canonZeroSlot C.P, 0, 0)) : List ℕ :=
  [(pp1_cdPair C.P C.cf.eX x c).1, (pp1_cdPair C.P C.cf.eX x c).2]

noncomputable def pp1_cdOutHList {w : ℕ} (C : pp1_St6Ctx w) (ix : Fin C.nX)
    (uv h : ℕ) : List ℕ :=
  if hh : h < C.cf.G.d then
    [(C.cf.eX.symm (C.cf.G.dst (C.cf.eX ix, ⟨h, hh⟩))).val,
      uv ^^^ vecToNat (C.cf.G.displ (C.cf.eX ix, ⟨h, hh⟩))]
  else []

noncomputable def pp1_cdOutUList {w : ℕ} (C : pp1_St6Ctx w) (ix : Fin C.nX)
    (uv : ℕ) : List ℕ :=
  if pp1_parity (C.m + 2) (vecToNat (C.P.col (C.cf.eX ix)) &&& uv) = 0 then
    (List.range C.d).flatMap (pp1_cdOutHList C ix uv)
  else []

noncomputable def pp1_cdInUList {w : ℕ} (C : pp1_St6Ctx w) (ix : Fin C.nX)
    (hs : Fin C.cf.G.d) (uv : ℕ) : List ℕ :=
  let inA := C.cf.G.inBase (C.cf.eX ix) hs
  let disp := vecToNat (C.cf.G.displ inA)
  if pp1_parity (C.m + 2) (vecToNat (C.P.col (C.cf.eX ix)) &&& uv) = 0 then
    if pp1_parity (C.m + 2)
        (vecToNat (C.P.col inA.1) &&& (uv ^^^ (disp &&& (2 ^ (C.m + 2) - 1)))) = 0 then []
    else [(C.cf.eX.symm inA.1).val, uv ^^^ disp]
  else []

noncomputable def pp1_cdInHList {w : ℕ} (C : pp1_St6Ctx w) (ix : Fin C.nX)
    (h : ℕ) : List ℕ :=
  if hh : h < C.cf.G.d then
    (List.range (2 ^ (C.m + 2))).flatMap (pp1_cdInUList C ix ⟨h, hh⟩)
  else []

noncomputable def pp1_cdXList {w : ℕ} (C : pp1_St6Ctx w) (ix : Fin C.nX) : List ℕ :=
  (canonCDList C.P (C.cf.eX ix)).flatMap (pp1_cdPairList C (C.cf.eX ix))

noncomputable def pp1_cdAllList {w : ℕ} (C : pp1_St6Ctx w) : List ℕ :=
  (List.range C.nX).flatMap fun i => if hi : i < C.nX then pp1_cdXList C ⟨i, hi⟩ else []

lemma pp1_cdXList_eq {w : ℕ} (C : pp1_St6Ctx w) (ix : Fin C.nX) :
    pp1_cdXList C ix =
      (List.range (2 ^ (C.m + 2))).flatMap (pp1_cdOutUList C ix) ++
      (List.range C.d).flatMap (pp1_cdInHList C ix) := by
  let x := C.cf.eX ix
  dsimp only [pp1_cdXList, canonCDList]
  rw [List.flatMap_append]
  congr 1
  · rw [List.flatMap_assoc, canonThinUList, pp1_filterMap_flatMap, pp1_allBool_flatMap]
    change (List.range (2 ^ (C.m + 2))).flatMap _ = _
    refine List.flatMap_congr fun uv huv => ?_
    have hult : uv < 2 ^ (C.m + 2) := List.mem_range.mp huv
    have hiff : LanePackSetup.dot (C.P.col (C.cf.eX ix)) (natToVec (C.P.m + 2) uv) = 0 ↔
        pp1_parity (C.m + 2) (vecToNat (C.P.col (C.cf.eX ix)) &&& uv) = 0 :=
      pp1_dot_col_nat_zero (C.P.col x) uv
    dsimp only [Function.comp_apply, pp1_cdOutUList]
    by_cases h0 : LanePackSetup.dot (C.P.col (C.cf.eX ix)) (natToVec (C.P.m + 2) uv) = 0
    · rw [dif_pos h0, Option.elim_some, if_pos (hiff.mp h0), List.flatMap_map,
        pp1_finRange_flatMap_eq C.hd]
      refine List.flatMap_congr fun h _ => ?_
      dsimp only [pp1_cdOutHList]
      split_ifs with hh
      · dsimp only [Function.comp_apply, pp1_cdPairList, pp1_cdPair]
        rw [show @vecToNat (C.P.m + 2) (natToVec (C.P.m + 2) uv) = uv from
          vecToNat_natToVec_of_lt hult]
      · rfl
    · rw [dif_neg h0, Option.elim_none, if_neg (mt hiff.mpr h0)]
  · rw [List.flatMap_assoc, pp1_finRange_flatMap_eq C.hd]
    refine List.flatMap_congr fun h _ => ?_
    dsimp only [pp1_cdInHList]
    split_ifs with hh
    · let hs : Fin C.cf.G.d := ⟨h, hh⟩
      let inA := C.cf.G.inBase x hs
      rw [List.flatMap_map, canonInUList, pp1_filterMap_flatMap, pp1_allBool_flatMap]
      change (List.range (2 ^ (C.m + 2))).flatMap _ = _
      refine List.flatMap_congr fun uv huv => ?_
      have hult : uv < 2 ^ (C.m + 2) := List.mem_range.mp huv
      let dU : Fin (C.m + 2) → ZMod 2 := (C.P.displParts inA).1
      have hiff1 : LanePackSetup.dot (C.P.col x) (natToVec (C.m + 2) uv) = 0 ↔
          pp1_parity (C.m + 2) (vecToNat (C.P.col x) &&& uv) = 0 :=
        pp1_dot_col_nat_zero (C.P.col x) uv
      have hv : vecToNat (natToVec (C.m + 2) uv + dU) =
          uv ^^^ (vecToNat (C.cf.G.displ inA) &&& (2 ^ (C.m + 2) - 1)) := by
        rw [pp1_vecToNat_add, vecToNat_natToVec_of_lt hult]
        exact congrArg (uv ^^^ ·) (pp1_laneEquiv_u C.P (C.cf.G.displ inA))
      have hiff2 : LanePackSetup.dot (C.P.col inA.1) (natToVec (C.m + 2) uv + dU) = 1 ↔
          pp1_parity (C.m + 2) (vecToNat (C.P.col inA.1) &&&
            (uv ^^^ (vecToNat (C.cf.G.displ inA) &&& (2 ^ (C.m + 2) - 1)))) ≠ 0 := by
        have h := pp1_dot_vec_one_iff (k := C.m + 2) (C.P.col inA.1) (natToVec (C.m + 2) uv + dU)
        rw [hv] at h; exact h
      dsimp only [Function.comp_apply, pp1_cdInUList]
      by_cases h1 : LanePackSetup.dot (C.P.col x) (natToVec (C.m + 2) uv) = 0
      · by_cases h2 : LanePackSetup.dot (C.P.col inA.1) (natToVec (C.m + 2) uv + dU) = 1
        · rw [dif_pos ⟨h1, h2⟩, Option.elim_some, if_pos (hiff1.mp h1), if_neg (hiff2.mp h2)]
          dsimp only [pp1_cdPairList, pp1_cdPair]
          rw [show @vecToNat (C.P.m + 2) (natToVec (C.P.m + 2) uv) = uv from
            vecToNat_natToVec_of_lt hult]
        · rw [dif_neg (fun hc => h2 hc.2), Option.elim_none, if_pos (hiff1.mp h1),
            if_pos (by by_contra hn; exact h2 (hiff2.mpr hn))]
      · rw [dif_neg (fun hc => h1 hc.1), Option.elim_none, if_neg (mt hiff1.mpr h1)]
    · rfl

lemma pp1_cdXList_len {w : ℕ} (C : pp1_St6Ctx w) (ix : Fin C.nX) :
    (pp1_cdXList C ix).length = C.Q * 2 := by
  dsimp only [pp1_cdXList]
  rw [pp1_list_flatMap_const_len 2 _ _ (fun _ _ => rfl), canonCDList_length]; rfl

lemma pp1_cdAllList_len {w : ℕ} (C : pp1_St6Ctx w) :
    (pp1_cdAllList C).length = 2 * (C.nX * C.Q) := by
  dsimp only [pp1_cdAllList]
  rw [pp1_flatMap_const_len (C.Q * 2) _ C.nX
    (fun i hi => by rw [dif_pos hi, pp1_cdXList_len])]
  ring

def pp1_CDTblOK {w : ℕ} (C : pp1_St6Ctx w) (wm : ℕ → ℕ) : Prop :=
  ∀ (ix : Fin C.nX) (q : Fin C.Q),
    let pr := pp1_cdPair C.P C.cf.eX (C.cf.eX ix)
      (canonCD C.P (C.cf.eX ix, canonZeroSlot C.P, 0, 0) q)
    wm (C.cdP + 2 * (ix.val * C.Q + q.val)) = pr.1 ∧
    wm (C.cdP + 2 * (ix.val * C.Q + q.val) + 1) = pr.2

lemma pp1_CDTblOK.frame {w : ℕ} {C : pp1_St6Ctx w} {wm wm' : ℕ → ℕ}
    (h : pp1_CDTblOK C wm) (hf : ∀ x, C.cdP ≤ x → x < C.rP → wm' x = wm x) :
    pp1_CDTblOK C wm' := fun ix q => by
  have hlt := packPost1_mul_add_lt ix.isLt q.isLt
  have hr : C.cdP + 2 * (C.nX * C.Q) = C.rP := rfl
  exact ⟨(hf _ (by omega) (by omega)).trans (h ix q).1,
    (hf _ (by omega) (by omega)).trans (h ix q).2⟩

lemma pp1_CDTblOK.of_writes {w : ℕ} {C : pp1_St6Ctx w} {wm : ℕ → ℕ}
    (hwr : pp1_writesList wm C.cdP (pp1_cdAllList C)) : pp1_CDTblOK C wm := fun ix q => by
  let f : ℕ → List ℕ := fun i => if hi : i < C.nX then pp1_cdXList C ⟨i, hi⟩ else []
  have hf : ∀ i < C.nX, (f i).length = C.Q * 2 := fun i hi => by
    dsimp only [f]; rw [dif_pos hi, pp1_cdXList_len]
  have hq : q.val < (canonCDList C.P (C.cf.eX ix)).length :=
    q.isLt.trans_eq (canonCDList_length C.P (C.cf.eX ix)).symm
  have hget : ∀ r (hr : r < 2),
      wm (C.cdP + (ix.val * (C.Q * 2) + (q.val * 2 + r))) =
        (pp1_cdPairList C (C.cf.eX ix) ((canonCDList C.P (C.cf.eX ix))[q.val]'hq))[r] := by
    intro r hr
    have h1 := packPost1_mul_add_lt q.isLt hr
    have h2 := packPost1_mul_add_lt ix.isLt h1
    have hw := hwr (ix.val * (C.Q * 2) + (q.val * 2 + r))
      (by rw [pp1_cdAllList_len, show 2 * (C.nX * C.Q) = C.nX * (C.Q * 2) by ring]; exact h2)
    rw [hw]
    have hg1 := pp1_flatMap_const_get (C.Q * 2) f C.nX hf ix.val ix.isLt (q.val * 2 + r) h1
    refine hg1.trans ?_
    simp only [f, dif_pos ix.isLt, pp1_cdXList]
    exact pp1_list_flatMap_const_get 2 _ _ (fun _ _ => rfl) q.val hq r hr
  refine ⟨?_, ?_⟩
  · have h0 := hget 0 (by decide)
    rw [show C.cdP + (ix.val * (C.Q * 2) + (q.val * 2 + 0)) =
      C.cdP + 2 * (ix.val * C.Q + q.val) by ring] at h0; exact h0
  · have h1 := hget 1 (by decide)
    rw [show C.cdP + (ix.val * (C.Q * 2) + (q.val * 2 + 1)) =
      C.cdP + 2 * (ix.val * C.Q + q.val) + 1 by ring] at h1; exact h1

def pp1_cdOutUClobs : List ℕ :=
  [dvV, dvVBnd, dvTmp1, dvTmp2, dvTmp3] ++ pp1_dotClobs
def pp1_cdInHClobs : List ℕ :=
  [dvTmp1, dvTmpC, dvTmpD, dvTmpE, dvTmpF, dvV, dvVBnd] ++ pp1_dotClobs
def pp1_cdXClobs : List ℕ :=
  [dvOpCkt, dvE, dvEBnd, dvV, dvVBnd, dvTmp1, dvTmp2, dvTmp3,
    dvTmpC, dvTmpD, dvTmpE, dvTmpF] ++ pp1_dotClobs
def pp1_cdClobs : List ℕ := dvOpX :: dvI :: dvIBnd :: pp1_cdXClobs

def pp1_cdOutUCost (m w : ℕ) : ℕ :=
  pp1_dotCost m + 200 + 2 ^ m * (66 * w + 1364)
def pp1_cdInUCost (m : ℕ) : ℕ := 2 * pp1_dotCost m + 680
def pp1_cdInHCost (m w : ℕ) : ℕ :=
  66 * w + 1210 + 2 ^ (m + 2) * (pp1_cdInUCost m + 174)
def pp1_cdXCost (m w : ℕ) : ℕ :=
  450 + 2 ^ (m + 2) * (pp1_cdOutUCost m w + 174) + 2 ^ m * (pp1_cdInHCost m w + 174)
def pp1_cdCost (m nX w : ℕ) : ℕ := 200 + nX * (pp1_cdXCost m w + 174)

lemma pp1_emits_cdOutH {w R A u : ℕ} {Dc : ℕ → ℕ} (C : pp1_St6Ctx w)
    {wm : ℕ → ℕ} {p0 uv h : ℕ} (ix : Fin C.nX) (hh : h < C.d)
    (hwm : ∀ a, wm a < 2 ^ w) (hS : pp1_St6State C wm)
    (hI : wm dvI = ix.val) (hE : wm dvE = uv) (hV : wm dvV = h)
    (hp : wm dvOpX = p0) (hp_lo : C.hp0 ≤ p0)
    (hp_hi : p0 + (pp1_cdOutHList C ix uv h).length < 2 ^ w) :
    pp1_Emits w R A u Dc (packSt6CDOutH C.m) dvOpX [dvTmp1, dvTmp2, dvTmp3]
      (66 * w + 1190) wm p0 (pp1_cdOutHList C ix uv h) := by
  have hhd : h < C.cf.G.d := hh.trans_eq C.hd.symm
  let hs : Fin C.cf.G.d := ⟨h, hhd⟩
  dsimp only [pp1_cdOutHList] at hp_hi ⊢; rw [dif_pos hhd] at hp_hi ⊢
  have heb := C.entry_bounds ix.isLt hh
  have hhp := C.hp0_w
  have hp300 : 300 ≤ p0 := le_trans C.h300_hp hp_lo
  dsimp only [packSt6CDOutH, mSeqList]
  apply pp1_eb_start
  refine pp1_eb_run C.hw hwm (by decide)
    (pp1_runs_setEntry C (by decide) (by decide) (by decide) (by decide) (by decide)
      hwm hS.inp.gp hI hV ix.isLt hh) fun w1 m1 v1 f1 => ?_
  have hS1 := hS.fr_cl (by decide) f1
  refine pp1_ea C.hw m1 (by decide)
    (fun _ r => packPost1_a_load_v C.hw dvTmp2 dvTmp1 r (by decide) m1 v1
      (packPost1_ge32 heb.1) (hS1.inp.gt_d ix hs).1) fun w2 m2 v2 f2 => ?_
  have hS2 := hS1.fr1 (by decide) f2
  refine pp1_ea C.hw m2 (by decide)
    (fun _ r => packPost1_a_load_add_c C.hw dvTmp3 dvTmp1 2 r (by decide) m2
      (by (rw [f2, v1]) <;> decide) (packPost1_ge32 heb.1) (by omega)
      (hS2.inp.gt_d ix hs).2.1) fun w3 m3 v3 f3 => ?_
  refine pp1_ea C.hw m3 (by decide)
    (fun _ r => packPost1_a_xor_v C.hw dvTmp3 dvE dvTmp3 r (by decide) (by decide) m3
      (by (rw [f3, f2, f1, hE]) <;> decide) v3) fun w4 m4 v4 f4 => ?_
  exact pp1_eb_done (pp1_emits_2 C.hw (by decide) (by decide) (by decide) m4
    (by (rw [f4, f3, f2, f1, hp]) <;> decide)
    (by (rw [f4, f3, v2]) <;> decide) v4 hp300 hp_hi) (le_of_eq (by ring))

lemma pp1_emits_cdOutU {w R A u : ℕ} {Dc : ℕ → ℕ} (C : pp1_St6Ctx w)
    {wm : ℕ → ℕ} {p0 uv : ℕ} (ix : Fin C.nX)
    (hwm : ∀ a, wm a < 2 ^ w) (hS : pp1_St6State C wm)
    (hI : wm dvI = ix.val) (hE : wm dvE = uv)
    (hC : wm dvOpCkt = vecToNat (C.P.col (C.cf.eX ix)))
    (hp : wm dvOpX = p0) (hp_lo : C.hp0 ≤ p0)
    (hp_hi : p0 + (pp1_cdOutUList C ix uv).length < 2 ^ w) :
    pp1_Emits w R A u Dc (packSt6CDOutU C.m) dvOpX pp1_cdOutUClobs
      (pp1_cdOutUCost C.m w) wm p0 (pp1_cdOutUList C ix uv) := by
  have hp300 : 300 ≤ p0 := le_trans C.h300_hp hp_lo
  dsimp only [packSt6CDOutU, mSeqList, pp1_cdOutUList] at hp_hi ⊢
  apply pp1_eb_start
  refine pp1_eb_run C.hw hwm (by decide)
    (pp1_runs_dot C (by decide) (by decide) hwm hC hE) fun w1 m1 v1 f1 => ?_
  refine pp1_eb_if C.hw (by decide) m1 v1 ?_ ?_
  · intro hz w2 m2 f2
    rw [if_pos hz] at hp_hi
    have hS2 := (hS.fr_cl (by decide) f1).fr_all f2
    have hI2 : w2 dvI = ix.val := by (rw [f2, f1, hI]) <;> decide
    have hE2 : w2 dvE = uv := by (rw [f2, f1, hE]) <;> decide
    refine pp1_eb_end (pp1_emits_for0_c C.hw dvV dvVBnd dvOpX C.d (packSt6CDOutH C.m)
      [dvTmp1, dvTmp2, dvTmp3] (66 * w + 1190) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (pp1_st6_nso_cdOutH C.m) (pp1_cdOutHList C ix uv) m2
      (by (rw [f2, f1, hp]) <;> decide) hp300 C.d_w
      (fun k hk wk mwk hkv hkp hkle hkf =>
        pp1_emits_cdOutH C ix hk mwk (hS2.fr_em hp_lo (by decide) (by decide) hkf)
          (pp1_em_slot hkf hp300 (by decide) hI2) (pp1_em_slot hkf hp300 (by decide) hE2)
          hkv hkp (le_trans hp_lo (Nat.le_add_right _ _)) (lt_of_le_of_lt hkle hp_hi)))
      (by decide) (by dsimp only [pp1_cdOutUCost]; exact le_of_eq (by ring)) rfl
  · intro _ w2 m2 f2
    exact pp1_eb_done (pp1_emits_nop m2 (by (rw [f2, f1, hp]) <;> decide))
      (by dsimp only [pp1_cdOutUCost]; omega)

lemma pp1_emits_cdInU {w R A u : ℕ} {Dc : ℕ → ℕ} (C : pp1_St6Ctx w)
    {wm : ℕ → ℕ} {p0 uv : ℕ} (ix : Fin C.nX) (hs : Fin C.cf.G.d)
    (hwm : ∀ a, wm a < 2 ^ w)
    (hC : wm dvOpCkt = vecToNat (C.P.col (C.cf.eX ix))) (hV : wm dvV = uv)
    (hTC : wm dvTmpC = (C.cf.eX.symm (C.cf.G.inBase (C.cf.eX ix) hs).1).val)
    (hTD : wm dvTmpD = vecToNat (C.cf.G.displ (C.cf.G.inBase (C.cf.eX ix) hs)))
    (hTE : wm dvTmpE = vecToNat (C.P.col (C.cf.G.inBase (C.cf.eX ix) hs).1))
    (hTF : wm dvTmpF =
      vecToNat (C.cf.G.displ (C.cf.G.inBase (C.cf.eX ix) hs)) &&& (2 ^ (C.m + 2) - 1))
    (hp : wm dvOpX = p0) (hp300 : 300 ≤ p0)
    (hp_hi : p0 + (pp1_cdInUList C ix hs uv).length < 2 ^ w) :
    pp1_Emits w R A u Dc (packSt6CDInU C.m) dvOpX (dvTmp1 :: pp1_dotClobs)
      (pp1_cdInUCost C.m) wm p0 (pp1_cdInUList C ix hs uv) := by
  dsimp only [packSt6CDInU, mSeqList, pp1_cdInUList] at hp_hi ⊢
  apply pp1_eb_start
  refine pp1_eb_run C.hw hwm (by decide)
    (pp1_runs_dot C (by decide) (by decide) hwm hC hV) fun w1 m1 v1 f1 => ?_
  refine pp1_eb_if C.hw (by decide) m1 v1 ?_ ?_
  · intro hz1 w2 m2 f2
    rw [if_pos hz1] at hp_hi
    refine pp1_ea C.hw m2 (by decide)
      (fun _ r => packPost1_a_xor_v C.hw dvTmp1 dvV dvTmpF r (by decide) (by decide) m2
        (by (rw [f2, f1, hV]) <;> decide) (by (rw [f2, f1, hTF]) <;> decide))
      fun w3 m3 v3 f3 => ?_
    refine pp1_eb_run C.hw m3 (by decide)
      (pp1_runs_dot C (by decide) (by decide) m3
        (by (rw [f3, f2, f1, hTE]) <;> decide) v3) fun w4 m4 v4 f4 => ?_
    refine pp1_eb_if C.hw (by decide) m4 v4 ?_ ?_
    · intro _ w5 m5 f5
      exact pp1_eb_done (pp1_emits_nop m5 (by (rw [f5, f4, f3, f2, f1, hp]) <;> decide))
        (by dsimp only [pp1_cdInUCost]; omega)
    · intro hnz2 w5 m5 f5
      rw [if_neg hnz2] at hp_hi
      refine pp1_ea C.hw m5 (by decide)
        (fun _ r => packPost1_a_xor_v C.hw dvTmp1 dvV dvTmpD r (by decide) (by decide) m5
          (by (rw [f5, f4, f3, f2, f1, hV]) <;> decide)
          (by (rw [f5, f4, f3, f2, f1, hTD]) <;> decide)) fun w6 m6 v6 f6 => ?_
      exact pp1_eb_done (pp1_emits_2 C.hw (by decide) (by decide) (by decide) m6
        (by (rw [f6, f5, f4, f3, f2, f1, hp]) <;> decide)
        (by (rw [f6, f5, f4, f3, f2, f1, hTC]) <;> decide) v6 hp300 hp_hi)
        (by dsimp only [pp1_cdInUCost]; exact le_of_eq (by ring))
  · intro _ w2 m2 f2
    exact pp1_eb_done (pp1_emits_nop m2 (by (rw [f2, f1, hp]) <;> decide))
      (by dsimp only [pp1_cdInUCost]; omega)

lemma pp1_emits_cdInH {w R A u : ℕ} {Dc : ℕ → ℕ} (C : pp1_St6Ctx w)
    {wm : ℕ → ℕ} {p0 h : ℕ} (ix : Fin C.nX) (hh : h < C.d)
    (hwm : ∀ a, wm a < 2 ^ w) (hS : pp1_St6State C wm)
    (hI : wm dvI = ix.val) (hE : wm dvE = h)
    (hC : wm dvOpCkt = vecToNat (C.P.col (C.cf.eX ix)))
    (hp : wm dvOpX = p0) (hp_lo : C.hp0 ≤ p0)
    (hp_hi : p0 + (pp1_cdInHList C ix h).length < 2 ^ w) :
    pp1_Emits w R A u Dc (packSt6CDInH C.m) dvOpX pp1_cdInHClobs
      (pp1_cdInHCost C.m w) wm p0 (pp1_cdInHList C ix h) := by
  have hhd : h < C.cf.G.d := hh.trans_eq C.hd.symm
  let hs : Fin C.cf.G.d := ⟨h, hhd⟩
  let inA := C.cf.G.inBase (C.cf.eX ix) hs
  let iy := C.cf.eX.symm inA.1
  dsimp only [pp1_cdInHList] at hp_hi ⊢; rw [dif_pos hhd] at hp_hi ⊢
  have heb := C.entry_bounds ix.isLt hh
  have hhp := C.hp0_w
  have hp300 : 300 ≤ p0 := le_trans C.h300_hp hp_lo
  dsimp only [packSt6CDInH, mSeqList]
  apply pp1_eb_start
  refine pp1_eb_run C.hw hwm (by decide)
    (pp1_runs_setEntry C (by decide) (by decide) (by decide) (by decide) (by decide)
      hwm hS.inp.gp hI hE ix.isLt hh) fun w1 m1 v1 f1 => ?_
  have hS1 := hS.fr_cl (by decide) f1
  refine pp1_ea C.hw m1 (by decide)
    (fun _ r => packPost1_a_load_add_c C.hw dvTmpC dvTmp1 3 r (by decide) m1 v1
      (packPost1_ge32 heb.1) (by omega) (hS1.inp.gt_d ix hs).2.2.1) fun w2 m2 v2 f2 => ?_
  have hS2 := hS1.fr1 (by decide) f2
  refine pp1_ea C.hw m2 (by decide)
    (fun _ r => packPost1_a_load_add_c C.hw dvTmpD dvTmp1 5 r (by decide) m2
      (by (rw [f2, v1]) <;> decide) (packPost1_ge32 heb.1) (by omega)
      (hS2.inp.gt_d ix hs).2.2.2.2) fun w3 m3 v3 f3 => ?_
  have hS3 := hS2.fr1 (by decide) f3
  have hcolY : w3 (C.colP + iy.val) = vecToNat (C.P.col inA.1) := by
    have hc := hS3.inp.col_val iy; dsimp only [iy] at hc; rwa [Equiv.apply_symm_apply] at hc
  refine pp1_ea C.hw m3 (by decide)
    (fun _ r => packPost1_a_load_add_v C.hw dvTmpE dvColArrPtr dvTmpC r (by decide) (by decide)
      m3 hS3.inp.cp (by (rw [f3, v2]) <;> decide) (packPost1_ge32 C.h300_c)
      (C.col_lt iy.isLt) hcolY) fun w4 m4 v4 f4 => ?_
  refine pp1_ea C.hw m4 (by decide)
    (fun _ r => packPost1_a_and_c C.hw dvTmpF dvTmpD (2 ^ (C.m + 2) - 1) r (by decide) m4
      (by (rw [f4, v3]) <;> decide) (lt_of_le_of_lt (Nat.sub_le _ _) C.d4_w))
    fun w5 m5 v5 f5 => ?_
  have hC5 : w5 dvOpCkt = vecToNat (C.P.col (C.cf.eX ix)) := by
    (rw [f5, f4, f3, f2, f1, hC]) <;> decide
  have hTC5 : w5 dvTmpC = iy.val := by (rw [f5, f4, f3, v2]) <;> decide
  have hTD5 : w5 dvTmpD = vecToNat (C.cf.G.displ inA) := by (rw [f5, f4, v3]) <;> decide
  have hTE5 : w5 dvTmpE = vecToNat (C.P.col inA.1) := by (rw [f5, v4]) <;> decide
  exact pp1_eb_end (pp1_emits_for0_c C.hw dvV dvVBnd dvOpX (2 ^ (C.m + 2)) (packSt6CDInU C.m)
    (dvTmp1 :: pp1_dotClobs) (pp1_cdInUCost C.m) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (pp1_st6_nso_cdInU C.m) (pp1_cdInUList C ix hs) m5
    (by (rw [f5, f4, f3, f2, f1, hp]) <;> decide) hp300 C.d4_w
    (fun k _ wk mwk hkv hkp hkle hkf =>
      pp1_emits_cdInU C ix hs mwk (pp1_em_slot hkf hp300 (by decide) hC5) hkv
        (pp1_em_slot hkf hp300 (by decide) hTC5) (pp1_em_slot hkf hp300 (by decide) hTD5)
        (pp1_em_slot hkf hp300 (by decide) hTE5) (pp1_em_slot hkf hp300 (by decide) v5)
        hkp (le_trans hp300 (Nat.le_add_right _ _)) (lt_of_le_of_lt hkle hp_hi)))
    (by decide) (by dsimp only [pp1_cdInHCost]; exact le_of_eq (by ring)) rfl

lemma pp1_emits_cdX {w R A u : ℕ} {Dc : ℕ → ℕ} (C : pp1_St6Ctx w)
    {wm : ℕ → ℕ} {p0 : ℕ} (ix : Fin C.nX)
    (hwm : ∀ a, wm a < 2 ^ w) (hS : pp1_St6State C wm)
    (hI : wm dvI = ix.val) (hp : wm dvOpX = p0) (hp_lo : C.hp0 ≤ p0)
    (hp_hi : p0 + (pp1_cdXList C ix).length < 2 ^ w) :
    pp1_Emits w R A u Dc (packSt6CDX C.m) dvOpX pp1_cdXClobs
      (pp1_cdXCost C.m w) wm p0 (pp1_cdXList C ix) := by
  have hp300 : 300 ≤ p0 := le_trans C.h300_hp hp_lo
  rw [pp1_cdXList_eq] at hp_hi ⊢
  rw [List.length_append] at hp_hi
  dsimp only [packSt6CDX, mSeqList]
  apply pp1_eb_start
  refine pp1_ea C.hw hwm (by decide)
    (fun _ r => packPost1_a_load_add_v C.hw dvOpCkt dvColArrPtr dvI r (by decide) (by decide)
      hwm hS.inp.cp hI (packPost1_ge32 C.h300_c) (C.col_lt ix.isLt) (hS.inp.col_val ix))
    fun w1 m1 v1 f1 => ?_
  have hS1 := hS.fr1 (by decide) f1
  have hI1 : w1 dvI = ix.val := by (rw [f1, hI]) <;> decide
  let clO := dvE :: dvEBnd :: pp1_cdOutUClobs
  let xsO := (List.range (2 ^ (C.m + 2))).flatMap (pp1_cdOutUList C ix)
  have hO : pp1_Emits w R A u Dc (hForRange dvE dvEBnd (eC 0) (eC (2 ^ (C.m + 2)))
      (packSt6CDOutU C.m)) dvOpX clO (150 + 2 ^ (C.m + 2) * (pp1_cdOutUCost C.m w + 174))
      w1 p0 xsO :=
    pp1_emits_for0_c C.hw dvE dvEBnd dvOpX (2 ^ (C.m + 2)) (packSt6CDOutU C.m)
      pp1_cdOutUClobs (pp1_cdOutUCost C.m w) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (pp1_st6_nso_cdOutU C.m) (pp1_cdOutUList C ix) m1
      (by (rw [f1, hp]) <;> decide) hp300 C.d4_w
      (fun k _ wk mwk hkv hkp hkle hkf =>
        pp1_emits_cdOutU C ix mwk (hS1.fr_em hp_lo (by decide) (by decide) hkf)
          (pp1_em_slot hkf hp300 (by decide) hI1) hkv (pp1_em_slot hkf hp300 (by decide) v1)
          hkp (le_trans hp_lo (Nat.le_add_right _ _)) (by omega))
  let clI := dvE :: dvEBnd :: pp1_cdInHClobs
  let clOI := clO ++ clI
  refine pp1_eb_end (cl1 := clOI)
    (c := (150 + 2 ^ (C.m + 2) * (pp1_cdOutUCost C.m w + 174)) +
      (150 + C.d * (pp1_cdInHCost C.m w + 174))) ?_ (by decide)
    (by dsimp only [pp1_cdXCost]; exact le_of_eq (by ring)) rfl
  refine pp1_emits_seq C.hw (by decide) (by decide) hp300 m1
    (pp1_emits_mono hO (by decide) le_rfl rfl) fun w2 m2 hc2 f2 => ?_
  have hp2_lo : C.hp0 ≤ p0 + xsO.length := le_trans hp_lo (Nat.le_add_right _ _)
  have hp2_300 : 300 ≤ p0 + xsO.length := le_trans hp300 (Nat.le_add_right _ _)
  have hS2 := hS1.fr_em hp_lo (by decide) (by decide) f2
  have hI2 : w2 dvI = ix.val := pp1_em_slot f2 hp300 (by decide) hI1
  have hC2 : w2 dvOpCkt = vecToNat (C.P.col (C.cf.eX ix)) :=
    pp1_em_slot f2 hp300 (by decide) v1
  refine pp1_emits_mono (pp1_emits_for0_c C.hw dvE dvEBnd dvOpX C.d (packSt6CDInH C.m)
    pp1_cdInHClobs (pp1_cdInHCost C.m w) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (pp1_st6_nso_cdInH C.m) (pp1_cdInHList C ix) m2 hc2 hp2_300 C.d_w
    (fun k hk wk mwk hkv hkp hkle hkf =>
      pp1_emits_cdInH C ix hk mwk (hS2.fr_em hp2_lo (by decide) (by decide) hkf)
        (pp1_em_slot hkf hp2_300 (by decide) hI2) hkv (pp1_em_slot hkf hp2_300 (by decide) hC2)
        hkp (le_trans hp2_lo (Nat.le_add_right _ _)) (by omega))) (by decide) le_rfl rfl

lemma pp1_emits_buildCD {w R A u : ℕ} {Dc : ℕ → ℕ} (C : pp1_St6Ctx w)
    {wm : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w) (hS : pp1_St6State C wm) :
    pp1_Emits w R A u Dc (packSt6BuildCD C.m) dvOpX (dvI :: dvIBnd :: pp1_cdXClobs)
      (pp1_cdCost C.m C.nX w) wm C.cdP (pp1_cdAllList C) := by
  have hch := C.chain
  have hcd_lo : C.hp0 ≤ C.cdP := by omega
  have hcd_300 : 300 ≤ C.cdP := by omega
  have hcd_hi : C.cdP + (pp1_cdAllList C).length < 2 ^ w := by
    rw [pp1_cdAllList_len]; have : C.cdP + 2 * (C.nX * C.Q) = C.rP := rfl; omega
  dsimp only [packSt6BuildCD, mSeqList]
  refine pp1_emits_le (pp1_emits_setCur (c := 150 + C.nX * (pp1_cdXCost C.m w + 174))
    C.hw (by decide) hwm hS.cdp fun w1 m1 v1 f1 => ?_)
    (by dsimp only [pp1_cdCost]; exact le_of_eq (by ring))
  have hS1 := hS.fr1 (by decide) f1
  exact pp1_emits_for0_v C.hw dvI dvIBnd dvOpX dvCurNX (packSt6CDX C.m) pp1_cdXClobs
    (pp1_cdXCost C.m w) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (pp1_st6_nso_cdX C.m)
    (fun i => if hi : i < C.nX then pp1_cdXList C ⟨i, hi⟩ else []) m1 hS1.inp.nx v1 hcd_300
    (fun k hk wk mwk hkv hkp hkle hkf => by
      rw [dif_pos hk] at hkle ⊢
      exact pp1_emits_cdX C ⟨k, hk⟩ mwk (hS1.fr_em hcd_lo (by decide) (by decide) hkf)
        hkv hkp (le_trans hcd_lo (Nat.le_add_right _ _)) (lt_of_le_of_lt hkle hcd_hi))

end PackPost1Aux

end MemStmtDiag

end Superlinear.CompressionBridge
