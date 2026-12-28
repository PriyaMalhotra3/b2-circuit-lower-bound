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
public import Superlinear.CompressionBridge.TermCircuitDefs
public import Superlinear.CompressionBridge.QkEvaluatorTM
public import Superlinear.CompressionBridge.SymbolicQkEvaluatorBase

/-!
# Compact Symbolic `Q_k` Evaluator TM: Library (`compression.md §8`, `proof.md §Diag 4`)

Parts 4E–4F.3 of the compact symbolic `Q_k` evaluator: base-block, lib-block and halt
`MicroOp` simulations, `symProg` phase simulations, data-slice helpers, and reusable
micro-loop lemmas. Continued in `SymbolicQkEvaluatorTM`.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

/-! ### Part 4E: Base-Block and Lib-Block MicroOp Simulation Lemmas -/

private lemma flatMap_pair_length_gen (f g : ℕ → WorkSym) :
    ∀ n : ℕ, ((List.range n).flatMap (fun j => [f j, g j])).length = 2 * n
  | 0 => by simp
  | n' + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, flatMap_pair_length_gen f g n']
    simp [List.flatMap_cons, List.flatMap_nil]
    omega

private lemma flatMap_pair_getElem_even (f g : ℕ → WorkSym) :
    ∀ (n i : ℕ) (hi : i < n),
      ((List.range n).flatMap (fun j => [f j, g j]))[2 * i]'(by
        rw [flatMap_pair_length_gen f g n]; omega) = f i := by
  intro n i hi
  induction n with
  | zero => omega
  | succ n' ih =>
    by_cases hin : i = n'
    · subst hin
      have hlen : ((List.range i).flatMap (fun j => [f j, g j])).length = 2 * i :=
        flatMap_pair_length_gen f g i
      simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      rw [List.getElem_append_right (by omega)]
      simp [hlen]
    · have hi' : i < n' := by omega
      have hlen : 2 * i < ((List.range n').flatMap (fun j => [f j, g j])).length := by
        rw [flatMap_pair_length_gen f g n']; omega
      simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      rw [List.getElem_append_left hlen]
      exact ih hi'

private lemma flatMap_pair_getElem_odd (f g : ℕ → WorkSym) :
    ∀ (n i : ℕ) (hi : i < n),
      ((List.range n).flatMap (fun j => [f j, g j]))[2 * i + 1]'(by
        rw [flatMap_pair_length_gen f g n]; omega) = g i := by
  intro n i hi
  induction n with
  | zero => omega
  | succ n' ih =>
    by_cases hin : i = n'
    · subst hin
      have hlen : ((List.range i).flatMap (fun j => [f j, g j])).length = 2 * i :=
        flatMap_pair_length_gen f g i
      simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      rw [List.getElem_append_right (by omega)]
      simp [hlen]
    · have hi' : i < n' := by omega
      have hlen : 2 * i + 1 < ((List.range n').flatMap (fun j => [f j, g j])).length := by
        rw [flatMap_pair_length_gen f g n']; omega
      simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      rw [List.getElem_append_left hlen]
      exact ih hi'

private lemma baseBlockList_getElem_even (ws : List Bool) (t : Bool) (bm : Option ℕ)
    {i : ℕ} (hi : i < ws.length) :
    (baseBlockList ws t bm)[2 * i]'(by rw [baseBlockList_length]; omega) =
      if ws[i] then .one else .zero := by
  unfold baseBlockList
  have hlen : 2 * i < ((List.range ws.length).flatMap (fun j =>
      [if ws.getD j false then WorkSym.one else WorkSym.zero,
        if bm = some j then WorkSym.one else WorkSym.zero])).length := by
    rw [flatMap_pair_length_gen]; omega
  rw [List.getElem_append_left hlen, flatMap_pair_getElem_even _ _ _ _ hi]
  simp [List.getD_eq_getElem?_getD, hi]

private lemma baseBlockList_getElem_odd (ws : List Bool) (t : Bool) (bm : Option ℕ)
    {i : ℕ} (hi : i < ws.length) :
    (baseBlockList ws t bm)[2 * i + 1]'(by rw [baseBlockList_length]; omega) =
      if bm = some i then .one else .zero := by
  unfold baseBlockList
  have hlen : 2 * i + 1 < ((List.range ws.length).flatMap (fun j =>
      [if ws.getD j false then WorkSym.one else WorkSym.zero,
        if bm = some j then WorkSym.one else WorkSym.zero])).length := by
    rw [flatMap_pair_length_gen]; omega
  rw [List.getElem_append_left hlen, flatMap_pair_getElem_odd _ _ _ _ hi]

private lemma baseBlockList_getElem_tail0 (ws : List Bool) (t : Bool) (bm : Option ℕ) :
    (baseBlockList ws t bm)[2 * ws.length]'(by rw [baseBlockList_length]; omega) = .zero := by
  unfold baseBlockList
  have hlen : ((List.range ws.length).flatMap (fun j =>
      [if ws.getD j false then WorkSym.one else WorkSym.zero,
        if bm = some j then WorkSym.one else WorkSym.zero])).length = 2 * ws.length :=
    flatMap_pair_length_gen _ _ _
  rw [List.getElem_append_right (by rw [hlen])]
  simp [Nat.mul_comm]

private lemma baseBlockList_getElem_tail1 (ws : List Bool) (t : Bool) (bm : Option ℕ) :
    (baseBlockList ws t bm)[2 * ws.length + 1]'(by rw [baseBlockList_length]; omega) =
      if t || bm = some ws.length then .one else .zero := by
  unfold baseBlockList
  have hlen : ((List.range ws.length).flatMap (fun j =>
      [if ws.getD j false then WorkSym.one else WorkSym.zero,
        if bm = some j then WorkSym.one else WorkSym.zero])).length = 2 * ws.length :=
    flatMap_pair_length_gen _ _ _
  rw [List.getElem_append_right (by rw [hlen]; omega)]
  simp [Nat.mul_comm]

private lemma baseBlockList_set_mark (ws : List Bool) {i : ℕ} (hi : i ≤ ws.length) :
    (baseBlockList ws false none).set (2 * i + 1) .one =
      baseBlockList ws false (some i) := by
  apply List.ext_getElem
  · simp [baseBlockList_length]
  · intro j hj1 hj2
    rw [List.length_set, baseBlockList_length] at hj1
    rw [baseBlockList_length] at hj2
    by_cases hji : j = 2 * i + 1
    · subst hji
      rw [List.getElem_set_self (by rw [List.length_set, baseBlockList_length]; omega)]
      by_cases hil : i < ws.length
      · rw [baseBlockList_getElem_odd ws false (some i) hil, if_pos rfl]
      · have hieq : i = ws.length := by omega
        subst hieq
        rw [baseBlockList_getElem_tail1, if_pos (by simp)]
    · rw [List.getElem_set_ne (by omega) (by rw [List.length_set, baseBlockList_length]; omega)]
      rcases Nat.lt_or_ge j (2 * ws.length) with hjl | hjg
      · rcases Nat.even_or_odd j with ⟨q, hq⟩ | ⟨q, hq⟩
        · have hq' : j = 2 * q := by omega
          subst hq'
          rw [baseBlockList_getElem_even _ _ _ (by omega),
            baseBlockList_getElem_even _ _ _ (by omega)]
        · have hq' : j = 2 * q + 1 := by omega
          subst hq'
          rw [baseBlockList_getElem_odd _ _ _ (by omega),
            baseBlockList_getElem_odd _ _ _ (by omega)]
          have hqi : q ≠ i := by omega
          simp [hqi.symm]
      · have hjeq : j = 2 * ws.length ∨ j = 2 * ws.length + 1 := by omega
        rcases hjeq with rfl | rfl
        · rw [baseBlockList_getElem_tail0, baseBlockList_getElem_tail0]
        · have hne : ws.length ≠ i := by omega
          rw [baseBlockList_getElem_tail1, baseBlockList_getElem_tail1]
          simp [hne.symm]

private lemma baseBlockList_clear_mark (ws : List Bool) {m : ℕ} (hm : m ≤ ws.length) :
    (baseBlockList ws false (some m)).set (2 * m + 1) .zero =
      baseBlockList ws false none := by
  apply List.ext_getElem
  · simp [baseBlockList_length]
  · intro j hj1 hj2
    rw [List.length_set, baseBlockList_length] at hj1
    rw [baseBlockList_length] at hj2
    by_cases hjm : j = 2 * m + 1
    · subst hjm
      rw [List.getElem_set_self (by rw [List.length_set, baseBlockList_length]; omega)]
      by_cases hml : m < ws.length
      · rw [baseBlockList_getElem_odd ws false none hml, if_neg (by simp)]
      · have hmeq : m = ws.length := by omega
        subst hmeq
        rw [baseBlockList_getElem_tail1]; simp
    · rw [List.getElem_set_ne (by omega) (by rw [List.length_set, baseBlockList_length]; omega)]
      rcases Nat.lt_or_ge j (2 * ws.length) with hjl | hjg
      · rcases Nat.even_or_odd j with ⟨q, hq⟩ | ⟨q, hq⟩
        · have hq' : j = 2 * q := by omega
          subst hq'
          rw [baseBlockList_getElem_even _ _ _ (by omega),
            baseBlockList_getElem_even _ _ _ (by omega)]
        · have hq' : j = 2 * q + 1 := by omega
          subst hq'
          rw [baseBlockList_getElem_odd _ _ _ (by omega),
            baseBlockList_getElem_odd _ _ _ (by omega)]
          have hqm : q ≠ m := by omega
          simp [hqm.symm]
      · have hjeq : j = 2 * ws.length ∨ j = 2 * ws.length + 1 := by omega
        rcases hjeq with rfl | rfl
        · rw [baseBlockList_getElem_tail0, baseBlockList_getElem_tail0]
        · have hne : ws.length ≠ m := by omega
          rw [baseBlockList_getElem_tail1, baseBlockList_getElem_tail1]
          simp [hne.symm]

private lemma baseBlockList_clear_tail (ws : List Bool) :
    (baseBlockList ws true none).set (2 * ws.length + 1) .zero =
      baseBlockList ws false none := by
  apply List.ext_getElem
  · simp [baseBlockList_length]
  · intro j hj1 hj2
    rw [List.length_set, baseBlockList_length] at hj1
    rw [baseBlockList_length] at hj2
    by_cases hjt : j = 2 * ws.length + 1
    · subst hjt
      rw [List.getElem_set_self (by rw [List.length_set, baseBlockList_length]; omega),
        baseBlockList_getElem_tail1]
      simp
    · rw [List.getElem_set_ne (by omega) (by rw [List.length_set, baseBlockList_length]; omega)]
      rcases Nat.lt_or_ge j (2 * ws.length) with hjl | hjg
      · rcases Nat.even_or_odd j with ⟨q, hq⟩ | ⟨q, hq⟩
        · have hq' : j = 2 * q := by omega
          subst hq'
          rw [baseBlockList_getElem_even _ _ _ (by omega),
            baseBlockList_getElem_even _ _ _ (by omega)]
        · have hq' : j = 2 * q + 1 := by omega
          subst hq'
          rw [baseBlockList_getElem_odd _ _ _ (by omega),
            baseBlockList_getElem_odd _ _ _ (by omega)]
      · have hjeq : j = 2 * ws.length := by omega
        subst hjeq
        rw [baseBlockList_getElem_tail0, baseBlockList_getElem_tail0]

def baseClearAt (ws : List Bool) (bm : Option ℕ) (p : ℕ) : List WorkSym :=
  (List.range ws.length).flatMap (fun i =>
    [if ws.getD i false then WorkSym.one else WorkSym.zero,
      if p ≤ i ∧ bm = some i then WorkSym.one else WorkSym.zero]) ++
    [WorkSym.zero,
      if p ≤ ws.length ∧ bm = some ws.length then WorkSym.one else WorkSym.zero]

private lemma baseClearAt_length (ws : List Bool) (bm : Option ℕ) (p : ℕ) :
    (baseClearAt ws bm p).length = 2 * (ws.length + 1) := by
  unfold baseClearAt
  rw [List.length_append, flatMap_pair_length_gen]
  simp; omega

private lemma baseClearAt_valid (ws : List Bool) (bm : Option ℕ) (p : ℕ) :
    baseClearAt ws bm p ≠ [] ∧ ∀ w ∈ baseClearAt ws bm p, w ≠ WorkSym.blank := by
  refine ⟨?_, ?_⟩
  · intro h
    have := congrArg List.length h
    rw [baseClearAt_length, List.length_nil] at this
    omega
  · intro w hw
    simp only [baseClearAt, List.mem_append, List.mem_flatMap, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with ⟨i, _, hw'⟩ | rfl | rfl
    · rcases hw' with rfl | rfl
      · cases ws.getD i false <;> decide
      · by_cases hpi : p ≤ i ∧ bm = some i <;> simp [hpi]
    · decide
    · by_cases hpw : p ≤ ws.length ∧ bm = some ws.length <;> simp [hpw]

private lemma baseClearAt_zero (ws : List Bool) (bm : Option ℕ) :
    baseClearAt ws bm 0 = baseBlockList ws false bm := by
  unfold baseClearAt baseBlockList
  simp

private lemma baseClearAt_getElem_even (ws : List Bool) (bm : Option ℕ) (p : ℕ)
    {i : ℕ} (hi : i < ws.length) :
    (baseClearAt ws bm p)[2 * i]'(by rw [baseClearAt_length]; omega) =
      if ws[i] then .one else .zero := by
  unfold baseClearAt
  have hlen : 2 * i < ((List.range ws.length).flatMap (fun j =>
      [if ws.getD j false then WorkSym.one else WorkSym.zero,
        if p ≤ j ∧ bm = some j then WorkSym.one else WorkSym.zero])).length := by
    rw [flatMap_pair_length_gen]; omega
  rw [List.getElem_append_left hlen, flatMap_pair_getElem_even _ _ _ _ hi]
  simp [List.getD_eq_getElem?_getD, hi]

private lemma baseClearAt_getElem_odd (ws : List Bool) (bm : Option ℕ) (p : ℕ)
    {i : ℕ} (hi : i < ws.length) :
    (baseClearAt ws bm p)[2 * i + 1]'(by rw [baseClearAt_length]; omega) =
      if p ≤ i ∧ bm = some i then .one else .zero := by
  unfold baseClearAt
  have hlen : 2 * i + 1 < ((List.range ws.length).flatMap (fun j =>
      [if ws.getD j false then WorkSym.one else WorkSym.zero,
        if p ≤ j ∧ bm = some j then WorkSym.one else WorkSym.zero])).length := by
    rw [flatMap_pair_length_gen]; omega
  rw [List.getElem_append_left hlen, flatMap_pair_getElem_odd _ _ _ _ hi]

private lemma baseClearAt_getElem_tail0 (ws : List Bool) (bm : Option ℕ) (p : ℕ) :
    (baseClearAt ws bm p)[2 * ws.length]'(by rw [baseClearAt_length]; omega) = .zero := by
  unfold baseClearAt
  have hlen : ((List.range ws.length).flatMap (fun j =>
      [if ws.getD j false then WorkSym.one else WorkSym.zero,
        if p ≤ j ∧ bm = some j then WorkSym.one else WorkSym.zero])).length =
      2 * ws.length := flatMap_pair_length_gen _ _ _
  rw [List.getElem_append_right (by rw [hlen])]
  simp [Nat.mul_comm]

private lemma baseClearAt_getElem_tail1 (ws : List Bool) (bm : Option ℕ) (p : ℕ) :
    (baseClearAt ws bm p)[2 * ws.length + 1]'(by rw [baseClearAt_length]; omega) =
      if p ≤ ws.length ∧ bm = some ws.length then .one else .zero := by
  unfold baseClearAt
  have hlen : ((List.range ws.length).flatMap (fun j =>
      [if ws.getD j false then WorkSym.one else WorkSym.zero,
        if p ≤ j ∧ bm = some j then WorkSym.one else WorkSym.zero])).length =
      2 * ws.length := flatMap_pair_length_gen _ _ _
  rw [List.getElem_append_right (by rw [hlen]; omega)]
  simp [Nat.mul_comm]

private lemma baseClearAt_end (ws : List Bool) (bm : Option ℕ) :
    baseClearAt ws bm (ws.length + 1) = baseBlockList ws false none := by
  apply List.ext_getElem
  · rw [baseClearAt_length, baseBlockList_length]
  · intro j hj1 hj2
    rw [baseClearAt_length] at hj1
    rw [baseBlockList_length] at hj2
    rcases Nat.lt_or_ge j (2 * ws.length) with hjl | hjg
    · rcases Nat.even_or_odd j with ⟨q, hq⟩ | ⟨q, hq⟩
      · have hq' : j = 2 * q := by omega
        subst hq'
        rw [baseClearAt_getElem_even _ _ _ (by omega), baseBlockList_getElem_even _ _ _ (by omega)]
      · have hq' : j = 2 * q + 1 := by omega
        subst hq'
        rw [baseClearAt_getElem_odd _ _ _ (by omega), baseBlockList_getElem_odd _ _ _ (by omega)]
        have hnot : ¬ (ws.length + 1 ≤ q ∧ bm = some q) := by omega
        rw [if_neg hnot, if_neg (by simp)]
    · have hjeq : j = 2 * ws.length ∨ j = 2 * ws.length + 1 := by omega
      rcases hjeq with rfl | rfl
      · rw [baseClearAt_getElem_tail0, baseBlockList_getElem_tail0]
      · rw [baseClearAt_getElem_tail1, baseBlockList_getElem_tail1]
        simp

private lemma baseClearAt_set_zero (ws : List Bool) (bm : Option ℕ) {p : ℕ}
    (hp : p ≤ ws.length) :
    (baseClearAt ws bm p).set (2 * p + 1) .zero = baseClearAt ws bm (p + 1) := by
  apply List.ext_getElem
  · simp [baseClearAt_length]
  · intro j hj1 hj2
    rw [List.length_set, baseClearAt_length] at hj1
    rw [baseClearAt_length] at hj2
    by_cases hjp : j = 2 * p + 1
    · subst hjp
      rw [List.getElem_set_self (by rw [List.length_set, baseClearAt_length]; omega)]
      by_cases hpl : p < ws.length
      · rw [baseClearAt_getElem_odd _ _ _ hpl]
        have hnot : ¬ (p + 1 ≤ p ∧ bm = some p) := by omega
        rw [if_neg hnot]
      · have hpeq : p = ws.length := by omega
        subst hpeq
        rw [baseClearAt_getElem_tail1]
        have hnot : ¬ (ws.length + 1 ≤ ws.length ∧ bm = some ws.length) := by omega
        rw [if_neg hnot]
    · rw [List.getElem_set_ne (by omega) (by rw [List.length_set, baseClearAt_length]; omega)]
      rcases Nat.lt_or_ge j (2 * ws.length) with hjl | hjg
      · rcases Nat.even_or_odd j with ⟨q, hq⟩ | ⟨q, hq⟩
        · have hq' : j = 2 * q := by omega
          subst hq'
          rw [baseClearAt_getElem_even _ _ _ (by omega),
            baseClearAt_getElem_even _ _ _ (by omega)]
        · have hq' : j = 2 * q + 1 := by omega
          subst hq'
          rw [baseClearAt_getElem_odd _ _ _ (by omega),
            baseClearAt_getElem_odd _ _ _ (by omega)]
          have hqp : q ≠ p := by omega
          have hiff : p ≤ q ↔ p + 1 ≤ q := by omega
          simp [hiff]
      · have hjeq : j = 2 * ws.length ∨ j = 2 * ws.length + 1 := by omega
        rcases hjeq with rfl | rfl
        · rw [baseClearAt_getElem_tail0, baseClearAt_getElem_tail0]
        · have hne : p ≠ ws.length := by omega
          have hiff : p ≤ ws.length ↔ p + 1 ≤ ws.length := by omega
          rw [baseClearAt_getElem_tail1, baseClearAt_getElem_tail1]
          simp [hiff]

private lemma libBlockList_getElem_even (ls : List Bool) (lm : Option ℕ)
    {i : ℕ} (hi : i < ls.length) :
    (libBlockList ls lm)[2 * i]'(by rw [libBlockList_length]; omega) =
      if ls[i] then .one else .zero := by
  unfold libBlockList
  rw [flatMap_pair_getElem_even _ _ _ _ hi]
  simp [List.getD_eq_getElem?_getD, hi]

private lemma libBlockList_getElem_odd (ls : List Bool) (lm : Option ℕ)
    {i : ℕ} (hi : i < ls.length) :
    (libBlockList ls lm)[2 * i + 1]'(by rw [libBlockList_length]; omega) =
      if lm = some i then .one else .zero := by
  unfold libBlockList
  rw [flatMap_pair_getElem_odd _ _ _ _ hi]

private lemma libBlockList_set_mark (ls : List Bool) {i : ℕ} (hi : i < ls.length) :
    (libBlockList ls none).set (2 * i + 1) .one = libBlockList ls (some i) := by
  apply List.ext_getElem
  · simp [libBlockList_length]
  · intro j hj1 hj2
    rw [List.length_set, libBlockList_length] at hj1
    rw [libBlockList_length] at hj2
    by_cases hji : j = 2 * i + 1
    · subst hji
      rw [List.getElem_set_self (by rw [List.length_set, libBlockList_length]; omega),
        libBlockList_getElem_odd _ _ hi, if_pos rfl]
    · rw [List.getElem_set_ne (by omega) (by rw [List.length_set, libBlockList_length]; omega)]
      rcases Nat.even_or_odd j with ⟨q, hq⟩ | ⟨q, hq⟩
      · have hq' : j = 2 * q := by omega
        subst hq'
        rw [libBlockList_getElem_even _ _ (by omega), libBlockList_getElem_even _ _ (by omega)]
      · have hq' : j = 2 * q + 1 := by omega
        subst hq'
        rw [libBlockList_getElem_odd _ _ (by omega), libBlockList_getElem_odd _ _ (by omega)]
        have hqi : q ≠ i := by omega
        simp [hqi.symm]

private lemma libBlockList_clear_mark (ls : List Bool) {m : ℕ} (hm : m < ls.length) :
    (libBlockList ls (some m)).set (2 * m + 1) .zero = libBlockList ls none := by
  apply List.ext_getElem
  · simp [libBlockList_length]
  · intro j hj1 hj2
    rw [List.length_set, libBlockList_length] at hj1
    rw [libBlockList_length] at hj2
    by_cases hjm : j = 2 * m + 1
    · subst hjm
      rw [List.getElem_set_self (by rw [List.length_set, libBlockList_length]; omega),
        libBlockList_getElem_odd _ _ hm, if_neg (by simp)]
    · rw [List.getElem_set_ne (by omega) (by rw [List.length_set, libBlockList_length]; omega)]
      rcases Nat.even_or_odd j with ⟨q, hq⟩ | ⟨q, hq⟩
      · have hq' : j = 2 * q := by omega
        subst hq'
        rw [libBlockList_getElem_even _ _ (by omega), libBlockList_getElem_even _ _ (by omega)]
      · have hq' : j = 2 * q + 1 := by omega
        subst hq'
        rw [libBlockList_getElem_odd _ _ (by omega), libBlockList_getElem_odd _ _ (by omega)]
        have hqm : q ≠ m := by omega
        simp [hqm.symm]

def libClearAt (ls : List Bool) (lm : Option ℕ) (p : ℕ) : List WorkSym :=
  (List.range ls.length).flatMap (fun i =>
    [if ls.getD i false then WorkSym.one else WorkSym.zero,
      if p ≤ i ∧ lm = some i then WorkSym.one else WorkSym.zero])

private lemma libClearAt_length (ls : List Bool) (lm : Option ℕ) (p : ℕ) :
    (libClearAt ls lm p).length = 2 * ls.length := by
  unfold libClearAt; exact flatMap_pair_length_gen _ _ _

private lemma libClearAt_valid {ls : List Bool} (hls : ls ≠ []) (lm : Option ℕ) (p : ℕ) :
    libClearAt ls lm p ≠ [] ∧ ∀ w ∈ libClearAt ls lm p, w ≠ WorkSym.blank := by
  refine ⟨?_, ?_⟩
  · intro h
    have := congrArg List.length h
    have hpos : 0 < ls.length := List.length_pos_of_ne_nil hls
    rw [libClearAt_length, List.length_nil] at this
    omega
  · intro w hw
    simp only [libClearAt, List.mem_flatMap, List.mem_range] at hw
    rcases hw with ⟨i, _, hw'⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    · cases ls.getD i false <;> decide
    · by_cases hpi : p ≤ i ∧ lm = some i <;> simp [hpi]

private lemma libClearAt_zero (ls : List Bool) (lm : Option ℕ) :
    libClearAt ls lm 0 = libBlockList ls lm := by
  unfold libClearAt libBlockList; simp

private lemma libClearAt_getElem_even (ls : List Bool) (lm : Option ℕ) (p : ℕ)
    {i : ℕ} (hi : i < ls.length) :
    (libClearAt ls lm p)[2 * i]'(by rw [libClearAt_length]; omega) =
      if ls[i] then .one else .zero := by
  unfold libClearAt
  rw [flatMap_pair_getElem_even _ _ _ _ hi]
  simp [List.getD_eq_getElem?_getD, hi]

private lemma libClearAt_getElem_odd (ls : List Bool) (lm : Option ℕ) (p : ℕ)
    {i : ℕ} (hi : i < ls.length) :
    (libClearAt ls lm p)[2 * i + 1]'(by rw [libClearAt_length]; omega) =
      if p ≤ i ∧ lm = some i then .one else .zero := by
  unfold libClearAt
  rw [flatMap_pair_getElem_odd _ _ _ _ hi]

private lemma libClearAt_end (ls : List Bool) (lm : Option ℕ) :
    libClearAt ls lm ls.length = libBlockList ls none := by
  apply List.ext_getElem
  · rw [libClearAt_length, libBlockList_length]
  · intro j hj1 hj2
    rw [libClearAt_length] at hj1
    rw [libBlockList_length] at hj2
    rcases Nat.even_or_odd j with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hq' : j = 2 * q := by omega
      subst hq'
      rw [libClearAt_getElem_even _ _ _ (by omega), libBlockList_getElem_even _ _ (by omega)]
    · have hq' : j = 2 * q + 1 := by omega
      subst hq'
      rw [libClearAt_getElem_odd _ _ _ (by omega), libBlockList_getElem_odd _ _ (by omega)]
      have hnot : ¬ (ls.length ≤ q ∧ lm = some q) := by omega
      rw [if_neg hnot, if_neg (by simp)]

private lemma libClearAt_set_zero (ls : List Bool) (lm : Option ℕ) {p : ℕ}
    (hp : p < ls.length) :
    (libClearAt ls lm p).set (2 * p + 1) .zero = libClearAt ls lm (p + 1) := by
  apply List.ext_getElem
  · simp [libClearAt_length]
  · intro j hj1 hj2
    rw [List.length_set, libClearAt_length] at hj1
    rw [libClearAt_length] at hj2
    by_cases hjp : j = 2 * p + 1
    · subst hjp
      rw [List.getElem_set_self (by rw [List.length_set, libClearAt_length]; omega),
        libClearAt_getElem_odd _ _ _ hp, if_neg (by omega)]
    · rw [List.getElem_set_ne (by omega) (by rw [List.length_set, libClearAt_length]; omega)]
      rcases Nat.even_or_odd j with ⟨q, hq⟩ | ⟨q, hq⟩
      · have hq' : j = 2 * q := by omega
        subst hq'
        rw [libClearAt_getElem_even _ _ _ (by omega), libClearAt_getElem_even _ _ _ (by omega)]
      · have hq' : j = 2 * q + 1 := by omega
        subst hq'
        rw [libClearAt_getElem_odd _ _ _ (by omega), libClearAt_getElem_odd _ _ _ (by omega)]
        have hqp : q ≠ p := by omega
        have hiff : p ≤ q ↔ p + 1 ≤ q := by omega
        simp [hiff]

private lemma run_finishBaseTail {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen) (hop1 : opIdx + 1 < symProgLen)
    (hop_eq : symProg.getD opIdx .haltReject = .finishBaseTail)
    {l dh : ℕ} (hl1 : 1 ≤ l) (st : SymTMState) (lm : Option ℕ)
    (hdh : dh ≤ d + 1) {wh : ℕ} (hwh : wh ≤ k + 1)
    (hk_len : blockStart (st.toBlocks l true none lm) 9 ≤ k) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (st.toBlocks l true none lm))⟩
      ⟨(opIdx + 1) * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (st.toBlocks l false none lm))⟩
      (4 * blockStart (st.toBlocks l true none lm) 8 + 6 * st.base.length + 46) := by
  intro prog
  set blocks := st.toBlocks l true none lm
  set blocks' := st.toBlocks l false none lm
  have hv := SymTMState.toBlocks_valid hl1 st true none lm
  have hv' := SymTMState.toBlocks_valid hl1 st false none lm
  have hblen : blocks.length = if st.lib = [] then 9 else 10 := toBlocks_length l st true none lm
  have hlen8 : 8 < blocks.length := by rw [hblen]; split_ifs <;> omega
  have h8_blk : blocks[8] = baseBlockList st.base true none := by
    unfold blocks SymTMState.toBlocks; simp
  have hb8_succ : blockStart blocks 9 = blockStart blocks 8 + 2 * (st.base.length + 1) + 1 := by
    rw [blockStart_succ hlen8, h8_blk, baseBlockList_length]
  have hk9 : blockStart blocks 9 ≤ k := hk_len
  have hfwd := run_fwdChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 0 8 16 (by unfold microStride; decide) (by unfold microStride; decide)
    (fun s hs _ _ wks stf hf => by
      dsimp only [microStep]; rw [Nat.zero_add, hf]
      rcases stf with ⟨w, md, mw, mk, nx⟩
      cases nx with | internal _ => simp only [Nat.zero_add] | _ => rfl)
    blocks hv (a := 0) (by omega)
    (le_trans (blockStart_mono (by omega : 8 ≤ 9)) hk9) dh wh hdh hwh
  have hfwd' := fwdChain_zero_to_b hfwd
  set wt := symTapeOfList k (flattenBlocks blocks)
  set wt' := symTapeOfList k (flattenBlocks blocks')
  have hk1_b8 : blockStart blocks 8 < k + 1 := by omega
  have hst16 : microStep opIdx (symProg.getD opIdx .haltReject) 16
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (wt ⟨blockStart blocks 8, hk1_b8⟩) =
      ⟨wt ⟨blockStart blocks 8, hk1_b8⟩, .stay, .stay, .right, .internal 17⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
  have hsim16 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
    (s := 16) (s' := 17) (by unfold microStride; decide) (by unfold microStride; decide)
    wt hk1_b8 .stay .stay .right hst16 (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks 8 + 1) (by simp [stepHead]; omega)
  have hscan : ∀ m ≤ st.base.length,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + 17, dh, wh, blockStart blocks 8 + 1, wt⟩
        ⟨opIdx * microStride + 17, dh, wh, blockStart blocks 8 + 1 + 2 * m, wt⟩ (2 * m) := by
    intro m
    induction m with
    | zero => intro _; simp only [Nat.mul_zero, Nat.add_zero]; exact Simulates.refl _
    | succ m' ih =>
      intro hm'
      have hm_lt : m' < st.base.length := by omega
      have hih := ih (Nat.le_of_lt hm_lt)
      have hk1_e : blockStart blocks 8 + 1 + 2 * m' < k + 1 := by omega
      have hk1_o : blockStart blocks 8 + 1 + (2 * m' + 1) < k + 1 := by omega
      have hcell_o : wt ⟨blockStart blocks 8 + 1 + (2 * m' + 1), hk1_o⟩ = .zero := by
        dsimp only [wt]
        rw [symTapeOfList_block_cell blocks blocks rfl hlen8 h8_blk
          (by rw [baseBlockList_length]; omega) hk1_o,
          baseBlockList_getElem_odd _ _ _ hm_lt, if_neg (by simp)]
      have hst17 : microStep opIdx (symProg.getD opIdx .haltReject) 17
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
          (wt ⟨blockStart blocks 8 + 1 + 2 * m', hk1_e⟩) =
          ⟨wt ⟨blockStart blocks 8 + 1 + 2 * m', hk1_e⟩, .stay, .stay, .right,
            .internal 18⟩ := by
        rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
      have hsim17 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
        (s := 17) (s' := 18) (by unfold microStride; decide) (by unfold microStride; decide)
        wt hk1_e .stay .stay .right hst17 (dh := dh) (wh := wh) rfl rfl
        (kh' := blockStart blocks 8 + 1 + (2 * m' + 1)) (by simp [stepHead]; omega)
      have hst18 : microStep opIdx (symProg.getD opIdx .haltReject) 18
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) .zero =
          ⟨.zero, .stay, .stay, .right, .internal 17⟩ := by
        rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
      have hsim18 := simStep_int_same (h := h) (data := data) htot xData yAssign hop
        (s := 18) (s' := 17) (by unfold microStride; decide) (by unfold microStride; decide)
        wt hk1_o .zero hcell_o .stay .stay .right hst18 (dh := dh) (wh := wh) rfl rfl
        (kh' := blockStart blocks 8 + 1 + 2 * (m' + 1)) (by simp [stepHead]; omega)
      exact (hih.trans hsim17).trans hsim18
  have hscan_end := hscan st.base.length le_rfl
  have hk1_t0 : blockStart blocks 8 + 1 + 2 * st.base.length < k + 1 := by omega
  have hk1_t1 : blockStart blocks 8 + 1 + (2 * st.base.length + 1) < k + 1 := by omega
  have hcell_t1 : wt ⟨blockStart blocks 8 + 1 + (2 * st.base.length + 1), hk1_t1⟩ = .one := by
    dsimp only [wt]
    rw [symTapeOfList_block_cell blocks blocks rfl hlen8 h8_blk
      (by rw [baseBlockList_length]; omega) hk1_t1,
      baseBlockList_getElem_tail1]; simp
  have hst17_end : microStep opIdx (symProg.getD opIdx .haltReject) 17
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (wt ⟨blockStart blocks 8 + 1 + 2 * st.base.length, hk1_t0⟩) =
      ⟨wt ⟨blockStart blocks 8 + 1 + 2 * st.base.length, hk1_t0⟩, .stay, .stay, .right,
        .internal 18⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
  have hsim17_end := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
    (s := 17) (s' := 18) (by unfold microStride; decide) (by unfold microStride; decide)
    wt hk1_t0 .stay .stay .right hst17_end (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks 8 + 1 + (2 * st.base.length + 1)) (by simp [stepHead]; omega)
  have hst18_end : microStep opIdx (symProg.getD opIdx .haltReject) 18
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks 8 + 1 + (2 * st.base.length + 1) < k + 1 then
        wt ⟨blockStart blocks 8 + 1 + (2 * st.base.length + 1), hk1⟩ else .blank) =
      ⟨.zero, .stay, .stay, .right, .internal 19⟩ := by
    rw [hop_eq, dif_pos hk1_t1, hcell_t1]; dsimp only [microStep, fwdChain]; simp
  have hupd : (if hk1 : blockStart blocks 8 + 1 + (2 * st.base.length + 1) < k + 1 then
      Function.update wt ⟨blockStart blocks 8 + 1 + (2 * st.base.length + 1), hk1⟩ .zero
      else wt) = wt' := by
    rw [dif_pos hk1_t1]
    have hset := symTapeOfList_set_block_cell blocks blocks .zero
      (idx := 8) (j := 2 * st.base.length + 1) rfl hlen8 h8_blk
      (by rw [baseBlockList_length]; omega) (baseBlockList_clear_tail st.base) hk1_t1
    dsimp only [wt, wt']
    rw [hset, toBlocks_set_base]
  have hsim18_end := simStep_int (h := h) (data := data) htot xData yAssign hop
    (s := 18) (s' := 19) (by unfold microStride; decide) (by unfold microStride; decide)
    wt wt' .zero .stay .stay .right hst18_end (dh := dh) (wh := wh) rfl rfl
    (kh := blockStart blocks 8 + 1 + (2 * st.base.length + 1)) (kh' := blockStart blocks 9)
    (by rw [hb8_succ]; simp [stepHead]; omega) hupd
  have hbs' : ∀ j, blockStart blocks' j = blockStart blocks j := by
    intro j
    have hset := blockStart_set_same_len blocks (baseBlockList st.base false none) hlen8
      (by rw [h8_blk, baseBlockList_length, baseBlockList_length]) j
    rw [toBlocks_set_base] at hset
    exact hset
  have hret := run_retChain_lt (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 19 9 (.jumpOp (opIdx + 1)) (by unfold microStride; decide)
    (symNextAbs_jumpOp_lt hop1) (by decide)
    (fun s hs _ _ wks => by
      dsimp only [microStep]
      rw [fwdChain_none_of_ge 8 16 (19 + s) _ (by omega)]
      dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), show 19 + s - 19 = s by omega])
    blocks' hv' (a := 0) (by dsimp only [blocks']; rw [toBlocks_length]; split_ifs <;> omega)
    (by rw [hbs', Nat.zero_add]; exact hk9) dh wh hdh hwh
  have hret' := retChain_b_to_zero hret
  rw [hbs' 9] at hret'
  have hb89 : blockStart blocks 9 = blockStart blocks 8 + 2 * st.base.length + 3 := by
    rw [hb8_succ]; omega
  exact (((((hfwd'.trans hsim16).trans hscan_end).trans hsim17_end).trans hsim18_end).trans
    hret').mono (by rw [hb89]; omega)

lemma run_clearBaseMarks {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen) (hop1 : opIdx + 1 < symProgLen)
    (hop_eq : symProg.getD opIdx .haltReject = .clearBaseMarks)
    {l dh : ℕ} (hl1 : 1 ≤ l) (st : SymTMState) (bm lm : Option ℕ)
    (hdh : dh ≤ d + 1) {wh : ℕ} (hwh : wh ≤ k + 1)
    (hk_len : blockStart (st.toBlocks l false bm lm) 9 ≤ k) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (st.toBlocks l false bm lm))⟩
      ⟨(opIdx + 1) * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (st.toBlocks l false none lm))⟩
      (4 * blockStart (st.toBlocks l false bm lm) 8 + 6 * st.base.length + 46) := by
  intro prog
  set blocks := st.toBlocks l false bm lm
  set blocks' := st.toBlocks l false none lm
  have hv := SymTMState.toBlocks_valid hl1 st false bm lm
  have hv' := SymTMState.toBlocks_valid hl1 st false none lm
  have hblen : blocks.length = if st.lib = [] then 9 else 10 := toBlocks_length l st false bm lm
  have hlen8 : 8 < blocks.length := by rw [hblen]; split_ifs <;> omega
  have h8_blk : blocks[8] = baseBlockList st.base false bm := by
    unfold blocks SymTMState.toBlocks; simp
  have hb8_succ : blockStart blocks 9 = blockStart blocks 8 + 2 * (st.base.length + 1) + 1 := by
    rw [blockStart_succ hlen8, h8_blk, baseBlockList_length]
  have hk9 : blockStart blocks 9 ≤ k := hk_len
  have hfwd := run_fwdChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 0 8 16 (by unfold microStride; decide) (by unfold microStride; decide)
    (fun s hs _ _ wks stf hf => by
      dsimp only [microStep]; rw [Nat.zero_add, hf]
      rcases stf with ⟨w, md, mw, mk, nx⟩
      cases nx with | internal _ => simp only [Nat.zero_add] | _ => rfl)
    blocks hv (a := 0) (by omega)
    (le_trans (blockStart_mono (by omega : 8 ≤ 9)) hk9) dh wh hdh hwh
  have hfwd' := fwdChain_zero_to_b hfwd
  set wt0 := symTapeOfList k (flattenBlocks blocks)
  have hk1_b8 : blockStart blocks 8 < k + 1 := by omega
  have hst16 : microStep opIdx (symProg.getD opIdx .haltReject) 16
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (wt0 ⟨blockStart blocks 8, hk1_b8⟩) =
      ⟨wt0 ⟨blockStart blocks 8, hk1_b8⟩, .stay, .stay, .right, .internal 17⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
  have hsim16 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
    (s := 16) (s' := 17) (by unfold microStride; decide) (by unfold microStride; decide)
    wt0 hk1_b8 .stay .stay .right hst16 (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks 8 + 1) (by simp [stepHead]; omega)
  let midB (p : ℕ) : List (List WorkSym) := blocks.set 8 (baseClearAt st.base bm p)
  have hmid_len : ∀ p, (midB p).length = blocks.length := fun _ => List.length_set
  have hmid_bs : ∀ p j, blockStart (midB p) j = blockStart blocks j := fun p j =>
    blockStart_set_same_len blocks _ hlen8
      (by rw [baseClearAt_length, h8_blk, baseBlockList_length]) j
  have hmid_v : ∀ p, BlocksValid (midB p) := fun p =>
    BlocksValid_set hv 8 (baseClearAt_valid st.base bm p).1 (baseClearAt_valid st.base bm p).2
  have hmid0 : midB 0 = blocks := by
    dsimp only [midB]; rw [baseClearAt_zero, ← h8_blk, List.set_getElem_self hlen8]
  have hmid_end : midB (st.base.length + 1) = blocks' := by
    dsimp only [midB]; rw [baseClearAt_end, toBlocks_set_base]
  have hloop : ∀ p ≤ st.base.length + 1,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + 17, dh, wh, blockStart blocks 8 + 1, wt0⟩
        ⟨opIdx * microStride + 17, dh, wh, blockStart blocks 8 + 1 + 2 * p,
          symTapeOfList k (flattenBlocks (midB p))⟩ (2 * p) := by
    intro p
    induction p with
    | zero => intro _; simp only [Nat.mul_zero, Nat.add_zero, hmid0]; exact Simulates.refl _
    | succ p' ih =>
      intro hp'
      have hp_le : p' ≤ st.base.length := by omega
      have hih := ih (by omega)
      set wtp := symTapeOfList k (flattenBlocks (midB p'))
      set wtp1 := symTapeOfList k (flattenBlocks (midB (p' + 1)))
      have hk1_e : blockStart blocks 8 + 1 + 2 * p' < k + 1 := by omega
      have hk1_o : blockStart blocks 8 + 1 + (2 * p' + 1) < k + 1 := by omega
      have hcell_e : wtp ⟨blockStart blocks 8 + 1 + 2 * p', hk1_e⟩ ≠ .blank := by
        dsimp only [wtp]
        rw [symTapeOfList_block_cell blocks (midB p') (hmid_bs p' 8)
          (by rw [hmid_len]; exact hlen8)
          (B := baseClearAt st.base bm p')
          (by dsimp only [midB]; exact List.getElem_set_self hlen8)
          (by rw [baseClearAt_length]; omega) hk1_e]
        exact (baseClearAt_valid st.base bm p').2 _ (List.getElem_mem _)
      have hst17 : microStep opIdx (symProg.getD opIdx .haltReject) 17
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
          (wtp ⟨blockStart blocks 8 + 1 + 2 * p', hk1_e⟩) =
          ⟨wtp ⟨blockStart blocks 8 + 1 + 2 * p', hk1_e⟩, .stay, .stay, .right,
            .internal 18⟩ := by
        rw [hop_eq]; dsimp only [microStep, fwdChain]; simp [hcell_e]
      have hsim17 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
        (s := 17) (s' := 18) (by unfold microStride; decide) (by unfold microStride; decide)
        wtp hk1_e .stay .stay .right hst17 (dh := dh) (wh := wh) rfl rfl
        (kh' := blockStart blocks 8 + 1 + (2 * p' + 1)) (by simp [stepHead]; omega)
      have hst18 : microStep opIdx (symProg.getD opIdx .haltReject) 18
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
          (if hk1 : blockStart blocks 8 + 1 + (2 * p' + 1) < k + 1 then
            wtp ⟨blockStart blocks 8 + 1 + (2 * p' + 1), hk1⟩ else .blank) =
          ⟨.zero, .stay, .stay, .right, .internal 17⟩ := by
        rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
      have hupd : (if hk1 : blockStart blocks 8 + 1 + (2 * p' + 1) < k + 1 then
          Function.update wtp ⟨blockStart blocks 8 + 1 + (2 * p' + 1), hk1⟩ .zero
          else wtp) = wtp1 := by
        rw [dif_pos hk1_o]
        have hset := symTapeOfList_set_block_cell blocks (midB p') .zero
          (idx := 8) (j := 2 * p' + 1) (hmid_bs p' 8)
          (by rw [hmid_len]; exact hlen8)
          (B := baseClearAt st.base bm p')
          (by dsimp only [midB]; exact List.getElem_set_self hlen8)
          (by rw [baseClearAt_length]; omega) (baseClearAt_set_zero st.base bm hp_le) hk1_o
        dsimp only [wtp, wtp1, midB] at hset ⊢
        rw [hset, List.set_set]
      have hsim18 := simStep_int (h := h) (data := data) htot xData yAssign hop
        (s := 18) (s' := 17) (by unfold microStride; decide) (by unfold microStride; decide)
        wtp wtp1 .zero .stay .stay .right hst18 (dh := dh) (wh := wh) rfl rfl
        (kh := blockStart blocks 8 + 1 + (2 * p' + 1))
        (kh' := blockStart blocks 8 + 1 + 2 * (p' + 1)) (by simp [stepHead]; omega) hupd
      exact (hih.trans hsim17).trans hsim18
  have hloop_end := hloop (st.base.length + 1) le_rfl
  rw [hmid_end] at hloop_end
  set wt' := symTapeOfList k (flattenBlocks blocks')
  have hbs' : ∀ j, blockStart blocks' j = blockStart blocks j := by
    intro j; rw [← hmid_end, hmid_bs]
  have hk1_b9 : blockStart blocks 9 < k + 1 := by omega
  have hwb9 : wt' ⟨blockStart blocks 9, hk1_b9⟩ = .blank := by
    have hfin : (⟨blockStart blocks 9, hk1_b9⟩ : Fin (k + 1)) =
        ⟨blockStart blocks' 9, by rw [hbs']; exact hk1_b9⟩ :=
      Fin.ext (by dsimp only; exact (hbs' 9).symm)
    dsimp only [wt']
    rw [hfin]
    exact symTapeOfList_flatten_blank blocks' (i := 9)
      (by dsimp only [blocks']; rw [toBlocks_length]; split_ifs <;> omega)
      (by rw [hbs']; exact hk1_b9)
  have hst17_end : microStep opIdx (symProg.getD opIdx .haltReject) 17
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) .blank =
      ⟨.blank, .stay, .stay, .stay, .internal 19⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
  have hsim17_end := simStep_int_same (h := h) (data := data) htot xData yAssign hop
    (s := 17) (s' := 19) (by unfold microStride; decide) (by unfold microStride; decide)
    wt' hk1_b9 .blank hwb9 .stay .stay .stay hst17_end (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks 9) rfl
  have hret := run_retChain_lt (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 19 9 (.jumpOp (opIdx + 1)) (by unfold microStride; decide)
    (symNextAbs_jumpOp_lt hop1) (by decide)
    (fun s hs _ _ wks => by
      dsimp only [microStep]
      rw [fwdChain_none_of_ge 8 16 (19 + s) _ (by omega)]
      dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), show 19 + s - 19 = s by omega])
    blocks' hv' (a := 0) (by dsimp only [blocks']; rw [toBlocks_length]; split_ifs <;> omega)
    (by rw [hbs', Nat.zero_add]; exact hk9) dh wh hdh hwh
  have hret' := retChain_b_to_zero hret
  rw [hbs' 9] at hret'
  have hloop_end' : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + 17, dh, wh, blockStart blocks 8 + 1, wt0⟩
      ⟨opIdx * microStride + 17, dh, wh, blockStart blocks 9, wt'⟩
      (2 * (st.base.length + 1)) := by
    rw [hb8_succ, show blockStart blocks 8 + 2 * (st.base.length + 1) + 1 =
      blockStart blocks 8 + 1 + 2 * (st.base.length + 1) by omega]
    exact hloop_end
  have hb89 : blockStart blocks 9 = blockStart blocks 8 + 2 * st.base.length + 3 := by
    rw [hb8_succ]; omega
  exact ((((hfwd'.trans hsim16).trans hloop_end').trans hsim17_end).trans hret').mono
    (by rw [hb89]; omega)

lemma run_initBaseMark {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen) (hop1 : opIdx + 1 < symProgLen)
    (hop_eq : symProg.getD opIdx .haltReject = .initBaseMark)
    {l dh : ℕ} (hl1 : 1 ≤ l) (st : SymTMState) (bm lm : Option ℕ)
    (hdh : dh ≤ d + 1) {wh : ℕ} (hwh : wh ≤ k + 1)
    (hk_len : blockStart (st.toBlocks l false bm lm) 9 ≤ k) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (st.toBlocks l false bm lm))⟩
      ⟨(opIdx + 1) * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (st.toBlocks l false (some 0) lm))⟩
      (4 * blockStart (st.toBlocks l false bm lm) 8 + 4 * st.base.length + 46) := by
  intro prog
  set blocks := st.toBlocks l false bm lm
  set blocksN := st.toBlocks l false none lm
  set blocks' := st.toBlocks l false (some 0) lm
  have hv := SymTMState.toBlocks_valid hl1 st false bm lm
  have hvN := SymTMState.toBlocks_valid hl1 st false none lm
  have hblen : blocks.length = if st.lib = [] then 9 else 10 := toBlocks_length l st false bm lm
  have hlen8 : 8 < blocks.length := by rw [hblen]; split_ifs <;> omega
  have h8_blk : blocks[8] = baseBlockList st.base false bm := by
    unfold blocks SymTMState.toBlocks; simp
  have hb8_succ : blockStart blocks 9 = blockStart blocks 8 + 2 * (st.base.length + 1) + 1 := by
    rw [blockStart_succ hlen8, h8_blk, baseBlockList_length]
  have hk9 : blockStart blocks 9 ≤ k := hk_len
  have hfwd := run_fwdChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 0 8 16 (by unfold microStride; decide) (by unfold microStride; decide)
    (fun s hs _ _ wks stf hf => by
      dsimp only [microStep]; rw [Nat.zero_add, hf]
      rcases stf with ⟨w, md, mw, mk, nx⟩
      cases nx with | internal _ => simp only [Nat.zero_add] | _ => rfl)
    blocks hv (a := 0) (by omega)
    (le_trans (blockStart_mono (by omega : 8 ≤ 9)) hk9) dh wh hdh hwh
  have hfwd' := fwdChain_zero_to_b hfwd
  set wt0 := symTapeOfList k (flattenBlocks blocks)
  have hk1_b8 : blockStart blocks 8 < k + 1 := by omega
  have hst16 : microStep opIdx (symProg.getD opIdx .haltReject) 16
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (wt0 ⟨blockStart blocks 8, hk1_b8⟩) =
      ⟨wt0 ⟨blockStart blocks 8, hk1_b8⟩, .stay, .stay, .right, .internal 17⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
  have hsim16 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
    (s := 16) (s' := 17) (by unfold microStride; decide) (by unfold microStride; decide)
    wt0 hk1_b8 .stay .stay .right hst16 (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks 8 + 1) (by simp [stepHead]; omega)
  let midB (p : ℕ) : List (List WorkSym) := blocks.set 8 (baseClearAt st.base bm p)
  have hmid_len : ∀ p, (midB p).length = blocks.length := fun _ => List.length_set
  have hmid_bs : ∀ p j, blockStart (midB p) j = blockStart blocks j := fun p j =>
    blockStart_set_same_len blocks _ hlen8
      (by rw [baseClearAt_length, h8_blk, baseBlockList_length]) j
  have hmid0 : midB 0 = blocks := by
    dsimp only [midB]; rw [baseClearAt_zero, ← h8_blk, List.set_getElem_self hlen8]
  have hmid_end : midB (st.base.length + 1) = blocksN := by
    dsimp only [midB]; rw [baseClearAt_end, toBlocks_set_base]
  have hloop : ∀ p ≤ st.base.length + 1,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + 17, dh, wh, blockStart blocks 8 + 1, wt0⟩
        ⟨opIdx * microStride + 17, dh, wh, blockStart blocks 8 + 1 + 2 * p,
          symTapeOfList k (flattenBlocks (midB p))⟩ (2 * p) := by
    intro p
    induction p with
    | zero => intro _; simp only [Nat.mul_zero, Nat.add_zero, hmid0]; exact Simulates.refl _
    | succ p' ih =>
      intro hp'
      have hp_le : p' ≤ st.base.length := by omega
      have hih := ih (by omega)
      set wtp := symTapeOfList k (flattenBlocks (midB p'))
      set wtp1 := symTapeOfList k (flattenBlocks (midB (p' + 1)))
      have hk1_e : blockStart blocks 8 + 1 + 2 * p' < k + 1 := by omega
      have hk1_o : blockStart blocks 8 + 1 + (2 * p' + 1) < k + 1 := by omega
      have hcell_e : wtp ⟨blockStart blocks 8 + 1 + 2 * p', hk1_e⟩ ≠ .blank := by
        dsimp only [wtp]
        rw [symTapeOfList_block_cell blocks (midB p') (hmid_bs p' 8)
          (by rw [hmid_len]; exact hlen8)
          (B := baseClearAt st.base bm p')
          (by dsimp only [midB]; exact List.getElem_set_self hlen8)
          (by rw [baseClearAt_length]; omega) hk1_e]
        exact (baseClearAt_valid st.base bm p').2 _ (List.getElem_mem _)
      have hst17 : microStep opIdx (symProg.getD opIdx .haltReject) 17
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
          (wtp ⟨blockStart blocks 8 + 1 + 2 * p', hk1_e⟩) =
          ⟨wtp ⟨blockStart blocks 8 + 1 + 2 * p', hk1_e⟩, .stay, .stay, .right,
            .internal 18⟩ := by
        rw [hop_eq]; dsimp only [microStep, fwdChain]; simp [hcell_e]
      have hsim17 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
        (s := 17) (s' := 18) (by unfold microStride; decide) (by unfold microStride; decide)
        wtp hk1_e .stay .stay .right hst17 (dh := dh) (wh := wh) rfl rfl
        (kh' := blockStart blocks 8 + 1 + (2 * p' + 1)) (by simp [stepHead]; omega)
      have hst18 : microStep opIdx (symProg.getD opIdx .haltReject) 18
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
          (if hk1 : blockStart blocks 8 + 1 + (2 * p' + 1) < k + 1 then
            wtp ⟨blockStart blocks 8 + 1 + (2 * p' + 1), hk1⟩ else .blank) =
          ⟨.zero, .stay, .stay, .right, .internal 17⟩ := by
        rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
      have hupd : (if hk1 : blockStart blocks 8 + 1 + (2 * p' + 1) < k + 1 then
          Function.update wtp ⟨blockStart blocks 8 + 1 + (2 * p' + 1), hk1⟩ .zero
          else wtp) = wtp1 := by
        rw [dif_pos hk1_o]
        have hset := symTapeOfList_set_block_cell blocks (midB p') .zero
          (idx := 8) (j := 2 * p' + 1) (hmid_bs p' 8)
          (by rw [hmid_len]; exact hlen8)
          (B := baseClearAt st.base bm p')
          (by dsimp only [midB]; exact List.getElem_set_self hlen8)
          (by rw [baseClearAt_length]; omega) (baseClearAt_set_zero st.base bm hp_le) hk1_o
        dsimp only [wtp, wtp1, midB] at hset ⊢
        rw [hset, List.set_set]
      have hsim18 := simStep_int (h := h) (data := data) htot xData yAssign hop
        (s := 18) (s' := 17) (by unfold microStride; decide) (by unfold microStride; decide)
        wtp wtp1 .zero .stay .stay .right hst18 (dh := dh) (wh := wh) rfl rfl
        (kh := blockStart blocks 8 + 1 + (2 * p' + 1))
        (kh' := blockStart blocks 8 + 1 + 2 * (p' + 1)) (by simp [stepHead]; omega) hupd
      exact (hih.trans hsim17).trans hsim18
  have hloop_end := hloop (st.base.length + 1) le_rfl
  rw [hmid_end] at hloop_end
  set wtN := symTapeOfList k (flattenBlocks blocksN)
  have hbsN : ∀ j, blockStart blocksN j = blockStart blocks j := by
    intro j; rw [← hmid_end, hmid_bs]
  have hlenN : 8 < blocksN.length := by rw [← hmid_end, hmid_len]; exact hlen8
  have h8N_blk : blocksN[8] = baseBlockList st.base false none := by
    unfold blocksN SymTMState.toBlocks; simp
  have hk1_b9 : blockStart blocks 9 < k + 1 := by omega
  have hwb9 : wtN ⟨blockStart blocks 9, hk1_b9⟩ = .blank := by
    have hfin : (⟨blockStart blocks 9, hk1_b9⟩ : Fin (k + 1)) =
        ⟨blockStart blocksN 9, by rw [hbsN]; exact hk1_b9⟩ :=
      Fin.ext (by dsimp only; exact (hbsN 9).symm)
    dsimp only [wtN]
    rw [hfin]
    exact symTapeOfList_flatten_blank blocksN (i := 9)
      (by dsimp only [blocksN]; rw [toBlocks_length]; split_ifs <;> omega)
      (by rw [hbsN]; exact hk1_b9)
  have hst17_end : microStep opIdx (symProg.getD opIdx .haltReject) 17
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) .blank =
      ⟨.blank, .stay, .stay, .left, .internal 19⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
  have hsim17_end := simStep_int_same (h := h) (data := data) htot xData yAssign hop
    (s := 17) (s' := 19) (by unfold microStride; decide) (by unfold microStride; decide)
    wtN hk1_b9 .blank hwb9 .stay .stay .left hst17_end (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks 8 + 2 * (st.base.length + 1))
    (by rw [hb8_succ]; simp [stepHead])
  have hback : ∀ u ≤ 2 * (st.base.length + 1),
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + 19, dh, wh,
          blockStart blocks 8 + 2 * (st.base.length + 1), wtN⟩
        ⟨opIdx * microStride + 19, dh, wh,
          blockStart blocks 8 + (2 * (st.base.length + 1) - u), wtN⟩ u := by
    intro u
    induction u with
    | zero => intro _; simp only [Nat.sub_zero]; exact Simulates.refl _
    | succ u' ih =>
      intro hu'
      have hu_lt : u' < 2 * (st.base.length + 1) := by omega
      have hih := ih (Nat.le_of_lt hu_lt)
      have hk1_u : blockStart blocks 8 + (2 * (st.base.length + 1) - u') < k + 1 := by omega
      have hcell_u : wtN ⟨blockStart blocks 8 + (2 * (st.base.length + 1) - u'), hk1_u⟩ ≠
          .blank := by
        have hfin : (⟨blockStart blocks 8 + (2 * (st.base.length + 1) - u'), hk1_u⟩ :
            Fin (k + 1)) = ⟨blockStart blocksN 8 + 1 +
              (2 * (st.base.length + 1) - 1 - u'), by rw [hbsN]; omega⟩ :=
          Fin.ext (by dsimp only; rw [hbsN]; omega)
        dsimp only [wtN]
        rw [hfin, symTapeOfList_flatten_cell blocksN hlenN
          (by rw [h8N_blk, baseBlockList_length]; omega) (by rw [hbsN]; omega)]
        exact (hvN _ (List.getElem_mem hlenN)).2 _ (List.getElem_mem _)
      have hst19 : microStep opIdx (symProg.getD opIdx .haltReject) 19
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
          (wtN ⟨blockStart blocks 8 + (2 * (st.base.length + 1) - u'), hk1_u⟩) =
          ⟨wtN ⟨blockStart blocks 8 + (2 * (st.base.length + 1) - u'), hk1_u⟩,
            .stay, .stay, .left, .internal 19⟩ := by
        rw [hop_eq]; dsimp only [microStep, fwdChain]; simp [hcell_u]
      have hsim19 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
        (s := 19) (s' := 19) (by unfold microStride; decide) (by unfold microStride; decide)
        wtN hk1_u .stay .stay .left hst19 (dh := dh) (wh := wh) rfl rfl
        (kh' := blockStart blocks 8 + (2 * (st.base.length + 1) - (u' + 1)))
        (by simp [stepHead]; omega)
      exact hih.trans hsim19
  have hback_end := hback (2 * (st.base.length + 1)) le_rfl
  simp only [Nat.sub_self, Nat.add_zero] at hback_end
  have hwb8 : wtN ⟨blockStart blocks 8, hk1_b8⟩ = .blank := by
    have hfin : (⟨blockStart blocks 8, hk1_b8⟩ : Fin (k + 1)) =
        ⟨blockStart blocksN 8, by rw [hbsN]; exact hk1_b8⟩ :=
      Fin.ext (by dsimp only; exact (hbsN 8).symm)
    dsimp only [wtN]
    rw [hfin]
    exact symTapeOfList_flatten_blank blocksN (i := 8) (by omega) (by rw [hbsN]; exact hk1_b8)
  have hst19_end : microStep opIdx (symProg.getD opIdx .haltReject) 19
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) .blank =
      ⟨.blank, .stay, .stay, .right, .internal 20⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
  have hsim19_end := simStep_int_same (h := h) (data := data) htot xData yAssign hop
    (s := 19) (s' := 20) (by unfold microStride; decide) (by unfold microStride; decide)
    wtN hk1_b8 .blank hwb8 .stay .stay .right hst19_end (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks 8 + 1) (by simp [stepHead]; omega)
  have hk1_c0 : blockStart blocks 8 + 1 < k + 1 := by omega
  have hk1_c1 : blockStart blocks 8 + 2 < k + 1 := by omega
  have hst20 : microStep opIdx (symProg.getD opIdx .haltReject) 20
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (wtN ⟨blockStart blocks 8 + 1, hk1_c0⟩) =
      ⟨wtN ⟨blockStart blocks 8 + 1, hk1_c0⟩, .stay, .stay, .right, .internal 21⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
  have hsim20 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
    (s := 20) (s' := 21) (by unfold microStride; decide) (by unfold microStride; decide)
    wtN hk1_c0 .stay .stay .right hst20 (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks 8 + 2) (by simp [stepHead]; omega)
  set wt' := symTapeOfList k (flattenBlocks blocks')
  have hst21 : microStep opIdx (symProg.getD opIdx .haltReject) 21
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks 8 + 2 < k + 1 then
        wtN ⟨blockStart blocks 8 + 2, hk1⟩ else .blank) =
      ⟨.one, .stay, .stay, .left, .internal 22⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
  have hupd : (if hk1 : blockStart blocks 8 + 2 < k + 1 then
      Function.update wtN ⟨blockStart blocks 8 + 2, hk1⟩ .one else wtN) = wt' := by
    rw [dif_pos hk1_c1]
    have hfin : (⟨blockStart blocks 8 + 2, hk1_c1⟩ : Fin (k + 1)) =
        ⟨blockStart blocks 8 + 1 + (2 * 0 + 1), hk1_c1⟩ :=
      Fin.ext (by simp)
    have hset := symTapeOfList_set_block_cell blocks blocksN .one (idx := 8) (j := 2 * 0 + 1)
      (hbsN 8) hlenN h8N_blk (by rw [baseBlockList_length]; omega)
      (baseBlockList_set_mark st.base (Nat.zero_le _)) hk1_c1
    dsimp only [wtN, wt']
    rw [hfin, hset]
    congr 2
  have hsim21 := simStep_int (h := h) (data := data) htot xData yAssign hop
    (s := 21) (s' := 22) (by unfold microStride; decide) (by unfold microStride; decide)
    wtN wt' .one .stay .stay .left hst21 (dh := dh) (wh := wh) rfl rfl
    (kh := blockStart blocks 8 + 2) (kh' := blockStart blocks 8 + 1)
    (by simp [stepHead]) hupd
  have hst22 : microStep opIdx (symProg.getD opIdx .haltReject) 22
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (wt' ⟨blockStart blocks 8 + 1, hk1_c0⟩) =
      ⟨wt' ⟨blockStart blocks 8 + 1, hk1_c0⟩, .stay, .stay, .left, .internal 23⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
  have hsim22 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
    (s := 22) (s' := 23) (by unfold microStride; decide) (by unfold microStride; decide)
    wt' hk1_c0 .stay .stay .left hst22 (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks 8) (by simp [stepHead])
  have hv' := SymTMState.toBlocks_valid hl1 st false (some 0) lm
  have hbs' : ∀ j, blockStart blocks' j = blockStart blocks j := by
    intro j
    have hset := blockStart_set_same_len blocksN (baseBlockList st.base false (some 0)) hlenN
      (by rw [h8N_blk, baseBlockList_length, baseBlockList_length]) j
    have heq : blocksN.set 8 (baseBlockList st.base false (some 0)) = blocks' :=
      toBlocks_set_base l st false none lm st.base false (some 0)
    rw [heq] at hset
    rw [hset, hbsN]
  have hret := run_retChain_lt (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 23 8 (.jumpOp (opIdx + 1)) (by unfold microStride; decide)
    (symNextAbs_jumpOp_lt hop1) (by decide)
    (fun s hs _ _ wks => by
      dsimp only [microStep]
      rw [fwdChain_none_of_ge 8 16 (23 + s) _ (by omega)]
      dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), show 23 + s - 23 = s by omega])
    blocks' hv' (a := 0) (by dsimp only [blocks']; rw [toBlocks_length]; split_ifs <;> omega)
    (by rw [hbs', Nat.zero_add]; exact le_trans (blockStart_mono (by omega : 8 ≤ 9)) hk9)
    dh wh hdh hwh
  have hret' := retChain_b_to_zero hret
  rw [hbs' 8] at hret'
  have hloop_end' : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + 17, dh, wh, blockStart blocks 8 + 1, wt0⟩
      ⟨opIdx * microStride + 17, dh, wh, blockStart blocks 9, wtN⟩
      (2 * (st.base.length + 1)) := by
    rw [hb8_succ, show blockStart blocks 8 + 2 * (st.base.length + 1) + 1 =
      blockStart blocks 8 + 1 + 2 * (st.base.length + 1) by omega]
    exact hloop_end
  have hfin_chain := ((((((((hfwd'.trans hsim16).trans hloop_end').trans hsim17_end).trans
    hback_end).trans hsim19_end).trans hsim20).trans hsim21).trans hsim22).trans hret'
  exact hfin_chain.mono (by omega)

lemma run_advanceBaseMark {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen) (hop1 : opIdx + 1 < symProgLen)
    (hop_eq : symProg.getD opIdx .haltReject = .advanceBaseMark)
    {l dh : ℕ} (hl1 : 1 ≤ l) (st : SymTMState) {m : ℕ} (hm : m < st.base.length)
    (lm : Option ℕ) (hdh : dh ≤ d + 1) {wh : ℕ} (hwh : wh ≤ k + 1)
    (hk_len : blockStart (st.toBlocks l false (some m) lm) 9 ≤ k) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (st.toBlocks l false (some m) lm))⟩
      ⟨(opIdx + 1) * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (st.toBlocks l false (some (m + 1)) lm))⟩
      (4 * blockStart (st.toBlocks l false (some m) lm) 8 + 4 * m + 46) := by
  intro prog
  set blocks := st.toBlocks l false (some m) lm
  set blocksN := st.toBlocks l false none lm
  set blocks' := st.toBlocks l false (some (m + 1)) lm
  have hv := SymTMState.toBlocks_valid hl1 st false (some m) lm
  have hv' := SymTMState.toBlocks_valid hl1 st false (some (m + 1)) lm
  have hblen : blocks.length = if st.lib = [] then 9 else 10 :=
    toBlocks_length l st false (some m) lm
  have hlen8 : 8 < blocks.length := by rw [hblen]; split_ifs <;> omega
  have h8_blk : blocks[8] = baseBlockList st.base false (some m) := by
    unfold blocks SymTMState.toBlocks; simp
  have hb8_succ : blockStart blocks 9 = blockStart blocks 8 + 2 * (st.base.length + 1) + 1 := by
    rw [blockStart_succ hlen8, h8_blk, baseBlockList_length]
  have hk9 : blockStart blocks 9 ≤ k := hk_len
  have hfwd := run_fwdChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 0 8 16 (by unfold microStride; decide) (by unfold microStride; decide)
    (fun s hs _ _ wks stf hf => by
      dsimp only [microStep]; rw [Nat.zero_add, hf]
      rcases stf with ⟨w, md, mw, mk, nx⟩
      cases nx with | internal _ => simp only [Nat.zero_add] | _ => rfl)
    blocks hv (a := 0) (by omega)
    (le_trans (blockStart_mono (by omega : 8 ≤ 9)) hk9) dh wh hdh hwh
  have hfwd' := fwdChain_zero_to_b hfwd
  set wt0 := symTapeOfList k (flattenBlocks blocks)
  have hk1_b8 : blockStart blocks 8 < k + 1 := by omega
  have hst16 : microStep opIdx (symProg.getD opIdx .haltReject) 16
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (wt0 ⟨blockStart blocks 8, hk1_b8⟩) =
      ⟨wt0 ⟨blockStart blocks 8, hk1_b8⟩, .stay, .stay, .right, .internal 17⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
  have hsim16 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
    (s := 16) (s' := 17) (by unfold microStride; decide) (by unfold microStride; decide)
    wt0 hk1_b8 .stay .stay .right hst16 (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks 8 + 1) (by simp [stepHead]; omega)
  have hscan : ∀ i ≤ m,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + 17, dh, wh, blockStart blocks 8 + 1, wt0⟩
        ⟨opIdx * microStride + 17, dh, wh, blockStart blocks 8 + 1 + 2 * i, wt0⟩ (2 * i) := by
    intro i
    induction i with
    | zero => intro _; simp only [Nat.mul_zero, Nat.add_zero]; exact Simulates.refl _
    | succ i' ih =>
      intro hi'
      have hi_lt : i' < m := by omega
      have hih := ih (Nat.le_of_lt hi_lt)
      have hk1_e : blockStart blocks 8 + 1 + 2 * i' < k + 1 := by omega
      have hk1_o : blockStart blocks 8 + 1 + (2 * i' + 1) < k + 1 := by omega
      have hcell_o : wt0 ⟨blockStart blocks 8 + 1 + (2 * i' + 1), hk1_o⟩ = .zero := by
        dsimp only [wt0]
        rw [symTapeOfList_block_cell blocks blocks rfl hlen8 h8_blk
          (by rw [baseBlockList_length]; omega) hk1_o,
          baseBlockList_getElem_odd _ _ _ (by omega), if_neg (by simp; omega)]
      have hst17 : microStep opIdx (symProg.getD opIdx .haltReject) 17
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
          (wt0 ⟨blockStart blocks 8 + 1 + 2 * i', hk1_e⟩) =
          ⟨wt0 ⟨blockStart blocks 8 + 1 + 2 * i', hk1_e⟩, .stay, .stay, .right,
            .internal 18⟩ := by
        rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
      have hsim17 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
        (s := 17) (s' := 18) (by unfold microStride; decide) (by unfold microStride; decide)
        wt0 hk1_e .stay .stay .right hst17 (dh := dh) (wh := wh) rfl rfl
        (kh' := blockStart blocks 8 + 1 + (2 * i' + 1)) (by simp [stepHead]; omega)
      have hst18 : microStep opIdx (symProg.getD opIdx .haltReject) 18
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) .zero =
          ⟨.zero, .stay, .stay, .right, .internal 17⟩ := by
        rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
      have hsim18 := simStep_int_same (h := h) (data := data) htot xData yAssign hop
        (s := 18) (s' := 17) (by unfold microStride; decide) (by unfold microStride; decide)
        wt0 hk1_o .zero hcell_o .stay .stay .right hst18 (dh := dh) (wh := wh) rfl rfl
        (kh' := blockStart blocks 8 + 1 + 2 * (i' + 1)) (by simp [stepHead]; omega)
      exact (hih.trans hsim17).trans hsim18
  have hscan_m := hscan m le_rfl
  have hk1_me : blockStart blocks 8 + 1 + 2 * m < k + 1 := by omega
  have hk1_mo : blockStart blocks 8 + 1 + (2 * m + 1) < k + 1 := by omega
  have hk1_ne : blockStart blocks 8 + 1 + 2 * (m + 1) < k + 1 := by omega
  have hk1_no : blockStart blocks 8 + 1 + (2 * (m + 1) + 1) < k + 1 := by omega
  have hcell_mo : wt0 ⟨blockStart blocks 8 + 1 + (2 * m + 1), hk1_mo⟩ = .one := by
    dsimp only [wt0]
    rw [symTapeOfList_block_cell blocks blocks rfl hlen8 h8_blk
      (by rw [baseBlockList_length]; omega) hk1_mo,
      baseBlockList_getElem_odd _ _ _ hm, if_pos rfl]
  have hst17_m : microStep opIdx (symProg.getD opIdx .haltReject) 17
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (wt0 ⟨blockStart blocks 8 + 1 + 2 * m, hk1_me⟩) =
      ⟨wt0 ⟨blockStart blocks 8 + 1 + 2 * m, hk1_me⟩, .stay, .stay, .right, .internal 18⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
  have hsim17_m := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
    (s := 17) (s' := 18) (by unfold microStride; decide) (by unfold microStride; decide)
    wt0 hk1_me .stay .stay .right hst17_m (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks 8 + 1 + (2 * m + 1)) (by simp [stepHead]; omega)
  set wtN := symTapeOfList k (flattenBlocks blocksN)
  have hst18_m : microStep opIdx (symProg.getD opIdx .haltReject) 18
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks 8 + 1 + (2 * m + 1) < k + 1 then
        wt0 ⟨blockStart blocks 8 + 1 + (2 * m + 1), hk1⟩ else .blank) =
      ⟨.zero, .stay, .stay, .right, .internal 19⟩ := by
    rw [hop_eq, dif_pos hk1_mo, hcell_mo]; dsimp only [microStep, fwdChain]; simp
  have hupdN : (if hk1 : blockStart blocks 8 + 1 + (2 * m + 1) < k + 1 then
      Function.update wt0 ⟨blockStart blocks 8 + 1 + (2 * m + 1), hk1⟩ .zero else wt0) = wtN := by
    rw [dif_pos hk1_mo]
    have hset := symTapeOfList_set_block_cell blocks blocks .zero
      (idx := 8) (j := 2 * m + 1) rfl hlen8 h8_blk
      (by rw [baseBlockList_length]; omega) (baseBlockList_clear_mark st.base (by omega)) hk1_mo
    dsimp only [wt0, wtN]
    rw [hset, toBlocks_set_base]
  have hsim18_m := simStep_int (h := h) (data := data) htot xData yAssign hop
    (s := 18) (s' := 19) (by unfold microStride; decide) (by unfold microStride; decide)
    wt0 wtN .zero .stay .stay .right hst18_m (dh := dh) (wh := wh) rfl rfl
    (kh := blockStart blocks 8 + 1 + (2 * m + 1))
    (kh' := blockStart blocks 8 + 1 + 2 * (m + 1)) (by simp [stepHead]; omega) hupdN
  have hbsN : ∀ j, blockStart blocksN j = blockStart blocks j := by
    intro j
    have hset := blockStart_set_same_len blocks (baseBlockList st.base false none) hlen8
      (by rw [h8_blk, baseBlockList_length, baseBlockList_length]) j
    rw [toBlocks_set_base] at hset
    exact hset
  have hlenN : 8 < blocksN.length := by
    dsimp only [blocksN]; rw [toBlocks_length]; split_ifs <;> omega
  have h8N_blk : blocksN[8] = baseBlockList st.base false none := by
    unfold blocksN SymTMState.toBlocks; simp
  have hst19 : microStep opIdx (symProg.getD opIdx .haltReject) 19
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (wtN ⟨blockStart blocks 8 + 1 + 2 * (m + 1), hk1_ne⟩) =
      ⟨wtN ⟨blockStart blocks 8 + 1 + 2 * (m + 1), hk1_ne⟩,
        .stay, .stay, .right, .internal 20⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
  have hsim19 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
    (s := 19) (s' := 20) (by unfold microStride; decide) (by unfold microStride; decide)
    wtN hk1_ne .stay .stay .right hst19 (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks 8 + 1 + (2 * (m + 1) + 1)) (by simp [stepHead]; omega)
  set wt' := symTapeOfList k (flattenBlocks blocks')
  have hst20 : microStep opIdx (symProg.getD opIdx .haltReject) 20
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks 8 + 1 + (2 * (m + 1) + 1) < k + 1 then
        wtN ⟨blockStart blocks 8 + 1 + (2 * (m + 1) + 1), hk1⟩ else .blank) =
      ⟨.one, .stay, .stay, .left, .internal 21⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
  have hupd' : (if hk1 : blockStart blocks 8 + 1 + (2 * (m + 1) + 1) < k + 1 then
      Function.update wtN ⟨blockStart blocks 8 + 1 + (2 * (m + 1) + 1), hk1⟩ .one
      else wtN) = wt' := by
    rw [dif_pos hk1_no]
    have hset := symTapeOfList_set_block_cell blocks blocksN .one
      (idx := 8) (j := 2 * (m + 1) + 1) (hbsN 8) hlenN h8N_blk
      (by rw [baseBlockList_length]; omega) (baseBlockList_set_mark st.base (by omega)) hk1_no
    dsimp only [wtN, wt']
    rw [hset]
    congr 2
  have hsim20 := simStep_int (h := h) (data := data) htot xData yAssign hop
    (s := 20) (s' := 21) (by unfold microStride; decide) (by unfold microStride; decide)
    wtN wt' .one .stay .stay .left hst20 (dh := dh) (wh := wh) rfl rfl
    (kh := blockStart blocks 8 + 1 + (2 * (m + 1) + 1))
    (kh' := blockStart blocks 8 + 1 + 2 * (m + 1)) (by simp [stepHead]) hupd'
  have hbs' : ∀ j, blockStart blocks' j = blockStart blocks j := by
    intro j
    have hset := blockStart_set_same_len blocksN (baseBlockList st.base false (some (m + 1))) hlenN
      (by rw [h8N_blk, baseBlockList_length, baseBlockList_length]) j
    have heq : blocksN.set 8 (baseBlockList st.base false (some (m + 1))) = blocks' :=
      toBlocks_set_base l st false none lm st.base false (some (m + 1))
    rw [heq] at hset
    rw [hset, hbsN]
  have hlen' : 8 < blocks'.length := by
    dsimp only [blocks']; rw [toBlocks_length]; split_ifs <;> omega
  have hback : ∀ u ≤ 2 * (m + 1) + 1,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + 21, dh, wh, blockStart blocks 8 + 1 + 2 * (m + 1), wt'⟩
        ⟨opIdx * microStride + 21, dh, wh, blockStart blocks 8 + (2 * (m + 1) + 1 - u), wt'⟩ u := by
    intro u
    induction u with
    | zero => intro _; simp only [Nat.sub_zero]; convert Simulates.refl _ using 2; omega
    | succ u' ih =>
      intro hu'
      have hu_lt : u' < 2 * (m + 1) + 1 := by omega
      have hih := ih (Nat.le_of_lt hu_lt)
      have hk1_u : blockStart blocks 8 + (2 * (m + 1) + 1 - u') < k + 1 := by omega
      have hcell_u : wt' ⟨blockStart blocks 8 + (2 * (m + 1) + 1 - u'), hk1_u⟩ ≠ .blank := by
        have hfin : (⟨blockStart blocks 8 + (2 * (m + 1) + 1 - u'), hk1_u⟩ : Fin (k + 1)) =
            ⟨blockStart blocks' 8 + 1 + (2 * (m + 1) - u'), by rw [hbs']; omega⟩ :=
          Fin.ext (by dsimp only; rw [hbs']; omega)
        dsimp only [wt']
        rw [hfin, symTapeOfList_flatten_cell blocks' hlen'
          (by unfold blocks' SymTMState.toBlocks; simp [baseBlockList_length]; omega)
          (by rw [hbs']; omega)]
        exact (hv' _ (List.getElem_mem hlen')).2 _ (List.getElem_mem _)
      have hst21 : microStep opIdx (symProg.getD opIdx .haltReject) 21
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
          (wt' ⟨blockStart blocks 8 + (2 * (m + 1) + 1 - u'), hk1_u⟩) =
          ⟨wt' ⟨blockStart blocks 8 + (2 * (m + 1) + 1 - u'), hk1_u⟩,
            .stay, .stay, .left, .internal 21⟩ := by
        rw [hop_eq]; dsimp only [microStep, fwdChain]; simp [hcell_u]
      have hsim21 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
        (s := 21) (s' := 21) (by unfold microStride; decide) (by unfold microStride; decide)
        wt' hk1_u .stay .stay .left hst21 (dh := dh) (wh := wh) rfl rfl
        (kh' := blockStart blocks 8 + (2 * (m + 1) + 1 - (u' + 1)))
        (by simp [stepHead]; omega)
      exact hih.trans hsim21
  have hback_end := hback (2 * (m + 1) + 1) le_rfl
  simp only [Nat.sub_self, Nat.add_zero] at hback_end
  have hwb8 : wt' ⟨blockStart blocks 8, hk1_b8⟩ = .blank := by
    have hfin : (⟨blockStart blocks 8, hk1_b8⟩ : Fin (k + 1)) =
        ⟨blockStart blocks' 8, by rw [hbs']; exact hk1_b8⟩ :=
      Fin.ext (by dsimp only; exact (hbs' 8).symm)
    dsimp only [wt']
    rw [hfin]
    exact symTapeOfList_flatten_blank blocks' (i := 8) (by omega) (by rw [hbs']; exact hk1_b8)
  have hst21_end : microStep opIdx (symProg.getD opIdx .haltReject) 21
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) .blank =
      ⟨.blank, .stay, .stay, .stay, .internal 22⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
  have hsim21_end := simStep_int_same (h := h) (data := data) htot xData yAssign hop
    (s := 21) (s' := 22) (by unfold microStride; decide) (by unfold microStride; decide)
    wt' hk1_b8 .blank hwb8 .stay .stay .stay hst21_end (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks 8) rfl
  have hret := run_retChain_lt (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 22 8 (.jumpOp (opIdx + 1)) (by unfold microStride; decide)
    (symNextAbs_jumpOp_lt hop1) (by decide)
    (fun s hs _ _ wks => by
      dsimp only [microStep]
      rw [fwdChain_none_of_ge 8 16 (22 + s) _ (by omega)]
      dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), show 22 + s - 22 = s by omega])
    blocks' hv' (a := 0) (by dsimp only [blocks']; rw [toBlocks_length]; split_ifs <;> omega)
    (by rw [hbs', Nat.zero_add]; exact le_trans (blockStart_mono (by omega : 8 ≤ 9)) hk9)
    dh wh hdh hwh
  have hret' := retChain_b_to_zero hret
  rw [hbs' 8] at hret'
  have hfin_chain := ((((((((hfwd'.trans hsim16).trans hscan_m).trans hsim17_m).trans
    hsim18_m).trans hsim19).trans hsim20).trans hback_end).trans hsim21_end).trans hret'
  exact hfin_chain.mono (by omega)

private lemma run_writeFlagSplit {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen) (hop1 : opIdx + 1 < symProgLen)
    (off : ℕ) (f : Fin 5) (hoff : off + 2 * f.val + 3 ≤ microStride) (bit : Bool)
    (htrans : ∀ s ≤ 2 * f.val + 2, ∀ ds ws wks,
      microStep opIdx (symProg.getD opIdx .haltReject) (off + s) ds ws wks =
        writeFlagHelper off f bit (.jumpOp (opIdx + 1)) s wks)
    {l dh wh : ℕ} (st : SymTMState) (t : Bool) (bm lm : Option ℕ)
    (_hdh : dh ≤ d + 1) (_hwh : wh ≤ k + 1) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let st' : SymTMState := { st with flags := Function.update st.flags f bit }
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride + off, dh, wh, 0,
        symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm))⟩
      ⟨(opIdx + 1) * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))⟩
      (2 * (f.val + 1) + 1) := by
  intro prog st'
  have ⟨_, _, hk6⟩ := hl_pos_of_htot htot
  have hf_lt : f.val < 5 := f.isLt
  set n := f.val + 1
  set wt := symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm))
  set wt' := symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))
  have hwf_fwd : ∀ j ≤ n,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + off, dh, wh, 0, wt⟩
        ⟨opIdx * microStride + (off + j), dh, wh, j, wt⟩ j := by
    intro j
    induction j with
    | zero => intro _; simp only [Nat.add_zero]; exact Simulates.refl _
    | succ j' ih =>
      intro hj'
      have hih := ih (by omega)
      have hk1 : j' < k + 1 := by omega
      have hst : microStep opIdx (symProg.getD opIdx .haltReject) (off + j')
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
          (wt ⟨j', hk1⟩) =
          ⟨wt ⟨j', hk1⟩, .stay, .stay, .right, .internal (off + j' + 1)⟩ := by
        rw [htrans j' (by omega)]
        simp [writeFlagHelper, n, show j' < n by omega, Nat.add_assoc]
      have hsim := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
        (s := off + j') (s' := off + j' + 1) (by omega) (by omega)
        wt hk1 .stay .stay .right hst (dh := dh) (wh := wh) rfl rfl
        (kh' := j' + 1) (by simp [stepHead]; omega)
      simpa [Nat.add_assoc] using hih.trans hsim
  have hwf_n := hwf_fwd n le_rfl
  have hk_n : n < k + 1 := by omega
  have hst_w : microStep opIdx (symProg.getD opIdx .haltReject) (off + n)
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if hk1 : n < k + 1 then wt ⟨n, hk1⟩ else .blank) =
      ⟨if bit then .one else .zero, .stay, .stay, .left, .internal (off + n + 1)⟩ := by
    rw [dif_pos hk_n, htrans n (by omega)]
    simp [writeFlagHelper, n, Nat.add_assoc]
  have hupd_w : (if hk1 : n < k + 1 then
      Function.update wt ⟨n, hk1⟩ (if bit then .one else .zero) else wt) = wt' := by
    rw [dif_pos hk_n]
    have hfn : (⟨n, hk_n⟩ : Fin (k + 1)) = ⟨1 + f.val, by omega⟩ :=
      Fin.ext (by simp [n, Nat.add_comm])
    rw [hfn]
    exact toBlocks_update_flag (l := l) hk6 st t bm lm f bit
  have hsim_w := simStep_int (h := h) (data := data) htot xData yAssign hop
    (s := off + n) (s' := off + n + 1) (by omega) (by omega)
    wt wt' (if bit then .one else .zero) .stay .stay .left hst_w (dh := dh) (wh := wh)
    rfl rfl (kh := n) (kh' := f.val) (by simp [stepHead, n]) hupd_w
  have hwf_bwd : ∀ j ≤ f.val,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + (off + n + 1), dh, wh, f.val, wt'⟩
        ⟨opIdx * microStride + (off + n + 1 + j), dh, wh, f.val - j, wt'⟩ j := by
    intro j
    induction j with
    | zero => intro _; simp only [Nat.add_zero, Nat.sub_zero]; exact Simulates.refl _
    | succ j' ih =>
      intro hj'
      have hih := ih (by omega)
      have hk1 : f.val - j' < k + 1 := by omega
      have hst : microStep opIdx (symProg.getD opIdx .haltReject) (off + n + 1 + j')
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
          (wt' ⟨f.val - j', hk1⟩) =
          ⟨wt' ⟨f.val - j', hk1⟩, .stay, .stay, .left, .internal (off + n + 1 + j' + 1)⟩ := by
        rw [show off + n + 1 + j' = off + (n + 1 + j') by omega, htrans (n + 1 + j') (by omega)]
        dsimp only [writeFlagHelper]
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      have hsim := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
        (s := off + n + 1 + j') (s' := off + n + 1 + j' + 1) (by omega) (by omega)
        wt' hk1 .stay .stay .left hst (dh := dh) (wh := wh) rfl rfl
        (kh' := f.val - (j' + 1)) (by simp [stepHead, show f.val - j' ≠ 0 by omega]; omega)
      simpa [Nat.add_assoc] using hih.trans hsim
  have hwf_bf := hwf_bwd f.val le_rfl
  rw [Nat.sub_self] at hwf_bf
  have hk_0 : 0 < k + 1 := by omega
  have hst_done : microStep opIdx (symProg.getD opIdx .haltReject) (off + (n + 1 + f.val))
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if hk1 : 0 < k + 1 then wt' ⟨0, hk1⟩ else .blank) =
      ⟨if hk1 : 0 < k + 1 then wt' ⟨0, hk1⟩ else .blank,
        .stay, .stay, .stay, .jumpOp (opIdx + 1)⟩ := by
    rw [htrans (n + 1 + f.val) (by omega)]
    dsimp only [writeFlagHelper]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hsim_done := simStep_jumpOp (h := h) (data := data) htot xData yAssign hop
    (s := off + (n + 1 + f.val)) (by omega) hop1 wt' wt' _ .stay .stay .stay hst_done
    (dh := dh) (wh := wh) rfl rfl (kh := 0) (kh' := 0) rfl
    (by rw [dif_pos hk_0, dif_pos hk_0, Function.update_eq_self])
  rw [show off + n + 1 + f.val = off + (n + 1 + f.val) by omega] at hwf_bf
  exact (((hwf_n.trans hsim_w).trans hwf_bf).trans hsim_done).mono (by omega)

lemma run_readMarkedBaseToB1 {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen) (hop1 : opIdx + 1 < symProgLen)
    (hop_eq : symProg.getD opIdx .haltReject = .readMarkedBaseToB1)
    {l dh : ℕ} (hl1 : 1 ≤ l) (st : SymTMState) {m : ℕ} (hm : m < st.base.length)
    (lm : Option ℕ) (hdh : dh ≤ d + 1) {wh : ℕ} (hwh : wh ≤ k + 1)
    (hk_len : blockStart (st.toBlocks l false (some m) lm) 9 ≤ k) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let st' : SymTMState := { st with flags := Function.update st.flags 3 st.base[m] }
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (st.toBlocks l false (some m) lm))⟩
      ⟨(opIdx + 1) * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (st'.toBlocks l false (some m) lm))⟩
      (4 * blockStart (st.toBlocks l false (some m) lm) 8 + 4 * m + 48) := by
  intro prog st'
  set blocks := st.toBlocks l false (some m) lm
  have hv := SymTMState.toBlocks_valid hl1 st false (some m) lm
  have hblen : blocks.length = if st.lib = [] then 9 else 10 :=
    toBlocks_length l st false (some m) lm
  have hlen8 : 8 < blocks.length := by rw [hblen]; split_ifs <;> omega
  have h8_blk : blocks[8] = baseBlockList st.base false (some m) := by
    unfold blocks SymTMState.toBlocks; simp
  have hb8_succ : blockStart blocks 9 = blockStart blocks 8 + 2 * (st.base.length + 1) + 1 := by
    rw [blockStart_succ hlen8, h8_blk, baseBlockList_length]
  have hk9 : blockStart blocks 9 ≤ k := hk_len
  have hfwd := run_fwdChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 0 8 16 (by unfold microStride; decide) (by unfold microStride; decide)
    (fun s hs _ _ wks stf hf => by
      dsimp only [microStep]; rw [Nat.zero_add, hf]
      rcases stf with ⟨w, md, mw, mk, nx⟩
      cases nx with | internal _ => simp only [Nat.zero_add] | _ => rfl)
    blocks hv (a := 0) (by omega)
    (le_trans (blockStart_mono (by omega : 8 ≤ 9)) hk9) dh wh hdh hwh
  have hfwd' := fwdChain_zero_to_b hfwd
  set wt := symTapeOfList k (flattenBlocks blocks)
  have hk1_b8 : blockStart blocks 8 < k + 1 := by omega
  have hst16 : microStep opIdx (symProg.getD opIdx .haltReject) 16
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (wt ⟨blockStart blocks 8, hk1_b8⟩) =
      ⟨wt ⟨blockStart blocks 8, hk1_b8⟩, .stay, .stay, .right, .internal 17⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
  have hsim16 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
    (s := 16) (s' := 17) (by unfold microStride; decide) (by unfold microStride; decide)
    wt hk1_b8 .stay .stay .right hst16 (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks 8 + 1) (by simp [stepHead]; omega)
  have hscan : ∀ i ≤ m,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + 17, dh, wh, blockStart blocks 8 + 1, wt⟩
        ⟨opIdx * microStride + 17, dh, wh, blockStart blocks 8 + 1 + 2 * i, wt⟩ (2 * i) := by
    intro i
    induction i with
    | zero => intro _; simp only [Nat.mul_zero, Nat.add_zero]; exact Simulates.refl _
    | succ i' ih =>
      intro hi'
      have hi_lt : i' < m := by omega
      have hih := ih (Nat.le_of_lt hi_lt)
      have hk1_e : blockStart blocks 8 + 1 + 2 * i' < k + 1 := by omega
      have hk1_o : blockStart blocks 8 + 1 + (2 * i' + 1) < k + 1 := by omega
      have hcell_e : wt ⟨blockStart blocks 8 + 1 + 2 * i', hk1_e⟩ =
          if st.base[i']'(by omega) then .one else .zero := by
        dsimp only [wt]
        rw [symTapeOfList_block_cell blocks blocks rfl hlen8 h8_blk
          (by rw [baseBlockList_length]; omega) hk1_e,
          baseBlockList_getElem_even _ _ _ (by omega)]
      have hcell_o : wt ⟨blockStart blocks 8 + 1 + (2 * i' + 1), hk1_o⟩ = .zero := by
        dsimp only [wt]
        rw [symTapeOfList_block_cell blocks blocks rfl hlen8 h8_blk
          (by rw [baseBlockList_length]; omega) hk1_o,
          baseBlockList_getElem_odd _ _ _ (by omega), if_neg (by simp; omega)]
      have hst17 : microStep opIdx (symProg.getD opIdx .haltReject) 17
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
          (wt ⟨blockStart blocks 8 + 1 + 2 * i', hk1_e⟩) =
          ⟨wt ⟨blockStart blocks 8 + 1 + 2 * i', hk1_e⟩, .stay, .stay, .right,
            .internal (if st.base[i']'(by omega) then 19 else 18)⟩ := by
        rw [hop_eq, hcell_e]; dsimp only [microStep, fwdChain]
        cases st.base[i'] <;> simp
      have hsim17 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
        (s := 17) (s' := if st.base[i']'(by omega) then 19 else 18)
        (by unfold microStride; decide)
        (by cases st.base[i'] <;> unfold microStride <;> decide)
        wt hk1_e .stay .stay .right hst17 (dh := dh) (wh := wh) rfl rfl
        (kh' := blockStart blocks 8 + 1 + (2 * i' + 1)) (by simp [stepHead]; omega)
      have hst18 : microStep opIdx (symProg.getD opIdx .haltReject)
          (if st.base[i']'(by omega) then 19 else 18)
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) .zero =
          ⟨.zero, .stay, .stay, .right, .internal 17⟩ := by
        rw [hop_eq]; dsimp only [microStep, fwdChain]
        cases st.base[i'] <;> simp
      have hsim18 := simStep_int_same (h := h) (data := data) htot xData yAssign hop
        (s := if st.base[i']'(by omega) then 19 else 18) (s' := 17)
        (by cases st.base[i'] <;> unfold microStride <;> decide) (by unfold microStride; decide)
        wt hk1_o .zero hcell_o .stay .stay .right hst18 (dh := dh) (wh := wh) rfl rfl
        (kh' := blockStart blocks 8 + 1 + 2 * (i' + 1)) (by simp [stepHead]; omega)
      exact (hih.trans hsim17).trans hsim18
  have hscan_m := hscan m le_rfl
  have hk1_me : blockStart blocks 8 + 1 + 2 * m < k + 1 := by omega
  have hk1_mo : blockStart blocks 8 + 1 + (2 * m + 1) < k + 1 := by omega
  have hcell_me : wt ⟨blockStart blocks 8 + 1 + 2 * m, hk1_me⟩ =
      if st.base[m] then .one else .zero := by
    dsimp only [wt]
    rw [symTapeOfList_block_cell blocks blocks rfl hlen8 h8_blk
      (by rw [baseBlockList_length]; omega) hk1_me,
      baseBlockList_getElem_even _ _ _ hm]
  have hcell_mo : wt ⟨blockStart blocks 8 + 1 + (2 * m + 1), hk1_mo⟩ = .one := by
    dsimp only [wt]
    rw [symTapeOfList_block_cell blocks blocks rfl hlen8 h8_blk
      (by rw [baseBlockList_length]; omega) hk1_mo,
      baseBlockList_getElem_odd _ _ _ hm, if_pos rfl]
  have hst17_m : microStep opIdx (symProg.getD opIdx .haltReject) 17
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (wt ⟨blockStart blocks 8 + 1 + 2 * m, hk1_me⟩) =
      ⟨wt ⟨blockStart blocks 8 + 1 + 2 * m, hk1_me⟩, .stay, .stay, .right,
        .internal (if st.base[m] then 19 else 18)⟩ := by
    rw [hop_eq, hcell_me]; dsimp only [microStep, fwdChain]
    cases st.base[m] <;> simp
  have hsim17_m := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
    (s := 17) (s' := if st.base[m] then 19 else 18)
    (by unfold microStride; decide)
    (by cases st.base[m] <;> unfold microStride <;> decide)
    wt hk1_me .stay .stay .right hst17_m (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks 8 + 1 + (2 * m + 1)) (by simp [stepHead]; omega)
  have hst18_m : microStep opIdx (symProg.getD opIdx .haltReject)
      (if st.base[m] then 19 else 18)
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) .one =
      ⟨.one, .stay, .stay, .left, .internal (if st.base[m] then 21 else 20)⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]
    cases st.base[m] <;> simp
  have hsim18_m := simStep_int_same (h := h) (data := data) htot xData yAssign hop
    (s := if st.base[m] then 19 else 18) (s' := if st.base[m] then 21 else 20)
    (by cases st.base[m] <;> unfold microStride <;> decide)
    (by cases st.base[m] <;> unfold microStride <;> decide)
    wt hk1_mo .one hcell_mo .stay .stay .left hst18_m (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks 8 + 1 + 2 * m) (by simp [stepHead])
  have hback : ∀ u ≤ 2 * m + 1,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + (if st.base[m] then 21 else 20), dh, wh,
          blockStart blocks 8 + 1 + 2 * m, wt⟩
        ⟨opIdx * microStride + (if st.base[m] then 21 else 20), dh, wh,
          blockStart blocks 8 + (2 * m + 1 - u), wt⟩ u := by
    intro u
    induction u with
    | zero => intro _; simp only [Nat.sub_zero]; convert Simulates.refl _ using 2; omega
    | succ u' ih =>
      intro hu'
      have hu_lt : u' < 2 * m + 1 := by omega
      have hih := ih (Nat.le_of_lt hu_lt)
      have hk1_u : blockStart blocks 8 + (2 * m + 1 - u') < k + 1 := by omega
      have hcell_u : wt ⟨blockStart blocks 8 + (2 * m + 1 - u'), hk1_u⟩ ≠ .blank := by
        have hfin : (⟨blockStart blocks 8 + (2 * m + 1 - u'), hk1_u⟩ : Fin (k + 1)) =
            ⟨blockStart blocks 8 + 1 + (2 * m - u'), by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        dsimp only [wt]
        rw [hfin, symTapeOfList_flatten_cell blocks hlen8
          (by rw [h8_blk, baseBlockList_length]; omega) (by omega)]
        exact (hv _ (List.getElem_mem hlen8)).2 _ (List.getElem_mem _)
      have hst20 : microStep opIdx (symProg.getD opIdx .haltReject)
          (if st.base[m] then 21 else 20)
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
          (wt ⟨blockStart blocks 8 + (2 * m + 1 - u'), hk1_u⟩) =
          ⟨wt ⟨blockStart blocks 8 + (2 * m + 1 - u'), hk1_u⟩,
            .stay, .stay, .left, .internal (if st.base[m] then 21 else 20)⟩ := by
        rw [hop_eq]; dsimp only [microStep, fwdChain]
        cases st.base[m] <;> simp [hcell_u]
      have hsim20 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
        (s := if st.base[m] then 21 else 20) (s' := if st.base[m] then 21 else 20)
        (by cases st.base[m] <;> unfold microStride <;> decide)
        (by cases st.base[m] <;> unfold microStride <;> decide)
        wt hk1_u .stay .stay .left hst20 (dh := dh) (wh := wh) rfl rfl
        (kh' := blockStart blocks 8 + (2 * m + 1 - (u' + 1))) (by simp [stepHead]; omega)
      exact hih.trans hsim20
  have hback_end := hback (2 * m + 1) le_rfl
  simp only [Nat.sub_self, Nat.add_zero] at hback_end
  have hwb8 : wt ⟨blockStart blocks 8, hk1_b8⟩ = .blank := by
    dsimp only [wt]; exact symTapeOfList_flatten_blank blocks (i := 8) (by omega) hk1_b8
  have hst20_end : microStep opIdx (symProg.getD opIdx .haltReject)
      (if st.base[m] then 21 else 20)
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) .blank =
      ⟨.blank, .stay, .stay, .stay, .internal (if st.base[m] then 38 else 22)⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]
    cases st.base[m] <;> simp
  have hsim20_end := simStep_int_same (h := h) (data := data) htot xData yAssign hop
    (s := if st.base[m] then 21 else 20) (s' := if st.base[m] then 38 else 22)
    (by cases st.base[m] <;> unfold microStride <;> decide)
    (by cases st.base[m] <;> unfold microStride <;> decide)
    wt hk1_b8 .blank hwb8 .stay .stay .stay hst20_end (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks 8) rfl
  have hret := run_retChain_lt (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq (if st.base[m] then 38 else 22) 8
    (.internal (if st.base[m] then 63 else 54))
    (by cases st.base[m] <;> unfold microStride <;> decide)
    (symNextAbs_internal_lt hop (by cases st.base[m] <;> unfold microStride <;> decide))
    (by decide)
    (fun s hs _ _ wks => by
      dsimp only [microStep]
      cases hbit : st.base[m]
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [fwdChain_none_of_ge 8 16 (22 + s) _ (by omega)]
        dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_pos (by omega),
          show 22 + s - 22 = s by omega]
      · simp only [↓reduceIte]
        rw [fwdChain_none_of_ge 8 16 (38 + s) _ (by omega)]
        dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
          show 38 + s - 38 = s by omega])
    blocks hv (a := 0) (by omega)
    (by rw [Nat.zero_add]; exact le_trans (blockStart_mono (by omega : 8 ≤ 9)) hk9) dh wh hdh hwh
  have hret' : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + (if st.base[m] then 38 else 22), dh, wh, blockStart blocks 8, wt⟩
      ⟨opIdx * microStride + (if st.base[m] then 63 else 54), dh, wh, 0, wt⟩
      (2 * blockStart blocks 8 + 2 * 8 + 1) := by
    simpa [symNextAbs, blockStart_zero] using hret
  have hwfh_bool : ∀ bval : Bool,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + (if bval then 63 else 54), dh, wh, 0, wt⟩
        ⟨(opIdx + 1) * microStride, dh, wh, 0,
          symTapeOfList k (flattenBlocks
            (({ st with flags := Function.update st.flags 3 bval } : SymTMState).toBlocks
              l false (some m) lm))⟩ 9 := by
    intro bval
    cases bval
    · exact run_writeFlagSplit (h := h) (data := data) htot xData yAssign hop hop1
        54 3 (by unfold microStride; decide) false
        (fun s hs _ _ wks => by
          rw [hop_eq]; dsimp only [microStep]
          rw [fwdChain_none_of_ge 8 16 (54 + s) _ (by omega)]
          dsimp only
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_pos (by omega), show 54 + s - 54 = s by omega])
        st false (some m) lm hdh hwh
    · exact run_writeFlagSplit (h := h) (data := data) htot xData yAssign hop hop1
        63 3 (by unfold microStride; decide) true
        (fun s hs _ _ wks => by
          rw [hop_eq]; dsimp only [microStep]
          rw [fwdChain_none_of_ge 8 16 (63 + s) _ (by omega)]
          dsimp only
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), show 63 + s - 63 = s by omega])
        st false (some m) lm hdh hwh
  have hwfh' := hwfh_bool st.base[m]
  have hfin_chain := ((((((hfwd'.trans hsim16).trans hscan_m).trans hsim17_m).trans
    hsim18_m).trans hback_end).trans hsim20_end).trans (hret'.trans hwfh')
  exact hfin_chain.mono (by omega)

private lemma flattenBlocks_length_eq_blockStart (bs : List (List WorkSym)) :
    (flattenBlocks bs).length = blockStart bs bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [flattenBlocks, blockStart, ih]; omega

private lemma toBlocks_eq_pfx8 (l : ℕ) (st : SymTMState) (t : Bool) (bm lm : Option ℕ)
    (hlib0 : st.lib = []) :
    let pfx8 := (st.toBlocks l false none none).take 8
    pfx8.length = 8 ∧
      st.toBlocks l t bm lm = pfx8 ++ [baseBlockList st.base t bm] := by
  unfold SymTMState.toBlocks
  simp [hlib0]

private lemma loadXIn_loop_aux {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen)
    (hop_eq : symProg.getD opIdx .haltReject = .loadXInToBase)
    (cells0 : List WorkSym) (xs : List Bool) (pos wh : ℕ)
    (hd_pos : pos + (2 * xs.length + 1) ≤ d)
    (hx_pairs : ∀ (i : ℕ) (hi : i < xs.length),
      xData (pos + 2 * i) = true ∧ xData (pos + 2 * i + 1) = xs[i]'hi)
    (hx_end : xData (pos + 2 * xs.length) = false)
    (acc : List WorkSym)
    (hk_end : cells0.length + acc.length + 2 * (xs.length + 1) + 1 ≤ k) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let ext := xs.flatMap (fun b => [if b then WorkSym.one else WorkSym.zero, WorkSym.zero]) ++
      [WorkSym.zero, WorkSym.one]
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride + 17, 1 + pos, wh, 1 + (cells0.length + acc.length),
        symTapeOfList k (cells0 ++ acc)⟩
      ⟨opIdx * microStride + 21, 1 + (pos + (2 * xs.length + 1)), wh,
        1 + (cells0.length + acc.length + ext.length),
        symTapeOfList k (cells0 ++ acc ++ ext)⟩
      (3 * xs.length + 2) := by
  intro prog ext
  induction xs generalizing pos acc with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add] at hd_pos hx_end hk_end ⊢
    rw [Nat.add_zero] at hx_end
    set c1 := cells0 ++ acc
    set c2 := c1 ++ [WorkSym.zero]
    set c3 := c2 ++ [WorkSym.one]
    have hlen1 : c1.length = cells0.length + acc.length := List.length_append
    have hlen2 : c2.length = cells0.length + acc.length + 1 := by
      simp [c2, hlen1]
    have hk1_1 : 1 + c1.length < k + 1 := by omega
    have hk1_2 : 1 + c2.length < k + 1 := by omega
    have hds : readEndmarkedTape xData d (1 + pos) = .bit0 := by
      rw [readEndmarkedTape_at (by omega), hx_end]; rfl
    have hst17 : microStep opIdx (symProg.getD opIdx .haltReject) 17
        (readEndmarkedTape xData d (1 + pos)) (readEndmarkedTape yAssign k wh)
        (if hk1 : 1 + (cells0.length + acc.length) < k + 1 then
          symTapeOfList k c1 ⟨1 + (cells0.length + acc.length), hk1⟩ else .blank) =
        ⟨.zero, .right, .stay, .right, .internal 20⟩ := by
      rw [hop_eq, hds]; dsimp only [microStep, fwdChain]; simp
    have hsim17 := simStep_int (h := h) (data := data) htot xData yAssign hop
      (s := 17) (s' := 20) (by unfold microStride; decide) (by unfold microStride; decide)
      (symTapeOfList k c1) (symTapeOfList k c2) .zero .right .stay .right hst17
      (dh := 1 + pos) (dh' := 1 + (pos + 1)) (by simp [stepHead]; omega) rfl
      (kh := 1 + (cells0.length + acc.length))
      (kh' := 1 + (cells0.length + acc.length + 1))
      (by simp [stepHead]; omega)
      (by
        have hfin : (⟨1 + (cells0.length + acc.length), by omega⟩ : Fin (k + 1)) =
            ⟨1 + c1.length, hk1_1⟩ := Fin.ext (by dsimp only; rw [hlen1])
        rw [dif_pos (by omega), hfin]
        exact symTapeOfList_update_append c1 hk1_1 .zero)
    have hst20 : microStep opIdx (symProg.getD opIdx .haltReject) 20
        (readEndmarkedTape xData d (1 + (pos + 1))) (readEndmarkedTape yAssign k wh)
        (if hk1 : 1 + (cells0.length + acc.length + 1) < k + 1 then
          symTapeOfList k c2 ⟨1 + (cells0.length + acc.length + 1), hk1⟩ else .blank) =
        ⟨.one, .stay, .stay, .right, .internal 21⟩ := by
      rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
    have hsim20 := simStep_int (h := h) (data := data) htot xData yAssign hop
      (s := 20) (s' := 21) (by unfold microStride; decide) (by unfold microStride; decide)
      (symTapeOfList k c2) (symTapeOfList k c3) .one .stay .stay .right hst20
      (dh := 1 + (pos + 1)) (wh := wh) rfl rfl
      (kh := 1 + (cells0.length + acc.length + 1))
      (kh' := 1 + (cells0.length + acc.length + 2))
      (by simp [stepHead]; omega)
      (by
        have hfin : (⟨1 + (cells0.length + acc.length + 1), by rw [← hlen2]; exact hk1_2⟩ :
            Fin (k + 1)) = ⟨1 + c2.length, hk1_2⟩ := Fin.ext (by dsimp only; rw [hlen2])
        rw [dif_pos (by rw [← hlen2]; exact hk1_2), hfin]
        exact symTapeOfList_update_append c2 hk1_2 .one)
    have hc3_eq : c3 = cells0 ++ acc ++ [WorkSym.zero, WorkSym.one] := by
      simp [c3, c2, c1, List.append_assoc]
    rw [hc3_eq] at hsim20
    exact (hsim17.trans hsim20).mono (by simp)
  | cons b0 xs' ih =>
    set bSym : WorkSym := if b0 then .one else .zero
    set c0 := cells0 ++ acc
    set c1 := c0 ++ [bSym]
    set c2 := c1 ++ [WorkSym.zero]
    have hlen0 : c0.length = cells0.length + acc.length := List.length_append
    have hlen1 : c1.length = cells0.length + acc.length + 1 := by simp [c1, hlen0]
    have hk1_0 : 1 + c0.length < k + 1 := by
      rw [hlen0]; simp only [List.length_cons] at hk_end; omega
    have hk1_1 : 1 + c1.length < k + 1 := by
      rw [hlen1]; simp only [List.length_cons] at hk_end; omega
    have hx0 := (hx_pairs 0 (by simp)).1
    have hx1 := (hx_pairs 0 (by simp)).2
    rw [Nat.mul_zero, Nat.add_zero] at hx0 hx1
    have hds0 : readEndmarkedTape xData d (1 + pos) = .bit1 := by
      rw [readEndmarkedTape_at (by simp only [List.length_cons] at hd_pos; omega), hx0]; rfl
    have hds1 : readEndmarkedTape xData d (1 + (pos + 1)) =
        if b0 then .bit1 else .bit0 := by
      rw [readEndmarkedTape_at (by simp only [List.length_cons] at hd_pos; omega), hx1]
      rfl
    have hst17 : microStep opIdx (symProg.getD opIdx .haltReject) 17
        (readEndmarkedTape xData d (1 + pos)) (readEndmarkedTape yAssign k wh)
        (symTapeOfList k c0 ⟨1 + (cells0.length + acc.length), by rw [← hlen0]; exact hk1_0⟩) =
        ⟨symTapeOfList k c0 ⟨1 + (cells0.length + acc.length), by rw [← hlen0]; exact hk1_0⟩,
          .right, .stay, .stay, .internal 18⟩ := by
      rw [hop_eq, hds0]; dsimp only [microStep, fwdChain]; simp
    have hsim17 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
      (s := 17) (s' := 18) (by unfold microStride; decide) (by unfold microStride; decide)
      (symTapeOfList k c0) (by rw [← hlen0]; exact hk1_0) .right .stay .stay hst17
      (dh := 1 + pos) (dh' := 1 + (pos + 1))
      (by simp only [List.length_cons] at hd_pos; simp [stepHead]; omega) rfl
      (kh' := 1 + (cells0.length + acc.length)) rfl
    have hst18 : microStep opIdx (symProg.getD opIdx .haltReject) 18
        (readEndmarkedTape xData d (1 + (pos + 1))) (readEndmarkedTape yAssign k wh)
        (if hk1 : 1 + (cells0.length + acc.length) < k + 1 then
          symTapeOfList k c0 ⟨1 + (cells0.length + acc.length), hk1⟩ else .blank) =
        ⟨bSym, .right, .stay, .right, .internal 19⟩ := by
      rw [hop_eq, hds1]; dsimp only [microStep, fwdChain, bSym]; cases b0 <;> simp
    have hsim18 := simStep_int (h := h) (data := data) htot xData yAssign hop
      (s := 18) (s' := 19) (by unfold microStride; decide) (by unfold microStride; decide)
      (symTapeOfList k c0) (symTapeOfList k c1) bSym .right .stay .right hst18
      (dh := 1 + (pos + 1)) (dh' := 1 + (pos + 2))
      (by simp only [List.length_cons] at hd_pos; simp [stepHead]; omega) rfl
      (kh := 1 + (cells0.length + acc.length))
      (kh' := 1 + (cells0.length + acc.length + 1))
      (by simp only [List.length_cons] at hk_end; simp [stepHead]; omega)
      (by
        have hfin : (⟨1 + (cells0.length + acc.length), by rw [← hlen0]; exact hk1_0⟩ :
            Fin (k + 1)) = ⟨1 + c0.length, hk1_0⟩ := Fin.ext (by dsimp only; rw [hlen0])
        rw [dif_pos (by rw [← hlen0]; exact hk1_0), hfin]
        exact symTapeOfList_update_append c0 hk1_0 bSym)
    have hst19 : microStep opIdx (symProg.getD opIdx .haltReject) 19
        (readEndmarkedTape xData d (1 + (pos + 2))) (readEndmarkedTape yAssign k wh)
        (if hk1 : 1 + (cells0.length + acc.length + 1) < k + 1 then
          symTapeOfList k c1 ⟨1 + (cells0.length + acc.length + 1), hk1⟩ else .blank) =
        ⟨.zero, .stay, .stay, .right, .internal 17⟩ := by
      rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
    have hsim19 := simStep_int (h := h) (data := data) htot xData yAssign hop
      (s := 19) (s' := 17) (by unfold microStride; decide) (by unfold microStride; decide)
      (symTapeOfList k c1) (symTapeOfList k c2) .zero .stay .stay .right hst19
      (dh := 1 + (pos + 2)) (wh := wh) rfl rfl
      (kh := 1 + (cells0.length + acc.length + 1))
      (kh' := 1 + (cells0.length + acc.length + 2))
      (by simp only [List.length_cons] at hk_end; simp [stepHead]; omega)
      (by
        have hfin : (⟨1 + (cells0.length + acc.length + 1), by rw [← hlen1]; exact hk1_1⟩ :
            Fin (k + 1)) = ⟨1 + c1.length, hk1_1⟩ := Fin.ext (by dsimp only; rw [hlen1])
        rw [dif_pos (by rw [← hlen1]; exact hk1_1), hfin]
        exact symTapeOfList_update_append c1 hk1_1 .zero)
    have htail := ih (pos + 2)
      (by simp only [List.length_cons] at hd_pos; omega)
      (fun i hi => by
        have h := hx_pairs (i + 1) (by simp only [List.length_cons]; omega)
        simp only [List.getElem_cons_succ] at h
        rw [show pos + 2 + 2 * i + 1 = pos + 2 * (i + 1) + 1 by omega,
          show pos + 2 + 2 * i = pos + 2 * (i + 1) by omega]
        exact h)
      (by rw [show pos + 2 + 2 * xs'.length = pos + 2 * (b0 :: xs').length by
          simp only [List.length_cons]; omega]; exact hx_end)
      (acc ++ [bSym, .zero])
      (by simp only [List.length_append, List.length_cons, List.length_nil] at hk_end ⊢; omega)
    have hc2_eq : c2 = cells0 ++ (acc ++ [bSym, .zero]) := by
      simp [c2, c1, c0, List.append_assoc]
    have hlen_acc2 : cells0.length + (acc ++ [bSym, WorkSym.zero]).length =
        cells0.length + acc.length + 2 := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    rw [← hc2_eq, hlen_acc2] at htail
    have hcomb := ((hsim17.trans hsim18).trans hsim19).trans htail
    have hlen_eq1 : 1 + (pos + 2 + (2 * xs'.length + 1)) =
        1 + (pos + (2 * (b0 :: xs').length + 1)) := by
      simp only [List.length_cons]; omega
    have hlen_eq2 : 1 + (cells0.length + acc.length + 2 +
        (xs'.flatMap (fun b => [if b then WorkSym.one else WorkSym.zero, WorkSym.zero]) ++
          [WorkSym.zero, WorkSym.one]).length) =
        1 + (cells0.length + acc.length +
          ((b0 :: xs').flatMap (fun b => [if b then WorkSym.one else WorkSym.zero, WorkSym.zero]) ++
            [WorkSym.zero, WorkSym.one]).length) := by
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
      omega
    have htape_eq : c2 ++
        (xs'.flatMap (fun b => [if b then WorkSym.one else WorkSym.zero, WorkSym.zero]) ++
          [WorkSym.zero, WorkSym.one]) =
        cells0 ++ acc ++
          ((b0 :: xs').flatMap (fun b => [if b then WorkSym.one else WorkSym.zero, WorkSym.zero]) ++
            [WorkSym.zero, WorkSym.one]) := by
      simp only [c2, c1, c0, List.flatMap_cons, bSym, List.append_assoc,
        List.cons_append, List.nil_append]
    have hcomb := (hsim17.trans hsim18).trans (hsim19.trans htail)
    rw [hlen_eq1, hlen_eq2, htape_eq] at hcomb
    exact hcomb.mono (by simp only [List.length_cons]; omega)

private lemma flatMap_range_succ_getD (b0 : Bool) (xs' : List Bool) :
    (List.range xs'.length).flatMap (fun x =>
      [if (b0 :: xs').getD (x + 1) false then WorkSym.one else WorkSym.zero,
        if (none : Option ℕ) = some (x + 1) then WorkSym.one else WorkSym.zero]) =
      xs'.flatMap (fun b => [if b then WorkSym.one else WorkSym.zero, WorkSym.zero]) := by
  induction xs' generalizing b0 with
  | nil => simp
  | cons b1 tl ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
      List.flatMap_cons]
    have htl := ih b1
    simpa [List.getD_eq_getElem?_getD, List.getElem?_cons_succ] using htl

private lemma run_loadXInToBase {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen) (hop1 : opIdx + 1 < symProgLen)
    (hop_eq : symProg.getD opIdx .haltReject = .loadXInToBase)
    {l pos : ℕ} (hl1 : 1 ≤ l) (st : SymTMState) (hbase0 : st.base = []) (hlib0 : st.lib = [])
    (lm : Option ℕ) (xs : List Bool)
    (hd_pos : pos + (2 * xs.length + 1) ≤ d)
    (hx_pairs : ∀ (i : ℕ) (hi : i < xs.length),
      xData (pos + 2 * i) = true ∧ xData (pos + 2 * i + 1) = xs[i]'hi)
    (hx_end : xData (pos + 2 * xs.length) = false)
    {wh : ℕ} (hwh : wh ≤ k + 1)
    (hk_len : blockStart ({ st with base := xs }.toBlocks l true none lm) 9 ≤ k) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let st' : SymTMState := { st with base := xs }
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, 1 + pos, wh, 0,
        symTapeOfList k (flattenBlocks (st.toBlocks l false none lm))⟩
      ⟨(opIdx + 1) * microStride, 1 + (pos + (2 * xs.length + 1)), wh, 0,
        symTapeOfList k (flattenBlocks (st'.toBlocks l true none lm))⟩
      (4 * blockStart (st.toBlocks l false none lm) 8 + 7 * xs.length + 46) := by
  intro prog st'
  set blocks := st.toBlocks l false none lm
  set blocks' := st'.toBlocks l true none lm
  have hv := SymTMState.toBlocks_valid hl1 st false none lm
  have hv' := SymTMState.toBlocks_valid hl1 st' true none lm
  have hblen : blocks.length = 9 := by unfold blocks; rw [toBlocks_length, if_pos hlib0]
  have hblen' : blocks'.length = 9 := by
    unfold blocks'; rw [toBlocks_length]; dsimp only [st']; rw [if_pos hlib0]
  obtain ⟨hpfx_len, hblk_eq⟩ := toBlocks_eq_pfx8 l st false none none hlib0
  have hblk_eq' :
      blocks = (st.toBlocks l false none none).take 8 ++ [baseBlockList [] false none] := by
    have heq : st.toBlocks l false none lm = st.toBlocks l false none none := by
      unfold SymTMState.toBlocks; simp [hlib0]
    dsimp only [blocks]; rw [heq]; nth_rw 1 [hblk_eq]; rw [hbase0]
  obtain ⟨_, hblk'_eq⟩ := toBlocks_eq_pfx8 l st' true none lm (by simp [st', hlib0])
  have htake_eq : (st'.toBlocks l false none none).take 8 =
      (st.toBlocks l false none none).take 8 := by
    unfold SymTMState.toBlocks st'; simp [hlib0]
  set pfx8 := (st.toBlocks l false none none).take 8
  have hblk'_eq2 : blocks' = pfx8 ++ [baseBlockList xs true none] := by
    dsimp only [blocks']; rw [hblk'_eq, htake_eq]
  have hbs8 : blockStart blocks 8 = (flattenBlocks pfx8).length := by
    rw [hblk_eq', flattenBlocks_length_eq_blockStart, ← hpfx_len]
    exact blockStart_append_singleton pfx8 _ le_rfl
  have hbs'8 : blockStart blocks' 8 = (flattenBlocks pfx8).length := by
    rw [hblk'_eq2, flattenBlocks_length_eq_blockStart, ← hpfx_len]
    exact blockStart_append_singleton pfx8 _ le_rfl
  have hbs'9 : blockStart blocks' 9 =
      (flattenBlocks pfx8).length + 2 * (xs.length + 1) + 1 := by
    rw [blockStart_succ (by omega : 8 < blocks'.length), hbs'8]
    have h8' : blocks'[8] = baseBlockList xs true none := by
      unfold blocks' st' SymTMState.toBlocks; simp [hlib0]
    rw [h8', baseBlockList_length]
  have hk_pfx : (flattenBlocks pfx8).length + 2 * (xs.length + 1) + 1 ≤ k := by
    rw [← hbs'9]; exact hk_len
  have hk_b8 : blockStart blocks 8 + 2 * (0 + 1) + 1 ≤ k := by rw [hbs8]; omega
  have hfwd := run_fwdChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 0 8 16 (by unfold microStride; decide) (by unfold microStride; decide)
    (fun s hs _ _ wks stf hf => by
      dsimp only [microStep]; rw [Nat.zero_add, hf]
      rcases stf with ⟨w, md, mw, mk, nx⟩
      cases nx with | internal _ => simp only [Nat.zero_add] | _ => rfl)
    blocks hv (a := 0) (by omega) (by rw [hbs8]; omega) (1 + pos) wh (by omega) hwh
  have hfwd' := fwdChain_zero_to_b hfwd
  set wt0 := symTapeOfList k (flattenBlocks blocks)
  have hk1_b8 : blockStart blocks 8 < k + 1 := by omega
  have hst16 : microStep opIdx (symProg.getD opIdx .haltReject) 16
      (readEndmarkedTape xData d (1 + pos)) (readEndmarkedTape yAssign k wh)
      (wt0 ⟨blockStart blocks 8, hk1_b8⟩) =
      ⟨wt0 ⟨blockStart blocks 8, hk1_b8⟩, .stay, .stay, .right, .internal 17⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
  have hsim16 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
    (s := 16) (s' := 17) (by unfold microStride; decide) (by unfold microStride; decide)
    wt0 hk1_b8 .stay .stay .right hst16 (dh := 1 + pos) (wh := wh) rfl rfl
    (kh' := 1 + (flattenBlocks pfx8).length) (by rw [hbs8]; simp [stepHead]; omega)
  have hwt0_pfx : wt0 = symTapeOfList k (flattenBlocks pfx8 ++ [.zero, .zero]) := by
    dsimp only [wt0]
    rw [hblk_eq', flattenBlocks_append_singleton, symTapeOfList_append_blank]
    simp [baseBlockList]
  set wt' := symTapeOfList k (flattenBlocks blocks')
  have hwt'_pfx : wt' = symTapeOfList k (flattenBlocks pfx8 ++ baseBlockList xs true none) := by
    dsimp only [wt']
    rw [hblk'_eq2, flattenBlocks_append_singleton, symTapeOfList_append_blank]
  have hmid : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + 17, 1 + pos, wh, 1 + (flattenBlocks pfx8).length, wt0⟩
      ⟨opIdx * microStride + 21, 1 + (pos + (2 * xs.length + 1)), wh, blockStart blocks' 9, wt'⟩
      (3 * xs.length + 2) := by
    cases xs with
    | nil =>
      simp only [List.length_nil, Nat.mul_zero, Nat.zero_add] at hd_pos hx_end hk_pfx ⊢
      rw [Nat.add_zero] at hx_end
      have hk1_0 : 1 + (flattenBlocks pfx8).length < k + 1 := by omega
      have hk1_1 : 1 + ((flattenBlocks pfx8).length + 1) < k + 1 := by omega
      have hds0 : readEndmarkedTape xData d (1 + pos) = .bit0 := by
        rw [readEndmarkedTape_at (by omega), hx_end]; rfl
      have hst17 : microStep opIdx (symProg.getD opIdx .haltReject) 17
          (readEndmarkedTape xData d (1 + pos)) (readEndmarkedTape yAssign k wh)
          (if hk1 : 1 + (flattenBlocks pfx8).length < k + 1 then
            wt0 ⟨1 + (flattenBlocks pfx8).length, hk1⟩ else .blank) =
          ⟨.zero, .right, .stay, .right, .internal 20⟩ := by
        rw [hop_eq, hds0]; dsimp only [microStep, fwdChain]; simp
      have hupd0 : (if hk1 : 1 + (flattenBlocks pfx8).length < k + 1 then
          Function.update wt0 ⟨1 + (flattenBlocks pfx8).length, hk1⟩ .zero else wt0) = wt0 := by
        rw [dif_pos hk1_0, hwt0_pfx, symTapeOfList_update_at _ (by simp)]
        congr 1
        simp [List.set_append_right]
      have hsim17 := simStep_int (h := h) (data := data) htot xData yAssign hop
        (s := 17) (s' := 20) (by unfold microStride; decide) (by unfold microStride; decide)
        wt0 wt0 .zero .right .stay .right hst17
        (dh := 1 + pos) (dh' := 1 + (pos + 1)) (by simp [stepHead]; omega) rfl
        (kh := 1 + (flattenBlocks pfx8).length) (kh' := 1 + ((flattenBlocks pfx8).length + 1))
        (by simp [stepHead]; omega) hupd0
      have hst20 : microStep opIdx (symProg.getD opIdx .haltReject) 20
          (readEndmarkedTape xData d (1 + (pos + 1))) (readEndmarkedTape yAssign k wh)
          (if hk1 : 1 + ((flattenBlocks pfx8).length + 1) < k + 1 then
            wt0 ⟨1 + ((flattenBlocks pfx8).length + 1), hk1⟩ else .blank) =
          ⟨.one, .stay, .stay, .right, .internal 21⟩ := by
        rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
      have hupd1 : (if hk1 : 1 + ((flattenBlocks pfx8).length + 1) < k + 1 then
          Function.update wt0 ⟨1 + ((flattenBlocks pfx8).length + 1), hk1⟩ .one
          else wt0) = wt' := by
        rw [dif_pos hk1_1, hwt0_pfx, hwt'_pfx, symTapeOfList_update_at _ (by simp)]
        congr 1
        simp [List.set_append_right, baseBlockList]
      have hsim20 := simStep_int (h := h) (data := data) htot xData yAssign hop
        (s := 20) (s' := 21) (by unfold microStride; decide) (by unfold microStride; decide)
        wt0 wt' .one .stay .stay .right hst20
        (dh := 1 + (pos + 1)) (wh := wh) rfl rfl
        (kh := 1 + ((flattenBlocks pfx8).length + 1)) (kh' := blockStart blocks' 9)
        (by rw [hbs'9]; simp [stepHead]; omega) hupd1
      exact hsim17.trans hsim20
    | cons b0 xs' =>
      set bSym : WorkSym := if b0 then .one else .zero
      set p0 := flattenBlocks pfx8
      set p1 := p0 ++ [bSym, .zero]
      have hk1_0 : 1 + p0.length < k + 1 := by simp only [List.length_cons] at hk_pfx; omega
      have hk1_1 : 1 + (p0.length + 1) < k + 1 := by
        simp only [List.length_cons] at hk_pfx; omega
      have hx0 := (hx_pairs 0 (by simp)).1
      have hx1 := (hx_pairs 0 (by simp)).2
      rw [Nat.mul_zero, Nat.add_zero] at hx0 hx1
      have hds0 : readEndmarkedTape xData d (1 + pos) = .bit1 := by
        rw [readEndmarkedTape_at (by simp only [List.length_cons] at hd_pos; omega), hx0]; rfl
      have hds1 : readEndmarkedTape xData d (1 + (pos + 1)) =
          if b0 then .bit1 else .bit0 := by
        rw [readEndmarkedTape_at (by simp only [List.length_cons] at hd_pos; omega), hx1]; rfl
      have hst17 : microStep opIdx (symProg.getD opIdx .haltReject) 17
          (readEndmarkedTape xData d (1 + pos)) (readEndmarkedTape yAssign k wh)
          (wt0 ⟨1 + p0.length, hk1_0⟩) =
          ⟨wt0 ⟨1 + p0.length, hk1_0⟩, .right, .stay, .stay, .internal 18⟩ := by
        rw [hop_eq, hds0]; dsimp only [microStep, fwdChain]; simp
      have hsim17 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
        (s := 17) (s' := 18) (by unfold microStride; decide) (by unfold microStride; decide)
        wt0 hk1_0 .right .stay .stay hst17 (dh := 1 + pos) (dh' := 1 + (pos + 1))
        (by simp only [List.length_cons] at hd_pos; simp [stepHead]; omega) rfl
        (kh' := 1 + p0.length) rfl
      set wt1 := symTapeOfList k (p0 ++ [bSym, .zero])
      have hst18 : microStep opIdx (symProg.getD opIdx .haltReject) 18
          (readEndmarkedTape xData d (1 + (pos + 1))) (readEndmarkedTape yAssign k wh)
          (if hk1 : 1 + p0.length < k + 1 then wt0 ⟨1 + p0.length, hk1⟩ else .blank) =
          ⟨bSym, .right, .stay, .right, .internal 19⟩ := by
        rw [hop_eq, hds1]; dsimp only [microStep, fwdChain, bSym]; cases b0 <;> simp
      have hsim18 := simStep_int (h := h) (data := data) htot xData yAssign hop
        (s := 18) (s' := 19) (by unfold microStride; decide) (by unfold microStride; decide)
        wt0 wt1 bSym .right .stay .right hst18
        (dh := 1 + (pos + 1)) (dh' := 1 + (pos + 2))
        (by simp only [List.length_cons] at hd_pos; simp [stepHead]; omega) rfl
        (kh := 1 + p0.length) (kh' := 1 + (p0.length + 1)) (by simp [stepHead]; omega)
        (by
          rw [dif_pos hk1_0, hwt0_pfx, symTapeOfList_update_at _ (by simp)]
          dsimp only [wt1]
          congr 1
          simp [List.set_append_right])
      have hst19 : microStep opIdx (symProg.getD opIdx .haltReject) 19
          (readEndmarkedTape xData d (1 + (pos + 2))) (readEndmarkedTape yAssign k wh)
          (if hk1 : 1 + (p0.length + 1) < k + 1 then wt1 ⟨1 + (p0.length + 1), hk1⟩
            else .blank) =
          ⟨.zero, .stay, .stay, .right, .internal 17⟩ := by
        rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
      have hsim19 := simStep_int (h := h) (data := data) htot xData yAssign hop
        (s := 19) (s' := 17) (by unfold microStride; decide) (by unfold microStride; decide)
        wt1 wt1 .zero .stay .stay .right hst19 (dh := 1 + (pos + 2)) (wh := wh) rfl rfl
        (kh := 1 + (p0.length + 1)) (kh' := 1 + (p0.length + 2)) (by simp [stepHead]; omega)
        (by
          rw [dif_pos hk1_1]
          dsimp only [wt1]
          rw [symTapeOfList_update_at _ (by simp)]
          congr 1
          simp [List.set_append_right])
      have htail := loadXIn_loop_aux (h := h) (data := data) htot xData yAssign hop hop_eq
        p0 xs' (pos + 2) wh (by simp only [List.length_cons] at hd_pos; omega)
        (fun i hi => by
          have h := hx_pairs (i + 1) (by simp only [List.length_cons]; omega)
          simp only [List.getElem_cons_succ] at h
          rw [show pos + 2 + 2 * i + 1 = pos + 2 * (i + 1) + 1 by omega,
            show pos + 2 + 2 * i = pos + 2 * (i + 1) by omega]
          exact h)
        (by rw [show pos + 2 + 2 * xs'.length = pos + 2 * (b0 :: xs').length by
            simp only [List.length_cons]; omega]; exact hx_end)
        [bSym, .zero]
        (by simp only [List.length_cons, List.length_nil] at hk_pfx ⊢; omega)
      simp only [List.length_cons, List.length_nil] at htail
      have hbase_eq : p0 ++ [bSym, WorkSym.zero] ++
          (xs'.flatMap (fun b => [if b then WorkSym.one else WorkSym.zero, WorkSym.zero]) ++
            [WorkSym.zero, WorkSym.one]) = p0 ++ baseBlockList (b0 :: xs') true none := by
        unfold baseBlockList
        have hr : List.range (b0 :: xs').length = 0 :: (List.range xs'.length).map (· + 1) := by
          rw [List.length_cons, List.range_succ_eq_map]
        rw [hr, List.flatMap_cons, List.flatMap_map]
        have hfm : (List.range xs'.length).flatMap (fun x =>
            [if (b0 :: xs').getD (x + 1) false then WorkSym.one else WorkSym.zero,
              if none = some (x + 1) then WorkSym.one else WorkSym.zero]) =
            xs'.flatMap (fun b => [if b then WorkSym.one else WorkSym.zero, WorkSym.zero]) :=
          flatMap_range_succ_getD b0 xs'
        rw [hfm]
        simp [bSym, List.append_assoc]
      have hlen_base : 1 + (p0.length + 2 +
          (xs'.flatMap (fun b => [if b then WorkSym.one else WorkSym.zero, WorkSym.zero]) ++
            [WorkSym.zero, WorkSym.one]).length) = blockStart blocks' 9 := by
        have h1 : (p0 ++ [bSym, .zero] ++
            (xs'.flatMap (fun b => [if b then WorkSym.one else WorkSym.zero, WorkSym.zero]) ++
              [WorkSym.zero, WorkSym.one])).length =
            (p0 ++ baseBlockList (b0 :: xs') true none).length := congrArg List.length hbase_eq
        simp only [List.length_append, List.length_cons, List.length_nil,
          baseBlockList_length] at h1
        simp only [List.length_append, List.length_cons, List.length_nil, hbs'9]
        omega
      have hpos_eq : pos + 2 + (2 * xs'.length + 1) = pos + (2 * (b0 :: xs').length + 1) := by
        simp only [List.length_cons]; omega
      have hcomb := (hsim17.trans hsim18).trans (hsim19.trans htail)
      rw [hbase_eq, ← hwt'_pfx, hlen_base, hpos_eq] at hcomb
      exact hcomb.mono (by simp only [List.length_cons]; omega)
  have hret := run_retChain_lt (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 21 9 (.jumpOp (opIdx + 1)) (by unfold microStride; decide)
    (symNextAbs_jumpOp_lt hop1) (by decide)
    (fun s hs _ _ wks => by
      dsimp only [microStep]
      rw [fwdChain_none_of_ge 8 16 (21 + s) _ (by omega)]
      dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), show 21 + s - 21 = s by omega])
    blocks' hv' (a := 0) (by omega) (by rw [Nat.zero_add]; exact hk_len)
    (1 + (pos + (2 * xs.length + 1))) wh (by omega) hwh
  have hret' := retChain_b_to_zero hret
  have hfin_chain := ((hfwd'.trans hsim16).trans hmid).trans hret'
  rw [hbs'9, ← hbs8] at hfin_chain
  exact hfin_chain.mono (by omega)

private lemma run_appendWitBitToBase {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen) (hop1 : opIdx + 1 < symProgLen)
    (hop_eq : symProg.getD opIdx .haltReject = .appendWitBitToBase)
    {l dh : ℕ} (hl1 : 1 ≤ l) (st : SymTMState) (hlib0 : st.lib = []) (lm : Option ℕ)
    (hdh : dh ≤ d + 1) {wh : ℕ} (hwh : wh < k + 1)
    (hk_len : blockStart ({ st with base := st.base ++
        [readEndmarkedTape yAssign k wh == TapeSym.bit1] }.toBlocks l true none lm) 9 ≤ k) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let b : Bool := readEndmarkedTape yAssign k wh == TapeSym.bit1
    let st' : SymTMState := { st with base := st.base ++ [b] }
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (st.toBlocks l true none lm))⟩
      ⟨(opIdx + 1) * microStride, dh, wh + 1, 0,
        symTapeOfList k (flattenBlocks (st'.toBlocks l true none lm))⟩
      (4 * blockStart (st.toBlocks l true none lm) 8 + 6 * st.base.length + 56) := by
  intro prog b st'
  set blocks := st.toBlocks l true none lm
  set blocks' := st'.toBlocks l true none lm
  have hv := SymTMState.toBlocks_valid hl1 st true none lm
  have hv' := SymTMState.toBlocks_valid hl1 st' true none lm
  have hblen : blocks.length = 9 := by unfold blocks; rw [toBlocks_length, if_pos hlib0]
  have hblen' : blocks'.length = 9 := by
    unfold blocks'; rw [toBlocks_length]; dsimp only [st']; rw [if_pos (by simp [hlib0])]
  have hlen8 : 8 < blocks.length := by omega
  have h8_blk : blocks[8] = baseBlockList st.base true none := by
    unfold blocks SymTMState.toBlocks; simp
  obtain ⟨hpfx_len, hblk_eq⟩ := toBlocks_eq_pfx8 l st true none lm hlib0
  obtain ⟨_, hblk'_eq⟩ := toBlocks_eq_pfx8 l st' true none lm (by simp [st', hlib0])
  have htake_eq : (st'.toBlocks l false none none).take 8 =
      (st.toBlocks l false none none).take 8 := by
    unfold SymTMState.toBlocks st'; simp [hlib0]
  set pfx8 := (st.toBlocks l false none none).take 8
  have hblk_eq' : blocks = pfx8 ++ [baseBlockList st.base true none] := hblk_eq
  have hblk'_eq2 : blocks' = pfx8 ++ [baseBlockList (st.base ++ [b]) true none] := by
    dsimp only [blocks']; rw [hblk'_eq, htake_eq]
  have hbs8 : blockStart blocks 8 = (flattenBlocks pfx8).length := by
    rw [hblk_eq', flattenBlocks_length_eq_blockStart, ← hpfx_len]
    exact blockStart_append_singleton pfx8 _ le_rfl
  have hbs'8 : blockStart blocks' 8 = (flattenBlocks pfx8).length := by
    rw [hblk'_eq2, flattenBlocks_length_eq_blockStart, ← hpfx_len]
    exact blockStart_append_singleton pfx8 _ le_rfl
  have hbs'9 : blockStart blocks' 9 =
      (flattenBlocks pfx8).length + 2 * (st.base.length + 2) + 1 := by
    rw [hblk'_eq2, show (9 : ℕ) = pfx8.length + 1 by omega, blockStart_append_singleton_end,
      ← flattenBlocks_length, baseBlockList_length]
    simp
  have hk_pfx : (flattenBlocks pfx8).length + 2 * (st.base.length + 2) + 1 ≤ k := by
    rw [← hbs'9]; exact hk_len
  have hbs89 : blockStart blocks 9 = blockStart blocks 8 + 2 * (st.base.length + 1) + 1 := by
    rw [blockStart_succ hlen8, h8_blk, baseBlockList_length]
  have hk9 : blockStart blocks 9 ≤ k := by rw [hbs89, hbs8]; omega
  have hfwd := run_fwdChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 0 8 16 (by unfold microStride; decide) (by unfold microStride; decide)
    (fun s hs _ _ wks stf hf => by
      dsimp only [microStep]; rw [Nat.zero_add, hf]
      rcases stf with ⟨w, md, mw, mk, nx⟩
      cases nx with | internal _ => simp only [Nat.zero_add] | _ => rfl)
    blocks hv (a := 0) (by omega)
    (le_trans (blockStart_mono (by omega : 8 ≤ 9)) hk9) dh wh hdh (by omega)
  have hfwd' := fwdChain_zero_to_b hfwd
  set wt0 := symTapeOfList k (flattenBlocks blocks)
  have hk1_b8 : blockStart blocks 8 < k + 1 := by omega
  have hst16 : microStep opIdx (symProg.getD opIdx .haltReject) 16
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (wt0 ⟨blockStart blocks 8, hk1_b8⟩) =
      ⟨wt0 ⟨blockStart blocks 8, hk1_b8⟩, .stay, .stay, .right, .internal 17⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
  have hsim16 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
    (s := 16) (s' := 17) (by unfold microStride; decide) (by unfold microStride; decide)
    wt0 hk1_b8 .stay .stay .right hst16 (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks 8 + 1) (by simp [stepHead]; omega)
  have hscan : ∀ m ≤ st.base.length,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + 17, dh, wh, blockStart blocks 8 + 1, wt0⟩
        ⟨opIdx * microStride + 17, dh, wh, blockStart blocks 8 + 1 + 2 * m, wt0⟩ (2 * m) := by
    intro m
    induction m with
    | zero => intro _; simp only [Nat.mul_zero, Nat.add_zero]; exact Simulates.refl _
    | succ m' ih =>
      intro hm'
      have hm_lt : m' < st.base.length := by omega
      have hih := ih (Nat.le_of_lt hm_lt)
      have hk1_e : blockStart blocks 8 + 1 + 2 * m' < k + 1 := by omega
      have hk1_o : blockStart blocks 8 + 1 + (2 * m' + 1) < k + 1 := by omega
      have hcell_o : wt0 ⟨blockStart blocks 8 + 1 + (2 * m' + 1), hk1_o⟩ = .zero := by
        dsimp only [wt0]
        rw [symTapeOfList_block_cell blocks blocks rfl hlen8 h8_blk
          (by rw [baseBlockList_length]; omega) hk1_o,
          baseBlockList_getElem_odd _ _ _ hm_lt, if_neg (by simp)]
      have hst17 : microStep opIdx (symProg.getD opIdx .haltReject) 17
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
          (wt0 ⟨blockStart blocks 8 + 1 + 2 * m', hk1_e⟩) =
          ⟨wt0 ⟨blockStart blocks 8 + 1 + 2 * m', hk1_e⟩, .stay, .stay, .right,
            .internal 18⟩ := by
        rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
      have hsim17 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
        (s := 17) (s' := 18) (by unfold microStride; decide) (by unfold microStride; decide)
        wt0 hk1_e .stay .stay .right hst17 (dh := dh) (wh := wh) rfl rfl
        (kh' := blockStart blocks 8 + 1 + (2 * m' + 1)) (by simp [stepHead]; omega)
      have hst18 : microStep opIdx (symProg.getD opIdx .haltReject) 18
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) .zero =
          ⟨.zero, .stay, .stay, .right, .internal 17⟩ := by
        rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
      have hsim18 := simStep_int_same (h := h) (data := data) htot xData yAssign hop
        (s := 18) (s' := 17) (by unfold microStride; decide) (by unfold microStride; decide)
        wt0 hk1_o .zero hcell_o .stay .stay .right hst18 (dh := dh) (wh := wh) rfl rfl
        (kh' := blockStart blocks 8 + 1 + 2 * (m' + 1)) (by simp [stepHead]; omega)
      exact (hih.trans hsim17).trans hsim18
  have hscan_end := hscan st.base.length le_rfl
  have hk1_t0 : blockStart blocks 8 + 1 + 2 * st.base.length < k + 1 := by omega
  have hk1_t1 : blockStart blocks 8 + 1 + (2 * st.base.length + 1) < k + 1 := by omega
  have hk1_n0 : blockStart blocks 8 + 1 + 2 * (st.base.length + 1) < k + 1 := by omega
  have hk1_n1 : blockStart blocks 8 + 1 + (2 * (st.base.length + 1) + 1) < k + 1 := by omega
  have hcell_t1 : wt0 ⟨blockStart blocks 8 + 1 + (2 * st.base.length + 1), hk1_t1⟩ = .one := by
    dsimp only [wt0]
    rw [symTapeOfList_block_cell blocks blocks rfl hlen8 h8_blk
      (by rw [baseBlockList_length]; omega) hk1_t1,
      baseBlockList_getElem_tail1]; simp
  have hst17_end : microStep opIdx (symProg.getD opIdx .haltReject) 17
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (wt0 ⟨blockStart blocks 8 + 1 + 2 * st.base.length, hk1_t0⟩) =
      ⟨wt0 ⟨blockStart blocks 8 + 1 + 2 * st.base.length, hk1_t0⟩, .stay, .stay, .right,
        .internal 18⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
  have hsim17_end := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
    (s := 17) (s' := 18) (by unfold microStride; decide) (by unfold microStride; decide)
    wt0 hk1_t0 .stay .stay .right hst17_end (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks 8 + 1 + (2 * st.base.length + 1)) (by simp [stepHead]; omega)
  set blocksN := st.toBlocks l false none lm
  set wt1 := symTapeOfList k (flattenBlocks blocksN)
  have hst18_end : microStep opIdx (symProg.getD opIdx .haltReject) 18
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks 8 + 1 + (2 * st.base.length + 1) < k + 1 then
        wt0 ⟨blockStart blocks 8 + 1 + (2 * st.base.length + 1), hk1⟩ else .blank) =
      ⟨.zero, .stay, .stay, .left, .internal 19⟩ := by
    rw [hop_eq, dif_pos hk1_t1, hcell_t1]; dsimp only [microStep, fwdChain]; simp
  have hupd1 : (if hk1 : blockStart blocks 8 + 1 + (2 * st.base.length + 1) < k + 1 then
      Function.update wt0 ⟨blockStart blocks 8 + 1 + (2 * st.base.length + 1), hk1⟩ .zero
      else wt0) = wt1 := by
    rw [dif_pos hk1_t1]
    have hset := symTapeOfList_set_block_cell blocks blocks .zero
      (idx := 8) (j := 2 * st.base.length + 1) rfl hlen8 h8_blk
      (by rw [baseBlockList_length]; omega) (baseBlockList_clear_tail st.base) hk1_t1
    dsimp only [wt0, wt1]
    rw [hset, toBlocks_set_base]
  have hsim18_end := simStep_int (h := h) (data := data) htot xData yAssign hop
    (s := 18) (s' := 19) (by unfold microStride; decide) (by unfold microStride; decide)
    wt0 wt1 .zero .stay .stay .left hst18_end (dh := dh) (wh := wh) rfl rfl
    (kh := blockStart blocks 8 + 1 + (2 * st.base.length + 1))
    (kh' := blockStart blocks 8 + 1 + 2 * st.base.length) (by simp [stepHead]) hupd1
  set bSym : WorkSym := if b then .one else .zero
  set p0 := flattenBlocks pfx8
  set basePrefix := (List.range st.base.length).flatMap (fun i =>
    [if st.base.getD i false then WorkSym.one else WorkSym.zero, WorkSym.zero])
  have hbp_len : basePrefix.length = 2 * st.base.length := flatMap_pair_length_gen _ _ _
  have hwt1_eq : wt1 = symTapeOfList k (p0 ++ basePrefix ++ [.zero, .zero]) := by
    dsimp only [wt1, blocksN]
    have hbN : st.toBlocks l false none lm = pfx8 ++ [baseBlockList st.base false none] :=
      (toBlocks_eq_pfx8 l st false none lm hlib0).2
    rw [hbN, flattenBlocks_append_singleton, symTapeOfList_append_blank]
    congr 1
    simp only [p0, baseBlockList, basePrefix, Bool.false_or, List.append_assoc]
    simp
  set c_mid := p0 ++ basePrefix ++ [bSym, .zero]
  set wt2 := symTapeOfList k c_mid
  have hst19 : microStep opIdx (symProg.getD opIdx .haltReject) 19
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks 8 + 1 + 2 * st.base.length < k + 1 then
        wt1 ⟨blockStart blocks 8 + 1 + 2 * st.base.length, hk1⟩ else .blank) =
      ⟨bSym, .stay, .right, .right, .internal 20⟩ := by
    have hstep : ∀ s : TapeSym, microStep opIdx (symProg.getD opIdx .haltReject) 19
        (readEndmarkedTape xData d dh) s
        (if hk1 : blockStart blocks 8 + 1 + 2 * st.base.length < k + 1 then
          wt1 ⟨blockStart blocks 8 + 1 + 2 * st.base.length, hk1⟩ else .blank) =
        ⟨if s == .bit1 then .one else .zero, .stay, .right, .right, .internal 20⟩ := by
      intro s; rw [hop_eq]; dsimp only [microStep, fwdChain]; cases s <;> simp
    exact hstep _
  have hsim19 := simStep_int (h := h) (data := data) htot xData yAssign hop
    (s := 19) (s' := 20) (by unfold microStride; decide) (by unfold microStride; decide)
    wt1 wt2 bSym .stay .right .right hst19 (dh := dh) (wh := wh) (wh' := wh + 1)
    rfl (by simp [stepHead]; omega)
    (kh := blockStart blocks 8 + 1 + 2 * st.base.length)
    (kh' := blockStart blocks 8 + 1 + (2 * st.base.length + 1)) (by simp [stepHead]; omega)
    (by
      rw [dif_pos hk1_t0, hwt1_eq]
      have hfin : (⟨blockStart blocks 8 + 1 + 2 * st.base.length, hk1_t0⟩ : Fin (k + 1)) =
          ⟨1 + (p0.length + basePrefix.length), by rw [hbp_len]; omega⟩ :=
        Fin.ext (by dsimp only; rw [hbp_len, hbs8]; omega)
      rw [hfin, symTapeOfList_update_at _ (by simp [hbp_len])]
      dsimp only [wt2, c_mid]
      congr 1
      simp [List.set_append_right])
  have hcell_z : wt2 ⟨blockStart blocks 8 + 1 + (2 * st.base.length + 1), hk1_t1⟩ = .zero := by
    dsimp only [wt2, c_mid]
    have hfin : (⟨blockStart blocks 8 + 1 + (2 * st.base.length + 1), hk1_t1⟩ : Fin (k + 1)) =
        ⟨1 + (p0.length + basePrefix.length + 1), by rw [hbp_len]; omega⟩ :=
      Fin.ext (by dsimp only; rw [hbp_len, hbs8]; omega)
    rw [hfin, symTapeOfList_at _ (by simp [hbp_len]; omega)]
    rw [List.getElem_append_right (by simp)]
    simp [List.length_append]
  have hst20 : microStep opIdx (symProg.getD opIdx .haltReject) 20
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k (wh + 1))
      (wt2 ⟨blockStart blocks 8 + 1 + (2 * st.base.length + 1), hk1_t1⟩) =
      ⟨wt2 ⟨blockStart blocks 8 + 1 + (2 * st.base.length + 1), hk1_t1⟩,
        .stay, .stay, .right, .internal 21⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
  have hsim20 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
    (s := 20) (s' := 21) (by unfold microStride; decide) (by unfold microStride; decide)
    wt2 hk1_t1 .stay .stay .right hst20 (dh := dh) (wh := wh + 1) rfl rfl
    (kh' := blockStart blocks 8 + 1 + 2 * (st.base.length + 1)) (by simp [stepHead]; omega)
  set c_z := c_mid ++ [.zero]
  set wt3 := symTapeOfList k c_z
  have hcmid_len : c_mid.length = p0.length + 2 * (st.base.length + 1) := by
    simp [c_mid, hbp_len]; omega
  have hst21 : microStep opIdx (symProg.getD opIdx .haltReject) 21
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k (wh + 1))
      (if hk1 : blockStart blocks 8 + 1 + 2 * (st.base.length + 1) < k + 1 then
        wt2 ⟨blockStart blocks 8 + 1 + 2 * (st.base.length + 1), hk1⟩ else .blank) =
      ⟨.zero, .stay, .stay, .right, .internal 22⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
  have hsim21 := simStep_int (h := h) (data := data) htot xData yAssign hop
    (s := 21) (s' := 22) (by unfold microStride; decide) (by unfold microStride; decide)
    wt2 wt3 .zero .stay .stay .right hst21 (dh := dh) (wh := wh + 1) rfl rfl
    (kh := blockStart blocks 8 + 1 + 2 * (st.base.length + 1))
    (kh' := blockStart blocks 8 + 1 + (2 * (st.base.length + 1) + 1)) (by simp [stepHead]; omega)
    (by
      rw [dif_pos hk1_n0]
      have hfin : (⟨blockStart blocks 8 + 1 + 2 * (st.base.length + 1), hk1_n0⟩ : Fin (k + 1)) =
          ⟨1 + c_mid.length, by rw [hcmid_len]; omega⟩ :=
        Fin.ext (by dsimp only; rw [hcmid_len, hbs8]; omega)
      rw [hfin]
      exact symTapeOfList_update_append c_mid (by rw [hcmid_len]; omega) .zero)
  set wt' := symTapeOfList k (flattenBlocks blocks')
  have hcz_len : c_z.length = p0.length + (2 * (st.base.length + 1) + 1) := by
    simp [c_z, hcmid_len]; omega
  have hwt'_eq : wt' = symTapeOfList k (c_z ++ [.one]) := by
    dsimp only [wt']
    rw [hblk'_eq2, flattenBlocks_append_singleton, symTapeOfList_append_blank]
    congr 1
    simp only [c_z, c_mid, p0, basePrefix, bSym, baseBlockList]
    rw [List.length_append, List.length_singleton, List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    have hl : ∀ n ≤ st.base.length, (List.range n).flatMap (fun i =>
        [if (st.base ++ [b]).getD i false then WorkSym.one else WorkSym.zero,
          if (none : Option ℕ) = some i then WorkSym.one else WorkSym.zero]) =
        (List.range n).flatMap (fun i =>
          [if st.base.getD i false then WorkSym.one else WorkSym.zero, WorkSym.zero]) := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n' ihn =>
        intro hn'
        rw [List.range_succ, List.flatMap_append, List.flatMap_append, ihn (by omega)]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        have hn_lt : n' < st.base.length := by omega
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hn_lt]
    rw [hl st.base.length le_rfl]
    simp [List.getD_eq_getElem?_getD]
  have hst22 : microStep opIdx (symProg.getD opIdx .haltReject) 22
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k (wh + 1))
      (if hk1 : blockStart blocks 8 + 1 + (2 * (st.base.length + 1) + 1) < k + 1 then
        wt3 ⟨blockStart blocks 8 + 1 + (2 * (st.base.length + 1) + 1), hk1⟩ else .blank) =
      ⟨.one, .stay, .stay, .right, .internal 23⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
  have hsim22 := simStep_int (h := h) (data := data) htot xData yAssign hop
    (s := 22) (s' := 23) (by unfold microStride; decide) (by unfold microStride; decide)
    wt3 wt' .one .stay .stay .right hst22 (dh := dh) (wh := wh + 1) rfl rfl
    (kh := blockStart blocks 8 + 1 + (2 * (st.base.length + 1) + 1))
    (kh' := blockStart blocks' 9) (by rw [hbs'9]; simp [stepHead]; omega)
    (by
      rw [dif_pos hk1_n1]
      have hfin : (⟨blockStart blocks 8 + 1 + (2 * (st.base.length + 1) + 1), hk1_n1⟩ :
          Fin (k + 1)) = ⟨1 + c_z.length, by rw [hcz_len]; omega⟩ :=
        Fin.ext (by dsimp only; rw [hcz_len, hbs8]; omega)
      rw [hfin, hwt'_eq]
      exact symTapeOfList_update_append c_z (by rw [hcz_len]; omega) .one)
  have hret := run_retChain_lt (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 23 9 (.jumpOp (opIdx + 1)) (by unfold microStride; decide)
    (symNextAbs_jumpOp_lt hop1) (by decide)
    (fun s hs _ _ wks => by
      dsimp only [microStep]
      rw [fwdChain_none_of_ge 8 16 (23 + s) _ (by omega)]
      dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), show 23 + s - 23 = s by omega])
    blocks' hv' (a := 0) (by omega) (by rw [Nat.zero_add]; exact hk_len)
    dh (wh + 1) hdh (by omega)
  have hret' := retChain_b_to_zero hret
  have hfin_chain := ((((((((hfwd'.trans hsim16).trans hscan_end).trans hsim17_end).trans
    hsim18_end).trans hsim19).trans hsim20).trans hsim21).trans hsim22).trans hret'
  exact hfin_chain.mono (by omega)

/-! ### Part 4E.2: Library-Wire (`blocks[9]`) and Halt `MicroOp` Simulation Lemmas -/

private lemma libBlockList_append_singleton (ls : List Bool) (b : Bool) :
    libBlockList (ls ++ [b]) none =
      libBlockList ls none ++ [if b then WorkSym.one else WorkSym.zero, WorkSym.zero] := by
  apply List.ext_getElem
  · simp [libBlockList_length]; omega
  · intro j hj1 hj2
    rw [libBlockList_length, List.length_append, List.length_singleton] at hj1
    rcases Nat.lt_or_ge j (2 * ls.length) with hjl | hjg
    · rcases Nat.even_or_odd j with ⟨q, hq⟩ | ⟨q, hq⟩
      · have hq' : j = 2 * q := by omega
        subst hq'
        have hq_lt : q < ls.length := by omega
        have hq_len : q < (ls ++ [b]).length := by simp; omega
        have hl2 : 2 * q < (libBlockList ls none).length := by rw [libBlockList_length]; omega
        rw [libBlockList_getElem_even _ _ hq_len, List.getElem_append_left hl2,
          libBlockList_getElem_even _ _ hq_lt]
        simp [List.getElem_append_left hq_lt]
      · have hq' : j = 2 * q + 1 := by omega
        subst hq'
        have hq_lt : q < ls.length := by omega
        have hq_len : q < (ls ++ [b]).length := by simp; omega
        have hl2 : 2 * q + 1 < (libBlockList ls none).length := by
          rw [libBlockList_length]; omega
        rw [libBlockList_getElem_odd _ _ hq_len, List.getElem_append_left hl2,
          libBlockList_getElem_odd _ _ hq_lt]
    · have hjeq : j = 2 * ls.length ∨ j = 2 * ls.length + 1 := by omega
      rcases hjeq with rfl | rfl
      · have hle : (libBlockList ls none).length ≤ 2 * ls.length := by rw [libBlockList_length]
        rw [libBlockList_getElem_even _ _ (by simp), List.getElem_append_right hle]
        simp [libBlockList_length]
      · have hle : (libBlockList ls none).length ≤ 2 * ls.length + 1 := by
          rw [libBlockList_length]; omega
        rw [libBlockList_getElem_odd _ _ (by simp), List.getElem_append_right hle]
        simp [libBlockList_length]

private lemma toBlocks_pfx9_eq (l : ℕ) (st : SymTMState) (t : Bool) (bm lm : Option ℕ) :
    let st0 : SymTMState := { st with lib := [] }
    let pfx9 := st0.toBlocks l t bm none
    pfx9.length = 9 ∧
      blockStart (st.toBlocks l t bm lm) 9 = (flattenBlocks pfx9).length ∧
      (st.lib = [] → st.toBlocks l t bm lm = pfx9) ∧
      (st.lib ≠ [] → st.toBlocks l t bm lm = pfx9 ++ [libBlockList st.lib lm]) := by
  intro st0 pfx9
  have hpfx_len : pfx9.length = 9 := by unfold pfx9 st0; rw [toBlocks_length]; simp
  have hbs : blockStart (st.toBlocks l t bm lm) 9 = (flattenBlocks pfx9).length := by
    rw [flattenBlocks_length, hpfx_len]
    dsimp only [pfx9, st0]
    unfold SymTMState.toBlocks
    simp [blockStart, blockStart_zero]
  refine ⟨hpfx_len, hbs, ?_, ?_⟩
  · intro h0; unfold pfx9 st0 SymTMState.toBlocks; simp [h0]
  · intro hne; unfold pfx9 st0 SymTMState.toBlocks; simp [hne]

lemma run_initLibMark {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen) (hop1 : opIdx + 1 < symProgLen)
    (hop_eq : symProg.getD opIdx .haltReject = .initLibMark)
    {l dh : ℕ} (hl1 : 1 ≤ l) (st : SymTMState) (hlib : st.lib ≠ [])
    (t : Bool) (bm : Option ℕ) (hdh : dh ≤ d + 1) {wh : ℕ} (hwh : wh ≤ k + 1)
    (hk_len : blockStart (st.toBlocks l t bm none) 10 ≤ k) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (st.toBlocks l t bm none))⟩
      ⟨(opIdx + 1) * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (st.toBlocks l t bm (some 0)))⟩
      (4 * blockStart (st.toBlocks l t bm none) 9 + 45) := by
  intro prog
  set blocks := st.toBlocks l t bm none
  set blocks' := st.toBlocks l t bm (some 0)
  have hv := SymTMState.toBlocks_valid hl1 st t bm none
  have hv' := SymTMState.toBlocks_valid hl1 st t bm (some 0)
  have hblen : blocks.length = 10 := by unfold blocks; rw [toBlocks_length, if_neg hlib]
  have hblen' : blocks'.length = 10 := by unfold blocks'; rw [toBlocks_length, if_neg hlib]
  have hlen9 : 9 < blocks.length := by omega
  have h9_blk : blocks[9] = libBlockList st.lib none := by
    unfold blocks SymTMState.toBlocks; simp [hlib]
  have hlib_pos : 0 < st.lib.length := List.length_pos_of_ne_nil hlib
  have hb9_succ : blockStart blocks 10 = blockStart blocks 9 + 2 * st.lib.length + 1 := by
    rw [blockStart_succ hlen9, h9_blk, libBlockList_length]
  have hk10 : blockStart blocks 10 ≤ k := hk_len
  have hfwd := run_fwdChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 0 9 18 (by unfold microStride; decide) (by unfold microStride; decide)
    (fun s hs _ _ wks stf hf => by
      dsimp only [microStep]; rw [Nat.zero_add, hf]
      rcases stf with ⟨w, md, mw, mk, nx⟩
      cases nx with | internal _ => simp only [Nat.zero_add] | _ => rfl)
    blocks hv (a := 0) (by omega)
    (le_trans (blockStart_mono (by omega : 9 ≤ 10)) hk10) dh wh hdh hwh
  have hfwd' := fwdChain_zero_to_b hfwd
  set wt := symTapeOfList k (flattenBlocks blocks)
  set wt' := symTapeOfList k (flattenBlocks blocks')
  have hk1_b9 : blockStart blocks 9 < k + 1 := by omega
  have hk1_c0 : blockStart blocks 9 + 1 < k + 1 := by omega
  have hk1_c1 : blockStart blocks 9 + 2 < k + 1 := by omega
  have hst18 : microStep opIdx (symProg.getD opIdx .haltReject) 18
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (wt ⟨blockStart blocks 9, hk1_b9⟩) =
      ⟨wt ⟨blockStart blocks 9, hk1_b9⟩, .stay, .stay, .right, .internal 19⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
  have hsim18 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
    (s := 18) (s' := 19) (by unfold microStride; decide) (by unfold microStride; decide)
    wt hk1_b9 .stay .stay .right hst18 (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks 9 + 1) (by simp [stepHead]; omega)
  have hst19 : microStep opIdx (symProg.getD opIdx .haltReject) 19
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (wt ⟨blockStart blocks 9 + 1, hk1_c0⟩) =
      ⟨wt ⟨blockStart blocks 9 + 1, hk1_c0⟩, .stay, .stay, .right, .internal 20⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
  have hsim19 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
    (s := 19) (s' := 20) (by unfold microStride; decide) (by unfold microStride; decide)
    wt hk1_c0 .stay .stay .right hst19 (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks 9 + 2) (by simp [stepHead]; omega)
  have hst20 : microStep opIdx (symProg.getD opIdx .haltReject) 20
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks 9 + 2 < k + 1 then
        wt ⟨blockStart blocks 9 + 2, hk1⟩ else .blank) =
      ⟨.one, .stay, .stay, .left, .internal 21⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
  have hupd : (if hk1 : blockStart blocks 9 + 2 < k + 1 then
      Function.update wt ⟨blockStart blocks 9 + 2, hk1⟩ .one else wt) = wt' := by
    rw [dif_pos hk1_c1]
    have hfin : (⟨blockStart blocks 9 + 2, hk1_c1⟩ : Fin (k + 1)) =
        ⟨blockStart blocks 9 + 1 + (2 * 0 + 1), hk1_c1⟩ :=
      Fin.ext (by simp)
    have hset := symTapeOfList_set_block_cell blocks blocks .one (idx := 9) (j := 2 * 0 + 1)
      rfl hlen9 h9_blk (by rw [libBlockList_length]; omega)
      (libBlockList_set_mark st.lib hlib_pos) hk1_c1
    dsimp only [wt, wt']
    rw [hfin, hset, toBlocks_set_lib hlib t bm none st.lib hlib (some 0)]
  have hsim20 := simStep_int (h := h) (data := data) htot xData yAssign hop
    (s := 20) (s' := 21) (by unfold microStride; decide) (by unfold microStride; decide)
    wt wt' .one .stay .stay .left hst20 (dh := dh) (wh := wh) rfl rfl
    (kh := blockStart blocks 9 + 2) (kh' := blockStart blocks 9 + 1) (by simp [stepHead]) hupd
  have hst21 : microStep opIdx (symProg.getD opIdx .haltReject) 21
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (wt' ⟨blockStart blocks 9 + 1, hk1_c0⟩) =
      ⟨wt' ⟨blockStart blocks 9 + 1, hk1_c0⟩, .stay, .stay, .left, .internal 22⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
  have hsim21 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
    (s := 21) (s' := 22) (by unfold microStride; decide) (by unfold microStride; decide)
    wt' hk1_c0 .stay .stay .left hst21 (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks 9) (by simp [stepHead])
  have hbs' : ∀ j, blockStart blocks' j = blockStart blocks j := by
    intro j
    have h1 := blockStart_set_same_len blocks (libBlockList st.lib (some 0)) hlen9
      (by rw [h9_blk, libBlockList_length, libBlockList_length]) j
    rw [toBlocks_set_lib hlib t bm none st.lib hlib (some 0)] at h1
    exact h1
  have hret := run_retChain_lt (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 22 9 (.jumpOp (opIdx + 1)) (by unfold microStride; decide)
    (symNextAbs_jumpOp_lt hop1) (by decide)
    (fun s hs _ _ wks => by
      dsimp only [microStep]
      rw [fwdChain_none_of_ge 9 18 (22 + s) _ (by omega)]
      dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        show 22 + s - 22 = s by omega])
    blocks' hv' (a := 0) (by omega)
    (by rw [Nat.zero_add, hbs' 9]; exact le_trans (blockStart_mono (by omega : 9 ≤ 10)) hk10)
    dh wh hdh hwh
  have hret' := retChain_b_to_zero hret
  rw [hbs' 9] at hret'
  have hfin_chain := ((((hfwd'.trans hsim18).trans hsim19).trans hsim20).trans hsim21).trans hret'
  exact hfin_chain.mono (by omega)

private lemma run_advanceLibMark {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen) (hop1 : opIdx + 1 < symProgLen)
    (hop_eq : symProg.getD opIdx .haltReject = .advanceLibMark)
    {l dh : ℕ} (hl1 : 1 ≤ l) (st : SymTMState) {m : ℕ} (hm1 : m + 1 < st.lib.length)
    (t : Bool) (bm : Option ℕ) (hdh : dh ≤ d + 1) {wh : ℕ} (hwh : wh ≤ k + 1)
    (hk_len : blockStart (st.toBlocks l t bm (some m)) 10 ≤ k) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (st.toBlocks l t bm (some m)))⟩
      ⟨(opIdx + 1) * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (st.toBlocks l t bm (some (m + 1))))⟩
      (4 * blockStart (st.toBlocks l t bm (some m)) 9 + 6 * st.lib.length + 50) := by
  intro prog
  have hm : m < st.lib.length := by omega
  have hlib : st.lib ≠ [] := List.ne_nil_of_length_pos (by omega)
  set blocks := st.toBlocks l t bm (some m)
  set blocksN := st.toBlocks l t bm none
  set blocks' := st.toBlocks l t bm (some (m + 1))
  have hv := SymTMState.toBlocks_valid hl1 st t bm (some m)
  have hv' := SymTMState.toBlocks_valid hl1 st t bm (some (m + 1))
  have hblen : blocks.length = 10 := by unfold blocks; rw [toBlocks_length, if_neg hlib]
  have hblenN : blocksN.length = 10 := by unfold blocksN; rw [toBlocks_length, if_neg hlib]
  have hblen' : blocks'.length = 10 := by unfold blocks'; rw [toBlocks_length, if_neg hlib]
  have hlen9 : 9 < blocks.length := by omega
  have hlen9N : 9 < blocksN.length := by omega
  have hlen9' : 9 < blocks'.length := by omega
  have h9_blk : blocks[9] = libBlockList st.lib (some m) := by
    unfold blocks SymTMState.toBlocks; simp [hlib]
  have h9N_blk : blocksN[9] = libBlockList st.lib none := by
    unfold blocksN SymTMState.toBlocks; simp [hlib]
  have h9'_blk : blocks'[9] = libBlockList st.lib (some (m + 1)) := by
    unfold blocks' SymTMState.toBlocks; simp [hlib]
  have hb9_succ : blockStart blocks 10 = blockStart blocks 9 + 2 * st.lib.length + 1 := by
    rw [blockStart_succ hlen9, h9_blk, libBlockList_length]
  have hk10 : blockStart blocks 10 ≤ k := hk_len
  have hbsN : ∀ j, blockStart blocksN j = blockStart blocks j := by
    intro j
    have h1 := blockStart_set_same_len blocks (libBlockList st.lib none) hlen9
      (by rw [h9_blk, libBlockList_length, libBlockList_length]) j
    rw [toBlocks_set_lib hlib t bm (some m) st.lib hlib none] at h1
    exact h1
  have hbs' : ∀ j, blockStart blocks' j = blockStart blocks j := by
    intro j
    have h1 := blockStart_set_same_len blocks (libBlockList st.lib (some (m + 1))) hlen9
      (by rw [h9_blk, libBlockList_length, libBlockList_length]) j
    rw [toBlocks_set_lib hlib t bm (some m) st.lib hlib (some (m + 1))] at h1
    exact h1
  have hfwd := run_fwdChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 0 9 18 (by unfold microStride; decide) (by unfold microStride; decide)
    (fun s hs _ _ wks stf hf => by
      dsimp only [microStep]; rw [Nat.zero_add, hf]
      rcases stf with ⟨w, md, mw, mk, nx⟩
      cases nx with | internal _ => simp only [Nat.zero_add] | _ => rfl)
    blocks hv (a := 0) (by omega)
    (le_trans (blockStart_mono (by omega : 9 ≤ 10)) hk10) dh wh hdh hwh
  have hfwd' := fwdChain_zero_to_b hfwd
  set wt := symTapeOfList k (flattenBlocks blocks)
  set wtN := symTapeOfList k (flattenBlocks blocksN)
  set wt' := symTapeOfList k (flattenBlocks blocks')
  have hk1_b9 : blockStart blocks 9 < k + 1 := by omega
  have hst18 : microStep opIdx (symProg.getD opIdx .haltReject) 18
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (wt ⟨blockStart blocks 9, hk1_b9⟩) =
      ⟨wt ⟨blockStart blocks 9, hk1_b9⟩, .stay, .stay, .right, .internal 19⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
  have hsim18 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
    (s := 18) (s' := 19) (by unfold microStride; decide) (by unfold microStride; decide)
    wt hk1_b9 .stay .stay .right hst18 (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks 9 + 1) (by simp [stepHead]; omega)
  have hscan : ∀ u ≤ m,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + 19, dh, wh, blockStart blocks 9 + 1, wt⟩
        ⟨opIdx * microStride + 19, dh, wh, blockStart blocks 9 + 1 + 2 * u, wt⟩ (2 * u) := by
    intro u
    induction u with
    | zero => intro _; simp only [Nat.mul_zero, Nat.add_zero]; exact Simulates.refl _
    | succ u' ih =>
      intro hu'
      have hu_lt : u' < m := by omega
      have hih := ih (Nat.le_of_lt hu_lt)
      have hk1_e : blockStart blocks 9 + 1 + 2 * u' < k + 1 := by omega
      have hk1_o : blockStart blocks 9 + 1 + (2 * u' + 1) < k + 1 := by omega
      have hcell_o : wt ⟨blockStart blocks 9 + 1 + (2 * u' + 1), hk1_o⟩ = .zero := by
        dsimp only [wt]
        rw [symTapeOfList_block_cell blocks blocks rfl hlen9 h9_blk
          (by rw [libBlockList_length]; omega) hk1_o,
          libBlockList_getElem_odd _ _ (by omega), if_neg (by simp; omega)]
      have hst19 : microStep opIdx (symProg.getD opIdx .haltReject) 19
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
          (wt ⟨blockStart blocks 9 + 1 + 2 * u', hk1_e⟩) =
          ⟨wt ⟨blockStart blocks 9 + 1 + 2 * u', hk1_e⟩, .stay, .stay, .right,
            .internal 20⟩ := by
        rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
      have hsim19 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
        (s := 19) (s' := 20) (by unfold microStride; decide) (by unfold microStride; decide)
        wt hk1_e .stay .stay .right hst19 (dh := dh) (wh := wh) rfl rfl
        (kh' := blockStart blocks 9 + 1 + (2 * u' + 1)) (by simp [stepHead]; omega)
      have hst20 : microStep opIdx (symProg.getD opIdx .haltReject) 20
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) .zero =
          ⟨.zero, .stay, .stay, .right, .internal 19⟩ := by
        rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
      have hsim20 := simStep_int_same (h := h) (data := data) htot xData yAssign hop
        (s := 20) (s' := 19) (by unfold microStride; decide) (by unfold microStride; decide)
        wt hk1_o .zero hcell_o .stay .stay .right hst20 (dh := dh) (wh := wh) rfl rfl
        (kh' := blockStart blocks 9 + 1 + 2 * (u' + 1)) (by simp [stepHead]; omega)
      exact (hih.trans hsim19).trans hsim20
  have hscan_m := hscan m le_rfl
  have hk1_me : blockStart blocks 9 + 1 + 2 * m < k + 1 := by omega
  have hk1_mo : blockStart blocks 9 + 1 + (2 * m + 1) < k + 1 := by omega
  have hk1_ne : blockStart blocks 9 + 1 + 2 * (m + 1) < k + 1 := by omega
  have hk1_no : blockStart blocks 9 + 1 + (2 * (m + 1) + 1) < k + 1 := by omega
  have hcell_mo : wt ⟨blockStart blocks 9 + 1 + (2 * m + 1), hk1_mo⟩ = .one := by
    dsimp only [wt]
    rw [symTapeOfList_block_cell blocks blocks rfl hlen9 h9_blk
      (by rw [libBlockList_length]; omega) hk1_mo,
      libBlockList_getElem_odd _ _ hm, if_pos rfl]
  have hst19_m : microStep opIdx (symProg.getD opIdx .haltReject) 19
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (wt ⟨blockStart blocks 9 + 1 + 2 * m, hk1_me⟩) =
      ⟨wt ⟨blockStart blocks 9 + 1 + 2 * m, hk1_me⟩, .stay, .stay, .right, .internal 20⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
  have hsim19_m := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
    (s := 19) (s' := 20) (by unfold microStride; decide) (by unfold microStride; decide)
    wt hk1_me .stay .stay .right hst19_m (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks 9 + 1 + (2 * m + 1)) (by simp [stepHead]; omega)
  have hst20_m : microStep opIdx (symProg.getD opIdx .haltReject) 20
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks 9 + 1 + (2 * m + 1) < k + 1 then
        wt ⟨blockStart blocks 9 + 1 + (2 * m + 1), hk1⟩ else .blank) =
      ⟨.zero, .stay, .stay, .right, .internal 21⟩ := by
    rw [hop_eq, dif_pos hk1_mo, hcell_mo]; dsimp only [microStep, fwdChain]; simp
  have hupdN : (if hk1 : blockStart blocks 9 + 1 + (2 * m + 1) < k + 1 then
      Function.update wt ⟨blockStart blocks 9 + 1 + (2 * m + 1), hk1⟩ .zero else wt) = wtN := by
    rw [dif_pos hk1_mo]
    have hset := symTapeOfList_set_block_cell blocks blocks .zero (idx := 9) (j := 2 * m + 1)
      rfl hlen9 h9_blk (by rw [libBlockList_length]; omega)
      (libBlockList_clear_mark st.lib hm) hk1_mo
    dsimp only [wt, wtN]
    rw [hset, toBlocks_set_lib hlib t bm (some m) st.lib hlib none]
  have hsim20_m := simStep_int (h := h) (data := data) htot xData yAssign hop
    (s := 20) (s' := 21) (by unfold microStride; decide) (by unfold microStride; decide)
    wt wtN .zero .stay .stay .right hst20_m (dh := dh) (wh := wh) rfl rfl
    (kh := blockStart blocks 9 + 1 + (2 * m + 1)) (kh' := blockStart blocks 9 + 1 + 2 * (m + 1))
    (by simp [stepHead]; omega) hupdN
  have hst21 : microStep opIdx (symProg.getD opIdx .haltReject) 21
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (wtN ⟨blockStart blocks 9 + 1 + 2 * (m + 1), hk1_ne⟩) =
      ⟨wtN ⟨blockStart blocks 9 + 1 + 2 * (m + 1), hk1_ne⟩, .stay, .stay, .right,
        .internal 22⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
  have hsim21 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
    (s := 21) (s' := 22) (by unfold microStride; decide) (by unfold microStride; decide)
    wtN hk1_ne .stay .stay .right hst21 (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks 9 + 1 + (2 * (m + 1) + 1)) (by simp [stepHead]; omega)
  have hst22 : microStep opIdx (symProg.getD opIdx .haltReject) 22
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks 9 + 1 + (2 * (m + 1) + 1) < k + 1 then
        wtN ⟨blockStart blocks 9 + 1 + (2 * (m + 1) + 1), hk1⟩ else .blank) =
      ⟨.one, .stay, .stay, .left, .internal 23⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
  have hupd' : (if hk1 : blockStart blocks 9 + 1 + (2 * (m + 1) + 1) < k + 1 then
      Function.update wtN ⟨blockStart blocks 9 + 1 + (2 * (m + 1) + 1), hk1⟩ .one
      else wtN) = wt' := by
    rw [dif_pos hk1_no]
    have hset := symTapeOfList_set_block_cell blocks blocksN .one
      (idx := 9) (j := 2 * (m + 1) + 1) (hbsN 9) hlen9N h9N_blk
      (by rw [libBlockList_length]; omega) (libBlockList_set_mark st.lib hm1) hk1_no
    dsimp only [wtN, wt']
    rw [hset]
    congr 2
    exact toBlocks_set_lib hlib t bm none st.lib hlib (some (m + 1))
  have hsim22 := simStep_int (h := h) (data := data) htot xData yAssign hop
    (s := 22) (s' := 23) (by unfold microStride; decide) (by unfold microStride; decide)
    wtN wt' .one .stay .stay .left hst22 (dh := dh) (wh := wh) rfl rfl
    (kh := blockStart blocks 9 + 1 + (2 * (m + 1) + 1))
    (kh' := blockStart blocks 9 + 1 + 2 * (m + 1)) (by simp [stepHead]) hupd'
  have hback : ∀ u ≤ 2 * (m + 1) + 1,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + 23, dh, wh, blockStart blocks 9 + 1 + 2 * (m + 1), wt'⟩
        ⟨opIdx * microStride + 23, dh, wh,
          blockStart blocks 9 + (2 * (m + 1) + 1 - u), wt'⟩ u := by
    intro u
    induction u with
    | zero => intro _; simp only [Nat.sub_zero]; convert Simulates.refl _ using 2; omega
    | succ u' ih =>
      intro hu'
      have hu_lt : u' < 2 * (m + 1) + 1 := by omega
      have hih := ih (Nat.le_of_lt hu_lt)
      have hk1_u : blockStart blocks 9 + (2 * (m + 1) + 1 - u') < k + 1 := by omega
      have hcell_u : wt' ⟨blockStart blocks 9 + (2 * (m + 1) + 1 - u'), hk1_u⟩ ≠ .blank := by
        have hfin : (⟨blockStart blocks 9 + (2 * (m + 1) + 1 - u'), hk1_u⟩ : Fin (k + 1)) =
            ⟨blockStart blocks' 9 + 1 + (2 * (m + 1) - u'), by rw [hbs' 9]; omega⟩ :=
          Fin.ext (by dsimp only; rw [hbs' 9]; omega)
        dsimp only [wt']
        rw [hfin, symTapeOfList_flatten_cell blocks' hlen9'
          (by rw [h9'_blk, libBlockList_length]; omega) (by rw [hbs' 9]; omega)]
        exact (hv' _ (List.getElem_mem hlen9')).2 _ (List.getElem_mem _)
      have hst23 : microStep opIdx (symProg.getD opIdx .haltReject) 23
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
          (wt' ⟨blockStart blocks 9 + (2 * (m + 1) + 1 - u'), hk1_u⟩) =
          ⟨wt' ⟨blockStart blocks 9 + (2 * (m + 1) + 1 - u'), hk1_u⟩, .stay, .stay, .left,
            .internal 23⟩ := by
        rw [hop_eq]; dsimp only [microStep, fwdChain]; simp [hcell_u]
      have hsim23 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
        (s := 23) (s' := 23) (by unfold microStride; decide) (by unfold microStride; decide)
        wt' hk1_u .stay .stay .left hst23 (dh := dh) (wh := wh) rfl rfl
        (kh' := blockStart blocks 9 + (2 * (m + 1) + 1 - (u' + 1))) (by simp [stepHead]; omega)
      exact hih.trans hsim23
  have hback_end := hback (2 * (m + 1) + 1) le_rfl
  simp only [Nat.sub_self, Nat.add_zero] at hback_end
  have hwb9 : wt' ⟨blockStart blocks 9, hk1_b9⟩ = .blank := by
    dsimp only [wt']
    have hfin : (⟨blockStart blocks 9, hk1_b9⟩ : Fin (k + 1)) =
        ⟨blockStart blocks' 9, by rw [hbs' 9]; exact hk1_b9⟩ := Fin.ext (hbs' 9).symm
    rw [hfin]
    exact symTapeOfList_flatten_blank blocks' (by omega) (by rw [hbs' 9]; exact hk1_b9)
  have hst23_end : microStep opIdx (symProg.getD opIdx .haltReject) 23
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) .blank =
      ⟨.blank, .stay, .stay, .stay, .internal 24⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
  have hsim23_end := simStep_int_same (h := h) (data := data) htot xData yAssign hop
    (s := 23) (s' := 24) (by unfold microStride; decide) (by unfold microStride; decide)
    wt' hk1_b9 .blank hwb9 .stay .stay .stay hst23_end (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks 9) rfl
  have hret := run_retChain_lt (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 24 9 (.jumpOp (opIdx + 1)) (by unfold microStride; decide)
    (symNextAbs_jumpOp_lt hop1) (by decide)
    (fun s hs _ _ wks => by
      dsimp only [microStep]
      rw [fwdChain_none_of_ge 9 18 (24 + s) _ (by omega)]
      dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), show 24 + s - 24 = s by omega])
    blocks' hv' (a := 0) (by omega)
    (by rw [Nat.zero_add, hbs' 9]; exact le_trans (blockStart_mono (by omega : 9 ≤ 10)) hk10)
    dh wh hdh hwh
  have hret' := retChain_b_to_zero hret
  rw [hbs' 9] at hret'
  have hfin_chain := ((((((((hfwd'.trans hsim18).trans hscan_m).trans hsim19_m).trans
    hsim20_m).trans hsim21).trans hsim22).trans hback_end).trans hsim23_end).trans hret'
  exact hfin_chain.mono (by omega)

private lemma run_readMarkedLibToFlag_tail {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen) (hop1 : opIdx + 1 < symProgLen)
    {f : Fin 5} (hop_eq : symProg.getD opIdx .haltReject = .readMarkedLibToFlag f)
    {l dh : ℕ} (hl1 : 1 ≤ l) (st : SymTMState) (hlib : st.lib ≠ [])
    {m : ℕ} (_hm : m < st.lib.length)
    (t : Bool) (bm : Option ℕ) (hdh : dh ≤ d + 1) {wh : ℕ} (hwh : wh ≤ k + 1)
    (hk_len : blockStart (st.toBlocks l t bm (some m)) 10 ≤ k) (bval : Bool) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let blocks := st.toBlocks l t bm (some m)
    let wt := symTapeOfList k (flattenBlocks blocks)
    let st' : SymTMState := { st with flags := Function.update st.flags f bval }
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride + (if bval then 23 else 22), dh, wh,
        blockStart blocks 9 + 1 + 2 * m, wt⟩
      ⟨(opIdx + 1) * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (st'.toBlocks l t bm (some m)))⟩
      (2 * blockStart blocks 9 + 2 * m + 2 * f.val + 24) := by
  intro prog blocks wt st'
  have hv := SymTMState.toBlocks_valid hl1 st t bm (some m)
  have hblen : blocks.length = 10 := by unfold blocks; rw [toBlocks_length, if_neg hlib]
  have hlen9 : 9 < blocks.length := by omega
  have h9_blk : blocks[9] = libBlockList st.lib (some m) := by
    unfold blocks SymTMState.toBlocks; simp [hlib]
  have hb9_succ : blockStart blocks 10 = blockStart blocks 9 + 2 * st.lib.length + 1 := by
    rw [blockStart_succ hlen9, h9_blk, libBlockList_length]
  have hk10 : blockStart blocks 10 ≤ k := hk_len
  have hk1_b9 : blockStart blocks 9 < k + 1 := by omega
  have hwb9 : wt ⟨blockStart blocks 9, hk1_b9⟩ = .blank := by
    dsimp only [wt]; exact symTapeOfList_flatten_blank blocks (i := 9) (by omega) hk1_b9
  have hf_le : f.val ≤ 4 := Nat.le_of_lt_succ f.isLt
  cases bval
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hback : ∀ u ≤ 2 * m + 1,
        Simulates d k prog xData yAssign
          ⟨opIdx * microStride + 22, dh, wh, blockStart blocks 9 + 1 + 2 * m, wt⟩
          ⟨opIdx * microStride + 22, dh, wh, blockStart blocks 9 + (2 * m + 1 - u), wt⟩ u := by
      intro u
      induction u with
      | zero => intro _; simp only [Nat.sub_zero]; convert Simulates.refl _ using 2; omega
      | succ u' ih =>
        intro hu'
        have hu_lt : u' < 2 * m + 1 := by omega
        have hih := ih (Nat.le_of_lt hu_lt)
        have hk1_u : blockStart blocks 9 + (2 * m + 1 - u') < k + 1 := by omega
        have hcell_u : wt ⟨blockStart blocks 9 + (2 * m + 1 - u'), hk1_u⟩ ≠ .blank := by
          have hfin : (⟨blockStart blocks 9 + (2 * m + 1 - u'), hk1_u⟩ : Fin (k + 1)) =
              ⟨blockStart blocks 9 + 1 + (2 * m - u'), by omega⟩ := Fin.ext (by dsimp only; omega)
          dsimp only [wt]
          rw [hfin, symTapeOfList_flatten_cell blocks hlen9
            (by rw [h9_blk, libBlockList_length]; omega) (by omega)]
          exact (hv _ (List.getElem_mem hlen9)).2 _ (List.getElem_mem _)
        have hst22 : microStep opIdx (symProg.getD opIdx .haltReject) 22
            (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
            (wt ⟨blockStart blocks 9 + (2 * m + 1 - u'), hk1_u⟩) =
            ⟨wt ⟨blockStart blocks 9 + (2 * m + 1 - u'), hk1_u⟩, .stay, .stay, .left,
              .internal 22⟩ := by
          rw [hop_eq]; dsimp only [microStep, fwdChain]; simp [hcell_u]
        have hsim22 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
          (s := 22) (s' := 22) (by unfold microStride; decide) (by unfold microStride; decide)
          wt hk1_u .stay .stay .left hst22 (dh := dh) (wh := wh) rfl rfl
          (kh' := blockStart blocks 9 + (2 * m + 1 - (u' + 1))) (by simp [stepHead]; omega)
        exact hih.trans hsim22
    have hback_end := hback (2 * m + 1) le_rfl
    simp only [Nat.sub_self, Nat.add_zero] at hback_end
    have hst22_end : microStep opIdx (symProg.getD opIdx .haltReject) 22
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) .blank =
        ⟨.blank, .stay, .stay, .stay, .internal 24⟩ := by
      rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
    have hsim22_end := simStep_int_same (h := h) (data := data) htot xData yAssign hop
      (s := 22) (s' := 24) (by unfold microStride; decide) (by unfold microStride; decide)
      wt hk1_b9 .blank hwb9 .stay .stay .stay hst22_end (dh := dh) (wh := wh) rfl rfl
      (kh' := blockStart blocks 9) rfl
    have hret := run_retChain_lt (k := k) (d := d) (h := h) (data := data) htot xData yAssign
      hop hop_eq 24 9 (.internal 60) (by unfold microStride; decide)
      (symNextAbs_internal_lt hop (by unfold microStride; decide)) (by decide)
      (fun s hs _ _ wks => by
        dsimp only [microStep]
        rw [fwdChain_none_of_ge 9 18 (24 + s) _ (by omega)]
        dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_pos (by omega), show 24 + s - 24 = s by omega])
      blocks hv (a := 0) (by omega)
      (by rw [Nat.zero_add]; exact le_trans (blockStart_mono (by omega : 9 ≤ 10)) hk10)
      dh wh hdh hwh
    have hret' : Simulates d k prog xData yAssign
        ⟨opIdx * microStride + 24, dh, wh, blockStart blocks 9, wt⟩
        ⟨opIdx * microStride + 60, dh, wh, 0, wt⟩ (2 * blockStart blocks 9 + 2 * 9 + 1) := by
      simpa [symNextAbs, blockStart_zero] using hret
    have hwfh := run_writeFlagSplit (k := k) (d := d) (h := h) (data := data) (l := l)
      htot xData yAssign hop hop1 60 f (by unfold microStride; omega) false
      (fun s hs _ _ wks => by
        rw [hop_eq]; dsimp only [microStep]
        rw [fwdChain_none_of_ge 9 18 (60 + s) _ (by omega)]
        dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_pos (by omega), show 60 + s - 60 = s by omega])
      st t bm (some m) hdh hwh
    have hk9_le : blockStart blocks 9 ≤ k :=
      le_trans (blockStart_mono (by omega : 9 ≤ 10)) hk10
    exact (((hback_end.trans hsim22_end).trans hret').trans hwfh).mono (by omega)
  · simp only [↓reduceIte]
    have hback : ∀ u ≤ 2 * m + 1,
        Simulates d k prog xData yAssign
          ⟨opIdx * microStride + 23, dh, wh, blockStart blocks 9 + 1 + 2 * m, wt⟩
          ⟨opIdx * microStride + 23, dh, wh, blockStart blocks 9 + (2 * m + 1 - u), wt⟩ u := by
      intro u
      induction u with
      | zero => intro _; simp only [Nat.sub_zero]; convert Simulates.refl _ using 2; omega
      | succ u' ih =>
        intro hu'
        have hu_lt : u' < 2 * m + 1 := by omega
        have hih := ih (Nat.le_of_lt hu_lt)
        have hk1_u : blockStart blocks 9 + (2 * m + 1 - u') < k + 1 := by omega
        have hcell_u : wt ⟨blockStart blocks 9 + (2 * m + 1 - u'), hk1_u⟩ ≠ .blank := by
          have hfin : (⟨blockStart blocks 9 + (2 * m + 1 - u'), hk1_u⟩ : Fin (k + 1)) =
              ⟨blockStart blocks 9 + 1 + (2 * m - u'), by omega⟩ := Fin.ext (by dsimp only; omega)
          dsimp only [wt]
          rw [hfin, symTapeOfList_flatten_cell blocks hlen9
            (by rw [h9_blk, libBlockList_length]; omega) (by omega)]
          exact (hv _ (List.getElem_mem hlen9)).2 _ (List.getElem_mem _)
        have hst23 : microStep opIdx (symProg.getD opIdx .haltReject) 23
            (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
            (wt ⟨blockStart blocks 9 + (2 * m + 1 - u'), hk1_u⟩) =
            ⟨wt ⟨blockStart blocks 9 + (2 * m + 1 - u'), hk1_u⟩, .stay, .stay, .left,
              .internal 23⟩ := by
          rw [hop_eq]; dsimp only [microStep, fwdChain]; simp [hcell_u]
        have hsim23 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
          (s := 23) (s' := 23) (by unfold microStride; decide) (by unfold microStride; decide)
          wt hk1_u .stay .stay .left hst23 (dh := dh) (wh := wh) rfl rfl
          (kh' := blockStart blocks 9 + (2 * m + 1 - (u' + 1))) (by simp [stepHead]; omega)
        exact hih.trans hsim23
    have hback_end := hback (2 * m + 1) le_rfl
    simp only [Nat.sub_self, Nat.add_zero] at hback_end
    have hst23_end : microStep opIdx (symProg.getD opIdx .haltReject) 23
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) .blank =
        ⟨.blank, .stay, .stay, .stay, .internal 42⟩ := by
      rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
    have hsim23_end := simStep_int_same (h := h) (data := data) htot xData yAssign hop
      (s := 23) (s' := 42) (by unfold microStride; decide) (by unfold microStride; decide)
      wt hk1_b9 .blank hwb9 .stay .stay .stay hst23_end (dh := dh) (wh := wh) rfl rfl
      (kh' := blockStart blocks 9) rfl
    have hret := run_retChain_lt (k := k) (d := d) (h := h) (data := data) htot xData yAssign
      hop hop_eq 42 9 (.internal 71) (by unfold microStride; decide)
      (symNextAbs_internal_lt hop (by unfold microStride; decide)) (by decide)
      (fun s hs _ _ wks => by
        dsimp only [microStep]
        rw [fwdChain_none_of_ge 9 18 (42 + s) _ (by omega)]
        dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
          show 42 + s - 42 = s by omega])
      blocks hv (a := 0) (by omega)
      (by rw [Nat.zero_add]; exact le_trans (blockStart_mono (by omega : 9 ≤ 10)) hk10)
      dh wh hdh hwh
    have hret' : Simulates d k prog xData yAssign
        ⟨opIdx * microStride + 42, dh, wh, blockStart blocks 9, wt⟩
        ⟨opIdx * microStride + 71, dh, wh, 0, wt⟩ (2 * blockStart blocks 9 + 2 * 9 + 1) := by
      simpa [symNextAbs, blockStart_zero] using hret
    have hwfh := run_writeFlagSplit (k := k) (d := d) (h := h) (data := data) (l := l)
      htot xData yAssign hop hop1 71 f (by unfold microStride; omega) true
      (fun s hs _ _ wks => by
        rw [hop_eq]; dsimp only [microStep]
        rw [fwdChain_none_of_ge 9 18 (71 + s) _ (by omega)]
        dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), show 71 + s - 71 = s by omega])
      st t bm (some m) hdh hwh
    have hk9_le : blockStart blocks 9 ≤ k :=
      le_trans (blockStart_mono (by omega : 9 ≤ 10)) hk10
    exact (((hback_end.trans hsim23_end).trans hret').trans hwfh).mono (by omega)

lemma run_readMarkedLibToFlag {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen) (hop1 : opIdx + 1 < symProgLen)
    (f : Fin 5) (hop_eq : symProg.getD opIdx .haltReject = .readMarkedLibToFlag f)
    {l dh : ℕ} (hl1 : 1 ≤ l) (st : SymTMState) {m : ℕ} (hm : m < st.lib.length)
    (t : Bool) (bm : Option ℕ) (hdh : dh ≤ d + 1) {wh : ℕ} (hwh : wh ≤ k + 1)
    (hk_len : blockStart (st.toBlocks l t bm (some m)) 10 ≤ k) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let st' : SymTMState := { st with flags := Function.update st.flags f st.lib[m] }
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (st.toBlocks l t bm (some m)))⟩
      ⟨(opIdx + 1) * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (st'.toBlocks l t bm (some m)))⟩
      (4 * blockStart (st.toBlocks l t bm (some m)) 9 + 4 * st.lib.length + 75) := by
  intro prog st'
  have hlib : st.lib ≠ [] := List.ne_nil_of_length_pos (by omega)
  set blocks := st.toBlocks l t bm (some m)
  have hv := SymTMState.toBlocks_valid hl1 st t bm (some m)
  have hblen : blocks.length = 10 := by unfold blocks; rw [toBlocks_length, if_neg hlib]
  have hlen9 : 9 < blocks.length := by omega
  have h9_blk : blocks[9] = libBlockList st.lib (some m) := by
    unfold blocks SymTMState.toBlocks; simp [hlib]
  have hb9_succ : blockStart blocks 10 = blockStart blocks 9 + 2 * st.lib.length + 1 := by
    rw [blockStart_succ hlen9, h9_blk, libBlockList_length]
  have hk10 : blockStart blocks 10 ≤ k := hk_len
  have hfwd := run_fwdChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 0 9 18 (by unfold microStride; decide) (by unfold microStride; decide)
    (fun s hs _ _ wks stf hf => by
      dsimp only [microStep]; rw [Nat.zero_add, hf]
      rcases stf with ⟨w, md, mw, mk, nx⟩
      cases nx with | internal _ => simp only [Nat.zero_add] | _ => rfl)
    blocks hv (a := 0) (by omega)
    (le_trans (blockStart_mono (by omega : 9 ≤ 10)) hk10) dh wh hdh hwh
  have hfwd' := fwdChain_zero_to_b hfwd
  set wt := symTapeOfList k (flattenBlocks blocks)
  have hk1_b9 : blockStart blocks 9 < k + 1 := by omega
  have hst18 : microStep opIdx (symProg.getD opIdx .haltReject) 18
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (wt ⟨blockStart blocks 9, hk1_b9⟩) =
      ⟨wt ⟨blockStart blocks 9, hk1_b9⟩, .stay, .stay, .right, .internal 19⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
  have hsim18 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
    (s := 18) (s' := 19) (by unfold microStride; decide) (by unfold microStride; decide)
    wt hk1_b9 .stay .stay .right hst18 (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks 9 + 1) (by simp [stepHead]; omega)
  have hscan : ∀ u ≤ m,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + 19, dh, wh, blockStart blocks 9 + 1, wt⟩
        ⟨opIdx * microStride + 19, dh, wh, blockStart blocks 9 + 1 + 2 * u, wt⟩ (2 * u) := by
    intro u
    induction u with
    | zero => intro _; simp only [Nat.mul_zero, Nat.add_zero]; exact Simulates.refl _
    | succ u' ih =>
      intro hu'
      have hu_lt : u' < m := by omega
      have hih := ih (Nat.le_of_lt hu_lt)
      have hk1_e : blockStart blocks 9 + 1 + 2 * u' < k + 1 := by omega
      have hk1_o : blockStart blocks 9 + 1 + (2 * u' + 1) < k + 1 := by omega
      have hcell_e : wt ⟨blockStart blocks 9 + 1 + 2 * u', hk1_e⟩ =
          if st.lib[u'] then .one else .zero := by
        dsimp only [wt]
        rw [symTapeOfList_block_cell blocks blocks rfl hlen9 h9_blk
          (by rw [libBlockList_length]; omega) hk1_e,
          libBlockList_getElem_even _ _ (by omega)]
      have hcell_o : wt ⟨blockStart blocks 9 + 1 + (2 * u' + 1), hk1_o⟩ = .zero := by
        dsimp only [wt]
        rw [symTapeOfList_block_cell blocks blocks rfl hlen9 h9_blk
          (by rw [libBlockList_length]; omega) hk1_o,
          libBlockList_getElem_odd _ _ (by omega), if_neg (by simp; omega)]
      have hst19 : microStep opIdx (symProg.getD opIdx .haltReject) 19
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
          (if st.lib[u'] then .one else .zero) =
          ⟨if st.lib[u'] then .one else .zero, .stay, .stay, .right,
            .internal (if st.lib[u'] then 21 else 20)⟩ := by
        rw [hop_eq]; dsimp only [microStep, fwdChain]; cases st.lib[u'] <;> simp
      have hsim19 := simStep_int_same (h := h) (data := data) htot xData yAssign hop
        (s := 19) (s' := if st.lib[u'] then 21 else 20)
        (by unfold microStride; decide)
        (by cases st.lib[u'] <;> unfold microStride <;> decide)
        wt hk1_e (if st.lib[u'] then .one else .zero) hcell_e .stay .stay .right hst19
        (dh := dh) (wh := wh) rfl rfl (kh' := blockStart blocks 9 + 1 + (2 * u' + 1))
        (by simp [stepHead]; omega)
      have hst20 : microStep opIdx (symProg.getD opIdx .haltReject)
          (if st.lib[u'] then 21 else 20)
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) .zero =
          ⟨.zero, .stay, .stay, .right, .internal 19⟩ := by
        rw [hop_eq]; dsimp only [microStep, fwdChain]; cases st.lib[u'] <;> simp
      have hsim20 := simStep_int_same (h := h) (data := data) htot xData yAssign hop
        (s := if st.lib[u'] then 21 else 20) (s' := 19)
        (by cases st.lib[u'] <;> unfold microStride <;> decide)
        (by unfold microStride; decide)
        wt hk1_o .zero hcell_o .stay .stay .right hst20 (dh := dh) (wh := wh) rfl rfl
        (kh' := blockStart blocks 9 + 1 + 2 * (u' + 1)) (by simp [stepHead]; omega)
      exact (hih.trans hsim19).trans hsim20
  have hscan_m := hscan m le_rfl
  have hk1_me : blockStart blocks 9 + 1 + 2 * m < k + 1 := by omega
  have hk1_mo : blockStart blocks 9 + 1 + (2 * m + 1) < k + 1 := by omega
  have hcell_me : wt ⟨blockStart blocks 9 + 1 + 2 * m, hk1_me⟩ =
      if st.lib[m] then .one else .zero := by
    dsimp only [wt]
    rw [symTapeOfList_block_cell blocks blocks rfl hlen9 h9_blk
      (by rw [libBlockList_length]; omega) hk1_me, libBlockList_getElem_even _ _ hm]
  have hcell_mo : wt ⟨blockStart blocks 9 + 1 + (2 * m + 1), hk1_mo⟩ = .one := by
    dsimp only [wt]
    rw [symTapeOfList_block_cell blocks blocks rfl hlen9 h9_blk
      (by rw [libBlockList_length]; omega) hk1_mo, libBlockList_getElem_odd _ _ hm, if_pos rfl]
  have hst19_m : microStep opIdx (symProg.getD opIdx .haltReject) 19
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if st.lib[m] then .one else .zero) =
      ⟨if st.lib[m] then .one else .zero, .stay, .stay, .right,
        .internal (if st.lib[m] then 21 else 20)⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; cases st.lib[m] <;> simp
  have hsim19_m := simStep_int_same (h := h) (data := data) htot xData yAssign hop
    (s := 19) (s' := if st.lib[m] then 21 else 20)
    (by unfold microStride; decide)
    (by cases st.lib[m] <;> unfold microStride <;> decide)
    wt hk1_me (if st.lib[m] then .one else .zero) hcell_me .stay .stay .right hst19_m
    (dh := dh) (wh := wh) rfl rfl (kh' := blockStart blocks 9 + 1 + (2 * m + 1))
    (by simp [stepHead]; omega)
  have hst20_m : microStep opIdx (symProg.getD opIdx .haltReject)
      (if st.lib[m] then 21 else 20)
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) .one =
      ⟨.one, .stay, .stay, .left, .internal (if st.lib[m] then 23 else 22)⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; cases st.lib[m] <;> simp
  have hsim20_m := simStep_int_same (h := h) (data := data) htot xData yAssign hop
    (s := if st.lib[m] then 21 else 20) (s' := if st.lib[m] then 23 else 22)
    (by cases st.lib[m] <;> unfold microStride <;> decide)
    (by cases st.lib[m] <;> unfold microStride <;> decide)
    wt hk1_mo .one hcell_mo .stay .stay .left hst20_m (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks 9 + 1 + 2 * m) (by simp [stepHead])
  have htail := run_readMarkedLibToFlag_tail (k := k) (d := d) (h := h) (data := data)
    htot xData yAssign hop hop1 hop_eq hl1 st hlib hm t bm hdh hwh hk_len st.lib[m]
  have hfin_chain := (((((hfwd'.trans hsim18).trans hscan_m).trans hsim19_m).trans
    hsim20_m).trans htail)
  have hb9_eq : blockStart blocks 9 = blockStart (st.toBlocks l t bm (some m)) 9 := rfl
  rw [hb9_eq] at hfin_chain
  exact hfin_chain.mono (by omega)

lemma run_clearLibMarks {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen) (hop1 : opIdx + 1 < symProgLen)
    (hop_eq : symProg.getD opIdx .haltReject = .clearLibMarks)
    {l dh : ℕ} (hl1 : 1 ≤ l) (st : SymTMState) (hlib : st.lib ≠ [])
    (t : Bool) (bm : Option ℕ) (lm : Option ℕ)
    (hdh : dh ≤ d + 1) {wh : ℕ} (hwh : wh ≤ k + 1)
    (hk_len : blockStart (st.toBlocks l t bm lm) 10 ≤ k) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, dh, wh, 0, symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm))⟩
      ⟨(opIdx + 1) * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (st.toBlocks l t bm none))⟩
      (4 * blockStart (st.toBlocks l t bm lm) 9 + 6 * st.lib.length + 50) := by
  intro prog
  set blocks := st.toBlocks l t bm lm
  set blocks' := st.toBlocks l t bm none
  have hv := SymTMState.toBlocks_valid hl1 st t bm lm
  have hv' := SymTMState.toBlocks_valid hl1 st t bm none
  have hblen : blocks.length = 10 := by unfold blocks; rw [toBlocks_length, if_neg hlib]
  have hblen' : blocks'.length = 10 := by unfold blocks'; rw [toBlocks_length, if_neg hlib]
  have hlen9 : 9 < blocks.length := by omega
  have hlen9' : 9 < blocks'.length := by omega
  have h9_blk : blocks[9] = libBlockList st.lib lm := by
    unfold blocks SymTMState.toBlocks; simp [hlib]
  have h9'_blk : blocks'[9] = libBlockList st.lib none := by
    unfold blocks' SymTMState.toBlocks; simp [hlib]
  have hb9_succ : blockStart blocks 10 = blockStart blocks 9 + 2 * st.lib.length + 1 := by
    rw [blockStart_succ hlen9, h9_blk, libBlockList_length]
  have hk10 : blockStart blocks 10 ≤ k := hk_len
  have hbs' : ∀ j, blockStart blocks' j = blockStart blocks j := by
    intro j
    have h1 := blockStart_set_same_len blocks (libBlockList st.lib none) hlen9
      (by rw [h9_blk, libBlockList_length, libBlockList_length]) j
    rw [toBlocks_set_lib hlib t bm lm st.lib hlib none] at h1
    exact h1
  have hfwd := run_fwdChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 0 9 18 (by unfold microStride; decide) (by unfold microStride; decide)
    (fun s hs _ _ wks stf hf => by
      dsimp only [microStep]; rw [Nat.zero_add, hf]
      rcases stf with ⟨w, md, mw, mk, nx⟩
      cases nx with | internal _ => simp only [Nat.zero_add] | _ => rfl)
    blocks hv (a := 0) (by omega)
    (le_trans (blockStart_mono (by omega : 9 ≤ 10)) hk10) dh wh hdh hwh
  have hfwd' := fwdChain_zero_to_b hfwd
  set wt := symTapeOfList k (flattenBlocks blocks)
  set wt' := symTapeOfList k (flattenBlocks blocks')
  have hk1_b9 : blockStart blocks 9 < k + 1 := by omega
  have hst18 : microStep opIdx (symProg.getD opIdx .haltReject) 18
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (wt ⟨blockStart blocks 9, hk1_b9⟩) =
      ⟨wt ⟨blockStart blocks 9, hk1_b9⟩, .stay, .stay, .right, .internal 19⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
  have hsim18 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
    (s := 18) (s' := 19) (by unfold microStride; decide) (by unfold microStride; decide)
    wt hk1_b9 .stay .stay .right hst18 (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks 9 + 1) (by simp [stepHead]; omega)
  have hclear : ∀ p ≤ st.lib.length,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + 19, dh, wh, blockStart blocks 9 + 1, wt⟩
        ⟨opIdx * microStride + 19, dh, wh, blockStart blocks 9 + 1 + 2 * p,
          symTapeOfList k (flattenBlocks (blocks.set 9 (libClearAt st.lib lm p)))⟩
        (2 * p) := by
    intro p
    induction p with
    | zero =>
      intro _
      have h0 : blocks.set 9 (libClearAt st.lib lm 0) = blocks := by
        rw [libClearAt_zero, ← h9_blk, List.set_getElem_self]
      rw [h0]; simp only [Nat.mul_zero, Nat.add_zero]; exact Simulates.refl _
    | succ p' ih =>
      intro hp'
      have hp_lt : p' < st.lib.length := by omega
      have hih := ih (Nat.le_of_lt hp_lt)
      set bl_p := blocks.set 9 (libClearAt st.lib lm p')
      set bl_n := blocks.set 9 (libClearAt st.lib lm (p' + 1))
      set wt_p := symTapeOfList k (flattenBlocks bl_p)
      set wt_n := symTapeOfList k (flattenBlocks bl_n)
      have hbs_p : blockStart bl_p 9 = blockStart blocks 9 :=
        blockStart_set_same_len blocks _ hlen9
          (by rw [h9_blk, libClearAt_length, libBlockList_length]) 9
      have hlen_p : 9 < bl_p.length := by simp [bl_p, hblen]
      have h9_p : bl_p[9] = libClearAt st.lib lm p' := by simp [bl_p]
      have hk1_e : blockStart blocks 9 + 1 + 2 * p' < k + 1 := by omega
      have hk1_o : blockStart blocks 9 + 1 + (2 * p' + 1) < k + 1 := by omega
      have hne_e : wt_p ⟨blockStart blocks 9 + 1 + 2 * p', hk1_e⟩ ≠ .blank := by
        have hfin : (⟨blockStart blocks 9 + 1 + 2 * p', hk1_e⟩ : Fin (k + 1)) =
            ⟨blockStart bl_p 9 + 1 + 2 * p', by rw [hbs_p]; exact hk1_e⟩ :=
          Fin.ext (by dsimp only; rw [hbs_p])
        dsimp only [wt_p]
        rw [hfin, symTapeOfList_flatten_cell bl_p hlen_p
          (by rw [h9_p, libClearAt_length]; omega) (by rw [hbs_p]; exact hk1_e)]
        simp only [h9_p]
        exact (libClearAt_valid hlib lm p').2 _ (List.getElem_mem _)
      have hst19 : microStep opIdx (symProg.getD opIdx .haltReject) 19
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
          (wt_p ⟨blockStart blocks 9 + 1 + 2 * p', hk1_e⟩) =
          ⟨wt_p ⟨blockStart blocks 9 + 1 + 2 * p', hk1_e⟩, .stay, .stay, .right,
            .internal 20⟩ := by
        rw [hop_eq]; dsimp only [microStep, fwdChain]; simp [hne_e]
      have hsim19 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
        (s := 19) (s' := 20) (by unfold microStride; decide) (by unfold microStride; decide)
        wt_p hk1_e .stay .stay .right hst19 (dh := dh) (wh := wh) rfl rfl
        (kh' := blockStart blocks 9 + 1 + (2 * p' + 1)) (by simp [stepHead]; omega)
      have hst20 : microStep opIdx (symProg.getD opIdx .haltReject) 20
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
          (if hk1 : blockStart blocks 9 + 1 + (2 * p' + 1) < k + 1 then
            wt_p ⟨blockStart blocks 9 + 1 + (2 * p' + 1), hk1⟩ else .blank) =
          ⟨.zero, .stay, .stay, .right, .internal 19⟩ := by
        rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
      have hupd : (if hk1 : blockStart blocks 9 + 1 + (2 * p' + 1) < k + 1 then
          Function.update wt_p ⟨blockStart blocks 9 + 1 + (2 * p' + 1), hk1⟩ .zero else wt_p) =
          wt_n := by
        rw [dif_pos hk1_o]
        have hset := symTapeOfList_set_block_cell blocks bl_p .zero (idx := 9) (j := 2 * p' + 1)
          hbs_p hlen_p h9_p (by rw [libClearAt_length]; omega)
          (libClearAt_set_zero st.lib lm hp_lt) hk1_o
        dsimp only [wt_p, wt_n]
        rw [hset]
        congr 2
        simp [bl_p, bl_n, List.set_set]
      have hsim20 := simStep_int (h := h) (data := data) htot xData yAssign hop
        (s := 20) (s' := 19) (by unfold microStride; decide) (by unfold microStride; decide)
        wt_p wt_n .zero .stay .stay .right hst20 (dh := dh) (wh := wh) rfl rfl
        (kh := blockStart blocks 9 + 1 + (2 * p' + 1))
        (kh' := blockStart blocks 9 + 1 + 2 * (p' + 1)) (by simp [stepHead]; omega) hupd
      exact (hih.trans hsim19).trans hsim20
  have hclear_end := hclear st.lib.length le_rfl
  have hbl_end : blocks.set 9 (libClearAt st.lib lm st.lib.length) = blocks' := by
    rw [libClearAt_end]; exact toBlocks_set_lib hlib t bm lm st.lib hlib none
  rw [hbl_end] at hclear_end
  have hk1_end : blockStart blocks 9 + 1 + 2 * st.lib.length < k + 1 := by omega
  have hwb_end : wt' ⟨blockStart blocks 9 + 1 + 2 * st.lib.length, hk1_end⟩ = .blank := by
    dsimp only [wt']
    have hfin : (⟨blockStart blocks 9 + 1 + 2 * st.lib.length, hk1_end⟩ : Fin (k + 1)) =
        ⟨blockStart blocks' 10, by rw [hbs' 10, hb9_succ]; omega⟩ :=
      Fin.ext (by dsimp only; rw [hbs' 10, hb9_succ]; omega)
    rw [hfin]
    exact symTapeOfList_flatten_blank blocks' (by omega) (by rw [hbs' 10]; omega)
  have hst19_end : microStep opIdx (symProg.getD opIdx .haltReject) 19
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) .blank =
      ⟨.blank, .stay, .stay, .stay, .internal 21⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
  have hsim19_end := simStep_int_same (h := h) (data := data) htot xData yAssign hop
    (s := 19) (s' := 21) (by unfold microStride; decide) (by unfold microStride; decide)
    wt' hk1_end .blank hwb_end .stay .stay .stay hst19_end (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks 9 + 1 + 2 * st.lib.length) rfl
  have hret := run_retChain_lt (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 21 10 (.jumpOp (opIdx + 1)) (by unfold microStride; decide)
    (symNextAbs_jumpOp_lt hop1) (by decide)
    (fun s hs _ _ wks => by
      dsimp only [microStep]
      rw [fwdChain_none_of_ge 9 18 (21 + s) _ (by omega)]
      dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), show 21 + s - 21 = s by omega])
    blocks' hv' (a := 0) (by omega) (by rw [Nat.zero_add, hbs' 10]; exact hk10) dh wh hdh hwh
  have hret' := retChain_b_to_zero hret
  rw [hbs' 10, hb9_succ] at hret'
  have heq_kh : blockStart blocks 9 + 2 * st.lib.length + 1 =
      blockStart blocks 9 + 1 + 2 * st.lib.length := by omega
  rw [heq_kh] at hret'
  have hfin_chain := (((hfwd'.trans hsim18).trans hclear_end).trans hsim19_end).trans hret'
  exact hfin_chain.mono (by omega)

private lemma microStep_appendLib_false {opIdx s : ℕ} (hs13 : 13 ≤ s) (hs55 : s < 55)
    (ds ws : TapeSym) (wks : WorkSym) :
    microStep opIdx .appendLibWireFromB1 s ds ws wks =
      match fwdChain 9 18 (s - 13) wks with
      | some st => ⟨st.writeWork, st.moveData, st.moveWit, st.moveWork,
          match st.next with | .internal x => .internal (13 + x) | o => o⟩
      | none =>
        if s - 13 - 18 = 0 then ⟨wks, .stay, .stay, .right, .internal (s + 1)⟩
        else if s - 13 - 18 = 1 then
          if wks = .blank then ⟨.zero, .stay, .stay, .right, .internal (s + 1)⟩
          else ⟨wks, .stay, .stay, .right, .internal s⟩
        else if s - 13 - 18 = 2 then ⟨.zero, .stay, .stay, .right, .internal (s + 1)⟩
        else retChain 34 10 (.jumpOp (opIdx + 1)) (s - 13 - 18 - 3) wks := by
  dsimp only [microStep]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hs55]
  rfl

private lemma microStep_appendLib_true {opIdx s : ℕ} (hs55 : 55 ≤ s)
    (ds ws : TapeSym) (wks : WorkSym) :
    microStep opIdx .appendLibWireFromB1 s ds ws wks =
      match fwdChain 9 18 (s - 55) wks with
      | some st => ⟨st.writeWork, st.moveData, st.moveWit, st.moveWork,
          match st.next with | .internal x => .internal (55 + x) | o => o⟩
      | none =>
        if s - 55 - 18 = 0 then ⟨wks, .stay, .stay, .right, .internal (s + 1)⟩
        else if s - 55 - 18 = 1 then
          if wks = .blank then ⟨.one, .stay, .stay, .right, .internal (s + 1)⟩
          else ⟨wks, .stay, .stay, .right, .internal s⟩
        else if s - 55 - 18 = 2 then ⟨.zero, .stay, .stay, .right, .internal (s + 1)⟩
        else retChain 76 10 (.jumpOp (opIdx + 1)) (s - 55 - 18 - 3) wks := by
  dsimp only [microStep]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega)]
  rfl

lemma run_appendLibWireFromB1 {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen) (hop1 : opIdx + 1 < symProgLen)
    (hop_eq : symProg.getD opIdx .haltReject = .appendLibWireFromB1)
    {l dh : ℕ} (hl1 : 1 ≤ l) (st : SymTMState) (t : Bool) (bm : Option ℕ)
    (hdh : dh ≤ d + 1) {wh : ℕ} (hwh : wh ≤ k + 1)
    (hk_len : blockStart ({ st with lib := st.lib ++ [st.flags 3] }.toBlocks l t bm none) 10 ≤ k) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let st' : SymTMState := { st with lib := st.lib ++ [st.flags 3] }
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (st.toBlocks l t bm none))⟩
      ⟨(opIdx + 1) * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (st'.toBlocks l t bm none))⟩
      (4 * blockStart (st.toBlocks l t bm none) 9 + 6 * st.lib.length + 75) := by
  intro prog st'
  have ⟨_, _, hk6⟩ := hl_pos_of_htot htot
  set blocks := st.toBlocks l t bm none
  set blocks' := st'.toBlocks l t bm none
  have hv := SymTMState.toBlocks_valid hl1 st t bm none
  have hv' := SymTMState.toBlocks_valid hl1 st' t bm none
  have hlib' : st'.lib ≠ [] := by simp [st']
  have hblen' : blocks'.length = 10 := by unfold blocks'; rw [toBlocks_length, if_neg hlib']
  obtain ⟨hpfx_len, hbs9, h0_eq, hne_eq⟩ := toBlocks_pfx9_eq l st t bm none
  obtain ⟨_, hbs'9, _, hne'_eq⟩ := toBlocks_pfx9_eq l st' t bm none
  set st0 : SymTMState := { st with lib := [] }
  set pfx9 := st0.toBlocks l t bm none
  have h9'_blk : blocks'[9] = libBlockList st'.lib none := by
    unfold blocks' SymTMState.toBlocks; simp [hlib']
  have hbs'10 : blockStart blocks' 10 =
      (flattenBlocks pfx9).length + 2 * (st.lib.length + 1) + 1 := by
    rw [blockStart_succ (by omega : 9 < blocks'.length), hbs'9, h9'_blk, libBlockList_length]
    dsimp only [st']
    simp only [List.length_append, List.length_singleton]
  have hk_pfx : (flattenBlocks pfx9).length + 2 * (st.lib.length + 1) + 1 ≤ k := by
    rw [← hbs'10]; exact hk_len
  have hk_pfx' : blockStart blocks 9 + 2 * (st.lib.length + 1) + 1 ≤ k := by
    rw [hbs9]; exact hk_pfx
  have hk9 : blockStart blocks 9 ≤ k := by rw [hbs9]; omega
  have hlen9_le : 9 ≤ blocks.length := by unfold blocks; rw [toBlocks_length]; split_ifs <;> omega
  set wt0 := symTapeOfList k (flattenBlocks blocks)
  have hwalk4 : ∀ j ≤ 4,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride, dh, wh, 0, wt0⟩
        ⟨opIdx * microStride + j, dh, wh, j, wt0⟩ j := by
    intro j
    induction j with
    | zero => intro _; simp only [Nat.add_zero]
              exact Simulates.refl ⟨opIdx * microStride, dh, wh, 0, wt0⟩
    | succ j' ih =>
      intro hj'
      have hih := ih (by omega)
      have hk1 : j' < k + 1 := by omega
      have hst : microStep opIdx (symProg.getD opIdx .haltReject) j'
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) (wt0 ⟨j', hk1⟩) =
          ⟨wt0 ⟨j', hk1⟩, .stay, .stay, .right, .internal (j' + 1)⟩ := by
        rcases (by omega : j' = 0 ∨ j' = 1 ∨ j' = 2 ∨ j' = 3) with rfl | rfl | rfl | rfl <;>
          (rw [hop_eq]; simp only [microStep, Nat.reduceLT, ↓reduceIte])
      have hsim := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
        (s := j') (s' := j' + 1) (by unfold microStride; omega) (by unfold microStride; omega)
        wt0 hk1 .stay .stay .right hst (dh := dh) (wh := wh) rfl rfl
        (kh' := j' + 1) (by simp only [stepHead]; rw [if_pos (by omega)])
      exact hih.trans hsim
  have hwalk4_end := hwalk4 4 le_rfl
  have hk_4 : 4 < k + 1 := by omega
  have hflag3 : wt0 ⟨4, hk_4⟩ = if st.flags 3 then .one else .zero := by
    dsimp only [wt0]
    exact toBlocks_read_flag (l := l) hk6 st t bm none 3
  have hmid_split : ∀ bval : Bool, st.flags 3 = bval →
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + 4, dh, wh, 4, wt0⟩
        ⟨opIdx * microStride + (if bval then 55 else 13), dh, wh, 0, wt0⟩ 5 := by
    intro bval hb
    have hpre_w : Simulates d k prog xData yAssign
        ⟨opIdx * microStride + 4, dh, wh, 4, wt0⟩
        ⟨opIdx * microStride + (if bval then 9 else 5), dh, wh, 3, wt0⟩ 1 := by
      have hc4 : wt0 ⟨4, hk_4⟩ = if bval then .one else .zero := by rw [hflag3, hb]
      have hst4 : microStep opIdx (symProg.getD opIdx .haltReject) 4
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
          (if bval then .one else .zero) =
          ⟨if bval then .one else .zero, .stay, .stay, .left,
            .internal (if bval then 9 else 5)⟩ := by
        rw [hop_eq]; dsimp only [microStep]; cases bval <;> simp
      exact simStep_int_same (h := h) (data := data) htot xData yAssign hop
        (s := 4) (s' := if bval then 9 else 5) (by unfold microStride; decide)
        (by cases bval <;> unfold microStride <;> decide)
        wt0 hk_4 (if bval then .one else .zero) hc4 .stay .stay .left hst4
        (dh := dh) (wh := wh) rfl rfl (kh' := 3) (by simp [stepHead])
    cases bval
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hback3 : ∀ u ≤ 3,
          Simulates d k prog xData yAssign
            ⟨opIdx * microStride + 5, dh, wh, 3, wt0⟩
            ⟨opIdx * microStride + (5 + u), dh, wh, 3 - u, wt0⟩ u := by
        intro u
        induction u with
        | zero => intro _; exact Simulates.refl _
        | succ u' ih =>
          intro hu'
          have hih := ih (by omega)
          have hk1 : 3 - u' < k + 1 := by omega
          have hst : microStep opIdx (symProg.getD opIdx .haltReject) (5 + u')
              (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
              (wt0 ⟨3 - u', hk1⟩) =
              ⟨wt0 ⟨3 - u', hk1⟩, .stay, .stay, .left, .internal (5 + u' + 1)⟩ := by
            rw [hop_eq]; dsimp only [microStep]
            rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]
          have hsim := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
            (s := 5 + u') (s' := 5 + u' + 1) (by unfold microStride; omega)
            (by unfold microStride; omega) wt0 hk1 .stay .stay .left hst
            (dh := dh) (wh := wh) rfl rfl (kh' := 3 - (u' + 1))
            (by simp [stepHead, show 3 - u' ≠ 0 by omega]; omega)
          convert hih.trans hsim using 2; omega
      have hbk := hback3 3 le_rfl
      rw [Nat.sub_self] at hbk
      have hk_0 : 0 < k + 1 := by omega
      have hst8 : microStep opIdx (symProg.getD opIdx .haltReject) 8
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) (wt0 ⟨0, hk_0⟩) =
          ⟨wt0 ⟨0, hk_0⟩, .stay, .stay, .stay, .internal 13⟩ := by
        rw [hop_eq]; dsimp only [microStep]
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]
      have hsim8 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
        (s := 8) (s' := 13) (by unfold microStride; decide) (by unfold microStride; decide)
        wt0 hk_0 .stay .stay .stay hst8 (dh := dh) (wh := wh) rfl rfl (kh' := 0) rfl
      exact (((hpre_w.trans hbk).trans hsim8).mono (by omega))
    · simp only [↓reduceIte]
      have hback3 : ∀ u ≤ 3,
          Simulates d k prog xData yAssign
            ⟨opIdx * microStride + 9, dh, wh, 3, wt0⟩
            ⟨opIdx * microStride + (9 + u), dh, wh, 3 - u, wt0⟩ u := by
        intro u
        induction u with
        | zero => intro _; exact Simulates.refl _
        | succ u' ih =>
          intro hu'
          have hih := ih (by omega)
          have hk1 : 3 - u' < k + 1 := by omega
          have hst : microStep opIdx (symProg.getD opIdx .haltReject) (9 + u')
              (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
              (wt0 ⟨3 - u', hk1⟩) =
              ⟨wt0 ⟨3 - u', hk1⟩, .stay, .stay, .left, .internal (9 + u' + 1)⟩ := by
            rw [hop_eq]; dsimp only [microStep]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
              if_pos (by omega)]
          have hsim := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
            (s := 9 + u') (s' := 9 + u' + 1) (by unfold microStride; omega)
            (by unfold microStride; omega) wt0 hk1 .stay .stay .left hst
            (dh := dh) (wh := wh) rfl rfl (kh' := 3 - (u' + 1))
            (by simp [stepHead, show 3 - u' ≠ 0 by omega]; omega)
          convert hih.trans hsim using 2; omega
      have hbk := hback3 3 le_rfl
      rw [Nat.sub_self] at hbk
      have hk_0 : 0 < k + 1 := by omega
      have hst12 : microStep opIdx (symProg.getD opIdx .haltReject) 12
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) (wt0 ⟨0, hk_0⟩) =
          ⟨wt0 ⟨0, hk_0⟩, .stay, .stay, .stay, .internal 55⟩ := by
        rw [hop_eq]; dsimp only [microStep]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
          if_neg (by omega)]
      have hsim12 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
        (s := 12) (s' := 55) (by unfold microStride; decide) (by unfold microStride; decide)
        wt0 hk_0 .stay .stay .stay hst12 (dh := dh) (wh := wh) rfl rfl (kh' := 0) rfl
      exact (((hpre_w.trans hbk).trans hsim12).mono (by omega))
  have hmid_split' := hmid_split (st.flags 3) rfl
  set baseOff := if st.flags 3 then 55 else 13
  set bSym : WorkSym := if st.flags 3 then .one else .zero
  have hfwd := run_fwdChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq baseOff 9 18
    (by dsimp only [baseOff]; cases st.flags 3 <;> unfold microStride <;> decide)
    (by dsimp only [baseOff]; cases st.flags 3 <;> unfold microStride <;> decide)
    (fun s hs _ _ wks stf hf => by
      dsimp only [baseOff]
      cases st.flags 3
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [microStep_appendLib_false (by omega) (by omega), Nat.add_sub_cancel_left, hf]
        rfl
      · simp only [↓reduceIte]
        rw [microStep_appendLib_true (by omega), Nat.add_sub_cancel_left, hf]
        rfl)
    blocks hv (a := 0) (by omega) (by rw [Nat.zero_add]; exact hk9) dh wh hdh hwh
  have hfwd' : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + baseOff, dh, wh, 0, wt0⟩
      ⟨opIdx * microStride + (baseOff + 18), dh, wh, blockStart blocks 9, wt0⟩
      (2 * blockStart blocks 9 + 19) := by
    simpa only [blockStart_zero, Nat.zero_add, Nat.sub_zero,
      show ¬ (9 = 0) by decide, ↓reduceIte,
      show 2 * blockStart blocks 9 + 2 * 9 + 1 = 2 * blockStart blocks 9 + 19 by omega]
      using hfwd
  have hk1_b9 : blockStart blocks 9 < k + 1 := by omega
  have hst18 : microStep opIdx (symProg.getD opIdx .haltReject) (baseOff + 18)
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (wt0 ⟨blockStart blocks 9, hk1_b9⟩) =
      ⟨wt0 ⟨blockStart blocks 9, hk1_b9⟩, .stay, .stay, .right, .internal (baseOff + 19)⟩ := by
    rw [hop_eq]; dsimp only [baseOff]
    cases st.flags 3
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [microStep_appendLib_false (by decide) (by decide)]
      simp [fwdChain]
    · simp only [↓reduceIte]
      rw [microStep_appendLib_true (by decide)]
      simp [fwdChain]
  have hsim18 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
    (s := baseOff + 18) (s' := baseOff + 19)
    (by dsimp only [baseOff]; cases st.flags 3 <;> unfold microStride <;> decide)
    (by dsimp only [baseOff]; cases st.flags 3 <;> unfold microStride <;> decide)
    wt0 hk1_b9 .stay .stay .right hst18 (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks 9 + 1) (by simp [stepHead]; omega)
  have hscan_lib : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + (baseOff + 19), dh, wh, blockStart blocks 9 + 1, wt0⟩
      ⟨opIdx * microStride + (baseOff + 19), dh, wh,
        blockStart blocks 9 + 1 + 2 * st.lib.length, wt0⟩
      (2 * st.lib.length) := by
    by_cases hlib : st.lib = []
    · simp only [hlib, List.length_nil, Nat.mul_zero, Nat.add_zero]
      exact Simulates.refl _
    · have hblen : blocks.length = 10 := by unfold blocks; rw [toBlocks_length, if_neg hlib]
      have hlen9 : 9 < blocks.length := by omega
      have h9_blk : blocks[9] = libBlockList st.lib none := by
        unfold blocks SymTMState.toBlocks; simp [hlib]
      have hloop : ∀ j ≤ 2 * st.lib.length,
          Simulates d k prog xData yAssign
            ⟨opIdx * microStride + (baseOff + 19), dh, wh, blockStart blocks 9 + 1, wt0⟩
            ⟨opIdx * microStride + (baseOff + 19), dh, wh,
              blockStart blocks 9 + 1 + j, wt0⟩ j := by
        intro j
        induction j with
        | zero => intro _; simp only [Nat.add_zero]; exact Simulates.refl _
        | succ j' ih =>
          intro hj'
          have hj_lt : j' < 2 * st.lib.length := by omega
          have hih := ih (Nat.le_of_lt hj_lt)
          have hk1_j : blockStart blocks 9 + 1 + j' < k + 1 := by rw [hbs9]; omega
          have hne_j : wt0 ⟨blockStart blocks 9 + 1 + j', hk1_j⟩ ≠ .blank := by
            dsimp only [wt0]
            rw [symTapeOfList_flatten_cell blocks hlen9 (by rw [h9_blk, libBlockList_length]; omega)
              (by rw [hbs9]; omega)]
            exact (hv _ (List.getElem_mem hlen9)).2 _ (List.getElem_mem _)
          have hst19 : microStep opIdx (symProg.getD opIdx .haltReject) (baseOff + 19)
              (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
              (wt0 ⟨blockStart blocks 9 + 1 + j', hk1_j⟩) =
              ⟨wt0 ⟨blockStart blocks 9 + 1 + j', hk1_j⟩, .stay, .stay, .right,
                .internal (baseOff + 19)⟩ := by
            rw [hop_eq]; dsimp only [baseOff]
            cases st.flags 3
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [microStep_appendLib_false (by decide) (by decide)]
              simp [fwdChain, hne_j]
            · simp only [↓reduceIte]
              rw [microStep_appendLib_true (by decide)]
              simp [fwdChain, hne_j]
          have hsim19 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
            (s := baseOff + 19) (s' := baseOff + 19)
            (by dsimp only [baseOff]; cases st.flags 3 <;> unfold microStride <;> decide)
            (by dsimp only [baseOff]; cases st.flags 3 <;> unfold microStride <;> decide)
            wt0 hk1_j .stay .stay .right hst19 (dh := dh) (wh := wh) rfl rfl
            (kh' := blockStart blocks 9 + 1 + (j' + 1))
            (by simp only [stepHead]; rw [if_pos (by rw [hbs9]; omega)]; congr 1)
          exact hih.trans hsim19
      exact hloop (2 * st.lib.length) le_rfl
  set c_base := flattenBlocks pfx9 ++ libBlockList st.lib none
  have hcb_len : c_base.length = blockStart blocks 9 + 2 * st.lib.length := by
    simp only [c_base, List.length_append, libBlockList_length]
    rw [hbs9]
  have hwt0_eq : wt0 = symTapeOfList k c_base := by
    dsimp only [wt0, c_base, blocks]
    by_cases hlib : st.lib = []
    · have h1 := h0_eq hlib
      have hlib_nil : libBlockList st.lib none = [] := by simp [hlib, libBlockList]
      rw [h1, hlib_nil, List.append_nil]
    · have h1 := hne_eq hlib
      rw [h1, flattenBlocks_append_singleton, symTapeOfList_append_blank]
  have hk1_c0 : 1 + c_base.length < k + 1 := by rw [hcb_len]; omega
  have hk1_c1 : 1 + (c_base.length + 1) < k + 1 := by rw [hcb_len]; omega
  have hkh_end_eq : blockStart blocks 9 + 1 + 2 * st.lib.length = 1 + c_base.length := by
    rw [hcb_len]; omega
  have hwb_c0 : wt0 ⟨blockStart blocks 9 + 1 + 2 * st.lib.length, by omega⟩ = .blank := by
    have hfin : (⟨blockStart blocks 9 + 1 + 2 * st.lib.length, by omega⟩ :
        Fin (k + 1)) = ⟨1 + c_base.length, hk1_c0⟩ := Fin.ext hkh_end_eq
    rw [hfin, hwt0_eq]
    exact symTapeOfList_past c_base le_rfl hk1_c0
  set wt1 := symTapeOfList k (c_base ++ [bSym])
  have hst19_end : microStep opIdx (symProg.getD opIdx .haltReject) (baseOff + 19)
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks 9 + 1 + 2 * st.lib.length < k + 1 then
        wt0 ⟨blockStart blocks 9 + 1 + 2 * st.lib.length, hk1⟩ else .blank) =
      ⟨bSym, .stay, .stay, .right, .internal (baseOff + 20)⟩ := by
    rw [dif_pos (by omega), hwb_c0, hop_eq]
    dsimp only [baseOff, bSym]
    cases st.flags 3
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [microStep_appendLib_false (by decide) (by decide)]
      simp [fwdChain]
    · simp only [↓reduceIte]
      rw [microStep_appendLib_true (by decide)]
      simp [fwdChain]
  have hsim19_end := simStep_int (h := h) (data := data) htot xData yAssign hop
    (s := baseOff + 19) (s' := baseOff + 20)
    (by dsimp only [baseOff]; cases st.flags 3 <;> unfold microStride <;> decide)
    (by dsimp only [baseOff]; cases st.flags 3 <;> unfold microStride <;> decide)
    wt0 wt1 bSym .stay .stay .right hst19_end (dh := dh) (wh := wh) rfl rfl
    (kh := blockStart blocks 9 + 1 + 2 * st.lib.length) (kh' := 1 + (c_base.length + 1))
    (by simp only [stepHead, hkh_end_eq]; rw [if_pos (by rw [hcb_len]; omega)]; congr 1)
    (by
      rw [dif_pos (by omega)]
      have hfin : (⟨blockStart blocks 9 + 1 + 2 * st.lib.length, by omega⟩ :
          Fin (k + 1)) = ⟨1 + c_base.length, hk1_c0⟩ := Fin.ext hkh_end_eq
      rw [hfin, hwt0_eq]
      exact symTapeOfList_update_append c_base hk1_c0 bSym)
  set wt' := symTapeOfList k (flattenBlocks blocks')
  have hwt'_eq : wt' = symTapeOfList k (c_base ++ [bSym] ++ [.zero]) := by
    dsimp only [wt', c_base, blocks']
    rw [hne'_eq hlib', flattenBlocks_append_singleton, symTapeOfList_append_blank]
    congr 1
    dsimp only [st']
    rw [libBlockList_append_singleton]
    simp only [List.append_assoc]
    rfl
  have hst20 : microStep opIdx (symProg.getD opIdx .haltReject) (baseOff + 20)
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if hk1 : 1 + (c_base.length + 1) < k + 1 then
        wt1 ⟨1 + (c_base.length + 1), hk1⟩ else .blank) =
      ⟨.zero, .stay, .stay, .right, .internal (baseOff + 21)⟩ := by
    rw [hop_eq]; dsimp only [baseOff]
    cases st.flags 3
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [microStep_appendLib_false (by decide) (by decide)]
      simp [fwdChain]
    · simp only [↓reduceIte]
      rw [microStep_appendLib_true (by decide)]
      simp [fwdChain]
  have hsim20 := simStep_int (h := h) (data := data) htot xData yAssign hop
    (s := baseOff + 20) (s' := baseOff + 21)
    (by dsimp only [baseOff]; cases st.flags 3 <;> unfold microStride <;> decide)
    (by dsimp only [baseOff]; cases st.flags 3 <;> unfold microStride <;> decide)
    wt1 wt' .zero .stay .stay .right hst20 (dh := dh) (wh := wh) rfl rfl
    (kh := 1 + (c_base.length + 1)) (kh' := blockStart blocks' 10)
    (by rw [hbs'10, hcb_len, hbs9]; simp [stepHead]; omega)
    (by
      rw [dif_pos hk1_c1]
      have hfin : (⟨1 + (c_base.length + 1), hk1_c1⟩ : Fin (k + 1)) =
          ⟨1 + (c_base ++ [bSym]).length, by simp; omega⟩ := by
        apply Fin.ext; simp
      rw [hfin, hwt'_eq]
      exact symTapeOfList_update_append (c_base ++ [bSym]) (by simp; omega) .zero)
  have hret := run_retChain_lt (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq (baseOff + 21) 10 (.jumpOp (opIdx + 1))
    (by dsimp only [baseOff]; cases st.flags 3 <;> unfold microStride <;> decide)
    (symNextAbs_jumpOp_lt hop1)
    (by decide)
    (fun s hs _ _ wks => by
      dsimp only [baseOff]
      cases st.flags 3
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [microStep_appendLib_false (by omega) (by omega), show 13 + 21 + s - 13 = 21 + s by
          omega, fwdChain_none_of_ge 9 18 (21 + s) _ (by omega)]
        dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
          show 21 + s - 18 - 3 = s by omega]
      · simp only [↓reduceIte]
        rw [microStep_appendLib_true (by omega), show 55 + 21 + s - 55 = 21 + s by omega,
          fwdChain_none_of_ge 9 18 (21 + s) _ (by omega)]
        dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
          show 21 + s - 18 - 3 = s by omega])
    blocks' hv' (a := 0) (by omega) (by rw [Nat.zero_add]; exact hk_len) dh wh hdh hwh
  have hret' := retChain_b_to_zero hret
  have hfin_chain := ((((((hwalk4_end.trans hmid_split').trans hfwd').trans hsim18).trans
    hscan_lib).trans hsim19_end).trans hsim20).trans hret'
  rw [hbs'10, ← hbs9] at hfin_chain
  have hn_eq : blockStart (st'.toBlocks l t bm none) 9 =
      blockStart (st.toBlocks l t bm none) 9 := by rw [hbs'9, hbs9]
  have hb_eq : blockStart blocks 9 = blockStart (st.toBlocks l t bm none) 9 := rfl
  rw [hb_eq] at hfin_chain hk9
  exact hfin_chain.mono (by omega)

lemma run_readLastLibWireToB1 {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen) (hop1 : opIdx + 1 < symProgLen)
    (hop_eq : symProg.getD opIdx .haltReject = .readLastLibWireToB1)
    {l dh : ℕ} (hl1 : 1 ≤ l) (st : SymTMState) (hlib : st.lib ≠ [])
    (t : Bool) (bm : Option ℕ) (hdh : dh ≤ d + 1) {wh : ℕ} (hwh : wh ≤ k + 1)
    (hk_len : blockStart (st.toBlocks l t bm none) 10 ≤ k) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let lastIdx := st.lib.length - 1
    let bit := st.lib[lastIdx]'(Nat.sub_lt (List.length_pos_of_ne_nil hlib) Nat.zero_lt_one)
    let st' : SymTMState := { st with flags := Function.update st.flags 3 bit }
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (st.toBlocks l t bm none))⟩
      ⟨(opIdx + 1) * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (st'.toBlocks l t bm none))⟩
      (4 * blockStart (st.toBlocks l t bm none) 9 + 6 * st.lib.length + 75) := by
  intro prog lastIdx bit st'
  set blocks := st.toBlocks l t bm none
  have hv := SymTMState.toBlocks_valid hl1 st t bm none
  have hblen : blocks.length = 10 := by unfold blocks; rw [toBlocks_length, if_neg hlib]
  have hlen9 : 9 < blocks.length := by omega
  have h9_blk : blocks[9] = libBlockList st.lib none := by
    unfold blocks SymTMState.toBlocks; simp [hlib]
  have hlib_pos : 0 < st.lib.length := List.length_pos_of_ne_nil hlib
  have hb9_succ : blockStart blocks 10 = blockStart blocks 9 + 2 * st.lib.length + 1 := by
    rw [blockStart_succ hlen9, h9_blk, libBlockList_length]
  have hk10 : blockStart blocks 10 ≤ k := hk_len
  have hfwd := run_fwdChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 0 9 18 (by unfold microStride; decide) (by unfold microStride; decide)
    (fun s hs _ _ wks stf hf => by
      dsimp only [microStep]; rw [Nat.zero_add, hf]
      rcases stf with ⟨w, md, mw, mk, nx⟩
      cases nx with | internal _ => simp only [Nat.zero_add] | _ => rfl)
    blocks hv (a := 0) (by omega)
    (le_trans (blockStart_mono (by omega : 9 ≤ 10)) hk10) dh wh hdh hwh
  have hfwd' := fwdChain_zero_to_b hfwd
  set wt := symTapeOfList k (flattenBlocks blocks)
  have hk1_b9 : blockStart blocks 9 < k + 1 := by omega
  have hk1_c0 : blockStart blocks 9 + 1 < k + 1 := by omega
  have hst18 : microStep opIdx (symProg.getD opIdx .haltReject) 18
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (wt ⟨blockStart blocks 9, hk1_b9⟩) =
      ⟨wt ⟨blockStart blocks 9, hk1_b9⟩, .stay, .stay, .right, .internal 19⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
  have hsim18 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
    (s := 18) (s' := 19) (by unfold microStride; decide) (by unfold microStride; decide)
    wt hk1_b9 .stay .stay .right hst18 (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks 9 + 1) (by simp [stepHead]; omega)
  have hne_0 : wt ⟨blockStart blocks 9 + 1, hk1_c0⟩ ≠ .blank := by
    have hfin : (⟨blockStart blocks 9 + 1, hk1_c0⟩ : Fin (k + 1)) =
        ⟨blockStart blocks 9 + 1 + 0, hk1_c0⟩ := rfl
    dsimp only [wt]
    rw [hfin, symTapeOfList_flatten_cell blocks hlen9 (by rw [h9_blk, libBlockList_length]; omega)
      (by omega)]
    exact (hv _ (List.getElem_mem hlen9)).2 _ (List.getElem_mem _)
  have hst19 : microStep opIdx (symProg.getD opIdx .haltReject) 19
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (wt ⟨blockStart blocks 9 + 1, hk1_c0⟩) =
      ⟨wt ⟨blockStart blocks 9 + 1, hk1_c0⟩, .stay, .stay, .right, .internal 20⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; simp [hne_0]
  have hsim19 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
    (s := 19) (s' := 20) (by unfold microStride; decide) (by unfold microStride; decide)
    wt hk1_c0 .stay .stay .right hst19 (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks 9 + 2) (by simp [stepHead]; omega)
  have hscan_r : ∀ j ≤ 2 * st.lib.length - 1,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + 20, dh, wh, blockStart blocks 9 + 2, wt⟩
        ⟨opIdx * microStride + 20, dh, wh, blockStart blocks 9 + 2 + j, wt⟩ j := by
    intro j
    induction j with
    | zero => intro _; simp only [Nat.add_zero]; exact Simulates.refl _
    | succ j' ih =>
      intro hj'
      have hj_lt : j' < 2 * st.lib.length - 1 := by omega
      have hih := ih (Nat.le_of_lt hj_lt)
      have hk1_j : blockStart blocks 9 + 2 + j' < k + 1 := by omega
      have hne_j : wt ⟨blockStart blocks 9 + 2 + j', hk1_j⟩ ≠ .blank := by
        have hfin : (⟨blockStart blocks 9 + 2 + j', hk1_j⟩ : Fin (k + 1)) =
            ⟨blockStart blocks 9 + 1 + (1 + j'), by omega⟩ := Fin.ext (by dsimp only; omega)
        dsimp only [wt]
        rw [hfin, symTapeOfList_flatten_cell blocks hlen9
          (by rw [h9_blk, libBlockList_length]; omega) (by omega)]
        exact (hv _ (List.getElem_mem hlen9)).2 _ (List.getElem_mem _)
      have hst20 : microStep opIdx (symProg.getD opIdx .haltReject) 20
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
          (wt ⟨blockStart blocks 9 + 2 + j', hk1_j⟩) =
          ⟨wt ⟨blockStart blocks 9 + 2 + j', hk1_j⟩, .stay, .stay, .right, .internal 20⟩ := by
        rw [hop_eq]; dsimp only [microStep, fwdChain]; simp [hne_j]
      have hsim20 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
        (s := 20) (s' := 20) (by unfold microStride; decide) (by unfold microStride; decide)
        wt hk1_j .stay .stay .right hst20 (dh := dh) (wh := wh) rfl rfl
        (kh' := blockStart blocks 9 + 2 + (j' + 1)) (by simp [stepHead]; omega)
      exact hih.trans hsim20
  have hscan_r_end := hscan_r (2 * st.lib.length - 1) le_rfl
  have hk1_b10 : blockStart blocks 10 < k + 1 := by omega
  have hkh_b10 : blockStart blocks 9 + 2 + (2 * st.lib.length - 1) = blockStart blocks 10 := by
    rw [hb9_succ]; omega
  have hwb10 : wt ⟨blockStart blocks 10, hk1_b10⟩ = .blank := by
    dsimp only [wt]; exact symTapeOfList_flatten_blank blocks (i := 10) (by omega) hk1_b10
  have hst20_end : microStep opIdx (symProg.getD opIdx .haltReject) 20
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) .blank =
      ⟨.blank, .stay, .stay, .left, .internal 21⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
  have hsim20_end : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + 20, dh, wh, blockStart blocks 9 + 2 + (2 * st.lib.length - 1), wt⟩
      ⟨opIdx * microStride + 21, dh, wh, blockStart blocks 9 + 2 * st.lib.length, wt⟩ 1 := by
    rw [hkh_b10]
    exact simStep_int_same (h := h) (data := data) htot xData yAssign hop
      (s := 20) (s' := 21) (by unfold microStride; decide) (by unfold microStride; decide)
      wt hk1_b10 .blank hwb10 .stay .stay .left hst20_end (dh := dh) (wh := wh) rfl rfl
      (kh' := blockStart blocks 9 + 2 * st.lib.length) (by rw [hb9_succ]; simp [stepHead])
  have hk1_last1 : blockStart blocks 9 + 2 * st.lib.length < k + 1 := by omega
  have hst21 : microStep opIdx (symProg.getD opIdx .haltReject) 21
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (wt ⟨blockStart blocks 9 + 2 * st.lib.length, hk1_last1⟩) =
      ⟨wt ⟨blockStart blocks 9 + 2 * st.lib.length, hk1_last1⟩, .stay, .stay, .left,
        .internal 22⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
  have hsim21 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
    (s := 21) (s' := 22) (by unfold microStride; decide) (by unfold microStride; decide)
    wt hk1_last1 .stay .stay .left hst21 (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks 9 + 1 + 2 * lastIdx)
    (by dsimp only [lastIdx]; simp only [stepHead]; rw [if_neg (by omega)]; congr 1; omega)
  have hk1_last0 : blockStart blocks 9 + 1 + 2 * lastIdx < k + 1 := by omega
  have hcell_last : wt ⟨blockStart blocks 9 + 1 + 2 * lastIdx, hk1_last0⟩ =
      if bit then .one else .zero := by
    dsimp only [wt]
    rw [symTapeOfList_block_cell blocks blocks rfl hlen9 h9_blk
      (by rw [libBlockList_length]; omega) hk1_last0,
      libBlockList_getElem_even _ _ (by omega)]
  have hst22 : microStep opIdx (symProg.getD opIdx .haltReject) 22
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if bit then .one else .zero) =
      ⟨if bit then .one else .zero, .stay, .stay, .left, .internal (if bit then 24 else 23)⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; cases bit <;> simp
  have hsim22 := simStep_int_same (h := h) (data := data) htot xData yAssign hop
    (s := 22) (s' := if bit then 24 else 23) (by unfold microStride; decide)
    (by cases bit <;> unfold microStride <;> decide)
    wt hk1_last0 (if bit then .one else .zero) hcell_last .stay .stay .left hst22
    (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks 9 + (2 * lastIdx + 1 - 1)) (by simp [stepHead])
  have hback : ∀ u ≤ 2 * lastIdx,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + (if bit then 24 else 23), dh, wh,
          blockStart blocks 9 + 2 * lastIdx, wt⟩
        ⟨opIdx * microStride + (if bit then 24 else 23), dh, wh,
          blockStart blocks 9 + (2 * lastIdx - u), wt⟩ u := by
    intro u
    induction u with
    | zero => intro _; simp only [Nat.sub_zero]; exact Simulates.refl _
    | succ u' ih =>
      intro hu'
      have hu_lt : u' < 2 * lastIdx := by omega
      have hih := ih (Nat.le_of_lt hu_lt)
      have hk1_u : blockStart blocks 9 + (2 * lastIdx - u') < k + 1 := by omega
      have hcell_u : wt ⟨blockStart blocks 9 + (2 * lastIdx - u'), hk1_u⟩ ≠ .blank := by
        have hfin : (⟨blockStart blocks 9 + (2 * lastIdx - u'), hk1_u⟩ : Fin (k + 1)) =
            ⟨blockStart blocks 9 + 1 + (2 * lastIdx - 1 - u'), by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        dsimp only [wt]
        rw [hfin, symTapeOfList_flatten_cell blocks hlen9
          (by rw [h9_blk, libBlockList_length]; omega) (by omega)]
        exact (hv _ (List.getElem_mem hlen9)).2 _ (List.getElem_mem _)
      have hst23 : microStep opIdx (symProg.getD opIdx .haltReject) (if bit then 24 else 23)
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
          (wt ⟨blockStart blocks 9 + (2 * lastIdx - u'), hk1_u⟩) =
          ⟨wt ⟨blockStart blocks 9 + (2 * lastIdx - u'), hk1_u⟩, .stay, .stay, .left,
            .internal (if bit then 24 else 23)⟩ := by
        rw [hop_eq]; dsimp only [microStep, fwdChain]; cases bit <;> simp [hcell_u]
      have hsim23 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
        (s := if bit then 24 else 23) (s' := if bit then 24 else 23)
        (by cases bit <;> unfold microStride <;> decide)
        (by cases bit <;> unfold microStride <;> decide)
        wt hk1_u .stay .stay .left hst23 (dh := dh) (wh := wh) rfl rfl
        (kh' := blockStart blocks 9 + (2 * lastIdx - (u' + 1))) (by simp [stepHead]; omega)
      exact hih.trans hsim23
  have hback_end := hback (2 * lastIdx) le_rfl
  simp only [Nat.sub_self, Nat.add_zero] at hback_end
  have hwb9 : wt ⟨blockStart blocks 9, hk1_b9⟩ = .blank := by
    dsimp only [wt]; exact symTapeOfList_flatten_blank blocks (i := 9) (by omega) hk1_b9
  have hst23_end : microStep opIdx (symProg.getD opIdx .haltReject) (if bit then 24 else 23)
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) .blank =
      ⟨.blank, .stay, .stay, .stay, .internal (if bit then 43 else 25)⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; cases bit <;> simp
  have hsim23_end := simStep_int_same (h := h) (data := data) htot xData yAssign hop
    (s := if bit then 24 else 23) (s' := if bit then 43 else 25)
    (by cases bit <;> unfold microStride <;> decide)
    (by cases bit <;> unfold microStride <;> decide)
    wt hk1_b9 .blank hwb9 .stay .stay .stay hst23_end (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks 9) rfl
  have hret := run_retChain_lt (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq (if bit then 43 else 25) 9
    (.internal (if bit then 70 else 61))
    (by cases bit <;> unfold microStride <;> decide)
    (symNextAbs_internal_lt hop (by cases bit <;> unfold microStride <;> decide)) (by decide)
    (fun s hs _ _ wks => by
      dsimp only [microStep]
      cases hbit : bit
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [fwdChain_none_of_ge 9 18 (25 + s) _ (by omega)]
        dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
          show 25 + s - 25 = s by omega]
      · simp only [↓reduceIte]
        rw [fwdChain_none_of_ge 9 18 (43 + s) _ (by omega)]
        dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_pos (by omega), show 43 + s - 43 = s by omega])
    blocks hv (a := 0) (by omega)
    (by rw [Nat.zero_add]; exact le_trans (blockStart_mono (by omega : 9 ≤ 10)) hk10) dh wh hdh hwh
  have hret' : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + (if bit then 43 else 25), dh, wh, blockStart blocks 9, wt⟩
      ⟨opIdx * microStride + (if bit then 70 else 61), dh, wh, 0, wt⟩
      (2 * blockStart blocks 9 + 2 * 9 + 1) := by
    simpa [symNextAbs, blockStart_zero] using hret
  have hwfh_bool : ∀ bval : Bool,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + (if bval then 70 else 61), dh, wh, 0, wt⟩
        ⟨(opIdx + 1) * microStride, dh, wh, 0,
          symTapeOfList k (flattenBlocks
            (({ st with flags := Function.update st.flags 3 bval } : SymTMState).toBlocks
              l t bm none))⟩ 9 := by
    intro bval
    cases bval
    · exact run_writeFlagSplit (h := h) (data := data) htot xData yAssign hop hop1
        61 3 (by unfold microStride; decide) false
        (fun s hs _ _ wks => by
          rw [hop_eq]; dsimp only [microStep]
          rw [fwdChain_none_of_ge 9 18 (61 + s) _ (by omega)]
          dsimp only
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_pos (by omega), show 61 + s - 61 = s by omega])
        st t bm none hdh hwh
    · exact run_writeFlagSplit (h := h) (data := data) htot xData yAssign hop hop1
        70 3 (by unfold microStride; decide) true
        (fun s hs _ _ wks => by
          rw [hop_eq]; dsimp only [microStep]
          rw [fwdChain_none_of_ge 9 18 (70 + s) _ (by omega)]
          dsimp only
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), show 70 + s - 70 = s by omega])
        st t bm none hdh hwh
  have hwfh' := hwfh_bool bit
  have hsim22' : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + 22, dh, wh, blockStart blocks 9 + 1 + 2 * lastIdx, wt⟩
      ⟨opIdx * microStride + (if bit then 24 else 23), dh, wh,
        blockStart blocks 9 + 2 * lastIdx, wt⟩ 1 := by
    convert hsim22 using 2; omega
  have hfin_chain := ((((((((hfwd'.trans hsim18).trans hsim19).trans hscan_r_end).trans
    hsim20_end).trans hsim21).trans hsim22').trans hback_end).trans hsim23_end).trans
    (hret'.trans hwfh')
  exact hfin_chain.mono (by omega)

lemma run_clearLibWires {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen) (hop1 : opIdx + 1 < symProgLen)
    (hop_eq : symProg.getD opIdx .haltReject = .clearLibWires)
    {l dh : ℕ} (hl1 : 1 ≤ l) (st : SymTMState) (t : Bool) (bm : Option ℕ)
    (hdh : dh ≤ d + 1) {wh : ℕ} (hwh : wh ≤ k + 1)
    (hk_len : blockStart (st.toBlocks l t bm none) 9 +
      (if st.lib = [] then 1 else 2 * st.lib.length + 1) ≤ k) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let st' : SymTMState := { st with lib := [] }
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (st.toBlocks l t bm none))⟩
      ⟨(opIdx + 1) * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (st'.toBlocks l t bm none))⟩
      (4 * blockStart (st.toBlocks l t bm none) 9 + 4 * st.lib.length + 50) := by
  intro prog st'
  set blocks := st.toBlocks l t bm none
  set blocks' := st'.toBlocks l t bm none
  have hv := SymTMState.toBlocks_valid hl1 st t bm none
  have hv' := SymTMState.toBlocks_valid hl1 st' t bm none
  obtain ⟨hpfx_len, hbs9, h0_eq, hne_eq⟩ := toBlocks_pfx9_eq l st t bm none
  have hst'_eq : blocks' = ({ st with lib := [] } : SymTMState).toBlocks l t bm none := rfl
  have hblen' : blocks'.length = 9 := by unfold blocks'; rw [toBlocks_length]; simp [st']
  have hbs'9 : blockStart blocks' 9 = blockStart blocks 9 := by
    rw [hbs9]; unfold blocks'; rw [flattenBlocks_length, hblen']
  have hk9_1 : blockStart blocks 9 + 1 ≤ k := by
    by_cases hlib : st.lib = [] <;> simp only [hlib, ↓reduceIte] at hk_len <;> omega
  have hk9 : blockStart blocks 9 ≤ k := by omega
  have hfwd := run_fwdChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 0 9 18 (by unfold microStride; decide) (by unfold microStride; decide)
    (fun s hs _ _ wks stf hf => by
      dsimp only [microStep]; rw [Nat.zero_add, hf]
      rcases stf with ⟨w, md, mw, mk, nx⟩
      cases nx with | internal _ => simp only [Nat.zero_add] | _ => rfl)
    blocks hv (a := 0) (by unfold blocks; rw [toBlocks_length]; split_ifs <;> omega)
    (by rw [Nat.zero_add]; exact hk9) dh wh hdh hwh
  have hfwd' := fwdChain_zero_to_b hfwd
  set wt0 := symTapeOfList k (flattenBlocks blocks)
  set wt' := symTapeOfList k (flattenBlocks blocks')
  have hk1_b9 : blockStart blocks 9 < k + 1 := by omega
  have hst18 : microStep opIdx (symProg.getD opIdx .haltReject) 18
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (wt0 ⟨blockStart blocks 9, hk1_b9⟩) =
      ⟨wt0 ⟨blockStart blocks 9, hk1_b9⟩, .stay, .stay, .right, .internal 19⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
  have hsim18 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
    (s := 18) (s' := 19) (by unfold microStride; decide) (by unfold microStride; decide)
    wt0 hk1_b9 .stay .stay .right hst18 (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks 9 + 1) (by simp [stepHead]; omega)
  have hmid : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + 19, dh, wh, blockStart blocks 9 + 1, wt0⟩
      ⟨opIdx * microStride + 21, dh, wh, blockStart blocks 9, wt'⟩
      (4 * st.lib.length + 2) := by
    by_cases hlib : st.lib = []
    · have h0_blk : blocks = blocks' := h0_eq hlib
      have hwt_eq : wt0 = wt' := by
        dsimp only [wt0, wt']
        rw [h0_blk]
      have hlen_blk : (flattenBlocks blocks).length = blockStart blocks 9 := by
        rw [h0_blk, flattenBlocks_length, hblen', hbs'9]
      simp only [hlib, List.length_nil, Nat.mul_zero, Nat.zero_add]
      have hk1_p1 : blockStart blocks 9 + 1 < k + 1 := by omega
      have hwb_p1 : wt0 ⟨blockStart blocks 9 + 1, hk1_p1⟩ = .blank := by
        dsimp only [wt0]
        have hfin : (⟨blockStart blocks 9 + 1, hk1_p1⟩ : Fin (k + 1)) =
            ⟨1 + (flattenBlocks blocks).length, by rw [hlen_blk]; omega⟩ :=
          Fin.ext (by dsimp only; rw [hlen_blk]; omega)
        rw [hfin]
        exact symTapeOfList_past (flattenBlocks blocks) le_rfl _
      have hst19 : microStep opIdx (symProg.getD opIdx .haltReject) 19
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) .blank =
          ⟨.blank, .stay, .stay, .left, .internal 20⟩ := by
        rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
      have hsim19 := simStep_int_same (h := h) (data := data) htot xData yAssign hop
        (s := 19) (s' := 20) (by unfold microStride; decide) (by unfold microStride; decide)
        wt0 hk1_p1 .blank hwb_p1 .stay .stay .left hst19 (dh := dh) (wh := wh) rfl rfl
        (kh' := blockStart blocks 9) (by simp [stepHead])
      have hwb9 : wt0 ⟨blockStart blocks 9, hk1_b9⟩ = .blank := by
        dsimp only [wt0]
        exact symTapeOfList_flatten_blank blocks
          (by unfold blocks; rw [toBlocks_length, if_pos hlib]) hk1_b9
      have hst20 : microStep opIdx (symProg.getD opIdx .haltReject) 20
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) .blank =
          ⟨.blank, .stay, .stay, .stay, .internal 21⟩ := by
        rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
      have hsim20 := simStep_int_same (h := h) (data := data) htot xData yAssign hop
        (s := 20) (s' := 21) (by unfold microStride; decide) (by unfold microStride; decide)
        wt0 hk1_b9 .blank hwb9 .stay .stay .stay hst20 (dh := dh) (wh := wh) rfl rfl
        (kh' := blockStart blocks 9) rfl
      simpa [hwt_eq] using hsim19.trans hsim20
    · have hblen : blocks.length = 10 := by unfold blocks; rw [toBlocks_length, if_neg hlib]
      have hlen9 : 9 < blocks.length := by omega
      have h9_blk : blocks[9] = libBlockList st.lib none := by
        unfold blocks SymTMState.toBlocks; simp [hlib]
      have hb9_succ : blockStart blocks 10 = blockStart blocks 9 + 2 * st.lib.length + 1 := by
        rw [blockStart_succ hlen9, h9_blk, libBlockList_length]
      have hk10 : blockStart blocks 10 ≤ k := by
        rw [hb9_succ]; simp only [hlib, ↓reduceIte] at hk_len; exact hk_len
      have hscan_r : ∀ j ≤ 2 * st.lib.length,
          Simulates d k prog xData yAssign
            ⟨opIdx * microStride + 19, dh, wh, blockStart blocks 9 + 1, wt0⟩
            ⟨opIdx * microStride + 19, dh, wh, blockStart blocks 9 + 1 + j, wt0⟩ j := by
        intro j
        induction j with
        | zero => intro _; simp only [Nat.add_zero]; exact Simulates.refl _
        | succ j' ih =>
          intro hj'
          have hj_lt : j' < 2 * st.lib.length := by omega
          have hih := ih (Nat.le_of_lt hj_lt)
          have hk1_j : blockStart blocks 9 + 1 + j' < k + 1 := by omega
          have hne_j : wt0 ⟨blockStart blocks 9 + 1 + j', hk1_j⟩ ≠ .blank := by
            dsimp only [wt0]
            rw [symTapeOfList_flatten_cell blocks hlen9
              (by rw [h9_blk, libBlockList_length]; omega) hk1_j]
            exact (hv _ (List.getElem_mem hlen9)).2 _ (List.getElem_mem _)
          have hst19 : microStep opIdx (symProg.getD opIdx .haltReject) 19
              (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
              (wt0 ⟨blockStart blocks 9 + 1 + j', hk1_j⟩) =
              ⟨wt0 ⟨blockStart blocks 9 + 1 + j', hk1_j⟩, .stay, .stay, .right,
                .internal 19⟩ := by
            rw [hop_eq]; dsimp only [microStep, fwdChain]; simp [hne_j]
          have hsim19 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
            (s := 19) (s' := 19) (by unfold microStride; decide) (by unfold microStride; decide)
            wt0 hk1_j .stay .stay .right hst19 (dh := dh) (wh := wh) rfl rfl
            (kh' := blockStart blocks 9 + 1 + (j' + 1)) (by simp [stepHead]; omega)
          exact hih.trans hsim19
      have hscan_r_end := hscan_r (2 * st.lib.length) le_rfl
      have hk1_b10 : blockStart blocks 10 < k + 1 := by omega
      have hkh_b10 : blockStart blocks 9 + 1 + 2 * st.lib.length = blockStart blocks 10 := by
        omega
      have hwb10 : wt0 ⟨blockStart blocks 10, hk1_b10⟩ = .blank := by
        dsimp only [wt0]; exact symTapeOfList_flatten_blank blocks (i := 10) (by omega) hk1_b10
      have hst19_end : microStep opIdx (symProg.getD opIdx .haltReject) 19
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) .blank =
          ⟨.blank, .stay, .stay, .left, .internal 20⟩ := by
        rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
      have hsim19_end : Simulates d k prog xData yAssign
          ⟨opIdx * microStride + 19, dh, wh, blockStart blocks 9 + 1 + 2 * st.lib.length, wt0⟩
          ⟨opIdx * microStride + 20, dh, wh, blockStart blocks 9 + 2 * st.lib.length, wt0⟩ 1 := by
        rw [hkh_b10]
        exact simStep_int_same (h := h) (data := data) htot xData yAssign hop
          (s := 19) (s' := 20) (by unfold microStride; decide) (by unfold microStride; decide)
          wt0 hk1_b10 .blank hwb10 .stay .stay .left hst19_end (dh := dh) (wh := wh) rfl rfl
          (kh' := blockStart blocks 9 + 2 * st.lib.length)
          (by rw [hb9_succ]; simp [stepHead])
      set p9 := flattenBlocks blocks'
      have hp9_len : p9.length = blockStart blocks 9 := by
        dsimp only [p9]; rw [← hbs'9, flattenBlocks_length, hblen']
      have hwt0_pfx : wt0 = symTapeOfList k (p9 ++ libBlockList st.lib none) := by
        dsimp only [wt0, p9, blocks', st', blocks]
        rw [hne_eq hlib, flattenBlocks_append_singleton, symTapeOfList_append_blank]
      have hpop : ∀ u ≤ 2 * st.lib.length,
          Simulates d k prog xData yAssign
            ⟨opIdx * microStride + 20, dh, wh, blockStart blocks 9 + 2 * st.lib.length, wt0⟩
            ⟨opIdx * microStride + 20, dh, wh, blockStart blocks 9 + (2 * st.lib.length - u),
              symTapeOfList k (p9 ++ (libBlockList st.lib none).take (2 * st.lib.length - u))⟩
            u := by
        intro u
        induction u with
        | zero =>
          intro _
          simp only [Nat.sub_zero]
          rw [List.take_of_length_le (by rw [libBlockList_length]), ← hwt0_pfx]
          exact Simulates.refl _
        | succ u' ih =>
          intro hu'
          have hu_lt : u' < 2 * st.lib.length := by omega
          have hih := ih (Nat.le_of_lt hu_lt)
          set remLen := 2 * st.lib.length - (u' + 1)
          have htake_eq : (libBlockList st.lib none).take (2 * st.lib.length - u') =
              (libBlockList st.lib none).take remLen ++
                [(libBlockList st.lib none)[remLen]'(by rw [libBlockList_length]; omega)] := by
            rw [show 2 * st.lib.length - u' = remLen + 1 by omega, List.take_add_one,
              List.getElem?_eq_getElem (by rw [libBlockList_length]; omega), Option.toList_some]
          set cur := p9 ++ (libBlockList st.lib none).take (2 * st.lib.length - u')
          set nxt := p9 ++ (libBlockList st.lib none).take remLen
          have hcur_eq : cur = nxt ++
              [(libBlockList st.lib none)[remLen]'(by rw [libBlockList_length]; omega)] := by
            simp only [cur, nxt, htake_eq, List.append_assoc]
          have hnxt_len : nxt.length = blockStart blocks 9 + remLen := by
            simp only [nxt, List.length_append, List.length_take, hp9_len, libBlockList_length]
            omega
          have hk1_u : blockStart blocks 9 + (2 * st.lib.length - u') < k + 1 := by omega
          have hidx_eq : blockStart blocks 9 + (2 * st.lib.length - u') = 1 + nxt.length := by
            rw [hnxt_len]; omega
          have hne_u : symTapeOfList k cur
              ⟨blockStart blocks 9 + (2 * st.lib.length - u'), hk1_u⟩ ≠ .blank := by
            have hfin : (⟨blockStart blocks 9 + (2 * st.lib.length - u'), hk1_u⟩ :
                Fin (k + 1)) = ⟨1 + nxt.length, by rw [← hidx_eq]; exact hk1_u⟩ :=
              Fin.ext hidx_eq
            have hget : (nxt ++
                [(libBlockList st.lib none)[remLen]'(by rw [libBlockList_length]; omega)])[
                  nxt.length]'(by simp) =
                (libBlockList st.lib none)[remLen]'(by rw [libBlockList_length]; omega) := by
              simp
            rw [hfin, hcur_eq, symTapeOfList_at _ (by simp) (by rw [← hidx_eq]; exact hk1_u), hget]
            exact (libBlockList_valid hlib none).2 _ (List.getElem_mem _)
          have hst20 : microStep opIdx (symProg.getD opIdx .haltReject) 20
              (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
              (if hk1 : blockStart blocks 9 + (2 * st.lib.length - u') < k + 1 then
                symTapeOfList k cur ⟨blockStart blocks 9 + (2 * st.lib.length - u'), hk1⟩
              else .blank) =
              ⟨.blank, .stay, .stay, .left, .internal 20⟩ := by
            rw [dif_pos hk1_u, hop_eq]; dsimp only [microStep, fwdChain]; simp [hne_u]
          have hsim20 := simStep_int (h := h) (data := data) htot xData yAssign hop
            (s := 20) (s' := 20) (by unfold microStride; decide) (by unfold microStride; decide)
            (symTapeOfList k cur) (symTapeOfList k nxt) .blank .stay .stay .left hst20
            (dh := dh) (wh := wh) rfl rfl
            (kh := blockStart blocks 9 + (2 * st.lib.length - u'))
            (kh' := blockStart blocks 9 + remLen) (by simp [stepHead]; omega)
            (by
              rw [dif_pos hk1_u]
              have hfin : (⟨blockStart blocks 9 + (2 * st.lib.length - u'), hk1_u⟩ :
                  Fin (k + 1)) = ⟨1 + nxt.length, by rw [← hidx_eq]; exact hk1_u⟩ :=
                Fin.ext hidx_eq
              rw [hfin, hcur_eq]
              exact symTapeOfList_update_dropLast nxt _ (by rw [← hidx_eq]; exact hk1_u))
          exact hih.trans hsim20
      have hpop_end := hpop (2 * st.lib.length) le_rfl
      simp only [Nat.sub_self, List.take_zero, List.append_nil, Nat.add_zero] at hpop_end
      have hwb9 : wt' ⟨blockStart blocks 9, hk1_b9⟩ = .blank := by
        dsimp only [wt']
        have hfin : (⟨blockStart blocks 9, hk1_b9⟩ : Fin (k + 1)) =
            ⟨blockStart blocks' 9, by rw [hbs'9]; exact hk1_b9⟩ := Fin.ext (hbs'9).symm
        rw [hfin]
        exact symTapeOfList_flatten_blank blocks' (by omega) (by rw [hbs'9]; exact hk1_b9)
      have hst20_end : microStep opIdx (symProg.getD opIdx .haltReject) 20
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) .blank =
          ⟨.blank, .stay, .stay, .stay, .internal 21⟩ := by
        rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
      have hsim20_end := simStep_int_same (h := h) (data := data) htot xData yAssign hop
        (s := 20) (s' := 21) (by unfold microStride; decide) (by unfold microStride; decide)
        wt' hk1_b9 .blank hwb9 .stay .stay .stay hst20_end (dh := dh) (wh := wh) rfl rfl
        (kh' := blockStart blocks 9) rfl
      exact (((hscan_r_end.trans hsim19_end).trans hpop_end).trans hsim20_end).mono (by omega)
  have hret := run_retChain_lt (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 21 9 (.jumpOp (opIdx + 1)) (by unfold microStride; decide)
    (symNextAbs_jumpOp_lt hop1) (by decide)
    (fun s hs _ _ wks => by
      dsimp only [microStep]
      rw [fwdChain_none_of_ge 9 18 (21 + s) _ (by omega)]
      dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), show 21 + s - 21 = s by omega])
    blocks' hv' (a := 0) (by omega) (by rw [Nat.zero_add, hbs'9]; exact hk9) dh wh hdh hwh
  have hret' := retChain_b_to_zero hret
  rw [hbs'9] at hret'
  have hfin_chain := ((hfwd'.trans hsim18).trans hmid).trans hret'
  exact hfin_chain.mono (by omega)

private lemma run_haltAccept {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen)
    (hop_eq : symProg.getD opIdx .haltReject = .haltAccept)
    (dh wh kh : ℕ) (wt : Fin (k + 1) → WorkSym) (rem : ℕ) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    qRunVM vSymTM d k prog xData yAssign (rem + 1) ⟨opIdx * microStride, dh, wh, kh, wt⟩ =
      true := by
  intro prog
  have hq : opIdx * microStride < vSymTM := by
    have : vSymTM = symProgLen * microStride := rfl
    rw [this]; exact Nat.mul_lt_mul_of_pos_right hop (by unfold microStride; decide)
  rw [qRunVM_step_symTrans htot xData yAssign rem (opIdx * microStride) dh wh kh hq wt]
  dsimp only
  by_cases hk1 : kh < k + 1
  · have htr : symTrans (opIdx * microStride) (readEndmarkedTape xData d dh)
        (readEndmarkedTape yAssign k wh) (wt ⟨kh, hk1⟩) =
        let st := microStep opIdx (symProg.getD opIdx .haltReject) 0
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) (wt ⟨kh, hk1⟩)
        ⟨st.writeWork, st.moveData, st.moveWit, st.moveWork, symNextAbs opIdx st.next⟩ := by
      simpa only [Nat.add_zero] using
        symTrans_at (opIdx := opIdx) (s := 0) hop (by unfold microStride; decide)
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) (wt ⟨kh, hk1⟩)
    simp only [hk1, ↓reduceDIte]
    rw [htr, hop_eq]
    simp [microStep, symNextAbs, stepHead]
  · have htr : symTrans (opIdx * microStride) (readEndmarkedTape xData d dh)
        (readEndmarkedTape yAssign k wh) .blank =
        let st := microStep opIdx (symProg.getD opIdx .haltReject) 0
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) .blank
        ⟨st.writeWork, st.moveData, st.moveWit, st.moveWork, symNextAbs opIdx st.next⟩ := by
      simpa only [Nat.add_zero] using
        symTrans_at (opIdx := opIdx) (s := 0) hop (by unfold microStride; decide)
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) .blank
    simp only [hk1, ↓reduceDIte]
    rw [htr, hop_eq]
    simp [microStep, symNextAbs, stepHead]

private lemma run_haltReject {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen)
    (hop_eq : symProg.getD opIdx .haltReject = .haltReject)
    (dh wh kh : ℕ) (wt : Fin (k + 1) → WorkSym) (fuel : ℕ) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    qRunVM vSymTM d k prog xData yAssign fuel ⟨opIdx * microStride, dh, wh, kh, wt⟩ =
      false := by
  intro prog
  cases fuel with
  | zero =>
    have hne : opIdx * microStride ≠ vSymTM := Nat.ne_of_lt (by
      have : vSymTM = symProgLen * microStride := rfl
      rw [this]; exact Nat.mul_lt_mul_of_pos_right hop (by unfold microStride; decide))
    simp [qRunVM, hne]
  | succ rem =>
    have hq : opIdx * microStride < vSymTM := by
      have : vSymTM = symProgLen * microStride := rfl
      rw [this]; exact Nat.mul_lt_mul_of_pos_right hop (by unfold microStride; decide)
    rw [qRunVM_step_symTrans htot xData yAssign rem (opIdx * microStride) dh wh kh hq wt]
    dsimp only
    by_cases hk1 : kh < k + 1
    · have htr : symTrans (opIdx * microStride) (readEndmarkedTape xData d dh)
          (readEndmarkedTape yAssign k wh) (wt ⟨kh, hk1⟩) =
          let st := microStep opIdx (symProg.getD opIdx .haltReject) 0
            (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) (wt ⟨kh, hk1⟩)
          ⟨st.writeWork, st.moveData, st.moveWit, st.moveWork, symNextAbs opIdx st.next⟩ := by
        simpa only [Nat.add_zero] using
          symTrans_at (opIdx := opIdx) (s := 0) hop (by unfold microStride; decide)
            (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) (wt ⟨kh, hk1⟩)
      simp only [hk1, ↓reduceDIte]
      rw [htr, hop_eq]
      simp [microStep, symNextAbs]
    · have htr : symTrans (opIdx * microStride) (readEndmarkedTape xData d dh)
          (readEndmarkedTape yAssign k wh) .blank =
          let st := microStep opIdx (symProg.getD opIdx .haltReject) 0
            (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) .blank
          ⟨st.writeWork, st.moveData, st.moveWit, st.moveWork, symNextAbs opIdx st.next⟩ := by
        simpa only [Nat.add_zero] using
          symTrans_at (opIdx := opIdx) (s := 0) hop (by unfold microStride; decide)
            (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) .blank
      simp only [hk1, ↓reduceDIte]
      rw [htr, hop_eq]
      simp [microStep, symNextAbs]

lemma qRunVM_of_Simulates_haltAccept {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {cfg0 : VMConfig k} {opIdx dh wh kh : ℕ} {wt : Fin (k + 1) → WorkSym} {bound : ℕ}
    (hsim : Simulates d k (fun idx => encodeSymProgBit k d h data idx.val) xData yAssign
      cfg0 ⟨opIdx * microStride, dh, wh, kh, wt⟩ bound)
    (hop : opIdx < symProgLen) (hop_eq : symProg.getD opIdx .haltReject = .haltAccept)
    {fuel : ℕ} (hfuel : bound + 1 ≤ fuel) :
    qRunVM vSymTM d k (fun idx => encodeSymProgBit k d h data idx.val) xData yAssign fuel cfg0 =
      true := by
  rcases hsim with ⟨s, hs, hrun⟩
  have hrem : ∃ rem, fuel = s + (rem + 1) := ⟨fuel - s - 1, by omega⟩
  rcases hrem with ⟨rem, rfl⟩
  rw [hrun]
  exact run_haltAccept htot xData yAssign hop hop_eq dh wh kh wt rem

lemma qRunVM_of_Simulates_haltReject {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {cfg0 : VMConfig k} {opIdx dh wh kh : ℕ} {wt : Fin (k + 1) → WorkSym} {bound : ℕ}
    (hsim : Simulates d k (fun idx => encodeSymProgBit k d h data idx.val) xData yAssign
      cfg0 ⟨opIdx * microStride, dh, wh, kh, wt⟩ bound)
    (hop : opIdx < symProgLen) (hop_eq : symProg.getD opIdx .haltReject = .haltReject)
    {fuel : ℕ} (hfuel : bound ≤ fuel) :
    qRunVM vSymTM d k (fun idx => encodeSymProgBit k d h data idx.val) xData yAssign fuel cfg0 =
      false := by
  rcases hsim with ⟨s, hs, hrun⟩
  rw [show fuel = s + (fuel - s) by omega, hrun]
  exact run_haltReject htot xData yAssign hop hop_eq dh wh kh wt (fuel - s)

/-! ### Part 4F: `symProg` Phase Simulations (`0..169`) -/

private lemma foldl_max_ge {α : Type*} (f : α → ℕ) (xs : List α) (acc : ℕ) :
    acc ≤ xs.foldl (fun a x => max a (f x)) acc ∧
      ∀ x ∈ xs, f x ≤ xs.foldl (fun a x => max a (f x)) acc := by
  induction xs generalizing acc with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2⟩ := ih (max acc (f y))
    refine ⟨le_trans (le_max_left _ _) h1, ?_⟩
    rintro x (rfl | hx)
    · exact le_trans (le_max_right _ _) h1
    · exact h2 x hx

lemma maxLibWires_ge {p : SymbolicTermProg} {c : TermCircuit} (hc : c ∈ p.lib) :
    c.numIn + c.gates.length ≤ maxLibWires p :=
  (foldl_max_ge (fun c : TermCircuit => c.numIn + c.gates.length) p.lib 0).2 c hc

lemma maxCount_ge {p : SymbolicTermProg} {op : SymOp} (hop : op ∈ p.ops) :
    op.repCount ≤ p.maxCount :=
  (foldl_max_ge SymOp.repCount p.ops 0).2 op hop

private lemma sum_le_of_mem {α : Type*} (f : α → ℕ) {xs : List α} {x : α} (hx : x ∈ xs) :
    f x ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.mem_cons, List.map_cons, List.sum_cons] at hx ⊢
    rcases hx with rfl | hmem
    · omega
    · have := ih hmem; omega

private lemma list_getD_append_slice {a b c : List Bool} {j : ℕ} (hj : j < b.length) :
    (a ++ b ++ c).getD (a.length + j) false = b.getD j false := by
  rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left hj]

private lemma list_getD_append_right_eq {a b : List Bool} {j : ℕ} (hj : a.length ≤ j) :
    (a ++ b).getD j false = b.getD (j - a.length) false := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right hj]

lemma encodeBitsBE_getD {l n j : ℕ} (hj : j < l) :
    (encodeBitsBE l n).getD j false = n.testBit (l - 1 - j) := by
  simp [encodeBitsBE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hj]

private lemma flatMap_fixed_getD {α : Type*} (f : α → List Bool) (w : ℕ)
    (hw : ∀ a, (f a).length = w) (xs : List α) {i j : ℕ}
    (hi : i < xs.length) (hj : j < w) :
    (xs.flatMap f).getD (i * w + j) false = (f (xs[i]'hi)).getD j false := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero =>
      simp only [List.flatMap_cons, List.getD_eq_getElem?_getD, Nat.zero_mul, Nat.zero_add,
        List.getElem_cons_zero]
      rw [List.getElem?_append_left (by rw [hw]; exact hj)]
    | succ i' =>
      simp only [List.flatMap_cons, List.getD_eq_getElem?_getD, List.getElem_cons_succ]
      have hadd : (i' + 1) * w + j = (f a).length + (i' * w + j) := by
        rw [hw a, Nat.succ_mul]; omega
      rw [hadd, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact ih (by simp at hi; omega)

private lemma flatMap_fixed_length {α : Type*} (f : α → List Bool) (w : ℕ)
    (hw : ∀ a, (f a).length = w) (xs : List α) :
    (xs.flatMap f).length = xs.length * w := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, hw, ih, List.length_cons, Nat.succ_mul]
    omega

def prefixSumLen {α : Type*} (lenFn : α → ℕ) (xs : List α) (i : ℕ) : ℕ :=
  ((xs.take i).map lenFn).sum

lemma prefixSumLen_zero {α : Type*} (lenFn : α → ℕ) (xs : List α) :
    prefixSumLen lenFn xs 0 = 0 := by
  simp [prefixSumLen]

private lemma prefixSumLen_succ {α : Type*} (lenFn : α → ℕ) (xs : List α) {i : ℕ}
    (hi : i < xs.length) :
    prefixSumLen lenFn xs (i + 1) = prefixSumLen lenFn xs i + lenFn (xs[i]'hi) := by
  simp only [prefixSumLen, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil,
    Nat.add_zero]

private lemma prefixSumLen_le_total {α : Type*} (lenFn : α → ℕ) (xs : List α) (i : ℕ) :
    prefixSumLen lenFn xs i ≤ (xs.map lenFn).sum := by
  unfold prefixSumLen
  nth_rw 2 [← List.take_append_drop i xs]
  simp only [List.map_append, List.sum_append]
  omega

private lemma prefixSumLen_eq_total {α : Type*} (lenFn : α → ℕ) (xs : List α) :
    prefixSumLen lenFn xs xs.length = (xs.map lenFn).sum := by
  simp [prefixSumLen]

private lemma flatMap_var_length {α : Type*} (f : α → List Bool) (lenFn : α → ℕ)
    (hw : ∀ a, (f a).length = lenFn a) (xs : List α) :
    (xs.flatMap f).length = (xs.map lenFn).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, hw, ih]

private lemma flatMap_var_getD {α : Type*} (f : α → List Bool) (lenFn : α → ℕ)
    (hw : ∀ a, (f a).length = lenFn a) (xs : List α) {i j : ℕ}
    (hi : i < xs.length) (hj : j < lenFn (xs[i]'hi)) :
    (xs.flatMap f).getD (prefixSumLen lenFn xs i + j) false =
      (f (xs[i]'hi)).getD j false := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero =>
      simp only [prefixSumLen_zero, Nat.zero_add, List.flatMap_cons, List.getD_eq_getElem?_getD,
        List.getElem_cons_zero]
      rw [List.getElem?_append_left (by rw [hw]; exact hj)]
    | succ i' =>
      have hi' : i' < as.length := by simp at hi; omega
      have hps : prefixSumLen lenFn (a :: as) (i' + 1) =
          (f a).length + prefixSumLen lenFn as i' := by
        simp only [prefixSumLen, List.take_succ_cons, List.map_cons, List.sum_cons, hw a]
      simp only [List.flatMap_cons, List.getD_eq_getElem?_getD, List.getElem_cons_succ]
      rw [hps, Nat.add_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
      exact ih hi' hj

private lemma baseFlatMap_eq_baseBlockList (xs : List Bool) :
    xs.flatMap (fun b => [if b then WorkSym.one else WorkSym.zero, WorkSym.zero]) ++
      [WorkSym.zero, WorkSym.one] = baseBlockList xs true none := by
  unfold baseBlockList
  congr 1
  have hnone : ∀ i : ℕ, (if (none : Option ℕ) = some i then WorkSym.one else WorkSym.zero) =
      WorkSym.zero := fun _ => rfl
  simp_rw [hnone]
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton ys a ih =>
    rw [List.flatMap_append, ih, List.length_append, List.length_singleton,
      List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hcongr : (List.range ys.length).flatMap (fun i =>
        [if (ys ++ [a]).getD i false then WorkSym.one else WorkSym.zero, WorkSym.zero]) =
        (List.range ys.length).flatMap (fun i =>
          [if ys.getD i false then WorkSym.one else WorkSym.zero, WorkSym.zero]) := by
      refine List.flatMap_congr fun i hi => ?_
      rw [List.mem_range] at hi
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
    rw [hcongr]
    simp

private lemma run_loadXInToBase_pfx8 {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen) (hop1 : opIdx + 1 < symProgLen)
    (hop_eq : symProg.getD opIdx .haltReject = .loadXInToBase)
    {l pos : ℕ} (hl1 : 1 ≤ l) (st : SymTMState) (_hbase0 : st.base = []) (hlib0 : st.lib = [])
    (xs : List Bool)
    (hd_pos : pos + (2 * xs.length + 1) ≤ d)
    (hx_pairs : ∀ (i : ℕ) (hi : i < xs.length),
      xData (pos + 2 * i) = true ∧ xData (pos + 2 * i + 1) = xs[i]'hi)
    (hx_end : xData (pos + 2 * xs.length) = false)
    {wh : ℕ} (hwh : wh ≤ k + 1)
    (hk_len : blockStart ({ st with base := xs }.toBlocks l true none none) 9 ≤ k) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let pfx8 := (st.toBlocks l false none none).take 8
    let st' : SymTMState := { st with base := xs }
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, 1 + pos, wh, 0, symTapeOfList k (flattenBlocks pfx8)⟩
      ⟨(opIdx + 1) * microStride, 1 + (pos + (2 * xs.length + 1)), wh, 0,
        symTapeOfList k (flattenBlocks (st'.toBlocks l true none none))⟩
      (4 * blockStart (st.toBlocks l false none none) 8 + 7 * xs.length + 46) := by
  intro prog pfx8 st'
  have hv8 : BlocksValid pfx8 := by
    intro blk hblk
    exact SymTMState.toBlocks_valid hl1 st false none none blk (List.mem_of_mem_take hblk)
  have hlen8 : pfx8.length = 8 := by
    dsimp only [pfx8]
    rw [List.length_take, toBlocks_length, if_pos hlib0]
    decide
  have hpfx8_val : pfx8 = [flagsBlock st.flags, regBlockList l (st.regs 1),
      regBlockList l (st.regs 2), regBlockList l (st.regs 3), regBlockList l (st.regs 4),
      regBlockList l (st.regs 5), regBlockList l (st.regs 6), regBlockList l (st.regs 0)] := by
    dsimp only [pfx8]; unfold SymTMState.toBlocks; simp only [hlib0, ↓reduceIte]; rfl
  have h8_pfx : blockStart pfx8 8 = blockStart (st.toBlocks l false none none) 8 := by
    rw [hpfx8_val]; unfold SymTMState.toBlocks; simp [hlib0, blockStart]
  have htake : (st'.toBlocks l false none none).take 8 = pfx8 := by
    rw [hpfx8_val]; unfold SymTMState.toBlocks st'; simp only [hlib0, ↓reduceIte]; rfl
  have h8'_eq : blockStart (st'.toBlocks l true none none) 9 =
      (flattenBlocks pfx8).length + 2 * (xs.length + 1) + 1 := by
    obtain ⟨_, hblk'_eq⟩ := toBlocks_eq_pfx8 l st' true none none (by simp [st', hlib0])
    rw [hblk'_eq, htake]
    have hlt8 : 8 < (pfx8 ++ [baseBlockList xs true none]).length := by simp [hlen8]
    have hblk8 : (pfx8 ++ [baseBlockList xs true none])[8]'hlt8 = baseBlockList xs true none := by
      simp [hpfx8_val]
    have hbs8 : blockStart (pfx8 ++ [baseBlockList xs true none]) 8 = blockStart pfx8 8 := by
      simpa only [hpfx8_val] using (by rfl :
        blockStart ([flagsBlock st.flags, regBlockList l (st.regs 1),
          regBlockList l (st.regs 2), regBlockList l (st.regs 3), regBlockList l (st.regs 4),
          regBlockList l (st.regs 5), regBlockList l (st.regs 6), regBlockList l (st.regs 0)] ++
          [baseBlockList xs true none]) 8 =
        blockStart [flagsBlock st.flags, regBlockList l (st.regs 1),
          regBlockList l (st.regs 2), regBlockList l (st.regs 3), regBlockList l (st.regs 4),
          regBlockList l (st.regs 5), regBlockList l (st.regs 6), regBlockList l (st.regs 0)] 8)
    rw [blockStart_succ hlt8, hblk8, hbs8, baseBlockList_length,
      flattenBlocks_length_eq_blockStart, hlen8]
  have hk_pfx : (flattenBlocks pfx8).length + 2 * (xs.length + 1) + 1 ≤ k := by
    rw [← h8'_eq]; exact hk_len
  have hfwd := run_fwdChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 0 8 16 (by unfold microStride; decide) (by unfold microStride; decide)
    (fun s hs _ _ wks stf hf => by
      dsimp only [microStep]; rw [Nat.zero_add, hf]
      rcases stf with ⟨w, md, mw, mk, nx⟩
      cases nx with | internal _ => simp only [Nat.zero_add] | _ => rfl)
    pfx8 hv8 (a := 0) (by omega)
    (by rw [Nat.zero_add, ← hlen8, ← flattenBlocks_length]; omega)
    (1 + pos) wh (by omega) hwh
  have hfwd' : Simulates d k prog xData yAssign
      ⟨opIdx * microStride, 1 + pos, wh, 0, symTapeOfList k (flattenBlocks pfx8)⟩
      ⟨opIdx * microStride + 16, 1 + pos, wh, (flattenBlocks pfx8).length,
        symTapeOfList k (flattenBlocks pfx8)⟩
      (2 * (flattenBlocks pfx8).length + 17) := by
    have hfb : blockStart pfx8 8 = (flattenBlocks pfx8).length := by
      rw [flattenBlocks_length, hlen8]
    simpa [blockStart_zero, hfb] using fwdChain_zero_to_b hfwd
  have hk1_b8 : (flattenBlocks pfx8).length < k + 1 := by omega
  have hst16 : microStep opIdx (symProg.getD opIdx .haltReject) 16
      (readEndmarkedTape xData d (1 + pos)) (readEndmarkedTape yAssign k wh)
      (symTapeOfList k (flattenBlocks pfx8) ⟨(flattenBlocks pfx8).length, hk1_b8⟩) =
      ⟨symTapeOfList k (flattenBlocks pfx8) ⟨(flattenBlocks pfx8).length, hk1_b8⟩,
        .stay, .stay, .right, .internal 17⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
  have hsim16 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
    (s := 16) (s' := 17) (by unfold microStride; decide) (by unfold microStride; decide)
    (symTapeOfList k (flattenBlocks pfx8)) hk1_b8 .stay .stay .right hst16
    (dh := 1 + pos) (wh := wh) rfl rfl (kh' := 1 + (flattenBlocks pfx8).length)
    (by simp [stepHead]; omega)
  have hloop := loadXIn_loop_aux (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq (flattenBlocks pfx8) xs pos wh hd_pos hx_pairs hx_end [] (by simp; omega)
  simp only [List.length_nil, Nat.add_zero, List.append_nil] at hloop
  have hext_eq := baseFlatMap_eq_baseBlockList xs
  have hwt'_eq : symTapeOfList k (flattenBlocks pfx8 ++ baseBlockList xs true none) =
      symTapeOfList k (flattenBlocks (st'.toBlocks l true none none)) := by
    obtain ⟨_, hblk'_eq⟩ := toBlocks_eq_pfx8 l st' true none none (by simp [st', hlib0])
    rw [hblk'_eq, htake, symTapeOfList_flatten_append_singleton]
  have hret := run_retChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 21 9 (.jumpOp (opIdx + 1)) (by unfold microStride; decide)
    (symNextAbs_jumpOp_lt hop1)
    (fun s hs _ _ wks => by
      dsimp only [microStep]
      rw [fwdChain_none_of_ge 8 16 (21 + s) _ (by omega)]
      dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), show 21 + s - 21 = s by omega])
    (st'.toBlocks l true none none) (SymTMState.toBlocks_valid hl1 st' true none none)
    (a := 0) (by rw [toBlocks_length]; simp [st', hlib0]) (by rw [Nat.zero_add]; exact hk_len)
    (1 + (pos + (2 * xs.length + 1))) wh
  have hret' := retChain_b_to_zero hret
  have hlen_end : 1 + ((flattenBlocks pfx8).length + (baseBlockList xs true none).length) =
      blockStart (st'.toBlocks l true none none) 9 := by
    rw [h8'_eq, baseBlockList_length]; omega
  rw [hext_eq, hwt'_eq, hlen_end] at hloop
  have hlen_pfx : (flattenBlocks pfx8).length = blockStart (st.toBlocks l false none none) 8 := by
    rw [← h8_pfx, flattenBlocks_length, hlen8]
  have hn_eq : blockStart (st'.toBlocks l true none none) 9 =
      blockStart (st.toBlocks l false none none) 8 + 2 * (xs.length + 1) + 1 := by
    rw [h8'_eq, hlen_pfx]
  have hfin := (((hfwd'.trans hsim16).trans hloop).trans hret')
  rw [hlen_pfx, hn_eq] at hfin
  exact hfin.mono (by omega)

lemma symProgLen_eq : symProgLen = 170 := by
  have h1 : (symProg.take 60).length = 60 := rfl
  have h2 : ((symProg.drop 60).take 60).length = 60 := rfl
  have h3 : ((symProg.drop 60).drop 60).length = 50 := rfl
  have h23 : (symProg.drop 60).length = 110 := by
    rw [← List.take_append_drop 60 (symProg.drop 60), List.length_append, h2, h3]
  rw [symProgLen, ← List.take_append_drop 60 symProg, List.length_append, h1, h23]

private lemma symData_uL_one (k : ℕ) (p : SymbolicTermProg) (xIn : Fin p.numIn → Bool)
    {j : ℕ} (hj : j < Nat.clog 2 (k + 2)) :
    (encodeSymData k p xIn).getD j false = true := by
  set l := Nat.clog 2 (k + 2)
  have hlen : j < (List.replicate l true ++ [false]).length := by simp; omega
  rw [show encodeSymData k p xIn = (List.replicate l true ++ [false]) ++
      (encodeBitsBE l p.numHid ++ encodeXIn p.numIn xIn ++ encodeTrie l p.trie ++
        encodeLib l p.lib ++ encodeSymOps l p.ops) by
    unfold encodeSymData; dsimp only [l]; simp only [List.append_assoc]]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen,
    List.getElem?_eq_getElem hlen, Option.getD_some,
    List.getElem_append_left (by simp only [List.length_replicate]; exact hj),
    List.getElem_replicate]

private lemma symData_uL_zero (k : ℕ) (p : SymbolicTermProg) (xIn : Fin p.numIn → Bool) :
    (encodeSymData k p xIn).getD (Nat.clog 2 (k + 2)) false = false := by
  set l := Nat.clog 2 (k + 2)
  have hlen : l < (List.replicate l true ++ [false]).length := by simp
  rw [show encodeSymData k p xIn = (List.replicate l true ++ [false]) ++
      (encodeBitsBE l p.numHid ++ encodeXIn p.numIn xIn ++ encodeTrie l p.trie ++
        encodeLib l p.lib ++ encodeSymOps l p.ops) by
    unfold encodeSymData; dsimp only [l]; simp only [List.append_assoc]]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen,
    List.getElem?_eq_getElem hlen, Option.getD_some,
    List.getElem_append_right (by simp)]
  simp [List.length_replicate]

private lemma symData_nh (k : ℕ) (p : SymbolicTermProg) (xIn : Fin p.numIn → Bool)
    {j : ℕ} (hj : j < Nat.clog 2 (k + 2)) :
    (encodeSymData k p xIn).getD (Nat.clog 2 (k + 2) + 1 + j) false =
      p.numHid.testBit (Nat.clog 2 (k + 2) - 1 - j) := by
  set l := Nat.clog 2 (k + 2)
  rw [show encodeSymData k p xIn = (List.replicate l true ++ [false]) ++ encodeBitsBE l p.numHid ++
      (encodeXIn p.numIn xIn ++ encodeTrie l p.trie ++ encodeLib l p.lib ++
        encodeSymOps l p.ops) by
    unfold encodeSymData; dsimp only [l]; simp only [List.append_assoc]]
  have ha : (List.replicate l true ++ [false]).length = l + 1 := by simp
  rw [← ha, list_getD_append_slice (by rw [encodeBitsBE_length]; exact hj)]
  exact encodeBitsBE_getD hj

private lemma symData_xIn_pair (k : ℕ) (p : SymbolicTermProg) (xIn : Fin p.numIn → Bool)
    {i : ℕ} (hi : i < p.numIn) :
    (encodeSymData k p xIn).getD (Nat.clog 2 (k + 2) + 1 + Nat.clog 2 (k + 2) + 2 * i) false =
        true ∧
      (encodeSymData k p xIn).getD
        (Nat.clog 2 (k + 2) + 1 + Nat.clog 2 (k + 2) + 2 * i + 1) false = xIn ⟨i, hi⟩ := by
  set l := Nat.clog 2 (k + 2)
  have hl1 : (List.replicate l true ++ [false] ++ encodeBitsBE l p.numHid).length = l + 1 + l := by
    simp [encodeBitsBE_length]; omega
  rw [show encodeSymData k p xIn = (List.replicate l true ++ [false] ++ encodeBitsBE l p.numHid) ++
      encodeXIn p.numIn xIn ++ (encodeTrie l p.trie ++ encodeLib l p.lib ++
        encodeSymOps l p.ops) by
    unfold encodeSymData; dsimp only [l]; simp only [List.append_assoc]]
  have h1 := list_getD_append_slice
    (a := List.replicate l true ++ [false] ++ encodeBitsBE l p.numHid)
    (b := encodeXIn p.numIn xIn)
    (c := encodeTrie l p.trie ++ encodeLib l p.lib ++ encodeSymOps l p.ops)
    (j := 2 * i) (by rw [encodeXIn_length]; omega)
  have h2 := list_getD_append_slice
    (a := List.replicate l true ++ [false] ++ encodeBitsBE l p.numHid)
    (b := encodeXIn p.numIn xIn)
    (c := encodeTrie l p.trie ++ encodeLib l p.lib ++ encodeSymOps l p.ops)
    (j := 2 * i + 1) (by rw [encodeXIn_length]; omega)
  rw [hl1] at h1 h2
  rw [h1, show l + 1 + l + 2 * i + 1 = l + 1 + l + (2 * i + 1) by omega, h2]
  have hflen : ((List.ofFn xIn).flatMap (fun b => [true, b])).length = 2 * p.numIn := by
    rw [flatMap_fixed_length (fun b => [true, b]) 2 (fun _ => rfl), List.length_ofFn]; omega
  have hfg1 := flatMap_fixed_getD (fun b => [true, b]) 2 (fun _ => rfl) (List.ofFn xIn)
    (i := i) (j := 0) (by simp only [List.length_ofFn]; exact hi) (by decide)
  have hfg2 := flatMap_fixed_getD (fun b => [true, b]) 2 (fun _ => rfl) (List.ofFn xIn)
    (i := i) (j := 1) (by simp only [List.length_ofFn]; exact hi) (by decide)
  have he1 : (encodeXIn p.numIn xIn).getD (2 * i) false =
      ((List.ofFn xIn).flatMap (fun b => [true, b])).getD (2 * i) false := by
    rw [encodeXIn, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [hflen]; omega)]
  have he2 : (encodeXIn p.numIn xIn).getD (2 * i + 1) false =
      ((List.ofFn xIn).flatMap (fun b => [true, b])).getD (2 * i + 1) false := by
    rw [encodeXIn, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [hflen]; omega)]
  rw [he1, he2, show 2 * i + 1 = i * 2 + 1 by omega, show 2 * i = i * 2 + 0 by omega,
    hfg1, hfg2]
  simp

private lemma symData_xIn_end (k : ℕ) (p : SymbolicTermProg) (xIn : Fin p.numIn → Bool) :
    (encodeSymData k p xIn).getD
      (Nat.clog 2 (k + 2) + 1 + Nat.clog 2 (k + 2) + 2 * p.numIn) false = false := by
  set l := Nat.clog 2 (k + 2)
  have hl1 : (List.replicate l true ++ [false] ++ encodeBitsBE l p.numHid).length = l + 1 + l := by
    simp [encodeBitsBE_length]; omega
  rw [show encodeSymData k p xIn = (List.replicate l true ++ [false] ++ encodeBitsBE l p.numHid) ++
      encodeXIn p.numIn xIn ++ (encodeTrie l p.trie ++ encodeLib l p.lib ++
        encodeSymOps l p.ops) by
    unfold encodeSymData; dsimp only [l]; simp only [List.append_assoc]]
  have h := list_getD_append_slice
    (a := List.replicate l true ++ [false] ++ encodeBitsBE l p.numHid)
    (b := encodeXIn p.numIn xIn)
    (c := encodeTrie l p.trie ++ encodeLib l p.lib ++ encodeSymOps l p.ops)
    (j := 2 * p.numIn) (by rw [encodeXIn_length]; omega)
  rw [hl1] at h
  rw [h]
  have hflen : ((List.ofFn xIn).flatMap (fun b => [true, b])).length = 2 * p.numIn := by
    rw [flatMap_fixed_length (fun b => [true, b]) 2 (fun _ => rfl), List.length_ofFn]; omega
  simp [encodeXIn, hflen]

lemma symData_trie (k : ℕ) (p : SymbolicTermProg) (xIn : Fin p.numIn → Bool)
    {j : ℕ} (hj : j < (encodeTrie (Nat.clog 2 (k + 2)) p.trie).length) :
    (encodeSymData k p xIn).getD
      ((Nat.clog 2 (k + 2) + 1 + Nat.clog 2 (k + 2)) + (2 * p.numIn + 1) + j) false =
      (encodeTrie (Nat.clog 2 (k + 2)) p.trie).getD j false := by
  set l := Nat.clog 2 (k + 2)
  have hl1 : (List.replicate l true ++ [false] ++ encodeBitsBE l p.numHid ++
      encodeXIn p.numIn xIn).length = (l + 1 + l) + (2 * p.numIn + 1) := by
    simp [encodeBitsBE_length, encodeXIn_length]; omega
  rw [show encodeSymData k p xIn = (List.replicate l true ++ [false] ++ encodeBitsBE l p.numHid ++
      encodeXIn p.numIn xIn) ++ encodeTrie l p.trie ++
      (encodeLib l p.lib ++ encodeSymOps l p.ops) by
    unfold encodeSymData; dsimp only [l]; simp only [List.append_assoc]]
  rw [← hl1]
  exact list_getD_append_slice hj

private lemma symData_lib (k : ℕ) (p : SymbolicTermProg) (xIn : Fin p.numIn → Bool)
    {j : ℕ} (hj : j < (encodeLib (Nat.clog 2 (k + 2)) p.lib).length) :
    (encodeSymData k p xIn).getD
      ((Nat.clog 2 (k + 2) + 1 + Nat.clog 2 (k + 2)) + (2 * p.numIn + 1) +
        (encodeTrie (Nat.clog 2 (k + 2)) p.trie).length + j) false =
      (encodeLib (Nat.clog 2 (k + 2)) p.lib).getD j false := by
  set l := Nat.clog 2 (k + 2)
  have hl1 : (List.replicate l true ++ [false] ++ encodeBitsBE l p.numHid ++
      encodeXIn p.numIn xIn ++ encodeTrie l p.trie).length =
      (l + 1 + l) + (2 * p.numIn + 1) + (encodeTrie l p.trie).length := by
    simp [encodeBitsBE_length, encodeXIn_length]; omega
  rw [show encodeSymData k p xIn = (List.replicate l true ++ [false] ++ encodeBitsBE l p.numHid ++
      encodeXIn p.numIn xIn ++ encodeTrie l p.trie) ++ encodeLib l p.lib ++
      encodeSymOps l p.ops by
    unfold encodeSymData; dsimp only [l]]
  rw [← hl1]
  exact list_getD_append_slice hj

private lemma symData_ops (k : ℕ) (p : SymbolicTermProg) (xIn : Fin p.numIn → Bool)
    {j : ℕ} (hj : j < (encodeSymOps (Nat.clog 2 (k + 2)) p.ops).length) :
    (encodeSymData k p xIn).getD
      ((Nat.clog 2 (k + 2) + 1 + Nat.clog 2 (k + 2)) + (2 * p.numIn + 1) +
        (encodeTrie (Nat.clog 2 (k + 2)) p.trie).length +
        (encodeLib (Nat.clog 2 (k + 2)) p.lib).length + j) false =
      (encodeSymOps (Nat.clog 2 (k + 2)) p.ops).getD j false := by
  set l := Nat.clog 2 (k + 2)
  have hl1 : (List.replicate l true ++ [false] ++ encodeBitsBE l p.numHid ++
      encodeXIn p.numIn xIn ++ encodeTrie l p.trie ++ encodeLib l p.lib).length =
      (l + 1 + l) + (2 * p.numIn + 1) + (encodeTrie l p.trie).length +
      (encodeLib l p.lib).length := by
    simp [encodeBitsBE_length, encodeXIn_length]; omega
  rw [show encodeSymData k p xIn = (List.replicate l true ++ [false] ++ encodeBitsBE l p.numHid ++
      encodeXIn p.numIn xIn ++ encodeTrie l p.trie ++ encodeLib l p.lib) ++
      encodeSymOps l p.ops ++ [] by
    unfold encodeSymData; dsimp only [l]; simp only [List.append_assoc, List.append_nil]]
  rw [← hl1]
  exact list_getD_append_slice hj

private lemma run_symProg_init_alloc {k : ℕ} {p : SymbolicTermProg}
    (xIn : Fin p.numIn → Bool) (hlen : symTotalLen p k ≤ k) (hwork : symWorkCells p k ≤ k)
    (mask : Fin (2 ^ p.numHid)) :
    let l := Nat.clog 2 (k + 2)
    let data := encodeSymData k p xIn
    let d := data.length
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d p.numHid data idx.val
    let xData : ℕ → Bool := fun j => data.getD j false
    let yAssign : ℕ → Bool := fun j => if j < p.numHid then mask.val.testBit j else false
    let stZero : SymTMState := ⟨fun _ => false, fun _ => 0, [], []⟩
    Simulates d k prog xData yAssign
      ⟨0, 0, 0, 0, fun _ => WorkSym.blank⟩
      ⟨9 * microStride, 1, 1, 0,
        symTapeOfList k (flattenBlocks ((stZero.toBlocks l false none none).take 8))⟩
      (18 * (k + 15)) := by
  intro l data d prog xData yAssign stZero
  have hd_len : d = symDataLen p k := encodeSymData_length k p xIn
  have htot : symHdrLen k + d ≤ k := by rw [hd_len]; exact hlen
  have ⟨hl1, hk48, hk6⟩ := hl_pos_of_htot htot
  have hl_d : l < d := by rw [hd_len]; unfold symDataLen; dsimp only; omega
  have hx_ones : ∀ j < l, xData j = true := fun j hj => symData_uL_one k p xIn hj
  have hx_zero : xData l = false := symData_uL_zero k p xIn
  have hwt_nil : (fun _ : Fin (k + 1) => WorkSym.blank) = symTapeOfList k [] :=
    (symTapeOfList_nil k).symm
  rw [hwt_nil]
  have hs0 := run_initStart (k := k) (d := d) (h := p.numHid) (data := data) htot xData yAssign
    (opIdx := 0) (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide) rfl
    (symTapeOfList k [])
  have hs1 := run_initFlags (k := k) (d := d) (h := p.numHid) (data := data) htot xData yAssign
    (opIdx := 1) (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide) rfl 1 1
  simp only [flattenBlocks] at hs1
  have hk_pfx8 : blockStart (stZero.toBlocks l false none none) 8 ≤ k :=
    blockStart_toBlocks_le_work hwork (by simp [stZero]) (by simp [stZero]) false none none
      (by rw [toBlocks_length, if_pos rfl]; decide)
  have h8_eq : 6 + 7 * (2 * l + 1) ≤ k := by
    have hbs8 := blockStart_toBlocks_le8 l stZero false none none (b := 8) le_rfl
    simp only [if_neg (by decide : (8 : ℕ) ≠ 0)] at hbs8
    omega
  let b0 := [flagsBlock (fun _ => false)]
  let b1 := b0 ++ [regBlockList l 0]
  let b2 := b1 ++ [regBlockList l 0]
  let b3 := b2 ++ [regBlockList l 0]
  let b4 := b3 ++ [regBlockList l 0]
  let b5 := b4 ++ [regBlockList l 0]
  let b6 := b5 ++ [regBlockList l 0]
  let b7 := b6 ++ [regBlockList l 0]
  have hbv0 : BlocksValid b0 := fun blk h => by
    simp only [b0, List.mem_singleton] at h; subst h; exact flagsBlock_valid _
  have hbv1 : BlocksValid b1 := fun blk h => by
    simp only [b1, b0, List.mem_append, List.mem_singleton] at h
    rcases h with rfl | rfl
    · exact flagsBlock_valid _
    · exact regBlockList_valid hl1 0
  have hbv2 : BlocksValid b2 := fun blk h => by
    simp only [b2, b1, b0, List.mem_append, List.mem_singleton] at h
    rcases h with (rfl | rfl) | rfl <;>
      first | exact flagsBlock_valid _ | exact regBlockList_valid hl1 0
  have hbv3 : BlocksValid b3 := fun blk h => by
    simp only [b3, b2, b1, b0, List.mem_append, List.mem_singleton] at h
    rcases h with ((rfl | rfl) | rfl) | rfl <;>
      first | exact flagsBlock_valid _ | exact regBlockList_valid hl1 0
  have hbv4 : BlocksValid b4 := fun blk h => by
    simp only [b4, b3, b2, b1, b0, List.mem_append, List.mem_singleton] at h
    rcases h with (((rfl | rfl) | rfl) | rfl) | rfl <;>
      first | exact flagsBlock_valid _ | exact regBlockList_valid hl1 0
  have hbv5 : BlocksValid b5 := fun blk h => by
    simp only [b5, b4, b3, b2, b1, b0, List.mem_append, List.mem_singleton] at h
    rcases h with ((((rfl | rfl) | rfl) | rfl) | rfl) | rfl <;>
      first | exact flagsBlock_valid _ | exact regBlockList_valid hl1 0
  have hbv6 : BlocksValid b6 := fun blk h => by
    simp only [b6, b5, b4, b3, b2, b1, b0, List.mem_append, List.mem_singleton] at h
    rcases h with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;>
      first | exact flagsBlock_valid _ | exact regBlockList_valid hl1 0
  have ha1 := run_allocReg (k := k) (d := d) (h := p.numHid) (data := data) htot xData yAssign
    (opIdx := 2) (b := 1) (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide)
    (by decide) rfl b0 hbv0 (by simp [b0]) hl1 hl_d
    (by simp [b0, blockStart, flagsBlock_length]; omega) hx_ones hx_zero (wh := 1) (by omega)
  have ha2 := run_allocReg (k := k) (d := d) (h := p.numHid) (data := data) htot xData yAssign
    (opIdx := 3) (b := 2) (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide)
    (by decide) rfl b1 hbv1 (by simp [b1, b0]) hl1 hl_d
    (by simp [b1, b0, blockStart, flagsBlock_length, regBlockList_length]; omega)
    hx_ones hx_zero (wh := 1) (by omega)
  have ha3 := run_allocReg (k := k) (d := d) (h := p.numHid) (data := data) htot xData yAssign
    (opIdx := 4) (b := 3) (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide)
    (by decide) rfl b2 hbv2 (by simp [b2, b1, b0]) hl1 hl_d
    (by simp [b2, b1, b0, blockStart, flagsBlock_length, regBlockList_length]; omega)
    hx_ones hx_zero (wh := 1) (by omega)
  have ha4 := run_allocReg (k := k) (d := d) (h := p.numHid) (data := data) htot xData yAssign
    (opIdx := 5) (b := 4) (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide)
    (by decide) rfl b3 hbv3 (by simp [b3, b2, b1, b0]) hl1 hl_d
    (by simp [b3, b2, b1, b0, blockStart, flagsBlock_length, regBlockList_length]; omega)
    hx_ones hx_zero (wh := 1) (by omega)
  have ha5 := run_allocReg (k := k) (d := d) (h := p.numHid) (data := data) htot xData yAssign
    (opIdx := 6) (b := 5) (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide)
    (by decide) rfl b4 hbv4 (by simp [b4, b3, b2, b1, b0]) hl1 hl_d
    (by simp [b4, b3, b2, b1, b0, blockStart, flagsBlock_length, regBlockList_length]; omega)
    hx_ones hx_zero (wh := 1) (by omega)
  have ha6 := run_allocReg (k := k) (d := d) (h := p.numHid) (data := data) htot xData yAssign
    (opIdx := 7) (b := 6) (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide)
    (by decide) rfl b5 hbv5 (by simp [b5, b4, b3, b2, b1, b0]) hl1 hl_d
    (by simp [b5, b4, b3, b2, b1, b0, blockStart, flagsBlock_length, regBlockList_length]; omega)
    hx_ones hx_zero (wh := 1) (by omega)
  have ha7 := run_allocReg (k := k) (d := d) (h := p.numHid) (data := data) htot xData yAssign
    (opIdx := 8) (b := 7) (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide)
    (by decide) rfl b6 hbv6 (by simp [b6, b5, b4, b3, b2, b1, b0]) hl1 hl_d
    (by simp [b6, b5, b4, b3, b2, b1, b0, blockStart, flagsBlock_length, regBlockList_length];
        omega)
    hx_ones hx_zero (wh := 1) (by omega)
  have h8_st : b7 = (stZero.toBlocks l false none none).take 8 := by
    simp [b7, b6, b5, b4, b3, b2, b1, b0, stZero, SymTMState.toBlocks]
  rw [← h8_st]
  have hc := ((((((((hs0.trans hs1).trans ha1).trans ha2).trans ha3).trans ha4).trans ha5).trans
    ha6).trans ha7)
  refine hc.mono ?_
  have hl_le : l ≤ k := by omega
  have hbs0 : blockStart b0 1 = 6 := by simp [b0, blockStart, flagsBlock_length]
  have hbs1 : blockStart b1 2 = 6 + (2 * l + 1) := by
    simp [b1, b0, blockStart, flagsBlock_length, regBlockList_length]
  have hbs2 : blockStart b2 3 = 6 + 2 * (2 * l + 1) := by
    simp [b2, b1, b0, blockStart, flagsBlock_length, regBlockList_length]; omega
  have hbs3 : blockStart b3 4 = 6 + 3 * (2 * l + 1) := by
    simp [b3, b2, b1, b0, blockStart, flagsBlock_length, regBlockList_length]; omega
  have hbs4 : blockStart b4 5 = 6 + 4 * (2 * l + 1) := by
    simp [b4, b3, b2, b1, b0, blockStart, flagsBlock_length, regBlockList_length]; omega
  have hbs5 : blockStart b5 6 = 6 + 5 * (2 * l + 1) := by
    simp [b5, b4, b3, b2, b1, b0, blockStart, flagsBlock_length, regBlockList_length]; omega
  have hbs6 : blockStart b6 7 = 6 + 6 * (2 * l + 1) := by
    simp [b6, b5, b4, b3, b2, b1, b0, blockStart, flagsBlock_length, regBlockList_length]; omega
  omega

private lemma run_symProg_init_part1 {k : ℕ} {p : SymbolicTermProg}
    (xIn : Fin p.numIn → Bool) (hlen : symTotalLen p k ≤ k) (hwork : symWorkCells p k ≤ k)
    (mask : Fin (2 ^ p.numHid)) :
    let l := Nat.clog 2 (k + 2)
    let data := encodeSymData k p xIn
    let d := data.length
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d p.numHid data idx.val
    let xData : ℕ → Bool := fun j => data.getD j false
    let yAssign : ℕ → Bool := fun j => if j < p.numHid then mask.val.testBit j else false
    let st11 : SymTMState :=
      ⟨fun _ => false, Function.update (fun _ => 0) 0 p.numHid, List.ofFn xIn, []⟩
    let opsPos := (l + 1) + l + (2 * p.numIn + 1) +
      (encodeTrie l p.trie).length + (encodeLib l p.lib).length
    Simulates d k prog xData yAssign
      ⟨0, 0, 0, 0, fun _ => WorkSym.blank⟩
      ⟨14 * microStride, 1 + opsPos, 1, 0,
        symTapeOfList k (flattenBlocks (st11.toBlocks l true none none))⟩
      (60 * (k + 15)) := by
  intro l data d prog xData yAssign st11_ret opsPos
  have hd_len : d = symDataLen p k := encodeSymData_length k p xIn
  have htot : symHdrLen k + d ≤ k := by rw [hd_len]; exact hlen
  have ⟨hl1, hk48, hk6⟩ := hl_pos_of_htot htot
  have hpow : k + 2 ≤ 2 ^ l := Nat.le_pow_clog (by decide) (k + 2)
  have hnh_le : p.numHid ≤ k := by
    have : 2 * p.numHid ≤ symWorkCells p k := by unfold symWorkCells; dsimp only; omega
    omega
  have hl_d : l < d := by rw [hd_len]; unfold symDataLen; dsimp only; omega
  set stZero : SymTMState := ⟨fun _ => false, fun _ => 0, [], []⟩
  set b7 := (stZero.toBlocks l false none none).take 8
  have hk_pfx8 : blockStart (stZero.toBlocks l false none none) 8 ≤ k :=
    blockStart_toBlocks_le_work hwork (by simp [stZero]) (by simp [stZero]) false none none
      (by rw [toBlocks_length, if_pos rfl]; decide)
  have ha_alloc := run_symProg_init_alloc xIn hlen hwork mask
  have hs9 := run_skipUnaryL (k := k) (d := d) (h := p.numHid) (data := data) htot xData yAssign
    (opIdx := 9) (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide) rfl (pos := 0)
    (l := l) (wh := 1) (kh := 0) (by omega) (by omega)
    (fun j hj => by simpa [xData, l] using symData_uL_one k p xIn hj)
    (by simpa [xData, l] using symData_uL_zero k p xIn) (symTapeOfList k (flattenBlocks b7))
  rw [Nat.zero_add] at hs9
  have hb7_valid : BlocksValid b7 := fun blk h =>
    SymTMState.toBlocks_valid hl1 stZero false none none blk (List.mem_of_mem_take h)
  have hb7_len : regBlock 0 < b7.length := by
    simp only [b7, List.length_take, toBlocks_length, stZero]; decide
  have hb7_r0 : b7[regBlock 0]'hb7_len = regBlockList l 0 := by
    simp [b7, stZero, SymTMState.toBlocks, regBlock]
  have hs10 := run_readReg_blocks (k := k) (d := d) (h := p.numHid) (data := data) htot
    xData yAssign (opIdx := 10) (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide)
    0 rfl (l := l) (pos := l + 1) (oldVal := 0) (val := p.numHid) hl1 b7 hb7_valid hb7_len hb7_r0
    (by
      have h8b : blockStart b7 (regBlock 0 + 1) =
          blockStart (stZero.toBlocks l false none none) 8 := by
        simp [b7, stZero, SymTMState.toBlocks, blockStart, regBlock]
      rw [h8b]; exact hk_pfx8)
    (by rw [hd_len]; unfold symDataLen; dsimp only; omega)
    (fun j hj => symData_nh k p xIn hj) 1 (by omega)
  have h10_set : b7.set (regBlock 0) (regBlockList l (p.numHid % 2 ^ l)) =
      (({ stZero with regs := Function.update stZero.regs 0 p.numHid } :
        SymTMState).toBlocks l false none none).take 8 := by
    have hmod : p.numHid % 2 ^ l = p.numHid := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    simp [b7, stZero, SymTMState.toBlocks, regBlock]
  set st10 : SymTMState := { stZero with regs := Function.update stZero.regs 0 p.numHid }
  set st11 : SymTMState := { st10 with base := List.ofFn xIn }
  have hk_st11 : blockStart (st11.toBlocks l true none none) 9 ≤ k :=
    blockStart_toBlocks_le_work hwork (by simp [st11]) (by simp [st11, st10, stZero]) true none none
      (by rw [toBlocks_length, if_pos rfl])
  have hs11 := run_loadXInToBase_pfx8 (k := k) (d := d) (h := p.numHid) (data := data) htot
    xData yAssign (opIdx := 11) (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide)
    rfl (pos := l + 1 + l) hl1 st10 rfl rfl (List.ofFn xIn)
    (by simp only [hd_len, List.length_ofFn]; unfold symDataLen; dsimp only [l]; omega)
    (fun i hi => by
      have hp := symData_xIn_pair k p xIn (i := i) (by simp only [List.length_ofFn] at hi; exact hi)
      simpa [xData, l] using hp)
    (by simpa [xData, l] using symData_xIn_end k p xIn) (wh := 1) (by omega) hk_st11
  rw [← h10_set] at hs11
  set posT := (l + 1 + l) + (2 * p.numIn + 1)
  have hposT_eq : 1 + ((l + 1 + l) + (2 * (List.ofFn xIn).length + 1)) = 1 + posT := by
    simp [posT]
  rw [hposT_eq] at hs11
  have hs12 := run_skipTrie (k := k) (d := d) (h := p.numHid) (data := data) htot xData yAssign
    (opIdx := 12) (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide)
    rfl hl1 st11 true none none
    (blockStart_toBlocks_le_work hwork (by simp [st11]) (by simp [st11, st10, stZero])
      true none none (by rw [toBlocks_length, if_pos rfl]; decide))
    (pos := posT) p.trie (by rw [hd_len]; unfold symDataLen; dsimp only [posT, l]; omega)
    (fun j hj => by
      simpa [xData, posT, l] using symData_trie k p xIn (by rw [encodeTrie_length]; exact hj))
    1 (by omega)
  set posL := posT + (p.trie.length * (2 * l + 2) + 1)
  have hx_lib_13 : ∀ j < 2 * p.lib.length + (p.lib.map (fun c => c.gates.length)).sum *
      (2 * l + 5) + 1, xData (posL + j) = (encodeLib l p.lib).getD j false := by
    intro j hj
    have h := symData_lib k p xIn (by rw [encodeLib_length]; exact hj)
    simpa [xData, posL, posT, l, encodeTrie_length] using h
  have hs13 := run_skipLib (k := k) (d := d) (h := p.numHid) (data := data) htot xData yAssign
    (opIdx := 13) (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide)
    rfl hl1 st11 true none none
    (blockStart_toBlocks_le_work hwork (by simp [st11]) (by simp [st11, st10, stZero])
      true none none (by rw [toBlocks_length, if_pos rfl]; decide))
    (pos := posL) p.lib
    (by rw [hd_len]; unfold symDataLen; dsimp only [posL, posT, totalLibGates, l]; omega)
    hx_lib_13 1 (by omega)
  set posO' := posL + (2 * p.lib.length +
    (p.lib.map (fun c => c.gates.length)).sum * (2 * l + 5) + 1)
  have hopsPos_eq : opsPos = posO' := by
    simp only [opsPos, posO', posL, posT, encodeTrie_length, encodeLib_length]
  rw [← hopsPos_eq] at hs13
  have hchain0 := ((((ha_alloc.trans hs9).trans hs10).trans hs11).trans hs12).trans hs13
  have h24 : 2 * p.numIn + 2 * p.numHid ≤ 2 * k := by
    have : 2 * (p.numIn + p.numHid) ≤ symWorkCells p k := by unfold symWorkCells; dsimp only; omega
    omega
  have hlib_k : 2 * p.lib.length + totalLibGates p * (4 * l + 7) ≤ 4 * k := by
    have hdl : 2 * p.lib.length + totalLibGates p * (2 * l + 5) ≤ d := by
      rw [hd_len]; unfold symDataLen totalLibGates; dsimp only [l]; omega
    have : totalLibGates p * (4 * l + 7) ≤ 2 * (totalLibGates p * (2 * l + 5)) := by
      have : 4 * l + 7 ≤ 2 * (2 * l + 5) := by omega
      exact Nat.le_trans (Nat.mul_le_mul_left _ this) (by ring_nf; omega)
    omega
  have htrie_k : p.trie.length * (4 * l + 4) ≤ 2 * k := by
    have hdt : p.trie.length * (2 * l + 2) ≤ d := by
      rw [hd_len]; unfold symDataLen; dsimp only [l]; omega
    calc p.trie.length * (4 * l + 4) = 2 * (p.trie.length * (2 * l + 2)) := by ring
      _ ≤ 2 * d := by omega
      _ ≤ 2 * k := by omega
  have hbase0 : blockStart (stZero.toBlocks l false none none) 8 ≤ k := hk_pfx8
  have hbase11 : blockStart (st11.toBlocks l true none none) 8 ≤ k :=
    blockStart_toBlocks_le_work hwork (by simp [st11]) (by simp [st11, st10, stZero])
      true none none (by rw [toBlocks_length, if_pos rfl]; decide)
  have hst10_8 : blockStart (st10.toBlocks l false none none) 8 ≤ k := by
    rw [blockStart_toBlocks_le8 l st10 false none none le_rfl]
    have h8 := blockStart_toBlocks_le8 l stZero false none none le_rfl
    omega
  have hst11_6 : blockStart (st11.toBlocks l true none none) 6 ≤ k :=
    le_trans (blockStart_mono (by omega : 6 ≤ 8)) hbase11
  have hst11_7 : blockStart (st11.toBlocks l true none none) 7 ≤ k :=
    le_trans (blockStart_mono (by omega : 7 ≤ 8)) hbase11
  have hb7_r0_bs : blockStart b7 (regBlock 0) ≤ k := by
    have hb8 : blockStart b7 (regBlock 0) ≤ blockStart (stZero.toBlocks l false none none) 8 := by
      simp [b7, stZero, SymTMState.toBlocks, blockStart, regBlock, flagsBlock_length,
        regBlockList_length]
    exact le_trans hb8 hk_pfx8
  have hr0_le : regBlock 0 ≤ 7 := by decide
  have hxlen : (List.ofFn xIn).length = p.numIn := List.length_ofFn
  have hlib_sum : (p.lib.map (fun c => c.gates.length)).sum * (4 * l + 7) ≤ 4 * k := by
    change totalLibGates p * (4 * l + 7) ≤ 4 * k; omega
  have hl_le : l ≤ k := by omega
  have hclog : Nat.clog 2 (k + 2) = l := rfl
  refine hchain0.mono ?_
  rw [hclog, hxlen]
  omega

lemma symTMState_eq_iff (a b : SymTMState) :
    a.flags = b.flags → a.regs = b.regs → a.base = b.base → a.lib = b.lib → a = b := by
  cases a; cases b; rintro rfl rfl rfl rfl; rfl

private lemma symInit_bound_aux (n k : ℕ) :
    n * (25 * k + 150) + 120 * (k + 15) ≤ 70 * (n + 2) * (k + 15) := by
  have h1 : n * (25 * k + 150) ≤ n * (60 * (k + 15)) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : n * (60 * (k + 15)) ≤ 70 * n * (k + 15) := by
    calc n * (60 * (k + 15)) = 60 * n * (k + 15) := by ring
      _ ≤ 70 * n * (k + 15) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have h3 : 120 * (k + 15) ≤ 140 * (k + 15) := Nat.mul_le_mul_right _ (by omega)
  have h4 : 70 * (n + 2) * (k + 15) = 70 * n * (k + 15) + 140 * (k + 15) := by ring
  exact Nat.le_trans (Nat.add_le_add (Nat.le_trans h1 h2) h3) (le_of_eq h4.symm)

private lemma run_symProg_witLoop {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {p : SymbolicTermProg} (hwork : symWorkCells p k ≤ k) (hnh : p.numHid = h)
    (opsPos : ℕ) (hpos : opsPos < d) (x0 : List Bool) (hx0 : x0.length = p.numIn)
    (zHid : Fin h → Bool)
    (hz_eq : ∀ (j : ℕ) (hj : j < h),
      (readEndmarkedTape yAssign k (1 + j) == TapeSym.bit1) = zHid ⟨j, hj⟩) :
    let l := Nat.clog 2 (k + 2)
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let witState (m : ℕ) : SymTMState :=
      { flags := fun _ => false
        regs := Function.update (fun _ => 0) 0 (h - m)
        base := x0 ++ (List.ofFn zHid).take m
        lib := [] }
    ∀ m ≤ h,
      Simulates d k prog xData yAssign
        ⟨14 * microStride, 1 + opsPos, 1, 0,
          symTapeOfList k (flattenBlocks ((witState 0).toBlocks l true none none))⟩
        ⟨14 * microStride, 1 + opsPos, 1 + m, 0,
          symTapeOfList k (flattenBlocks ((witState m).toBlocks l true none none))⟩
        (m * (25 * k + 150)) := by
  intro l prog witState m
  have ⟨hl1, _, _⟩ := hl_pos_of_htot htot
  have hpow : k + 2 ≤ 2 ^ l := Nat.le_pow_clog (by decide) (k + 2)
  have hnh_le : h ≤ k := by
    have : 2 * p.numHid ≤ symWorkCells p k := by unfold symWorkCells; dsimp only; omega
    omega
  induction m with
  | zero => intro _; simp only [Nat.add_zero, Nat.zero_mul]; exact Simulates.refl _
  | succ m' ih =>
    intro hm'
    have hm_lt : m' < h := by omega
    have hih := ih (Nat.le_of_lt hm_lt)
    have hbase_m' : (witState m').base.length ≤ p.numIn + p.numHid := by
      simp [witState, hx0]; omega
    have hbase_m1 : (witState (m' + 1)).base.length ≤ p.numIn + p.numHid := by
      simp [witState, hx0]; omega
    have hk8_m' : blockStart ((witState m').toBlocks l true none none) 8 ≤ k :=
      blockStart_toBlocks_le_work hwork hbase_m' (by simp [witState]) true none none
        (by rw [toBlocks_length, if_pos rfl]; omega)
    have hk9_m1 : blockStart ((witState (m' + 1)).toBlocks l true none none) 9 ≤ k :=
      blockStart_toBlocks_le_work hwork hbase_m1 (by simp [witState]) true none none
        (by rw [toBlocks_length, if_pos rfl])
    have hk9_m' : blockStart ((witState m').toBlocks l true none none) 9 ≤ k :=
      blockStart_toBlocks_le_work hwork hbase_m' (by simp [witState]) true none none
        (by rw [toBlocks_length, if_pos rfl])
    have hnz : 0 < (witState m').regs 0 % 2 ^ l := by
      simp only [witState, Function.update_self]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hs14 := run_branchRegZero (k := k) (d := d) (h := h) (data := data) htot
      xData yAssign (opIdx := 14) (onZero := 18) (onNonZero := 15)
      (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) 0 rfl (dh := 1 + opsPos) hl1 (witState m')
      true none none hk8_m' (by omega) (1 + m') (by omega)
    dsimp only at hs14
    rw [if_neg (by dsimp only [l] at hnz; omega)] at hs14
    have hs15 := run_decReg (k := k) (d := d) (h := h) (data := data) htot
      xData yAssign (opIdx := 15) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) 0 rfl (dh := 1 + opsPos) hl1 (witState m')
      true none none hk8_m' hnz (by omega) (1 + m') (by omega)
    have hbit := hz_eq m' hm_lt
    have htake : (List.ofFn zHid).take (m' + 1) =
        (List.ofFn zHid).take m' ++ [zHid ⟨m', hm_lt⟩] := by
      have hm'l : m' < (List.ofFn zHid).length := by simp only [List.length_ofFn]; exact hm_lt
      rw [List.take_add_one, List.getElem?_eq_getElem hm'l, Option.toList_some, List.getElem_ofFn]
    have hreg : Function.update (witState m').regs 0 ((witState m').regs 0 - 1) =
        (witState (m' + 1)).regs := by
      funext j; fin_cases j <;> simp [witState, Function.update]; omega
    let stMid : SymTMState :=
      { witState m' with regs := Function.update (witState m').regs 0 ((witState m').regs 0 - 1) }
    have hnext_eq : { stMid with base := stMid.base ++
        [readEndmarkedTape yAssign k (1 + m') == TapeSym.bit1] } = witState (m' + 1) := by
      have hbase' : stMid.base ++ [readEndmarkedTape yAssign k (1 + m') == TapeSym.bit1] =
          (witState (m' + 1)).base := by
        simp only [stMid, witState, hbit, htake, List.append_assoc]
      exact symTMState_eq_iff _ _ rfl hreg hbase' rfl
    have hs16 := run_appendWitBitToBase (k := k) (d := d) (h := h) (data := data) htot
      xData yAssign (opIdx := 16) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) rfl (dh := 1 + opsPos) hl1 stMid
      rfl none (by omega) (wh := 1 + m') (by omega) (by rw [hnext_eq]; exact hk9_m1)
    dsimp only at hs16
    rw [hnext_eq] at hs16
    have hs17 := run_jump (k := k) (d := d) (h := h) (data := data) htot xData yAssign
      (opIdx := 17) (target := 14) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) rfl (1 + opsPos) (1 + (m' + 1)) 0 (by omega)
      (symTapeOfList k (flattenBlocks ((witState (m' + 1)).toBlocks l true none none)))
    have hstep : Simulates d k prog xData yAssign
        ⟨14 * microStride, 1 + opsPos, 1 + m', 0,
          symTapeOfList k (flattenBlocks ((witState m').toBlocks l true none none))⟩
        ⟨14 * microStride, 1 + opsPos, 1 + (m' + 1), 0,
          symTapeOfList k (flattenBlocks ((witState (m' + 1)).toBlocks l true none none))⟩
        (25 * k + 150) := (((hs14.trans hs15).trans hs16).trans hs17).mono (by
      have hbs8 : 6 + 7 * (2 * l + 1) ≤ k := by
        have h8 := blockStart_toBlocks_le8 l (witState m') true none none le_rfl
        simp only [if_neg (by decide : (8 : ℕ) ≠ 0)] at h8
        omega
      have h1l : l ≤ k := by omega
      have hml : (witState m').base.length ≤ k := by
        have : 2 * (p.numIn + p.numHid) ≤ symWorkCells p k := by
          unfold symWorkCells; dsimp only; omega
        omega
      have hb_r0 : blockStart ((witState m').toBlocks l true none none) (regBlock 0) ≤ k := by
        rw [show regBlock 0 = 7 by decide,
          blockStart_toBlocks_le8 l (witState m') true none none (by decide)]
        simp only [if_neg (by decide : (7 : ℕ) ≠ 0)]; omega
      have hb_mid8 : blockStart (stMid.toBlocks l true none none) 8 ≤ k := by
        rw [blockStart_toBlocks_le8 l stMid true none none le_rfl]
        simp only [if_neg (by decide : (8 : ℕ) ≠ 0)]; omega
      have hr0_le : regBlock 0 ≤ 7 := by decide
      have hmid_len : stMid.base.length = (witState m').base.length := rfl
      have hclog : Nat.clog 2 (k + 2) = l := rfl
      rw [hclog, hmid_len]
      omega)
    have hcomb := hih.trans hstep
    rw [← Nat.succ_mul] at hcomb
    exact hcomb

private lemma run_symProg_init_part2 {k : ℕ} {p : SymbolicTermProg}
    (xIn : Fin p.numIn → Bool) (hlen : symTotalLen p k ≤ k) (hwork : symWorkCells p k ≤ k)
    (mask : Fin (2 ^ p.numHid)) :
    let l := Nat.clog 2 (k + 2)
    let data := encodeSymData k p xIn
    let d := data.length
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d p.numHid data idx.val
    let xData : ℕ → Bool := fun j => data.getD j false
    let yAssign : ℕ → Bool := fun j => if j < p.numHid then mask.val.testBit j else false
    let zHid : Fin p.numHid → Bool := fun j => mask.val.testBit j.val
    let st11 : SymTMState :=
      ⟨fun _ => false, Function.update (fun _ => 0) 0 p.numHid, List.ofFn xIn, []⟩
    let stInit : SymTMState := ⟨fun _ => false, fun _ => 0, List.ofFn xIn ++ List.ofFn zHid, []⟩
    let opsPos := (l + 1) + l + (2 * p.numIn + 1) +
      (encodeTrie l p.trie).length + (encodeLib l p.lib).length
    Simulates d k prog xData yAssign
      ⟨14 * microStride, 1 + opsPos, 1, 0,
        symTapeOfList k (flattenBlocks (st11.toBlocks l true none none))⟩
      ⟨23 * microStride, 1 + opsPos, 1 + p.numHid, 0,
        symTapeOfList k (flattenBlocks (stInit.toBlocks l false none none))⟩
      (70 * (p.numHid + 2) * (k + 15)) := by
  intro l data d prog xData yAssign zHid st11 stInit opsPos
  have hd_len : d = symDataLen p k := encodeSymData_length k p xIn
  have htot : symHdrLen k + d ≤ k := by rw [hd_len]; exact hlen
  have ⟨hl1, hk48, hk6⟩ := hl_pos_of_htot htot
  have hpow : k + 2 ≤ 2 ^ l := Nat.le_pow_clog (by decide) (k + 2)
  have hnh_le : p.numHid ≤ k := by
    have : 2 * p.numHid ≤ symWorkCells p k := by unfold symWorkCells; dsimp only; omega
    omega
  have hl_d : l < d := by rw [hd_len]; unfold symDataLen; dsimp only; omega
  have hx_ones : ∀ j < l, xData j = true := fun j hj => symData_uL_one k p xIn hj
  have hx_zero : xData l = false := symData_uL_zero k p xIn
  have hx_xIn_pairs : ∀ (i : ℕ) (hi : i < p.numIn),
      xData ((l + 1 + l) + 2 * i) = true :=
    fun _ hi => (symData_xIn_pair k p xIn hi).1
  have hx_xIn_end : xData ((l + 1 + l) + 2 * p.numIn) = false := symData_xIn_end k p xIn
  set posT := (l + 1 + l) + (2 * p.numIn + 1)
  have hx_trie : ∀ j < p.trie.length * (2 * l + 2) + 1,
      xData (posT + j) = (encodeTrie l p.trie).getD j false :=
    fun _ hj => symData_trie k p xIn (by rw [encodeTrie_length]; exact hj)
  set posL := posT + (p.trie.length * (2 * l + 2) + 1)
  have hx_lib : ∀ j < 2 * p.lib.length + (p.lib.map (fun c => c.gates.length)).sum *
      (2 * l + 5) + 1, xData (posL + j) = (encodeLib l p.lib).getD j false := by
    intro j hj
    have h := symData_lib k p xIn (by rw [encodeLib_length]; exact hj)
    simpa [xData, posL, posT, l, encodeTrie_length] using h
  have hopsPos_lt : opsPos < d := by
    dsimp only [opsPos, l]
    rw [encodeTrie_length, encodeLib_length, hd_len]
    unfold symDataLen totalLibGates; dsimp only; omega
  have hz_proof : ∀ (j : ℕ) (hj : j < p.numHid),
      (readEndmarkedTape yAssign k (1 + j) == TapeSym.bit1) = zHid ⟨j, hj⟩ := by
    intro j hj
    rw [readEndmarkedTape_at (by omega)]
    simp [yAssign, hj, zHid]
    cases mask.val.testBit j <;> rfl
  have hwit_end := run_symProg_witLoop (h := p.numHid) (data := data) (p := p)
    htot xData yAssign hwork rfl opsPos hopsPos_lt (List.ofFn xIn) (by simp) zHid hz_proof
    p.numHid le_rfl
  have hw0_eq : SymTMState.mk (fun _ => false)
      (Function.update (fun _ => 0) 0 (p.numHid - 0))
      (List.ofFn xIn ++ (List.ofFn zHid).take 0) [] = st11 := by
    dsimp only [st11]; simp only [Nat.sub_zero, List.take_zero, List.append_nil]
  have hw_end_eq : SymTMState.mk (fun _ => false)
      (Function.update (fun _ => 0) 0 (p.numHid - p.numHid))
      (List.ofFn xIn ++ (List.ofFn zHid).take p.numHid) [] = stInit := by
    dsimp only [stInit]
    have hregs : Function.update (fun _ : Fin 7 => 0) 0 (p.numHid - p.numHid) =
        fun _ : Fin 7 => 0 := by funext j; fin_cases j <;> simp [Function.update]
    have hbase : List.ofFn xIn ++ (List.ofFn zHid).take p.numHid =
        List.ofFn xIn ++ List.ofFn zHid := by simp
    rw [hregs, hbase]
  dsimp only at hwit_end
  rw [hw0_eq, hw_end_eq] at hwit_end
  have hk_stInit : blockStart (stInit.toBlocks l true none none) 9 ≤ k :=
    blockStart_toBlocks_le_work hwork (by simp [stInit]) (by simp [stInit]) true none none
      (by rw [toBlocks_length, if_pos rfl])
  have hs14_end := run_branchRegZero (k := k) (d := d) (h := p.numHid) (data := data) htot
    xData yAssign (opIdx := 14) (onZero := 18) (onNonZero := 15)
    (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) 0 rfl (dh := 1 + opsPos) hl1 stInit true none none
    (le_trans (blockStart_mono (by decide : regBlock 0 + 1 ≤ 9)) hk_stInit)
    (by omega) (1 + p.numHid) (by omega)
  dsimp only at hs14_end
  rw [if_pos (by simp [stInit])] at hs14_end
  have hs18 := run_finishBaseTail (k := k) (d := d) (h := p.numHid) (data := data) htot xData
    yAssign (opIdx := 18) (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide)
    rfl (dh := 1 + opsPos) hl1 stInit none (by omega) (wh := 1 + p.numHid) (by omega) hk_stInit
  have hk_stInit_f : blockStart (stInit.toBlocks l false none none) 8 ≤ k :=
    blockStart_toBlocks_le_work hwork (by simp [stInit]) (by simp [stInit]) false none none
      (by rw [toBlocks_length, if_pos rfl]; decide)
  have hs19 := run_zeroReg (k := k) (d := d) (h := p.numHid) (data := data) htot xData yAssign
    (opIdx := 19) (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide)
    1 rfl (dh := 1 + opsPos) hl1 stInit false none none
    (le_trans (blockStart_mono (by decide : regBlock 1 + 1 ≤ 8)) hk_stInit_f)
    (by omega) (1 + p.numHid) (by omega)
  have hregs19 : Function.update (fun _ : Fin 7 => 0) 1 0 = fun _ : Fin 7 => 0 := by
    funext j; fin_cases j <;> simp [Function.update]
  have h19_eq : { stInit with regs := Function.update stInit.regs 1 0 } = stInit :=
    show { stInit with regs := Function.update (fun _ : Fin 7 => 0) 1 0 } = stInit from
      congrArg (fun r => { stInit with regs := r }) hregs19
  rw [h19_eq] at hs19
  have hs20 := run_rewindToTrie (k := k) (d := d) (h := p.numHid) (data := data) htot xData yAssign
    (opIdx := 20) (nIn := p.numIn) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) rfl hl1 stInit false none none
    (le_trans (blockStart_mono (by omega : 7 ≤ 8)) hk_stInit_f)
    (by rw [hd_len]; unfold symDataLen; dsimp only [l]; omega)
    hx_ones hx_zero
    (fun j hj => by
      rw [show 2 * Nat.clog 2 (k + 2) + 1 + 2 * j = l + 1 + l + 2 * j by dsimp only [l]; omega]
      exact hx_xIn_pairs j hj)
    (by
      rw [show 2 * Nat.clog 2 (k + 2) + 1 + 2 * p.numIn = l + 1 + l + 2 * p.numIn by
        dsimp only [l]; omega]
      exact hx_xIn_end)
    (dh := 1 + opsPos) (wh := 1 + p.numHid) (by omega) (by omega)
  have hposT_20 : 1 + (2 * l + 1 + (2 * p.numIn + 1)) = 1 + posT := by simp [posT]; omega
  rw [hposT_20] at hs20
  have hs21 := run_skipTrie (k := k) (d := d) (h := p.numHid) (data := data) htot xData yAssign
    (opIdx := 21) (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide)
    rfl hl1 stInit false none none
    (le_trans (blockStart_mono (by omega : 7 ≤ 8)) hk_stInit_f)
    p.trie (by rw [hd_len]; unfold symDataLen; dsimp only [posT, l]; omega) hx_trie
    (1 + p.numHid) (by omega)
  have hs22 := run_skipLib (k := k) (d := d) (h := p.numHid) (data := data) htot xData yAssign
    (opIdx := 22) (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide)
    rfl hl1 stInit false none none
    (le_trans (blockStart_mono (by omega : 7 ≤ 8)) hk_stInit_f)
    p.lib (by rw [hd_len]; unfold symDataLen; dsimp only [posL, posT, totalLibGates, l]; omega)
    hx_lib (1 + p.numHid) (by omega)
  have hops_22 : posL + (2 * p.lib.length +
      (p.lib.map (fun c => c.gates.length)).sum * (2 * l + 5) + 1) = opsPos := by
    simp only [opsPos, posL, posT, encodeTrie_length, encodeLib_length]
  rw [hops_22] at hs22
  have hchain := ((((hwit_end.trans hs14_end).trans hs18).trans hs19).trans
    ((hs20.trans hs21).trans hs22))
  refine hchain.mono ?_
  have hl_le : l ≤ k := by omega
  have h24 : 2 * p.numIn + 2 * p.numHid ≤ 2 * k := by
    have : 2 * (p.numIn + p.numHid) ≤ symWorkCells p k := by unfold symWorkCells; dsimp only; omega
    omega
  have hlib_k : 2 * p.lib.length + totalLibGates p * (4 * l + 7) ≤ 4 * k := by
    have hdl : 2 * p.lib.length + totalLibGates p * (2 * l + 5) ≤ d := by
      rw [hd_len]; unfold symDataLen totalLibGates; dsimp only [l]; omega
    have : totalLibGates p * (4 * l + 7) ≤ 2 * (totalLibGates p * (2 * l + 5)) := by
      have : 4 * l + 7 ≤ 2 * (2 * l + 5) := by omega
      exact Nat.le_trans (Nat.mul_le_mul_left _ this) (by ring_nf; omega)
    omega
  have htrie_k : p.trie.length * (4 * l + 4) ≤ 2 * k := by
    have hdt : p.trie.length * (2 * l + 2) ≤ d := by
      rw [hd_len]; unfold symDataLen; dsimp only [l]; omega
    calc p.trie.length * (4 * l + 4) = 2 * (p.trie.length * (2 * l + 2)) := by ring
      _ ≤ 2 * d := by omega
      _ ≤ 2 * k := by omega
  have hsum := symInit_bound_aux p.numHid k
  have h8_stInit : 6 + 7 * (2 * l + 1) ≤ k := by
    have h8 := blockStart_toBlocks_le8 l stInit false none none le_rfl
    simp only [if_neg (by decide : (8 : ℕ) ≠ 0)] at h8
    omega
  have hstInit_r0 : blockStart (stInit.toBlocks l true none none) (regBlock 0) ≤ k := by
    rw [show regBlock 0 = 7 by decide, blockStart_toBlocks_le8 l stInit true none none (by decide)]
    simp only [if_neg (by decide : (7 : ℕ) ≠ 0)]; omega
  have hstInit_8 : blockStart (stInit.toBlocks l true none none) 8 ≤ k := by
    rw [blockStart_toBlocks_le8 l stInit true none none le_rfl]
    simp only [if_neg (by decide : (8 : ℕ) ≠ 0)]; exact h8_stInit
  have hstInit_f_r1 : blockStart (stInit.toBlocks l false none none) (regBlock 1) ≤ k := by
    rw [show regBlock 1 = 1 by decide,
      blockStart_toBlocks_le8 l stInit false none none (by decide)]
    simp only [if_neg (by decide : (1 : ℕ) ≠ 0)]; omega
  have hstInit_f_6 : blockStart (stInit.toBlocks l false none none) 6 ≤ k := by
    rw [blockStart_toBlocks_le8 l stInit false none none (by omega)]
    simp only [if_neg (by decide : (6 : ℕ) ≠ 0)]; omega
  have hr0_le : regBlock 0 ≤ 7 := by decide
  have hr1_le : regBlock 1 ≤ 7 := by decide
  have hbase_len : stInit.base.length ≤ k := by
    dsimp only [stInit]; rw [List.length_append, List.length_ofFn, List.length_ofFn]; omega
  have hclog_eq : Nat.clog 2 (k + 2) = l := rfl
  have hlib_sum : (p.lib.map (fun c => c.gates.length)).sum * (4 * l + 7) ≤ 4 * k := by
    change totalLibGates p * (4 * l + 7) ≤ 4 * k; omega
  rw [hclog_eq]
  omega

lemma run_symProg_init {k : ℕ} {p : SymbolicTermProg}
    (xIn : Fin p.numIn → Bool) (hlen : symTotalLen p k ≤ k) (hwork : symWorkCells p k ≤ k)
    (mask : Fin (2 ^ p.numHid)) :
    let l := Nat.clog 2 (k + 2)
    let data := encodeSymData k p xIn
    let d := data.length
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d p.numHid data idx.val
    let xData : ℕ → Bool := fun j => data.getD j false
    let yAssign : ℕ → Bool := fun j => if j < p.numHid then mask.val.testBit j else false
    let zHid : Fin p.numHid → Bool := fun j => mask.val.testBit j.val
    let stInit : SymTMState := ⟨fun _ => false, fun _ => 0, List.ofFn xIn ++ List.ofFn zHid, []⟩
    let opsPos := (l + 1) + l + (2 * p.numIn + 1) +
      (encodeTrie l p.trie).length + (encodeLib l p.lib).length
    Simulates d k prog xData yAssign
      ⟨0, 0, 0, 0, fun _ => WorkSym.blank⟩
      ⟨23 * microStride, 1 + opsPos, 1 + p.numHid, 0,
        symTapeOfList k (flattenBlocks (stInit.toBlocks l false none none))⟩
      (100 * (p.numHid + 4) * (k + 15)) := by
  have hp1 := run_symProg_init_part1 xIn hlen hwork mask
  have hp2 := run_symProg_init_part2 xIn hlen hwork mask
  refine (hp1.trans hp2).mono ?_
  have h1 : 60 * (k + 15) + 70 * (p.numHid + 2) * (k + 15) ≤
      100 * (p.numHid + 4) * (k + 15) := by
    have ha : 60 * (k + 15) ≤ 260 * (k + 15) := Nat.mul_le_mul_right _ (by omega)
    have hb : 70 * (p.numHid + 2) * (k + 15) =
        70 * p.numHid * (k + 15) + 140 * (k + 15) := by ring
    have hc : 100 * (p.numHid + 4) * (k + 15) =
        100 * p.numHid * (k + 15) + 400 * (k + 15) := by ring
    have hd : 70 * p.numHid * (k + 15) ≤ 100 * p.numHid * (k + 15) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    omega
  exact h1

/-! ### Part 4F.2: Data Slice Helpers & `symProg` Bounds -/

def symPosT (l nIn : ℕ) : ℕ :=
  (l + 1) + l + (2 * nIn + 1)

def symPosL (l : ℕ) (p : SymbolicTermProg) : ℕ :=
  symPosT l p.numIn + (encodeTrie l p.trie).length

def symOpsPos (l : ℕ) (p : SymbolicTermProg) : ℕ :=
  symPosL l p + (encodeLib l p.lib).length

def symOpHeadLen (l : ℕ) : SymOp → ℕ
  | .repeatBlock _ _ _ _ => 2 * l + 3
  | .s1Repeat _ _ _ _ _ => 4 * l + 2

def symOpArgs : SymOp → List (ℕ × ℕ)
  | .repeatBlock _ _ _ args => args
  | .s1Repeat _ _ _ _ argSpecs => argSpecs

def symOpPos (l : ℕ) (p : SymbolicTermProg) (i : ℕ) : ℕ :=
  symOpsPos l p + prefixSumLen (symOpLen l) p.ops i

def symLibPos (l : ℕ) (lib : List TermCircuit) (idx : ℕ) : ℕ :=
  prefixSumLen (fun c : TermCircuit => (encodeLibCkt l c).length) lib idx

lemma symOpHeadLen_add_args (l : ℕ) (op : SymOp) :
    symOpHeadLen l op + ((symOpArgs op).length * (2 * l + 1) + 1) = symOpLen l op := by
  cases op <;> simp [symOpHeadLen, symOpArgs, symOpLen] <;> omega

lemma symOpLen_ge (l : ℕ) (op : SymOp) : 2 * l + 3 ≤ symOpLen l op := by
  cases op <;> simp [symOpLen] <;> omega

lemma symData_rewind_hyps (k : ℕ) (p : SymbolicTermProg) (xIn : Fin p.numIn → Bool) :
    let l := Nat.clog 2 (k + 2)
    let xData : ℕ → Bool := fun j => (encodeSymData k p xIn).getD j false
    (∀ j < l, xData j = true) ∧ xData l = false ∧
      (∀ j < p.numIn, xData (2 * l + 1 + 2 * j) = true) ∧
      xData (2 * l + 1 + 2 * p.numIn) = false := by
  refine ⟨fun j hj => symData_uL_one k p xIn hj, symData_uL_zero k p xIn,
    fun j hj => ?_, ?_⟩
  · simpa only [show Nat.clog 2 (k + 2) + 1 + Nat.clog 2 (k + 2) =
      2 * Nat.clog 2 (k + 2) + 1 by omega] using (symData_xIn_pair k p xIn hj).1
  · simpa only [show Nat.clog 2 (k + 2) + 1 + Nat.clog 2 (k + 2) =
      2 * Nat.clog 2 (k + 2) + 1 by omega] using symData_xIn_end k p xIn

lemma symData_trie_node (k : ℕ) (p : SymbolicTermProg) (xIn : Fin p.numIn → Bool)
    {nodeIdx j : ℕ} (hnd : nodeIdx < p.trie.length)
    (hj : j < 2 * Nat.clog 2 (k + 2) + 2) :
    let l := Nat.clog 2 (k + 2)
    (encodeSymData k p xIn).getD (symPosT l p.numIn + nodeIdx * (2 * l + 2) + j) false =
      (encodeTrieNode l (p.trie[nodeIdx]'hnd)).getD j false := by
  set l := Nat.clog 2 (k + 2)
  dsimp only
  have hlt_enc : nodeIdx * (2 * Nat.clog 2 (k + 2) + 2) + j <
      (encodeTrie (Nat.clog 2 (k + 2)) p.trie).length := by
    rw [encodeTrie_length]
    have hm : nodeIdx + 1 ≤ p.trie.length := hnd
    have hmul : (nodeIdx + 1) * (2 * Nat.clog 2 (k + 2) + 2) ≤
        p.trie.length * (2 * Nat.clog 2 (k + 2) + 2) := Nat.mul_le_mul_right _ hm
    have hsucc : (nodeIdx + 1) * (2 * Nat.clog 2 (k + 2) + 2) =
        nodeIdx * (2 * Nat.clog 2 (k + 2) + 2) + (2 * Nat.clog 2 (k + 2) + 2) :=
      Nat.succ_mul _ _
    omega
  rw [Nat.add_assoc, show symPosT (Nat.clog 2 (k + 2)) p.numIn =
      (Nat.clog 2 (k + 2) + 1 + Nat.clog 2 (k + 2)) + (2 * p.numIn + 1) by
    simp only [symPosT]]
  rw [symData_trie k p xIn hlt_enc]
  unfold encodeTrie
  have hflt : nodeIdx * (2 * Nat.clog 2 (k + 2) + 2) + j <
      (p.trie.flatMap (encodeTrieNode (Nat.clog 2 (k + 2)))).length := by
    rw [flatMap_fixed_length (encodeTrieNode (Nat.clog 2 (k + 2)))
      (2 * Nat.clog 2 (k + 2) + 2) (encodeTrieNode_length (Nat.clog 2 (k + 2)))]
    have hm : nodeIdx + 1 ≤ p.trie.length := hnd
    have hmul : (nodeIdx + 1) * (2 * Nat.clog 2 (k + 2) + 2) ≤
        p.trie.length * (2 * Nat.clog 2 (k + 2) + 2) := Nat.mul_le_mul_right _ hm
    have hsucc : (nodeIdx + 1) * (2 * Nat.clog 2 (k + 2) + 2) =
        nodeIdx * (2 * Nat.clog 2 (k + 2) + 2) + (2 * Nat.clog 2 (k + 2) + 2) :=
      Nat.succ_mul _ _
    omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hflt, ← List.getD_eq_getElem?_getD]
  exact flatMap_fixed_getD (encodeTrieNode (Nat.clog 2 (k + 2)))
    (2 * Nat.clog 2 (k + 2) + 2) (encodeTrieNode_length (Nat.clog 2 (k + 2))) p.trie hnd hj

lemma symData_lib_ckt (k : ℕ) (p : SymbolicTermProg) (xIn : Fin p.numIn → Bool)
    {cktIdx j : ℕ} (hc : cktIdx < p.lib.length)
    (hj : j < (encodeLibCkt (Nat.clog 2 (k + 2)) (p.lib[cktIdx]'hc)).length) :
    let l := Nat.clog 2 (k + 2)
    (encodeSymData k p xIn).getD (symPosL l p + symLibPos l p.lib cktIdx + j) false =
      (encodeLibCkt l (p.lib[cktIdx]'hc)).getD j false := by
  dsimp only
  have hlt_flat : symLibPos (Nat.clog 2 (k + 2)) p.lib cktIdx + j <
      (p.lib.flatMap (encodeLibCkt (Nat.clog 2 (k + 2)))).length := by
    rw [flatMap_var_length (encodeLibCkt (Nat.clog 2 (k + 2)))
      (fun c => (encodeLibCkt (Nat.clog 2 (k + 2)) c).length) (fun _ => rfl)]
    have hsucc : symLibPos (Nat.clog 2 (k + 2)) p.lib (cktIdx + 1) =
        symLibPos (Nat.clog 2 (k + 2)) p.lib cktIdx +
          (encodeLibCkt (Nat.clog 2 (k + 2)) (p.lib[cktIdx]'hc)).length :=
      prefixSumLen_succ (fun c => (encodeLibCkt (Nat.clog 2 (k + 2)) c).length) p.lib hc
    have htot := prefixSumLen_le_total
      (fun c => (encodeLibCkt (Nat.clog 2 (k + 2)) c).length) p.lib (cktIdx + 1)
    change symLibPos (Nat.clog 2 (k + 2)) p.lib (cktIdx + 1) ≤ _ at htot
    rw [hsucc] at htot
    omega
  have hlt_lib : symLibPos (Nat.clog 2 (k + 2)) p.lib cktIdx + j <
      (encodeLib (Nat.clog 2 (k + 2)) p.lib).length := by
    unfold encodeLib; rw [List.length_append, List.length_singleton]; omega
  rw [Nat.add_assoc, show symPosL (Nat.clog 2 (k + 2)) p =
      (Nat.clog 2 (k + 2) + 1 + Nat.clog 2 (k + 2)) + (2 * p.numIn + 1) +
        (encodeTrie (Nat.clog 2 (k + 2)) p.trie).length by simp only [symPosL, symPosT]]
  rw [symData_lib k p xIn hlt_lib]
  unfold encodeLib
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt_flat, ← List.getD_eq_getElem?_getD]
  exact flatMap_var_getD (encodeLibCkt (Nat.clog 2 (k + 2)))
    (fun c => (encodeLibCkt (Nat.clog 2 (k + 2)) c).length) (fun _ => rfl) p.lib hc hj

lemma symData_lib_gate (k : ℕ) (p : SymbolicTermProg) (xIn : Fin p.numIn → Bool)
    {cktIdx gi j : ℕ} (hc : cktIdx < p.lib.length)
    (hgi : gi < (p.lib[cktIdx]'hc).gates.length)
    (hj : j < 2 * Nat.clog 2 (k + 2) + 5) :
    let l := Nat.clog 2 (k + 2)
    let c := p.lib[cktIdx]'hc
    (encodeSymData k p xIn).getD
      (symPosL l p + symLibPos l p.lib cktIdx + 1 + gi * (2 * l + 5) + j) false =
      (encodeLibGate l (c.gates[gi]'hgi)).getD j false := by
  dsimp only
  have hlt_flat : gi * (2 * Nat.clog 2 (k + 2) + 5) + j <
      ((p.lib[cktIdx]'hc).gates.flatMap (encodeLibGate (Nat.clog 2 (k + 2)))).length := by
    rw [flatMap_fixed_length (encodeLibGate (Nat.clog 2 (k + 2)))
      (2 * Nat.clog 2 (k + 2) + 5) (encodeLibGate_length (Nat.clog 2 (k + 2)))]
    have hm : gi + 1 ≤ (p.lib[cktIdx]'hc).gates.length := hgi
    have hmul : (gi + 1) * (2 * Nat.clog 2 (k + 2) + 5) ≤
        (p.lib[cktIdx]'hc).gates.length * (2 * Nat.clog 2 (k + 2) + 5) :=
      Nat.mul_le_mul_right _ hm
    have hsucc : (gi + 1) * (2 * Nat.clog 2 (k + 2) + 5) =
        gi * (2 * Nat.clog 2 (k + 2) + 5) + (2 * Nat.clog 2 (k + 2) + 5) := Nat.succ_mul _ _
    omega
  have hlt_ckt : 1 + gi * (2 * Nat.clog 2 (k + 2) + 5) + j <
      (encodeLibCkt (Nat.clog 2 (k + 2)) (p.lib[cktIdx]'hc)).length := by
    rw [encodeLibCkt_length]
    have hm : gi + 1 ≤ (p.lib[cktIdx]'hc).gates.length := hgi
    have hmul : (gi + 1) * (2 * Nat.clog 2 (k + 2) + 5) ≤
        (p.lib[cktIdx]'hc).gates.length * (2 * Nat.clog 2 (k + 2) + 5) :=
      Nat.mul_le_mul_right _ hm
    have hsucc : (gi + 1) * (2 * Nat.clog 2 (k + 2) + 5) =
        gi * (2 * Nat.clog 2 (k + 2) + 5) + (2 * Nat.clog 2 (k + 2) + 5) := Nat.succ_mul _ _
    omega
  rw [show symPosL (Nat.clog 2 (k + 2)) p + symLibPos (Nat.clog 2 (k + 2)) p.lib cktIdx + 1 +
      gi * (2 * Nat.clog 2 (k + 2) + 5) + j =
    symPosL (Nat.clog 2 (k + 2)) p + symLibPos (Nat.clog 2 (k + 2)) p.lib cktIdx +
      (1 + (gi * (2 * Nat.clog 2 (k + 2) + 5) + j)) by omega]
  rw [symData_lib_ckt k p xIn hc (by omega)]
  unfold encodeLibCkt
  rw [List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp), List.length_singleton, Nat.add_sub_cancel_left,
    List.getElem?_append_left hlt_flat, ← List.getD_eq_getElem?_getD]
  exact flatMap_fixed_getD (encodeLibGate (Nat.clog 2 (k + 2)))
    (2 * Nat.clog 2 (k + 2) + 5) (encodeLibGate_length (Nat.clog 2 (k + 2)))
    (p.lib[cktIdx]'hc).gates hgi hj

lemma symData_lib_gate_end (k : ℕ) (p : SymbolicTermProg) (xIn : Fin p.numIn → Bool)
    {cktIdx : ℕ} (hc : cktIdx < p.lib.length) :
    let l := Nat.clog 2 (k + 2)
    let c := p.lib[cktIdx]'hc
    (encodeSymData k p xIn).getD
      (symPosL l p + symLibPos l p.lib cktIdx + 1 + c.gates.length * (2 * l + 5)) false =
      false := by
  dsimp only
  have hlt_ckt : 1 + (p.lib[cktIdx]'hc).gates.length * (2 * Nat.clog 2 (k + 2) + 5) <
      (encodeLibCkt (Nat.clog 2 (k + 2)) (p.lib[cktIdx]'hc)).length := by
    rw [encodeLibCkt_length]; omega
  rw [show symPosL (Nat.clog 2 (k + 2)) p + symLibPos (Nat.clog 2 (k + 2)) p.lib cktIdx + 1 +
      (p.lib[cktIdx]'hc).gates.length * (2 * Nat.clog 2 (k + 2) + 5) =
    symPosL (Nat.clog 2 (k + 2)) p + symLibPos (Nat.clog 2 (k + 2)) p.lib cktIdx +
      (1 + (p.lib[cktIdx]'hc).gates.length * (2 * Nat.clog 2 (k + 2) + 5)) by omega]
  rw [symData_lib_ckt k p xIn hc hlt_ckt]
  unfold encodeLibCkt
  have hflat : ((p.lib[cktIdx]'hc).gates.flatMap (encodeLibGate (Nat.clog 2 (k + 2)))).length =
      (p.lib[cktIdx]'hc).gates.length * (2 * Nat.clog 2 (k + 2) + 5) :=
    flatMap_fixed_length (encodeLibGate (Nat.clog 2 (k + 2)))
      (2 * Nat.clog 2 (k + 2) + 5) (encodeLibGate_length (Nat.clog 2 (k + 2)))
      (p.lib[cktIdx]'hc).gates
  rw [List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp), List.length_singleton, Nat.add_sub_cancel_left,
    List.getElem?_append_right (by omega), hflat, Nat.sub_self]
  rfl

lemma symData_ops_op (k : ℕ) (p : SymbolicTermProg) (xIn : Fin p.numIn → Bool)
    {i j : ℕ} (hi : i < p.ops.length) (hj : j < symOpLen (Nat.clog 2 (k + 2)) (p.ops[i]'hi)) :
    let l := Nat.clog 2 (k + 2)
    (encodeSymData k p xIn).getD (symOpPos l p i + j) false =
      (encodeSymOp l (p.ops[i]'hi)).getD j false := by
  dsimp only
  have hlt_flat : prefixSumLen (symOpLen (Nat.clog 2 (k + 2))) p.ops i + j <
      (p.ops.flatMap (encodeSymOp (Nat.clog 2 (k + 2)))).length := by
    rw [flatMap_var_length (encodeSymOp (Nat.clog 2 (k + 2)))
      (symOpLen (Nat.clog 2 (k + 2))) (encodeSymOp_length (Nat.clog 2 (k + 2)))]
    have hsucc := prefixSumLen_succ (symOpLen (Nat.clog 2 (k + 2))) p.ops hi
    have htot := prefixSumLen_le_total (symOpLen (Nat.clog 2 (k + 2))) p.ops (i + 1)
    omega
  have hlt_ops : prefixSumLen (symOpLen (Nat.clog 2 (k + 2))) p.ops i + j <
      (encodeSymOps (Nat.clog 2 (k + 2)) p.ops).length := by
    unfold encodeSymOps; rw [List.length_append, List.length_singleton]; omega
  rw [show symOpPos (Nat.clog 2 (k + 2)) p i + j = symOpsPos (Nat.clog 2 (k + 2)) p +
      (prefixSumLen (symOpLen (Nat.clog 2 (k + 2))) p.ops i + j) by
    simp only [symOpPos, Nat.add_assoc]]
  rw [show symOpsPos (Nat.clog 2 (k + 2)) p =
      (Nat.clog 2 (k + 2) + 1 + Nat.clog 2 (k + 2)) + (2 * p.numIn + 1) +
        (encodeTrie (Nat.clog 2 (k + 2)) p.trie).length +
        (encodeLib (Nat.clog 2 (k + 2)) p.lib).length by
    simp only [symOpsPos, symPosL, symPosT]]
  rw [symData_ops k p xIn hlt_ops]
  unfold encodeSymOps
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt_flat, ← List.getD_eq_getElem?_getD]
  exact flatMap_var_getD (encodeSymOp (Nat.clog 2 (k + 2)))
    (symOpLen (Nat.clog 2 (k + 2))) (encodeSymOp_length (Nat.clog 2 (k + 2))) p.ops hi hj

lemma symData_ops_end (k : ℕ) (p : SymbolicTermProg) (xIn : Fin p.numIn → Bool) :
    let l := Nat.clog 2 (k + 2)
    (encodeSymData k p xIn).getD (symOpPos l p p.ops.length) false = false := by
  dsimp only
  have hflat : (p.ops.flatMap (encodeSymOp (Nat.clog 2 (k + 2)))).length =
      prefixSumLen (symOpLen (Nat.clog 2 (k + 2))) p.ops p.ops.length := by
    rw [flatMap_var_length (encodeSymOp (Nat.clog 2 (k + 2)))
      (symOpLen (Nat.clog 2 (k + 2))) (encodeSymOp_length (Nat.clog 2 (k + 2))),
      prefixSumLen_eq_total]
  have hlt_ops : prefixSumLen (symOpLen (Nat.clog 2 (k + 2))) p.ops p.ops.length <
      (encodeSymOps (Nat.clog 2 (k + 2)) p.ops).length := by
    unfold encodeSymOps
    rw [List.length_append, List.length_singleton, hflat]
    omega
  rw [show symOpPos (Nat.clog 2 (k + 2)) p p.ops.length = symOpsPos (Nat.clog 2 (k + 2)) p +
    prefixSumLen (symOpLen (Nat.clog 2 (k + 2))) p.ops p.ops.length by rfl]
  rw [show symOpsPos (Nat.clog 2 (k + 2)) p =
      (Nat.clog 2 (k + 2) + 1 + Nat.clog 2 (k + 2)) + (2 * p.numIn + 1) +
        (encodeTrie (Nat.clog 2 (k + 2)) p.trie).length +
        (encodeLib (Nat.clog 2 (k + 2)) p.lib).length by
    simp only [symOpsPos, symPosL, symPosT]]
  rw [symData_ops k p xIn hlt_ops]
  unfold encodeSymOps
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hflat.le, hflat, Nat.sub_self]
  rfl

lemma symData_op_arg_bit (k : ℕ) (p : SymbolicTermProg) (xIn : Fin p.numIn → Bool)
    {i aj j : ℕ} (hi : i < p.ops.length)
    (haj : aj < (symOpArgs (p.ops[i]'hi)).length)
    (hj : j < 2 * Nat.clog 2 (k + 2) + 1) :
    let l := Nat.clog 2 (k + 2)
    let op := p.ops[i]'hi
    (encodeSymData k p xIn).getD
      (symOpPos l p i + symOpHeadLen l op + aj * (2 * l + 1) + j) false =
      (encodeArg l ((symOpArgs op)[aj]'haj)).getD j false := by
  dsimp only
  generalize h_op : p.ops[i]'hi = op at haj ⊢
  set l := Nat.clog 2 (k + 2)
  have hlt_op : symOpHeadLen l op + (aj * (2 * l + 1) + j) < symOpLen l op := by
    rw [← symOpHeadLen_add_args]
    have hm : aj + 1 ≤ (symOpArgs op).length := haj
    have hmul : (aj + 1) * (2 * l + 1) ≤ (symOpArgs op).length * (2 * l + 1) :=
      Nat.mul_le_mul_right _ hm
    have hsucc : (aj + 1) * (2 * l + 1) = aj * (2 * l + 1) + (2 * l + 1) := Nat.succ_mul _ _
    dsimp only [l] at hm hmul hsucc ⊢
    omega
  rw [show symOpPos l p i + symOpHeadLen l op + aj * (2 * l + 1) + j =
    symOpPos l p i + (symOpHeadLen l op + (aj * (2 * l + 1) + j)) by omega]
  rw [symData_ops_op k p xIn hi (by simpa only [l, h_op] using hlt_op), h_op]
  change (encodeSymOp l op).getD (symOpHeadLen l op + (aj * (2 * l + 1) + j)) false = _
  have hflt : aj * (2 * l + 1) + j < ((symOpArgs op).flatMap (encodeArg l)).length := by
    rw [flatMap_fixed_length (encodeArg l) (2 * l + 1) (encodeArg_length l)]
    have hm : aj + 1 ≤ (symOpArgs op).length := haj
    have hmul : (aj + 1) * (2 * l + 1) ≤ (symOpArgs op).length * (2 * l + 1) :=
      Nat.mul_le_mul_right _ hm
    have hsucc : (aj + 1) * (2 * l + 1) = aj * (2 * l + 1) + (2 * l + 1) := Nat.succ_mul _ _
    dsimp only [l] at hm hmul hsucc ⊢
    omega
  cases op with
  | repeatBlock count isXor cktIdx args =>
    have hhead : ([true, false] ++ encodeBitsBE l count ++ [isXor] ++
        encodeBitsBE l cktIdx).length =
        symOpHeadLen l (.repeatBlock count isXor cktIdx args) := by
      simp [symOpHeadLen, encodeBitsBE_length]; omega
    have hsplit : encodeSymOp l (.repeatBlock count isXor cktIdx args) =
        ([true, false] ++ encodeBitsBE l count ++ [isXor] ++ encodeBitsBE l cktIdx) ++
          encodeArgs l args := by
      unfold encodeSymOp encodeArgs; simp only [List.append_assoc]
    rw [hsplit, list_getD_append_right_eq (by rw [hhead]; exact Nat.le_add_right _ _),
      hhead, Nat.add_sub_cancel_left]
    unfold encodeArgs
    dsimp only [symOpArgs] at hflt ⊢
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hflt, ← List.getD_eq_getElem?_getD]
    exact flatMap_fixed_getD (encodeArg l) (2 * l + 1) (encodeArg_length l) args haj hj
  | s1Repeat trieRoot selOff selLen qRep argSpecs =>
    have hhead : ([true, true] ++ encodeBitsBE l trieRoot ++ encodeBitsBE l selOff ++
        encodeBitsBE l selLen ++ encodeBitsBE l qRep).length =
        symOpHeadLen l (.s1Repeat trieRoot selOff selLen qRep argSpecs) := by
      simp [symOpHeadLen, encodeBitsBE_length]; omega
    have hsplit : encodeSymOp l (.s1Repeat trieRoot selOff selLen qRep argSpecs) =
        ([true, true] ++ encodeBitsBE l trieRoot ++ encodeBitsBE l selOff ++
          encodeBitsBE l selLen ++ encodeBitsBE l qRep) ++ encodeArgs l argSpecs := by
      unfold encodeSymOp encodeArgs; simp only [List.append_assoc]
    rw [hsplit, list_getD_append_right_eq (by rw [hhead]; exact Nat.le_add_right _ _),
      hhead, Nat.add_sub_cancel_left]
    unfold encodeArgs
    dsimp only [symOpArgs] at hflt ⊢
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hflt, ← List.getD_eq_getElem?_getD]
    exact flatMap_fixed_getD (encodeArg l) (2 * l + 1) (encodeArg_length l) argSpecs haj hj

lemma symData_op_arg_end (k : ℕ) (p : SymbolicTermProg) (xIn : Fin p.numIn → Bool)
    {i : ℕ} (hi : i < p.ops.length) :
    let l := Nat.clog 2 (k + 2)
    let op := p.ops[i]'hi
    (encodeSymData k p xIn).getD
      (symOpPos l p i + symOpHeadLen l op + (symOpArgs op).length * (2 * l + 1)) false =
      false := by
  dsimp only
  generalize h_op : p.ops[i]'hi = op
  set l := Nat.clog 2 (k + 2)
  have hlt_op : symOpHeadLen l op + (symOpArgs op).length * (2 * l + 1) < symOpLen l op := by
    rw [← symOpHeadLen_add_args]; omega
  rw [show symOpPos l p i + symOpHeadLen l op + (symOpArgs op).length * (2 * l + 1) =
    symOpPos l p i + (symOpHeadLen l op + (symOpArgs op).length * (2 * l + 1)) by omega]
  rw [symData_ops_op k p xIn hi (by simpa only [l, h_op] using hlt_op), h_op]
  change (encodeSymOp l op).getD (symOpHeadLen l op + (symOpArgs op).length * (2 * l + 1)) false =
    false
  have hflt : ((symOpArgs op).flatMap (encodeArg l)).length =
      (symOpArgs op).length * (2 * l + 1) :=
    flatMap_fixed_length (encodeArg l) (2 * l + 1) (encodeArg_length l) (symOpArgs op)
  cases op with
  | repeatBlock count isXor cktIdx args =>
    have hhead : ([true, false] ++ encodeBitsBE l count ++ [isXor] ++
        encodeBitsBE l cktIdx).length =
        symOpHeadLen l (.repeatBlock count isXor cktIdx args) := by
      simp [symOpHeadLen, encodeBitsBE_length]; omega
    have hsplit : encodeSymOp l (.repeatBlock count isXor cktIdx args) =
        ([true, false] ++ encodeBitsBE l count ++ [isXor] ++ encodeBitsBE l cktIdx) ++
          encodeArgs l args := by
      unfold encodeSymOp encodeArgs; simp only [List.append_assoc]
    rw [hsplit, list_getD_append_right_eq (by rw [hhead]; exact Nat.le_add_right _ _),
      hhead, Nat.add_sub_cancel_left]
    unfold encodeArgs
    dsimp only [symOpArgs] at hflt ⊢
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hflt]), hflt, Nat.sub_self]
    rfl
  | s1Repeat trieRoot selOff selLen qRep argSpecs =>
    have hhead : ([true, true] ++ encodeBitsBE l trieRoot ++ encodeBitsBE l selOff ++
        encodeBitsBE l selLen ++ encodeBitsBE l qRep).length =
        symOpHeadLen l (.s1Repeat trieRoot selOff selLen qRep argSpecs) := by
      simp [symOpHeadLen, encodeBitsBE_length]; omega
    have hsplit : encodeSymOp l (.s1Repeat trieRoot selOff selLen qRep argSpecs) =
        ([true, true] ++ encodeBitsBE l trieRoot ++ encodeBitsBE l selOff ++
          encodeBitsBE l selLen ++ encodeBitsBE l qRep) ++ encodeArgs l argSpecs := by
      unfold encodeSymOp encodeArgs; simp only [List.append_assoc]
    rw [hsplit, list_getD_append_right_eq (by rw [hhead]; exact Nat.le_add_right _ _),
      hhead, Nat.add_sub_cancel_left]
    unfold encodeArgs
    dsimp only [symOpArgs] at hflt ⊢
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hflt]), hflt, Nat.sub_self]
    rfl

lemma symOpPos_le_d {k : ℕ} {p : SymbolicTermProg} {xIn : Fin p.numIn → Bool}
    (i : ℕ) :
    symOpPos (Nat.clog 2 (k + 2)) p i + 1 ≤ (encodeSymData k p xIn).length := by
  rw [encodeSymData_length]
  have hps := prefixSumLen_le_total (symOpLen (Nat.clog 2 (k + 2))) p.ops i
  unfold symOpPos symOpsPos symPosL symPosT symDataLen totalLibGates
  rw [encodeTrie_length, encodeLib_length]
  dsimp only
  omega

lemma symOpPos_succ {l : ℕ} {p : SymbolicTermProg} {i : ℕ} (hi : i < p.ops.length) :
    symOpPos l p (i + 1) = symOpPos l p i + symOpLen l (p.ops[i]'hi) := by
  simp only [symOpPos, prefixSumLen_succ (symOpLen l) p.ops hi, Nat.add_assoc]

lemma symLibPos_le_libLen {l : ℕ} {lib : List TermCircuit} {cktIdx : ℕ}
    (hc : cktIdx < lib.length) :
    symLibPos l lib cktIdx + (encodeLibCkt l (lib[cktIdx]'hc)).length ≤
      (encodeLib l lib).length := by
  let lenFn : TermCircuit → ℕ := fun c => (encodeLibCkt l c).length
  have hsucc : symLibPos l lib (cktIdx + 1) =
      symLibPos l lib cktIdx + (encodeLibCkt l (lib[cktIdx]'hc)).length :=
    prefixSumLen_succ lenFn lib hc
  have htot := prefixSumLen_le_total lenFn lib (cktIdx + 1)
  have hflat : (lib.map lenFn).sum ≤ (encodeLib l lib).length := by
    rw [← flatMap_var_length (encodeLibCkt l) lenFn (fun _ => rfl) lib]
    unfold encodeLib; rw [List.length_append, List.length_singleton]; omega
  change symLibPos l lib (cktIdx + 1) ≤ (lib.map lenFn).sum at htot
  omega

lemma symLibPos_succ {l : ℕ} {lib : List TermCircuit} {cktIdx : ℕ}
    (hc : cktIdx < lib.length) :
    symLibPos l lib (cktIdx + 1) =
      symLibPos l lib cktIdx + ((lib[cktIdx]'hc).gates.length * (2 * l + 5) + 2) := by
  unfold symLibPos
  rw [prefixSumLen_succ _ lib hc, encodeLibCkt_length]

lemma sym_clog_pos_of_tot {k : ℕ} {p : SymbolicTermProg}
    (hlen : symTotalLen p k ≤ k) : 1 ≤ Nat.clog 2 (k + 2) := by
  have hk_pos : 0 < k := by
    have hv : 0 < vSymTM := by unfold vSymTM; rw [symProgLen_eq]; unfold microStride; decide
    have h1 : vSymTM ≤ symHdrLen k := by
      unfold symHdrLen; dsimp only
      have := Nat.le_mul_of_pos_right (48 * vSymTM) (by omega : 0 < 8 + Nat.clog 2 (k + 2))
      omega
    have h2 : symHdrLen k ≤ symTotalLen p k := by unfold symTotalLen; omega
    omega
  exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.clog_pos (by decide) (by omega))

lemma sym_opsLen_le_d {k : ℕ} {p : SymbolicTermProg} (hlen : symTotalLen p k ≤ k) :
    p.ops.length ≤ k := by
  have hd_le : symDataLen p k ≤ k := by unfold symTotalLen at hlen; omega
  have hsum_le : p.ops.length ≤ (p.ops.map (symOpLen (Nat.clog 2 (k + 2)))).sum := by
    induction p.ops with
    | nil => simp
    | cons o os ih =>
      have := symOpLen_ge (Nat.clog 2 (k + 2)) o
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
  unfold symDataLen at hd_le
  dsimp only at hd_le
  omega

lemma sym_trieLen_le_d {k : ℕ} {p : SymbolicTermProg} (hlen : symTotalLen p k ≤ k) :
    p.trie.length * (2 * Nat.clog 2 (k + 2) + 2) ≤ k ∧ p.trie.length ≤ k := by
  have hd_le : symDataLen p k ≤ k := by unfold symTotalLen at hlen; omega
  unfold symDataLen at hd_le
  dsimp only at hd_le
  have hmul : p.trie.length ≤ p.trie.length * (2 * Nat.clog 2 (k + 2) + 2) :=
    Nat.le_mul_of_pos_right _ (by omega)
  omega

lemma sym_libLen_le_d {k : ℕ} {p : SymbolicTermProg} (hlen : symTotalLen p k ≤ k) :
    2 * p.lib.length + totalLibGates p * (2 * Nat.clog 2 (k + 2) + 5) ≤ k ∧
      p.lib.length ≤ k := by
  have hd_le : symDataLen p k ≤ k := by unfold symTotalLen at hlen; omega
  unfold symDataLen at hd_le
  dsimp only at hd_le
  omega

lemma sym_numInHid_lt_pow {k : ℕ} {p : SymbolicTermProg}
    (hwork : symWorkCells p k ≤ k) :
    p.numIn + p.numHid < k ∧ k < 2 ^ Nat.clog 2 (k + 2) := by
  have h1 : 2 * (p.numIn + p.numHid + 1) ≤ symWorkCells p k := by
    unfold symWorkCells; dsimp only; omega
  have hpow := Nat.le_pow_clog (by decide : 1 < 2) (k + 2)
  omega

/-! ### Part 4F.3: Reusable Micro-Loop Lemmas & `lblSeekOps` (`128..166`) -/

lemma run_advanceBaseMarkLoop {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opB opDone opDec opAdv opJmp : ℕ}
    (hopB : opB < symProgLen) (hopDone : opDone < symProgLen) (hopDec : opDec < symProgLen)
    (hopAdv : opAdv < symProgLen) (hopJmp : opJmp < symProgLen)
    (hB : symProg.getD opB .haltReject = .branchRegZero 0 opDone opDec)
    (hDec : symProg.getD opDec .haltReject = .decReg 0)
    (hAdv : symProg.getD opAdv .haltReject = .advanceBaseMark)
    (hJmp : symProg.getD opJmp .haltReject = .jump opB)
    (hDec1 : opDec + 1 = opAdv) (hAdv1 : opAdv + 1 = opJmp)
    {l dh wh rem m0 : ℕ} (hl1 : 1 ≤ l) (hpow : rem < 2 ^ l) (hdh : dh ≤ d)
    (hwh : wh ≤ k + 1) (st : SymTMState) (hr0 : st.regs 0 = rem)
    (hm_end : m0 + rem ≤ st.base.length) (lm : Option ℕ)
    (hk9 : ∀ m, m ≤ m0 + rem → blockStart (st.toBlocks l false (some m) lm) 9 ≤ k)
    (hk_end : blockStart ({ st with regs := Function.update st.regs 0 0 }.toBlocks l false
      (some (m0 + rem)) lm) (regBlock 0 + 1) ≤ k) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let st' : SymTMState := { st with regs := Function.update st.regs 0 0 }
    Simulates d k prog xData yAssign
      ⟨opB * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (st.toBlocks l false (some m0) lm))⟩
      ⟨opDone * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (st'.toBlocks l false (some (m0 + rem)) lm))⟩
      ((rem + 1) * (24 * k + 120)) := by
  induction rem generalizing m0 st with
  | zero =>
    have hst_eq : ({ st with regs := Function.update st.regs 0 0 } : SymTMState) = st :=
      symTMState_eq_iff _ _ rfl (by simp [Function.update_eq_self_iff, hr0]) rfl rfl
    have hk_end_st : blockStart (st.toBlocks l false (some m0) lm) (regBlock 0 + 1) ≤ k := by
      rw [Nat.add_zero, Function.update_eq_self_iff.mpr hr0.symm] at hk_end
      exact hk_end
    have h8k : blockStart (st.toBlocks l false (some m0) lm) 8 ≤ k := by
      simpa [show regBlock 0 + 1 = 8 by decide] using hk_end_st
    have hbr := run_branchRegZero (k := k) (d := d) (h := h) (data := data) htot xData yAssign
      hopB hopDone hopDec 0 hB (dh := dh) hl1 st false (some m0) lm hk_end_st (by omega) wh hwh
    dsimp only at hbr ⊢
    rw [hr0, Nat.zero_mod, if_pos rfl] at hbr
    rw [hst_eq, Nat.add_zero]
    refine hbr.mono ?_
    have hr0_eq : regBlock 0 = 7 := by decide
    have h7k : blockStart (st.toBlocks l false (some m0) lm) 7 ≤ k :=
      le_trans (blockStart_mono (by decide)) h8k
    have hpow_l : l ≤ k := by
      have h8 := blockStart_toBlocks_le8 l st false (some m0) lm (by decide : 8 ≤ 8)
      simp only [if_neg (by decide : (8 : ℕ) ≠ 0)] at h8
      omega
    rw [hr0_eq]
    omega
  | succ rem' ih =>
    have hst_r0 : blockStart (st.toBlocks l false (some m0) lm) (regBlock 0 + 1) ≤ k := by
      have h_eq : blockStart (st.toBlocks l false (some m0) lm) (regBlock 0 + 1) =
          blockStart ({ st with regs := Function.update st.regs 0 0 }.toBlocks l false
            (some (m0 + (rem' + 1))) lm) (regBlock 0 + 1) := by
        rw [show regBlock 0 + 1 = 8 by decide,
          blockStart_toBlocks_le8 l _ false _ _ (by decide),
          blockStart_toBlocks_le8 l _ false _ _ (by decide)]
      rw [h_eq]; exact hk_end
    have hbr := run_branchRegZero (k := k) (d := d) (h := h) (data := data) htot xData yAssign
      hopB hopDone hopDec 0 hB (dh := dh) hl1 st false (some m0) lm hst_r0 (by omega) wh hwh
    have hr0_mod : st.regs 0 % 2 ^ l = rem' + 1 := by rw [hr0]; exact Nat.mod_eq_of_lt hpow
    dsimp only at hbr
    rw [if_neg (by omega)] at hbr
    have hdec := run_decReg (k := k) (d := d) (h := h) (data := data) htot xData yAssign
      hopDec (by rw [hDec1]; exact hopAdv) 0 hDec (dh := dh) hl1 st false (some m0) lm hst_r0
      (by rw [hr0_mod]; omega) (by omega) wh hwh
    rw [hDec1] at hdec
    let st1 : SymTMState := { st with regs := Function.update st.regs 0 (st.regs 0 - 1) }
    have hst1_r0 : st1.regs 0 = rem' := by simp [st1, Function.update, hr0]
    have hst1_base : st1.base.length = st.base.length := rfl
    have hst1_bs9 : blockStart (st1.toBlocks l false (some m0) lm) 9 ≤ k := by
      have := hk9 m0 (by omega)
      rw [blockStart_toBlocks_9] at this ⊢
      exact this
    have hadv := run_advanceBaseMark (k := k) (d := d) (h := h) (data := data) htot xData yAssign
      hopAdv (by rw [hAdv1]; exact hopJmp) hAdv (dh := dh) hl1 st1 (m := m0)
      (by rw [show st1.base = st.base by rfl]; omega) lm (by omega) hwh hst1_bs9
    rw [hAdv1] at hadv
    have hjmp := run_jump (k := k) (d := d) (h := h) (data := data) htot xData yAssign
      hopJmp hopB hJmp dh wh 0 (Nat.zero_lt_succ k)
      (symTapeOfList k (flattenBlocks (st1.toBlocks l false (some (m0 + 1)) lm)))
    have hih := ih (m0 := m0 + 1) (st := st1) (by omega) hst1_r0 (by omega)
      (fun m hm => by
        have := hk9 m (by omega)
        rw [blockStart_toBlocks_9] at this ⊢
        exact this)
      (by
        have h_eq : blockStart ({ st1 with regs := Function.update st1.regs 0 0 }.toBlocks l false
            (some (m0 + 1 + rem')) lm) (regBlock 0 + 1) =
            blockStart ({ st with regs := Function.update st.regs 0 0 }.toBlocks l false
            (some (m0 + (rem' + 1))) lm) (regBlock 0 + 1) := by
          rw [show regBlock 0 + 1 = 8 by decide,
            blockStart_toBlocks_le8 l _ false _ _ (by decide),
            blockStart_toBlocks_le8 l _ false _ _ (by decide)]
        rw [h_eq]; exact hk_end)
    have hst1_eq : ({ st1 with regs := Function.update st1.regs 0 0 } : SymTMState) =
        { st with regs := Function.update st.regs 0 0 } :=
      symTMState_eq_iff _ _ rfl (by simp [st1, Function.update_idem]) rfl rfl
    rw [hst1_eq, show m0 + 1 + rem' = m0 + (rem' + 1) by omega] at hih
    refine (((((hbr.trans hdec).trans hadv).trans hjmp).trans hih).mono ?_)
    have h8_st : blockStart (st.toBlocks l false (some m0) lm) 8 ≤ k := by
      simpa [show regBlock 0 + 1 = 8 by decide] using hst_r0
    have hl_k : 6 + 7 * (2 * l + 1) ≤ k := by
      have h8 := blockStart_toBlocks_le8 l st false (some m0) lm le_rfl
      simp only [if_neg (by decide : (8 : ℕ) ≠ 0)] at h8; omega
    have hbs7_st : blockStart (st.toBlocks l false (some m0) lm) (regBlock 0) ≤ k :=
      le_trans (blockStart_mono (by rw [show regBlock 0 = 7 by decide]; decide)) h8_st
    have hbs8_st1 : blockStart (st1.toBlocks l false (some m0) lm) 8 ≤ k := by
      rw [blockStart_toBlocks_le8 l _ false _ _ le_rfl]
      simp only [if_neg (by decide : (8 : ℕ) ≠ 0)]; exact hl_k
    have hm_k : m0 ≤ k := by
      have h9 := hk9 m0 (by omega)
      rw [blockStart_toBlocks_9] at h9; omega
    have hstep1 : 4 * blockStart (st.toBlocks l false (some m0) lm) (regBlock 0) +
        4 * regBlock 0 + 6 * l + 10 +
        (4 * blockStart (st.toBlocks l false (some m0) lm) (regBlock 0) +
        4 * regBlock 0 + 6 * l + 9) +
        (4 * blockStart (st1.toBlocks l false (some m0) lm) 8 + 4 * m0 + 46) + 1 ≤
        24 * k + 120 := by
      rw [show regBlock 0 = 7 by decide] at hbs7_st ⊢
      omega
    have hmul : (rem' + 1 + 1) * (24 * k + 120) =
        (rem' + 1) * (24 * k + 120) + (24 * k + 120) := Nat.succ_mul _ _
    omega

lemma run_advanceLibMarkLoop {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opB opDone opDec opAdv opJmp : ℕ}
    (hopB : opB < symProgLen) (hopDone : opDone < symProgLen) (hopDec : opDec < symProgLen)
    (hopAdv : opAdv < symProgLen) (hopJmp : opJmp < symProgLen)
    (hB : symProg.getD opB .haltReject = .branchRegZero 0 opDone opDec)
    (hDec : symProg.getD opDec .haltReject = .decReg 0)
    (hAdv : symProg.getD opAdv .haltReject = .advanceLibMark)
    (hJmp : symProg.getD opJmp .haltReject = .jump opB)
    (hDec1 : opDec + 1 = opAdv) (hAdv1 : opAdv + 1 = opJmp)
    {l dh wh rem m0 : ℕ} (hl1 : 1 ≤ l) (hpow : rem < 2 ^ l) (hdh : dh ≤ d)
    (hwh : wh ≤ k + 1) (st : SymTMState) (hr0 : st.regs 0 = rem)
    (hm_end : m0 + rem < st.lib.length) (t : Bool) (bm : Option ℕ)
    (hk10 : ∀ m, m ≤ m0 + rem → blockStart (st.toBlocks l t bm (some m)) 10 ≤ k) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let st' : SymTMState := { st with regs := Function.update st.regs 0 0 }
    Simulates d k prog xData yAssign
      ⟨opB * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (st.toBlocks l t bm (some m0)))⟩
      ⟨opDone * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (st'.toBlocks l t bm (some (m0 + rem))))⟩
      ((rem + 1) * (24 * k + 120)) := by
  induction rem generalizing m0 st with
  | zero =>
    have hlib_ne : st.lib ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hst_eq : ({ st with regs := Function.update st.regs 0 0 } : SymTMState) = st :=
      symTMState_eq_iff _ _ rfl (by simp [Function.update_eq_self_iff, hr0]) rfl rfl
    have hk_r0 : blockStart (st.toBlocks l t bm (some m0)) (regBlock 0 + 1) ≤ k :=
      le_trans (blockStart_mono (by rw [show regBlock 0 + 1 = 8 by decide]; decide))
        (hk10 m0 (by omega))
    have hbr := run_branchRegZero (k := k) (d := d) (h := h) (data := data) htot xData yAssign
      hopB hopDone hopDec 0 hB (dh := dh) hl1 st t bm (some m0) hk_r0 (by omega) wh hwh
    dsimp only at hbr ⊢
    rw [hr0, Nat.zero_mod, if_pos rfl] at hbr
    rw [hst_eq, Nat.add_zero]
    refine hbr.mono ?_
    have h8k : blockStart (st.toBlocks l t bm (some m0)) 8 ≤ k :=
      by simpa [show regBlock 0 + 1 = 8 by decide] using hk_r0
    have hl_k : l ≤ k := by
      have h8 := blockStart_toBlocks_le8 l st t bm (some m0) le_rfl
      simp only [if_neg (by decide : (8 : ℕ) ≠ 0)] at h8; omega
    have hk6 : blockStart (st.toBlocks l t bm (some m0)) (regBlock 0) ≤ k :=
      le_trans (blockStart_mono (by rw [show regBlock 0 = 7 by decide]; decide)) h8k
    rw [show regBlock 0 = 7 by decide] at hk6 ⊢
    omega
  | succ rem' ih =>
    have hlib_ne : st.lib ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hk_m0 : blockStart (st.toBlocks l t bm (some m0)) 10 ≤ k := hk10 m0 (by omega)
    have hst_r0 : blockStart (st.toBlocks l t bm (some m0)) (regBlock 0 + 1) ≤ k :=
      le_trans (blockStart_mono (by rw [show regBlock 0 + 1 = 8 by decide]; decide)) hk_m0
    have hbr := run_branchRegZero (k := k) (d := d) (h := h) (data := data) htot xData yAssign
      hopB hopDone hopDec 0 hB (dh := dh) hl1 st t bm (some m0) hst_r0 (by omega) wh hwh
    have hr0_mod : st.regs 0 % 2 ^ l = rem' + 1 := by rw [hr0]; exact Nat.mod_eq_of_lt hpow
    dsimp only at hbr
    rw [if_neg (by omega)] at hbr
    have hdec := run_decReg (k := k) (d := d) (h := h) (data := data) htot xData yAssign
      hopDec (by rw [hDec1]; exact hopAdv) 0 hDec (dh := dh) hl1 st t bm (some m0) hst_r0
      (by rw [hr0_mod]; omega) (by omega) wh hwh
    rw [hDec1] at hdec
    let st1 : SymTMState := { st with regs := Function.update st.regs 0 (st.regs 0 - 1) }
    have hst1_r0 : st1.regs 0 = rem' := by simp [st1, Function.update, hr0]
    have hst1_len : st1.lib.length = st.lib.length := rfl
    have hst1_ne : st1.lib ≠ [] := hlib_ne
    have hst1_bs10 : blockStart (st1.toBlocks l t bm (some m0)) 10 ≤ k := by
      have := hk10 m0 (by omega)
      rw [blockStart_toBlocks_10 hlib_ne] at this
      rw [blockStart_toBlocks_10 hst1_ne]
      exact this
    have hadv := run_advanceLibMark (k := k) (d := d) (h := h) (data := data) htot xData yAssign
      hopAdv (by rw [hAdv1]; exact hopJmp) hAdv (dh := dh) hl1 st1 (m := m0)
      (by simp [st1]; omega) t bm (by omega) hwh hst1_bs10
    rw [hAdv1] at hadv
    have hjmp := run_jump (k := k) (d := d) (h := h) (data := data) htot xData yAssign
      hopJmp hopB hJmp dh wh 0 (Nat.zero_lt_succ k)
      (symTapeOfList k (flattenBlocks (st1.toBlocks l t bm (some (m0 + 1)))))
    have hih := ih (m0 := m0 + 1) (st := st1) (by omega) hst1_r0 (by omega)
      (fun m hm => by
        have := hk10 m (by omega)
        rw [blockStart_toBlocks_10 hlib_ne] at this
        rw [blockStart_toBlocks_10 hst1_ne]
        exact this)
    have hst1_eq : ({ st1 with regs := Function.update st1.regs 0 0 } : SymTMState) =
        { st with regs := Function.update st.regs 0 0 } :=
      symTMState_eq_iff _ _ rfl (by simp [st1, Function.update_idem]) rfl rfl
    rw [hst1_eq, show m0 + 1 + rem' = m0 + (rem' + 1) by omega] at hih
    refine ((((hbr.trans hdec).trans hadv).trans hjmp).trans hih).mono ?_
    have h8k : blockStart (st.toBlocks l t bm (some m0)) 8 ≤ k :=
      le_trans (blockStart_mono (by simp only [regBlock]; decide)) hst_r0
    have hl_k : l ≤ k := by
      have h8 := blockStart_toBlocks_le8 l st t bm (some m0) le_rfl
      simp only [Nat.reduceEqDiff, ↓reduceIte] at h8
      omega
    have h7k : blockStart (st.toBlocks l t bm (some m0)) 7 ≤ k :=
      le_trans (blockStart_mono (by decide : 7 ≤ 8)) h8k
    have h9k : blockStart (st1.toBlocks l t bm (some m0)) 9 ≤ k :=
      le_trans (blockStart_mono (by decide : 9 ≤ 10)) hst1_bs10
    have hb7_l : blockStart (st.toBlocks l t bm (some m0)) 7 + (2 * l + 1) ≤ k := by
      have hk := h8k
      rw [blockStart_toBlocks_le8 l st t bm (some m0) le_rfl] at hk
      rw [blockStart_toBlocks_le8 l st t bm (some m0) (by decide : 7 ≤ 8)]
      simp only [Nat.reduceEqDiff, ↓reduceIte] at hk ⊢
      omega
    have hb9_lib : blockStart (st1.toBlocks l t bm (some m0)) 9 + (2 * st1.lib.length + 1) ≤ k := by
      rw [blockStart_toBlocks_9]
      rw [show 6 + 7 * (2 * l + 1) + 2 * (st1.base.length + 1) + 1 + (2 * st1.lib.length + 1) =
        blockStart (st1.toBlocks l t bm (some m0)) 10 from
        (blockStart_toBlocks_10 hst1_ne t bm (some m0)).symm]
      exact hst1_bs10
    have hmul : (rem' + 1 + 1) * (24 * k + 120) =
        (rem' + 1) * (24 * k + 120) + (24 * k + 120) := Nat.add_one_mul _ _
    rw [show regBlock 0 = 7 by decide]
    rw [hmul]
    omega

lemma sym_copyReg_cost_le {k l : ℕ} (hlk : l ≤ k) :
    6 * k + 50 + l * (14 * k + 115) ≤ 20 * (k + 15) ^ 2 := by
  have hm1 : l * (14 * k + 115) ≤ k * (14 * k + 115) := Nat.mul_le_mul_right _ hlk
  have hsq : 6 * k + 50 + k * (14 * k + 115) ≤ 20 * (k + 15) ^ 2 := by
    have : 20 * (k + 15) ^ 2 = 20 * (k * k) + 600 * k + 4500 := by ring
    rw [this]
    have : k * (14 * k + 115) = 14 * (k * k) + 115 * k := by ring
    omega
  exact le_trans (Nat.add_le_add_left hm1 _) hsq

lemma sym_addR3_cost_le {k l : ℕ} (hlk : l ≤ k) :
    8 * k + 60 + l * (16 * k + 130) ≤ 20 * (k + 15) ^ 2 := by
  have hm1 : l * (16 * k + 130) ≤ k * (16 * k + 130) := Nat.mul_le_mul_right _ hlk
  have hsq : 8 * k + 60 + k * (16 * k + 130) ≤ 20 * (k + 15) ^ 2 := by
    have : 20 * (k + 15) ^ 2 = 20 * (k * k) + 600 * k + 4500 := by ring
    rw [this]
    have : k * (16 * k + 130) = 16 * (k * k) + 130 * k := by ring
    omega
  exact le_trans (Nat.add_le_add_left hm1 _) hsq

lemma sym_w_le_w2 (k : ℕ) : k + 15 ≤ (k + 15) ^ 2 := by
  have : k + 15 ≤ (k + 15) * (k + 15) := Nat.le_mul_of_pos_right _ (by omega)
  simpa only [sq] using this

lemma sym_w2_le_w3 (k : ℕ) : (k + 15) ^ 2 ≤ (k + 15) ^ 3 := by
  have : (k + 15) ^ 2 ≤ (k + 15) ^ 2 * (k + 15) := Nat.le_mul_of_pos_right _ (by omega)
  simpa only [pow_succ] using this

lemma sym_w3_le_w4 (k : ℕ) :
    70 * (k + 15) ^ 3 + 300 * (k + 15) ^ 2 + 50 * (k + 15) ≤ 10 * (k + 15) ^ 4 := by
  have h1 : 15 * (k + 15) ^ 3 ≤ (k + 15) ^ 4 := by
    calc 15 * (k + 15) ^ 3 ≤ (k + 15) * (k + 15) ^ 3 := Nat.mul_le_mul_right _ (by omega)
      _ = (k + 15) ^ 4 := by ring
  have h2 : 15 * (k + 15) ^ 2 ≤ (k + 15) ^ 3 := by
    calc 15 * (k + 15) ^ 2 ≤ (k + 15) * (k + 15) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = (k + 15) ^ 3 := by ring
  have h3 : 15 * (k + 15) ≤ (k + 15) ^ 2 := by
    calc 15 * (k + 15) ≤ (k + 15) * (k + 15) := Nat.mul_le_mul_right _ (by omega)
      _ = (k + 15) ^ 2 := by ring
  omega

lemma sym_w_pows_le_w5 (k : ℕ) :
    k + 15 ≤ (k + 15) ^ 5 ∧ (k + 15) ^ 2 ≤ (k + 15) ^ 5 ∧ (k + 15) ^ 3 ≤ (k + 15) ^ 5 := by
  have h34 : (k + 15) ^ 3 ≤ (k + 15) ^ 4 := by
    calc (k + 15) ^ 3 ≤ (k + 15) ^ 3 * (k + 15) := Nat.le_mul_of_pos_right _ (by omega)
      _ = (k + 15) ^ 4 := by ring
  have h45 : (k + 15) ^ 4 ≤ (k + 15) ^ 5 := by
    calc (k + 15) ^ 4 ≤ (k + 15) ^ 4 * (k + 15) := Nat.le_mul_of_pos_right _ (by omega)
      _ = (k + 15) ^ 5 := by ring
  have h12 := sym_w_le_w2 k
  have h23 := sym_w2_le_w3 k
  omega

lemma run_moveDataRight1 {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen) (hop1 : opIdx + 1 < symProgLen)
    (hop_eq : symProg.getD opIdx .haltReject = .moveDataRight)
    {pos : ℕ} (hpos : pos < d) (wh kh : ℕ) (hkh : kh < k + 1)
    (wt : Fin (k + 1) → WorkSym) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, 1 + pos, wh, kh, wt⟩
      ⟨(opIdx + 1) * microStride, 1 + (pos + 1), wh, kh, wt⟩ 1 := by
  simpa only [Nat.add_assoc] using
    run_moveDataRight
      (h := h) (data := data)
      htot xData yAssign hop hop1 hop_eq (dh := 1 + pos) (by omega) wh kh hkh wt

private lemma run_skipSymOpHead {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {op0 tgt : ℕ} (hop0 : op0 < symProgLen) (hop1 : op0 + 1 < symProgLen)
    (hop2 : op0 + 2 < symProgLen) (hop3 : op0 + 3 < symProgLen) (hop4 : op0 + 4 < symProgLen)
    (hop5 : op0 + 5 < symProgLen) (hop6 : op0 + 6 < symProgLen) (hop7 : op0 + 7 < symProgLen)
    (hop8 : op0 + 8 < symProgLen) (hop9 : op0 + 9 < symProgLen)
    (hop10 : op0 + 10 < symProgLen) (hop11 : op0 + 11 < symProgLen) (htgt : tgt < symProgLen)
    (h_m0 : symProg.getD op0 .haltReject = .moveDataRight)
    (h_b1 : symProg.getD (op0 + 1) .haltReject = .branchData (op0 + 2) (op0 + 7))
    (h_r2 : symProg.getD (op0 + 2) .haltReject = .moveDataRight)
    (h_r3 : symProg.getD (op0 + 3) .haltReject = .skipL)
    (h_r4 : symProg.getD (op0 + 4) .haltReject = .moveDataRight)
    (h_r5 : symProg.getD (op0 + 5) .haltReject = .skipL)
    (h_r6 : symProg.getD (op0 + 6) .haltReject = .jump tgt)
    (h_s7 : symProg.getD (op0 + 7) .haltReject = .moveDataRight)
    (h_s8 : symProg.getD (op0 + 8) .haltReject = .skipL)
    (h_s9 : symProg.getD (op0 + 9) .haltReject = .skipL)
    (h_s10 : symProg.getD (op0 + 10) .haltReject = .skipL)
    (h_s11 : symProg.getD (op0 + 11) .haltReject = .skipL)
    (h_end : op0 + 12 = tgt ∨
      (op0 + 12 < symProgLen ∧ symProg.getD (op0 + 12) .haltReject = .jump tgt))
    {l pos : ℕ} (hl1 : 1 ≤ l) (hlk : l ≤ k) (st : SymTMState) (t : Bool) (bm lm : Option ℕ)
    (hk7 : blockStart (st.toBlocks l t bm lm) 7 ≤ k) (op : SymOp)
    (hd_pos : pos + symOpHeadLen l op ≤ d)
    (hbit1 : xData (pos + 1) = (encodeSymOp l op).getD 1 false) (wh : ℕ) (hwh : wh ≤ k + 1) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let wt := symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm))
    Simulates d k prog xData yAssign
      ⟨op0 * microStride, 1 + pos, wh, 0, wt⟩
      ⟨tgt * microStride, 1 + (pos + symOpHeadLen l op), wh, 0, wt⟩
      (70 * (k + 15)) := by
  have hk6 : blockStart (st.toBlocks l t bm lm) 6 ≤ k :=
    le_trans (blockStart_mono (by decide)) hk7
  have hm0 := run_moveDataRight1
    (h := h) (data := data) htot xData yAssign hop0 hop1 h_m0 (pos := pos)
    (by cases op <;> simp [symOpHeadLen] at hd_pos <;> omega) wh 0 (by omega)
    (symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm)))
  have hb1 := run_branchData
    (h := h) (data := data) htot xData yAssign hop1 hop2 hop7 h_b1 (pos := pos + 1)
    (by cases op <;> simp [symOpHeadLen] at hd_pos <;> omega) wh 0 (by omega)
    (symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm)))
  dsimp only at hb1
  cases op with
  | repeatBlock count isXor cktIdx args =>
    have hb_eq : xData (pos + 1) = false := by rw [hbit1]; rfl
    rw [hb_eq] at hb1; simp only [Bool.false_eq_true, ↓reduceIte] at hb1
    have hhd : symOpHeadLen l (.repeatBlock count isXor cktIdx args) = 2 * l + 3 := rfl
    rw [hhd] at hd_pos ⊢
    have hr2 := run_moveDataRight1
      (h := h) (data := data) htot xData yAssign hop2 hop3 h_r2 (pos := pos + 1)
      (by omega) wh 0 (by omega) (symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm)))
    have hr3 := run_skipL
      (h := h) (data := data) htot xData yAssign hop3 hop4 h_r3 (pos := pos + 1 + 1) hl1 st t bm lm
      hk7 (by omega) wh hwh
    have hr4 := run_moveDataRight1
      (h := h) (data := data) htot xData yAssign hop4 hop5 h_r4 (pos := pos + 1 + 1 + l)
      (by omega) wh 0 (by omega) (symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm)))
    have hr5 := run_skipL
      (h := h) (data := data) htot xData yAssign hop5 hop6 h_r5 (pos := pos + 1 + 1 + l + 1)
      hl1 st t bm lm hk7 (by omega) wh hwh
    have hr6 := run_jump
      (h := h) (data := data) htot xData yAssign hop6 htgt h_r6
      (1 + (pos + 1 + 1 + l + 1 + l)) wh 0
      (by omega) (symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm)))
    have hchain := (((((hm0.trans hb1).trans hr2).trans hr3).trans hr4).trans hr5).trans hr6
    rw [show pos + 1 + 1 + l + 1 + l = pos + (2 * l + 3) by omega] at hchain
    refine hchain.mono ?_
    omega
  | s1Repeat trieRoot selOff selLen qRep argSpecs =>
    have hb_eq : xData (pos + 1) = true := by rw [hbit1]; rfl
    rw [hb_eq] at hb1; simp only [↓reduceIte] at hb1
    have hhd : symOpHeadLen l (.s1Repeat trieRoot selOff selLen qRep argSpecs) = 4 * l + 2 := rfl
    rw [hhd] at hd_pos ⊢
    have hs7 := run_moveDataRight1
      (h := h) (data := data) htot xData yAssign hop7 hop8 h_s7 (pos := pos + 1)
      (by omega) wh 0 (by omega) (symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm)))
    have hs8 := run_skipL
      (h := h) (data := data) htot xData yAssign hop8 hop9 h_s8 (pos := pos + 1 + 1) hl1 st t bm lm
      hk7 (by omega) wh hwh
    have hs9 := run_skipL
      (h := h) (data := data) htot xData yAssign hop9 hop10 h_s9 (pos := pos + 1 + 1 + l)
      hl1 st t bm lm hk7 (by omega) wh hwh
    have hs10 := run_skipL
      (h := h) (data := data) htot xData yAssign hop10 hop11 h_s10
      (pos := pos + 1 + 1 + l + l) hl1 st t bm lm hk7 (by omega) wh hwh
    have hop12 : op0 + 12 < symProgLen := by
      rcases h_end with rfl | ⟨hlt, _⟩ <;> assumption
    have hs11 := run_skipL
      (h := h) (data := data) htot xData yAssign hop11 hop12 h_s11
      (pos := pos + 1 + 1 + l + l + l) hl1 st t bm lm hk7 (by omega) wh hwh
    rw [show pos + 1 + 1 + l + l + l + l = pos + (4 * l + 2) by omega] at hs11
    have hmid := ((((hm0.trans hb1).trans hs7).trans hs8).trans hs9).trans (hs10.trans hs11)
    rcases h_end with rfl | ⟨hlt12, hjmp12⟩
    · exact hmid.mono (by omega)
    · have hs12 := run_jump
        (h := h) (data := data) htot xData yAssign hlt12 htgt hjmp12
        (1 + (pos + (4 * l + 2))) wh 0
        (by omega) (symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm)))
      exact (hmid.trans hs12).mono (by omega)

private lemma run_skipArgsLoop {k : ℕ} {p : SymbolicTermProg}
    (xIn : Fin p.numIn → Bool) (hlen : symTotalLen p k ≤ k) (yAssign : ℕ → Bool)
    (st : SymTMState) (t : Bool) (bm lm : Option ℕ)
    (hk7 : blockStart (st.toBlocks (Nat.clog 2 (k + 2)) t bm lm) 7 ≤ k)
    {wh i aIdx : ℕ} (hwh : wh ≤ k + 1) (hi : i < p.ops.length)
    (ha : aIdx ≤ (symOpArgs (p.ops[i]'hi)).length) :
    let l := Nat.clog 2 (k + 2)
    let data := encodeSymData k p xIn
    let d := data.length
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d p.numHid data idx.val
    let xData : ℕ → Bool := fun j => data.getD j false
    let op := p.ops[i]'hi
    let pos0 := symOpPos l p i + symOpHeadLen l op
    let wt := symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm))
    Simulates d k prog xData yAssign
      ⟨146 * microStride, 1 + (pos0 + aIdx * (2 * l + 1)), wh, 0, wt⟩
      ⟨132 * microStride, 1 + (pos0 + (symOpArgs op).length * (2 * l + 1) + 1), wh, 0, wt⟩
      (((symOpArgs op).length - aIdx + 1) * (35 * (k + 15))) := by
  set l := Nat.clog 2 (k + 2)
  set op := p.ops[i]'hi
  set rem := (symOpArgs op).length - aIdx
  have htot : symHdrLen k + (encodeSymData k p xIn).length ≤ k := by
    rw [encodeSymData_length]; exact hlen
  have hl1 : 1 ≤ l := sym_clog_pos_of_tot hlen
  have hlk : l ≤ k := by
    have : symDataLen p k ≤ k := by unfold symTotalLen at hlen; omega
    unfold symDataLen at this; dsimp only [l] at this; omega
  have hk6 : blockStart (st.toBlocks l t bm lm) 6 ≤ k :=
    le_trans (blockStart_mono (by decide)) hk7
  have hrem_eq : aIdx + rem = (symOpArgs op).length := by omega
  clear_value rem
  induction rem generalizing aIdx with
  | zero =>
    have ha_eq : aIdx = (symOpArgs op).length := by omega
    subst ha_eq
    have hd_pos : symOpPos l p i + symOpHeadLen l op +
        (symOpArgs op).length * (2 * l + 1) < (encodeSymData k p xIn).length := by
      have h1 : symOpPos l p (i + 1) + 1 ≤ (encodeSymData k p xIn).length :=
        symOpPos_le_d (k := k) (p := p) (xIn := xIn) (i + 1)
      rw [symOpPos_succ hi, ← symOpHeadLen_add_args l op] at h1
      omega
    have hbr := run_branchData
      (h := p.numHid) (data := encodeSymData k p xIn)
      htot (fun j => (encodeSymData k p xIn).getD j false)
      yAssign (opIdx := 146) (onZero := 151) (onOne := 147) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide) rfl
      hd_pos wh 0 (by omega) (symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm)))
    dsimp only at hbr
    rw [symData_op_arg_end k p xIn hi] at hbr
    simp only [Bool.false_eq_true, ↓reduceIte] at hbr
    have hm1 := run_moveDataRight1
      (h := p.numHid) (data := encodeSymData k p xIn)
      htot (fun j => (encodeSymData k p xIn).getD j false)
      yAssign (opIdx := 151) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) rfl
      (pos := symOpPos l p i + symOpHeadLen l op + (symOpArgs op).length * (2 * l + 1))
      (by omega) wh 0 (by omega)
      (symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm)))
    have hjmp := run_jump
      (h := p.numHid) (data := encodeSymData k p xIn)
      htot (fun j => (encodeSymData k p xIn).getD j false)
      yAssign (opIdx := 152) (target := 132) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) rfl
      (1 + (symOpPos l p i + symOpHeadLen l op + (symOpArgs op).length * (2 * l + 1) + 1))
      wh 0 (Nat.zero_lt_succ k) (symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm)))
    dsimp only
    have hres := (hbr.trans hm1).trans hjmp
    refine hres.mono ?_
    rw [Nat.sub_self, Nat.zero_add, Nat.one_mul]
    exact Nat.le_trans (by decide : 1 + 1 + 1 ≤ 35 * 15) (Nat.mul_le_mul_left 35 (by omega))
  | succ rem' ih =>
    have ha_lt : aIdx < (symOpArgs op).length := by omega
    have hpos_lt : symOpPos l p i + symOpHeadLen l op + aIdx * (2 * l + 1) + (2 * l + 1) <
        (encodeSymData k p xIn).length := by
      have h1 : symOpPos l p (i + 1) + 1 ≤ (encodeSymData k p xIn).length :=
        symOpPos_le_d (k := k) (p := p) (xIn := xIn) (i + 1)
      rw [symOpPos_succ hi, ← symOpHeadLen_add_args l op] at h1
      have hm : aIdx + 1 ≤ (symOpArgs op).length := ha_lt
      have hmul : (aIdx + 1) * (2 * l + 1) ≤ (symOpArgs op).length * (2 * l + 1) :=
        Nat.mul_le_mul_right _ hm
      have hsucc : (aIdx + 1) * (2 * l + 1) = aIdx * (2 * l + 1) + (2 * l + 1) :=
        Nat.add_one_mul _ _
      omega
    have hbr := run_branchData
      (h := p.numHid) (data := encodeSymData k p xIn)
      htot (fun j => (encodeSymData k p xIn).getD j false)
      yAssign (opIdx := 146) (onZero := 151) (onOne := 147) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide) rfl
      (pos := symOpPos l p i + symOpHeadLen l op + aIdx * (2 * l + 1))
      (by omega) wh 0 (by omega) (symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm)))
    have hbit0 : (encodeSymData k p xIn).getD
        (symOpPos l p i + symOpHeadLen l op + aIdx * (2 * l + 1) + 0) false = true := by
      rw [symData_op_arg_bit k p xIn hi ha_lt (by omega)]; rfl
    dsimp only at hbr
    rw [Nat.add_zero] at hbit0
    rw [hbit0] at hbr; simp only [↓reduceIte] at hbr
    have hm := run_moveDataRight1
      (h := p.numHid) (data := encodeSymData k p xIn)
      htot (fun j => (encodeSymData k p xIn).getD j false)
      yAssign (opIdx := 147) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) rfl
      (pos := symOpPos l p i + symOpHeadLen l op + aIdx * (2 * l + 1))
      (by omega) wh 0 (by omega)
      (symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm)))
    have hs1 := run_skipL
      (h := p.numHid) (data := encodeSymData k p xIn)
      htot (fun j => (encodeSymData k p xIn).getD j false)
      yAssign (opIdx := 148) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) rfl
      (pos := symOpPos l p i + symOpHeadLen l op + aIdx * (2 * l + 1) + 1)
      hl1 st t bm lm hk7 (by omega) wh hwh
    have hs2 := run_skipL
      (h := p.numHid) (data := encodeSymData k p xIn)
      htot (fun j => (encodeSymData k p xIn).getD j false)
      yAssign (opIdx := 149) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) rfl
      (pos := symOpPos l p i + symOpHeadLen l op + aIdx * (2 * l + 1) + 1 + l)
      hl1 st t bm lm hk7 (by omega) wh hwh
    have hjmp := run_jump
      (h := p.numHid) (data := encodeSymData k p xIn)
      htot (fun j => (encodeSymData k p xIn).getD j false)
      yAssign (opIdx := 150) (target := 146) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) rfl
      (1 + (symOpPos l p i + symOpHeadLen l op + aIdx * (2 * l + 1) + 1 + l + l))
      wh 0 (Nat.zero_lt_succ k) (symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm)))
    have hpos_eq : symOpPos l p i + symOpHeadLen l op + aIdx * (2 * l + 1) + 1 + l + l =
        symOpPos l p i + symOpHeadLen l op + (aIdx + 1) * (2 * l + 1) := by ring
    have hih := ih (aIdx := aIdx + 1) (by omega) (by omega)
    dsimp only at hih ⊢
    rw [← hpos_eq] at hih
    refine (((((hbr.trans hm).trans hs1).trans hs2).trans hjmp).trans hih).mono ?_
    have hmul : (rem' + 1 + 1) * (35 * (k + 15)) =
        (rem' + 1) * (35 * (k + 15)) + 35 * (k + 15) := Nat.add_one_mul _ _
    rw [show (symOpArgs op).length - aIdx = rem' + 1 by omega,
      show (symOpArgs op).length - (aIdx + 1) = rem' by omega, hmul]
    omega

private lemma run_seekOpsLoop {k : ℕ} {p : SymbolicTermProg}
    (xIn : Fin p.numIn → Bool) (hlen : symTotalLen p k ≤ k)
    (yAssign : ℕ → Bool) (st : SymTMState) (t : Bool) (bm lm : Option ℕ)
    (hk8 : blockStart (st.toBlocks (Nat.clog 2 (k + 2)) t bm lm) 8 ≤ k)
    {wh idx rem : ℕ} (hwh : wh ≤ k + 1) (htgt : idx + rem ≤ p.ops.length)
    (hr6 : st.regs 6 = rem) :
    let l := Nat.clog 2 (k + 2)
    let data := encodeSymData k p xIn
    let d := data.length
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d p.numHid data idx.val
    let xData : ℕ → Bool := fun j => data.getD j false
    let st' : SymTMState := { st with regs := Function.update st.regs 6 0 }
    Simulates d k prog xData yAssign
      ⟨132 * microStride, 1 + symOpPos l p idx, wh, 0,
        symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm))⟩
      ⟨153 * microStride, 1 + symOpPos l p (idx + rem), wh, 0,
        symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))⟩
      ((rem + 1) * (20 * (k + 15)) +
        (((p.ops.drop idx).take rem).map (fun op => (symOpArgs op).length + 3)).sum *
          (35 * (k + 15))) := by
  set l := Nat.clog 2 (k + 2)
  have htot : symHdrLen k + (encodeSymData k p xIn).length ≤ k := by
    rw [encodeSymData_length]; exact hlen
  have hl1 : 1 ≤ l := sym_clog_pos_of_tot hlen
  have hlk : l ≤ k := by
    have : symDataLen p k ≤ k := by unfold symTotalLen at hlen; omega
    unfold symDataLen at this; dsimp only [l] at this; omega
  have hpow_k : k < 2 ^ l := by
    have := Nat.le_pow_clog (by decide : 1 < 2) (k + 2); dsimp only [l]; omega
  have hops_le : p.ops.length ≤ k := sym_opsLen_le_d hlen
  change blockStart (st.toBlocks l t bm lm) 8 ≤ k at hk8
  induction rem generalizing idx st with
  | zero =>
    have hst_eq : ({ st with regs := Function.update st.regs 6 0 } : SymTMState) = st :=
      symTMState_eq_iff _ _ rfl (by simp [Function.update_eq_self_iff, hr6]) rfl rfl
    have hk7 : blockStart (st.toBlocks l t bm lm) (regBlock 6 + 1) ≤ k := by
      simpa [show regBlock 6 + 1 = 7 by decide] using le_trans (blockStart_mono (by decide)) hk8
    have hd_pos : symOpPos l p idx + 1 ≤ (encodeSymData k p xIn).length :=
      symOpPos_le_d (k := k) (p := p) (xIn := xIn) idx
    have hbr := run_branchRegZero
      (h := p.numHid) (data := encodeSymData k p xIn)
      htot (fun j => (encodeSymData k p xIn).getD j false)
      yAssign (opIdx := 132) (onZero := 153) (onNonZero := 133) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide) 6 rfl
      (dh := 1 + symOpPos l p idx) hl1 st t bm lm hk7 (by omega) wh hwh
    dsimp only at hbr ⊢
    rw [hr6, Nat.zero_mod, if_pos rfl] at hbr
    rw [hst_eq, Nat.add_zero]
    refine hbr.mono ?_
    have hk6 : blockStart (st.toBlocks l t bm lm) (regBlock 6) ≤ k :=
      le_trans (blockStart_mono (by rw [show regBlock 6 = 6 by decide]; decide)) hk7
    rw [show regBlock 6 = 6 by decide] at hk6 ⊢
    rw [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_mul, Nat.add_zero]
    omega
  | succ rem' ih =>
    have hidx : idx < p.ops.length := by omega
    have hk7_op : blockStart (st.toBlocks l t bm lm) (regBlock 6 + 1) ≤ k := by
      simpa [show regBlock 6 + 1 = 7 by decide] using le_trans (blockStart_mono (by decide)) hk8
    have hd_pos : symOpPos l p idx + 1 ≤ (encodeSymData k p xIn).length :=
      symOpPos_le_d (k := k) (p := p) (xIn := xIn) idx
    have hbr := run_branchRegZero
      (h := p.numHid) (data := encodeSymData k p xIn)
      htot (fun j => (encodeSymData k p xIn).getD j false)
      yAssign (opIdx := 132) (onZero := 153) (onNonZero := 133) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide) 6 rfl
      (dh := 1 + symOpPos l p idx) hl1 st t bm lm hk7_op (by omega) wh hwh
    have hr6_pow : rem' + 1 < 2 ^ l := by omega
    have hr6_mod : st.regs 6 % 2 ^ l = rem' + 1 := by rw [hr6]; exact Nat.mod_eq_of_lt hr6_pow
    dsimp only at hbr
    rw [if_neg (by omega)] at hbr
    have hdec := run_decReg
      (h := p.numHid) (data := encodeSymData k p xIn)
      htot (fun j => (encodeSymData k p xIn).getD j false)
      yAssign (opIdx := 133) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) 6 rfl (dh := 1 + symOpPos l p idx) hl1 st t bm lm hk7_op
      (by rw [hr6_mod]; omega) (by omega) wh hwh
    let st1 : SymTMState := { st with regs := Function.update st.regs 6 (st.regs 6 - 1) }
    have hst1_r6 : st1.regs 6 = rem' := by simp [st1, Function.update, hr6]
    have hst1_bs8 : blockStart (st1.toBlocks l t bm lm) 8 ≤ k := by
      have hk := hk8
      rw [blockStart_toBlocks_le8 l st t bm lm le_rfl] at hk
      rw [blockStart_toBlocks_le8 l st1 t bm lm le_rfl]
      exact hk
    have hst1_bs7 : blockStart (st1.toBlocks l t bm lm) 7 ≤ k :=
      le_trans (blockStart_mono (by decide)) hst1_bs8
    set op := p.ops[idx]'hidx
    have hd_pos1 : symOpPos l p (idx + 1) + 1 ≤ (encodeSymData k p xIn).length :=
      symOpPos_le_d (k := k) (p := p) (xIn := xIn) (idx + 1)
    rw [symOpPos_succ hidx] at hd_pos1
    have hhd_pos : symOpPos l p idx + symOpHeadLen l op ≤ (encodeSymData k p xIn).length := by
      have := symOpHeadLen_add_args l op
      dsimp only [op] at this ⊢
      omega
    have hhead := run_skipSymOpHead
      (h := p.numHid) (data := encodeSymData k p xIn)
      htot (fun j => (encodeSymData k p xIn).getD j false)
      yAssign (op0 := 134) (tgt := 146) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (Or.inl rfl)
      hl1 hlk st1 t bm lm hst1_bs7 op hhd_pos
      (symData_ops_op k p xIn hidx (by
        have := symOpLen_ge l op; dsimp only [op, l] at this ⊢; omega)) wh hwh
    have hargs := run_skipArgsLoop xIn hlen yAssign st1 t bm lm hst1_bs7 hwh hidx (Nat.zero_le _)
    have hpos_next : symOpPos l p idx + symOpHeadLen l op +
        (symOpArgs op).length * (2 * l + 1) + 1 = symOpPos l p (idx + 1) := by
      rw [symOpPos_succ hidx, ← symOpHeadLen_add_args l op]; dsimp only [op]; omega
    dsimp only at hargs
    rw [Nat.zero_mul, Nat.add_zero, Nat.sub_zero, hpos_next] at hargs
    have hih := ih (idx := idx + 1) (st := st1) (by omega) hst1_r6 hst1_bs8
    have hst1_eq : ({ st1 with regs := Function.update st1.regs 6 0 } : SymTMState) =
        { st with regs := Function.update st.regs 6 0 } :=
      symTMState_eq_iff _ _ rfl (by simp [st1, Function.update_idem]) rfl rfl
    rw [hst1_eq, show idx + 1 + rem' = idx + (rem' + 1) by omega] at hih
    refine ((((hbr.trans hdec).trans hhead).trans hargs).trans hih).mono ?_
    have hk6_op : blockStart (st.toBlocks l t bm lm) 6 ≤ k := by
      simpa [show regBlock 6 = 6 by decide] using
        le_trans (blockStart_mono (by rw [show regBlock 6 = 6 by decide]; decide)) hk7_op
    have hdrop : ((p.ops.drop idx).take (rem' + 1)).map (fun op => (symOpArgs op).length + 3) =
        ((symOpArgs op).length + 3) ::
          ((p.ops.drop (idx + 1)).take rem').map (fun op => (symOpArgs op).length + 3) := by
      rw [List.drop_eq_getElem_cons hidx, List.take_succ_cons, List.map_cons]
    rw [hdrop, List.sum_cons]
    set S := (((p.ops.drop (idx + 1)).take rem').map (fun op => (symOpArgs op).length + 3)).sum
    have hmul_args : ((symOpArgs op).length + 3) * (35 * (k + 15)) =
        ((symOpArgs op).length + 1) * (35 * (k + 15)) + 70 * (k + 15) := by ring
    have hmul_sum : ((symOpArgs op).length + 3 + S) * (35 * (k + 15)) =
        ((symOpArgs op).length + 3) * (35 * (k + 15)) + S * (35 * (k + 15)) := Nat.add_mul _ _ _
    have hstep_cost : (4 * blockStart (st.toBlocks l t bm lm) (regBlock 6) +
        4 * regBlock 6 + 6 * l + 10) +
        (4 * blockStart (st.toBlocks l t bm lm) (regBlock 6) +
        4 * regBlock 6 + 6 * l + 9) ≤ 20 * (k + 15) := by
      rw [show regBlock 6 = 6 by decide]
      omega
    have hrem_mul : (rem' + 1 + 1) * (20 * (k + 15)) =
        (rem' + 1) * (20 * (k + 15)) + 20 * (k + 15) := Nat.add_one_mul _ _
    rw [hmul_sum, hmul_args, hrem_mul]
    dsimp only [op]
    omega

lemma run_lblSeekOps {k : ℕ} {p : SymbolicTermProg}
    (xIn : Fin p.numIn → Bool) (hlen : symTotalLen p k ≤ k)
    (yAssign : ℕ → Bool) (st : SymTMState) (t : Bool) (bm lm : Option ℕ)
    (hk8 : blockStart (st.toBlocks (Nat.clog 2 (k + 2)) t bm lm) 8 ≤ k)
    {dh wh i : ℕ} (hdh : dh ≤ (encodeSymData k p xIn).length) (hwh : wh ≤ k + 1)
    (hr1 : st.regs 1 = i) (hi_le : i ≤ p.ops.length)
    (hr2_nz : st.regs 2 % 2 ^ Nat.clog 2 (k + 2) ≠ 0 → i < p.ops.length) :
    let l := Nat.clog 2 (k + 2)
    let data := encodeSymData k p xIn
    let d := data.length
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d p.numHid data idx.val
    let xData : ℕ → Bool := fun j => data.getD j false
    let st' : SymTMState := { st with regs := Function.update st.regs 6 i }
    let st'' : SymTMState := { st' with regs := Function.update st'.regs 6 0 }
    if st.regs 2 % 2 ^ l = 0 then
      Simulates d k prog xData yAssign
        ⟨128 * microStride, dh, wh, 0,
          symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm))⟩
        ⟨23 * microStride, 1 + symOpPos l p i, wh, 0,
          symTapeOfList k (flattenBlocks (st''.toBlocks l t bm lm))⟩
        (200 * (k + 15) ^ 2)
    else
      ∃ hi' : i < p.ops.length,
        Simulates d k prog xData yAssign
          ⟨128 * microStride, dh, wh, 0,
            symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm))⟩
          ⟨73 * microStride, 1 + (symOpPos l p i + symOpHeadLen l (p.ops[i]'hi')), wh, 0,
            symTapeOfList k (flattenBlocks (st''.toBlocks l t bm lm))⟩
          (200 * (k + 15) ^ 2) := by
  set l := Nat.clog 2 (k + 2)
  set d := (encodeSymData k p xIn).length
  set xData : ℕ → Bool := fun j => (encodeSymData k p xIn).getD j false
  have htot : symHdrLen k + d ≤ k := by dsimp only [d]; rw [encodeSymData_length]; exact hlen
  have hl1 : 1 ≤ l := sym_clog_pos_of_tot hlen
  have hd_le : d ≤ k := by
    dsimp only [d]; rw [encodeSymData_length]; unfold symTotalLen at hlen; omega
  have hlk : l ≤ k := by
    have : symDataLen p k ≤ k := by unfold symTotalLen at hlen; omega
    unfold symDataLen at this; dsimp only [l] at this; omega
  have hpow_k : k < 2 ^ l := by
    have := Nat.le_pow_clog (by decide : 1 < 2) (k + 2); dsimp only [l]; omega
  have hops_le : p.ops.length ≤ k := sym_opsLen_le_d hlen
  change blockStart (st.toBlocks l t bm lm) 8 ≤ k at hk8
  have hk7 : blockStart (st.toBlocks l t bm lm) 7 ≤ k :=
    le_trans (blockStart_mono (by decide)) hk8
  have hk6 : blockStart (st.toBlocks l t bm lm) 6 ≤ k :=
    le_trans (blockStart_mono (by decide)) hk7
  have hrew_d : 2 * l + 1 + (2 * p.numIn + 1) ≤ d := by
    dsimp only [d]; rw [encodeSymData_length]; unfold symDataLen; dsimp only [l]; omega
  have hrew_hyps := symData_rewind_hyps k p xIn
  have h128 := run_rewindToTrie
    (h := p.numHid) (data := encodeSymData k p xIn) htot xData yAssign
    (opIdx := 128) (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide) rfl
    (nIn := p.numIn) (dh := dh) hl1 st t bm lm hk7 hrew_d
    hrew_hyps.1 hrew_hyps.2.1 hrew_hyps.2.2.1 hrew_hyps.2.2.2
    (by omega) hwh
  rw [show 2 * l + 1 + (2 * p.numIn + 1) = symPosT l p.numIn by simp only [symPosT]; omega]
    at h128
  have htrie_d : symPosT l p.numIn + (p.trie.length * (2 * l + 2) + 1) ≤ d := by
    dsimp only [d]; rw [encodeSymData_length]; unfold symDataLen symPosT; dsimp only [l]; omega
  have h129 := run_skipTrie
    (h := p.numHid) (data := encodeSymData k p xIn) htot xData yAssign
    (opIdx := 129) (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide) rfl
    (pos := symPosT l p.numIn) hl1 st t bm lm hk7 p.trie htrie_d
    (fun j hj => by
      rw [show symPosT l p.numIn = (l + 1 + l) + (2 * p.numIn + 1) by simp only [symPosT]]
      rw [← encodeTrie_length l p.trie] at hj
      exact symData_trie k p xIn hj) wh hwh
  rw [← encodeTrie_length l p.trie] at h129
  have hposL_eq : symPosT l p.numIn + (encodeTrie l p.trie).length = symPosL l p := rfl
  rw [hposL_eq] at h129
  have hlib_d : symPosL l p + (2 * p.lib.length +
      (p.lib.map (fun c => c.gates.length)).sum * (2 * l + 5) + 1) ≤ d := by
    dsimp only [d]; rw [encodeSymData_length]
    unfold symDataLen symPosL symPosT totalLibGates
    rw [encodeTrie_length]; dsimp only [l]; omega
  have h130 := run_skipLib
    (h := p.numHid) (data := encodeSymData k p xIn) htot xData yAssign
    (opIdx := 130) (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide) rfl
    (pos := symPosL l p) hl1 st t bm lm hk7 p.lib hlib_d
    (fun j hj => by
      rw [← encodeLib_length l p.lib] at hj
      have := symData_lib k p xIn hj
      simpa only [symPosL, symPosT] using this) wh hwh
  rw [← encodeLib_length l p.lib] at h130
  have hops_eq : symPosL l p + (encodeLib l p.lib).length = symOpPos l p 0 := by
    simp only [symOpPos, symOpsPos, prefixSumLen_zero, Nat.add_zero]
  rw [hops_eq] at h130
  have hops0_le : symOpPos l p 0 + 1 ≤ d := symOpPos_le_d (k := k) (p := p) (xIn := xIn) 0
  have h131 := run_copyReg
    (h := p.numHid) (data := encodeSymData k p xIn) htot xData yAssign
    (opIdx := 131) (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide)
    1 6 (by decide) rfl (dh := 1 + symOpPos l p 0) hl1 st t bm lm (by omega) hwh
    (by simpa [show regBlock 6 + 1 = 7 by decide] using hk7)
  let st' : SymTMState := { st with regs := Function.update st.regs 6 i }
  have hst'_eq : { st with regs := Function.update st.regs 6 (st.regs 1 % 2 ^ l) } = st' := by
    rw [hr1, Nat.mod_eq_of_lt (by omega)]
  rw [hst'_eq] at h131
  have hst'_bs8 : blockStart (st'.toBlocks l t bm lm) 8 ≤ k := by
    have hk := hk8
    rw [blockStart_toBlocks_le8 l st t bm lm le_rfl] at hk
    rw [blockStart_toBlocks_le8 l st' t bm lm le_rfl]
    exact hk
  have hloop := run_seekOpsLoop xIn hlen yAssign st' t bm lm hst'_bs8 hwh
    (idx := 0) (rem := i) (by omega) (by simp [st', Function.update])
  dsimp only at hloop
  rw [Nat.zero_add, List.drop_zero] at hloop
  let st'' : SymTMState := { st' with regs := Function.update st'.regs 6 0 }
  have hst''_bs8 : blockStart (st''.toBlocks l t bm lm) 8 ≤ k := by
    have hk := hk8
    rw [blockStart_toBlocks_le8 l st t bm lm le_rfl] at hk
    rw [blockStart_toBlocks_le8 l st'' t bm lm le_rfl]
    exact hk
  have hst''_bs7 : blockStart (st''.toBlocks l t bm lm) 7 ≤ k :=
    le_trans (blockStart_mono (by decide)) hst''_bs8
  have hst''_r2 : blockStart (st''.toBlocks l t bm lm) (regBlock 2 + 1) ≤ k :=
    le_trans (blockStart_mono (by rw [show regBlock 2 + 1 = 3 by decide]; decide)) hst''_bs8
  have hpos_i_le : symOpPos l p i + 1 ≤ d := symOpPos_le_d (k := k) (p := p) (xIn := xIn) i
  have h153 := run_branchRegZero
    (h := p.numHid) (data := encodeSymData k p xIn) htot xData yAssign
    (opIdx := 153) (onZero := 23) (onNonZero := 154)
    (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide)
    (by rw [symProgLen_eq]; decide) 2 rfl (dh := 1 + symOpPos l p i) hl1 st'' t bm lm
    hst''_r2 (by omega) wh hwh
  have hr2_eq : st''.regs 2 = st.regs 2 := by simp [st'', st', Function.update]
  have hcost_trie := sym_trieLen_le_d hlen
  have hcost_lib := sym_libLen_le_d hlen
  have htrie_c : p.trie.length * (4 * l + 4) ≤ 2 * k := by
    have : p.trie.length * (4 * l + 4) = 2 * (p.trie.length * (2 * l + 2)) := by ring
    omega
  have hlib_c : 2 * p.lib.length + (p.lib.map (fun c => c.gates.length)).sum * (4 * l + 7) ≤
      2 * k := by
    have h47 : 4 * l + 7 ≤ 2 * (2 * l + 5) := by omega
    have hmul := Nat.mul_le_mul_left (totalLibGates p) h47
    have hcost_lib1 : 2 * p.lib.length + totalLibGates p * (2 * l + 5) ≤ k := by
      simpa only [l] using hcost_lib.1
    change totalLibGates p * (4 * l + 7) ≤ totalLibGates p * (2 * (2 * l + 5)) at hmul
    have hring : totalLibGates p * (2 * (2 * l + 5)) = 2 * (totalLibGates p * (2 * l + 5)) := by
      ring
    change 2 * p.lib.length + totalLibGates p * (4 * l + 7) ≤ 2 * k
    omega
  have hsum_op_c : ((p.ops.take i).map (fun op => (symOpArgs op).length + 3)).sum ≤ 2 * k := by
    have h1 : ∀ os : List SymOp,
        (os.map (fun op => (symOpArgs op).length + 3)).sum ≤ (os.map (symOpLen l)).sum := by
      intro os
      induction os with
      | nil => simp
      | cons o os ih =>
        have hhead_le : (symOpArgs o).length + 3 ≤ symOpLen l o := by
          cases o with
          | repeatBlock _ _ _ args =>
            have : args.length ≤ args.length * (2 * l + 1) :=
              Nat.le_mul_of_pos_right _ (by omega)
            simp [symOpArgs, symOpLen]; omega
          | s1Repeat _ _ _ _ argSpecs =>
            have : argSpecs.length ≤ argSpecs.length * (2 * l + 1) :=
              Nat.le_mul_of_pos_right _ (by omega)
            simp [symOpArgs, symOpLen]; omega
        simp only [List.map_cons, List.sum_cons]
        omega
    have h2 : ((p.ops.take i).map (fun op => (symOpArgs op).length + 3)).sum ≤
        (p.ops.map (fun op => (symOpArgs op).length + 3)).sum := by
      nth_rw 2 [← List.take_append_drop i p.ops]
      simp only [List.map_append, List.sum_append]
      omega
    have h3 : (p.ops.map (symOpLen l)).sum ≤ k := by
      have hds : symDataLen p k ≤ k := by unfold symTotalLen at hlen; omega
      unfold symDataLen at hds
      dsimp only [l] at hds ⊢
      omega
    exact le_trans h2 (le_trans (h1 p.ops) (le_trans h3 (by omega)))
  have hnumIn_c : 2 * p.numIn ≤ k := by
    have hds : symDataLen p k ≤ k := by unfold symTotalLen at hlen; omega
    unfold symDataLen at hds; omega
  have hcopy_c := sym_copyReg_cost_le hlk
  have hloop_c : (i + 1) * (20 * (k + 15)) +
      ((p.ops.take i).map (fun op => (symOpArgs op).length + 3)).sum * (35 * (k + 15)) ≤
      100 * (k + 15) ^ 2 := by
    have hm1 : (i + 1) * (20 * (k + 15)) ≤ (k + 15) * (20 * (k + 15)) :=
      Nat.mul_le_mul_right _ (by omega)
    have hm2 : ((p.ops.take i).map (fun op => (symOpArgs op).length + 3)).sum * (35 * (k + 15)) ≤
        (2 * (k + 15)) * (35 * (k + 15)) := Nat.mul_le_mul_right _ (by omega)
    have hsq : (k + 15) * (20 * (k + 15)) + 2 * (k + 15) * (35 * (k + 15)) =
        90 * (k + 15) ^ 2 := by ring
    have hadd := Nat.add_le_add hm1 hm2
    rw [hsq] at hadd
    exact le_trans hadd (Nat.mul_le_mul_right _ (by omega))
  have hr2_bs : blockStart (st''.toBlocks l t bm lm) (regBlock 2) ≤ k := by
    simpa [show regBlock 2 = 2 by decide] using
      le_trans (blockStart_mono (by rw [show regBlock 2 = 2 by decide]; decide)) hst''_r2
  have h153_c : 4 * blockStart (st''.toBlocks l t bm lm) (regBlock 2) +
      4 * regBlock 2 + 6 * l + 10 ≤ 15 * (k + 15) := by
    rw [show regBlock 2 = 2 by decide] at hr2_bs ⊢; omega
  dsimp only
  dsimp only at h128 h129 h130 h131 hloop h153
  split_ifs with hzero
  · rw [hr2_eq, if_pos hzero] at h153
    have hres := ((((h128.trans h129).trans h130).trans h131).trans hloop).trans h153
    refine hres.mono ?_
    have h100_w : 100 * (k + 15) ≤ 100 * (k + 15) ^ 2 :=
      Nat.mul_le_mul_left 100 (sym_w_le_w2 k)
    clear h128 h129 h130 h131 hloop h153
    omega
  · have hi_lt : i < p.ops.length := hr2_nz hzero
    refine ⟨hi_lt, ?_⟩
    rw [hr2_eq, if_neg hzero] at h153
    set op := p.ops[i]'hi_lt
    have hd_pos1 : symOpPos l p (i + 1) + 1 ≤ d :=
      symOpPos_le_d (k := k) (p := p) (xIn := xIn) (i + 1)
    rw [symOpPos_succ hi_lt] at hd_pos1
    have hhd_pos : symOpPos l p i + symOpHeadLen l op ≤ d := by
      have := symOpHeadLen_add_args l op
      dsimp only [op] at this ⊢
      omega
    have h154 := run_skipSymOpHead
      (h := p.numHid) (data := encodeSymData k p xIn) htot xData yAssign (op0 := 154) (tgt := 73)
      (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide) (by rw [symProgLen_eq]; decide)
      (by rw [symProgLen_eq]; decide)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (Or.inr ⟨by rw [symProgLen_eq]; decide, rfl⟩)
      hl1 hlk st'' t bm lm hst''_bs7 op (pos := symOpPos l p i)
      (by dsimp only [d] at hhd_pos; exact hhd_pos)
      (symData_ops_op k p xIn hi_lt (by
        have := symOpLen_ge l op; dsimp only [op, l] at this ⊢; omega)) wh hwh
    dsimp only at h154
    have hres := (((((h128.trans h129).trans h130).trans h131).trans hloop).trans h153).trans
      h154
    refine hres.mono ?_
    rw [show regBlock 2 = 2 by decide]
    have h128_c : dh + 4 * blockStart (st.toBlocks l t bm lm) 6 + 7 * l + 2 * p.numIn + 35 ≤
        15 * (k + 15) := by
      have hs : dh + 4 * blockStart (st.toBlocks l t bm lm) 6 + 7 * l + 2 * p.numIn + 35 ≤
          k + 4 * k + 7 * k + k + 35 :=
        Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (le_trans hdh hd_le) (Nat.mul_le_mul_left 4 hk6))
          (Nat.mul_le_mul_left 7 hlk)) hnumIn_c) 35
      exact le_trans hs (by omega)
    have h129_c : 4 * blockStart (st.toBlocks l t bm lm) 6 + p.trie.length * (4 * l + 4) + 27 ≤
        4 * k + 2 * k + 27 :=
      Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 4 hk6) htrie_c) 27
    have h130_c : 4 * blockStart (st.toBlocks l t bm lm) 6 + 2 * p.lib.length +
        (p.lib.map (fun c => c.gates.length)).sum * (4 * l + 7) + 27 ≤
        4 * k + 2 * k + 27 :=
      Nat.add_le_add_right (by
        rw [Nat.add_assoc]; exact Nat.add_le_add (Nat.mul_le_mul_left 4 hk6) hlib_c) 27
    have h115_w : 115 * (k + 15) ≤ 10 * (k + 15) ^ 2 := by
      have h10 : 115 ≤ 10 * (k + 15) :=
        le_trans (by decide : 115 ≤ 10 * 15) (Nat.mul_le_mul_left 10 (Nat.le_add_left 15 k))
      calc 115 * (k + 15) ≤ (10 * (k + 15)) * (k + 15) := Nat.mul_le_mul_right _ h10
        _ = 10 * (k + 15) ^ 2 := by ring
    have h12k : 12 * k + 54 ≤ 15 * (k + 15) := by
      calc 12 * k + 54 ≤ 15 * k + 15 * 15 :=
            Nat.add_le_add (Nat.mul_le_mul_right k (by decide)) (by decide)
        _ = 15 * (k + 15) := by ring
    have hmono_b2 : ((((((15 * (k + 15) + (4 * k + 2 * k + 27)) +
        (4 * k + 2 * k + 27)) + 20 * (k + 15) ^ 2) + 100 * (k + 15) ^ 2) +
        15 * (k + 15)) + 70 * (k + 15)) ≤ 200 * (k + 15) ^ 2 := by
      have hsum : ((((((15 * (k + 15) + (4 * k + 2 * k + 27)) +
          (4 * k + 2 * k + 27)) + 20 * (k + 15) ^ 2) + 100 * (k + 15) ^ 2) +
          15 * (k + 15)) + 70 * (k + 15)) =
          100 * (k + 15) + (12 * k + 54) + 120 * (k + 15) ^ 2 := by ring
      rw [hsum]
      calc 100 * (k + 15) + (12 * k + 54) + 120 * (k + 15) ^ 2
          ≤ 100 * (k + 15) + 15 * (k + 15) + 120 * (k + 15) ^ 2 :=
            Nat.add_le_add_right (Nat.add_le_add_left h12k _) _
        _ = 115 * (k + 15) + 120 * (k + 15) ^ 2 := by ring
        _ ≤ 10 * (k + 15) ^ 2 + 120 * (k + 15) ^ 2 := Nat.add_le_add_right h115_w _
        _ = 130 * (k + 15) ^ 2 := by ring
        _ ≤ 200 * (k + 15) ^ 2 := Nat.mul_le_mul_right _ (by decide)
    exact le_trans
      (Nat.add_le_add
        (Nat.add_le_add
          (Nat.add_le_add
            (Nat.add_le_add
              (Nat.add_le_add (Nat.add_le_add h128_c h129_c) h130_c)
              hcopy_c)
            hloop_c)
          h153_c)
        (le_refl (70 * (k + 15))))
      hmono_b2

end Superlinear.CompressionBridge
