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
# `T5` Stage Schedule & Multilinear Builder `MiniCEK` Subroutines

Provides verified `MiniSubSpec` implementations for `buildQStepCircuit`, `t5Schedule`,
`t5StageQueries`, `evalT5StageRule`, `unpackFieldQuery`, and `evalT2PatAddr` matching
`UniversalNPAndDiag`.
-/

@[expose] public section

namespace Superlinear.ComputationBridge.T5ScheduleSubroutines

open Superlinear Superlinear.ComputationBridge Superlinear.ComputationBridge.MiniCEK
open Superlinear.ComputationBridge.MiniLib CoreSubroutines FieldSubroutines
open CircuitAndRAMSubroutines CheckBStarSubroutines CheckT3Subroutines

section T5Model

/-- Pack 4 truth-table bits `(tt00, tt01, tt10, tt11)` into `0..15`. -/
def qGateMask (t0 t1 t2 t3 : Bool) : ℕ :=
  (if t0 then 1 else 0) + (if t1 then 2 else 0) +
    (if t2 then 4 else 0) + (if t3 then 8 else 0)

def gateMask (g : QCircuitGate) : ℕ :=
  qGateMask g.tt00 g.tt01 g.tt10 g.tt11

theorem qGateMask_lt (t0 t1 t2 t3 : Bool) : qGateMask t0 t1 t2 t3 < 16 := by
  cases t0 <;> cases t1 <;> cases t2 <;> cases t3 <;> decide

theorem gateMask_lt (g : QCircuitGate) : gateMask g < 16 :=
  qGateMask_lt g.tt00 g.tt01 g.tt10 g.tt11

theorem qGateMask_testBit (t0 t1 t2 t3 : Bool) :
    (qGateMask t0 t1 t2 t3).testBit 0 = t0 ∧
    (qGateMask t0 t1 t2 t3).testBit 1 = t1 ∧
    (qGateMask t0 t1 t2 t3).testBit 2 = t2 ∧
    (qGateMask t0 t1 t2 t3).testBit 3 = t3 := by
  cases t0 <;> cases t1 <;> cases t2 <;> cases t3 <;> decide

def qBuildGateMask (b : QCircuitBuilder) (w1 w2 mask : ℕ) : QCircuitBuilder × ℕ :=
  qBuildGate b w1 w2 (mask.testBit 0) (mask.testBit 1) (mask.testBit 2) (mask.testBit 3)

theorem qBuildGateMask_eq (b : QCircuitBuilder) (w1 w2 : ℕ) (t0 t1 t2 t3 : Bool) :
    qBuildGateMask b w1 w2 (qGateMask t0 t1 t2 t3) = qBuildGate b w1 w2 t0 t1 t2 t3 := by
  have h := qGateMask_testBit t0 t1 t2 t3
  dsimp only [qBuildGateMask]; rw [h.1, h.2.1, h.2.2.1, h.2.2.2]

theorem qBuildNot_eq_mask (b : QCircuitBuilder) (w : ℕ) :
    qBuildNot b w = qBuildGateMask b w w 3 := by
  exact (qBuildGateMask_eq b w w true true false false).symm

theorem qBuildAnd_eq_mask (b : QCircuitBuilder) (w1 w2 : ℕ) :
    qBuildAnd b w1 w2 = qBuildGateMask b w1 w2 8 := by
  exact (qBuildGateMask_eq b w1 w2 false false false true).symm

theorem qBuildOr_eq_mask (b : QCircuitBuilder) (w1 w2 : ℕ) :
    qBuildOr b w1 w2 = qBuildGateMask b w1 w2 14 := by
  exact (qBuildGateMask_eq b w1 w2 false true true true).symm

theorem qBuildXor_eq_mask (b : QCircuitBuilder) (w1 w2 : ℕ) :
    qBuildXor b w1 w2 = qBuildGateMask b w1 w2 6 := by
  exact (qBuildGateMask_eq b w1 w2 false true true false).symm

theorem qBuildEq_eq_mask (b : QCircuitBuilder) (w1 w2 : ℕ) :
    qBuildEq b w1 w2 = qBuildGateMask b w1 w2 9 := by
  exact (qBuildGateMask_eq b w1 w2 true false false true).symm

def qFoldListPure (b : QCircuitBuilder) (ws : List ℕ) (mask initW : ℕ) :
    QCircuitBuilder × ℕ :=
  ws.foldl (fun acc w => qBuildGateMask acc.1 acc.2 w mask) (b, initW)

theorem qFoldListPure_and (b : QCircuitBuilder) (ws : List ℕ) :
    qBuildAndList b ws = qFoldListPure b ws 8 1 := by
  dsimp only [qBuildAndList, qFoldListPure]
  congr 1

theorem qFoldListPure_or (b : QCircuitBuilder) (ws : List ℕ) :
    qBuildOrList b ws = qFoldListPure b ws 14 0 := by
  dsimp only [qBuildOrList, qFoldListPure]
  congr 1

/-! ### Exact gate-count upper bounds for `buildQStepCircuit` and `t5Schedule` -/

theorem qBuildGate_gates_len (b : QCircuitBuilder) (w1 w2 : ℕ) (t0 t1 t2 t3 : Bool) :
    (qBuildGate b w1 w2 t0 t1 t2 t3).1.gates.length = b.gates.length + 1 ∧
    (qBuildGate b w1 w2 t0 t1 t2 t3).1.nextWire = b.nextWire + 1 := by
  simp [qBuildGate]

theorem qBuildMux_gates_len (b : QCircuitBuilder) (sel w1 w0 : ℕ) :
    (qBuildMux b sel w1 w0).1.gates.length = b.gates.length + 4 := by
  simp [qBuildMux, qBuildNot, qBuildAnd, qBuildOr, qBuildGate]

theorem qFoldListPure_gates_len (b : QCircuitBuilder) (ws : List ℕ) (mask initW : ℕ) :
    (qFoldListPure b ws mask initW).1.gates.length = b.gates.length + ws.length := by
  dsimp only [qFoldListPure]
  induction ws generalizing b initW with
  | nil => simp
  | cons w ws ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    dsimp only [qBuildGateMask, qBuildGate]
    simp only [List.length_append, List.length_singleton]
    omega

theorem qBuildEqVec_gates_len (b : QCircuitBuilder) (xs ys : List ℕ) :
    (qBuildEqVec b xs ys).1.gates.length ≤ b.gates.length + 2 * xs.length := by
  dsimp only [qBuildEqVec]
  have h1 : ∀ (zs : List (ℕ × ℕ)) (b0 : QCircuitBuilder) (acc : List ℕ),
      (zs.foldl (fun (p : QCircuitBuilder × List ℕ) x =>
        let r := qBuildEq p.1 x.1 x.2; (r.1, p.2 ++ [r.2])) (b0, acc)).1.gates.length =
        b0.gates.length + zs.length ∧
      (zs.foldl (fun (p : QCircuitBuilder × List ℕ) x =>
        let r := qBuildEq p.1 x.1 x.2; (r.1, p.2 ++ [r.2])) (b0, acc)).2.length =
        acc.length + zs.length := by
    intro zs
    induction zs with
    | nil => intro b0 acc; simp
    | cons x zs ih =>
      intro b0 acc
      simp only [List.foldl_cons, List.length_cons]
      have := ih (qBuildEq b0 x.1 x.2).1 (acc ++ [(qBuildEq b0 x.1 x.2).2])
      simp only [qBuildEq, qBuildGate, List.length_append, List.length_singleton] at this ⊢
      omega
  have hzip := h1 (xs.zip ys) b []
  rw [qFoldListPure_and, qFoldListPure_gates_len, hzip.1, hzip.2, List.length_nil,
    Nat.zero_add]
  have hzl : (xs.zip ys).length ≤ xs.length := by simp [List.length_zip]
  omega

theorem qBuildEqConstBE_gates_len (b : QCircuitBuilder) (xs : List ℕ) (val : ℕ) :
    (qBuildEqConstBE b xs val).1.gates.length ≤ b.gates.length + 2 * xs.length :=
  qBuildEqVec_gates_len b xs _

private theorem prod_casesOn_eq {α β γ : Type*} (p : α × β) (f : α → β → γ) :
    Prod.casesOn p f = f p.1 p.2 := by
  cases p; rfl

private theorem prod_casesOn_map_le {α β γ : Type*} (p : α × β) (f : α → β → γ)
    (m : γ → ℕ) (R : ℕ) (h : ∀ a b, p = (a, b) → m (f a b) ≤ R) :
    m (Prod.casesOn p f) ≤ R := by
  rcases p with ⟨a, b⟩
  exact h a b rfl

theorem qBuildLtVecBE_gates_len (b : QCircuitBuilder) (xs ys : List ℕ) :
    (qBuildLtVecBE b xs ys).1.gates.length ≤ b.gates.length + 6 * xs.length := by
  dsimp only [qBuildLtVecBE]
  let step := fun (acc : QCircuitBuilder × ℕ × ℕ) (p : ℕ × ℕ) =>
    let p1 := qBuildNot acc.1 p.1
    let p2 := qBuildAnd p1.1 p1.2 p.2
    let p3 := qBuildAnd p2.1 acc.2.1 p2.2
    let p4 := qBuildOr p3.1 acc.2.2 p3.2
    let p5 := qBuildEq p4.1 p.1 p.2
    let p6 := qBuildAnd p5.1 acc.2.1 p5.2
    (p6.1, p6.2, p4.2)
  have h1 : ∀ (zs : List (ℕ × ℕ)) (acc : QCircuitBuilder × ℕ × ℕ),
      (zs.foldl step acc).1.gates.length = acc.1.gates.length + 6 * zs.length := by
    intro zs
    induction zs with
    | nil => intro acc; simp
    | cons p zs ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons]
      rw [ih (step acc p)]
      simp only [step, qBuildNot, qBuildAnd, qBuildOr, qBuildEq, qBuildGate,
        List.length_append, List.length_singleton]
      omega
  have h2 := h1 (xs.zip ys) (b, 1, 0)
  dsimp only at h2
  have hzl : (xs.zip ys).length ≤ xs.length := by simp [List.length_zip]
  have hmul : 6 * (xs.zip ys).length ≤ 6 * xs.length := Nat.mul_le_mul_left 6 hzl
  change ((xs.zip ys).foldl step (b, 1, 0)).1.gates.length ≤ b.gates.length + 6 * xs.length
  omega

theorem qBuildAddVecBE_gates_len (b : QCircuitBuilder) (xs ys : List ℕ) :
    (qBuildAddVecBE b xs ys).1.gates.length ≤ b.gates.length + 7 * xs.length ∧
    (qBuildAddVecBE b xs ys).2.length = min xs.length ys.length := by
  dsimp only [qBuildAddVecBE]
  let step := fun (acc : QCircuitBuilder × ℕ × List ℕ) (p : ℕ × ℕ) =>
    let p1 := qBuildXor acc.1 p.1 p.2
    let p2 := qBuildXor p1.1 p1.2 acc.2.1
    let p3 := qBuildAnd p2.1 p.1 p.2
    let p4 := qBuildAnd p3.1 p.1 acc.2.1
    let p5 := qBuildAnd p4.1 p.2 acc.2.1
    let p6 := qBuildOr p5.1 p3.2 p4.2
    let p7 := qBuildOr p6.1 p6.2 p5.2
    (p7.1, p7.2, acc.2.2 ++ [p2.2])
  have hz : ∀ (zs : List (ℕ × ℕ)) (acc : QCircuitBuilder × ℕ × List ℕ),
      (zs.foldl step acc).1.gates.length = acc.1.gates.length + 7 * zs.length ∧
      (zs.foldl step acc).2.2.length = acc.2.2.length + zs.length := by
    intro zs
    induction zs with
    | nil => intro acc; simp
    | cons p zs ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons]
      have hsub := ih (step acc p)
      simp only [step, qBuildXor, qBuildAnd, qBuildOr, qBuildGate, List.length_append,
        List.length_singleton] at hsub ⊢
      omega
  have hr := hz (xs.zip ys).reverse (b, 0, [])
  dsimp only at hr
  rw [List.length_reverse, List.length_zip, List.length_nil, Nat.zero_add] at hr
  have hm7 : 7 * min xs.length ys.length ≤ 7 * xs.length :=
    Nat.mul_le_mul_left 7 (Nat.min_le_left xs.length ys.length)
  change ((xs.zip ys).reverse.foldl step (b, 0, [])).1.gates.length ≤
      b.gates.length + 7 * xs.length ∧
    (((xs.zip ys).reverse.foldl step (b, 0, [])).2.2.reverse).length = min xs.length ys.length
  simp only [List.length_reverse]
  exact ⟨by omega, hr.2⟩

theorem qBuildSubVecBE_gates_len (b : QCircuitBuilder) (xs ys : List ℕ) :
    (qBuildSubVecBE b xs ys).1.gates.length ≤ b.gates.length + ys.length + 7 * xs.length ∧
    (qBuildSubVecBE b xs ys).2.length = min xs.length ys.length := by
  dsimp only [qBuildSubVecBE]
  let nStep := fun (p : QCircuitBuilder × List ℕ) (y : ℕ) =>
    let r := qBuildNot p.1 y; (r.1, p.2 ++ [r.2])
  have hn : ∀ (zs : List ℕ) (acc : QCircuitBuilder × List ℕ),
      (zs.foldl nStep acc).1.gates.length = acc.1.gates.length + zs.length ∧
      (zs.foldl nStep acc).2.length = acc.2.length + zs.length := by
    intro zs
    induction zs with
    | nil => intro acc; simp
    | cons y zs ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons]
      have hsub := ih (nStep acc y)
      simp only [nStep, qBuildNot, qBuildGate, List.length_append, List.length_singleton] at hsub ⊢
      omega
  have hn1 := hn ys (b, [])
  dsimp only at hn1
  rw [List.length_nil, Nat.zero_add] at hn1
  let step := fun (acc : QCircuitBuilder × ℕ × List ℕ) (p : ℕ × ℕ) =>
    let p1 := qBuildXor acc.1 p.1 p.2
    let p2 := qBuildXor p1.1 p1.2 acc.2.1
    let p3 := qBuildAnd p2.1 p.1 p.2
    let p4 := qBuildAnd p3.1 p.1 acc.2.1
    let p5 := qBuildAnd p4.1 p.2 acc.2.1
    let p6 := qBuildOr p5.1 p3.2 p4.2
    let p7 := qBuildOr p6.1 p6.2 p5.2
    (p7.1, p7.2, acc.2.2 ++ [p2.2])
  have hz : ∀ (zs : List (ℕ × ℕ)) (acc : QCircuitBuilder × ℕ × List ℕ),
      (zs.foldl step acc).1.gates.length = acc.1.gates.length + 7 * zs.length ∧
      (zs.foldl step acc).2.2.length = acc.2.2.length + zs.length := by
    intro zs
    induction zs with
    | nil => intro acc; simp
    | cons p zs ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons]
      have hsub := ih (step acc p)
      simp only [step, qBuildXor, qBuildAnd, qBuildOr, qBuildGate, List.length_append,
        List.length_singleton] at hsub ⊢
      omega
  let nyP := ys.foldl nStep (b, [])
  have hny1 : nyP.1.gates.length = b.gates.length + ys.length := hn1.1
  have hny2 : nyP.2.length = ys.length := hn1.2
  have hr := hz (xs.zip nyP.2).reverse (nyP.1, 1, [])
  dsimp only at hr
  rw [List.length_reverse, List.length_zip, hny2, List.length_nil, Nat.zero_add] at hr
  have hm7 : 7 * min xs.length ys.length ≤ 7 * xs.length :=
    Nat.mul_le_mul_left 7 (Nat.min_le_left xs.length ys.length)
  change ((xs.zip nyP.2).reverse.foldl step (nyP.1, 1, [])).1.gates.length ≤
      b.gates.length + ys.length + 7 * xs.length ∧
    (((xs.zip nyP.2).reverse.foldl step (nyP.1, 1, [])).2.2.reverse).length =
      min xs.length ys.length
  simp only [List.length_reverse]
  exact ⟨by omega, hr.2⟩

theorem qBuildAddConstBE_gates_len (b : QCircuitBuilder) (xs : List ℕ) (c : ℕ) :
    (qBuildAddConstBE b xs c).1.gates.length ≤ b.gates.length + 7 * xs.length ∧
    (qBuildAddConstBE b xs c).2.length = xs.length := by
  have h := qBuildAddVecBE_gates_len b xs (qBuildConstVecBE xs.length c)
  have hl : (qBuildConstVecBE xs.length c).length = xs.length := by simp [qBuildConstVecBE]
  rw [hl, Nat.min_self] at h
  exact h

theorem qBuildMulConstBE_gates_len (b : QCircuitBuilder) (xs : List ℕ) (c : ℕ) :
    (qBuildMulConstBE b xs c).1.gates.length ≤ b.gates.length + 7 * xs.length * xs.length ∧
    (qBuildMulConstBE b xs c).2.length = xs.length := by
  dsimp only [qBuildMulConstBE]
  have h : ∀ (bs : List ℕ) (b0 : QCircuitBuilder) (vec : List ℕ), vec.length = xs.length →
      let r := bs.foldl (fun (acc : QCircuitBuilder × List ℕ) bit =>
        if c.testBit bit then
          qBuildAddVecBE acc.1 acc.2
            (xs.drop bit ++ List.replicate (min bit xs.length) 0)
        else acc) (b0, vec)
      r.1.gates.length ≤ b0.gates.length + 7 * xs.length * bs.length ∧
      r.2.length = xs.length := by
    intro bs
    induction bs with
    | nil => intro b0 vec hv; simp [hv]
    | cons bit bs ih =>
      intro b0 vec hv
      simp only [List.foldl_cons, List.length_cons]
      split_ifs
      · have hsh : (xs.drop bit ++ List.replicate (min bit xs.length) 0).length = xs.length := by
          simp; omega
        have hadd := qBuildAddVecBE_gates_len b0 vec
          (xs.drop bit ++ List.replicate (min bit xs.length) 0)
        rw [hv, hsh, Nat.min_self] at hadd
        have hsub := ih
          (qBuildAddVecBE b0 vec (xs.drop bit ++ List.replicate (min bit xs.length) 0)).1
          (qBuildAddVecBE b0 vec (xs.drop bit ++ List.replicate (min bit xs.length) 0)).2 hadd.2
        have heta : ((qBuildAddVecBE b0 vec
            (xs.drop bit ++ List.replicate (min bit xs.length) 0)).1,
          (qBuildAddVecBE b0 vec
            (xs.drop bit ++ List.replicate (min bit xs.length) 0)).2) =
          qBuildAddVecBE b0 vec (xs.drop bit ++ List.replicate (min bit xs.length) 0) :=
          Prod.mk.eta
        rw [heta] at hsub
        have hmul : 7 * xs.length * (bs.length + 1) =
            7 * xs.length * bs.length + 7 * xs.length := by ring
        exact ⟨by omega, hsub.2⟩
      · have hsub := ih b0 vec hv
        have hmul : 7 * xs.length * (bs.length + 1) =
            7 * xs.length * bs.length + 7 * xs.length := by ring
        exact ⟨by omega, hsub.2⟩
  have h0 := h (List.range xs.length) b (List.replicate xs.length 0) (by simp)
  rw [List.length_range] at h0
  exact h0

theorem qBuildSelectFromArray_gates_len (b : QCircuitBuilder) (idxBits arr : List ℕ) :
    (qBuildSelectFromArray b idxBits arr).1.gates.length ≤
      b.gates.length + arr.length * (2 * idxBits.length + 2) := by
  dsimp only [qBuildSelectFromArray]
  let step := fun (p : QCircuitBuilder × List ℕ) (x : ℕ × ℕ) =>
    let r1 := qBuildEqConstBE p.1 idxBits x.2
    let r2 := qBuildAnd r1.1 r1.2 x.1
    (r2.1, p.2 ++ [r2.2])
  have h : ∀ (zs : List (ℕ × ℕ)) (acc : QCircuitBuilder × List ℕ),
      (zs.foldl step acc).1.gates.length ≤
        acc.1.gates.length + zs.length * (2 * idxBits.length + 1) ∧
      (zs.foldl step acc).2.length = acc.2.length + zs.length := by
    intro zs
    induction zs with
    | nil => intro acc; simp
    | cons x zs ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons]
      have heq := qBuildEqConstBE_gates_len acc.1 idxBits x.2
      have h1 : (qBuildAnd (qBuildEqConstBE acc.1 idxBits x.2).1
          (qBuildEqConstBE acc.1 idxBits x.2).2 x.1).1.gates.length =
          (qBuildEqConstBE acc.1 idxBits x.2).1.gates.length + 1 := by
        simp [qBuildAnd, qBuildGate]
      have hsub := ih (step acc x)
      have hst1 : (step acc x).1.gates.length ≤
          acc.1.gates.length + (2 * idxBits.length + 1) := by
        dsimp only [step]; omega
      have hst2 : (step acc x).2.length = acc.2.length + 1 := by
        dsimp only [step]; simp
      have hmul : (zs.length + 1) * (2 * idxBits.length + 1) =
          zs.length * (2 * idxBits.length + 1) + (2 * idxBits.length + 1) := by ring
      exact ⟨by omega, by omega⟩
  have hr := h arr.zipIdx (b, [])
  dsimp only at hr
  rw [List.length_zipIdx, List.length_nil, Nat.zero_add] at hr
  change (qBuildOrList (arr.zipIdx.foldl step (b, [])).1
      (arr.zipIdx.foldl step (b, [])).2).1.gates.length ≤
    b.gates.length + arr.length * (2 * idxBits.length + 2)
  rw [qFoldListPure_or, qFoldListPure_gates_len]
  have hm := hr.1
  have hl := hr.2
  rw [hl]
  have hmul : arr.length * (2 * idxBits.length + 1) + arr.length =
      arr.length * (2 * idxBits.length + 2) := by ring
  omega

theorem padBE_length (bw : ℕ) (xs : List ℕ) (h : xs.length ≤ bw) :
    (List.replicate (bw - xs.length) 0 ++ xs).length = bw := by
  simp; omega

theorem nat_clog2_le_self (n : ℕ) : Nat.clog 2 n ≤ n := by
  rcases Nat.eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
  · simp
  · exact Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := n)).le

private theorem find?_range_min (n k0 : ℕ) (p : ℕ → Bool)
    (hf : (List.range n).find? p = some k0) : ∀ j < k0, p j = false := by
  have hsp := List.find?_eq_some_iff_append.mp hf
  rcases hsp with ⟨_, pref, suf, hEq, hpref⟩
  have hlen : pref.length < (List.range n).length := by rw [hEq]; simp
  have hnr : pref.length < n := by simpa [List.length_range] using hlen
  have hg1 : (List.range n)[pref.length]? = some pref.length := by
    rw [List.getElem?_range hnr]
  have hg2 : (List.range n)[pref.length]? = some k0 := by
    rw [hEq, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
  have hkLen : pref.length = k0 := by
    have h12 := hg1.symm.trans hg2
    injection h12
  intro j hj
  have hjPref : j < pref.length := by omega
  have hjR : j < n := Nat.lt_trans hjPref hnr
  have hgj : (List.range n)[j]? = some j := by rw [List.getElem?_range hjR]
  have hgp : (List.range n)[j]? = pref[j]? := by
    rw [hEq, List.getElem?_append_left hjPref]
  have hmem : j ∈ pref := List.mem_of_getElem? (hgp.symm.trans hgj)
  simpa using hpref j hmem

theorem natRoot200_pow_le (M : ℕ) : (natRoot200 M) ^ 200 ≤ M := by
  rcases Nat.eq_zero_or_pos (natRoot200 M) with hk0 | hkpos
  · rw [hk0]; simp
  · dsimp only [natRoot200] at hkpos ⊢
    cases hfind : (List.range (M + 1)).find? (fun k => decide (M < (k + 1) ^ 200)) with
    | none =>
      exfalso
      have h1 : M < (M + 1) ^ 200 := by
        calc M < M + 1 := Nat.lt_succ_self M
          _ ≤ (M + 1) ^ 200 := Nat.le_self_pow (by decide : 200 ≠ 0) (M + 1)
      have hm := List.find?_eq_none.mp hfind M (List.mem_range.mpr (Nat.lt_succ_self M))
      simp [h1] at hm
    | some k0 =>
      simp only [hfind, Option.getD_some] at hkpos ⊢
      have hm := find?_range_min (M + 1) k0 _ hfind (k0 - 1) (Nat.sub_lt hkpos (by decide))
      have hsub : k0 - 1 + 1 = k0 := Nat.sub_add_cancel hkpos
      simp only [hsub, decide_eq_false_iff_not, not_lt] at hm
      exact hm

theorem natRoot200_pow4_le (M : ℕ) : (natRoot200 M + 2) ^ 4 ≤ 256 * (M + 2) := by
  have hk := natRoot200_pow_le M
  rcases le_or_gt (natRoot200 M) 1 with hle1 | hge2
  · calc (natRoot200 M + 2) ^ 4 ≤ 3 ^ 4 := Nat.pow_le_pow_left (by omega) 4
      _ ≤ 256 * (M + 2) := by omega
  · have hk4 : (natRoot200 M) ^ 4 ≤ (natRoot200 M) ^ 200 :=
      Nat.pow_le_pow_right (by omega) (by decide : 4 ≤ 200)
    have h2k : natRoot200 M + 2 ≤ 2 * natRoot200 M := by omega
    calc (natRoot200 M + 2) ^ 4 ≤ (2 * natRoot200 M) ^ 4 := Nat.pow_le_pow_left h2k 4
      _ = 16 * (natRoot200 M) ^ 4 := by ring
      _ ≤ 16 * M := by omega
      _ ≤ 256 * (M + 2) := by omega

private theorem poly48_le_pow2 (k : ℕ) :
    48 * (k + 2) * (10 + k) + k + 4 ≤ 2 ^ (2 * k + 14) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hmul : 48 * (k + 1 + 2) * (10 + (k + 1)) + (k + 1) + 4 ≤
        4 * (48 * (k + 2) * (10 + k) + k + 4) := by nlinarith
    have hp : 2 ^ (2 * (k + 1) + 14) = 4 * 2 ^ (2 * k + 14) := by
      have h4 : (2 : ℕ) ^ 2 = 4 := rfl
      rw [show 2 * (k + 1) + 14 = (2 * k + 14) + 2 from by omega, Nat.pow_add, h4, Nat.mul_comm]
    omega

theorem buildQStep_bw_bounds (k : ℕ) :
    let lQ := Nat.clog 2 (k + 2)
    let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
    lQ ≤ k + 2 ∧ lQ ≤ bw ∧ 2 ≤ bw ∧ bw ≤ 7 * (k + 2) := by
  intro lQ bw
  have hlQ : lQ ≤ k + 2 := nat_clog2_le_self (k + 2)
  have hclog : Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4) ≤ 2 * k + 14 := by
    apply Nat.clog_le_of_le_pow
    calc 48 * (k + 2) * (8 + lQ) + k + 4
        ≤ 48 * (k + 2) * (10 + k) + k + 4 := by
          have h8 : 8 + lQ ≤ 10 + k := by omega
          have hm : 48 * (k + 2) * (8 + lQ) ≤ 48 * (k + 2) * (10 + k) :=
            Nat.mul_le_mul_left _ h8
          omega
      _ ≤ 2 ^ (2 * k + 14) := poly48_le_pow2 k
  have hle1 : 2 * lQ + 4 ≤ 7 * (k + 2) := by omega
  have hle2 : Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4) ≤ 7 * (k + 2) := by omega
  exact ⟨hlQ, le_trans (by omega) (le_max_left _ _), le_trans (by omega) (le_max_left _ _),
    max_le hle1 hle2⟩

private theorem buildQStep_stepHead_len (b : QCircuitBuilder)
    (posW maxW nextW : List ℕ) (m0 m1 bw : ℕ)
    (h1 : posW.length = bw) (h2 : maxW.length = bw) (h3 : nextW.length = bw) :
    let nm0 := qBuildNot b m0
    let nm1 := qBuildNot nm0.1 m1
    let isL := qBuildAnd nm1.1 nm0.2 nm1.2
    let isS := qBuildAnd isL.1 nm0.2 m1
    let isR := qBuildAnd isS.1 m0 nm1.2
    let pg0 := qBuildLtVecBE isR.1 (qBuildConstVecBE bw 0) posW
    let plm := qBuildLtVecBE pg0.1 posW maxW
    let pM1 := qBuildSubVecBE plm.1 posW (qBuildConstVecBE bw 1)
    let pP1 := qBuildAddVecBE pM1.1 posW (qBuildConstVecBE bw 1)
    let eqM := qBuildEqVec pP1.1 nextW pM1.2
    let eqS := qBuildEqVec eqM.1 nextW posW
    let eqP := qBuildEqVec eqS.1 nextW pP1.2
    let okL := qBuildAndList eqP.1 [isL.2, pg0.2, eqM.2]
    let okS := qBuildAnd okL.1 isS.2 eqS.2
    let okR := qBuildAndList okS.1 [isR.2, plm.2, eqP.2]
    let okLS := qBuildOr okR.1 okL.2 okS.2
    let okF := qBuildOr okLS.1 okLS.2 okR.2
    okF.1.gates.length ≤ b.gates.length + 33 * bw + 14 := by
  intro nm0 nm1 isL isS isR pg0 plm pM1 pP1 eqM eqS eqP okL okS okR okLS okF
  have hn0 : nm0.1.gates.length = b.gates.length + 1 := by simp [nm0, qBuildNot, qBuildGate]
  have hn1 : nm1.1.gates.length = nm0.1.gates.length + 1 := by
    simp [nm1, qBuildNot, qBuildGate]
  have hiL : isL.1.gates.length = nm1.1.gates.length + 1 := by
    simp [isL, qBuildAnd, qBuildGate]
  have hiS : isS.1.gates.length = isL.1.gates.length + 1 := by
    simp [isS, qBuildAnd, qBuildGate]
  have hiR : isR.1.gates.length = isS.1.gates.length + 1 := by
    simp [isR, qBuildAnd, qBuildGate]
  have hpg := qBuildLtVecBE_gates_len isR.1 (qBuildConstVecBE bw 0) posW
  have hcb0 : (qBuildConstVecBE bw 0).length = bw := by simp [qBuildConstVecBE]
  rw [hcb0] at hpg
  change pg0.1.gates.length ≤ isR.1.gates.length + 6 * bw at hpg
  have hpl := qBuildLtVecBE_gates_len pg0.1 posW maxW
  rw [h1] at hpl
  change plm.1.gates.length ≤ pg0.1.gates.length + 6 * bw at hpl
  have hpM := qBuildSubVecBE_gates_len plm.1 posW (qBuildConstVecBE bw 1)
  have hcb1 : (qBuildConstVecBE bw 1).length = bw := by simp [qBuildConstVecBE]
  rw [h1, hcb1] at hpM
  have hpM1 : pM1.1.gates.length ≤ plm.1.gates.length + bw + 7 * bw := hpM.1
  have hpP := qBuildAddVecBE_gates_len pM1.1 posW (qBuildConstVecBE bw 1)
  rw [h1] at hpP
  have hpP1 : pP1.1.gates.length ≤ pM1.1.gates.length + 7 * bw := hpP.1
  have heqM := qBuildEqVec_gates_len pP1.1 nextW pM1.2
  rw [h3] at heqM
  change eqM.1.gates.length ≤ pP1.1.gates.length + 2 * bw at heqM
  have heqS := qBuildEqVec_gates_len eqM.1 nextW posW
  rw [h3] at heqS
  change eqS.1.gates.length ≤ eqM.1.gates.length + 2 * bw at heqS
  have heqP := qBuildEqVec_gates_len eqS.1 nextW pP1.2
  rw [h3] at heqP
  change eqP.1.gates.length ≤ eqS.1.gates.length + 2 * bw at heqP
  have hoL : okL.1.gates.length = eqP.1.gates.length + 3 := by
    dsimp only [okL]; rw [qFoldListPure_and, qFoldListPure_gates_len]; simp
  have hoS : okS.1.gates.length = okL.1.gates.length + 1 := by
    simp [okS, qBuildAnd, qBuildGate]
  have hoR : okR.1.gates.length = okS.1.gates.length + 3 := by
    dsimp only [okR]; rw [qFoldListPure_and, qFoldListPure_gates_len]; simp
  have hoLS : okLS.1.gates.length = okR.1.gates.length + 1 := by
    simp [okLS, qBuildOr, qBuildGate]
  have hoF : okF.1.gates.length = okLS.1.gates.length + 1 := by
    simp [okF, qBuildOr, qBuildGate]
  omega

private theorem buildQStep_stepHead_cases_len (b : QCircuitBuilder)
    (posW maxW nextW : List ℕ) (m0 m1 bw : ℕ)
    (h1 : posW.length = bw) (h2 : maxW.length = bw) (h3 : nextW.length = bw) :
    (let (bi1, nm0) := qBuildNot b m0
     let (bi2, nm1) := qBuildNot bi1 m1
     let (bi3, isL) := qBuildAnd bi2 nm0 nm1
     let (bi4, isS) := qBuildAnd bi3 nm0 m1
     let (bi5, isR) := qBuildAnd bi4 m0 nm1
     let (bi6, pg0) := qBuildLtVecBE bi5 (qBuildConstVecBE bw 0) posW
     let (bi7, plm) := qBuildLtVecBE bi6 posW maxW
     let (bi8, pM1) := qBuildSubVecBE bi7 posW (qBuildConstVecBE bw 1)
     let (bi9, pP1) := qBuildAddVecBE bi8 posW (qBuildConstVecBE bw 1)
     let (bi10, eqM) := qBuildEqVec bi9 nextW pM1
     let (bi11, eqS) := qBuildEqVec bi10 nextW posW
     let (bi12, eqP) := qBuildEqVec bi11 nextW pP1
     let (bi13, okL) := qBuildAndList bi12 [isL, pg0, eqM]
     let (bi14, okS) := qBuildAnd bi13 isS eqS
     let (bi15, okR) := qBuildAndList bi14 [isR, plm, eqP]
     let (bi16, okLS) := qBuildOr bi15 okL okS
     qBuildOr bi16 okLS okR).1.gates.length ≤ b.gates.length + 33 * bw + 14 := by
  have hcb0 : (qBuildConstVecBE bw 0).length = bw := by simp [qBuildConstVecBE]
  have hcb1 : (qBuildConstVecBE bw 1).length = bw := by simp [qBuildConstVecBE]
  cases h1e : qBuildNot b m0 with | mk bi1 nm0 =>
  dsimp only
  have hb1 : bi1.gates.length = b.gates.length + 1 := by
    have h := congrArg Prod.fst h1e; dsimp only at h
    rw [← h]; simp [qBuildNot, qBuildGate]
  cases h2e : qBuildNot bi1 m1 with | mk bi2 nm1 =>
  dsimp only
  have hb2 : bi2.gates.length = bi1.gates.length + 1 := by
    have h := congrArg Prod.fst h2e; dsimp only at h
    rw [← h]; simp [qBuildNot, qBuildGate]
  cases h3e : qBuildAnd bi2 nm0 nm1 with | mk bi3 isL =>
  dsimp only
  have hb3 : bi3.gates.length = bi2.gates.length + 1 := by
    have h := congrArg Prod.fst h3e; dsimp only at h
    rw [← h]; simp [qBuildAnd, qBuildGate]
  cases h4e : qBuildAnd bi3 nm0 m1 with | mk bi4 isS =>
  dsimp only
  have hb4 : bi4.gates.length = bi3.gates.length + 1 := by
    have h := congrArg Prod.fst h4e; dsimp only at h
    rw [← h]; simp [qBuildAnd, qBuildGate]
  cases h5e : qBuildAnd bi4 m0 nm1 with | mk bi5 isR =>
  dsimp only
  have hb5 : bi5.gates.length = bi4.gates.length + 1 := by
    have h := congrArg Prod.fst h5e; dsimp only at h
    rw [← h]; simp [qBuildAnd, qBuildGate]
  cases h6e : qBuildLtVecBE bi5 (qBuildConstVecBE bw 0) posW with | mk bi6 pg0 =>
  dsimp only
  have hb6 : bi6.gates.length ≤ bi5.gates.length + 6 * bw := by
    have ht := qBuildLtVecBE_gates_len bi5 (qBuildConstVecBE bw 0) posW
    rw [h6e, hcb0] at ht; exact ht
  cases h7e : qBuildLtVecBE bi6 posW maxW with | mk bi7 plm =>
  dsimp only
  have hb7 : bi7.gates.length ≤ bi6.gates.length + 6 * bw := by
    have ht := qBuildLtVecBE_gates_len bi6 posW maxW
    rw [h7e, h1] at ht; exact ht
  cases h8e : qBuildSubVecBE bi7 posW (qBuildConstVecBE bw 1) with | mk bi8 pM1 =>
  dsimp only
  have hb8 : bi8.gates.length ≤ bi7.gates.length + bw + 7 * bw := by
    have ht := (qBuildSubVecBE_gates_len bi7 posW (qBuildConstVecBE bw 1)).1
    rw [h8e, h1, hcb1] at ht; exact ht
  cases h9e : qBuildAddVecBE bi8 posW (qBuildConstVecBE bw 1) with | mk bi9 pP1 =>
  dsimp only
  have hb9 : bi9.gates.length ≤ bi8.gates.length + 7 * bw := by
    have ht := (qBuildAddVecBE_gates_len bi8 posW (qBuildConstVecBE bw 1)).1
    rw [h9e, h1] at ht; exact ht
  cases h10e : qBuildEqVec bi9 nextW pM1 with | mk bi10 eqM =>
  dsimp only
  have hb10 : bi10.gates.length ≤ bi9.gates.length + 2 * bw := by
    have ht := qBuildEqVec_gates_len bi9 nextW pM1
    rw [h10e, h3] at ht; exact ht
  cases h11e : qBuildEqVec bi10 nextW posW with | mk bi11 eqS =>
  dsimp only
  have hb11 : bi11.gates.length ≤ bi10.gates.length + 2 * bw := by
    have ht := qBuildEqVec_gates_len bi10 nextW posW
    rw [h11e, h3] at ht; exact ht
  cases h12e : qBuildEqVec bi11 nextW pP1 with | mk bi12 eqP =>
  dsimp only
  have hb12 : bi12.gates.length ≤ bi11.gates.length + 2 * bw := by
    have ht := qBuildEqVec_gates_len bi11 nextW pP1
    rw [h12e, h3] at ht; exact ht
  cases h13e : qBuildAndList bi12 [isL, pg0, eqM] with | mk bi13 okL =>
  dsimp only
  have hb13 : bi13.gates.length = bi12.gates.length + 3 := by
    have h := congrArg Prod.fst h13e; dsimp only at h
    rw [← h, qFoldListPure_and, qFoldListPure_gates_len]; simp
  cases h14e : qBuildAnd bi13 isS eqS with | mk bi14 okS =>
  dsimp only
  have hb14 : bi14.gates.length = bi13.gates.length + 1 := by
    have h := congrArg Prod.fst h14e; dsimp only at h
    rw [← h]; simp [qBuildAnd, qBuildGate]
  cases h15e : qBuildAndList bi14 [isR, plm, eqP] with | mk bi15 okR =>
  dsimp only
  have hb15 : bi15.gates.length = bi14.gates.length + 3 := by
    have h := congrArg Prod.fst h15e; dsimp only at h
    rw [← h, qFoldListPure_and, qFoldListPure_gates_len]; simp
  cases h16e : qBuildOr bi15 okL okS with | mk bi16 okLS =>
  dsimp only
  have hb16 : bi16.gates.length = bi15.gates.length + 1 := by
    have h := congrArg Prod.fst h16e; dsimp only at h
    rw [← h]; simp [qBuildOr, qBuildGate]
  have hb17 : (qBuildOr bi16 okLS okR).1.gates.length = bi16.gates.length + 1 := by
    simp [qBuildOr, qBuildGate]
  omega

private theorem buildQStep_padFold_len (b : QCircuitBuilder) (bw k : ℕ)
    (totW : List ℕ) (htot : totW.length = bw) (wfn : ℕ → ℕ) (init : ℕ) :
    ((List.range k).foldl (fun (acc : QCircuitBuilder × ℕ) i =>
      let (bi, iGeTot) := qBuildLtVecBE acc.1 totW (qBuildConstVecBE bw (i + 1))
      let (bi2, nj) := qBuildNot bi (wfn i)
      let (bi3, niGe) := qBuildNot bi2 iGeTot
      let (bi4, okI) := qBuildOr bi3 niGe nj
      let (bi5, okAll) := qBuildAnd bi4 acc.2 okI
      (bi5, okAll)) (b, init)).1.gates.length ≤ b.gates.length + k * (6 * bw + 4) := by
  let step := fun (acc : QCircuitBuilder × ℕ) (i : ℕ) =>
    let p1 := qBuildLtVecBE acc.1 totW (qBuildConstVecBE bw (i + 1))
    let p2 := qBuildNot p1.1 (wfn i)
    let p3 := qBuildNot p2.1 p1.2
    let p4 := qBuildOr p3.1 p3.2 p2.2
    let p5 := qBuildAnd p4.1 acc.2 p4.2
    (p5.1, p5.2)
  have hgen : ∀ (xs : List ℕ) (acc : QCircuitBuilder × ℕ),
      (xs.foldl step acc).1.gates.length ≤ acc.1.gates.length + xs.length * (6 * bw + 4) := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons]
      have hlt := qBuildLtVecBE_gates_len acc.1 totW (qBuildConstVecBE bw (x + 1))
      rw [htot] at hlt
      have hstep : (step acc x).1.gates.length ≤ acc.1.gates.length + (6 * bw + 4) := by
        dsimp only [step]
        simp only [qBuildNot, qBuildOr, qBuildAnd, qBuildGate, List.length_append,
          List.length_singleton]
        omega
      have hsub := ih (step acc x)
      have hmul : (xs.length + 1) * (6 * bw + 4) =
          xs.length * (6 * bw + 4) + (6 * bw + 4) := by ring
      omega
  simpa [List.length_range] using hgen (List.range k) (b, init)

private theorem buildQStep_entFold_len (b : QCircuitBuilder) (n k bw : ℕ)
    (entOff jobSlice : List ℕ) (he : entOff.length = bw) (hj : jobSlice.length = k) :
    ((List.range n).foldl (fun (acc : QCircuitBuilder × List ℕ) j =>
      let (bi, offJ) := qBuildAddConstBE acc.1 entOff j
      let (bi2, bitJ) := qBuildSelectFromArray bi offJ jobSlice
      (bi2, acc.2 ++ [bitJ])) (b, [])).1.gates.length ≤
      b.gates.length + n * (7 * bw + k * (2 * bw + 2)) := by
  let step := fun (acc : QCircuitBuilder × List ℕ) (j : ℕ) =>
    let p1 := qBuildAddConstBE acc.1 entOff j
    let p2 := qBuildSelectFromArray p1.1 p1.2 jobSlice
    (p2.1, acc.2 ++ [p2.2])
  have hgen : ∀ (xs : List ℕ) (acc : QCircuitBuilder × List ℕ),
      (xs.foldl step acc).1.gates.length ≤
        acc.1.gates.length + xs.length * (7 * bw + k * (2 * bw + 2)) := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons]
      have ha := qBuildAddConstBE_gates_len acc.1 entOff x
      rw [he] at ha
      have hs := qBuildSelectFromArray_gates_len
        (qBuildAddConstBE acc.1 entOff x).1 (qBuildAddConstBE acc.1 entOff x).2 jobSlice
      rw [ha.2, hj] at hs
      have hstep : (step acc x).1.gates.length ≤
          acc.1.gates.length + (7 * bw + k * (2 * bw + 2)) := by
        dsimp only [step]; omega
      have hsub := ih (step acc x)
      have hmul : (xs.length + 1) * (7 * bw + k * (2 * bw + 2)) =
          xs.length * (7 * bw + k * (2 * bw + 2)) + (7 * bw + k * (2 * bw + 2)) := by ring
      omega
  simpa [List.length_range] using hgen (List.range n) (b, [])

private theorem buildQStep_wtFold_len (b : QCircuitBuilder) (n bw : ℕ)
    (uKHW : List ℕ) (hu : uKHW.length = bw) (ww0 ww1 : ℕ) (uWt vWt : ℕ → ℕ) (init : ℕ) :
    ((List.range n).foldl (fun (acc : QCircuitBuilder × ℕ) c =>
      let (bi1, atKh) := qBuildEqConstBE acc.1 uKHW c
      let (bi2, expHi) := qBuildMux bi1 atKh ww0 (uWt (2 * c))
      let (bi3, expLo) := qBuildMux bi2 atKh ww1 (uWt (2 * c + 1))
      let (bi4, okHi) := qBuildEq bi3 (vWt (2 * c)) expHi
      let (bi5, okLo) := qBuildEq bi4 (vWt (2 * c + 1)) expLo
      let (bi6, okC) := qBuildAnd bi5 okHi okLo
      let (bi7, okAll) := qBuildAnd bi6 acc.2 okC
      (bi7, okAll)) (b, init)).1.gates.length ≤ b.gates.length + n * (2 * bw + 12) := by
  let step := fun (acc : QCircuitBuilder × ℕ) (c : ℕ) =>
    let p1 := qBuildEqConstBE acc.1 uKHW c
    let p2 := qBuildMux p1.1 p1.2 ww0 (uWt (2 * c))
    let p3 := qBuildMux p2.1 p1.2 ww1 (uWt (2 * c + 1))
    let p4 := qBuildEq p3.1 (vWt (2 * c)) p2.2
    let p5 := qBuildEq p4.1 (vWt (2 * c + 1)) p3.2
    let p6 := qBuildAnd p5.1 p4.2 p5.2
    let p7 := qBuildAnd p6.1 acc.2 p6.2
    (p7.1, p7.2)
  have hgen : ∀ (xs : List ℕ) (acc : QCircuitBuilder × ℕ),
      (xs.foldl step acc).1.gates.length ≤ acc.1.gates.length + xs.length * (2 * bw + 12) := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons c xs ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons]
      have heq := qBuildEqConstBE_gates_len acc.1 uKHW c
      rw [hu] at heq
      have hm1 := qBuildMux_gates_len (qBuildEqConstBE acc.1 uKHW c).1
        (qBuildEqConstBE acc.1 uKHW c).2 ww0 (uWt (2 * c))
      have hm2 := qBuildMux_gates_len
        (qBuildMux (qBuildEqConstBE acc.1 uKHW c).1 (qBuildEqConstBE acc.1 uKHW c).2 ww0
          (uWt (2 * c))).1
        (qBuildEqConstBE acc.1 uKHW c).2 ww1 (uWt (2 * c + 1))
      have hstep : (step acc c).1.gates.length ≤ acc.1.gates.length + (2 * bw + 12) := by
        dsimp only [step]
        simp only [qBuildEq, qBuildAnd, qBuildGate, List.length_append, List.length_singleton]
        omega
      have hsub := ih (step acc c)
      have hmul : (xs.length + 1) * (2 * bw + 12) =
          xs.length * (2 * bw + 12) + (2 * bw + 12) := by ring
      omega
  simpa [List.length_range] using hgen (List.range n) (b, init)


end T5Model

section UnpackFieldQuery

/-- Unpack `(b + 1) * m` bits at `bitsPtr` into newly allocated `outPtr` of length `b + 1`:
`outPtr[0..b-1] = xPt`, `outPtr[b] = uVal`.
Locals (`K = 7`): `0: m`, `1: b`, `2: bitsPtr`, `3: outPtr`, `4: slot`, `5: bit`, `6: acc`. -/
def ufqAllocExpr : MiniExpr 7 := .bin .add (.var 1) (.const 1)
def ufqOuterCond : MiniExpr 7 := .bin .lt (.var 4) (.bin .add (.var 1) (.const 1))
def ufqInnerCond : MiniExpr 7 := .bin .lt (.var 5) (.var 0)
def ufqIdxExpr : MiniExpr 7 :=
  .bin .add (.var 2) (.bin .add (.bin .mul (.var 4) (.var 0)) (.var 5))
def ufqAccExpr : MiniExpr 7 :=
  .bin .add (.var 6) (.bin .mul (.load ufqIdxExpr) (.bin .shl (.const 1) (.var 5)))
def ufqStoreAddr : MiniExpr 7 := .bin .add (.var 3) (.var 4)

def ufqInnerStep : List MiniInstr :=
  seqMini (seqMini (ufqAccExpr.compile 0) (setLocalProg 0 6))
    (seqMini ((MiniExpr.bin .add (.var 5) (.const 1) : MiniExpr 7).compile 0)
      (setLocalProg 0 5))

def ufqInnerLoop : List MiniInstr :=
  whileMini (ufqInnerCond.compile 0) ufqInnerStep

def ufqOuterStep : List MiniInstr :=
  seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 7).compile 0) (setLocalProg 0 6))
    (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 7).compile 0) (setLocalProg 0 5))
      (seqMini ufqInnerLoop
        (seqMini (seqMini (ufqStoreAddr.compile 0)
            (seqMini ((MiniExpr.var 6 : MiniExpr 7).compile 1) [⟨.store, 0⟩]))
          (seqMini ((MiniExpr.bin .add (.var 4) (.const 1) : MiniExpr 7).compile 0)
            (setLocalProg 0 4)))))

def ufqOuterLoop : List MiniInstr :=
  whileMini (ufqOuterCond.compile 0) ufqOuterStep

def unpackFieldQueryBody : List MiniInstr :=
  seqMini (seqMini (ufqAllocExpr.compile 0) (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 3)))
    (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 7).compile 0) (setLocalProg 0 4))
      (seqMini ufqOuterLoop
        (seqMini ((MiniExpr.var 3 : MiniExpr 7).compile 0) freeFrameProg)))

def unpackFieldQueryCode : List MiniInstr :=
  seqMini (allocFrameProg 3 7) unpackFieldQueryBody

def ufqInnerStepMem : ℕ := 120
def ufqInnerStepTime : ℕ := 54
def ufqOuterStepMem (m : ℕ) : ℕ := 140 + (m + 1) * ufqInnerStepMem
def ufqOuterStepTime (m : ℕ) : ℕ := 60 + (m + 1) * 65
def ufqBodyMem (m b : ℕ) : ℕ := b + 1 + 100 + (b + 2) * ufqOuterStepMem m
def ufqBodyTime (m b : ℕ) : ℕ := 40 + (b + 2) * (ufqOuterStepTime m + 20) + 20
def ufqMem (m b : ℕ) : ℕ := 7 + 4 + 14 * 3 + ufqBodyMem m b
def ufqTime (m b : ℕ) : ℕ := 2 + 6 * 3 + ufqBodyTime m b

def ufqEnv (m b bitsPtr outPtr slot bit acc : ℕ) : Fin 7 → ℕ
  | ⟨0, _⟩ => m
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => bitsPtr
  | ⟨3, _⟩ => outPtr
  | ⟨4, _⟩ => slot
  | ⟨5, _⟩ => bit
  | ⟨6, _⟩ => acc

private theorem ufqEnv_upd (m b bitsPtr outPtr slot bit acc : ℕ) :
    Function.update (ufqEnv m b bitsPtr outPtr slot bit acc) 3 outPtr =
      ufqEnv m b bitsPtr outPtr slot bit acc ∧
    Function.update (ufqEnv m b bitsPtr outPtr slot bit acc) 4 slot =
      ufqEnv m b bitsPtr outPtr slot bit acc ∧
    Function.update (ufqEnv m b bitsPtr outPtr slot bit acc) 5 bit =
      ufqEnv m b bitsPtr outPtr slot bit acc ∧
    Function.update (ufqEnv m b bitsPtr outPtr slot bit acc) 6 acc =
      ufqEnv m b bitsPtr outPtr slot bit acc := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext j <;> fin_cases j <;> rfl

private theorem ufqInnerStep_fold (m b : ℕ) (y : Fin ((b + 1) * m) → Bool) (slot : ℕ)
    (hslot : slot < b + 1) :
    ∀ k ≤ m,
      ((List.finRange m).take k).foldl (fun acc (bit : Fin m) =>
        if h : slot * m + bit.val < (b + 1) * m then
          if y ⟨slot * m + bit.val, h⟩ then acc + 2 ^ bit.val else acc
        else acc) 0 < 2 ^ k := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hkm : k < m := by omega
    rw [List.take_succ_eq_append_getElem (by simpa using hkm), List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    have hprev := ih (by omega)
    have hget : ((List.finRange m)[k]'(by simpa using hkm)).val = k := by simp
    have hlt : slot * m + ((List.finRange m)[k]'(by simpa using hkm)).val < (b + 1) * m := by
      rw [hget]; nlinarith
    rw [dif_pos hlt]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    cases hbit : y ⟨slot * m + ((List.finRange m)[k]'(by simpa using hkm)).val, hlt⟩
    · simp; omega
    · simp only [↓reduceIte, hget]; omega

private theorem ufqInnerStep_fold_succ (m b : ℕ) (y : Fin ((b + 1) * m) → Bool) (slot k : ℕ)
    (hslot : slot < b + 1) (hk : k < m) :
    ((List.finRange m).take (k + 1)).foldl (fun acc (bit : Fin m) =>
      if h : slot * m + bit.val < (b + 1) * m then
        if y ⟨slot * m + bit.val, h⟩ then acc + 2 ^ bit.val else acc
      else acc) 0 =
    ((List.finRange m).take k).foldl (fun acc (bit : Fin m) =>
      if h : slot * m + bit.val < (b + 1) * m then
        if y ⟨slot * m + bit.val, h⟩ then acc + 2 ^ bit.val else acc
      else acc) 0 +
      (if y ⟨slot * m + k, by nlinarith⟩ then 1 else 0) * 2 ^ k := by
  rw [List.take_succ_eq_append_getElem (by simpa using hk), List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  have hget : ((List.finRange m)[k]'(by simpa using hk)).val = k := by simp
  have hlt : slot * m + ((List.finRange m)[k]'(by simpa using hk)).val < (b + 1) * m := by
    rw [hget]; nlinarith
  rw [dif_pos hlt]
  have hfe : (⟨slot * m + ((List.finRange m)[k]'(by simpa using hk)).val, hlt⟩ :
      Fin ((b + 1) * m)) = ⟨slot * m + k, by nlinarith⟩ := by
    ext; exact congrArg (slot * m + ·) hget
  cases hy : y ⟨slot * m + ((List.finRange m)[k]'(by simpa using hk)).val, hlt⟩
  · have hy2 : y ⟨slot * m + k, by nlinarith⟩ = false := by rw [← hfe]; exact hy
    simp [hy2]
  · have hy2 : y ⟨slot * m + k, by nlinarith⟩ = true := by rw [← hfe]; exact hy
    simp [hy2]

def UnpackFieldQueryPre (cfg : MiniCfg) (m0 : List ℕ) (args : List ℕ) : Prop :=
  ∃ m b bitsPtr, args = [m, b, bitsPtr] ∧
    m < cfg.W ∧ (b + 1) * m < 2 ^ cfg.W ∧ b + 1 < 2 ^ cfg.W ∧
    bitsPtr + (b + 1) * m < 2 ^ cfg.W ∧
    (∀ idx, idx < (b + 1) * m → bitsPtr + idx < m0.length ∧ bitsPtr + idx ≠ cfg.M ∧
      m0.getD (bitsPtr + idx) 0 < 2)

def UnpackFieldQueryPost (cfg : MiniCfg) (m0 args m' res : List ℕ) : Prop :=
  ∃ m b bitsPtr outPtr, args = [m, b, bitsPtr] ∧ res = [outPtr] ∧
    cfg.minAddr ≤ outPtr ∧ outPtr + (b + 1) < m'.length ∧ outPtr + (b + 1) < 2 ^ cfg.W ∧
    (∀ j, j < b + 1 → outPtr + j < m'.length ∧ outPtr + j ≠ cfg.M) ∧
    ((∀ idx, idx < (b + 1) * m → bitsPtr + idx < m0.length ∧ bitsPtr + idx ≠ cfg.M ∧
        m0.getD (bitsPtr + idx) 0 < 2) →
      let y : Fin ((b + 1) * m) → Bool := fun idx => decide (m0.getD (bitsPtr + idx.val) 0 = 1)
      let resPair := unpackFieldQuery m b y
      (∀ j (hj : j < b), m'.getD (outPtr + j) 0 = resPair.1 ⟨j, hj⟩) ∧
      m'.getD (outPtr + b) 0 = resPair.2)

theorem unpackFieldQueryPre_frameFalse {cfg : MiniCfg} {m0 m1 : MiniState} {args : List ℕ}
    (hfr : MemFrame cfg.M (fun _ => False) m0 m1)
    (hp : UnpackFieldQueryPre cfg m0.mem args) :
    UnpackFieldQueryPre cfg m1.mem args := by
  rcases hp with ⟨m, b, bitsPtr, ha, hmW, hbmW, hbW, hpbW, hbits⟩
  refine ⟨m, b, bitsPtr, ha, hmW, hbmW, hbW, hpbW, fun idx hidx => ?_⟩
  have hg := memFrame_false_range_getD hfr
    (fun u hu => ⟨(hbits u hu).1, (hbits u hu).2.1⟩) idx hidx
  exact ⟨hg.1, hg.2.1, by rw [hg.2.2]; exact (hbits idx hidx).2.2⟩

theorem unpackFieldQueryPre_callPush {cfg : MiniCfg} {m : MiniState} {args : List ℕ} {pc0 : ℕ}
    (_hm : m.mem.length + 2 ≤ cfg.maxMem)
    (hp : UnpackFieldQueryPre cfg m.mem args) :
    UnpackFieldQueryPre cfg (miniCallPush cfg.M (pc0 + 1) m).mem args := by
  rcases hp with ⟨m', b, bitsPtr, ha, hmW, hbmW, hbW, hpbW, hbits⟩
  refine ⟨m', b, bitsPtr, ha, hmW, hbmW, hbW, hpbW, fun idx hidx => ?_⟩
  have hg := (miniCallPush_range_getD (M := cfg.M) (v := pc0 + 1) (m := m)
    (fun u hu => ⟨(hbits u hu).1, (hbits u hu).2.1⟩)).2 idx hidx
  exact ⟨hg.1, hg.2.1, by rw [hg.2.2]; exact (hbits idx hidx).2.2⟩

theorem unpackFieldQueryPost_frame {cfg : MiniCfg} {m0 m1 m2 : MiniState} {args res : List ℕ}
    (h01 : MemFrame cfg.M (fun _ => False) m0 m1)
    (hp : UnpackFieldQueryPost cfg m1.mem args m2.mem res) :
    UnpackFieldQueryPost cfg m0.mem args m2.mem res := by
  rcases hp with ⟨m, b, bitsPtr, outPtr, ha, hr, hmin, hlen, hW, hrange, hval⟩
  refine ⟨m, b, bitsPtr, outPtr, ha, hr, hmin, hlen, hW, hrange, fun hbits => ?_⟩
  have hbits1 : ∀ idx, idx < (b + 1) * m → bitsPtr + idx < m1.mem.length ∧
      bitsPtr + idx ≠ cfg.M ∧ m1.mem.getD (bitsPtr + idx) 0 < 2 := fun idx hidx => by
    have hg := memFrame_false_range_getD h01
      (fun u hu => ⟨(hbits u hu).1, (hbits u hu).2.1⟩) idx hidx
    exact ⟨hg.1, hg.2.1, by rw [hg.2.2]; exact (hbits idx hidx).2.2⟩
  have hv := hval hbits1
  have hyEq : (fun idx : Fin ((b + 1) * m) => decide (m1.mem.getD (bitsPtr + idx.1) 0 = 1)) =
      fun idx : Fin ((b + 1) * m) => decide (m0.mem.getD (bitsPtr + idx.1) 0 = 1) := by
    funext idx
    have hg := (memFrame_false_range_getD h01
      (fun u hu => ⟨(hbits u hu).1, (hbits u hu).2.1⟩) idx.1 idx.2).2.2
    rw [hg]
  dsimp only
  rw [← hyEq]
  exact hv

private def ufqAccAt (m bV : ℕ) (y : Fin ((bV + 1) * m) → Bool) (slot k : ℕ) : ℕ :=
  ((List.finRange m).take k).foldl (fun acc (bit : Fin m) =>
    if h : slot * m + bit.val < (bV + 1) * m then
      if y ⟨slot * m + bit.val, h⟩ then acc + 2 ^ bit.val else acc
    else acc) 0

private theorem unpackFieldQuery_outerStep {lib : List MiniInstr} {cfg : MiniCfg}
    {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {m bV bitsPtr outPtr slot bit acc : ℕ} {y : Fin ((bV + 1) * m) → Bool}
    (hmW : m < cfg.W) (hbmW : (bV + 1) * m < 2 ^ cfg.W) (hbW : bV + 1 < 2 ^ cfg.W)
    (hpbW : bitsPtr + (bV + 1) * m < 2 ^ cfg.W) (hfpS0 : fp + 7 ≤ s0.mem.length)
    (hslot : slot < bV + 1) (hs0Max : s0.mem.length + ufqBodyMem m bV ≤ cfg.maxMem)
    (hbitsS0 : ∀ idx, idx < (bV + 1) * m → bitsPtr + idx < s0.mem.length ∧
      bitsPtr + idx ≠ cfg.M ∧ s0.mem.getD (bitsPtr + idx) 0 < 2)
    (hyMem : ∀ {s : MiniState} {slot' bit' acc' Δ' : ℕ},
      FrameInv cfg (fun a => Mut a ∨ (outPtr ≤ a ∧ a < outPtr + (bV + 1))) dataBits witBits
        fp 7 s0 (ufqEnv m bV bitsPtr outPtr slot' bit' acc') vs cs Δ' s →
      ∀ idx : Fin ((bV + 1) * m),
        s.mem.getD (bitsPtr + idx.val) 0 = if y idx then 1 else 0)
    (hPresMem : ∀ {s s' : MiniState} {slot0 : ℕ},
      outPtr + (bV + 1) < s.mem.length → cfg.minAddr ≤ outPtr →
      (∀ j, j < slot0 → s.mem.getD (outPtr + j) 0 = ufqAccAt m bV y j m) →
      slot0 ≤ bV + 1 → MemFrame cfg.M (fun _ => False) s s' →
      outPtr + (bV + 1) < s'.mem.length ∧
      (∀ j, j < slot0 → s'.mem.getD (outPtr + j) 0 = ufqAccAt m bV y j m)) :
    MiniStateOk lib ufqOuterStep cfg dataBits witBits
      (fun s => s0.mem.length ≤ outPtr ∧ outPtr + (bV + 1) < s.mem.length ∧
        (∀ j, j < slot → s.mem.getD (outPtr + j) 0 = ufqAccAt m bV y j m) ∧
        FrameInv cfg (fun a => Mut a ∨ (outPtr ≤ a ∧ a < outPtr + (bV + 1))) dataBits witBits
          fp 7 s0 (ufqEnv m bV bitsPtr outPtr slot bit acc) vs cs
          (bV + 40 + slot * ufqOuterStepMem m + 22) s)
      (fun s =>
        (∃ slot' bit' acc',
          slot' ≤ bV + 1 ∧ s0.mem.length ≤ outPtr ∧ outPtr + (bV + 1) < s.mem.length ∧
          (∀ j, j < slot' → s.mem.getD (outPtr + j) 0 = ufqAccAt m bV y j m) ∧
          FrameInv cfg (fun a => Mut a ∨ (outPtr ≤ a ∧ a < outPtr + (bV + 1))) dataBits witBits
            fp 7 s0 (ufqEnv m bV bitsPtr outPtr slot' bit' acc') vs cs
            (bV + 40 + slot' * ufqOuterStepMem m) s) ∧
        (bV + 1 - readEnv fp 7 s 4) < bV + 1 - slot)
      (ufqOuterStepTime m) := by
  let accAt := ufqAccAt m bV y
  have h0W : 0 < 2 ^ cfg.W := Nat.two_pow_pos _
  have h1W : 1 < 2 ^ cfg.W :=
    lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  let Mut' : ℕ → Prop := fun a => Mut a ∨ (outPtr ≤ a ∧ a < outPtr + (bV + 1))
  let Δ0 := bV + 40 + slot * ufqOuterStepMem m + 22
  have hSlotBd : (slot + 2) * ufqOuterStepMem m ≤ (bV + 2) * ufqOuterStepMem m :=
    Nat.mul_le_mul_right _ (by omega)
  have hSlotExp : (slot + 2) * ufqOuterStepMem m =
      slot * ufqOuterStepMem m + 2 * ufqOuterStepMem m := by ring
  have h2Ufq : 2 * ufqOuterStepMem m = 520 + 2 * m * ufqInnerStepMem := by
    dsimp only [ufqOuterStepMem, ufqInnerStepMem]; ring
  have hBudSlot : s0.mem.length + bV + 101 + slot * ufqOuterStepMem m + 520 +
      2 * m * ufqInnerStepMem ≤ cfg.maxMem := by
    dsimp only [ufqBodyMem] at hs0Max; omega
  have hPresMemF : ∀ {s s' : MiniState} {slot0 : ℕ},
      s0.mem.length ≤ outPtr → outPtr + (bV + 1) < s.mem.length → cfg.minAddr ≤ outPtr →
      (∀ j, j < slot0 → s.mem.getD (outPtr + j) 0 = accAt j m) →
      slot0 ≤ bV + 1 → MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 7) s s' →
      outPtr + (bV + 1) < s'.mem.length ∧
      (∀ j, j < slot0 → s'.mem.getD (outPtr + j) 0 = accAt j m) := by
    intro s s' slot0 hout hsLen hmin hmem hle hfr
    refine ⟨lt_of_lt_of_le hsLen hfr.1, fun j hj => ?_⟩
    have hlt : outPtr + j < s.mem.length := by omega
    have hneF : ¬ (fp ≤ outPtr + j ∧ outPtr + j < fp + 7) := by omega
    have hneM : outPtr + j ≠ cfg.M := by have := cfg.minAddr_ge; omega
    have hg := hfr.2 (outPtr + j) hlt hneF hneM
    rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD, hmem j hj]
  let PEntry : MiniState → Prop := fun s =>
    s0.mem.length ≤ outPtr ∧ outPtr + (bV + 1) < s.mem.length ∧
    (∀ j, j < slot → s.mem.getD (outPtr + j) 0 = accAt j m) ∧
    FrameInv cfg Mut' dataBits witBits fp 7 s0 (ufqEnv m bV bitsPtr outPtr slot bit acc)
      vs cs Δ0 s
  let S1 : MiniState → Prop := fun s =>
    s0.mem.length ≤ outPtr ∧ outPtr + (bV + 1) < s.mem.length ∧
    (∀ j, j < slot → s.mem.getD (outPtr + j) 0 = accAt j m) ∧
    FrameInv cfg Mut' dataBits witBits fp 7 s0 (ufqEnv m bV bitsPtr outPtr slot bit 0)
      vs cs (Δ0 + 12) s
  let S2 : MiniState → Prop := fun s =>
    s0.mem.length ≤ outPtr ∧ outPtr + (bV + 1) < s.mem.length ∧
    (∀ j, j < slot → s.mem.getD (outPtr + j) 0 = accAt j m) ∧
    FrameInv cfg Mut' dataBits witBits fp 7 s0 (ufqEnv m bV bitsPtr outPtr slot 0 0)
      vs cs (Δ0 + 24) s
  have hS1 : MiniStateOk lib
      (seqMini ((MiniExpr.const 0 : MiniExpr 7).compile 0) (setLocalProg 0 6))
      cfg dataBits witBits PEntry S1 6 :=
    miniStateOk_mono (c' := (MiniExpr.const 0 : MiniExpr 7).timeCost + 5)
      (fun _ h => h) (fun _ h => h) (by decide)
      (miniStateOk_setVar (cfg := cfg) (Mut := Mut') (dataBits := dataBits) (witBits := witBits)
        (fp := fp) (K := 7) (s0 := s0) (vs := vs) (cs := cs) (i := 6) (e := .const 0)
        (envOf := readEnv fp 7) (Δ := Δ0)
        (fun s ⟨_, _, _, hf⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hmc : (MiniExpr.const 0 : MiniExpr 7).memCost = 2 := rfl
          have := hf.2.2; dsimp only [Δ0] at this
          exact ⟨hf, h0W, by rw [hmc]; omega⟩)
        (fun s s' ⟨hout, hlen, hmem, hf⟩ hf' hfr => by
          have hupd : Function.update (ufqEnv m bV bitsPtr outPtr slot bit acc) 6 0 =
              ufqEnv m bV bitsPtr outPtr slot bit 0 := by funext j; fin_cases j <;> rfl
          dsimp only [MiniExpr.eval] at hf'
          rw [miniFrameOk_readEnv_eq hf.1, hupd] at hf'
          have hp := hPresMemF hout hlen (by have := hf.1.2.1; omega) hmem (by omega) hfr
          have hmc : (MiniExpr.const 0 : MiniExpr 7).memCost = 2 := rfl
          exact ⟨hout, hp.1, hp.2, hf'.1, hf'.2.1, by have := hf'.2.2; rw [hmc] at this; omega⟩))
  have hS2 : MiniStateOk lib
      (seqMini ((MiniExpr.const 0 : MiniExpr 7).compile 0) (setLocalProg 0 5))
      cfg dataBits witBits S1 S2 6 :=
    miniStateOk_mono (c' := (MiniExpr.const 0 : MiniExpr 7).timeCost + 5)
      (fun _ h => h) (fun _ h => h) (by decide)
      (miniStateOk_setVar (cfg := cfg) (Mut := Mut') (dataBits := dataBits) (witBits := witBits)
        (fp := fp) (K := 7) (s0 := s0) (vs := vs) (cs := cs) (i := 5) (e := .const 0)
        (envOf := readEnv fp 7) (Δ := Δ0 + 12)
        (fun s ⟨_, _, _, hf⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hmc : (MiniExpr.const 0 : MiniExpr 7).memCost = 2 := rfl
          have := hf.2.2; dsimp only [Δ0] at this
          exact ⟨hf, h0W, by rw [hmc]; omega⟩)
        (fun s s' ⟨hout, hlen, hmem, hf⟩ hf' hfr => by
          have hupd : Function.update (ufqEnv m bV bitsPtr outPtr slot bit 0) 5 0 =
              ufqEnv m bV bitsPtr outPtr slot 0 0 := by funext j; fin_cases j <;> rfl
          dsimp only [MiniExpr.eval] at hf'
          rw [miniFrameOk_readEnv_eq hf.1, hupd] at hf'
          have hp := hPresMemF hout hlen (by have := hf.1.2.1; omega) hmem (by omega) hfr
          have hmc : (MiniExpr.const 0 : MiniExpr 7).memCost = 2 := rfl
          exact ⟨hout, hp.1, hp.2, hf'.1, hf'.2.1, by have := hf'.2.2; rw [hmc] at this; omega⟩))
  let InnerInv : MiniState → Prop := fun s =>
    ∃ k ≤ m, s0.mem.length ≤ outPtr ∧ outPtr + (bV + 1) < s.mem.length ∧
      (∀ j, j < slot → s.mem.getD (outPtr + j) 0 = accAt j m) ∧
      FrameInv cfg Mut' dataBits witBits fp 7 s0
        (ufqEnv m bV bitsPtr outPtr slot k (accAt slot k)) vs cs
        (Δ0 + 24 + k * ufqInnerStepMem) s
  let InnerPre : MiniState → Prop := fun s =>
    ∃ k < m, s0.mem.length ≤ outPtr ∧ outPtr + (bV + 1) < s.mem.length ∧
      (∀ j, j < slot → s.mem.getD (outPtr + j) 0 = accAt j m) ∧
      FrameInv cfg Mut' dataBits witBits fp 7 s0
        (ufqEnv m bV bitsPtr outPtr slot k (accAt slot k)) vs cs
        (Δ0 + 24 + k * ufqInnerStepMem + 18) s
  let S3 : MiniState → Prop := fun s =>
    s0.mem.length ≤ outPtr ∧ outPtr + (bV + 1) < s.mem.length ∧
    (∀ j, j < slot → s.mem.getD (outPtr + j) 0 = accAt j m) ∧
    FrameInv cfg Mut' dataBits witBits fp 7 s0
      (ufqEnv m bV bitsPtr outPtr slot m (accAt slot m)) vs cs
      (Δ0 + 24 + m * ufqInnerStepMem + 18) s
  let InnerVar : MiniState → ℕ := fun s => m - readEnv fp 7 s 5
  have hInnerIter : ∀ k < m,
      MiniStateOk lib ufqInnerStep cfg dataBits witBits
        (fun s => s0.mem.length ≤ outPtr ∧ outPtr + (bV + 1) < s.mem.length ∧
          (∀ j, j < slot → s.mem.getD (outPtr + j) 0 = accAt j m) ∧
          FrameInv cfg Mut' dataBits witBits fp 7 s0
            (ufqEnv m bV bitsPtr outPtr slot k (accAt slot k)) vs cs
            (Δ0 + 24 + k * ufqInnerStepMem + 18) s)
        (fun s => InnerInv s ∧ InnerVar s < m - k)
        ufqInnerStepTime := fun k hk => by
    let Δi := Δ0 + 24 + k * ufqInnerStepMem + 18
    have hkMul : k * ufqInnerStepMem ≤ m * ufqInnerStepMem := Nat.mul_le_mul_right _ (by omega)
    let MidI : MiniState → Prop := fun s =>
      s0.mem.length ≤ outPtr ∧ outPtr + (bV + 1) < s.mem.length ∧
      (∀ j, j < slot → s.mem.getD (outPtr + j) 0 = accAt j m) ∧
      FrameInv cfg Mut' dataBits witBits fp 7 s0
        (ufqEnv m bV bitsPtr outPtr slot k (accAt slot (k + 1))) vs cs (Δi + 74) s
    have hSetAcc : MiniStateOk lib
        (seqMini (ufqAccExpr.compile 0) (setLocalProg 0 6)) cfg dataBits witBits
        (fun s => s0.mem.length ≤ outPtr ∧ outPtr + (bV + 1) < s.mem.length ∧
          (∀ j, j < slot → s.mem.getD (outPtr + j) 0 = accAt j m) ∧
          FrameInv cfg Mut' dataBits witBits fp 7 s0
            (ufqEnv m bV bitsPtr outPtr slot k (accAt slot k)) vs cs Δi s) MidI 42 :=
      miniStateOk_mono (c' := 42)
        (fun _ h => h) (fun _ h => h) (by have : ufqAccExpr.timeCost ≤ 37 := (by decide); omega)
        (miniStateOk_setVar (cfg := cfg) (Mut := Mut') (dataBits := dataBits) (witBits := witBits)
          (fp := fp) (K := 7) (s0 := s0) (vs := vs) (cs := cs) (i := 6) (e := ufqAccExpr)
          (envOf := readEnv fp 7) (Δ := Δi)
          (fun s ⟨_, _, _, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hmW' : 2 ^ m < 2 ^ cfg.W := Nat.pow_lt_pow_right (by decide) hmW
            have hkpow : 1 * 2 ^ k < 2 ^ cfg.W := by
              have := Nat.pow_lt_pow_right (by decide : 1 < 2) hk; omega
            have hslotM : slot * m < 2 ^ cfg.W := by nlinarith
            have hsk : slot * m + k < (bV + 1) * m := by nlinarith
            have hskW : slot * m + k < 2 ^ cfg.W := by omega
            have hidxW : bitsPtr + (slot * m + k) < 2 ^ cfg.W := by omega
            have hidxLen : bitsPtr + (slot * m + k) < s.mem.length :=
              lt_of_lt_of_le (hbitsS0 _ hsk).1 hf.2.1.1
            have hidxNeM : bitsPtr + (slot * m + k) ≠ cfg.M := (hbitsS0 _ hsk).2.1
            have hbitVal := hyMem hf ⟨slot * m + k, hsk⟩
            have hmulB : (if y ⟨slot * m + k, hsk⟩ then 1 else 0) * (1 <<< k) < 2 ^ cfg.W := by
              have hsh : 1 <<< k = 2 ^ k := by simp [Nat.shiftLeft_eq]
              rw [hsh]; split_ifs <;> omega
            have haccNext : accAt slot k +
                (if y ⟨slot * m + k, hsk⟩ then 1 else 0) * (1 <<< k) = accAt slot (k + 1) := by
              have hsh : 1 <<< k = 2 ^ k := by simp [Nat.shiftLeft_eq]
              rw [hsh]; exact (ufqInnerStep_fold_succ m bV y slot k hslot hk).symm
            have haccLt : accAt slot (k + 1) < 2 ^ cfg.W := by
              have hfold : accAt slot (k + 1) < 2 ^ (k + 1) :=
                ufqInnerStep_fold m bV y slot hslot (k + 1) (by omega)
              have h2k : 2 ^ (k + 1) ≤ 2 ^ m :=
                Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : k + 1 ≤ m)
              omega
            have hmc : ufqAccExpr.memCost = 64 := rfl
            have := hf.2.2; dsimp only [Δi, Δ0, ufqInnerStepMem] at this hkMul ⊢
            try dsimp only [ufqInnerStepMem] at hBudSlot
            have hm2 : m * 120 ≤ 2 * m * 120 := by omega
            refine ⟨hf, ⟨by simp [isMiniBinOp], trivial, ?_, ?_⟩, by rw [hmc]; omega⟩
            · refine ⟨by simp [isMiniBinOp], ⟨?_, hidxLen, hidxNeM⟩,
                  ⟨by simp [isMiniBinOp], h1W, trivial,
                    Or.inr (by rw [Nat.shiftLeft_eq]; exact hkpow)⟩, ?_⟩
              · refine ⟨by simp [isMiniBinOp], trivial,
                  ⟨by simp [isMiniBinOp], ⟨by simp [isMiniBinOp], trivial, trivial, hslotM⟩,
                    trivial, hskW⟩, hidxW⟩
              · change s.mem.getD (bitsPtr + (slot * m + k)) 0 * (1 <<< k) < 2 ^ cfg.W
                rw [hbitVal]; exact hmulB
            · change accAt slot k + s.mem.getD (bitsPtr + (slot * m + k)) 0 * (1 <<< k) < 2 ^ cfg.W
              rw [hbitVal, haccNext]; exact haccLt)
          (fun s s' ⟨hout, hlen, hmem, hf⟩ hf' hfr => by
            rw [miniFrameOk_readEnv_eq hf.1] at hf'
            have hsk : slot * m + k < (bV + 1) * m := by nlinarith
            have hbitVal := hyMem hf ⟨slot * m + k, hsk⟩
            have hev : ufqAccExpr.eval cfg witBits s.mem
                (ufqEnv m bV bitsPtr outPtr slot k (accAt slot k)) = accAt slot (k + 1) := by
              change accAt slot k + s.mem.getD (bitsPtr + (slot * m + k)) 0 * (1 <<< k) = _
              have hsh : 1 <<< k = 2 ^ k := by simp [Nat.shiftLeft_eq]
              rw [hbitVal, hsh]
              exact (ufqInnerStep_fold_succ m bV y slot k hslot hk).symm
            have hupd : Function.update (ufqEnv m bV bitsPtr outPtr slot k (accAt slot k)) 6
                (accAt slot (k + 1)) = ufqEnv m bV bitsPtr outPtr slot k (accAt slot (k + 1)) :=
              by funext j; fin_cases j <;> rfl
            rw [hev, hupd] at hf'
            have hp := hPresMemF hout hlen (by have := hf.1.2.1; omega) hmem (by omega) hfr
            have hmc : ufqAccExpr.memCost = 64 := rfl
            exact ⟨hout, hp.1, hp.2, hf'.1, hf'.2.1,
              by have := hf'.2.2; rw [hmc] at this; omega⟩))
    have hIncBit : MiniStateOk lib
        (seqMini ((MiniExpr.bin .add (.var 5) (.const 1) : MiniExpr 7).compile 0)
          (setLocalProg 0 5)) cfg dataBits witBits
        MidI (fun s => InnerInv s ∧ InnerVar s < m - k) 12 :=
      miniStateOk_mono (c' := 12)
        (fun _ h => h) (fun _ h => h) (by decide)
        (miniStateOk_setVar (cfg := cfg) (Mut := Mut') (dataBits := dataBits) (witBits := witBits)
          (fp := fp) (K := 7) (s0 := s0) (vs := vs) (cs := cs) (i := 5)
          (e := .bin .add (.var 5) (.const 1)) (envOf := readEnv fp 7) (Δ := Δi + 74)
          (fun s ⟨_, _, _, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hkW : k + 1 < 2 ^ cfg.W := by
              have hmW' : m < 2 ^ cfg.W := lt_of_le_of_lt (Nat.le_mul_of_pos_left m (by omega)) hbmW
              omega
            have hmc : (MiniExpr.bin .add (.var 5) (.const 1) : MiniExpr 7).memCost = 12 := rfl
            have := hf.2.2; dsimp only [Δi, Δ0, ufqInnerStepMem] at this ⊢
            try dsimp only [ufqInnerStepMem] at hBudSlot
            have hm2 : m * 120 ≤ 2 * m * 120 := by omega
            exact ⟨hf, ⟨by simp [isMiniBinOp], trivial, h1W, hkW⟩, by rw [hmc]; omega⟩)
          (fun s s' ⟨hout, hlen, hmem, hf⟩ hf' hfr => by
            have hupd : Function.update (ufqEnv m bV bitsPtr outPtr slot k (accAt slot (k + 1)))
                5 (k + 1) = ufqEnv m bV bitsPtr outPtr slot (k + 1) (accAt slot (k + 1)) := by
              funext j; fin_cases j <;> rfl
            rw [miniFrameOk_readEnv_eq hf.1] at hf'
            dsimp only [MiniExpr.eval, miniBinEval, ufqEnv] at hf'
            rw [hupd] at hf'
            have hp := hPresMemF hout hlen (by have := hf.1.2.1; omega) hmem (by omega) hfr
            have hmc : (MiniExpr.bin .add (.var 5) (.const 1) : MiniExpr 7).memCost = 12 := rfl
            have hkStep : k * ufqInnerStepMem + ufqInnerStepMem =
                (k + 1) * ufqInnerStepMem := by rw [Nat.succ_mul]
            have hvar : InnerVar s' < m - k := by
              dsimp only [InnerVar]; rw [miniFrameOk_readEnv_eq hf'.1]; change m - (k + 1) < m - k
              omega
            refine ⟨⟨k + 1, by omega, hout, hp.1, hp.2, hf'.1, hf'.2.1, ?_⟩, hvar⟩
            have := hf'.2.2; rw [hmc] at this
            dsimp only [Δi, ufqInnerStepMem] at this hkStep ⊢; omega))
    intro code_ hxt_
    exact miniStateOk_mono (c' := ufqInnerStepTime) (fun _ h => h) (fun _ h => h)
      (by dsimp only [ufqInnerStepTime]; omega) (miniStateOk_seq hSetAcc hIncBit) hxt_
  have hInnerLoop : MiniStateOk lib ufqInnerLoop cfg dataBits witBits S2 S3 ((m + 1) * 65) :=
    miniExecBlockOk_mono (Pre' := S2) (Post' := fun _ s' => S3 s') (Cost' := fun _ => (m + 1) * 65)
      (fun s ⟨hout, hlen, hmem, hf⟩ =>
        ⟨0, Nat.zero_le _, hout, hlen, hmem, hf.1, hf.2.1, by have := hf.2.2; simpa using this⟩)
      (fun _ _ _ h => h)
      (fun s ⟨hout, hlen, hmem, hf⟩ => by
        have hvar : InnerVar s = m := by
          dsimp only [InnerVar]; rw [miniFrameOk_readEnv_eq hf.1]; rfl
        have hct : ufqInnerCond.timeCost = 9 := rfl
        rw [hvar, hct]; exact Nat.mul_le_mul_left _ (by dsimp only [ufqInnerStepTime]; omega))
      (miniStateOk_whileExpr (lib := lib) (Inv := InnerInv) (BodyPre := InnerPre) (Post := S3)
        (Var := InnerVar) (envOf := readEnv fp 7) (condE := ufqInnerCond)
        (BBodyMax := ufqInnerStepTime) (vs := vs) (cs := cs)
        (fun s ⟨k, hk, hout, hlen, hmem, hf⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hmc : ufqInnerCond.memCost = 18 := rfl
          have hkMul : k * ufqInnerStepMem ≤ m * ufqInnerStepMem := Nat.mul_le_mul_right _ hk
          have := hf.2.2; dsimp only [Δ0, ufqInnerStepMem] at this hkMul ⊢
          try dsimp only [ufqInnerStepMem] at hBudSlot
          have hm2 : m * 120 ≤ 2 * m * 120 := by omega
          exact ⟨hf.1, ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩, by rw [hmc]; omega⟩)
        (fun {codeW} hextW {offW msW bW remW} hcW hrelW hlenW hpcW
            ⟨k, hk, hout, hlen, hmem, hf⟩ hcontW =>
          hInnerIter k hk hextW hcW hrelW hlenW hpcW ⟨hout, hlen, hmem, hf⟩
            fun s1 hpc1 ⟨hinv1, hvar1⟩ => hcontW s1 hpc1 ⟨hinv1, by
              dsimp only [InnerVar] at hvar1 ⊢; rw [miniFrameOk_readEnv_eq hf.1]; exact hvar1⟩)
        (fun s s1 ⟨k, hk, hout, hlen, hmem, hf⟩ hfr hml hfs hcz => by
          rw [miniFrameOk_readEnv_eq hf.1] at hcz hfs
          have hge : m ≤ k := by
            change (if k < m then 1 else 0) = 0 at hcz
            by_contra hn; exact absurd ((if_pos (by omega : k < m)).symm.trans hcz) (by decide)
          have hkEq : k = m := by omega
          subst hkEq
          have hp := hPresMem hlen (by have := hf.1.2.1; omega) hmem (by omega) hfr
          have hmc : ufqInnerCond.memCost = 18 := rfl
          exact ⟨hout, hp.1, hp.2, hfs, memFrame_false_to_frameMut hf.2.1 hfr,
            by
              have := hf.2.2; dsimp only [Δ0, ufqInnerStepMem] at this ⊢
              try dsimp only [ufqInnerStepMem] at hBudSlot
              rw [hmc] at hml; omega⟩)
        (fun s s1 ⟨k, hk, hout, hlen, hmem, hf⟩ hfr hml hfs hcnz => by
          rw [miniFrameOk_readEnv_eq hf.1] at hcnz hfs
          have hlt : k < m := by
            change (if k < m then 1 else 0) ≠ 0 at hcnz
            by_contra hn; exact hcnz (if_neg hn)
          have hp := hPresMem hlen (by have := hf.1.2.1; omega) hmem (by omega) hfr
          have hmc : ufqInnerCond.memCost = 18 := rfl
          have hkMul : k * ufqInnerStepMem ≤ m * ufqInnerStepMem := Nat.mul_le_mul_right _ hk
          have hv : InnerVar s1 = InnerVar s := by
            dsimp only [InnerVar]; rw [miniFrameOk_readEnv_eq hfs, miniFrameOk_readEnv_eq hf.1]
          exact ⟨⟨k, hlt, hout, hp.1, hp.2, hfs, memFrame_false_to_frameMut hf.2.1 hfr,
            by
              have := hf.2.2; dsimp only [Δ0, ufqInnerStepMem] at this hkMul ⊢
              try dsimp only [ufqInnerStepMem] at hBudSlot
              have hm2 : m * 120 ≤ 2 * m * 120 := by omega
              rw [hmc] at hml; omega⟩, by omega⟩)
        (fun _ _ _ ⟨k, hk, _, _, _, hf⟩ => by
          have hkMul : k * ufqInnerStepMem ≤ m * ufqInnerStepMem := Nat.mul_le_mul_right _ hk
          have := hf.2.2; dsimp only [Δ0, ufqInnerStepMem] at this hkMul ⊢
          try dsimp only [ufqInnerStepMem] at hBudSlot
          have hm2 : m * 120 ≤ 2 * m * 120 := by omega
          exact ⟨hf.1.1.hLen, by omega⟩)
        (fun _ p ⟨k, hk, hout, hlen, hmem, hf⟩ =>
          ⟨k, hk, hout, hlen, hmem, frameInv_with_pc p hf⟩)
        (fun _ _ => rfl)
        (fun _ p ⟨k, hk, hout, hlen, hmem, hf⟩ =>
          ⟨k, hk, hout, hlen, hmem, frameInv_with_pc p hf⟩)
        (fun _ p ⟨hout, hlen, hmem, hf⟩ => ⟨hout, hlen, hmem, frameInv_with_pc p hf⟩)
        (fun s ⟨k, hk, _, _, _, hf⟩ => by
          dsimp only [InnerVar, ufqEnv]; rw [miniFrameOk_readEnv_eq hf.1]; dsimp only [ufqEnv]
          omega))
  let S4 : MiniState → Prop := fun s =>
    s0.mem.length ≤ outPtr ∧ outPtr + (bV + 1) < s.mem.length ∧
    (∀ j, j < slot + 1 → s.mem.getD (outPtr + j) 0 = accAt j m) ∧
    FrameInv cfg Mut' dataBits witBits fp 7 s0
      (ufqEnv m bV bitsPtr outPtr slot m (accAt slot m)) vs cs
      (Δ0 + 24 + m * ufqInnerStepMem + 44) s
  have hStore : MiniStateOk lib
      (seqMini (ufqStoreAddr.compile 0)
        (seqMini ((MiniExpr.var 6 : MiniExpr 7).compile 1) [⟨.store, 0⟩]))
      cfg dataBits witBits S3 S4 14 :=
    miniStateOk_mono (c' := ufqStoreAddr.timeCost + (MiniExpr.var 6 : MiniExpr 7).timeCost + 1)
      (fun _ h => h) (fun _ h => h) (by decide)
      (miniStateOk_store (cfg := cfg) (Mut := Mut') (dataBits := dataBits) (witBits := witBits)
        (fp := fp) (K := 7) (s0 := s0) (vs := vs) (cs := cs)
        (addrE := ufqStoreAddr) (valE := .var 6) (envOf := readEnv fp 7)
        (Δ := Δ0 + 24 + m * ufqInnerStepMem + 18)
        (fun s ⟨hout, hlen, hmem, hf⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have := hf.2.2; dsimp only [Δ0, ufqInnerStepMem] at this
          try dsimp only [ufqInnerStepMem] at hBudSlot
          have hm2 : m * 120 ≤ 2 * m * 120 := by omega
          have hltW : outPtr + slot < 2 ^ cfg.W :=
            lt_trans (lt_of_lt_of_le (by omega : outPtr + slot < s.mem.length)
              (by omega : s.mem.length ≤ cfg.maxMem)) cfg.hMaxW
          have hma : ufqStoreAddr.memCost = 18 := rfl
          have hmv : (MiniExpr.var 6 : MiniExpr 7).memCost = 8 := rfl
          refine ⟨hf, ⟨by simp [isMiniBinOp], trivial, trivial, hltW⟩, trivial,
            by rw [hma, hmv]; omega, ?_⟩
          change Mut' (outPtr + slot) ∧ ¬ (fp ≤ outPtr + slot ∧ outPtr + slot < fp + 7) ∧
            s0.mem.length ≤ outPtr + slot ∧ outPtr + slot < s.mem.length
          exact ⟨Or.inr ⟨by omega, by omega⟩, by omega, by omega, by omega⟩)
        (fun s s' ⟨hout, hlen, hmem, hf⟩ hf' _ hother hset => by
          rw [miniFrameOk_readEnv_eq hf.1] at hf' hset hother
          dsimp only [ufqStoreAddr, MiniExpr.eval, miniBinEval, ufqEnv] at hset hother
          change s'.mem[outPtr + slot]? = some (accAt slot m) at hset
          have hmem' : ∀ j, j < slot + 1 → s'.mem.getD (outPtr + j) 0 = accAt j m := by
            intro j hj
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjLt | rfl
            · have hlt : outPtr + j < s.mem.length := by omega
              have hneA : outPtr + j ≠ outPtr + slot := by omega
              have hneM : outPtr + j ≠ cfg.M := by
                have := hf.1.2.1; have := cfg.minAddr_ge; omega
              have hg := hother (outPtr + j) hlt hneA hneM
              rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD, hmem j hjLt]
            · exact getElem?_some_getD hset
          have hma : ufqStoreAddr.memCost = 18 := rfl
          have hmv : (MiniExpr.var 6 : MiniExpr 7).memCost = 8 := rfl
          have hlen' : outPtr + (bV + 1) < s'.mem.length := by
            have hlt1 : s.mem.length - 1 < s.mem.length := by omega
            have hneA : s.mem.length - 1 ≠ outPtr + slot := by omega
            have hneM : s.mem.length - 1 ≠ cfg.M := by
              have := hf.1.2.1; have := cfg.minAddr_ge; omega
            have hg := hother (s.mem.length - 1) hlt1 hneA hneM
            have hsome : (s'.mem[s.mem.length - 1]?).isSome := by
              rw [hg]; exact Option.isSome_of_mem (List.getElem?_eq_getElem hlt1)
            have hgt := (Option.isSome_iff_exists.mp hsome).choose_spec
            have hlt2 := getElem?_some_lt hgt
            omega
          exact ⟨hout, hlen', hmem', hf'.1, hf'.2.1,
            by have := hf'.2.2; rw [hma, hmv] at this; exact this⟩))
  have hIncSlot : MiniStateOk lib
      (seqMini ((MiniExpr.bin .add (.var 4) (.const 1) : MiniExpr 7).compile 0) (setLocalProg 0 4))
      cfg dataBits witBits S4
      (fun s =>
        (∃ slot' bit' acc',
          slot' ≤ bV + 1 ∧ s0.mem.length ≤ outPtr ∧ outPtr + (bV + 1) < s.mem.length ∧
          (∀ j, j < slot' → s.mem.getD (outPtr + j) 0 = accAt j m) ∧
          FrameInv cfg (fun a => Mut a ∨ (outPtr ≤ a ∧ a < outPtr + (bV + 1))) dataBits witBits
            fp 7 s0 (ufqEnv m bV bitsPtr outPtr slot' bit' acc') vs cs
            (bV + 40 + slot' * ufqOuterStepMem m) s) ∧
        (bV + 1 - readEnv fp 7 s 4) < bV + 1 - slot) 12 :=
    miniStateOk_mono (c' := 12) (fun _ h => h) (fun _ h => h) (by decide)
      (miniStateOk_setVar (cfg := cfg) (Mut := Mut') (dataBits := dataBits) (witBits := witBits)
        (fp := fp) (K := 7) (s0 := s0) (vs := vs) (cs := cs) (i := 4)
        (e := .bin .add (.var 4) (.const 1)) (envOf := readEnv fp 7)
        (Δ := Δ0 + 24 + m * ufqInnerStepMem + 44)
        (fun s ⟨_, _, _, hf⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hmc : (MiniExpr.bin .add (.var 4) (.const 1) : MiniExpr 7).memCost = 12 := rfl
          have := hf.2.2; dsimp only [Δ0, ufqInnerStepMem] at this
          try dsimp only [ufqInnerStepMem] at hBudSlot
          have hm2 : m * 120 ≤ 2 * m * 120 := by omega
          have hslotW : slot + 1 < 2 ^ cfg.W := by omega
          exact ⟨hf, ⟨by simp [isMiniBinOp], trivial, h1W,
            by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval, ufqEnv]; exact hslotW⟩,
            by rw [hmc]; omega⟩)
        (fun s s' ⟨hout, hlen, hmem, hf⟩ hf' hfr => by
          have hupd : Function.update (ufqEnv m bV bitsPtr outPtr slot m (accAt slot m)) 4
              (slot + 1) = ufqEnv m bV bitsPtr outPtr (slot + 1) m (accAt slot m) := by
            funext j; fin_cases j <;> rfl
          rw [miniFrameOk_readEnv_eq hf.1] at hf'
          dsimp only [MiniExpr.eval, miniBinEval, ufqEnv] at hf'
          rw [hupd] at hf'
          have hp := hPresMemF hout hlen (by have := hf.1.2.1; omega) hmem (by omega) hfr
          have hmc : (MiniExpr.bin .add (.var 4) (.const 1) : MiniExpr 7).memCost = 12 := rfl
          have hvar : (bV + 1 - readEnv fp 7 s' 4) < bV + 1 - slot := by
            rw [miniFrameOk_readEnv_eq hf'.1]; change bV + 1 - (slot + 1) < bV + 1 - slot; omega
          have hstep : slot * ufqOuterStepMem m + ufqOuterStepMem m =
              (slot + 1) * ufqOuterStepMem m := by rw [Nat.succ_mul]
          refine ⟨⟨slot + 1, m, accAt slot m, by omega, hout, hp.1, hp.2,
            hf'.1, hf'.2.1, ?_⟩, hvar⟩
          have := hf'.2.2; rw [hmc] at this
          dsimp only [Δ0, ufqOuterStepMem, ufqInnerStepMem] at this hstep ⊢; omega))
  intro code_ hxt_
  exact miniStateOk_mono (c' := ufqOuterStepTime m) (fun _ h => h) (fun _ h => h)
    (by dsimp only [ufqOuterStepTime]; omega)
    (miniStateOk_seq hS1 (miniStateOk_seq hS2 (miniStateOk_seq hInnerLoop
      (miniStateOk_seq hStore hIncSlot)))) hxt_

theorem unpackFieldQuery_execOk {lib : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib unpackFieldQueryCode cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          UnpackFieldQueryPre cfg s.mem args ∧
          s.mem.length + ufqMem (args.getD 0 0) (args.getD 1 0) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + ufqMem (args.getD 0 0) (args.getD 1 0) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ UnpackFieldQueryPost cfg s.mem args s'.mem res)
        (fun _ => ufqTime (args.getD 0 0) (args.getD 1 0)) := by
  let bodyMem : List ℕ → ℕ := fun args => ufqBodyMem (args.getD 0 0) (args.getD 1 0)
  let bodyTime : List ℕ → ℕ := fun args => ufqBodyTime (args.getD 0 0) (args.getD 1 0)
  refine miniExecBlockOk_frameSubBody_mem (lib := lib) (nArgs := 3) (K := 7) bodyMem bodyTime
    (PreMem := UnpackFieldQueryPre cfg) (PostMem := UnpackFieldQueryPost cfg) (by decide)
    (fun _ _ ⟨_, _, _, ha, _⟩ => by rw [ha]; rfl)
    (fun Mut args vs cs fp orig s0 _ hfpMin hfpOrig hfpS0 hMutB hfrOrig hpre => ?_)
  intro code hext off ms b rem hc hrel hlen hpc ⟨hfi, hmm⟩ hcont
  rcases hpre with ⟨m, bV, bitsPtr, rfl, hmW, hbmW, hbW, hpbW, hbits0⟩
  have h0W : 0 < 2 ^ cfg.W := Nat.two_pow_pos _
  have h1W : 1 < 2 ^ cfg.W :=
    lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have hs0Max : s0.mem.length + ufqBodyMem m bV ≤ cfg.maxMem := by
    dsimp only [bodyMem, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] at hmm
    exact Nat.le_trans (Nat.add_le_add_right hfi.2.1.1 _) hmm
  have henv0 : (fun j : Fin 7 => ([m, bV, bitsPtr] : List ℕ).getD j.1 0) =
      ufqEnv m bV bitsPtr 0 0 0 0 := by
    funext j; fin_cases j <;> rfl
  have hbitsS0 : ∀ idx, idx < (bV + 1) * m → bitsPtr + idx < s0.mem.length ∧
      bitsPtr + idx ≠ cfg.M ∧ s0.mem.getD (bitsPtr + idx) 0 < 2 := fun idx hidx => by
    have hg := memFrame_false_range_getD hfrOrig
      (fun u hu => ⟨(hbits0 u hu).1, (hbits0 u hu).2.1⟩) idx hidx
    exact ⟨hg.1, hg.2.1, by rw [hg.2.2]; exact (hbits0 idx hidx).2.2⟩
  let y : Fin ((bV + 1) * m) → Bool := fun idx =>
    decide (orig.mem.getD (bitsPtr + idx.val) 0 = 1)
  let accAt := ufqAccAt m bV y
  have hyS0 : ∀ idx : Fin ((bV + 1) * m),
      s0.mem.getD (bitsPtr + idx.val) 0 = if y idx then 1 else 0 := by
    intro idx
    have hg := (memFrame_false_range_getD hfrOrig
      (fun u hu => ⟨(hbits0 u hu).1, (hbits0 u hu).2.1⟩) idx.val idx.2).2.2
    have hlt2 := (hbitsS0 idx.val idx.2).2.2
    have hyEq : y idx = decide (s0.mem.getD (bitsPtr + idx.val) 0 = 1) := by
      dsimp only [y]; rw [hg]
    rw [hyEq]
    have h01 : s0.mem.getD (bitsPtr + idx.val) 0 = 0 ∨
        s0.mem.getD (bitsPtr + idx.val) 0 = 1 := by omega
    rcases h01 with h0 | h1
    · rw [h0]; simp
    · rw [h1]; simp
  have hyMem : ∀ {s : MiniState} {outPtr slot bit acc Δ : ℕ},
      FrameInv cfg (fun a => Mut a ∨ (outPtr ≤ a ∧ a < outPtr + (bV + 1))) dataBits witBits
        fp 7 s0 (ufqEnv m bV bitsPtr outPtr slot bit acc) vs cs Δ s →
      ∀ idx : Fin ((bV + 1) * m),
        s.mem.getD (bitsPtr + idx.val) 0 = if y idx then 1 else 0 := by
    intro s outPtr slot bit acc Δ hf idx
    have hltS0 : bitsPtr + idx.val < s0.mem.length := (hbitsS0 idx.val idx.2).1
    have hneM : bitsPtr + idx.val ≠ cfg.M := (hbitsS0 idx.val idx.2).2.1
    have hneF : ¬ (fp ≤ bitsPtr + idx.val ∧ bitsPtr + idx.val < fp + 7) := by
      have := (hbits0 idx.val idx.2).1; omega
    have hg := hf.2.1.2 (bitsPtr + idx.val) hltS0 hneF hneM
    rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD, hyS0 idx]
  have hAlloc : MiniStateOk lib
      (seqMini (ufqAllocExpr.compile 0) (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 3)))
      cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 7 s0
          (ufqEnv m bV bitsPtr 0 0 0 0) vs cs 0 s ∧
        s.mem.length + bodyMem [m, bV, bitsPtr] ≤ cfg.maxMem)
      (fun s => ∃ outPtr, s0.mem.length ≤ outPtr ∧ outPtr + (bV + 1) < s.mem.length ∧
        FrameInv cfg (fun a => Mut a ∨ (outPtr ≤ a ∧ a < outPtr + (bV + 1))) dataBits witBits
          fp 7 s0 (ufqEnv m bV bitsPtr outPtr 0 0 0) vs cs (bV + 25) s)
      16 := by
    refine miniStateOk_mono (c' := 16)
      (fun _ h => h) (fun _ h => h) (by have : ufqAllocExpr.timeCost = 6 := rfl; omega)
      (FieldSubroutines.miniStateOk_allocSet (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
        (witBits := witBits) (fp := fp) (K := 7) (s0 := s0) (vs := vs) (cs := cs) (i := 3)
        (nE := ufqAllocExpr) (envOf := readEnv fp 7) (Δ := 0)
        (fun s ⟨hf, hmm⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hmc : ufqAllocExpr.memCost = 12 := rfl
          have hev : ufqAllocExpr.eval cfg witBits s.mem (ufqEnv m bV bitsPtr 0 0 0 0) =
              bV + 1 := rfl
          have h2U : 260 ≤ ufqOuterStepMem m := by
            dsimp only [ufqOuterStepMem, ufqInnerStepMem]; omega
          have h2Mul : 2 * 260 ≤ (bV + 2) * ufqOuterStepMem m :=
            Nat.mul_le_mul (by omega) h2U
          dsimp only [bodyMem, ufqBodyMem, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some] at hmm
          exact ⟨hf, ⟨by simp [isMiniBinOp], trivial, h1W,
            by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval, ufqEnv]; exact hbW⟩, by
            rw [hmc, hev]; omega⟩)
        (fun s s' outPtr ⟨hf, _⟩ hsPtr hslen hf' _ => by
          have hupd : Function.update (ufqEnv m bV bitsPtr 0 0 0 0) 3 outPtr =
              ufqEnv m bV bitsPtr outPtr 0 0 0 := by funext j; fin_cases j <;> rfl
          rw [miniFrameOk_readEnv_eq hf.1] at hslen hf'
          rw [hupd] at hf'
          have hmc : ufqAllocExpr.memCost = 12 := rfl
          have hev : ufqAllocExpr.eval cfg witBits s.mem (ufqEnv m bV bitsPtr 0 0 0 0) =
              bV + 1 := rfl
          rw [hmc, hev] at hf'
          rw [hev] at hslen
          exact ⟨outPtr, le_trans hf.2.1.1 hsPtr, by omega, hf'.1, hf'.2.1,
            by have := hf'.2.2; omega⟩))
  let PostFinal : MiniState → Prop := fun s' =>
    ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 7) s0 s' ∧
      s'.mem.length ≤ s0.mem.length + bodyMem [m, bV, bitsPtr] ∧
      UnpackFieldQueryPost cfg orig.mem [m, bV, bitsPtr] s'.mem res
  have hForOut : ∀ outPtr : ℕ,
      MiniStateOk lib
        (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 7).compile 0) (setLocalProg 0 4))
          (seqMini ufqOuterLoop
            (seqMini ((MiniExpr.var 3 : MiniExpr 7).compile 0) freeFrameProg)))
        cfg dataBits witBits
        (fun s => s0.mem.length ≤ outPtr ∧ outPtr + (bV + 1) < s.mem.length ∧
          FrameInv cfg (fun a => Mut a ∨ (outPtr ≤ a ∧ a < outPtr + (bV + 1))) dataBits witBits
            fp 7 s0 (ufqEnv m bV bitsPtr outPtr 0 0 0) vs cs (bV + 25) s)
        PostFinal (10 + (bV + 2) * (ufqOuterStepTime m + 20) + 6) := by
    intro outPtr
    let Mut' : ℕ → Prop := fun a => Mut a ∨ (outPtr ≤ a ∧ a < outPtr + (bV + 1))
    let InitSlotPost : MiniState → Prop := fun s =>
      s0.mem.length ≤ outPtr ∧ outPtr + (bV + 1) < s.mem.length ∧
      FrameInv cfg Mut' dataBits witBits
        fp 7 s0 (ufqEnv m bV bitsPtr outPtr 0 0 0) vs cs (bV + 40) s
    have hInitSlot : MiniStateOk lib
        (seqMini ((MiniExpr.const 0 : MiniExpr 7).compile 0) (setLocalProg 0 4))
        cfg dataBits witBits
        (fun s => s0.mem.length ≤ outPtr ∧ outPtr + (bV + 1) < s.mem.length ∧
          FrameInv cfg Mut' dataBits witBits
            fp 7 s0 (ufqEnv m bV bitsPtr outPtr 0 0 0) vs cs (bV + 25) s)
        InitSlotPost 10 :=
      miniStateOk_mono (c' := 10)
        (fun _ h => h) (fun _ h => h) (by decide)
        (miniStateOk_setVar (cfg := cfg) (Mut := Mut')
          (dataBits := dataBits) (witBits := witBits) (fp := fp) (K := 7) (s0 := s0)
          (vs := vs) (cs := cs) (i := 4) (e := .const 0) (envOf := readEnv fp 7) (Δ := bV + 25)
          (fun s ⟨_, _, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hmc : (MiniExpr.const 0 : MiniExpr 7).memCost = 2 := rfl
            have := hf.2.2
            have h2U : 260 ≤ ufqOuterStepMem m := by
              dsimp only [ufqOuterStepMem, ufqInnerStepMem]; omega
            have h2Mul : 2 * 260 ≤ (bV + 2) * ufqOuterStepMem m :=
              Nat.mul_le_mul (by omega) h2U
            dsimp only [ufqBodyMem] at hs0Max
            exact ⟨hf, h0W, by rw [hmc]; omega⟩)
          (fun s s' ⟨hout, hlen, hf⟩ hf' hfr => by
            rw [miniFrameOk_readEnv_eq hf.1] at hf'
            dsimp only [MiniExpr.eval] at hf'
            rw [(ufqEnv_upd _ _ _ _ _ _ _).2.1] at hf'
            have hmc : (MiniExpr.const 0 : MiniExpr 7).memCost = 2 := rfl
            exact ⟨hout, lt_of_lt_of_le hlen hfr.1, hf'.1, hf'.2.1,
              by have := hf'.2.2; rw [hmc] at this; omega⟩))
    have hPresMem : ∀ {s s' : MiniState} {slot : ℕ},
        outPtr + (bV + 1) < s.mem.length → cfg.minAddr ≤ outPtr →
        (∀ j, j < slot → s.mem.getD (outPtr + j) 0 = accAt j m) →
        slot ≤ bV + 1 → MemFrame cfg.M (fun _ => False) s s' →
        outPtr + (bV + 1) < s'.mem.length ∧
        (∀ j, j < slot → s'.mem.getD (outPtr + j) 0 = accAt j m) := by
      intro s s' slot hsLen hout hmem hle hfr
      refine ⟨lt_of_lt_of_le hsLen hfr.1, fun j hj => ?_⟩
      have hlt : outPtr + j < s.mem.length := by omega
      have hneM : outPtr + j ≠ cfg.M := by have := cfg.minAddr_ge; omega
      have hg := hfr.2 (outPtr + j) hlt (fun h => h) hneM
      rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD, hmem j hj]
    let OuterInv : MiniState → Prop := fun s =>
      ∃ slot bit acc,
        slot ≤ bV + 1 ∧ s0.mem.length ≤ outPtr ∧ outPtr + (bV + 1) < s.mem.length ∧
        (∀ j, j < slot → s.mem.getD (outPtr + j) 0 = accAt j m) ∧
        FrameInv cfg Mut' dataBits witBits
          fp 7 s0 (ufqEnv m bV bitsPtr outPtr slot bit acc) vs cs
          (bV + 40 + slot * ufqOuterStepMem m) s
    let OuterBodyPre : MiniState → Prop := fun s =>
      ∃ slot bit acc,
        slot < bV + 1 ∧ s0.mem.length ≤ outPtr ∧ outPtr + (bV + 1) < s.mem.length ∧
        (∀ j, j < slot → s.mem.getD (outPtr + j) 0 = accAt j m) ∧
        FrameInv cfg Mut' dataBits witBits
          fp 7 s0 (ufqEnv m bV bitsPtr outPtr slot bit acc) vs cs
          (bV + 40 + slot * ufqOuterStepMem m + 22) s
    let OuterPost : MiniState → Prop := fun s =>
      ∃ bit acc,
        s0.mem.length ≤ outPtr ∧ outPtr + (bV + 1) < s.mem.length ∧
        (∀ j, j < bV + 1 → s.mem.getD (outPtr + j) 0 = accAt j m) ∧
        FrameInv cfg Mut' dataBits witBits
          fp 7 s0 (ufqEnv m bV bitsPtr outPtr (bV + 1) bit acc) vs cs
          (bV + 40 + (bV + 1) * ufqOuterStepMem m + 22) s
    let OuterVar : MiniState → ℕ := fun s => bV + 1 - readEnv fp 7 s 4
    have hOuterLoop : MiniStateOk lib ufqOuterLoop cfg dataBits witBits
        InitSlotPost OuterPost ((bV + 2) * (ufqOuterStepTime m + 20)) :=
      miniExecBlockOk_mono (Pre' := InitSlotPost)
        (Post' := fun _ s' => OuterPost s') (Cost' := fun _ => (bV + 2) * (ufqOuterStepTime m + 20))
        (fun s ⟨hout, hlen, hf⟩ =>
          ⟨0, 0, 0, Nat.zero_le _, hout, hlen,
            fun _ hj => absurd hj (Nat.not_lt_zero _),
            hf.1, hf.2.1, by have := hf.2.2; simpa using this⟩)
        (fun _ _ _ h => h)
        (fun s ⟨_, _, hf⟩ => by
          have hvar : OuterVar s = bV + 1 := by
            dsimp only [OuterVar]; rw [miniFrameOk_readEnv_eq hf.1]; rfl
          have hct : ufqOuterCond.timeCost = 11 := rfl
          rw [hvar, hct]; exact Nat.mul_le_mul_left _ (by omega))
        (miniStateOk_whileExpr (lib := lib) (Inv := OuterInv) (BodyPre := OuterBodyPre)
          (Post := OuterPost) (Var := OuterVar) (envOf := readEnv fp 7) (condE := ufqOuterCond)
          (BBodyMax := ufqOuterStepTime m) (vs := vs) (cs := cs)
          (fun s ⟨slot, bit, acc, hsl, hout, hlen, hmem, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hmc : ufqOuterCond.memCost = 22 := rfl
            have hMul : slot * ufqOuterStepMem m ≤ (bV + 1) * ufqOuterStepMem m :=
              Nat.mul_le_mul_right _ hsl
            have hExp : (bV + 2) * ufqOuterStepMem m =
                (bV + 1) * ufqOuterStepMem m + ufqOuterStepMem m := by ring
            have hGe : 260 ≤ ufqOuterStepMem m := by
              dsimp only [ufqOuterStepMem, ufqInnerStepMem]; omega
            have := hf.2.2; dsimp only [ufqBodyMem] at hs0Max
            exact ⟨hf.1, ⟨by simp [isMiniBinOp], trivial,
              ⟨by simp [isMiniBinOp], trivial, h1W,
                by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval, ufqEnv]; exact hbW⟩,
              trivial⟩, by rw [hmc]; omega⟩)
          (fun {codeW} hextW {offW msW bW remW} hcW hrelW hlenW hpcW
              ⟨slot, bit, acc, hsl, hout, hlen, hmem, hf⟩ hcontW =>
            unpackFieldQuery_outerStep hmW hbmW hbW hpbW hfpS0 hsl hs0Max hbitsS0
              (fun hf' idx => hyMem hf' idx) (fun hsLen hmin hmem' hle hfr =>
                hPresMem hsLen hmin hmem' hle hfr)
              hextW hcW hrelW hlenW hpcW ⟨hout, hlen, hmem, hf⟩ fun s1 hpc1 ⟨hinv1, hvar1⟩ =>
                hcontW s1 hpc1 ⟨hinv1, by
                  dsimp only [OuterVar] at hvar1 ⊢
                  rw [miniFrameOk_readEnv_eq hf.1]; exact hvar1⟩)
          (fun s s1 ⟨slot, bit, acc, hsl, hout, hlen, hmem, hf⟩ hfr hml hfs hcz => by
            rw [miniFrameOk_readEnv_eq hf.1] at hcz hfs
            have hge : bV + 1 ≤ slot := by
              change (if slot < bV + 1 then 1 else 0) = 0 at hcz
              by_contra hn
              exact absurd ((if_pos (by omega : slot < bV + 1)).symm.trans hcz) (by decide)
            have hEq : slot = bV + 1 := by omega
            subst hEq
            have hp := hPresMem hlen (by omega) hmem le_rfl hfr
            have hmc : ufqOuterCond.memCost = 22 := rfl
            exact ⟨bit, acc, hout, hp.1, hp.2, hfs, memFrame_false_to_frameMut hf.2.1 hfr,
              by have := hf.2.2; rw [hmc] at hml; omega⟩)
          (fun s s1 ⟨slot, bit, acc, hsl, hout, hlen, hmem, hf⟩ hfr hml hfs hcnz => by
            rw [miniFrameOk_readEnv_eq hf.1] at hcnz hfs
            have hlt : slot < bV + 1 := by
              change (if slot < bV + 1 then 1 else 0) ≠ 0 at hcnz
              by_contra hn; exact hcnz (if_neg hn)
            have hp := hPresMem hlen (by omega) hmem (by omega) hfr
            have hmc : ufqOuterCond.memCost = 22 := rfl
            have hv : OuterVar s1 = OuterVar s := by
              dsimp only [OuterVar]; rw [miniFrameOk_readEnv_eq hfs, miniFrameOk_readEnv_eq hf.1]
            exact ⟨⟨slot, bit, acc, hlt, hout, hp.1, hp.2, hfs,
              memFrame_false_to_frameMut hf.2.1 hfr,
              by have := hf.2.2; rw [hmc] at hml; omega⟩, by omega⟩)
          (fun _ _ _ ⟨slot, _, _, hsl, _, _, _, hf⟩ => by
            have hMul : slot * ufqOuterStepMem m ≤ (bV + 1) * ufqOuterStepMem m :=
              Nat.mul_le_mul_right _ hsl
            have hExp : (bV + 2) * ufqOuterStepMem m =
                (bV + 1) * ufqOuterStepMem m + ufqOuterStepMem m := by ring
            have hGe : 260 ≤ ufqOuterStepMem m := by
              dsimp only [ufqOuterStepMem, ufqInnerStepMem]; omega
            have := hf.2.2; dsimp only [ufqBodyMem] at hs0Max
            exact ⟨hf.1.1.hLen, by omega⟩)
          (fun _ p ⟨slot, bit, acc, hsl, hout, hlen, hmem, hf⟩ =>
            ⟨slot, bit, acc, hsl, hout, hlen, hmem, frameInv_with_pc p hf⟩)
          (fun _ _ => rfl)
          (fun _ p ⟨slot, bit, acc, hsl, hout, hlen, hmem, hf⟩ =>
            ⟨slot, bit, acc, hsl, hout, hlen, hmem, frameInv_with_pc p hf⟩)
          (fun _ p ⟨bit, acc, hout, hlen, hmem, hf⟩ =>
            ⟨bit, acc, hout, hlen, hmem, frameInv_with_pc p hf⟩)
          (fun s ⟨slot, _, _, hsl, _, _, _, hf⟩ => by
            dsimp only [OuterVar, ufqEnv]; rw [miniFrameOk_readEnv_eq hf.1]; dsimp only [ufqEnv]
            omega))
    have hRet : MiniStateOk lib
        (seqMini ((MiniExpr.var 3 : MiniExpr 7).compile 0) freeFrameProg)
        cfg dataBits witBits OuterPost PostFinal 6 := by
      intro code_ hxt_
      exact miniStateOk_mono (c' := (MiniExpr.var 3 : MiniExpr 7).timeCost + 2)
        (fun _ h => h)
        (fun s' ⟨res, hok, hfr0, hml0, hpost⟩ => ⟨res, hok, hfr0, by
          have hmc : (MiniExpr.var 3 : MiniExpr 7).memCost = 8 := rfl
          dsimp only [bodyMem, ufqBodyMem, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some] at hml0 ⊢
          have hExp : (bV + 2) * ufqOuterStepMem m =
              (bV + 1) * ufqOuterStepMem m + ufqOuterStepMem m := by ring
          have hGe : 260 ≤ ufqOuterStepMem m := by
            dsimp only [ufqOuterStepMem, ufqInnerStepMem]; omega
          omega, unpackFieldQueryPost_frame hfrOrig hpost⟩) (by decide)
        (miniStateOk_returnExpr_shrink_pres (OrigMut := Mut) (Mut := Mut')
          (e := .var 3) (envOf := readEnv fp 7)
          (PostMem := UnpackFieldQueryPost cfg) (args := [m, bV, bitsPtr])
          (Δ := bV + 40 + (bV + 1) * ufqOuterStepMem m + 22)
          (fun a ha => Or.inl ha) hMutB
          (fun s ⟨bit, acc, _, _, _, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hmc : (MiniExpr.var 3 : MiniExpr 7).memCost = 8 := rfl
            have hExp : (bV + 2) * ufqOuterStepMem m =
                (bV + 1) * ufqOuterStepMem m + ufqOuterStepMem m := by ring
            have hGe : 260 ≤ ufqOuterStepMem m := by
              dsimp only [ufqOuterStepMem, ufqInnerStepMem]; omega
            have := hf.2.2; dsimp only [ufqBodyMem] at hs0Max
            exact ⟨hf, trivial, by rw [hmc]; omega⟩)
          (fun s s' ⟨bit, acc, hout, hlen, hmem, hf⟩ _ hfrSelf hml' => by
            have hp := hPresMem hlen (by have := hf.1.2.1; omega) hmem le_rfl hfrSelf
            have hev : (MiniExpr.var 3 : MiniExpr 7).eval cfg witBits s.mem (readEnv fp 7 s) =
                outPtr := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
            rw [hev]
            have hMin : cfg.minAddr ≤ outPtr := by have := hf.1.2.1; omega
            have hExp : (bV + 2) * ufqOuterStepMem m =
                (bV + 1) * ufqOuterStepMem m + ufqOuterStepMem m := by ring
            have hGe : 260 ≤ ufqOuterStepMem m := by
              dsimp only [ufqOuterStepMem, ufqInnerStepMem]; omega
            have hmc : (MiniExpr.var 3 : MiniExpr 7).memCost = 8 := rfl
            have hMax' : s'.mem.length ≤ cfg.maxMem := by
              dsimp only [ufqBodyMem] at hs0Max; rw [hmc] at hml'; omega
            have hW : outPtr + (bV + 1) < 2 ^ cfg.W :=
              lt_trans (by omega : outPtr + (bV + 1) < s'.mem.length)
                (lt_of_le_of_lt hMax' cfg.hMaxW)
            refine ⟨m, bV, bitsPtr, outPtr, rfl, rfl, hMin, hp.1, hW,
              fun j hj => ⟨by omega, by have := cfg.minAddr_ge; omega⟩, fun _ => ?_⟩
            have htake : (List.finRange m).take m = List.finRange m :=
              List.take_of_length_le (by simp)
            refine ⟨fun j hj => ?_, ?_⟩
            · rw [hp.2 j (by omega)]
              dsimp only [accAt, ufqAccAt, unpackFieldQuery]
              rw [htake]
              congr 1; funext acc bit
              by_cases hlt : j * m + bit.1 < (bV + 1) * m
              · simp only [dif_pos hlt]
                have hg := (memFrame_false_range_getD hfrOrig
                  (fun u hu => ⟨(hbits0 u hu).1, (hbits0 u hu).2.1⟩)
                  (j * m + bit.1) hlt).2.2
                dsimp only [y]; simp only [hg]
              · simp only [dif_neg hlt]
            · rw [hp.2 bV (by omega)]
              dsimp only [accAt, ufqAccAt, unpackFieldQuery]
              rw [htake]
              congr 1; funext acc bit
              by_cases hlt : bV * m + bit.1 < (bV + 1) * m
              · simp only [dif_pos hlt]
                have hg := (memFrame_false_range_getD hfrOrig
                  (fun u hu => ⟨(hbits0 u hu).1, (hbits0 u hu).2.1⟩)
                  (bV * m + bit.1) hlt).2.2
                dsimp only [y]; simp only [hg]
              · simp only [dif_neg hlt])) hxt_
    intro code_ hxt_
    exact miniStateOk_seq hInitSlot (miniStateOk_seq hOuterLoop hRet) hxt_
  have hBodyAll : MiniStateOk lib unpackFieldQueryBody cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 7 s0
        (ufqEnv m bV bitsPtr 0 0 0 0) vs cs 0 s ∧
        s.mem.length + bodyMem [m, bV, bitsPtr] ≤ cfg.maxMem)
      PostFinal (bodyTime [m, bV, bitsPtr]) := by
    have hSeq : MiniStateOk lib unpackFieldQueryBody cfg dataBits witBits
        (fun s => FrameInv cfg Mut dataBits witBits fp 7 s0
          (ufqEnv m bV bitsPtr 0 0 0 0) vs cs 0 s ∧
          s.mem.length + bodyMem [m, bV, bitsPtr] ≤ cfg.maxMem)
        PostFinal
        (16 + (10 + (bV + 2) * (ufqOuterStepTime m + 20) + 6)) :=
      miniStateOk_seq hAlloc (fun {code'} hext' off' ms' b' rem'
          hc' hrel' hlen' hpc' hpa hcont' => by
        rcases hpa with ⟨outPtr, hp⟩
        exact hForOut outPtr hext' hc' hrel' hlen' hpc' hp hcont')
    intro code_ hxt_
    exact miniStateOk_mono (c' := bodyTime [m, bV, bitsPtr])
      (fun _ h => h) (fun _ h => h)
      (by
        dsimp only [bodyTime, ufqBodyTime, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some]
        omega)
      hSeq hxt_
  rw [henv0] at hfi
  exact hBodyAll hext hc hrel hlen hpc ⟨hfi, hmm⟩ hcont

end UnpackFieldQuery

section EvalT2PatAddr

/-- Pure spec for the first-match scan of `cmn` on row `r` with bitmask `pat`. -/
def cmnScan (vals : ℕ → ℕ) (pat r : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | k + 1 =>
    let p := cmnScan vals pat r k
    if p.1 = 0 ∧ vals k = r then (1, if pat.testBit k then 1 else 0) else p

private theorem cmnScan_none (vals : ℕ → ℕ) (pat r : ℕ) :
    ∀ k, (∀ j, j < k → vals j ≠ r) → cmnScan vals pat r k = (0, 0) := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have hp := ih (fun j hj => hk j (by omega))
    dsimp only [cmnScan]; rw [hp]
    have hne : vals k ≠ r := hk k (Nat.lt_succ_self k)
    simp [hne]

private theorem cmnScan_some (vals : ℕ → ℕ) (pat r k0 : ℕ)
    (h0 : vals k0 = r) (hmin : ∀ j, j < k0 → vals j ≠ r) :
    ∀ k, k0 < k → cmnScan vals pat r k = (1, if pat.testBit k0 then 1 else 0) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    dsimp only [cmnScan]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hkGt | rfl
    · rw [ih hkGt]; simp
    · rw [cmnScan_none vals pat r k0 hmin]; simp [h0]

private theorem cmnScan_snd_lt2 (vals : ℕ → ℕ) (pat r : ℕ) :
    ∀ k, (cmnScan vals pat r k).2 < 2 := by
  intro k
  induction k with
  | zero => simp [cmnScan]
  | succ k ih =>
    dsimp only [cmnScan]
    split_ifs <;> omega

theorem cmnScan_eq_idxOf? {a : ℕ} (cmn : List (Fin a)) (vals : ℕ → ℕ)
    (hvals : ∀ j (hj : j < cmn.length), vals j = (cmn[j]'hj).val)
    (pat : ℕ) (r : Fin a) :
    cmnScan vals pat r.val cmn.length =
      match cmn.idxOf? r with
      | some idx => (1, if pat.testBit idx then 1 else 0)
      | none => (0, 0) := by
  cases h : cmn.idxOf? r with
  | none =>
    simp only
    apply cmnScan_none
    intro j hj
    have hnot : r ∉ cmn := List.idxOf?_eq_none_iff.mp h
    have hmem : cmn[j]'hj ∈ cmn := List.getElem_mem hj
    intro heq
    apply hnot
    have hfin : (cmn[j]'hj) = r := by ext; exact (hvals j hj).symm.trans heq
    exact hfin ▸ hmem
  | some k0 =>
    simp only
    obtain ⟨hk0, hbeq, hmin⟩ := List.idxOf?_eq_some_iff.mp h
    have h0 : vals k0 = r.val := by
      rw [hvals k0 hk0]
      exact congrArg Fin.val hbeq
    have hne : ∀ j, j < k0 → vals j ≠ r.val := by
      intro j hj heq
      have hlt : j < cmn.length := lt_trans hj hk0
      have hfin : (cmn[j]'hlt) = r := by ext; exact (hvals j hlt).symm.trans heq
      have hbad := hmin j hj
      exact hbad hfin
    exact cmnScan_some vals pat r.val k0 h0 hne cmn.length hk0

/-- Evaluate `evalT2SampleAddr irredQ logQ eIdx arrPat` on `a` rows into newly allocated `addrPtr`.
Locals (`K = 15`): `0: a0`, `1: a`, `2: Q`, `3: irredQ`, `4: logQ`, `5: eIdx`, `6: cmnPtr`,
`7: pat`, `8: addrPtr`, `9: r`, `10: cnt`, `11: idx`, `12: found`, `13: hitBit`, `14: col`. -/
def et2AllocExpr : MiniExpr 15 := .var 1
def et2OuterCond : MiniExpr 15 := .bin .lt (.var 9) (.var 1)
def et2InnerCond : MiniExpr 15 := .bin .lt (.var 11) (.var 10)
def et2MatchCond : MiniExpr 15 :=
  .bin .band (.bin .eq (.var 12) (.const 0))
    (.bin .eq (.load (.bin .add (.var 6) (.bin .add (.const 1) (.var 11)))) (.var 9))
def et2HitExpr : MiniExpr 15 := .bin .band (.bin .shr (.var 7) (.var 11)) (.const 1)
def et2ArgsDeg30 : List (MiniExpr 15) := [.var 3, .var 4, .var 5, .var 9]
def et2OffExpr : MiniExpr 15 :=
  .bin .add (.var 0) (.bin .add (.bin .mul (.var 9) (.var 2)) (.var 14))
def et2DataCond : MiniExpr 15 :=
  .bin .band (.bin .lt (.var 14) (.var 2)) (.bin .lt et2OffExpr .dataLen)
def et2StoreAddr : MiniExpr 15 := .bin .add (.var 8) (.var 9)

def et2InnerStep : List MiniInstr :=
  seqMini
    (seqMini (et2MatchCond.compile 0)
      (ifJzMini []
        (seqMini (seqMini ((MiniExpr.const 1 : MiniExpr 15).compile 0) (setLocalProg 0 12))
          (seqMini (et2HitExpr.compile 0) (setLocalProg 0 13)))))
    (seqMini ((MiniExpr.bin .add (.var 11) (.const 1) : MiniExpr 15).compile 0)
      (setLocalProg 0 11))

def et2InnerLoop : List MiniInstr :=
  whileMini (et2InnerCond.compile 0) et2InnerStep

def et2NotFoundBranch (evalDeg30Off : ℕ) : List MiniInstr :=
  seqMini (seqMini (compileArgs 0 et2ArgsDeg30)
      (seqMini [⟨.call, evalDeg30Off⟩] (setLocalProg 0 14)))
    (seqMini (et2DataCond.compile 0)
      (ifJzMini (seqMini ((MiniExpr.const 0 : MiniExpr 15).compile 0) (setLocalProg 0 13))
        (seqMini ((MiniExpr.load et2OffExpr).compile 0) (setLocalProg 0 13))))

def et2OuterStep (evalDeg30Off : ℕ) : List MiniInstr :=
  seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 15).compile 0) (setLocalProg 0 11))
    (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 15).compile 0) (setLocalProg 0 12))
      (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 15).compile 0) (setLocalProg 0 13))
        (seqMini et2InnerLoop
          (seqMini
            (seqMini ((MiniExpr.var 12 : MiniExpr 15).compile 0)
              (ifJzMini (et2NotFoundBranch evalDeg30Off) []))
            (seqMini
              (seqMini (et2StoreAddr.compile 0)
                (seqMini ((MiniExpr.var 13 : MiniExpr 15).compile 1) [⟨.store, 0⟩]))
              (seqMini ((MiniExpr.bin .add (.var 9) (.const 1) : MiniExpr 15).compile 0)
                (setLocalProg 0 9)))))))

def evalT2PatAddrBody (evalDeg30Off : ℕ) : List MiniInstr :=
  seqMini (seqMini (et2AllocExpr.compile 0) (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 8)))
    (seqMini (seqMini ((MiniExpr.load (.var 6) : MiniExpr 15).compile 0) (setLocalProg 0 10))
      (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 15).compile 0) (setLocalProg 0 9))
        (seqMini (whileMini (et2OuterCond.compile 0) (et2OuterStep evalDeg30Off))
          (seqMini ((MiniExpr.var 8 : MiniExpr 15).compile 0) freeFrameProg))))

def evalT2PatAddrCode (evalDeg30Off : ℕ) : List MiniInstr :=
  seqMini (allocFrameProg 8 15) (evalT2PatAddrBody evalDeg30Off)

def et2InnerStepMem : ℕ := 132
def et2InnerStepTime : ℕ := 61
def et2StepMem (logQ : ℕ) : ℕ := 4400 + evalDeg30Mem logQ
def et2StepTime (logQ : ℕ) : ℕ := 2500 + evalDeg30Time logQ
def et2BodyMem (a logQ : ℕ) : ℕ := a + 120 + (a + 1) * et2StepMem logQ
def et2BodyTime (a logQ : ℕ) : ℕ := 40 + (a + 1) * (et2StepTime logQ + 20) + 20
def et2Mem (a logQ : ℕ) : ℕ := 15 + 4 + 14 * 8 + et2BodyMem a logQ
def et2Time (a logQ : ℕ) : ℕ := 2 + 6 * 8 + et2BodyTime a logQ

def et2Env (a0 a Q irredQ logQ eIdx cmnPtr pat addrPtr r cnt idx found hitBit col : ℕ) :
    Fin 15 → ℕ
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a
  | ⟨2, _⟩ => Q
  | ⟨3, _⟩ => irredQ
  | ⟨4, _⟩ => logQ
  | ⟨5, _⟩ => eIdx
  | ⟨6, _⟩ => cmnPtr
  | ⟨7, _⟩ => pat
  | ⟨8, _⟩ => addrPtr
  | ⟨9, _⟩ => r
  | ⟨10, _⟩ => cnt
  | ⟨11, _⟩ => idx
  | ⟨12, _⟩ => found
  | ⟨13, _⟩ => hitBit
  | ⟨14, _⟩ => col

private theorem et2Env_upd
    (a0 a Q irredQ logQ eIdx cmnPtr pat addrPtr r cnt idx found hitBit col : ℕ) :
    Function.update (et2Env a0 a Q irredQ logQ eIdx cmnPtr pat addrPtr r cnt idx found hitBit col)
      8 addrPtr = et2Env a0 a Q irredQ logQ eIdx cmnPtr pat addrPtr r cnt idx found hitBit col ∧
    Function.update (et2Env a0 a Q irredQ logQ eIdx cmnPtr pat addrPtr r cnt idx found hitBit col)
      9 r = et2Env a0 a Q irredQ logQ eIdx cmnPtr pat addrPtr r cnt idx found hitBit col ∧
    Function.update (et2Env a0 a Q irredQ logQ eIdx cmnPtr pat addrPtr r cnt idx found hitBit col)
      10 cnt = et2Env a0 a Q irredQ logQ eIdx cmnPtr pat addrPtr r cnt idx found hitBit col ∧
    Function.update (et2Env a0 a Q irredQ logQ eIdx cmnPtr pat addrPtr r cnt idx found hitBit col)
      11 idx = et2Env a0 a Q irredQ logQ eIdx cmnPtr pat addrPtr r cnt idx found hitBit col ∧
    Function.update (et2Env a0 a Q irredQ logQ eIdx cmnPtr pat addrPtr r cnt idx found hitBit col)
      12 found = et2Env a0 a Q irredQ logQ eIdx cmnPtr pat addrPtr r cnt idx found hitBit col ∧
    Function.update (et2Env a0 a Q irredQ logQ eIdx cmnPtr pat addrPtr r cnt idx found hitBit col)
      13 hitBit = et2Env a0 a Q irredQ logQ eIdx cmnPtr pat addrPtr r cnt idx found hitBit col ∧
    Function.update (et2Env a0 a Q irredQ logQ eIdx cmnPtr pat addrPtr r cnt idx found hitBit col)
      14 col = et2Env a0 a Q irredQ logQ eIdx cmnPtr pat addrPtr r cnt idx found hitBit col := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext j <;> fin_cases j <;> rfl

def EvalT2PatAddrPre (cfg : MiniCfg) (m0 : List ℕ) (args : List ℕ) : Prop :=
  ∃ a0 a Q irredQ logQ eIdx cmnPtr pat,
    args = [a0, a, Q, irredQ, logQ, eIdx, cmnPtr, pat] ∧
    Q = 2 ^ logQ ∧ 2 ^ logQ ≤ irredQ ∧ irredQ < 2 ^ (logQ + 1) ∧ a ≤ Q ∧
    2 * logQ + 1 < cfg.W ∧ eIdx < 2 ^ cfg.W ∧ a0 + a * Q < 2 ^ cfg.W ∧
    cmnPtr + 32 < 2 ^ cfg.W ∧ cmnPtr < m0.length ∧ cmnPtr ≠ cfg.M ∧
    m0.getD cmnPtr 0 ≤ 30 ∧
    (∀ j, j < m0.getD cmnPtr 0 → cmnPtr + 1 + j < m0.length ∧ cmnPtr + 1 + j ≠ cfg.M)

def EvalT2PatAddrPost (cfg : MiniCfg) (dataBits : ℕ → Bool) (m0 args m' res : List ℕ) : Prop :=
  ∃ a0 a Q irredQ logQ eIdx cmnPtr pat addrPtr,
    args = [a0, a, Q, irredQ, logQ, eIdx, cmnPtr, pat] ∧ res = [addrPtr] ∧
    cfg.minAddr ≤ addrPtr ∧ addrPtr + a < m'.length ∧ addrPtr + a < 2 ^ cfg.W ∧
    (∀ j, j < a → addrPtr + j < m'.length ∧ addrPtr + j ≠ cfg.M ∧ m'.getD (addrPtr + j) 0 < 2) ∧
    ((cmnPtr < m0.length ∧ cmnPtr ≠ cfg.M ∧
        ∀ j, j < m0.getD cmnPtr 0 → cmnPtr + 1 + j < m0.length ∧ cmnPtr + 1 + j ≠ cfg.M) →
      ∀ (cmn : List (Fin a)), cmn.length = m0.getD cmnPtr 0 →
        (∀ j (hj : j < cmn.length), m0.getD (cmnPtr + 1 + j) 0 = (cmn[j]'hj).val) →
        let arrPat : Fin a → Fin Q → Bool := fun r col =>
          match cmn.idxOf? r with
          | none =>
            let off := a0 + (r.val * Q + col.val)
            if off < cfg.M then dataBits off else false
          | some idx =>
            if col.val = evalDeg30Addr irredQ logQ eIdx r.val then pat.testBit idx
            else
              let off := a0 + (r.val * Q + col.val)
              if off < cfg.M then dataBits off else false
        let addr := evalT2SampleAddr irredQ logQ eIdx arrPat
        ∀ r : Fin a, m'.getD (addrPtr + r.val) 0 = if addr r then 1 else 0)

theorem evalT2PatAddrPre_frameFalse {cfg : MiniCfg} {m0 m1 : MiniState} {args : List ℕ}
    (hfr : MemFrame cfg.M (fun _ => False) m0 m1)
    (hp : EvalT2PatAddrPre cfg m0.mem args) :
    EvalT2PatAddrPre cfg m1.mem args := by
  rcases hp with ⟨a0, a, Q, iQ, lQ, eIdx, cmnPtr, pat, ha, hQ, hiLo, hiHi, haQ,
    h2W, heW, haW, hcW, hcl, hcm, hcLe, hcRng⟩
  have hcnt := memFrame_false_range_getD hfr (len := 1) (ptr := cmnPtr)
    (fun u hu => ⟨by omega, by omega⟩) 0 (by decide)
  have hcntEq : m1.mem.getD cmnPtr 0 = m0.mem.getD cmnPtr 0 := by simpa using hcnt.2.2
  refine ⟨a0, a, Q, iQ, lQ, eIdx, cmnPtr, pat, ha, hQ, hiLo, hiHi, haQ, h2W, heW, haW, hcW,
    lt_of_lt_of_le hcl hfr.1, hcm, by rw [hcntEq]; exact hcLe, fun j hj => ?_⟩
  rw [hcntEq] at hj
  have hok := hcRng j hj
  exact ⟨lt_of_lt_of_le hok.1 hfr.1, hok.2⟩

theorem evalT2PatAddrPre_callPush {cfg : MiniCfg} {m : MiniState} {args : List ℕ} {pc0 : ℕ}
    (_hm : m.mem.length + 2 ≤ cfg.maxMem)
    (hp : EvalT2PatAddrPre cfg m.mem args) :
    EvalT2PatAddrPre cfg (miniCallPush cfg.M (pc0 + 1) m).mem args := by
  rcases hp with ⟨a0, a, Q, iQ, lQ, eIdx, cmnPtr, pat, ha, hQ, hiLo, hiHi, haQ,
    h2W, heW, haW, hcW, hcl, hcm, hcLe, hcRng⟩
  have hcnt := (miniCallPush_range_getD (M := cfg.M) (v := pc0 + 1) (m := m)
    (len := 1) (ptr := cmnPtr) (fun u hu => ⟨by omega, by omega⟩)).2 0 (by decide)
  have hcntEq : (miniCallPush cfg.M (pc0 + 1) m).mem.getD cmnPtr 0 = m.mem.getD cmnPtr 0 := by
    simpa using hcnt.2.2
  refine ⟨a0, a, Q, iQ, lQ, eIdx, cmnPtr, pat, ha, hQ, hiLo, hiHi, haQ, h2W, heW, haW, hcW,
    by simp [miniCallPush]; omega, hcm, by rw [hcntEq]; exact hcLe, fun j hj => ?_⟩
  rw [hcntEq] at hj
  have hok := hcRng j hj
  exact ⟨by simp [miniCallPush]; omega, hok.2⟩

theorem evalT2PatAddrPost_frame {cfg : MiniCfg} {dataBits : ℕ → Bool} {m0 m1 m2 : MiniState}
    {args res : List ℕ}
    (h01 : MemFrame cfg.M (fun _ => False) m0 m1)
    (hp : EvalT2PatAddrPost cfg dataBits m1.mem args m2.mem res) :
    EvalT2PatAddrPost cfg dataBits m0.mem args m2.mem res := by
  rcases hp with ⟨a0, a, Q, iQ, lQ, eIdx, cmnPtr, pat, addrPtr, ha, hr, hmin, hlen, hW, hrange, hfn⟩
  refine ⟨a0, a, Q, iQ, lQ, eIdx, cmnPtr, pat, addrPtr, ha, hr, hmin, hlen, hW, hrange,
    fun ⟨hcl, hcm, hcRng⟩ cmn hcmLen hcmVals => ?_⟩
  have hcnt := memFrame_false_range_getD h01 (len := 1) (ptr := cmnPtr)
    (fun u hu => ⟨by omega, by omega⟩) 0 (by decide)
  have hcntEq : m1.mem.getD cmnPtr 0 = m0.mem.getD cmnPtr 0 := by simpa using hcnt.2.2
  refine hfn ⟨lt_of_lt_of_le hcl h01.1, hcm, fun j hj => ?_⟩ cmn (by rw [hcntEq]; exact hcmLen)
    fun j hj => ?_
  · rw [hcntEq] at hj
    have hok := hcRng j hj
    exact ⟨lt_of_lt_of_le hok.1 h01.1, hok.2⟩
  · have hok := hcRng j (by rw [← hcmLen]; exact hj)
    have hg := h01.2 (cmnPtr + 1 + j) hok.1 (fun h => h) hok.2
    rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD, hcmVals j hj]

private theorem t5_ifExpr {lib bThen bElse : List MiniInstr} {cfg : MiniCfg}
    {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp K : ℕ}
    {Pre ThenPre ElsePre Post : MiniState → Prop} {BThen BElse : ℕ}
    (envOf : MiniState → Fin K → ℕ) (condE : MiniExpr K) (vs cs : List ℕ)
    (hP : ∀ s, Pre s → MiniFrameOk cfg Mut dataBits witBits s fp K (envOf s) [] vs cs ∧
      condE.safe cfg witBits s.mem (envOf s) ∧
      s.mem.length + condE.memCost + 12 ≤ cfg.maxMem)
    (hThenStep : ∀ s s', Pre s → MemFrame cfg.M (fun _ => False) s s' →
      s'.mem.length ≤ s.mem.length + condE.memCost →
      MiniFrameOk cfg Mut dataBits witBits s' fp K (envOf s) [] vs cs →
      condE.eval cfg witBits s.mem (envOf s) = 0 → ThenPre s')
    (hElseStep : ∀ s s', Pre s → MemFrame cfg.M (fun _ => False) s s' →
      s'.mem.length ≤ s.mem.length + condE.memCost →
      MiniFrameOk cfg Mut dataBits witBits s' fp K (envOf s) [] vs cs →
      condE.eval cfg witBits s.mem (envOf s) ≠ 0 → ElsePre s')
    (hQSafe : ∀ (_ _ : MiniState) s, Post s →
      cfg.minAddr ≤ s.mem.length ∧ s.mem.length + 4 ≤ cfg.maxMem)
    (hQPc : ∀ (_ : MiniState) p s, Post s → Post { s with pc := p })
    (_hThenPc : ∀ (_ : MiniState) p s, ThenPre s → ThenPre { s with pc := p })
    (_hElsePc : ∀ (_ : MiniState) p s, ElsePre s → ElsePre { s with pc := p })
    (hThenOk : MiniStateOk lib bThen cfg dataBits witBits ThenPre Post BThen)
    (hElseOk : MiniStateOk lib bElse cfg dataBits witBits ElsePre Post BElse) :
    MiniStateOk lib (seqMini (condE.compile 0) (ifJzMini bThen bElse)) cfg dataBits witBits
      Pre Post (condE.timeCost + max BThen BElse + 2) :=
  miniStateOk_ifExpr envOf condE vs cs hP
    (miniStateOk_mono
      (fun s ⟨s0, hp, hev0, hfs, hfr, hml⟩ => hThenStep s0 s hp hfr hml hfs hev0)
      (fun _ h => h) le_rfl hThenOk)
    (miniStateOk_mono
      (fun s ⟨s0, hp, hevnz, hfs, hfr, hml⟩ => hElseStep s0 s hp hfr hml hfs hevnz)
      (fun _ h => h) le_rfl hElseOk)
    (fun s hs => hQSafe s s s hs)
    (fun s p hs => hQPc s p s hs)

private theorem t5_seqMini_assoc (b1 b2 b3 : List MiniInstr) :
    seqMini (seqMini b1 b2) b3 = seqMini b1 (seqMini b2 b3) := by
  simp only [seqMini, shiftMiniBlock, List.map_append, List.map_map, List.append_assoc,
    List.length_append, List.length_map]
  congr 1; congr 1
  exact List.map_congr_left fun ins _ => (shiftMiniLocal_add b1.length b2.length ins).symm

private theorem miniStateOk_castProg {lib p1 p2 : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} {P Q : MiniState → Prop} {c : ℕ}
    (hp : p1 = p2) (h : MiniStateOk lib p1 cfg dataBits witBits P Q c) :
    MiniStateOk lib p2 cfg dataBits witBits P Q c := by
  subst hp; exact h

private theorem t5_monoCast {lib p1 p2 : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} {P P' Q Q' : MiniState → Prop} {c c' : ℕ}
    (h : MiniStateOk lib p1 cfg dataBits witBits P Q c) (hp : p1 = p2)
    (hP : ∀ s, P' s → P s) (hQ : ∀ s, Q s → Q' s) (hc : c ≤ c') :
    MiniStateOk lib p2 cfg dataBits witBits P' Q' c' :=
  miniStateOk_mono hP hQ hc (miniStateOk_castProg hp h)

private theorem et2_nf_time_le (t : ℕ) :
    4 + max (107 + t) 10 + 2 ≤ 113 + t := by omega

private def et2EvalRow (dataBits : ℕ → Bool) (M a0 Q iQ lQ eIdx pat cnt : ℕ)
    (vals : ℕ → ℕ) (r : ℕ) : ℕ :=
  let p := cmnScan vals pat r cnt
  if p.1 = 1 then p.2
  else
    let col := evalDeg30Addr iQ lQ eIdx r
    let off := a0 + (r * Q + col)
    if off < M then (if dataBits off then 1 else 0) else 0

private theorem evalT2PatAddr_innerLoop {lib : List MiniInstr} {cfg : MiniCfg}
    {Mut' : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp : ℕ} {s0 orig : MiniState} {vs cs : List ℕ}
    {a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt col0 Δ0 : ℕ}
    {vals : ℕ → ℕ}
    (hcW : cmnPtr + 32 < 2 ^ cfg.W)
    (hcRng0 : ∀ j, j < cnt → cmnPtr + 1 + j < orig.mem.length ∧ cmnPtr + 1 + j ≠ cfg.M)
    (hcntLe : cnt ≤ 30) (hr : r < a)
    (hBudR : s0.mem.length + a + 120 + r * et2StepMem lQ + 8600 + 2 * evalDeg30Mem lQ ≤
      cfg.maxMem)
    (hΔ0 : Δ0 = a + 52 + r * et2StepMem lQ + 18)
    (hfpS0 : fp + 15 ≤ s0.mem.length)
    (hCmnPres : ∀ {s : MiniState} {env : Fin 15 → ℕ} {Δ : ℕ},
      FrameInv cfg Mut' dataBits witBits fp 15 s0 env vs cs Δ s →
      cmnPtr < s.mem.length ∧ s.mem.getD cmnPtr 0 = cnt ∧
      (∀ j, j < cnt → cmnPtr + 1 + j < s.mem.length ∧ s.mem.getD (cmnPtr + 1 + j) 0 = vals j))
    (hPresMem : ∀ {s s' : MiniState},
      addrPtr + a < s.mem.length → cfg.minAddr ≤ addrPtr →
      (∀ j, j < r → s.mem.getD (addrPtr + j) 0 =
        et2EvalRow dataBits cfg.M a0 Q iQ lQ eIdx pat cnt vals j) →
      r ≤ a → MemFrame cfg.M (fun _ => False) s s' →
      addrPtr + a < s'.mem.length ∧
      (∀ j, j < r → s'.mem.getD (addrPtr + j) 0 =
        et2EvalRow dataBits cfg.M a0 Q iQ lQ eIdx pat cnt vals j)) :
    MiniStateOk lib et2InnerLoop cfg dataBits witBits
      (fun s => s0.mem.length ≤ addrPtr ∧ addrPtr + a < s.mem.length ∧
        (∀ j, j < r → s.mem.getD (addrPtr + j) 0 =
          et2EvalRow dataBits cfg.M a0 Q iQ lQ eIdx pat cnt vals j) ∧
        FrameInv cfg Mut' dataBits witBits fp 15 s0
          (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt 0 0 0 col0) vs cs (Δ0 + 36) s)
      (fun s => s0.mem.length ≤ addrPtr ∧ addrPtr + a < s.mem.length ∧
        (∀ j, j < r → s.mem.getD (addrPtr + j) 0 =
          et2EvalRow dataBits cfg.M a0 Q iQ lQ eIdx pat cnt vals j) ∧
        FrameInv cfg Mut' dataBits witBits fp 15 s0
          (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt cnt
            (cmnScan vals pat r cnt).1 (cmnScan vals pat r cnt).2 col0)
          vs cs (Δ0 + 36 + cnt * et2InnerStepMem + 18) s)
      2232 := by
  subst hΔ0
  have h0W : 0 < 2 ^ cfg.W := Nat.two_pow_pos _
  have h1W : 1 < 2 ^ cfg.W :=
    lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  let evalRow := et2EvalRow dataBits cfg.M a0 Q iQ lQ eIdx pat cnt vals
  let Δ0 := a + 52 + r * et2StepMem lQ + 18
  let P1 : MiniState → Prop := fun s =>
    s0.mem.length ≤ addrPtr ∧ addrPtr + a < s.mem.length ∧
    (∀ j, j < r → s.mem.getD (addrPtr + j) 0 = evalRow j) ∧
    FrameInv cfg Mut' dataBits witBits fp 15 s0
      (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt 0 0 0 col0) vs cs (Δ0 + 36) s
  let P2 : MiniState → Prop := fun s =>
    s0.mem.length ≤ addrPtr ∧ addrPtr + a < s.mem.length ∧
    (∀ j, j < r → s.mem.getD (addrPtr + j) 0 = evalRow j) ∧
    FrameInv cfg Mut' dataBits witBits fp 15 s0
      (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt cnt
        (cmnScan vals pat r cnt).1 (cmnScan vals pat r cnt).2 col0)
      vs cs (Δ0 + 36 + cnt * et2InnerStepMem + 18) s
  let InnerInv : MiniState → Prop := fun s =>
    ∃ k ≤ cnt, s0.mem.length ≤ addrPtr ∧ addrPtr + a < s.mem.length ∧
      (∀ j, j < r → s.mem.getD (addrPtr + j) 0 = evalRow j) ∧
      FrameInv cfg Mut' dataBits witBits fp 15 s0
        (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt k
          (cmnScan vals pat r k).1 (cmnScan vals pat r k).2 col0)
        vs cs (Δ0 + 36 + k * et2InnerStepMem) s
  let InnerPre : MiniState → Prop := fun s =>
    ∃ k < cnt, s0.mem.length ≤ addrPtr ∧ addrPtr + a < s.mem.length ∧
      (∀ j, j < r → s.mem.getD (addrPtr + j) 0 = evalRow j) ∧
      FrameInv cfg Mut' dataBits witBits fp 15 s0
        (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt k
          (cmnScan vals pat r k).1 (cmnScan vals pat r k).2 col0)
        vs cs (Δ0 + 36 + k * et2InnerStepMem + 18) s
  let InnerVar : MiniState → ℕ := fun s => cnt - readEnv fp 15 s 11
  have hInnerIter : ∀ k < cnt,
      MiniStateOk lib et2InnerStep cfg dataBits witBits
        (fun s => s0.mem.length ≤ addrPtr ∧ addrPtr + a < s.mem.length ∧
          (∀ j, j < r → s.mem.getD (addrPtr + j) 0 = evalRow j) ∧
          FrameInv cfg Mut' dataBits witBits fp 15 s0
            (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt k
              (cmnScan vals pat r k).1 (cmnScan vals pat r k).2 col0)
            vs cs (Δ0 + 36 + k * et2InnerStepMem + 18) s)
        (fun s => InnerInv s ∧ InnerVar s < cnt - k) et2InnerStepTime := fun k hk => by
    let Δi := Δ0 + 36 + k * et2InnerStepMem + 18
    have hkMul : k * et2InnerStepMem ≤ 30 * 132 := by
      dsimp only [et2InnerStepMem]; exact Nat.mul_le_mul_right _ (by omega)
    let f0 := (cmnScan vals pat r k).1
    let b0 := (cmnScan vals pat r k).2
    let pNext := cmnScan vals pat r (k + 1)
    let MidMatch : MiniState → Prop := fun s =>
      s0.mem.length ≤ addrPtr ∧ addrPtr + a < s.mem.length ∧
      (∀ j, j < r → s.mem.getD (addrPtr + j) 0 = evalRow j) ∧
      FrameInv cfg Mut' dataBits witBits fp 15 s0
        (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt k pNext.1 pNext.2 col0)
        vs cs (Δi + 92) s
    have hCond : MiniStateOk lib
        (seqMini (et2MatchCond.compile 0)
          (ifJzMini []
            (seqMini (seqMini ((MiniExpr.const 1 : MiniExpr 15).compile 0) (setLocalProg 0 12))
              (seqMini (et2HitExpr.compile 0) (setLocalProg 0 13)))))
        cfg dataBits witBits
        (fun s => s0.mem.length ≤ addrPtr ∧ addrPtr + a < s.mem.length ∧
          (∀ j, j < r → s.mem.getD (addrPtr + j) 0 = evalRow j) ∧
          FrameInv cfg Mut' dataBits witBits fp 15 s0
            (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt k f0 b0 col0)
            vs cs Δi s)
        MidMatch 50 := by
      let CondPre : MiniState → Prop := fun s =>
        s0.mem.length ≤ addrPtr ∧ addrPtr + a < s.mem.length ∧
        (∀ j, j < r → s.mem.getD (addrPtr + j) 0 = evalRow j) ∧
        FrameInv cfg Mut' dataBits witBits fp 15 s0
          (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt k f0 b0 col0) vs cs Δi s
      let ThenPre : MiniState → Prop := fun s =>
        ¬ (f0 = 0 ∧ vals k = r) ∧
        s0.mem.length ≤ addrPtr ∧ addrPtr + a < s.mem.length ∧
        (∀ j, j < r → s.mem.getD (addrPtr + j) 0 = evalRow j) ∧
        FrameInv cfg Mut' dataBits witBits fp 15 s0
          (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt k f0 b0 col0) vs cs (Δi + 48) s
      let ElsePre : MiniState → Prop := fun s =>
        f0 = 0 ∧ vals k = r ∧
        s0.mem.length ≤ addrPtr ∧ addrPtr + a < s.mem.length ∧
        (∀ j, j < r → s.mem.getD (addrPtr + j) 0 = evalRow j) ∧
        FrameInv cfg Mut' dataBits witBits fp 15 s0
          (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt k f0 b0 col0) vs cs (Δi + 48) s
      have hThen : MiniStateOk lib [] cfg dataBits witBits ThenPre MidMatch 24 :=
        miniStateOk_mono (c' := 24)
          (fun s ⟨hne, had, hlen, hmem, hf⟩ => by
            have hne' : ¬ ((cmnScan vals pat r k).1 = 0 ∧ vals k = r) := hne
            have hpN : pNext.1 = f0 ∧ pNext.2 = b0 := by
              dsimp only [pNext, cmnScan]; rw [if_neg hne']; exact ⟨rfl, rfl⟩
            refine ⟨had, hlen, hmem, ?_⟩
            rw [hpN.1, hpN.2]
            exact ⟨hf.1, hf.2.1, by have := hf.2.2; omega⟩)
          (fun _ h => h) (by decide) miniStateOk_nil
      have hElse : MiniStateOk lib
          (seqMini (seqMini ((MiniExpr.const 1 : MiniExpr 15).compile 0) (setLocalProg 0 12))
            (seqMini (et2HitExpr.compile 0) (setLocalProg 0 13)))
          cfg dataBits witBits ElsePre MidMatch 24 := by
        let MidE : MiniState → Prop := fun s =>
          f0 = 0 ∧ vals k = r ∧
          s0.mem.length ≤ addrPtr ∧ addrPtr + a < s.mem.length ∧
          (∀ j, j < r → s.mem.getD (addrPtr + j) 0 = evalRow j) ∧
          FrameInv cfg Mut' dataBits witBits fp 15 s0
            (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt k 1 b0 col0) vs cs (Δi + 60) s
        have hE1 : MiniStateOk lib
            (seqMini ((MiniExpr.const 1 : MiniExpr 15).compile 0) (setLocalProg 0 12))
            cfg dataBits witBits ElsePre MidE 6 :=
          miniStateOk_mono (c' := (MiniExpr.const 1 : MiniExpr 15).timeCost + 5)
            (fun _ h => h) (fun _ h => h) (by decide)
            (miniStateOk_setVar (cfg := cfg) (Mut := Mut') (dataBits := dataBits)
              (witBits := witBits) (fp := fp) (K := 15) (s0 := s0) (vs := vs) (cs := cs)
              (i := 12) (e := .const 1) (envOf := readEnv fp 15) (Δ := Δi + 48)
              (fun s ⟨_, _, _, _, _, hf⟩ => by
                rw [miniFrameOk_readEnv_eq hf.1]
                have hmc : (MiniExpr.const 1 : MiniExpr 15).memCost = 2 := rfl
                have := hf.2.2; dsimp only [Δi, Δ0, et2InnerStepMem] at this hkMul ⊢
                exact ⟨hf, h1W, by rw [hmc]; omega⟩)
              (fun s s' ⟨hf0, hvr, had, hlen, hmem, hf⟩ hf' hfr => by
                have hupd : Function.update
                    (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt k f0 b0 col0) 12 1 =
                    et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt k 1 b0 col0 := by
                  funext j; fin_cases j <;> rfl
                dsimp only [MiniExpr.eval] at hf'
                rw [miniFrameOk_readEnv_eq hf.1, hupd] at hf'
                have hminA : fp + 15 ≤ addrPtr := by omega
                have hp : addrPtr + a < s'.mem.length ∧
                    (∀ j, j < r → s'.mem.getD (addrPtr + j) 0 = evalRow j) := by
                  refine ⟨lt_of_lt_of_le hlen hfr.1, fun j hj => ?_⟩
                  have hneF : ¬ (fp ≤ addrPtr + j ∧ addrPtr + j < fp + 15) := by omega
                  have hneM : addrPtr + j ≠ cfg.M := by
                    have := hf.1.2.1; have := cfg.minAddr_ge; omega
                  have hg := hfr.2 (addrPtr + j) (by omega) hneF hneM
                  rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD, hmem j hj]
                have hmc : (MiniExpr.const 1 : MiniExpr 15).memCost = 2 := rfl
                exact ⟨hf0, hvr, had, hp.1, hp.2, hf'.1, hf'.2.1,
                  by have := hf'.2.2; rw [hmc] at this; omega⟩))
        have hE2 : MiniStateOk lib (seqMini (et2HitExpr.compile 0) (setLocalProg 0 13))
            cfg dataBits witBits MidE MidMatch 18 := by
          intro code_ hxt_
          exact miniStateOk_mono (P := MidE) (Q := MidMatch) (c' := 18)
            (fun _ h => h) (fun _ h => h)
            (by rw [show et2HitExpr.timeCost = 11 from rfl]; omega)
            (miniStateOk_setVar (cfg := cfg) (Mut := Mut') (dataBits := dataBits)
              (witBits := witBits) (fp := fp) (K := 15) (s0 := s0) (vs := vs) (cs := cs)
              (P := MidE) (i := 13) (e := et2HitExpr) (envOf := readEnv fp 15) (Δ := Δi + 60)
              (fun s ⟨_, _, _, _, _, hf⟩ => by
                rw [miniFrameOk_readEnv_eq hf.1]
                have hmc : et2HitExpr.memCost = 22 := rfl
                have := hf.2.2; dsimp only [Δi, Δ0, et2InnerStepMem] at this hkMul ⊢
                exact ⟨hf, ⟨by simp [isMiniBinOp],
                  ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩, h1W, trivial⟩,
                  by rw [hmc]; omega⟩)
              (fun s s' ⟨hf0, hvr, had, hlen, hmem, hf⟩ hf' hfr => by
                rw [miniFrameOk_readEnv_eq hf.1] at hf'
                have hev : et2HitExpr.eval cfg witBits s.mem
                    (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt k 1 b0 col0) =
                    if pat.testBit k then 1 else 0 := by
                  change (pat >>> k) &&& 1 = if pat.testBit k then 1 else 0
                  rw [Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq,
                    Nat.shiftRight_eq_div_pow]
                  cases Nat.mod_two_eq_zero_or_one (pat / 2 ^ k) with
                  | inl h => simp [h]
                  | inr h => simp [h]
                have hupd : Function.update
                    (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt k 1 b0 col0) 13
                    (if pat.testBit k then 1 else 0) =
                    et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt k 1
                      (if pat.testBit k then 1 else 0) col0 := by
                  funext j; fin_cases j <;> rfl
                rw [hev, hupd] at hf'
                have hpN : pNext.1 = 1 ∧ pNext.2 = if pat.testBit k then 1 else 0 := by
                  dsimp only [pNext, cmnScan]
                  rw [show (cmnScan vals pat r k).1 = 0 from hf0, if_pos ⟨rfl, hvr⟩]; simp
                have hminA : fp + 15 ≤ addrPtr := by omega
                have hp : addrPtr + a < s'.mem.length ∧
                    (∀ j, j < r → s'.mem.getD (addrPtr + j) 0 = evalRow j) := by
                  refine ⟨lt_of_lt_of_le hlen hfr.1, fun j hj => ?_⟩
                  have hneF : ¬ (fp ≤ addrPtr + j ∧ addrPtr + j < fp + 15) := by omega
                  have hneM : addrPtr + j ≠ cfg.M := by
                    have := hf.1.2.1; have := cfg.minAddr_ge; omega
                  have hg := hfr.2 (addrPtr + j) (by omega) hneF hneM
                  rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD, hmem j hj]
                have hmc : et2HitExpr.memCost = 22 := rfl
                refine ⟨had, hp.1, hp.2, ?_⟩
                rw [hpN.1, hpN.2]
                exact ⟨hf'.1, hf'.2.1, by have := hf'.2.2; rw [hmc] at this; omega⟩)) hxt_
        intro code_ hxt_
        exact miniStateOk_mono (P := ElsePre) (Q := MidMatch) (c' := 24)
          (fun _ h => h) (fun _ h => h) (by decide) (miniStateOk_seq hE1 hE2) hxt_
      intro code_ hxt_
      exact miniStateOk_mono (c' := et2MatchCond.timeCost + 24 + 2)
        (fun _ h => h) (fun _ h => h) (by have : et2MatchCond.timeCost = 24 := rfl; omega)
        (t5_ifExpr (lib := lib) (condE := et2MatchCond) (Pre := CondPre)
          (ThenPre := ThenPre) (ElsePre := ElsePre) (Post := MidMatch)
          (envOf := readEnv fp 15) (vs := vs) (cs := cs)
          (fun s ⟨_, _, _, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hcmP := (hCmnPres hf).2.2 k hk
            have hkW : 1 + k < 2 ^ cfg.W := by
              have h32 : 32 ≤ cmnPtr + 32 := Nat.le_add_left 32 cmnPtr; omega
            have hpkW : cmnPtr + (1 + k) < 2 ^ cfg.W := by omega
            have hmc : et2MatchCond.memCost = 48 := rfl
            have := hf.2.2; dsimp only [Δi, Δ0, et2InnerStepMem] at this hkMul ⊢
            exact ⟨hf.1, ⟨by simp [isMiniBinOp], ⟨by simp [isMiniBinOp], trivial, h0W, trivial⟩,
              ⟨by simp [isMiniBinOp],
                ⟨⟨by simp [isMiniBinOp], trivial,
                    ⟨by simp [isMiniBinOp], h1W, trivial, hkW⟩, hpkW⟩,
                  (by
                    dsimp only [MiniExpr.eval, miniBinEval, et2Env]
                    rw [← Nat.add_assoc]
                    exact hcmP.1),
                  (by dsimp only [MiniExpr.eval, miniBinEval, et2Env]; rw [← Nat.add_assoc]
                      exact (hcRng0 k hk).2)⟩,
                trivial, trivial⟩, trivial⟩, by rw [hmc]; omega⟩)
          (fun s s' ⟨had, hlen, hmem, hf⟩ hfr hml hfs hev0 => by
            rw [miniFrameOk_readEnv_eq hf.1] at hev0 hfs
            have hvalK := (hCmnPres hf).2.2 k hk
            have hne : ¬ (f0 = 0 ∧ vals k = r) := by
              change ((if f0 = 0 then 1 else 0) &&&
                (if s.mem.getD (cmnPtr + (1 + k)) 0 = r then 1 else 0)) = 0 at hev0
              rw [show cmnPtr + (1 + k) = cmnPtr + 1 + k from by omega, hvalK.2] at hev0
              intro ⟨h1, h2⟩; simp [h1, h2] at hev0
            have hp := hPresMem hlen (by have := hf.1.2.1; omega) hmem (by omega) hfr
            have hmc : et2MatchCond.memCost = 48 := rfl
            exact ⟨hne, had, hp.1, hp.2, hfs, memFrame_false_to_frameMut hf.2.1 hfr,
              by have := hf.2.2; rw [hmc] at hml; omega⟩)
          (fun s s' ⟨had, hlen, hmem, hf⟩ hfr hml hfs hevnz => by
            rw [miniFrameOk_readEnv_eq hf.1] at hevnz hfs
            have hvalK := (hCmnPres hf).2.2 k hk
            have heqK : f0 = 0 ∧ vals k = r := by
              change ((if f0 = 0 then 1 else 0) &&&
                (if s.mem.getD (cmnPtr + (1 + k)) 0 = r then 1 else 0)) ≠ 0 at hevnz
              rw [show cmnPtr + (1 + k) = cmnPtr + 1 + k from by omega, hvalK.2] at hevnz
              by_contra h
              have : ((if f0 = 0 then 1 else 0) &&& (if vals k = r then 1 else 0)) = 0 := by
                by_cases h1 : f0 = 0 <;> by_cases h2 : vals k = r <;> simp_all
              exact hevnz this
            have hp := hPresMem hlen (by have := hf.1.2.1; omega) hmem (by omega) hfr
            have hmc : et2MatchCond.memCost = 48 := rfl
            exact ⟨heqK.1, heqK.2, had, hp.1, hp.2, hfs, memFrame_false_to_frameMut hf.2.1 hfr,
              by have := hf.2.2; rw [hmc] at hml; omega⟩)
          (fun _ _ _ ⟨_, _, _, hf⟩ => by
            have := hf.2.2; dsimp only [Δi, Δ0, et2InnerStepMem] at this hkMul ⊢
            exact ⟨hf.1.1.hLen, by omega⟩)
          (fun _ p _ ⟨had, hlen, hmem, hf⟩ => ⟨had, hlen, hmem, frameInv_with_pc p hf⟩)
          (fun _ p _ ⟨hne, had, hlen, hmem, hf⟩ => ⟨hne, had, hlen, hmem, frameInv_with_pc p hf⟩)
          (fun _ p _ ⟨h1, h2, had, hlen, hmem, hf⟩ =>
            ⟨h1, h2, had, hlen, hmem, frameInv_with_pc p hf⟩)
          hThen hElse) hxt_
    have hIncIdx : MiniStateOk lib
        (seqMini ((MiniExpr.bin .add (.var 11) (.const 1) : MiniExpr 15).compile 0)
          (setLocalProg 0 11)) cfg dataBits witBits
        MidMatch (fun s => InnerInv s ∧ InnerVar s < cnt - k) 11 :=
      miniStateOk_mono (c' := (MiniExpr.bin .add (.var 11) (.const 1) : MiniExpr 15).timeCost + 5)
        (fun _ h => h) (fun _ h => h) (by decide)
        (miniStateOk_setVar (cfg := cfg) (Mut := Mut') (dataBits := dataBits) (witBits := witBits)
          (fp := fp) (K := 15) (s0 := s0) (vs := vs) (cs := cs) (i := 11)
          (e := .bin .add (.var 11) (.const 1)) (envOf := readEnv fp 15) (Δ := Δi + 92)
          (fun s ⟨_, _, _, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hkW : k + 1 < 2 ^ cfg.W := by
              have h32 : 32 ≤ cmnPtr + 32 := Nat.le_add_left 32 cmnPtr; omega
            have hmc : (MiniExpr.bin .add (.var 11) (.const 1) : MiniExpr 15).memCost = 12 := rfl
            have := hf.2.2; dsimp only [Δi, Δ0, et2InnerStepMem] at this hkMul ⊢
            exact ⟨hf, ⟨by simp [isMiniBinOp], trivial, h1W, hkW⟩, by rw [hmc]; omega⟩)
          (fun s s' ⟨had, hlen, hmem, hf⟩ hf' hfr => by
            have hupd : Function.update
                (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt k pNext.1 pNext.2 col0)
                11 (k + 1) =
                et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt (k + 1)
                  pNext.1 pNext.2 col0 := by
              funext j; fin_cases j <;> rfl
            rw [miniFrameOk_readEnv_eq hf.1] at hf'
            dsimp only [MiniExpr.eval, miniBinEval, et2Env] at hf'
            rw [hupd] at hf'
            have hp : addrPtr + a < s'.mem.length ∧
                (∀ j, j < r → s'.mem.getD (addrPtr + j) 0 = evalRow j) := by
              refine ⟨lt_of_lt_of_le hlen hfr.1, fun j hj => ?_⟩
              have hneF : ¬ (fp ≤ addrPtr + j ∧ addrPtr + j < fp + 15) := by
                have := hf.1.2.1; omega
              have hneM : addrPtr + j ≠ cfg.M := by
                have := hf.1.2.1; have := cfg.minAddr_ge; omega
              have hg := hfr.2 (addrPtr + j) (by omega) hneF hneM
              rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD, hmem j hj]
            have hmc : (MiniExpr.bin .add (.var 11) (.const 1) : MiniExpr 15).memCost = 12 := rfl
            have hkStep : k * et2InnerStepMem + et2InnerStepMem =
                (k + 1) * et2InnerStepMem := by rw [Nat.succ_mul]
            have hvar : InnerVar s' < cnt - k := by
              dsimp only [InnerVar]; rw [miniFrameOk_readEnv_eq hf'.1]; change cnt - (k + 1) < _
              omega
            refine ⟨⟨k + 1, by omega, had, hp.1, hp.2, hf'.1, hf'.2.1, ?_⟩, hvar⟩
            have := hf'.2.2; rw [hmc] at this
            dsimp only [Δi, et2InnerStepMem] at this hkStep ⊢; omega))
    intro code_ hxt_
    exact miniStateOk_mono (c' := et2InnerStepTime) (fun _ h => h) (fun _ h => h)
      (by dsimp only [et2InnerStepTime]; omega) (miniStateOk_seq hCond hIncIdx) hxt_
  intro code_ hxt_
  exact miniExecBlockOk_mono (Pre' := P1) (Post' := fun _ s' => P2 s') (Cost' := fun _ => 2232)
    (fun s ⟨had, hlen, hmem, hf⟩ =>
      ⟨0, Nat.zero_le _, had, hlen, hmem, hf.1, hf.2.1, by have := hf.2.2; simpa using this⟩)
    (fun _ _ _ h => h)
    (fun s ⟨_, _, _, hf⟩ => by
      have hvar : InnerVar s = cnt := by
        dsimp only [InnerVar]; rw [miniFrameOk_readEnv_eq hf.1]; rfl
      have hct : et2InnerCond.timeCost = 9 := rfl
      rw [hvar, hct]
      calc (cnt + 1) * (9 + et2InnerStepTime + 2) ≤ (30 + 1) * (9 + 61 + 2) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = 2232 := rfl)
    (miniStateOk_whileExpr (lib := lib) (Inv := InnerInv) (BodyPre := InnerPre) (Post := P2)
      (Var := InnerVar) (envOf := readEnv fp 15) (condE := et2InnerCond)
      (BBodyMax := et2InnerStepTime) (vs := vs) (cs := cs)
      (fun s ⟨k, hk, _, _, _, hf⟩ => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have hmc : et2InnerCond.memCost = 18 := rfl
        have hkMul : k * et2InnerStepMem ≤ 30 * 132 := by
          dsimp only [et2InnerStepMem]; exact Nat.mul_le_mul_right _ (by omega)
        have := hf.2.2; dsimp only [Δ0, et2InnerStepMem] at this ⊢
        exact ⟨hf.1, ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩, by rw [hmc]; omega⟩)
      (fun {codeW} hextW {offW msW bW remW} hcW hrelW hlenW hpcW
          ⟨k, hk, had, hlen, hmem, hf⟩ hcontW =>
        hInnerIter k hk hextW hcW hrelW hlenW hpcW ⟨had, hlen, hmem, hf⟩
          fun s1 hpc1 ⟨hinv1, hvar1⟩ => hcontW s1 hpc1 ⟨hinv1, by
            dsimp only [InnerVar] at hvar1 ⊢; rw [miniFrameOk_readEnv_eq hf.1]; exact hvar1⟩)
      (fun s s1 ⟨k, hk, had, hlen, hmem, hf⟩ hfr hml hfs hcz => by
        rw [miniFrameOk_readEnv_eq hf.1] at hcz hfs
        have hge : cnt ≤ k := by
          change (if k < cnt then 1 else 0) = 0 at hcz
          by_contra hn
          exact absurd ((if_pos (by omega : k < cnt)).symm.trans hcz) (by decide)
        have hkEq : k = cnt := by omega
        subst hkEq
        have hp := hPresMem hlen (by have := hf.1.2.1; omega) hmem (by omega) hfr
        have hmc : et2InnerCond.memCost = 18 := rfl
        exact ⟨had, hp.1, hp.2, hfs, memFrame_false_to_frameMut hf.2.1 hfr,
          by have := hf.2.2; rw [hmc] at hml; omega⟩)
      (fun s s1 ⟨k, hk, had, hlen, hmem, hf⟩ hfr hml hfs hcnz => by
        rw [miniFrameOk_readEnv_eq hf.1] at hcnz hfs
        have hlt : k < cnt := by
          change (if k < cnt then 1 else 0) ≠ 0 at hcnz
          by_contra hn; exact hcnz (if_neg hn)
        have hp := hPresMem hlen (by have := hf.1.2.1; omega) hmem (by omega) hfr
        have hv : InnerVar s1 = InnerVar s := by
          dsimp only [InnerVar]; rw [miniFrameOk_readEnv_eq hfs, miniFrameOk_readEnv_eq hf.1]
        have hmc : et2InnerCond.memCost = 18 := rfl
        exact ⟨⟨k, hlt, had, hp.1, hp.2, hfs, memFrame_false_to_frameMut hf.2.1 hfr,
          by have := hf.2.2; rw [hmc] at hml; omega⟩, by omega⟩)
      (fun _ _ _ ⟨k, hk, _, _, _, hf⟩ => by
        have hkMul : k * et2InnerStepMem ≤ 30 * 132 := by
          dsimp only [et2InnerStepMem]; exact Nat.mul_le_mul_right _ (by omega)
        have := hf.2.2; dsimp only [Δ0, et2InnerStepMem] at this ⊢
        exact ⟨hf.1.1.hLen, by omega⟩)
      (fun _ p ⟨k, hk, had, hlen, hmem, hf⟩ =>
        ⟨k, hk, had, hlen, hmem, frameInv_with_pc p hf⟩)
      (fun _ _ => rfl)
      (fun _ p ⟨k, hk, had, hlen, hmem, hf⟩ =>
        ⟨k, hk, had, hlen, hmem, frameInv_with_pc p hf⟩)
      (fun _ p ⟨had, hlen, hmem, hf⟩ => ⟨had, hlen, hmem, frameInv_with_pc p hf⟩)
      (fun s ⟨k, hk, _, _, _, hf⟩ => by
        dsimp only [InnerVar, et2Env]; rw [miniFrameOk_readEnv_eq hf.1]; dsimp only [et2Env]
        omega)) hxt_

private theorem evalT2PatAddr_notFound {lib : List MiniInstr} {evalGFPolyOff evalDeg30Off : ℕ}
    {cfg : MiniCfg} {_Mut Mut' : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    (hDeg30 : MiniSubSpec (evalDeg30AddrCode evalGFPolyOff) lib evalDeg30Off cfg dataBits witBits
      (fun _ args => ∃ iQ lQ p r, args = [iQ, lQ, p, r] ∧
        2 ^ lQ ≤ iQ ∧ iQ < 2 ^ (lQ + 1) ∧ r < 2 ^ lQ ∧ 2 * lQ + 1 < cfg.W ∧ p < 2 ^ cfg.W)
      (fun _ args _ res => ∃ iQ lQ p r, args = [iQ, lQ, p, r] ∧
        res = [evalDeg30Addr iQ lQ p r])
      (fun args => 7 + 4 + 14 * 4 + evalDeg30Mem (args.getD 1 0))
      (fun args => 2 + 6 * 4 + evalDeg30Time (args.getD 1 0)))
    {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt col0 Δ0 : ℕ}
    {vals : ℕ → ℕ}
    (hQ : Q = 2 ^ lQ) (hiLo : 2 ^ lQ ≤ iQ) (hiHi : iQ < 2 ^ (lQ + 1))
    (haQ : a ≤ Q) (h2W : 2 * lQ + 1 < cfg.W) (heW : eIdx < 2 ^ cfg.W)
    (haW : a0 + a * Q < 2 ^ cfg.W) (hcntLe : cnt ≤ 30) (hr : r < a)
    (hBudR : s0.mem.length + a + 120 + r * et2StepMem lQ + 8600 + 2 * evalDeg30Mem lQ ≤
      cfg.maxMem)
    (hΔ0 : Δ0 = a + 52 + r * et2StepMem lQ + 18)
    (hfpS0 : fp + 15 ≤ s0.mem.length)
    (hPresMem : ∀ {s s' : MiniState},
      addrPtr + a < s.mem.length → cfg.minAddr ≤ addrPtr →
      (∀ j, j < r → s.mem.getD (addrPtr + j) 0 =
        et2EvalRow dataBits cfg.M a0 Q iQ lQ eIdx pat cnt vals j) →
      r ≤ a → MemFrame cfg.M (fun _ => False) s s' →
      addrPtr + a < s'.mem.length ∧
      (∀ j, j < r → s'.mem.getD (addrPtr + j) 0 =
        et2EvalRow dataBits cfg.M a0 Q iQ lQ eIdx pat cnt vals j)) :
    MiniStateOk lib
      (seqMini ((MiniExpr.var 12 : MiniExpr 15).compile 0)
        (ifJzMini (et2NotFoundBranch evalDeg30Off) []))
      cfg dataBits witBits
      (fun s => s0.mem.length ≤ addrPtr ∧ addrPtr + a < s.mem.length ∧
        (∀ j, j < r → s.mem.getD (addrPtr + j) 0 =
          et2EvalRow dataBits cfg.M a0 Q iQ lQ eIdx pat cnt vals j) ∧
        FrameInv cfg Mut' dataBits witBits fp 15 s0
          (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt cnt
            (cmnScan vals pat r cnt).1 (cmnScan vals pat r cnt).2 col0)
          vs cs (Δ0 + 36 + cnt * et2InnerStepMem + 18) s)
      (fun s => ∃ resCol, s0.mem.length ≤ addrPtr ∧ addrPtr + a < s.mem.length ∧
        (∀ j, j < r → s.mem.getD (addrPtr + j) 0 =
          et2EvalRow dataBits cfg.M a0 Q iQ lQ eIdx pat cnt vals j) ∧
        FrameInv cfg Mut' dataBits witBits fp 15 s0
          (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt cnt
            (cmnScan vals pat r cnt).1
            (et2EvalRow dataBits cfg.M a0 Q iQ lQ eIdx pat cnt vals r) resCol)
          vs cs (Δ0 + 36 + cnt * et2InnerStepMem + 250 + evalDeg30Mem lQ) s)
      (113 + evalDeg30Time lQ) := by
  subst hΔ0
  have h0W : 0 < 2 ^ cfg.W := Nat.two_pow_pos _
  let evalRow := et2EvalRow dataBits cfg.M a0 Q iQ lQ eIdx pat cnt vals
  let Δ0 := a + 52 + r * et2StepMem lQ + 18
  let fN := (cmnScan vals pat r cnt).1
  let bN := (cmnScan vals pat r cnt).2
  have hcntMul : cnt * et2InnerStepMem ≤ 30 * 132 := by
    dsimp only [et2InnerStepMem]; exact Nat.mul_le_mul_right _ hcntLe
  let P2 : MiniState → Prop := fun s =>
    s0.mem.length ≤ addrPtr ∧ addrPtr + a < s.mem.length ∧
    (∀ j, j < r → s.mem.getD (addrPtr + j) 0 = evalRow j) ∧
    FrameInv cfg Mut' dataBits witBits fp 15 s0
      (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt cnt fN bN col0)
      vs cs (Δ0 + 36 + cnt * et2InnerStepMem + 18) s
  let P3 : MiniState → Prop := fun s =>
    ∃ resCol, s0.mem.length ≤ addrPtr ∧ addrPtr + a < s.mem.length ∧
      (∀ j, j < r → s.mem.getD (addrPtr + j) 0 = evalRow j) ∧
      FrameInv cfg Mut' dataBits witBits fp 15 s0
        (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt cnt fN (evalRow r) resCol)
        vs cs (Δ0 + 36 + cnt * et2InnerStepMem + 250 + evalDeg30Mem lQ) s
  let ThenNF : MiniState → Prop := fun s =>
    fN = 0 ∧ s0.mem.length ≤ addrPtr ∧ addrPtr + a < s.mem.length ∧
    (∀ j, j < r → s.mem.getD (addrPtr + j) 0 = evalRow j) ∧
    FrameInv cfg Mut' dataBits witBits fp 15 s0
      (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt cnt fN bN col0)
      vs cs (Δ0 + 36 + cnt * et2InnerStepMem + 26) s
  let ElseNF : MiniState → Prop := fun s =>
    fN ≠ 0 ∧ s0.mem.length ≤ addrPtr ∧ addrPtr + a < s.mem.length ∧
    (∀ j, j < r → s.mem.getD (addrPtr + j) 0 = evalRow j) ∧
    FrameInv cfg Mut' dataBits witBits fp 15 s0
      (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt cnt fN bN col0)
      vs cs (Δ0 + 36 + cnt * et2InnerStepMem + 26) s
  have hElseNF : MiniStateOk lib [] cfg dataBits witBits ElseNF P3 10 :=
    miniStateOk_mono (c' := 10)
      (fun s ⟨hfne, had, hlen, hmem, hf⟩ => by
        have hf1 : fN = 1 := by
          have hle : ∀ k, (cmnScan vals pat r k).1 = 0 ∨ (cmnScan vals pat r k).1 = 1 := by
            intro k; induction k with
            | zero => simp [cmnScan]
            | succ k ih => dsimp only [cmnScan]; split_ifs <;> simp [ih]
          rcases hle cnt with h0 | h1
          · exact absurd h0 hfne
          · exact h1
        have hev : bN = evalRow r := by
          dsimp only [evalRow, et2EvalRow]
          change bN = if fN = 1 then bN else _
          rw [hf1]; simp
        refine ⟨col0, had, hlen, hmem, ?_⟩
        dsimp only [bN] at hev; rw [← hev]
        exact ⟨hf.1, hf.2.1, by have := hf.2.2; omega⟩)
      (fun _ h => h) (by omega) miniStateOk_nil
  have hThenNF : MiniStateOk lib (et2NotFoundBranch evalDeg30Off) cfg dataBits witBits
      ThenNF P3 (107 + evalDeg30Time lQ) := by
    let colVal := evalDeg30Addr iQ lQ eIdx r
    have hcolLt : colVal < Q := by rw [hQ]; exact evalDeg30Addr_lt hiLo hiHi
    let MidCol : MiniState → Prop := fun s =>
      fN = 0 ∧ s0.mem.length ≤ addrPtr ∧ addrPtr + a < s.mem.length ∧
      (∀ j, j < r → s.mem.getD (addrPtr + j) 0 = evalRow j) ∧
      FrameInv cfg Mut' dataBits witBits fp 15 s0
        (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt cnt fN bN colVal)
        vs cs (Δ0 + 36 + cnt * et2InnerStepMem + 137 + evalDeg30Mem lQ) s
    have hCallCol : MiniStateOk lib
        (seqMini (compileArgs 0 et2ArgsDeg30)
          (seqMini [⟨.call, evalDeg30Off⟩] (setLocalProg 0 14)))
        cfg dataBits witBits ThenNF MidCol (49 + evalDeg30Time lQ) :=
      miniStateOk_mono (c' := 49 + evalDeg30Time lQ)
        (fun _ h => h) (fun _ h => h)
        (by rw [show argsTimeCost et2ArgsDeg30 = 16 from rfl]; omega)
        (miniStateOk_callSet (cfg := cfg) (Mut := Mut') (dataBits := dataBits)
          (witBits := witBits) (fp := fp) (K := 15) (s0 := s0) (vs := vs) (cs := cs)
          (i := 14) (argEs := et2ArgsDeg30) (envOf := readEnv fp 15)
          (maxExtra := 7 + 4 + 14 * 4 + evalDeg30Mem lQ)
          (maxTime := 2 + 6 * 4 + evalDeg30Time lQ) hDeg30
          (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
          (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ h => h)
          (fun _ _ _ _ ⟨_, _, _, _, _, hr⟩ => by rw [hr]; rfl)
          (fun s ⟨_, _, _, _, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hrQ : r < 2 ^ lQ := by rw [← hQ]; omega
            have := hf.2.2; dsimp only [Δ0, et2InnerStepMem] at this
            refine ⟨hf, ⟨trivial, trivial, trivial, trivial, trivial⟩,
              ⟨iQ, lQ, eIdx, r, rfl, hiLo, hiHi, hrQ, h2W, heW⟩, le_rfl, le_rfl,
              by change s.mem.length + 32 + (7 + 4 + 14 * 4 + evalDeg30Mem lQ) + 20 ≤
                    cfg.maxMem
                 omega⟩)
          (fun s s' retVal ⟨hf0, had, hlen, hmem, hf⟩ hf' hfr hpost => by
            rcases hpost with ⟨_, _, _, _, ha, hres⟩
            rw [miniFrameOk_readEnv_eq hf.1] at ha
            dsimp only [et2ArgsDeg30, evalArgs, List.map, et2Env] at ha
            simp only [List.cons.injEq, and_true] at ha
            rcases ha with ⟨rfl, rfl, rfl, rfl⟩
            have hret : retVal = colVal := by
              have h0 := congrArg List.head? hres
              simp only [List.head?_cons, Option.some.injEq] at h0; exact h0
            have hupd : Function.update
                (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt cnt fN bN col0) 14 colVal =
                et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt cnt fN bN colVal := by
              funext j; fin_cases j <;> rfl
            rw [miniFrameOk_readEnv_eq hf.1, hret, hupd] at hf'
            have hminA : fp + 15 ≤ addrPtr := by omega
            have hp : addrPtr + a < s'.mem.length ∧
                (∀ j, j < r → s'.mem.getD (addrPtr + j) 0 = evalRow j) := by
              refine ⟨lt_of_lt_of_le hlen hfr.1, fun j hj => ?_⟩
              have hneF : ¬ (fp ≤ addrPtr + j ∧ addrPtr + j < fp + 15) := by omega
              have hneM : addrPtr + j ≠ cfg.M := by
                have := hf.1.2.1; have := cfg.minAddr_ge; omega
              have hg := hfr.2 (addrPtr + j) (by omega) hneF hneM
              rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD, hmem j hj]
            have hma : argsMemCost et2ArgsDeg30 = 32 := rfl
            refine ⟨hf0, had, hp.1, hp.2, hf'.1, hf'.2.1, ?_⟩
            have := hf'.2.2; rw [hma] at this; omega))
    have hDataBranch : MiniStateOk lib
        (seqMini (et2DataCond.compile 0)
          (ifJzMini (seqMini ((MiniExpr.const 0 : MiniExpr 15).compile 0) (setLocalProg 0 13))
            (seqMini ((MiniExpr.load (K := 15) et2OffExpr).compile 0)
              (setLocalProg 0 13))))
        cfg dataBits witBits MidCol P3 58 := by
      let ThenZero : MiniState → Prop := fun s =>
        fN = 0 ∧ ¬ (a0 + (r * Q + colVal) < cfg.M) ∧
        s0.mem.length ≤ addrPtr ∧ addrPtr + a < s.mem.length ∧
        (∀ j, j < r → s.mem.getD (addrPtr + j) 0 = evalRow j) ∧
        FrameInv cfg Mut' dataBits witBits fp 15 s0
          (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt cnt fN bN colVal)
          vs cs (Δ0 + 36 + cnt * et2InnerStepMem + 199 + evalDeg30Mem lQ) s
      let ElseBit : MiniState → Prop := fun s =>
        fN = 0 ∧ a0 + (r * Q + colVal) < cfg.M ∧
        s0.mem.length ≤ addrPtr ∧ addrPtr + a < s.mem.length ∧
        (∀ j, j < r → s.mem.getD (addrPtr + j) 0 = evalRow j) ∧
        FrameInv cfg Mut' dataBits witBits fp 15 s0
          (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt cnt fN bN colVal)
          vs cs (Δ0 + 36 + cnt * et2InnerStepMem + 199 + evalDeg30Mem lQ) s
      have hTZ : MiniStateOk lib
          (seqMini ((MiniExpr.const 0 : MiniExpr 15).compile 0) (setLocalProg 0 13))
          cfg dataBits witBits ThenZero P3 25 := by
        intro code_ hxt_
        exact miniStateOk_mono (P := ThenZero) (Q := P3) (c' := 25)
          (fun _ h => h) (fun _ h => h) (by decide)
          (miniStateOk_setVar (cfg := cfg) (Mut := Mut') (dataBits := dataBits)
            (witBits := witBits) (fp := fp) (K := 15) (s0 := s0) (vs := vs) (cs := cs)
            (i := 13) (e := .const 0) (envOf := readEnv fp 15)
            (Δ := Δ0 + 36 + cnt * et2InnerStepMem + 199 + evalDeg30Mem lQ)
            (fun s ⟨_, _, _, _, _, hf⟩ => by
              rw [miniFrameOk_readEnv_eq hf.1]
              have hmc : (MiniExpr.const 0 : MiniExpr 15).memCost = 2 := rfl
              have := hf.2.2; dsimp only [Δ0, et2InnerStepMem] at this
              exact ⟨hf, h0W, by rw [hmc]; omega⟩)
            (fun s s' ⟨hf0, hnge, had, hlen, hmem, hf⟩ hf' hfr => by
              have hupd : Function.update
                  (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt cnt fN bN colVal) 13 0 =
                  et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt cnt fN 0 colVal := by
                funext j; fin_cases j <;> rfl
              rw [miniFrameOk_readEnv_eq hf.1] at hf'
              dsimp only [MiniExpr.eval] at hf'
              rw [hupd] at hf'
              have hev : 0 = evalRow r := by
                dsimp only [evalRow, et2EvalRow, fN, colVal] at *; simp [hf0, hnge]
              have hminA : fp + 15 ≤ addrPtr := by omega
              have hp : addrPtr + a < s'.mem.length ∧
                  (∀ j, j < r → s'.mem.getD (addrPtr + j) 0 = evalRow j) := by
                refine ⟨lt_of_lt_of_le hlen hfr.1, fun j hj => ?_⟩
                have hneF : ¬ (fp ≤ addrPtr + j ∧ addrPtr + j < fp + 15) := by omega
                have hneM : addrPtr + j ≠ cfg.M := by
                  have := hf.1.2.1; have := cfg.minAddr_ge; omega
                have hg := hfr.2 (addrPtr + j) (by omega) hneF hneM
                rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD, hmem j hj]
              have hmc : (MiniExpr.const 0 : MiniExpr 15).memCost = 2 := rfl
              refine ⟨colVal, had, hp.1, hp.2, ?_⟩
              rw [← hev]
              exact ⟨hf'.1, hf'.2.1, by have := hf'.2.2; rw [hmc] at this; omega⟩)) hxt_
      have hEB : MiniStateOk lib
          (seqMini ((MiniExpr.load (K := 15) et2OffExpr).compile 0) (setLocalProg 0 13))
          cfg dataBits witBits ElseBit P3 25 := by
        intro code_ hxt_
        exact miniStateOk_mono (P := ElseBit) (Q := P3) (c' := 25)
          (fun _ h => h) (fun _ h => h)
          (by rw [show (MiniExpr.load (K := 15) et2OffExpr).timeCost = 20 from rfl])
          (miniStateOk_setVar (cfg := cfg) (Mut := Mut') (dataBits := dataBits)
            (witBits := witBits) (fp := fp) (K := 15) (s0 := s0) (vs := vs) (cs := cs)
            (i := 13) (e := .load (K := 15) et2OffExpr) (envOf := readEnv fp 15)
            (Δ := Δ0 + 36 + cnt * et2InnerStepMem + 199 + evalDeg30Mem lQ)
            (fun s ⟨_, hltM, _, _, _, hf⟩ => by
              rw [miniFrameOk_readEnv_eq hf.1]
              have hmul : r * Q < 2 ^ cfg.W := by
                have h1 : r * Q ≤ a * Q := Nat.mul_le_mul_right Q (by omega)
                omega
              have hadd1 : r * Q + colVal < 2 ^ cfg.W := by
                have h1 : r * Q + colVal < r * Q + Q := by omega
                have h2 : r * Q + Q = (r + 1) * Q := by ring
                have h3 : (r + 1) * Q ≤ a * Q := Nat.mul_le_mul_right Q hr
                omega
              have hadd2 : a0 + (r * Q + colVal) < 2 ^ cfg.W := by
                have h1 : r * Q + colVal < r * Q + Q := by omega
                have h2 : r * Q + Q = (r + 1) * Q := by ring
                have h3 : (r + 1) * Q ≤ a * Q := Nat.mul_le_mul_right Q hr
                omega
              have hlenOff : a0 + (r * Q + colVal) < s.mem.length :=
                lt_trans hltM (lt_of_lt_of_le (by have := cfg.minAddr_ge; omega) hf.1.1.hLen)
              have hmc : (MiniExpr.load (K := 15) et2OffExpr).memCost = 40 := rfl
              have := hf.2.2; dsimp only [Δ0, et2InnerStepMem] at this
              exact ⟨hf, ⟨⟨by simp [isMiniBinOp], trivial,
                ⟨by simp [isMiniBinOp], ⟨by simp [isMiniBinOp], trivial, trivial, hmul⟩,
                  trivial, hadd1⟩, hadd2⟩, hlenOff, Nat.ne_of_lt hltM⟩, by rw [hmc]; omega⟩)
            (fun s s' ⟨hf0, hltM, had, hlen, hmem, hf⟩ hf' hfr => by
              rw [miniFrameOk_readEnv_eq hf.1] at hf'
              have hgetD : (MiniExpr.load (K := 15) et2OffExpr).eval cfg witBits s.mem
                  (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt cnt fN bN colVal) =
                  evalRow r := by
                change s.mem.getD (a0 + (r * Q + colVal)) 0 = evalRow r
                have hd := hf.1.1.hData (a0 + (r * Q + colVal)) hltM
                rw [getElem?_some_getD hd]
                dsimp only [colVal] at hltM
                dsimp only [evalRow, et2EvalRow, colVal]
                rw [show (cmnScan vals pat r cnt).1 = 0 from hf0]; simp [hltM]
              have hupd : Function.update
                  (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt cnt fN bN colVal) 13
                  (evalRow r) =
                  et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt cnt fN (evalRow r) colVal :=
                by funext j; fin_cases j <;> rfl
              rw [hgetD, hupd] at hf'
              have hminA : fp + 15 ≤ addrPtr := by omega
              have hp : addrPtr + a < s'.mem.length ∧
                  (∀ j, j < r → s'.mem.getD (addrPtr + j) 0 = evalRow j) := by
                refine ⟨lt_of_lt_of_le hlen hfr.1, fun j hj => ?_⟩
                have hneF : ¬ (fp ≤ addrPtr + j ∧ addrPtr + j < fp + 15) := by omega
                have hneM : addrPtr + j ≠ cfg.M := by
                  have := hf.1.2.1; have := cfg.minAddr_ge; omega
                have hg := hfr.2 (addrPtr + j) (by omega) hneF hneM
                rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD, hmem j hj]
              have hmc : (MiniExpr.load (K := 15) et2OffExpr).memCost = 40 := rfl
              exact ⟨colVal, had, hp.1, hp.2, hf'.1, hf'.2.1,
                by have := hf'.2.2; rw [hmc] at this; omega⟩)) hxt_
      intro code_ hxt_
      exact miniStateOk_mono (P := MidCol) (Q := P3) (c' := 58)
        (fun _ h => h) (fun _ h => h)
        (by rw [show et2DataCond.timeCost = 31 from rfl]; omega)
        (t5_ifExpr (lib := lib) (condE := et2DataCond) (Pre := MidCol)
          (ThenPre := ThenZero) (ElsePre := ElseBit) (Post := P3)
          (envOf := readEnv fp 15) (vs := vs) (cs := cs)
          (fun s ⟨_, _, _, _, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hmul : r * Q < 2 ^ cfg.W := by
              have h1 : r * Q ≤ a * Q := Nat.mul_le_mul_right Q (by omega)
              omega
            have hadd1 : r * Q + colVal < 2 ^ cfg.W := by
              have h1 : r * Q + colVal < r * Q + Q := by omega
              have h2 : r * Q + Q = (r + 1) * Q := by ring
              have h3 : (r + 1) * Q ≤ a * Q := Nat.mul_le_mul_right Q hr
              omega
            have hadd2 : a0 + (r * Q + colVal) < 2 ^ cfg.W := by
              have h1 : r * Q + colVal < r * Q + Q := by omega
              have h2 : r * Q + Q = (r + 1) * Q := by ring
              have h3 : (r + 1) * Q ≤ a * Q := Nat.mul_le_mul_right Q hr
              omega
            have hmc : et2DataCond.memCost = 62 := rfl
            have := hf.2.2; dsimp only [Δ0, et2InnerStepMem] at this
            exact ⟨hf.1, ⟨by simp [isMiniBinOp],
              ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩,
              ⟨by simp [isMiniBinOp],
                ⟨by simp [isMiniBinOp], trivial,
                  ⟨by simp [isMiniBinOp], ⟨by simp [isMiniBinOp], trivial, trivial, hmul⟩,
                    trivial, hadd1⟩, hadd2⟩,
                trivial, trivial⟩, trivial⟩, by rw [hmc]; omega⟩)
          (fun s s' ⟨hf0, had, hlen, hmem, hf⟩ hfr hml hfs hev0 => by
            rw [miniFrameOk_readEnv_eq hf.1] at hev0 hfs
            have hnge : ¬ (a0 + (r * Q + colVal) < cfg.M) := by
              change ((if colVal < Q then 1 else 0) &&&
                (if a0 + (r * Q + colVal) < cfg.M then 1 else 0)) = 0 at hev0
              intro h; simp [hcolLt, h] at hev0
            have hp := hPresMem hlen (by have := hf.1.2.1; omega) hmem (by omega) hfr
            have hmc : et2DataCond.memCost = 62 := rfl
            exact ⟨hf0, hnge, had, hp.1, hp.2, hfs, memFrame_false_to_frameMut hf.2.1 hfr,
              by have := hf.2.2; rw [hmc] at hml; omega⟩)
          (fun s s' ⟨hf0, had, hlen, hmem, hf⟩ hfr hml hfs hevnz => by
            rw [miniFrameOk_readEnv_eq hf.1] at hevnz hfs
            have hltM : a0 + (r * Q + colVal) < cfg.M := by
              change ((if colVal < Q then 1 else 0) &&&
                (if a0 + (r * Q + colVal) < cfg.M then 1 else 0)) ≠ 0 at hevnz
              by_contra h
              have : ((if colVal < Q then 1 else 0) &&&
                  (if a0 + (r * Q + colVal) < cfg.M then 1 else 0)) = 0 := by
                simp [hcolLt, h]
              exact hevnz this
            have hp := hPresMem hlen (by have := hf.1.2.1; omega) hmem (by omega) hfr
            have hmc : et2DataCond.memCost = 62 := rfl
            exact ⟨hf0, hltM, had, hp.1, hp.2, hfs, memFrame_false_to_frameMut hf.2.1 hfr,
              by have := hf.2.2; rw [hmc] at hml; omega⟩)
          (fun _ _ _ ⟨_, _, _, _, hf⟩ => by
            have := hf.2.2; dsimp only [Δ0, et2InnerStepMem] at this
            exact ⟨hf.1.1.hLen, by omega⟩)
          (fun _ p _ ⟨r0, had, hlen, hmem, hf⟩ => ⟨r0, had, hlen, hmem, frameInv_with_pc p hf⟩)
          (fun _ p _ ⟨hf0, h1, had, hlen, hmem, hf⟩ =>
            ⟨hf0, h1, had, hlen, hmem, frameInv_with_pc p hf⟩)
          (fun _ p _ ⟨hf0, h1, had, hlen, hmem, hf⟩ =>
            ⟨hf0, h1, had, hlen, hmem, frameInv_with_pc p hf⟩)
          hTZ hEB) hxt_
    intro code_ hxt_
    exact miniStateOk_mono (c' := 107 + evalDeg30Time lQ) (fun _ h => h) (fun _ h => h)
      (by omega) (miniStateOk_seq hCallCol hDataBranch) hxt_
  have hIfNF : MiniStateOk lib
      (seqMini ((MiniExpr.var 12 : MiniExpr 15).compile 0)
        (ifJzMini (et2NotFoundBranch evalDeg30Off) []))
      cfg dataBits witBits P2 P3 ((MiniExpr.var 12 : MiniExpr 15).timeCost +
        max (107 + evalDeg30Time lQ) 10 + 2) :=
    t5_ifExpr (lib := lib) (bThen := et2NotFoundBranch evalDeg30Off) (bElse := [])
      (BThen := 107 + evalDeg30Time lQ) (BElse := 10)
      (condE := .var 12) (Pre := P2)
      (ThenPre := ThenNF) (ElsePre := ElseNF) (Post := P3)
      (envOf := readEnv fp 15) (vs := vs) (cs := cs)
      (fun s ⟨_, _, _, hf⟩ => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have hmc : (MiniExpr.var 12 : MiniExpr 15).memCost = 8 := rfl
        have := hf.2.2; dsimp only [Δ0, et2InnerStepMem] at this
        exact ⟨hf.1, trivial, by rw [hmc]; omega⟩)
      (fun s s' ⟨had, hlen, hmem, hf⟩ hfr hml hfs hev0 => by
        rw [miniFrameOk_readEnv_eq hf.1] at hev0 hfs
        change fN = 0 at hev0
        have hp := hPresMem hlen (by have := hf.1.2.1; omega) hmem (by omega) hfr
        have hmc : (MiniExpr.var 12 : MiniExpr 15).memCost = 8 := rfl
        exact ⟨hev0, had, hp.1, hp.2, hfs, memFrame_false_to_frameMut hf.2.1 hfr,
          by have := hf.2.2; rw [hmc] at hml; omega⟩)
      (fun s s' ⟨had, hlen, hmem, hf⟩ hfr hml hfs hevnz => by
        rw [miniFrameOk_readEnv_eq hf.1] at hevnz hfs
        change fN ≠ 0 at hevnz
        have hp := hPresMem hlen (by have := hf.1.2.1; omega) hmem (by omega) hfr
        have hmc : (MiniExpr.var 12 : MiniExpr 15).memCost = 8 := rfl
        exact ⟨hevnz, had, hp.1, hp.2, hfs, memFrame_false_to_frameMut hf.2.1 hfr,
          by have := hf.2.2; rw [hmc] at hml; omega⟩)
      (fun _ _ _ ⟨_, _, _, _, hf⟩ => by
        have := hf.2.2; dsimp only [Δ0, et2InnerStepMem] at this
        exact ⟨hf.1.1.hLen, by omega⟩)
      (fun _ p _ ⟨r0, had, hlen, hmem, hf⟩ => ⟨r0, had, hlen, hmem, frameInv_with_pc p hf⟩)
      (fun _ p _ ⟨h1, had, hlen, hmem, hf⟩ => ⟨h1, had, hlen, hmem, frameInv_with_pc p hf⟩)
      (fun _ p _ ⟨h1, had, hlen, hmem, hf⟩ => ⟨h1, had, hlen, hmem, frameInv_with_pc p hf⟩)
      hThenNF hElseNF
  intro code_ hxt_
  exact miniStateOk_mono (c' := 113 + evalDeg30Time lQ)
    (fun _ h => h) (fun _ h => h)
    (by
      rw [show (MiniExpr.var 12 : MiniExpr 15).timeCost = 4 from rfl]
      exact et2_nf_time_le (evalDeg30Time lQ))
    hIfNF hxt_

private theorem evalT2PatAddr_outerStep {lib : List MiniInstr} {evalGFPolyOff evalDeg30Off : ℕ}
    {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    (hDeg30 : MiniSubSpec (evalDeg30AddrCode evalGFPolyOff) lib evalDeg30Off cfg dataBits witBits
      (fun _ args => ∃ iQ lQ p r, args = [iQ, lQ, p, r] ∧
        2 ^ lQ ≤ iQ ∧ iQ < 2 ^ (lQ + 1) ∧ r < 2 ^ lQ ∧ 2 * lQ + 1 < cfg.W ∧ p < 2 ^ cfg.W)
      (fun _ args _ res => ∃ iQ lQ p r, args = [iQ, lQ, p, r] ∧
        res = [evalDeg30Addr iQ lQ p r])
      (fun args => 7 + 4 + 14 * 4 + evalDeg30Mem (args.getD 1 0))
      (fun args => 2 + 6 * 4 + evalDeg30Time (args.getD 1 0)))
    {fp : ℕ} {s0 orig : MiniState} {vs cs : List ℕ}
    {a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt idx0 found0 hit0 col0 : ℕ}
    {vals : ℕ → ℕ}
    (hQ : Q = 2 ^ lQ) (hiLo : 2 ^ lQ ≤ iQ) (hiHi : iQ < 2 ^ (lQ + 1))
    (haQ : a ≤ Q) (h2W : 2 * lQ + 1 < cfg.W) (heW : eIdx < 2 ^ cfg.W)
    (haW : a0 + a * Q < 2 ^ cfg.W) (hcW : cmnPtr + 32 < 2 ^ cfg.W)
    (hcRng0 : ∀ j, j < cnt → cmnPtr + 1 + j < orig.mem.length ∧ cmnPtr + 1 + j ≠ cfg.M)
    (hcntLe : cnt ≤ 30) (hr : r < a) (hs0Max : s0.mem.length + et2BodyMem a lQ ≤ cfg.maxMem)
    (hfpS0 : fp + 15 ≤ s0.mem.length)
    (hCmnPres : ∀ {Mut' : ℕ → Prop} {s : MiniState} {env : Fin 15 → ℕ} {Δ : ℕ},
      FrameInv cfg Mut' dataBits witBits fp 15 s0 env vs cs Δ s →
      cmnPtr < s.mem.length ∧ s.mem.getD cmnPtr 0 = cnt ∧
      (∀ j, j < cnt → cmnPtr + 1 + j < s.mem.length ∧ s.mem.getD (cmnPtr + 1 + j) 0 = vals j)) :
    MiniStateOk lib (et2OuterStep evalDeg30Off) cfg dataBits witBits
      (fun s => s0.mem.length ≤ addrPtr ∧ addrPtr + a < s.mem.length ∧
        (∀ j, j < r → s.mem.getD (addrPtr + j) 0 =
          et2EvalRow dataBits cfg.M a0 Q iQ lQ eIdx pat cnt vals j) ∧
        FrameInv cfg (fun x => Mut x ∨ (addrPtr ≤ x ∧ x < addrPtr + a)) dataBits witBits
          fp 15 s0 (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt idx0 found0 hit0 col0)
          vs cs (a + 52 + r * et2StepMem lQ + 18) s)
      (fun s =>
        (∃ r' idx found hitBit col,
          r' ≤ a ∧ s0.mem.length ≤ addrPtr ∧ addrPtr + a < s.mem.length ∧
          (∀ j, j < r' → s.mem.getD (addrPtr + j) 0 =
            et2EvalRow dataBits cfg.M a0 Q iQ lQ eIdx pat cnt vals j) ∧
          FrameInv cfg (fun x => Mut x ∨ (addrPtr ≤ x ∧ x < addrPtr + a)) dataBits witBits
            fp 15 s0 (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r' cnt idx found hitBit col)
            vs cs (a + 52 + r' * et2StepMem lQ) s) ∧
        (a - readEnv fp 15 s 9) < a - r)
      (et2StepTime lQ) := by
  have h0W : 0 < 2 ^ cfg.W := Nat.two_pow_pos _
  have h1W : 1 < 2 ^ cfg.W :=
    lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  let evalRow := et2EvalRow dataBits cfg.M a0 Q iQ lQ eIdx pat cnt vals
  let Mut' : ℕ → Prop := fun x => Mut x ∨ (addrPtr ≤ x ∧ x < addrPtr + a)
  let Δ0 := a + 52 + r * et2StepMem lQ + 18
  have hrBd : (r + 1) * et2StepMem lQ ≤ a * et2StepMem lQ := Nat.mul_le_mul_right _ hr
  have hExpR : (r + 1) * et2StepMem lQ = r * et2StepMem lQ + et2StepMem lQ := by ring
  have hExpA : (a + 1) * et2StepMem lQ = a * et2StepMem lQ + et2StepMem lQ := by ring
  have hStepEq : 4400 + evalDeg30Mem lQ = et2StepMem lQ := rfl
  have hBudR : s0.mem.length + a + 120 + r * et2StepMem lQ + 8600 + 2 * evalDeg30Mem lQ ≤
      cfg.maxMem := by dsimp only [et2BodyMem] at hs0Max; omega
  have hPresMem : ∀ {s s' : MiniState} {r0 : ℕ},
      addrPtr + a < s.mem.length → cfg.minAddr ≤ addrPtr →
      (∀ j, j < r0 → s.mem.getD (addrPtr + j) 0 = evalRow j) →
      r0 ≤ a → MemFrame cfg.M (fun _ => False) s s' →
      addrPtr + a < s'.mem.length ∧
      (∀ j, j < r0 → s'.mem.getD (addrPtr + j) 0 = evalRow j) := by
    intro s s' r0 hsLen had hmem hle hfr
    refine ⟨lt_of_lt_of_le hsLen hfr.1, fun j hj => ?_⟩
    have hlt : addrPtr + j < s.mem.length := by omega
    have hneM : addrPtr + j ≠ cfg.M := by have := cfg.minAddr_ge; omega
    have hg := hfr.2 (addrPtr + j) hlt (fun h => h) hneM
    rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD, hmem j hj]
  let P0 : MiniState → Prop := fun s =>
    s0.mem.length ≤ addrPtr ∧ addrPtr + a < s.mem.length ∧
    (∀ j, j < r → s.mem.getD (addrPtr + j) 0 = evalRow j) ∧
    FrameInv cfg Mut' dataBits witBits fp 15 s0
      (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt idx0 found0 hit0 col0) vs cs Δ0 s
  let P1 : MiniState → Prop := fun s =>
    s0.mem.length ≤ addrPtr ∧ addrPtr + a < s.mem.length ∧
    (∀ j, j < r → s.mem.getD (addrPtr + j) 0 = evalRow j) ∧
    FrameInv cfg Mut' dataBits witBits fp 15 s0
      (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt 0 0 0 col0) vs cs (Δ0 + 36) s
  have hInit3 : MiniStateOk lib
      (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 15).compile 0) (setLocalProg 0 11))
        (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 15).compile 0) (setLocalProg 0 12))
          (seqMini ((MiniExpr.const 0 : MiniExpr 15).compile 0) (setLocalProg 0 13))))
      cfg dataBits witBits P0 P1 18 := by
    let S1 : MiniState → Prop := fun s =>
      s0.mem.length ≤ addrPtr ∧ addrPtr + a < s.mem.length ∧
      (∀ j, j < r → s.mem.getD (addrPtr + j) 0 = evalRow j) ∧
      FrameInv cfg Mut' dataBits witBits fp 15 s0
        (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt 0 found0 hit0 col0)
        vs cs (Δ0 + 12) s
    let S2 : MiniState → Prop := fun s =>
      s0.mem.length ≤ addrPtr ∧ addrPtr + a < s.mem.length ∧
      (∀ j, j < r → s.mem.getD (addrPtr + j) 0 = evalRow j) ∧
      FrameInv cfg Mut' dataBits witBits fp 15 s0
        (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt 0 0 hit0 col0)
        vs cs (Δ0 + 24) s
    have ha : MiniStateOk lib
        (seqMini ((MiniExpr.const 0 : MiniExpr 15).compile 0) (setLocalProg 0 11))
        cfg dataBits witBits P0 S1 6 :=
      miniStateOk_mono (c' := (MiniExpr.const 0 : MiniExpr 15).timeCost + 5)
        (fun _ h => h) (fun _ h => h) (by decide)
        (miniStateOk_setVar (cfg := cfg) (Mut := Mut') (dataBits := dataBits) (witBits := witBits)
          (fp := fp) (K := 15) (s0 := s0) (vs := vs) (cs := cs) (i := 11) (e := .const 0)
          (envOf := readEnv fp 15) (Δ := Δ0)
          (fun s ⟨_, _, _, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hmc : (MiniExpr.const 0 : MiniExpr 15).memCost = 2 := rfl
            have := hf.2.2; dsimp only [Δ0] at this
            exact ⟨hf, h0W, by rw [hmc]; omega⟩)
          (fun s s' ⟨had, hlen, hmem, hf⟩ hf' hfr => by
            have hupd : Function.update
                (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt idx0 found0 hit0 col0) 11 0 =
                et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt 0 found0 hit0 col0 := by
              funext j; fin_cases j <;> rfl
            dsimp only [MiniExpr.eval] at hf'
            rw [miniFrameOk_readEnv_eq hf.1, hupd] at hf'
            have hminA : fp + 15 ≤ addrPtr := by omega
            have hp : addrPtr + a < s'.mem.length ∧
                (∀ j, j < r → s'.mem.getD (addrPtr + j) 0 = evalRow j) := by
              refine ⟨lt_of_lt_of_le hlen hfr.1, fun j hj => ?_⟩
              have hneF : ¬ (fp ≤ addrPtr + j ∧ addrPtr + j < fp + 15) := by omega
              have hneM : addrPtr + j ≠ cfg.M := by have := hf.1.2.1; have := cfg.minAddr_ge; omega
              have hg := hfr.2 (addrPtr + j) (by omega) hneF hneM
              rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD, hmem j hj]
            have hmc : (MiniExpr.const 0 : MiniExpr 15).memCost = 2 := rfl
            exact ⟨had, hp.1, hp.2, hf'.1, hf'.2.1,
              by have := hf'.2.2; rw [hmc] at this; omega⟩))
    have hb : MiniStateOk lib
        (seqMini ((MiniExpr.const 0 : MiniExpr 15).compile 0) (setLocalProg 0 12))
        cfg dataBits witBits S1 S2 6 :=
      miniStateOk_mono (c' := (MiniExpr.const 0 : MiniExpr 15).timeCost + 5)
        (fun _ h => h) (fun _ h => h) (by decide)
        (miniStateOk_setVar (cfg := cfg) (Mut := Mut') (dataBits := dataBits) (witBits := witBits)
          (fp := fp) (K := 15) (s0 := s0) (vs := vs) (cs := cs) (i := 12) (e := .const 0)
          (envOf := readEnv fp 15) (Δ := Δ0 + 12)
          (fun s ⟨_, _, _, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hmc : (MiniExpr.const 0 : MiniExpr 15).memCost = 2 := rfl
            have := hf.2.2; dsimp only [Δ0] at this
            exact ⟨hf, h0W, by rw [hmc]; omega⟩)
          (fun s s' ⟨had, hlen, hmem, hf⟩ hf' hfr => by
            have hupd : Function.update
                (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt 0 found0 hit0 col0) 12 0 =
                et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt 0 0 hit0 col0 := by
              funext j; fin_cases j <;> rfl
            dsimp only [MiniExpr.eval] at hf'
            rw [miniFrameOk_readEnv_eq hf.1, hupd] at hf'
            have hminA : fp + 15 ≤ addrPtr := by omega
            have hp : addrPtr + a < s'.mem.length ∧
                (∀ j, j < r → s'.mem.getD (addrPtr + j) 0 = evalRow j) := by
              refine ⟨lt_of_lt_of_le hlen hfr.1, fun j hj => ?_⟩
              have hneF : ¬ (fp ≤ addrPtr + j ∧ addrPtr + j < fp + 15) := by omega
              have hneM : addrPtr + j ≠ cfg.M := by have := hf.1.2.1; have := cfg.minAddr_ge; omega
              have hg := hfr.2 (addrPtr + j) (by omega) hneF hneM
              rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD, hmem j hj]
            have hmc : (MiniExpr.const 0 : MiniExpr 15).memCost = 2 := rfl
            exact ⟨had, hp.1, hp.2, hf'.1, hf'.2.1,
              by have := hf'.2.2; rw [hmc] at this; omega⟩))
    have hc' : MiniStateOk lib
        (seqMini ((MiniExpr.const 0 : MiniExpr 15).compile 0) (setLocalProg 0 13))
        cfg dataBits witBits S2 P1 6 :=
      miniStateOk_mono (c' := (MiniExpr.const 0 : MiniExpr 15).timeCost + 5)
        (fun _ h => h) (fun _ h => h) (by decide)
        (miniStateOk_setVar (cfg := cfg) (Mut := Mut') (dataBits := dataBits) (witBits := witBits)
          (fp := fp) (K := 15) (s0 := s0) (vs := vs) (cs := cs) (i := 13) (e := .const 0)
          (envOf := readEnv fp 15) (Δ := Δ0 + 24)
          (fun s ⟨_, _, _, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hmc : (MiniExpr.const 0 : MiniExpr 15).memCost = 2 := rfl
            have := hf.2.2; dsimp only [Δ0] at this
            exact ⟨hf, h0W, by rw [hmc]; omega⟩)
          (fun s s' ⟨had, hlen, hmem, hf⟩ hf' hfr => by
            have hupd : Function.update
                (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt 0 0 hit0 col0) 13 0 =
                et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt 0 0 0 col0 := by
              funext j; fin_cases j <;> rfl
            dsimp only [MiniExpr.eval] at hf'
            rw [miniFrameOk_readEnv_eq hf.1, hupd] at hf'
            have hminA : fp + 15 ≤ addrPtr := by omega
            have hp : addrPtr + a < s'.mem.length ∧
                (∀ j, j < r → s'.mem.getD (addrPtr + j) 0 = evalRow j) := by
              refine ⟨lt_of_lt_of_le hlen hfr.1, fun j hj => ?_⟩
              have hneF : ¬ (fp ≤ addrPtr + j ∧ addrPtr + j < fp + 15) := by omega
              have hneM : addrPtr + j ≠ cfg.M := by have := hf.1.2.1; have := cfg.minAddr_ge; omega
              have hg := hfr.2 (addrPtr + j) (by omega) hneF hneM
              rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD, hmem j hj]
            have hmc : (MiniExpr.const 0 : MiniExpr 15).memCost = 2 := rfl
            exact ⟨had, hp.1, hp.2, hf'.1, hf'.2.1,
              by have := hf'.2.2; rw [hmc] at this; omega⟩))
    intro code_ hxt_
    exact miniStateOk_seq ha (miniStateOk_seq hb hc') hxt_
  have hInnerLoop : MiniStateOk lib et2InnerLoop cfg dataBits witBits
      (fun s => s0.mem.length ≤ addrPtr ∧ addrPtr + a < s.mem.length ∧
        (∀ j, j < r → s.mem.getD (addrPtr + j) 0 = evalRow j) ∧
        FrameInv cfg Mut' dataBits witBits fp 15 s0
          (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt 0 0 0 col0) vs cs (Δ0 + 36) s)
      (fun s => s0.mem.length ≤ addrPtr ∧ addrPtr + a < s.mem.length ∧
        (∀ j, j < r → s.mem.getD (addrPtr + j) 0 = evalRow j) ∧
        FrameInv cfg Mut' dataBits witBits fp 15 s0
          (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt cnt
            (cmnScan vals pat r cnt).1 (cmnScan vals pat r cnt).2 col0)
          vs cs (Δ0 + 36 + cnt * et2InnerStepMem + 18) s)
      2232 :=
    evalT2PatAddr_innerLoop (lib := lib) (cfg := cfg) (Mut' := Mut')
    (dataBits := dataBits) (witBits := witBits) (fp := fp) (s0 := s0)
    (vs := vs) (cs := cs) (a0 := a0) (a := a) (Q := Q) (iQ := iQ) (lQ := lQ) (eIdx := eIdx)
    (cmnPtr := cmnPtr) (pat := pat) (addrPtr := addrPtr) (r := r) (cnt := cnt) (col0 := col0)
    (Δ0 := Δ0) (vals := vals) hcW hcRng0 hcntLe hr hBudR rfl hfpS0 hCmnPres
    (fun hsLen had hmem hle hfr => hPresMem hsLen had hmem hle hfr)
  have hAfterInner : MiniStateOk lib
      (seqMini ((MiniExpr.var 12 : MiniExpr 15).compile 0)
        (ifJzMini (et2NotFoundBranch evalDeg30Off) []))
      cfg dataBits witBits
      (fun s => s0.mem.length ≤ addrPtr ∧ addrPtr + a < s.mem.length ∧
        (∀ j, j < r → s.mem.getD (addrPtr + j) 0 = evalRow j) ∧
        FrameInv cfg Mut' dataBits witBits fp 15 s0
          (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt cnt
            (cmnScan vals pat r cnt).1 (cmnScan vals pat r cnt).2 col0)
          vs cs (Δ0 + 36 + cnt * et2InnerStepMem + 18) s)
      (fun s => ∃ resCol, s0.mem.length ≤ addrPtr ∧ addrPtr + a < s.mem.length ∧
        (∀ j, j < r → s.mem.getD (addrPtr + j) 0 = evalRow j) ∧
        FrameInv cfg Mut' dataBits witBits fp 15 s0
          (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt cnt
            (cmnScan vals pat r cnt).1 (evalRow r) resCol)
          vs cs (Δ0 + 36 + cnt * et2InnerStepMem + 250 + evalDeg30Mem lQ) s)
      (113 + evalDeg30Time lQ) :=
    evalT2PatAddr_notFound (lib := lib) (evalGFPolyOff := evalGFPolyOff)
    (evalDeg30Off := evalDeg30Off) (cfg := cfg) (_Mut := Mut) (Mut' := Mut')
    (dataBits := dataBits) (witBits := witBits) hDeg30 (fp := fp) (s0 := s0) (vs := vs)
    (cs := cs) (a0 := a0) (a := a) (Q := Q) (iQ := iQ) (lQ := lQ) (eIdx := eIdx)
    (cmnPtr := cmnPtr) (pat := pat) (addrPtr := addrPtr) (r := r) (cnt := cnt) (col0 := col0)
    (Δ0 := Δ0) (vals := vals) hQ hiLo hiHi haQ h2W heW haW hcntLe hr hBudR rfl hfpS0
    (fun hsLen had hmem hle hfr => hPresMem hsLen had hmem hle hfr)
  let P3 : MiniState → Prop := fun s =>
    ∃ resCol, s0.mem.length ≤ addrPtr ∧ addrPtr + a < s.mem.length ∧
      (∀ j, j < r → s.mem.getD (addrPtr + j) 0 = evalRow j) ∧
      FrameInv cfg Mut' dataBits witBits fp 15 s0
        (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt cnt
          (cmnScan vals pat r cnt).1 (evalRow r) resCol)
        vs cs (Δ0 + 36 + cnt * et2InnerStepMem + 250 + evalDeg30Mem lQ) s
  let P4 : MiniState → Prop := fun s =>
    ∃ resCol, s0.mem.length ≤ addrPtr ∧ addrPtr + a < s.mem.length ∧
      (∀ j, j < r + 1 → s.mem.getD (addrPtr + j) 0 = evalRow j) ∧
      FrameInv cfg Mut' dataBits witBits fp 15 s0
        (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt cnt
          (cmnScan vals pat r cnt).1 (evalRow r) resCol)
        vs cs (Δ0 + 36 + cnt * et2InnerStepMem + 276 + evalDeg30Mem lQ) s
  have hStore : MiniStateOk lib
      (seqMini (et2StoreAddr.compile 0)
        (seqMini ((MiniExpr.var 13 : MiniExpr 15).compile 1) [⟨.store, 0⟩]))
      cfg dataBits witBits P3 P4 14 := by
    have hcntMul : cnt * et2InnerStepMem ≤ 30 * 132 := by
      dsimp only [et2InnerStepMem]; exact Nat.mul_le_mul_right _ hcntLe
    let PreS : ℕ → MiniState → Prop := fun resCol s =>
      s0.mem.length ≤ addrPtr ∧ addrPtr + a < s.mem.length ∧
      (∀ j, j < r → s.mem.getD (addrPtr + j) 0 = evalRow j) ∧
      FrameInv cfg Mut' dataBits witBits fp 15 s0
        (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt cnt
          (cmnScan vals pat r cnt).1 (evalRow r) resCol)
        vs cs (Δ0 + 36 + cnt * et2InnerStepMem + 250 + evalDeg30Mem lQ) s
    have hextS : ∀ resCol, MiniStateOk lib
        (seqMini (et2StoreAddr.compile 0)
          (seqMini ((MiniExpr.var 13 : MiniExpr 15).compile 1) [⟨.store, 0⟩]))
        cfg dataBits witBits (PreS resCol) P4 14 := fun resCol =>
      miniStateOk_mono
        (c' := et2StoreAddr.timeCost + (MiniExpr.var 13 : MiniExpr 15).timeCost + 1)
        (fun _ h => h) (fun _ h => h) (by decide)
        (miniStateOk_store (cfg := cfg) (Mut := Mut') (dataBits := dataBits) (witBits := witBits)
          (fp := fp) (K := 15) (s0 := s0) (vs := vs) (cs := cs)
          (addrE := et2StoreAddr) (valE := .var 13) (envOf := readEnv fp 15)
          (Δ := Δ0 + 36 + cnt * et2InnerStepMem + 250 + evalDeg30Mem lQ)
          (fun s ⟨had, hlen, hmem, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have := hf.2.2; dsimp only [Δ0, et2InnerStepMem] at this
            have hltW : addrPtr + r < 2 ^ cfg.W :=
              lt_trans (by omega : addrPtr + r < s.mem.length)
                (lt_of_le_of_lt (by omega : s.mem.length ≤ cfg.maxMem) cfg.hMaxW)
            have hma : et2StoreAddr.memCost = 18 := rfl
            have hmv : (MiniExpr.var 13 : MiniExpr 15).memCost = 8 := rfl
            refine ⟨hf, ⟨by simp [isMiniBinOp], trivial, trivial, hltW⟩, trivial,
              by rw [hma, hmv]; omega, ?_⟩
            change Mut' (addrPtr + r) ∧ ¬ (fp ≤ addrPtr + r ∧ addrPtr + r < fp + 15) ∧
              s0.mem.length ≤ addrPtr + r ∧ addrPtr + r < s.mem.length
            have := hf.1.2.1; exact ⟨Or.inr ⟨by omega, by omega⟩, by omega, by omega, by omega⟩)
          (fun s s' ⟨had, hlen, hmem, hf⟩ hf' _ hother hset => by
            rw [miniFrameOk_readEnv_eq hf.1] at hf' hset hother
            dsimp only [et2StoreAddr, MiniExpr.eval, miniBinEval] at hset hother
            change s'.mem[addrPtr + r]? = some (evalRow r) at hset
            have hma : et2StoreAddr.memCost = 18 := rfl
            have hmv : (MiniExpr.var 13 : MiniExpr 15).memCost = 8 := rfl
            have hmem' : ∀ j, j < r + 1 → s'.mem.getD (addrPtr + j) 0 = evalRow j := by
              intro j hj
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjLt | rfl
              · have hlt : addrPtr + j < s.mem.length := by omega
                have hneA : addrPtr + j ≠ addrPtr + r := by omega
                have hneM : addrPtr + j ≠ cfg.M := by
                  have := hf.1.2.1; have := cfg.minAddr_ge; omega
                have hg := hother (addrPtr + j) hlt hneA hneM
                rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD, hmem j hjLt]
              · exact getElem?_some_getD hset
            have hlen' : addrPtr + a < s'.mem.length := by
              have hlt1 : s.mem.length - 1 < s.mem.length := by omega
              have hneA : s.mem.length - 1 ≠ addrPtr + r := by omega
              have hneM : s.mem.length - 1 ≠ cfg.M := by
                have := hf.1.2.1; have := cfg.minAddr_ge; omega
              have hg := hother (s.mem.length - 1) hlt1 hneA hneM
              have hsome : (s'.mem[s.mem.length - 1]?).isSome := by
                rw [hg]; exact Option.isSome_of_mem (List.getElem?_eq_getElem hlt1)
              have hgt := (Option.isSome_iff_exists.mp hsome).choose_spec
              have hlt2 := getElem?_some_lt hgt
              omega
            exact ⟨resCol, had, hlen', hmem', hf'.1, hf'.2.1,
              by have := hf'.2.2; rw [hma, hmv] at this; omega⟩))
    intro code' hext' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨resCol, hp⟩ hcont'
    exact hextS resCol hext' hc' hrel' hlen' hpc' hp hcont'
  have hIncR : MiniStateOk lib
      (seqMini ((MiniExpr.bin .add (.var 9) (.const 1) : MiniExpr 15).compile 0)
        (setLocalProg 0 9)) cfg dataBits witBits P4
      (fun s =>
        (∃ r' idx found hitBit col,
          r' ≤ a ∧ s0.mem.length ≤ addrPtr ∧ addrPtr + a < s.mem.length ∧
          (∀ j, j < r' → s.mem.getD (addrPtr + j) 0 = evalRow j) ∧
          FrameInv cfg Mut' dataBits witBits fp 15 s0
            (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r' cnt idx found hitBit col)
            vs cs (a + 52 + r' * et2StepMem lQ) s) ∧
        (a - readEnv fp 15 s 9) < a - r) 11 := by
    have hcntMul : cnt * et2InnerStepMem ≤ 30 * 132 := by
      dsimp only [et2InnerStepMem]; exact Nat.mul_le_mul_right _ hcntLe
    let PreInc : ℕ → MiniState → Prop := fun resCol s =>
      s0.mem.length ≤ addrPtr ∧ addrPtr + a < s.mem.length ∧
      (∀ j, j < r + 1 → s.mem.getD (addrPtr + j) 0 = evalRow j) ∧
      FrameInv cfg Mut' dataBits witBits fp 15 s0
        (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt cnt
          (cmnScan vals pat r cnt).1 (evalRow r) resCol)
        vs cs (Δ0 + 36 + cnt * et2InnerStepMem + 276 + evalDeg30Mem lQ) s
    have hextInc : ∀ resCol, MiniStateOk lib
        (seqMini ((MiniExpr.bin .add (.var 9) (.const 1) : MiniExpr 15).compile 0)
          (setLocalProg 0 9)) cfg dataBits witBits (PreInc resCol)
        (fun s =>
          (∃ r' idx found hitBit col,
            r' ≤ a ∧ s0.mem.length ≤ addrPtr ∧ addrPtr + a < s.mem.length ∧
            (∀ j, j < r' → s.mem.getD (addrPtr + j) 0 = evalRow j) ∧
            FrameInv cfg Mut' dataBits witBits fp 15 s0
              (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r' cnt idx found hitBit col)
              vs cs (a + 52 + r' * et2StepMem lQ) s) ∧
          (a - readEnv fp 15 s 9) < a - r) 11 := fun resCol =>
      miniStateOk_mono
        (c' := (MiniExpr.bin .add (.var 9) (.const 1) : MiniExpr 15).timeCost + 5)
        (fun _ h => h) (fun _ h => h) (by decide)
        (miniStateOk_setVar (cfg := cfg) (Mut := Mut') (dataBits := dataBits)
          (witBits := witBits) (fp := fp) (K := 15) (s0 := s0) (vs := vs) (cs := cs)
          (i := 9) (e := .bin .add (.var 9) (.const 1)) (envOf := readEnv fp 15)
          (Δ := Δ0 + 36 + cnt * et2InnerStepMem + 276 + evalDeg30Mem lQ)
          (fun s ⟨_, _, _, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hmc : (MiniExpr.bin .add (.var 9) (.const 1) : MiniExpr 15).memCost = 12 := rfl
            have := hf.2.2; dsimp only [Δ0, et2InnerStepMem] at this
            have haW' : a < 2 ^ cfg.W := by
              have h1Q : 1 ≤ Q := by rw [hQ]; exact Nat.one_le_pow _ _ (by decide)
              have haQle : a ≤ a * Q := Nat.le_mul_of_pos_right a h1Q
              omega
            exact ⟨hf, ⟨by simp [isMiniBinOp], trivial, h1W,
              by dsimp only [MiniBinSafe, MiniExpr.eval, et2Env]; omega⟩, by rw [hmc]; omega⟩)
          (fun s s' ⟨had, hlen, hmem, hf⟩ hf' hfr => by
            have hupd : Function.update
                (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt cnt
                  (cmnScan vals pat r cnt).1 (evalRow r) resCol) 9 (r + 1) =
                et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr (r + 1) cnt cnt
                  (cmnScan vals pat r cnt).1 (evalRow r) resCol := by
              funext j; fin_cases j <;> rfl
            have hev9 : (MiniExpr.bin .add (.var 9) (.const 1) : MiniExpr 15).eval cfg witBits s.mem
                (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt cnt
                  (cmnScan vals pat r cnt).1 (evalRow r) resCol) = r + 1 := rfl
            rw [miniFrameOk_readEnv_eq hf.1, hev9, hupd] at hf'
            have hminA : fp + 15 ≤ addrPtr := by omega
            have hp : addrPtr + a < s'.mem.length ∧
                (∀ j, j < r + 1 → s'.mem.getD (addrPtr + j) 0 = evalRow j) := by
              refine ⟨lt_of_lt_of_le hlen hfr.1, fun j hj => ?_⟩
              have hneF : ¬ (fp ≤ addrPtr + j ∧ addrPtr + j < fp + 15) := by omega
              have hneM : addrPtr + j ≠ cfg.M := by have := hf.1.2.1; have := cfg.minAddr_ge; omega
              have hg := hfr.2 (addrPtr + j) (by omega) hneF hneM
              rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD, hmem j hj]
            have hmc : (MiniExpr.bin .add (.var 9) (.const 1) : MiniExpr 15).memCost = 12 := rfl
            have hcntM : cnt * et2InnerStepMem ≤ 30 * 132 := by
              dsimp only [et2InnerStepMem]; exact Nat.mul_le_mul_right _ hcntLe
            have hrStep : r * et2StepMem lQ + et2StepMem lQ = (r + 1) * et2StepMem lQ := by
              rw [Nat.succ_mul]
            have hrMul : r * et2StepMem lQ + et2StepMem lQ ≤ (a + 1) * et2StepMem lQ := by
              rw [hrStep]; exact Nat.mul_le_mul_right _ (by omega)
            have hvar : (a - readEnv fp 15 s' 9) < a - r := by
              rw [miniFrameOk_readEnv_eq hf'.1]; change a - (r + 1) < a - r; omega
            refine ⟨⟨r + 1, cnt, (cmnScan vals pat r cnt).1, evalRow r, resCol,
              by omega, had, hp.1, hp.2, hf'.1, hf'.2.1, ?_⟩, hvar⟩
            have := hf'.2.2; rw [hmc] at this
            have hIncBd :
                18 + 36 + cnt * et2InnerStepMem + 276 + evalDeg30Mem lQ + 12 + 10 ≤
                  et2StepMem lQ := by
              dsimp only [et2StepMem, et2InnerStepMem] at hcntM ⊢; omega
            have hΔEnd : Δ0 + 36 + cnt * et2InnerStepMem + 276 + evalDeg30Mem lQ + 12 + 10 ≤
                a + 52 + (r + 1) * et2StepMem lQ := by
              dsimp only [Δ0]; rw [← hrStep]; omega
            exact Nat.le_trans this (Nat.add_le_add_left hΔEnd _)))
    intro code' hext' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨resCol, hp⟩ hcont'
    exact hextInc resCol hext' hc' hrel' hlen' hpc' hp hcont'
  have hSeq : MiniStateOk _ _ _ _ _ _ _ _ :=
    miniStateOk_seq hInit3 (miniStateOk_seq hInnerLoop
      (miniStateOk_seq hAfterInner (miniStateOk_seq hStore hIncR)))
  intro code_ hxt_
  dsimp only [et2OuterStep, P0, evalRow, Mut'] at hSeq ⊢
  simp only [t5_seqMini_assoc] at hSeq ⊢
  exact miniStateOk_mono (fun _ h => h) (fun _ h => h)
    (by dsimp only [et2StepTime]; omega) hSeq hxt_

theorem evalT2PatAddr_execOk {lib : List MiniInstr} {evalGFPolyOff evalDeg30Off : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hDeg30 : MiniSubSpec (evalDeg30AddrCode evalGFPolyOff) lib evalDeg30Off cfg dataBits witBits
      (fun _ args => ∃ iQ lQ p r, args = [iQ, lQ, p, r] ∧
        2 ^ lQ ≤ iQ ∧ iQ < 2 ^ (lQ + 1) ∧ r < 2 ^ lQ ∧ 2 * lQ + 1 < cfg.W ∧ p < 2 ^ cfg.W)
      (fun _ args _ res => ∃ iQ lQ p r, args = [iQ, lQ, p, r] ∧
        res = [evalDeg30Addr iQ lQ p r])
      (fun args => 7 + 4 + 14 * 4 + evalDeg30Mem (args.getD 1 0))
      (fun args => 2 + 6 * 4 + evalDeg30Time (args.getD 1 0))) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (evalT2PatAddrCode evalDeg30Off) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          EvalT2PatAddrPre cfg s.mem args ∧
          s.mem.length + et2Mem (args.getD 1 0) (args.getD 4 0) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + et2Mem (args.getD 1 0) (args.getD 4 0) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ EvalT2PatAddrPost cfg dataBits s.mem args s'.mem res)
        (fun _ => et2Time (args.getD 1 0) (args.getD 4 0)) := by
  let bodyMem : List ℕ → ℕ := fun args => et2BodyMem (args.getD 1 0) (args.getD 4 0)
  let bodyTime : List ℕ → ℕ := fun args => et2BodyTime (args.getD 1 0) (args.getD 4 0)
  refine miniExecBlockOk_frameSubBody_mem (lib := lib) (nArgs := 8) (K := 15) bodyMem bodyTime
    (PreMem := EvalT2PatAddrPre cfg) (PostMem := EvalT2PatAddrPost cfg dataBits) (by decide)
    (fun _ _ ⟨_, _, _, _, _, _, _, _, ha, _⟩ => by rw [ha]; rfl)
    (fun Mut args vs cs fp orig s0 _ hfpMin hfpOrig hfpS0 hMutB hfrOrig hpre => ?_)
  intro code hext off ms b rem hc hrel hlen hpc ⟨hfi, hmm⟩ hcont
  rcases hpre with ⟨a0, a, Q, iQ, lQ, eIdx, cmnPtr, pat, rfl, hQ, hiLo, hiHi, haQ,
    h2W, heW, haW, hcW, hcl0, hcm, hcLe0, hcRng0⟩
  have h0W : 0 < 2 ^ cfg.W := Nat.two_pow_pos _
  have hs0Max : s0.mem.length + et2BodyMem a lQ ≤ cfg.maxMem := by
    dsimp only [bodyMem, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] at hmm
    exact Nat.le_trans (Nat.add_le_add_right hfi.2.1.1 _) hmm
  have hcntS0 : s0.mem.getD cmnPtr 0 = orig.mem.getD cmnPtr 0 :=
    (memFrame_false_range_getD hfrOrig (len := 1) (ptr := cmnPtr)
      (fun u hu => ⟨by omega, by omega⟩) 0 (by decide)).2.2
  let cnt := orig.mem.getD cmnPtr 0
  let vals : ℕ → ℕ := fun j => orig.mem.getD (cmnPtr + 1 + j) 0
  have hcntLe : cnt ≤ 30 := hcLe0
  have hcRngS0 : ∀ j, j < cnt → cmnPtr + 1 + j < s0.mem.length ∧ cmnPtr + 1 + j ≠ cfg.M ∧
      s0.mem.getD (cmnPtr + 1 + j) 0 = vals j := fun j hj => by
    have hok := hcRng0 j hj
    exact ⟨lt_of_lt_of_le hok.1 hfrOrig.1, hok.2, by
      have hg := hfrOrig.2 (cmnPtr + 1 + j) hok.1 (fun h => h) hok.2
      rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]⟩
  have hCmnPres : ∀ {Mut' : ℕ → Prop} {s : MiniState} {env : Fin 15 → ℕ} {Δ : ℕ},
      FrameInv cfg Mut' dataBits witBits fp 15 s0 env vs cs Δ s →
      cmnPtr < s.mem.length ∧ s.mem.getD cmnPtr 0 = cnt ∧
      (∀ j, j < cnt → cmnPtr + 1 + j < s.mem.length ∧ s.mem.getD (cmnPtr + 1 + j) 0 = vals j) :=
    by
    intro Mut' s env Δ hf
    have hneF0 : ¬ (fp ≤ cmnPtr ∧ cmnPtr < fp + 15) := by omega
    have hget0 := hf.2.1.2 cmnPtr (lt_of_lt_of_le hcl0 hfrOrig.1) hneF0 hcm
    refine ⟨lt_of_lt_of_le (lt_of_lt_of_le hcl0 hfrOrig.1) hf.2.1.1, ?_, fun j hj => ?_⟩
    · rw [List.getD_eq_getElem?_getD, hget0, ← List.getD_eq_getElem?_getD, hcntS0]
    · have hok := hcRng0 j hj
      have hneFj : ¬ (fp ≤ cmnPtr + 1 + j ∧ cmnPtr + 1 + j < fp + 15) := by omega
      have hgetj := hf.2.1.2 (cmnPtr + 1 + j) (hcRngS0 j hj).1 hneFj (hcRngS0 j hj).2.1
      refine ⟨lt_of_lt_of_le (hcRngS0 j hj).1 hf.2.1.1, ?_⟩
      rw [List.getD_eq_getElem?_getD, hgetj, ← List.getD_eq_getElem?_getD, (hcRngS0 j hj).2.2]
  let evalRow := et2EvalRow dataBits cfg.M a0 Q iQ lQ eIdx pat cnt vals
  have hPresMem : ∀ {addrPtr : ℕ} {s s' : MiniState} {r : ℕ},
      addrPtr + a < s.mem.length → cfg.minAddr ≤ addrPtr →
      (∀ j, j < r → s.mem.getD (addrPtr + j) 0 = evalRow j) →
      r ≤ a → MemFrame cfg.M (fun _ => False) s s' →
      addrPtr + a < s'.mem.length ∧
      (∀ j, j < r → s'.mem.getD (addrPtr + j) 0 = evalRow j) := by
    intro addrPtr s s' r hsLen had hmem hle hfr
    refine ⟨lt_of_lt_of_le hsLen hfr.1, fun j hj => ?_⟩
    have hlt : addrPtr + j < s.mem.length := by omega
    have hneM : addrPtr + j ≠ cfg.M := by have := cfg.minAddr_ge; omega
    have hg := hfr.2 (addrPtr + j) hlt (fun h => h) hneM
    rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD, hmem j hj]
  have henv0 : (fun j : Fin 15 => ([a0, a, Q, iQ, lQ, eIdx, cmnPtr, pat] : List ℕ).getD j.1 0) =
      et2Env a0 a Q iQ lQ eIdx cmnPtr pat 0 0 0 0 0 0 0 := by
    funext j; fin_cases j <;> rfl
  let PostAlloc : MiniState → Prop := fun s =>
    ∃ addrPtr, s0.mem.length ≤ addrPtr ∧ addrPtr + a < s.mem.length ∧
      FrameInv cfg (fun x => Mut x ∨ (addrPtr ≤ x ∧ x < addrPtr + a)) dataBits witBits
        fp 15 s0 (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr 0 0 0 0 0 0) vs cs (a + 20) s
  have hAlloc : MiniStateOk lib
      (seqMini (et2AllocExpr.compile 0) (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 8)))
      cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 15 s0
          (et2Env a0 a Q iQ lQ eIdx cmnPtr pat 0 0 0 0 0 0 0) vs cs 0 s ∧
        s.mem.length + bodyMem [a0, a, Q, iQ, lQ, eIdx, cmnPtr, pat] ≤ cfg.maxMem)
      PostAlloc 10 :=
    miniStateOk_mono (c' := et2AllocExpr.timeCost + 6)
      (fun _ h => h) (fun _ h => h) (by decide)
      (miniStateOk_allocSet (cfg := cfg) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
        (fp := fp) (K := 15) (s0 := s0) (vs := vs) (cs := cs) (i := 8) (nE := et2AllocExpr)
        (envOf := readEnv fp 15) (Δ := 0)
        (fun s ⟨hf, hmm⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hmc : et2AllocExpr.memCost = 8 := rfl
          have hev : et2AllocExpr.eval cfg witBits s.mem
              (et2Env a0 a Q iQ lQ eIdx cmnPtr pat 0 0 0 0 0 0 0) = a := rfl
          have : bodyMem [a0, a, Q, iQ, lQ, eIdx, cmnPtr, pat] = et2BodyMem a lQ := rfl
          dsimp only [et2BodyMem] at this
          exact ⟨hf, trivial, by rw [hmc, hev]; omega⟩)
        (fun s s' addrPtr ⟨hf, hmm⟩ hsPtr hslen hf' _ => by
          have hupd : Function.update
              (et2Env a0 a Q iQ lQ eIdx cmnPtr pat 0 0 0 0 0 0 0) 8 addrPtr =
              et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr 0 0 0 0 0 0 := by
            funext j; fin_cases j <;> rfl
          rw [miniFrameOk_readEnv_eq hf.1] at hslen hf'
          rw [hupd] at hf'
          have hmc : et2AllocExpr.memCost = 8 := rfl
          have hev : et2AllocExpr.eval cfg witBits s.mem
              (et2Env a0 a Q iQ lQ eIdx cmnPtr pat 0 0 0 0 0 0 0) = a := rfl
          rw [hmc, hev] at hf'; rw [hev] at hslen
          exact ⟨addrPtr, le_trans hf.2.1.1 hsPtr, by omega,
            hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))
  let PostFinal : MiniState → Prop := fun s' =>
    ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 15) s0 s' ∧
      s'.mem.length ≤ s0.mem.length + bodyMem [a0, a, Q, iQ, lQ, eIdx, cmnPtr, pat] ∧
      EvalT2PatAddrPost cfg dataBits orig.mem [a0, a, Q, iQ, lQ, eIdx, cmnPtr, pat] s'.mem res
  have hForAddr : ∀ addrPtr : ℕ,
      MiniStateOk lib
        (seqMini (seqMini ((MiniExpr.load (.var 6) : MiniExpr 15).compile 0) (setLocalProg 0 10))
          (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 15).compile 0) (setLocalProg 0 9))
            (seqMini (whileMini (et2OuterCond.compile 0) (et2OuterStep evalDeg30Off))
              (seqMini ((MiniExpr.var 8 : MiniExpr 15).compile 0) freeFrameProg))))
        cfg dataBits witBits
        (fun s => s0.mem.length ≤ addrPtr ∧ addrPtr + a < s.mem.length ∧
          FrameInv cfg (fun x => Mut x ∨ (addrPtr ≤ x ∧ x < addrPtr + a)) dataBits witBits
            fp 15 s0 (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr 0 0 0 0 0 0) vs cs
            (a + 20) s)
        PostFinal (10 + 6 + (a + 1) * (et2StepTime lQ + 20) + 6) := by
    intro addrPtr
    let Mut' : ℕ → Prop := fun x => Mut x ∨ (addrPtr ≤ x ∧ x < addrPtr + a)
    let PreC : MiniState → Prop := fun s =>
      s0.mem.length ≤ addrPtr ∧ addrPtr + a < s.mem.length ∧
      FrameInv cfg Mut' dataBits witBits fp 15 s0
        (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr 0 0 0 0 0 0) vs cs (a + 20) s
    let PostCnt : MiniState → Prop := fun s =>
      s0.mem.length ≤ addrPtr ∧ addrPtr + a < s.mem.length ∧
      FrameInv cfg Mut' dataBits witBits fp 15 s0
        (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr 0 cnt 0 0 0 0) vs cs (a + 40) s
    have hLoadCnt : MiniStateOk lib
        (seqMini ((MiniExpr.load (.var 6) : MiniExpr 15).compile 0) (setLocalProg 0 10))
        cfg dataBits witBits PreC PostCnt 10 :=
      miniStateOk_mono (c' := (MiniExpr.load (.var 6) : MiniExpr 15).timeCost + 5)
        (fun _ h => h) (fun _ h => h) (by decide)
        (miniStateOk_setVar (cfg := cfg) (Mut := Mut')
          (dataBits := dataBits) (witBits := witBits) (fp := fp) (K := 15) (s0 := s0)
          (vs := vs) (cs := cs) (i := 10) (e := .load (.var 6)) (envOf := readEnv fp 15)
          (Δ := a + 20)
          (fun s ⟨_, _, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hcP := (hCmnPres hf).1
            have hmc : (MiniExpr.load (.var 6) : MiniExpr 15).memCost = 10 := rfl
            have hGe : 4300 ≤ (a + 1) * et2StepMem lQ := by
              have : 1 ≤ a + 1 := Nat.succ_pos a
              have hS : 4300 ≤ et2StepMem lQ := by dsimp only [et2StepMem]; omega
              exact le_trans hS (Nat.le_mul_of_pos_left _ this)
            have := hf.2.2; dsimp only [et2BodyMem] at hs0Max
            exact ⟨hf, ⟨trivial, hcP, hcm⟩, by rw [hmc]; omega⟩)
          (fun s s' ⟨had, hlen, hf⟩ hf' hfr => by
            rw [miniFrameOk_readEnv_eq hf.1] at hf'
            have hcntE := (hCmnPres hf).2.1
            have hev : (MiniExpr.load (.var 6) : MiniExpr 15).eval cfg witBits s.mem
                (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr 0 0 0 0 0 0) = cnt := by
              change s.mem.getD cmnPtr 0 = cnt; exact hcntE
            have hupd : Function.update
                (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr 0 0 0 0 0 0) 10 cnt =
                et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr 0 cnt 0 0 0 0 := by
              funext j; fin_cases j <;> rfl
            rw [hev, hupd] at hf'
            have hmc : (MiniExpr.load (.var 6) : MiniExpr 15).memCost = 10 := rfl
            exact ⟨had, lt_of_lt_of_le hlen hfr.1, hf'.1, hf'.2.1,
              by have := hf'.2.2; rw [hmc] at this; omega⟩))
    let PostInitR : MiniState → Prop := fun s =>
      s0.mem.length ≤ addrPtr ∧ addrPtr + a < s.mem.length ∧
      FrameInv cfg Mut' dataBits witBits fp 15 s0
        (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr 0 cnt 0 0 0 0) vs cs (a + 52) s
    have hInitR : MiniStateOk lib
        (seqMini ((MiniExpr.const 0 : MiniExpr 15).compile 0) (setLocalProg 0 9))
        cfg dataBits witBits PostCnt PostInitR 6 :=
      miniStateOk_mono (c' := (MiniExpr.const 0 : MiniExpr 15).timeCost + 5)
        (fun _ h => h) (fun _ h => h) (by decide)
        (miniStateOk_setVar (cfg := cfg) (Mut := Mut')
          (dataBits := dataBits) (witBits := witBits) (fp := fp) (K := 15) (s0 := s0)
          (vs := vs) (cs := cs) (i := 9) (e := .const 0) (envOf := readEnv fp 15)
          (Δ := a + 40)
          (fun s ⟨_, _, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hmc : (MiniExpr.const 0 : MiniExpr 15).memCost = 2 := rfl
            have hGe : 4300 ≤ (a + 1) * et2StepMem lQ := by
              have : 1 ≤ a + 1 := Nat.succ_pos a
              have hS : 4300 ≤ et2StepMem lQ := by dsimp only [et2StepMem]; omega
              exact le_trans hS (Nat.le_mul_of_pos_left _ this)
            have := hf.2.2; dsimp only [et2BodyMem] at hs0Max
            exact ⟨hf, h0W, by rw [hmc]; omega⟩)
          (fun s s' ⟨had, hlen, hf⟩ hf' hfr => by
            rw [miniFrameOk_readEnv_eq hf.1] at hf'
            dsimp only [MiniExpr.eval] at hf'
            rw [(et2Env_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.1] at hf'
            have hmc : (MiniExpr.const 0 : MiniExpr 15).memCost = 2 := rfl
            exact ⟨had, lt_of_lt_of_le hlen hfr.1, hf'.1, hf'.2.1,
              by have := hf'.2.2; rw [hmc] at this; omega⟩))
    let OuterInv : MiniState → Prop := fun s =>
      ∃ r idx found hitBit col,
        r ≤ a ∧ s0.mem.length ≤ addrPtr ∧ addrPtr + a < s.mem.length ∧
        (∀ j, j < r → s.mem.getD (addrPtr + j) 0 = evalRow j) ∧
        FrameInv cfg Mut' dataBits witBits
          fp 15 s0 (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt idx found hitBit col)
          vs cs (a + 52 + r * et2StepMem lQ) s
    let OuterBodyPre : MiniState → Prop := fun s =>
      ∃ r idx found hitBit col,
        r < a ∧ s0.mem.length ≤ addrPtr ∧ addrPtr + a < s.mem.length ∧
        (∀ j, j < r → s.mem.getD (addrPtr + j) 0 = evalRow j) ∧
        FrameInv cfg Mut' dataBits witBits
          fp 15 s0 (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr r cnt idx found hitBit col)
          vs cs (a + 52 + r * et2StepMem lQ + 18) s
    let OuterPost : MiniState → Prop := fun s =>
      ∃ idx found hitBit col,
        s0.mem.length ≤ addrPtr ∧ addrPtr + a < s.mem.length ∧
        (∀ j, j < a → s.mem.getD (addrPtr + j) 0 = evalRow j) ∧
        FrameInv cfg Mut' dataBits witBits
          fp 15 s0 (et2Env a0 a Q iQ lQ eIdx cmnPtr pat addrPtr a cnt idx found hitBit col)
          vs cs (a + 52 + a * et2StepMem lQ + 18) s
    let OuterVar : MiniState → ℕ := fun s => a - readEnv fp 15 s 9
    have hOuterLoop : MiniStateOk lib
        (whileMini (et2OuterCond.compile 0) (et2OuterStep evalDeg30Off))
        cfg dataBits witBits PostInitR OuterPost ((a + 1) * (et2StepTime lQ + 20)) :=
      miniExecBlockOk_mono (Pre' := PostInitR) (Post' := fun _ s' => OuterPost s')
        (Cost' := fun _ => (a + 1) * (et2StepTime lQ + 20))
        (fun s ⟨had, hlen, hf⟩ =>
          ⟨0, 0, 0, 0, 0, Nat.zero_le _, had, hlen,
            fun _ hj => absurd hj (Nat.not_lt_zero _), hf.1, hf.2.1,
            by have := hf.2.2; simpa using this⟩)
        (fun _ _ _ h => h)
        (fun s ⟨_, _, hf⟩ => by
          have hvar : OuterVar s = a := by
            dsimp only [OuterVar]; rw [miniFrameOk_readEnv_eq hf.1]; rfl
          have hct : et2OuterCond.timeCost = 9 := rfl
          rw [hvar, hct]; exact Nat.mul_le_mul_left _ (by omega))
        (miniStateOk_whileExpr (lib := lib) (Inv := OuterInv) (BodyPre := OuterBodyPre)
          (Post := OuterPost) (Var := OuterVar) (envOf := readEnv fp 15) (condE := et2OuterCond)
          (BBodyMax := et2StepTime lQ) (vs := vs) (cs := cs)
          (fun s ⟨r, idx, found, hitBit, col, hr, had, hlen, hmem, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hmc : et2OuterCond.memCost = 18 := rfl
            have hMul : r * et2StepMem lQ ≤ a * et2StepMem lQ := Nat.mul_le_mul_right _ hr
            have hExp : (a + 1) * et2StepMem lQ = a * et2StepMem lQ + et2StepMem lQ := by ring
            have hStepGe : 4300 ≤ et2StepMem lQ := by dsimp only [et2StepMem]; omega
            have := hf.2.2; dsimp only [et2BodyMem] at hs0Max
            exact ⟨hf.1, ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩, by rw [hmc]; omega⟩)
          (fun {codeW} hextW {offW msW bW remW} hcW' hrelW hlenW hpcW
              ⟨r, idx, found, hitBit, col, hr, had, hlen, hmem, hf⟩ hcontW =>
            evalT2PatAddr_outerStep (Mut := Mut) (addrPtr := addrPtr) hDeg30 hQ hiLo hiHi haQ
              h2W heW haW hcW hcRng0 hcntLe hr hs0Max hfpS0 hCmnPres hextW hcW' hrelW
              hlenW hpcW ⟨had, hlen, hmem, hf⟩
              fun s1 hpc1 ⟨hinv1, hvar1⟩ => hcontW s1 hpc1 ⟨hinv1, by
                dsimp only [OuterVar] at hvar1 ⊢; rw [miniFrameOk_readEnv_eq hf.1]; exact hvar1⟩)
          (fun s s1 ⟨r, idx, found, hitBit, col, hr, had, hlen, hmem, hf⟩
              hfr hml hfs hcz => by
            rw [miniFrameOk_readEnv_eq hf.1] at hcz hfs
            have hge : a ≤ r := by
              change (if r < a then 1 else 0) = 0 at hcz
              by_contra hn
              exact absurd ((if_pos (by omega : r < a)).symm.trans hcz) (by decide)
            have hEq : r = a := by omega
            subst hEq
            have hp := hPresMem hlen (by omega) hmem le_rfl hfr
            have hmc : et2OuterCond.memCost = 18 := rfl
            exact ⟨idx, found, hitBit, col, had, hp.1, hp.2, hfs,
              memFrame_false_to_frameMut hf.2.1 hfr, by have := hf.2.2; rw [hmc] at hml; omega⟩)
          (fun s s1 ⟨r, idx, found, hitBit, col, hr, had, hlen, hmem, hf⟩
              hfr hml hfs hcnz => by
            rw [miniFrameOk_readEnv_eq hf.1] at hcnz hfs
            have hlt : r < a := by
              change (if r < a then 1 else 0) ≠ 0 at hcnz
              by_contra hn; exact hcnz (if_neg hn)
            have hp := hPresMem hlen (by omega) hmem (by omega) hfr
            have hv : OuterVar s1 = OuterVar s := by
              dsimp only [OuterVar]; rw [miniFrameOk_readEnv_eq hfs, miniFrameOk_readEnv_eq hf.1]
            have hmc : et2OuterCond.memCost = 18 := rfl
            exact ⟨⟨r, idx, found, hitBit, col, hlt, had, hp.1, hp.2, hfs,
              memFrame_false_to_frameMut hf.2.1 hfr, by have := hf.2.2; rw [hmc] at hml; omega⟩,
              by omega⟩)
          (fun _ _ _ ⟨r, _, _, _, _, hr, _, _, _, hf⟩ => by
            have hmul : r * et2StepMem lQ ≤ a * et2StepMem lQ := Nat.mul_le_mul_right _ hr
            have hExp : (a + 1) * et2StepMem lQ = a * et2StepMem lQ + et2StepMem lQ := by ring
            have hStepGe : 4300 ≤ et2StepMem lQ := by dsimp only [et2StepMem]; omega
            have := hf.2.2; dsimp only [et2BodyMem] at hs0Max
            exact ⟨hf.1.1.hLen, by omega⟩)
          (fun _ p ⟨r, idx, found, hitBit, col, hr, had, hlen, hmem, hf⟩ =>
            ⟨r, idx, found, hitBit, col, hr, had, hlen, hmem, frameInv_with_pc p hf⟩)
          (fun _ _ => rfl)
          (fun _ p ⟨r, idx, found, hitBit, col, hr, had, hlen, hmem, hf⟩ =>
            ⟨r, idx, found, hitBit, col, hr, had, hlen, hmem, frameInv_with_pc p hf⟩)
          (fun _ p ⟨idx, found, hitBit, col, had, hlen, hmem, hf⟩ =>
            ⟨idx, found, hitBit, col, had, hlen, hmem, frameInv_with_pc p hf⟩)
          (fun s ⟨r, _, _, _, _, hr, _, _, _, hf⟩ => by
            dsimp only [OuterVar, et2Env]; rw [miniFrameOk_readEnv_eq hf.1]; dsimp only [et2Env]
            omega))
    have hRet : MiniStateOk lib
        (seqMini ((MiniExpr.var 8 : MiniExpr 15).compile 0) freeFrameProg)
        cfg dataBits witBits OuterPost PostFinal 6 := by
      intro code_ hxt_
      exact miniStateOk_mono (c' := (MiniExpr.var 8 : MiniExpr 15).timeCost + 2)
        (fun _ h => h)
        (fun s' ⟨res, hok, hfr0, hml0, hpost⟩ => ⟨res, hok, hfr0, by
          have hmc : (MiniExpr.var 8 : MiniExpr 15).memCost = 8 := rfl
          dsimp only [bodyMem, et2BodyMem, et2StepMem, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some] at hml0 ⊢
          have : a * et2StepMem lQ ≤ (a + 1) * et2StepMem lQ :=
            Nat.mul_le_mul_right _ (Nat.le_succ _)
          dsimp only [et2StepMem] at this
          omega, evalT2PatAddrPost_frame hfrOrig hpost⟩) (by decide)
        (miniStateOk_returnExpr_shrink_pres (OrigMut := Mut) (Mut := Mut')
          (e := .var 8) (envOf := readEnv fp 15)
          (PostMem := EvalT2PatAddrPost cfg dataBits)
          (args := [a0, a, Q, iQ, lQ, eIdx, cmnPtr, pat])
          (Δ := a + 52 + a * et2StepMem lQ + 18)
          (fun x hx => Or.inl hx) hMutB
          (fun s ⟨_, _, _, _, _, _, _, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hmc : (MiniExpr.var 8 : MiniExpr 15).memCost = 8 := rfl
            have hExp : (a + 1) * et2StepMem lQ = a * et2StepMem lQ + et2StepMem lQ := by ring
            have hStepGe : 4300 ≤ et2StepMem lQ := by dsimp only [et2StepMem]; omega
            have := hf.2.2; dsimp only [et2BodyMem] at hs0Max
            rw [hExp] at hs0Max
            dsimp only [et2StepMem] at this hs0Max hStepGe
            exact ⟨hf, trivial, by rw [hmc]; omega⟩)
          (fun s s' ⟨_, _, _, _, had, hlen, hmem, hf⟩ _ hfrSelf hml' => by
            have hp := hPresMem hlen (by have := hf.1.2.1; omega) hmem le_rfl hfrSelf
            have hev : (MiniExpr.var 8 : MiniExpr 15).eval cfg witBits s.mem (readEnv fp 15 s) =
                addrPtr := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
            rw [hev]
            have hMin : cfg.minAddr ≤ addrPtr := by have := hf.1.2.1; omega
            have hExp : (a + 1) * et2StepMem lQ = a * et2StepMem lQ + et2StepMem lQ := by ring
            have hStepGe : 4300 ≤ et2StepMem lQ := by dsimp only [et2StepMem]; omega
            have hmc : (MiniExpr.var 8 : MiniExpr 15).memCost = 8 := rfl
            have hMax' : s'.mem.length ≤ cfg.maxMem := by
              dsimp only [et2BodyMem] at hs0Max
              rw [hExp] at hs0Max
              dsimp only [et2StepMem] at hml' hs0Max hStepGe
              rw [hmc] at hml'; omega
            have hW : addrPtr + a < 2 ^ cfg.W :=
              lt_trans (by omega : addrPtr + a < s'.mem.length)
                (lt_of_le_of_lt hMax' cfg.hMaxW)
            have hlt2 : ∀ j, j < a → addrPtr + j < s'.mem.length ∧ addrPtr + j ≠ cfg.M ∧
                s'.mem.getD (addrPtr + j) 0 < 2 := fun j hj => by
              refine ⟨by omega, by have := cfg.minAddr_ge; omega, ?_⟩
              rw [hp.2 j hj]
              dsimp only [evalRow, et2EvalRow]
              split_ifs
              · exact cmnScan_snd_lt2 _ _ _ _
              all_goals decide
            refine ⟨a0, a, Q, iQ, lQ, eIdx, cmnPtr, pat, addrPtr, rfl, rfl, hMin, hp.1, hW,
              hlt2, fun _ cmn hcmLen hcmVals => ?_⟩
            dsimp only
            intro rFin
            rw [hp.2 rFin.val rFin.isLt]
            have hcmLenCnt : cmn.length = cnt := hcmLen.trans hcntS0
            have hscan := cmnScan_eq_idxOf? cmn vals (fun j hj => by
              have hs := (hcRngS0 j (by rw [← hcmLenCnt]; exact hj)).2.2
              dsimp only [vals] at hs
              exact hs.symm.trans (hcmVals j hj)) pat rFin
            rw [hcmLenCnt] at hscan
            have hcolLt : evalDeg30Addr iQ lQ eIdx rFin.val < Q := by
              rw [hQ]; exact evalDeg30Addr_lt hiLo hiHi
            dsimp only [evalRow, et2EvalRow, evalT2SampleAddr]
            rw [hscan]; simp only [dif_pos hcolLt]
            cases cmn.idxOf? rFin with
            | none =>
              split_ifs <;> simp [*]
            | some idx => simp only [↓reduceIte])) hxt_
    intro code_ hxt_
    exact miniStateOk_mono (c' := 10 + 6 + (a + 1) * (et2StepTime lQ + 20) + 6)
      (fun _ h => h) (fun _ h => h) (by omega)
      (miniStateOk_seq hLoadCnt
        (miniStateOk_seq hInitR (miniStateOk_seq hOuterLoop hRet))) hxt_
  have hBodyAll : MiniStateOk lib (evalT2PatAddrBody evalDeg30Off) cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 15 s0
        (fun j : Fin 15 => ([a0, a, Q, iQ, lQ, eIdx, cmnPtr, pat] : List ℕ).getD j.1 0)
        vs cs 0 s ∧
        s.mem.length + bodyMem [a0, a, Q, iQ, lQ, eIdx, cmnPtr, pat] ≤ cfg.maxMem)
      PostFinal (bodyTime [a0, a, Q, iQ, lQ, eIdx, cmnPtr, pat]) := by
    refine t5_monoCast
      (miniStateOk_seq hAlloc (fun {code'} hext' off' ms' b' rem'
          hc' hrel' hlen' hpc' hpa hcont' => by
        rcases hpa with ⟨addrPtr, hp⟩
        exact hForAddr addrPtr hext' hc' hrel' hlen' hpc' hp hcont'))
      (by dsimp only [evalT2PatAddrBody])
      (fun s ⟨hf, hm⟩ => ⟨by rw [henv0] at hf; exact hf, hm⟩) (fun _ h => h)
      (by
        dsimp only [bodyTime, et2BodyTime, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some]
        omega)
  exact hBodyAll hext hc hrel hlen hpc ⟨hfi, hmm⟩ hcont

end EvalT2PatAddr

section T5StageQueries

/-- Memory representation invariant for a 4-word encoded `T5StageOp` at `opPtr` (and optional
`rebind` map array `mem[opPtr+2 .. opPtr+2+mapIdx.length)`). -/
def T5OpMemOk (cfg : MiniCfg) (mem : List ℕ) (opPtr : ℕ) (op : T5StageOp) : Prop :=
  opPtr + 4 < mem.length ∧ opPtr + 4 < 2 ^ cfg.W ∧
  (∀ u, u < 4 → opPtr + u ≠ cfg.M ∧ mem.getD (opPtr + u) 0 < 2 ^ cfg.W) ∧
  match op with
  | .constBool v => mem.getD opPtr 0 = 0 ∧
      mem.getD (opPtr + 1) 0 = (if v then 1 else 0) ∧
      mem.getD (opPtr + 2) 0 = 0 ∧ mem.getD (opPtr + 3) 0 = 0
  | .inputVar idx => mem.getD opPtr 0 = 1 ∧
      mem.getD (opPtr + 1) 0 = idx ∧
      mem.getD (opPtr + 2) 0 = 0 ∧ mem.getD (opPtr + 3) 0 = 0
  | .bivar j1 j2 t0 t1 t2 t3 => mem.getD opPtr 0 = 2 ∧
      mem.getD (opPtr + 1) 0 = j1 ∧
      mem.getD (opPtr + 2) 0 = j2 ∧
      mem.getD (opPtr + 3) 0 = qGateMask t0 t1 t2 t3
  | .coordFold jPrev i lH => mem.getD opPtr 0 = 3 ∧
      mem.getD (opPtr + 1) 0 = jPrev ∧
      mem.getD (opPtr + 2) 0 = i ∧
      mem.getD (opPtr + 3) 0 = lH
  | .rebind jPrev mapIdx => mem.getD opPtr 0 = 4 ∧
      mem.getD (opPtr + 1) 0 = jPrev ∧
      mem.getD (opPtr + 3) 0 = mapIdx.length ∧
      mem.getD (opPtr + 3) 0 < 2 ^ cfg.W ∧
      mem.getD (opPtr + 2) 0 + mapIdx.length < 2 ^ cfg.W ∧
      ∀ u, u < mapIdx.length →
        mem.getD (opPtr + 2) 0 + u < mem.length ∧
        mem.getD (opPtr + 2) 0 + u ≠ cfg.M ∧
        mem.getD (mem.getD (opPtr + 2) 0 + u) 0 = mapIdx.getD u 0 ∧
        mapIdx.getD u 0 < 2 ^ cfg.W
  | .project jPrev varIdx val => mem.getD opPtr 0 = 5 ∧
      mem.getD (opPtr + 1) 0 = jPrev ∧
      mem.getD (opPtr + 2) 0 = varIdx ∧
      mem.getD (opPtr + 3) 0 = (if val then 1 else 0)
  | .xorElim jPrev varIdx => mem.getD opPtr 0 = 6 ∧
      mem.getD (opPtr + 1) 0 = jPrev ∧
      mem.getD (opPtr + 2) 0 = varIdx ∧
      mem.getD (opPtr + 3) 0 = 0

/-- Frame lemma for `T5OpMemOk` under `MemFrame cfg.M (fun _ => False)`. -/
theorem t5OpMemOk_frameFalse {cfg : MiniCfg} {s1 s2 : MiniState}
    {opPtr : ℕ} {op : T5StageOp}
    (hfr : MemFrame cfg.M (fun _ => False) s1 s2)
    (hm : T5OpMemOk cfg s1.mem opPtr op) :
    T5OpMemOk cfg s2.mem opPtr op := by
  rcases hm with ⟨hlen, hW, h4, hmatch⟩
  have heq : ∀ u, u < 4 → opPtr + u < s2.mem.length ∧ opPtr + u ≠ cfg.M ∧
      s2.mem.getD (opPtr + u) 0 = s1.mem.getD (opPtr + u) 0 := by
    intro u hu
    have g := memFrame_false_range_getD hfr
      (fun k hk => ⟨by omega, (h4 k hk).1⟩) u hu
    exact g
  have heq0 : s2.mem.getD opPtr 0 = s1.mem.getD opPtr 0 := by
    simpa using (heq 0 (by decide)).2.2
  refine ⟨lt_of_lt_of_le hlen hfr.1, hW, fun u hu => ⟨(h4 u hu).1, by
    rw [(heq u hu).2.2]; exact (h4 u hu).2⟩, ?_⟩
  cases op with
  | constBool v =>
    rcases hmatch with ⟨h0, h1, h2, h3⟩
    rw [heq0, (heq 1 (by decide)).2.2, (heq 2 (by decide)).2.2, (heq 3 (by decide)).2.2]
    exact ⟨h0, h1, h2, h3⟩
  | inputVar idx =>
    rcases hmatch with ⟨h0, h1, h2, h3⟩
    rw [heq0, (heq 1 (by decide)).2.2, (heq 2 (by decide)).2.2, (heq 3 (by decide)).2.2]
    exact ⟨h0, h1, h2, h3⟩
  | bivar j1 j2 t0 t1 t2 t3 =>
    rcases hmatch with ⟨h0, h1, h2, h3⟩
    rw [heq0, (heq 1 (by decide)).2.2, (heq 2 (by decide)).2.2, (heq 3 (by decide)).2.2]
    exact ⟨h0, h1, h2, h3⟩
  | coordFold jPrev i lH =>
    rcases hmatch with ⟨h0, h1, h2, h3⟩
    rw [heq0, (heq 1 (by decide)).2.2, (heq 2 (by decide)).2.2, (heq 3 (by decide)).2.2]
    exact ⟨h0, h1, h2, h3⟩
  | rebind jPrev mapIdx =>
    rcases hmatch with ⟨h0, h1, h3, h3W, hmW, hmap⟩
    rw [heq0, (heq 1 (by decide)).2.2, (heq 2 (by decide)).2.2, (heq 3 (by decide)).2.2]
    refine ⟨h0, h1, h3, h3W, hmW, fun u hu => ?_⟩
    have g := memFrame_false_range_getD hfr
      (fun k hk => ⟨(hmap k hk).1, (hmap k hk).2.1⟩) u hu
    exact ⟨g.1, g.2.1, by rw [g.2.2]; exact (hmap u hu).2.2.1, (hmap u hu).2.2.2⟩
  | project jPrev varIdx val =>
    rcases hmatch with ⟨h0, h1, h2, h3⟩
    rw [heq0, (heq 1 (by decide)).2.2, (heq 2 (by decide)).2.2, (heq 3 (by decide)).2.2]
    exact ⟨h0, h1, h2, h3⟩
  | xorElim jPrev varIdx =>
    rcases hmatch with ⟨h0, h1, h2, h3⟩
    rw [heq0, (heq 1 (by decide)).2.2, (heq 2 (by decide)).2.2, (heq 3 (by decide)).2.2]
    exact ⟨h0, h1, h2, h3⟩

theorem t5OpMemOk_callPush {cfg : MiniCfg} {m : MiniState} {opPtr v : ℕ} {op : T5StageOp}
    (hm : T5OpMemOk cfg m.mem opPtr op) :
    T5OpMemOk cfg (miniCallPush cfg.M v m).mem opPtr op := by
  have hfr : MemFrame cfg.M (fun _ => False) m (miniCallPush cfg.M v m) := by
    refine ⟨by simp [miniCallPush], fun a ha _ hne => ?_⟩
    simp only [miniCallPush]
    rw [List.getElem?_set_ne hne.symm, List.getElem?_append_left ha]
  exact t5OpMemOk_frameFalse hfr hm

def T5OpsMemOk (cfg : MiniCfg) (mem : List ℕ) (opsPtr : ℕ) (ops : List T5StageOp) : Prop :=
  4 * ops.length < 2 ^ cfg.W ∧ opsPtr + 4 * ops.length < 2 ^ cfg.W ∧
  ∀ j (hj : j < ops.length), T5OpMemOk cfg mem (opsPtr + 4 * j) ops[j]

theorem t5OpsMemOk_frameFalse {cfg : MiniCfg} {s1 s2 : MiniState}
    {opsPtr : ℕ} {ops : List T5StageOp}
    (hfr : MemFrame cfg.M (fun _ => False) s1 s2)
    (hm : T5OpsMemOk cfg s1.mem opsPtr ops) :
    T5OpsMemOk cfg s2.mem opsPtr ops :=
  ⟨hm.1, hm.2.1, fun j hj => t5OpMemOk_frameFalse hfr (hm.2.2 j hj)⟩

theorem t5OpsMemOk_callPush {cfg : MiniCfg} {m : MiniState} {opsPtr v : ℕ}
    {ops : List T5StageOp}
    (hm : T5OpsMemOk cfg m.mem opsPtr ops) :
    T5OpsMemOk cfg (miniCallPush cfg.M v m).mem opsPtr ops :=
  ⟨hm.1, hm.2.1, fun j hj => t5OpMemOk_callPush (hm.2.2 j hj)⟩

theorem t5OpMemOk_unique {cfg : MiniCfg} {mem : List ℕ} {opPtr : ℕ} {op1 op2 : T5StageOp}
    (h1 : T5OpMemOk cfg mem opPtr op1) (h2 : T5OpMemOk cfg mem opPtr op2) : op1 = op2 := by
  rcases h1 with ⟨_, _, _, m1⟩; rcases h2 with ⟨_, _, _, m2⟩
  cases op1 with
  | constBool v1 =>
    cases op2 with
    | constBool v2 =>
      rcases m1 with ⟨_, a1, _⟩; rcases m2 with ⟨_, b1, _⟩
      cases v1 <;> cases v2 <;> simp_all
    | inputVar => rcases m1 with ⟨a0, _⟩; rcases m2 with ⟨b0, _⟩; omega
    | bivar => rcases m1 with ⟨a0, _⟩; rcases m2 with ⟨b0, _⟩; omega
    | coordFold => rcases m1 with ⟨a0, _⟩; rcases m2 with ⟨b0, _⟩; omega
    | rebind => rcases m1 with ⟨a0, _⟩; rcases m2 with ⟨b0, _⟩; omega
    | project => rcases m1 with ⟨a0, _⟩; rcases m2 with ⟨b0, _⟩; omega
    | xorElim => rcases m1 with ⟨a0, _⟩; rcases m2 with ⟨b0, _⟩; omega
  | inputVar i1 =>
    cases op2 with
    | constBool => rcases m1 with ⟨a0, _⟩; rcases m2 with ⟨b0, _⟩; omega
    | inputVar i2 => rcases m1 with ⟨_, a1, _⟩; rcases m2 with ⟨_, b1, _⟩; congr 1; omega
    | bivar => rcases m1 with ⟨a0, _⟩; rcases m2 with ⟨b0, _⟩; omega
    | coordFold => rcases m1 with ⟨a0, _⟩; rcases m2 with ⟨b0, _⟩; omega
    | rebind => rcases m1 with ⟨a0, _⟩; rcases m2 with ⟨b0, _⟩; omega
    | project => rcases m1 with ⟨a0, _⟩; rcases m2 with ⟨b0, _⟩; omega
    | xorElim => rcases m1 with ⟨a0, _⟩; rcases m2 with ⟨b0, _⟩; omega
  | bivar j11 j12 t10 t11 t12 t13 =>
    cases op2 with
    | constBool => rcases m1 with ⟨a0, _⟩; rcases m2 with ⟨b0, _⟩; omega
    | inputVar => rcases m1 with ⟨a0, _⟩; rcases m2 with ⟨b0, _⟩; omega
    | bivar j21 j22 t20 t21 t22 t23 =>
      rcases m1 with ⟨_, a1, a2, a3⟩; rcases m2 with ⟨_, b1, b2, b3⟩
      have hj1 : j11 = j21 := a1.symm.trans b1
      have hj2 : j12 = j22 := a2.symm.trans b2
      have hm := a3.symm.trans b3
      have ht := congrArg (fun k => (k.testBit 0, k.testBit 1, k.testBit 2, k.testBit 3)) hm
      simp only [qGateMask_testBit] at ht
      rcases ht with ⟨rfl, rfl, rfl, rfl⟩
      subst hj1; subst hj2; rfl
    | coordFold => rcases m1 with ⟨a0, _⟩; rcases m2 with ⟨b0, _⟩; omega
    | rebind => rcases m1 with ⟨a0, _⟩; rcases m2 with ⟨b0, _⟩; omega
    | project => rcases m1 with ⟨a0, _⟩; rcases m2 with ⟨b0, _⟩; omega
    | xorElim => rcases m1 with ⟨a0, _⟩; rcases m2 with ⟨b0, _⟩; omega
  | coordFold j1 i1 l1 =>
    cases op2 with
    | constBool => rcases m1 with ⟨a0, _⟩; rcases m2 with ⟨b0, _⟩; omega
    | inputVar => rcases m1 with ⟨a0, _⟩; rcases m2 with ⟨b0, _⟩; omega
    | bivar => rcases m1 with ⟨a0, _⟩; rcases m2 with ⟨b0, _⟩; omega
    | coordFold j2 i2 l2 =>
      rcases m1 with ⟨_, a1, a2, a3⟩; rcases m2 with ⟨_, b1, b2, b3⟩
      congr 1 <;> omega
    | rebind => rcases m1 with ⟨a0, _⟩; rcases m2 with ⟨b0, _⟩; omega
    | project => rcases m1 with ⟨a0, _⟩; rcases m2 with ⟨b0, _⟩; omega
    | xorElim => rcases m1 with ⟨a0, _⟩; rcases m2 with ⟨b0, _⟩; omega
  | rebind j1 map1 =>
    cases op2 with
    | constBool => rcases m1 with ⟨a0, _⟩; rcases m2 with ⟨b0, _⟩; omega
    | inputVar => rcases m1 with ⟨a0, _⟩; rcases m2 with ⟨b0, _⟩; omega
    | bivar => rcases m1 with ⟨a0, _⟩; rcases m2 with ⟨b0, _⟩; omega
    | coordFold => rcases m1 with ⟨a0, _⟩; rcases m2 with ⟨b0, _⟩; omega
    | rebind j2 map2 =>
      rcases m1 with ⟨_, a1, a3, _, _, aMap⟩; rcases m2 with ⟨_, b1, b3, _, _, bMap⟩
      have hj : j1 = j2 := a1.symm.trans b1
      have hlen : map1.length = map2.length := a3.symm.trans b3
      subst hj; congr 1
      apply List.ext_getElem hlen
      intro u hu1 hu2
      have he := (aMap u hu1).2.2.1.symm.trans (bMap u hu2).2.2.1
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hu1, List.getElem?_eq_getElem hu2] at he
      exact he
    | project => rcases m1 with ⟨a0, _⟩; rcases m2 with ⟨b0, _⟩; omega
    | xorElim => rcases m1 with ⟨a0, _⟩; rcases m2 with ⟨b0, _⟩; omega
  | project j1 v1 b1 =>
    cases op2 with
    | constBool => rcases m1 with ⟨a0, _⟩; rcases m2 with ⟨b0, _⟩; omega
    | inputVar => rcases m1 with ⟨a0, _⟩; rcases m2 with ⟨b0, _⟩; omega
    | bivar => rcases m1 with ⟨a0, _⟩; rcases m2 with ⟨b0, _⟩; omega
    | coordFold => rcases m1 with ⟨a0, _⟩; rcases m2 with ⟨b0, _⟩; omega
    | rebind => rcases m1 with ⟨a0, _⟩; rcases m2 with ⟨b0, _⟩; omega
    | project j2 v2 b2 =>
      rcases m1 with ⟨_, a1, a2, a3⟩; rcases m2 with ⟨_, c1, c2, c3⟩
      have hj : j1 = j2 := a1.symm.trans c1
      have hv : v1 = v2 := a2.symm.trans c2
      have hb : (if b1 then 1 else 0) = (if b2 then 1 else 0) := a3.symm.trans c3
      subst hj; subst hv
      cases b1 <;> cases b2 <;> simp_all
    | xorElim => rcases m1 with ⟨a0, _⟩; rcases m2 with ⟨b0, _⟩; omega
  | xorElim j1 v1 =>
    cases op2 with
    | constBool => rcases m1 with ⟨a0, _⟩; rcases m2 with ⟨b0, _⟩; omega
    | inputVar => rcases m1 with ⟨a0, _⟩; rcases m2 with ⟨b0, _⟩; omega
    | bivar => rcases m1 with ⟨a0, _⟩; rcases m2 with ⟨b0, _⟩; omega
    | coordFold => rcases m1 with ⟨a0, _⟩; rcases m2 with ⟨b0, _⟩; omega
    | rebind => rcases m1 with ⟨a0, _⟩; rcases m2 with ⟨b0, _⟩; omega
    | project => rcases m1 with ⟨a0, _⟩; rcases m2 with ⟨b0, _⟩; omega
    | xorElim j2 v2 =>
      rcases m1 with ⟨_, a1, a2, _⟩; rcases m2 with ⟨_, b1, b2, _⟩
      congr 1 <;> omega

/-- Compute `(j1, j2)` and `q1, q2 : Fin b → ℕ` for `t5StageQueries` into newly allocated
`outPtr` of size `2 + 2 * b`: `[j1, j2 | q1(0..b-1) | q2(0..b-1)]`.
Locals (`K = 14`): `0: b`, `1: opPtr`, `2: xPtr`, `3: outPtr`, `4: tag`, `5: f1`, `6: f2`,
`7: f3`, `8: lHalf`, `9: idx`, `10: v1`, `11: v2`, `12: xi`, `13: src`. -/
def tsqAllocExpr : MiniExpr 14 := .bin .add (.const 2) (.bin .mul (.const 2) (.var 0))
def tsqLoadTag : MiniExpr 14 := .load (.var 1)
def tsqLoadF1 : MiniExpr 14 := .load (.bin .add (.var 1) (.const 1))
def tsqLoadF2 : MiniExpr 14 := .load (.bin .add (.var 1) (.const 2))
def tsqLoadF3 : MiniExpr 14 := .load (.bin .add (.var 1) (.const 3))
def tsqLHalfExpr : MiniExpr 14 := .bin .div (.var 0) (.const 2)
def tsqJ1Expr : MiniExpr 14 :=
  .bin .mul (.bin .sub (.const 1) (.bin .lt (.var 4) (.const 2))) (.var 5)
def tsqJ2Expr : MiniExpr 14 :=
  let is2 : MiniExpr 14 := .bin .eq (.var 4) (.const 2)
  let ge2 : MiniExpr 14 := .bin .sub (.const 1) (.bin .lt (.var 4) (.const 2))
  let rhs : MiniExpr 14 :=
    .bin .add (.bin .mul is2 (.var 6)) (.bin .mul (.bin .sub (.const 1) is2) (.var 5))
  .bin .mul ge2 rhs
def tsqLoopCond : MiniExpr 14 := .bin .lt (.var 9) (.var 0)
def tsqLoadXi : MiniExpr 14 := .load (.bin .add (.var 2) (.var 9))
def tsqCond2 : MiniExpr 14 := .bin .eq (.var 4) (.const 2)
def tsqCond2H : MiniExpr 14 := .bin .lt (.var 9) (.var 8)
def tsqCond2B : MiniExpr 14 := .bin .lt (.bin .add (.var 9) (.var 8)) (.var 0)
def tsqLoadX2 : MiniExpr 14 := .load (.bin .add (.var 2) (.bin .add (.var 9) (.var 8)))
def tsqCond3 : MiniExpr 14 :=
  let c1 : MiniExpr 14 := .bin .eq (.var 9) (.var 6)
  let c2 : MiniExpr 14 :=
    .bin .band (.bin .sub (.const 1) (.bin .lt (.var 9) (.var 7)))
      (.bin .eq (.bin .sub (.var 9) (.var 7)) (.var 6))
  .bin .band (.bin .eq (.var 4) (.const 3)) (.bin .bor c1 c2)
def tsqCond4 : MiniExpr 14 := .bin .eq (.var 4) (.const 4)
def tsqCond4Len : MiniExpr 14 := .bin .lt (.var 9) (.var 7)
def tsqLoadMap : MiniExpr 14 := .load (.bin .add (.var 6) (.var 9))
def tsqCond4Src : MiniExpr 14 := .bin .lt (.var 13) (.var 0)
def tsqLoadXSrc : MiniExpr 14 := .load (.bin .add (.var 2) (.var 13))
def tsqCond5 : MiniExpr 14 :=
  .bin .band (.bin .eq (.var 4) (.const 5)) (.bin .eq (.var 9) (.var 6))
def tsqCond6 : MiniExpr 14 :=
  .bin .band (.bin .eq (.var 4) (.const 6)) (.bin .eq (.var 9) (.var 6))
def tsqAddrQ1 : MiniExpr 14 := .bin .add (.var 3) (.bin .add (.const 2) (.var 9))
def tsqAddrQ2 : MiniExpr 14 :=
  .bin .add (.var 3) (.bin .add (.bin .add (.const 2) (.var 0)) (.var 9))
def tsqIncIdx : MiniExpr 14 := .bin .add (.var 9) (.const 1)

def tsqTag2Body : List MiniInstr :=
  seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 14).compile 0) (setLocalProg 0 10))
    (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 14).compile 0) (setLocalProg 0 11))
      (seqMini (tsqCond2H.compile 0)
        (ifJzMini []
          (seqMini (seqMini ((MiniExpr.var 12 : MiniExpr 14).compile 0) (setLocalProg 0 10))
            (seqMini (tsqCond2B.compile 0)
              (ifJzMini []
                (seqMini (tsqLoadX2.compile 0) (setLocalProg 0 11))))))))

def tsqTag4Body : List MiniInstr :=
  seqMini (seqMini ((MiniExpr.var 9 : MiniExpr 14).compile 0) (setLocalProg 0 13))
    (seqMini (seqMini (tsqCond4Len.compile 0)
        (ifJzMini [] (seqMini (tsqLoadMap.compile 0) (setLocalProg 0 13))))
      (seqMini (tsqCond4Src.compile 0)
        (ifJzMini (seqMini ((MiniExpr.const 0 : MiniExpr 14).compile 0) (setLocalProg 0 10))
          (seqMini (tsqLoadXSrc.compile 0) (setLocalProg 0 10)))))

def tsqSet01 : List MiniInstr :=
  seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 14).compile 0) (setLocalProg 0 10))
    (seqMini ((MiniExpr.const 1 : MiniExpr 14).compile 0) (setLocalProg 0 11))

def tsqLoopStep : List MiniInstr :=
  let ldXi := seqMini (tsqLoadXi.compile 0) (setLocalProg 0 12)
  let d10 := seqMini ((MiniExpr.var 12 : MiniExpr 14).compile 0) (setLocalProg 0 10)
  let d11 := seqMini ((MiniExpr.var 12 : MiniExpr 14).compile 0) (setLocalProg 0 11)
  let b2 := seqMini (tsqCond2.compile 0) (ifJzMini [] tsqTag2Body)
  let b3 := seqMini (tsqCond3.compile 0) (ifJzMini [] tsqSet01)
  let b4 := seqMini (tsqCond4.compile 0) (ifJzMini [] tsqTag4Body)
  let b5 := seqMini (tsqCond5.compile 0)
    (ifJzMini [] (seqMini ((MiniExpr.var 7 : MiniExpr 14).compile 0) (setLocalProg 0 10)))
  let b6 := seqMini (tsqCond6.compile 0) (ifJzMini [] tsqSet01)
  let st1 := seqMini (tsqAddrQ1.compile 0)
    (seqMini ((MiniExpr.var 10 : MiniExpr 14).compile 1) [⟨.store, 0⟩])
  let st2 := seqMini (tsqAddrQ2.compile 0)
    (seqMini ((MiniExpr.var 11 : MiniExpr 14).compile 1) [⟨.store, 0⟩])
  let inc := seqMini (tsqIncIdx.compile 0) (setLocalProg 0 9)
  seqMini ldXi (seqMini d10 (seqMini d11 (seqMini b2 (seqMini b3 (seqMini b4
    (seqMini b5 (seqMini b6 (seqMini st1 (seqMini st2 inc)))))))))

def tsqBody : List MiniInstr :=
  let al := seqMini (tsqAllocExpr.compile 0) (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 3))
  let sTag := seqMini (tsqLoadTag.compile 0) (setLocalProg 0 4)
  let sF1 := seqMini (tsqLoadF1.compile 0) (setLocalProg 0 5)
  let sF2 := seqMini (tsqLoadF2.compile 0) (setLocalProg 0 6)
  let sF3 := seqMini (tsqLoadF3.compile 0) (setLocalProg 0 7)
  let sLH := seqMini (tsqLHalfExpr.compile 0) (setLocalProg 0 8)
  let sJ1 := seqMini (tsqJ1Expr.compile 0) (setLocalProg 0 10)
  let sJ2 := seqMini (tsqJ2Expr.compile 0) (setLocalProg 0 11)
  let stJ1 := seqMini ((MiniExpr.var 3 : MiniExpr 14).compile 0)
    (seqMini ((MiniExpr.var 10 : MiniExpr 14).compile 1) [⟨.store, 0⟩])
  let stJ2 := seqMini ((MiniExpr.bin .add (.var 3) (.const 1) : MiniExpr 14).compile 0)
    (seqMini ((MiniExpr.var 11 : MiniExpr 14).compile 1) [⟨.store, 0⟩])
  let sIdx := seqMini ((MiniExpr.const 0 : MiniExpr 14).compile 0) (setLocalProg 0 9)
  let lp := whileMini (tsqLoopCond.compile 0) tsqLoopStep
  let ret := seqMini ((MiniExpr.var 3 : MiniExpr 14).compile 0) freeFrameProg
  seqMini al (seqMini sTag (seqMini sF1 (seqMini sF2 (seqMini sF3 (seqMini sLH
    (seqMini sJ1 (seqMini sJ2 (seqMini stJ1 (seqMini stJ2 (seqMini sIdx
      (seqMini lp ret)))))))))))

def t5StageQueriesCode : List MiniInstr :=
  seqMini (allocFrameProg 3 14) tsqBody

def tsqStepMem : ℕ := 700
def tsqStepTime : ℕ := 350
def tsqBodyMem (b : ℕ) : ℕ := 2 + 2 * b + 350 + (b + 1) * tsqStepMem
def tsqBodyTime (b : ℕ) : ℕ := 260 + (b + 1) * (tsqStepTime + 20) + 30
def tsqMem (b : ℕ) : ℕ := 14 + 4 + 14 * 3 + tsqBodyMem b
def tsqTime (b : ℕ) : ℕ := 2 + 6 * 3 + tsqBodyTime b

def tsqEnv (b opPtr xPtr outPtr tag f1 f2 f3 lHalf idx v1 v2 xi src : ℕ) : Fin 14 → ℕ
  | ⟨0, _⟩ => b
  | ⟨1, _⟩ => opPtr
  | ⟨2, _⟩ => xPtr
  | ⟨3, _⟩ => outPtr
  | ⟨4, _⟩ => tag
  | ⟨5, _⟩ => f1
  | ⟨6, _⟩ => f2
  | ⟨7, _⟩ => f3
  | ⟨8, _⟩ => lHalf
  | ⟨9, _⟩ => idx
  | ⟨10, _⟩ => v1
  | ⟨11, _⟩ => v2
  | ⟨12, _⟩ => xi
  | ⟨13, _⟩ => src

private theorem tsqEnv_upd (b opPtr xPtr outPtr tag f1 f2 f3 lHalf idx v1 v2 xi src : ℕ) :
    Function.update (tsqEnv b opPtr xPtr outPtr tag f1 f2 f3 lHalf idx v1 v2 xi src) 3 outPtr =
      tsqEnv b opPtr xPtr outPtr tag f1 f2 f3 lHalf idx v1 v2 xi src ∧
    Function.update (tsqEnv b opPtr xPtr outPtr tag f1 f2 f3 lHalf idx v1 v2 xi src) 4 tag =
      tsqEnv b opPtr xPtr outPtr tag f1 f2 f3 lHalf idx v1 v2 xi src ∧
    Function.update (tsqEnv b opPtr xPtr outPtr tag f1 f2 f3 lHalf idx v1 v2 xi src) 5 f1 =
      tsqEnv b opPtr xPtr outPtr tag f1 f2 f3 lHalf idx v1 v2 xi src ∧
    Function.update (tsqEnv b opPtr xPtr outPtr tag f1 f2 f3 lHalf idx v1 v2 xi src) 6 f2 =
      tsqEnv b opPtr xPtr outPtr tag f1 f2 f3 lHalf idx v1 v2 xi src ∧
    Function.update (tsqEnv b opPtr xPtr outPtr tag f1 f2 f3 lHalf idx v1 v2 xi src) 7 f3 =
      tsqEnv b opPtr xPtr outPtr tag f1 f2 f3 lHalf idx v1 v2 xi src ∧
    Function.update (tsqEnv b opPtr xPtr outPtr tag f1 f2 f3 lHalf idx v1 v2 xi src) 8 lHalf =
      tsqEnv b opPtr xPtr outPtr tag f1 f2 f3 lHalf idx v1 v2 xi src ∧
    Function.update (tsqEnv b opPtr xPtr outPtr tag f1 f2 f3 lHalf idx v1 v2 xi src) 9 idx =
      tsqEnv b opPtr xPtr outPtr tag f1 f2 f3 lHalf idx v1 v2 xi src ∧
    Function.update (tsqEnv b opPtr xPtr outPtr tag f1 f2 f3 lHalf idx v1 v2 xi src) 10 v1 =
      tsqEnv b opPtr xPtr outPtr tag f1 f2 f3 lHalf idx v1 v2 xi src ∧
    Function.update (tsqEnv b opPtr xPtr outPtr tag f1 f2 f3 lHalf idx v1 v2 xi src) 11 v2 =
      tsqEnv b opPtr xPtr outPtr tag f1 f2 f3 lHalf idx v1 v2 xi src ∧
    Function.update (tsqEnv b opPtr xPtr outPtr tag f1 f2 f3 lHalf idx v1 v2 xi src) 12 xi =
      tsqEnv b opPtr xPtr outPtr tag f1 f2 f3 lHalf idx v1 v2 xi src ∧
    Function.update (tsqEnv b opPtr xPtr outPtr tag f1 f2 f3 lHalf idx v1 v2 xi src) 13 src =
      tsqEnv b opPtr xPtr outPtr tag f1 f2 f3 lHalf idx v1 v2 xi src := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext j <;> fin_cases j <;> rfl

def T5StageQueriesPre (cfg : MiniCfg) (m0 : List ℕ) (args : List ℕ) : Prop :=
  ∃ b opPtr xPtr op, args = [b, opPtr, xPtr] ∧
    2 + 2 * b < 2 ^ cfg.W ∧ xPtr + b < 2 ^ cfg.W ∧
    T5OpMemOk cfg m0 opPtr op ∧
    ∀ j, j < b → xPtr + j < m0.length ∧ xPtr + j ≠ cfg.M ∧ m0.getD (xPtr + j) 0 < 2 ^ cfg.W

def T5StageQueriesPost (cfg : MiniCfg) (m0 args m' res : List ℕ) : Prop :=
  ∃ b opPtr xPtr outPtr, args = [b, opPtr, xPtr] ∧ res = [outPtr] ∧
    cfg.minAddr ≤ outPtr ∧ outPtr + 2 + 2 * b < m'.length ∧ outPtr + 2 + 2 * b < 2 ^ cfg.W ∧
    (∀ u, u < 2 + 2 * b → outPtr + u < m'.length ∧ outPtr + u ≠ cfg.M) ∧
    (∀ op : T5StageOp, T5OpMemOk cfg m0 opPtr op →
      (∀ j, j < b → xPtr + j < m0.length ∧ xPtr + j ≠ cfg.M ∧ m0.getD (xPtr + j) 0 < 2 ^ cfg.W) →
      let x : Fin b → ℕ := fun idx => m0.getD (xPtr + idx.val) 0
      let resQ := t5StageQueries b op x
      m'.getD outPtr 0 = resQ.1.1 ∧
      m'.getD (outPtr + 1) 0 = resQ.2.1 ∧
      (∀ j (hj : j < b), m'.getD (outPtr + 2 + j) 0 = resQ.1.2 ⟨j, hj⟩ ∧
        m'.getD (outPtr + 2 + j) 0 < 2 ^ cfg.W) ∧
      (∀ j (hj : j < b), m'.getD (outPtr + 2 + b + j) 0 = resQ.2.2 ⟨j, hj⟩ ∧
        m'.getD (outPtr + 2 + b + j) 0 < 2 ^ cfg.W))

theorem t5StageQueriesPre_frameFalse {cfg : MiniCfg} {m0 m1 : MiniState} {args : List ℕ}
    (hfr : MemFrame cfg.M (fun _ => False) m0 m1)
    (hp : T5StageQueriesPre cfg m0.mem args) :
    T5StageQueriesPre cfg m1.mem args := by
  rcases hp with ⟨b, opPtr, xPtr, op, ha, hbW, hxW, hop, hx⟩
  refine ⟨b, opPtr, xPtr, op, ha, hbW, hxW, t5OpMemOk_frameFalse hfr hop, fun j hj => ?_⟩
  have hg := memFrame_false_range_getD hfr (fun u hu => ⟨(hx u hu).1, (hx u hu).2.1⟩) j hj
  exact ⟨hg.1, hg.2.1, by rw [hg.2.2]; exact (hx j hj).2.2⟩

theorem t5StageQueriesPre_callPush {cfg : MiniCfg} {m : MiniState} {args : List ℕ} {pc0 : ℕ}
    (hp : T5StageQueriesPre cfg m.mem args) :
    T5StageQueriesPre cfg (miniCallPush cfg.M (pc0 + 1) m).mem args := by
  rcases hp with ⟨b, opPtr, xPtr, op, ha, hbW, hxW, hop, hx⟩
  refine ⟨b, opPtr, xPtr, op, ha, hbW, hxW, t5OpMemOk_callPush hop, fun j hj => ?_⟩
  have hg := (miniCallPush_range_getD (M := cfg.M) (v := pc0 + 1) (m := m)
    (fun u hu => ⟨(hx u hu).1, (hx u hu).2.1⟩)).2 j hj
  exact ⟨hg.1, hg.2.1, by rw [hg.2.2]; exact (hx j hj).2.2⟩

theorem t5StageQueriesPost_frame {cfg : MiniCfg} {m0 m1 m2 : MiniState} {args res : List ℕ}
    (h01 : MemFrame cfg.M (fun _ => False) m0 m1)
    (hp : T5StageQueriesPost cfg m1.mem args m2.mem res) :
    T5StageQueriesPost cfg m0.mem args m2.mem res := by
  rcases hp with ⟨b, opPtr, xPtr, outPtr, ha, hr, hmin, hlen, hW, hrange, hfn⟩
  refine ⟨b, opPtr, xPtr, outPtr, ha, hr, hmin, hlen, hW, hrange, fun op hop hx => ?_⟩
  have hx1 : ∀ j, j < b → xPtr + j < m1.mem.length ∧ xPtr + j ≠ cfg.M ∧
      m1.mem.getD (xPtr + j) 0 < 2 ^ cfg.W := fun j hj => by
    have hg := memFrame_false_range_getD h01 (fun u hu => ⟨(hx u hu).1, (hx u hu).2.1⟩) j hj
    exact ⟨hg.1, hg.2.1, by rw [hg.2.2]; exact (hx j hj).2.2⟩
  have hres := hfn op (t5OpMemOk_frameFalse h01 hop) hx1
  have hxEq : (fun idx : Fin b => m1.mem.getD (xPtr + idx.1) 0) =
      fun idx : Fin b => m0.mem.getD (xPtr + idx.1) 0 := by
    funext idx
    exact (memFrame_false_range_getD h01
      (fun u hu => ⟨(hx u hu).1, (hx u hu).2.1⟩) idx.1 idx.2).2.2
  dsimp only
  rw [← hxEq]
  exact hres

private def tsqSt (cfg : MiniCfg) (Mut' : ℕ → Prop) (dataBits witBits : ℕ → Bool)
    (fp : ℕ) (s0 : MiniState) (vs cs : List ℕ)
    (bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV j1V j2V : ℕ) (q1At q2At : ℕ → ℕ)
    (idx v1 v2 xi src Δ : ℕ) (s : MiniState) : Prop :=
  s0.mem.length ≤ outPtr ∧ outPtr + 2 + 2 * bV < s.mem.length ∧
  s.mem.getD outPtr 0 = j1V ∧ s.mem.getD (outPtr + 1) 0 = j2V ∧
  (∀ j, j < idx →
    s.mem.getD (outPtr + 2 + j) 0 = q1At j ∧
    s.mem.getD (outPtr + 2 + bV + j) 0 = q2At j) ∧
  FrameInv cfg Mut' dataBits witBits fp 14 s0
    (tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV idx v1 v2 xi src) vs cs Δ s

private theorem t5StageQueries_tag2 {lib : List MiniInstr} {cfg : MiniCfg}
    {Mut' : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp : ℕ} {orig s0 : MiniState}
    {vs cs : List ℕ} {bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV j1V j2V : ℕ}
    {q1At q2At : ℕ → ℕ} {idx src_0 : ℕ}
    (hfpMin : cfg.minAddr ≤ fp) (hfpS0 : fp + 14 ≤ s0.mem.length)
    (h0W : 0 < 2 ^ cfg.W) (h2W : 2 < 2 ^ cfg.W) (_hbW : 2 + 2 * bV < 2 ^ cfg.W)
    (hxW : xPtr + bV < 2 ^ cfg.W)
    (hx0 : ∀ j, j < bV →
      xPtr + j < orig.mem.length ∧ xPtr + j ≠ cfg.M ∧ orig.mem.getD (xPtr + j) 0 < 2 ^ cfg.W)
    (hS0MemEq : ∀ {env : Fin 14 → ℕ} {Δ s a}, a < orig.mem.length → a ≠ cfg.M →
      FrameInv cfg Mut' dataBits witBits fp 14 s0 env vs cs Δ s →
      a < s.mem.length ∧ s.mem.getD a 0 = orig.mem.getD a 0)
    (hPresOut : ∀ {s s' : MiniState} {i : ℕ},
      outPtr + 2 + 2 * bV < s.mem.length → cfg.minAddr ≤ outPtr →
      s.mem.getD outPtr 0 = j1V → s.mem.getD (outPtr + 1) 0 = j2V →
      (∀ j, j < i →
        s.mem.getD (outPtr + 2 + j) 0 = q1At j ∧
        s.mem.getD (outPtr + 2 + bV + j) 0 = q2At j) →
      i ≤ bV → MemFrame cfg.M (fun _ => False) s s' →
      outPtr + 2 + 2 * bV < s'.mem.length ∧
      s'.mem.getD outPtr 0 = j1V ∧ s'.mem.getD (outPtr + 1) 0 = j2V ∧
      (∀ j, j < i →
        s'.mem.getD (outPtr + 2 + j) 0 = q1At j ∧
        s'.mem.getD (outPtr + 2 + bV + j) 0 = q2At j))
    (hPresOutF : ∀ {s s' : MiniState} {i : ℕ},
      s0.mem.length ≤ outPtr → outPtr + 2 + 2 * bV < s.mem.length → cfg.minAddr ≤ outPtr →
      s.mem.getD outPtr 0 = j1V → s.mem.getD (outPtr + 1) 0 = j2V →
      (∀ j, j < i →
        s.mem.getD (outPtr + 2 + j) 0 = q1At j ∧
        s.mem.getD (outPtr + 2 + bV + j) 0 = q2At j) →
      i ≤ bV → MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 14) s s' →
      outPtr + 2 + 2 * bV < s'.mem.length ∧
      s'.mem.getD outPtr 0 = j1V ∧ s'.mem.getD (outPtr + 1) 0 = j2V ∧
      (∀ j, j < i →
        s'.mem.getD (outPtr + 2 + j) 0 = q1At j ∧
        s'.mem.getD (outPtr + 2 + bV + j) 0 = q2At j))
    (hidx : idx < bV) (hlh : lHalfV = bV / 2)
    (hBudIdx : s0.mem.length + (2 + 2 * bV + 350 + (idx + 1) * tsqStepMem) ≤ cfg.maxMem)
    (_hBudIdxExp : (idx + 1) * tsqStepMem = idx * tsqStepMem + tsqStepMem) :
    let Δ0 := 2 + 2 * bV + 316 + idx * tsqStepMem + 18
    let xiV := orig.mem.getD (xPtr + idx) 0
    let b2_v1 := if idx < lHalfV then xiV else 0
    let b2_v2 := if idx < lHalfV then
      (if idx + lHalfV < bV then orig.mem.getD (xPtr + (idx + lHalfV)) 0 else 0) else 0
    let p2 := if tag0 = 2 then (b2_v1, b2_v2) else (xiV, xiV)
    MiniStateOk lib (seqMini (tsqCond2.compile 0) (ifJzMini [] tsqTag2Body)) cfg dataBits witBits
      (tsqSt cfg Mut' dataBits witBits fp s0 vs cs
        bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV j1V j2V q1At q2At
        idx xiV xiV xiV src_0 (Δ0 + 66))
      (tsqSt cfg Mut' dataBits witBits fp s0 vs cs
        bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV j1V j2V q1At q2At
        idx p2.1 p2.2 xiV src_0 (Δ0 + 206))
      76 := by
  intro Δ0 xiV b2_v1 b2_v2 p2
  let St := tsqSt cfg Mut' dataBits witBits fp s0 vs cs
    bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV j1V j2V q1At q2At
  let L3 := St idx xiV xiV xiV src_0 (Δ0 + 66)
  let L4 := St idx p2.1 p2.2 xiV src_0 (Δ0 + 206)
  let T2 := fun s => tag0 ≠ 2 ∧ St idx xiV xiV xiV src_0 (Δ0 + 78) s
  let E2 := fun s => tag0 = 2 ∧ St idx xiV xiV xiV src_0 (Δ0 + 78) s
  have hT2 : MiniStateOk lib [] cfg dataBits witBits T2 L4 68 :=
    miniStateOk_mono (c' := 68)
      (fun s ⟨hne, hout, hlen, hj1, hj2, hq, hf⟩ => by
        have hp2 : p2.1 = xiV ∧ p2.2 = xiV := by
          dsimp only [p2]; rw [if_neg hne]; exact ⟨rfl, rfl⟩
        refine ⟨hout, hlen, hj1, hj2, hq, ?_⟩
        rw [hp2.1, hp2.2]; exact ⟨hf.1, hf.2.1, by have := hf.2.2; omega⟩)
      (fun _ h => h) (by decide) miniStateOk_nil
  have hE2 : MiniStateOk lib tsqTag2Body cfg dataBits witBits E2 L4 68 := by
    let E2a := fun s => tag0 = 2 ∧ St idx 0 xiV xiV src_0 (Δ0 + 90) s
    let E2b := fun s => tag0 = 2 ∧ St idx 0 0 xiV src_0 (Δ0 + 102) s
    let E2Done := fun s =>
      tag0 = 2 ∧ St idx b2_v1 b2_v2 xiV src_0 (Δ0 + 206) s
    have hE2a : MiniStateOk lib
        (seqMini ((MiniExpr.const 0 : MiniExpr 14).compile 0) (setLocalProg 0 10))
        cfg dataBits witBits E2 E2a 6 :=
      miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
        (miniStateOk_setVar (cfg := cfg) (Mut := Mut') (dataBits := dataBits)
          (witBits := witBits) (fp := fp) (K := 14) (s0 := s0) (vs := vs) (cs := cs)
          (i := 10) (e := .const 0) (envOf := readEnv fp 14) (Δ := Δ0 + 78)
          (fun s ⟨_, _, _, _, _, _, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hmc : (MiniExpr.const 0 : MiniExpr 14).memCost ≤ 2 := by decide
            have := hf.2.2; dsimp only [Δ0, tsqStepMem] at this hBudIdx
            exact ⟨hf, h0W, by omega⟩)
          (fun s s' ⟨heq, hout, hlen, hj1, hj2, hq, hf⟩ hf' hfr => by
            have hupd : Function.update
                (tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV idx
                  xiV xiV xiV src_0) 10 0 =
                tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV idx
                  0 xiV xiV src_0 := by funext j; fin_cases j <;> rfl
            rw [miniFrameOk_readEnv_eq hf.1] at hf'
            dsimp only [MiniExpr.eval] at hf'
            rw [hupd] at hf'
            have hmc : (MiniExpr.const 0 : MiniExpr 14).memCost ≤ 2 := by decide
            have hp := hPresOutF hout hlen
              (by have := hf.1.2.1; omega) hj1 hj2 hq (by omega) hfr
            exact ⟨heq, hout, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hf'.1, hf'.2.1,
              by have := hf'.2.2; omega⟩))
    have hE2b : MiniStateOk lib
        (seqMini ((MiniExpr.const 0 : MiniExpr 14).compile 0) (setLocalProg 0 11))
        cfg dataBits witBits E2a E2b 6 :=
      miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
        (miniStateOk_setVar (cfg := cfg) (Mut := Mut') (dataBits := dataBits)
          (witBits := witBits) (fp := fp) (K := 14) (s0 := s0) (vs := vs) (cs := cs)
          (i := 11) (e := .const 0) (envOf := readEnv fp 14) (Δ := Δ0 + 90)
          (fun s ⟨_, _, _, _, _, _, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hmc : (MiniExpr.const 0 : MiniExpr 14).memCost ≤ 2 := by decide
            have := hf.2.2; dsimp only [Δ0, tsqStepMem] at this hBudIdx
            exact ⟨hf, h0W, by omega⟩)
          (fun s s' ⟨heq, hout, hlen, hj1, hj2, hq, hf⟩ hf' hfr => by
            have hupd : Function.update
                (tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV idx
                  0 xiV xiV src_0) 11 0 =
                tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV idx
                  0 0 xiV src_0 := by funext j; fin_cases j <;> rfl
            rw [miniFrameOk_readEnv_eq hf.1] at hf'
            dsimp only [MiniExpr.eval] at hf'
            rw [hupd] at hf'
            have hmc : (MiniExpr.const 0 : MiniExpr 14).memCost ≤ 2 := by decide
            have hp := hPresOutF hout hlen
              (by have := hf.1.2.1; omega) hj1 hj2 hq (by omega) hfr
            exact ⟨heq, hout, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hf'.1, hf'.2.1,
              by have := hf'.2.2; omega⟩))
    have hE2H : MiniStateOk lib
        (seqMini (tsqCond2H.compile 0)
          (ifJzMini []
            (seqMini (seqMini ((MiniExpr.var 12 : MiniExpr 14).compile 0) (setLocalProg 0 10))
              (seqMini (tsqCond2B.compile 0)
                (ifJzMini [] (seqMini (tsqLoadX2.compile 0) (setLocalProg 0 11)))))))
        cfg dataBits witBits E2b E2Done 56 := by
      let TH := fun s => tag0 = 2 ∧ ¬ (idx < lHalfV) ∧ St idx 0 0 xiV src_0 (Δ0 + 120) s
      let EH := fun s => tag0 = 2 ∧ idx < lHalfV ∧ St idx 0 0 xiV src_0 (Δ0 + 120) s
      have hTH : MiniStateOk lib [] cfg dataBits witBits TH E2Done 45 :=
        miniStateOk_mono (c' := 45)
          (fun s ⟨htag, hne, hout, hlen, hj1, hj2, hq, hf⟩ => by
            have hb2 : b2_v1 = 0 ∧ b2_v2 = 0 := by
              dsimp only [b2_v1, b2_v2]; rw [if_neg hne, if_neg hne]; exact ⟨rfl, rfl⟩
            refine ⟨htag, hout, hlen, hj1, hj2, hq, ?_⟩
            rw [hb2.1, hb2.2]; exact ⟨hf.1, hf.2.1, by have := hf.2.2; omega⟩)
          (fun _ h => h) (by decide) miniStateOk_nil
      have hEH : MiniStateOk lib
          (seqMini (seqMini ((MiniExpr.var 12 : MiniExpr 14).compile 0) (setLocalProg 0 10))
            (seqMini (tsqCond2B.compile 0)
              (ifJzMini [] (seqMini (tsqLoadX2.compile 0) (setLocalProg 0 11)))))
          cfg dataBits witBits EH E2Done 45 := by
        let EH1 := fun s =>
          tag0 = 2 ∧ idx < lHalfV ∧ St idx xiV 0 xiV src_0 (Δ0 + 138) s
        have hEH1 : MiniStateOk lib
            (seqMini ((MiniExpr.var 12 : MiniExpr 14).compile 0) (setLocalProg 0 10))
            cfg dataBits witBits EH EH1 9 :=
          miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
            (miniStateOk_setVar (cfg := cfg) (Mut := Mut') (dataBits := dataBits)
              (witBits := witBits) (fp := fp) (K := 14) (s0 := s0) (vs := vs) (cs := cs)
              (i := 10) (e := .var 12) (envOf := readEnv fp 14) (Δ := Δ0 + 120)
              (fun s ⟨_, _, _, _, _, _, _, hf⟩ => by
                rw [miniFrameOk_readEnv_eq hf.1]
                have hmc : (MiniExpr.var 12 : MiniExpr 14).memCost ≤ 8 := by decide
                have := hf.2.2; dsimp only [Δ0, tsqStepMem] at this hBudIdx
                exact ⟨hf, trivial, by omega⟩)
              (fun s s' ⟨htag, hltH, hout, hlen, hj1, hj2, hq, hf⟩ hf' hfr => by
                have hupd : Function.update
                    (tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV idx
                      0 0 xiV src_0) 10 xiV =
                    tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV idx
                      xiV 0 xiV src_0 := by funext j; fin_cases j <;> rfl
                rw [miniFrameOk_readEnv_eq hf.1] at hf'
                dsimp only [MiniExpr.eval, tsqEnv] at hf'
                rw [hupd] at hf'
                have hmc : (MiniExpr.var 12 : MiniExpr 14).memCost ≤ 8 := by decide
                have hp := hPresOutF hout hlen
                  (by have := hf.1.2.1; omega) hj1 hj2 hq (by omega) hfr
                exact ⟨htag, hltH, hout, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hf'.1, hf'.2.1,
                  by have := hf'.2.2; omega⟩))
        have hEH2 : MiniStateOk lib
            (seqMini (tsqCond2B.compile 0)
              (ifJzMini [] (seqMini (tsqLoadX2.compile 0) (setLocalProg 0 11))))
            cfg dataBits witBits EH1 E2Done 36 := by
          let TB := fun s => tag0 = 2 ∧ idx < lHalfV ∧ ¬ (idx + lHalfV < bV) ∧
            St idx xiV 0 xiV src_0 (Δ0 + 166) s
          let EB := fun s => tag0 = 2 ∧ idx < lHalfV ∧ idx + lHalfV < bV ∧
            St idx xiV 0 xiV src_0 (Δ0 + 166) s
          have hTB : MiniStateOk lib [] cfg dataBits witBits TB E2Done 20 :=
            miniStateOk_mono (c' := 20)
              (fun s ⟨htag, h1, h2, hout, hlen, hj1, hj2, hq, hf⟩ => by
                have hb2 : b2_v1 = xiV ∧ b2_v2 = 0 := by simp [b2_v1, b2_v2, h1, h2]
                refine ⟨htag, hout, hlen, hj1, hj2, hq, ?_⟩
                rw [hb2.1, hb2.2]; exact ⟨hf.1, hf.2.1, by have := hf.2.2; omega⟩)
              (fun _ h => h) (by decide) miniStateOk_nil
          have hEB : MiniStateOk lib (seqMini (tsqLoadX2.compile 0) (setLocalProg 0 11))
              cfg dataBits witBits EB E2Done 20 :=
            miniStateOk_mono (fun _ h => h) (fun _ h => h)
              (by have : tsqLoadX2.timeCost ≤ 15 := (by decide); omega)
              (miniStateOk_setVar (cfg := cfg) (Mut := Mut') (dataBits := dataBits)
                (witBits := witBits) (fp := fp) (K := 14) (s0 := s0) (vs := vs)
                (cs := cs) (i := 11) (e := tsqLoadX2) (envOf := readEnv fp 14)
                (Δ := Δ0 + 166)
                (fun s ⟨_, hltH, hltB, _, _, _, _, _, hf⟩ => by
                  rw [miniFrameOk_readEnv_eq hf.1]
                  have hx2 := hx0 (idx + lHalfV) hltB
                  have hm2 := hS0MemEq hx2.1 hx2.2.1 hf
                  have hsumW : idx + lHalfV < 2 ^ cfg.W := by omega
                  have hx2W : xPtr + (idx + lHalfV) < 2 ^ cfg.W := by omega
                  have hmc : tsqLoadX2.memCost ≤ 30 := by decide
                  have := hf.2.2; dsimp only [Δ0, tsqStepMem] at this hBudIdx
                  refine ⟨hf, ⟨⟨by simp [isMiniBinOp], trivial,
                    ⟨by simp [isMiniBinOp], trivial, trivial, hsumW⟩, hx2W⟩,
                    hm2.1, hx2.2.1⟩, by omega⟩)
                (fun s s' ⟨htag, hltH, hltB, hout, hlen, hj1, hj2, hq, hf⟩ hf' hfr => by
                  have hx2 := hx0 (idx + lHalfV) hltB
                  have hm2 := hS0MemEq hx2.1 hx2.2.1 hf
                  have hev : tsqLoadX2.eval cfg witBits s.mem
                      (tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV idx
                        xiV 0 xiV src_0) = orig.mem.getD (xPtr + (idx + lHalfV)) 0 := hm2.2
                  have hupd : Function.update
                      (tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV idx
                        xiV 0 xiV src_0) 11 (orig.mem.getD (xPtr + (idx + lHalfV)) 0) =
                      tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV idx
                        b2_v1 b2_v2 xiV src_0 := by
                    have hb1 : b2_v1 = xiV := if_pos hltH
                    have hb2 : b2_v2 = orig.mem.getD (xPtr + (idx + lHalfV)) 0 := by
                      dsimp only [b2_v2]; rw [if_pos hltH, if_pos hltB]
                    rw [hb1, hb2]; funext j; fin_cases j <;> rfl
                  rw [miniFrameOk_readEnv_eq hf.1, hev, hupd] at hf'
                  have hmc : tsqLoadX2.memCost ≤ 30 := by decide
                  have hp := hPresOutF hout hlen
                    (by have := hf.1.2.1; omega) hj1 hj2 hq (by omega) hfr
                  exact ⟨htag, hout, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hf'.1, hf'.2.1,
                    by have := hf'.2.2; omega⟩))
          intro code_ hxt_
          exact miniStateOk_mono (c' := 36) (fun _ h => h)
            (fun _ h => h) (by have : tsqCond2B.timeCost ≤ 14 := (by decide); omega)
            (t5_ifExpr (lib := lib) (condE := tsqCond2B) (Pre := EH1)
              (ThenPre := TB) (ElsePre := EB) (Post := E2Done)
              (envOf := readEnv fp 14) (vs := vs) (cs := cs)
              (fun s ⟨_, hltH, _, _, _, _, _, hf⟩ => by
                rw [miniFrameOk_readEnv_eq hf.1]
                have hsumW : idx + lHalfV < 2 ^ cfg.W := by
                  rw [hlh] at hltH ⊢; omega
                have hmc : tsqCond2B.memCost ≤ 28 := by decide
                have := hf.2.2; dsimp only [Δ0, tsqStepMem] at this hBudIdx
                exact ⟨hf.1, ⟨by simp [isMiniBinOp], ⟨by simp [isMiniBinOp], trivial,
                  trivial, hsumW⟩, trivial, trivial⟩, by omega⟩)
              (fun s s' ⟨htag, hltH, hout, hlen, hj1, hj2, hq, hf⟩ hfr hml hfs hev0 => by
                rw [miniFrameOk_readEnv_eq hf.1] at hev0 hfs
                have hnge : ¬ (idx + lHalfV < bV) := by
                  change (if idx + lHalfV < bV then 1 else 0) = 0 at hev0
                  intro h; rw [if_pos h] at hev0; omega
                have hp := hPresOut hlen (by omega) hj1 hj2 hq (by omega) hfr
                have hmc : tsqCond2B.memCost ≤ 28 := by decide
                exact ⟨htag, hltH, hnge, hout, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hfs,
                  memFrame_false_to_frameMut hf.2.1 hfr, by have := hf.2.2; omega⟩)
              (fun s s' ⟨htag, hltH, hout, hlen, hj1, hj2, hq, hf⟩ hfr hml hfs hevnz => by
                rw [miniFrameOk_readEnv_eq hf.1] at hevnz hfs
                have hltB : idx + lHalfV < bV := by
                  change (if idx + lHalfV < bV then 1 else 0) ≠ 0 at hevnz
                  by_contra h; exact hevnz (if_neg h)
                have hp := hPresOut hlen (by omega) hj1 hj2 hq (by omega) hfr
                have hmc : tsqCond2B.memCost ≤ 28 := by decide
                exact ⟨htag, hltH, hltB, hout, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hfs,
                  memFrame_false_to_frameMut hf.2.1 hfr, by have := hf.2.2; omega⟩)
              (fun _ _ _ ⟨_, _, _, _, _, _, hf⟩ => by
                have := hf.2.2; dsimp only [Δ0, tsqStepMem] at this hBudIdx
                exact ⟨hf.1.1.hLen, by omega⟩)
              (fun _ p _ ⟨h0, h1, h2, h3, h4, h5, hf⟩ =>
                ⟨h0, h1, h2, h3, h4, h5, frameInv_with_pc p hf⟩)
              (fun _ p _ ⟨h0, h1, h2, h3, h4, h5, h6, h7, hf⟩ =>
                ⟨h0, h1, h2, h3, h4, h5, h6, h7, frameInv_with_pc p hf⟩)
              (fun _ p _ ⟨h0, h1, h2, h3, h4, h5, h6, h7, hf⟩ =>
                ⟨h0, h1, h2, h3, h4, h5, h6, h7, frameInv_with_pc p hf⟩)
              hTB hEB) hxt_
        intro code_ hxt_
        exact miniStateOk_mono (c' := 45) (fun _ h => h) (fun _ h => h) (by decide)
          (miniStateOk_seq hEH1 hEH2) hxt_
      intro code_ hxt_
      exact miniStateOk_mono (c' := 56) (fun _ h => h)
        (fun _ h => h) (by have : tsqCond2H.timeCost ≤ 9 := (by decide); omega)
        (t5_ifExpr (lib := lib) (condE := tsqCond2H) (Pre := E2b)
          (ThenPre := TH) (ElsePre := EH) (Post := E2Done)
          (envOf := readEnv fp 14) (vs := vs) (cs := cs)
          (fun s ⟨_, _, _, _, _, _, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hmc : tsqCond2H.memCost ≤ 18 := by decide
            have := hf.2.2; dsimp only [Δ0, tsqStepMem] at this hBudIdx
            exact ⟨hf.1, ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩, by omega⟩)
          (fun s s' ⟨htag, hout, hlen, hj1, hj2, hq, hf⟩ hfr hml hfs hev0 => by
            rw [miniFrameOk_readEnv_eq hf.1] at hev0 hfs
            have hnge : ¬ (idx < lHalfV) := by
              change (if idx < lHalfV then 1 else 0) = 0 at hev0
              intro h; rw [if_pos h] at hev0; omega
            have hp := hPresOut hlen (by omega) hj1 hj2 hq (by omega) hfr
            have hmc : tsqCond2H.memCost ≤ 18 := by decide
            exact ⟨htag, hnge, hout, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hfs,
              memFrame_false_to_frameMut hf.2.1 hfr, by have := hf.2.2; omega⟩)
          (fun s s' ⟨htag, hout, hlen, hj1, hj2, hq, hf⟩ hfr hml hfs hevnz => by
            rw [miniFrameOk_readEnv_eq hf.1] at hevnz hfs
            have hltH : idx < lHalfV := by
              change (if idx < lHalfV then 1 else 0) ≠ 0 at hevnz
              by_contra h; exact hevnz (if_neg h)
            have hp := hPresOut hlen (by omega) hj1 hj2 hq (by omega) hfr
            have hmc : tsqCond2H.memCost ≤ 18 := by decide
            exact ⟨htag, hltH, hout, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hfs,
              memFrame_false_to_frameMut hf.2.1 hfr, by have := hf.2.2; omega⟩)
          (fun _ _ _ ⟨_, _, _, _, _, _, hf⟩ => by
            have := hf.2.2; dsimp only [Δ0, tsqStepMem] at this hBudIdx
            exact ⟨hf.1.1.hLen, by omega⟩)
          (fun _ p _ ⟨h0, h1, h2, h3, h4, h5, hf⟩ =>
            ⟨h0, h1, h2, h3, h4, h5, frameInv_with_pc p hf⟩)
          (fun _ p _ ⟨h0, h1, h2, h3, h4, h5, h6, hf⟩ =>
            ⟨h0, h1, h2, h3, h4, h5, h6, frameInv_with_pc p hf⟩)
          (fun _ p _ ⟨h0, h1, h2, h3, h4, h5, h6, hf⟩ =>
            ⟨h0, h1, h2, h3, h4, h5, h6, frameInv_with_pc p hf⟩)
          hTH hEH) hxt_
    intro code_ hxt_
    exact miniStateOk_mono (P := E2) (Q := E2Done) (Q' := L4) (c' := 68) (fun _ h => h)
      (fun s ⟨htag, hout, hlen, hj1, hj2, hq, hf⟩ => by
        have hp2 : p2.1 = b2_v1 ∧ p2.2 = b2_v2 := by
          dsimp only [p2]; rw [if_pos htag]; exact ⟨rfl, rfl⟩
        refine ⟨hout, hlen, hj1, hj2, hq, ?_⟩
        rw [hp2.1, hp2.2]; exact hf)
      le_rfl (miniStateOk_seq hE2a (miniStateOk_seq hE2b hE2H)) hxt_
  intro code_ hxt_
  exact miniStateOk_mono (c' := 76) (fun _ h => h)
    (fun _ h => h) (by have : tsqCond2.timeCost ≤ 6 := (by decide); omega)
    (t5_ifExpr (lib := lib) (condE := tsqCond2) (Pre := L3)
      (ThenPre := T2) (ElsePre := E2) (Post := L4)
      (envOf := readEnv fp 14) (vs := vs) (cs := cs)
      (fun s ⟨_, _, _, _, _, hf⟩ => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have hmc : tsqCond2.memCost ≤ 12 := by decide
        have := hf.2.2; dsimp only [Δ0, tsqStepMem] at this hBudIdx
        exact ⟨hf.1, ⟨by simp [isMiniBinOp], trivial, h2W, trivial⟩, by omega⟩)
      (fun s s' ⟨hout, hlen, hj1, hj2, hq, hf⟩ hfr hml hfs hev0 => by
        rw [miniFrameOk_readEnv_eq hf.1] at hev0 hfs
        have hne : tag0 ≠ 2 := by
          change (if tag0 = 2 then 1 else 0) = 0 at hev0
          intro h; rw [if_pos h] at hev0; omega
        have hp := hPresOut hlen (by omega) hj1 hj2 hq (by omega) hfr
        have hmc : tsqCond2.memCost ≤ 12 := by decide
        exact ⟨hne, hout, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hfs,
          memFrame_false_to_frameMut hf.2.1 hfr, by have := hf.2.2; omega⟩)
      (fun s s' ⟨hout, hlen, hj1, hj2, hq, hf⟩ hfr hml hfs hevnz => by
        rw [miniFrameOk_readEnv_eq hf.1] at hevnz hfs
        have heq : tag0 = 2 := by
          change (if tag0 = 2 then 1 else 0) ≠ 0 at hevnz
          by_contra h; exact hevnz (if_neg h)
        have hp := hPresOut hlen (by omega) hj1 hj2 hq (by omega) hfr
        have hmc : tsqCond2.memCost ≤ 12 := by decide
        exact ⟨heq, hout, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hfs,
          memFrame_false_to_frameMut hf.2.1 hfr, by have := hf.2.2; omega⟩)
      (fun _ _ _ ⟨_, _, _, _, _, hf⟩ => by
        have := hf.2.2; dsimp only [Δ0, tsqStepMem] at this hBudIdx
        exact ⟨hf.1.1.hLen, by omega⟩)
      (fun _ p _ ⟨h0, h1, h2, h3, h4, hf⟩ => ⟨h0, h1, h2, h3, h4, frameInv_with_pc p hf⟩)
      (fun _ p _ ⟨ht, h0, h1, h2, h3, h4, hf⟩ =>
        ⟨ht, h0, h1, h2, h3, h4, frameInv_with_pc p hf⟩)
      (fun _ p _ ⟨ht, h0, h1, h2, h3, h4, hf⟩ =>
        ⟨ht, h0, h1, h2, h3, h4, frameInv_with_pc p hf⟩)
      hT2 hE2) hxt_
private theorem t5StageQueries_loopIter {lib : List MiniInstr} {cfg : MiniCfg}
    {Mut' : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp : ℕ} {orig s0 : MiniState}
    {vs cs : List ℕ} {bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV j1V j2V : ℕ}
    {op : T5StageOp} {q1At q2At : ℕ → ℕ}
    (hfpMin : cfg.minAddr ≤ fp) (hfpS0 : fp + 14 ≤ s0.mem.length)
    (h0W : 0 < 2 ^ cfg.W) (h1W : 1 < 2 ^ cfg.W) (h2W : 2 < 2 ^ cfg.W) (h3W : 3 < 2 ^ cfg.W)
    (h4W : 4 < 2 ^ cfg.W) (h5W : 5 < 2 ^ cfg.W) (h6W : 6 < 2 ^ cfg.W)
    (hbW : 2 + 2 * bV < 2 ^ cfg.W) (hxW : xPtr + bV < 2 ^ cfg.W)
    (hmmBud : s0.mem.length + tsqBodyMem bV ≤ cfg.maxMem)
    (hop0 : T5OpMemOk cfg orig.mem opPtr op)
    (hx0 : ∀ j, j < bV →
      xPtr + j < orig.mem.length ∧ xPtr + j ≠ cfg.M ∧ orig.mem.getD (xPtr + j) 0 < 2 ^ cfg.W)
    (ht0 : tag0 = orig.mem.getD opPtr 0) (_hf1_ : f1_0 = orig.mem.getD (opPtr + 1) 0)
    (hf2_ : f2_0 = orig.mem.getD (opPtr + 2) 0) (hf3_ : f3_0 = orig.mem.getD (opPtr + 3) 0)
    (hlh : lHalfV = bV / 2)
    (hS0MemEq : ∀ {env : Fin 14 → ℕ} {Δ s a}, a < orig.mem.length → a ≠ cfg.M →
      FrameInv cfg Mut' dataBits witBits fp 14 s0 env vs cs Δ s →
      a < s.mem.length ∧ s.mem.getD a 0 = orig.mem.getD a 0)
    (hMutOut : ∀ j, j < bV →
      Mut' (outPtr + (2 + j)) ∧ Mut' (outPtr + (2 + bV + j)))
    (hqAtEq : ∀ j (hj : j < bV),
      let xFn : Fin bV → ℕ := fun i => orig.mem.getD (xPtr + i.1) 0
      let resQ := t5StageQueries bV op xFn
      q1At j = resQ.1.2 ⟨j, hj⟩ ∧ q2At j = resQ.2.2 ⟨j, hj⟩)
    (hqAtW : ∀ j, j < bV → q1At j < 2 ^ cfg.W ∧ q2At j < 2 ^ cfg.W)
    (hPresOut : ∀ {s s' : MiniState} {i : ℕ},
      outPtr + 2 + 2 * bV < s.mem.length → cfg.minAddr ≤ outPtr →
      s.mem.getD outPtr 0 = j1V → s.mem.getD (outPtr + 1) 0 = j2V →
      (∀ j, j < i →
        s.mem.getD (outPtr + 2 + j) 0 = q1At j ∧
        s.mem.getD (outPtr + 2 + bV + j) 0 = q2At j) →
      i ≤ bV → MemFrame cfg.M (fun _ => False) s s' →
      outPtr + 2 + 2 * bV < s'.mem.length ∧
      s'.mem.getD outPtr 0 = j1V ∧ s'.mem.getD (outPtr + 1) 0 = j2V ∧
      (∀ j, j < i →
        s'.mem.getD (outPtr + 2 + j) 0 = q1At j ∧
        s'.mem.getD (outPtr + 2 + bV + j) 0 = q2At j))
    (hPresOutF : ∀ {s s' : MiniState} {i : ℕ},
      s0.mem.length ≤ outPtr → outPtr + 2 + 2 * bV < s.mem.length → cfg.minAddr ≤ outPtr →
      s.mem.getD outPtr 0 = j1V → s.mem.getD (outPtr + 1) 0 = j2V →
      (∀ j, j < i →
        s.mem.getD (outPtr + 2 + j) 0 = q1At j ∧
        s.mem.getD (outPtr + 2 + bV + j) 0 = q2At j) →
      i ≤ bV → MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 14) s s' →
      outPtr + 2 + 2 * bV < s'.mem.length ∧
      s'.mem.getD outPtr 0 = j1V ∧ s'.mem.getD (outPtr + 1) 0 = j2V ∧
      (∀ j, j < i →
        s'.mem.getD (outPtr + 2 + j) 0 = q1At j ∧
        s'.mem.getD (outPtr + 2 + bV + j) 0 = q2At j))
    (idx v1_0 v2_0 xi_0 src_0 : ℕ) (hidx : idx < bV) :
    let St := tsqSt cfg Mut' dataBits witBits fp s0 vs cs
      bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV j1V j2V q1At q2At
    MiniStateOk lib tsqLoopStep cfg dataBits witBits
      (St idx v1_0 v2_0 xi_0 src_0 (2 + 2 * bV + 316 + idx * tsqStepMem + 18))
      (fun s =>
        (∃ i v1 v2 xi src, i ≤ bV ∧ St i v1 v2 xi src (2 + 2 * bV + 316 + i * tsqStepMem) s) ∧
        bV - readEnv fp 14 s 9 < bV - idx)
      tsqStepTime := by
  intro St
  let xFn : Fin bV → ℕ := fun i => orig.mem.getD (xPtr + i.1) 0
  let resQ := t5StageQueries bV op xFn
  let LoopInv : MiniState → Prop := fun s =>
    ∃ i v1 v2 xi src, i ≤ bV ∧ St i v1 v2 xi src (2 + 2 * bV + 316 + i * tsqStepMem) s
  let LoopVar : MiniState → ℕ := fun s => bV - readEnv fp 14 s 9
  let Δ0 := 2 + 2 * bV + 316 + idx * tsqStepMem + 18
  have hBudIdx : s0.mem.length + (2 + 2 * bV + 350 + (idx + 1) * tsqStepMem) ≤ cfg.maxMem := by
    have hmm := hmmBud; dsimp only [tsqBodyMem] at hmm
    have hM : (idx + 1) * tsqStepMem ≤ (bV + 1) * tsqStepMem :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hBudIdxExp : (idx + 1) * tsqStepMem = idx * tsqStepMem + tsqStepMem := by
    rw [Nat.succ_mul]
  have hxI := hx0 idx hidx
  let xiV := orig.mem.getD (xPtr + idx) 0
  have hxiW : xiV < 2 ^ cfg.W := hxI.2.2
  let b2_v1 := if idx < lHalfV then xiV else 0
  let b2_v2 := if idx < lHalfV then
    (if idx + lHalfV < bV then orig.mem.getD (xPtr + (idx + lHalfV)) 0 else 0) else 0
  let b3_cond := idx = f2_0 ∨ (f3_0 ≤ idx ∧ idx - f3_0 = f2_0)
  let src4 := if idx < f3_0 then orig.mem.getD (f2_0 + idx) 0 else idx
  let b4_v1 := if src4 < bV then orig.mem.getD (xPtr + src4) 0 else 0
  let p2 := if tag0 = 2 then (b2_v1, b2_v2) else (xiV, xiV)
  let p3 := if tag0 = 3 ∧ b3_cond then (0, 1) else p2
  let p4 : ℕ × ℕ × ℕ := if tag0 = 4 then (b4_v1, p3.2, src4) else (p3.1, p3.2, src_0)
  let p5 := if tag0 = 5 ∧ idx = f2_0 then (f3_0, p4.2.1) else (p4.1, p4.2.1)
  let p6 := if tag0 = 6 ∧ idx = f2_0 then (0, 1) else p5
  have hp6Eq : p6.1 = q1At idx ∧ p6.2 = q2At idx := by
    rw [(hqAtEq idx hidx).1, (hqAtEq idx hidx).2]
    have hopM := hop0.2.2.2
    cases op with
    | constBool _ =>
      rcases hopM with ⟨h0, _, _, _⟩
      have htg : tag0 = 0 := ht0.trans h0
      dsimp only [p6, p5, p4, p3, p2, t5StageQueries]
      simp [htg, xiV]
    | inputVar _ =>
      rcases hopM with ⟨h0, _, _, _⟩
      have htg : tag0 = 1 := ht0.trans h0
      dsimp only [p6, p5, p4, p3, p2, t5StageQueries]
      simp [htg, xiV]
    | bivar _ _ _ _ _ _ =>
      rcases hopM with ⟨h0, _, _, _⟩
      have htg : tag0 = 2 := ht0.trans h0
      dsimp only [p6, p5, p4, p3, p2, b2_v1, b2_v2, t5StageQueries]
      simp only [htg, hlh, ↓reduceIte, show (2 : ℕ) = 3 ↔ False by decide,
        show (2 : ℕ) = 4 ↔ False by decide, show (2 : ℕ) = 5 ↔ False by decide,
        show (2 : ℕ) = 6 ↔ False by decide, false_and]
      split_ifs <;> simp [xiV]
    | coordFold _ i lH =>
      rcases hopM with ⟨h0, _, h2, h3⟩
      have htg : tag0 = 3 := ht0.trans h0
      have hf2 : f2_0 = i := hf2_.trans h2
      have hf3 : f3_0 = lH := hf3_.trans h3
      dsimp only [p6, p5, p4, p3, p2, b3_cond, t5StageQueries]
      have hCiff : (idx = i ∨ (lH ≤ idx ∧ idx - lH = i)) ↔ (idx = i ∨ idx = lH + i) :=
        by omega
      simp only [htg, hf2, hf3, show (3 : ℕ) = 2 ↔ False by decide,
        show (3 : ℕ) = 4 ↔ False by decide, show (3 : ℕ) = 5 ↔ False by decide,
        show (3 : ℕ) = 6 ↔ False by decide, true_and, false_and, ↓reduceIte, hCiff]
      split_ifs <;> simp [xiV]
    | rebind _ mapIdx =>
      rcases hopM with ⟨h0, _, h3, _, _, hmap⟩
      have htg : tag0 = 4 := ht0.trans h0
      have hf3 : f3_0 = mapIdx.length := hf3_.trans h3
      dsimp only [p6, p5, p4, p3, p2, b4_v1, src4, t5StageQueries]
      simp only [htg, hf3, show (4 : ℕ) = 2 ↔ False by decide,
        show (4 : ℕ) = 3 ↔ False by decide, show (4 : ℕ) = 5 ↔ False by decide,
        show (4 : ℕ) = 6 ↔ False by decide, ↓reduceIte, false_and]
      have hsrcEq : (if idx < mapIdx.length then orig.mem.getD (f2_0 + idx) 0 else idx) =
          mapIdx.getD idx idx := by
        split_ifs with hlt
        · rw [hf2_, (hmap idx hlt).2.2.1]
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hlt]
          rfl
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
          rfl
      rw [hsrcEq]; split_ifs <;> simp [xiV]
    | project _ varIdx val =>
      rcases hopM with ⟨h0, _, h2, h3⟩
      have htg : tag0 = 5 := ht0.trans h0
      have hf2 : f2_0 = varIdx := hf2_.trans h2
      have hf3 : f3_0 = if val then 1 else 0 := hf3_.trans h3
      dsimp only [p6, p5, p4, p3, p2, t5StageQueries]
      simp only [htg, hf2, hf3, show (5 : ℕ) = 2 ↔ False by decide,
        show (5 : ℕ) = 3 ↔ False by decide, show (5 : ℕ) = 4 ↔ False by decide,
        show (5 : ℕ) = 6 ↔ False by decide, ↓reduceIte, true_and, false_and]
      split_ifs <;> simp [xiV]
    | xorElim _ varIdx =>
      rcases hopM with ⟨h0, _, h2, _⟩
      have htg : tag0 = 6 := ht0.trans h0
      have hf2 : f2_0 = varIdx := hf2_.trans h2
      dsimp only [p6, p5, p4, p3, p2, t5StageQueries]
      simp only [htg, hf2, show (6 : ℕ) = 2 ↔ False by decide,
        show (6 : ℕ) = 3 ↔ False by decide, show (6 : ℕ) = 4 ↔ False by decide,
        show (6 : ℕ) = 5 ↔ False by decide, ↓reduceIte, true_and, false_and]
      split_ifs <;> simp [xiV]
  have hp6W : p6.1 < 2 ^ cfg.W ∧ p6.2 < 2 ^ cfg.W := by
    rw [hp6Eq.1, hp6Eq.2]; exact hqAtW idx hidx
  let L1 := St idx v1_0 v2_0 xiV src_0 (Δ0 + 30)
  let L2 := St idx xiV v2_0 xiV src_0 (Δ0 + 48)
  let L3 := St idx xiV xiV xiV src_0 (Δ0 + 66)
  let L4 := St idx p2.1 p2.2 xiV src_0 (Δ0 + 206)
  let L5 := St idx p3.1 p3.2 xiV src_0 (Δ0 + 318)
  let L6 := St idx p4.1 p4.2.1 xiV p4.2.2 (Δ0 + 444)
  let L7 := St idx p5.1 p5.2 xiV p4.2.2 (Δ0 + 494)
  let L8 := St idx p6.1 p6.2 xiV p4.2.2 (Δ0 + 550)
  have hLdXi : MiniStateOk lib (seqMini (tsqLoadXi.compile 0) (setLocalProg 0 12))
      cfg dataBits witBits (St idx v1_0 v2_0 xi_0 src_0 Δ0) L1 15 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h)
      (by have : tsqLoadXi.timeCost ≤ 10 := (by decide); omega)
      (miniStateOk_setVar (cfg := cfg) (Mut := Mut') (dataBits := dataBits)
        (witBits := witBits) (fp := fp) (K := 14) (s0 := s0) (vs := vs) (cs := cs)
        (i := 12) (e := tsqLoadXi) (envOf := readEnv fp 14) (Δ := Δ0)
        (fun s ⟨_, _, _, _, _, hf⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hmX := hS0MemEq hxI.1 hxI.2.1 hf
          have hxIW : xPtr + idx < 2 ^ cfg.W := by omega
          have hmc : tsqLoadXi.memCost ≤ 20 := by decide
          have := hf.2.2; dsimp only [Δ0, tsqStepMem] at this hBudIdx hBudIdxExp
          exact ⟨hf, ⟨⟨by simp [isMiniBinOp], trivial, trivial, hxIW⟩,
            hmX.1, hxI.2.1⟩, by omega⟩)
        (fun s s' ⟨hout, hlen, hj1, hj2, hq, hf⟩ hf' hfr => by
          have hmX := hS0MemEq hxI.1 hxI.2.1 hf
          have hev : tsqLoadXi.eval cfg witBits s.mem
              (tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV idx
                v1_0 v2_0 xi_0 src_0) = xiV := hmX.2
          have hupd : Function.update
              (tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV idx
                v1_0 v2_0 xi_0 src_0) 12 xiV =
              tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV idx
                v1_0 v2_0 xiV src_0 := by funext j; fin_cases j <;> rfl
          rw [miniFrameOk_readEnv_eq hf.1, hev, hupd] at hf'
          have hmc : tsqLoadXi.memCost ≤ 20 := by decide
          have hp := hPresOutF hout hlen (by have := hf.1.2.1; omega) hj1 hj2 hq (by omega) hfr
          exact ⟨hout, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hf'.1, hf'.2.1,
            by have := hf'.2.2; omega⟩))
  have hD10 : MiniStateOk lib
      (seqMini ((MiniExpr.var 12 : MiniExpr 14).compile 0) (setLocalProg 0 10))
      cfg dataBits witBits L1 L2 9 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (miniStateOk_setVar (cfg := cfg) (Mut := Mut') (dataBits := dataBits)
        (witBits := witBits) (fp := fp) (K := 14) (s0 := s0) (vs := vs) (cs := cs)
        (i := 10) (e := .var 12) (envOf := readEnv fp 14) (Δ := Δ0 + 30)
        (fun s ⟨_, _, _, _, _, hf⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hmc : (MiniExpr.var 12 : MiniExpr 14).memCost ≤ 8 := by decide
          have := hf.2.2; dsimp only [Δ0, tsqStepMem] at this hBudIdx hBudIdxExp
          exact ⟨hf, trivial, by omega⟩)
        (fun s s' ⟨hout, hlen, hj1, hj2, hq, hf⟩ hf' hfr => by
          have hupd : Function.update
              (tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV idx
                v1_0 v2_0 xiV src_0) 10 xiV =
              tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV idx
                xiV v2_0 xiV src_0 := by funext j; fin_cases j <;> rfl
          rw [miniFrameOk_readEnv_eq hf.1] at hf'
          dsimp only [MiniExpr.eval, tsqEnv] at hf'
          rw [hupd] at hf'
          have hmc : (MiniExpr.var 12 : MiniExpr 14).memCost ≤ 8 := by decide
          have hp := hPresOutF hout hlen (by have := hf.1.2.1; omega) hj1 hj2 hq (by omega) hfr
          exact ⟨hout, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hf'.1, hf'.2.1,
            by have := hf'.2.2; omega⟩))
  have hD11 : MiniStateOk lib
      (seqMini ((MiniExpr.var 12 : MiniExpr 14).compile 0) (setLocalProg 0 11))
      cfg dataBits witBits L2 L3 9 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (miniStateOk_setVar (cfg := cfg) (Mut := Mut') (dataBits := dataBits)
        (witBits := witBits) (fp := fp) (K := 14) (s0 := s0) (vs := vs) (cs := cs)
        (i := 11) (e := .var 12) (envOf := readEnv fp 14) (Δ := Δ0 + 48)
        (fun s ⟨_, _, _, _, _, hf⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hmc : (MiniExpr.var 12 : MiniExpr 14).memCost ≤ 8 := by decide
          have := hf.2.2; dsimp only [Δ0, tsqStepMem] at this hBudIdx hBudIdxExp
          exact ⟨hf, trivial, by omega⟩)
        (fun s s' ⟨hout, hlen, hj1, hj2, hq, hf⟩ hf' hfr => by
          have hupd : Function.update
              (tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV idx
                xiV v2_0 xiV src_0) 11 xiV =
              tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV idx
                xiV xiV xiV src_0 := by funext j; fin_cases j <;> rfl
          rw [miniFrameOk_readEnv_eq hf.1] at hf'
          dsimp only [MiniExpr.eval, tsqEnv] at hf'
          rw [hupd] at hf'
          have hmc : (MiniExpr.var 12 : MiniExpr 14).memCost ≤ 8 := by decide
          have hp := hPresOutF hout hlen (by have := hf.1.2.1; omega) hj1 hj2 hq (by omega) hfr
          exact ⟨hout, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hf'.1, hf'.2.1,
            by have := hf'.2.2; omega⟩))
  have hB2 : MiniStateOk lib (seqMini (tsqCond2.compile 0) (ifJzMini [] tsqTag2Body))
      cfg dataBits witBits L3 L4 76 :=
    t5StageQueries_tag2 hfpMin hfpS0 h0W h2W hbW hxW hx0 hS0MemEq hPresOut hPresOutF
      hidx hlh hBudIdx hBudIdxExp
  have hB3 : MiniStateOk lib (seqMini (tsqCond3.compile 0) (ifJzMini [] tsqSet01))
      cfg dataBits witBits L4 L5 58 := by
    let T3 := fun s => ¬ (tag0 = 3 ∧ b3_cond) ∧ St idx p2.1 p2.2 xiV src_0 (Δ0 + 294) s
    let E3 := fun s => tag0 = 3 ∧ b3_cond ∧ St idx p2.1 p2.2 xiV src_0 (Δ0 + 294) s
    have hT3 : MiniStateOk lib [] cfg dataBits witBits T3 L5 12 :=
      miniStateOk_mono (c' := 12)
        (fun s ⟨hne, hout, hlen, hj1, hj2, hq, hf⟩ => by
          have hp3 : p3.1 = p2.1 ∧ p3.2 = p2.2 := by
            dsimp only [p3]; rw [if_neg hne]; exact ⟨rfl, rfl⟩
          refine ⟨hout, hlen, hj1, hj2, hq, ?_⟩
          rw [hp3.1, hp3.2]
          exact ⟨hf.1, hf.2.1, le_trans hf.2.2 (Nat.add_le_add_left (by omega) _)⟩)
        (fun _ h => h) (by decide) miniStateOk_nil
    have hE3 : MiniStateOk lib tsqSet01 cfg dataBits witBits E3 L5 12 := by
      let E3a := fun s =>
        tag0 = 3 ∧ b3_cond ∧ St idx 0 p2.2 xiV src_0 (Δ0 + 306) s
      have hE3a : MiniStateOk lib
          (seqMini ((MiniExpr.const 0 : MiniExpr 14).compile 0) (setLocalProg 0 10))
          cfg dataBits witBits E3 E3a 6 :=
        miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
          (miniStateOk_setVar (cfg := cfg) (Mut := Mut') (dataBits := dataBits)
            (witBits := witBits) (fp := fp) (K := 14) (s0 := s0) (vs := vs) (cs := cs)
            (i := 10) (e := .const 0) (envOf := readEnv fp 14) (Δ := Δ0 + 294)
            (fun s ⟨_, _, _, _, _, _, _, hf⟩ => by
              rw [miniFrameOk_readEnv_eq hf.1]
              have hmc : (MiniExpr.const 0 : MiniExpr 14).memCost ≤ 2 := by decide
              have := hf.2.2; dsimp only [Δ0, tsqStepMem] at this hBudIdx hBudIdxExp
              exact ⟨hf, h0W, by omega⟩)
            (fun s s' ⟨ht, hc3, hout, hlen, hj1, hj2, hq, hf⟩ hf' hfr => by
              have hupd : Function.update
                  (tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV idx
                    p2.1 p2.2 xiV src_0) 10 0 =
                  tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV idx
                    0 p2.2 xiV src_0 := by funext j; fin_cases j <;> rfl
              rw [miniFrameOk_readEnv_eq hf.1] at hf'
              dsimp only [MiniExpr.eval] at hf'
              rw [hupd] at hf'
              have hmc : (MiniExpr.const 0 : MiniExpr 14).memCost ≤ 2 := by decide
              have hp := hPresOutF hout hlen
                (by have := hf.1.2.1; omega) hj1 hj2 hq (by omega) hfr
              exact ⟨ht, hc3, hout, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hf'.1, hf'.2.1,
                by have := hf'.2.2; omega⟩))
      have hE3b : MiniStateOk lib
          (seqMini ((MiniExpr.const 1 : MiniExpr 14).compile 0) (setLocalProg 0 11))
          cfg dataBits witBits E3a L5 6 :=
        miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
          (miniStateOk_setVar (cfg := cfg) (Mut := Mut') (dataBits := dataBits)
            (witBits := witBits) (fp := fp) (K := 14) (s0 := s0) (vs := vs) (cs := cs)
            (i := 11) (e := .const 1) (envOf := readEnv fp 14) (Δ := Δ0 + 306)
            (fun s ⟨_, _, _, _, _, _, _, hf⟩ => by
              rw [miniFrameOk_readEnv_eq hf.1]
              have hmc : (MiniExpr.const 1 : MiniExpr 14).memCost ≤ 2 := by decide
              have := hf.2.2; dsimp only [Δ0, tsqStepMem] at this hBudIdx hBudIdxExp
              exact ⟨hf, h1W, by omega⟩)
            (fun s s' ⟨ht, hc3, hout, hlen, hj1, hj2, hq, hf⟩ hf' hfr => by
              have hupd : Function.update
                  (tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV idx
                    0 p2.2 xiV src_0) 11 1 =
                  tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV idx
                    p3.1 p3.2 xiV src_0 := by
                have hp3 : p3 = (0, 1) := if_pos ⟨ht, hc3⟩
                rw [hp3]; funext j; fin_cases j <;> rfl
              rw [miniFrameOk_readEnv_eq hf.1] at hf'
              dsimp only [MiniExpr.eval] at hf'
              rw [hupd] at hf'
              have hmc : (MiniExpr.const 1 : MiniExpr 14).memCost ≤ 2 := by decide
              have hp := hPresOutF hout hlen
                (by have := hf.1.2.1; omega) hj1 hj2 hq (by omega) hfr
              exact ⟨hout, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hf'.1, hf'.2.1,
                by have := hf'.2.2; omega⟩))
      dsimp only [tsqSet01]
      intro code_ hxt_
      exact miniStateOk_mono (c' := 12) (fun _ h => h) (fun _ h => h) (by decide)
        (miniStateOk_seq hE3a hE3b) hxt_
    intro code_ hxt_
    have hev3 : ∀ (s : MiniState) v1 v2 xi src,
        tsqCond3.eval cfg witBits s.mem
          (tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV idx v1 v2 xi src) =
          if tag0 = 3 ∧ b3_cond then 1 else 0 := fun s v1 v2 xi src => by
      dsimp only [tsqCond3, MiniExpr.eval, miniBinEval, tsqEnv]
      have hEq : (if tag0 = 3 ∧ b3_cond then 1 else 0) =
          if tag0 = 3 ∧ (idx = f2_0 ∨ (¬ idx < f3_0 ∧ idx - f3_0 = f2_0)) then 1 else 0 := by
        dsimp only [b3_cond]; split_ifs <;> omega
      rw [hEq]
      by_cases h0 : tag0 = 3 <;> by_cases h1 : idx = f2_0 <;>
        by_cases h2 : idx < f3_0 <;> by_cases h3 : idx - f3_0 = f2_0 <;>
        simp [h0, h1, h2, h3]
    have hB3Raw : MiniStateOk lib (seqMini (tsqCond3.compile 0) (ifJzMini [] tsqSet01))
        cfg dataBits witBits L4 L5 (tsqCond3.timeCost + max 12 12 + 2) :=
      t5_ifExpr (lib := lib) (condE := tsqCond3) (Pre := L4)
      (ThenPre := T3) (ElsePre := E3) (Post := L5)
      (envOf := readEnv fp 14) (vs := vs) (cs := cs)
      (fun s ⟨_, _, _, _, _, hf⟩ => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have hmc : tsqCond3.memCost ≤ 88 := by decide
        have := hf.2.2; dsimp only [Δ0, tsqStepMem] at this hBudIdx hBudIdxExp
        exact ⟨hf.1,
          by simp [tsqCond3, MiniExpr.safe, isMiniBinOp, MiniBinSafe, h1W, h3W],
          by omega⟩)
      (fun s s' ⟨hout, hlen, hj1, hj2, hq, hf⟩ hfr hml hfs hev0 => by
        rw [miniFrameOk_readEnv_eq hf.1, hev3] at hev0
        rw [miniFrameOk_readEnv_eq hf.1] at hfs
        have hne : ¬ (tag0 = 3 ∧ b3_cond) := by
          intro h; rw [if_pos h] at hev0; omega
        have hp := hPresOut hlen (by omega) hj1 hj2 hq (by omega) hfr
        have hmc : tsqCond3.memCost ≤ 88 := by decide
        exact ⟨hne, hout, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hfs,
          memFrame_false_to_frameMut hf.2.1 hfr, by have := hf.2.2; omega⟩)
      (fun s s' ⟨hout, hlen, hj1, hj2, hq, hf⟩ hfr hml hfs hevnz => by
        rw [miniFrameOk_readEnv_eq hf.1, hev3] at hevnz
        rw [miniFrameOk_readEnv_eq hf.1] at hfs
        have heq : tag0 = 3 ∧ b3_cond := by
          by_contra h; rw [if_neg h] at hevnz; exact hevnz rfl
        have hp := hPresOut hlen (by omega) hj1 hj2 hq (by omega) hfr
        have hmc : tsqCond3.memCost ≤ 88 := by decide
        exact ⟨heq.1, heq.2, hout, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hfs,
          memFrame_false_to_frameMut hf.2.1 hfr, by have := hf.2.2; omega⟩)
      (fun _ _ _ ⟨_, _, _, _, _, hf⟩ => by
        have := hf.2.2; dsimp only [Δ0, tsqStepMem] at this hBudIdx hBudIdxExp
        exact ⟨hf.1.1.hLen, by omega⟩)
      (fun _ p _ ⟨h0, h1, h2, h3, h4, hf⟩ => ⟨h0, h1, h2, h3, h4, frameInv_with_pc p hf⟩)
      (fun _ p _ ⟨hn, h0, h1, h2, h3, h4, hf⟩ =>
        ⟨hn, h0, h1, h2, h3, h4, frameInv_with_pc p hf⟩)
      (fun _ p _ ⟨ht, hc, h0, h1, h2, h3, h4, hf⟩ =>
        ⟨ht, hc, h0, h1, h2, h3, h4, frameInv_with_pc p hf⟩)
      hT3 hE3
    intro off_ ms_ b_ rem_ hc_ hrel_ hlen_ hpc_ hp_ hcont_
    exact miniStateOk_mono (P := L4) (Q := L5) (c' := 58) (fun _ h => h)
      (fun _ h => h) (by have : tsqCond3.timeCost ≤ 44 := (by decide); omega)
      hB3Raw hxt_ hc_ hrel_ hlen_ hpc_ hp_ hcont_
  have hB4 : MiniStateOk lib (seqMini (tsqCond4.compile 0) (ifJzMini [] tsqTag4Body))
      cfg dataBits witBits L5 L6 69 := by
    let T4 := fun s => tag0 ≠ 4 ∧ St idx p3.1 p3.2 xiV src_0 (Δ0 + 330) s
    let E4 := fun s => tag0 = 4 ∧ St idx p3.1 p3.2 xiV src_0 (Δ0 + 330) s
    have hT4 : MiniStateOk lib [] cfg dataBits witBits T4 L6 61 :=
      miniStateOk_mono (c' := 61)
        (fun s ⟨hne, hout, hlen, hj1, hj2, hq, hf⟩ => by
          have hp4 : p4 = (p3.1, p3.2, src_0) := by dsimp only [p4]; rw [if_neg hne]
          refine ⟨hout, hlen, hj1, hj2, hq, ?_⟩
          rw [hp4]; exact ⟨hf.1, hf.2.1, le_trans hf.2.2 (Nat.add_le_add_left (by omega) _)⟩)
        (fun _ h => h) (by decide) miniStateOk_nil
    have hE4 : MiniStateOk lib tsqTag4Body cfg dataBits witBits E4 L6 61 := by
      let E4a := fun s => tag0 = 4 ∧ St idx p3.1 p3.2 xiV idx (Δ0 + 348) s
      let E4b := fun s => tag0 = 4 ∧ St idx p3.1 p3.2 xiV src4 (Δ0 + 396) s
      have hE4a : MiniStateOk lib
          (seqMini ((MiniExpr.var 9 : MiniExpr 14).compile 0) (setLocalProg 0 13))
          cfg dataBits witBits E4 E4a 9 :=
        miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
          (miniStateOk_setVar (cfg := cfg) (Mut := Mut') (dataBits := dataBits)
            (witBits := witBits) (fp := fp) (K := 14) (s0 := s0) (vs := vs) (cs := cs)
            (i := 13) (e := .var 9) (envOf := readEnv fp 14) (Δ := Δ0 + 330)
            (fun s ⟨_, _, _, _, _, _, hf⟩ => by
              rw [miniFrameOk_readEnv_eq hf.1]
              have hmc : (MiniExpr.var 9 : MiniExpr 14).memCost ≤ 8 := by decide
              have := hf.2.2; dsimp only [Δ0, tsqStepMem] at this hBudIdx hBudIdxExp
              exact ⟨hf, trivial, by omega⟩)
            (fun s s' ⟨htag, hout, hlen, hj1, hj2, hq, hf⟩ hf' hfr => by
              have hupd : Function.update
                  (tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV idx
                    p3.1 p3.2 xiV src_0) 13 idx =
                  tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV idx
                    p3.1 p3.2 xiV idx := by funext j; fin_cases j <;> rfl
              rw [miniFrameOk_readEnv_eq hf.1] at hf'
              dsimp only [MiniExpr.eval, tsqEnv] at hf'
              rw [hupd] at hf'
              have hmc : (MiniExpr.var 9 : MiniExpr 14).memCost ≤ 8 := by decide
              have hp := hPresOutF hout hlen
                (by have := hf.1.2.1; omega) hj1 hj2 hq (by omega) hfr
              exact ⟨htag, hout, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hf'.1, hf'.2.1,
                by have := hf'.2.2; omega⟩))
      have hE4b : MiniStateOk lib
          (seqMini (tsqCond4Len.compile 0)
            (ifJzMini [] (seqMini (tsqLoadMap.compile 0) (setLocalProg 0 13))))
          cfg dataBits witBits E4a E4b 26 := by
        let T4L := fun s => tag0 = 4 ∧ ¬ (idx < f3_0) ∧
          St idx p3.1 p3.2 xiV idx (Δ0 + 366) s
        let E4L := fun s => tag0 = 4 ∧ idx < f3_0 ∧
          St idx p3.1 p3.2 xiV idx (Δ0 + 366) s
        have hT4L : MiniStateOk lib [] cfg dataBits witBits T4L E4b 15 :=
          miniStateOk_mono (c' := 15)
            (fun s ⟨htag, hnge, hout, hlen, hj1, hj2, hq, hf⟩ => by
              have hs4 : src4 = idx := if_neg hnge
              refine ⟨htag, hout, hlen, hj1, hj2, hq, ?_⟩
              rw [hs4]
              exact ⟨hf.1, hf.2.1, le_trans hf.2.2 (Nat.add_le_add_left (by omega) _)⟩)
            (fun _ h => h) (by decide) miniStateOk_nil
        have hE4L : MiniStateOk lib (seqMini (tsqLoadMap.compile 0) (setLocalProg 0 13))
            cfg dataBits witBits E4L E4b 15 :=
          miniStateOk_mono (fun _ h => h) (fun _ h => h)
            (by have : tsqLoadMap.timeCost ≤ 10 := (by decide); omega)
            (miniStateOk_setVar (cfg := cfg) (Mut := Mut') (dataBits := dataBits)
              (witBits := witBits) (fp := fp) (K := 14) (s0 := s0) (vs := vs) (cs := cs)
              (i := 13) (e := tsqLoadMap) (envOf := readEnv fp 14) (Δ := Δ0 + 366)
              (fun s ⟨htag, hlt, _, _, _, _, _, hf⟩ => by
                rw [miniFrameOk_readEnv_eq hf.1]
                have hRb : f2_0 + idx < orig.mem.length ∧ f2_0 + idx ≠ cfg.M ∧
                    f2_0 + idx < 2 ^ cfg.W := by
                  have hopM := hop0.2.2.2
                  cases op with
                  | constBool _ => rcases hopM with ⟨h0, _⟩; rw [ht0] at htag; omega
                  | inputVar _ => rcases hopM with ⟨h0, _⟩; rw [ht0] at htag; omega
                  | bivar _ _ _ _ _ _ => rcases hopM with ⟨h0, _⟩; rw [ht0] at htag; omega
                  | coordFold _ _ _ => rcases hopM with ⟨h0, _⟩; rw [ht0] at htag; omega
                  | rebind _ mapIdx =>
                    rcases hopM with ⟨_, _, h3, _, hmW, hmap⟩
                    rw [hf3_, h3] at hlt
                    have h1 := (hmap idx hlt).1; rw [← hf2_] at h1
                    have h2 := (hmap idx hlt).2.1; rw [← hf2_] at h2
                    exact ⟨h1, h2, by omega⟩
                  | project _ _ _ => rcases hopM with ⟨h0, _⟩; rw [ht0] at htag; omega
                  | xorElim _ _ => rcases hopM with ⟨h0, _⟩; rw [ht0] at htag; omega
                have hmM := hS0MemEq hRb.1 hRb.2.1 hf
                have hmc : tsqLoadMap.memCost ≤ 20 := by decide
                have := hf.2.2; dsimp only [Δ0, tsqStepMem] at this hBudIdx hBudIdxExp
                exact ⟨hf, ⟨⟨by simp [isMiniBinOp], trivial, trivial, hRb.2.2⟩,
                  hmM.1, hRb.2.1⟩, by omega⟩)
              (fun s s' ⟨htag, hlt, hout, hlen, hj1, hj2, hq, hf⟩ hf' hfr => by
                have hRb : f2_0 + idx < orig.mem.length ∧ f2_0 + idx ≠ cfg.M := by
                  have hopM := hop0.2.2.2
                  cases op with
                  | constBool _ => rcases hopM with ⟨h0, _⟩; rw [ht0] at htag; omega
                  | inputVar _ => rcases hopM with ⟨h0, _⟩; rw [ht0] at htag; omega
                  | bivar _ _ _ _ _ _ => rcases hopM with ⟨h0, _⟩; rw [ht0] at htag; omega
                  | coordFold _ _ _ => rcases hopM with ⟨h0, _⟩; rw [ht0] at htag; omega
                  | rebind _ mapIdx =>
                    rcases hopM with ⟨_, _, h3, _, _, hmap⟩
                    rw [hf3_, h3] at hlt
                    have h1 := (hmap idx hlt).1; rw [← hf2_] at h1
                    have h2 := (hmap idx hlt).2.1; rw [← hf2_] at h2
                    exact ⟨h1, h2⟩
                  | project _ _ _ => rcases hopM with ⟨h0, _⟩; rw [ht0] at htag; omega
                  | xorElim _ _ => rcases hopM with ⟨h0, _⟩; rw [ht0] at htag; omega
                have hmM := hS0MemEq hRb.1 hRb.2 hf
                have hev : tsqLoadMap.eval cfg witBits s.mem
                    (tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV idx
                      p3.1 p3.2 xiV idx) = orig.mem.getD (f2_0 + idx) 0 := hmM.2
                have hupd : Function.update
                    (tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV idx
                      p3.1 p3.2 xiV idx) 13 (orig.mem.getD (f2_0 + idx) 0) =
                    tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV idx
                      p3.1 p3.2 xiV src4 := by
                  have hs4 : src4 = orig.mem.getD (f2_0 + idx) 0 := if_pos hlt
                  rw [hs4]; funext j; fin_cases j <;> rfl
                rw [miniFrameOk_readEnv_eq hf.1, hev, hupd] at hf'
                have hmc : tsqLoadMap.memCost ≤ 20 := by decide
                have hp := hPresOutF hout hlen
                  (by have := hf.1.2.1; omega) hj1 hj2 hq (by omega) hfr
                exact ⟨htag, hout, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hf'.1, hf'.2.1,
                  by have := hf'.2.2; omega⟩))
        intro code_ hxt_
        exact miniStateOk_mono (c' := 26) (fun _ h => h)
          (fun _ h => h) (by have : tsqCond4Len.timeCost ≤ 9 := (by decide); omega)
          (t5_ifExpr (lib := lib) (condE := tsqCond4Len) (Pre := E4a)
            (ThenPre := T4L) (ElsePre := E4L) (Post := E4b)
            (envOf := readEnv fp 14) (vs := vs) (cs := cs)
            (fun s ⟨_, _, _, _, _, _, hf⟩ => by
              rw [miniFrameOk_readEnv_eq hf.1]
              have hmc : tsqCond4Len.memCost ≤ 18 := by decide
              have := hf.2.2; dsimp only [Δ0, tsqStepMem] at this hBudIdx hBudIdxExp
              exact ⟨hf.1, ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩, by omega⟩)
            (fun s s' ⟨htag, hout, hlen, hj1, hj2, hq, hf⟩ hfr hml hfs hev0 => by
              rw [miniFrameOk_readEnv_eq hf.1] at hev0 hfs
              have hnge : ¬ (idx < f3_0) := by
                change (if idx < f3_0 then 1 else 0) = 0 at hev0
                intro h; rw [if_pos h] at hev0; omega
              have hp := hPresOut hlen (by omega) hj1 hj2 hq (by omega) hfr
              have hmc : tsqCond4Len.memCost ≤ 18 := by decide
              exact ⟨htag, hnge, hout, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hfs,
                memFrame_false_to_frameMut hf.2.1 hfr, by have := hf.2.2; omega⟩)
            (fun s s' ⟨htag, hout, hlen, hj1, hj2, hq, hf⟩ hfr hml hfs hevnz => by
              rw [miniFrameOk_readEnv_eq hf.1] at hevnz hfs
              have hlt : idx < f3_0 := by
                change (if idx < f3_0 then 1 else 0) ≠ 0 at hevnz
                by_contra h; exact hevnz (if_neg h)
              have hp := hPresOut hlen (by omega) hj1 hj2 hq (by omega) hfr
              have hmc : tsqCond4Len.memCost ≤ 18 := by decide
              exact ⟨htag, hlt, hout, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hfs,
                memFrame_false_to_frameMut hf.2.1 hfr, by have := hf.2.2; omega⟩)
            (fun _ _ _ ⟨_, _, _, _, _, _, hf⟩ => by
              have := hf.2.2; dsimp only [Δ0, tsqStepMem] at this hBudIdx hBudIdxExp
              exact ⟨hf.1.1.hLen, by omega⟩)
            (fun _ p _ ⟨h0, h1, h2, h3, h4, h5, hf⟩ =>
              ⟨h0, h1, h2, h3, h4, h5, frameInv_with_pc p hf⟩)
            (fun _ p _ ⟨h0, h1, h2, h3, h4, h5, h6, hf⟩ =>
              ⟨h0, h1, h2, h3, h4, h5, h6, frameInv_with_pc p hf⟩)
            (fun _ p _ ⟨h0, h1, h2, h3, h4, h5, h6, hf⟩ =>
              ⟨h0, h1, h2, h3, h4, h5, h6, frameInv_with_pc p hf⟩)
            hT4L hE4L) hxt_
      have hE4c : MiniStateOk lib
          (seqMini (tsqCond4Src.compile 0)
            (ifJzMini (seqMini ((MiniExpr.const 0 : MiniExpr 14).compile 0) (setLocalProg 0 10))
              (seqMini (tsqLoadXSrc.compile 0) (setLocalProg 0 10))))
          cfg dataBits witBits E4b L6 26 := by
        let T4S := fun s => tag0 = 4 ∧ ¬ (src4 < bV) ∧
          St idx p3.1 p3.2 xiV src4 (Δ0 + 414) s
        let E4S := fun s => tag0 = 4 ∧ src4 < bV ∧
          St idx p3.1 p3.2 xiV src4 (Δ0 + 414) s
        have hT4S : MiniStateOk lib
            (seqMini ((MiniExpr.const 0 : MiniExpr 14).compile 0) (setLocalProg 0 10))
            cfg dataBits witBits T4S L6 15 :=
          miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
            (miniStateOk_setVar (cfg := cfg) (Mut := Mut') (dataBits := dataBits)
              (witBits := witBits) (fp := fp) (K := 14) (s0 := s0) (vs := vs) (cs := cs)
              (i := 10) (e := .const 0) (envOf := readEnv fp 14) (Δ := Δ0 + 414)
              (fun s ⟨_, _, _, _, _, _, _, hf⟩ => by
                rw [miniFrameOk_readEnv_eq hf.1]
                have hmc : (MiniExpr.const 0 : MiniExpr 14).memCost ≤ 2 := by decide
                have := hf.2.2; dsimp only [Δ0, tsqStepMem] at this hBudIdx hBudIdxExp
                exact ⟨hf, h0W, by omega⟩)
              (fun s s' ⟨htag, hnge, hout, hlen, hj1, hj2, hq, hf⟩ hf' hfr => by
                have hupd : Function.update
                    (tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV idx
                      p3.1 p3.2 xiV src4) 10 0 =
                    tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV idx
                      p4.1 p4.2.1 xiV p4.2.2 := by
                  have hp4 : p4 = (0, p3.2, src4) := by
                    dsimp only [p4, b4_v1]; rw [if_pos htag, if_neg hnge]
                  rw [hp4]; funext j; fin_cases j <;> rfl
                rw [miniFrameOk_readEnv_eq hf.1] at hf'
                dsimp only [MiniExpr.eval] at hf'
                rw [hupd] at hf'
                have hmc : (MiniExpr.const 0 : MiniExpr 14).memCost ≤ 2 := by decide
                have hp := hPresOutF hout hlen
                  (by have := hf.1.2.1; omega) hj1 hj2 hq (by omega) hfr
                exact ⟨hout, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hf'.1, hf'.2.1,
                  by have := hf'.2.2; omega⟩))
        have hE4S : MiniStateOk lib (seqMini (tsqLoadXSrc.compile 0) (setLocalProg 0 10))
            cfg dataBits witBits E4S L6 15 :=
          miniStateOk_mono (fun _ h => h) (fun _ h => h)
            (by have : tsqLoadXSrc.timeCost ≤ 10 := (by decide); omega)
            (miniStateOk_setVar (cfg := cfg) (Mut := Mut') (dataBits := dataBits)
              (witBits := witBits) (fp := fp) (K := 14) (s0 := s0) (vs := vs) (cs := cs)
              (i := 10) (e := tsqLoadXSrc) (envOf := readEnv fp 14) (Δ := Δ0 + 414)
              (fun s ⟨_, hlt, _, _, _, _, _, hf⟩ => by
                rw [miniFrameOk_readEnv_eq hf.1]
                have hxS := hx0 src4 hlt
                have hmS := hS0MemEq hxS.1 hxS.2.1 hf
                have hxSW : xPtr + src4 < 2 ^ cfg.W := by omega
                have hmc : tsqLoadXSrc.memCost ≤ 20 := by decide
                have := hf.2.2; dsimp only [Δ0, tsqStepMem] at this hBudIdx hBudIdxExp
                exact ⟨hf, ⟨⟨by simp [isMiniBinOp], trivial, trivial, hxSW⟩,
                  hmS.1, hxS.2.1⟩, by omega⟩)
              (fun s s' ⟨htag, hlt, hout, hlen, hj1, hj2, hq, hf⟩ hf' hfr => by
                have hxS := hx0 src4 hlt
                have hmS := hS0MemEq hxS.1 hxS.2.1 hf
                have hev : tsqLoadXSrc.eval cfg witBits s.mem
                    (tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV idx
                      p3.1 p3.2 xiV src4) = orig.mem.getD (xPtr + src4) 0 := hmS.2
                have hupd : Function.update
                    (tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV idx
                      p3.1 p3.2 xiV src4) 10 (orig.mem.getD (xPtr + src4) 0) =
                    tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV idx
                      p4.1 p4.2.1 xiV p4.2.2 := by
                  have hp4 : p4 = (orig.mem.getD (xPtr + src4) 0, p3.2, src4) := by
                    dsimp only [p4, b4_v1]; rw [if_pos htag, if_pos hlt]
                  rw [hp4]; funext j; fin_cases j <;> rfl
                rw [miniFrameOk_readEnv_eq hf.1, hev, hupd] at hf'
                have hmc : tsqLoadXSrc.memCost ≤ 20 := by decide
                have hp := hPresOutF hout hlen
                  (by have := hf.1.2.1; omega) hj1 hj2 hq (by omega) hfr
                exact ⟨hout, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hf'.1, hf'.2.1,
                  by have := hf'.2.2; omega⟩))
        intro code_ hxt_
        exact miniStateOk_mono (c' := 26) (fun _ h => h)
          (fun _ h => h) (by have : tsqCond4Src.timeCost ≤ 9 := (by decide); omega)
          (t5_ifExpr (lib := lib) (condE := tsqCond4Src) (Pre := E4b)
            (ThenPre := T4S) (ElsePre := E4S) (Post := L6)
            (envOf := readEnv fp 14) (vs := vs) (cs := cs)
            (fun s ⟨_, _, _, _, _, _, hf⟩ => by
              rw [miniFrameOk_readEnv_eq hf.1]
              have hmc : tsqCond4Src.memCost ≤ 18 := by decide
              have := hf.2.2; dsimp only [Δ0, tsqStepMem] at this hBudIdx hBudIdxExp
              exact ⟨hf.1, ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩, by omega⟩)
            (fun s s' ⟨htag, hout, hlen, hj1, hj2, hq, hf⟩ hfr hml hfs hev0 => by
              rw [miniFrameOk_readEnv_eq hf.1] at hev0 hfs
              have hnge : ¬ (src4 < bV) := by
                change (if src4 < bV then 1 else 0) = 0 at hev0
                intro h; rw [if_pos h] at hev0; omega
              have hp := hPresOut hlen (by omega) hj1 hj2 hq (by omega) hfr
              have hmc : tsqCond4Src.memCost ≤ 18 := by decide
              exact ⟨htag, hnge, hout, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hfs,
                memFrame_false_to_frameMut hf.2.1 hfr, by have := hf.2.2; omega⟩)
            (fun s s' ⟨htag, hout, hlen, hj1, hj2, hq, hf⟩ hfr hml hfs hevnz => by
              rw [miniFrameOk_readEnv_eq hf.1] at hevnz hfs
              have hlt : src4 < bV := by
                change (if src4 < bV then 1 else 0) ≠ 0 at hevnz
                by_contra h; exact hevnz (if_neg h)
              have hp := hPresOut hlen (by omega) hj1 hj2 hq (by omega) hfr
              have hmc : tsqCond4Src.memCost ≤ 18 := by decide
              exact ⟨htag, hlt, hout, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hfs,
                memFrame_false_to_frameMut hf.2.1 hfr, by have := hf.2.2; omega⟩)
            (fun _ _ _ ⟨_, _, _, _, _, hf⟩ => by
              have := hf.2.2; dsimp only [Δ0, tsqStepMem] at this hBudIdx hBudIdxExp
              exact ⟨hf.1.1.hLen, by omega⟩)
            (fun _ p _ ⟨h0, h1, h2, h3, h4, hf⟩ =>
              ⟨h0, h1, h2, h3, h4, frameInv_with_pc p hf⟩)
            (fun _ p _ ⟨h0, h1, h2, h3, h4, h5, h6, hf⟩ =>
              ⟨h0, h1, h2, h3, h4, h5, h6, frameInv_with_pc p hf⟩)
            (fun _ p _ ⟨h0, h1, h2, h3, h4, h5, h6, hf⟩ =>
              ⟨h0, h1, h2, h3, h4, h5, h6, frameInv_with_pc p hf⟩)
            hT4S hE4S) hxt_
      intro code_ hxt_
      exact miniStateOk_mono (c' := 61) (fun _ h => h) (fun _ h => h) (by decide)
        (miniStateOk_seq hE4a (miniStateOk_seq hE4b hE4c)) hxt_
    intro code_ hxt_
    exact miniStateOk_mono (c' := 69) (fun _ h => h)
      (fun _ h => h) (by have : tsqCond4.timeCost ≤ 6 := (by decide); omega)
      (t5_ifExpr (lib := lib) (condE := tsqCond4) (Pre := L5)
        (ThenPre := T4) (ElsePre := E4) (Post := L6)
        (envOf := readEnv fp 14) (vs := vs) (cs := cs)
        (fun s ⟨_, _, _, _, _, hf⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hmc : tsqCond4.memCost ≤ 12 := by decide
          have := hf.2.2; dsimp only [Δ0, tsqStepMem] at this hBudIdx hBudIdxExp
          exact ⟨hf.1, ⟨by simp [isMiniBinOp], trivial, h4W, trivial⟩, by omega⟩)
        (fun s s' ⟨hout, hlen, hj1, hj2, hq, hf⟩ hfr hml hfs hev0 => by
          rw [miniFrameOk_readEnv_eq hf.1] at hev0 hfs
          have hne : tag0 ≠ 4 := by
            change (if tag0 = 4 then 1 else 0) = 0 at hev0
            intro h; rw [if_pos h] at hev0; omega
          have hp := hPresOut hlen (by omega) hj1 hj2 hq (by omega) hfr
          have hmc : tsqCond4.memCost ≤ 12 := by decide
          exact ⟨hne, hout, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hfs,
            memFrame_false_to_frameMut hf.2.1 hfr, by have := hf.2.2; omega⟩)
        (fun s s' ⟨hout, hlen, hj1, hj2, hq, hf⟩ hfr hml hfs hevnz => by
          rw [miniFrameOk_readEnv_eq hf.1] at hevnz hfs
          have heq : tag0 = 4 := by
            change (if tag0 = 4 then 1 else 0) ≠ 0 at hevnz
            by_contra h; exact hevnz (if_neg h)
          have hp := hPresOut hlen (by omega) hj1 hj2 hq (by omega) hfr
          have hmc : tsqCond4.memCost ≤ 12 := by decide
          exact ⟨heq, hout, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hfs,
            memFrame_false_to_frameMut hf.2.1 hfr, by have := hf.2.2; omega⟩)
        (fun _ _ _ ⟨_, _, _, _, _, hf⟩ => by
          have := hf.2.2; dsimp only [Δ0, tsqStepMem] at this hBudIdx hBudIdxExp
          exact ⟨hf.1.1.hLen, by omega⟩)
        (fun _ p _ ⟨h0, h1, h2, h3, h4, hf⟩ => ⟨h0, h1, h2, h3, h4, frameInv_with_pc p hf⟩)
        (fun _ p _ ⟨ht, h0, h1, h2, h3, h4, hf⟩ =>
          ⟨ht, h0, h1, h2, h3, h4, frameInv_with_pc p hf⟩)
        (fun _ p _ ⟨ht, h0, h1, h2, h3, h4, hf⟩ =>
          ⟨ht, h0, h1, h2, h3, h4, frameInv_with_pc p hf⟩)
        hT4 hE4) hxt_
  have hB5 : MiniStateOk lib
      (seqMini (tsqCond5.compile 0)
        (ifJzMini [] (seqMini ((MiniExpr.var 7 : MiniExpr 14).compile 0) (setLocalProg 0 10))))
      cfg dataBits witBits L6 L7 27 := by
    let T5 := fun s => ¬ (tag0 = 5 ∧ idx = f2_0) ∧
      St idx p4.1 p4.2.1 xiV p4.2.2 (Δ0 + 476) s
    let E5 := fun s => tag0 = 5 ∧ idx = f2_0 ∧
      St idx p4.1 p4.2.1 xiV p4.2.2 (Δ0 + 476) s
    have hT5 : MiniStateOk lib [] cfg dataBits witBits T5 L7 9 :=
      miniStateOk_mono (c' := 9)
        (fun s ⟨hne, hout, hlen, hj1, hj2, hq, hf⟩ => by
          have hp5 : p5.1 = p4.1 ∧ p5.2 = p4.2.1 := by
            dsimp only [p5]; rw [if_neg hne]; exact ⟨rfl, rfl⟩
          refine ⟨hout, hlen, hj1, hj2, hq, ?_⟩
          rw [hp5.1, hp5.2]
          exact ⟨hf.1, hf.2.1, le_trans hf.2.2 (Nat.add_le_add_left (by omega) _)⟩)
        (fun _ h => h) (by decide) miniStateOk_nil
    have hE5 : MiniStateOk lib
        (seqMini ((MiniExpr.var 7 : MiniExpr 14).compile 0) (setLocalProg 0 10))
        cfg dataBits witBits E5 L7 9 :=
      miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
        (miniStateOk_setVar (cfg := cfg) (Mut := Mut') (dataBits := dataBits)
          (witBits := witBits) (fp := fp) (K := 14) (s0 := s0) (vs := vs) (cs := cs)
          (i := 10) (e := .var 7) (envOf := readEnv fp 14) (Δ := Δ0 + 476)
          (fun s ⟨_, _, _, _, _, _, _, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hmc : (MiniExpr.var 7 : MiniExpr 14).memCost ≤ 8 := by decide
            have := hf.2.2; dsimp only [Δ0, tsqStepMem] at this hBudIdx hBudIdxExp
            exact ⟨hf, trivial, by omega⟩)
          (fun s s' ⟨ht, hi, hout, hlen, hj1, hj2, hq, hf⟩ hf' hfr => by
            have hupd : Function.update
                (tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV idx
                  p4.1 p4.2.1 xiV p4.2.2) 10 f3_0 =
                tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV idx
                  p5.1 p5.2 xiV p4.2.2 := by
              have hp5 : p5 = (f3_0, p4.2.1) := if_pos ⟨ht, hi⟩
              rw [hp5]; funext j; fin_cases j <;> rfl
            rw [miniFrameOk_readEnv_eq hf.1] at hf'
            dsimp only [MiniExpr.eval, tsqEnv] at hf'
            rw [hupd] at hf'
            have hmc : (MiniExpr.var 7 : MiniExpr 14).memCost ≤ 8 := by decide
            have hp := hPresOutF hout hlen
              (by have := hf.1.2.1; omega) hj1 hj2 hq (by omega) hfr
            exact ⟨hout, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hf'.1, hf'.2.1,
              by have := hf'.2.2; omega⟩))
    intro code_ hxt_
    exact miniStateOk_mono (c' := 27) (fun _ h => h)
      (fun _ h => h) (by have : tsqCond5.timeCost ≤ 16 := (by decide); omega)
      (t5_ifExpr (lib := lib) (condE := tsqCond5) (Pre := L6)
        (ThenPre := T5) (ElsePre := E5) (Post := L7)
        (envOf := readEnv fp 14) (vs := vs) (cs := cs)
        (fun s ⟨_, _, _, _, _, hf⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hmc : tsqCond5.memCost ≤ 32 := by decide
          have := hf.2.2; dsimp only [Δ0, tsqStepMem] at this hBudIdx hBudIdxExp
          exact ⟨hf.1, ⟨by simp [isMiniBinOp], ⟨by simp [isMiniBinOp], trivial, h5W, trivial⟩,
            ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩, trivial⟩, by omega⟩)
        (fun s s' ⟨hout, hlen, hj1, hj2, hq, hf⟩ hfr hml hfs hev0 => by
          rw [miniFrameOk_readEnv_eq hf.1] at hev0 hfs
          have hne : ¬ (tag0 = 5 ∧ idx = f2_0) := by
            change ((if tag0 = 5 then 1 else 0) &&& (if idx = f2_0 then 1 else 0)) = 0 at hev0
            intro ⟨h1, h2⟩; rw [if_pos h1, if_pos h2] at hev0; simp at hev0
          have hp := hPresOut hlen (by omega) hj1 hj2 hq (by omega) hfr
          have hmc : tsqCond5.memCost ≤ 32 := by decide
          exact ⟨hne, hout, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hfs,
            memFrame_false_to_frameMut hf.2.1 hfr,
            Nat.le_trans hml (Nat.le_trans (Nat.add_le_add hf.2.2 hmc) (by omega))⟩)
        (fun s s' ⟨hout, hlen, hj1, hj2, hq, hf⟩ hfr hml hfs hevnz => by
          rw [miniFrameOk_readEnv_eq hf.1] at hevnz hfs
          have heq : tag0 = 5 ∧ idx = f2_0 := by
            have hev5 : ((if tag0 = 5 then 1 else 0) &&& (if idx = f2_0 then 1 else 0)) ≠ 0 :=
              hevnz
            by_cases h1 : tag0 = 5 <;> by_cases h2 : idx = f2_0 <;> simp [h1, h2] at hev5
            exact ⟨h1, h2⟩
          have hp := hPresOut hlen (by omega) hj1 hj2 hq (by omega) hfr
          have hmc : tsqCond5.memCost ≤ 32 := by decide
          exact ⟨heq.1, heq.2, hout, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hfs,
            memFrame_false_to_frameMut hf.2.1 hfr,
            Nat.le_trans hml (Nat.le_trans (Nat.add_le_add hf.2.2 hmc) (by omega))⟩)
        (fun _ _ _ ⟨_, _, _, _, _, hf⟩ => by
          have := hf.2.2; dsimp only [Δ0, tsqStepMem] at this hBudIdx hBudIdxExp
          exact ⟨hf.1.1.hLen, by omega⟩)
        (fun _ p _ ⟨h0, h1, h2, h3, h4, hf⟩ => ⟨h0, h1, h2, h3, h4, frameInv_with_pc p hf⟩)
        (fun _ p _ ⟨hn, h0, h1, h2, h3, h4, hf⟩ =>
          ⟨hn, h0, h1, h2, h3, h4, frameInv_with_pc p hf⟩)
        (fun _ p _ ⟨ht, hi, h0, h1, h2, h3, h4, hf⟩ =>
          ⟨ht, hi, h0, h1, h2, h3, h4, frameInv_with_pc p hf⟩)
        hT5 hE5) hxt_
  have hB6 : MiniStateOk lib (seqMini (tsqCond6.compile 0) (ifJzMini [] tsqSet01))
      cfg dataBits witBits L7 L8 30 := by
    let T6 := fun s => ¬ (tag0 = 6 ∧ idx = f2_0) ∧
      St idx p5.1 p5.2 xiV p4.2.2 (Δ0 + 526) s
    let E6 := fun s => tag0 = 6 ∧ idx = f2_0 ∧
      St idx p5.1 p5.2 xiV p4.2.2 (Δ0 + 526) s
    have hT6 : MiniStateOk lib [] cfg dataBits witBits T6 L8 12 :=
      miniStateOk_mono (c' := 12)
        (fun s ⟨hne, hout, hlen, hj1, hj2, hq, hf⟩ => by
          have hp6 : p6.1 = p5.1 ∧ p6.2 = p5.2 := by
            dsimp only [p6]; rw [if_neg hne]; exact ⟨rfl, rfl⟩
          refine ⟨hout, hlen, hj1, hj2, hq, ?_⟩
          rw [hp6.1, hp6.2]
          exact ⟨hf.1, hf.2.1, le_trans hf.2.2 (Nat.add_le_add_left (by omega) _)⟩)
        (fun _ h => h) (by decide) miniStateOk_nil
    have hE6 : MiniStateOk lib tsqSet01 cfg dataBits witBits E6 L8 12 := by
      let E6a := fun s =>
        tag0 = 6 ∧ idx = f2_0 ∧ St idx 0 p5.2 xiV p4.2.2 (Δ0 + 538) s
      have hE6a : MiniStateOk lib
          (seqMini ((MiniExpr.const 0 : MiniExpr 14).compile 0) (setLocalProg 0 10))
          cfg dataBits witBits E6 E6a 6 :=
        miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
          (miniStateOk_setVar (cfg := cfg) (Mut := Mut') (dataBits := dataBits)
            (witBits := witBits) (fp := fp) (K := 14) (s0 := s0) (vs := vs) (cs := cs)
            (i := 10) (e := .const 0) (envOf := readEnv fp 14) (Δ := Δ0 + 526)
            (fun s ⟨_, _, _, _, _, _, _, hf⟩ => by
              rw [miniFrameOk_readEnv_eq hf.1]
              have hmc : (MiniExpr.const 0 : MiniExpr 14).memCost ≤ 2 := by decide
              have := hf.2.2; dsimp only [Δ0, tsqStepMem] at this hBudIdx hBudIdxExp
              exact ⟨hf, h0W, by omega⟩)
            (fun s s' ⟨ht, hi, hout, hlen, hj1, hj2, hq, hf⟩ hf' hfr => by
              have hupd : Function.update
                  (tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV idx
                    p5.1 p5.2 xiV p4.2.2) 10 0 =
                  tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV idx
                    0 p5.2 xiV p4.2.2 := by funext j; fin_cases j <;> rfl
              rw [miniFrameOk_readEnv_eq hf.1] at hf'
              dsimp only [MiniExpr.eval] at hf'
              rw [hupd] at hf'
              have hmc : (MiniExpr.const 0 : MiniExpr 14).memCost ≤ 2 := by decide
              have hp := hPresOutF hout hlen
                (by have := hf.1.2.1; omega) hj1 hj2 hq (by omega) hfr
              exact ⟨ht, hi, hout, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hf'.1, hf'.2.1,
                by have := hf'.2.2; omega⟩))
      have hE6b : MiniStateOk lib
          (seqMini ((MiniExpr.const 1 : MiniExpr 14).compile 0) (setLocalProg 0 11))
          cfg dataBits witBits E6a L8 6 :=
        miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
          (miniStateOk_setVar (cfg := cfg) (Mut := Mut') (dataBits := dataBits)
            (witBits := witBits) (fp := fp) (K := 14) (s0 := s0) (vs := vs) (cs := cs)
            (i := 11) (e := .const 1) (envOf := readEnv fp 14) (Δ := Δ0 + 538)
            (fun s ⟨_, _, _, _, _, _, _, hf⟩ => by
              rw [miniFrameOk_readEnv_eq hf.1]
              have hmc : (MiniExpr.const 1 : MiniExpr 14).memCost ≤ 2 := by decide
              have := hf.2.2; dsimp only [Δ0, tsqStepMem] at this hBudIdx hBudIdxExp
              exact ⟨hf, h1W, by omega⟩)
            (fun s s' ⟨ht, hi, hout, hlen, hj1, hj2, hq, hf⟩ hf' hfr => by
              have hupd : Function.update
                  (tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV idx
                    0 p5.2 xiV p4.2.2) 11 1 =
                  tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV idx
                    p6.1 p6.2 xiV p4.2.2 := by
                have hp6 : p6 = (0, 1) := if_pos ⟨ht, hi⟩
                rw [hp6]; funext j; fin_cases j <;> rfl
              rw [miniFrameOk_readEnv_eq hf.1] at hf'
              dsimp only [MiniExpr.eval] at hf'
              rw [hupd] at hf'
              have hmc : (MiniExpr.const 1 : MiniExpr 14).memCost ≤ 2 := by decide
              have hp := hPresOutF hout hlen
                (by have := hf.1.2.1; omega) hj1 hj2 hq (by omega) hfr
              exact ⟨hout, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hf'.1, hf'.2.1,
                by have := hf'.2.2; omega⟩))
      dsimp only [tsqSet01]
      intro code_ hxt_
      exact miniStateOk_mono (c' := 12) (fun _ h => h) (fun _ h => h) (by decide)
        (miniStateOk_seq hE6a hE6b) hxt_
    intro code_ hxt_
    exact miniStateOk_mono (c' := 30) (fun _ h => h)
      (fun _ h => h) (by have : tsqCond6.timeCost ≤ 16 := (by decide); omega)
      (t5_ifExpr (lib := lib) (condE := tsqCond6) (Pre := L7)
        (ThenPre := T6) (ElsePre := E6) (Post := L8)
        (envOf := readEnv fp 14) (vs := vs) (cs := cs)
        (fun s ⟨_, _, _, _, _, hf⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hmc : tsqCond6.memCost ≤ 32 := by decide
          have := hf.2.2; dsimp only [Δ0, tsqStepMem] at this hBudIdx hBudIdxExp
          exact ⟨hf.1, ⟨by simp [isMiniBinOp], ⟨by simp [isMiniBinOp], trivial, h6W, trivial⟩,
            ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩, trivial⟩, by omega⟩)
        (fun s s' ⟨hout, hlen, hj1, hj2, hq, hf⟩ hfr hml hfs hev0 => by
          rw [miniFrameOk_readEnv_eq hf.1] at hev0 hfs
          have hne : ¬ (tag0 = 6 ∧ idx = f2_0) := by
            change ((if tag0 = 6 then 1 else 0) &&& (if idx = f2_0 then 1 else 0)) = 0 at hev0
            intro ⟨h1, h2⟩; rw [if_pos h1, if_pos h2] at hev0; simp at hev0
          have hp := hPresOut hlen (by omega) hj1 hj2 hq (by omega) hfr
          have hmc : tsqCond6.memCost ≤ 32 := by decide
          exact ⟨hne, hout, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hfs,
            memFrame_false_to_frameMut hf.2.1 hfr,
            Nat.le_trans hml (Nat.le_trans (Nat.add_le_add hf.2.2 hmc) (by omega))⟩)
        (fun s s' ⟨hout, hlen, hj1, hj2, hq, hf⟩ hfr hml hfs hevnz => by
          rw [miniFrameOk_readEnv_eq hf.1] at hevnz hfs
          have heq : tag0 = 6 ∧ idx = f2_0 := by
            have hev6 : ((if tag0 = 6 then 1 else 0) &&& (if idx = f2_0 then 1 else 0)) ≠ 0 :=
              hevnz
            by_cases h1 : tag0 = 6 <;> by_cases h2 : idx = f2_0 <;> simp [h1, h2] at hev6
            exact ⟨h1, h2⟩
          have hp := hPresOut hlen (by omega) hj1 hj2 hq (by omega) hfr
          have hmc : tsqCond6.memCost ≤ 32 := by decide
          exact ⟨heq.1, heq.2, hout, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hfs,
            memFrame_false_to_frameMut hf.2.1 hfr,
            Nat.le_trans hml (Nat.le_trans (Nat.add_le_add hf.2.2 hmc) (by omega))⟩)
        (fun _ _ _ ⟨_, _, _, _, _, hf⟩ => by
          have := hf.2.2; dsimp only [Δ0, tsqStepMem] at this hBudIdx hBudIdxExp
          exact ⟨hf.1.1.hLen, by omega⟩)
        (fun _ p _ ⟨h0, h1, h2, h3, h4, hf⟩ => ⟨h0, h1, h2, h3, h4, frameInv_with_pc p hf⟩)
        (fun _ p _ ⟨hn, h0, h1, h2, h3, h4, hf⟩ =>
          ⟨hn, h0, h1, h2, h3, h4, frameInv_with_pc p hf⟩)
        (fun _ p _ ⟨ht, hi, h0, h1, h2, h3, h4, hf⟩ =>
          ⟨ht, hi, h0, h1, h2, h3, h4, frameInv_with_pc p hf⟩)
        hT6 hE6) hxt_
  let L9 := fun s =>
    s.mem.getD (outPtr + 2 + idx) 0 = q1At idx ∧ St idx p6.1 p6.2 xiV p4.2.2 (Δ0 + 580) s
  have hSt1 : MiniStateOk lib
      (seqMini (tsqAddrQ1.compile 0)
        (seqMini ((MiniExpr.var 10 : MiniExpr 14).compile 1) [⟨.store, 0⟩]))
      cfg dataBits witBits L8 L9 16 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h)
      (by have : tsqAddrQ1.timeCost + (MiniExpr.var 10 : MiniExpr 14).timeCost + 1 ≤ 16 := by
            decide
          omega)
      (miniStateOk_store (cfg := cfg) (Mut := Mut') (dataBits := dataBits)
        (witBits := witBits) (fp := fp) (K := 14) (s0 := s0) (vs := vs) (cs := cs)
        (addrE := tsqAddrQ1) (valE := .var 10) (envOf := readEnv fp 14) (Δ := Δ0 + 550)
        (fun s ⟨hout, hlen, hj1, hj2, hq, hf⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have := hf.2.2; dsimp only [Δ0, tsqStepMem] at this hBudIdx hBudIdxExp
          have hsMax : s.mem.length ≤ cfg.maxMem := by omega
          have houtW : outPtr + (2 + idx) < 2 ^ cfg.W :=
            lt_trans (by omega : outPtr + (2 + idx) < s.mem.length)
              (lt_of_le_of_lt hsMax cfg.hMaxW)
          have h2iW : 2 + idx < 2 ^ cfg.W := by omega
          have hma : tsqAddrQ1.memCost ≤ 22 := by decide
          have hmv : (MiniExpr.var 10 : MiniExpr 14).memCost ≤ 8 := by decide
          refine ⟨hf, ⟨by simp [isMiniBinOp], trivial,
            ⟨by simp [isMiniBinOp], h2W, trivial, h2iW⟩, houtW⟩, trivial, by omega, ?_⟩
          change Mut' (outPtr + (2 + idx)) ∧
            ¬ (fp ≤ outPtr + (2 + idx) ∧ outPtr + (2 + idx) < fp + 14) ∧
            s0.mem.length ≤ outPtr + (2 + idx) ∧ outPtr + (2 + idx) < s.mem.length
          exact ⟨(hMutOut idx hidx).1, by omega, by omega, by omega⟩)
        (fun s s' ⟨hout, hlen, hj1, hj2, hq, hf⟩ hf' _ hother hset => by
          rw [miniFrameOk_readEnv_eq hf.1] at hf' hset hother
          dsimp only [tsqAddrQ1, MiniExpr.eval, miniBinEval] at hset hother
          change s'.mem[outPtr + (2 + idx)]? = some p6.1 at hset
          have hma : tsqAddrQ1.memCost ≤ 22 := by decide
          have hmv : (MiniExpr.var 10 : MiniExpr 14).memCost ≤ 8 := by decide
          have hneM := cfg.minAddr_ge
          have hEqOther : ∀ a, a < s.mem.length → a ≠ outPtr + (2 + idx) → a ≠ cfg.M →
              s'.mem.getD a 0 = s.mem.getD a 0 := by
            intro a ha hneA hneM'
            have hg := hother a ha hneA hneM'
            rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
          have hlen' : outPtr + 2 + 2 * bV < s'.mem.length := by
            have hlt1 : s.mem.length - 1 < s.mem.length := by omega
            have hneA : s.mem.length - 1 ≠ outPtr + (2 + idx) := by omega
            have hneM' : s.mem.length - 1 ≠ cfg.M := by omega
            have hg := hother (s.mem.length - 1) hlt1 hneA hneM'
            have hsome : (s'.mem[s.mem.length - 1]?).isSome := by
              rw [hg]; exact Option.isSome_of_mem (List.getElem?_eq_getElem hlt1)
            have hgt := (Option.isSome_iff_exists.mp hsome).choose_spec
            have hlt2 := getElem?_some_lt hgt
            omega
          refine ⟨?_, hout, hlen', ?_, ?_, ?_, hf'.1, hf'.2.1,
            by have := hf'.2.2; omega⟩
          · rw [show outPtr + 2 + idx = outPtr + (2 + idx) from by omega,
              getElem?_some_getD hset, hp6Eq.1]
          · rw [hEqOther outPtr (by omega) (by omega) (by omega), hj1]
          · rw [hEqOther (outPtr + 1) (by omega) (by omega) (by omega), hj2]
          · intro j hj
            exact ⟨by rw [hEqOther (outPtr + 2 + j) (by omega) (by omega) (by omega),
                (hq j hj).1],
              by rw [hEqOther (outPtr + 2 + bV + j) (by omega) (by omega) (by omega),
                (hq j hj).2]⟩))
  have hSt2 : MiniStateOk lib
      (seqMini (tsqAddrQ2.compile 0)
        (seqMini ((MiniExpr.var 11 : MiniExpr 14).compile 1) [⟨.store, 0⟩]))
      cfg dataBits witBits L9
      (fun s => s0.mem.length ≤ outPtr ∧ outPtr + 2 + 2 * bV < s.mem.length ∧
        s.mem.getD outPtr 0 = j1V ∧ s.mem.getD (outPtr + 1) 0 = j2V ∧
        (∀ j, j < idx + 1 →
          s.mem.getD (outPtr + 2 + j) 0 = q1At j ∧
          s.mem.getD (outPtr + 2 + bV + j) 0 = q2At j) ∧
        FrameInv cfg Mut' dataBits witBits fp 14 s0
          (tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV idx
            p6.1 p6.2 xiV p4.2.2) vs cs (Δ0 + 620) s) 21 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h)
      (by have : tsqAddrQ2.timeCost + (MiniExpr.var 11 : MiniExpr 14).timeCost + 1 ≤ 21 := by
            decide
          omega)
      (miniStateOk_store (cfg := cfg) (Mut := Mut') (dataBits := dataBits)
        (witBits := witBits) (fp := fp) (K := 14) (s0 := s0) (vs := vs) (cs := cs)
        (addrE := tsqAddrQ2) (valE := .var 11) (envOf := readEnv fp 14) (Δ := Δ0 + 580)
        (fun s ⟨_, hout, hlen, hj1, hj2, hq, hf⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have := hf.2.2; dsimp only [Δ0, tsqStepMem] at this hBudIdx hBudIdxExp
          have hsMax : s.mem.length ≤ cfg.maxMem := by omega
          have houtW : outPtr + (2 + bV + idx) < 2 ^ cfg.W :=
            lt_trans (by omega : outPtr + (2 + bV + idx) < s.mem.length)
              (lt_of_le_of_lt hsMax cfg.hMaxW)
          have h2bW : 2 + bV < 2 ^ cfg.W := by omega
          have h2biW : 2 + bV + idx < 2 ^ cfg.W := by omega
          have hma : tsqAddrQ2.memCost ≤ 32 := by decide
          have hmv : (MiniExpr.var 11 : MiniExpr 14).memCost ≤ 8 := by decide
          refine ⟨hf, ⟨by simp [isMiniBinOp], trivial,
            ⟨by simp [isMiniBinOp], ⟨by simp [isMiniBinOp], h2W, trivial, h2bW⟩,
              trivial, h2biW⟩, houtW⟩, trivial, by omega, ?_⟩
          change Mut' (outPtr + (2 + bV + idx)) ∧
            ¬ (fp ≤ outPtr + (2 + bV + idx) ∧ outPtr + (2 + bV + idx) < fp + 14) ∧
            s0.mem.length ≤ outPtr + (2 + bV + idx) ∧ outPtr + (2 + bV + idx) < s.mem.length
          exact ⟨(hMutOut idx hidx).2, by omega, by omega, by omega⟩)
        (fun s s' ⟨hqi, hout, hlen, hj1, hj2, hq, hf⟩ hf' _ hother hset => by
          rw [miniFrameOk_readEnv_eq hf.1] at hf' hset hother
          dsimp only [tsqAddrQ2, MiniExpr.eval, miniBinEval] at hset hother
          change s'.mem[outPtr + (2 + bV + idx)]? = some p6.2 at hset
          have hma : tsqAddrQ2.memCost ≤ 32 := by decide
          have hmv : (MiniExpr.var 11 : MiniExpr 14).memCost ≤ 8 := by decide
          have hneM := cfg.minAddr_ge
          have hEqOther : ∀ a, a < s.mem.length → a ≠ outPtr + (2 + bV + idx) → a ≠ cfg.M →
              s'.mem.getD a 0 = s.mem.getD a 0 := by
            intro a ha hneA hneM'
            have hg := hother a ha hneA hneM'
            rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
          have hlen' : outPtr + 2 + 2 * bV < s'.mem.length := by
            have hlt1 : s.mem.length - 1 < s.mem.length := by omega
            have hneA : s.mem.length - 1 ≠ outPtr + (2 + bV + idx) := by omega
            have hneM' : s.mem.length - 1 ≠ cfg.M := by omega
            have hg := hother (s.mem.length - 1) hlt1 hneA hneM'
            have hsome : (s'.mem[s.mem.length - 1]?).isSome := by
              rw [hg]; exact Option.isSome_of_mem (List.getElem?_eq_getElem hlt1)
            have hgt := (Option.isSome_iff_exists.mp hsome).choose_spec
            have hlt2 := getElem?_some_lt hgt
            omega
          refine ⟨hout, hlen', ?_, ?_, ?_, hf'.1, hf'.2.1,
            by have := hf'.2.2; omega⟩
          · rw [hEqOther outPtr (by omega) (by omega) (by omega), hj1]
          · rw [hEqOther (outPtr + 1) (by omega) (by omega) (by omega), hj2]
          · intro j hj
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjLt | hjEq
            · exact ⟨by rw [hEqOther (outPtr + 2 + j) (by omega) (by omega) (by omega),
                  (hq j hjLt).1],
                by rw [hEqOther (outPtr + 2 + bV + j) (by omega) (by omega) (by omega),
                  (hq j hjLt).2]⟩
            · subst hjEq
              exact ⟨by rw [hEqOther (outPtr + 2 + j) (by omega) (by omega) (by omega),
                  hqi],
                by rw [show outPtr + 2 + bV + j = outPtr + (2 + bV + j) from by omega,
                  getElem?_some_getD hset, hp6Eq.2]⟩))
  have hInc : MiniStateOk lib (seqMini (tsqIncIdx.compile 0) (setLocalProg 0 9))
      cfg dataBits witBits
      (fun s => s0.mem.length ≤ outPtr ∧ outPtr + 2 + 2 * bV < s.mem.length ∧
        s.mem.getD outPtr 0 = j1V ∧ s.mem.getD (outPtr + 1) 0 = j2V ∧
        (∀ j, j < idx + 1 →
          s.mem.getD (outPtr + 2 + j) 0 = q1At j ∧
          s.mem.getD (outPtr + 2 + bV + j) 0 = q2At j) ∧
        FrameInv cfg Mut' dataBits witBits fp 14 s0
          (tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV idx
            p6.1 p6.2 xiV p4.2.2) vs cs (Δ0 + 620) s)
      (fun s => LoopInv s ∧ LoopVar s < bV - idx) 11 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (miniStateOk_setVar (cfg := cfg) (Mut := Mut') (dataBits := dataBits)
        (witBits := witBits) (fp := fp) (K := 14) (s0 := s0) (vs := vs) (cs := cs)
        (i := 9) (e := tsqIncIdx) (envOf := readEnv fp 14) (Δ := Δ0 + 620)
        (fun s ⟨_, _, _, _, _, hf⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hmc : tsqIncIdx.memCost ≤ 12 := by decide
          have hidxW : idx + 1 < 2 ^ cfg.W := by omega
          have := hf.2.2; dsimp only [Δ0, tsqStepMem] at this hBudIdx hBudIdxExp
          exact ⟨hf, ⟨by simp [isMiniBinOp], trivial, h1W,
            by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval, tsqEnv]; exact hidxW⟩,
            by omega⟩)
        (fun s s' ⟨hout, hlen, hj1, hj2, hq, hf⟩ hf' hfr => by
          have hupd : Function.update
              (tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV idx
                p6.1 p6.2 xiV p4.2.2) 9 (idx + 1) =
              tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV (idx + 1)
                p6.1 p6.2 xiV p4.2.2 := by funext j; fin_cases j <;> rfl
          rw [miniFrameOk_readEnv_eq hf.1] at hf'
          dsimp only [tsqIncIdx, MiniExpr.eval, miniBinEval, tsqEnv] at hf'
          rw [hupd] at hf'
          have hmc : tsqIncIdx.memCost = 12 := rfl
          dsimp only [tsqIncIdx] at hmc
          have hp := hPresOutF hout hlen (by have := hf.1.2.1; omega) hj1 hj2 hq (by omega) hfr
          have hvar : LoopVar s' < bV - idx := by
            dsimp only [LoopVar]; rw [miniFrameOk_readEnv_eq hf'.1]; change bV - (idx + 1) < _
            omega
          refine ⟨⟨idx + 1, p6.1, p6.2, xiV, p4.2.2, by omega, hout, hp.1, hp.2.1, hp.2.2.1,
            hp.2.2.2, hf'.1, hf'.2.1, ?_⟩, hvar⟩
          have := hf'.2.2; dsimp only [Δ0, tsqStepMem] at this hBudIdxExp ⊢; omega))
  intro code_ hxt_
  exact miniStateOk_mono (c' := tsqStepTime) (fun _ h => h) (fun _ h => h)
    (by dsimp only [tsqStepTime]; omega)
    (miniStateOk_seq hLdXi (miniStateOk_seq hD10 (miniStateOk_seq hD11
      (miniStateOk_seq hB2 (miniStateOk_seq hB3 (miniStateOk_seq hB4
        (miniStateOk_seq hB5 (miniStateOk_seq hB6
          (miniStateOk_seq hSt1 (miniStateOk_seq hSt2 hInc)))))))))) hxt_
theorem t5StageQueries_execOk {lib : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib t5StageQueriesCode cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          T5StageQueriesPre cfg s.mem args ∧
          s.mem.length + tsqMem (args.getD 0 0) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + tsqMem (args.getD 0 0) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ T5StageQueriesPost cfg s.mem args s'.mem res)
        (fun _ => tsqTime (args.getD 0 0)) := by
  let bodyMem : List ℕ → ℕ := fun a => tsqBodyMem (a.getD 0 0)
  let bodyTime : List ℕ → ℕ := fun a => tsqBodyTime (a.getD 0 0)
  refine miniExecBlockOk_frameSubBody_mem (lib := lib) (nArgs := 3) (K := 14) bodyMem bodyTime
    (PreMem := T5StageQueriesPre cfg) (PostMem := T5StageQueriesPost cfg) (by decide)
    (fun _ _ ⟨_, _, _, _, ha, _⟩ => by rw [ha]; rfl)
    (fun Mut args vs cs fp orig s0 _ hfpMin hfpOrig hfpS0 hMutB hfrOrig hpre => ?_)
  intro code hext off ms b rem hc hrel hlen hpc ⟨hf0, hmm0⟩ hcont
  rcases hpre with ⟨bV, opPtr, xPtr, op, rfl, hbW, hxW, hop0, hx0⟩
  have hopS0 := t5OpMemOk_frameFalse hfrOrig hop0
  have hxS0 : ∀ j, j < bV → xPtr + j < s0.mem.length ∧ xPtr + j ≠ cfg.M ∧
      s0.mem.getD (xPtr + j) 0 < 2 ^ cfg.W := fun j hj => by
    have g := memFrame_false_range_getD hfrOrig (fun u hu => ⟨(hx0 u hu).1, (hx0 u hu).2.1⟩) j hj
    exact ⟨g.1, g.2.1, by rw [g.2.2]; exact (hx0 j hj).2.2⟩
  have h0W : 0 < 2 ^ cfg.W := Nat.two_pow_pos _
  have h1W : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide)
    (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h2W : 2 < 2 ^ cfg.W := lt_of_lt_of_le (by decide)
    (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h3W : 3 < 2 ^ cfg.W := lt_of_lt_of_le (by decide)
    (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h4W : 4 < 2 ^ cfg.W := lt_of_lt_of_le (by decide)
    (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h5W : 5 < 2 ^ cfg.W := lt_of_lt_of_le (by decide)
    (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h6W : 6 < 2 ^ cfg.W := lt_of_lt_of_le (by decide)
    (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have henv0 : (fun j : Fin 14 => ([bV, opPtr, xPtr] : List ℕ).getD j.1 0) =
      tsqEnv bV opPtr xPtr 0 0 0 0 0 0 0 0 0 0 0 := by
    funext j; fin_cases j <;> rfl
  rw [henv0] at hf0
  have hmmBud : s0.mem.length + tsqBodyMem bV ≤ cfg.maxMem :=
    Nat.le_trans (Nat.add_le_add_right hf0.2.1.1 _) hmm0
  let xFn : Fin bV → ℕ := fun idx => orig.mem.getD (xPtr + idx.1) 0
  let resQ := t5StageQueries bV op xFn
  let tagV := s0.mem.getD opPtr 0
  let f1V := s0.mem.getD (opPtr + 1) 0
  let f2V := s0.mem.getD (opPtr + 2) 0
  let f3V := s0.mem.getD (opPtr + 3) 0
  let lHalfV := bV / 2
  have hFramePres : ∀ {s s' : MiniState} {Mut' : ℕ → Prop}
      (hfr : MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 14) s0 s)
      (hfr' : MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 14) s s'),
      MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 14) s0 s' := fun hfr hfr' =>
    memFrame_frameMut_trans hfr hfr'
  let P0 : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 14 s0
      (tsqEnv bV opPtr xPtr 0 0 0 0 0 0 0 0 0 0 0) vs cs 0 s
  let P1 : MiniState → Prop := fun s => ∃ outPtr,
    s0.mem.length ≤ outPtr ∧ outPtr + 2 + 2 * bV < s.mem.length ∧
    FrameInv cfg (fun a => Mut a ∨ (outPtr ≤ a ∧ a < outPtr + (2 + 2 * bV))) dataBits witBits
      fp 14 s0 (tsqEnv bV opPtr xPtr outPtr 0 0 0 0 0 0 0 0 0 0) vs cs (2 + 2 * bV + 40) s
  have hAl : MiniStateOk lib
      (seqMini (tsqAllocExpr.compile 0) (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 3)))
      cfg dataBits witBits P0 P1 20 := by
    intro code_ hxt_
    exact miniStateOk_mono (P := P0) (Q := P1) (c' := 20)
      (fun _ h => h) (fun _ h => h) (by decide)
      (miniStateOk_allocSet (cfg := cfg) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
        (fp := fp) (K := 14) (s0 := s0) (vs := vs) (cs := cs) (P := P0) (Q := P1) (Δ := 0)
        (i := 3) (nE := tsqAllocExpr) (envOf := readEnv fp 14)
        (fun s hf => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hmc : tsqAllocExpr.memCost = 16 := rfl
          have hev : tsqAllocExpr.eval cfg witBits s.mem
              (tsqEnv bV opPtr xPtr 0 0 0 0 0 0 0 0 0 0 0) = 2 + 2 * bV := by
            simp [tsqAllocExpr, MiniExpr.eval, miniBinEval, tsqEnv]
          have hsf : tsqAllocExpr.safe cfg witBits s.mem
              (tsqEnv bV opPtr xPtr 0 0 0 0 0 0 0 0 0 0 0) :=
            ⟨by simp [isMiniBinOp], h2W, ⟨by simp [isMiniBinOp], h2W, trivial,
              by simp only [MiniBinSafe, MiniExpr.eval, tsqEnv]
                 exact lt_of_le_of_lt (by omega) hbW⟩,
              by simp only [MiniBinSafe, MiniExpr.eval, tsqEnv]; exact hbW⟩
          have hmm := hmmBud; dsimp only [tsqBodyMem, tsqStepMem] at hmm
          have hStep7 : 700 ≤ (bV + 1) * 700 := Nat.le_mul_of_pos_left 700 (Nat.succ_pos _)
          exact ⟨hf, hsf, by rw [hmc, hev]; have := hf.2.2; omega⟩)
        (fun s s' outPtr hf hsPtr hslen hf' _ => by
          have hupd : Function.update (tsqEnv bV opPtr xPtr 0 0 0 0 0 0 0 0 0 0 0) 3 outPtr =
              tsqEnv bV opPtr xPtr outPtr 0 0 0 0 0 0 0 0 0 0 := by
            funext j; fin_cases j <;> rfl
          rw [miniFrameOk_readEnv_eq hf.1] at hslen hf'
          rw [hupd] at hf'
          have hmc : tsqAllocExpr.memCost = 16 := rfl
          have hev : tsqAllocExpr.eval cfg witBits s.mem
              (tsqEnv bV opPtr xPtr 0 0 0 0 0 0 0 0 0 0 0) = 2 + 2 * bV := by
            simp [tsqAllocExpr, MiniExpr.eval, miniBinEval, tsqEnv]
          rw [hmc, hev] at hf'; rw [hev] at hslen
          exact ⟨outPtr, le_trans hf.2.1.1 hsPtr, by omega,
            hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩)) hxt_
  have hS0MemEq : ∀ {Mut' : ℕ → Prop} {env : Fin 14 → ℕ} {Δ s a},
      a < orig.mem.length → a ≠ cfg.M →
      FrameInv cfg Mut' dataBits witBits fp 14 s0 env vs cs Δ s →
      a < s.mem.length ∧ s.mem.getD a 0 = orig.mem.getD a 0 := by
    intro Mut' env Δ s a ha hneM hf
    have haS0 : a < s0.mem.length := lt_of_lt_of_le ha hfrOrig.1
    have hg0 := hfrOrig.2 a ha (fun h => h) hneM
    have hneF : ¬ (fp ≤ a ∧ a < fp + 14) := by omega
    have hg := hf.2.1.2 a haS0 hneF hneM
    refine ⟨lt_of_lt_of_le haS0 hf.2.1.1, ?_⟩
    rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD, hg0, ← List.getD_eq_getElem?_getD]
  let tag0 := orig.mem.getD opPtr 0
  let f1_0 := orig.mem.getD (opPtr + 1) 0
  let f2_0 := orig.mem.getD (opPtr + 2) 0
  let f3_0 := orig.mem.getD (opPtr + 3) 0
  let j1V := (1 - if tag0 < 2 then 1 else 0) * f1_0
  let j2V := (1 - if tag0 < 2 then 1 else 0) *
    ((if tag0 = 2 then 1 else 0) * f2_0 + (1 - if tag0 = 2 then 1 else 0) * f1_0)
  have hTagW : tag0 < 2 ^ cfg.W := (hop0.2.2.1 0 (by decide)).2
  have hf1W : f1_0 < 2 ^ cfg.W := (hop0.2.2.1 1 (by decide)).2
  have hf2W : f2_0 < 2 ^ cfg.W := (hop0.2.2.1 2 (by decide)).2
  have hf3W : f3_0 < 2 ^ cfg.W := (hop0.2.2.1 3 (by decide)).2
  have hj1W : j1V < 2 ^ cfg.W := by
    dsimp only [j1V]
    split_ifs <;>
      simp only [Nat.sub_self, Nat.zero_mul, Nat.one_mul, tsub_zero]
    · exact Nat.two_pow_pos cfg.W
    · exact hf1W
  have hj2W : j2V < 2 ^ cfg.W := by
    dsimp only [j2V]
    split_ifs <;>
      simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.one_mul, tsub_zero]
    · exact Nat.two_pow_pos cfg.W
    · exact Nat.two_pow_pos cfg.W
    · exact hf2W
    · exact hf1W
  have hj12Eq : resQ.1.1 = j1V ∧ resQ.2.1 = j2V := by
    have hopM := hop0.2.2.2
    cases op with
    | constBool v =>
      rcases hopM with ⟨h0, _, _, _⟩
      have htag0 : tag0 = 0 := h0
      simp [resQ, t5StageQueries, j1V, j2V, htag0]
    | inputVar idx =>
      rcases hopM with ⟨h0, _, _, _⟩
      have htag0 : tag0 = 1 := h0
      simp [resQ, t5StageQueries, j1V, j2V, htag0]
    | bivar j1 j2 t0 t1 t2 t3 =>
      rcases hopM with ⟨h0, h1, h2, _⟩
      have htag0 : tag0 = 2 := h0
      have hf1 : f1_0 = j1 := h1
      have hf2 : f2_0 = j2 := h2
      simp [resQ, t5StageQueries, j1V, j2V, htag0, hf1, hf2]
    | coordFold jPrev i lH =>
      rcases hopM with ⟨h0, h1, _, _⟩
      have htag0 : tag0 = 3 := h0
      have hf1 : f1_0 = jPrev := h1
      simp [resQ, t5StageQueries, j1V, j2V, htag0, hf1]
    | rebind jPrev mapIdx =>
      rcases hopM with ⟨h0, h1, _, _⟩
      have htag0 : tag0 = 4 := h0
      have hf1 : f1_0 = jPrev := h1
      simp [resQ, t5StageQueries, j1V, j2V, htag0, hf1]
    | project jPrev varIdx val =>
      rcases hopM with ⟨h0, h1, _, _⟩
      have htag0 : tag0 = 5 := h0
      have hf1 : f1_0 = jPrev := h1
      simp [resQ, t5StageQueries, j1V, j2V, htag0, hf1]
    | xorElim jPrev varIdx =>
      rcases hopM with ⟨h0, h1, _, _⟩
      have htag0 : tag0 = 6 := h0
      have hf1 : f1_0 = jPrev := h1
      simp [resQ, t5StageQueries, j1V, j2V, htag0, hf1]
  let q1At : ℕ → ℕ := fun idx => if h : idx < bV then resQ.1.2 ⟨idx, h⟩ else 0
  let q2At : ℕ → ℕ := fun idx => if h : idx < bV then resQ.2.2 ⟨idx, h⟩ else 0
  have hqAtW : ∀ idx, idx < bV → q1At idx < 2 ^ cfg.W ∧ q2At idx < 2 ^ cfg.W := by
    intro idx hidx
    dsimp only [q1At, q2At, resQ]; rw [dif_pos hidx, dif_pos hidx]
    cases op with
    | constBool _ => exact ⟨(hx0 idx hidx).2.2, (hx0 idx hidx).2.2⟩
    | inputVar _ => exact ⟨(hx0 idx hidx).2.2, (hx0 idx hidx).2.2⟩
    | bivar _ _ _ _ _ _ =>
      dsimp only [t5StageQueries]
      refine ⟨?_, ?_⟩
      · split_ifs
        · exact (hx0 idx hidx).2.2
        · exact Nat.two_pow_pos _
      · split_ifs with h1 h2
        · exact (hx0 (idx + bV / 2) h2).2.2
        · exact Nat.two_pow_pos _
        · exact Nat.two_pow_pos _
    | coordFold _ i lH =>
      dsimp only [t5StageQueries]
      refine ⟨by split_ifs <;> first | exact h0W | exact (hx0 idx hidx).2.2,
        by split_ifs <;> first | exact h1W | exact (hx0 idx hidx).2.2⟩
    | rebind _ mapIdx =>
      dsimp only [t5StageQueries]
      refine ⟨?_, (hx0 idx hidx).2.2⟩
      split_ifs with hs
      · exact (hx0 _ hs).2.2
      · exact h0W
    | project _ _ val =>
      dsimp only [t5StageQueries]
      refine ⟨?_, (hx0 idx hidx).2.2⟩
      split_ifs <;> first | exact h1W | exact h0W | exact (hx0 idx hidx).2.2
    | xorElim _ _ =>
      dsimp only [t5StageQueries]
      refine ⟨by split_ifs <;> first | exact h0W | exact (hx0 idx hidx).2.2,
        by split_ifs <;> first | exact h1W | exact (hx0 idx hidx).2.2⟩
  let headerRest :=
    seqMini (seqMini (tsqLoadTag.compile 0) (setLocalProg 0 4))
      (seqMini (seqMini (tsqLoadF1.compile 0) (setLocalProg 0 5))
        (seqMini (seqMini (tsqLoadF2.compile 0) (setLocalProg 0 6))
          (seqMini (seqMini (tsqLoadF3.compile 0) (setLocalProg 0 7))
            (seqMini (seqMini (tsqLHalfExpr.compile 0) (setLocalProg 0 8))
              (seqMini (seqMini (tsqJ1Expr.compile 0) (setLocalProg 0 10))
                (seqMini (seqMini (tsqJ2Expr.compile 0) (setLocalProg 0 11))
                  (seqMini (seqMini ((MiniExpr.var 3 : MiniExpr 14).compile 0)
                      (seqMini ((MiniExpr.var 10 : MiniExpr 14).compile 1) [⟨.store, 0⟩]))
                    (seqMini (seqMini ((MiniExpr.bin .add (.var 3) (.const 1) : MiniExpr
                      14).compile 0)
                        (seqMini ((MiniExpr.var 11 : MiniExpr 14).compile 1) [⟨.store, 0⟩]))
                      (seqMini ((MiniExpr.const 0 : MiniExpr 14).compile 0)
                        (setLocalProg 0 9))))))))))
  have hRestForOut : ∀ outPtr,
      MiniStateOk lib
        (seqMini headerRest (seqMini (whileMini (tsqLoopCond.compile 0) tsqLoopStep)
          (seqMini ((MiniExpr.var 3 : MiniExpr 14).compile 0) freeFrameProg)))
        cfg dataBits witBits
        (fun s => s0.mem.length ≤ outPtr ∧ outPtr + 2 + 2 * bV < s.mem.length ∧
          FrameInv cfg (fun a => Mut a ∨ (outPtr ≤ a ∧ a < outPtr + (2 + 2 * bV)))
            dataBits witBits fp 14 s0
            (tsqEnv bV opPtr xPtr outPtr 0 0 0 0 0 0 0 0 0 0) vs cs (2 + 2 * bV + 40) s)
        (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
          MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 14) s0 s' ∧
          s'.mem.length ≤ s0.mem.length + tsqBodyMem bV ∧
          T5StageQueriesPost cfg orig.mem [bV, opPtr, xPtr] s'.mem res)
        (tsqBodyTime bV - 20) := by
    intro outPtr
    let Mut' : ℕ → Prop := fun a => Mut a ∨ (outPtr ≤ a ∧ a < outPtr + (2 + 2 * bV))
    let St : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → MiniState → Prop := tsqSt cfg Mut' dataBits witBits fp s0
      vs cs bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV j1V j2V q1At q2At
    have hPresOut : ∀ {s s' : MiniState} {idx : ℕ},
        outPtr + 2 + 2 * bV < s.mem.length → cfg.minAddr ≤ outPtr →
        s.mem.getD outPtr 0 = j1V → s.mem.getD (outPtr + 1) 0 = j2V →
        (∀ j, j < idx →
          s.mem.getD (outPtr + 2 + j) 0 = q1At j ∧
          s.mem.getD (outPtr + 2 + bV + j) 0 = q2At j) →
        idx ≤ bV → MemFrame cfg.M (fun _ => False) s s' →
        outPtr + 2 + 2 * bV < s'.mem.length ∧
        s'.mem.getD outPtr 0 = j1V ∧ s'.mem.getD (outPtr + 1) 0 = j2V ∧
        (∀ j, j < idx →
          s'.mem.getD (outPtr + 2 + j) 0 = q1At j ∧
          s'.mem.getD (outPtr + 2 + bV + j) 0 = q2At j) := by
      intro s s' idx hsL hout hj1 hj2 hq hle hfr
      have hgeM := cfg.minAddr_ge
      have getEq : ∀ a, a < s.mem.length → a ≠ cfg.M → s'.mem.getD a 0 = s.mem.getD a 0 := by
        intro a ha hne
        have hg := hfr.2 a ha (fun h => h) hne
        rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
      refine ⟨lt_of_lt_of_le hsL hfr.1,
        by rw [getEq outPtr (by omega) (by omega), hj1],
        by rw [getEq (outPtr + 1) (by omega) (by omega), hj2],
        fun j hj => ⟨by rw [getEq (outPtr + 2 + j) (by omega) (by omega), (hq j hj).1],
          by rw [getEq (outPtr + 2 + bV + j) (by omega) (by omega), (hq j hj).2]⟩⟩
    have hPresOutF : ∀ {s s' : MiniState} {idx : ℕ},
        s0.mem.length ≤ outPtr → outPtr + 2 + 2 * bV < s.mem.length → cfg.minAddr ≤ outPtr →
        s.mem.getD outPtr 0 = j1V → s.mem.getD (outPtr + 1) 0 = j2V →
        (∀ j, j < idx →
          s.mem.getD (outPtr + 2 + j) 0 = q1At j ∧
          s.mem.getD (outPtr + 2 + bV + j) 0 = q2At j) →
        idx ≤ bV → MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 14) s s' →
        outPtr + 2 + 2 * bV < s'.mem.length ∧
        s'.mem.getD outPtr 0 = j1V ∧ s'.mem.getD (outPtr + 1) 0 = j2V ∧
        (∀ j, j < idx →
          s'.mem.getD (outPtr + 2 + j) 0 = q1At j ∧
          s'.mem.getD (outPtr + 2 + bV + j) 0 = q2At j) := by
      intro s s' idx hout hsL hmin hj1 hj2 hq hle hfr
      have hgeM := cfg.minAddr_ge
      have getEq : ∀ a, outPtr ≤ a → a < outPtr + 2 + 2 * bV → a < s.mem.length →
          a ≠ cfg.M → s'.mem.getD a 0 = s.mem.getD a 0 := by
        intro a ha1 ha2 haL hne
        have hneF : ¬ (fp ≤ a ∧ a < fp + 14) := by omega
        have hg := hfr.2 a haL hneF hne
        rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
      refine ⟨lt_of_lt_of_le hsL hfr.1,
        by rw [getEq outPtr le_rfl (by omega) (by omega) (by omega), hj1],
        by rw [getEq (outPtr + 1) (by omega) (by omega) (by omega) (by omega), hj2],
        fun j hj =>
          ⟨by rw [getEq (outPtr + 2 + j) (by omega) (by omega) (by omega) (by omega),
              (hq j hj).1],
           by rw [getEq (outPtr + 2 + bV + j) (by omega) (by omega) (by omega) (by omega),
              (hq j hj).2]⟩⟩
    let HPre := fun s => s0.mem.length ≤ outPtr ∧ outPtr + 2 + 2 * bV < s.mem.length ∧
      FrameInv cfg Mut' dataBits witBits fp 14 s0
        (tsqEnv bV opPtr xPtr outPtr 0 0 0 0 0 0 0 0 0 0) vs cs (2 + 2 * bV + 40) s
    let HPost := St 0 j1V j2V 0 0 (2 + 2 * bV + 316)
    have hBudHdr : s0.mem.length + (2 + 2 * bV + 350) + 700 ≤ cfg.maxMem := by
      have hmm := hmmBud; dsimp only [tsqBodyMem, tsqStepMem] at hmm
      have : 1 * 700 ≤ (bV + 1) * 700 := Nat.mul_le_mul_right _ (Nat.succ_pos _)
      omega
    have hHeader : MiniStateOk lib headerRest cfg dataBits witBits HPre HPost 200 := by
      let H1 := fun s => s0.mem.length ≤ outPtr ∧ outPtr + 2 + 2 * bV < s.mem.length ∧
        FrameInv cfg Mut' dataBits witBits fp 14 s0
          (tsqEnv bV opPtr xPtr outPtr tag0 0 0 0 0 0 0 0 0 0) vs cs (2 + 2 * bV + 60) s
      let H2 := fun s => s0.mem.length ≤ outPtr ∧ outPtr + 2 + 2 * bV < s.mem.length ∧
        FrameInv cfg Mut' dataBits witBits fp 14 s0
          (tsqEnv bV opPtr xPtr outPtr tag0 f1_0 0 0 0 0 0 0 0 0) vs cs (2 + 2 * bV + 84) s
      let H3 := fun s => s0.mem.length ≤ outPtr ∧ outPtr + 2 + 2 * bV < s.mem.length ∧
        FrameInv cfg Mut' dataBits witBits fp 14 s0
          (tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 0 0 0 0 0 0 0) vs cs (2 + 2 * bV + 108) s
      let H4 := fun s => s0.mem.length ≤ outPtr ∧ outPtr + 2 + 2 * bV < s.mem.length ∧
        FrameInv cfg Mut' dataBits witBits fp 14 s0
          (tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 0 0 0 0 0 0) vs cs (2 + 2 * bV + 132) s
      let H5 := fun s => s0.mem.length ≤ outPtr ∧ outPtr + 2 + 2 * bV < s.mem.length ∧
        FrameInv cfg Mut' dataBits witBits fp 14 s0
          (tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV 0 0 0 0 0) vs cs
          (2 + 2 * bV + 154) s
      let H6 := fun s => s0.mem.length ≤ outPtr ∧ outPtr + 2 + 2 * bV < s.mem.length ∧
        FrameInv cfg Mut' dataBits witBits fp 14 s0
          (tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV 0 j1V 0 0 0) vs cs
          (2 + 2 * bV + 190) s
      let H7 := fun s => s0.mem.length ≤ outPtr ∧ outPtr + 2 + 2 * bV < s.mem.length ∧
        FrameInv cfg Mut' dataBits witBits fp 14 s0
          (tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV 0 j1V j2V 0 0) vs cs
          (2 + 2 * bV + 268) s
      let H8 := fun s => s0.mem.length ≤ outPtr ∧ outPtr + 2 + 2 * bV < s.mem.length ∧
        s.mem.getD outPtr 0 = j1V ∧
        FrameInv cfg Mut' dataBits witBits fp 14 s0
          (tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV 0 j1V j2V 0 0) vs cs
          (2 + 2 * bV + 284) s
      let H9 := fun s => s0.mem.length ≤ outPtr ∧ outPtr + 2 + 2 * bV < s.mem.length ∧
        s.mem.getD outPtr 0 = j1V ∧ s.mem.getD (outPtr + 1) 0 = j2V ∧
        FrameInv cfg Mut' dataBits witBits fp 14 s0
          (tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV 0 j1V j2V 0 0) vs cs
          (2 + 2 * bV + 304) s
      have hST : MiniStateOk lib (seqMini (tsqLoadTag.compile 0) (setLocalProg 0 4))
          cfg dataBits witBits HPre H1 12 :=
        miniStateOk_mono (fun _ h => h) (fun _ h => h)
          (by have : tsqLoadTag.timeCost ≤ 7 := (by decide); omega)
          (miniStateOk_setVar (cfg := cfg) (Mut := Mut') (dataBits := dataBits)
            (witBits := witBits) (fp := fp) (K := 14) (s0 := s0) (vs := vs) (cs := cs)
            (i := 4) (e := tsqLoadTag) (envOf := readEnv fp 14) (Δ := 2 + 2 * bV + 40)
            (fun s ⟨_, _, hf⟩ => by
              rw [miniFrameOk_readEnv_eq hf.1]
              have hm0 := hS0MemEq (by have := hop0.1; omega) (hop0.2.2.1 0 (by decide)).1 hf
              have hmc : tsqLoadTag.memCost ≤ 10 := by decide
              have := hf.2.2
              exact ⟨hf, ⟨trivial, hm0.1, (hop0.2.2.1 0 (by decide)).1⟩, by omega⟩)
            (fun s s' ⟨hout, hlen, hf⟩ hf' hfr => by
              have hm0 := hS0MemEq (by have := hop0.1; omega) (hop0.2.2.1 0 (by decide)).1 hf
              have hev : tsqLoadTag.eval cfg witBits s.mem
                  (tsqEnv bV opPtr xPtr outPtr 0 0 0 0 0 0 0 0 0 0) = tag0 := hm0.2
              have hupd : Function.update (tsqEnv bV opPtr xPtr outPtr 0 0 0 0 0 0 0 0 0 0) 4
                  tag0 = tsqEnv bV opPtr xPtr outPtr tag0 0 0 0 0 0 0 0 0 0 := by
                funext j; fin_cases j <;> rfl
              rw [miniFrameOk_readEnv_eq hf.1, hev, hupd] at hf'
              have hmc : tsqLoadTag.memCost ≤ 10 := by decide
              exact ⟨hout, lt_of_lt_of_le hlen hfr.1, hf'.1, hf'.2.1,
                by have := hf'.2.2; omega⟩))
      have hSF1 : MiniStateOk lib (seqMini (tsqLoadF1.compile 0) (setLocalProg 0 5))
          cfg dataBits witBits H1 H2 14 :=
        miniStateOk_mono (fun _ h => h) (fun _ h => h)
          (by have : tsqLoadF1.timeCost ≤ 9 := (by decide); omega)
          (miniStateOk_setVar (cfg := cfg) (Mut := Mut') (dataBits := dataBits)
            (witBits := witBits) (fp := fp) (K := 14) (s0 := s0) (vs := vs) (cs := cs)
            (i := 5) (e := tsqLoadF1) (envOf := readEnv fp 14) (Δ := 2 + 2 * bV + 60)
            (fun s ⟨_, _, hf⟩ => by
              rw [miniFrameOk_readEnv_eq hf.1]
              have hm1 := hS0MemEq (by have := hop0.1; omega) (hop0.2.2.1 1 (by decide)).1 hf
              have h1W' : opPtr + 1 < 2 ^ cfg.W := by have := hop0.2.1; omega
              have hmc : tsqLoadF1.memCost ≤ 14 := by decide
              have := hf.2.2
              exact ⟨hf, ⟨⟨by simp [isMiniBinOp], trivial, h1W, h1W'⟩,
                hm1.1, (hop0.2.2.1 1 (by decide)).1⟩, by omega⟩)
            (fun s s' ⟨hout, hlen, hf⟩ hf' hfr => by
              have hm1 := hS0MemEq (by have := hop0.1; omega) (hop0.2.2.1 1 (by decide)).1 hf
              have hev : tsqLoadF1.eval cfg witBits s.mem
                  (tsqEnv bV opPtr xPtr outPtr tag0 0 0 0 0 0 0 0 0 0) = f1_0 := hm1.2
              have hupd : Function.update (tsqEnv bV opPtr xPtr outPtr tag0 0 0 0 0 0 0 0 0 0) 5
                  f1_0 = tsqEnv bV opPtr xPtr outPtr tag0 f1_0 0 0 0 0 0 0 0 0 := by
                funext j; fin_cases j <;> rfl
              rw [miniFrameOk_readEnv_eq hf.1, hev, hupd] at hf'
              have hmc : tsqLoadF1.memCost ≤ 14 := by decide
              exact ⟨hout, lt_of_lt_of_le hlen hfr.1, hf'.1, hf'.2.1,
                by have := hf'.2.2; omega⟩))
      have hSF2 : MiniStateOk lib (seqMini (tsqLoadF2.compile 0) (setLocalProg 0 6))
          cfg dataBits witBits H2 H3 14 :=
        miniStateOk_mono (fun _ h => h) (fun _ h => h)
          (by have : tsqLoadF2.timeCost ≤ 9 := (by decide); omega)
          (miniStateOk_setVar (cfg := cfg) (Mut := Mut') (dataBits := dataBits)
            (witBits := witBits) (fp := fp) (K := 14) (s0 := s0) (vs := vs) (cs := cs)
            (i := 6) (e := tsqLoadF2) (envOf := readEnv fp 14) (Δ := 2 + 2 * bV + 84)
            (fun s ⟨_, _, hf⟩ => by
              rw [miniFrameOk_readEnv_eq hf.1]
              have hm2 := hS0MemEq (by have := hop0.1; omega) (hop0.2.2.1 2 (by decide)).1 hf
              have h2W' : opPtr + 2 < 2 ^ cfg.W := by have := hop0.2.1; omega
              have hmc : tsqLoadF2.memCost ≤ 14 := by decide
              have := hf.2.2
              exact ⟨hf, ⟨⟨by simp [isMiniBinOp], trivial, h2W, h2W'⟩,
                hm2.1, (hop0.2.2.1 2 (by decide)).1⟩, by omega⟩)
            (fun s s' ⟨hout, hlen, hf⟩ hf' hfr => by
              have hm2 := hS0MemEq (by have := hop0.1; omega) (hop0.2.2.1 2 (by decide)).1 hf
              have hev : tsqLoadF2.eval cfg witBits s.mem
                  (tsqEnv bV opPtr xPtr outPtr tag0 f1_0 0 0 0 0 0 0 0 0) = f2_0 := hm2.2
              have hupd : Function.update (tsqEnv bV opPtr xPtr outPtr tag0 f1_0 0 0 0 0 0 0 0 0) 6
                  f2_0 = tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 0 0 0 0 0 0 0 := by
                funext j; fin_cases j <;> rfl
              rw [miniFrameOk_readEnv_eq hf.1, hev, hupd] at hf'
              have hmc : tsqLoadF2.memCost ≤ 14 := by decide
              exact ⟨hout, lt_of_lt_of_le hlen hfr.1, hf'.1, hf'.2.1,
                by have := hf'.2.2; omega⟩))
      have hSF3 : MiniStateOk lib (seqMini (tsqLoadF3.compile 0) (setLocalProg 0 7))
          cfg dataBits witBits H3 H4 14 :=
        miniStateOk_mono (fun _ h => h) (fun _ h => h)
          (by have : tsqLoadF3.timeCost ≤ 9 := (by decide); omega)
          (miniStateOk_setVar (cfg := cfg) (Mut := Mut') (dataBits := dataBits)
            (witBits := witBits) (fp := fp) (K := 14) (s0 := s0) (vs := vs) (cs := cs)
            (i := 7) (e := tsqLoadF3) (envOf := readEnv fp 14) (Δ := 2 + 2 * bV + 108)
            (fun s ⟨_, _, hf⟩ => by
              rw [miniFrameOk_readEnv_eq hf.1]
              have hm3 := hS0MemEq (by have := hop0.1; omega) (hop0.2.2.1 3 (by decide)).1 hf
              have h3W' : opPtr + 3 < 2 ^ cfg.W := by have := hop0.2.1; omega
              have hmc : tsqLoadF3.memCost ≤ 14 := by decide
              have := hf.2.2
              exact ⟨hf, ⟨⟨by simp [isMiniBinOp], trivial, h3W, h3W'⟩,
                hm3.1, (hop0.2.2.1 3 (by decide)).1⟩, by omega⟩)
            (fun s s' ⟨hout, hlen, hf⟩ hf' hfr => by
              have hm3 := hS0MemEq (by have := hop0.1; omega) (hop0.2.2.1 3 (by decide)).1 hf
              have hev : tsqLoadF3.eval cfg witBits s.mem
                  (tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 0 0 0 0 0 0 0) = f3_0 := hm3.2
              have hupd : Function.update (tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 0 0 0 0 0 0 0)
                  7 f3_0 = tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 0 0 0 0 0 0 := by
                funext j; fin_cases j <;> rfl
              rw [miniFrameOk_readEnv_eq hf.1, hev, hupd] at hf'
              have hmc : tsqLoadF3.memCost ≤ 14 := by decide
              exact ⟨hout, lt_of_lt_of_le hlen hfr.1, hf'.1, hf'.2.1,
                by have := hf'.2.2; omega⟩))
      have hSLH : MiniStateOk lib (seqMini (tsqLHalfExpr.compile 0) (setLocalProg 0 8))
          cfg dataBits witBits H4 H5 14 :=
        miniStateOk_mono (fun _ h => h) (fun _ h => h)
          (by have : tsqLHalfExpr.timeCost ≤ 9 := (by decide); omega)
          (miniStateOk_setVar (cfg := cfg) (Mut := Mut') (dataBits := dataBits)
            (witBits := witBits) (fp := fp) (K := 14) (s0 := s0) (vs := vs) (cs := cs)
            (i := 8) (e := tsqLHalfExpr) (envOf := readEnv fp 14) (Δ := 2 + 2 * bV + 132)
            (fun s ⟨_, _, hf⟩ => by
              rw [miniFrameOk_readEnv_eq hf.1]
              have hmc : tsqLHalfExpr.memCost ≤ 12 := by decide
              have := hf.2.2
              exact ⟨hf, ⟨by simp [isMiniBinOp], trivial, h2W, trivial⟩, by omega⟩)
            (fun s s' ⟨hout, hlen, hf⟩ hf' hfr => by
              have hupd : Function.update
                  (tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 0 0 0 0 0 0) 8 lHalfV =
                  tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV 0 0 0 0 0 := by
                funext j; fin_cases j <;> rfl
              rw [miniFrameOk_readEnv_eq hf.1] at hf'
              have hev : tsqLHalfExpr.eval cfg witBits s.mem
                  (tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 0 0 0 0 0 0) = lHalfV := by
                simp [tsqLHalfExpr, MiniExpr.eval, miniBinEval, tsqEnv, lHalfV]
              rw [hev, hupd] at hf'
              have hmc : tsqLHalfExpr.memCost ≤ 12 := by decide
              exact ⟨hout, lt_of_lt_of_le hlen hfr.1, hf'.1, hf'.2.1,
                by have := hf'.2.2; omega⟩))
      have hSJ1 : MiniStateOk lib (seqMini (tsqJ1Expr.compile 0) (setLocalProg 0 10))
          cfg dataBits witBits H5 H6 25 :=
        miniStateOk_mono (fun _ h => h) (fun _ h => h)
          (by have : tsqJ1Expr.timeCost ≤ 20 := (by decide); omega)
          (miniStateOk_setVar (cfg := cfg) (Mut := Mut') (dataBits := dataBits)
            (witBits := witBits) (fp := fp) (K := 14) (s0 := s0) (vs := vs) (cs := cs)
            (i := 10) (e := tsqJ1Expr) (envOf := readEnv fp 14) (Δ := 2 + 2 * bV + 154)
            (fun s ⟨_, _, hf⟩ => by
              rw [miniFrameOk_readEnv_eq hf.1]
              have hmc : tsqJ1Expr.memCost ≤ 26 := by decide
              have := hf.2.2
              refine ⟨hf, ⟨by simp [isMiniBinOp],
                ⟨by simp [isMiniBinOp], h1W, ⟨by simp [isMiniBinOp], trivial, h2W, trivial⟩,
                  trivial⟩,
                trivial, ?_⟩, by omega⟩
              dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval, tsqEnv]
              split_ifs <;> simp [*])
            (fun s s' ⟨hout, hlen, hf⟩ hf' hfr => by
              have hupd : Function.update
                  (tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV 0 0 0 0 0) 10 j1V =
                  tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV 0 j1V 0 0 0 := by
                funext j; fin_cases j <;> rfl
              rw [miniFrameOk_readEnv_eq hf.1] at hf'
              have hev : tsqJ1Expr.eval cfg witBits s.mem
                  (tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV 0 0 0 0 0) = j1V :=
                rfl
              rw [hev, hupd] at hf'
              have hmc : tsqJ1Expr.memCost ≤ 26 := by decide
              exact ⟨hout, lt_of_lt_of_le hlen hfr.1, hf'.1, hf'.2.1,
                by have := hf'.2.2; omega⟩))
      have hSJ2 : MiniStateOk lib (seqMini (tsqJ2Expr.compile 0) (setLocalProg 0 11))
          cfg dataBits witBits H6 H7 50 :=
        miniStateOk_mono (fun _ h => h) (fun _ h => h)
          (by have : tsqJ2Expr.timeCost ≤ 45 := (by decide); omega)
          (miniStateOk_setVar (cfg := cfg) (Mut := Mut') (dataBits := dataBits)
            (witBits := witBits) (fp := fp) (K := 14) (s0 := s0) (vs := vs) (cs := cs)
            (i := 11) (e := tsqJ2Expr) (envOf := readEnv fp 14) (Δ := 2 + 2 * bV + 190)
            (fun s ⟨_, _, hf⟩ => by
              rw [miniFrameOk_readEnv_eq hf.1]
              have hmc : tsqJ2Expr.memCost ≤ 68 := by decide
              have hMem := hf.2.2
              refine ⟨hf, ?_, by omega⟩
              by_cases hlt2 : tag0 < 2 <;> by_cases heq2 : tag0 = 2 <;>
                simp [tsqJ2Expr, MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval,
                  miniBinEval, tsqEnv, hlt2, heq2, h1W, h2W, hf1W, hf2W])
            (fun s s' ⟨hout, hlen, hf⟩ hf' hfr => by
              have hupd : Function.update
                  (tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV 0 j1V 0 0 0) 11 j2V =
                  tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV 0 j1V j2V 0 0 := by
                funext j; fin_cases j <;> rfl
              rw [miniFrameOk_readEnv_eq hf.1] at hf'
              have hev : tsqJ2Expr.eval cfg witBits s.mem
                  (tsqEnv bV opPtr xPtr outPtr tag0 f1_0 f2_0 f3_0 lHalfV 0 j1V 0 0 0) = j2V :=
                rfl
              rw [hev, hupd] at hf'
              have hmc : tsqJ2Expr.memCost ≤ 68 := by decide
              exact ⟨hout, lt_of_lt_of_le hlen hfr.1, hf'.1, hf'.2.1,
                by have := hf'.2.2; omega⟩))
      have hStJ1 : MiniStateOk lib
          (seqMini ((MiniExpr.var 3 : MiniExpr 14).compile 0)
            (seqMini ((MiniExpr.var 10 : MiniExpr 14).compile 1) [⟨.store, 0⟩]))
          cfg dataBits witBits H7 H8 12 :=
        miniStateOk_mono (fun _ h => h) (fun _ h => h)
          (by have : (MiniExpr.var 3 : MiniExpr 14).timeCost +
              (MiniExpr.var 10 : MiniExpr 14).timeCost + 1 ≤ 12 := (by decide); omega)
          (miniStateOk_store (cfg := cfg) (Mut := Mut') (dataBits := dataBits)
            (witBits := witBits) (fp := fp) (K := 14) (s0 := s0) (vs := vs) (cs := cs)
            (addrE := .var 3) (valE := .var 10) (envOf := readEnv fp 14)
            (Δ := 2 + 2 * bV + 268)
            (fun s ⟨hout, hlen, hf⟩ => by
              rw [miniFrameOk_readEnv_eq hf.1]
              have hMem := hf.2.2
              have hsMax : s.mem.length ≤ cfg.maxMem := by omega
              have houtW : outPtr < 2 ^ cfg.W :=
                lt_trans (by omega : outPtr < s.mem.length) (lt_of_le_of_lt hsMax cfg.hMaxW)
              have hma : (MiniExpr.var 3 : MiniExpr 14).memCost ≤ 8 := by decide
              have hmv : (MiniExpr.var 10 : MiniExpr 14).memCost ≤ 8 := by decide
              refine ⟨hf, trivial, trivial, by omega, ?_⟩
              change Mut' outPtr ∧ ¬ (fp ≤ outPtr ∧ outPtr < fp + 14) ∧
                s0.mem.length ≤ outPtr ∧ outPtr < s.mem.length
              exact ⟨Or.inr ⟨le_rfl, by omega⟩, by omega, hout, by omega⟩)
            (fun s s' ⟨hout, hlen, hf⟩ hf' _ hother hset => by
              rw [miniFrameOk_readEnv_eq hf.1] at hf' hset hother
              dsimp only [MiniExpr.eval] at hset hother
              change s'.mem[outPtr]? = some j1V at hset
              have hma : (MiniExpr.var 3 : MiniExpr 14).memCost ≤ 8 := by decide
              have hmv : (MiniExpr.var 10 : MiniExpr 14).memCost ≤ 8 := by decide
              have hlen' : outPtr + 2 + 2 * bV < s'.mem.length := by
                have hlt1 : s.mem.length - 1 < s.mem.length := by omega
                have hneA : s.mem.length - 1 ≠ outPtr := by omega
                have hneM : s.mem.length - 1 ≠ cfg.M := by
                  have := hf.1.2.1; have := cfg.minAddr_ge; omega
                have hg := hother (s.mem.length - 1) hlt1 hneA hneM
                have hsome : (s'.mem[s.mem.length - 1]?).isSome := by
                  rw [hg]; exact Option.isSome_of_mem (List.getElem?_eq_getElem hlt1)
                have hgt := (Option.isSome_iff_exists.mp hsome).choose_spec
                have hlt2 := getElem?_some_lt hgt
                omega
              exact ⟨hout, hlen', getElem?_some_getD hset, hf'.1, hf'.2.1,
                by have := hf'.2.2; omega⟩))
      have hStJ2 : MiniStateOk lib
          (seqMini ((MiniExpr.bin .add (.var 3) (.const 1) : MiniExpr 14).compile 0)
            (seqMini ((MiniExpr.var 11 : MiniExpr 14).compile 1) [⟨.store, 0⟩]))
          cfg dataBits witBits H8 H9 15 :=
        miniStateOk_mono (fun _ h => h) (fun _ h => h)
          (by have : (MiniExpr.bin .add (.var 3) (.const 1) : MiniExpr 14).timeCost +
              (MiniExpr.var 11 : MiniExpr 14).timeCost + 1 ≤ 15 := (by decide); omega)
          (miniStateOk_store (cfg := cfg) (Mut := Mut') (dataBits := dataBits)
            (witBits := witBits) (fp := fp) (K := 14) (s0 := s0) (vs := vs) (cs := cs)
            (addrE := .bin .add (.var 3) (.const 1)) (valE := .var 11) (envOf := readEnv fp 14)
            (Δ := 2 + 2 * bV + 284)
            (fun s ⟨hout, hlen, hj1, hf⟩ => by
              rw [miniFrameOk_readEnv_eq hf.1]
              have hMem := hf.2.2
              have hsMax : s.mem.length ≤ cfg.maxMem := by omega
              have hout1W : outPtr + 1 < 2 ^ cfg.W :=
                lt_trans (by omega : outPtr + 1 < s.mem.length) (lt_of_le_of_lt hsMax cfg.hMaxW)
              have hma : (MiniExpr.bin .add (.var 3) (.const 1) : MiniExpr 14).memCost ≤ 12 := by
                decide
              have hmv : (MiniExpr.var 11 : MiniExpr 14).memCost ≤ 8 := by decide
              refine ⟨hf, ⟨by simp [isMiniBinOp], trivial, h1W, hout1W⟩, trivial, by omega, ?_⟩
              change Mut' (outPtr + 1) ∧ ¬ (fp ≤ outPtr + 1 ∧ outPtr + 1 < fp + 14) ∧
                s0.mem.length ≤ outPtr + 1 ∧ outPtr + 1 < s.mem.length
              exact ⟨Or.inr ⟨by omega, by omega⟩, by omega, by omega, by omega⟩)
            (fun s s' ⟨hout, hlen, hj1, hf⟩ hf' _ hother hset => by
              rw [miniFrameOk_readEnv_eq hf.1] at hf' hset hother
              dsimp only [MiniExpr.eval, miniBinEval, tsqEnv] at hset hother
              change s'.mem[outPtr + 1]? = some j2V at hset
              have hma : (MiniExpr.bin .add (.var 3) (.const 1) : MiniExpr 14).memCost ≤ 12 := by
                decide
              have hmv : (MiniExpr.var 11 : MiniExpr 14).memCost ≤ 8 := by decide
              have hneM : outPtr ≠ cfg.M := by have := cfg.minAddr_ge; omega
              have hg0 := hother outPtr (by omega) (by omega) hneM
              have hj1' : s'.mem.getD outPtr 0 = j1V := by
                rw [List.getD_eq_getElem?_getD, hg0, ← List.getD_eq_getElem?_getD, hj1]
              have hlen' : outPtr + 2 + 2 * bV < s'.mem.length := by
                have hlt1 : s.mem.length - 1 < s.mem.length := by omega
                have hneA : s.mem.length - 1 ≠ outPtr + 1 := by omega
                have hneM' : s.mem.length - 1 ≠ cfg.M := by
                  have := hf.1.2.1; have := cfg.minAddr_ge; omega
                have hg := hother (s.mem.length - 1) hlt1 hneA hneM'
                have hsome : (s'.mem[s.mem.length - 1]?).isSome := by
                  rw [hg]; exact Option.isSome_of_mem (List.getElem?_eq_getElem hlt1)
                have hgt := (Option.isSome_iff_exists.mp hsome).choose_spec
                have hlt2 := getElem?_some_lt hgt
                omega
              exact ⟨hout, hlen', hj1', getElem?_some_getD hset, hf'.1, hf'.2.1,
                by have := hf'.2.2; omega⟩))
      have hSIdx : MiniStateOk lib
          (seqMini ((MiniExpr.const 0 : MiniExpr 14).compile 0) (setLocalProg 0 9))
          cfg dataBits witBits H9 HPost 10 :=
        miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
          (miniStateOk_setVar (cfg := cfg) (Mut := Mut') (dataBits := dataBits)
            (witBits := witBits) (fp := fp) (K := 14) (s0 := s0) (vs := vs) (cs := cs)
            (i := 9) (e := .const 0) (envOf := readEnv fp 14) (Δ := 2 + 2 * bV + 304)
            (fun s ⟨_, _, _, _, hf⟩ => by
              rw [miniFrameOk_readEnv_eq hf.1]
              have hmc : (MiniExpr.const 0 : MiniExpr 14).memCost ≤ 2 := by decide
              have := hf.2.2; exact ⟨hf, h0W, by omega⟩)
            (fun s s' ⟨hout, hlen, hj1, hj2, hf⟩ hf' hfr => by
              dsimp only [MiniExpr.eval] at hf'
              rw [miniFrameOk_readEnv_eq hf.1,
                (tsqEnv_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.1] at hf'
              have hmc : (MiniExpr.const 0 : MiniExpr 14).memCost ≤ 2 := by decide
              have hp :=
                hPresOutF hout hlen (by have := hf.1.2.1; omega) hj1 hj2
                  (fun _ hj => absurd hj (Nat.not_lt_zero _)) (Nat.zero_le _) hfr
              exact ⟨hout, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hf'.1, hf'.2.1,
                by have := hf'.2.2; omega⟩))
      intro code_ hxt_
      exact miniStateOk_mono (c' := 200) (fun _ h => h) (fun _ h => h) (by omega)
        (miniStateOk_seq hST (miniStateOk_seq hSF1 (miniStateOk_seq hSF2 (miniStateOk_seq hSF3
          (miniStateOk_seq hSLH (miniStateOk_seq hSJ1 (miniStateOk_seq hSJ2
            (miniStateOk_seq hStJ1 (miniStateOk_seq hStJ2 hSIdx))))))))) hxt_
    let LoopInv : MiniState → Prop := fun s =>
      ∃ idx v1 v2 xi src, idx ≤ bV ∧ St idx v1 v2 xi src (2 + 2 * bV + 316 + idx * tsqStepMem) s
    let LoopPre : MiniState → Prop := fun s =>
      ∃ idx v1 v2 xi src, idx < bV ∧
        St idx v1 v2 xi src (2 + 2 * bV + 316 + idx * tsqStepMem + 18) s
    let LoopPost : MiniState → Prop := fun s =>
      ∃ v1 v2 xi src, St bV v1 v2 xi src (2 + 2 * bV + 316 + bV * tsqStepMem + 18) s
    let LoopVar : MiniState → ℕ := fun s => bV - readEnv fp 14 s 9
    have hLoopIter : ∀ (idx v1 v2 xi src : ℕ), idx < bV →
        MiniStateOk lib tsqLoopStep cfg dataBits witBits
          (St idx v1 v2 xi src (2 + 2 * bV + 316 + idx * tsqStepMem + 18))
          (fun s => LoopInv s ∧ LoopVar s < bV - idx) tsqStepTime :=
      fun idx v1_0 v2_0 xi_0 src_0 hidx =>
        t5StageQueries_loopIter hfpMin hfpS0 h0W h1W h2W h3W h4W h5W h6W hbW hxW hmmBud hop0 hx0
          rfl rfl rfl rfl rfl (hS0MemEq (Mut' := Mut'))
          (fun j hj => ⟨Or.inr ⟨by omega, by omega⟩, Or.inr ⟨by omega, by omega⟩⟩)
          (fun j hj => by dsimp only [q1At, q2At]; rw [dif_pos hj, dif_pos hj]; exact ⟨rfl, rfl⟩)
          hqAtW hPresOut hPresOutF idx v1_0 v2_0 xi_0 src_0 hidx
    have hLoop : MiniStateOk lib (whileMini (tsqLoopCond.compile 0) tsqLoopStep)
        cfg dataBits witBits HPost LoopPost ((bV + 1) * (tsqStepTime + 20)) := by
      intro code_ hxt_
      exact (miniExecBlockOk_mono (Pre' := HPost) (Post' := fun _ s' => LoopPost s')
        (Cost' := fun _ => (bV + 1) * (tsqStepTime + 20))
        (fun s ⟨hout, hlen, hj1, hj2, hq, hf⟩ =>
          ⟨0, j1V, j2V, 0, 0, Nat.zero_le _, hout, hlen, hj1, hj2, hq,
            hf.1, hf.2.1, by simpa using hf.2.2⟩)
        (fun _ _ _ h => h)
        (fun s ⟨_, _, _, _, _, hf⟩ => by
          have hvar : LoopVar s = bV := by
            dsimp only [LoopVar]; rw [miniFrameOk_readEnv_eq hf.1]; rfl
          have hct : tsqLoopCond.timeCost = 9 := rfl
          rw [hvar, hct]; exact Nat.mul_le_mul_left _ (by omega))
        (miniStateOk_whileExpr (lib := lib) (Inv := LoopInv) (BodyPre := LoopPre)
          (Post := LoopPost) (Var := LoopVar) (envOf := readEnv fp 14) (condE := tsqLoopCond)
          (BBodyMax := tsqStepTime) (vs := vs) (cs := cs)
          (fun s ⟨idx, v1, v2, xi, src, hle, _, _, _, _, _, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hmc : tsqLoopCond.memCost ≤ 18 := by decide
            have hmm := hmmBud; dsimp only [tsqBodyMem, tsqStepMem] at hmm
            have hMul : idx * 700 ≤ bV * 700 := Nat.mul_le_mul_right _ hle
            have hExp : (bV + 1) * 700 = bV * 700 + 700 := by ring
            have := hf.2.2; dsimp only [tsqStepMem] at this
            exact ⟨hf.1, ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩, by omega⟩)
          (fun {codeW} hextW {offW msW bW remW} hcW hrelW hlenW hpcW
              ⟨idx, v1, v2, xi, src, hlt, hp⟩ hcontW =>
            hLoopIter idx v1 v2 xi src hlt hextW hcW hrelW hlenW hpcW hp
              fun s1 hpc1 ⟨hinv1, hvar1⟩ => hcontW s1 hpc1 ⟨hinv1, by
                dsimp only [LoopVar] at hvar1 ⊢
                rw [miniFrameOk_readEnv_eq hp.2.2.2.2.2.1]; exact hvar1⟩)
          (fun s s1 ⟨idx, v1, v2, xi, src, hle, hout, hlen, hj1, hj2, hq, hf⟩
              hfr hml hfs hcz => by
            rw [miniFrameOk_readEnv_eq hf.1] at hcz hfs
            have hge : bV ≤ idx := by
              change (if idx < bV then 1 else 0) = 0 at hcz
              by_contra hn; exact absurd ((if_pos (by omega : idx < bV)).symm.trans hcz) (by decide)
            have hEq : idx = bV := by omega
            subst hEq
            have hp := hPresOut hlen (by omega) hj1 hj2 hq le_rfl hfr
            have hmc : tsqLoopCond.memCost ≤ 18 := by decide
            exact ⟨v1, v2, xi, src, hout, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hfs,
              memFrame_false_to_frameMut hf.2.1 hfr, by have := hf.2.2; omega⟩)
          (fun s s1 ⟨idx, v1, v2, xi, src, hle, hout, hlen, hj1, hj2, hq, hf⟩
              hfr hml hfs hcnz => by
            rw [miniFrameOk_readEnv_eq hf.1] at hcnz hfs
            have hlt : idx < bV := by
              change (if idx < bV then 1 else 0) ≠ 0 at hcnz
              by_contra hn; exact hcnz (if_neg hn)
            have hp := hPresOut hlen (by omega) hj1 hj2 hq hle hfr
            have hmc : tsqLoopCond.memCost ≤ 18 := by decide
            have hv : LoopVar s1 = LoopVar s := by
              dsimp only [LoopVar]; rw [miniFrameOk_readEnv_eq hfs, miniFrameOk_readEnv_eq hf.1]
            exact ⟨⟨idx, v1, v2, xi, src, hlt, hout, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hfs,
              memFrame_false_to_frameMut hf.2.1 hfr, by have := hf.2.2; omega⟩, by omega⟩)
          (fun _ _ _ ⟨idx, _, _, _, _, hle, _, _, _, _, _, hf⟩ => by
            have hmm := hmmBud; dsimp only [tsqBodyMem, tsqStepMem] at hmm
            have hMul : idx * 700 ≤ bV * 700 := Nat.mul_le_mul_right _ hle
            have hExp : (bV + 1) * 700 = bV * 700 + 700 := by ring
            have := hf.2.2; dsimp only [tsqStepMem] at this
            exact ⟨hf.1.1.hLen, by omega⟩)
          (fun _ p ⟨idx, v1, v2, xi, src, hle, hout, hlen, hj1, hj2, hq, hf⟩ =>
            ⟨idx, v1, v2, xi, src, hle, hout, hlen, hj1, hj2, hq, frameInv_with_pc p hf⟩)
          (fun _ _ => rfl)
          (fun _ p ⟨idx, v1, v2, xi, src, hlt, hout, hlen, hj1, hj2, hq, hf⟩ =>
            ⟨idx, v1, v2, xi, src, hlt, hout, hlen, hj1, hj2, hq, frameInv_with_pc p hf⟩)
          (fun _ p ⟨v1, v2, xi, src, hout, hlen, hj1, hj2, hq, hf⟩ =>
            ⟨v1, v2, xi, src, hout, hlen, hj1, hj2, hq, frameInv_with_pc p hf⟩)
          (fun s ⟨idx, _, _, _, _, hle, _, _, _, _, _, hf⟩ => by
            dsimp only [LoopVar, tsqEnv]; rw [miniFrameOk_readEnv_eq hf.1]
            dsimp only [tsqEnv]; omega))) hxt_
    have hRet : MiniStateOk lib
        (seqMini ((MiniExpr.var 3 : MiniExpr 14).compile 0) freeFrameProg)
        cfg dataBits witBits LoopPost
        (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
          MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 14) s0 s' ∧
          s'.mem.length ≤ s0.mem.length + tsqBodyMem bV ∧
          T5StageQueriesPost cfg orig.mem [bV, opPtr, xPtr] s'.mem res) 10 := by
      let RetP :=
        fun v1 v2 xi src s => St bV v1 v2 xi src (2 + 2 * bV + 316 + bV * tsqStepMem + 18) s
      have hextR : ∀ v1 v2 xi src, MiniStateOk lib
          (seqMini ((MiniExpr.var 3 : MiniExpr 14).compile 0) freeFrameProg)
          cfg dataBits witBits (RetP v1 v2 xi src)
          (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
            MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 14) s0 s' ∧
            s'.mem.length ≤ s0.mem.length + tsqBodyMem bV ∧
            T5StageQueriesPost cfg orig.mem [bV, opPtr, xPtr] s'.mem res) 10 :=
        by
        intro v1 v2 xi src code_ hxt_
        exact miniStateOk_mono (c' := 10)
          (fun _ h => h)
          (fun s' ⟨res, hok, hfr0, hml0, hpost⟩ => ⟨res, hok, hfr0, by
            have hmc : (MiniExpr.var 3 : MiniExpr 14).memCost = 8 := rfl
            dsimp only [tsqBodyMem, tsqStepMem] at hml0 ⊢
            have hExp : (bV + 1) * 700 = bV * 700 + 700 := by ring
            omega, hpost⟩) (by decide)
          (miniStateOk_returnExpr_shrink_pres (OrigMut := Mut) (Mut := Mut')
            (e := .var 3) (envOf := readEnv fp 14)
            (PostMem := fun _ => T5StageQueriesPost cfg orig.mem) (args := [bV, opPtr, xPtr])
            (Δ := 2 + 2 * bV + 316 + bV * tsqStepMem + 18)
            (fun a ha => Or.inl ha) hMutB
            (fun s ⟨_, _, _, _, _, hf⟩ => by
              rw [miniFrameOk_readEnv_eq hf.1]
              have hmc : (MiniExpr.var 3 : MiniExpr 14).memCost ≤ 8 := by decide
              have hmm := hmmBud; dsimp only [tsqBodyMem, tsqStepMem] at hmm
              have hExp : (bV + 1) * 700 = bV * 700 + 700 := by ring
              have := hf.2.2; dsimp only [tsqStepMem] at this
              exact ⟨hf, trivial, by omega⟩)
            (fun s s' ⟨hout, hlen, hj1, hj2, hq, hf⟩ _ hfrSelf hml' => by
              have hp := hPresOut hlen (by have := hf.1.2.1; omega) hj1 hj2 hq le_rfl hfrSelf
              have hev : (MiniExpr.var 3 : MiniExpr 14).eval cfg witBits s.mem (readEnv fp 14 s) =
                  outPtr := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
              rw [hev]
              have hmc : (MiniExpr.var 3 : MiniExpr 14).memCost ≤ 8 := by decide
              have hmm := hmmBud; dsimp only [tsqBodyMem, tsqStepMem] at hmm
              have hExp : (bV + 1) * 700 = bV * 700 + 700 := by ring
              dsimp only [tsqStepMem] at hml'
              have hMax' : s'.mem.length ≤ cfg.maxMem := by omega
              have hMin : cfg.minAddr ≤ outPtr := by omega
              have houtW : outPtr + 2 + 2 * bV < 2 ^ cfg.W :=
                lt_trans (by omega : outPtr + 2 + 2 * bV < s'.mem.length)
                  (lt_of_le_of_lt hMax' cfg.hMaxW)
              refine ⟨bV, opPtr, xPtr, outPtr, rfl, rfl, hMin, hp.1, houtW,
                fun u hu => ⟨by omega, by have := cfg.minAddr_ge; omega⟩, fun op' hop' _ => ?_⟩
              have hopEq : op' = op := t5OpMemOk_unique hop' hop0
              subst hopEq
              refine ⟨hp.2.1.trans hj12Eq.1.symm, hp.2.2.1.trans hj12Eq.2.symm,
                fun j hj => ⟨(hp.2.2.2 j hj).1.trans (by dsimp only [q1At]; rw [dif_pos hj]),
                  by rw [(hp.2.2.2 j hj).1]; exact (hqAtW j hj).1⟩,
                fun j hj => ⟨(hp.2.2.2 j hj).2.trans (by dsimp only [q2At]; rw [dif_pos hj]),
                  by rw [(hp.2.2.2 j hj).2]; exact (hqAtW j hj).2⟩⟩)) hxt_
      intro code' hext' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨v1, v2, xi, src, hp⟩ hcont'
      exact hextR v1 v2 xi src hext' hc' hrel' hlen' hpc' hp hcont'
    intro code_ hxt_
    exact miniStateOk_mono (c' := tsqBodyTime bV - 20) (fun _ h => h) (fun _ h => h)
      (by dsimp only [tsqBodyTime]; omega)
      (miniStateOk_seq hHeader (miniStateOk_seq hLoop hRet)) hxt_
  have hBodyAll : MiniStateOk lib tsqBody cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 14 s0
          (tsqEnv bV opPtr xPtr 0 0 0 0 0 0 0 0 0 0 0) vs cs 0 s)
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 14) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + bodyMem [bV, opPtr, xPtr] ∧
        T5StageQueriesPost cfg orig.mem [bV, opPtr, xPtr] s'.mem res)
      (bodyTime [bV, opPtr, xPtr]) :=
    t5_monoCast
      (miniStateOk_seq hAl (fun {code'} hext' off' ms' b' rem' hc' hrel' hlen' hpc'
        ⟨outPtr, hp⟩ hcont' =>
        hRestForOut outPtr hext' hc' hrel' hlen' hpc' hp hcont'))
      (by dsimp only [tsqBody, headerRest]; simp only [t5_seqMini_assoc])
      (fun _ h => h) (fun _ h => h)
      (by
        dsimp only [bodyTime, tsqBodyTime, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some]
        omega)
  exact hBodyAll hext hc hrel hlen hpc hf0 hcont

end T5StageQueries

section EvalT5StageRule

/-- Compute `evalT5StageRule irred m b op x qReply1 qReply2` using `gfMulOff`.
Locals (`K = 15`): `0: irred`, `1: m`, `2: b`, `3: opPtr`, `4: xPtr`, `5: r1`, `6: r2`,
`7: tag`, `8: f1`, `9: f2`, `10: f3`, `11: acc`, `12: xi/n1`, `13: n2`, `14: term`. -/
def etsrLoadTag : MiniExpr 15 := .load (.var 3)
def etsrLoadF1 : MiniExpr 15 := .load (.bin .add (.var 3) (.const 1))
def etsrLoadF2 : MiniExpr 15 := .load (.bin .add (.var 3) (.const 2))
def etsrLoadF3 : MiniExpr 15 := .load (.bin .add (.var 3) (.const 3))
def etsrCondTag (t : ℕ) : MiniExpr 15 := .bin .eq (.var 7) (.const t)
def etsrCondTag45 : MiniExpr 15 :=
  .bin .bor (.bin .eq (.var 7) (.const 4)) (.bin .eq (.var 7) (.const 5))

def etsrMulXor (gfMulOff bitMask : ℕ) (aE bE : MiniExpr 15) : List MiniInstr :=
  let cond : MiniExpr 15 := .bin .band (.var 10) (.const bitMask)
  let callMul := seqMini (compileArgs 0 [.var 0, .var 1, aE, bE])
    (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 14))
  let xorAcc := seqMini ((MiniExpr.bin .bxor (.var 11) (.var 14) : MiniExpr 15).compile 0)
    (setLocalProg 0 11)
  seqMini (cond.compile 0) (ifJzMini [] (seqMini callMul xorAcc))

def etsrLoadX (idxReg : Fin 15) : List MiniInstr :=
  let c : MiniExpr 15 := .bin .lt (.var idxReg) (.var 2)
  let ld : MiniExpr 15 := .load (.bin .add (.var 4) (.var idxReg))
  seqMini (c.compile 0)
    (ifJzMini (seqMini ((MiniExpr.const 0 : MiniExpr 15).compile 0) (setLocalProg 0 12))
      (seqMini (ld.compile 0) (setLocalProg 0 12)))

def etsrTag2Body (gfMulOff : ℕ) : List MiniInstr :=
  let sn1 := seqMini ((MiniExpr.bin .bxor (.const 1) (.var 5) : MiniExpr 15).compile 0)
    (setLocalProg 0 12)
  let sn2 := seqMini ((MiniExpr.bin .bxor (.const 1) (.var 6) : MiniExpr 15).compile 0)
    (setLocalProg 0 13)
  let p00 := etsrMulXor gfMulOff 1 (.var 12) (.var 13)
  let p01 := etsrMulXor gfMulOff 2 (.var 12) (.var 6)
  let p10 := etsrMulXor gfMulOff 4 (.var 5) (.var 13)
  let p11 := etsrMulXor gfMulOff 8 (.var 5) (.var 6)
  seqMini sn1 (seqMini sn2 (seqMini p00 (seqMini p01 (seqMini p10 p11))))

def etsrTag3Body (gfMulOff : ℕ) : List MiniInstr :=
  let ld := etsrLoadX ⟨9, by decide⟩
  let sNx := seqMini ((MiniExpr.bin .bxor (.const 1) (.var 12) : MiniExpr 15).compile 0)
    (setLocalProg 0 13)
  let m1 := seqMini (compileArgs 0 ([.var 0, .var 1, .var 13, .var 5] : List (MiniExpr 15)))
    (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 14))
  let sA := seqMini ((MiniExpr.var 14 : MiniExpr 15).compile 0) (setLocalProg 0 11)
  let m2 := seqMini (compileArgs 0 ([.var 0, .var 1, .var 12, .var 6] : List (MiniExpr 15)))
    (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 14))
  let xA := seqMini ((MiniExpr.bin .bxor (.var 11) (.var 14) : MiniExpr 15).compile 0)
    (setLocalProg 0 11)
  seqMini ld (seqMini sNx (seqMini m1 (seqMini sA (seqMini m2 xA))))

def evalT5StageRuleBody (gfMulOff : ℕ) : List MiniInstr :=
  let sT := seqMini (etsrLoadTag.compile 0) (setLocalProg 0 7)
  let sF1 := seqMini (etsrLoadF1.compile 0) (setLocalProg 0 8)
  let sF2 := seqMini (etsrLoadF2.compile 0) (setLocalProg 0 9)
  let sF3 := seqMini (etsrLoadF3.compile 0) (setLocalProg 0 10)
  let sAcc := seqMini ((MiniExpr.const 0 : MiniExpr 15).compile 0) (setLocalProg 0 11)
  let b0 := seqMini ((etsrCondTag 0).compile 0)
    (ifJzMini [] (seqMini ((MiniExpr.var 8 : MiniExpr 15).compile 0) (setLocalProg 0 11)))
  let b1 := seqMini ((etsrCondTag 1).compile 0)
    (ifJzMini [] (seqMini (etsrLoadX ⟨8, by decide⟩)
      (seqMini ((MiniExpr.var 12 : MiniExpr 15).compile 0) (setLocalProg 0 11))))
  let b2 := seqMini ((etsrCondTag 2).compile 0) (ifJzMini [] (etsrTag2Body gfMulOff))
  let b3 := seqMini ((etsrCondTag 3).compile 0) (ifJzMini [] (etsrTag3Body gfMulOff))
  let b45 := seqMini (etsrCondTag45.compile 0)
    (ifJzMini [] (seqMini ((MiniExpr.var 5 : MiniExpr 15).compile 0) (setLocalProg 0 11)))
  let b6 := seqMini ((etsrCondTag 6).compile 0)
    (ifJzMini [] (seqMini ((MiniExpr.bin .bxor (.var 5) (.var 6) : MiniExpr 15).compile 0)
      (setLocalProg 0 11)))
  let ret := seqMini ((MiniExpr.var 11 : MiniExpr 15).compile 0) freeFrameProg
  seqMini sT (seqMini sF1 (seqMini sF2 (seqMini sF3 (seqMini sAcc
    (seqMini b0 (seqMini b1 (seqMini b2 (seqMini b3 (seqMini b45 (seqMini b6 ret))))))))))

def evalT5StageRuleCode (gfMulOff : ℕ) : List MiniInstr :=
  seqMini (allocFrameProg 7 15) (evalT5StageRuleBody gfMulOff)

def etsrBodyMem (m : ℕ) : ℕ := 2300 * m + 3600
def etsrBodyTime (m : ℕ) : ℕ := 1250 * m + 2400
def etsrMem (m : ℕ) : ℕ := 15 + 4 + 14 * 7 + etsrBodyMem m
def etsrTime (m : ℕ) : ℕ := 2 + 6 * 7 + etsrBodyTime m

def etsrEnv (irred m b opPtr xPtr r1 r2 tag f1 f2 f3 acc xi n2 term : ℕ) : Fin 15 → ℕ
  | ⟨0, _⟩ => irred
  | ⟨1, _⟩ => m
  | ⟨2, _⟩ => b
  | ⟨3, _⟩ => opPtr
  | ⟨4, _⟩ => xPtr
  | ⟨5, _⟩ => r1
  | ⟨6, _⟩ => r2
  | ⟨7, _⟩ => tag
  | ⟨8, _⟩ => f1
  | ⟨9, _⟩ => f2
  | ⟨10, _⟩ => f3
  | ⟨11, _⟩ => acc
  | ⟨12, _⟩ => xi
  | ⟨13, _⟩ => n2
  | ⟨14, _⟩ => term

def EvalT5StageRulePre (cfg : MiniCfg) (m0 : List ℕ) (args : List ℕ) : Prop :=
  ∃ irred m b opPtr xPtr r1 r2 op,
    args = [irred, m, b, opPtr, xPtr, r1, r2] ∧
    0 < m ∧ 2 * m + 1 < cfg.W ∧ 2 ^ m ≤ irred ∧ irred < 2 ^ (m + 1) ∧
    r1 < 2 ^ m ∧ r2 < 2 ^ m ∧ xPtr + b < 2 ^ cfg.W ∧
    T5OpMemOk cfg m0 opPtr op ∧
    ∀ j, j < b → xPtr + j < m0.length ∧ xPtr + j ≠ cfg.M ∧ m0.getD (xPtr + j) 0 < 2 ^ m

def EvalT5StageRulePost (cfg : MiniCfg) (m0 args _m' res : List ℕ) : Prop :=
  ∃ irred m b opPtr xPtr r1 r2 val,
    args = [irred, m, b, opPtr, xPtr, r1, r2] ∧ res = [val] ∧ val < 2 ^ m ∧
    ∀ op : T5StageOp, T5OpMemOk cfg m0 opPtr op →
      (∀ j, j < b → xPtr + j < m0.length ∧ xPtr + j ≠ cfg.M ∧ m0.getD (xPtr + j) 0 < 2 ^ m) →
      let x : Fin b → ℕ := fun idx => m0.getD (xPtr + idx.1) 0
      val = evalT5StageRule irred m b op x r1 r2

theorem evalT5StageRulePre_frameFalse {cfg : MiniCfg} {m0 m1 : MiniState} {args : List ℕ}
    (hfr : MemFrame cfg.M (fun _ => False) m0 m1)
    (hp : EvalT5StageRulePre cfg m0.mem args) :
    EvalT5StageRulePre cfg m1.mem args := by
  rcases hp with ⟨irred, m, b, opPtr, xPtr, r1, r2, op, ha, hm0, hW, hiL, hiH, hr1, hr2,
    hxW, hop, hx⟩
  refine ⟨irred, m, b, opPtr, xPtr, r1, r2, op, ha, hm0, hW, hiL, hiH, hr1, hr2, hxW,
    t5OpMemOk_frameFalse hfr hop, fun j hj => ?_⟩
  have g := memFrame_false_range_getD hfr (fun u hu => ⟨(hx u hu).1, (hx u hu).2.1⟩) j hj
  exact ⟨g.1, g.2.1, by rw [g.2.2]; exact (hx j hj).2.2⟩

theorem evalT5StageRulePre_callPush {cfg : MiniCfg} {m : MiniState} {args : List ℕ} {pc0 : ℕ}
    (hp : EvalT5StageRulePre cfg m.mem args) :
    EvalT5StageRulePre cfg (miniCallPush cfg.M (pc0 + 1) m).mem args := by
  rcases hp with ⟨irred, m', b, opPtr, xPtr, r1, r2, op, ha, hm0, hW, hiL, hiH, hr1, hr2,
    hxW, hop, hx⟩
  refine ⟨irred, m', b, opPtr, xPtr, r1, r2, op, ha, hm0, hW, hiL, hiH, hr1, hr2, hxW,
    t5OpMemOk_callPush hop, fun j hj => ?_⟩
  have g := (miniCallPush_range_getD (M := cfg.M) (v := pc0 + 1) (m := m)
    (fun u hu => ⟨(hx u hu).1, (hx u hu).2.1⟩)).2 j hj
  exact ⟨g.1, g.2.1, by rw [g.2.2]; exact (hx j hj).2.2⟩

theorem evalT5StageRulePost_frame {cfg : MiniCfg} {m0 m1 m2 : MiniState} {args res : List ℕ}
    (h01 : MemFrame cfg.M (fun _ => False) m0 m1)
    (hp : EvalT5StageRulePost cfg m1.mem args m2.mem res) :
    EvalT5StageRulePost cfg m0.mem args m2.mem res := by
  rcases hp with ⟨irred, m, b, opPtr, xPtr, r1, r2, val, ha, hr, hv, hfn⟩
  refine ⟨irred, m, b, opPtr, xPtr, r1, r2, val, ha, hr, hv, fun op hop hx => ?_⟩
  have hx1 : ∀ j, j < b → xPtr + j < m1.mem.length ∧ xPtr + j ≠ cfg.M ∧
      m1.mem.getD (xPtr + j) 0 < 2 ^ m := fun j hj => by
    have g := memFrame_false_range_getD h01 (fun u hu => ⟨(hx u hu).1, (hx u hu).2.1⟩) j hj
    exact ⟨g.1, g.2.1, by rw [g.2.2]; exact (hx j hj).2.2⟩
  have hval := hfn op (t5OpMemOk_frameFalse h01 hop) hx1
  have hxEq : (fun idx : Fin b => m1.mem.getD (xPtr + idx.1) 0) =
      fun idx : Fin b => m0.mem.getD (xPtr + idx.1) 0 := by
    funext idx
    exact (memFrame_false_range_getD h01
      (fun u hu => ⟨(hx u hu).1, (hx u hu).2.1⟩) idx.1 idx.2).2.2
  rw [hxEq] at hval; exact hval

private theorem etsr_ifOk {lib bThen bElse : List MiniInstr} {cfg : MiniCfg}
    {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState}
    {vs cs : List ℕ} {env : Fin K → ℕ} {Δ BThen BElse : ℕ} {condE : MiniExpr K}
    {condProp : Prop} {P Q : MiniState → Prop}
    (hP : ∀ s, P s → FrameInv cfg Mut dataBits witBits fp K s0 env vs cs Δ s ∧
      condE.safe cfg witBits s.mem env ∧
      s.mem.length + condE.memCost + 12 ≤ cfg.maxMem ∧
      (condE.eval cfg witBits s.mem env = 0 → ¬ condProp) ∧
      (condE.eval cfg witBits s.mem env ≠ 0 → condProp))
    (hThen : MiniStateOk lib bThen cfg dataBits witBits
      (fun s => ¬ condProp ∧ FrameInv cfg Mut dataBits witBits fp K s0 env vs cs
        (Δ + condE.memCost) s) Q BThen)
    (hElse : MiniStateOk lib bElse cfg dataBits witBits
      (fun s => condProp ∧ FrameInv cfg Mut dataBits witBits fp K s0 env vs cs
        (Δ + condE.memCost) s) Q BElse)
    (hQSafe : ∀ s, Q s → cfg.minAddr ≤ s.mem.length ∧ s.mem.length + 4 ≤ cfg.maxMem)
    (hQPc : ∀ s p, Q s → Q { s with pc := p }) :
    MiniStateOk lib (seqMini (condE.compile 0) (ifJzMini bThen bElse)) cfg dataBits witBits
      P Q (condE.timeCost + max BThen BElse + 2) := by
  refine miniStateOk_ifExpr (lib := lib) (bThen := bThen) (bElse := bElse)
    (P := P) (Q := Q) (BThen := BThen) (BElse := BElse) (fun _ => env) condE vs cs
    (fun s hp => let h := hP s hp; ⟨h.1.1, h.2.1, h.2.2.1⟩)
    (miniStateOk_mono (fun s ⟨sa, hpa, hev0, hfa, hfr, hml⟩ => by
      have ha := hP sa hpa
      have hInv : FrameInv cfg Mut dataBits witBits fp K s0 env vs cs (Δ + condE.memCost) s :=
        ⟨hfa, memFrame_false_to_frameMut ha.1.2.1 hfr, by have := ha.1.2.2; omega⟩
      exact ⟨ha.2.2.2.1 hev0, hInv⟩) (fun _ h => h) le_rfl hThen)
    (miniStateOk_mono (fun s ⟨sa, hpa, hevnz, hfa, hfr, hml⟩ => by
      have ha := hP sa hpa
      have hInv : FrameInv cfg Mut dataBits witBits fp K s0 env vs cs (Δ + condE.memCost) s :=
        ⟨hfa, memFrame_false_to_frameMut ha.1.2.1 hfr, by have := ha.1.2.2; omega⟩
      exact ⟨ha.2.2.2.2 hevnz, hInv⟩) (fun _ h => h) le_rfl hElse)
    hQSafe hQPc

private theorem etsr_ifSkipOk {lib body : List MiniInstr} {cfg : MiniCfg}
    {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState}
    {vs cs : List ℕ} {env : Fin K → ℕ} {Δ B : ℕ} {condE : MiniExpr K}
    {condProp : Prop} {P Q : MiniState → Prop}
    (hP : ∀ s, P s → FrameInv cfg Mut dataBits witBits fp K s0 env vs cs Δ s ∧
      condE.safe cfg witBits s.mem env ∧
      s.mem.length + condE.memCost + 12 ≤ cfg.maxMem ∧
      (condE.eval cfg witBits s.mem env = 0 → ¬ condProp) ∧
      (condE.eval cfg witBits s.mem env ≠ 0 → condProp))
    (hSkip : ∀ s, ¬ condProp →
      FrameInv cfg Mut dataBits witBits fp K s0 env vs cs (Δ + condE.memCost) s → Q s)
    (hRun : MiniStateOk lib body cfg dataBits witBits
      (fun s => condProp ∧ FrameInv cfg Mut dataBits witBits fp K s0 env vs cs
        (Δ + condE.memCost) s) Q B)
    (hQSafe : ∀ s, Q s → cfg.minAddr ≤ s.mem.length ∧ s.mem.length + 4 ≤ cfg.maxMem)
    (hQPc : ∀ s p, Q s → Q { s with pc := p }) :
    MiniStateOk lib (seqMini (condE.compile 0) (ifJzMini [] body)) cfg dataBits witBits
      P Q (condE.timeCost + B + 2) :=
  miniStateOk_mono (fun _ h => h) (fun _ h => h) (by simp)
    (etsr_ifOk hP (miniStateOk_mono (fun s ⟨hn, hf⟩ => hSkip s hn hf) (fun _ h => h) le_rfl
      miniStateOk_nil) hRun hQSafe hQPc)

private theorem etsr_370_le_2300 (m : ℕ) : m * 370 ≤ 2300 * m := by
  rw [Nat.mul_comm]; exact Nat.mul_le_mul_right m (by decide)

private theorem etsr_two370_le_2300 (m : ℕ) : 2 * (m * 370) ≤ 2300 * m := by
  calc 2 * (m * 370) = m * 740 := by ring
    _ = 740 * m := Nat.mul_comm m 740
    _ ≤ 2300 * m := Nat.mul_le_mul_right m (by decide)

private theorem etsr_subMem_le (m : ℕ) :
    5 + 4 + 14 * 4 + (m * 370 + 360) ≤ m * 370 + 425 := by linarith

private theorem etsr_subTime_le (m : ℕ) :
    2 + 6 * 4 + (m * 198 + 262) ≤ m * 198 + 288 := by linarith

private theorem etsr_mulXor_bud_le {s0Len sLen Δ k B maxM : ℕ}
    (hs0 : s0Len + (B + 3600) ≤ maxM) (hs : sLen ≤ s0Len + (Δ + 12))
    (hΔ : Δ + (k + 520) + 200 ≤ B + 3600) :
    sLen + 32 + (5 + 4 + 14 * 4 + (k + 360)) + 20 ≤ maxM := by linarith

private theorem etsr_mulXor_post1_le {s0Len sLen Δ k : ℕ}
    (hs : sLen ≤ s0Len + ((Δ + 12) + 32 + (k + 425) + 12)) :
    sLen ≤ s0Len + (Δ + (k + 490)) := by linarith

private theorem etsr_mulXor_mono_time (m : ℕ) :
    16 + (m * 198 + 288) + 7 ≤ m * 198 + 315 := by linarith

private theorem etsr_mulXor_xor_pre_le {s0Len sLen Δ k B maxM : ℕ}
    (hs0 : s0Len + (B + 3600) ≤ maxM)
    (hs : sLen ≤ s0Len + (Δ + (k + 490)))
    (hΔ : Δ + (k + 520) + 200 ≤ B + 3600) :
    sLen + 18 + 14 ≤ maxM := by linarith

private theorem etsr_mulXor_xor_post_le {s0Len sLen Δ k : ℕ}
    (hs : sLen ≤ s0Len + ((Δ + (k + 490)) + 18 + 10)) :
    sLen ≤ s0Len + (Δ + (k + 520)) := by linarith

private theorem etsr_mulXor_skip_bud_le {s0Len sLen Δ k B maxM : ℕ}
    (hs0 : s0Len + (B + 3600) ≤ maxM) (hs : sLen ≤ s0Len + Δ)
    (hΔ : Δ + (k + 520) + 200 ≤ B + 3600) :
    sLen + 12 + 12 ≤ maxM := by linarith

private theorem etsr_mulXor_skip_post_le {s0Len sLen Δ k : ℕ}
    (hs : sLen ≤ s0Len + (Δ + 12)) :
    sLen ≤ s0Len + (Δ + (k + 520)) := by linarith

private theorem etsr_mulXor_run_mem_safe {s0Len sLen Δ k B maxM : ℕ}
    (hs0 : s0Len + (B + 3600) ≤ maxM)
    (hs : sLen ≤ s0Len + (Δ + (k + 520)))
    (hΔ : Δ + (k + 520) + 200 ≤ B + 3600) :
    sLen + 4 ≤ maxM := by linarith

private theorem etsr_mulXor_run_time_le (m : ℕ) :
    6 + (m * 198 + 315 + 15) + 2 ≤ m * 198 + 340 := by linarith

private theorem etsr_tag3_ld0_mem_le {s0Len sLen maxM m : ℕ}
    (hs0 : s0Len + (2300 * m + 3600) ≤ maxM) (hs : sLen ≤ s0Len + (236 + 18)) :
    sLen + 2 + 14 ≤ maxM := by linarith

private theorem etsr_tag3_ld1_mem_le {s0Len sLen maxM m : ℕ}
    (hs0 : s0Len + (2300 * m + 3600) ≤ maxM) (hs : sLen ≤ s0Len + (236 + 18)) :
    sLen + 20 + 14 ≤ maxM := by linarith

private theorem etsr_tag3_ld_post1_le {s0Len sLen : ℕ}
    (h : sLen ≤ s0Len + ((236 + 18) + 2 + 10)) : sLen ≤ s0Len + (236 + 48) := by linarith

private theorem etsr_tag3_ld_post2_le {s0Len sLen : ℕ}
    (h : sLen ≤ s0Len + ((236 + 18) + 20 + 10)) : sLen ≤ s0Len + (236 + 48) := by linarith

private theorem etsr_tag3_ld_if_mem_le {s0Len sLen maxM m : ℕ}
    (hs0 : s0Len + (2300 * m + 3600) ≤ maxM) (hs : sLen ≤ s0Len + 236) :
    sLen + 18 + 12 ≤ maxM := by linarith

private theorem etsr_tag3_ld_end_mem_le {s0Len sLen maxM m : ℕ}
    (hs0 : s0Len + (2300 * m + 3600) ≤ maxM) (hs : sLen ≤ s0Len + 284) :
    sLen + 4 ≤ maxM := by linarith

private theorem etsr_tag3_snx_mem_le {s0Len sLen maxM m : ℕ}
    (hs0 : s0Len + (2300 * m + 3600) ≤ maxM) (hs : sLen ≤ s0Len + 284) :
    sLen + 12 + 14 ≤ maxM := by linarith

private theorem etsr_tag3_snx_post_le {s0Len sLen : ℕ}
    (h : sLen ≤ s0Len + (284 + 12 + 10)) : sLen ≤ s0Len + 306 := by linarith

private theorem etsr_tag3_m1_bud_le {s0Len sLen k B maxM : ℕ}
    (hkB : k ≤ B) (hs0 : s0Len + (B + 3600) ≤ maxM) (hs : sLen ≤ s0Len + 306) :
    sLen + 32 + (5 + 4 + 14 * 4 + (k + 360)) + 20 ≤ maxM := by linarith

private theorem etsr_tag3_m1_post_le {s0Len sLen k : ℕ}
    (h : sLen ≤ s0Len + (306 + 32 + (k + 425) + 12)) :
    sLen ≤ s0Len + (306 + (k + 480)) := by linarith

private theorem etsr_tag3_sa_mem_le {s0Len sLen k B maxM : ℕ}
    (hkB : k ≤ B) (hs0 : s0Len + (B + 3600) ≤ maxM) (hs : sLen ≤ s0Len + (306 + (k + 480))) :
    sLen + 8 + 14 ≤ maxM := by linarith

private theorem etsr_tag3_sa_post_le {s0Len sLen k : ℕ}
    (h : sLen ≤ s0Len + (306 + (k + 480) + 8 + 10)) :
    sLen ≤ s0Len + (324 + (k + 480)) := by linarith

private theorem etsr_tag3_m2_bud_le {s0Len sLen k B maxM : ℕ}
    (hkB : 2 * k ≤ B) (hs0 : s0Len + (B + 3600) ≤ maxM)
    (hs : sLen ≤ s0Len + (324 + (k + 480))) :
    sLen + 32 + (5 + 4 + 14 * 4 + (k + 360)) + 20 ≤ maxM := by linarith

private theorem etsr_tag3_m2_post_le {s0Len sLen k : ℕ}
    (h : sLen ≤ s0Len + (324 + (k + 480) + 32 + (k + 425) + 12)) :
    sLen ≤ s0Len + (324 + 2 * (k + 480)) := by linarith

private theorem etsr_tag3_xa_mem_le {s0Len sLen k B maxM : ℕ}
    (hkB : 2 * k ≤ B) (hs0 : s0Len + (B + 3600) ≤ maxM)
    (hs : sLen ≤ s0Len + (324 + 2 * (k + 480))) :
    sLen + 18 + 14 ≤ maxM := by linarith

private theorem etsr_tag3_xa_post_le {s0Len sLen k : ℕ}
    (h : sLen ≤ s0Len + (324 + 2 * (k + 480) + 18 + 10)) :
    sLen ≤ s0Len + (224 + (2 * k + 1115)) := by linarith

private theorem etsr_tag3_run_time_le (m : ℕ) :
    26 + (11 + (m * 198 + 315 + (9 + (m * 198 + 315 + 15)))) ≤ 396 * m + 700 := by linarith

private theorem etsr_mulXor_execOk {lib : List MiniInstr} {gfMulOff : ℕ}
    {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 : ℕ}
    (hGfMul : MiniSubSpec (gfMulCode coreOffs.offF2PolyMul coreOffs.offF2PolyMod) lib gfMulOff
      cfg dataBits witBits
      (fun _ args => ∃ irred m a b, args = [irred, m, a, b] ∧
        2 ^ m ≤ irred ∧ irred < 2 ^ (m + 1) ∧ a < 2 ^ m ∧ b < 2 ^ m ∧ 2 * m + 1 < cfg.W)
      (fun _ args _ res => ∃ irred m a b, args = [irred, m, a, b] ∧
        res = [gfMul irred m a b])
      (fun args => 5 + 4 + 14 * 4 + (args.getD 1 0 * 370 + 360))
      (fun args => 2 + 6 * 4 + (args.getD 1 0 * 198 + 262)))
    (h32W : 32 ≤ 2 ^ cfg.W)
    (hs0Max : s0.mem.length + etsrBodyMem m ≤ cfg.maxMem)
    (hiLo : 2 ^ m ≤ irred) (hiHi : irred < 2 ^ (m + 1)) (h2mW : 2 * m + 1 < cfg.W)
    (bitMask : ℕ) (aIdx bIdx : Fin 15) (aV bV_ acc0 n1_0 n2_0 Δ : ℕ)
    (hbM : bitMask < 32) (_ha11 : aIdx.1 ≠ 11) (_hb11 : bIdx.1 ≠ 11)
    (_ha14 : aIdx.1 ≠ 14) (_hb14 : bIdx.1 ≠ 14)
    (haV : aV < 2 ^ m) (hbV : bV_ < 2 ^ m)
    (hBud : Δ + (m * 370 + 520) + 200 ≤ etsrBodyMem m)
    (haEq : ∀ t, (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 acc0 n1_0 n2_0 t) aIdx =
      aV)
    (hbEq : ∀ t, (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 acc0 n1_0 n2_0 t) bIdx =
      bV_) :
    MiniStateOk lib (etsrMulXor gfMulOff bitMask (.var aIdx) (.var bIdx))
      cfg dataBits witBits
      (fun s => ∃ term, FrameInv cfg Mut dataBits witBits fp 15 s0
        (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 acc0 n1_0 n2_0 term) vs cs Δ s)
      (fun s => ∃ term, FrameInv cfg Mut dataBits witBits fp 15 s0
        (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0
          (acc0 ^^^ if f3_0 &&& bitMask ≠ 0 then gfMul irred m aV bV_ else 0)
          n1_0 n2_0 term) vs cs (Δ + (m * 370 + 520)) s)
      (m * 198 + 340) := by
  let St := fun acc xi n2 term Δ' s =>
    FrameInv cfg Mut dataBits witBits fp 15 s0
      (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 acc xi n2 term) vs cs Δ' s
  let condM : MiniExpr 15 := .bin .band (.var 10) (.const bitMask)
  let argEs : List (MiniExpr 15) := [.var 0, .var 1, .var aIdx, .var bIdx]
  let xorE : MiniExpr 15 := .bin .bxor (.var 11) (.var 14)
  have hcMem : condM.memCost = 12 := rfl
  have hcTime : condM.timeCost = 6 := rfl
  have hAm : argsMemCost argEs = 32 := rfl
  have hAt : argsTimeCost argEs = 16 := rfl
  have hxMem : xorE.memCost = 18 := rfl
  have hxTime : xorE.timeCost = 9 := rfl
  have hBitW : bitMask < 2 ^ cfg.W := lt_of_lt_of_le hbM h32W
  have hSubMem : 5 + 4 + 14 * 4 + (m * 370 + 360) ≤ m * 370 + 425 := etsr_subMem_le m
  have hSubTime : 2 + 6 * 4 + (m * 198 + 262) ≤ m * 198 + 288 := etsr_subTime_le m
  intro code' hext' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨term0, hf0M⟩ hcont'
  let envM := etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 acc0 n1_0 n2_0 term0
  have hEvCond : ∀ mem, condM.eval cfg witBits mem envM = f3_0 &&& bitMask := fun _ => rfl
  let PostM := fun s => ∃ term,
    St (acc0 ^^^ if f3_0 &&& bitMask ≠ 0 then gfMul irred m aV bV_ else 0)
      n1_0 n2_0 term (Δ + (m * 370 + 520)) s
  have hCall : MiniStateOk lib
      (seqMini (compileArgs 0 argEs) (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 14)))
      cfg dataBits witBits
      (fun s => f3_0 &&& bitMask ≠ 0 ∧ FrameInv cfg Mut dataBits witBits fp 15 s0 envM vs cs
        (Δ + condM.memCost) s)
      (fun s => f3_0 &&& bitMask ≠ 0 ∧ FrameInv cfg Mut dataBits witBits fp 15 s0
        (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 acc0 n1_0 n2_0
          (gfMul irred m aV bV_)) vs cs (Δ + (m * 370 + 490)) s)
      (m * 198 + 315) := by
    have hCallRaw : MiniStateOk lib
        (seqMini (compileArgs 0 argEs) (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 14)))
        cfg dataBits witBits
        (fun s => f3_0 &&& bitMask ≠ 0 ∧ FrameInv cfg Mut dataBits witBits fp 15 s0 envM vs cs
          (Δ + condM.memCost) s)
        (fun s => f3_0 &&& bitMask ≠ 0 ∧ FrameInv cfg Mut dataBits witBits fp 15 s0
          (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 acc0 n1_0 n2_0
            (gfMul irred m aV bV_)) vs cs (Δ + (m * 370 + 490)) s)
        (argsTimeCost argEs + (m * 198 + 288) + 7) :=
      miniStateOk_callSet hGfMul (fun _ _ _ _ h => h)
      (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ h => h)
      (fun _ _ _ _ ⟨_, _, _, _, _, hr⟩ => by rw [hr]; rfl)
      (i := 14) (argEs := argEs) (envOf := readEnv fp 15) (Δ := Δ + condM.memCost)
      (maxExtra := m * 370 + 425) (maxTime := m * 198 + 288)
      (fun s ⟨_, hf⟩ => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have hEvalA : evalArgs cfg witBits s.mem envM argEs = [irred, m, aV, bV_] := by
          dsimp only [evalArgs, argEs, List.map, MiniExpr.eval, envM]
          rw [haEq term0, hbEq term0]; rfl
        have hSafeA : argsSafe cfg witBits s.mem envM argEs := by
          simp [argsSafe, argEs, MiniExpr.safe]
        have hlenS : s.mem.length ≤ s0.mem.length + (Δ + 12) := by
          have := hf.2.2; rw [hcMem] at this; exact this
        have hs0M : s0.mem.length + (2300 * m + 3600) ≤ cfg.maxMem := hs0Max
        have hBudOk : s.mem.length + 32 + (5 + 4 + 14 * 4 + (m * 370 + 360)) + 20 ≤
            cfg.maxMem := etsr_mulXor_bud_le hs0M hlenS hBud
        refine ⟨hf, hSafeA, ⟨irred, m, aV, bV_, hEvalA, hiLo, hiHi, haV, hbV, h2mW⟩,
          by rw [hEvalA]; dsimp only [List.getD, List.getElem?_cons_zero,
               List.getElem?_cons_succ, Option.getD_some]; exact hSubMem,
          by rw [hEvalA]; dsimp only [List.getD, List.getElem?_cons_zero,
               List.getElem?_cons_succ, Option.getD_some]; exact hSubTime,
          by rw [hEvalA, hAm]; dsimp only [List.getD, List.getElem?_cons_zero,
               List.getElem?_cons_succ, Option.getD_some]; exact hBudOk⟩)
      (fun s s' rv ⟨hbm, hf⟩ hf' _ ⟨ir1, m1, a1, b1, ha1, hres1⟩ => by
        have hEvalA : evalArgs cfg witBits s.mem envM argEs = [irred, m, aV, bV_] := by
          dsimp only [evalArgs, argEs, List.map, MiniExpr.eval, envM]
          rw [haEq term0, hbEq term0]; rfl
        rw [miniFrameOk_readEnv_eq hf.1, hEvalA] at ha1
        injection ha1 with hiE hmE; injection hmE with hmE' haE; injection haE with haE' hbE
        injection hbE with hbE' _; subst hiE hmE' haE' hbE'
        injection hres1 with hrv
        have hupd : Function.update envM 14 rv =
            etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 acc0 n1_0 n2_0
              (gfMul irred m aV bV_) := by
          rw [hrv]; funext j; fin_cases j <;> rfl
        rw [miniFrameOk_readEnv_eq hf.1, hupd, hAm, hcMem] at hf'
        exact ⟨hbm, hf'.1, hf'.2.1, etsr_mulXor_post1_le hf'.2.2⟩)
    intro code1 hxt1
    exact miniStateOk_mono (c' := m * 198 + 315) (fun _ h => h) (fun _ h => h)
      (by rw [hAt]; exact etsr_mulXor_mono_time m) hCallRaw hxt1
  have hXor : MiniStateOk lib
      (seqMini (xorE.compile 0) (setLocalProg 0 11)) cfg dataBits witBits
      (fun s => f3_0 &&& bitMask ≠ 0 ∧ FrameInv cfg Mut dataBits witBits fp 15 s0
        (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 acc0 n1_0 n2_0
          (gfMul irred m aV bV_)) vs cs (Δ + (m * 370 + 490)) s)
      PostM 15 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by rw [hxTime]; decide)
      (miniStateOk_setVar (i := 11) (e := xorE) (envOf := readEnv fp 15)
        (Δ := Δ + (m * 370 + 490))
        (fun s ⟨_, hf⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hs0M : s0.mem.length + (2300 * m + 3600) ≤ cfg.maxMem := hs0Max
          exact ⟨hf, ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩,
            by rw [hxMem]; exact etsr_mulXor_xor_pre_le hs0M hf.2.2 hBud⟩)
        (fun s s' ⟨hbm, hf⟩ hf' _ => by
          have hev : xorE.eval cfg witBits s.mem (readEnv fp 15 s) =
              acc0 ^^^ gfMul irred m aV bV_ := by
            rw [miniFrameOk_readEnv_eq hf.1]; rfl
          have hupd : Function.update
              (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 acc0 n1_0 n2_0
                (gfMul irred m aV bV_)) 11 (acc0 ^^^ gfMul irred m aV bV_) =
              etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0
                (acc0 ^^^ if f3_0 &&& bitMask ≠ 0 then gfMul irred m aV bV_ else 0)
                n1_0 n2_0 (gfMul irred m aV bV_) := by
            rw [if_pos hbm]; funext j; fin_cases j <;> rfl
          rw [hev, miniFrameOk_readEnv_eq hf.1, hupd, hxMem] at hf'
          exact ⟨gfMul irred m aV bV_, hf'.1, hf'.2.1,
            etsr_mulXor_xor_post_le hf'.2.2⟩))
  have hRunM : MiniStateOk lib (etsrMulXor gfMulOff bitMask (.var aIdx) (.var bIdx))
      cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 15 s0 envM vs cs Δ s)
      PostM (m * 198 + 340) := by
    have hRunMRaw : MiniStateOk lib (etsrMulXor gfMulOff bitMask (.var aIdx) (.var bIdx))
        cfg dataBits witBits
        (fun s => FrameInv cfg Mut dataBits witBits fp 15 s0 envM vs cs Δ s)
        PostM (condM.timeCost + ((m * 198 + 315) + 15) + 2) :=
      etsr_ifSkipOk (condE := condM) (condProp := f3_0 &&& bitMask ≠ 0)
      (fun s hf => by
        have hs0M : s0.mem.length + (2300 * m + 3600) ≤ cfg.maxMem := hs0Max
        refine ⟨hf, ⟨by simp [isMiniBinOp], trivial,
          by dsimp only [MiniExpr.safe]; exact hBitW, trivial⟩,
          by rw [hcMem]; exact etsr_mulXor_skip_bud_le hs0M hf.2.2 hBud,
          fun h0 => by rw [hEvCond s.mem] at h0; exact not_not.mpr h0,
          fun hnz => by rw [hEvCond s.mem] at hnz; exact hnz⟩)
      (fun s hnot hf => by
        refine ⟨term0, ?_⟩
        rw [if_neg hnot, Nat.xor_zero]
        exact ⟨hf.1, hf.2.1, by
          have := hf.2.2; rw [hcMem] at this; exact etsr_mulXor_skip_post_le this⟩)
      (miniStateOk_seq hCall hXor)
      (fun _ ⟨t, hf⟩ => by
        have hs0M : s0.mem.length + (2300 * m + 3600) ≤ cfg.maxMem := hs0Max
        exact ⟨hf.1.1.hLen, etsr_mulXor_run_mem_safe hs0M hf.2.2 hBud⟩)
      (fun _ p ⟨t, hf⟩ => ⟨t, frameInv_with_pc p hf⟩)
    intro code1 hxt1
    exact miniStateOk_mono (c' := m * 198 + 340) (fun _ h => h) (fun _ h => h)
      (by rw [hcTime]; exact etsr_mulXor_run_time_le m) hRunMRaw hxt1
  exact hRunM hext' hc' hrel' hlen' hpc' hf0M hcont'

private theorem etsr_tag3_execOk {lib : List MiniInstr} {gfMulOff : ℕ}
    {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp : ℕ} {orig s0 : MiniState} {vs cs : List ℕ}
    {irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 tgt xiV nxiV g1 g2 : ℕ}
    (hGfMul : MiniSubSpec (gfMulCode coreOffs.offF2PolyMul coreOffs.offF2PolyMod) lib gfMulOff
      cfg dataBits witBits
      (fun _ args => ∃ irred m a b, args = [irred, m, a, b] ∧
        2 ^ m ≤ irred ∧ irred < 2 ^ (m + 1) ∧ a < 2 ^ m ∧ b < 2 ^ m ∧ 2 * m + 1 < cfg.W)
      (fun _ args _ res => ∃ irred m a b, args = [irred, m, a, b] ∧
        res = [gfMul irred m a b])
      (fun args => 5 + 4 + 14 * 4 + (args.getD 1 0 * 370 + 360))
      (fun args => 2 + 6 * 4 + (args.getD 1 0 * 198 + 262)))
    (hx0 : ∀ j, j < bV →
      xPtr + j < orig.mem.length ∧ xPtr + j ≠ cfg.M ∧ orig.mem.getD (xPtr + j) 0 < 2 ^ m)
    (hxW : xPtr + bV < 2 ^ cfg.W)
    (h32W : 32 ≤ 2 ^ cfg.W)
    (h2mW : 2 * m + 1 < cfg.W)
    (hiLo : 2 ^ m ≤ irred) (hiHi : irred < 2 ^ (m + 1))
    (hr1 : r1 < 2 ^ m) (hr2 : r2 < 2 ^ m)
    (hs0Max : s0.mem.length + etsrBodyMem m ≤ cfg.maxMem)
    (hS0MemEq : ∀ {env : Fin 15 → ℕ} {Δ s a}, a < orig.mem.length → a ≠ cfg.M →
      FrameInv cfg Mut dataBits witBits fp 15 s0 env vs cs Δ s →
      a < s.mem.length ∧ s.mem.getD a 0 = orig.mem.getD a 0)
    (hxiEq : xiV = if _h : f2_0 < bV then orig.mem.getD (xPtr + f2_0) 0 else 0)
    (hnxiEq : nxiV = 1 ^^^ xiV)
    (hxiLt : xiV < 2 ^ m) (hnxiLt : nxiV < 2 ^ m)
    (hg1Eq : g1 = gfMul irred m nxiV r1)
    (hg2Eq : g2 = gfMul irred m xiV r2)
    (hg12 : g1 ^^^ g2 = tgt)
    (xi0 n2_0 term0 : ℕ) :
    let St := fun acc xi n2 term Δ' s =>
      FrameInv cfg Mut dataBits witBits fp 15 s0
        (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 acc xi n2 term) vs cs Δ' s
    MiniStateOk lib (etsrTag3Body gfMulOff) cfg dataBits witBits
      (fun s => St 0 xi0 n2_0 term0 236 s)
      (fun s => ∃ xi n2 term, St tgt xi n2 term (224 + (740 * m + 1115)) s)
      (396 * m + 700) := by
  intro St
  have hSubMem : 5 + 4 + 14 * 4 + (m * 370 + 360) ≤ m * 370 + 425 := etsr_subMem_le m
  have hSubTime : 2 + 6 * 4 + (m * 198 + 262) ≤ m * 198 + 288 := etsr_subTime_le m
  have hLd : MiniStateOk lib (etsrLoadX ⟨9, by decide⟩) cfg dataBits witBits
      (fun s => St 0 xi0 n2_0 term0 236 s)
      (fun s => St 0 xiV n2_0 term0 284 s) 26 := by
    let envL := etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 0 xi0 n2_0 term0
    let cE : MiniExpr 15 := .bin .lt (.var 9) (.var 2)
    let ldE : MiniExpr 15 := .load (.bin .add (.var 4) (.var 9))
    have hcMem : cE.memCost = 18 := rfl
    have hcTime : cE.timeCost = 9 := rfl
    have hEvCond : ∀ mem, cE.eval cfg witBits mem envL = if f2_0 < bV then 1 else 0 := fun _ => by
      by_cases h : f2_0 < bV <;> simp [cE, MiniExpr.eval, miniBinEval, envL, etsrEnv, h]
    have hThen : MiniStateOk lib
        (seqMini ((MiniExpr.const 0 : MiniExpr 15).compile 0) (setLocalProg 0 12))
        cfg dataBits witBits
        (fun s => ¬ f2_0 < bV ∧ FrameInv cfg Mut dataBits witBits fp 15 s0 envL vs cs
          (236 + cE.memCost) s)
        (fun s => St 0 xiV n2_0 term0 (236 + 48) s) 15 :=
      miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
        (miniStateOk_setVar (i := 12) (e := (.const 0 : MiniExpr 15)) (envOf := readEnv fp 15)
          (Δ := 236 + cE.memCost)
          (fun s ⟨_, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hs0M := hs0Max; dsimp only [etsrBodyMem] at hs0M
            have h0W : 0 < 2 ^ cfg.W := Nat.two_pow_pos cfg.W
            have hmc : (MiniExpr.const 0 : MiniExpr 15).memCost = 2 := rfl
            have hs := hf.2.2; rw [hcMem] at hs
            exact ⟨hf, h0W, by rw [hmc]; exact etsr_tag3_ld0_mem_le hs0M hs⟩)
          (fun s s' ⟨hnot, hf⟩ hf' _ => by
            have hev : (MiniExpr.const 0 : MiniExpr 15).eval cfg witBits s.mem
                (readEnv fp 15 s) = 0 := rfl
            have hZero : xiV = 0 := by rw [hxiEq, dif_neg hnot]
            have hupd : Function.update envL 12 0 =
                etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 0 xiV n2_0 term0 := by
              rw [hZero]; funext j; fin_cases j <;> rfl
            have hmc : (MiniExpr.const 0 : MiniExpr 15).memCost = 2 := rfl
            rw [hev, miniFrameOk_readEnv_eq hf.1, hupd, hcMem] at hf'
            have hs := hf'.2.2; rw [hmc] at hs
            exact ⟨hf'.1, hf'.2.1, etsr_tag3_ld_post1_le hs⟩))
    have hElse : MiniStateOk lib
        (seqMini (ldE.compile 0) (setLocalProg 0 12))
        cfg dataBits witBits
        (fun s => f2_0 < bV ∧ FrameInv cfg Mut dataBits witBits fp 15 s0 envL vs cs
          (236 + cE.memCost) s)
        (fun s => St 0 xiV n2_0 term0 (236 + 48) s) 15 :=
      miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
        (miniStateOk_setVar (i := 12) (e := ldE) (envOf := readEnv fp 15)
          (Δ := 236 + cE.memCost)
          (fun s ⟨hlt, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hxs := hx0 f2_0 hlt
            have hsm := hS0MemEq hxs.1 hxs.2.1 hf
            have hldM : ldE.memCost = 20 := rfl
            have hs0M := hs0Max; dsimp only [etsrBodyMem] at hs0M
            have hs := hf.2.2; rw [hcMem] at hs
            refine ⟨⟨hf.1, hf.2.1, hs⟩, ?_, by rw [hldM]; exact etsr_tag3_ld1_mem_le hs0M hs⟩
            refine ⟨⟨by simp [isMiniBinOp], trivial, trivial, ?_⟩, ?_, ?_⟩
            · dsimp only [MiniBinSafe, MiniExpr.eval, envL, etsrEnv]; omega
            · simpa [MiniExpr.eval, miniBinEval, envL, etsrEnv] using hsm.1
            · simpa [MiniExpr.eval, miniBinEval, envL, etsrEnv] using hxs.2.1)
          (fun s s' ⟨hlt, hf⟩ hf' _ => by
            have hxs := hx0 f2_0 hlt
            have hsm := hS0MemEq hxs.1 hxs.2.1 hf
            have hev : ldE.eval cfg witBits s.mem (readEnv fp 15 s) = xiV := by
              rw [miniFrameOk_readEnv_eq hf.1]
              dsimp only [ldE, MiniExpr.eval, miniBinEval, envL, etsrEnv]
              rw [hsm.2, hxiEq, dif_pos hlt]
            have hldM : ldE.memCost = 20 := rfl
            have hupd : Function.update envL 12 xiV =
                etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 0 xiV n2_0 term0 := by
              funext j; fin_cases j <;> rfl
            rw [hev, miniFrameOk_readEnv_eq hf.1, hupd] at hf'
            have hs := hf'.2.2; rw [hldM, hcMem] at hs
            exact ⟨hf'.1, hf'.2.1, etsr_tag3_ld_post2_le hs⟩))
    have hRaw : MiniStateOk lib (etsrLoadX ⟨9, by decide⟩) cfg dataBits witBits
        (fun s => St 0 xi0 n2_0 term0 236 s) (fun s => St 0 xiV n2_0 term0 284 s)
        (cE.timeCost + max 15 15 + 2) :=
      etsr_ifOk (condE := cE) (condProp := f2_0 < bV)
      (fun s hf => by
        have hs0M := hs0Max; dsimp only [etsrBodyMem] at hs0M
        refine ⟨hf, ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩,
          by rw [hcMem]; exact etsr_tag3_ld_if_mem_le hs0M hf.2.2,
          fun hev0 => by rw [hEvCond s.mem] at hev0; intro h; simp [h] at hev0,
          fun hevnz => by rw [hEvCond s.mem] at hevnz; by_contra h; simp [h] at hevnz⟩)
      hThen hElse
      (fun _ hf => by
        have hs0M := hs0Max; dsimp only [etsrBodyMem] at hs0M
        exact ⟨hf.1.1.hLen, etsr_tag3_ld_end_mem_le hs0M hf.2.2⟩)
      (fun _ p hf => frameInv_with_pc p hf)
    intro code_ hxt_
    exact miniStateOk_mono (c' := 26) (fun _ h => h) (fun _ h => h)
      (by rw [hcTime]; decide) hRaw hxt_
  have hSNx : MiniStateOk lib
      (seqMini ((MiniExpr.bin .bxor (.const 1) (.var 12) : MiniExpr 15).compile 0)
        (setLocalProg 0 13))
      cfg dataBits witBits
      (fun s => St 0 xiV n2_0 term0 284 s)
      (fun s => St 0 xiV nxiV term0 306 s) 11 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (miniStateOk_setVar (i := 13)
        (e := (.bin .bxor (.const 1) (.var 12) : MiniExpr 15))
        (envOf := readEnv fp 15) (Δ := 284)
        (fun s hf => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hs0M := hs0Max; dsimp only [etsrBodyMem] at hs0M
          have hmc : (MiniExpr.bin .bxor (.const 1) (.var 12) : MiniExpr 15).memCost = 12 := rfl
          exact ⟨hf, ⟨by simp [isMiniBinOp], Nat.lt_of_lt_of_le (by decide : 1 < 32) h32W,
            trivial, trivial⟩, by rw [hmc]; exact etsr_tag3_snx_mem_le hs0M hf.2.2⟩)
        (fun s s' hf hf' _ => by
          have hev : (MiniExpr.bin .bxor (.const 1) (.var 12) : MiniExpr 15).eval cfg witBits
              s.mem (readEnv fp 15 s) = nxiV := by
            rw [miniFrameOk_readEnv_eq hf.1]; exact hnxiEq.symm
          have hupd : Function.update
              (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 0 xiV n2_0 term0)
              13 nxiV =
              etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 0 xiV nxiV term0 := by
            funext j; fin_cases j <;> rfl
          have hmc : (MiniExpr.bin .bxor (.const 1) (.var 12) : MiniExpr 15).memCost = 12 := rfl
          rw [hev, miniFrameOk_readEnv_eq hf.1, hupd] at hf'
          have hs := hf'.2.2; rw [hmc] at hs
          exact ⟨hf'.1, hf'.2.1, etsr_tag3_snx_post_le hs⟩))
  let arg1Es : List (MiniExpr 15) := [.var 0, .var 1, .var 13, .var 5]
  let arg2Es : List (MiniExpr 15) := [.var 0, .var 1, .var 12, .var 6]
  have hA1m : argsMemCost arg1Es = 32 := rfl
  have hA1t : argsTimeCost arg1Es = 16 := rfl
  have hA2m : argsMemCost arg2Es = 32 := rfl
  have hA2t : argsTimeCost arg2Es = 16 := rfl
  have hM1 : MiniStateOk lib
      (seqMini (compileArgs 0 arg1Es) (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 14)))
      cfg dataBits witBits
      (fun s => St 0 xiV nxiV term0 306 s)
      (fun s => St 0 xiV nxiV g1 (306 + (m * 370 + 480)) s) (m * 198 + 315) := by
    have hM1Raw : MiniStateOk lib
        (seqMini (compileArgs 0 arg1Es) (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 14)))
        cfg dataBits witBits
        (fun s => St 0 xiV nxiV term0 306 s)
        (fun s => St 0 xiV nxiV g1 (306 + (m * 370 + 480)) s)
        (argsTimeCost arg1Es + (m * 198 + 288) + 7) :=
      miniStateOk_callSet hGfMul (fun _ _ _ _ h => h)
      (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ h => h)
      (fun _ _ _ _ ⟨_, _, _, _, _, hr⟩ => by rw [hr]; rfl)
      (i := 14) (argEs := arg1Es) (envOf := readEnv fp 15) (Δ := 306)
      (maxExtra := m * 370 + 425) (maxTime := m * 198 + 288)
      (fun s hf => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have hEv1 : evalArgs cfg witBits s.mem
            (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 0 xiV nxiV term0)
            arg1Es = [irred, m, nxiV, r1] := rfl
        have hSafe1 : argsSafe cfg witBits s.mem
            (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 0 xiV nxiV term0)
            arg1Es := by simp [argsSafe, arg1Es, MiniExpr.safe]
        have hlenS : s.mem.length ≤ s0.mem.length + 306 := hf.2.2
        have hs0M := hs0Max; dsimp only [etsrBodyMem] at hs0M
        have hBudOk : s.mem.length + 32 + (5 + 4 + 14 * 4 + (m * 370 + 360)) + 20 ≤
            cfg.maxMem := etsr_tag3_m1_bud_le (etsr_370_le_2300 m) hs0M hlenS
        refine ⟨hf, hSafe1, ⟨irred, m, nxiV, r1, hEv1, hiLo, hiHi, hnxiLt, hr1, h2mW⟩,
          by rw [hEv1]; dsimp only [List.getD, List.getElem?_cons_zero,
               List.getElem?_cons_succ, Option.getD_some]; exact hSubMem,
          by rw [hEv1]; dsimp only [List.getD, List.getElem?_cons_zero,
               List.getElem?_cons_succ, Option.getD_some]; exact hSubTime,
          by rw [hEv1, hA1m]; dsimp only [List.getD, List.getElem?_cons_zero,
               List.getElem?_cons_succ, Option.getD_some]; exact hBudOk⟩)
      (fun s s' rv hf hf' _ ⟨ir1, m1, a1, b1, ha1, hres1⟩ => by
        have hEv1 : evalArgs cfg witBits s.mem
            (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 0 xiV nxiV term0)
            arg1Es = [irred, m, nxiV, r1] := rfl
        rw [miniFrameOk_readEnv_eq hf.1, hEv1] at ha1
        injection ha1 with hiE hmE; injection hmE with hmE' haE
        injection haE with haE' hbE; injection hbE with hbE' _
        subst hiE hmE' haE' hbE'; injection hres1 with hrv
        have hupd : Function.update
            (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 0 xiV nxiV term0)
            14 rv = etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 0 xiV nxiV g1 := by
          rw [hrv, hg1Eq]; funext j; fin_cases j <;> rfl
        rw [miniFrameOk_readEnv_eq hf.1, hupd, hA1m] at hf'
        exact ⟨hf'.1, hf'.2.1, etsr_tag3_m1_post_le hf'.2.2⟩)
    intro code_ hxt_
    exact miniStateOk_mono (c' := m * 198 + 315) (fun _ h => h) (fun _ h => h)
      (by rw [hA1t]; exact etsr_mulXor_mono_time m) hM1Raw hxt_
  have hSA : MiniStateOk lib
      (seqMini ((MiniExpr.var 14 : MiniExpr 15).compile 0) (setLocalProg 0 11))
      cfg dataBits witBits
      (fun s => St 0 xiV nxiV g1 (306 + (m * 370 + 480)) s)
      (fun s => St g1 xiV nxiV g1 (324 + (m * 370 + 480)) s) 9 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (miniStateOk_setVar (i := 11) (e := (.var 14 : MiniExpr 15)) (envOf := readEnv fp 15)
        (Δ := 306 + (m * 370 + 480))
        (fun s hf => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hs0M := hs0Max; dsimp only [etsrBodyMem] at hs0M
          have hmc : (MiniExpr.var 14 : MiniExpr 15).memCost = 8 := rfl
          exact ⟨hf, trivial,
            (by rw [hmc]; exact etsr_tag3_sa_mem_le (etsr_370_le_2300 m) hs0M hf.2.2)⟩)
        (fun s s' hf hf' _ => by
          have hev : (MiniExpr.var 14 : MiniExpr 15).eval cfg witBits s.mem
              (readEnv fp 15 s) = g1 := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
          have hupd : Function.update
              (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 0 xiV nxiV g1)
              11 g1 = etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 g1 xiV nxiV g1 :=
            by funext j; fin_cases j <;> rfl
          have hmc : (MiniExpr.var 14 : MiniExpr 15).memCost = 8 := rfl
          rw [hev, miniFrameOk_readEnv_eq hf.1, hupd] at hf'
          have hs := hf'.2.2; rw [hmc] at hs
          exact ⟨hf'.1, hf'.2.1, etsr_tag3_sa_post_le hs⟩))
  have hM2 : MiniStateOk lib
      (seqMini (compileArgs 0 arg2Es) (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 14)))
      cfg dataBits witBits
      (fun s => St g1 xiV nxiV g1 (324 + (m * 370 + 480)) s)
      (fun s => St g1 xiV nxiV g2 (324 + 2 * (m * 370 + 480)) s) (m * 198 + 315) := by
    have hM2Raw : MiniStateOk lib
        (seqMini (compileArgs 0 arg2Es) (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 14)))
        cfg dataBits witBits
        (fun s => St g1 xiV nxiV g1 (324 + (m * 370 + 480)) s)
        (fun s => St g1 xiV nxiV g2 (324 + 2 * (m * 370 + 480)) s)
        (argsTimeCost arg2Es + (m * 198 + 288) + 7) :=
      miniStateOk_callSet hGfMul (fun _ _ _ _ h => h)
      (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ h => h)
      (fun _ _ _ _ ⟨_, _, _, _, _, hr⟩ => by rw [hr]; rfl)
      (i := 14) (argEs := arg2Es) (envOf := readEnv fp 15)
      (Δ := 324 + (m * 370 + 480))
      (maxExtra := m * 370 + 425) (maxTime := m * 198 + 288)
      (fun s hf => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have hEv2 : evalArgs cfg witBits s.mem
            (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 g1 xiV nxiV g1)
            arg2Es = [irred, m, xiV, r2] := rfl
        have hSafe2 : argsSafe cfg witBits s.mem
            (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 g1 xiV nxiV g1)
            arg2Es := by simp [argsSafe, arg2Es, MiniExpr.safe]
        have hlenS : s.mem.length ≤ s0.mem.length + (324 + (m * 370 + 480)) := hf.2.2
        have hs0M := hs0Max; dsimp only [etsrBodyMem] at hs0M
        have hBudOk : s.mem.length + 32 + (5 + 4 + 14 * 4 + (m * 370 + 360)) + 20 ≤
            cfg.maxMem := etsr_tag3_m2_bud_le (etsr_two370_le_2300 m) hs0M hlenS
        refine ⟨hf, hSafe2, ⟨irred, m, xiV, r2, hEv2, hiLo, hiHi, hxiLt, hr2, h2mW⟩,
          by rw [hEv2]; dsimp only [List.getD, List.getElem?_cons_zero,
               List.getElem?_cons_succ, Option.getD_some]; exact hSubMem,
          by rw [hEv2]; dsimp only [List.getD, List.getElem?_cons_zero,
               List.getElem?_cons_succ, Option.getD_some]; exact hSubTime,
          by rw [hEv2, hA2m]; dsimp only [List.getD, List.getElem?_cons_zero,
               List.getElem?_cons_succ, Option.getD_some]; exact hBudOk⟩)
      (fun s s' rv hf hf' _ ⟨ir1, m1, a1, b1, ha1, hres1⟩ => by
        have hEv2 : evalArgs cfg witBits s.mem
            (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 g1 xiV nxiV g1)
            arg2Es = [irred, m, xiV, r2] := rfl
        rw [miniFrameOk_readEnv_eq hf.1, hEv2] at ha1
        injection ha1 with hiE hmE; injection hmE with hmE' haE
        injection haE with haE' hbE; injection hbE with hbE' _
        subst hiE hmE' haE' hbE'; injection hres1 with hrv
        have hupd : Function.update
            (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 g1 xiV nxiV g1)
            14 rv = etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 g1 xiV nxiV g2 := by
          rw [hrv, hg2Eq]; funext j; fin_cases j <;> rfl
        rw [miniFrameOk_readEnv_eq hf.1, hupd, hA2m] at hf'
        exact ⟨hf'.1, hf'.2.1, etsr_tag3_m2_post_le hf'.2.2⟩)
    intro code_ hxt_
    exact miniStateOk_mono (c' := m * 198 + 315) (fun _ h => h) (fun _ h => h)
      (by rw [hA2t]; exact etsr_mulXor_mono_time m) hM2Raw hxt_
  have hXA : MiniStateOk lib
      (seqMini ((MiniExpr.bin .bxor (.var 11) (.var 14) : MiniExpr 15).compile 0)
        (setLocalProg 0 11))
      cfg dataBits witBits
      (fun s => St g1 xiV nxiV g2 (324 + 2 * (m * 370 + 480)) s)
      (fun s => ∃ xi n2 term, St tgt xi n2 term (224 + (740 * m + 1115)) s) 15 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (miniStateOk_setVar (i := 11)
        (e := (.bin .bxor (.var 11) (.var 14) : MiniExpr 15))
        (envOf := readEnv fp 15) (Δ := 324 + 2 * (m * 370 + 480))
        (fun s hf => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hs0M := hs0Max; dsimp only [etsrBodyMem] at hs0M
          have hmc : (MiniExpr.bin .bxor (.var 11) (.var 14) : MiniExpr 15).memCost = 18 := rfl
          exact ⟨hf, ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩,
            by rw [hmc]; exact etsr_tag3_xa_mem_le (etsr_two370_le_2300 m) hs0M hf.2.2⟩)
        (fun s s' hf hf' _ => by
          have hev : (MiniExpr.bin .bxor (.var 11) (.var 14) : MiniExpr 15).eval cfg witBits
              s.mem (readEnv fp 15 s) = tgt := by
            rw [miniFrameOk_readEnv_eq hf.1]; exact hg12
          have hupd : Function.update
              (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 g1 xiV nxiV g2)
              11 tgt =
              etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 tgt xiV nxiV g2 := by
            funext j; fin_cases j <;> rfl
          have hmc : (MiniExpr.bin .bxor (.var 11) (.var 14) : MiniExpr 15).memCost = 18 := rfl
          rw [hev, miniFrameOk_readEnv_eq hf.1, hupd] at hf'
          have hs := hf'.2.2; rw [hmc] at hs
          rw [show 740 * m = 2 * (m * 370) by ring]
          exact ⟨xiV, nxiV, g2, hf'.1, hf'.2.1, etsr_tag3_xa_post_le hs⟩))
  intro code_ hxt_
  exact t5_monoCast
    (miniStateOk_seq hLd (miniStateOk_seq hSNx (miniStateOk_seq hM1
      (miniStateOk_seq hSA (miniStateOk_seq hM2 hXA)))))
    (by dsimp only [etsrTag3Body])
    (fun _ h => h) (fun _ h => h) (etsr_tag3_run_time_le m) hxt_

private theorem etsr_tag2_execOk {lib : List MiniInstr} {gfMulOff : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hGfMul : MiniSubSpec (gfMulCode coreOffs.offF2PolyMul coreOffs.offF2PolyMod) lib gfMulOff
      cfg dataBits witBits
      (fun _ args => ∃ irred m a b, args = [irred, m, a, b] ∧
        2 ^ m ≤ irred ∧ irred < 2 ^ (m + 1) ∧ a < 2 ^ m ∧ b < 2 ^ m ∧ 2 * m + 1 < cfg.W)
      (fun _ args _ res => ∃ irred m a b, args = [irred, m, a, b] ∧
        res = [gfMul irred m a b])
      (fun args => 5 + 4 + 14 * 4 + ((args.getD 1 0) * 370 + 360))
      (fun args => 2 + 6 * 4 + ((args.getD 1 0) * 198 + 262)))
    {Mut : ℕ → Prop} {vs cs : List ℕ} {fp : ℕ} {s0 : MiniState}
    {irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 tgt xi0 : ℕ}
    (h32W : 32 ≤ 2 ^ cfg.W) (hs0Max : s0.mem.length + etsrBodyMem m ≤ cfg.maxMem)
    (hiLo : 2 ^ m ≤ irred) (hiHi : irred < 2 ^ (m + 1)) (h2mW : 2 * m + 1 < cfg.W)
    (h1m : 1 < 2 ^ m) (hr1 : r1 < 2 ^ m) (hr2 : r2 < 2 ^ m) (_ht2 : tag0 = 2)
    (hOpTag2 : ∃ t0 t1 t2 t3, f3_0 = qGateMask t0 t1 t2 t3 ∧
      tgt = (if t0 then gfMul irred m (1 ^^^ r1) (1 ^^^ r2) else 0) ^^^
            (if t1 then gfMul irred m (1 ^^^ r1) r2 else 0) ^^^
            (if t2 then gfMul irred m r1 (1 ^^^ r2) else 0) ^^^
            (if t3 then gfMul irred m r1 r2 else 0)) :
    MiniStateOk lib (etsrTag2Body gfMulOff) cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 15 s0
        (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 0 xi0 0 0) vs cs 224 s)
      (fun s => ∃ xi n2 term, FrameInv cfg Mut dataBits witBits fp 15 s0
        (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 tgt xi n2 term) vs cs
        (212 + (1480 * m + 2140)) s)
      (792 * m + 1390) := by
  let St := fun acc xi n2 term Δ s =>
    FrameInv cfg Mut dataBits witBits fp 15 s0
      (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 acc xi n2 term) vs cs Δ s
  let n1V := 1 ^^^ r1
  let n2V := 1 ^^^ r2
  have hn1Lt : n1V < 2 ^ m := Nat.xor_lt_two_pow h1m hr1
  have hn2Lt : n2V < 2 ^ m := Nat.xor_lt_two_pow h1m hr2
  have hSn1 : MiniStateOk lib
      (seqMini ((MiniExpr.bin .bxor (.const 1) (.var 5) : MiniExpr 15).compile 0)
        (setLocalProg 0 12))
      cfg dataBits witBits (St 0 xi0 0 0 224) (St 0 n1V 0 0 246) 11 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (miniStateOk_setVar (i := 12) (e := (.bin .bxor (.const 1) (.var 5) : MiniExpr 15))
        (envOf := readEnv fp 15) (Δ := 224)
        (fun s hf => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have := hf.2.2; dsimp only [etsrBodyMem] at hs0Max
          have hmc : (MiniExpr.bin .bxor (.const 1) (.var 5) : MiniExpr 15).memCost = 12 := rfl
          exact ⟨hf, ⟨by simp [isMiniBinOp], Nat.lt_of_lt_of_le (by decide : 1 < 32) h32W,
            trivial, trivial⟩, by rw [hmc]; omega⟩)
        (fun s s' hf hf' _ => by
          have hev : (MiniExpr.bin .bxor (.const 1) (.var 5) : MiniExpr 15).eval cfg witBits
              s.mem (readEnv fp 15 s) = n1V := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
          have hupd : Function.update
              (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 0 xi0 0 0) 12 n1V =
              etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 0 n1V 0 0 := by
            funext j; fin_cases j <;> rfl
          have hmc : (MiniExpr.bin .bxor (.const 1) (.var 5) : MiniExpr 15).memCost = 12 := rfl
          rw [hev, miniFrameOk_readEnv_eq hf.1, hupd] at hf'
          exact ⟨hf'.1, hf'.2.1, by have := hf'.2.2; rw [hmc] at this; omega⟩))
  have hSn2 : MiniStateOk lib
      (seqMini ((MiniExpr.bin .bxor (.const 1) (.var 6) : MiniExpr 15).compile 0)
        (setLocalProg 0 13))
      cfg dataBits witBits (St 0 n1V 0 0 246) (fun s => ∃ term, St 0 n1V n2V term 268 s) 11 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (miniStateOk_setVar (i := 13) (e := (.bin .bxor (.const 1) (.var 6) : MiniExpr 15))
        (envOf := readEnv fp 15) (Δ := 246)
        (fun s hf => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have := hf.2.2; dsimp only [etsrBodyMem] at hs0Max
          have hmc : (MiniExpr.bin .bxor (.const 1) (.var 6) : MiniExpr 15).memCost = 12 := rfl
          exact ⟨hf, ⟨by simp [isMiniBinOp], Nat.lt_of_lt_of_le (by decide : 1 < 32) h32W,
            trivial, trivial⟩, by rw [hmc]; omega⟩)
        (fun s s' hf hf' _ => by
          have hev : (MiniExpr.bin .bxor (.const 1) (.var 6) : MiniExpr 15).eval cfg witBits
              s.mem (readEnv fp 15 s) = n2V := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
          have hupd : Function.update
              (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 0 n1V 0 0) 13 n2V =
              etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 0 n1V n2V 0 := by
            funext j; fin_cases j <;> rfl
          have hmc : (MiniExpr.bin .bxor (.const 1) (.var 6) : MiniExpr 15).memCost = 12 := rfl
          rw [hev, miniFrameOk_readEnv_eq hf.1, hupd] at hf'
          exact ⟨0, hf'.1, hf'.2.1, by have := hf'.2.2; rw [hmc] at this; omega⟩))
  let v0 := if f3_0 &&& 1 ≠ 0 then gfMul irred m n1V n2V else 0
  let v1 := v0 ^^^ if f3_0 &&& 2 ≠ 0 then gfMul irred m n1V r2 else 0
  let v2 := v1 ^^^ if f3_0 &&& 4 ≠ 0 then gfMul irred m r1 n2V else 0
  let v3 := v2 ^^^ if f3_0 &&& 8 ≠ 0 then gfMul irred m r1 r2 else 0
  have hv3 : v3 = tgt := by
    obtain ⟨t0, t1, t2, t3, hf3, htg⟩ := hOpTag2
    have hm0 : (f3_0 &&& 1 ≠ 0) ↔ t0 = true := by
      rw [hf3]; cases t0 <;> cases t1 <;> cases t2 <;> cases t3 <;> decide
    have hm1 : (f3_0 &&& 2 ≠ 0) ↔ t1 = true := by
      rw [hf3]; cases t0 <;> cases t1 <;> cases t2 <;> cases t3 <;> decide
    have hm2 : (f3_0 &&& 4 ≠ 0) ↔ t2 = true := by
      rw [hf3]; cases t0 <;> cases t1 <;> cases t2 <;> cases t3 <;> decide
    have hm3 : (f3_0 &&& 8 ≠ 0) ↔ t3 = true := by
      rw [hf3]; cases t0 <;> cases t1 <;> cases t2 <;> cases t3 <;> decide
    rw [htg]; dsimp only [v3, v2, v1, v0, n1V, n2V]
    simp only [hm0, hm1, hm2, hm3]
  let mkMX := etsr_mulXor_execOk (Mut := Mut) (fp := fp) (s0 := s0) (vs := vs) (cs := cs)
    (opPtr := opPtr) (xPtr := xPtr) (r1 := r1) (r2 := r2) (tag0 := tag0)
    (f1_0 := f1_0) (f2_0 := f2_0) (f3_0 := f3_0) (bV := bV) hGfMul h32W hs0Max hiLo hiHi h2mW
  have hp00 : MiniStateOk _ _ _ _ _ _ _ _ :=
    mkMX 1 ⟨12, by decide⟩ ⟨13, by decide⟩ n1V n2V 0 n1V n2V 268
    (by decide) (by decide) (by decide) (by decide) (by decide) hn1Lt hn2Lt
    (by dsimp only [etsrBodyMem]; omega) (fun _ => rfl) (fun _ => rfl)
  have hp01 : MiniStateOk _ _ _ _ _ _ _ _ :=
    mkMX 2 ⟨12, by decide⟩ ⟨6, by decide⟩ n1V r2 (0 ^^^ v0) n1V n2V
    (268 + (m * 370 + 520)) (by decide) (by decide) (by decide) (by decide) (by decide)
    hn1Lt hr2 (by dsimp only [etsrBodyMem]; omega) (fun _ => rfl) (fun _ => rfl)
  have hp10 : MiniStateOk _ _ _ _ _ _ _ _ :=
    mkMX 4 ⟨5, by decide⟩ ⟨13, by decide⟩ r1 n2V v1 n1V n2V
    (268 + (m * 370 + 520) + (m * 370 + 520)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hr1 hn2Lt (by dsimp only [etsrBodyMem]; omega)
    (fun _ => rfl) (fun _ => rfl)
  have hp11 : MiniStateOk _ _ _ _ _ _ _ _ :=
    mkMX 8 ⟨5, by decide⟩ ⟨6, by decide⟩ r1 r2 v2 n1V n2V
    (268 + (m * 370 + 520) + (m * 370 + 520) + (m * 370 + 520))
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hr1 hr2 (by dsimp only [etsrBodyMem]; omega) (fun _ => rfl) (fun _ => rfl)
  have hp01' : MiniStateOk lib (etsrMulXor gfMulOff 2 (.var 12) (.var 6)) cfg dataBits witBits
      (fun s => ∃ term, St (0 ^^^ v0) n1V n2V term (268 + (m * 370 + 520)) s)
      (fun s => ∃ term, St v1 n1V n2V term (268 + 2 * (m * 370 + 520)) s) (m * 198 + 340) :=
    miniStateOk_mono (fun _ h => h)
      (fun _ ⟨t, hf⟩ => ⟨t, by rw [Nat.zero_xor] at hf; exact ⟨hf.1, hf.2.1, by
        have := hf.2.2; linarith⟩⟩) le_rfl hp01
  have hp10' : MiniStateOk lib (etsrMulXor gfMulOff 4 (.var 5) (.var 13)) cfg dataBits witBits
      (fun s => ∃ term, St v1 n1V n2V term (268 + 2 * (m * 370 + 520)) s)
      (fun s => ∃ term, St v2 n1V n2V term (268 + 3 * (m * 370 + 520)) s) (m * 198 + 340) :=
    miniStateOk_mono (fun _ ⟨t, hf⟩ => ⟨t, ⟨hf.1, hf.2.1, by have := hf.2.2; linarith⟩⟩)
      (fun _ ⟨t, hf⟩ => ⟨t, ⟨hf.1, hf.2.1, by have := hf.2.2; linarith⟩⟩) le_rfl hp10
  have hp11' : MiniStateOk lib (etsrMulXor gfMulOff 8 (.var 5) (.var 6)) cfg dataBits witBits
      (fun s => ∃ term, St v2 n1V n2V term (268 + 3 * (m * 370 + 520)) s)
      (fun s => ∃ xi n2 term, St tgt xi n2 term (212 + (1480 * m + 2140)) s) (m * 198 + 340) :=
    miniStateOk_mono (fun _ ⟨t, hf⟩ => ⟨t, ⟨hf.1, hf.2.1, by have := hf.2.2; linarith⟩⟩)
      (fun _ ⟨t, hf⟩ => ⟨n1V, n2V, t, by rw [← hv3]; exact ⟨hf.1, hf.2.1, by
        have := hf.2.2; linarith⟩⟩) le_rfl hp11
  intro code_ hxt_
  dsimp only [etsrTag2Body, St]
  exact miniStateOk_mono (fun _ h => h) (fun _ h => h) (by omega)
    (miniStateOk_seq hSn1 (miniStateOk_seq hSn2 (miniStateOk_seq hp00
      (miniStateOk_seq hp01' (miniStateOk_seq hp10' hp11'))))) hxt_

private theorem etsr_tail_b45 {lib : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} {Mut : ℕ → Prop} {vs cs : List ℕ} {fp : ℕ}
    {s0 : MiniState} {irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 Δ3 tgt : ℕ}
    (hs0Max : s0.mem.length + etsrBodyMem m ≤ cfg.maxMem)
    (hΔ3Bud : Δ3 ≤ 1480 * m + 2364)
    (hOpChar : tag0 ≤ 6 ∧ tgt < 2 ^ m ∧ (tag0 = 4 ∨ tag0 = 5 → tgt = r1) ∧
      (tag0 = 6 → tgt = r1 ^^^ r2)) :
    MiniStateOk lib (seqMini (etsrCondTag45.compile 0)
      (ifJzMini [] (seqMini ((MiniExpr.var 5 : MiniExpr 15).compile 0) (setLocalProg 0 11))))
      cfg dataBits witBits
      (fun s => ∃ xi n2 term, FrameInv cfg Mut dataBits witBits fp 15 s0
        (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0
          (if tag0 ≤ 3 then tgt else 0) xi n2 term) vs cs Δ3 s)
      (fun s => ∃ xi n2 term, FrameInv cfg Mut dataBits witBits fp 15 s0
        (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0
          (if tag0 ≤ 5 then tgt else 0) xi n2 term) vs cs (Δ3 + 44) s) 24 := by
  let St := fun acc xi n2 term Δ s =>
    FrameInv cfg Mut dataBits witBits fp 15 s0
      (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 acc xi n2 term) vs cs Δ s
  let b3Acc := if tag0 ≤ 3 then tgt else 0
  let Δ45 := Δ3 + 44
  let b45Acc := if tag0 ≤ 5 then tgt else 0
  let B45St := fun s => ∃ xi n2 term, St b45Acc xi n2 term Δ45 s
  have hcMem : etsrCondTag45.memCost = 26 := rfl
  have hcTime : etsrCondTag45.timeCost = 13 := rfl
  have hEv : ∀ mem xi n2 term, etsrCondTag45.eval cfg witBits mem
      (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 b3Acc xi n2 term) =
      ((if tag0 = 4 then 1 else 0) ||| (if tag0 = 5 then 1 else 0)) := fun _ _ _ _ => rfl
  intro code' hext' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨xi0, n2_0, term0, hf3⟩ hcont'
  have hElse : MiniStateOk lib
      (seqMini ((MiniExpr.var 5 : MiniExpr 15).compile 0) (setLocalProg 0 11))
      cfg dataBits witBits
      (fun s => (tag0 = 4 ∨ tag0 = 5) ∧ FrameInv cfg Mut dataBits witBits fp 15 s0
        (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 b3Acc xi0 n2_0 term0)
        vs cs (Δ3 + etsrCondTag45.memCost) s)
      B45St 9 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (miniStateOk_setVar (i := 11) (e := (.var 5 : MiniExpr 15)) (envOf := readEnv fp 15)
        (Δ := Δ3 + 26)
        (fun s ⟨_, hf⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have := hf.2.2; dsimp only [etsrBodyMem] at hs0Max
          have hmc : (MiniExpr.var 5 : MiniExpr 15).memCost = 8 := rfl
          exact ⟨hf, trivial, by rw [hmc]; omega⟩)
        (fun s s' ⟨h45, hf⟩ hf' _ => by
          have hev : (MiniExpr.var 5 : MiniExpr 15).eval cfg witBits s.mem
              (readEnv fp 15 s) = r1 := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
          have hrTgt : r1 = tgt :=
            (hOpChar.2.2.1 h45).symm
          have hb45T : b45Acc = r1 := by
            rw [hrTgt]; dsimp only [b45Acc]
            rw [if_pos (by cases h45 <;> omega)]
          have hupd : Function.update
              (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 b3Acc xi0 n2_0 term0)
              11 r1 =
              etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 b45Acc xi0 n2_0 term0 := by
            rw [hb45T]
            funext ⟨j, hj⟩; revert hj
            match j with
            | 0 => intro _; rfl | 1 => intro _; rfl | 2 => intro _; rfl | 3 => intro _; rfl
            | 4 => intro _; rfl | 5 => intro _; rfl | 6 => intro _; rfl | 7 => intro _; rfl
            | 8 => intro _; rfl | 9 => intro _; rfl | 10 => intro _; rfl | 11 => intro _; rfl
            | 12 => intro _; rfl | 13 => intro _; rfl | 14 => intro _; rfl
            | _ + 15 => intro h; exact absurd h (by omega)
          have hmc : (MiniExpr.var 5 : MiniExpr 15).memCost = 8 := rfl
          rw [hev, miniFrameOk_readEnv_eq hf.1, hupd] at hf'
          exact ⟨xi0, n2_0, term0, hf'.1, hf'.2.1, by
            have := hf'.2.2; rw [hmc] at this; omega⟩))
  have hRun45 : MiniStateOk lib (seqMini (etsrCondTag45.compile 0)
      (ifJzMini [] (seqMini ((MiniExpr.var 5 : MiniExpr 15).compile 0) (setLocalProg 0 11))))
      cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 15 s0
        (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 b3Acc xi0 n2_0 term0)
        vs cs Δ3 s)
      B45St 24 := by
    have hRun45Raw : MiniStateOk lib (seqMini (etsrCondTag45.compile 0)
        (ifJzMini [] (seqMini ((MiniExpr.var 5 : MiniExpr 15).compile 0) (setLocalProg 0 11))))
        cfg dataBits witBits
        (fun s => FrameInv cfg Mut dataBits witBits fp 15 s0
          (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 b3Acc xi0 n2_0 term0)
          vs cs Δ3 s)
        B45St (etsrCondTag45.timeCost + 9 + 2) :=
      etsr_ifSkipOk (condE := etsrCondTag45) (condProp := tag0 = 4 ∨ tag0 = 5)
      (fun s hf => by
        have h32W : 32 ≤ 2 ^ cfg.W := Nat.pow_le_pow_right (by decide : 0 < 2) cfg.hW5
        have := hf.2.2; dsimp only [etsrBodyMem] at hs0Max
        refine ⟨hf, ⟨by simp [isMiniBinOp], ⟨by simp [isMiniBinOp], trivial,
            by dsimp only [MiniExpr.safe]; omega, trivial⟩,
          ⟨by simp [isMiniBinOp], trivial, by dsimp only [MiniExpr.safe]; omega, trivial⟩,
          trivial⟩,
          by rw [hcMem]; omega,
          fun h0 => by
            rw [hEv s.mem xi0 n2_0 term0] at h0
            rintro (h | h) <;> simp [h] at h0,
          fun hnz => by
            rw [hEv s.mem xi0 n2_0 term0] at hnz
            by_contra h
            have h4 : tag0 ≠ 4 := fun e => h (Or.inl e)
            have h5 : tag0 ≠ 5 := fun e => h (Or.inr e)
            simp [h4, h5] at hnz⟩)
      (fun s hne hf => by
        have h4 : tag0 ≠ 4 := fun e => hne (Or.inl e)
        have h5 : tag0 ≠ 5 := fun e => hne (Or.inr e)
        have hb45Eq : b45Acc = b3Acc := by
          dsimp only [b45Acc, b3Acc]
          by_cases h3 : tag0 ≤ 3 <;> [simp [h3, show tag0 ≤ 5 by omega];
            simp [h3, show ¬ tag0 ≤ 5 by omega]]
        exact ⟨xi0, n2_0, term0, by
          rw [hb45Eq]; exact ⟨hf.1, hf.2.1, by have := hf.2.2; rw [hcMem] at this; omega⟩⟩)
      hElse
      (fun _ ⟨xi, n2, t, hf⟩ => ⟨hf.1.1.hLen, by
        have := hf.2.2; dsimp only [etsrBodyMem] at hs0Max; omega⟩)
      (fun _ p ⟨xi, n2, t, hf⟩ => ⟨xi, n2, t, frameInv_with_pc p hf⟩)
    intro code_ hxt_
    exact miniStateOk_mono (c' := 24) (fun _ h => h) (fun _ h => h)
      (by rw [hcTime]) hRun45Raw hxt_
  exact hRun45 hext' hc' hrel' hlen' hpc' hf3 hcont'

private theorem etsr_tail_b6 {lib : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} {Mut : ℕ → Prop} {vs cs : List ℕ} {fp : ℕ}
    {s0 : MiniState} {irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 Δ3 tgt : ℕ}
    (hs0Max : s0.mem.length + etsrBodyMem m ≤ cfg.maxMem)
    (hΔ3Bud : Δ3 ≤ 1480 * m + 2364)
    (hOpChar : tag0 ≤ 6 ∧ tgt < 2 ^ m ∧ (tag0 = 4 ∨ tag0 = 5 → tgt = r1) ∧
      (tag0 = 6 → tgt = r1 ^^^ r2)) :
    MiniStateOk lib (seqMini ((etsrCondTag 6).compile 0)
      (ifJzMini [] (seqMini ((MiniExpr.bin .bxor (.var 5) (.var 6) : MiniExpr 15).compile 0)
        (setLocalProg 0 11))))
      cfg dataBits witBits
      (fun s => ∃ xi n2 term, FrameInv cfg Mut dataBits witBits fp 15 s0
        (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0
          (if tag0 ≤ 5 then tgt else 0) xi n2 term) vs cs (Δ3 + 44) s)
      (fun s => ∃ xi n2 term, FrameInv cfg Mut dataBits witBits fp 15 s0
        (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 tgt xi n2 term)
        vs cs (Δ3 + 44 + 40) s) 22 := by
  let St := fun acc xi n2 term Δ s =>
    FrameInv cfg Mut dataBits witBits fp 15 s0
      (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 acc xi n2 term) vs cs Δ s
  let Δ45 := Δ3 + 44
  let b45Acc := if tag0 ≤ 5 then tgt else 0
  let Δ6 := Δ45 + 40
  let B6St := fun s => ∃ xi n2 term, St tgt xi n2 term Δ6 s
  let cond6 := etsrCondTag 6
  have hcMem : cond6.memCost = 12 := rfl
  have hcTime : cond6.timeCost = 6 := rfl
  have hEv : ∀ mem xi n2 term, cond6.eval cfg witBits mem
      (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 b45Acc xi n2 term) =
      if tag0 = 6 then 1 else 0 := fun _ _ _ _ => by
        by_cases ht : tag0 = 6 <;>
          simp [cond6, etsrCondTag, MiniExpr.eval, miniBinEval, etsrEnv, ht]
  intro code' hext' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨xi0, n2_0, term0, hf45⟩ hcont'
  have hElse : MiniStateOk lib
      (seqMini ((MiniExpr.bin .bxor (.var 5) (.var 6) : MiniExpr 15).compile 0)
        (setLocalProg 0 11))
      cfg dataBits witBits
      (fun s => tag0 = 6 ∧ FrameInv cfg Mut dataBits witBits fp 15 s0
        (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 b45Acc xi0 n2_0 term0)
        vs cs (Δ45 + cond6.memCost) s)
      B6St 14 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (miniStateOk_setVar (i := 11)
        (e := (.bin .bxor (.var 5) (.var 6) : MiniExpr 15))
        (envOf := readEnv fp 15) (Δ := Δ45 + 12)
        (fun s ⟨_, hf⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hml := hf.2.2; dsimp only [etsrBodyMem] at hs0Max
          have hmc : (MiniExpr.bin .bxor (.var 5) (.var 6) : MiniExpr 15).memCost = 18 := rfl
          exact ⟨hf, ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩, by
            rw [hmc]
            try dsimp only [etsrBodyMem] at hs0Max
            try dsimp only [Δ45]
            omega⟩)
        (fun s s' ⟨ht6, hf⟩ hf' _ => by
          have hev : (MiniExpr.bin .bxor (.var 5) (.var 6) : MiniExpr 15).eval cfg witBits
              s.mem (readEnv fp 15 s) = r1 ^^^ r2 := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
          have hTgtEq : r1 ^^^ r2 = tgt := (hOpChar.2.2.2 ht6).symm
          have hupd : Function.update
              (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 b45Acc xi0 n2_0 term0)
              11 (r1 ^^^ r2) =
              etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 tgt xi0 n2_0 term0 := by
            rw [hTgtEq]
            funext ⟨j, hj⟩; revert hj
            match j with
            | 0 => intro _; rfl | 1 => intro _; rfl | 2 => intro _; rfl | 3 => intro _; rfl
            | 4 => intro _; rfl | 5 => intro _; rfl | 6 => intro _; rfl | 7 => intro _; rfl
            | 8 => intro _; rfl | 9 => intro _; rfl | 10 => intro _; rfl | 11 => intro _; rfl
            | 12 => intro _; rfl | 13 => intro _; rfl | 14 => intro _; rfl
            | _ + 15 => intro h; exact absurd h (by omega)
          have hmc : (MiniExpr.bin .bxor (.var 5) (.var 6) : MiniExpr 15).memCost = 18 := rfl
          have hf1 := hf'.1
          rw [hev, miniFrameOk_readEnv_eq hf.1, hupd] at hf1
          have hml := hf'.2.2; rw [hmc] at hml
          exact ⟨xi0, n2_0, term0, hf1, hf'.2.1, by
            try dsimp only [etsrBodyMem] at hs0Max
            try dsimp only [Δ6, Δ45] at *
            omega⟩))
  have hRun6 : MiniStateOk lib (seqMini (cond6.compile 0)
      (ifJzMini [] (seqMini ((MiniExpr.bin .bxor (.var 5) (.var 6) : MiniExpr 15).compile 0)
        (setLocalProg 0 11))))
      cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 15 s0
        (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 b45Acc xi0 n2_0 term0)
        vs cs Δ45 s)
      B6St 22 := by
    have hRun6Raw : MiniStateOk lib (seqMini (cond6.compile 0)
        (ifJzMini [] (seqMini ((MiniExpr.bin .bxor (.var 5) (.var 6) : MiniExpr 15).compile 0)
          (setLocalProg 0 11))))
        cfg dataBits witBits
        (fun s => FrameInv cfg Mut dataBits witBits fp 15 s0
          (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 b45Acc xi0 n2_0 term0)
          vs cs Δ45 s)
        B6St (cond6.timeCost + 14 + 2) :=
      etsr_ifSkipOk (condE := cond6) (condProp := tag0 = 6)
      (fun s hf => by
        have h32W : 32 ≤ 2 ^ cfg.W := Nat.pow_le_pow_right (by decide : 0 < 2) cfg.hW5
        have hml := hf.2.2; dsimp only [etsrBodyMem] at hs0Max
        refine ⟨hf, ⟨by simp [isMiniBinOp], trivial,
            by dsimp only [MiniExpr.safe]; omega, trivial⟩,
          (by
            rw [hcMem]
            try dsimp only [etsrBodyMem] at hs0Max
            try dsimp only [Δ45]
            omega),
          fun h0 => by rw [hEv s.mem xi0 n2_0 term0] at h0; intro h; simp [h] at h0,
          fun hnz => by rw [hEv s.mem xi0 n2_0 term0] at hnz; by_contra h; simp [h] at hnz⟩)
      (fun s hne hf => by
        have hle5 : tag0 ≤ 5 := by have := hOpChar.1; omega
        have hb45Eq : b45Acc = tgt := by dsimp only [b45Acc]; rw [if_pos hle5]
        have hf1 := hf.1; rw [hb45Eq] at hf1
        have hml := hf.2.2; rw [hcMem] at hml
        exact ⟨xi0, n2_0, term0, hf1, hf.2.1, by
          try dsimp only [etsrBodyMem] at hs0Max
          try dsimp only [Δ6, Δ45] at *
          omega⟩)
      hElse
      (fun _ ⟨xi, n2, t, hf⟩ => ⟨hf.1.1.hLen, by
        have hml := hf.2.2
        try dsimp only [etsrBodyMem] at hs0Max
        try dsimp only [Δ6, Δ45] at hml
        omega⟩)
      (fun _ p ⟨xi, n2, t, hf⟩ => ⟨xi, n2, t, frameInv_with_pc p hf⟩)
    intro code_ hxt_
    exact miniStateOk_mono (c' := 22) (fun _ h => h) (fun _ h => h)
      (by rw [hcTime]) hRun6Raw hxt_
  exact hRun6 hext' hc' hrel' hlen' hpc' hf45 hcont'

private theorem etsr_tail_execOk {lib : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} {Mut : ℕ → Prop} {vs cs : List ℕ} {fp : ℕ}
    {orig s0 : MiniState} {irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 Δ3 tgt : ℕ}
    {op : T5StageOp}
    (_h32W : 32 ≤ 2 ^ cfg.W) (hMutB : ∀ a, Mut a → cfg.minAddr ≤ a ∧ a < fp)
    (hfrOrig : MemFrame cfg.M (fun _ => False) orig s0)
    (hop0 : T5OpMemOk cfg orig.mem opPtr op)
    (hx0 : ∀ j, j < bV → xPtr + j < orig.mem.length ∧ xPtr + j ≠ cfg.M ∧
      orig.mem.getD (xPtr + j) 0 < 2 ^ m)
    (hs0Max : s0.mem.length + etsrBodyMem m ≤ cfg.maxMem)
    (hΔ3Bud : Δ3 ≤ 1480 * m + 2364)
    (htgtEq : tgt = evalT5StageRule irred m bV op
        (fun idx => orig.mem.getD (xPtr + idx.1) 0) r1 r2)
    (hOpChar : tag0 ≤ 6 ∧ tgt < 2 ^ m ∧ (tag0 = 4 ∨ tag0 = 5 → tgt = r1) ∧
      (tag0 = 6 → tgt = r1 ^^^ r2)) :
    MiniStateOk lib
      (seqMini (seqMini (etsrCondTag45.compile 0) (ifJzMini [] (seqMini
          ((MiniExpr.var 5 : MiniExpr 15).compile 0) (setLocalProg 0 11))))
        (seqMini (seqMini ((etsrCondTag 6).compile 0) (ifJzMini [] (seqMini
            ((MiniExpr.bin .bxor (.var 5) (.var 6) : MiniExpr 15).compile 0)
            (setLocalProg 0 11))))
          (seqMini ((MiniExpr.var 11 : MiniExpr 15).compile 0) freeFrameProg)))
      cfg dataBits witBits
      (fun s => ∃ xi n2 term, FrameInv cfg Mut dataBits witBits fp 15 s0
        (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0
          (if tag0 ≤ 3 then tgt else 0) xi n2 term) vs cs Δ3 s)
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 15) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + etsrBodyMem m ∧
        EvalT5StageRulePost cfg orig.mem [irred, m, bV, opPtr, xPtr, r1, r2] s'.mem res)
      (24 + 22 + 6) := by
  let xFn : Fin bV → ℕ := fun idx => orig.mem.getD (xPtr + idx.1) 0
  let St := fun acc xi n2 term Δ s =>
    FrameInv cfg Mut dataBits witBits fp 15 s0
      (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 acc xi n2 term) vs cs Δ s
  let Δ45 := Δ3 + 44
  let Δ6 := Δ45 + 40
  let B6St := fun s => ∃ xi n2 term, St tgt xi n2 term Δ6 s
  have hRet : MiniStateOk lib
      (seqMini ((MiniExpr.var 11 : MiniExpr 15).compile 0) freeFrameProg)
      cfg dataBits witBits B6St
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 15) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + etsrBodyMem m ∧
        EvalT5StageRulePost cfg orig.mem [irred, m, bV, opPtr, xPtr, r1, r2] s'.mem res) 6 := by
    intro code' hext' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨xi0, n2_0, term0, hf6⟩ hcont'
    have hR : MiniStateOk lib
        (seqMini ((MiniExpr.var 11 : MiniExpr 15).compile 0) freeFrameProg)
        cfg dataBits witBits (St tgt xi0 n2_0 term0 Δ6)
        (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
          MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 15) s0 s' ∧
          s'.mem.length ≤ s0.mem.length + Δ6 + (MiniExpr.var 11 : MiniExpr 15).memCost + 4 ∧
          EvalT5StageRulePost cfg s0.mem [irred, m, bV, opPtr, xPtr, r1, r2] s'.mem res)
        ((MiniExpr.var 11 : MiniExpr 15).timeCost + 2) :=
      miniStateOk_returnExpr (lib := lib) (cfg := cfg) (Mut := Mut)
      (dataBits := dataBits) (witBits := witBits) (fp := fp) (K := 15) (s0 := s0)
      (vs := vs) (cs := cs) (e := (.var 11 : MiniExpr 15))
      (P := St tgt xi0 n2_0 term0 Δ6) (envOf := readEnv fp 15) (Δ := Δ6)
      (PostMem := EvalT5StageRulePost cfg) (args := [irred, m, bV, opPtr, xPtr, r1, r2])
      hMutB
      (fun s hf => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have := hf.2.2; dsimp only [etsrBodyMem] at hs0Max
        have hmc : (MiniExpr.var 11 : MiniExpr 15).memCost = 8 := rfl
        exact ⟨hf, trivial, by rw [hmc]; dsimp only [Δ6, Δ45] at this; omega⟩)
      (fun s s' hf _ hml => by
        have hev : (MiniExpr.var 11 : MiniExpr 15).eval cfg witBits s.mem
            (readEnv fp 15 s) = tgt := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
        rw [hev]
        refine ⟨irred, m, bV, opPtr, xPtr, r1, r2, tgt, rfl, rfl, hOpChar.2.1, fun op' hop' _ => ?_⟩
        have hopEq : op' = op := t5OpMemOk_unique hop' (t5OpMemOk_frameFalse hfrOrig hop0)
        subst hopEq
        have hxEq : (fun idx : Fin bV => s0.mem.getD (xPtr + idx.1) 0) = xFn := by
          funext idx
          exact (memFrame_false_range_getD hfrOrig
            (fun u hu => ⟨(hx0 u hu).1, (hx0 u hu).2.1⟩) idx.1 idx.2).2.2
        rw [hxEq]; dsimp only; exact htgtEq)
    refine miniStateOk_mono (fun _ h => h) (fun s' ⟨res, hok, hfr, hml, hpost⟩ => ?_)
      (by decide) hR hext' hc' hrel' hlen' hpc' hf6 hcont'
    have hmc : (MiniExpr.var 11 : MiniExpr 15).memCost = 8 := rfl
    rw [hmc] at hml
    exact ⟨res, hok, hfr, by dsimp only [etsrBodyMem]; omega,
      evalT5StageRulePost_frame hfrOrig hpost⟩
  have hB45 : MiniStateOk lib (seqMini (etsrCondTag45.compile 0)
      (ifJzMini [] (seqMini ((MiniExpr.var 5 : MiniExpr 15).compile 0) (setLocalProg 0 11))))
      cfg dataBits witBits
      (fun s => ∃ xi n2 term, FrameInv cfg Mut dataBits witBits fp 15 s0
        (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0
          (if tag0 ≤ 3 then tgt else 0) xi n2 term) vs cs Δ3 s)
      (fun s => ∃ xi n2 term, FrameInv cfg Mut dataBits witBits fp 15 s0
        (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0
          (if tag0 ≤ 5 then tgt else 0) xi n2 term) vs cs (Δ3 + 44) s) 24 :=
    etsr_tail_b45 hs0Max hΔ3Bud hOpChar
  have hB6 : MiniStateOk lib (seqMini ((etsrCondTag 6).compile 0)
      (ifJzMini [] (seqMini ((MiniExpr.bin .bxor (.var 5) (.var 6) : MiniExpr 15).compile 0)
        (setLocalProg 0 11))))
      cfg dataBits witBits
      (fun s => ∃ xi n2 term, FrameInv cfg Mut dataBits witBits fp 15 s0
        (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0
          (if tag0 ≤ 5 then tgt else 0) xi n2 term) vs cs (Δ3 + 44) s)
      B6St 22 :=
    etsr_tail_b6 hs0Max hΔ3Bud hOpChar
  intro code_ hxt_
  exact miniStateOk_mono (c := 24 + (22 + 6)) (c' := 24 + 22 + 6)
    (fun _ h => h) (fun _ h => h) (by decide)
    (miniStateOk_seq hB45 (miniStateOk_seq hB6 hRet)) hxt_

theorem evalT5StageRule_execOk {lib : List MiniInstr} {gfMulOff : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hGfMul : MiniSubSpec (gfMulCode coreOffs.offF2PolyMul coreOffs.offF2PolyMod) lib gfMulOff
      cfg dataBits witBits
      (fun _ args => ∃ irred m a b, args = [irred, m, a, b] ∧
        2 ^ m ≤ irred ∧ irred < 2 ^ (m + 1) ∧ a < 2 ^ m ∧ b < 2 ^ m ∧ 2 * m + 1 < cfg.W)
      (fun _ args _ res => ∃ irred m a b, args = [irred, m, a, b] ∧
        res = [gfMul irred m a b])
      (fun args => 5 + 4 + 14 * 4 + (args.getD 1 0 * 370 + 360))
      (fun args => 2 + 6 * 4 + (args.getD 1 0 * 198 + 262))) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (evalT5StageRuleCode gfMulOff) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          EvalT5StageRulePre cfg s.mem args ∧
          s.mem.length + etsrMem (args.getD 1 0) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + etsrMem (args.getD 1 0) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ EvalT5StageRulePost cfg s.mem args s'.mem res)
        (fun _ => etsrTime (args.getD 1 0)) := by
  let bodyMem : List ℕ → ℕ := fun a => etsrBodyMem (a.getD 1 0)
  let bodyTime : List ℕ → ℕ := fun a => etsrBodyTime (a.getD 1 0)
  refine miniExecBlockOk_frameSubBody_mem (lib := lib) (nArgs := 7) (K := 15) bodyMem bodyTime
    (PreMem := EvalT5StageRulePre cfg) (PostMem := EvalT5StageRulePost cfg) (by decide)
    (fun _ _ ⟨_, _, _, _, _, _, _, _, ha, _⟩ => by rw [ha]; rfl)
    (fun Mut args vs cs fp orig s0 _ hfpMin hfpOrig _ hMutB hfrOrig hpre => ?_)
  intro code hext off ms b rem hc hrel hlen hpc ⟨hf0, hmm0⟩ hcont
  rcases hpre with ⟨irred, m, bV, opPtr, xPtr, r1, r2, op, rfl, hm0, h2mW, hiLo, hiHi, hr1,
    hr2, hxW, hop0, hx0⟩
  have henv0 : (fun j : Fin 15 => ([irred, m, bV, opPtr, xPtr, r1, r2] : List ℕ).getD j.1 0) =
      etsrEnv irred m bV opPtr xPtr r1 r2 0 0 0 0 0 0 0 0 := by
    funext j; fin_cases j <;> rfl
  rw [henv0] at hf0
  have hs0Max : s0.mem.length + etsrBodyMem m ≤ cfg.maxMem := by
    dsimp only [bodyMem, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] at hmm0
    exact Nat.le_trans (Nat.add_le_add_right hf0.2.1.1 _) hmm0
  have h1m : 1 < 2 ^ m := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hm0)
  have h32W : 32 ≤ 2 ^ cfg.W := le_trans (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have hm1LtW : m + 1 < cfg.W := by omega
  have hirW : irred < 2 ^ cfg.W :=
    lt_trans hiHi (Nat.pow_lt_pow_right (by decide) hm1LtW)
  have h2mLtW : 2 ^ m < 2 ^ cfg.W := Nat.pow_lt_pow_right (by decide) (by omega)
  have hr1W : r1 < 2 ^ cfg.W := lt_trans hr1 h2mLtW
  have hr2W : r2 < 2 ^ cfg.W := lt_trans hr2 h2mLtW
  have hS0MemEq : ∀ {env : Fin 15 → ℕ} {Δ s a}, a < orig.mem.length → a ≠ cfg.M →
      FrameInv cfg Mut dataBits witBits fp 15 s0 env vs cs Δ s →
      a < s.mem.length ∧ s.mem.getD a 0 = orig.mem.getD a 0 := by
    intro env Δ s a ha hneM hf
    have haS0 : a < s0.mem.length := lt_of_lt_of_le ha hfrOrig.1
    have hg0 := hfrOrig.2 a ha (fun h => h) hneM
    have hneF : ¬ (fp ≤ a ∧ a < fp + 15) := by omega
    have hg := hf.2.1.2 a haS0 hneF hneM
    refine ⟨lt_of_lt_of_le haS0 hf.2.1.1, ?_⟩
    rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD, hg0, ← List.getD_eq_getElem?_getD]
  let tag0 := orig.mem.getD opPtr 0
  let f1_0 := orig.mem.getD (opPtr + 1) 0
  let f2_0 := orig.mem.getD (opPtr + 2) 0
  let f3_0 := orig.mem.getD (opPtr + 3) 0
  let xFn : Fin bV → ℕ := fun idx => orig.mem.getD (xPtr + idx.1) 0
  let xAt : ℕ → ℕ := fun idx => if h : idx < bV then xFn ⟨idx, h⟩ else 0
  let tgt := evalT5StageRule irred m bV op xFn r1 r2
  have hxAtLt : ∀ idx, xAt idx < 2 ^ m := fun idx => by
    dsimp only [xAt]; split_ifs with h
    · exact (hx0 idx h).2.2
    · exact lt_trans (by decide : 0 < 1) h1m
  have hOpChar : tag0 ≤ 6 ∧ tgt < 2 ^ m ∧
      (tag0 = 0 → f1_0 = tgt) ∧
      (tag0 = 1 → xAt f1_0 = tgt) ∧
      (tag0 = 2 → ∃ t0 t1 t2 t3, f3_0 = qGateMask t0 t1 t2 t3 ∧
        tgt = (if t0 then gfMul irred m (1 ^^^ r1) (1 ^^^ r2) else 0) ^^^
              (if t1 then gfMul irred m (1 ^^^ r1) r2 else 0) ^^^
              (if t2 then gfMul irred m r1 (1 ^^^ r2) else 0) ^^^
              (if t3 then gfMul irred m r1 r2 else 0)) ∧
      (tag0 = 3 → tgt = gfMul irred m (1 ^^^ xAt f2_0) r1 ^^^ gfMul irred m (xAt f2_0) r2) ∧
      (tag0 = 4 ∨ tag0 = 5 → tgt = r1) ∧
      (tag0 = 6 → tgt = r1 ^^^ r2) := by
    have hopM := hop0.2.2.2
    cases op with
    | constBool v =>
      rcases hopM with ⟨h0, h1, _, _⟩
      have htg : tag0 = 0 := h0
      have hvLt : (if v then 1 else 0) < 2 ^ m := by split_ifs <;> omega
      refine ⟨by omega, hvLt, fun _ => by dsimp only [f1_0, tgt, evalT5StageRule]; rw [h1],
        fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
        fun h => by omega⟩
    | inputVar idx =>
      rcases hopM with ⟨h0, h1, _, _⟩
      have htg : tag0 = 1 := h0
      refine ⟨by omega, hxAtLt idx, fun h => by omega, fun _ => by
          dsimp only [tgt, evalT5StageRule, xAt, f1_0]; rw [h1],
        fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩
    | bivar j1 j2 t0 t1 t2 t3 =>
      rcases hopM with ⟨h0, _, _, h3⟩
      have htg : tag0 = 2 := h0
      have hg0 : (if t0 then gfMul irred m (1 ^^^ r1) (1 ^^^ r2) else 0) < 2 ^ m := by
        split_ifs <;> [exact gfMul_lt hiLo hiHi; omega]
      have hg1 : (if t1 then gfMul irred m (1 ^^^ r1) r2 else 0) < 2 ^ m := by
        split_ifs <;> [exact gfMul_lt hiLo hiHi; omega]
      have hg2 : (if t2 then gfMul irred m r1 (1 ^^^ r2) else 0) < 2 ^ m := by
        split_ifs <;> [exact gfMul_lt hiLo hiHi; omega]
      have hg3 : (if t3 then gfMul irred m r1 r2 else 0) < 2 ^ m := by
        split_ifs <;> [exact gfMul_lt hiLo hiHi; omega]
      have hlt : tgt < 2 ^ m :=
        Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hg0 hg1) hg2) hg3
      refine ⟨by omega, hlt, fun h => by omega, fun h => by omega,
        fun _ => ⟨t0, t1, t2, t3, h3, rfl⟩, fun h => by omega, fun h => by omega,
        fun h => by omega⟩
    | coordFold jPrev i lH =>
      rcases hopM with ⟨h0, _, h2, _⟩
      have htg : tag0 = 3 := h0
      have hlt : tgt < 2 ^ m :=
        Nat.xor_lt_two_pow (gfMul_lt hiLo hiHi) (gfMul_lt hiLo hiHi)
      refine ⟨by omega, hlt, fun h => by omega, fun h => by omega, fun h => by omega,
        fun _ => by dsimp only [tgt, evalT5StageRule, xAt, f2_0]; rw [h2],
        fun h => by omega, fun h => by omega⟩
    | rebind jPrev mapIdx =>
      rcases hopM with ⟨h0, _, _, _, _, _⟩
      have htg : tag0 = 4 := h0
      refine ⟨by omega, hr1, fun h => by omega, fun h => by omega, fun h => by omega,
        fun h => by omega, fun _ => rfl, fun h => by omega⟩
    | project jPrev varIdx val =>
      rcases hopM with ⟨h0, _, _, _⟩
      have htg : tag0 = 5 := h0
      refine ⟨by omega, hr1, fun h => by omega, fun h => by omega, fun h => by omega,
        fun h => by omega, fun _ => rfl, fun h => by omega⟩
    | xorElim jPrev varIdx =>
      rcases hopM with ⟨h0, _, _, _⟩
      have htg : tag0 = 6 := h0
      refine ⟨by omega, Nat.xor_lt_two_pow hr1 hr2, fun h => by omega, fun h => by omega,
        fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl⟩
  let St := fun acc xi n2 term Δ s =>
    FrameInv cfg Mut dataBits witBits fp 15 s0
      (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 acc xi n2 term) vs cs Δ s
  let H0 := FrameInv cfg Mut dataBits witBits fp 15 s0
    (etsrEnv irred m bV opPtr xPtr r1 r2 0 0 0 0 0 0 0 0) vs cs 0
  let H1 := FrameInv cfg Mut dataBits witBits fp 15 s0
    (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 0 0 0 0 0 0 0) vs cs 20
  let H2 := FrameInv cfg Mut dataBits witBits fp 15 s0
    (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 0 0 0 0 0 0) vs cs 44
  let H3 := FrameInv cfg Mut dataBits witBits fp 15 s0
    (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 0 0 0 0 0) vs cs 68
  let H4 := FrameInv cfg Mut dataBits witBits fp 15 s0
    (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 0 0 0 0) vs cs 92
  let H5 := St 0 0 0 0 104
  have hOpMemSafe : ∀ {env Δ s} (u : ℕ), u < 4 →
      FrameInv cfg Mut dataBits witBits fp 15 s0 env vs cs Δ s →
      opPtr + u < s.mem.length ∧ opPtr + u ≠ cfg.M ∧ opPtr + u < 2 ^ cfg.W ∧
        s.mem.getD (opPtr + u) 0 = orig.mem.getD (opPtr + u) 0 := by
    intro env Δ s u hu hf
    have h1 := hS0MemEq (by have := hop0.1; omega) (hop0.2.2.1 u hu).1 hf
    exact ⟨h1.1, (hop0.2.2.1 u hu).1, by have := hop0.2.1; omega, h1.2⟩
  have hST : MiniStateOk lib (seqMini (etsrLoadTag.compile 0) (setLocalProg 0 7))
      cfg dataBits witBits H0 H1 12 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (miniStateOk_setVar (i := 7) (e := etsrLoadTag) (envOf := readEnv fp 15) (Δ := 0)
        (fun s hf => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hm := hOpMemSafe 0 (by decide) hf
          have hmc : etsrLoadTag.memCost = 10 := rfl
          have := hf.2.2; dsimp only [etsrBodyMem] at hs0Max
          exact ⟨hf, ⟨trivial, by simpa [MiniExpr.eval, etsrEnv] using hm.1,
            by simpa [MiniExpr.eval, etsrEnv] using hm.2.1⟩, by rw [hmc]; omega⟩)
        (fun s s' hf hf' _ => by
          have hm := hOpMemSafe 0 (by decide) hf
          have hev : etsrLoadTag.eval cfg witBits s.mem (readEnv fp 15 s) = tag0 := by
            rw [miniFrameOk_readEnv_eq hf.1]; exact hm.2.2.2
          have hupd : Function.update (etsrEnv irred m bV opPtr xPtr r1 r2 0 0 0 0 0 0 0 0) 7
              tag0 = etsrEnv irred m bV opPtr xPtr r1 r2 tag0 0 0 0 0 0 0 0 := by
            funext j; fin_cases j <;> rfl
          rw [hev, miniFrameOk_readEnv_eq hf.1, hupd] at hf'
          exact ⟨hf'.1, hf'.2.1, by have := hf'.2.2; exact this⟩))
  have hSF1 : MiniStateOk lib (seqMini (etsrLoadF1.compile 0) (setLocalProg 0 8))
      cfg dataBits witBits H1 H2 12 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (miniStateOk_setVar (i := 8) (e := etsrLoadF1) (envOf := readEnv fp 15) (Δ := 20)
        (fun s hf => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hm := hOpMemSafe 1 (by decide) hf
          have hmc : etsrLoadF1.memCost = 14 := rfl
          have := hf.2.2; dsimp only [etsrBodyMem] at hs0Max
          have hkW : 1 < 2 ^ cfg.W :=
            lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
          exact ⟨hf, ⟨⟨by simp [isMiniBinOp], trivial, hkW,
            by dsimp only [MiniBinSafe, MiniExpr.eval, etsrEnv]; exact hm.2.2.1⟩,
            by simpa [MiniExpr.eval, miniBinEval, etsrEnv] using hm.1,
            by simpa [MiniExpr.eval, miniBinEval, etsrEnv] using hm.2.1⟩, by rw [hmc]; omega⟩)
        (fun s s' hf hf' _ => by
          have hm := hOpMemSafe 1 (by decide) hf
          have hev : etsrLoadF1.eval cfg witBits s.mem (readEnv fp 15 s) = f1_0 := by
            rw [miniFrameOk_readEnv_eq hf.1]; exact hm.2.2.2
          have hupd : Function.update (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 0 0 0 0 0 0 0)
              8 f1_0 = etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 0 0 0 0 0 0 := by
            funext j; fin_cases j <;> rfl
          rw [hev, miniFrameOk_readEnv_eq hf.1, hupd] at hf'
          exact hf'))
  have hSF2 : MiniStateOk lib (seqMini (etsrLoadF2.compile 0) (setLocalProg 0 9))
      cfg dataBits witBits H2 H3 12 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (miniStateOk_setVar (i := 9) (e := etsrLoadF2) (envOf := readEnv fp 15) (Δ := 44)
        (fun s hf => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hm := hOpMemSafe 2 (by decide) hf
          have hmc : etsrLoadF2.memCost = 14 := rfl
          have := hf.2.2; dsimp only [etsrBodyMem] at hs0Max
          have hkW : 2 < 2 ^ cfg.W :=
            lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
          exact ⟨hf, ⟨⟨by simp [isMiniBinOp], trivial, hkW,
            by dsimp only [MiniBinSafe, MiniExpr.eval, etsrEnv]; exact hm.2.2.1⟩,
            by simpa [MiniExpr.eval, miniBinEval, etsrEnv] using hm.1,
            by simpa [MiniExpr.eval, miniBinEval, etsrEnv] using hm.2.1⟩, by rw [hmc]; omega⟩)
        (fun s s' hf hf' _ => by
          have hm := hOpMemSafe 2 (by decide) hf
          have hev : etsrLoadF2.eval cfg witBits s.mem (readEnv fp 15 s) = f2_0 := by
            rw [miniFrameOk_readEnv_eq hf.1]; exact hm.2.2.2
          have hupd : Function.update
              (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 0 0 0 0 0 0) 9 f2_0 =
              etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 0 0 0 0 0 := by
            funext j; fin_cases j <;> rfl
          rw [hev, miniFrameOk_readEnv_eq hf.1, hupd] at hf'
          exact hf'))
  have hSF3 : MiniStateOk lib (seqMini (etsrLoadF3.compile 0) (setLocalProg 0 10))
      cfg dataBits witBits H3 H4 12 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (miniStateOk_setVar (i := 10) (e := etsrLoadF3) (envOf := readEnv fp 15) (Δ := 68)
        (fun s hf => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hm := hOpMemSafe 3 (by decide) hf
          have hmc : etsrLoadF3.memCost = 14 := rfl
          have := hf.2.2; dsimp only [etsrBodyMem] at hs0Max
          have hkW : 3 < 2 ^ cfg.W :=
            lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
          exact ⟨hf, ⟨⟨by simp [isMiniBinOp], trivial, hkW,
            by dsimp only [MiniBinSafe, MiniExpr.eval, etsrEnv]; exact hm.2.2.1⟩,
            by simpa [MiniExpr.eval, miniBinEval, etsrEnv] using hm.1,
            by simpa [MiniExpr.eval, miniBinEval, etsrEnv] using hm.2.1⟩, by rw [hmc]; omega⟩)
        (fun s s' hf hf' _ => by
          have hm := hOpMemSafe 3 (by decide) hf
          have hev : etsrLoadF3.eval cfg witBits s.mem (readEnv fp 15 s) = f3_0 := by
            rw [miniFrameOk_readEnv_eq hf.1]; exact hm.2.2.2
          have hupd : Function.update
              (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 0 0 0 0 0) 10 f3_0 =
              etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 0 0 0 0 := by
            funext j; fin_cases j <;> rfl
          rw [hev, miniFrameOk_readEnv_eq hf.1, hupd] at hf'
          exact hf'))
  have hSAcc : MiniStateOk lib
      (seqMini ((MiniExpr.const 0 : MiniExpr 15).compile 0) (setLocalProg 0 11))
      cfg dataBits witBits H4 H5 6 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (miniStateOk_setVar (i := 11) (e := (.const 0 : MiniExpr 15)) (envOf := readEnv fp 15)
        (Δ := 92)
        (fun s hf => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have := hf.2.2; dsimp only [etsrBodyMem] at hs0Max
          exact ⟨hf, Nat.two_pow_pos cfg.W, by
            have hmc : (MiniExpr.const 0 : MiniExpr 15).memCost = 2 := rfl; rw [hmc]; omega⟩)
        (fun s s' hf hf' _ => by
          have hev : (MiniExpr.const 0 : MiniExpr 15).eval cfg witBits s.mem
              (readEnv fp 15 s) = 0 := rfl
          have hupd : Function.update
              (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 0 0 0 0) 11 0 =
              etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 0 0 0 0 := by
            funext j; fin_cases j <;> rfl
          rw [hev, miniFrameOk_readEnv_eq hf.1, hupd] at hf'
          exact hf'))
  let hLoadX : ∀ (idxReg : Fin 15) (idxVal : ℕ) (acc0 xi0 n2_0 term0 Δ : ℕ),
      idxReg.1 < 12 → Δ + 600 + 2 * (m * 370) ≤ etsrBodyMem m →
      (∀ (v : ℕ),
        (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 acc0 v n2_0 term0) idxReg =
          idxVal) →
      MiniStateOk lib (etsrLoadX idxReg) cfg dataBits witBits
        (St acc0 xi0 n2_0 term0 Δ) (St acc0 (xAt idxVal) n2_0 term0 (Δ + 48)) 26 := by
    intro idxReg idxVal acc0 xi0 n2_0 term0 Δ hir hBud hEqReg
    let envL := etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 acc0 xi0 n2_0 term0
    let cE : MiniExpr 15 := .bin .lt (.var idxReg) (.var 2)
    let ldE : MiniExpr 15 := .load (.bin .add (.var 4) (.var idxReg))
    have hcMem : cE.memCost = 18 := rfl
    have hcTime : cE.timeCost = 9 := rfl
    have hEvCond : ∀ mem, cE.eval cfg witBits mem envL = if idxVal < bV then 1 else 0 := fun _ =>
      by dsimp only [cE, MiniExpr.eval, miniBinEval, envL]; simp only [hEqReg xi0]; rfl
    have hThen : MiniStateOk lib
        (seqMini ((MiniExpr.const 0 : MiniExpr 15).compile 0) (setLocalProg 0 12))
        cfg dataBits witBits
        (fun s => ¬ (idxVal < bV) ∧ FrameInv cfg Mut dataBits witBits fp 15 s0 envL vs cs
          (Δ + cE.memCost) s)
        (St acc0 (xAt idxVal) n2_0 term0 (Δ + 48)) 15 :=
      miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
        (miniStateOk_setVar (i := 12) (e := (.const 0 : MiniExpr 15)) (envOf := readEnv fp 15)
          (Δ := Δ + 18)
          (fun s ⟨_, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have := hf.2.2; dsimp only [etsrBodyMem] at hs0Max hBud
            have hmc : (MiniExpr.const 0 : MiniExpr 15).memCost = 2 := rfl
            exact ⟨⟨hf.1, hf.2.1, by rw [hcMem] at this; omega⟩, Nat.two_pow_pos cfg.W, by omega⟩)
          (fun s s' ⟨hnot, hf⟩ hf' _ => by
            have hev : (MiniExpr.const 0 : MiniExpr 15).eval cfg witBits s.mem
                (readEnv fp 15 s) = 0 := rfl
            have hx0E : xAt idxVal = 0 := dif_neg hnot
            have hupd : Function.update envL 12 0 =
                etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0
                  acc0 (xAt idxVal) n2_0 term0 := by
              rw [hx0E]; funext j; fin_cases j <;> rfl
            have hmc : (MiniExpr.const 0 : MiniExpr 15).memCost = 2 := rfl
            rw [hev, miniFrameOk_readEnv_eq hf.1, hupd] at hf'
            exact ⟨hf'.1, hf'.2.1, by have := hf'.2.2; rw [hmc] at this; omega⟩))
    have hElse : MiniStateOk lib
        (seqMini (ldE.compile 0) (setLocalProg 0 12)) cfg dataBits witBits
        (fun s => (idxVal < bV) ∧ FrameInv cfg Mut dataBits witBits fp 15 s0 envL vs cs
          (Δ + cE.memCost) s)
        (St acc0 (xAt idxVal) n2_0 term0 (Δ + 48)) 15 :=
      miniStateOk_mono (fun _ h => h) (fun _ h => h)
        (by dsimp only [ldE, MiniExpr.timeCost]; omega)
        (miniStateOk_setVar (i := 12) (e := ldE) (envOf := readEnv fp 15) (Δ := Δ + 18)
          (fun s ⟨hlt, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hxs := hx0 idxVal hlt
            have hsm := hS0MemEq hxs.1 hxs.2.1 hf
            have hldM : ldE.memCost = 20 := rfl
            have := hf.2.2; dsimp only [etsrBodyMem] at hs0Max hBud
            refine ⟨⟨hf.1, hf.2.1, by rw [hcMem] at this; omega⟩, ?_, by rw [hldM]; omega⟩
            refine ⟨⟨by simp [isMiniBinOp], trivial, trivial, ?_⟩, ?_, ?_⟩
            · dsimp only [MiniBinSafe, MiniExpr.eval, envL]; rw [hEqReg xi0]
              dsimp only [etsrEnv]; omega
            · simpa [MiniExpr.eval, miniBinEval, envL, etsrEnv, hEqReg xi0] using hsm.1
            · simpa [MiniExpr.eval, miniBinEval, envL, etsrEnv, hEqReg xi0] using hxs.2.1)
          (fun s s' ⟨hlt, hf⟩ hf' _ => by
            have hxs := hx0 idxVal hlt
            have hsm := hS0MemEq hxs.1 hxs.2.1 hf
            have hev : ldE.eval cfg witBits s.mem (readEnv fp 15 s) = xAt idxVal := by
              rw [miniFrameOk_readEnv_eq hf.1]
              dsimp only [ldE, MiniExpr.eval, miniBinEval, envL]
              rw [hEqReg xi0]
              change s.mem.getD (xPtr + idxVal) 0 = xAt idxVal
              rw [hsm.2]; dsimp only [xAt, xFn]; rw [dif_pos hlt]
            have hldM : ldE.memCost = 20 := rfl
            have hupd : Function.update envL 12 (xAt idxVal) =
                etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0
                  acc0 (xAt idxVal) n2_0 term0 := by
              funext j; fin_cases j <;> rfl
            rw [hev, miniFrameOk_readEnv_eq hf.1, hupd] at hf'
            exact ⟨hf'.1, hf'.2.1, by have := hf'.2.2; rw [hldM] at this; omega⟩))
    have hRaw : MiniStateOk lib (seqMini (cE.compile 0)
        (ifJzMini (seqMini ((MiniExpr.const 0 : MiniExpr 15).compile 0) (setLocalProg 0 12))
          (seqMini (ldE.compile 0) (setLocalProg 0 12)))) cfg dataBits witBits
        (St acc0 xi0 n2_0 term0 Δ) (St acc0 (xAt idxVal) n2_0 term0 (Δ + 48))
        (cE.timeCost + max 15 15 + 2) :=
      etsr_ifOk (condE := cE) (condProp := idxVal < bV)
      (fun s hf => by
        have := hf.2.2; dsimp only [etsrBodyMem] at hs0Max hBud
        refine ⟨hf, ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩, by rw [hcMem]; omega,
          fun hev0 => by rw [hEvCond s.mem] at hev0; intro h; simp [h] at hev0,
          fun hevnz => by rw [hEvCond s.mem] at hevnz; by_contra h; simp [h] at hevnz⟩)
      hThen hElse
      (fun _ hf => ⟨hf.1.1.hLen, by
        have := hf.2.2; dsimp only [etsrBodyMem] at hs0Max hBud; omega⟩)
      (fun _ p hf => frameInv_with_pc p hf)
    intro code_ hxt_
    exact miniStateOk_mono (c' := 26) (fun _ h => h) (fun _ h => h)
      (by rw [hcTime]; decide) hRaw hxt_
  let b1Acc := if tag0 = 0 then f1_0 else if tag0 = 1 then xAt f1_0 else 0
  let B0St := fun acc Δ s => St acc 0 0 0 Δ s
  have hB0 : MiniStateOk lib (seqMini ((etsrCondTag 0).compile 0)
      (ifJzMini [] (seqMini ((MiniExpr.var 8 : MiniExpr 15).compile 0) (setLocalProg 0 11))))
      cfg dataBits witBits H5 (B0St (if tag0 = 0 then f1_0 else 0) 134) 17 := by
    let cond0 := etsrCondTag 0
    have hcMem : cond0.memCost = 12 := rfl
    have hcTime : cond0.timeCost = 6 := rfl
    have hEv : ∀ mem, cond0.eval cfg witBits mem
        (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 0 0 0 0) =
        if tag0 = 0 then 1 else 0 := fun _ => by
          by_cases ht : tag0 = 0 <;>
            simp [cond0, etsrCondTag, MiniExpr.eval, miniBinEval, etsrEnv, ht]
    have hElse : MiniStateOk lib
        (seqMini ((MiniExpr.var 8 : MiniExpr 15).compile 0) (setLocalProg 0 11))
        cfg dataBits witBits
        (fun s => tag0 = 0 ∧ St 0 0 0 0 116 s)
        (B0St (if tag0 = 0 then f1_0 else 0) 134) 9 :=
      miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
        (miniStateOk_setVar (i := 11) (e := (.var 8 : MiniExpr 15)) (envOf := readEnv fp 15)
          (Δ := 116)
          (fun s ⟨_, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have := hf.2.2; dsimp only [etsrBodyMem] at hs0Max
            exact ⟨hf, trivial, by
              have hmc : (MiniExpr.var 8 : MiniExpr 15).memCost = 8 := rfl; omega⟩)
          (fun s s' ⟨ht0, hf⟩ hf' _ => by
            have hev : (MiniExpr.var 8 : MiniExpr 15).eval cfg witBits s.mem
                (readEnv fp 15 s) = f1_0 := by
              rw [miniFrameOk_readEnv_eq hf.1]; rfl
            have hupd : Function.update
                (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 0 0 0 0) 11 f1_0 =
                etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0
                  (if tag0 = 0 then f1_0 else 0) 0 0 0 := by
              rw [if_pos ht0]; funext j; fin_cases j <;> rfl
            have hmc : (MiniExpr.var 8 : MiniExpr 15).memCost = 8 := rfl
            rw [hev, miniFrameOk_readEnv_eq hf.1, hupd] at hf'
            exact ⟨hf'.1, hf'.2.1, by have := hf'.2.2; rw [hmc] at this; omega⟩))
    have hRaw : MiniStateOk lib (seqMini (cond0.compile 0)
        (ifJzMini [] (seqMini ((MiniExpr.var 8 : MiniExpr 15).compile 0) (setLocalProg 0 11))))
        cfg dataBits witBits H5 (B0St (if tag0 = 0 then f1_0 else 0) 134)
        (cond0.timeCost + 9 + 2) :=
      etsr_ifSkipOk (condE := cond0) (condProp := tag0 = 0)
      (fun s hf => by
        have := hf.2.2; dsimp only [etsrBodyMem] at hs0Max
        refine ⟨hf, ⟨by simp [isMiniBinOp], trivial,
            by dsimp only [MiniExpr.safe]; omega, trivial⟩, by rw [hcMem]; omega,
          fun h0 => by rw [hEv s.mem] at h0; intro h; simp [h] at h0,
          fun hnz => by rw [hEv s.mem] at hnz; by_contra h; simp [h] at hnz⟩)
      (fun s hne hf => by
        have heq : (if tag0 = 0 then f1_0 else 0) = 0 := if_neg hne
        rw [heq]; exact ⟨hf.1, hf.2.1, by have := hf.2.2; rw [hcMem] at this; omega⟩)
      hElse
      (fun _ hf => ⟨hf.1.1.hLen, by have := hf.2.2; dsimp only [etsrBodyMem] at hs0Max; omega⟩)
      (fun _ p hf => frameInv_with_pc p hf)
    intro code_ hxt_
    exact miniStateOk_mono (c' := 17) (fun _ h => h) (fun _ h => h) (by rw [hcTime]) hRaw hxt_
  let B1St := fun s => ∃ xi, St b1Acc xi 0 0 212 s
  have hB1 : MiniStateOk lib (seqMini ((etsrCondTag 1).compile 0) (ifJzMini []
      (seqMini (etsrLoadX ⟨8, by decide⟩) (seqMini ((MiniExpr.var 12 : MiniExpr 15).compile 0)
        (setLocalProg 0 11))))) cfg dataBits witBits
      (B0St (if tag0 = 0 then f1_0 else 0) 134) B1St 43 := by
    let cond1 := etsrCondTag 1
    have hcMem : cond1.memCost = 12 := rfl
    have hcTime : cond1.timeCost = 6 := rfl
    have hEv : ∀ mem, cond1.eval cfg witBits mem
        (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0
          (if tag0 = 0 then f1_0 else 0) 0 0 0) =
        if tag0 = 1 then 1 else 0 := fun _ => by
          by_cases ht : tag0 = 1 <;>
            simp [cond1, etsrCondTag, MiniExpr.eval, miniBinEval, etsrEnv, ht]
    have hElse1 : MiniStateOk lib (etsrLoadX ⟨8, by decide⟩) cfg dataBits witBits
        (fun s => tag0 = 1 ∧ St (if tag0 = 0 then f1_0 else 0) 0 0 0 146 s)
        (fun s => tag0 = 1 ∧ St 0 (xAt f1_0) 0 0 194 s) 26 := by
      intro code' hext' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨ht1, hf⟩ hcont'
      have hne0 : (if tag0 = 0 then f1_0 else 0) = 0 := if_neg (by omega)
      rw [hne0] at hf
      exact hLoadX ⟨8, by decide⟩ f1_0 0 0 0 0 146 (by decide)
        (by dsimp only [etsrBodyMem]; omega) (fun _ => rfl) hext' hc' hrel' hlen' hpc' hf
        (fun s' hpc'' hf' => hcont' s' hpc'' ⟨ht1, hf'⟩)
    have hElse2 : MiniStateOk lib
        (seqMini ((MiniExpr.var 12 : MiniExpr 15).compile 0) (setLocalProg 0 11))
        cfg dataBits witBits
        (fun s => tag0 = 1 ∧ St 0 (xAt f1_0) 0 0 194 s) B1St 9 :=
      miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
        (miniStateOk_setVar (i := 11) (e := (.var 12 : MiniExpr 15)) (envOf := readEnv fp 15)
          (Δ := 194)
          (fun s ⟨_, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have := hf.2.2; dsimp only [etsrBodyMem] at hs0Max
            exact ⟨hf, trivial, by
              have hmc : (MiniExpr.var 12 : MiniExpr 15).memCost = 8 := rfl; omega⟩)
          (fun s s' ⟨ht1, hf⟩ hf' _ => by
            have hev : (MiniExpr.var 12 : MiniExpr 15).eval cfg witBits s.mem
                (readEnv fp 15 s) = xAt f1_0 := by
              rw [miniFrameOk_readEnv_eq hf.1]; rfl
            have hb1 : b1Acc = xAt f1_0 := by simp [b1Acc, ht1]
            have hupd : Function.update
                (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 0 (xAt f1_0) 0 0)
                11 (xAt f1_0) =
                etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 b1Acc (xAt f1_0) 0 0 := by
              rw [hb1]; funext j; fin_cases j <;> rfl
            have hmc : (MiniExpr.var 12 : MiniExpr 15).memCost = 8 := rfl
            rw [hev, miniFrameOk_readEnv_eq hf.1, hupd] at hf'
            exact ⟨xAt f1_0, ⟨hf'.1, hf'.2.1, by have := hf'.2.2; rw [hmc] at this; omega⟩⟩))
    have hRaw : MiniStateOk lib (seqMini (cond1.compile 0) (ifJzMini []
        (seqMini (etsrLoadX ⟨8, by decide⟩) (seqMini ((MiniExpr.var 12 : MiniExpr 15).compile 0)
          (setLocalProg 0 11))))) cfg dataBits witBits
        (B0St (if tag0 = 0 then f1_0 else 0) 134) B1St (cond1.timeCost + (26 + 9) + 2) :=
      etsr_ifSkipOk (condE := cond1) (condProp := tag0 = 1)
      (fun s hf => by
        have := hf.2.2; dsimp only [etsrBodyMem] at hs0Max
        refine ⟨hf, ⟨by simp [isMiniBinOp], trivial,
            by dsimp only [MiniExpr.safe]; omega, trivial⟩, by rw [hcMem]; omega,
          fun h0 => by rw [hEv s.mem] at h0; intro h; simp [h] at h0,
          fun hnz => by rw [hEv s.mem] at hnz; by_contra h; simp [h] at hnz⟩)
      (fun s hne hf => by
        have hb1 : b1Acc = (if tag0 = 0 then f1_0 else 0) := by
          dsimp only [b1Acc]; rw [if_neg hne]
        exact ⟨0, by rw [hb1]; exact ⟨hf.1, hf.2.1, by have := hf.2.2; rw [hcMem] at this; omega⟩⟩)
      (miniStateOk_seq hElse1 hElse2)
      (fun _ ⟨xi, hf⟩ => ⟨hf.1.1.hLen, by
        have := hf.2.2; dsimp only [etsrBodyMem] at hs0Max; omega⟩)
      (fun _ p ⟨xi, hf⟩ => ⟨xi, frameInv_with_pc p hf⟩)
    intro code_ hxt_
    exact miniStateOk_mono (c' := 43) (fun _ h => h) (fun _ h => h) (by rw [hcTime]) hRaw hxt_
  let Δ2 := 212 + (if tag0 = 2 then 1480 * m + 2140 else 12)
  let b2Acc := if tag0 ≤ 2 then tgt else 0
  let B2St := fun s => ∃ xi n2 term, St b2Acc xi n2 term Δ2 s
  have hB2 : MiniStateOk lib
      (seqMini ((etsrCondTag 2).compile 0) (ifJzMini [] (etsrTag2Body gfMulOff)))
      cfg dataBits witBits B1St B2St (6 + (if tag0 = 2 then 792 * m + 1390 else 0) + 2) := by
    let cond2 := etsrCondTag 2
    have hcMem : cond2.memCost = 12 := rfl
    have hcTime : cond2.timeCost = 6 := rfl
    have hEv : ∀ mem xi, cond2.eval cfg witBits mem
        (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 b1Acc xi 0 0) =
        if tag0 = 2 then 1 else 0 := fun _ _ => by
          by_cases ht : tag0 = 2 <;>
            simp [cond2, etsrCondTag, MiniExpr.eval, miniBinEval, etsrEnv, ht]
    intro code' hext' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨xi0, hf1⟩ hcont'
    by_cases ht2 : tag0 = 2
    · rw [if_pos ht2]
      have hb1Z : b1Acc = 0 := by simp [b1Acc, ht2]
      have hΔ2 : Δ2 = 212 + (1480 * m + 2140) := by dsimp only [Δ2]; rw [if_pos ht2]
      have hb2Tgt : b2Acc = tgt := by dsimp only [b2Acc]; rw [if_pos (by omega)]
      have hElse2Core : MiniStateOk lib (etsrTag2Body gfMulOff) cfg dataBits witBits
          (fun s => St 0 xi0 0 0 224 s) B2St (792 * m + 1390) := by
        dsimp only [B2St]
        rw [hb2Tgt, hΔ2]; exact etsr_tag2_execOk hGfMul h32W hs0Max hiLo hiHi h2mW h1m
          hr1 hr2 ht2 (hOpChar.2.2.2.2.1 ht2) (Mut := Mut) (vs := vs) (cs := cs) (fp := fp)
          (s0 := s0) (bV := bV) (opPtr := opPtr) (xPtr := xPtr) (f1_0 := f1_0) (f2_0 := f2_0)
          (xi0 := xi0)
      have hElse2 : MiniStateOk lib (etsrTag2Body gfMulOff) cfg dataBits witBits
          (fun s => tag0 = 2 ∧ FrameInv cfg Mut dataBits witBits fp 15 s0
            (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 b1Acc xi0 0 0) vs cs
            (212 + cond2.memCost) s)
          B2St (792 * m + 1390) :=
        miniStateOk_mono (fun _ ⟨_, hf⟩ => by rw [hb1Z] at hf; exact hf)
          (fun _ h => h) le_rfl hElse2Core
      have hRun2 : MiniStateOk lib
          (seqMini (cond2.compile 0) (ifJzMini [] (etsrTag2Body gfMulOff)))
          cfg dataBits witBits
          (fun s => FrameInv cfg Mut dataBits witBits fp 15 s0
            (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 b1Acc xi0 0 0) vs cs 212 s)
          B2St (6 + (792 * m + 1390) + 2) :=
        etsr_ifSkipOk (condE := cond2) (condProp := tag0 = 2)
          (fun s hf => by
            have := hf.2.2; dsimp only [etsrBodyMem] at hs0Max
            refine ⟨hf, ⟨by simp [isMiniBinOp], trivial,
                by dsimp only [MiniExpr.safe]; omega, trivial⟩,
              by rw [hcMem]; linarith,
              fun h0 => by rw [hEv s.mem xi0] at h0; intro h; simp [h] at h0,
              fun hnz => by rw [hEv s.mem xi0] at hnz; by_contra h; simp [h] at hnz⟩)
          (fun _ hne _ => absurd ht2 hne)
          hElse2
          (fun _ ⟨xi, n2, t, hf⟩ => ⟨hf.1.1.hLen, by
            have := hf.2.2; dsimp only [etsrBodyMem] at hs0Max; omega⟩)
          (fun _ p ⟨xi, n2, t, hf⟩ => ⟨xi, n2, t, frameInv_with_pc p hf⟩)
      exact hRun2 hext' hc' hrel' hlen' hpc' hf1 hcont'
    · rw [if_neg ht2]
      have hΔ2 : Δ2 = 224 := by dsimp only [Δ2]; rw [if_neg ht2]
      have hb2Eq : b2Acc = b1Acc := by
        dsimp only [b2Acc, b1Acc]
        by_cases h0 : tag0 = 0
        · rw [if_pos h0, if_pos (by omega : tag0 ≤ 2), (hOpChar.2.2.1 h0)]
        · by_cases h1 : tag0 = 1
          · rw [if_neg h0, if_pos h1, if_pos (by omega : tag0 ≤ 2), (hOpChar.2.2.2.1 h1)]
          · rw [if_neg h0, if_neg h1, if_neg (by omega : ¬ tag0 ≤ 2)]
      have hRun2' : MiniStateOk lib
          (seqMini (cond2.compile 0) (ifJzMini [] (etsrTag2Body gfMulOff)))
          cfg dataBits witBits
          (fun s => FrameInv cfg Mut dataBits witBits fp 15 s0
            (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 b1Acc xi0 0 0) vs cs 212 s)
          B2St (cond2.timeCost + 0 + 2) :=
        etsr_ifSkipOk (condE := cond2) (condProp := tag0 = 2) (B := 0)
          (fun s hf => by
            have := hf.2.2; dsimp only [etsrBodyMem] at hs0Max
            refine ⟨hf, ⟨by simp [isMiniBinOp], trivial,
                by dsimp only [MiniExpr.safe]; omega, trivial⟩,
              by rw [hcMem]; linarith,
              fun h0 => by rw [hEv s.mem xi0] at h0; intro h; simp [h] at h0,
              fun hnz => by rw [hEv s.mem xi0] at hnz; by_contra h; simp [h] at hnz⟩)
          (fun s _ hf => ⟨xi0, 0, 0, by
            rw [hb2Eq, hΔ2]
            exact ⟨hf.1, hf.2.1, by have := hf.2.2; rw [hcMem] at this; linarith⟩⟩)
          (by intro _ _ _ _ _ _ _ _ _ _ ⟨ht, _⟩ _; exact absurd ht ht2)
          (fun _ ⟨xi, n2, t, hf⟩ => ⟨hf.1.1.hLen, by
            have := hf.2.2; dsimp only [etsrBodyMem] at hs0Max; omega⟩)
          (fun _ p ⟨xi, n2, t, hf⟩ => ⟨xi, n2, t, frameInv_with_pc p hf⟩)
      exact miniStateOk_mono (fun _ h => h) (fun _ h => h)
        (by dsimp only [cond2, etsrCondTag, MiniExpr.timeCost]; omega) hRun2'
        hext' hc' hrel' hlen' hpc' hf1 hcont'
  let Δ3 := Δ2 + (if tag0 = 3 then 740 * m + 1115 else 12)
  let b3Acc := if tag0 ≤ 3 then tgt else 0
  let B3St := fun s => ∃ xi n2 term, St b3Acc xi n2 term Δ3 s
  have hB3 : MiniStateOk lib
      (seqMini ((etsrCondTag 3).compile 0) (ifJzMini [] (etsrTag3Body gfMulOff)))
      cfg dataBits witBits B2St B3St (6 + (if tag0 = 3 then 396 * m + 700 else 0) + 2) := by
    let cond3 := etsrCondTag 3
    have hcMem : cond3.memCost = 12 := rfl
    have hEv : ∀ mem xi n2 term, cond3.eval cfg witBits mem
        (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 b2Acc xi n2 term) =
        if tag0 = 3 then 1 else 0 := fun _ _ _ _ => by
          by_cases ht : tag0 = 3 <;>
            simp [cond3, etsrCondTag, MiniExpr.eval, miniBinEval, etsrEnv, ht]
    intro code' hext' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨xi0, n2_0, term0, hf2⟩ hcont'
    by_cases ht3 : tag0 = 3
    · rw [if_pos ht3]
      have hΔ2 : Δ2 = 224 := by dsimp only [Δ2]; rw [if_neg (by omega)]
      have hΔ3 : Δ3 = 224 + (740 * m + 1115) := by dsimp only [Δ3]; rw [if_pos ht3, hΔ2]
      have hb2Z : b2Acc = 0 := by dsimp only [b2Acc]; rw [if_neg (by omega)]
      have hb3Tgt : b3Acc = tgt := by dsimp only [b3Acc]; rw [if_pos (by omega)]
      let xiV := xAt f2_0
      let nxiV := 1 ^^^ xiV
      have hxiLt : xiV < 2 ^ m := hxAtLt f2_0
      have hnxiLt : nxiV < 2 ^ m := Nat.xor_lt_two_pow h1m hxiLt
      let g1 := gfMul irred m nxiV r1
      let g2 := gfMul irred m xiV r2
      have hg12 : g1 ^^^ g2 = tgt := (hOpChar.2.2.2.2.2.1 ht3).symm
      have hElse3Core : MiniStateOk lib (etsrTag3Body gfMulOff) cfg dataBits witBits
          (fun s => St 0 xi0 n2_0 term0 236 s)
          (fun s => ∃ xi n2 term, St tgt xi n2 term (224 + (740 * m + 1115)) s)
          (396 * m + 700) :=
        etsr_tag3_execOk hGfMul hx0 hxW h32W h2mW hiLo hiHi hr1 hr2 hs0Max hS0MemEq
          rfl rfl hxiLt hnxiLt rfl rfl hg12 xi0 n2_0 term0
      have hElse3 : MiniStateOk lib (etsrTag3Body gfMulOff) cfg dataBits witBits
          (fun s => tag0 = 3 ∧ FrameInv cfg Mut dataBits witBits fp 15 s0
            (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 b2Acc xi0 n2_0 term0)
            vs cs (Δ2 + cond3.memCost) s)
          B3St (396 * m + 700) :=
        miniStateOk_mono
          (fun s ⟨_, hf⟩ => by
            rw [hb2Z] at hf
            exact ⟨hf.1, hf.2.1, by have := hf.2.2; rw [hΔ2] at this; exact this⟩)
          (fun _ ⟨xi, n2, term, hf⟩ => ⟨xi, n2, term, by
            rw [hb3Tgt, hΔ3]; exact hf⟩)
          le_rfl hElse3Core
      have hRun3 : MiniStateOk lib
          (seqMini (cond3.compile 0) (ifJzMini [] (etsrTag3Body gfMulOff)))
          cfg dataBits witBits
          (fun s => FrameInv cfg Mut dataBits witBits fp 15 s0
            (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 b2Acc xi0 n2_0 term0)
            vs cs Δ2 s)
          B3St (6 + (396 * m + 700) + 2) :=
        etsr_ifSkipOk (condE := cond3) (condProp := tag0 = 3)
          (fun s hf => by
            have := hf.2.2; dsimp only [etsrBodyMem] at hs0Max
            rw [hΔ2] at this
            refine ⟨hf, ⟨by simp [isMiniBinOp], trivial,
                by dsimp only [MiniExpr.safe]; omega, trivial⟩,
              by rw [hcMem]; omega,
              fun h0 => by rw [hEv s.mem xi0 n2_0 term0] at h0; intro h; simp [h] at h0,
              fun hnz => by rw [hEv s.mem xi0 n2_0 term0] at hnz; by_contra h; simp [h] at hnz⟩)
          (fun _ hne _ => absurd ht3 hne)
          hElse3
          (fun _ ⟨xi, n2, t, hf⟩ => ⟨hf.1.1.hLen, by
            have := hf.2.2; dsimp only [etsrBodyMem] at hs0Max; omega⟩)
          (fun _ p ⟨xi, n2, t, hf⟩ => ⟨xi, n2, t, frameInv_with_pc p hf⟩)
      exact hRun3 hext' hc' hrel' hlen' hpc' hf2 hcont'
    · rw [if_neg ht3]
      have hΔ3 : Δ3 = Δ2 + 12 := by dsimp only [Δ3]; rw [if_neg ht3]
      have hb3Eq : b3Acc = b2Acc := by
        dsimp only [b3Acc, b2Acc]
        by_cases hle : tag0 ≤ 2
        · rw [if_pos hle, if_pos (by omega : tag0 ≤ 3)]
        · rw [if_neg hle, if_neg (by omega : ¬ tag0 ≤ 3)]
      have hRun3 : MiniStateOk lib
          (seqMini (cond3.compile 0) (ifJzMini [] (etsrTag3Body gfMulOff)))
          cfg dataBits witBits
          (fun s => FrameInv cfg Mut dataBits witBits fp 15 s0
            (etsrEnv irred m bV opPtr xPtr r1 r2 tag0 f1_0 f2_0 f3_0 b2Acc xi0 n2_0 term0)
            vs cs Δ2 s)
          B3St (cond3.timeCost + 0 + 2) :=
        etsr_ifSkipOk (condE := cond3) (condProp := tag0 = 3) (B := 0)
          (fun s hf => by
            have hΔ2Le : Δ2 ≤ 212 + (1480 * m + 2140) := by
              dsimp only [Δ2]; split_ifs <;> omega
            have := hf.2.2; dsimp only [etsrBodyMem] at hs0Max
            refine ⟨hf, ⟨by simp [isMiniBinOp], trivial,
                by dsimp only [MiniExpr.safe]; omega, trivial⟩,
              by rw [hcMem]; omega,
              fun h0 => by rw [hEv s.mem xi0 n2_0 term0] at h0; intro h; simp [h] at h0,
              fun hnz => by rw [hEv s.mem xi0 n2_0 term0] at hnz; by_contra h; simp [h] at hnz⟩)
          (fun s _ hf => ⟨xi0, n2_0, term0, by
            rw [hb3Eq, hΔ3]
            exact ⟨hf.1, hf.2.1, by
              have := hf.2.2; rw [hcMem] at this
              dsimp only [Δ3, Δ2, etsrBodyMem] at hs0Max this ⊢
              split_ifs at * <;> omega⟩⟩)
          (by intro _ _ _ _ _ _ _ _ _ _ ⟨ht, _⟩ _; exact absurd ht ht3)
          (fun _ ⟨xi, n2, t, hf⟩ => ⟨hf.1.1.hLen, by
            have := hf.2.2
            dsimp only [Δ3, Δ2, etsrBodyMem] at hs0Max this ⊢
            split_ifs at * <;> omega⟩)
          (fun _ p ⟨xi, n2, t, hf⟩ => ⟨xi, n2, t, frameInv_with_pc p hf⟩)
      exact miniStateOk_mono (fun _ h => h) (fun _ h => h)
        (by dsimp only [cond3, etsrCondTag, MiniExpr.timeCost]; omega) hRun3
        hext' hc' hrel' hlen' hpc' hf2 hcont'
  have hΔ3Bud : Δ3 ≤ 1480 * m + 2364 := by
    dsimp only [Δ3, Δ2]
    by_cases h2 : tag0 = 2
    · rw [if_pos h2, if_neg (by omega)]; omega
    · by_cases h3 : tag0 = 3 <;> [rw [if_neg h2, if_pos h3]; rw [if_neg h2, if_neg h3]] <;> omega
  have hBodyAll : MiniStateOk lib (evalT5StageRuleBody gfMulOff) cfg dataBits witBits
      H0
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 15) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + bodyMem [irred, m, bV, opPtr, xPtr, r1, r2] ∧
        EvalT5StageRulePost cfg orig.mem [irred, m, bV, opPtr, xPtr, r1, r2] s'.mem res)
      (bodyTime [irred, m, bV, opPtr, xPtr, r1, r2]) := by
    dsimp only [evalT5StageRuleBody]
    refine miniStateOk_mono (fun _ h => h) (fun _ h => h) ?_
      (miniStateOk_seq hST (miniStateOk_seq hSF1 (miniStateOk_seq hSF2 (miniStateOk_seq hSF3
        (miniStateOk_seq hSAcc (miniStateOk_seq hB0 (miniStateOk_seq hB1 (miniStateOk_seq hB2
          (miniStateOk_seq hB3
            (etsr_tail_execOk h32W hMutB hfrOrig hop0 hx0 hs0Max hΔ3Bud rfl
              ⟨hOpChar.1, hOpChar.2.1, hOpChar.2.2.2.2.2.2.1,
                hOpChar.2.2.2.2.2.2.2⟩))))))))))
    have hbt : bodyTime [irred, m, bV, opPtr, xPtr, r1, r2] = etsrBodyTime m := rfl
    rw [hbt]; dsimp only [etsrBodyTime]
    have h23 : ¬((2 : ℕ) = 3) := by decide
    have h32 : ¬((3 : ℕ) = 2) := by decide
    by_cases h2 : tag0 = 2 <;> by_cases h3 : tag0 = 3 <;>
      simp only [h2, h3, h23, h32, ↓reduceIte] <;> linarith only [h2, h3, Nat.zero_le m]
  exact hBodyAll hext hc hrel hlen hpc hf0 hcont

end EvalT5StageRule

end Superlinear.ComputationBridge.T5ScheduleSubroutines
