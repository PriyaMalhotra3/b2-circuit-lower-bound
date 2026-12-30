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

public import Superlinear.ComputationBridge.T5ScheduleSubroutines

/-!
# `T5` Stage Schedule Compiler & Unified `T5Lib` Library (`MiniCEK`)

Implements verified `MiniSubSpec` subroutines `tsEmitFoldedBivar` and `t5Schedule`, and assembles
the unified `T5Lib` (`t5Lib`, `t5Offs`, `t5Specs_t5Lib`) extending `t3Lib` with all `T5` helpers.
-/

@[expose] public section
namespace Superlinear.ComputationBridge.T5ScheduleLib
open Superlinear Superlinear.ComputationBridge Superlinear.ComputationBridge.MiniCEK
open Superlinear.ComputationBridge.MiniLib CoreSubroutines FieldSubroutines
open CircuitAndRAMSubroutines CheckBStarSubroutines CheckT3Subroutines
open T5ScheduleSubroutines
section PureT5Schedule
def tsLQ (k : ℕ) : ℕ := Nat.clog 2 (k + 2)
def tsCfgBits (k : ℕ) : ℕ := 1 + 4 * tsLQ k + 2 * (k + 1) + (k + 1)
def tsLHalf (k : ℕ) : ℕ := 2 * k + 3 * tsCfgBits k
def tsB (k : ℕ) : ℕ := 2 * tsLHalf k
def tsWireStage (lHalf w : ℕ) : ℕ :=
  if w < 2 + lHalf then w else (2 + lHalf) + (w - (2 + lHalf) + 1) * (1 + lHalf) - 1
def tsEmitSuffix (lHalf curLen j1 j2 : ℕ) (t0 t1 t2 t3 : Bool) : List T5StageOp :=
  [T5StageOp.bivar j1 j2 t0 t1 t2 t3] ++
    (List.range lHalf).map fun i => T5StageOp.coordFold (curLen + i) i lHalf
def tsEmitFoldedBivarPure (lHalf : ℕ) (ops : List T5StageOp) (j1 j2 : ℕ)
    (t0 t1 t2 t3 : Bool) : List T5StageOp × ℕ :=
  let ops1 := ops ++ [T5StageOp.bivar j1 j2 t0 t1 t2 t3]
  let ops2 := (List.range lHalf).foldl
    (fun cur i => cur ++ [T5StageOp.coordFold (cur.length - 1) i lHalf]) ops1
  (ops2, ops2.length - 1)
def tsSwapVW (k : ℕ) : List ℕ :=
  let cfgBits := tsCfgBits k
  let lHalf := tsLHalf k
  let b := tsB k
  let vStart := 2 * k + cfgBits
  let wStart := 2 * k + 2 * cfgBits
  (List.range b).map fun idx =>
    if vStart ≤ idx ∧ idx < wStart then wStart + (idx - vStart)
    else if wStart ≤ idx ∧ idx < lHalf then vStart + (idx - wStart)
    else idx
def tsSwapUW (k : ℕ) : List ℕ :=
  let cfgBits := tsCfgBits k
  let lHalf := tsLHalf k
  let b := tsB k
  let uStart := 2 * k
  let vStart := 2 * k + cfgBits
  let wStart := 2 * k + 2 * cfgBits
  (List.range b).map fun idx =>
    if uStart ≤ idx ∧ idx < vStart then wStart + (idx - uStart)
    else if wStart ≤ idx ∧ idx < lHalf then uStart + (idx - wStart)
    else idx
def tsBaseOps (lHalf : ℕ) : List T5StageOp :=
  [T5StageOp.constBool false, T5StageOp.constBool true] ++
    (List.range lHalf).map T5StageOp.inputVar
def tsGateStep (lHalf : ℕ) (ops : List T5StageOp) (g : QCircuitGate) : List T5StageOp :=
  (tsEmitFoldedBivarPure lHalf ops (tsWireStage lHalf g.in1) (tsWireStage lHalf g.in2)
    g.tt00 g.tt01 g.tt10 g.tt11).1
def tsProjPairStep (lHalf wStart : ℕ) (stW : List T5StageOp × ℕ) (c : ℕ) :
    List T5StageOp × ℕ :=
  let o0 := stW.1
  let curSt := stW.2
  let p0 := o0.length
  let o1 := o0 ++ [T5StageOp.project curSt (wStart + c) false]
  let p1 := o1.length
  let o2 := o1 ++ [T5StageOp.project curSt (wStart + c) true]
  tsEmitFoldedBivarPure lHalf o2 p0 p1 false true true true
def tsReachStep (k lHalf cfgBits : ℕ) (st : List T5StageOp × ℕ) : List T5StageOp × ℕ :=
  let ops0 := st.1
  let rStage := st.2
  let leftSt := ops0.length
  let ops1 := ops0 ++ [T5StageOp.rebind rStage (tsSwapVW k)]
  let rightSt := ops1.length
  let ops2 := ops1 ++ [T5StageOp.rebind rStage (tsSwapUW k)]
  let (ops3, prodSt) := tsEmitFoldedBivarPure lHalf ops2 leftSt rightSt false false false true
  (List.range cfgBits).foldl (tsProjPairStep lHalf (2 * k + 2 * cfgBits)) (ops3, prodSt)
def tsOpsAfterGates (k : ℕ) : List T5StageOp :=
  (buildQStepCircuit k).1.foldl (tsGateStep (tsLHalf k)) (tsBaseOps (tsLHalf k))
def tsReach0 (k : ℕ) : ℕ :=
  tsWireStage (tsLHalf k) (buildQStepCircuit k).2
def tsOpsAfterReach (k : ℕ) : List T5StageOp × ℕ :=
  (List.range (k + 1)).foldl (fun st _ => tsReachStep k (tsLHalf k) (tsCfgBits k) st)
    (tsOpsAfterGates k, tsReach0 k)
def tsOpsAfterU (k : ℕ) : List T5StageOp :=
  let res := tsOpsAfterReach k
  (List.range (tsCfgBits k)).foldl
    (fun ops c => ops ++ [T5StageOp.project (ops.length - 1) (2 * k + c) false])
    (res.1 ++ [T5StageOp.project res.2 (2 * k) false])
def tsOpsAfterV (k : ℕ) : List T5StageOp :=
  let u := tsOpsAfterU k
  let vStart := 2 * k + tsCfgBits k
  (List.range (tsCfgBits k)).foldl
    (fun ops c =>
      if c = 0 then ops else ops ++ [T5StageOp.project (ops.length - 1) (vStart + c) false])
    (u ++ [T5StageOp.project (u.length - 1) vStart true])
def tsOpsFinal (k : ℕ) : List T5StageOp :=
  (List.range k).foldl
    (fun ops j => ops ++ [T5StageOp.xorElim (ops.length - 1) (k + j)])
    (tsOpsAfterV k)
def tsSchedLen (k numGates : ℕ) : ℕ :=
  let cfgBits := tsCfgBits k
  let lHalf := tsLHalf k
  (2 + lHalf) + numGates * (1 + lHalf) +
    (k + 1) * (3 + lHalf + cfgBits * (3 + lHalf)) + (1 + cfgBits) + cfgBits + k
theorem tsCfgBits_ge (k : ℕ) : 1 ≤ tsCfgBits k := by
  dsimp only [tsCfgBits]; omega
theorem tsCfgBits_le (k : ℕ) : tsCfgBits k ≤ 7 * (k + 2) := by
  have hlq : tsLQ k ≤ k + 2 := (buildQStep_bw_bounds k).1
  dsimp only [tsCfgBits]; omega
theorem tsLHalf_le (k : ℕ) : tsLHalf k ≤ 23 * (k + 2) := by
  have hcfg := tsCfgBits_le k
  dsimp only [tsLHalf]; omega
theorem tsB_le (k : ℕ) : tsB k ≤ 46 * (k + 2) := by
  have hlh := tsLHalf_le k
  dsimp only [tsB]; omega
private theorem ts_pow4_ge16 (k : ℕ) : 16 ≤ (k + 2) ^ 4 :=
  Nat.pow_le_pow_left (show 2 ≤ k + 2 by omega) 4
private theorem ts_k_le_pow4 (k : ℕ) : k + 2 ≤ (k + 2) ^ 4 :=
  Nat.le_self_pow (by decide : 4 ≠ 0) (k + 2)
private theorem ts_pow2_mul4_le_pow4 (k : ℕ) : (k + 2) ^ 2 * 4 ≤ (k + 2) ^ 4 := by
  have h : 4 ≤ (k + 2) ^ 2 := Nat.pow_le_pow_left (show 2 ≤ k + 2 by omega) 2
  rw [show (k + 2) ^ 4 = (k + 2) ^ 2 * (k + 2) ^ 2 by ring]
  exact Nat.mul_le_mul_left _ h
private theorem ts_pow3_mul2_le_pow4 (k : ℕ) : (k + 2) ^ 3 * 2 ≤ (k + 2) ^ 4 := by
  rw [pow_succ]; exact Nat.mul_le_mul_left _ (by omega)
private theorem ts_lt_powW {cfg : MiniCfg} {c : ℕ} (hc : c < 32) : c < 2 ^ cfg.W :=
  lt_of_lt_of_le hc (Nat.pow_le_pow_right (show 2 > 0 by decide) cfg.hW5)
theorem tsSwapVW_len (k : ℕ) : (tsSwapVW k).length = tsB k := by
  simp [tsSwapVW]
theorem tsSwapUW_len (k : ℕ) : (tsSwapUW k).length = tsB k := by
  simp [tsSwapUW]
theorem tsSwapVW_lt (k idx : ℕ) (hidx : idx < tsB k) :
    (tsSwapVW k).getD idx 0 < tsB k := by
  dsimp only [tsSwapVW]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_map, List.getElem?_range hidx]
  dsimp only [Option.map_some, Option.getD_some]
  split_ifs <;> (dsimp only [tsB, tsLHalf] at *; omega)
theorem tsSwapUW_lt (k idx : ℕ) (hidx : idx < tsB k) :
    (tsSwapUW k).getD idx 0 < tsB k := by
  dsimp only [tsSwapUW]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_map, List.getElem?_range hidx]
  dsimp only [Option.map_some, Option.getD_some]
  split_ifs <;> (dsimp only [tsB, tsLHalf] at *; omega)
theorem foldl_coordFold_eq (n : ℕ) (ops : List T5StageOp) (lH : ℕ) (h1 : 1 ≤ ops.length) :
    (List.range n).foldl
        (fun cur i => cur ++ [T5StageOp.coordFold (cur.length - 1) i lH]) ops =
      ops ++ (List.range n).map (fun i => T5StageOp.coordFold (ops.length - 1 + i) i lH) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    simp only [List.length_append, List.length_map, List.length_range, List.map_append,
      List.map_cons, List.map_nil, List.append_assoc]
    rw [show ops.length + n - 1 = ops.length - 1 + n by omega]
theorem tsEmitSuffix_length (lHalf curLen j1 j2 : ℕ) (t0 t1 t2 t3 : Bool) :
    (tsEmitSuffix lHalf curLen j1 j2 t0 t1 t2 t3).length = 1 + lHalf := by
  simp [tsEmitSuffix]; omega
theorem tsEmitFoldedBivarPure_eq (lHalf : ℕ) (ops : List T5StageOp) (j1 j2 : ℕ)
    (t0 t1 t2 t3 : Bool) :
    tsEmitFoldedBivarPure lHalf ops j1 j2 t0 t1 t2 t3 =
      (ops ++ tsEmitSuffix lHalf ops.length j1 j2 t0 t1 t2 t3, ops.length + lHalf) := by
  dsimp only [tsEmitFoldedBivarPure, tsEmitSuffix]
  have h1 : 1 ≤ (ops ++ [T5StageOp.bivar j1 j2 t0 t1 t2 t3]).length := by simp
  have hfold := foldl_coordFold_eq lHalf (ops ++ [T5StageOp.bivar j1 j2 t0 t1 t2 t3]) lHalf h1
  simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel] at hfold
  rw [hfold, List.append_assoc]
  have hlen : (ops ++ ([T5StageOp.bivar j1 j2 t0 t1 t2 t3] ++ (List.range lHalf).map
      fun i => T5StageOp.coordFold (ops.length + i) i lHalf)).length = ops.length + 1 + lHalf := by
    simp; omega
  exact Prod.ext rfl (by rw [hlen]; omega)
attribute [local irreducible] buildQStepCircuit in
theorem t5Schedule_eq (k : ℕ) : t5Schedule k = tsOpsFinal k := by
  dsimp only [t5Schedule, tsOpsFinal, tsOpsAfterV, tsOpsAfterU, tsOpsAfterReach,
    tsReachStep, tsProjPairStep, tsReach0, tsOpsAfterGates, tsGateStep, tsBaseOps,
    tsSwapVW, tsSwapUW, tsEmitFoldedBivarPure, tsWireStage, tsB, tsLHalf, tsCfgBits, tsLQ]
  rfl
theorem tsBaseOps_len (lHalf : ℕ) : (tsBaseOps lHalf).length = 2 + lHalf := by
  simp [tsBaseOps]; omega
theorem tsOpsAfterGates_len (k : ℕ) :
    (tsOpsAfterGates k).length =
      2 + tsLHalf k + (buildQStepCircuit k).1.length * (1 + tsLHalf k) := by
  dsimp only [tsOpsAfterGates]
  have hgs : ∀ (gs : List QCircuitGate) (ops0 : List T5StageOp),
      (gs.foldl (tsGateStep (tsLHalf k)) ops0).length =
        ops0.length + gs.length * (1 + tsLHalf k) := by
    intro gs
    induction gs with
    | nil => intro ops0; simp
    | cons g gs ih =>
      intro ops0
      simp only [List.foldl_cons, List.length_cons, tsGateStep]
      rw [tsEmitFoldedBivarPure_eq, ih, List.length_append, tsEmitSuffix_length, Nat.succ_mul]
      omega
  rw [hgs, tsBaseOps_len]
theorem tsProjPairStep_len (lHalf wStart c : ℕ) (stW : List T5StageOp × ℕ) :
    (tsProjPairStep lHalf wStart stW c).1.length = stW.1.length + (3 + lHalf) := by
  dsimp only [tsProjPairStep]
  rw [tsEmitFoldedBivarPure_eq]
  simp [tsEmitSuffix_length]; omega
theorem tsReachStep_len (k lHalf cfgBits : ℕ) (st : List T5StageOp × ℕ) :
    (tsReachStep k lHalf cfgBits st).1.length =
      st.1.length + (3 + lHalf + cfgBits * (3 + lHalf)) := by
  dsimp only [tsReachStep]
  have hp : ∀ (cs : List ℕ) (st0 : List T5StageOp × ℕ),
      (cs.foldl (tsProjPairStep lHalf (2 * k + 2 * cfgBits)) st0).1.length =
        st0.1.length + cs.length * (3 + lHalf) := by
    intro cs
    induction cs with
    | nil => intro st0; simp
    | cons c cs ih =>
      intro st0; simp only [List.foldl_cons, List.length_cons]
      rw [ih, tsProjPairStep_len, Nat.succ_mul]; omega
  rw [hp, tsEmitFoldedBivarPure_eq]
  simp [tsEmitSuffix_length]; omega
theorem tsOpsAfterReach_len (k : ℕ) :
    (tsOpsAfterReach k).1.length =
      (tsOpsAfterGates k).length + (k + 1) * (3 + tsLHalf k + tsCfgBits k * (3 + tsLHalf k)) := by
  dsimp only [tsOpsAfterReach]
  have hr : ∀ (rs : List ℕ) (st0 : List T5StageOp × ℕ),
      (rs.foldl (fun st _ => tsReachStep k (tsLHalf k) (tsCfgBits k) st) st0).1.length =
        st0.1.length + rs.length * (3 + tsLHalf k + tsCfgBits k * (3 + tsLHalf k)) := by
    intro rs
    induction rs with
    | nil => intro st0; simp
    | cons _ rs ih =>
      intro st0; simp only [List.foldl_cons, List.length_cons]
      rw [ih, tsReachStep_len, Nat.succ_mul]; omega
  rw [hr, List.length_range]
theorem tsOpsAfterU_len (k : ℕ) :
    (tsOpsAfterU k).length = (tsOpsAfterReach k).1.length + (1 + tsCfgBits k) := by
  dsimp only [tsOpsAfterU]
  have hu : ∀ (cs : List ℕ) (ops0 : List T5StageOp),
      (cs.foldl (fun ops c => ops ++ [T5StageOp.project (ops.length - 1) (2 * k + c) false])
        ops0).length = ops0.length + cs.length := by
    intro cs; induction cs with
    | nil => intro ops0; simp
    | cons c cs ih =>
      intro ops0; simp only [List.foldl_cons, List.length_cons]; rw [ih]; simp; omega
  rw [hu]; simp; omega
theorem tsOpsAfterV_drop1 (k : ℕ) :
    tsOpsAfterV k =
      ((List.range (tsCfgBits k - 1)).foldl
        (fun ops t =>
          ops ++ [T5StageOp.project (ops.length - 1) (2 * k + tsCfgBits k + (1 + t)) false])
        (tsOpsAfterU k ++
          [T5StageOp.project ((tsOpsAfterU k).length - 1) (2 * k + tsCfgBits k) true])) := by
  dsimp only [tsOpsAfterV]
  have h1 : 1 ≤ tsCfgBits k := tsCfgBits_ge k
  have hsplit : tsCfgBits k = 1 + (tsCfgBits k - 1) := by omega
  have hrange : ∀ n, List.range (1 + n) = [0] ++ (List.range n).map (1 + ·) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [show 1 + (n + 1) = (1 + n) + 1 by omega, List.range_succ, ih, List.range_succ,
        List.map_append, List.map_cons, List.map_nil, List.append_assoc]
  rw [hsplit, hrange, List.foldl_append, List.foldl_cons, List.foldl_nil, if_pos rfl,
    List.foldl_map]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceIte, Nat.add_sub_cancel_left]
theorem tsOpsAfterV_len (k : ℕ) :
    (tsOpsAfterV k).length = (tsOpsAfterU k).length + tsCfgBits k := by
  rw [tsOpsAfterV_drop1]
  have hv : ∀ (cs : List ℕ) (ops0 : List T5StageOp),
      (cs.foldl (fun ops t => ops ++ [T5StageOp.project (ops.length - 1)
          (2 * k + tsCfgBits k + (1 + t)) false]) ops0).length = ops0.length + cs.length := by
    intro cs; induction cs with
    | nil => intro ops0; simp
    | cons c cs ih =>
      intro ops0; simp only [List.foldl_cons, List.length_cons]; rw [ih]; simp; omega
  have h1 : 1 ≤ tsCfgBits k := tsCfgBits_ge k
  rw [hv]; simp; omega
theorem t5Schedule_len_exact (k : ℕ) :
    (t5Schedule k).length = tsSchedLen k (buildQStepCircuit k).1.length := by
  rw [t5Schedule_eq]
  dsimp only [tsOpsFinal, tsSchedLen]
  have hx : ∀ (js : List ℕ) (ops0 : List T5StageOp),
      (js.foldl (fun ops j => ops ++ [T5StageOp.xorElim (ops.length - 1) (k + j)]) ops0).length =
        ops0.length + js.length := by
    intro js; induction js with
    | nil => intro ops0; simp
    | cons j js ih =>
      intro ops0; simp only [List.foldl_cons, List.length_cons]; rw [ih]; simp; omega
  rw [hx, List.length_range, tsOpsAfterV_len, tsOpsAfterU_len, tsOpsAfterReach_len,
    tsOpsAfterGates_len]
theorem tsSchedLen_le (k : ℕ) :
    tsSchedLen k (buildQStepCircuit k).1.length ≤ 100000 * (k + 2) ^ 4 := by
  rw [← t5Schedule_len_exact k]
  exact t5Schedule_length_le k
def QWireSafe (b : QCircuitBuilder) : Prop :=
  2 ≤ b.nextWire ∧ ∀ g ∈ b.gates, g.in1 < b.nextWire ∧ g.in2 < b.nextWire
theorem qWireSafe_mono_mem {ws : List ℕ} {m n : ℕ} (h : ∀ w ∈ ws, w < m) (hmn : m ≤ n) :
    ∀ w ∈ ws, w < n := fun w hw => lt_of_lt_of_le (h w hw) hmn
theorem getD_lt_of_mem_lt (ws : List ℕ) (i m : ℕ) (h0 : 0 < m) (h : ∀ w ∈ ws, w < m) :
    ws.getD i 0 < m := by
  by_cases hi : i < ws.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact h0
theorem qBuildConstVecBE_mem_lt (len val m : ℕ) (h2 : 2 ≤ m) :
    ∀ w ∈ qBuildConstVecBE len val, w < m := by
  intro w hw
  dsimp only [qBuildConstVecBE] at hw
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
  split_ifs <;> omega
theorem qBuildGate_wireSafe (b : QCircuitBuilder) (w1 w2 : ℕ) (t0 t1 t2 t3 : Bool)
    (hb : QWireSafe b) (h1 : w1 < b.nextWire) (h2 : w2 < b.nextWire) :
    QWireSafe (qBuildGate b w1 w2 t0 t1 t2 t3).1 ∧
    b.nextWire ≤ (qBuildGate b w1 w2 t0 t1 t2 t3).1.nextWire ∧
    (qBuildGate b w1 w2 t0 t1 t2 t3).2 < (qBuildGate b w1 w2 t0 t1 t2 t3).1.nextWire := by
  simp only [QWireSafe, qBuildGate]
  refine ⟨⟨by omega, fun g hg => ?_⟩, by omega, by omega⟩
  rcases List.mem_append.mp hg with hg | hg
  · have := hb.2 g hg; exact ⟨by omega, by omega⟩
  · simp only [List.mem_singleton] at hg; subst hg
    exact ⟨Nat.lt_succ_of_lt h1, Nat.lt_succ_of_lt h2⟩
theorem qBuildGateMask_wireSafe (b : QCircuitBuilder) (w1 w2 mask : ℕ)
    (hb : QWireSafe b) (h1 : w1 < b.nextWire) (h2 : w2 < b.nextWire) :
    QWireSafe (qBuildGateMask b w1 w2 mask).1 ∧
    b.nextWire ≤ (qBuildGateMask b w1 w2 mask).1.nextWire ∧
    (qBuildGateMask b w1 w2 mask).2 < (qBuildGateMask b w1 w2 mask).1.nextWire :=
  qBuildGate_wireSafe b w1 w2 _ _ _ _ hb h1 h2
theorem qBuildMux_wireSafe (b : QCircuitBuilder) (sel w1 w0 : ℕ)
    (hb : QWireSafe b) (hs : sel < b.nextWire) (h1 : w1 < b.nextWire) (h0 : w0 < b.nextWire) :
    QWireSafe (qBuildMux b sel w1 w0).1 ∧
    b.nextWire ≤ (qBuildMux b sel w1 w0).1.nextWire ∧
    (qBuildMux b sel w1 w0).2 < (qBuildMux b sel w1 w0).1.nextWire := by
  dsimp only [qBuildMux, qBuildNot, qBuildAnd, qBuildOr]
  have r1 := qBuildGate_wireSafe b sel sel true true false false hb hs hs
  have r2 := qBuildGate_wireSafe _ sel w1 false false false true r1.1
    (lt_of_lt_of_le hs r1.2.1) (lt_of_lt_of_le h1 r1.2.1)
  have r3 := qBuildGate_wireSafe _ _ w0 false false false true r2.1
    (lt_of_lt_of_le r1.2.2 r2.2.1) (lt_of_lt_of_le h0 (le_trans r1.2.1 r2.2.1))
  have r4 := qBuildGate_wireSafe _ _ _ false true true true r3.1
    (lt_of_lt_of_le r2.2.2 r3.2.1) r3.2.2
  exact ⟨r4.1, le_trans r1.2.1 (le_trans r2.2.1 (le_trans r3.2.1 r4.2.1)), r4.2.2⟩
theorem qFoldListPure_wireSafe (b : QCircuitBuilder) (ws : List ℕ) (mask initW : ℕ)
    (hb : QWireSafe b) (hi : initW < b.nextWire) (hws : ∀ w ∈ ws, w < b.nextWire) :
    QWireSafe (qFoldListPure b ws mask initW).1 ∧
    b.nextWire ≤ (qFoldListPure b ws mask initW).1.nextWire ∧
    (qFoldListPure b ws mask initW).2 < (qFoldListPure b ws mask initW).1.nextWire := by
  dsimp only [qFoldListPure]
  induction ws generalizing b initW with
  | nil => exact ⟨hb, le_rfl, hi⟩
  | cons w ws ih =>
    simp only [List.foldl_cons]
    have r1 := qBuildGateMask_wireSafe b initW w mask hb hi (hws w (List.mem_cons_self))
    have ih' := ih _ _ r1.1 r1.2.2 fun u hu =>
      lt_of_lt_of_le (hws u (List.mem_cons_of_mem w hu)) r1.2.1
    exact ⟨ih'.1, le_trans r1.2.1 ih'.2.1, ih'.2.2⟩
theorem qBuildEqVec_wireSafe (b : QCircuitBuilder) (xs ys : List ℕ)
    (hb : QWireSafe b) (hxs : ∀ w ∈ xs, w < b.nextWire) (hys : ∀ w ∈ ys, w < b.nextWire) :
    QWireSafe (qBuildEqVec b xs ys).1 ∧
    b.nextWire ≤ (qBuildEqVec b xs ys).1.nextWire ∧
    (qBuildEqVec b xs ys).2 < (qBuildEqVec b xs ys).1.nextWire := by
  dsimp only [qBuildEqVec]
  rw [qFoldListPure_and]
  have hp : ∀ (ps : List (ℕ × ℕ)) (b0 : QCircuitBuilder) (acc : List ℕ),
      QWireSafe b0 → (∀ p ∈ ps, p.1 < b0.nextWire ∧ p.2 < b0.nextWire) →
      (∀ w ∈ acc, w < b0.nextWire) →
      let r := ps.foldl (fun (a : QCircuitBuilder × List ℕ) p =>
        let r1 := qBuildEq a.1 p.1 p.2; (r1.1, a.2 ++ [r1.2])) (b0, acc)
      QWireSafe r.1 ∧ b0.nextWire ≤ r.1.nextWire ∧ ∀ w ∈ r.2, w < r.1.nextWire := by
    intro ps
    induction ps with
    | nil => intro b0 acc hb0 _ ha; exact ⟨hb0, le_rfl, ha⟩
    | cons p ps ih =>
      intro b0 acc hb0 hps ha
      simp only [List.foldl_cons]
      have hp0 := hps p (List.mem_cons_self)
      have r1 := qBuildGate_wireSafe b0 p.1 p.2 true false false true hb0 hp0.1 hp0.2
      have hsub := ih _ (acc ++ [(qBuildEq b0 p.1 p.2).2]) r1.1
        (fun q hq => ⟨lt_of_lt_of_le (hps q (List.mem_cons_of_mem p hq)).1 r1.2.1,
          lt_of_lt_of_le (hps q (List.mem_cons_of_mem p hq)).2 r1.2.1⟩)
        (fun w hw => by
          rcases List.mem_append.mp hw with hw | hw
          · exact lt_of_lt_of_le (ha w hw) r1.2.1
          · simp only [List.mem_singleton] at hw; subst hw; exact r1.2.2)
      exact ⟨hsub.1, le_trans r1.2.1 hsub.2.1, hsub.2.2⟩
  have hr := hp (xs.zip ys) b [] hb (fun p hpz => by
    have hz := List.of_mem_zip hpz
    exact ⟨hxs p.1 hz.1, hys p.2 hz.2⟩) (fun _ h => by cases h)
  have hf := qFoldListPure_wireSafe _ _ 8 1 hr.1 (by have := hr.1.1; omega) hr.2.2
  exact ⟨hf.1, le_trans hr.2.1 hf.2.1, hf.2.2⟩
theorem qBuildEqConstBE_wireSafe (b : QCircuitBuilder) (xs : List ℕ) (val : ℕ)
    (hb : QWireSafe b) (hxs : ∀ w ∈ xs, w < b.nextWire) :
    QWireSafe (qBuildEqConstBE b xs val).1 ∧
    b.nextWire ≤ (qBuildEqConstBE b xs val).1.nextWire ∧
    (qBuildEqConstBE b xs val).2 < (qBuildEqConstBE b xs val).1.nextWire :=
  qBuildEqVec_wireSafe b xs (qBuildConstVecBE xs.length val) hb hxs
    (qBuildConstVecBE_mem_lt _ _ _ hb.1)
theorem qBuildLtVecBE_wireSafe (b : QCircuitBuilder) (xs ys : List ℕ)
    (hb : QWireSafe b) (hxs : ∀ w ∈ xs, w < b.nextWire) (hys : ∀ w ∈ ys, w < b.nextWire) :
    QWireSafe (qBuildLtVecBE b xs ys).1 ∧
    b.nextWire ≤ (qBuildLtVecBE b xs ys).1.nextWire ∧
    (qBuildLtVecBE b xs ys).2 < (qBuildLtVecBE b xs ys).1.nextWire := by
  rw [qbLtVecBE_fold_eq]
  have hp : ∀ (ps : List (ℕ × ℕ)) (b0 : QCircuitBuilder) (e0 l0 : ℕ),
      QWireSafe b0 → e0 < b0.nextWire → l0 < b0.nextWire →
      (∀ p ∈ ps, p.1 < b0.nextWire ∧ p.2 < b0.nextWire) →
      let r := ps.foldl qbLtStep (b0, e0, l0)
      QWireSafe r.1 ∧ b0.nextWire ≤ r.1.nextWire ∧ r.2.1 < r.1.nextWire ∧ r.2.2 < r.1.nextWire := by
    intro ps
    induction ps with
    | nil => intro b0 e0 l0 hb0 he hl _; exact ⟨hb0, le_rfl, he, hl⟩
    | cons p ps ih =>
      intro b0 e0 l0 hb0 he hl hps
      simp only [List.foldl_cons, qbLtStep]
      have hp0 := hps p (List.mem_cons_self)
      have r1 := qBuildGateMask_wireSafe b0 p.1 p.1 3 hb0 hp0.1 hp0.1
      have r2 := qBuildGateMask_wireSafe _ _ p.2 8 r1.1 r1.2.2 (lt_of_lt_of_le hp0.2 r1.2.1)
      have r3 := qBuildGateMask_wireSafe _ e0 _ 8 r2.1
        (lt_of_lt_of_le he (le_trans r1.2.1 r2.2.1)) r2.2.2
      have r4 := qBuildGateMask_wireSafe _ l0 _ 14 r3.1
        (lt_of_lt_of_le hl (le_trans r1.2.1 (le_trans r2.2.1 r3.2.1))) r3.2.2
      have h14 : b0.nextWire ≤ (qBuildGateMask (qBuildGateMask (qBuildGateMask
          (qBuildGateMask b0 p.1 p.1 3).1 (qBuildGateMask b0 p.1 p.1 3).2 p.2 8).1 e0 _ 8).1
          l0 _ 14).1.nextWire :=
        le_trans r1.2.1 (le_trans r2.2.1 (le_trans r3.2.1 r4.2.1))
      have r5 := qBuildGateMask_wireSafe _ p.1 p.2 9 r4.1
        (lt_of_lt_of_le hp0.1 h14) (lt_of_lt_of_le hp0.2 h14)
      have r6 := qBuildGateMask_wireSafe _ e0 _ 8 r5.1
        (lt_of_lt_of_le he (le_trans h14 r5.2.1)) r5.2.2
      have h16 : b0.nextWire ≤ _ := le_trans h14 (le_trans r5.2.1 r6.2.1)
      have hsub := ih _ _ _ r6.1 (lt_of_lt_of_le r6.2.2 le_rfl)
        (lt_of_lt_of_le r4.2.2 (le_trans r5.2.1 r6.2.1))
        (fun q hq => ⟨lt_of_lt_of_le (hps q (List.mem_cons_of_mem p hq)).1 h16,
          lt_of_lt_of_le (hps q (List.mem_cons_of_mem p hq)).2 h16⟩)
      exact ⟨hsub.1, le_trans h16 hsub.2.1, hsub.2.2⟩
  have hr := hp (xs.zip ys) b 1 0 hb (by have := hb.1; omega) (by have := hb.1; omega)
    (fun p hpz => by have hz := List.of_mem_zip hpz; exact ⟨hxs p.1 hz.1, hys p.2 hz.2⟩)
  exact ⟨hr.1, hr.2.1, hr.2.2.2⟩
theorem qAddVecCInBE_wireSafe (b : QCircuitBuilder) (xs ys : List ℕ) (cInit : ℕ)
    (hb : QWireSafe b) (hc : cInit < b.nextWire)
    (hxs : ∀ w ∈ xs, w < b.nextWire) (hys : ∀ w ∈ ys, w < b.nextWire) :
    QWireSafe (qAddVecCInBE b xs ys cInit).1 ∧
    b.nextWire ≤ (qAddVecCInBE b xs ys cInit).1.nextWire ∧
    ∀ w ∈ (qAddVecCInBE b xs ys cInit).2, w < (qAddVecCInBE b xs ys cInit).1.nextWire := by
  dsimp only [qAddVecCInBE]
  have hp : ∀ (ps : List (ℕ × ℕ)) (b0 : QCircuitBuilder) (c0 : ℕ) (rev : List ℕ),
      QWireSafe b0 → c0 < b0.nextWire →
      (∀ p ∈ ps, p.1 < b0.nextWire ∧ p.2 < b0.nextWire) → (∀ w ∈ rev, w < b0.nextWire) →
      let r := ps.foldl qbAddStep (b0, c0, rev)
      QWireSafe r.1 ∧ b0.nextWire ≤ r.1.nextWire ∧ r.2.1 < r.1.nextWire ∧
      ∀ w ∈ r.2.2, w < r.1.nextWire := by
    intro ps
    induction ps with
    | nil => intro b0 c0 rev hb0 hc0 _ hr; exact ⟨hb0, le_rfl, hc0, hr⟩
    | cons p ps ih =>
      intro b0 c0 rev hb0 hc0 hps hr
      simp only [List.foldl_cons, qbAddStep]
      have hp0 := hps p (List.mem_cons_self)
      have r1 := qBuildGateMask_wireSafe b0 p.1 p.2 6 hb0 hp0.1 hp0.2
      have r2 := qBuildGateMask_wireSafe _ _ c0 6 r1.1
        r1.2.2 (lt_of_lt_of_le hc0 r1.2.1)
      have h12 : b0.nextWire ≤ _ := le_trans r1.2.1 r2.2.1
      have r3 := qBuildGateMask_wireSafe _ p.1 p.2 8 r2.1
        (lt_of_lt_of_le hp0.1 h12) (lt_of_lt_of_le hp0.2 h12)
      have r4 := qBuildGateMask_wireSafe _ p.1 c0 8 r3.1
        (lt_of_lt_of_le hp0.1 (le_trans h12 r3.2.1)) (lt_of_lt_of_le hc0 (le_trans h12 r3.2.1))
      have r5 := qBuildGateMask_wireSafe _ p.2 c0 8 r4.1
        (lt_of_lt_of_le hp0.2 (le_trans h12 (le_trans r3.2.1 r4.2.1)))
        (lt_of_lt_of_le hc0 (le_trans h12 (le_trans r3.2.1 r4.2.1)))
      have r6 := qBuildGateMask_wireSafe _ _ _ 14 r5.1
        (lt_of_lt_of_le r3.2.2 (le_trans r4.2.1 r5.2.1)) (lt_of_lt_of_le r4.2.2 r5.2.1)
      have r7 := qBuildGateMask_wireSafe _ _ _ 14 r6.1
        r6.2.2 (lt_of_lt_of_le r5.2.2 r6.2.1)
      have h17 : b0.nextWire ≤ _ :=
        le_trans h12 (le_trans r3.2.1 (le_trans r4.2.1 (le_trans r5.2.1 (le_trans r6.2.1 r7.2.1))))
      have hS2 : (qBuildGateMask (qBuildGateMask b0 p.1 p.2 6).1
          (qBuildGateMask b0 p.1 p.2 6).2 c0 6).2 < _ :=
        lt_of_lt_of_le r2.2.2
          (le_trans r3.2.1 (le_trans r4.2.1 (le_trans r5.2.1 (le_trans r6.2.1 r7.2.1))))
      have hsub := ih _ _ (rev ++ [_]) r7.1 r7.2.2
        (fun q hq => ⟨lt_of_lt_of_le (hps q (List.mem_cons_of_mem p hq)).1 h17,
          lt_of_lt_of_le (hps q (List.mem_cons_of_mem p hq)).2 h17⟩)
        (fun w hw => by
          rcases List.mem_append.mp hw with hw | hw
          · exact lt_of_lt_of_le (hr w hw) h17
          · simp only [List.mem_singleton] at hw; subst hw; exact hS2)
      exact ⟨hsub.1, le_trans h17 hsub.2.1, hsub.2.2⟩
  have hr := hp (xs.zip ys).reverse b cInit [] hb hc (fun p hpz => by
    have hz := List.of_mem_zip (List.mem_reverse.mp hpz)
    exact ⟨hxs p.1 hz.1, hys p.2 hz.2⟩) (fun _ h => by cases h)
  refine ⟨hr.1, hr.2.1, fun w hw => hr.2.2.2 w (List.mem_reverse.mp hw)⟩
theorem qBuildAddConstBE_wireSafe (b : QCircuitBuilder) (xs : List ℕ) (c : ℕ)
    (hb : QWireSafe b) (hxs : ∀ w ∈ xs, w < b.nextWire) :
    QWireSafe (qBuildAddConstBE b xs c).1 ∧
    b.nextWire ≤ (qBuildAddConstBE b xs c).1.nextWire ∧
    ∀ w ∈ (qBuildAddConstBE b xs c).2, w < (qBuildAddConstBE b xs c).1.nextWire := by
  dsimp only [qBuildAddConstBE]
  rw [← qAddVecCInBE_zero]
  exact qAddVecCInBE_wireSafe b xs (qBuildConstVecBE xs.length c) 0 hb
    (by have := hb.1; omega) hxs (qBuildConstVecBE_mem_lt _ _ _ hb.1)
theorem qBuildSubVecBE_wireSafe (b : QCircuitBuilder) (xs ys : List ℕ)
    (hb : QWireSafe b) (hxs : ∀ w ∈ xs, w < b.nextWire) (hys : ∀ w ∈ ys, w < b.nextWire) :
    QWireSafe (qBuildSubVecBE b xs ys).1 ∧
    b.nextWire ≤ (qBuildSubVecBE b xs ys).1.nextWire ∧
    ∀ w ∈ (qBuildSubVecBE b xs ys).2, w < (qBuildSubVecBE b xs ys).1.nextWire := by
  rw [qBuildSubVecBE_eq]
  have hn : ∀ (zs : List ℕ) (b0 : QCircuitBuilder) (acc : List ℕ),
      QWireSafe b0 → (∀ y ∈ zs, y < b0.nextWire) → (∀ w ∈ acc, w < b0.nextWire) →
      let r := zs.foldl qSubNotStep (b0, acc)
      QWireSafe r.1 ∧ b0.nextWire ≤ r.1.nextWire ∧ ∀ w ∈ r.2, w < r.1.nextWire := by
    intro zs
    induction zs with
    | nil => intro b0 acc hb0 _ ha; exact ⟨hb0, le_rfl, ha⟩
    | cons y zs ih =>
      intro b0 acc hb0 hzs ha
      simp only [List.foldl_cons, qSubNotStep]
      have r1 := qBuildGateMask_wireSafe b0 y y 3 hb0
        (hzs y (List.mem_cons_self)) (hzs y (List.mem_cons_self))
      have hsub := ih _ (acc ++ [_]) r1.1
        (fun u hu => lt_of_lt_of_le (hzs u (List.mem_cons_of_mem y hu)) r1.2.1)
        (fun w hw => by
          rcases List.mem_append.mp hw with hw | hw
          · exact lt_of_lt_of_le (ha w hw) r1.2.1
          · simp only [List.mem_singleton] at hw; subst hw; exact r1.2.2)
      exact ⟨hsub.1, le_trans r1.2.1 hsub.2.1, hsub.2.2⟩
  have h1 := hn ys b [] hb hys (fun _ h => by cases h)
  have h2 := qAddVecCInBE_wireSafe _ xs _ 1 h1.1 (by have := h1.1.1; omega)
    (qWireSafe_mono_mem hxs h1.2.1) h1.2.2
  exact ⟨h2.1, le_trans h1.2.1 h2.2.1, h2.2.2⟩

theorem qBuildMulConstBE_wireSafe (b : QCircuitBuilder) (xs : List ℕ) (c : ℕ)
    (hb : QWireSafe b) (hxs : ∀ w ∈ xs, w < b.nextWire) :
    QWireSafe (qBuildMulConstBE b xs c).1 ∧
    b.nextWire ≤ (qBuildMulConstBE b xs c).1.nextWire ∧
    ∀ w ∈ (qBuildMulConstBE b xs c).2, w < (qBuildMulConstBE b xs c).1.nextWire := by
  dsimp only [qBuildMulConstBE]
  have hf : ∀ (bs : List ℕ) (b0 : QCircuitBuilder) (acc0 : List ℕ),
      QWireSafe b0 → (∀ w ∈ xs, w < b0.nextWire) → (∀ w ∈ acc0, w < b0.nextWire) →
      let r := bs.foldl (fun (acc : QCircuitBuilder × List ℕ) bit =>
        if c.testBit bit then
          qBuildAddVecBE acc.1 acc.2 (xs.drop bit ++ List.replicate (min bit xs.length) 0)
        else acc) (b0, acc0)
      QWireSafe r.1 ∧ b0.nextWire ≤ r.1.nextWire ∧ ∀ w ∈ r.2, w < r.1.nextWire := by
    intro bs
    induction bs with
    | nil => intro b0 acc0 hb0 _ ha; exact ⟨hb0, le_rfl, ha⟩
    | cons bit bs ih =>
      intro b0 acc0 hb0 hxs0 ha
      simp only [List.foldl_cons]
      split_ifs
      · rw [← qAddVecCInBE_zero]
        have hsh : ∀ w ∈ xs.drop bit ++ List.replicate (min bit xs.length) 0, w < b0.nextWire := by
          intro w hw
          rcases List.mem_append.mp hw with hw | hw
          · exact hxs0 w (List.mem_of_mem_drop hw)
          · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hw; have := hb0.1; omega
        have hadd := qAddVecCInBE_wireSafe b0 acc0 _ 0 hb0 (by have := hb0.1; omega) ha hsh
        have hsub := ih _ _ hadd.1 (qWireSafe_mono_mem hxs0 hadd.2.1) hadd.2.2
        exact ⟨hsub.1, le_trans hadd.2.1 hsub.2.1, hsub.2.2⟩
      · exact ih b0 acc0 hb0 hxs0 ha
  exact hf (List.range xs.length) b (List.replicate xs.length 0) hb hxs (fun w hw => by
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hw; have := hb.1; omega)

theorem qBuildSelectFromArray_wireSafe (b : QCircuitBuilder) (idxBits arr : List ℕ)
    (hb : QWireSafe b) (hidx : ∀ w ∈ idxBits, w < b.nextWire)
    (harr : ∀ w ∈ arr, w < b.nextWire) :
    QWireSafe (qBuildSelectFromArray b idxBits arr).1 ∧
    b.nextWire ≤ (qBuildSelectFromArray b idxBits arr).1.nextWire ∧
    (qBuildSelectFromArray b idxBits arr).2 <
      (qBuildSelectFromArray b idxBits arr).1.nextWire := by
  rw [qBuildSelectFromArray_eq]
  have hp : ∀ (ps : List (ℕ × ℕ)) (b0 : QCircuitBuilder) (acc : List ℕ),
      QWireSafe b0 → (∀ w ∈ idxBits, w < b0.nextWire) →
      (∀ p ∈ ps, p.1 < b0.nextWire) → (∀ w ∈ acc, w < b0.nextWire) →
      let r := ps.foldl (qSelectStep idxBits) (b0, acc)
      QWireSafe r.1 ∧ b0.nextWire ≤ r.1.nextWire ∧ ∀ w ∈ r.2, w < r.1.nextWire := by
    intro ps
    induction ps with
    | nil => intro b0 acc hb0 _ _ ha; exact ⟨hb0, le_rfl, ha⟩
    | cons p ps ih =>
      intro b0 acc hb0 hidx0 hps ha
      simp only [List.foldl_cons, qSelectStep]
      have r1 := qBuildEqConstBE_wireSafe b0 idxBits p.2 hb0 hidx0
      have r2 := qBuildGateMask_wireSafe _ _ p.1 8 r1.1 r1.2.2
        (lt_of_lt_of_le (hps p (List.mem_cons_self)) r1.2.1)
      have h12 : b0.nextWire ≤ _ := le_trans r1.2.1 r2.2.1
      have hsub := ih _ (acc ++ [_]) r2.1 (qWireSafe_mono_mem hidx0 h12)
        (fun q hq => lt_of_lt_of_le (hps q (List.mem_cons_of_mem p hq)) h12)
        (fun w hw => by
          rcases List.mem_append.mp hw with hw | hw
          · exact lt_of_lt_of_le (ha w hw) h12
          · simp only [List.mem_singleton] at hw; subst hw; exact r2.2.2)
      exact ⟨hsub.1, le_trans h12 hsub.2.1, hsub.2.2⟩
  have hz : ∀ (l : List ℕ) (n : ℕ) (p : ℕ × ℕ), p ∈ l.zipIdx n → p.1 ∈ l := by
    intro l; induction l with
    | nil => simp
    | cons a t ih =>
      intro n p h; rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ _ h)
  have hr := hp arr.zipIdx b [] hb hidx (fun p hpz => harr p.1 (hz arr 0 p hpz))
    (fun _ h => by cases h)
  have hf := qFoldListPure_wireSafe _ _ 14 0 hr.1 (by have := hr.1.1; omega) hr.2.2
  exact ⟨hf.1, le_trans hr.2.1 hf.2.1, hf.2.2⟩

theorem qBuildAnd3_wireSafe (b : QCircuitBuilder) (x y z : ℕ)
    (hb : QWireSafe b) (hx : x < b.nextWire) (hy : y < b.nextWire) (hz : z < b.nextWire) :
    QWireSafe (qBuildAnd3 b x y z).1 ∧
    b.nextWire ≤ (qBuildAnd3 b x y z).1.nextWire ∧
    (qBuildAnd3 b x y z).2 < (qBuildAnd3 b x y z).1.nextWire := by
  dsimp only [qBuildAnd3]
  have r1 := qBuildGateMask_wireSafe b 1 x 8 hb (by have := hb.1; omega) hx
  have r2 := qBuildGateMask_wireSafe _ _ y 8 r1.1 r1.2.2 (lt_of_lt_of_le hy r1.2.1)
  have r3 := qBuildGateMask_wireSafe _ _ z 8 r2.1 r2.2.2
    (lt_of_lt_of_le hz (le_trans r1.2.1 r2.2.1))
  exact ⟨r3.1, le_trans r1.2.1 (le_trans r2.2.1 r3.2.1), r3.2.2⟩

theorem qMaskFold_wireSafe (vecW ws : List ℕ) (is : List ℕ) (b : QCircuitBuilder) (initW : ℕ)
    (hb : QWireSafe b) (hi : initW < b.nextWire)
    (hv : ∀ w ∈ vecW, w < b.nextWire) (hw : ∀ w ∈ ws, w < b.nextWire) :
    QWireSafe (is.foldl (qMaskFoldStep vecW ws) (b, initW)).1 ∧
    b.nextWire ≤ (is.foldl (qMaskFoldStep vecW ws) (b, initW)).1.nextWire ∧
    (is.foldl (qMaskFoldStep vecW ws) (b, initW)).2 <
      (is.foldl (qMaskFoldStep vecW ws) (b, initW)).1.nextWire := by
  induction is generalizing b initW with
  | nil => exact ⟨hb, le_rfl, hi⟩
  | cons i is ih =>
    simp only [List.foldl_cons, qMaskFoldStep]
    have r1 := qBuildLtVecBE_wireSafe b vecW (qBuildConstVecBE vecW.length (i + 1)) hb hv
      (qBuildConstVecBE_mem_lt _ _ _ hb.1)
    have hws := getD_lt_of_mem_lt ws i _ (by have := r1.1.1; omega)
      (qWireSafe_mono_mem hw r1.2.1)
    have r2 := qBuildGateMask_wireSafe _ (ws.getD i 0) (ws.getD i 0) 3 r1.1 hws hws
    have r3 := qBuildGateMask_wireSafe _ _ _ 3 r2.1
      (lt_of_lt_of_le r1.2.2 r2.2.1) (lt_of_lt_of_le r1.2.2 r2.2.1)
    have r4 := qBuildGateMask_wireSafe _ _ _ 14 r3.1
      r3.2.2 (lt_of_lt_of_le r2.2.2 r3.2.1)
    have h14 : b.nextWire ≤ _ := le_trans r1.2.1 (le_trans r2.2.1 (le_trans r3.2.1 r4.2.1))
    have r5 := qBuildGateMask_wireSafe _ initW _ 8 r4.1 (lt_of_lt_of_le hi h14) r4.2.2
    have h15 : b.nextWire ≤ _ := le_trans h14 r5.2.1
    have hsub := ih _ _ r5.1 r5.2.2 (qWireSafe_mono_mem hv h15) (qWireSafe_mono_mem hw h15)
    exact ⟨hsub.1, le_trans h15 hsub.2.1, hsub.2.2⟩

theorem qEntFold_wireSafe (entOff jobSlice : List ℕ) (js : List ℕ) (b : QCircuitBuilder)
    (hb : QWireSafe b) (he : ∀ w ∈ entOff, w < b.nextWire)
    (hj : ∀ w ∈ jobSlice, w < b.nextWire) :
    let r := js.foldl (qEntStep entOff jobSlice) (b, [])
    QWireSafe r.1 ∧ b.nextWire ≤ r.1.nextWire ∧ ∀ w ∈ r.2, w < r.1.nextWire := by
  have hp : ∀ (zs : List ℕ) (b0 : QCircuitBuilder) (acc : List ℕ),
      QWireSafe b0 → (∀ w ∈ entOff, w < b0.nextWire) → (∀ w ∈ jobSlice, w < b0.nextWire) →
      (∀ w ∈ acc, w < b0.nextWire) →
      let r := zs.foldl (qEntStep entOff jobSlice) (b0, acc)
      QWireSafe r.1 ∧ b0.nextWire ≤ r.1.nextWire ∧ ∀ w ∈ r.2, w < r.1.nextWire := by
    intro zs
    induction zs with
    | nil => intro b0 acc hb0 _ _ ha; exact ⟨hb0, le_rfl, ha⟩
    | cons j zs ih =>
      intro b0 acc hb0 he0 hj0 ha
      simp only [List.foldl_cons, qEntStep]
      have r1 := qBuildAddConstBE_wireSafe b0 entOff j hb0 he0
      have r2 := qBuildSelectFromArray_wireSafe _ _ jobSlice r1.1 r1.2.2
        (qWireSafe_mono_mem hj0 r1.2.1)
      have h12 : b0.nextWire ≤ _ := le_trans r1.2.1 r2.2.1
      have hsub := ih _ (acc ++ [_]) r2.1 (qWireSafe_mono_mem he0 h12)
        (qWireSafe_mono_mem hj0 h12)
        (fun w hw => by
          rcases List.mem_append.mp hw with hw | hw
          · exact lt_of_lt_of_le (ha w hw) h12
          · simp only [List.mem_singleton] at hw; subst hw; exact r2.2.2)
      exact ⟨hsub.1, le_trans h12 hsub.2.1, hsub.2.2⟩
  exact hp js b [] hb he hj (fun _ h => by cases h)

theorem qWtFold_wireSafe (uKH uWt vWt : List ℕ) (ww0 ww1 : ℕ) (cs : List ℕ)
    (b : QCircuitBuilder) (initW : ℕ) (hb : QWireSafe b) (hi : initW < b.nextWire)
    (huK : ∀ w ∈ uKH, w < b.nextWire) (huW : ∀ w ∈ uWt, w < b.nextWire)
    (hvW : ∀ w ∈ vWt, w < b.nextWire) (h0 : ww0 < b.nextWire) (h1 : ww1 < b.nextWire) :
    let r := cs.foldl (qWtStep uKH uWt vWt ww0 ww1) (b, initW)
    QWireSafe r.1 ∧ b.nextWire ≤ r.1.nextWire ∧ r.2 < r.1.nextWire := by
  induction cs generalizing b initW with
  | nil => exact ⟨hb, le_rfl, hi⟩
  | cons c cs ih =>
    simp only [List.foldl_cons, qWtStep]
    have r1 := qBuildEqConstBE_wireSafe b uKH c hb huK
    have r2 := qBuildMux_wireSafe _ _ ww0 (uWt.getD (2 * c) 0) r1.1 r1.2.2
      (lt_of_lt_of_le h0 r1.2.1)
      (getD_lt_of_mem_lt uWt _ _ (by have := r1.1.1; omega) (qWireSafe_mono_mem huW r1.2.1))
    have h12 : b.nextWire ≤ _ := le_trans r1.2.1 r2.2.1
    have r3 := qBuildMux_wireSafe _ _ ww1 (uWt.getD (2 * c + 1) 0) r2.1
      (lt_of_lt_of_le r1.2.2 r2.2.1) (lt_of_lt_of_le h1 h12)
      (getD_lt_of_mem_lt uWt _ _ (by have := r2.1.1; omega) (qWireSafe_mono_mem huW h12))
    have h13 : b.nextWire ≤ _ := le_trans h12 r3.2.1
    have r4 := qBuildGateMask_wireSafe _ (vWt.getD (2 * c) 0) _ 9 r3.1
      (getD_lt_of_mem_lt vWt _ _ (by have := r3.1.1; omega) (qWireSafe_mono_mem hvW h13))
      (lt_of_lt_of_le r2.2.2 r3.2.1)
    have h14 : b.nextWire ≤ _ := le_trans h13 r4.2.1
    have r5 := qBuildGateMask_wireSafe _ (vWt.getD (2 * c + 1) 0) _ 9 r4.1
      (getD_lt_of_mem_lt vWt _ _ (by have := r4.1.1; omega) (qWireSafe_mono_mem hvW h14))
      (lt_of_lt_of_le r3.2.2 r4.2.1)
    have r6 := qBuildGateMask_wireSafe _ _ _ 8 r5.1
      (lt_of_lt_of_le r4.2.2 r5.2.1) r5.2.2
    have h16' : b.nextWire ≤ (qBuildGateMask (qBuildGateMask (qBuildGateMask
        (qBuildMux (qBuildMux (qBuildEqConstBE b uKH c).1 _ ww0 _).1 _ ww1 _).1
        _ _ 9).1 _ _ 9).1 _ _ 8).1.nextWire :=
      le_trans h13 (le_trans r4.2.1 (le_trans r5.2.1 r6.2.1))
    have r7 := qBuildGateMask_wireSafe _ initW _ 8 r6.1 (lt_of_lt_of_le hi h16') r6.2.2
    have h17 : b.nextWire ≤ _ := le_trans h16' r7.2.1
    have hsub := ih _ _ r7.1 r7.2.2 (qWireSafe_mono_mem huK h17) (qWireSafe_mono_mem huW h17)
      (qWireSafe_mono_mem hvW h17) (lt_of_lt_of_le h0 h17) (lt_of_lt_of_le h1 h17)
    exact ⟨hsub.1, le_trans h17 hsub.2.1, hsub.2.2⟩

theorem qStepHeadCore_wireSafe (b : QCircuitBuilder) (posW maxW nextW zeroW oneW : List ℕ)
    (m0 m1 : ℕ) (hb : QWireSafe b) (hp : ∀ w ∈ posW, w < b.nextWire)
    (hm : ∀ w ∈ maxW, w < b.nextWire) (hn : ∀ w ∈ nextW, w < b.nextWire)
    (hz : ∀ w ∈ zeroW, w < b.nextWire) (ho : ∀ w ∈ oneW, w < b.nextWire)
    (hm0 : m0 < b.nextWire) (hm1 : m1 < b.nextWire) :
    QWireSafe (qStepHeadCore b posW maxW nextW zeroW oneW m0 m1).1 ∧
    b.nextWire ≤ (qStepHeadCore b posW maxW nextW zeroW oneW m0 m1).1.nextWire ∧
    (qStepHeadCore b posW maxW nextW zeroW oneW m0 m1).2 <
      (qStepHeadCore b posW maxW nextW zeroW oneW m0 m1).1.nextWire := by
  dsimp only [qStepHeadCore]
  have r1 := qBuildGateMask_wireSafe b m0 m0 3 hb hm0 hm0
  have r2 := qBuildGateMask_wireSafe _ m1 m1 3 r1.1
    (lt_of_lt_of_le hm1 r1.2.1) (lt_of_lt_of_le hm1 r1.2.1)
  have h12 : b.nextWire ≤ _ := le_trans r1.2.1 r2.2.1
  have r3 := qBuildGateMask_wireSafe _ _ _ 8 r2.1
    (lt_of_lt_of_le r1.2.2 r2.2.1) r2.2.2
  have r4 := qBuildGateMask_wireSafe _ _ m1 8 r3.1
    (lt_of_lt_of_le r1.2.2 (le_trans r2.2.1 r3.2.1)) (lt_of_lt_of_le hm1 (le_trans h12 r3.2.1))
  have r5 := qBuildGateMask_wireSafe _ m0 _ 8 r4.1
    (lt_of_lt_of_le hm0 (le_trans h12 (le_trans r3.2.1 r4.2.1)))
    (lt_of_lt_of_le r2.2.2 (le_trans r3.2.1 r4.2.1))
  have h15 : b.nextWire ≤ _ := le_trans h12 (le_trans r3.2.1 (le_trans r4.2.1 r5.2.1))
  have r6 := qBuildLtVecBE_wireSafe _ zeroW posW r5.1
    (qWireSafe_mono_mem hz h15) (qWireSafe_mono_mem hp h15)
  have h16 : b.nextWire ≤ _ := le_trans h15 r6.2.1
  have r7 := qBuildLtVecBE_wireSafe _ posW maxW r6.1
    (qWireSafe_mono_mem hp h16) (qWireSafe_mono_mem hm h16)
  have h17 : b.nextWire ≤ _ := le_trans h16 r7.2.1
  have r8 := qBuildSubVecBE_wireSafe _ posW oneW r7.1
    (qWireSafe_mono_mem hp h17) (qWireSafe_mono_mem ho h17)
  have h18 : b.nextWire ≤ _ := le_trans h17 r8.2.1
  have r9 := qAddVecCInBE_wireSafe _ posW oneW 0 r8.1 (by have := r8.1.1; omega)
    (qWireSafe_mono_mem hp h18) (qWireSafe_mono_mem ho h18)
  have h19 : b.nextWire ≤ _ := le_trans h18 r9.2.1
  have r10 := qBuildEqVec_wireSafe _ nextW _ r9.1
    (qWireSafe_mono_mem hn h19) (qWireSafe_mono_mem r8.2.2 r9.2.1)
  have h110 : b.nextWire ≤ _ := le_trans h19 r10.2.1
  have r11 := qBuildEqVec_wireSafe _ nextW posW r10.1
    (qWireSafe_mono_mem hn h110) (qWireSafe_mono_mem hp h110)
  have h111 : b.nextWire ≤ _ := le_trans h110 r11.2.1
  have r12 := qBuildEqVec_wireSafe _ nextW _ r11.1 (qWireSafe_mono_mem hn h111)
    (qWireSafe_mono_mem r9.2.2 (le_trans r10.2.1 r11.2.1))
  have h112 : b.nextWire ≤ _ := le_trans h111 r12.2.1
  have hr3 : _ < _ := lt_of_lt_of_le r3.2.2
    (le_trans r4.2.1 (le_trans r5.2.1 (le_trans r6.2.1 (le_trans r7.2.1
      (le_trans r8.2.1 (le_trans r9.2.1 (le_trans r10.2.1 (le_trans r11.2.1 r12.2.1))))))))
  have hr6 : _ < _ := lt_of_lt_of_le r6.2.2
    (le_trans r7.2.1 (le_trans r8.2.1 (le_trans r9.2.1 (le_trans r10.2.1
      (le_trans r11.2.1 r12.2.1)))))
  have hr10 : _ < _ := lt_of_lt_of_le r10.2.2 (le_trans r11.2.1 r12.2.1)
  have r13 := qBuildAnd3_wireSafe _ _ _ _ r12.1 hr3 hr6 hr10
  have r14 := qBuildGateMask_wireSafe _ _ _ 8 r13.1
    (lt_of_lt_of_le r4.2.2 (le_trans r5.2.1 (le_trans r6.2.1 (le_trans r7.2.1 (le_trans r8.2.1
      (le_trans r9.2.1 (le_trans r10.2.1 (le_trans r11.2.1 (le_trans r12.2.1 r13.2.1)))))))))
    (lt_of_lt_of_le r11.2.2 (le_trans r12.2.1 r13.2.1))
  have r15 := qBuildAnd3_wireSafe _ _ _ _ r14.1
    (lt_of_lt_of_le r5.2.2 (le_trans r6.2.1 (le_trans r7.2.1 (le_trans r8.2.1 (le_trans r9.2.1
      (le_trans r10.2.1 (le_trans r11.2.1 (le_trans r12.2.1
        (le_trans r13.2.1 r14.2.1)))))))))
    (lt_of_lt_of_le r7.2.2 (le_trans r8.2.1 (le_trans r9.2.1 (le_trans r10.2.1
      (le_trans r11.2.1 (le_trans r12.2.1 (le_trans r13.2.1 r14.2.1)))))))
    (lt_of_lt_of_le r12.2.2 (le_trans r13.2.1 r14.2.1))
  have r16 := qBuildGateMask_wireSafe _ _ _ 14 r15.1
    (lt_of_lt_of_le r13.2.2 (le_trans r14.2.1 r15.2.1)) (lt_of_lt_of_le r14.2.2 r15.2.1)
  have r17 := qBuildGateMask_wireSafe _ _ _ 14 r16.1
    r16.2.2 (lt_of_lt_of_le r15.2.2 r16.2.1)
  exact ⟨r17.1, le_trans h112 (le_trans r13.2.1 (le_trans r14.2.1
    (le_trans r15.2.1 (le_trans r16.2.1 r17.2.1)))), r17.2.2⟩

theorem qTapeSymCore_wireSafe (b : QCircuitBuilder) (posW maxW oneW hdrW tapeSlice : List ℕ)
    (useHdr : Bool) (hb : QWireSafe b) (hp : ∀ w ∈ posW, w < b.nextWire)
    (hm : ∀ w ∈ maxW, w < b.nextWire) (ho : ∀ w ∈ oneW, w < b.nextWire)
    (hh : ∀ w ∈ hdrW, w < b.nextWire) (ht : ∀ w ∈ tapeSlice, w < b.nextWire) :
    let r := qTapeSymCore b posW maxW oneW hdrW tapeSlice useHdr
    QWireSafe r.1 ∧ b.nextWire ≤ r.1.nextWire ∧ r.2.1 < r.1.nextWire ∧ r.2.2 < r.1.nextWire := by
  dsimp only [qTapeSymCore]
  let p1 := qBuildEqConstBE b posW 0
  have r1 := qBuildEqConstBE_wireSafe b posW 0 hb hp
  let p2 := qBuildGateMask p1.1 p1.2 p1.2 3
  have r2 := qBuildGateMask_wireSafe p1.1 p1.2 p1.2 3 r1.1 r1.2.2 r1.2.2
  have h12 : b.nextWire ≤ p2.1.nextWire := le_trans r1.2.1 r2.2.1
  let p3 := qBuildLtVecBE p2.1 posW maxW
  have r3 := qBuildLtVecBE_wireSafe p2.1 posW maxW r2.1
    (qWireSafe_mono_mem hp h12) (qWireSafe_mono_mem hm h12)
  have h13 : b.nextWire ≤ p3.1.nextWire := le_trans h12 r3.2.1
  let p4 := qBuildEqVec p3.1 posW maxW
  have r4 := qBuildEqVec_wireSafe p3.1 posW maxW r3.1
    (qWireSafe_mono_mem hp h13) (qWireSafe_mono_mem hm h13)
  have h14 : b.nextWire ≤ p4.1.nextWire := le_trans h13 r4.2.1
  let p5 := qBuildGateMask p4.1 p3.2 p4.2 14
  have r5 := qBuildGateMask_wireSafe p4.1 p3.2 p4.2 14 r4.1 (lt_of_lt_of_le r3.2.2 r4.2.1) r4.2.2
  have h25 : p2.1.nextWire ≤ p5.1.nextWire := le_trans r3.2.1 (le_trans r4.2.1 r5.2.1)
  let p6 := qBuildGateMask p5.1 p2.2 p5.2 8
  have r6 := qBuildGateMask_wireSafe p5.1 p2.2 p5.2 8 r5.1 (lt_of_lt_of_le r2.2.2 h25) r5.2.2
  have h16 : b.nextWire ≤ p6.1.nextWire := le_trans h14 (le_trans r5.2.1 r6.2.1)
  let p7 := qBuildSubVecBE p6.1 posW oneW
  have r7 := qBuildSubVecBE_wireSafe p6.1 posW oneW r6.1
    (qWireSafe_mono_mem hp h16) (qWireSafe_mono_mem ho h16)
  have h17 : b.nextWire ≤ p7.1.nextWire := le_trans h16 r7.2.1
  let p8 := if useHdr then qAddVecCInBE p7.1 hdrW p7.2 0 else p7
  have r8 : QWireSafe p8.1 ∧ p7.1.nextWire ≤ p8.1.nextWire ∧ ∀ w ∈ p8.2, w < p8.1.nextWire := by
    dsimp only [p8]; cases useHdr
    · exact ⟨r7.1, le_rfl, r7.2.2⟩
    · exact qAddVecCInBE_wireSafe p7.1 hdrW p7.2 0 r7.1
        (lt_of_lt_of_le (by have := hb.1; omega) h17)
        (qWireSafe_mono_mem hh h17) r7.2.2
  have h18 : b.nextWire ≤ p8.1.nextWire := le_trans h17 r8.2.1
  let p9 := qBuildSelectFromArray p8.1 p8.2 tapeSlice
  have r9 := qBuildSelectFromArray_wireSafe p8.1 p8.2 tapeSlice r8.1 r8.2.2
    (qWireSafe_mono_mem ht h18)
  have h19 : b.nextWire ≤ p9.1.nextWire := le_trans h18 r9.2.1
  let p10 := qBuildGateMask p9.1 p9.2 p9.2 3
  have r10 := qBuildGateMask_wireSafe p9.1 p9.2 p9.2 3 r9.1 r9.2.2 r9.2.2
  have h610 : p6.1.nextWire ≤ p10.1.nextWire :=
    le_trans r7.2.1 (le_trans r8.2.1 (le_trans r9.2.1 r10.2.1))
  let p11 := qBuildGateMask p10.1 p5.2 p5.2 3
  have r11 := qBuildGateMask_wireSafe p10.1 p5.2 p5.2 3 r10.1
    (lt_of_lt_of_le r5.2.2 (le_trans r6.2.1 h610)) (lt_of_lt_of_le r5.2.2 (le_trans r6.2.1 h610))
  let p12 := qBuildGateMask p11.1 p6.2 p9.2 8
  have r12 := qBuildGateMask_wireSafe p11.1 p6.2 p9.2 8 r11.1
    (lt_of_lt_of_le r6.2.2 (le_trans h610 r11.2.1))
    (lt_of_lt_of_le r9.2.2 (le_trans r10.2.1 r11.2.1))
  let p13 := qBuildGateMask p12.1 p6.2 p10.2 8
  have r13 := qBuildGateMask_wireSafe p12.1 p6.2 p10.2 8 r12.1
    (lt_of_lt_of_le r6.2.2 (le_trans h610 (le_trans r11.2.1 r12.2.1)))
    (lt_of_lt_of_le r10.2.2 (le_trans r11.2.1 r12.2.1))
  let p14 := qBuildGateMask p13.1 p11.2 p12.2 14
  have r14 := qBuildGateMask_wireSafe p13.1 p11.2 p12.2 14 r13.1
    (lt_of_lt_of_le r11.2.2 (le_trans r12.2.1 r13.2.1)) (lt_of_lt_of_le r12.2.2 r13.2.1)
  have r15 := qBuildGateMask_wireSafe p14.1 p11.2 p13.2 14 r14.1
    (lt_of_lt_of_le r11.2.2 (le_trans r12.2.1 (le_trans r13.2.1 r14.2.1)))
    (lt_of_lt_of_le r13.2.2 r14.2.1)
  exact ⟨r15.1, le_trans h19 (le_trans r10.2.1 (le_trans r11.2.1
    (le_trans r12.2.1 (le_trans r13.2.1 (le_trans r14.2.1 r15.2.1))))),
    lt_of_lt_of_le r14.2.2 r15.2.1, r15.2.2⟩
private theorem mem_initW_lt (n top w : ℕ) (hnt : 2 + n ≤ top)
    (hw : w ∈ (List.range n).map (2 + ·)) : w < top := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
  rw [List.mem_range] at hi; omega
private theorem mem_pad_lt (m top : ℕ) (xs : List ℕ) (ht : 0 < top)
    (hxs : ∀ w ∈ xs, w < top) : ∀ w ∈ List.replicate m 0 ++ xs, w < top := by
  intro w hw
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hw; exact ht
  · exact hxs w hw
section QBuildWireSafe
attribute [local irreducible] qBuildGate qBuildGateMask qBuildMux qFoldListPure
  qBuildEqVec qBuildEqConstBE qBuildLtVecBE qAddVecCInBE qBuildAddConstBE
  qBuildSubVecBE qBuildMulConstBE qBuildSelectFromArray qBuildAnd3
  qMaskFoldStep qEntStep qWtStep qStepHeadCore qTapeSymCore qBuildConstVecBE

theorem qbP2Pure_wireSafe (k : ℕ) :
    let p2 := qbP2Pure k
    QWireSafe p2.1 ∧ 2 + tsLHalf k ≤ p2.1.nextWire ∧
    p2.2.1 < p2.1.nextWire ∧ p2.2.2.1 < p2.1.nextWire ∧ p2.2.2.2.1 < p2.1.nextWire ∧
    p2.2.2.2.2.1 < p2.1.nextWire ∧
    (∀ w ∈ p2.2.2.2.2.2.1, w < p2.1.nextWire) ∧
    (∀ w ∈ p2.2.2.2.2.2.2, w < p2.1.nextWire) := by
  dsimp (config := { zeta := false }) only [qbP2Pure]
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
  let initW := (List.range lHalf).map (2 + ·)
  have hCfgEq : cfgBits = tsCfgBits k := by dsimp only [cfgBits, tsCfgBits, tsLQ, lQ]; omega
  have hLH_eq : lHalf = tsLHalf k := by dsimp only [lHalf, tsLHalf]; rw [hCfgEq]
  have hb0 : QWireSafe ⟨2 + lHalf, []⟩ := ⟨Nat.le_add_right 2 lHalf, fun g hg => by cases hg⟩
  have hiW : ∀ w ∈ initW, w < 2 + lHalf := fun w hw => mem_initW_lt lHalf (2 + lHalf) w le_rfl hw
  have hSlice : ∀ a len (m : ℕ), (∀ w ∈ ((initW.drop a).take len), w < 2 + lHalf) :=
    fun a len _ w hw => hiW w (List.mem_of_mem_drop (List.mem_of_mem_take hw))
  have hPad : ∀ {b : QCircuitBuilder} {xs : List ℕ},
      QWireSafe b → (∀ w ∈ xs, w < b.nextWire) →
      ∀ w ∈ List.replicate (bw - xs.length) 0 ++ xs, w < b.nextWire :=
    fun {b} {xs} hb hxs => mem_pad_lt _ _ xs (by have := hb.1; omega) hxs
  have hk2 : (if k < 2 then 0 else 1) < 2 := by split_ifs <;> omega
  have r2 := qBuildLtVecBE_wireSafe ⟨2 + lHalf, []⟩ _ _ hb0
    (qBuildConstVecBE_mem_lt bw 0 _ hb0.1) (hPad hb0 (hSlice 0 lQ 0))
  have h02 : 2 + lHalf ≤ _ := r2.2.1
  have r3 := qBuildLtVecBE_wireSafe _ _ _ r2.1
    (hPad r2.1 (qWireSafe_mono_mem (hSlice 0 lQ 0) h02))
    (qBuildConstVecBE_mem_lt bw (k + 1) _ r2.1.1)
  have h03 : 2 + lHalf ≤ _ := le_trans h02 r3.2.1
  have r4 := qBuildLtVecBE_wireSafe _ _ _ r3.1
    (hPad r3.1 (qWireSafe_mono_mem (hSlice lQ lQ 0) h03))
    (qBuildConstVecBE_mem_lt bw (k + 1) _ r3.1.1)
  have h04 : 2 + lHalf ≤ _ := le_trans h03 r4.2.1
  have r5 := qBuildLtVecBE_wireSafe _ _ _ r4.1
    (hPad r4.1 (qWireSafe_mono_mem (hSlice (2 * lQ) lQ 0) h04))
    (qBuildConstVecBE_mem_lt bw (k + 1) _ r4.1.1)
  have h05 : 2 + lHalf ≤ _ := le_trans h04 r5.2.1
  have r6 := qBuildMulConstBE_wireSafe _ _ (48 * (8 + lQ)) r5.1
    (hPad r5.1 (qWireSafe_mono_mem (hSlice 0 lQ 0) h05))
  have h06 : 2 + lHalf ≤ _ := le_trans h05 r6.2.1
  have r7 := qBuildAddConstBE_wireSafe _ _ (3 * lQ) r6.1 r6.2.2
  have h07 : 2 + lHalf ≤ _ := le_trans h06 r7.2.1
  have r8 := qAddVecCInBE_wireSafe _ _ _ 0 r7.1 (by have := r7.1.1; omega) r7.2.2
    (hPad r7.1 (qWireSafe_mono_mem (hSlice lQ lQ 0) h07))
  have h08 : 2 + lHalf ≤ _ := le_trans h07 r8.2.1
  have r9 := qBuildLtVecBE_wireSafe _ _ _ r8.1 r8.2.2
    (qBuildConstVecBE_mem_lt bw (k + 1) _ r8.1.1)
  have h09 : 2 + lHalf ≤ _ := le_trans h08 r9.2.1
  have r10 := qMaskFold_wireSafe _ _ (List.range k) _ 1 r9.1 (by have := r9.1.1; omega)
    (qWireSafe_mono_mem r8.2.2 r9.2.1) (qWireSafe_mono_mem (hSlice 0 k 0) h09)
  have h010 : 2 + lHalf ≤ _ := le_trans h09 r10.2.1
  have r11 := qMaskFold_wireSafe _ _ (List.range k) _ 1 r10.1 (by have := r10.1.1; omega)
    (qWireSafe_mono_mem (hPad r4.1 (qWireSafe_mono_mem (hSlice (2 * lQ) lQ 0) h04))
      (le_trans r5.2.1 (le_trans r6.2.1 (le_trans r7.2.1
        (le_trans r8.2.1 (le_trans r9.2.1 r10.2.1))))))
    (qWireSafe_mono_mem (hSlice k k 0) h010)
  have h011 : 2 + lHalf ≤ _ := le_trans h010 r11.2.1
  have hrW : ∀ {b0 : QCircuitBuilder} {w m : ℕ}, 2 + lHalf ≤ b0.nextWire →
      m ≤ b0.nextWire → w < m → w < b0.nextWire := fun _ hm hw => lt_of_lt_of_le hw hm
  have r12 := qFoldListPure_wireSafe _
    [if k < 2 then 0 else 1, _, _, _, _, _, _, _] 8 1 r11.1 (by have := r11.1.1; omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have := r11.1.1; omega
    · exact lt_of_lt_of_le r2.2.2 (le_trans r3.2.1 (le_trans r4.2.1 (le_trans r5.2.1
        (le_trans r6.2.1 (le_trans r7.2.1 (le_trans r8.2.1 (le_trans r9.2.1
        (le_trans r10.2.1 r11.2.1))))))))
    · exact lt_of_lt_of_le r3.2.2 (le_trans r4.2.1 (le_trans r5.2.1 (le_trans r6.2.1
        (le_trans r7.2.1 (le_trans r8.2.1 (le_trans r9.2.1 (le_trans r10.2.1 r11.2.1)))))))
    · exact lt_of_lt_of_le r4.2.2 (le_trans r5.2.1 (le_trans r6.2.1 (le_trans r7.2.1
        (le_trans r8.2.1 (le_trans r9.2.1 (le_trans r10.2.1 r11.2.1))))))
    · exact lt_of_lt_of_le r5.2.2 (le_trans r6.2.1 (le_trans r7.2.1 (le_trans r8.2.1
        (le_trans r9.2.1 (le_trans r10.2.1 r11.2.1)))))
    · exact lt_of_lt_of_le r9.2.2 (le_trans r10.2.1 r11.2.1)
    · exact lt_of_lt_of_le r10.2.2 r11.2.1
    · exact r11.2.2)
  have h012 : 2 + lHalf ≤ _ := le_trans h011 r12.2.1
  have r13 := qBuildEqVec_wireSafe _ ((initW.drop (2 * k + cfgBits)).take cfgBits)
    ([1] ++ List.replicate (cfgBits - 1) 0) r12.1 (qWireSafe_mono_mem (hSlice _ _ 0) h012)
    (fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · simp only [List.mem_singleton] at hw; subst hw; have := r12.1.1; omega
      · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hw; have := r12.1.1; omega)
  have h013 : 2 + lHalf ≤ _ := le_trans h012 r13.2.1
  have r14 := qBuildEqVec_wireSafe _ ((initW.drop (2 * k + 1)).take lQ) ((initW.drop 0).take lQ)
    r13.1 (qWireSafe_mono_mem (hSlice _ _ 0) h013) (qWireSafe_mono_mem (hSlice _ _ 0) h013)
  have h014 : 2 + lHalf ≤ _ := le_trans h013 r14.2.1
  have huClk0 : ((initW.drop (2 * k + (1 + 4 * lQ + 2 * (k + 1)))).take (k + 1)).getD 0 0 <
      _ := getD_lt_of_mem_lt _ 0 _ (by have := r14.1.1; omega)
    (qWireSafe_mono_mem (hSlice _ _ 0) h014)
  have r14a := qBuildGateMask_wireSafe _ _ _ 3 r14.1 huClk0 huClk0
  have h014a : 2 + lHalf ≤ _ := le_trans h014 r14a.2.1
  have r14b := qBuildEqConstBE_wireSafe _
    (((initW.drop (2 * k + (1 + 4 * lQ + 2 * (k + 1)))).take (k + 1)).drop 1) 0 r14a.1
    (fun w hw => qWireSafe_mono_mem (hSlice _ _ 0) h014a w (List.mem_of_mem_drop hw))
  have r14c := qBuildGateMask_wireSafe _ _ _ 14 r14b.1
    (lt_of_lt_of_le r14a.2.2 r14b.2.1) r14b.2.2
  have r14d := qBuildGateMask_wireSafe _ _ _ 8 r14c.1
    (lt_of_lt_of_le r14.2.2 (le_trans r14a.2.1 (le_trans r14b.2.1 r14c.2.1))) r14c.2.2
  have h014d : 2 + lHalf ≤ _ :=
    le_trans h014a (le_trans r14b.2.1 (le_trans r14c.2.1 r14d.2.1))
  have huH := getD_lt_of_mem_lt initW (2 * k) _ (by have := r14d.1.1; omega)
    (qWireSafe_mono_mem hiW h014d)
  have r15 := qBuildGateMask_wireSafe _ _ _ 14 r14d.1 huH r14d.2.2
  have r16 := qBuildGateMask_wireSafe _ _ _ 8 r15.1 r15.2.2
    (lt_of_lt_of_le r13.2.2 (le_trans r14.2.1 (le_trans r14a.2.1 (le_trans r14b.2.1
      (le_trans r14c.2.1 (le_trans r14d.2.1 r15.2.1))))))
  have h016 : 2 + lHalf ≤ _ := le_trans h014d (le_trans r15.2.1 r16.2.1)
  have r17 := qBuildLtVecBE_wireSafe _ _ _ r16.1
    (hPad r16.1 (qWireSafe_mono_mem (hSlice (2 * k + 1) lQ 0) h016))
    (hPad r16.1 (qWireSafe_mono_mem (hSlice 0 lQ 0) h016))
  have h017 : 2 + lHalf ≤ _ := le_trans h016 r17.2.1
  have r18 := qBuildGateMask_wireSafe _ _ _ 3 r17.1
    (getD_lt_of_mem_lt initW (2 * k) _ (by have := r17.1.1; omega)
      (qWireSafe_mono_mem hiW h017))
    (getD_lt_of_mem_lt initW (2 * k) _ (by have := r17.1.1; omega)
      (qWireSafe_mono_mem hiW h017))
  have h018 : 2 + lHalf ≤ _ := le_trans h017 r18.2.1
  have r19 := qBuildGateMask_wireSafe _ _ _ 3 r18.1
    (getD_lt_of_mem_lt initW (2 * k + cfgBits) _ (by have := r18.1.1; omega)
      (qWireSafe_mono_mem hiW h018))
    (getD_lt_of_mem_lt initW (2 * k + cfgBits) _ (by have := r18.1.1; omega)
      (qWireSafe_mono_mem hiW h018))
  have r20 := qFoldListPure_wireSafe _ [_, _, _] 8 1 r19.1
    (by have := r19.1.1; omega) (by
      intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact lt_of_lt_of_le r18.2.2 r19.2.1
      · exact r19.2.2
      · exact lt_of_lt_of_le r17.2.2 (le_trans r18.2.1 r19.2.1))
  have h020 : 2 + lHalf ≤ _ := le_trans h018 (le_trans r19.2.1 r20.2.1)
  have hdrWF := lt_of_lt_of_le r12.2.2 (le_trans r13.2.1 (le_trans r14.2.1
    (le_trans r14a.2.1 (le_trans r14b.2.1 (le_trans r14c.2.1 (le_trans r14d.2.1
      (le_trans r15.2.1 (le_trans r16.2.1 (le_trans r17.2.1 (le_trans r18.2.1
        (le_trans r19.2.1 r20.2.1)))))))))))
  have accWF := lt_of_lt_of_le r16.2.2 (le_trans r17.2.1 (le_trans r18.2.1
    (le_trans r19.2.1 r20.2.1)))
  have nuWF := lt_of_lt_of_le r14a.2.2 (le_trans r14b.2.1 (le_trans r14c.2.1
    (le_trans r14d.2.1 (le_trans r15.2.1 (le_trans r16.2.1 (le_trans r17.2.1 (le_trans r18.2.1
      (le_trans r19.2.1 r20.2.1))))))))
  have hdrW_F :=
    qWireSafe_mono_mem r7.2.2 (le_trans r8.2.1 (le_trans r9.2.1 (le_trans r10.2.1 (le_trans r11.2.1
      (le_trans r12.2.1 (le_trans r13.2.1 (le_trans r14.2.1 (le_trans r14a.2.1
        (le_trans r14b.2.1 (le_trans r14c.2.1 (le_trans r14d.2.1 (le_trans r15.2.1
          (le_trans r16.2.1 (le_trans r17.2.1 (le_trans r18.2.1
            (le_trans r19.2.1 r20.2.1))))))))))))))))
  have uStW_F := hPad r20.1 (qWireSafe_mono_mem (hSlice (2 * k + 1) lQ 0) h020)
  rw [← hLH_eq]
  exact ⟨r20.1, h020, hdrWF, accWF, r20.2.2, nuWF, hdrW_F, uStW_F⟩
attribute [local irreducible] qbP2Pure

theorem qbP3Pure_wireSafe (k : ℕ) {b20 : QCircuitBuilder} {hdrW uStW : List ℕ}
    (hb : QWireSafe b20) (hle : 2 + tsLHalf k ≤ b20.nextWire)
    (hh : ∀ w ∈ hdrW, w < b20.nextWire) (hu : ∀ w ∈ uStW, w < b20.nextWire) :
    let p3 := qbP3Pure k b20 hdrW uStW
    QWireSafe p3.1 ∧ b20.nextWire ≤ p3.1.nextWire ∧ p3.2.1 < p3.1.nextWire ∧
    ∀ w ∈ p3.2.2, w < p3.1.nextWire := by
  dsimp (config := { zeta := false }) only [qbP3Pure]
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
  let initW := (List.range lHalf).map (2 + ·)
  have hCfgEq : cfgBits = tsCfgBits k := by dsimp only [cfgBits, tsCfgBits, tsLQ, lQ]; omega
  have hLH_eq : lHalf = tsLHalf k := by dsimp only [lHalf, tsLHalf]; rw [hCfgEq]
  have h2lh : 2 + lHalf ≤ b20.nextWire := by rw [hLH_eq]; exact hle
  have hiW : ∀ w ∈ initW, w < b20.nextWire :=
    qWireSafe_mono_mem (fun w hw => mem_initW_lt lHalf (2 + lHalf) w le_rfl hw) h2lh
  have hSlice : ∀ a len, ∀ w ∈ (initW.drop a).take len, w < b20.nextWire :=
    fun a len w hw => hiW w (List.mem_of_mem_drop (List.mem_of_mem_take hw))
  have hPad : ∀ {b : QCircuitBuilder} {xs : List ℕ},
      QWireSafe b → (∀ w ∈ xs, w < b.nextWire) →
      ∀ w ∈ List.replicate (bw - xs.length) 0 ++ xs, w < b.nextWire :=
    fun {b} {xs} hqb hxs => mem_pad_lt _ _ xs (by have := hqb.1; omega) hxs
  have hPad2 : ∀ {b : QCircuitBuilder} {x1 x2 : ℕ},
      QWireSafe b → x1 < b.nextWire → x2 < b.nextWire →
      ∀ w ∈ List.replicate (bw - [x1, x2].length) 0 ++ [x1, x2], w < b.nextWire :=
    fun {b} {x1} {x2} hqb hx1 hx2 => hPad hqb (by
      intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> assumption)
  have r35 := qTapeSymCore_wireSafe b20 _ _ _ hdrW ((initW.drop 0).take k) true hb
    (hPad hb (hSlice (2 * k + 1 + lQ) lQ)) (hPad hb (hSlice lQ lQ))
    (qBuildConstVecBE_mem_lt bw 1 _ hb.1) hh (hSlice 0 k)
  have h35 : 2 + lHalf ≤ _ := le_trans h2lh r35.2.1
  have r49 := qTapeSymCore_wireSafe _ _ _ _ hdrW ((initW.drop k).take k) false r35.1
    (hPad r35.1 (qWireSafe_mono_mem (hSlice (2 * k + 1 + 2 * lQ) lQ) r35.2.1))
    (qBuildConstVecBE_mem_lt bw k _ r35.1.1) (qBuildConstVecBE_mem_lt bw 1 _ r35.1.1)
    (qWireSafe_mono_mem hh r35.2.1) (qWireSafe_mono_mem (hSlice k k) r35.2.1)
  have h49 : b20.nextWire ≤ _ := le_trans r35.2.1 r49.2.1
  have hWt : ∀ flag, flag ≤ 1 → ∀ w ∈ (List.range (k + 1)).map (fun c =>
      2 + 2 * k + 1 + 4 * lQ + (2 * c + flag)), w < 2 + lHalf := by
    intro flag hfl w hw
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hw
    rw [List.mem_range] at hc
    dsimp only [lHalf, cfgBits]; omega
  have r50 := qBuildSelectFromArray_wireSafe _ _ _ r49.1
    (hPad r49.1 (qWireSafe_mono_mem (hSlice (2 * k + 1 + 3 * lQ) lQ) h49))
    (qWireSafe_mono_mem (hWt 0 (by omega)) (le_trans h2lh h49))
  have h50 : b20.nextWire ≤ _ := le_trans h49 r50.2.1
  have r51 := qBuildSelectFromArray_wireSafe _ _ _ r50.1
    (hPad r50.1 (qWireSafe_mono_mem (hSlice (2 * k + 1 + 3 * lQ) lQ) h50))
    (qWireSafe_mono_mem (hWt 1 (by omega)) (le_trans h2lh h50))
  have r52 := qBuildGateMask_wireSafe _ _ _ 8 r51.1
    (lt_of_lt_of_le r50.2.2 r51.2.1) r51.2.2
  have r53 := qBuildGateMask_wireSafe _ _ _ 3 r52.1 r52.2.2 r52.2.2
  have h53 : b20.nextWire ≤ _ := le_trans h50 (le_trans r51.2.1 (le_trans r52.2.1 r53.2.1))
  have r54 := qBuildMulConstBE_wireSafe _ uStW 48 r53.1 (qWireSafe_mono_mem hu h53)
  have h54 : b20.nextWire ≤ _ := le_trans h53 r54.2.1
  have r55 := qBuildMulConstBE_wireSafe _ _ 12 r54.1
    (hPad2 r54.1 (lt_of_lt_of_le r35.2.2.1 (le_trans r49.2.1 (le_trans r50.2.1 (le_trans r51.2.1
      (le_trans r52.2.1 (le_trans r53.2.1 r54.2.1))))))
      (lt_of_lt_of_le r35.2.2.2 (le_trans r49.2.1 (le_trans r50.2.1 (le_trans r51.2.1
        (le_trans r52.2.1 (le_trans r53.2.1 r54.2.1)))))))
  have h55 : b20.nextWire ≤ _ := le_trans h54 r55.2.1
  have r56 := qBuildMulConstBE_wireSafe _ _ 3 r55.1
    (hPad2 r55.1 (lt_of_lt_of_le r49.2.2.1 (le_trans r50.2.1 (le_trans r51.2.1
      (le_trans r52.2.1 (le_trans r53.2.1 (le_trans r54.2.1 r55.2.1))))))
      (lt_of_lt_of_le r49.2.2.2 (le_trans r50.2.1 (le_trans r51.2.1 (le_trans r52.2.1
        (le_trans r53.2.1 (le_trans r54.2.1 r55.2.1)))))))
  have h56 : b20.nextWire ≤ _ := le_trans h55 r56.2.1
  have r57 := qAddVecCInBE_wireSafe _ _ _ 0 r56.1 (by have := r56.1.1; omega)
    (qWireSafe_mono_mem r54.2.2 (le_trans r55.2.1 r56.2.1))
    (qWireSafe_mono_mem r55.2.2 r56.2.1)
  have h57 : b20.nextWire ≤ _ := le_trans h56 r57.2.1
  have r58 := qAddVecCInBE_wireSafe _ _ _ 0 r57.1 (by have := r57.1.1; omega)
    r57.2.2 (qWireSafe_mono_mem r56.2.2 r57.2.1)
  have h58 : b20.nextWire ≤ _ := le_trans h57 r58.2.1
  have r59 := qAddVecCInBE_wireSafe _ _ _ 0 r58.1 (by have := r58.1.1; omega) r58.2.2
    (hPad2 r58.1 (lt_of_lt_of_le r50.2.2 (le_trans r51.2.1 (le_trans r52.2.1 (le_trans r53.2.1
      (le_trans r54.2.1 (le_trans r55.2.1 (le_trans r56.2.1 (le_trans r57.2.1 r58.2.1))))))))
      (lt_of_lt_of_le r51.2.2 (le_trans r52.2.1 (le_trans r53.2.1 (le_trans r54.2.1
        (le_trans r55.2.1 (le_trans r56.2.1 (le_trans r57.2.1 r58.2.1))))))))
  have r60 := qBuildMulConstBE_wireSafe _ _ (8 + lQ) r59.1 r59.2.2
  have r61 := qBuildAddConstBE_wireSafe _ _ (3 * lQ) r60.1 r60.2.2
  have hWk := lt_of_lt_of_le r53.2.2 (le_trans r54.2.1 (le_trans r55.2.1
    (le_trans r56.2.1 (le_trans r57.2.1 (le_trans r58.2.1 (le_trans r59.2.1
      (le_trans r60.2.1 r61.2.1)))))))
  exact ⟨r61.1, le_trans h58 (le_trans r59.2.1 (le_trans r60.2.1 r61.2.1)), hWk, r61.2.2⟩
attribute [local irreducible] qbP3Pure

theorem qbP4Pure_wireSafe (k : ℕ) {b61 : QCircuitBuilder}
    {hdrOk acceptStepOk canStep nuClk0 wkValid : ℕ} {entOff : List ℕ}
    (hb : QWireSafe b61) (hle : 2 + tsLHalf k ≤ b61.nextWire)
    (hh : hdrOk < b61.nextWire) (ha : acceptStepOk < b61.nextWire)
    (hc : canStep < b61.nextWire) (hn : nuClk0 < b61.nextWire) (hw : wkValid < b61.nextWire)
    (he : ∀ w ∈ entOff, w < b61.nextWire) :
    let p4 := qbP4Pure k b61 hdrOk acceptStepOk canStep nuClk0 wkValid entOff
    QWireSafe p4.1 ∧ b61.nextWire ≤ p4.1.nextWire ∧ p4.2 < p4.1.nextWire := by
  dsimp (config := { zeta := false }) only [qbP4Pure]
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
  let initW := (List.range lHalf).map (2 + ·)
  have hCfgEq : cfgBits = tsCfgBits k := by dsimp only [cfgBits, tsCfgBits, tsLQ, lQ]; omega
  have hLH_eq : lHalf = tsLHalf k := by dsimp only [lHalf, tsLHalf]; rw [hCfgEq]
  have h2lh : 2 + lHalf ≤ b61.nextWire := by rw [hLH_eq]; exact hle
  have hiW : ∀ w ∈ initW, w < b61.nextWire :=
    qWireSafe_mono_mem (fun w hw => mem_initW_lt lHalf (2 + lHalf) w le_rfl hw) h2lh
  have hSlice : ∀ a len, ∀ w ∈ (initW.drop a).take len, w < b61.nextWire :=
    fun a len w hw => hiW w (List.mem_of_mem_drop (List.mem_of_mem_take hw))
  have hPad : ∀ {b : QCircuitBuilder} {xs : List ℕ},
      QWireSafe b → (∀ w ∈ xs, w < b.nextWire) →
      ∀ w ∈ List.replicate (bw - xs.length) 0 ++ xs, w < b.nextWire :=
    fun {b} {xs} hqb hxs => mem_pad_lt _ _ xs (by have := hqb.1; omega) hxs
  have r62 := qEntFold_wireSafe entOff ((initW.drop 0).take k) (List.range (8 + lQ)) b61 hb he
    (hSlice 0 k)
  have h62 := r62.2.1
  have hbN : ∀ {b0 b1 : QCircuitBuilder}, b0.nextWire ≤ b1.nextWire →
      QWireSafe b0 → QWireSafe b1 → QWireSafe b1 := fun _ _ h => h
  have hE : ∀ i, (List.foldl (qEntStep entOff ((initW.drop 0).take k)) (b61, [])
      (List.range (8 + lQ))).2.getD i 0 <
      (List.foldl (qEntStep entOff ((initW.drop 0).take k)) (b61, [])
        (List.range (8 + lQ))).1.nextWire := fun i =>
    getD_lt_of_mem_lt _ i _ (by have := r62.1.1; omega) r62.2.2
  have nbSafe : ∀ {b0 : QCircuitBuilder} {x y : ℕ}, QWireSafe b0 → x < b0.nextWire →
      y < b0.nextWire →
      let r1 := qBuildGateMask b0 x y 8
      let r2 := qBuildGateMask r1.1 r1.2 r1.2 3
      QWireSafe r2.1 ∧ b0.nextWire ≤ r2.1.nextWire ∧ r2.2 < r2.1.nextWire := by
    intro b0 x y h0 hx hy
    have s1 := qBuildGateMask_wireSafe b0 x y 8 h0 hx hy
    have s2 := qBuildGateMask_wireSafe _ _ _ 3 s1.1 s1.2.2 s1.2.2
    exact ⟨s2.1, le_trans s1.2.1 s2.2.1, s2.2.2⟩
  have r63 := nbSafe r62.1 (hE 0) (hE 1)
  have h63 := le_trans h62 r63.2.1
  have r64 := nbSafe r63.1 (lt_of_lt_of_le (hE 2) r63.2.1) (lt_of_lt_of_le (hE 3) r63.2.1)
  have h64 := le_trans h63 r64.2.1
  have r65 := nbSafe r64.1
    (lt_of_lt_of_le (hE 4) (le_trans r63.2.1 r64.2.1))
    (lt_of_lt_of_le (hE 5) (le_trans r63.2.1 r64.2.1))
  have h65 := le_trans h64 r65.2.1
  have r66 := nbSafe r65.1
    (lt_of_lt_of_le (hE 6) (le_trans r63.2.1 (le_trans r64.2.1 r65.2.1)))
    (lt_of_lt_of_le (hE 7) (le_trans r63.2.1 (le_trans r64.2.1 r65.2.1)))
  have h66 := le_trans h65 r66.2.1
  have r67 := qBuildAddConstBE_wireSafe _ _ 2 r66.1
    (hPad r66.1 (qWireSafe_mono_mem (hSlice 0 lQ) h66))
  have h67 := le_trans h66 r67.2.1
  have hNs : ∀ w ∈ (r62.2.2 |> fun _ =>
      ((List.range (8 + lQ)).foldl (qEntStep entOff ((initW.drop 0).take k)) (b61, [])).2.drop 8
        |>.take lQ),
      w < _ := fun w hwm => lt_of_lt_of_le
    (r62.2.2 w (List.mem_of_mem_drop (List.mem_of_mem_take hwm)))
    (le_trans r63.2.1 (le_trans r64.2.1 (le_trans r65.2.1 (le_trans r66.2.1 r67.2.1))))
  have r68 := qBuildLtVecBE_wireSafe _ _ _ r67.1 (hPad r67.1 hNs) r67.2.2
  have h68 := le_trans h67 r68.2.1
  have r69 := qBuildEqVec_wireSafe _ _ _ r68.1
    (qWireSafe_mono_mem (hSlice (2 * k + cfgBits + 1) lQ) h68) (qWireSafe_mono_mem hNs r68.2.1)
  have h69 := le_trans h68 r69.2.1
  have r70 := qBuildAddConstBE_wireSafe _ _ 1 r69.1
    (hPad r69.1 (qWireSafe_mono_mem (hSlice lQ lQ) h69))
  have h70 := le_trans h69 r70.2.1
  have r71 := qStepHeadCore_wireSafe _ _ _ _ _ _ _ _ r70.1
    (hPad r70.1 (qWireSafe_mono_mem (hSlice (2 * k + 1 + lQ) lQ) h70))
    r70.2.2 (hPad r70.1 (qWireSafe_mono_mem (hSlice (2 * k + cfgBits + 1 + lQ) lQ) h70))
    (qBuildConstVecBE_mem_lt bw 0 _ r70.1.1) (qBuildConstVecBE_mem_lt bw 1 _ r70.1.1)
    (lt_of_lt_of_le (hE 2) (le_trans r63.2.1 (le_trans r64.2.1 (le_trans r65.2.1
      (le_trans r66.2.1 (le_trans r67.2.1 (le_trans r68.2.1 (le_trans r69.2.1 r70.2.1))))))))
    (lt_of_lt_of_le (hE 3) (le_trans r63.2.1 (le_trans r64.2.1 (le_trans r65.2.1
      (le_trans r66.2.1 (le_trans r67.2.1 (le_trans r68.2.1 (le_trans r69.2.1 r70.2.1))))))))
  have h71 := le_trans h70 r71.2.1
  have r72 := qStepHeadCore_wireSafe _ _ _ _ _ _ _ _ r71.1
    (hPad r71.1 (qWireSafe_mono_mem (hSlice (2 * k + 1 + 2 * lQ) lQ) h71))
    (qBuildConstVecBE_mem_lt bw (k + 1) _ r71.1.1)
    (hPad r71.1 (qWireSafe_mono_mem (hSlice (2 * k + cfgBits + 1 + 2 * lQ) lQ) h71))
    (qBuildConstVecBE_mem_lt bw 0 _ r71.1.1) (qBuildConstVecBE_mem_lt bw 1 _ r71.1.1)
    (lt_of_lt_of_le (hE 4) (le_trans r63.2.1 (le_trans r64.2.1 (le_trans r65.2.1
      (le_trans r66.2.1 (le_trans r67.2.1 (le_trans r68.2.1 (le_trans r69.2.1
        (le_trans r70.2.1 r71.2.1)))))))))
    (lt_of_lt_of_le (hE 5) (le_trans r63.2.1 (le_trans r64.2.1 (le_trans r65.2.1
      (le_trans r66.2.1 (le_trans r67.2.1 (le_trans r68.2.1 (le_trans r69.2.1
        (le_trans r70.2.1 r71.2.1)))))))))
  have h72 := le_trans h71 r72.2.1
  have r73 := qStepHeadCore_wireSafe _ _ _ _ _ _ _ _ r72.1
    (hPad r72.1 (qWireSafe_mono_mem (hSlice (2 * k + 1 + 3 * lQ) lQ) h72))
    (qBuildConstVecBE_mem_lt bw k _ r72.1.1)
    (hPad r72.1 (qWireSafe_mono_mem (hSlice (2 * k + cfgBits + 1 + 3 * lQ) lQ) h72))
    (qBuildConstVecBE_mem_lt bw 0 _ r72.1.1) (qBuildConstVecBE_mem_lt bw 1 _ r72.1.1)
    (lt_of_lt_of_le (hE 6) (le_trans r63.2.1 (le_trans r64.2.1 (le_trans r65.2.1
      (le_trans r66.2.1 (le_trans r67.2.1 (le_trans r68.2.1 (le_trans r69.2.1
        (le_trans r70.2.1 (le_trans r71.2.1 r72.2.1))))))))))
    (lt_of_lt_of_le (hE 7) (le_trans r63.2.1 (le_trans r64.2.1 (le_trans r65.2.1
      (le_trans r66.2.1 (le_trans r67.2.1 (le_trans r68.2.1 (le_trans r69.2.1
        (le_trans r70.2.1 (le_trans r71.2.1 r72.2.1))))))))))
  have h73 := le_trans h72 r73.2.1
  have r74 := qWtFold_wireSafe _ _ _ _ _ (List.range (k + 1)) _ 1 r73.1
    (by have := r73.1.1; omega)
    (hPad r73.1 (qWireSafe_mono_mem (hSlice (2 * k + 1 + 3 * lQ) lQ) h73))
    (qWireSafe_mono_mem (hSlice (2 * k + 1 + 4 * lQ) (2 * (k + 1))) h73)
    (qWireSafe_mono_mem (hSlice (2 * k + cfgBits + 1 + 4 * lQ) (2 * (k + 1))) h73)
    (lt_of_lt_of_le (hE 0) (le_trans r63.2.1 (le_trans r64.2.1 (le_trans r65.2.1
      (le_trans r66.2.1 (le_trans r67.2.1 (le_trans r68.2.1 (le_trans r69.2.1
        (le_trans r70.2.1 (le_trans r71.2.1 (le_trans r72.2.1 r73.2.1)))))))))))
    (lt_of_lt_of_le (hE 1) (le_trans r63.2.1 (le_trans r64.2.1 (le_trans r65.2.1
      (le_trans r66.2.1 (le_trans r67.2.1 (le_trans r68.2.1 (le_trans r69.2.1
        (le_trans r70.2.1 (le_trans r71.2.1 (le_trans r72.2.1 r73.2.1)))))))))))
  have h74 := le_trans h73 r74.2.1
  have r74a := qBuildAddConstBE_wireSafe _ _ 1 r74.1
    (qWireSafe_mono_mem (hSlice (2 * k + (1 + 4 * lQ + 2 * (k + 1))) (k + 1)) h74)
  have h74a := le_trans h74 r74a.2.1
  have r74b := qBuildEqVec_wireSafe _ _ _ r74a.1
    (qWireSafe_mono_mem (hSlice (2 * k + cfgBits + (1 + 4 * lQ + 2 * (k + 1))) (k + 1)) h74a)
    r74a.2.2
  have h74b := le_trans h74a r74b.2.1
  have r74c := qBuildGateMask_wireSafe _ nuClk0 _ 8 r74b.1
    (lt_of_lt_of_le hn h74b) r74b.2.2
  have h74c := le_trans h74b r74c.2.1
  have h63_74c := le_trans r63.2.1 (le_trans r64.2.1 (le_trans r65.2.1 (le_trans r66.2.1
    (le_trans r67.2.1 (le_trans r68.2.1 (le_trans r69.2.1 (le_trans r70.2.1 (le_trans r71.2.1
      (le_trans r72.2.1 (le_trans r73.2.1 (le_trans r74.2.1 (le_trans r74a.2.1
        (le_trans r74b.2.1 r74c.2.1)))))))))))))
  have r75 := qFoldListPure_wireSafe _
    [canStep, _, wkValid, _, _, _, _, _, _, _, _, _, _] 8 1 r74c.1 (by have := r74c.1.1; omega) (by
    intro w hwm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hwm
    rcases hwm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact lt_of_lt_of_le hc h74c
    · exact r74c.2.2
    · exact lt_of_lt_of_le hw h74c
    · exact lt_of_lt_of_le r63.2.2 (le_trans r64.2.1 (le_trans r65.2.1 (le_trans r66.2.1
        (le_trans r67.2.1 (le_trans r68.2.1 (le_trans r69.2.1 (le_trans r70.2.1 (le_trans r71.2.1
          (le_trans r72.2.1 (le_trans r73.2.1 (le_trans r74.2.1 (le_trans r74a.2.1
            (le_trans r74b.2.1 r74c.2.1)))))))))))))
    · exact lt_of_lt_of_le r64.2.2 (le_trans r65.2.1 (le_trans r66.2.1 (le_trans r67.2.1
        (le_trans r68.2.1 (le_trans r69.2.1 (le_trans r70.2.1 (le_trans r71.2.1 (le_trans r72.2.1
          (le_trans r73.2.1 (le_trans r74.2.1 (le_trans r74a.2.1
            (le_trans r74b.2.1 r74c.2.1))))))))))))
    · exact lt_of_lt_of_le r65.2.2 (le_trans r66.2.1 (le_trans r67.2.1 (le_trans r68.2.1
        (le_trans r69.2.1 (le_trans r70.2.1 (le_trans r71.2.1 (le_trans r72.2.1 (le_trans r73.2.1
          (le_trans r74.2.1 (le_trans r74a.2.1 (le_trans r74b.2.1 r74c.2.1)))))))))))
    · exact lt_of_lt_of_le r66.2.2 (le_trans r67.2.1 (le_trans r68.2.1 (le_trans r69.2.1
        (le_trans r70.2.1 (le_trans r71.2.1 (le_trans r72.2.1 (le_trans r73.2.1 (le_trans r74.2.1
          (le_trans r74a.2.1 (le_trans r74b.2.1 r74c.2.1))))))))))
    · exact lt_of_lt_of_le r68.2.2 (le_trans r69.2.1 (le_trans r70.2.1 (le_trans r71.2.1
        (le_trans r72.2.1 (le_trans r73.2.1 (le_trans r74.2.1 (le_trans r74a.2.1
          (le_trans r74b.2.1 r74c.2.1))))))))
    · exact lt_of_lt_of_le r69.2.2 (le_trans r70.2.1 (le_trans r71.2.1 (le_trans r72.2.1
        (le_trans r73.2.1 (le_trans r74.2.1 (le_trans r74a.2.1
          (le_trans r74b.2.1 r74c.2.1)))))))
    · exact lt_of_lt_of_le r71.2.2 (le_trans r72.2.1 (le_trans r73.2.1 (le_trans r74.2.1
        (le_trans r74a.2.1 (le_trans r74b.2.1 r74c.2.1)))))
    · exact lt_of_lt_of_le r72.2.2 (le_trans r73.2.1 (le_trans r74.2.1 (le_trans r74a.2.1
        (le_trans r74b.2.1 r74c.2.1))))
    · exact lt_of_lt_of_le r73.2.2
        (le_trans r74.2.1 (le_trans r74a.2.1 (le_trans r74b.2.1 r74c.2.1)))
    · exact lt_of_lt_of_le r74.2.2 (le_trans r74a.2.1 (le_trans r74b.2.1 r74c.2.1)))
  have r76 := qBuildGateMask_wireSafe _ acceptStepOk _ 14 r75.1
    (lt_of_lt_of_le ha (le_trans h74c r75.2.1)) r75.2.2
  have r77 := qBuildGateMask_wireSafe _ hdrOk _ 8 r76.1
    (lt_of_lt_of_le hh (le_trans h74c (le_trans r75.2.1 r76.2.1))) r76.2.2
  exact ⟨r77.1, le_trans h74c (le_trans r75.2.1 (le_trans r76.2.1 r77.2.1)), r77.2.2⟩
attribute [local irreducible] qbP4Pure buildQStepCircuit

theorem buildQStepCircuit_wires_lt (k : ℕ) :
    let (gs, outW) := buildQStepCircuit k
    let top := 2 + tsLHalf k + gs.length
    outW < top ∧ ∀ g ∈ gs, g.in1 < top ∧ g.in2 < top := by
  have heq := buildQStepCircuit_eq_phases k
  dsimp only at heq
  set p2 := qbP2Pure k
  set p3 := qbP3Pure k p2.1 p2.2.2.2.2.2.1 p2.2.2.2.2.2.2
  set p4 := qbP4Pure k p3.1 p2.2.1 p2.2.2.1 p2.2.2.2.1 p2.2.2.2.2.1 p3.2.1 p3.2.2
  have hpb := qbPhases_bounds k
  dsimp only at hpb
  obtain ⟨h2ws, h2nw, h2a, h2b, h2c, h2d, h2e, h2f⟩ := qbP2Pure_wireSafe k
  have h3 := qbP3Pure_wireSafe k h2ws h2nw h2e h2f
  have h4 := qbP4Pure_wireSafe k h3.1 (le_trans h2nw h3.2.1)
    (lt_of_lt_of_le h2a h3.2.1) (lt_of_lt_of_le h2b h3.2.1)
    (lt_of_lt_of_le h2c h3.2.1) (lt_of_lt_of_le h2d h3.2.1)
    h3.2.2.1 h3.2.2.2
  have hnw := (hpb.2.2.2.2 p4.1 (qGateInv_trans hpb.1 (qGateInv_trans hpb.2.1 hpb.2.2.1))
    (qGateInv_refl _)).2
  have hLH : 2 * k + 3 * (1 + 4 * Nat.clog 2 (k + 2) + 3 * (k + 1)) = tsLHalf k := by
    dsimp only [tsLHalf, tsCfgBits, tsLQ]; omega
  rw [hLH] at hnw
  rw [heq]
  exact ⟨by rw [← hnw]; exact h4.2.2, fun g hg => by rw [← hnw]; exact h4.1.2 g hg⟩
end QBuildWireSafe

theorem tsWireStage_lt_of_lt {lHalf numGates w : ℕ} (hw : w < 2 + lHalf + numGates) :
    tsWireStage lHalf w < 2 + lHalf + numGates * (1 + lHalf) := by
  dsimp only [tsWireStage]
  split_ifs with h
  · have : numGates ≤ numGates * (1 + lHalf) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  · have h1 : w - (2 + lHalf) + 1 ≤ numGates := by omega
    have h2 : (w - (2 + lHalf) + 1) * (1 + lHalf) ≤ numGates * (1 + lHalf) :=
      Nat.mul_le_mul_right _ h1
    have h3 : 1 ≤ (w - (2 + lHalf) + 1) * (1 + lHalf) := Nat.mul_pos (by omega) (by omega)
    omega

theorem t5OpMemOk_frameDisj {cfg : MiniCfg} {Mut : ℕ → Prop} {s1 s2 : MiniState}
    {opPtr : ℕ} {op : T5StageOp} (hfr : MemFrame cfg.M Mut s1 s2)
    (hDisj : ∀ a, opPtr ≤ a ∧ a < opPtr + 4 → ¬ Mut a)
    (hRebind : ∀ jPrev mapIdx, op = .rebind jPrev mapIdx →
      ∀ u, u < mapIdx.length → ¬ Mut (s1.mem.getD (opPtr + 2) 0 + u))
    (hm : T5OpMemOk cfg s1.mem opPtr op) :
    T5OpMemOk cfg s2.mem opPtr op := by
  rcases hm with ⟨hl, hw, hnm, hbody⟩
  have getEq : ∀ a, a < s1.mem.length → ¬ Mut a → a ≠ cfg.M →
      s2.mem.getD a 0 = s1.mem.getD a 0 := fun a ha hna hne => by
    have h := hfr.2 a ha hna hne
    rw [List.getD_eq_getElem?_getD, h, ← List.getD_eq_getElem?_getD]
  have g0 := getEq opPtr (by omega) (hDisj _ ⟨le_rfl, by omega⟩) (hnm 0 (by decide)).1
  have g1 := getEq (opPtr + 1) (by omega) (hDisj _ ⟨by omega, by omega⟩) (hnm 1 (by decide)).1
  have g2 := getEq (opPtr + 2) (by omega) (hDisj _ ⟨by omega, by omega⟩) (hnm 2 (by decide)).1
  have g3 := getEq (opPtr + 3) (by omega) (hDisj _ ⟨by omega, by omega⟩) (hnm 3 (by decide)).1
  refine ⟨le_trans hl hfr.1, hw, fun u hu => ?_, ?_⟩
  · refine ⟨(hnm u hu).1, ?_⟩
    rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 by omega) with rfl | rfl | rfl | rfl
    · rw [Nat.add_zero, g0]; exact (hnm 0 (by decide)).2
    · rw [g1]; exact (hnm 1 (by decide)).2
    · rw [g2]; exact (hnm 2 (by decide)).2
    · rw [g3]; exact (hnm 3 (by decide)).2
  · cases op with
    | constBool v => rw [g0, g1, g2, g3]; exact hbody
    | inputVar idx => rw [g0, g1, g2, g3]; exact hbody
    | bivar j1 j2 t0 t1 t2 t3 => rw [g0, g1, g2, g3]; exact hbody
    | coordFold jP i lH => rw [g0, g1, g2, g3]; exact hbody
    | rebind jP mapIdx =>
      rcases hbody with ⟨e0, e1, e3, w3, w2, hmap⟩
      refine ⟨by rw [g0, e0], by rw [g1, e1], by rw [g3, e3], by rw [g3]; exact w3,
        by rw [g2]; exact w2, fun u hu => ?_⟩
      have mu := hmap u hu
      rw [g2]
      refine ⟨lt_of_lt_of_le mu.1 hfr.1, mu.2.1, ?_, mu.2.2.2⟩
      rw [getEq _ mu.1 (hRebind jP mapIdx rfl u hu) mu.2.1, mu.2.2.1]
    | project jP vI val => rw [g0, g1, g2, g3]; exact hbody
    | xorElim jP vI => rw [g0, g1, g2, g3]; exact hbody
def T5RebindMapsBound (lo : ℕ) (mem : List ℕ) (opsPtr : ℕ) (ops : List T5StageOp) : Prop :=
  ∀ j (hj : j < ops.length) jP mapIdx,
    ops[j] = T5StageOp.rebind jP mapIdx →
      lo ≤ mem.getD (opsPtr + 4 * j + 2) 0 ∧
      mem.getD (opsPtr + 4 * j + 2) 0 + mapIdx.length ≤ opsPtr

theorem t5OpsMemOk_frameDisj {cfg : MiniCfg} {Mut : ℕ → Prop} {s1 s2 : MiniState}
    {lo opsPtr : ℕ} {ops : List T5StageOp}
    (hfr : MemFrame cfg.M Mut s1 s2)
    (hBd : T5RebindMapsBound lo s1.mem opsPtr ops)
    (hDisj : ∀ a, (lo ≤ a ∧ a < opsPtr ∨ (opsPtr ≤ a ∧ a < opsPtr + 4 * ops.length)) → ¬ Mut a)
    (hm : T5OpsMemOk cfg s1.mem opsPtr ops) :
    T5OpsMemOk cfg s2.mem opsPtr ops ∧ T5RebindMapsBound lo s2.mem opsPtr ops := by
  have hm' : T5OpsMemOk cfg s2.mem opsPtr ops := by
    refine ⟨hm.1, hm.2.1, fun j hj => ?_⟩
    refine t5OpMemOk_frameDisj hfr (fun a ha => hDisj a (Or.inr ⟨by omega, by omega⟩)) ?_
      (hm.2.2 j hj)
    intro jP mapIdx heq u hu
    have hreb := hBd j hj jP mapIdx heq
    exact hDisj _ (Or.inl ⟨by omega, by omega⟩)
  refine ⟨hm', fun j hj jP mapIdx heq => ?_⟩
  have h1 := hm.2.2 j hj
  have hg := hfr.2 (opsPtr + 4 * j + 2) (by have := h1.1; omega)
    (hDisj _ (Or.inr ⟨by omega, by omega⟩)) (h1.2.2.1 2 (by decide)).1
  have hEq : s2.mem.getD (opsPtr + 4 * j + 2) 0 = s1.mem.getD (opsPtr + 4 * j + 2) 0 := by
    rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
  rw [hEq]
  exact hBd j hj jP mapIdx heq

theorem t5OpsMemOk_append_single {cfg : MiniCfg} {mem : List ℕ} {lo opsPtr : ℕ}
    {ops : List T5StageOp} {op : T5StageOp}
    (hm : T5OpsMemOk cfg mem opsPtr ops)
    (hBd : T5RebindMapsBound lo mem opsPtr ops)
    (hW1 : 4 * (ops.length + 1) < 2 ^ cfg.W)
    (hW2 : opsPtr + 4 * (ops.length + 1) < 2 ^ cfg.W)
    (hOp : T5OpMemOk cfg mem (opsPtr + 4 * ops.length) op)
    (hReb : ∀ jP mapIdx, op = .rebind jP mapIdx →
      lo ≤ mem.getD (opsPtr + 4 * ops.length + 2) 0 ∧
      mem.getD (opsPtr + 4 * ops.length + 2) 0 + mapIdx.length ≤ opsPtr) :
    T5OpsMemOk cfg mem opsPtr (ops ++ [op]) ∧
    T5RebindMapsBound lo mem opsPtr (ops ++ [op]) := by
  refine ⟨⟨by simpa using hW1, by simpa using hW2, fun j hj => ?_⟩, fun j hj jP mI heq => ?_⟩
  · simp only [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
    · rw [List.getElem_append_left hlt]; exact hm.2.2 j hlt
    · rw [List.getElem_append_right le_rfl]; simp [hOp]
  · simp only [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
    · rw [List.getElem_append_left hlt] at heq; exact hBd j hlt jP mI heq
    · simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton] at heq
      exact hReb jP mI heq

theorem t5OpsMemOk_append_emit {cfg : MiniCfg} {mem : List ℕ} {lo opsPtr : ℕ}
    {ops : List T5StageOp} {lHalf j1 j2 : ℕ} {t0 t1 t2 t3 : Bool}
    (hm : T5OpsMemOk cfg mem opsPtr ops)
    (hBd : T5RebindMapsBound lo mem opsPtr ops)
    (hW1 : 4 * (ops.length + 1 + lHalf) < 2 ^ cfg.W)
    (hW2 : opsPtr + 4 * (ops.length + 1 + lHalf) < 2 ^ cfg.W)
    (hBiv : T5OpMemOk cfg mem (opsPtr + 4 * ops.length) (T5StageOp.bivar j1 j2 t0 t1 t2 t3))
    (hFold : ∀ i, i < lHalf →
      T5OpMemOk cfg mem (opsPtr + 4 * (ops.length + 1 + i))
        (T5StageOp.coordFold (ops.length + i) i lHalf)) :
    let suf := tsEmitSuffix lHalf ops.length j1 j2 t0 t1 t2 t3
    T5OpsMemOk cfg mem opsPtr (ops ++ suf) ∧
    T5RebindMapsBound lo mem opsPtr (ops ++ suf) := by
  intro suf
  have hsLen : suf.length = 1 + lHalf := tsEmitSuffix_length lHalf ops.length j1 j2 t0 t1 t2 t3
  refine ⟨⟨by rw [List.length_append, hsLen, ← Nat.add_assoc]; exact hW1,
      by rw [List.length_append, hsLen, ← Nat.add_assoc]; exact hW2, fun j hj => ?_⟩,
      fun j hj jP mI heq => ?_⟩
  · rw [List.length_append, hsLen] at hj
    by_cases hlt : j < ops.length
    · rw [List.getElem_append_left hlt]; exact hm.2.2 j hlt
    · rw [List.getElem_append_right (by omega)]
      rcases (show j - ops.length = 0 ∨ 1 ≤ j - ops.length by omega) with h0 | h1
      · have hjEq : j = ops.length := by omega
        subst hjEq; simpa [suf, tsEmitSuffix, h0] using hBiv
      · set idx := j - ops.length - 1
        have hidx : idx < lHalf := by omega
        have hjEq : j = ops.length + 1 + idx := by omega
        have hSuf : suf[j - ops.length]'(by omega) =
            T5StageOp.coordFold (ops.length + idx) idx lHalf := by
          have hji : j - ops.length = idx + 1 := by omega
          simp only [suf, tsEmitSuffix, hji, List.singleton_append, List.getElem_cons_succ,
            List.getElem_map, List.getElem_range]
        rw [hSuf, hjEq]
        exact hFold idx hidx
  · rw [List.length_append, hsLen] at hj
    by_cases hlt : j < ops.length
    · rw [List.getElem_append_left hlt] at heq; exact hBd j hlt jP mI heq
    · rw [List.getElem_append_right (by omega)] at heq
      rcases (show j - ops.length = 0 ∨ 1 ≤ j - ops.length by omega) with h0 | h1
      · simp only [suf, tsEmitSuffix, h0, List.singleton_append, List.getElem_cons_zero,
          reduceCtorEq] at heq
      · set idx := j - ops.length - 1
        have hji : j - ops.length = idx + 1 := by omega
        simp only [suf, tsEmitSuffix, hji, List.singleton_append, List.getElem_cons_succ,
          List.getElem_map, List.getElem_range, reduceCtorEq] at heq
end PureT5Schedule
section TSMicroHelpers
def tsSeqs : List (List MiniInstr) → List MiniInstr
  | [] => []
  | [b] => b
  | b :: bs => seqMini b (tsSeqs bs)
def tsSet {K : ℕ} (i : Fin K) (e : MiniExpr K) : List MiniInstr :=
  seqMini (e.compile 0) (setLocalProg 0 i.1)
def tsAlloc {K : ℕ} (i : Fin K) (lenE : MiniExpr K) : List MiniInstr :=
  seqMini (lenE.compile 0) (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 i.1))
def tsStore {K : ℕ} (addrE valE : MiniExpr K) : List MiniInstr :=
  seqMini (addrE.compile 0) (seqMini (valE.compile 1) [⟨.store, 0⟩])
def tsCall {K : ℕ} (off : ℕ) (iOut : Fin K) (argEs : List (MiniExpr K)) : List MiniInstr :=
  seqMini (compileArgs 0 argEs) (seqMini [⟨.call, off⟩] (setLocalProg 0 iOut.1))

theorem tsSeqs_cons2 (b1 b2 : List MiniInstr) : tsSeqs [b1, b2] = seqMini b1 b2 := rfl

theorem mutFrameInv_mono_delta {cfg : MiniCfg} {Mut OrigMut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState} {env : Fin K → ℕ}
    {vs cs : List ℕ} {Δ1 Δ2 : ℕ} {s : MiniState} (hle : Δ1 ≤ Δ2)
    (hf : MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs Δ1 s) :
    MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs Δ2 s :=
  ⟨hf.1, hf.2.1, le_trans hf.2.2 (Nat.add_le_add_left hle _)⟩

theorem tsSet_execOk {lib : List MiniInstr} {cfg : MiniCfg}
    {Mut OrigMut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState}
    {vs cs : List ℕ} {i : Fin K} {e : MiniExpr K} {P Q : MiniState → Prop}
    {Δ1 Δ2 maxT : ℕ}
    (hP : ∀ s, P s → ∃ env,
      MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs Δ1 s ∧
      e.safe cfg witBits s.mem env ∧ s.mem.length + e.memCost + 14 ≤ cfg.maxMem ∧
      e.timeCost + 5 ≤ maxT ∧
      (∀ s', MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0
          (Function.update env i (e.eval cfg witBits s.mem env)) vs cs
          (Δ1 + e.memCost + 10) s' →
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' → Q s'))
    (_hDel : Δ1 + e.memCost + 10 ≤ Δ2) :
    MiniStateOk lib (tsSet i e) cfg dataBits witBits P Q maxT := by
  intro code hext off ms b0 remFuel hc hrel hlen hpc hms hcont
  obtain ⟨env, hmf, _, _, ht, _⟩ := hP ms hms
  have h1 : MiniStateOk lib (tsSet i e) cfg dataBits witBits P Q (e.timeCost + 5) :=
    mutStateOk_setVar (lib := lib) (cfg := cfg) (Mut := Mut) (OrigMut := OrigMut)
      (dataBits := dataBits) (witBits := witBits) (fp := fp) (K := K) (s0 := s0)
      (vs := vs) (cs := cs) (i := i) (e := e) (envOf := readEnv fp K) (Δ := Δ1)
      (fun s hs => by
        obtain ⟨env', hmf', hs', hm', _⟩ := hP s hs
        rw [miniFrameOk_readEnv_eq hmf'.1]
        exact ⟨hmf', hs', hm'⟩)
      (fun s s' hs hmf' hfr => by
        obtain ⟨env', hmf0, _, _, _, hq⟩ := hP s hs
        rw [miniFrameOk_readEnv_eq hmf0.1] at hmf'
        exact hq s' hmf' hfr)
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) ht h1) hext hc hrel hlen hpc hms hcont

theorem tsWhile_lt_execOk {lib : List MiniInstr} {stepBlk : List MiniInstr} {cfg : MiniCfg}
    {Mut OrigMut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState}
    {vs cs : List ℕ} {rI rLim : Fin K} {startIdx lim Δ0 stepMem stepTime : ℕ}
    (Inv : ℕ → ℕ → MiniState → Prop)
    (hStart : startIdx ≤ lim)
    (hInvOk : ∀ idx Δ s, startIdx ≤ idx → idx ≤ lim →
      Δ ≤ Δ0 + (lim - startIdx) * stepMem + 18 → Inv idx Δ s →
      ∃ env, env rI = idx ∧ env rLim = lim ∧
        MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs Δ s ∧
        s.mem.length + (MiniExpr.bin .lt (.var rI) (.var rLim) : MiniExpr K).memCost + 12 ≤
          cfg.maxMem)
    (hLift : ∀ idx Δ s s1, startIdx ≤ idx → idx ≤ lim → Inv idx Δ s →
      MemFrame cfg.M (fun _ => False) s s1 →
      s1.mem.length ≤ s.mem.length +
        (MiniExpr.bin .lt (.var rI) (.var rLim) : MiniExpr K).memCost →
      (∀ env, MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs Δ s →
        MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs
          (Δ + (MiniExpr.bin .lt (.var rI) (.var rLim) : MiniExpr K).memCost) s1) →
      Inv idx (Δ + (MiniExpr.bin .lt (.var rI) (.var rLim) : MiniExpr K).memCost) s1)
    (hPc : ∀ idx Δ s p, Inv idx Δ s → Inv idx Δ { s with pc := p })
    (hStep : ∀ idx, startIdx ≤ idx → idx < lim →
      MiniStateOk lib stepBlk cfg dataBits witBits
        (Inv idx (Δ0 + (idx - startIdx) * stepMem +
          (MiniExpr.bin .lt (.var rI) (.var rLim) : MiniExpr K).memCost))
        (Inv (idx + 1) (Δ0 + (idx + 1 - startIdx) * stepMem))
        stepTime) :
    MiniStateOk lib (whileMini ((MiniExpr.bin .lt (.var rI) (.var rLim) : MiniExpr K).compile 0)
        stepBlk)
      cfg dataBits witBits
      (Inv startIdx Δ0)
      (Inv lim (Δ0 + (lim - startIdx) * stepMem +
        (MiniExpr.bin .lt (.var rI) (.var rLim) : MiniExpr K).memCost))
      ((lim - startIdx + 1) *
        ((MiniExpr.bin .lt (.var rI) (.var rLim) : MiniExpr K).timeCost + stepTime + 2)) := by
  let condE : MiniExpr K := .bin .lt (.var rI) (.var rLim)
  have hcm18 : condE.memCost = 18 := rfl
  have hleMem : ∀ idx, startIdx ≤ idx → idx ≤ lim →
      Δ0 + (idx - startIdx) * stepMem ≤ Δ0 + (lim - startIdx) * stepMem + 18 := fun idx _ hle =>
    Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right stepMem
      (Nat.sub_le_sub_right hle startIdx)) Δ0) (Nat.le_add_right _ 18)
  have hleMemC : ∀ idx, startIdx ≤ idx → idx ≤ lim →
      Δ0 + (idx - startIdx) * stepMem + condE.memCost ≤ Δ0 + (lim - startIdx) * stepMem + 18 :=
    fun idx _ hle => by
      rw [hcm18]; exact Nat.add_le_add_right
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) _
  let InvEx : MiniState → Prop := fun s =>
    ∃ idx, startIdx ≤ idx ∧ idx ≤ lim ∧ Inv idx (Δ0 + (idx - startIdx) * stepMem) s
  let BodyPre : MiniState → Prop := fun s =>
    ∃ idx, startIdx ≤ idx ∧ idx < lim ∧
      Inv idx (Δ0 + (idx - startIdx) * stepMem + condE.memCost) s
  let Post : MiniState → Prop :=
    Inv lim (Δ0 + (lim - startIdx) * stepMem + condE.memCost)
  let Var : MiniState → ℕ := fun s => lim - s.mem.getD (fp + rI.1) 0
  have hBodyOk : MiniExecBlockOk lib stepBlk cfg dataBits witBits BodyPre
      (fun sc s' => InvEx s' ∧ Var s' < Var sc) (fun _ => stepTime) := by
    intro c' he' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨idx, hs, hlt, hi⟩ hcont'
    obtain ⟨env, hri, _, hmf, _⟩ := hInvOk idx _ ms' hs (le_of_lt hlt)
      (hleMemC idx hs (le_of_lt hlt)) hi
    have hVarSc : Var ms' = lim - idx := by
      have hg := hmf.1.2.2.2 rI
      simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some, hri]
    refine hStep idx hs hlt he' hc' hrel' hlen' hpc' hi fun s' hpc' hi' => ?_
    obtain ⟨env', hri', _, hmf', _⟩ := hInvOk (idx + 1) _ s' (by omega) hlt
      (hleMem (idx + 1) (by omega) hlt) hi'
    have hVarS' : Var s' = lim - (idx + 1) := by
      have hg := hmf'.1.2.2.2 rI
      simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some, hri']
    exact hcont' s' hpc' ⟨⟨idx + 1, by omega, hlt, hi'⟩, by rw [hVarS', hVarSc]; omega⟩
  have hWhile : MiniExecBlockOk lib (whileMini (condE.compile 0) stepBlk) cfg dataBits witBits
      InvEx (fun _ s' => Post s') (fun s => (Var s + 1) * (condE.timeCost + stepTime + 2)) :=
    miniStateOk_whileExpr InvEx BodyPre Post Var (readEnv fp K) condE stepTime vs cs
    (fun s ⟨idx, hs, hle, hi⟩ => by
      obtain ⟨env, _, _, hmf, hmm⟩ := hInvOk idx _ s hs hle (hleMem idx hs hle) hi
      rw [miniFrameOk_readEnv_eq hmf.1]
      exact ⟨hmf.1, ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩, hmm⟩)
    hBodyOk
    (fun s s1 ⟨idx, hs, hle, hi⟩ hfr hlen1 hfs hev0 => by
      obtain ⟨env, hri, hrl, hmf, _⟩ := hInvOk idx _ s hs hle (hleMem idx hs hle) hi
      rw [miniFrameOk_readEnv_eq hmf.1] at hev0
      dsimp only [condE, MiniExpr.eval, miniBinEval] at hev0
      simp only [hri, hrl] at hev0
      have hEq : idx = lim := by
        by_contra hne
        rw [if_pos (by omega)] at hev0; omega
      subst hEq
      exact hLift idx _ s s1 hs le_rfl hi hfr hlen1 (fun _ mf => by
        rw [miniFrameOk_readEnv_eq mf.1] at hfs
        exact ⟨hfs, memFrame_false_to_mutFrame mf.2.1 hfr,
          by have := mf.2.2; dsimp only [condE] at *; rw [hcm18] at *; omega⟩))
    (fun s s1 ⟨idx, hs, hle, hi⟩ hfr hlen1 hfs hevnz => by
      obtain ⟨env, hri, hrl, hmf, _⟩ := hInvOk idx _ s hs hle (hleMem idx hs hle) hi
      rw [miniFrameOk_readEnv_eq hmf.1] at hevnz
      dsimp only [condE, MiniExpr.eval, miniBinEval] at hevnz
      simp only [hri, hrl] at hevnz
      have hLt : idx < lim := by
        by_contra hge
        rw [if_neg hge] at hevnz; exact hevnz rfl
      have hL := hLift idx _ s s1 hs (le_of_lt hLt) hi hfr hlen1 (fun _ mf => by
        rw [miniFrameOk_readEnv_eq mf.1] at hfs
        exact ⟨hfs, memFrame_false_to_mutFrame mf.2.1 hfr,
          by have := mf.2.2; dsimp only [condE] at *; rw [hcm18] at *; omega⟩)
      have hVs : Var s = lim - idx := by
        have hg := hmf.1.2.2.2 rI
        simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some, hri]
      have hVs1 : Var s1 = lim - idx := by
        have hg := hfs.2.2.2 rI
        simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]
        rw [miniFrameOk_readEnv_eq hmf.1, hri]
      exact ⟨⟨idx, hs, hLt, hL⟩, by omega⟩)
    (fun _ s' _ ⟨idx', hs', hle', hi'⟩ => by
      obtain ⟨_, _, _, hmf', hmm'⟩ := hInvOk idx' _ s' hs' hle' (hleMem idx' hs' hle') hi'
      exact ⟨le_trans hmf'.1.2.1 (by have := hmf'.1.2.2.1; omega), by omega⟩)
    (fun _ p ⟨idx, hs, hlt, hi⟩ => ⟨idx, hs, hlt, hPc _ _ _ p hi⟩)
    (fun _ _ => rfl)
    (fun _ p ⟨idx, hs, hle, hi⟩ => ⟨idx, hs, hle, hPc _ _ _ p hi⟩)
    (fun _ p hi => hPc _ _ _ p hi)
    (fun _ ⟨idx, hs, hlt, hi⟩ => by
      obtain ⟨env, hri, _, hmf, _⟩ := hInvOk idx _ _ hs (le_of_lt hlt)
        (hleMemC idx hs (le_of_lt hlt)) hi
      have hg := hmf.1.2.2.2 rI
      simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some, hri]; omega)
  intro code hext
  exact miniBlockOkFor_mono (_dataBits := dataBits) (_witBits := witBits)
    (Pre' := Inv startIdx Δ0) (Post' := fun _ s' => Post s')
    (Cost' := fun _ => (lim - startIdx + 1) * (condE.timeCost + stepTime + 2))
    (fun s hs => ⟨startIdx, le_rfl, hStart, by simpa using hs⟩) (fun _ _ _ h => h)
    (fun s hs => by
      obtain ⟨env, hri, _, hmf, _⟩ := hInvOk startIdx _ s le_rfl hStart
        (hleMem startIdx le_rfl hStart) (by simpa using hs)
      have hg := hmf.1.2.2.2 rI
      have hVar : Var s = lim - startIdx := by
        simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some, hri]
      rw [hVar])
    (hWhile hext)
def tsIsPure {K : ℕ} : MiniExpr K → Bool
  | .const _ => true
  | .var _ => true
  | .clog2 a => tsIsPure a
  | .bin _ a b => tsIsPure a && tsIsPure b
  | _ => false

theorem tsIsPure_safe_eval {K : ℕ} (cfg : MiniCfg) (witBits : ℕ → Bool) (m1 m2 : List ℕ)
    (env : Fin K → ℕ) (e : MiniExpr K) (hp : tsIsPure e = true) :
    (e.safe cfg witBits m1 env ↔ e.safe cfg witBits m2 env) ∧
    e.eval cfg witBits m2 env = e.eval cfg witBits m1 env := by
  induction e with
  | const c => simp [MiniExpr.safe, MiniExpr.eval]
  | var i => simp [MiniExpr.safe, MiniExpr.eval]
  | clog2 a iha =>
    dsimp only [tsIsPure] at hp
    have ha := iha hp; simp [MiniExpr.safe, MiniExpr.eval, ha.1, ha.2]
  | bin op a b iha ihb =>
    dsimp only [tsIsPure] at hp
    simp only [Bool.and_eq_true] at hp
    have ha := iha hp.1; have hb := ihb hp.2
    simp [MiniExpr.safe, MiniExpr.eval, ha.1, hb.1, ha.2, hb.2]
  | _ => simp [tsIsPure] at hp
def tsStore4Prog {K : ℕ} (addrReg : Fin K) (e0 e1 e2 e3 : MiniExpr K) : List MiniInstr :=
  tsSeqs [
    tsStore (K := K) (.var addrReg) e0,
    tsStore (K := K) (.bin .add (.var addrReg) (.const 1)) e1,
    tsStore (K := K) (.bin .add (.var addrReg) (.const 2)) e2,
    tsStore (K := K) (.bin .add (.var addrReg) (.const 3)) e3]
private theorem tsStoreU_step {lib : List MiniInstr} {cfg : MiniCfg}
    {Mut OrigMut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 ms : MiniState}
    {vs cs : List ℕ} {env : Fin K → ℕ} {addrReg : Fin K} {u dst val Δ mc δ : ℕ}
    {valE : MiniExpr K} {Keep : List ℕ → Prop}
    (had : env addrReg = dst) (hu : u < 4) (huW : u < 2 ^ cfg.W)
    (hpv : tsIsPure valE = true) (hmv : valE.memCost ≤ mc) (htv : valE.timeCost ≤ 15)
    (hsVal : valE.safe cfg witBits ms.mem env) (hval : valE.eval cfg witBits ms.mem env = val)
    (hMut : Mut (dst + u)) (hNout : ¬ (fp ≤ dst + u ∧ dst + u < fp + K))
    (hOrig : OrigMut (dst + u) ∨ s0.mem.length ≤ dst + u)
    (hw : dst + 4 < 2 ^ cfg.W) (hlen : dst + 4 ≤ ms.mem.length)
    (hmax : ms.mem.length + (δ + 12 + mc + 12) ≤ cfg.maxMem)
    (hKeepPres : ∀ m1 m2 : List ℕ, ms.mem.length ≤ m1.length → m1.length ≤ m2.length →
      (∀ idx, idx < m1.length → idx ≠ dst + u → idx ≠ cfg.M → m2[idx]? = m1[idx]?) →
      Keep m1 → Keep m2) :
    MiniStateOk lib (tsStore (K := K) (.bin .add (.var addrReg) (.const u)) valE)
      cfg dataBits witBits
      (fun s => MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs Δ s ∧
        MemFrame cfg.M (fun a => dst ≤ a ∧ a < dst + 4) ms s ∧
        s.mem.length ≤ ms.mem.length + δ ∧ Keep s.mem)
      (fun s => MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs
          (Δ + (12 + mc)) s ∧
        MemFrame cfg.M (fun a => dst ≤ a ∧ a < dst + 4) ms s ∧
        s.mem.length ≤ ms.mem.length + (δ + (12 + mc)) ∧
        Keep s.mem ∧ s.mem.getD (dst + u) 0 = val)
      22 := by
  refine miniStateOk_mono (fun _ h => h) (fun _ h => h)
    (by have : (MiniExpr.bin .add (.var addrReg) (.const u) : MiniExpr K).timeCost = 6 := rfl
        omega)
    (mutStateOk_store_le (envOf := readEnv fp K) (Δ := Δ)
      (fun s ⟨hf, hfr, hds, _⟩ => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have hma : (MiniExpr.bin .add (.var addrReg) (.const u) : MiniExpr K).memCost = 12 := rfl
        have hsf : (MiniExpr.bin .add (.var addrReg) (.const u) : MiniExpr K).safe
            cfg witBits s.mem env := by
          refine ⟨by simp [isMiniBinOp], trivial, huW, ?_⟩
          dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]; rw [had]; omega
        have hsv := (tsIsPure_safe_eval cfg witBits ms.mem s.mem env valE hpv).1.mp hsVal
        have hev : (MiniExpr.bin .add (.var addrReg) (.const u) : MiniExpr K).eval
            cfg witBits s.mem env = dst + u := by
          dsimp only [MiniExpr.eval, miniBinEval]; rw [had]
        refine ⟨hf, hsf, hsv, by omega, ?_⟩
        rw [hev]
        exact ⟨hMut, hNout, hOrig, lt_of_lt_of_le (by omega) hfr.1⟩)
      (fun s s' ⟨hf, hfr, hds, hkp⟩ hf' hsl' hml' hpres hval' => by
        rw [miniFrameOk_readEnv_eq hf.1] at hf' hpres hval'
        have hevA : (MiniExpr.bin .add (.var addrReg) (.const u) : MiniExpr K).eval
            cfg witBits s.mem env = dst + u := by
          dsimp only [MiniExpr.eval, miniBinEval]; rw [had]
        have hevV : valE.eval cfg witBits s.mem env = val :=
          (tsIsPure_safe_eval cfg witBits ms.mem s.mem env valE hpv).2.trans hval
        rw [hevA] at hpres hval'; rw [hevV] at hval'
        have hma : (MiniExpr.bin .add (.var addrReg) (.const u) : MiniExpr K).memCost = 12 := rfl
        have hfr' : MemFrame cfg.M (fun a => dst ≤ a ∧ a < dst + 4) ms s' := by
          refine ⟨le_trans hfr.1 hsl', fun a ha hna hne => ?_⟩
          exact (hpres a (lt_of_lt_of_le ha hfr.1)
            (fun h => hna (h ▸ ⟨by omega, by omega⟩)) hne).trans (hfr.2 a ha hna hne)
        refine ⟨⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩, hfr', by omega,
          hKeepPres s.mem s'.mem hfr.1 hsl' hpres hkp, ?_⟩
        rw [List.getD_eq_getElem?_getD, hval']; rfl))

theorem tsStore4_execOk {lib : List MiniInstr} {cfg : MiniCfg}
    {Mut OrigMut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState}
    {vs cs : List ℕ} {addrReg : Fin K} {e0 e1 e2 e3 : MiniExpr K}
    {P Q : MiniState → Prop} {Δ mc0 mc1 mc2 mc3 : ℕ}
    (_hp0 : tsIsPure e0 = true) (hp1 : tsIsPure e1 = true)
    (hp2 : tsIsPure e2 = true) (hp3 : tsIsPure e3 = true)
    (hm0 : e0.memCost ≤ mc0) (hm1 : e1.memCost ≤ mc1)
    (hm2 : e2.memCost ≤ mc2) (hm3 : e3.memCost ≤ mc3)
    (ht0 : e0.timeCost ≤ 15) (ht1 : e1.timeCost ≤ 15)
    (ht2 : e2.timeCost ≤ 15) (ht3 : e3.timeCost ≤ 15)
    (hP : ∀ s, P s → ∃ env dst,
      MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs Δ s ∧
      env addrReg = dst ∧
      (∀ u, u < 4 → Mut (dst + u) ∧ ¬ (fp ≤ dst + u ∧ dst + u < fp + K) ∧
        (OrigMut (dst + u) ∨ s0.mem.length ≤ dst + u)) ∧
      cfg.minAddr ≤ dst ∧ dst + 4 ≤ s.mem.length ∧ dst + 4 < 2 ^ cfg.W ∧
      e0.safe cfg witBits s.mem env ∧ e1.safe cfg witBits s.mem env ∧
      e2.safe cfg witBits s.mem env ∧ e3.safe cfg witBits s.mem env ∧
      s.mem.length + (mc0 + mc1 + mc2 + mc3 + 60) ≤ cfg.maxMem ∧
      (∀ s', MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs
          (Δ + (mc0 + mc1 + mc2 + mc3 + 44)) s' →
        MemFrame cfg.M (fun a => dst ≤ a ∧ a < dst + 4) s s' →
        s'.mem.length ≤ s.mem.length + (mc0 + mc1 + mc2 + mc3 + 44) →
        s'.mem.getD dst 0 = e0.eval cfg witBits s.mem env →
        s'.mem.getD (dst + 1) 0 = e1.eval cfg witBits s.mem env →
        s'.mem.getD (dst + 2) 0 = e2.eval cfg witBits s.mem env →
        s'.mem.getD (dst + 3) 0 = e3.eval cfg witBits s.mem env → Q s')) :
    MiniStateOk lib (tsStore4Prog addrReg e0 e1 e2 e3) cfg dataBits witBits P Q 86 := by
  intro code hext off ms b0 remFuel hc hrel hlen hpc hp hcont
  obtain ⟨env, dst, hmf, had, hMut, hmin, hsl, hw, hs0, hs1, hs2, hs3, hmm, hq⟩ := hP ms hp
  have hMinGe := cfg.minAddr_ge
  let v0 := e0.eval cfg witBits ms.mem env
  let v1 := e1.eval cfg witBits ms.mem env
  let v2 := e2.eval cfg witBits ms.mem env
  let v3 := e3.eval cfg witBits ms.mem env
  have h1W : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h2W : 2 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h3W : 3 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h0 : MiniStateOk lib (tsStore (K := K) (.var addrReg) e0) cfg dataBits witBits
      (fun s => s = ms)
      (fun s => MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs
          (Δ + (8 + mc0)) s ∧
        MemFrame cfg.M (fun a => dst ≤ a ∧ a < dst + 4) ms s ∧
        s.mem.length ≤ ms.mem.length + (8 + mc0) ∧ s.mem.getD dst 0 = v0) 20 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h)
      (by have : (MiniExpr.var addrReg : MiniExpr K).timeCost = 4 := rfl; omega)
      (mutStateOk_store_le (envOf := readEnv fp K) (Δ := Δ)
        (fun s hs => by
          subst hs; rw [miniFrameOk_readEnv_eq hmf.1]
          have hma : (MiniExpr.var addrReg : MiniExpr K).memCost = 8 := rfl
          have hm0' := hMut 0 (by decide)
          refine ⟨hmf, trivial, hs0, by omega, ?_⟩
          dsimp only [MiniExpr.eval]; rw [had]
          exact ⟨hm0'.1, hm0'.2.1, hm0'.2.2, by omega⟩)
        (fun s s' hs hf' hsl' hml' hpres hval' => by
          subst hs; rw [miniFrameOk_readEnv_eq hmf.1] at hf' hpres hval'
          dsimp only [MiniExpr.eval] at hpres hval'; rw [had] at hpres hval'
          have hma : (MiniExpr.var addrReg : MiniExpr K).memCost = 8 := rfl
          refine ⟨⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩,
            ⟨hsl', fun a ha hna hne => hpres a ha (fun h => hna (h ▸ ⟨le_rfl, by omega⟩)) hne⟩,
            by omega, by rw [List.getD_eq_getElem?_getD, hval']; rfl⟩))
  have getK : ∀ {m1 m2 : List ℕ} {a u : ℕ}, u ≤ 4 → a < dst + u → m1.length ≤ m2.length →
      ms.mem.length ≤ m1.length → cfg.minAddr ≤ a →
      (∀ idx, idx < m1.length → idx ≠ dst + u → idx ≠ cfg.M → m2[idx]? = m1[idx]?) →
      m2.getD a 0 = m1.getD a 0 := by
    intro m1 m2 a u hu hau _ hm1 hma hpres
    have h1 := hpres a (by omega) (by omega) (by omega)
    rw [List.getD_eq_getElem?_getD, h1, ← List.getD_eq_getElem?_getD]
  let P1s (s : MiniState) : Prop :=
    MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs (Δ + (8 + mc0)) s ∧
    MemFrame cfg.M (fun a => dst ≤ a ∧ a < dst + 4) ms s ∧
    s.mem.length ≤ ms.mem.length + (8 + mc0) ∧ s.mem.getD dst 0 = v0
  let P2s (s : MiniState) : Prop :=
    MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs
      (Δ + (8 + mc0) + (12 + mc1)) s ∧
    MemFrame cfg.M (fun a => dst ≤ a ∧ a < dst + 4) ms s ∧
    s.mem.length ≤ ms.mem.length + (8 + mc0 + (12 + mc1)) ∧
    s.mem.getD dst 0 = v0 ∧ s.mem.getD (dst + 1) 0 = v1
  let P3s (s : MiniState) : Prop :=
    MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs
      (Δ + (8 + mc0) + (12 + mc1) + (12 + mc2)) s ∧
    MemFrame cfg.M (fun a => dst ≤ a ∧ a < dst + 4) ms s ∧
    s.mem.length ≤ ms.mem.length + (8 + mc0 + (12 + mc1) + (12 + mc2)) ∧
    (s.mem.getD dst 0 = v0 ∧ s.mem.getD (dst + 1) 0 = v1) ∧ s.mem.getD (dst + 2) 0 = v2
  let P4s (s : MiniState) : Prop :=
    MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs
      (Δ + (8 + mc0) + (12 + mc1) + (12 + mc2) + (12 + mc3)) s ∧
    MemFrame cfg.M (fun a => dst ≤ a ∧ a < dst + 4) ms s ∧
    s.mem.length ≤ ms.mem.length + (8 + mc0 + (12 + mc1) + (12 + mc2) + (12 + mc3)) ∧
    ((s.mem.getD dst 0 = v0 ∧ s.mem.getD (dst + 1) 0 = v1) ∧ s.mem.getD (dst + 2) 0 = v2) ∧
    s.mem.getD (dst + 3) 0 = v3
  have h1 : MiniStateOk lib _ cfg dataBits witBits P1s P2s 22 :=
    tsStoreU_step (lib := lib) (cfg := cfg) (Mut := Mut) (OrigMut := OrigMut)
      (dataBits := dataBits) (witBits := witBits) (fp := fp) (s0 := s0) (ms := ms)
      (vs := vs) (cs := cs) (env := env) (addrReg := addrReg) (u := 1) (dst := dst) (val := v1)
      (Δ := Δ + (8 + mc0)) (mc := mc1) (δ := 8 + mc0) (valE := e1)
      (Keep := fun m => m.getD dst 0 = v0)
      had (by decide) h1W hp1 hm1 ht1 hs1 rfl (hMut 1 (by decide)).1 (hMut 1 (by decide)).2.1
      (hMut 1 (by decide)).2.2 hw hsl (by omega)
      (fun m1 m2 hms1 hml hpres hm => by
        rw [getK (by decide) (by omega) hml hms1 hmin hpres, hm])
  have h2 : MiniStateOk lib _ cfg dataBits witBits P2s P3s 22 :=
    tsStoreU_step (lib := lib) (cfg := cfg) (Mut := Mut) (OrigMut := OrigMut)
      (dataBits := dataBits) (witBits := witBits) (fp := fp) (s0 := s0) (ms := ms)
      (vs := vs) (cs := cs) (env := env) (addrReg := addrReg) (u := 2) (dst := dst) (val := v2)
      (Δ := Δ + (8 + mc0) + (12 + mc1)) (mc := mc2) (δ := 8 + mc0 + (12 + mc1)) (valE := e2)
      (Keep := fun m => m.getD dst 0 = v0 ∧ m.getD (dst + 1) 0 = v1)
      had (by decide) h2W hp2 hm2 ht2 hs2 rfl (hMut 2 (by decide)).1 (hMut 2 (by decide)).2.1
      (hMut 2 (by decide)).2.2 hw hsl (by omega)
      (fun m1 m2 hms1 hml hpres hm =>
        ⟨by rw [getK (by decide) (by omega) hml hms1 hmin hpres, hm.1],
         by rw [getK (by decide) (by omega) hml hms1 (by omega) hpres, hm.2]⟩)
  have h3 : MiniStateOk lib _ cfg dataBits witBits P3s P4s 22 :=
    tsStoreU_step (lib := lib) (cfg := cfg) (Mut := Mut) (OrigMut := OrigMut)
      (dataBits := dataBits) (witBits := witBits) (fp := fp) (s0 := s0) (ms := ms)
      (vs := vs) (cs := cs) (env := env) (addrReg := addrReg) (u := 3) (dst := dst) (val := v3)
      (Δ := Δ + (8 + mc0) + (12 + mc1) + (12 + mc2)) (mc := mc3)
      (δ := 8 + mc0 + (12 + mc1) + (12 + mc2)) (valE := e3)
      (Keep := fun m =>
        (m.getD dst 0 = v0 ∧ m.getD (dst + 1) 0 = v1) ∧ m.getD (dst + 2) 0 = v2)
      had (by decide) h3W hp3 hm3 ht3 hs3 rfl (hMut 3 (by decide)).1 (hMut 3 (by decide)).2.1
      (hMut 3 (by decide)).2.2 hw hsl (by omega)
      (fun m1 m2 hms1 hml hpres hm =>
        ⟨⟨by rw [getK (by decide) (by omega) hml hms1 hmin hpres, hm.1.1],
          by rw [getK (by decide) (by omega) hml hms1 (by omega) hpres, hm.1.2]⟩,
         by rw [getK (by decide) (by omega) hml hms1 (by omega) hpres, hm.2]⟩)
  have hSeq : MiniStateOk lib (tsStore4Prog addrReg e0 e1 e2 e3) cfg dataBits witBits
      (fun s => s = ms) Q 86 := miniStateOk_mono (fun _ h => h)
    (fun s ⟨hf, hfr, hdl, ⟨⟨k0, k1⟩, k2⟩, k3⟩ =>
      hq s (mutFrameInv_mono_delta (by omega) hf) hfr (by omega) k0 k1 k2 k3) (by decide)
    (miniStateOk_seq h0 (miniStateOk_seq h1 (miniStateOk_seq h2 h3)))
  exact hSeq hext hc hrel hlen hpc rfl hcont
private theorem tsSet_execOk_len {lib : List MiniInstr} {cfg : MiniCfg}
    {Mut OrigMut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState}
    {vs cs : List ℕ} {i : Fin K} {e : MiniExpr K} {P Q : MiniState → Prop}
    {Δ1 maxT : ℕ}
    (hP : ∀ s, P s → ∃ env,
      MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs Δ1 s ∧
      e.safe cfg witBits s.mem env ∧ s.mem.length + e.memCost + 14 ≤ cfg.maxMem ∧
      e.timeCost + 5 ≤ maxT ∧
      (∀ s', MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0
          (Function.update env i (e.eval cfg witBits s.mem env)) vs cs
          (Δ1 + e.memCost + 10) s' →
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' →
        s'.mem.length ≤ s.mem.length + e.memCost + 10 → Q s')) :
    MiniStateOk lib (tsSet i e) cfg dataBits witBits P Q maxT := by
  intro code hext off ms b0 remFuel hc hrel hlen hpc hms hcont
  obtain ⟨env, hmf, hs, hm, ht, hq⟩ := hP ms hms
  have h1 : MiniStateOk lib (tsSet i e) cfg dataBits witBits (fun s => s = ms) Q
      (e.timeCost + 5) :=
    fun {c'} he' {o' s' b' r'} hc' hr' hl' hp' heq hct' => by
      subst s'
      exact (miniFrameOk_setVar (lib := lib) env i e vs cs)
        he' hc' hr' hl' hp' ⟨hmf.1, hs, hm⟩ fun s2 hp2 ⟨hf2, hfr2, hml2⟩ =>
        hct' s2 hp2 (hq s2 ⟨hf2, memFrame_mut_to_mutFrame hmf.2.1 hfr2,
          by have := hmf.2.2; omega⟩ hfr2 hml2)
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) ht h1) hext hc hrel hlen hpc rfl hcont
end TSMicroHelpers
section TSEmitFoldedBivar
def tsEmitBody : List MiniInstr :=
  let base := tsSet (K := 10) 6 (.bin .add (.var 0) (.bin .mul (.const 4) (.var 1)))
  let stBiv := tsStore4Prog (K := 10) 6 (.const 2) (.var 3) (.var 4) (.var 5)
  let lp := whileMini
    ((MiniExpr.bin .lt (.var (7 : Fin 10)) (.var 2) : MiniExpr 10).compile 0)
    (tsSeqs [
      tsSet (K := 10) 8 (.bin .add (.var 0)
        (.bin .mul (.const 4) (.bin .add (.bin .add (.var 1) (.const 1)) (.var 7)))),
      tsSet (K := 10) 9 (.bin .add (.var 1) (.var 7)),
      tsStore4Prog (K := 10) 8 (.const 3) (.var 9) (.var 7) (.var 2),
      tsSet (K := 10) 7 (.bin .add (.var 7) (.const 1))])
  let ret := seqMini
    ((MiniExpr.bin .add (.var 1) (.bin .add (.const 1) (.var 2)) : MiniExpr 10).compile 0)
    freeFrameProg
  tsSeqs [base, stBiv, tsSet (K := 10) 7 (.const 0), lp, ret]
def tsEmitFoldedBivarCode : List MiniInstr :=
  seqMini (allocFrameProg 6 10) tsEmitBody

def tsEmitBodyMem (lHalf : ℕ) : ℕ := lHalf * 210 + 250
def tsEmitBodyTime (lHalf : ℕ) : ℕ := lHalf * 160 + 300
def tsEmitMem (lHalf : ℕ) : ℕ := 10 + 4 + 14 * 6 + tsEmitBodyMem lHalf
def tsEmitTime (lHalf : ℕ) : ℕ := 2 + 6 * 6 + tsEmitBodyTime lHalf
def tsEmitMutOf (args : List ℕ) (a : ℕ) : Prop :=
  let opsPtr := args.getD 0 0
  let curLen := args.getD 1 0
  let lHalf := args.getD 2 0
  opsPtr + 4 * curLen ≤ a ∧ a < opsPtr + 4 * (curLen + 1 + lHalf)
def TSEmitPre (cfg : MiniCfg) (mem : List ℕ) (args : List ℕ) : Prop :=
  ∃ opsPtr curLen lHalf j1 j2 mask,
    args = [opsPtr, curLen, lHalf, j1, j2, mask] ∧
    cfg.minAddr ≤ opsPtr ∧
    opsPtr + 4 * (curLen + 1 + lHalf) < mem.length ∧
    opsPtr + 4 * (curLen + 1 + lHalf) < 2 ^ cfg.W ∧
    j1 < 2 ^ cfg.W ∧ j2 < 2 ^ cfg.W ∧ mask < 16
def TSEmitPost (cfg : MiniCfg) (_ args m' res : List ℕ) : Prop :=
  ∃ opsPtr curLen lHalf j1 j2 mask,
    args = [opsPtr, curLen, lHalf, j1, j2, mask] ∧
    res = [curLen + 1 + lHalf] ∧
    ∀ t0 t1 t2 t3, mask = qGateMask t0 t1 t2 t3 →
      T5OpMemOk cfg m' (opsPtr + 4 * curLen) (T5StageOp.bivar j1 j2 t0 t1 t2 t3) ∧
      ∀ i, i < lHalf →
        T5OpMemOk cfg m' (opsPtr + 4 * (curLen + 1 + i))
          (T5StageOp.coordFold (curLen + i) i lHalf)

theorem tsEmitPre_frameFalse {cfg : MiniCfg} {m0 m1 : MiniState} {args : List ℕ}
    (hfr : MemFrame cfg.M (fun _ => False) m0 m1) (hp : TSEmitPre cfg m0.mem args) :
    TSEmitPre cfg m1.mem args := by
  rcases hp with ⟨oP, cL, lH, j1, j2, mk, ha, hmin, hml, hW, hj1, hj2, hmk⟩
  exact ⟨oP, cL, lH, j1, j2, mk, ha, hmin, lt_of_lt_of_le hml hfr.1, hW, hj1, hj2, hmk⟩

theorem tsEmitPre_callPush {cfg : MiniCfg} {m : MiniState} {args : List ℕ} {pc0 : ℕ}
    (hp : TSEmitPre cfg m.mem args) :
    TSEmitPre cfg (miniCallPush cfg.M (pc0 + 1) m).mem args :=
  tsEmitPre_frameFalse (memFrame_callPush cfg.M (pc0 + 1) m.pc m) hp

theorem tsEmitPost_frame {cfg : MiniCfg} {m0 m1 m2 : MiniState} {args res : List ℕ}
    (hp : TSEmitPost cfg m1.mem args m2.mem res) :
    TSEmitPost cfg m0.mem args m2.mem res := hp

theorem tsEmitPost_set {cfg : MiniCfg} {fp K : ℕ} {m1 m2 : MiniState} {m0 : List ℕ}
    {args res : List ℕ}
    (hdisj : ∀ x, tsEmitMutOf args x → ¬ (fp ≤ x ∧ x < fp + K))
    (hfr : MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + K) m1 m2)
    (hp : TSEmitPost cfg m0 args m1.mem res) :
    TSEmitPost cfg m0 args m2.mem res := by
  rcases hp with ⟨oP, cL, lH, j1, j2, mk, ha, hr, hfn⟩
  refine ⟨oP, cL, lH, j1, j2, mk, ha, hr, fun t0 t1 t2 t3 hmk => ?_⟩
  have hf := hfn t0 t1 t2 t3 hmk
  refine ⟨t5OpMemOk_frameDisj hfr (fun a hbd => hdisj a (by
      rw [ha]; dsimp only [tsEmitMutOf]
      simp only [List.getD_cons_zero, List.getD_cons_succ]; exact ⟨hbd.1, by omega⟩))
      (fun _ _ hc => by cases hc) hf.1,
    fun i hi => t5OpMemOk_frameDisj hfr
      (fun a hbd => hdisj a (by
        rw [ha]; dsimp only [tsEmitMutOf]
        simp only [List.getD_cons_zero, List.getD_cons_succ]; exact ⟨by omega, by omega⟩))
      (fun _ _ hc => by cases hc) (hf.2 i hi)⟩
def tsEmitEnv (opsPtr curLen lHalf j1 j2 mask base idx dst prev : ℕ) : Fin 10 → ℕ
  | ⟨0, _⟩ => opsPtr
  | ⟨1, _⟩ => curLen
  | ⟨2, _⟩ => lHalf
  | ⟨3, _⟩ => j1
  | ⟨4, _⟩ => j2
  | ⟨5, _⟩ => mask
  | ⟨6, _⟩ => base
  | ⟨7, _⟩ => idx
  | ⟨8, _⟩ => dst
  | ⟨9, _⟩ => prev

theorem tsEmitFoldedBivar_execOk {lib : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib tsEmitFoldedBivarCode cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          (∀ a, tsEmitMutOf args a → Mut a) ∧
          TSEmitPre cfg s.mem args ∧
          s.mem.length + tsEmitMem (args.getD 2 0) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (tsEmitMutOf args) s s' ∧
          s'.mem.length ≤ s.mem.length + tsEmitMem (args.getD 2 0) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ TSEmitPost cfg s.mem args s'.mem res)
        (fun _ => tsEmitTime (args.getD 2 0)) := by
  let bodyMem : List ℕ → ℕ := fun a => tsEmitBodyMem (a.getD 2 0)
  let bodyTime : List ℕ → ℕ := fun a => tsEmitBodyTime (a.getD 2 0)
  refine miniMutExecBlockOk_frameSubBody_mem (lib := lib) (nArgs := 6) (K := 10) bodyMem bodyTime
    (MutOf := tsEmitMutOf) (PreMem := TSEmitPre cfg) (PostMem := TSEmitPost cfg)
    (by decide) (fun _ _ ⟨_, _, _, _, _, _, ha, _⟩ => by rw [ha]; rfl)
    (fun Mut args vs cs fp orig s0 _ hfpMin hfp _ hMutB hmut0 hfrOrig hpre => ?_)
  intro code hext off ms b rem hc hrel hlen hpc ⟨hf0, hmm0⟩ hcont
  rcases hpre with ⟨opsPtr, curLen, lHalf, j1, j2, mask, rfl, hmin, hml, hW, hj1W, hj2W, hmkLt⟩
  let argsL : List ℕ := [opsPtr, curLen, lHalf, j1, j2, mask]
  have henv0 : (fun j : Fin 10 => argsL.getD j.1 0) =
      tsEmitEnv opsPtr curLen lHalf j1 j2 mask 0 0 0 0 := by
    funext j; fin_cases j <;> rfl
  rw [henv0] at hf0
  have hs0Max : s0.mem.length + tsEmitBodyMem lHalf ≤ cfg.maxMem := by
    have := hf0.2.1.1; dsimp only [bodyMem] at hmm0
    simp only [List.getD_cons_succ, List.getD_cons_zero] at hmm0; omega
  have hMinGe := cfg.minAddr_ge
  have h4W : 4 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h3W : 3 < 2 ^ cfg.W := by omega
  have h2W : 2 < 2 ^ cfg.W := by omega
  have h1W : 1 < 2 ^ cfg.W := by omega
  have hMutSlot : ∀ addr, tsEmitMutOf argsL addr →
      Mut addr ∧ tsEmitMutOf argsL addr ∧ addr ≠ cfg.M ∧ ¬ (fp ≤ addr ∧ addr < fp + 10) :=
    fun addr ha => ⟨hmut0 addr ha, ha,
      by dsimp only [tsEmitMutOf, argsL] at ha
         simp only [List.getD_cons_succ, List.getD_cons_zero] at ha; omega,
      by have := hMutB addr (hmut0 addr ha); omega⟩
  have hPresOrig : ∀ {M : ℕ → Prop} {s : MiniState} {a : ℕ},
      opsPtr + 4 * curLen ≤ a → a ≤ opsPtr + 4 * (curLen + 1 + lHalf) →
      MemFrame cfg.M M s0 s → a < s.mem.length := fun _ ha2 hfr =>
    lt_of_lt_of_le (lt_of_le_of_lt ha2 hml) (le_trans hfrOrig.1 hfr.1)
  have hBivOp : ∀ (m : List ℕ) (t0 t1 t2 t3 : Bool), mask = qGateMask t0 t1 t2 t3 →
      opsPtr + 4 * (curLen + 1 + lHalf) < m.length →
      m.getD (opsPtr + 4 * curLen) 0 = 2 → m.getD (opsPtr + 4 * curLen + 1) 0 = j1 →
      m.getD (opsPtr + 4 * curLen + 2) 0 = j2 → m.getD (opsPtr + 4 * curLen + 3) 0 = mask →
      T5OpMemOk cfg m (opsPtr + 4 * curLen) (T5StageOp.bivar j1 j2 t0 t1 t2 t3) := by
    intro m t0 t1 t2 t3 hmk hml' g0 g1 g2 g3
    refine ⟨by omega, by omega, fun u hu => ?_, g0, g1, g2, g3.trans hmk⟩
    have hmU := hMutSlot (opsPtr + 4 * curLen + u) (by
      dsimp only [tsEmitMutOf, argsL]
      simp only [List.getD_cons_succ, List.getD_cons_zero]; omega)
    refine ⟨hmU.2.2.1, ?_⟩
    rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 by omega) with rfl | rfl | rfl | rfl
    · rw [Nat.add_zero, g0]; omega
    · rw [g1]; omega
    · rw [g2]; omega
    · have : 16 < 2 ^ cfg.W :=
        lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
      rw [g3]; omega
  have hFoldOp : ∀ (m : List ℕ) (i : ℕ), i < lHalf →
      opsPtr + 4 * (curLen + 1 + lHalf) < m.length →
      m.getD (opsPtr + 4 * (curLen + 1 + i)) 0 = 3 →
      m.getD (opsPtr + 4 * (curLen + 1 + i) + 1) 0 = curLen + i →
      m.getD (opsPtr + 4 * (curLen + 1 + i) + 2) 0 = i →
      m.getD (opsPtr + 4 * (curLen + 1 + i) + 3) 0 = lHalf →
      T5OpMemOk cfg m (opsPtr + 4 * (curLen + 1 + i))
        (T5StageOp.coordFold (curLen + i) i lHalf) := by
    intro m i hi hml' g0 g1 g2 g3
    refine ⟨by omega, by omega, fun u hu => ?_, g0, g1, g2, g3⟩
    have hmU := hMutSlot (opsPtr + 4 * (curLen + 1 + i) + u) (by
      dsimp only [tsEmitMutOf, argsL]
      simp only [List.getD_cons_succ, List.getD_cons_zero]; omega)
    refine ⟨hmU.2.2.1, ?_⟩
    rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 by omega) with rfl | rfl | rfl | rfl
    · rw [Nat.add_zero, g0]; omega
    · rw [g1]; omega
    · rw [g2]; omega
    · have : 16 < 2 ^ cfg.W :=
        lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
      rw [g3]; omega
  -- Clean direct predicates for Phase A (bivar) and Phase B (coordFold loop):
  let PBase : MiniState → Prop := fun s =>
    MutFrameInv cfg Mut (tsEmitMutOf argsL) dataBits witBits fp 10 s0
      (tsEmitEnv opsPtr curLen lHalf j1 j2 mask (opsPtr + 4 * curLen) 0 0 0) vs cs 32 s
  let PBiv : MiniState → Prop := fun s =>
    MutFrameInv cfg Mut (tsEmitMutOf argsL) dataBits witBits fp 10 s0
      (tsEmitEnv opsPtr curLen lHalf j1 j2 mask (opsPtr + 4 * curLen) 0 0 0) vs cs 108 s ∧
    s.mem.getD (opsPtr + 4 * curLen) 0 = 2 ∧
    s.mem.getD (opsPtr + 4 * curLen + 1) 0 = j1 ∧
    s.mem.getD (opsPtr + 4 * curLen + 2) 0 = j2 ∧
    s.mem.getD (opsPtr + 4 * curLen + 3) 0 = mask
  have hBase : MiniStateOk lib
      (tsSet (K := 10) 6 (.bin .add (.var 0) (.bin .mul (.const 4) (.var 1))))
      cfg dataBits witBits
      (MutFrameInv cfg Mut (tsEmitMutOf argsL) dataBits witBits fp 10 s0
        (tsEmitEnv opsPtr curLen lHalf j1 j2 mask 0 0 0 0) vs cs 0)
      PBase 19 :=
    tsSet_execOk (Δ2 := 32) (fun s hf => by
      have hsf : (MiniExpr.bin .add (.var 0) (.bin .mul (.const 4) (.var 1)) : MiniExpr 10).safe
          cfg witBits s.mem (tsEmitEnv opsPtr curLen lHalf j1 j2 mask 0 0 0 0) :=
        ⟨by simp [isMiniBinOp], trivial, ⟨by simp [isMiniBinOp], h4W, trivial,
          by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval, tsEmitEnv]; omega⟩,
          by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval, tsEmitEnv]; omega⟩
      have hmc : (MiniExpr.bin .add (.var 0) (.bin .mul (.const 4) (.var 1)) :
          MiniExpr 10).memCost = 22 := rfl
      have htc : (MiniExpr.bin .add (.var 0) (.bin .mul (.const 4) (.var 1)) :
          MiniExpr 10).timeCost = 11 := rfl
      have := hf.2.2; dsimp only [tsEmitBodyMem] at hs0Max
      refine ⟨_, hf, hsf, by omega, by omega, fun s' hf' _ => ?_⟩
      have hupd : Function.update (tsEmitEnv opsPtr curLen lHalf j1 j2 mask 0 0 0 0) 6
          (opsPtr + 4 * curLen) =
          tsEmitEnv opsPtr curLen lHalf j1 j2 mask (opsPtr + 4 * curLen) 0 0 0 := by
        funext j; fin_cases j <;> rfl
      have hev : (MiniExpr.bin .add (.var 0) (.bin .mul (.const 4) (.var 1)) :
          MiniExpr 10).eval cfg witBits s.mem (tsEmitEnv opsPtr curLen lHalf j1 j2 mask 0 0 0 0) =
          opsPtr + 4 * curLen := rfl
      rw [hev, hupd] at hf'; exact hf') (by decide)
  have hStBiv : MiniStateOk lib
      (tsStore4Prog (K := 10) 6 (.const 2) (.var 3) (.var 4) (.var 5))
      cfg dataBits witBits PBase PBiv 86 :=
    tsStore4_execOk (mc0 := 2) (mc1 := 8) (mc2 := 8) (mc3 := 8) (rfl) (rfl) (rfl) (rfl)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (fun s hf => by
        have hlenS : opsPtr + 4 * (curLen + 1 + lHalf) < s.mem.length :=
          hPresOrig (by omega) (by omega) hf.2.1
        have := hf.2.2; dsimp only [tsEmitBodyMem] at hs0Max
        refine ⟨_, opsPtr + 4 * curLen, hf, rfl, fun u hu => ?_,
          le_trans hmin (Nat.le_add_right _ _), by omega, by omega,
          h2W, trivial, trivial, trivial, by omega, fun s' hf' _ _ g0 g1 g2 g3 => ?_⟩
        · have hm := hMutSlot (opsPtr + 4 * curLen + u) (by
          dsimp only [tsEmitMutOf, argsL]
          simp only [List.getD_cons_succ, List.getD_cons_zero]; exact ⟨by omega, by omega⟩)
          exact ⟨hm.1, hm.2.2.2, Or.inl hm.2.1⟩
        · exact ⟨mutFrameInv_mono_delta (by decide) hf', g0, g1, g2, g3⟩)
  let LoopInv : ℕ → ℕ → MiniState → Prop := fun idx Δ s =>
    MutFrameInv cfg Mut (tsEmitMutOf argsL) dataBits witBits fp 10 s0
      (tsEmitEnv opsPtr curLen lHalf j1 j2 mask (opsPtr + 4 * curLen) idx
        (if idx = 0 then 0 else opsPtr + 4 * (curLen + idx))
        (if idx = 0 then 0 else curLen + (idx - 1))) vs cs Δ s ∧
    s.mem.getD (opsPtr + 4 * curLen) 0 = 2 ∧
    s.mem.getD (opsPtr + 4 * curLen + 1) 0 = j1 ∧
    s.mem.getD (opsPtr + 4 * curLen + 2) 0 = j2 ∧
    s.mem.getD (opsPtr + 4 * curLen + 3) 0 = mask ∧
    ∀ i, i < idx →
      s.mem.getD (opsPtr + 4 * (curLen + 1 + i)) 0 = 3 ∧
      s.mem.getD (opsPtr + 4 * (curLen + 1 + i) + 1) 0 = curLen + i ∧
      s.mem.getD (opsPtr + 4 * (curLen + 1 + i) + 2) 0 = i ∧
      s.mem.getD (opsPtr + 4 * (curLen + 1 + i) + 3) 0 = lHalf
  have hInitIdx : MiniStateOk lib (tsSet (K := 10) 7 (.const 0)) cfg dataBits witBits
      PBiv (LoopInv 0 148) 6 :=
    tsSet_execOk (Δ1 := 108) (Δ2 := 148) (fun s ⟨hf, b0, b1, b2, b3⟩ => by
      have := hf.2.2; dsimp only [tsEmitBodyMem] at hs0Max
      have : (MiniExpr.const 0 : MiniExpr 10).memCost = 2 := rfl
      refine ⟨_, hf, Nat.pos_of_ne_zero (pow_ne_zero _ (by decide)), by omega, by decide,
        fun s' hf' hfr => ?_⟩
      have hupd : Function.update (tsEmitEnv opsPtr curLen lHalf j1 j2 mask
          (opsPtr + 4 * curLen) 0 0 0) 7 0 =
          tsEmitEnv opsPtr curLen lHalf j1 j2 mask (opsPtr + 4 * curLen) 0 0 0 := by
        funext j; fin_cases j <;> rfl
      have hev : (MiniExpr.const 0 : MiniExpr 10).eval cfg witBits s.mem
          (tsEmitEnv opsPtr curLen lHalf j1 j2 mask (opsPtr + 4 * curLen) 0 0 0) = 0 := rfl
      rw [hev, hupd] at hf'
      have hlenS : opsPtr + 4 * (curLen + 1 + lHalf) < s.mem.length :=
        hPresOrig (by omega) (by omega) hf.2.1
      have hget : ∀ u, u < 4 → s'.mem.getD (opsPtr + 4 * curLen + u) 0 =
          s.mem.getD (opsPtr + 4 * curLen + u) 0 := fun u hu => by
        have hm := hMutSlot (opsPtr + 4 * curLen + u) (by
          dsimp only [tsEmitMutOf, argsL]
          simp only [List.getD_cons_succ, List.getD_cons_zero]; exact ⟨by omega, by omega⟩)
        have hg := hfr.2 _ (by omega) hm.2.2.2 hm.2.2.1
        rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
      exact ⟨mutFrameInv_mono_delta (by decide) hf',
        by have g0' := hget 0 (by decide); rw [Nat.add_zero] at g0'; rw [g0', b0],
        by rw [hget 1 (by decide), b1],
        by rw [hget 2 (by decide), b2], by rw [hget 3 (by decide), b3],
        fun i hi => absurd hi (Nat.not_lt_zero _)⟩) (by decide)
  let condE : MiniExpr 10 := .bin .lt (.var 7) (.var 2)
  have hcMem : condE.memCost = 18 := rfl
  have hcTime : condE.timeCost = 9 := rfl
  let stepBlk := tsSeqs [
    tsSet (K := 10) 8 (.bin .add (.var 0)
      (.bin .mul (.const 4) (.bin .add (.bin .add (.var 1) (.const 1)) (.var 7)))),
    tsSet (K := 10) 9 (.bin .add (.var 1) (.var 7)),
    tsStore4Prog (K := 10) 8 (.const 3) (.var 9) (.var 7) (.var 2),
    tsSet (K := 10) 7 (.bin .add (.var 7) (.const 1))]
  have hStep : ∀ idx, 0 ≤ idx → idx < lHalf →
      MiniStateOk lib stepBlk cfg dataBits witBits
        (LoopInv idx (148 + (idx - 0) * 210 + condE.memCost))
        (LoopInv (idx + 1) (148 + (idx + 1 - 0) * 210)) 140 := by
    intro idx _ hidx
    let dst := opsPtr + 4 * (curLen + 1 + idx)
    let env0 := tsEmitEnv opsPtr curLen lHalf j1 j2 mask (opsPtr + 4 * curLen) idx
      (if idx = 0 then 0 else opsPtr + 4 * (curLen + idx))
      (if idx = 0 then 0 else curLen + (idx - 1))
    let env1 := tsEmitEnv opsPtr curLen lHalf j1 j2 mask (opsPtr + 4 * curLen) idx dst
      (if idx = 0 then 0 else curLen + (idx - 1))
    let env2 := tsEmitEnv opsPtr curLen lHalf j1 j2 mask
      (opsPtr + 4 * curLen) idx dst (curLen + idx)
    let env3 := tsEmitEnv opsPtr curLen lHalf j1 j2 mask (opsPtr + 4 * curLen) (idx + 1)
      dst (curLen + idx)
    have hKeepFrame : ∀ {s s' : MiniState}
        (hDisj : ∀ a, opsPtr + 4 * curLen ≤ a → a < dst →
          (s'.mem.getD a 0 = s.mem.getD a 0)),
        (s.mem.getD (opsPtr + 4 * curLen) 0 = 2 ∧
         s.mem.getD (opsPtr + 4 * curLen + 1) 0 = j1 ∧
         s.mem.getD (opsPtr + 4 * curLen + 2) 0 = j2 ∧
         s.mem.getD (opsPtr + 4 * curLen + 3) 0 = mask ∧
         ∀ i, i < idx →
          s.mem.getD (opsPtr + 4 * (curLen + 1 + i)) 0 = 3 ∧
          s.mem.getD (opsPtr + 4 * (curLen + 1 + i) + 1) 0 = curLen + i ∧
          s.mem.getD (opsPtr + 4 * (curLen + 1 + i) + 2) 0 = i ∧
          s.mem.getD (opsPtr + 4 * (curLen + 1 + i) + 3) 0 = lHalf) →
        (s'.mem.getD (opsPtr + 4 * curLen) 0 = 2 ∧
         s'.mem.getD (opsPtr + 4 * curLen + 1) 0 = j1 ∧
         s'.mem.getD (opsPtr + 4 * curLen + 2) 0 = j2 ∧
         s'.mem.getD (opsPtr + 4 * curLen + 3) 0 = mask ∧
         ∀ i, i < idx →
          s'.mem.getD (opsPtr + 4 * (curLen + 1 + i)) 0 = 3 ∧
          s'.mem.getD (opsPtr + 4 * (curLen + 1 + i) + 1) 0 = curLen + i ∧
          s'.mem.getD (opsPtr + 4 * (curLen + 1 + i) + 2) 0 = i ∧
          s'.mem.getD (opsPtr + 4 * (curLen + 1 + i) + 3) 0 = lHalf) := by
      intro s s' hd ⟨b0, b1, b2, b3, hprev⟩
      refine ⟨by rw [hd _ le_rfl (by omega), b0], by rw [hd _ (by omega) (by omega), b1],
        by rw [hd _ (by omega) (by omega), b2], by rw [hd _ (by omega) (by omega), b3],
        fun i hi => ⟨by rw [hd _ (by omega) (by omega), (hprev i hi).1],
          by rw [hd _ (by omega) (by omega), (hprev i hi).2.1],
          by rw [hd _ (by omega) (by omega), (hprev i hi).2.2.1],
          by rw [hd _ (by omega) (by omega), (hprev i hi).2.2.2]⟩⟩
    have hEqFp : ∀ {s s' : MiniState} {Δ1} {envA : Fin 10 → ℕ},
        MutFrameInv cfg Mut (tsEmitMutOf argsL) dataBits witBits fp 10 s0 envA vs cs Δ1 s →
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 10) s s' →
        ∀ a, opsPtr + 4 * curLen ≤ a → a < dst → s'.mem.getD a 0 = s.mem.getD a 0 := by
      intro s s' _ _ hf hfr a ha1 ha2
      have hmU := hMutSlot a (by
        dsimp only [tsEmitMutOf, argsL]
        simp only [List.getD_cons_succ, List.getD_cons_zero]; exact ⟨ha1, by omega⟩)
      have hlenS := hPresOrig ha1 (by omega) hf.2.1
      have hg := hfr.2 a hlenS hmU.2.2.2 hmU.2.2.1
      rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
    let eDst : MiniExpr 10 := .bin .add (.var 0)
      (.bin .mul (.const 4) (.bin .add (.bin .add (.var 1) (.const 1)) (.var 7)))
    let P1 := fun s =>
      MutFrameInv cfg Mut (tsEmitMutOf argsL) dataBits witBits fp 10 s0 env1 vs cs
        (148 + idx * 210 + 18 + 46) s ∧
      s.mem.getD (opsPtr + 4 * curLen) 0 = 2 ∧ s.mem.getD (opsPtr + 4 * curLen + 1) 0 = j1 ∧
      s.mem.getD (opsPtr + 4 * curLen + 2) 0 = j2 ∧ s.mem.getD (opsPtr + 4 * curLen + 3) 0 = mask ∧
      ∀ i, i < idx →
        s.mem.getD (opsPtr + 4 * (curLen + 1 + i)) 0 = 3 ∧
        s.mem.getD (opsPtr + 4 * (curLen + 1 + i) + 1) 0 = curLen + i ∧
        s.mem.getD (opsPtr + 4 * (curLen + 1 + i) + 2) 0 = i ∧
        s.mem.getD (opsPtr + 4 * (curLen + 1 + i) + 3) 0 = lHalf
    have hS1 : MiniStateOk lib (tsSet (K := 10) 8 eDst) cfg dataBits witBits
        (LoopInv idx (148 + (idx - 0) * 210 + condE.memCost)) P1 25 :=
      tsSet_execOk (Δ1 := 148 + (idx - 0) * 210 + condE.memCost)
        (Δ2 := 148 + idx * 210 + 18 + 46) (fun s ⟨hf, b0, b1, b2, b3, hprev⟩ => by
        have hmC : eDst.memCost = 36 := rfl
        have htC : eDst.timeCost ≤ 20 := by decide
        have hsf : eDst.safe cfg witBits s.mem env0 := by
          dsimp only [eDst, MiniExpr.safe, MiniBinSafe, MiniExpr.eval, miniBinEval, env0, tsEmitEnv]
          simp only [isMiniBinOp, or_true, true_or, true_and, h4W, h1W]; omega
        have := hf.2.2; dsimp only [tsEmitBodyMem] at hs0Max
        have hExp : 148 + (idx - 0) * 210 + condE.memCost + 36 + 14 ≤ tsEmitBodyMem lHalf := by
          dsimp only [tsEmitBodyMem]; rw [hcMem]; omega
        refine ⟨env0, hf, hsf, by omega, by omega, fun s' hf' hfr => ?_⟩
        have hev : eDst.eval cfg witBits s.mem env0 = dst := by
          dsimp only [eDst, MiniExpr.eval, miniBinEval, dst, env0, tsEmitEnv]
        have hupd : Function.update env0 8 dst = env1 := by funext j; fin_cases j <;> rfl
        rw [hev, hupd] at hf'
        have hk := hKeepFrame (hEqFp hf hfr) ⟨b0, b1, b2, b3, hprev⟩
        exact ⟨mutFrameInv_mono_delta (by rw [hcMem, hmC]; omega) hf', hk⟩)
        (by simp [eDst, MiniExpr.memCost]; omega)
    let P2 := fun s =>
      MutFrameInv cfg Mut (tsEmitMutOf argsL) dataBits witBits fp 10 s0 env2 vs cs
        (148 + idx * 210 + 18 + 74) s ∧
      s.mem.getD (opsPtr + 4 * curLen) 0 = 2 ∧ s.mem.getD (opsPtr + 4 * curLen + 1) 0 = j1 ∧
      s.mem.getD (opsPtr + 4 * curLen + 2) 0 = j2 ∧ s.mem.getD (opsPtr + 4 * curLen + 3) 0 = mask ∧
      ∀ i, i < idx →
        s.mem.getD (opsPtr + 4 * (curLen + 1 + i)) 0 = 3 ∧
        s.mem.getD (opsPtr + 4 * (curLen + 1 + i) + 1) 0 = curLen + i ∧
        s.mem.getD (opsPtr + 4 * (curLen + 1 + i) + 2) 0 = i ∧
        s.mem.getD (opsPtr + 4 * (curLen + 1 + i) + 3) 0 = lHalf
    have hS2 : MiniStateOk lib (tsSet (K := 10) 9 (.bin .add (.var 1) (.var 7))) cfg dataBits
        witBits P1 P2 14 :=
      tsSet_execOk (Δ1 := 148 + idx * 210 + 18 + 46) (Δ2 := 148 + idx * 210 + 18 + 74)
        (fun s ⟨hf, b0, b1, b2, b3, hprev⟩ => by
        have hmC : (MiniExpr.bin .add (.var 1) (.var 7) : MiniExpr 10).memCost = 18 := rfl
        have htC : (MiniExpr.bin .add (.var 1) (.var 7) : MiniExpr 10).timeCost = 9 := rfl
        have hsf : (MiniExpr.bin .add (.var 1) (.var 7) : MiniExpr 10).safe
            cfg witBits s.mem env1 :=
          ⟨by simp [isMiniBinOp], trivial, trivial,
            by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval, env1, tsEmitEnv]; omega⟩
        have := hf.2.2; dsimp only [tsEmitBodyMem] at hs0Max
        have hExp : 148 + idx * 210 + 18 + 46 + 18 + 14 ≤ tsEmitBodyMem lHalf := by
          dsimp only [tsEmitBodyMem]; omega
        refine ⟨env1, hf, hsf, by omega, by omega, fun s' hf' hfr => ?_⟩
        have hev : (MiniExpr.bin .add (.var 1) (.var 7) : MiniExpr 10).eval cfg witBits s.mem
            env1 = curLen + idx := rfl
        have hupd : Function.update env1 9 (curLen + idx) = env2 := by
          funext j; fin_cases j <;> rfl
        rw [hev, hupd] at hf'
        exact ⟨hf', hKeepFrame (hEqFp hf hfr) ⟨b0, b1, b2, b3, hprev⟩⟩)
        (by simp [MiniExpr.memCost])
    let P3 := fun s =>
      MutFrameInv cfg Mut (tsEmitMutOf argsL) dataBits witBits fp 10 s0 env2 vs cs
        (148 + idx * 210 + 18 + 148) s ∧
      s.mem.getD (opsPtr + 4 * curLen) 0 = 2 ∧ s.mem.getD (opsPtr + 4 * curLen + 1) 0 = j1 ∧
      s.mem.getD (opsPtr + 4 * curLen + 2) 0 = j2 ∧ s.mem.getD (opsPtr + 4 * curLen + 3) 0 = mask ∧
      ∀ i, i < idx + 1 →
        s.mem.getD (opsPtr + 4 * (curLen + 1 + i)) 0 = 3 ∧
        s.mem.getD (opsPtr + 4 * (curLen + 1 + i) + 1) 0 = curLen + i ∧
        s.mem.getD (opsPtr + 4 * (curLen + 1 + i) + 2) 0 = i ∧
        s.mem.getD (opsPtr + 4 * (curLen + 1 + i) + 3) 0 = lHalf
    have hS3 : MiniStateOk lib (tsStore4Prog (K := 10) 8 (.const 3) (.var 9) (.var 7) (.var 2))
        cfg dataBits witBits P2 P3 86 :=
      tsStore4_execOk (mc0 := 2) (mc1 := 8) (mc2 := 8) (mc3 := 8) (rfl) (rfl) (rfl) (rfl)
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
        (fun s ⟨hf, b0, b1, b2, b3, hprev⟩ => by
          have hlenS : dst + 3 < s.mem.length := hPresOrig (by omega) (by omega) hf.2.1
          have := hf.2.2; dsimp only [tsEmitBodyMem] at hs0Max
          have hExp : 148 + idx * 210 + 18 + 74 + 92 ≤ tsEmitBodyMem lHalf := by
            dsimp only [tsEmitBodyMem]; omega
          refine ⟨env2, dst, hf, rfl, fun u hu => ?_, by omega, by omega, by omega, h3W,
            trivial, trivial, trivial, by omega, fun s' hf' hfr _ g0 g1 g2 g3 => ?_⟩
          · have hm := hMutSlot (dst + u) (by
            dsimp only [tsEmitMutOf, argsL]
            simp only [List.getD_cons_succ, List.getD_cons_zero]; exact ⟨by omega, by omega⟩)
            exact ⟨hm.1, hm.2.2.2, Or.inl hm.2.1⟩
          · have hEqDst : ∀ a, opsPtr + 4 * curLen ≤ a → a < dst →
                s'.mem.getD a 0 = s.mem.getD a 0 := fun a ha1 ha2 => by
              have hm := hMutSlot a (by
                dsimp only [tsEmitMutOf, argsL]
                simp only [List.getD_cons_succ, List.getD_cons_zero]; exact ⟨ha1, by omega⟩)
              have hlA := hPresOrig ha1 (by omega) hf.2.1
              have hg := hfr.2 a hlA (by omega) hm.2.2.1
              rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
            have hk := hKeepFrame hEqDst ⟨b0, b1, b2, b3, hprev⟩
            refine ⟨mutFrameInv_mono_delta (by omega) hf', hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1,
              fun i hi => ?_⟩
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
            · exact hk.2.2.2.2 i hlt
            · exact ⟨g0, g1, g2, g3⟩)
    have hS4 : MiniStateOk lib (tsSet (K := 10) 7 (.bin .add (.var 7) (.const 1)))
        cfg dataBits witBits P3 (LoopInv (idx + 1) (148 + (idx + 1 - 0) * 210)) 11 :=
      tsSet_execOk (Δ1 := 148 + idx * 210 + 18 + 148) (Δ2 := 148 + (idx + 1 - 0) * 210)
        (fun s ⟨hf, b0, b1, b2, b3, hprev⟩ => by
        have hmC : (MiniExpr.bin .add (.var 7) (.const 1) : MiniExpr 10).memCost = 12 := rfl
        have htC : (MiniExpr.bin .add (.var 7) (.const 1) : MiniExpr 10).timeCost = 6 := rfl
        have hsf : (MiniExpr.bin .add (.var 7) (.const 1) : MiniExpr 10).safe
            cfg witBits s.mem env2 :=
          ⟨by simp [isMiniBinOp], trivial, h1W,
            by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval, env2, tsEmitEnv]; omega⟩
        have := hf.2.2; dsimp only [tsEmitBodyMem] at hs0Max
        have hExp : 148 + idx * 210 + 18 + 148 + 12 + 14 ≤ tsEmitBodyMem lHalf := by
          dsimp only [tsEmitBodyMem]; omega
        refine ⟨env2, hf, hsf, by omega, by omega, fun s' hf' hfr => ?_⟩
        have hev : (MiniExpr.bin .add (.var 7) (.const 1) : MiniExpr 10).eval cfg witBits s.mem
            env2 = idx + 1 := rfl
        have hupd : Function.update env2 7 (idx + 1) = env3 := by
          funext j; fin_cases j <;> rfl
        rw [hev, hupd] at hf'
        have hk : s'.mem.getD (opsPtr + 4 * curLen) 0 = 2 ∧
            s'.mem.getD (opsPtr + 4 * curLen + 1) 0 = j1 ∧
            s'.mem.getD (opsPtr + 4 * curLen + 2) 0 = j2 ∧
            s'.mem.getD (opsPtr + 4 * curLen + 3) 0 = mask ∧
            ∀ i, i < idx + 1 →
              s'.mem.getD (opsPtr + 4 * (curLen + 1 + i)) 0 = 3 ∧
              s'.mem.getD (opsPtr + 4 * (curLen + 1 + i) + 1) 0 = curLen + i ∧
              s'.mem.getD (opsPtr + 4 * (curLen + 1 + i) + 2) 0 = i ∧
              s'.mem.getD (opsPtr + 4 * (curLen + 1 + i) + 3) 0 = lHalf := by
          have hd : ∀ a, opsPtr + 4 * curLen ≤ a → a ≤ dst + 3 →
              s'.mem.getD a 0 = s.mem.getD a 0 := fun a ha1 ha2 => by
            have hm := hMutSlot a (by
              dsimp only [tsEmitMutOf, argsL]
              simp only [List.getD_cons_succ, List.getD_cons_zero]; exact ⟨ha1, by omega⟩)
            have hlA := hPresOrig ha1 (by omega) hf.2.1
            have hg := hfr.2 a hlA hm.2.2.2 hm.2.2.1
            rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
          refine ⟨by rw [hd _ le_rfl (by omega), b0],
            by rw [hd _ (by omega) (by omega), b1],
            by rw [hd _ (by omega) (by omega), b2],
            by rw [hd _ (by omega) (by omega), b3], fun i hi => ?_⟩
          exact ⟨by rw [hd _ (by omega) (by omega), (hprev i hi).1],
            by rw [hd _ (by omega) (by omega), (hprev i hi).2.1],
            by rw [hd _ (by omega) (by omega), (hprev i hi).2.2.1],
            by rw [hd _ (by omega) (by omega), (hprev i hi).2.2.2]⟩
        have hE3 : env3 = tsEmitEnv opsPtr curLen lHalf j1 j2 mask (opsPtr + 4 * curLen)
            (idx + 1) (if idx + 1 = 0 then 0 else opsPtr + 4 * (curLen + (idx + 1)))
            (if idx + 1 = 0 then 0 else curLen + (idx + 1 - 1)) := by
          dsimp only [env3, dst]; simp [Nat.add_assoc, Nat.add_comm 1 idx]
        rw [hE3] at hf'
        exact ⟨mutFrameInv_mono_delta (by rw [hmC]; omega) hf', hk⟩)
        (by dsimp only [MiniExpr.memCost]; omega)
    intro c_; exact miniStateOk_mono (c' := 140) (fun _ h => h) (fun _ h => h) (by decide)
      (miniStateOk_seq hS1 (miniStateOk_seq hS2 (miniStateOk_seq hS3 hS4)))
  have hWhile : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
    tsWhile_lt_execOk (lib := lib) (stepBlk := stepBlk) (cfg := cfg)
    (Mut := Mut) (OrigMut := tsEmitMutOf argsL) (dataBits := dataBits) (witBits := witBits)
    (fp := fp) (K := 10) (s0 := s0) (vs := vs) (cs := cs) (rI := 7) (rLim := 2)
    (startIdx := 0) (lim := lHalf) (Δ0 := 148) (stepMem := 210) (stepTime := 140)
    LoopInv (Nat.zero_le lHalf)
    (fun idx Δ s _ _ hΔ ⟨hf, _⟩ => by
      have := hf.2.2; dsimp only [tsEmitBodyMem] at hs0Max
      refine ⟨_, rfl, rfl, hf, by rw [hcMem]; omega⟩)
    (fun idx Δ s s1 _ _ ⟨hf, b0, b1, b2, b3, hprev⟩ hfr _ hmfL => by
      have hlenS : opsPtr + 4 * (curLen + 1 + lHalf) < s.mem.length :=
        hPresOrig (by omega) (by omega) hf.2.1
      have hd : ∀ a, opsPtr + 4 * curLen ≤ a → a < opsPtr + 4 * (curLen + 1 + lHalf) →
          s1.mem.getD a 0 = s.mem.getD a 0 := fun a ha1 ha2 => by
        have hm := hMutSlot a (by
          dsimp only [tsEmitMutOf, argsL]
          simp only [List.getD_cons_succ, List.getD_cons_zero]; exact ⟨ha1, ha2⟩)
        have hg := hfr.2 a (by omega) (fun h => h) hm.2.2.1
        rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
      refine ⟨hmfL _ hf, by rw [hd _ le_rfl (by omega), b0],
        by rw [hd _ (by omega) (by omega), b1],
        by rw [hd _ (by omega) (by omega), b2],
        by rw [hd _ (by omega) (by omega), b3], fun i hi => ?_⟩
      exact ⟨by rw [hd _ (by omega) (by omega), (hprev i hi).1],
        by rw [hd _ (by omega) (by omega), (hprev i hi).2.1],
        by rw [hd _ (by omega) (by omega), (hprev i hi).2.2.1],
        by rw [hd _ (by omega) (by omega), (hprev i hi).2.2.2]⟩)
    (fun idx Δ s p ⟨hf, rest⟩ => ⟨mutFrameInv_with_pc p hf, rest⟩)
    hStep
  let retE : MiniExpr 10 := .bin .add (.var 1) (.bin .add (.const 1) (.var 2))
  have hRet : MiniStateOk lib (seqMini (retE.compile 0) freeFrameProg) cfg dataBits witBits
      (LoopInv lHalf (148 + (lHalf - 0) * 210 + condE.memCost))
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => tsEmitMutOf argsL a ∨ (fp ≤ a ∧ a < fp + 10)) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + tsEmitBodyMem lHalf ∧
        TSEmitPost cfg orig.mem argsL s'.mem res)
      13 := by
    have hrM : retE.memCost = 22 := rfl
    have hrT : retE.timeCost = 11 := rfl
    intro c_; refine miniStateOk_mono (fun _ h => h) (fun s' ⟨res, hok, hfr, hml', hp'⟩ =>
        ⟨res, hok, hfr,
          by dsimp only [tsEmitBodyMem] at hml' ⊢; rw [hrM, hcMem] at hml'; omega, hp'⟩)
      (by omega)
      (mutStateOk_returnExpr_shrink (lib := lib) (cfg := cfg) (Mut := Mut)
        (OrigMut := tsEmitMutOf argsL) (OuterMut := Mut) (dataBits := dataBits)
        (witBits := witBits) (fp := fp) (K := 10) (s0 := s0) (vs := vs) (cs := cs)
        (e := retE) (P := LoopInv lHalf (148 + (lHalf - 0) * 210 + condE.memCost))
        (envOf := readEnv fp 10) (Δ := 148 + (lHalf - 0) * 210 + condE.memCost)
        (PostMem := fun _ _ m' r' => TSEmitPost cfg orig.mem argsL m' r')
        (args := argsL) (fun _ h => h) hMutB
        (fun s ⟨hf, _⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hsf : retE.safe cfg witBits s.mem
              (tsEmitEnv opsPtr curLen lHalf j1 j2 mask (opsPtr + 4 * curLen) lHalf
                (if lHalf = 0 then 0 else opsPtr + 4 * (curLen + lHalf))
                (if lHalf = 0 then 0 else curLen + (lHalf - 1))) :=
            ⟨by simp [isMiniBinOp], trivial,
              ⟨by simp [isMiniBinOp], h1W, trivial,
                by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval, tsEmitEnv]; omega⟩,
              by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval, tsEmitEnv]; omega⟩
          have := hf.2.2; dsimp only [tsEmitBodyMem] at hs0Max
          exact ⟨hf, hsf, by omega⟩)
        (fun s s' ⟨hf, b0, b1, b2, b3, hprev⟩ hfrTot hfrS _ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hev : retE.eval cfg witBits s.mem
              (tsEmitEnv opsPtr curLen lHalf j1 j2 mask (opsPtr + 4 * curLen) lHalf
                (if lHalf = 0 then 0 else opsPtr + 4 * (curLen + lHalf))
                (if lHalf = 0 then 0 else curLen + (lHalf - 1))) = curLen + (1 + lHalf) := rfl
          rw [hev]
          have hlenS := hPresOrig (by omega) le_rfl hf.2.1
          have hlenS' := le_trans hlenS hfrS.1
          have hd : ∀ a, opsPtr + 4 * curLen ≤ a → a < opsPtr + 4 * (curLen + 1 + lHalf) →
              s'.mem.getD a 0 = s.mem.getD a 0 := fun a ha1 ha2 => by
            have hm := hMutSlot a (by
              dsimp only [tsEmitMutOf, argsL]
              simp only [List.getD_cons_succ, List.getD_cons_zero]; exact ⟨ha1, ha2⟩)
            have hg := hfrS.2 a (by omega) (fun h => h) hm.2.2.1
            rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
          refine ⟨opsPtr, curLen, lHalf, j1, j2, mask, rfl, by congr 1; omega,
            fun t0 t1 t2 t3 hmk => ?_⟩
          refine ⟨hBivOp s'.mem t0 t1 t2 t3 hmk hlenS'
              (by rw [hd _ le_rfl (by omega), b0]) (by rw [hd _ (by omega) (by omega), b1])
              (by rw [hd _ (by omega) (by omega), b2]) (by rw [hd _ (by omega) (by omega), b3]),
            fun i hi => hFoldOp s'.mem i hi hlenS'
              (by rw [hd _ (by omega) (by omega), (hprev i hi).1])
              (by rw [hd _ (by omega) (by omega), (hprev i hi).2.1])
              (by rw [hd _ (by omega) (by omega), (hprev i hi).2.2.1])
              (by rw [hd _ (by omega) (by omega), (hprev i hi).2.2.2])⟩))
  have hSeq : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
    miniStateOk_seq hBase (miniStateOk_seq hStBiv
    (miniStateOk_seq hInitIdx (miniStateOk_seq hWhile hRet)))
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h)
    (by dsimp only [bodyTime, tsEmitBodyTime]; rw [hcTime]; simp; omega) hSeq)
    hext hc hrel hlen hpc hf0 hcont
end TSEmitFoldedBivar
section T5ScheduleSubroutine
def tsRK : Fin 24 := 0
def tsRLQ : Fin 24 := 1
def tsRCfg : Fin 24 := 2
def tsRLH : Fin 24 := 3
def tsRB : Fin 24 := 4
def tsRHdr : Fin 24 := 5
def tsRNG : Fin 24 := 6
def tsROW : Fin 24 := 7
def tsRGP : Fin 24 := 8
def tsRSVW : Fin 24 := 9
def tsRSUW : Fin 24 := 10
def tsROps : Fin 24 := 11
def tsRCur : Fin 24 := 12
def tsRSt : Fin 24 := 13
def tsRIdx : Fin 24 := 14
def tsRSub : Fin 24 := 15
def tsRT0 : Fin 24 := 16
def tsRT1 : Fin 24 := 17
def tsRT2 : Fin 24 := 18
def tsRT3 : Fin 24 := 19
def tsRT4 : Fin 24 := 20
def tsRT5 : Fin 24 := 21
def tsRJTot : Fin 24 := 22
def tsROut : Fin 24 := 23
def tsWireStageExpr (wE : MiniExpr 24) : MiniExpr 24 :=
  let base := MiniExpr.bin .add (.const 2) (.var tsRLH)
  let c := MiniExpr.bin .lt wE base
  let big := MiniExpr.bin .sub
    (.bin .add base (.bin .mul (.bin .add (.bin .sub wE base) (.const 1))
      (.bin .add (.const 1) (.var tsRLH)))) (.const 1)
  .bin .add (.bin .mul c wE) (.bin .mul (.bin .sub (.const 1) c) big)
def tsAppendOpProg (e0 e1 e2 e3 : MiniExpr 24) : List MiniInstr :=
  tsSeqs [
    tsSet tsRT4 (.bin .add (.var tsROps) (.bin .mul (.const 4) (.var tsRCur))),
    tsStore4Prog tsRT4 e0 e1 e2 e3,
    tsSet tsRCur (.bin .add (.var tsRCur) (.const 1))]
def tsFillSwapProg (arrReg lo1Reg hi1Reg : Fin 24) : List MiniInstr :=
  let in1E : MiniExpr 24 := .bin .mul
    (.bin .sub (.const 1) (.bin .lt (.var tsRIdx) (.var lo1Reg)))
    (.bin .lt (.var tsRIdx) (.var hi1Reg))
  let in2E : MiniExpr 24 := .bin .mul
    (.bin .sub (.const 1) (.bin .lt (.var tsRIdx) (.var tsRT2)))
    (.bin .lt (.var tsRIdx) (.var tsRLH))
  let valE : MiniExpr 24 := .bin .add
    (.bin .add
      (.bin .mul (.var tsRT3)
        (.bin .add (.var tsRT2) (.bin .sub (.var tsRIdx) (.var lo1Reg))))
      (.bin .mul (.var tsRT4)
        (.bin .add (.var lo1Reg) (.bin .sub (.var tsRIdx) (.var tsRT2)))))
    (.bin .mul (.bin .sub (.const 1) (.bin .add (.var tsRT3) (.var tsRT4))) (.var tsRIdx))
  tsSeqs [
    tsSet tsRIdx (.const 0),
    whileMini ((MiniExpr.bin .lt (.var tsRIdx) (.var tsRB) : MiniExpr 24).compile 0)
      (tsSeqs [
        tsSet tsRT3 in1E,
        tsSet tsRT4 in2E,
        tsSet tsRT5 valE,
        tsStore (.bin .add (.var arrReg) (.var tsRIdx)) (.var tsRT5),
        tsSet tsRIdx (.bin .add (.var tsRIdx) (.const 1))])]
def tsP0Body (qBuildOff : ℕ) : List MiniInstr :=
  let callQ := tsCall qBuildOff tsRHdr [.var tsRK]
  let ldNG := tsSet tsRNG (.load (.var tsRHdr))
  let ldOW := tsSet tsROW (.load (.bin .add (.var tsRHdr) (.const 1)))
  let ldGP := tsSet tsRGP (.load (.bin .add (.var tsRHdr) (.const 2)))
  let sLQ := tsSet tsRLQ (.clog2 (.bin .add (.var tsRK) (.const 2)))
  let sCfg := tsSet tsRCfg (.bin .add (.bin .add (.const 1) (.bin .mul (.const 4) (.var tsRLQ)))
    (.bin .add (.bin .mul (.const 2) (.bin .add (.var tsRK) (.const 1)))
      (.bin .add (.var tsRK) (.const 1))))
  let sLH := tsSet tsRLH (.bin .add (.bin .mul (.const 2) (.var tsRK))
    (.bin .mul (.const 3) (.var tsRCfg)))
  let sB := tsSet tsRB (.bin .mul (.const 2) (.var tsRLH))
  let sT0 := tsSet tsRT0 (.bin .add (.bin .add (.const 2) (.var tsRLH))
    (.bin .mul (.var tsRNG) (.bin .add (.const 1) (.var tsRLH))))
  let sT1 := tsSet tsRT1 (.bin .mul (.bin .add (.var tsRK) (.const 1))
    (.bin .add (.bin .add (.const 3) (.var tsRLH))
      (.bin .mul (.var tsRCfg) (.bin .add (.const 3) (.var tsRLH)))))
  let sJ := tsSet tsRJTot (.bin .add (.bin .add (.var tsRT0) (.var tsRT1))
    (.bin .add (.bin .add (.bin .add (.const 1) (.var tsRCfg)) (.var tsRCfg)) (.var tsRK)))
  let alSVW := tsAlloc tsRSVW (.var tsRB)
  let alSUW := tsAlloc tsRSUW (.var tsRB)
  let alOps := tsAlloc tsROps (.bin .add (.bin .mul (.const 4) (.var tsRJTot)) (.const 1))
  let alOut := tsAlloc tsROut (.const 2)
  let stOut0 := tsStore (.var tsROut) (.var tsRJTot)
  let stOut1 := tsStore (.bin .add (.var tsROut) (.const 1)) (.var tsROps)
  let sU := tsSet tsRT0 (.bin .mul (.const 2) (.var tsRK))
  let sV := tsSet tsRT1 (.bin .add (.var tsRT0) (.var tsRCfg))
  let sW := tsSet tsRT2 (.bin .add (.var tsRT1) (.var tsRCfg))
  let fVW := tsFillSwapProg tsRSVW tsRT1 tsRT2
  let fUW := tsFillSwapProg tsRSUW tsRT0 tsRT1
  let sCur := tsSet tsRCur (.const 0)
  tsSeqs [callQ, ldNG, ldOW, ldGP, sLQ, sCfg, sLH, sB, sT0, sT1, sJ, alSVW, alSUW,
    alOps, alOut, stOut0, stOut1, sU, sV, sW, fVW, fUW, sCur]
def tsP1Body (tsEmitOff : ℕ) : List MiniInstr :=
  let cF := tsAppendOpProg (.const 0) (.const 0) (.const 0) (.const 0)
  let cT := tsAppendOpProg (.const 0) (.const 1) (.const 0) (.const 0)
  let lpIn := tsSeqs [
    tsSet tsRIdx (.const 0),
    whileMini ((MiniExpr.bin .lt (.var tsRIdx) (.var tsRLH) : MiniExpr 24).compile 0)
      (tsSeqs [
        tsAppendOpProg (.const 1) (.var tsRIdx) (.const 0) (.const 0),
        tsSet tsRIdx (.bin .add (.var tsRIdx) (.const 1))])]
  let lpG := tsSeqs [
    tsSet tsRIdx (.const 0),
    whileMini ((MiniExpr.bin .lt (.var tsRIdx) (.var tsRNG) : MiniExpr 24).compile 0)
      (tsSeqs [
        tsSet tsRT0 (.load (.bin .add (.var tsRGP) (.bin .mul (.const 3) (.var tsRIdx)))),
        tsSet tsRT1 (.load (.bin .add (.bin .add (.var tsRGP)
          (.bin .mul (.const 3) (.var tsRIdx))) (.const 1))),
        tsSet tsRT2 (.load (.bin .add (.bin .add (.var tsRGP)
          (.bin .mul (.const 3) (.var tsRIdx))) (.const 2))),
        tsSet tsRT3 (tsWireStageExpr (.var tsRT0)),
        tsSet tsRT5 (tsWireStageExpr (.var tsRT1)),
        tsCall tsEmitOff tsRCur
          [.var tsROps, .var tsRCur, .var tsRLH, .var tsRT3, .var tsRT5, .var tsRT2],
        tsSet tsRIdx (.bin .add (.var tsRIdx) (.const 1))])]
  let sR0 := tsSet tsRSt (tsWireStageExpr (.var tsROW))
  tsSeqs [cF, cT, lpIn, lpG, sR0]
def tsP2Body (tsEmitOff : ℕ) : List MiniInstr :=
  let innerLp := tsSeqs [
    tsSet tsRSub (.const 0),
    whileMini ((MiniExpr.bin .lt (.var tsRSub) (.var tsRCfg) : MiniExpr 24).compile 0)
      (tsSeqs [
        tsSet tsRT2 (.bin .add (.bin .add (.bin .mul (.const 2) (.var tsRK))
          (.bin .mul (.const 2) (.var tsRCfg))) (.var tsRSub)),
        tsSet tsRT0 (.var tsRCur),
        tsAppendOpProg (.const 5) (.var tsRSt) (.var tsRT2) (.const 0),
        tsSet tsRT1 (.var tsRCur),
        tsAppendOpProg (.const 5) (.var tsRSt) (.var tsRT2) (.const 1),
        tsCall tsEmitOff tsRCur
          [.var tsROps, .var tsRCur, .var tsRLH, .var tsRT0, .var tsRT1, .const 14],
        tsSet tsRSt (.bin .sub (.var tsRCur) (.const 1)),
        tsSet tsRSub (.bin .add (.var tsRSub) (.const 1))])]
  let outerStep := tsSeqs [
    tsSet tsRT0 (.var tsRCur),
    tsAppendOpProg (.const 4) (.var tsRSt) (.var tsRSVW) (.var tsRB),
    tsSet tsRT1 (.var tsRCur),
    tsAppendOpProg (.const 4) (.var tsRSt) (.var tsRSUW) (.var tsRB),
    tsCall tsEmitOff tsRCur
      [.var tsROps, .var tsRCur, .var tsRLH, .var tsRT0, .var tsRT1, .const 8],
    tsSet tsRSt (.bin .sub (.var tsRCur) (.const 1)),
    innerLp,
    tsSet tsRIdx (.bin .add (.var tsRIdx) (.const 1))]
  tsSeqs [
    tsSet tsRIdx (.const 0),
    tsSet tsRT5 (.bin .add (.var tsRK) (.const 1)),
    whileMini ((MiniExpr.bin .lt (.var tsRIdx) (.var tsRT5) : MiniExpr 24).compile 0) outerStep]
def tsP3Body : List MiniInstr :=
  let sU0 := tsSet tsRT0 (.bin .mul (.const 2) (.var tsRK))
  let pU0 := tsAppendOpProg (.const 5) (.var tsRSt) (.var tsRT0) (.const 0)
  let lpU := tsSeqs [
    tsSet tsRIdx (.const 0),
    whileMini ((MiniExpr.bin .lt (.var tsRIdx) (.var tsRCfg) : MiniExpr 24).compile 0)
      (tsSeqs [
        tsAppendOpProg (.const 5) (.bin .sub (.var tsRCur) (.const 1))
          (.bin .add (.var tsRT0) (.var tsRIdx)) (.const 0),
        tsSet tsRIdx (.bin .add (.var tsRIdx) (.const 1))])]
  let sV0 := tsSet tsRT1 (.bin .add (.var tsRT0) (.var tsRCfg))
  let pV0 := tsAppendOpProg (.const 5) (.bin .sub (.var tsRCur) (.const 1)) (.var tsRT1) (.const 1)
  let lpV := tsSeqs [
    tsSet tsRIdx (.const 1),
    whileMini ((MiniExpr.bin .lt (.var tsRIdx) (.var tsRCfg) : MiniExpr 24).compile 0)
      (tsSeqs [
        tsAppendOpProg (.const 5) (.bin .sub (.var tsRCur) (.const 1))
          (.bin .add (.var tsRT1) (.var tsRIdx)) (.const 0),
        tsSet tsRIdx (.bin .add (.var tsRIdx) (.const 1))])]
  let lpX := tsSeqs [
    tsSet tsRIdx (.const 0),
    whileMini ((MiniExpr.bin .lt (.var tsRIdx) (.var tsRK) : MiniExpr 24).compile 0)
      (tsSeqs [
        tsAppendOpProg (.const 6) (.bin .sub (.var tsRCur) (.const 1))
          (.bin .add (.var tsRK) (.var tsRIdx)) (.const 0),
        tsSet tsRIdx (.bin .add (.var tsRIdx) (.const 1))])]
  let ret := seqMini ((MiniExpr.var tsROut : MiniExpr 24).compile 0) freeFrameProg
  tsSeqs [sU0, pU0, lpU, sV0, pV0, lpV, lpX, ret]
def t5ScheduleBody (qBuildOff tsEmitOff : ℕ) : List MiniInstr :=
  tsSeqs [tsP0Body qBuildOff, tsP1Body tsEmitOff, tsP2Body tsEmitOff, tsP3Body]
def t5ScheduleCode (qBuildOff tsEmitOff : ℕ) : List MiniInstr :=
  seqMini (allocFrameProg 1 24) (t5ScheduleBody qBuildOff tsEmitOff)

def t5BodyMem (k : ℕ) : ℕ := 26000000 * (k + 2) ^ 4
def t5BodyTime (k : ℕ) : ℕ := 26000000 * (k + 2) ^ 4
def t5Mem (k : ℕ) : ℕ := 24 + 4 + 14 * 1 + t5BodyMem k
def t5Time (k : ℕ) : ℕ := 2 + 6 * 1 + t5BodyTime k

def T5SchedulePre (cfg : MiniCfg) (args : List ℕ) : Prop :=
  ∃ k, args = [k] ∧ 2 ^ 28 * (k + 2) ^ 4 < 2 ^ cfg.W

def T5SchedulePost (cfg : MiniCfg) (m0 args mem res : List ℕ) : Prop :=
  ∃ k outPtr opsPtr, args = [k] ∧ res = [outPtr] ∧ m0.length ≤ outPtr ∧ m0.length ≤ opsPtr ∧
    ArrOk cfg mem outPtr [(t5Schedule k).length, opsPtr] ∧
    T5OpsMemOk cfg mem opsPtr (t5Schedule k) ∧
    ∀ j (hj : j < (t5Schedule k).length) jP mI,
      (t5Schedule k)[j] = T5StageOp.rebind jP mI → m0.length ≤ mem.getD (opsPtr + 4 * j + 2) 0

theorem t5SchedulePost_frame {cfg : MiniCfg} {m0 m1 m2 : MiniState} {args res : List ℕ}
    (h01 : MemFrame cfg.M (fun _ => False) m0 m1)
    (h12 : MemFrame cfg.M (fun _ => False) m1 m2)
    (hp : T5SchedulePost cfg m1.mem args m1.mem res) :
    T5SchedulePost cfg m0.mem args m2.mem res := by
  rcases hp with ⟨k, outP, opsP, ha, hr, ho, hop, harr, hops, hreb⟩
  refine ⟨k, outP, opsP, ha, hr, le_trans h01.1 ho, le_trans h01.1 hop, arrOk_frameFalse h12 harr,
    t5OpsMemOk_frameFalse h12 hops, fun j hj jP mI heq => ?_⟩
  have hm := hops.2.2 j hj
  have hg := h12.2 (opsP + 4 * j + 2) (by have := hm.1; omega) (fun x => x)
    (hm.2.2.1 2 (by decide)).1
  have heqG : m2.mem.getD (opsP + 4 * j + 2) 0 = m1.mem.getD (opsP + 4 * j + 2) 0 := by
    rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
  rw [heqG]
  exact le_trans h01.1 (hreb j hj jP mI heq)

theorem t5SchedulePost_frameDisj {cfg : MiniCfg} {fp K : ℕ} {m1 m2 : MiniState} {m0 : List ℕ}
    {args res : List ℕ} (hfp : fp + K ≤ m0.length)
    (hfr : MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) m1 m2)
    (hp : T5SchedulePost cfg m0 args m1.mem res) :
    T5SchedulePost cfg m0 args m2.mem res := by
  rcases hp with ⟨k, outP, opsP, ha, hr, ho, hop, harr, hops, hreb⟩
  refine ⟨k, outP, opsP, ha, hr, ho, hop,
    arrOk_frameDisj hfr (fun j hj => by omega) harr,
    ⟨hops.1, hops.2.1, fun j hj => ?_⟩, fun j hj jP mI heq => ?_⟩
  · refine t5OpMemOk_frameDisj hfr (fun a hbd => by omega) (fun jP mI heq u hu => ?_)
      (hops.2.2 j hj)
    have hre := hreb j hj jP mI heq
    omega
  · have hm := hops.2.2 j hj
    have hg := hfr.2 (opsP + 4 * j + 2) (by have := hm.1; omega) (by omega)
      (hm.2.2.1 2 (by decide)).1
    have heqG : m2.mem.getD (opsP + 4 * j + 2) 0 = m1.mem.getD (opsP + 4 * j + 2) 0 := by
      rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
    rw [heqG]
    exact hreb j hj jP mI heq
private structure TSMeta where
  k : ℕ
  lQ : ℕ
  cfgBits : ℕ
  lHalf : ℕ
  b : ℕ
  hdrPtr : ℕ
  numGates : ℕ
  outWire : ℕ
  gatesPtr : ℕ
  swapVWPtr : ℕ
  swapUWPtr : ℕ
  opsPtr : ℕ
  J : ℕ
  outPtr : ℕ
private structure TSFixed (cfg : MiniCfg) (mt : TSMeta) : Prop where
  hlQ : mt.lQ = tsLQ mt.k
  hcfg : mt.cfgBits = tsCfgBits mt.k
  hlH : mt.lHalf = tsLHalf mt.k
  hb : mt.b = tsB mt.k
  hgs : (buildQStepCircuit mt.k).1.length = mt.numGates
  how : (buildQStepCircuit mt.k).2 = mt.outWire
  hJ : mt.J = tsSchedLen mt.k mt.numGates
  hW : 2 ^ 28 * (mt.k + 2) ^ 4 < 2 ^ cfg.W
  hOrd0 : mt.gatesPtr + 3 * mt.numGates ≤ mt.swapVWPtr
  hOrd1 : mt.swapVWPtr + mt.b ≤ mt.swapUWPtr
  hOrd2 : mt.swapUWPtr + mt.b ≤ mt.opsPtr
  hOrd3 : mt.opsPtr + 4 * mt.J + 1 ≤ mt.outPtr
private theorem tsFixed_cfgBits_ge {cfg : MiniCfg} {mt : TSMeta} (hfx : TSFixed cfg mt) :
    1 ≤ mt.cfgBits := by rw [hfx.hcfg]; exact tsCfgBits_ge mt.k
private theorem tsFixed_cfgBits_le {cfg : MiniCfg} {mt : TSMeta} (hfx : TSFixed cfg mt) :
    mt.cfgBits ≤ 7 * (mt.k + 2) := by rw [hfx.hcfg]; exact tsCfgBits_le mt.k
private theorem tsFixed_lHalf_le {cfg : MiniCfg} {mt : TSMeta} (hfx : TSFixed cfg mt) :
    mt.lHalf ≤ 23 * (mt.k + 2) := by rw [hfx.hlH]; exact tsLHalf_le mt.k
private theorem tsFixed_b_le {cfg : MiniCfg} {mt : TSMeta} (hfx : TSFixed cfg mt) :
    mt.b ≤ 46 * (mt.k + 2) := by rw [hfx.hb]; exact tsB_le mt.k
private theorem tsFixed_numGates_le {cfg : MiniCfg} {mt : TSMeta} (hfx : TSFixed cfg mt) :
    mt.numGates ≤ 4096 * (mt.k + 2) ^ 3 := by
  rw [← hfx.hgs]; exact buildQStepCircuit_gates_le mt.k
private theorem tsFixed_J_le {cfg : MiniCfg} {mt : TSMeta} (hfx : TSFixed cfg mt) :
    mt.J ≤ 100000 * (mt.k + 2) ^ 4 := by
  rw [hfx.hJ, ← hfx.hgs]; exact tsSchedLen_le mt.k
private structure TSRegInv (mt : TSMeta) (env : Fin 24 → ℕ) : Prop where
  hk : env tsRK = mt.k
  hlq : env tsRLQ = mt.lQ
  hcfg : env tsRCfg = mt.cfgBits
  hlh : env tsRLH = mt.lHalf
  hb : env tsRB = mt.b
  hhdr : env tsRHdr = mt.hdrPtr
  hng : env tsRNG = mt.numGates
  how : env tsROW = mt.outWire
  hgp : env tsRGP = mt.gatesPtr
  hsvw : env tsRSVW = mt.swapVWPtr
  hsuw : env tsRSUW = mt.swapUWPtr
  hops : env tsROps = mt.opsPtr
  hj : env tsRJTot = mt.J
  hout : env tsROut = mt.outPtr
private theorem tsRegInv_upd {mt : TSMeta} {env : Fin 24 → ℕ} {r : Fin 24} (v : ℕ)
    (hr : 12 ≤ r.1 ∧ r.1 ≤ 21) (h : TSRegInv mt env) :
    TSRegInv mt (Function.update env r v) :=
  ⟨by rw [Function.update_of_ne (by intro e; rw [← e] at hr; exact absurd hr.1 (by decide))];
      exact h.hk,
   by rw [Function.update_of_ne (by intro e; rw [← e] at hr; exact absurd hr.1 (by decide))];
      exact h.hlq,
   by rw [Function.update_of_ne (by intro e; rw [← e] at hr; exact absurd hr.1 (by decide))];
      exact h.hcfg,
   by rw [Function.update_of_ne (by intro e; rw [← e] at hr; exact absurd hr.1 (by decide))];
      exact h.hlh,
   by rw [Function.update_of_ne (by intro e; rw [← e] at hr; exact absurd hr.1 (by decide))];
      exact h.hb,
   by rw [Function.update_of_ne (by intro e; rw [← e] at hr; exact absurd hr.1 (by decide))];
      exact h.hhdr,
   by rw [Function.update_of_ne (by intro e; rw [← e] at hr; exact absurd hr.1 (by decide))];
      exact h.hng,
   by rw [Function.update_of_ne (by intro e; rw [← e] at hr; exact absurd hr.1 (by decide))];
      exact h.how,
   by rw [Function.update_of_ne (by intro e; rw [← e] at hr; exact absurd hr.1 (by decide))];
      exact h.hgp,
   by rw [Function.update_of_ne (by intro e; rw [← e] at hr; exact absurd hr.1 (by decide))];
      exact h.hsvw,
   by rw [Function.update_of_ne (by intro e; rw [← e] at hr; exact absurd hr.1 (by decide))];
      exact h.hsuw,
   by rw [Function.update_of_ne (by intro e; rw [← e] at hr; exact absurd hr.1 (by decide))];
      exact h.hops,
   by rw [Function.update_of_ne (by intro e; rw [← e] at hr; exact absurd hr.2 (by decide))];
      exact h.hj,
   by rw [Function.update_of_ne (by intro e; rw [← e] at hr; exact absurd hr.2 (by decide))];
      exact h.hout⟩
private def TSMut (OuterMut : ℕ → Prop) (mt : TSMeta) (a : ℕ) : Prop :=
  OuterMut a ∨ (mt.swapVWPtr ≤ a ∧ a < mt.swapVWPtr + mt.b) ∨
  (mt.swapUWPtr ≤ a ∧ a < mt.swapUWPtr + mt.b) ∨
  (mt.opsPtr ≤ a ∧ a < mt.opsPtr + (4 * mt.J + 1)) ∨ (mt.outPtr ≤ a ∧ a < mt.outPtr + 2)
private def TSState (cfg : MiniCfg) (OuterMut : ℕ → Prop) (dataBits witBits : ℕ → Bool)
    (fp : ℕ) (s0 : MiniState) (vs cs : List ℕ) (origLen : ℕ) (mt : TSMeta)
    (ops : List T5StageOp) (curLen rStage Δ : ℕ) (Extra : (Fin 24 → ℕ) → Prop)
    (s : MiniState) : Prop :=
  TSFixed cfg mt ∧
  ∃ env,
    TSRegInv mt env ∧ env tsRCur = curLen ∧ env tsRSt = rStage ∧
    MutFrameInv cfg (TSMut OuterMut mt) (fun _ => False) dataBits witBits fp 24
      s0 env vs cs Δ s ∧
    origLen ≤ mt.swapVWPtr ∧ s0.mem.length ≤ mt.gatesPtr ∧ mt.outPtr + 2 ≤ s.mem.length ∧
    ArrOk cfg s.mem mt.outPtr [mt.J, mt.opsPtr] ∧
    ArrOk cfg s.mem mt.swapVWPtr (tsSwapVW mt.k) ∧
    ArrOk cfg s.mem mt.swapUWPtr (tsSwapUW mt.k) ∧
    QCircuitGatesMemOk cfg s.mem mt.gatesPtr (buildQStepCircuit mt.k).1 ∧
    T5OpsMemOk cfg s.mem mt.opsPtr ops ∧
    T5RebindMapsBound s0.mem.length s.mem mt.opsPtr ops ∧
    ops.length = curLen ∧ curLen ≤ mt.J ∧ Extra env
private theorem tsState_mono_delta {cfg : MiniCfg} {OuterMut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {origLen : ℕ} {mt : TSMeta} {ops : List T5StageOp} {curLen rStage Δ1 Δ2 : ℕ}
    {Extra : (Fin 24 → ℕ) → Prop} {s : MiniState} (hle : Δ1 ≤ Δ2)
    (hs : TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt ops curLen rStage Δ1
      Extra s) :
    TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt ops curLen rStage Δ2
      Extra s := by
  rcases hs with ⟨hfx, env, hrg, hcur, hrst, hmf, ho1, hs1, houtL, hao, hasv, hasu,
    hgm, hopsM, hreb, hlen, hcle, hex⟩
  exact ⟨hfx, env, hrg, hcur, hrst, mutFrameInv_mono_delta hle hmf, ho1, hs1, houtL,
    hao, hasv, hasu, hgm, hopsM, hreb, hlen, hcle, hex⟩
private theorem tsState_with_pc {cfg : MiniCfg} {OuterMut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {origLen : ℕ} {mt : TSMeta} {ops : List T5StageOp} {curLen rStage Δ : ℕ}
    {Extra : (Fin 24 → ℕ) → Prop} {s : MiniState} (p : ℕ)
    (hs : TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt ops curLen rStage Δ
      Extra s) :
    TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt ops curLen rStage Δ Extra
      { s with pc := p } := by
  rcases hs with ⟨hfx, env, hrg, hcur, hrst, hmf, ho1, hs1, houtL, hao, hasv, hasu,
    hgm, hopsM, hreb, hlen, hcle, hex⟩
  exact ⟨hfx, env, hrg, hcur, hrst, mutFrameInv_with_pc p hmf, ho1, hs1, houtL,
    hao, hasv, hasu, hgm, hopsM, hreb, hlen, hcle, hex⟩
private theorem tsState_frameDisj_mem {cfg : MiniCfg}
    {fp : ℕ} {s0 s s' : MiniState} {mt : TSMeta} {MutA : ℕ → Prop}
    {ops : List T5StageOp}
    (hfx : TSFixed cfg mt) (hfr : MemFrame cfg.M MutA s s')
    (hDisj : ∀ a, MutA a → (fp ≤ a ∧ a < fp + 24) ∨
      (mt.opsPtr + 4 * ops.length ≤ a ∧ a < mt.outPtr))
    (hs1 : s0.mem.length ≤ mt.gatesPtr) (hfpS0 : fp + 24 ≤ s0.mem.length)
    (hao : ArrOk cfg s.mem mt.outPtr [mt.J, mt.opsPtr])
    (hasv : ArrOk cfg s.mem mt.swapVWPtr (tsSwapVW mt.k))
    (hasu : ArrOk cfg s.mem mt.swapUWPtr (tsSwapUW mt.k))
    (hgm : QCircuitGatesMemOk cfg s.mem mt.gatesPtr (buildQStepCircuit mt.k).1)
    (hopsM : T5OpsMemOk cfg s.mem mt.opsPtr ops)
    (hreb : T5RebindMapsBound s0.mem.length s.mem mt.opsPtr ops) :
    ArrOk cfg s'.mem mt.outPtr [mt.J, mt.opsPtr] ∧
    ArrOk cfg s'.mem mt.swapVWPtr (tsSwapVW mt.k) ∧
    ArrOk cfg s'.mem mt.swapUWPtr (tsSwapUW mt.k) ∧
    QCircuitGatesMemOk cfg s'.mem mt.gatesPtr (buildQStepCircuit mt.k).1 ∧
    T5OpsMemOk cfg s'.mem mt.opsPtr ops ∧
    T5RebindMapsBound s0.mem.length s'.mem mt.opsPtr ops := by
  have hDisjLtOps : ∀ a, s0.mem.length ≤ a → a < mt.opsPtr + 4 * ops.length → ¬ MutA a := by
    intro a ha0 ha hmA; rcases hDisj a hmA with h1 | h2 <;> omega
  have hDisjOut : ∀ j, j < 2 → ¬ MutA (mt.outPtr + j) := by
    intro j hj hmA; rcases hDisj _ hmA with h1 | h2
    · have := hfx.hOrd0; have := hfx.hOrd1; have := hfx.hOrd2; have := hfx.hOrd3; omega
    · omega
  have hOps := t5OpsMemOk_frameDisj hfr hreb (fun a ha => by
    rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hDisjLtOps a (by
      have := hfx.hOrd0; have := hfx.hOrd1; have := hfx.hOrd2; omega) (by omega)) hopsM
  exact ⟨arrOk_frameDisj hfr hDisjOut hao,
    arrOk_frameDisj hfr (fun j hj => hDisjLtOps _ (by have := hfx.hOrd0; omega) (by
      have := hfx.hOrd1; have := hfx.hOrd2; have := tsSwapVW_len mt.k; have := hfx.hb; omega))
      hasv,
    arrOk_frameDisj hfr (fun j hj => hDisjLtOps _ (by have := hfx.hOrd0; have := hfx.hOrd1; omega)
      (by have := hfx.hOrd2; have := tsSwapUW_len mt.k; have := hfx.hb; omega)) hasu,
    qCircuitGatesMemOk_frameDisj hfr (fun a ha => hDisjLtOps a (by omega) (by
      have := hfx.hOrd0; have := hfx.hOrd1; have := hfx.hOrd2; rw [hfx.hgs] at ha; omega)) hgm,
    hOps.1, hOps.2⟩
private theorem tsState_frameDisj {cfg : MiniCfg} {OuterMut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {s0 s s' : MiniState} {vs cs : List ℕ}
    {origLen : ℕ} {mt : TSMeta} {env' : Fin 24 → ℕ} {MutA : ℕ → Prop}
    {ops : List T5StageOp} {curLen rStage Δ' : ℕ} {Extra' : (Fin 24 → ℕ) → Prop}
    (hfx : TSFixed cfg mt) (hrg' : TSRegInv mt env')
    (hcur' : env' tsRCur = curLen) (hrst' : env' tsRSt = rStage)
    (hmf' : MutFrameInv cfg (TSMut OuterMut mt) (fun _ => False)
      dataBits witBits fp 24 s0 env' vs cs Δ' s')
    (hfr : MemFrame cfg.M MutA s s')
    (hDisj : ∀ a, MutA a → (fp ≤ a ∧ a < fp + 24) ∨
      (mt.opsPtr + 4 * ops.length ≤ a ∧ a < mt.outPtr))
    (ho1 : origLen ≤ mt.swapVWPtr) (hs1 : s0.mem.length ≤ mt.gatesPtr)
    (houtL : mt.outPtr + 2 ≤ s.mem.length) (hfpS0 : fp + 24 ≤ s0.mem.length)
    (hao : ArrOk cfg s.mem mt.outPtr [mt.J, mt.opsPtr])
    (hasv : ArrOk cfg s.mem mt.swapVWPtr (tsSwapVW mt.k))
    (hasu : ArrOk cfg s.mem mt.swapUWPtr (tsSwapUW mt.k))
    (hgm : QCircuitGatesMemOk cfg s.mem mt.gatesPtr (buildQStepCircuit mt.k).1)
    (hopsM : T5OpsMemOk cfg s.mem mt.opsPtr ops)
    (hreb : T5RebindMapsBound s0.mem.length s.mem mt.opsPtr ops)
    (hlen : ops.length = curLen) (hcle : curLen ≤ mt.J) (hex' : Extra' env') :
    TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt ops curLen rStage Δ'
      Extra' s' := by
  have hDisjLtOps : ∀ a, s0.mem.length ≤ a → a < mt.opsPtr + 4 * ops.length → ¬ MutA a := by
    intro a ha0 ha hmA
    rcases hDisj a hmA with h1 | h2 <;> omega
  have hDisjOut : ∀ j, j < 2 → ¬ MutA (mt.outPtr + j) := by
    intro j hj hmA
    rcases hDisj _ hmA with h1 | h2
    · have := hfx.hOrd0; have := hfx.hOrd1; have := hfx.hOrd2; have := hfx.hOrd3; omega
    · omega
  have hOps := t5OpsMemOk_frameDisj hfr hreb (fun a ha => by
    rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hDisjLtOps a (by
      have := hfx.hOrd0; have := hfx.hOrd1; have := hfx.hOrd2; omega) (by omega)) hopsM
  refine ⟨hfx, env', hrg', hcur', hrst', hmf', ho1, hs1, le_trans houtL hfr.1,
    arrOk_frameDisj hfr hDisjOut hao,
    arrOk_frameDisj hfr (fun j hj => hDisjLtOps _ (by have := hfx.hOrd0; omega) (by
      have := hfx.hOrd1; have := hfx.hOrd2; have := tsSwapVW_len mt.k; have := hfx.hb; omega))
      hasv,
    arrOk_frameDisj hfr (fun j hj => hDisjLtOps _ (by have := hfx.hOrd0; have := hfx.hOrd1; omega)
      (by have := hfx.hOrd2; have := tsSwapUW_len mt.k; have := hfx.hb; omega)) hasu,
    qCircuitGatesMemOk_frameDisj hfr (fun a ha => hDisjLtOps a (by omega) (by
      have := hfx.hOrd0; have := hfx.hOrd1; have := hfx.hOrd2; rw [hfx.hgs] at ha; omega)) hgm,
    hOps.1, hOps.2, hlen, hcle, hex'⟩
private theorem tsState_setReg {lib : List MiniInstr} {cfg : MiniCfg} {OuterMut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {origLen : ℕ} {mt : TSMeta} {ops : List T5StageOp} {r : Fin 24} {e : MiniExpr 24}
    {Extra1 Extra2 : (Fin 24 → ℕ) → Prop} {curLen1 rStage1 Δ1 Δ2 maxT : ℕ}
    (hr : 12 ≤ r.1 ∧ r.1 ≤ 21) (hfpS0 : fp + 24 ≤ s0.mem.length)
    (hStep : ∀ env (s : MiniState), TSFixed cfg mt → TSRegInv mt env →
      env tsRCur = curLen1 → env tsRSt = rStage1 → ops.length = curLen1 →
      s.mem.length ≤ s0.mem.length + Δ1 → mt.outPtr + 2 < 2 ^ cfg.W →
      QCircuitGatesMemOk cfg s.mem mt.gatesPtr (buildQStepCircuit mt.k).1 → Extra1 env →
      s.mem.length + e.memCost + 14 ≤ cfg.maxMem ∧ e.timeCost + 5 ≤ maxT ∧
      e.safe cfg witBits s.mem env ∧
      Extra2 (Function.update env r (e.eval cfg witBits s.mem env)) ∧
      (Function.update env r (e.eval cfg witBits s.mem env)) tsRCur = env tsRCur ∧
      (Function.update env r (e.eval cfg witBits s.mem env)) tsRSt = env tsRSt)
    (hDel : Δ1 + e.memCost + 10 ≤ Δ2) :
    MiniStateOk lib (tsSet r e) cfg dataBits witBits
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt ops curLen1 rStage1 Δ1 Extra1)
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt ops curLen1 rStage1 Δ2 Extra2)
      maxT := by
  exact tsSet_execOk (Δ2 := Δ2) (fun s hs => by
    rcases hs with ⟨hfx, env, hrg, hcur, hrst, hmf, ho1, hs1, houtL, hao, hasv, hasu,
      hgm, hopsM, hreb, hlen, hcle, hex⟩
    have hsp := hStep env s hfx hrg hcur hrst hlen hmf.2.2 hao.2.1 hgm hex
    refine ⟨env, hmf, hsp.2.2.1, hsp.1, hsp.2.1, fun s' hmf' hfr => ?_⟩
    exact tsState_mono_delta hDel (tsState_frameDisj hfx (tsRegInv_upd _ hr hrg)
      (hsp.2.2.2.2.1.trans hcur) (hsp.2.2.2.2.2.trans hrst) hmf'
       hfr (fun _ ha => Or.inl ha) ho1 hs1 houtL hfpS0 hao
      hasv hasu hgm hopsM hreb hlen hcle hsp.2.2.2.1)) hDel
private theorem tsState_setCurOrSt {lib : List MiniInstr} {cfg : MiniCfg} {OuterMut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {origLen : ℕ} {mt : TSMeta} {ops : List T5StageOp} {r : Fin 24} {e : MiniExpr 24}
    {Extra1 Extra2 : (Fin 24 → ℕ) → Prop} {curLen1 rStage1 curLen2 rStage2 Δ1 Δ2 maxT : ℕ}
    (hr : 12 ≤ r.1 ∧ r.1 ≤ 21) (hfpS0 : fp + 24 ≤ s0.mem.length)
    (hStep : ∀ env (s : MiniState), TSFixed cfg mt → TSRegInv mt env →
      env tsRCur = curLen1 → env tsRSt = rStage1 → ops.length = curLen1 →
      s.mem.length ≤ s0.mem.length + Δ1 → mt.outPtr + 2 < 2 ^ cfg.W → Extra1 env →
      s.mem.length + e.memCost + 14 ≤ cfg.maxMem ∧ e.timeCost + 5 ≤ maxT ∧
      e.safe cfg witBits s.mem env ∧
      (Function.update env r (e.eval cfg witBits s.mem env)) tsRCur = curLen2 ∧
      (Function.update env r (e.eval cfg witBits s.mem env)) tsRSt = rStage2 ∧
      Extra2 (Function.update env r (e.eval cfg witBits s.mem env)))
    (hcle2 : curLen2 ≤ mt.J) (hlen2 : ops.length = curLen2)
    (hDel : Δ1 + e.memCost + 10 ≤ Δ2) :
    MiniStateOk lib (tsSet r e) cfg dataBits witBits
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt ops curLen1 rStage1 Δ1 Extra1)
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt ops curLen2 rStage2 Δ2 Extra2)
      maxT := by
  exact tsSet_execOk (Δ2 := Δ2) (fun s hs => by
    rcases hs with ⟨hfx, env, hrg, hcur, hrst, hmf, ho1, hs1, houtL, hao, hasv, hasu,
      hgm, hopsM, hreb, hlen, _, hex⟩
    have hsp := hStep env s hfx hrg hcur hrst hlen hmf.2.2 hao.2.1 hex
    refine ⟨env, hmf, hsp.2.2.1, hsp.1, hsp.2.1, fun s' hmf' hfr => ?_⟩
    exact tsState_mono_delta hDel (tsState_frameDisj hfx (tsRegInv_upd _ hr hrg)
      hsp.2.2.2.1 hsp.2.2.2.2.1 hmf' hfr (fun _ ha => Or.inl ha) ho1 hs1 houtL hfpS0 hao
      hasv hasu hgm hopsM hreb hlen2 hcle2 hsp.2.2.2.2.2)) hDel
private theorem tsWireStageExpr_eval_safe {cfg : MiniCfg} {witBits : ℕ → Bool} {m : List ℕ}
    {env : Fin 24 → ℕ} {k lH nG : ℕ} {r : Fin 24}
    (hlh : env tsRLH = lH) (hlhEq : lH = tsLHalf k) (hW : 2 ^ 28 * (k + 2) ^ 4 < 2 ^ cfg.W)
    (hng : nG ≤ 4096 * (k + 2) ^ 3) (hrLt : env r < 2 + lH + nG) :
    (tsWireStageExpr (.var r)).safe cfg witBits m env ∧
    (tsWireStageExpr (.var r)).eval cfg witBits m env = tsWireStage lH (env r) := by
  set w := env r
  have hlHle : lH ≤ 23 * (k + 2) := by rw [hlhEq]; exact tsLHalf_le k
  have h1 : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h2 : 2 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have hK : 2 ≤ k + 2 := by omega
  have hK1 : k + 2 ≤ (k + 2) ^ 4 := Nat.le_self_pow (by decide) (k + 2)
  have hK3 : 1 ≤ (k + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hBase : 2 + lH < 2 ^ cfg.W := by omega
  have h1LH : 1 + lH < 2 ^ cfg.W := by omega
  have hSub : w - (2 + lH) + 1 ≤ nG + 1 := by omega
  have hProd : (w - (2 + lH) + 1) * (1 + lH) ≤ (nG + 1) * (1 + lH) :=
    Nat.mul_le_mul_right _ hSub
  have hBigBd : (nG + 1) * (1 + lH) ≤ 4097 * (k + 2) ^ 3 * (24 * (k + 2)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hBigW : (2 + lH) + (w - (2 + lH) + 1) * (1 + lH) < 2 ^ cfg.W := by nlinarith
  have hMulW1 : (if w < 2 + lH then 1 else 0) * w ≤ w := by split_ifs <;> omega
  have hMulW2 : (1 - if w < 2 + lH then 1 else 0) *
      ((2 + lH) + (w - (2 + lH) + 1) * (1 + lH) - 1) <
      (2 + lH) + (w - (2 + lH) + 1) * (1 + lH) := by split_ifs <;> omega
  have hSumW : (if w < 2 + lH then 1 else 0) * w +
      (1 - if w < 2 + lH then 1 else 0) *
        ((2 + lH) + (w - (2 + lH) + 1) * (1 + lH) - 1) < 2 ^ cfg.W := by
    split_ifs <;> omega
  have hwW : w < 2 ^ cfg.W := by nlinarith
  refine ⟨?_, ?_⟩
  · dsimp only [tsWireStageExpr, MiniExpr.safe, MiniBinSafe, MiniExpr.eval, miniBinEval]
    simp only [hlh, show env r = w from rfl, isMiniBinOp, or_true, true_or, and_true, true_and,
      h1, h2, hBase, h1LH, hBigW, hSumW]
    all_goals first | exact lt_of_le_of_lt hMulW1 hwW | exact lt_trans hMulW2 hBigW | omega
  · dsimp only [tsWireStageExpr, MiniExpr.eval, miniBinEval, tsWireStage]
    simp only [hlh, show env r = w from rfl]
    by_cases h : w < 2 + lH <;> simp [h]
private theorem tsState_appendOp {lib : List MiniInstr} {cfg : MiniCfg} {OuterMut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {origLen : ℕ} {mt : TSMeta} {ops : List T5StageOp} {curLen rStage Δ : ℕ}
    {Extra1 Extra2 : (Fin 24 → ℕ) → Prop} {e0 e1 e2 e3 : MiniExpr 24} {op : T5StageOp}
    (hp0 : tsIsPure e0 = true) (hp1 : tsIsPure e1 = true)
    (hp2 : tsIsPure e2 = true) (hp3 : tsIsPure e3 = true)
    (hm0 : e0.memCost ≤ 4) (hm1 : e1.memCost ≤ 12)
    (hm2 : e2.memCost ≤ 18) (hm3 : e3.memCost ≤ 8)
    (ht0 : e0.timeCost ≤ 15) (ht1 : e1.timeCost ≤ 15)
    (ht2 : e2.timeCost ≤ 15) (ht3 : e3.timeCost ≤ 15)
    (hfpS0 : fp + 24 ≤ s0.mem.length)
    (hCond : ∀ env (s : MiniState), TSFixed cfg mt → TSRegInv mt env →
      env tsRCur = curLen → env tsRSt = rStage → ops.length = curLen →
      s.mem.length ≤ s0.mem.length + Δ → mt.outPtr + 2 < 2 ^ cfg.W →
      ArrOk cfg s.mem mt.swapVWPtr (tsSwapVW mt.k) →
      ArrOk cfg s.mem mt.swapUWPtr (tsSwapUW mt.k) → Extra1 env →
      let env1 := Function.update env tsRT4 (mt.opsPtr + 4 * curLen)
      let env2 := Function.update env1 tsRCur (curLen + 1)
      curLen < mt.J ∧ s.mem.length + 180 ≤ cfg.maxMem ∧
      e0.safe cfg witBits s.mem env1 ∧ e1.safe cfg witBits s.mem env1 ∧
      e2.safe cfg witBits s.mem env1 ∧ e3.safe cfg witBits s.mem env1 ∧
      Extra2 env2 ∧
      (∀ mem' : List ℕ, mt.opsPtr + 4 * (curLen + 1) < mem'.length →
        (∀ u, u < 4 → mt.opsPtr + 4 * curLen + u ≠ cfg.M) →
        mem'.getD (mt.opsPtr + 4 * curLen) 0 = e0.eval cfg witBits s.mem env1 →
        mem'.getD (mt.opsPtr + 4 * curLen + 1) 0 = e1.eval cfg witBits s.mem env1 →
        mem'.getD (mt.opsPtr + 4 * curLen + 2) 0 = e2.eval cfg witBits s.mem env1 →
        mem'.getD (mt.opsPtr + 4 * curLen + 3) 0 = e3.eval cfg witBits s.mem env1 →
        ArrOk cfg mem' mt.swapVWPtr (tsSwapVW mt.k) →
        ArrOk cfg mem' mt.swapUWPtr (tsSwapUW mt.k) →
        T5OpMemOk cfg mem' (mt.opsPtr + 4 * curLen) op ∧
        ∀ jP mI, op = .rebind jP mI →
          s0.mem.length ≤ mem'.getD (mt.opsPtr + 4 * curLen + 2) 0 ∧
          mem'.getD (mt.opsPtr + 4 * curLen + 2) 0 + mI.length ≤ mt.opsPtr)) :
    MiniStateOk lib (tsAppendOpProg e0 e1 e2 e3) cfg dataBits witBits
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt ops curLen rStage Δ Extra1)
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt (ops ++ [op])
        (curLen + 1) rStage (Δ + 160) Extra2)
      116 := by
  intro code hext off ms b0 remFuel hc hrel hlen hpc hs hcont
  rcases hs with ⟨hfx, env, hrg, hcur, hrst, hmf, ho1, hs1, houtL, hao, hasv, hasu,
    hgm, hopsM, hreb, hlenEq, _, hex⟩
  have hcnd := hCond env ms hfx hrg hcur hrst hlenEq hmf.2.2 hao.2.1 hasv hasu hex
  have h4W : 4 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h1W : 1 < 2 ^ cfg.W := by omega
  have h4JW : 4 * (curLen + 1) < 2 ^ cfg.W := by
    have := hao.2.1; have := hfx.hOrd3; have := hcnd.1; omega
  let env1 := Function.update env tsRT4 (mt.opsPtr + 4 * curLen)
  let env2 := Function.update env1 tsRCur (curLen + 1)
  have hS1 : MiniStateOk lib
      (tsSet tsRT4 (.bin .add (.var tsROps) (.bin .mul (.const 4) (.var tsRCur))))
      cfg dataBits witBits
      (fun s => s = ms)
      (fun s => MutFrameInv cfg (TSMut OuterMut mt) (fun _ => False)
          dataBits witBits fp 24 s0 env1 vs cs (Δ + 32) s ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 24) ms s ∧
        s.mem.length ≤ ms.mem.length + 32 ∧
        ArrOk cfg s.mem mt.swapVWPtr (tsSwapVW mt.k) ∧
        ArrOk cfg s.mem mt.swapUWPtr (tsSwapUW mt.k)) 19 :=
    tsSet_execOk_len (fun s hsEq => by
      subst s
      have hsf : (MiniExpr.bin .add (.var tsROps) (.bin .mul (.const 4) (.var tsRCur)) :
          MiniExpr 24).safe cfg witBits ms.mem env := by
        refine ⟨by simp [isMiniBinOp], trivial, ⟨by simp [isMiniBinOp], h4W, trivial, ?_⟩, ?_⟩
        · dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]; rw [hcur]; have := hcnd.1; omega
        · dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
          rw [hrg.hops, hcur]; have := hao.2.1; have := hfx.hOrd3; have := hcnd.1; omega
      have hmc : (MiniExpr.bin .add (.var tsROps) (.bin .mul (.const 4) (.var tsRCur)) :
          MiniExpr 24).memCost = 22 := rfl
      have htc : (MiniExpr.bin .add (.var tsROps) (.bin .mul (.const 4) (.var tsRCur)) :
          MiniExpr 24).timeCost = 11 := rfl
      have := hcnd.2.1
      refine ⟨env, hmf, hsf, by omega, by omega, fun s' hmf' hfr hml' => ?_⟩
      have hev : (MiniExpr.bin .add (.var tsROps) (.bin .mul (.const 4) (.var tsRCur)) :
          MiniExpr 24).eval cfg witBits ms.mem env = mt.opsPtr + 4 * curLen := by
        dsimp only [MiniExpr.eval, miniBinEval]; rw [hrg.hops, hcur]
      rw [hev] at hmf'
      refine ⟨hmf', hfr, hml',
        arrOk_frameDisj hfr (fun j hj => by have := hfx.hOrd0; omega) hasv,
        arrOk_frameDisj hfr (fun j hj => by have := hfx.hOrd0; have := hfx.hOrd1; omega) hasu⟩)
  let Mid2 := fun s =>
    MutFrameInv cfg (TSMut OuterMut mt) (fun _ => False)
      dataBits witBits fp 24 s0 env1 vs cs (Δ + 118) s ∧
    MemFrame cfg.M (fun a => (fp ≤ a ∧ a < fp + 24) ∨
      (mt.opsPtr + 4 * curLen ≤ a ∧ a < mt.opsPtr + 4 * curLen + 4)) ms s ∧
    s.mem.length ≤ ms.mem.length + 118 ∧
    mt.opsPtr + 4 * (curLen + 1) < s.mem.length ∧
    ArrOk cfg s.mem mt.swapVWPtr (tsSwapVW mt.k) ∧
    ArrOk cfg s.mem mt.swapUWPtr (tsSwapUW mt.k) ∧
    s.mem.getD (mt.opsPtr + 4 * curLen) 0 = e0.eval cfg witBits ms.mem env1 ∧
    s.mem.getD (mt.opsPtr + 4 * curLen + 1) 0 = e1.eval cfg witBits ms.mem env1 ∧
    s.mem.getD (mt.opsPtr + 4 * curLen + 2) 0 = e2.eval cfg witBits ms.mem env1 ∧
    s.mem.getD (mt.opsPtr + 4 * curLen + 3) 0 = e3.eval cfg witBits ms.mem env1
  have hS2 : MiniStateOk lib (tsStore4Prog tsRT4 e0 e1 e2 e3) cfg dataBits witBits
      (fun s => MutFrameInv cfg (TSMut OuterMut mt) (fun _ => False)
          dataBits witBits fp 24 s0 env1 vs cs (Δ + 32) s ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 24) ms s ∧
        s.mem.length ≤ ms.mem.length + 32 ∧
        ArrOk cfg s.mem mt.swapVWPtr (tsSwapVW mt.k) ∧
        ArrOk cfg s.mem mt.swapUWPtr (tsSwapUW mt.k))
      Mid2 86 := by
    refine tsStore4_execOk (lib := lib) (cfg := cfg) (Mut := TSMut OuterMut mt)
      (OrigMut := fun _ => False) (dataBits := dataBits) (witBits := witBits)
      (fp := fp) (s0 := s0) (vs := vs) (cs := cs) (Δ := Δ + 32)
      (mc0 := 4) (mc1 := 12) (mc2 := 18) (mc3 := 8)
      hp0 hp1 hp2 hp3 hm0 hm1 hm2 hm3 ht0 ht1 ht2 ht3
      (fun s ⟨hf, hfr0, hml0, hsv, hsu⟩ => ?_)
    have hmsS : mt.opsPtr + 4 * (curLen + 1) < s.mem.length :=
      lt_of_lt_of_le (lt_of_lt_of_le (by have := hfx.hOrd3; have := hcnd.1; omega :
        mt.opsPtr + 4 * (curLen + 1) < mt.outPtr + 2) houtL) hfr0.1
    have hminOps : cfg.minAddr ≤ mt.opsPtr + 4 * curLen := by
      have := hf.1.2.1; have := hfx.hOrd0; have := hfx.hOrd1; have := hfx.hOrd2; omega
    have hMemBd : s.mem.length + (4 + 12 + 18 + 8 + 60) ≤ cfg.maxMem := by
      have := hcnd.2.1; omega
    refine ⟨env1, mt.opsPtr + 4 * curLen, hf, Function.update_self _ _ _, fun u hu => ?_, hminOps,
      le_of_lt hmsS, by have := hao.2.1; have := hfx.hOrd3; have := hcnd.1; omega,
      (tsIsPure_safe_eval cfg witBits ms.mem s.mem env1 e0 hp0).1.mp hcnd.2.2.1,
      (tsIsPure_safe_eval cfg witBits ms.mem s.mem env1 e1 hp1).1.mp hcnd.2.2.2.1,
      (tsIsPure_safe_eval cfg witBits ms.mem s.mem env1 e2 hp2).1.mp hcnd.2.2.2.2.1,
      (tsIsPure_safe_eval cfg witBits ms.mem s.mem env1 e3 hp3).1.mp hcnd.2.2.2.2.2.1,
      hMemBd, fun s' hf' hfr1 hml1 g0 g1 g2 g3 => ?_⟩
    · have := hfx.hOrd0; have := hfx.hOrd1; have := hfx.hOrd2
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by have := hcnd.1; omega⟩))),
        by omega, Or.inr (by omega)⟩
    · have hfrTot : MemFrame cfg.M (fun a => (fp ≤ a ∧ a < fp + 24) ∨
          (mt.opsPtr + 4 * curLen ≤ a ∧ a < mt.opsPtr + 4 * curLen + 4)) ms s' :=
        memFrame_trans ⟨hfr0.1, fun a ha hna hne => hfr0.2 a ha (fun h => hna (Or.inl h)) hne⟩
          hfr1 (fun _ _ h => Or.inr h)
      refine ⟨hf', hfrTot, by omega, lt_of_lt_of_le hmsS hfr1.1,
        arrOk_frameDisj hfr1 (fun j hj => by
          rw [tsSwapVW_len, ← hfx.hb] at hj; have := hfx.hOrd1; have := hfx.hOrd2; omega) hsv,
        arrOk_frameDisj hfr1 (fun j hj => by
          rw [tsSwapUW_len, ← hfx.hb] at hj; have := hfx.hOrd2; omega) hsu,
        g0.trans (tsIsPure_safe_eval cfg witBits ms.mem s.mem env1 e0 hp0).2,
        g1.trans (tsIsPure_safe_eval cfg witBits ms.mem s.mem env1 e1 hp1).2,
        g2.trans (tsIsPure_safe_eval cfg witBits ms.mem s.mem env1 e2 hp2).2,
        g3.trans (tsIsPure_safe_eval cfg witBits ms.mem s.mem env1 e3 hp3).2⟩
  have hS3 : MiniStateOk lib (tsSet tsRCur (.bin .add (.var tsRCur) (.const 1)))
      cfg dataBits witBits Mid2
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt (ops ++ [op])
        (curLen + 1) rStage (Δ + 160) Extra2) 11 :=
    tsSet_execOk (Δ1 := Δ + 118) (Δ2 := Δ + 160)
      (fun s ⟨hf, hfr2, hml2, hsl2, hsv2, hsu2, g0, g1, g2, g3⟩ => by
      have hmC : (MiniExpr.bin .add (.var tsRCur) (.const 1) : MiniExpr 24).memCost = 12 := rfl
      have htC : (MiniExpr.bin .add (.var tsRCur) (.const 1) : MiniExpr 24).timeCost = 6 := rfl
      have hrc1 : env1 tsRCur = curLen := by
        dsimp only [env1]; rw [Function.update_of_ne (by decide)]; exact hcur
      have hrs1 : env1 tsRSt = rStage := by
        dsimp only [env1]; rw [Function.update_of_ne (by decide)]; exact hrst
      have hsf : (MiniExpr.bin .add (.var tsRCur) (.const 1) : MiniExpr 24).safe
          cfg witBits s.mem env1 :=
        ⟨by simp [isMiniBinOp], trivial, h1W,
          by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
             rw [hrc1]; have := hcnd.1; omega⟩
      have hMemS : s.mem.length + 12 + 14 ≤ cfg.maxMem := by
        have := hcnd.2.1; omega
      refine ⟨env1, hf, hsf, by rw [hmC]; exact hMemS, by omega, fun s' hf' hfr3 => ?_⟩
      have hev : (MiniExpr.bin .add (.var tsRCur) (.const 1) : MiniExpr 24).eval
          cfg witBits s.mem env1 = curLen + 1 := by
        dsimp only [MiniExpr.eval, miniBinEval]; rw [hrc1]
      rw [hev] at hf'
      have hfrAll : MemFrame cfg.M (fun a => (fp ≤ a ∧ a < fp + 24) ∨
          (mt.opsPtr + 4 * curLen ≤ a ∧ a < mt.opsPtr + 4 * curLen + 4)) ms s' :=
        memFrame_trans hfr2 hfr3 (fun _ _ h => Or.inl h)
      have hr1 := tsRegInv_upd (r := tsRT4) (mt.opsPtr + 4 * curLen) (by decide) hrg
      have hr2 := tsRegInv_upd (r := tsRCur) (curLen + 1) (by decide) hr1
      have hc2 : env2 tsRCur = curLen + 1 := Function.update_self _ _ _
      have hrs2 : env2 tsRSt = rStage := by
        dsimp only [env2]; rw [Function.update_of_ne (by decide)]; exact hrs1
      obtain ⟨hao', hasv', hasu', hgm', hops', hreb'⟩ := tsState_frameDisj_mem hfx hfrAll
        (fun a ha => by
          rcases ha with ha | ⟨h1, h2⟩
          · exact Or.inl ha
          · exact Or.inr ⟨by rw [hlenEq]; exact h1, by have := hfx.hOrd3; have := hcnd.1; omega⟩)
        hs1 hfpS0 hao hasv hasu hgm hopsM hreb
      have gEq : ∀ u, u < 4 → s'.mem.getD (mt.opsPtr + 4 * curLen + u) 0 =
          s.mem.getD (mt.opsPtr + 4 * curLen + u) 0 := fun u hu => by
        have hg := hfr3.2 (mt.opsPtr + 4 * curLen + u) (by omega)
          (by have := hfx.hOrd0; have := hfx.hOrd1; have := hfx.hOrd2; omega)
          (by have := cfg.minAddr_ge; have := hf.1.2.1; have := hfx.hOrd0
              have := hfx.hOrd1; have := hfx.hOrd2; omega)
        rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
      have hops2 := hcnd.2.2.2.2.2.2.2 s'.mem (lt_of_lt_of_le hsl2 hfr3.1)
        (fun u hu => by
          have := cfg.minAddr_ge; have := hf.1.2.1; have := hfx.hOrd0
          have := hfx.hOrd1; have := hfx.hOrd2; omega)
        (by have g0' := gEq 0 (by decide); rw [Nat.add_zero] at g0'; rw [g0', g0])
        (by rw [gEq 1 (by decide), g1]) (by rw [gEq 2 (by decide), g2])
        (by rw [gEq 3 (by decide), g3]) hasv' hasu'
      have hApp := t5OpsMemOk_append_single hops' hreb'
        (by rw [hlenEq]; exact h4JW)
        (by rw [hlenEq]; have := hao.2.1; have := hfx.hOrd3; have := hcnd.1; omega)
        (by rw [hlenEq]; exact hops2.1) (by rw [hlenEq]; exact hops2.2)
      exact ⟨hfx, env2, hr2, hc2, hrs2, mutFrameInv_mono_delta (by rw [hmC]; omega) hf',
        ho1, hs1, le_trans houtL hfrAll.1, hao', hasv', hasu',
        hgm', hApp.1, hApp.2, by simp [hlenEq], by have := hcnd.1; omega, hcnd.2.2.2.2.2.2.1⟩)
      (by simp [MiniExpr.memCost])
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
    (miniStateOk_seq hS1 (miniStateOk_seq hS2 hS3))) hext hc hrel hlen hpc rfl hcont

theorem tsEmitFoldedBivar_spec {lib : List MiniInstr} {entryOff : ℕ} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool}
    (hLen : entryOff + tsEmitFoldedBivarCode.length + 1 ≤ lib.length)
    (hRel : MiniRelocatesTo (tsEmitFoldedBivarCode ++ [⟨.ret, 0⟩]) lib entryOff) :
    MiniMutSubSpec tsEmitFoldedBivarCode lib entryOff cfg dataBits witBits
      tsEmitMutOf (TSEmitPre cfg) (TSEmitPost cfg)
      (fun a => tsEmitMem (a.getD 2 0)) (fun a => tsEmitTime (a.getD 2 0)) :=
  miniMutSubSpec_of_execBlockOk tsEmitMutOf (TSEmitPre cfg) (TSEmitPost cfg)
    (fun a => tsEmitMem (a.getD 2 0)) (fun a => tsEmitTime (a.getD 2 0))
    hLen hRel tsEmitFoldedBivar_execOk
private theorem tsState_callEmit {lib : List MiniInstr} {cfg : MiniCfg}
    {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp : ℕ} {s0 : MiniState}
    {vs cs : List ℕ} {origLen : ℕ} {mt : TSMeta} {tsEmitOff : ℕ}
    (hEmit : MiniMutSubSpec tsEmitFoldedBivarCode lib tsEmitOff cfg dataBits witBits
      tsEmitMutOf (TSEmitPre cfg) (TSEmitPost cfg)
      (fun a => tsEmitMem (a.getD 2 0)) (fun a => tsEmitTime (a.getD 2 0)))
    {ops : List T5StageOp} {curLen rStage Δ : ℕ} {Extra1 Extra2 : (Fin 24 → ℕ) → Prop}
    {e1 e2 eMask : MiniExpr 24} {j1 j2 : ℕ} {t0 t1 t2 t3 : Bool}
    (hm1 : e1.memCost ≤ 8) (hm2 : e2.memCost ≤ 8) (hm3 : eMask.memCost ≤ 8)
    (ht1 : e1.timeCost ≤ 4) (ht2 : e2.timeCost ≤ 4) (ht3 : eMask.timeCost ≤ 4)
    (hfpS0 : fp + 24 ≤ s0.mem.length)
    (hCond : ∀ env (s : MiniState), TSFixed cfg mt → TSRegInv mt env →
      env tsRCur = curLen → env tsRSt = rStage → ops.length = curLen →
      s.mem.length ≤ s0.mem.length + Δ → mt.outPtr + 2 < 2 ^ cfg.W → Extra1 env →
      curLen + 1 + mt.lHalf ≤ mt.J ∧
      s.mem.length + mt.lHalf * 210 + 460 ≤ cfg.maxMem ∧
      e1.safe cfg witBits s.mem env ∧ e2.safe cfg witBits s.mem env ∧
      eMask.safe cfg witBits s.mem env ∧
      e1.eval cfg witBits s.mem env = j1 ∧ e2.eval cfg witBits s.mem env = j2 ∧
      eMask.eval cfg witBits s.mem env = qGateMask t0 t1 t2 t3 ∧
      j1 < 2 ^ cfg.W ∧ j2 < 2 ^ cfg.W ∧
      Extra2 (Function.update env tsRCur (curLen + 1 + mt.lHalf))) :
    MiniStateOk lib
      (tsCall tsEmitOff tsRCur [.var tsROps, .var tsRCur, .var tsRLH, e1, e2, eMask])
      cfg dataBits witBits
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt ops curLen rStage Δ Extra1)
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
        (ops ++ tsEmitSuffix mt.lHalf curLen j1 j2 t0 t1 t2 t3)
        (curLen + 1 + mt.lHalf) rStage (Δ + mt.lHalf * 210 + 420) Extra2)
      (mt.lHalf * 160 + 400) := by
  let argEs : List (MiniExpr 24) := [.var tsROps, .var tsRCur, .var tsRLH, e1, e2, eMask]
  let Pre := TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt ops curLen rStage Δ
    Extra1
  let Post := TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
    (ops ++ tsEmitSuffix mt.lHalf curLen j1 j2 t0 t1 t2 t3)
    (curLen + 1 + mt.lHalf) rStage (Δ + mt.lHalf * 210 + 420) Extra2
  have hOpsM : (MiniExpr.var tsROps : MiniExpr 24).memCost = 8 := rfl
  have hCurM : (MiniExpr.var tsRCur : MiniExpr 24).memCost = 8 := rfl
  have hLhM : (MiniExpr.var tsRLH : MiniExpr 24).memCost = 8 := rfl
  have hOpsT : (MiniExpr.var tsROps : MiniExpr 24).timeCost = 4 := rfl
  have hCurT : (MiniExpr.var tsRCur : MiniExpr 24).timeCost = 4 := rfl
  have hLhT : (MiniExpr.var tsRLH : MiniExpr 24).timeCost = 4 := rfl
  intro c_
  exact miniStateOk_mono (c' := mt.lHalf * 160 + 400) (fun _ h => h) (fun _ h => h) (by
      dsimp only [tsEmitTime, tsEmitBodyTime, argEs, argsTimeCost]
      rw [hOpsT, hCurT, hLhT]; linarith only [ht1, ht2, ht3])
    (mutStateOk_callMutSet hEmit (fun _ _ _ hfr => tsEmitPre_frameFalse hfr)
      (fun _ _ _ _ _ _ => tsEmitPre_callPush) (fun _ _ _ _ _ _ _ hp => tsEmitPost_frame hp)
      (fun _ _ _ _ _ _ _ hdisj hfr => tsEmitPost_set hdisj hfr)
      (fun _ _ _ _ ⟨_, _, _, _, _, _, _, hr, _⟩ => by rw [hr]; rfl)
      (i := tsRCur) (argEs := argEs) (envOf := readEnv fp 24) (Δ := Δ)
      (maxExtra := tsEmitMem mt.lHalf) (maxTime := tsEmitTime mt.lHalf)
      (P := Pre) (Q := Post)
      (fun s hs => by
        rcases hs with ⟨hfx, env, hrg, hcur, hrst, hmf, _, hs1, houtL, hao, _, _,
          _, _, _, hlen, _, hex⟩
        have hcnd := hCond env s hfx hrg hcur hrst hlen hmf.2.2 hao.2.1 hex
        have henv : readEnv fp 24 s = env := miniFrameOk_readEnv_eq hmf.1
        rw [henv]
        have hEv : evalArgs cfg witBits s.mem env argEs =
            [mt.opsPtr, curLen, mt.lHalf, j1, j2, qGateMask t0 t1 t2 t3] := by
          dsimp only [evalArgs, argEs, MiniExpr.eval, List.map]
          rw [hrg.hops, hcur, hrg.hlh, hcnd.2.2.2.2.2.1, hcnd.2.2.2.2.2.2.1,
            hcnd.2.2.2.2.2.2.2.1]
        have hSafe : argsSafe cfg witBits s.mem env argEs := by
          simp [argsSafe, argEs, MiniExpr.safe, hcnd.2.2.1, hcnd.2.2.2.1, hcnd.2.2.2.2.1]
        refine ⟨hmf, hSafe, fun a ha => ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [tsEmitMutOf] at ha; rw [hEv] at ha
          simp only [List.getD_cons_zero, List.getD_cons_succ] at ha
          have := hfx.hOrd0; have := hfx.hOrd1; have := hfx.hOrd2
          refine ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by have := hcnd.1; omega⟩))),
            by omega, by omega⟩
        · refine ⟨mt.opsPtr, curLen, mt.lHalf, j1, j2, qGateMask t0 t1 t2 t3, hEv,
            by have := hmf.1.2.1; have := hfx.hOrd0; have := hfx.hOrd1; have := hfx.hOrd2; omega,
            by have := hfx.hOrd3; have := hcnd.1; omega,
            lt_trans (by have := hfx.hOrd3; have := hcnd.1; omega)
              (lt_of_le_of_lt houtL (lt_of_le_of_lt (by have := hcnd.2.1; omega) cfg.hMaxW)),
            hcnd.2.2.2.2.2.2.2.2.1, hcnd.2.2.2.2.2.2.2.2.2.1, qGateMask_lt t0 t1 t2 t3⟩
        · rw [hEv]; exact le_rfl
        · rw [hEv]; exact le_rfl
        · have hAM : argsMemCost argEs = 24 + e1.memCost + e2.memCost + eMask.memCost := by
            dsimp only [argEs, argsMemCost]; rw [hOpsM, hCurM, hLhM]; omega
          rw [hEv]; simp only [List.getD_cons_zero, List.getD_cons_succ]
          rw [hAM]; dsimp only [tsEmitMem, tsEmitBodyMem]
          have hc2 := hcnd.2.1; linarith only [hm1, hm2, hm3, hc2])
      (fun s s' rv hs hf' hfr hpost => by
        rcases hs with ⟨hfx, env, hrg, hcur, hrst, hmf, ho1, hs1, houtL, hao, hasv, hasu,
          hgm, hopsM, hreb, hlen, _, hex⟩
        have hcnd := hCond env s hfx hrg hcur hrst hlen hmf.2.2 hao.2.1 hex
        have henv : readEnv fp 24 s = env := miniFrameOk_readEnv_eq hmf.1
        rw [henv] at hf'
        have hEv : evalArgs cfg witBits s.mem env argEs =
            [mt.opsPtr, curLen, mt.lHalf, j1, j2, qGateMask t0 t1 t2 t3] := by
          dsimp only [evalArgs, argEs, MiniExpr.eval, List.map]
          rw [hrg.hops, hcur, hrg.hlh, hcnd.2.2.2.2.2.1, hcnd.2.2.2.2.2.2.1,
            hcnd.2.2.2.2.2.2.2.1]
        rcases hpost with ⟨oP, cL, lH, j1', j2', mk, ha, hr, hfn⟩
        rw [henv, hEv] at ha
        injection ha with ea0 ha1; injection ha1 with ea1 ha2; injection ha2 with ea2 ha3
        injection ha3 with ea3 ha4; injection ha4 with ea4 ha5; injection ha5 with ea5 _
        subst ea0 ea1 ea2 ea3 ea4 ea5
        have hrv : rv = curLen + 1 + mt.lHalf := (List.cons.inj hr).1
        rw [hrv] at hf'
        have hAM : argsMemCost argEs = 24 + e1.memCost + e2.memCost + eMask.memCost := by
          dsimp only [argEs, argsMemCost]; rw [hOpsM, hCurM, hLhM]; omega
        have hmf'' := mutFrameInv_mono_delta (Δ2 := Δ + mt.lHalf * 210 + 420) (by
          rw [hAM]; dsimp only [tsEmitMem, tsEmitBodyMem]; linarith only [hm1, hm2, hm3]) hf'
        have hrUpd := tsRegInv_upd (r := tsRCur) (curLen + 1 + mt.lHalf) (by decide) hrg
        have hcur' : (Function.update env tsRCur (curLen + 1 + mt.lHalf)) tsRCur =
            curLen + 1 + mt.lHalf := Function.update_self _ _ _
        have hrst' : (Function.update env tsRCur (curLen + 1 + mt.lHalf)) tsRSt = rStage := by
          rw [Function.update_of_ne (by decide)]; exact hrst
        obtain ⟨hao', hasv', hasu', hgm', hops', hreb'⟩ := tsState_frameDisj_mem hfx hfr
          (fun a ha => by
            rcases ha with hmut | hfp
            · dsimp only [tsEmitMutOf] at hmut; rw [henv, hEv] at hmut
              simp only [List.getD_cons_zero, List.getD_cons_succ] at hmut
              exact Or.inr ⟨by rw [hlen]; exact hmut.1,
                by have := hfx.hOrd3; have := hcnd.1; omega⟩
            · exact Or.inl hfp)
          hs1 hfpS0 hao hasv hasu hgm hopsM hreb
        have hPostB := hfn t0 t1 t2 t3 rfl
        have hSuf := t5OpsMemOk_append_emit (lHalf := mt.lHalf) hops' hreb'
          (by rw [hlen]; have := hao.2.1; have := hfx.hOrd3; have := hcnd.1
              simp only [List.length_cons, List.length_nil] at *; omega)
          (by rw [hlen]
              have := hfx.hOrd3; have := hcnd.1; have := hcnd.2.1
              have := hfr.1; have := houtL; have := cfg.hMaxW; omega)
          (by rw [hlen]; exact hPostB.1) (fun i hi => by rw [hlen]; exact hPostB.2 i hi)
        rw [hlen] at hSuf
        exact ⟨hfx, _, hrUpd, hcur', hrst', hmf'', ho1, hs1, le_trans houtL hfr.1,
          hao', hasv', hasu', hgm', hSuf.1, hSuf.2,
          by simp [tsEmitSuffix_length, hlen, Nat.add_assoc],
          by have := hcnd.1; omega, hcnd.2.2.2.2.2.2.2.2.2.2⟩))
private theorem tsState_while {lib : List MiniInstr} {cfg : MiniCfg} {OuterMut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {origLen : ℕ} {mt : TSMeta} {stepBlk : List MiniInstr}
    {rIdx rBound : Fin 24} {lo hi stepTime : ℕ}
    {opsAt : ℕ → List T5StageOp} {curAt stAt ΔAt : ℕ → ℕ}
    {ExtraAt : ℕ → (Fin 24 → ℕ) → Prop}
    (hLoHi : lo ≤ hi) (hfpS0 : fp + 24 ≤ s0.mem.length)
    (hΔMono : ∀ i, i ≤ hi → ΔAt i ≤ ΔAt hi)
    (hΔMax : s0.mem.length + ΔAt hi + 36 ≤ cfg.maxMem)
    (hStep : ∀ idx, lo ≤ idx → idx < hi →
      MiniStateOk lib stepBlk cfg dataBits witBits
        (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt (opsAt idx)
          (curAt idx) (stAt idx) (ΔAt idx + 18)
          (fun env => env rIdx = idx ∧ env rBound = hi ∧ ExtraAt idx env))
        (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt (opsAt (idx + 1))
          (curAt (idx + 1)) (stAt (idx + 1)) (ΔAt (idx + 1))
          (fun env => env rIdx = idx + 1 ∧ env rBound = hi ∧ ExtraAt (idx + 1) env))
        stepTime) :
    MiniStateOk lib
      (whileMini ((MiniExpr.bin .lt (.var rIdx) (.var rBound) : MiniExpr 24).compile 0)
        stepBlk)
      cfg dataBits witBits
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt (opsAt lo)
        (curAt lo) (stAt lo) (ΔAt lo)
        (fun env => env rIdx = lo ∧ env rBound = hi ∧ ExtraAt lo env))
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt (opsAt hi)
        (curAt hi) (stAt hi) (ΔAt hi + 18) (ExtraAt hi))
      ((hi - lo + 1) * (stepTime + 11)) := by
  let condE : MiniExpr 24 := .bin .lt (.var rIdx) (.var rBound)
  let Inv : MiniState → Prop := fun s =>
    ∃ idx, lo ≤ idx ∧ idx ≤ hi ∧
      TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt (opsAt idx)
        (curAt idx) (stAt idx) (ΔAt idx)
        (fun env => env rIdx = idx ∧ env rBound = hi ∧ ExtraAt idx env) s
  let BodyPre : MiniState → Prop := fun s =>
    ∃ idx, lo ≤ idx ∧ idx < hi ∧
      TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt (opsAt idx)
        (curAt idx) (stAt idx) (ΔAt idx + 18)
        (fun env => env rIdx = idx ∧ env rBound = hi ∧ ExtraAt idx env) s
  let Post : MiniState → Prop :=
    TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt (opsAt hi)
      (curAt hi) (stAt hi) (ΔAt hi + 18) (ExtraAt hi)
  let Var : MiniState → ℕ := fun s => hi - readEnv fp 24 s rIdx
  have hmc : condE.memCost = 18 := rfl
  have htc : condE.timeCost = 9 := rfl
  have hW : MiniExecBlockOk lib (whileMini (condE.compile 0) stepBlk) cfg dataBits witBits
      Inv (fun _ s' => Post s') (fun s => (Var s + 1) * (condE.timeCost + stepTime + 2)) :=
    miniStateOk_whileExpr Inv BodyPre Post Var (readEnv fp 24) condE stepTime vs cs
      (fun s ⟨idx, _, hie, _, env, _, _, _, hmf, _, _, _, _, _, _, _, _, _, _, _, _⟩ => by
        rw [miniFrameOk_readEnv_eq hmf.1]
        have hsf : condE.safe cfg witBits s.mem env :=
          ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩
        have := hmf.2.2; have := hΔMono idx hie
        exact ⟨hmf.1, hsf, by rw [hmc]; omega⟩)
      (fun {codeW} hextW {offW msW bW remW} hcW hrelW hlenW hpcW
          ⟨idx, hlo, hhi, hst⟩ hcontW => by
        have hhi0 := hhi
        exact hStep idx hlo hhi hextW hcW hrelW hlenW hpcW hst fun s1 hpc1 hst1 => by
          have ⟨_, env1, _, _, _, hmf1, _, _, _, _, _, _, _, _, _, _, _, hex1⟩ := hst1
          have hvs : Var s1 < Var msW := by
            have ⟨_, env0, _, _, _, hmf0, _, _, _, _, _, _, _, _, _, _, _, hex0⟩ := hst
            dsimp only [Var]
            rw [miniFrameOk_readEnv_eq hmf1.1, miniFrameOk_readEnv_eq hmf0.1, hex1.1, hex0.1]
            omega
          exact hcontW s1 hpc1 ⟨⟨idx + 1, by omega, hhi0, hst1⟩, hvs⟩)
      (fun s s1 ⟨idx, _, hie, hfx, env, hrg, hcur, hrst, hmf, ho1, hs1, houtL, hao, hasv, hasu,
          hgm, hopsM, hreb, hlen, hcle, hex⟩ hfr _ hfs hcz => by
        rw [miniFrameOk_readEnv_eq hmf.1] at hcz hfs
        have hev : condE.eval cfg witBits s.mem env = if idx < hi then 1 else 0 := by
          dsimp only [condE, MiniExpr.eval, miniBinEval]; simp only [hex.1, hex.2.1]
        rw [hev] at hcz
        have hge : hi ≤ idx := by
          by_contra hn; exact absurd ((if_pos (by omega : idx < hi)).symm.trans hcz) (by decide)
        have hEq : idx = hi := by omega
        subst hEq
        have hmf' : MutFrameInv cfg (TSMut OuterMut mt) (fun _ => False) dataBits witBits fp 24
            s0 env vs cs (ΔAt idx + 18) s1 :=
          ⟨hfs, memFrame_false_to_mutFrame hmf.2.1 hfr,
            by have := hmf.2.2; dsimp only [condE] at *; rw [hmc] at *; omega⟩
        exact tsState_frameDisj hfx hrg hcur hrst hmf' hfr (fun _ h => False.elim h)
          ho1 hs1 houtL hfpS0 hao hasv hasu hgm hopsM hreb hlen hcle hex.2.2)
      (fun s s1 ⟨idx, hlo, hie, hfx, env, hrg, hcur, hrst, hmf, ho1, hs1, houtL, hao, hasv, hasu,
          hgm, hopsM, hreb, hlen, hcle, hex⟩ hfr _ hfs hcnz => by
        rw [miniFrameOk_readEnv_eq hmf.1] at hcnz hfs
        have hev : condE.eval cfg witBits s.mem env = if idx < hi then 1 else 0 := by
          dsimp only [condE, MiniExpr.eval, miniBinEval]; simp only [hex.1, hex.2.1]
        rw [hev] at hcnz
        have hlt : idx < hi := by by_contra hn; exact hcnz (if_neg hn)
        have hmf' : MutFrameInv cfg (TSMut OuterMut mt) (fun _ => False) dataBits witBits fp 24
            s0 env vs cs (ΔAt idx + 18) s1 :=
          ⟨hfs, memFrame_false_to_mutFrame hmf.2.1 hfr,
            by have := hmf.2.2; dsimp only [condE] at *; rw [hmc] at *; omega⟩
        have hv : Var s1 = Var s := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hfs, miniFrameOk_readEnv_eq hmf.1]
        exact ⟨⟨idx, hlo, hlt, tsState_frameDisj hfx hrg hcur hrst hmf' hfr
          (fun _ h => False.elim h) ho1 hs1 houtL hfpS0 hao hasv hasu hgm hopsM hreb
          hlen hcle hex⟩, le_of_eq hv⟩)
      (fun _ s' _ ⟨idx, _, hie, _, _, _, _, _, hmf, _⟩ => by
        have := hmf.2.2; have := hΔMono idx hie
        exact ⟨le_trans hmf.1.2.1 (by have := hmf.1.2.2.1; omega), by omega⟩)
      (fun _ p ⟨idx, hlo, hhi, hst⟩ => ⟨idx, hlo, hhi, tsState_with_pc p hst⟩)
      (fun _ _ => rfl)
      (fun _ p ⟨idx, hlo, hie, hst⟩ => ⟨idx, hlo, hie, tsState_with_pc p hst⟩)
      (fun _ p hst => tsState_with_pc p hst)
      (fun s ⟨_, _, hlt, _, _, _, _, _, hmf, _, _, _, _, _, _, _, _, _, _, _, hex⟩ => by
        dsimp only [Var]; rw [miniFrameOk_readEnv_eq hmf.1, hex.1]; exact Nat.sub_pos_of_lt hlt)
  intro code hext
  exact miniExecBlockOk_mono (Cost' := fun _ => (hi - lo + 1) * (stepTime + 11))
    (fun s hst => ⟨lo, le_rfl, hLoHi, hst⟩) (fun _ _ _ h => h)
    (fun s ⟨_, env, _, _, _, hmf, _, _, _, _, _, _, _, _, _, _, _, hex⟩ => by
      have hv : Var s = hi - lo := by
        dsimp only [Var]; rw [miniFrameOk_readEnv_eq hmf.1, hex.1]
      rw [hv, htc]; exact Nat.mul_le_mul_left _ (by omega))
    hW hext
private theorem tsAlloc_execOk {lib : List MiniInstr} {cfg : MiniCfg} {OrigMut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {r : Fin 24} {lenE : MiniExpr 24} {P Q : MiniState → Prop} {Δ len : ℕ}
    (hmE : lenE.memCost ≤ 16) (htE : lenE.timeCost ≤ 10)
    (hP : ∀ s, P s → ∃ (Mut : ℕ → Prop), ∃ env,
      MutFrameInv cfg Mut OrigMut dataBits witBits fp 24 s0 env vs cs Δ s ∧
      lenE.safe cfg witBits s.mem env ∧ lenE.eval cfg witBits s.mem env = len ∧
      s.mem.length + len + 40 ≤ cfg.maxMem ∧
      (∀ s' ptr, MutFrameInv cfg (fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + len)) OrigMut
          dataBits witBits fp 24 s0 (Function.update env r ptr) vs cs (Δ + len + 32) s' →
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 24) s s' →
        s.mem.length ≤ ptr → ptr + len ≤ s'.mem.length → Q s')) :
    MiniStateOk lib (tsAlloc r lenE) cfg dataBits witBits P Q 20 := by
  intro code hext off ms b rem hc hrel hlen hpc hp hcont
  obtain ⟨Mut, env, hmf, hsf, hev, hmx, hq⟩ := hP ms hp
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by omega)
    (mutStateOk_allocSet_le (Mut := Mut) (i := r) (lenE := lenE)
      (envOf := readEnv fp 24) (Δ := Δ)
      (fun s hEq => by
        subst s; rw [miniFrameOk_readEnv_eq hmf.1, hev]; exact ⟨hmf, hsf, by omega⟩)
      (fun s s' ptr hEq hp1 hpLen hf' hfr _ => by
        subst s; rw [miniFrameOk_readEnv_eq hmf.1, hev] at hf' hpLen
        exact hq s' ptr (mutFrameInv_mono_delta (by omega) hf') hfr hp1 hpLen)))
    hext hc hrel hlen hpc rfl hcont
private theorem tsFillSwap_execOk {lib : List MiniInstr} {cfg : MiniCfg} {OuterMut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {s0 msInit : MiniState} {vs cs : List ℕ}
    {mt : TSMeta} {arrReg lo1Reg hi1Reg : Fin 24} {arrPtr lo1 hi1 : ℕ}
    {target : List ℕ} {env0 : Fin 24 → ℕ} {Δ : ℕ}
    (hfx : TSFixed cfg mt) (hfpS0 : fp + 24 ≤ s0.mem.length)
    (hArr : arrReg = tsRSVW ∨ arrReg = tsRSUW)
    (hLo : lo1Reg = tsRT0 ∨ lo1Reg = tsRT1)
    (hHi : hi1Reg = tsRT1 ∨ hi1Reg = tsRT2)
    (hReg : env0 tsRLH = mt.lHalf ∧ env0 tsRB = mt.b ∧ env0 arrReg = arrPtr ∧
      env0 lo1Reg = lo1 ∧ env0 hi1Reg = hi1 ∧ env0 tsRT2 = 2 * mt.k + 2 * mt.cfgBits)
    (hBd : lo1 ≤ hi1 ∧ hi1 ≤ 2 * mt.k + 2 * mt.cfgBits)
    (hTgtLen : target.length = mt.b)
    (hTgt : ∀ idx, idx < mt.b → target.getD idx 0 =
      if lo1 ≤ idx ∧ idx < hi1 then 2 * mt.k + 2 * mt.cfgBits + (idx - lo1)
      else if 2 * mt.k + 2 * mt.cfgBits ≤ idx ∧ idx < mt.lHalf
        then lo1 + (idx - (2 * mt.k + 2 * mt.cfgBits))
      else idx)
    (hMut : ∀ a, arrPtr ≤ a ∧ a < arrPtr + mt.b → TSMut OuterMut mt a)
    (hs0Arr : s0.mem.length ≤ arrPtr)
    (hMax : s0.mem.length + Δ + 12 + (mt.b + 1) * 300 + 20 ≤ cfg.maxMem) :
    MiniStateOk lib (tsFillSwapProg arrReg lo1Reg hi1Reg) cfg dataBits witBits
      (fun s => s = msInit ∧
        MutFrameInv cfg (TSMut OuterMut mt) (fun _ => False) dataBits witBits fp 24
          s0 env0 vs cs Δ s ∧ arrPtr + mt.b ≤ s.mem.length)
      (fun s' => ∃ env',
        MutFrameInv cfg (TSMut OuterMut mt) (fun _ => False) dataBits witBits fp 24
          s0 env' vs cs (Δ + 12 + (mt.b + 1) * 300) s' ∧
        (∀ r : Fin 24, r ≠ tsRIdx → r ≠ tsRT3 → r ≠ tsRT4 → r ≠ tsRT5 → env' r = env0 r) ∧
        ArrOk cfg s'.mem arrPtr target ∧
        MemFrame cfg.M (fun a => (fp ≤ a ∧ a < fp + 24) ∨
          (arrPtr ≤ a ∧ a < arrPtr + mt.b)) msInit s')
      (12 + (mt.b + 1) * 160) := by
  intro code hext off ms b0 remFuel hc hrel hlen hpc ⟨hsInit, hmf0, harrLen0⟩ hcont
  subst hsInit
  have h1W : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have hBLe : mt.b ≤ 46 * (mt.k + 2) := tsFixed_b_le hfx
  have hLHLe : mt.lHalf ≤ 23 * (mt.k + 2) := tsFixed_lHalf_le hfx
  have hBW : 5 * mt.b < 2 ^ cfg.W := by
    have := hfx.hW; have := Nat.le_self_pow (by decide : 4 ≠ 0) (mt.k + 2); omega
  have hWStart : 2 * mt.k + 2 * mt.cfgBits ≤ mt.lHalf := by
    have hl := hfx.hlH; dsimp only [tsLHalf] at hl; rw [← hfx.hcfg] at hl; omega
  have hB2LH : mt.b = 2 * mt.lHalf := by rw [hfx.hb, tsB, hfx.hlH]
  have hDisj : ∀ r : Fin 24,
      (r = tsRLH ∨ r = tsRB ∨ r = arrReg ∨ r = lo1Reg ∨ r = hi1Reg ∨ r = tsRT2) →
      r ≠ tsRIdx ∧ r ≠ tsRT3 ∧ r ≠ tsRT4 ∧ r ≠ tsRT5 := by
    intro r hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact ⟨by decide, by decide, by decide, by decide⟩
      | (rcases hArr with rfl | rfl <;> exact ⟨by decide, by decide, by decide, by decide⟩)
      | (rcases hLo with rfl | rfl <;> exact ⟨by decide, by decide, by decide, by decide⟩)
      | (rcases hHi with rfl | rfl <;> exact ⟨by decide, by decide, by decide, by decide⟩)
  let in1E : MiniExpr 24 := .bin .mul
    (.bin .sub (.const 1) (.bin .lt (.var tsRIdx) (.var lo1Reg)))
    (.bin .lt (.var tsRIdx) (.var hi1Reg))
  let in2E : MiniExpr 24 := .bin .mul
    (.bin .sub (.const 1) (.bin .lt (.var tsRIdx) (.var tsRT2)))
    (.bin .lt (.var tsRIdx) (.var tsRLH))
  let valE : MiniExpr 24 := .bin .add
    (.bin .add
      (.bin .mul (.var tsRT3)
        (.bin .add (.var tsRT2) (.bin .sub (.var tsRIdx) (.var lo1Reg))))
      (.bin .mul (.var tsRT4)
        (.bin .add (.var lo1Reg) (.bin .sub (.var tsRIdx) (.var tsRT2)))))
    (.bin .mul (.bin .sub (.const 1) (.bin .add (.var tsRT3) (.var tsRT4))) (.var tsRIdx))
  let condE : MiniExpr 24 := .bin .lt (.var tsRIdx) (.var tsRB)
  let Inv : MiniState → Prop := fun s =>
    ∃ idx env, idx ≤ mt.b ∧
      MutFrameInv cfg (TSMut OuterMut mt) (fun _ => False) dataBits witBits fp 24
        s0 env vs cs (Δ + 12 + idx * 300) s ∧
      env tsRIdx = idx ∧
      (∀ r : Fin 24, r ≠ tsRIdx → r ≠ tsRT3 → r ≠ tsRT4 → r ≠ tsRT5 → env r = env0 r) ∧
      arrPtr + mt.b ≤ s.mem.length ∧
      MemFrame cfg.M (fun a => (fp ≤ a ∧ a < fp + 24) ∨
        (arrPtr ≤ a ∧ a < arrPtr + mt.b)) ms s ∧
      ∀ j, j < idx → s.mem.getD (arrPtr + j) 0 = target.getD j 0
  let BodyPre : MiniState → Prop := fun s =>
    ∃ idx env, idx < mt.b ∧
      MutFrameInv cfg (TSMut OuterMut mt) (fun _ => False) dataBits witBits fp 24
        s0 env vs cs (Δ + 12 + idx * 300 + 18) s ∧
      env tsRIdx = idx ∧
      (∀ r : Fin 24, r ≠ tsRIdx → r ≠ tsRT3 → r ≠ tsRT4 → r ≠ tsRT5 → env r = env0 r) ∧
      arrPtr + mt.b ≤ s.mem.length ∧
      MemFrame cfg.M (fun a => (fp ≤ a ∧ a < fp + 24) ∨
        (arrPtr ≤ a ∧ a < arrPtr + mt.b)) ms s ∧
      ∀ j, j < idx → s.mem.getD (arrPtr + j) 0 = target.getD j 0
  let Post : MiniState → Prop := fun s' =>
    ∃ env',
      MutFrameInv cfg (TSMut OuterMut mt) (fun _ => False) dataBits witBits fp 24
        s0 env' vs cs (Δ + 12 + (mt.b + 1) * 300) s' ∧
      (∀ r : Fin 24, r ≠ tsRIdx → r ≠ tsRT3 → r ≠ tsRT4 → r ≠ tsRT5 → env' r = env0 r) ∧
      ArrOk cfg s'.mem arrPtr target ∧
      MemFrame cfg.M (fun a => (fp ≤ a ∧ a < fp + 24) ∨
        (arrPtr ≤ a ∧ a < arrPtr + mt.b)) ms s'
  let Var : MiniState → ℕ := fun s => mt.b - readEnv fp 24 s tsRIdx
  have hS0 : MiniStateOk lib (tsSet tsRIdx (.const 0)) cfg dataBits witBits
      (fun s => s = ms) Inv 10 :=
    tsSet_execOk (Δ2 := Δ + 12) (fun s hsEq => by
      subst s
      have hmc : (MiniExpr.const 0 : MiniExpr 24).memCost = 2 := rfl
      have htc : (MiniExpr.const 0 : MiniExpr 24).timeCost = 1 := rfl
      have := hmf0.2.2; have : (mt.b + 1) * 300 = mt.b * 300 + 300 := Nat.add_one_mul _ _
      refine ⟨env0, hmf0, by dsimp only [MiniExpr.safe]; omega,
        by omega, by omega, fun s' hf' hfr => ?_⟩
      refine ⟨0, _, Nat.zero_le _, mutFrameInv_mono_delta (by dsimp [MiniExpr.memCost]; omega) hf',
        Function.update_self _ _ _, fun r h0 _ _ _ => Function.update_of_ne h0 _ _,
        le_trans harrLen0 hfr.1,
        memFrame_trans ⟨le_rfl, fun _ _ _ _ => rfl⟩ hfr (fun _ _ h => Or.inl h),
        fun _ hj => absurd hj (Nat.not_lt_zero _)⟩) (by simp [MiniExpr.memCost])
  let stepBlk := tsSeqs [
    tsSet tsRT3 in1E, tsSet tsRT4 in2E, tsSet tsRT5 valE,
    tsStore (.bin .add (.var arrReg) (.var tsRIdx)) (.var tsRT5),
    tsSet tsRIdx (.bin .add (.var tsRIdx) (.const 1))]
  have hStep : MiniExecBlockOk lib stepBlk cfg dataBits witBits BodyPre
      (fun sc s' => Inv s' ∧ Var s' < Var sc) (fun _ => 145) := by
    intro c' he' o' msW bW rW hcW hrelW hlenW hpcW ⟨idx, env, hidx, hmf, hri, hkeep,
      harrL, hfrMs, hprev⟩ hcontW
    have eLh : env tsRLH = mt.lHalf :=
      (hkeep _ (hDisj _ (Or.inl rfl)).1 (hDisj _ (Or.inl rfl)).2.1
        (hDisj _ (Or.inl rfl)).2.2.1 (hDisj _ (Or.inl rfl)).2.2.2).trans hReg.1
    have eArr : env arrReg = arrPtr :=
      (hkeep _ (hDisj _ (Or.inr (Or.inr (Or.inl rfl)))).1
        (hDisj _ (Or.inr (Or.inr (Or.inl rfl)))).2.1
        (hDisj _ (Or.inr (Or.inr (Or.inl rfl)))).2.2.1
        (hDisj _ (Or.inr (Or.inr (Or.inl rfl)))).2.2.2).trans hReg.2.2.1
    have eLo : env lo1Reg = lo1 :=
      (hkeep _ (hDisj _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).1
        (hDisj _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).2.1
        (hDisj _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).2.2.1
        (hDisj _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).2.2.2).trans hReg.2.2.2.1
    have eHi : env hi1Reg = hi1 :=
      (hkeep _ (hDisj _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).1
        (hDisj _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).2.1
        (hDisj _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).2.2.1
        (hDisj _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).2.2.2).trans hReg.2.2.2.2.1
    have eT2 : env tsRT2 = 2 * mt.k + 2 * mt.cfgBits :=
      (hkeep _ (hDisj _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))).1
        (hDisj _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))).2.1
        (hDisj _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))).2.2.1
        (hDisj _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))).2.2.2).trans hReg.2.2.2.2.2
    let vIn1 := if lo1 ≤ idx ∧ idx < hi1 then 1 else 0
    let vIn2 := if 2 * mt.k + 2 * mt.cfgBits ≤ idx ∧ idx < mt.lHalf then 1 else 0
    let vVal := target.getD idx 0
    have hv1Le : vIn1 ≤ 1 := by dsimp only [vIn1]; split_ifs <;> omega
    have hv2Le : vIn2 ≤ 1 := by dsimp only [vIn2]; split_ifs <;> omega
    have hValBd : vVal < mt.b := by
      dsimp only [vVal]; rw [hTgt idx hidx]; split_ifs with h1 h2 <;> omega
    let env1 := Function.update env tsRT3 vIn1
    let env2 := Function.update env1 tsRT4 vIn2
    let env3 := Function.update env2 tsRT5 vVal
    let env4 := Function.update env3 tsRIdx (idx + 1)
    have hMulIdx : idx * 300 + 300 ≤ (mt.b + 1) * 300 := by
      have : idx * 300 + 300 = (idx + 1) * 300 := (Nat.add_one_mul idx 300).symm
      rw [this]; exact Nat.mul_le_mul_right 300 (by omega)
    have hK1 : ∀ r : Fin 24, r ≠ tsRIdx → r ≠ tsRT3 → r ≠ tsRT4 → r ≠ tsRT5 → env1 r = env0 r :=
      fun r h0 h3 h4 h5 => (Function.update_of_ne h3 _ _).trans (hkeep r h0 h3 h4 h5)
    have hK2 : ∀ r : Fin 24, r ≠ tsRIdx → r ≠ tsRT3 → r ≠ tsRT4 → r ≠ tsRT5 → env2 r = env0 r :=
      fun r h0 h3 h4 h5 => (Function.update_of_ne h4 _ _).trans (hK1 r h0 h3 h4 h5)
    have hK3 : ∀ r : Fin 24, r ≠ tsRIdx → r ≠ tsRT3 → r ≠ tsRT4 → r ≠ tsRT5 → env3 r = env0 r :=
      fun r h0 h3 h4 h5 => (Function.update_of_ne h5 _ _).trans (hK2 r h0 h3 h4 h5)
    have hK4 : ∀ r : Fin 24, r ≠ tsRIdx → r ≠ tsRT3 → r ≠ tsRT4 → r ≠ tsRT5 → env4 r = env0 r :=
      fun r h0 h3 h4 h5 => (Function.update_of_ne h0 _ _).trans (hK3 r h0 h3 h4 h5)
    have hS1 : MiniStateOk lib (tsSet tsRT3 in1E) cfg dataBits witBits (fun s => s = msW)
        (fun s => MutFrameInv cfg (TSMut OuterMut mt) (fun _ => False) dataBits witBits fp 24
            s0 env1 vs cs (Δ + 12 + idx * 300 + 70) s ∧
          arrPtr + mt.b ≤ s.mem.length ∧
          MemFrame cfg.M (fun a => (fp ≤ a ∧ a < fp + 24) ∨
            (arrPtr ≤ a ∧ a < arrPtr + mt.b)) ms s ∧
          ∀ j, j < idx → s.mem.getD (arrPtr + j) 0 = target.getD j 0) 27 :=
      tsSet_execOk (Δ1 := Δ + 12 + idx * 300 + 18) (Δ2 := Δ + 12 + idx * 300 + 70)
        (fun s hsEq => by
        subst s
        have hmc : in1E.memCost = 42 := rfl
        have htc : in1E.timeCost = 21 := rfl
        have hsf : in1E.safe cfg witBits msW.mem env := by
          dsimp only [in1E, MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
          simp only [hri, eLo, eHi, or_true, true_or, and_true, true_and, h1W]
          split_ifs <;> omega
        have := hmf.2.2
        refine ⟨env, hmf, hsf, by omega, by omega, fun s' hf' hfr => ?_⟩
        have hev : in1E.eval cfg witBits msW.mem env = vIn1 := by
          dsimp only [in1E, vIn1, MiniExpr.eval, miniBinEval]; simp only [hri, eLo, eHi]
          by_cases h1 : idx < lo1 <;> by_cases h2 : idx < hi1 <;> simp [h1, h2]
        rw [hev] at hf'
        refine ⟨mutFrameInv_mono_delta (by rw [hmc]) hf', le_trans harrL hfr.1,
          memFrame_trans hfrMs hfr (fun _ _ h => Or.inl h), fun j hj => ?_⟩
        have hg := hfr.2 (arrPtr + j) (by omega) (by omega)
          (by have := cfg.minAddr_ge; have := hmf0.1.2.1; omega)
        rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD, hprev j hj])
        (by dsimp [in1E, MiniExpr.memCost]; omega)
    have hS2 : MiniStateOk lib (tsSet tsRT4 in2E) cfg dataBits witBits
        (fun s => MutFrameInv cfg (TSMut OuterMut mt) (fun _ => False) dataBits witBits fp 24
            s0 env1 vs cs (Δ + 12 + idx * 300 + 70) s ∧
          arrPtr + mt.b ≤ s.mem.length ∧
          MemFrame cfg.M (fun a => (fp ≤ a ∧ a < fp + 24) ∨
            (arrPtr ≤ a ∧ a < arrPtr + mt.b)) ms s ∧
          ∀ j, j < idx → s.mem.getD (arrPtr + j) 0 = target.getD j 0)
        (fun s => MutFrameInv cfg (TSMut OuterMut mt) (fun _ => False) dataBits witBits fp 24
            s0 env2 vs cs (Δ + 12 + idx * 300 + 122) s ∧
          arrPtr + mt.b ≤ s.mem.length ∧
          MemFrame cfg.M (fun a => (fp ≤ a ∧ a < fp + 24) ∨
            (arrPtr ≤ a ∧ a < arrPtr + mt.b)) ms s ∧
          ∀ j, j < idx → s.mem.getD (arrPtr + j) 0 = target.getD j 0) 27 :=
      tsSet_execOk (Δ1 := Δ + 12 + idx * 300 + 70) (Δ2 := Δ + 12 + idx * 300 + 122)
        (fun s ⟨hf, haL, hfrS, hpr⟩ => by
        have hmc : in2E.memCost = 42 := rfl
        have htc : in2E.timeCost = 21 := rfl
        have e1Idx : env1 tsRIdx = idx := (Function.update_of_ne (by decide) _ _).trans hri
        have e1T2 : env1 tsRT2 = 2 * mt.k + 2 * mt.cfgBits :=
          (hK1 _ (hDisj _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))).1
            (hDisj _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))).2.1
            (hDisj _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))).2.2.1
            (hDisj _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))).2.2.2).trans hReg.2.2.2.2.2
        have e1LH : env1 tsRLH = mt.lHalf :=
          (hK1 _ (hDisj _ (Or.inl rfl)).1 (hDisj _ (Or.inl rfl)).2.1
            (hDisj _ (Or.inl rfl)).2.2.1 (hDisj _ (Or.inl rfl)).2.2.2).trans hReg.1
        have hsf : in2E.safe cfg witBits s.mem env1 := by
          dsimp only [in2E, MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
          simp only [e1Idx, e1T2, e1LH, or_true, true_or, and_true, true_and, h1W]
          split_ifs <;> omega
        have := hf.2.2
        refine ⟨env1, hf, hsf, by omega, by omega, fun s' hf' hfr => ?_⟩
        have hev : in2E.eval cfg witBits s.mem env1 = vIn2 := by
          dsimp only [in2E, vIn2, MiniExpr.eval, miniBinEval]; simp only [e1Idx, e1T2, e1LH]
          by_cases h1 : idx < 2 * mt.k + 2 * mt.cfgBits <;> by_cases h2 : idx < mt.lHalf <;>
            simp [h1, h2]
        rw [hev] at hf'
        refine ⟨mutFrameInv_mono_delta (by rw [hmc]) hf', le_trans haL hfr.1,
          memFrame_trans hfrS hfr (fun _ _ h => Or.inl h), fun j hj => ?_⟩
        have hg := hfr.2 (arrPtr + j) (by omega) (by omega)
          (by have := cfg.minAddr_ge; have := hmf0.1.2.1; omega)
        rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD, hpr j hj])
        (by simp [in2E, MiniExpr.memCost])
    have hS3 : MiniStateOk lib (tsSet tsRT5 valE) cfg dataBits witBits
        (fun s => MutFrameInv cfg (TSMut OuterMut mt) (fun _ => False) dataBits witBits fp 24
            s0 env2 vs cs (Δ + 12 + idx * 300 + 122) s ∧
          arrPtr + mt.b ≤ s.mem.length ∧
          MemFrame cfg.M (fun a => (fp ≤ a ∧ a < fp + 24) ∨
            (arrPtr ≤ a ∧ a < arrPtr + mt.b)) ms s ∧
          ∀ j, j < idx → s.mem.getD (arrPtr + j) 0 = target.getD j 0)
        (fun s => MutFrameInv cfg (TSMut OuterMut mt) (fun _ => False) dataBits witBits fp 24
            s0 env3 vs cs (Δ + 12 + idx * 300 + 244) s ∧
          arrPtr + mt.b ≤ s.mem.length ∧
          MemFrame cfg.M (fun a => (fp ≤ a ∧ a < fp + 24) ∨
            (arrPtr ≤ a ∧ a < arrPtr + mt.b)) ms s ∧
          ∀ j, j < idx → s.mem.getD (arrPtr + j) 0 = target.getD j 0) 62 :=
      tsSet_execOk (Δ1 := Δ + 12 + idx * 300 + 122) (Δ2 := Δ + 12 + idx * 300 + 244)
        (fun s ⟨hf, haL, hfrS, hpr⟩ => by
        have hmc : valE.memCost = 112 := rfl
        have htc : valE.timeCost = 56 := rfl
        have e2Idx : env2 tsRIdx = idx := by
          dsimp only [env2, env1]
          rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hri
        have e2Lo : env2 lo1Reg = lo1 :=
          (hK2 _ (hDisj _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).1
            (hDisj _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).2.1
            (hDisj _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).2.2.1
            (hDisj _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).2.2.2).trans hReg.2.2.2.1
        have e2T2 : env2 tsRT2 = 2 * mt.k + 2 * mt.cfgBits :=
          (hK2 _ (hDisj _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))).1
            (hDisj _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))).2.1
            (hDisj _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))).2.2.1
            (hDisj _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))).2.2.2).trans hReg.2.2.2.2.2
        have e2T3 : env2 tsRT3 = vIn1 := by
          dsimp only [env2, env1]; rw [Function.update_of_ne (by decide), Function.update_self]
        have e2T4 : env2 tsRT4 = vIn2 := Function.update_self _ _ _
        have hsf : valE.safe cfg witBits s.mem env2 := by
          dsimp only [valE, MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
          have hm1 : vIn1 * (2 * mt.k + 2 * mt.cfgBits + (idx - lo1)) ≤ 2 * mt.b := by
            dsimp only [vIn1]; split_ifs <;> (simp; try omega)
          have hm2 : vIn2 * (lo1 + (idx - (2 * mt.k + 2 * mt.cfgBits))) ≤ 2 * mt.b := by
            dsimp only [vIn2]; split_ifs <;> (simp; try omega)
          have hm3 : (1 - (vIn1 + vIn2)) * idx ≤ mt.b := by
            dsimp only [vIn1, vIn2]; split_ifs <;> (simp; try omega)
          have h12 : vIn1 + vIn2 ≤ 1 := by dsimp only [vIn1, vIn2]; split_ifs <;> omega
          simp only [e2Idx, e2Lo, e2T2, e2T3, e2T4, or_true, true_or, and_true, true_and, h1W]
          all_goals omega
        have := hf.2.2
        refine ⟨env2, hf, hsf, by omega, by omega, fun s' hf' hfr => ?_⟩
        have hev : valE.eval cfg witBits s.mem env2 = vVal := by
          dsimp only [valE, vVal, MiniExpr.eval, miniBinEval]
          simp only [e2Idx, e2Lo, e2T2, e2T3, e2T4, hTgt idx hidx]
          dsimp only [vIn1, vIn2]
          split_ifs <;> (simp; try omega)
        rw [hev] at hf'
        refine ⟨mutFrameInv_mono_delta (by rw [hmc]) hf', le_trans haL hfr.1,
          memFrame_trans hfrS hfr (fun _ _ h => Or.inl h), fun j hj => ?_⟩
        have hg := hfr.2 (arrPtr + j) (by omega) (by omega)
          (by have := cfg.minAddr_ge; have := hmf0.1.2.1; omega)
        rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD, hpr j hj])
        (by simp [valE, MiniExpr.memCost])
    have hS4 : MiniStateOk lib (tsStore (.bin .add (.var arrReg) (.var tsRIdx)) (.var tsRT5))
        cfg dataBits witBits
        (fun s => MutFrameInv cfg (TSMut OuterMut mt) (fun _ => False) dataBits witBits fp 24
            s0 env3 vs cs (Δ + 12 + idx * 300 + 244) s ∧
          arrPtr + mt.b ≤ s.mem.length ∧
          MemFrame cfg.M (fun a => (fp ≤ a ∧ a < fp + 24) ∨
            (arrPtr ≤ a ∧ a < arrPtr + mt.b)) ms s ∧
          ∀ j, j < idx → s.mem.getD (arrPtr + j) 0 = target.getD j 0)
        (fun s => MutFrameInv cfg (TSMut OuterMut mt) (fun _ => False) dataBits witBits fp 24
            s0 env3 vs cs (Δ + 12 + idx * 300 + 270) s ∧
          arrPtr + mt.b ≤ s.mem.length ∧
          MemFrame cfg.M (fun a => (fp ≤ a ∧ a < fp + 24) ∨
            (arrPtr ≤ a ∧ a < arrPtr + mt.b)) ms s ∧
          ∀ j, j < idx + 1 → s.mem.getD (arrPtr + j) 0 = target.getD j 0) 14 :=
      miniStateOk_mono (fun _ h => h) (fun _ h => h) (by simp [MiniExpr.timeCost])
        (mutStateOk_store_le (envOf := readEnv fp 24) (Δ := Δ + 12 + idx * 300 + 244)
          (fun s ⟨hf, haL, _, _⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have e3Arr : env3 arrReg = arrPtr :=
              (hK3 _ (hDisj _ (Or.inr (Or.inr (Or.inl rfl)))).1
                (hDisj _ (Or.inr (Or.inr (Or.inl rfl)))).2.1
                (hDisj _ (Or.inr (Or.inr (Or.inl rfl)))).2.2.1
                (hDisj _ (Or.inr (Or.inr (Or.inl rfl)))).2.2.2).trans hReg.2.2.1
            have e3Idx : env3 tsRIdx = idx := by
              dsimp only [env3, env2, env1]
              rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
                Function.update_of_ne (by decide)]; exact hri
            have hevA : (MiniExpr.bin .add (.var arrReg) (.var tsRIdx) : MiniExpr 24).eval
                cfg witBits s.mem env3 = arrPtr + idx := by
              dsimp only [MiniExpr.eval, miniBinEval]; rw [e3Arr, e3Idx]
            have hsfA : (MiniExpr.bin .add (.var arrReg) (.var tsRIdx) : MiniExpr 24).safe
                cfg witBits s.mem env3 :=
              ⟨by simp [isMiniBinOp], trivial, trivial, by
                dsimp only [MiniExpr.eval, miniBinEval]; rw [e3Arr, e3Idx]
                exact lt_of_lt_of_le (by omega) (lt_of_le_of_lt haL
                  (lt_of_le_of_lt (by have := hf.2.2; omega) cfg.hMaxW))⟩
            have := hf.2.2
            refine ⟨hf, hsfA, trivial, by simp only [MiniExpr.memCost]; omega, ?_⟩
            rw [hevA]
            exact ⟨hMut _ ⟨by omega, by omega⟩, by omega, Or.inr (by omega), by omega⟩)
          (fun s s' ⟨hf, haL, hfrS, hpr⟩ hf' hsl' _ hpres hval' => by
            have e3Arr : env3 arrReg = arrPtr :=
              (hK3 _ (hDisj _ (Or.inr (Or.inr (Or.inl rfl)))).1
                (hDisj _ (Or.inr (Or.inr (Or.inl rfl)))).2.1
                (hDisj _ (Or.inr (Or.inr (Or.inl rfl)))).2.2.1
                (hDisj _ (Or.inr (Or.inr (Or.inl rfl)))).2.2.2).trans hReg.2.2.1
            have e3Idx : env3 tsRIdx = idx := by
              dsimp only [env3, env2, env1]
              rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
                Function.update_of_ne (by decide)]; exact hri
            have hevA : (MiniExpr.bin .add (.var arrReg) (.var tsRIdx) : MiniExpr 24).eval
                cfg witBits s.mem env3 = arrPtr + idx := by
              dsimp only [MiniExpr.eval, miniBinEval]; rw [e3Arr, e3Idx]
            have hevV : (MiniExpr.var tsRT5 : MiniExpr 24).eval cfg witBits s.mem env3 = vVal :=
              show env3 tsRT5 = vVal from Function.update_self _ _ _
            rw [miniFrameOk_readEnv_eq hf.1] at hf' hpres hval'
            rw [hevA] at hpres hval'; rw [hevV] at hval'
            have hfr' : MemFrame cfg.M (fun a => (fp ≤ a ∧ a < fp + 24) ∨
                (arrPtr ≤ a ∧ a < arrPtr + mt.b)) ms s' := by
              refine memFrame_trans hfrS ⟨hsl', fun a ha hna hne => ?_⟩ (fun _ _ h => Or.inr h)
              exact hpres a ha (fun h => hna (h ▸ ⟨by omega, by omega⟩)) hne
            refine ⟨mutFrameInv_mono_delta (by simp only [MiniExpr.memCost]; omega) hf',
              le_trans haL hsl', hfr', fun j hj => ?_⟩
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
            · have hg := hpres (arrPtr + j) (by omega) (by omega)
                (by have := cfg.minAddr_ge; have := hmf0.1.2.1; omega)
              rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD, hpr j hlt]
            · rw [List.getD_eq_getElem?_getD, hval']; rfl))
    have hS5' : MiniStateOk lib (tsSet tsRIdx (.bin .add (.var tsRIdx) (.const 1))) cfg dataBits
        witBits
        (fun s => MutFrameInv cfg (TSMut OuterMut mt) (fun _ => False) dataBits witBits fp 24
            s0 env3 vs cs (Δ + 12 + idx * 300 + 270) s ∧
          arrPtr + mt.b ≤ s.mem.length ∧
          MemFrame cfg.M (fun a => (fp ≤ a ∧ a < fp + 24) ∨
            (arrPtr ≤ a ∧ a < arrPtr + mt.b)) ms s ∧
          ∀ j, j < idx + 1 → s.mem.getD (arrPtr + j) 0 = target.getD j 0)
        (fun s' => Inv s' ∧ Var s' < Var msW) 11 :=
      tsSet_execOk (Δ1 := Δ + 12 + idx * 300 + 270) (Δ2 := Δ + 12 + (idx + 1) * 300)
        (fun s ⟨hf, haL, hfrS, hpr⟩ => by
          have hmc : (MiniExpr.bin .add (.var tsRIdx) (.const 1) : MiniExpr 24).memCost = 12 := rfl
          have htc : (MiniExpr.bin .add (.var tsRIdx) (.const 1) : MiniExpr 24).timeCost = 6 := rfl
          have e3Idx : env3 tsRIdx = idx := by
            dsimp only [env3, env2, env1]
            rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
              Function.update_of_ne (by decide)]; exact hri
          have hsf : (MiniExpr.bin .add (.var tsRIdx) (.const 1) : MiniExpr 24).safe
              cfg witBits s.mem env3 :=
            ⟨by simp [isMiniBinOp], trivial, h1W,
              by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]; rw [e3Idx]; omega⟩
          have := hf.2.2
          refine ⟨env3, hf, hsf, by omega, by omega, fun s' hf' hfr => ?_⟩
          have hev : (MiniExpr.bin .add (.var tsRIdx) (.const 1) : MiniExpr 24).eval
              cfg witBits s.mem env3 = idx + 1 := by
            dsimp only [MiniExpr.eval, miniBinEval]; rw [e3Idx]
          rw [hev] at hf'
          have hVlt : Var s' < Var msW := by
            dsimp only [Var]
            rw [miniFrameOk_readEnv_eq hf'.1, miniFrameOk_readEnv_eq hmf.1, hri,
              Function.update_self]; omega
          refine ⟨⟨idx + 1, env4, hidx,
            mutFrameInv_mono_delta (by rw [hmc, Nat.add_one_mul]; omega) hf',
            Function.update_self _ _ _, hK4, le_trans haL hfr.1,
            memFrame_trans hfrS hfr (fun _ _ h => Or.inl h), fun j hj => ?_⟩, hVlt⟩
          have hg := hfr.2 (arrPtr + j) (by omega) (by omega)
            (by have := cfg.minAddr_ge; have := hmf0.1.2.1; omega)
          rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD, hpr j hj])
        (by simp only [MiniExpr.memCost]; rw [Nat.add_one_mul]; omega)
    have hSeqS : MiniStateOk lib stepBlk cfg dataBits witBits (fun s => s = msW)
        (fun s' => Inv s' ∧ Var s' < Var msW) 145 :=
      miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
        (miniStateOk_seq hS1 (miniStateOk_seq hS2 (miniStateOk_seq hS3 (miniStateOk_seq hS4 hS5'))))
    exact hSeqS he' hcW hrelW hlenW hpcW rfl hcontW
  have hmc : condE.memCost = 18 := rfl
  have htc : condE.timeCost = 9 := rfl
  have hWhile : MiniStateOk lib (whileMini (condE.compile 0) stepBlk) cfg dataBits witBits
      Inv Post ((mt.b + 1) * 156) := fun {cW} heW =>
    miniExecBlockOk_mono (Cost' := fun _ => (mt.b + 1) * 156) (fun _ h => h) (fun _ _ _ h => h)
      (fun s ⟨idx, env, hie, hmf, hri, _, _, _, _⟩ => by
        have hv : Var s = mt.b - idx := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hmf.1, hri]
        rw [hv, htc]; exact Nat.mul_le_mul (by omega) (by omega))
      (miniStateOk_whileExpr Inv BodyPre Post Var (readEnv fp 24) condE 145 vs cs
        (fun s ⟨idx, env, hie, hmf, hri, _, _, _, _⟩ => by
          rw [miniFrameOk_readEnv_eq hmf.1]
          have hMul : idx * 300 ≤ mt.b * 300 := Nat.mul_le_mul_right _ hie
          have hB1 : (mt.b + 1) * 300 = mt.b * 300 + 300 := Nat.add_one_mul _ _
          have := hmf.2.2
          exact ⟨hmf.1, ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩, by rw [hmc]; omega⟩)
        hStep
        (fun s s1 ⟨idx, env, hie, hmf, hri, hkeep, haL, hfrS, hpr⟩ hfr hml hfs hcz => by
          rw [miniFrameOk_readEnv_eq hmf.1] at hcz hfs
          have eb : env tsRB = mt.b :=
            (hkeep _ (hDisj _ (Or.inr (Or.inl rfl))).1 (hDisj _ (Or.inr (Or.inl rfl))).2.1
              (hDisj _ (Or.inr (Or.inl rfl))).2.2.1
              (hDisj _ (Or.inr (Or.inl rfl))).2.2.2).trans hReg.2.1
          have hev : condE.eval cfg witBits s.mem env = if idx < mt.b then 1 else 0 := by
            dsimp only [condE, MiniExpr.eval, miniBinEval]; simp only [hri, eb]
          rw [hev] at hcz
          have hge : mt.b ≤ idx := by
            by_contra hn; exact absurd ((if_pos (by omega : idx < mt.b)).symm.trans hcz) (by decide)
          have hEq : idx = mt.b := by omega
          subst hEq
          have hmf' : MutFrameInv cfg (TSMut OuterMut mt) (fun _ => False) dataBits witBits fp 24
              s0 env vs cs (Δ + 12 + (mt.b + 1) * 300) s1 :=
            ⟨hfs, memFrame_false_to_mutFrame hmf.2.1 hfr,
              by have := hmf.2.2; rw [hmc] at hml
                 rw [Nat.add_one_mul]; omega⟩
          have hfr' := memFrame_trans hfrS hfr (fun _ _ h => False.elim h)
          have haL' : arrPtr + target.length ≤ s1.mem.length := by
            rw [hTgtLen]; exact le_trans haL hfr.1
          have haW : arrPtr + target.length < 2 ^ cfg.W :=
            lt_of_le_of_lt haL' (lt_of_le_of_lt hmf'.2.2 (lt_of_le_of_lt (by omega) cfg.hMaxW))
          refine ⟨env, hmf', hkeep, ⟨haL', haW, fun j hj => ?_⟩, hfr'⟩
          rw [hTgtLen] at hj
          have hneM : arrPtr + j ≠ cfg.M := by have := cfg.minAddr_ge; have := hmf0.1.2.1; omega
          have hg := hfr.2 (arrPtr + j) (by omega) (fun h => h) hneM
          have hget : s1.mem.getD (arrPtr + j) 0 = target[j]'(by rw [hTgtLen]; exact hj) := by
            rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD, hpr j hj,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hTgtLen]; exact hj)]
            rfl
          have hval : target[j]'(by rw [hTgtLen]; exact hj) < mt.b := by
            have := hTgt j hj
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hTgtLen]; exact hj),
              Option.getD_some] at this
            split_ifs at this <;> omega
          exact ⟨hneM, hget, by omega⟩)
        (fun s s1 ⟨idx, env, hie, hmf, hri, hkeep, haL, hfrS, hpr⟩ hfr hml hfs hcnz => by
          rw [miniFrameOk_readEnv_eq hmf.1] at hcnz hfs
          have eb : env tsRB = mt.b :=
            (hkeep _ (hDisj _ (Or.inr (Or.inl rfl))).1 (hDisj _ (Or.inr (Or.inl rfl))).2.1
              (hDisj _ (Or.inr (Or.inl rfl))).2.2.1
              (hDisj _ (Or.inr (Or.inl rfl))).2.2.2).trans hReg.2.1
          have hev : condE.eval cfg witBits s.mem env = if idx < mt.b then 1 else 0 := by
            dsimp only [condE, MiniExpr.eval, miniBinEval]; simp only [hri, eb]
          rw [hev] at hcnz
          have hlt : idx < mt.b := by by_contra hn; exact hcnz (if_neg hn)
          have hv : Var s1 = Var s := by
            dsimp only [Var]; rw [miniFrameOk_readEnv_eq hfs, miniFrameOk_readEnv_eq hmf.1]
          have hmf' : MutFrameInv cfg (TSMut OuterMut mt) (fun _ => False) dataBits witBits fp 24
              s0 env vs cs (Δ + 12 + idx * 300 + 18) s1 :=
            ⟨hfs, memFrame_false_to_mutFrame hmf.2.1 hfr,
              by have := hmf.2.2; rw [hmc] at hml; omega⟩
          have hfr' := memFrame_trans hfrS hfr (fun _ _ h => False.elim h)
          refine ⟨⟨idx, env, hlt, hmf', hri, hkeep, le_trans haL hfr.1, hfr', fun j hj => ?_⟩,
            le_of_eq hv⟩
          have hg := hfr.2 (arrPtr + j) (by omega) (fun h => h)
            (by have := cfg.minAddr_ge; have := hmf0.1.2.1; omega)
          rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD, hpr j hj])
        (fun _ s' _ ⟨idx, _, hie, hmf, _⟩ => by
          have hMul : idx * 300 ≤ mt.b * 300 := Nat.mul_le_mul_right _ hie
          have hB1 : (mt.b + 1) * 300 = mt.b * 300 + 300 := Nat.add_one_mul _ _
          have := hmf.2.2
          exact ⟨le_trans hmf.1.2.1 (by have := hmf.1.2.2.1; omega), by omega⟩)
        (fun _ p ⟨idx, env, hlt, hmf, hri, hkeep, haL, hfrS, hpr⟩ =>
          ⟨idx, env, hlt, mutFrameInv_with_pc p hmf, hri, hkeep, haL, hfrS, hpr⟩)
        (fun _ _ => rfl)
        (fun _ p ⟨idx, env, hie, hmf, hri, hkeep, haL, hfrS, hpr⟩ =>
          ⟨idx, env, hie, mutFrameInv_with_pc p hmf, hri, hkeep, haL, hfrS, hpr⟩)
        (fun _ p ⟨env', hmf', hkeep', ha, hfr'⟩ =>
          ⟨env', mutFrameInv_with_pc p hmf', hkeep', ha, hfr'⟩)
        (fun s ⟨idx, _, hlt, hmf, hri, _⟩ => by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hmf.1, hri]; omega)) heW
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h)
    (by have : 10 + (mt.b + 1) * 156 ≤ 12 + (mt.b + 1) * 160 := by omega
        exact this)
    (miniStateOk_seq hS0 hWhile)) hext hc hrel hlen hpc rfl hcont
private theorem seqMini_assoc (b1 b2 b3 : List MiniInstr) :
    seqMini (seqMini b1 b2) b3 = seqMini b1 (seqMini b2 b3) := by
  simp only [seqMini, shiftMiniBlock, List.map_append, List.map_map, List.append_assoc,
    List.length_append, List.length_map]
  congr 2; apply congrArg (List.map · b3)
  funext ⟨op, imm⟩
  exact (shiftMiniLocal_add b1.length b2.length ⟨op, imm⟩).symm
private theorem tsSeqs_append (xs ys : List (List MiniInstr)) (hx : xs ≠ []) (hy : ys ≠ []) :
    tsSeqs (xs ++ ys) = seqMini (tsSeqs xs) (tsSeqs ys) := by
  induction xs with
  | nil => exact absurd rfl hx
  | cons a tl ih =>
    cases tl with
    | nil =>
      cases ys with
      | nil => exact absurd rfl hy
      | cons b ys' => rfl
    | cons b tl' =>
      have hne : b :: tl' ≠ [] := List.cons_ne_nil _ _
      change seqMini a (tsSeqs ((b :: tl') ++ ys)) =
        seqMini (seqMini a (tsSeqs (b :: tl'))) (tsSeqs ys)
      rw [ih hne, seqMini_assoc]
private theorem tsSet_mutStep {lib : List MiniInstr} {cfg : MiniCfg} {Mut OrigMut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {r : Fin 24} {e : MiniExpr 24} {P Q : MiniState → Prop} {Δ maxT : ℕ}
    (hmE : e.memCost ≤ 110) (htE : e.timeCost ≤ 80) (hMaxT : 85 ≤ maxT)
    (hP : ∀ s, P s → ∃ env,
      MutFrameInv cfg Mut OrigMut dataBits witBits fp 24 s0 env vs cs Δ s ∧
      e.safe cfg witBits s.mem env ∧ s.mem.length + 132 ≤ cfg.maxMem ∧
      (∀ s', MutFrameInv cfg Mut OrigMut dataBits witBits fp 24 s0
          (Function.update env r (e.eval cfg witBits s.mem env)) vs cs (Δ + 120) s' →
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 24) s s' → Q s')) :
    MiniStateOk lib (tsSet r e) cfg dataBits witBits P Q maxT :=
  tsSet_execOk (Δ2 := Δ + 120) (fun s hp => by
    obtain ⟨env, hmf, hsf, hmx, hq⟩ := hP s hp
    exact ⟨env, hmf, hsf, by omega, by omega,
      fun s' hf' hfr => hq s' (mutFrameInv_mono_delta (by omega) hf') hfr⟩) (by omega)
attribute [local irreducible] buildQStepCircuit in
private theorem tsP0_setup_execOk {lib : List MiniInstr} {offs : QBuildOffsets}
    {qBuildOff : ℕ} {cfg : MiniCfg} {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp : ℕ} {s0 ms0 : MiniState} {vs cs : List ℕ} {k : ℕ}
    (hQBuild : MiniSubSpec (buildQStepCircuitCode offs) lib qBuildOff cfg dataBits witBits
      (fun _ a => QBuildQStepPre cfg a) (fun m0 a m' r' => QBuildQStepPost cfg m0 m' a r')
      (fun a => qbBuildMem (a.getD 0 0)) (fun a => qbBuildTime (a.getD 0 0)))
    (hfpS0 : fp + 24 ≤ s0.mem.length) (hMs0Eq : ms0.mem.length = s0.mem.length)
    (hW : 2 ^ 28 * (k + 2) ^ 4 < 2 ^ cfg.W)
    (hMax : ms0.mem.length + 3000000 * (k + 2) ^ 3 + 202000 ≤ cfg.maxMem) :
    MiniStateOk lib
      (tsSeqs [tsCall qBuildOff tsRHdr [.var tsRK],
        tsSet tsRNG (.load (.var tsRHdr)),
        tsSet tsROW (.load (.bin .add (.var tsRHdr) (.const 1))),
        tsSet tsRGP (.load (.bin .add (.var tsRHdr) (.const 2))),
        tsSet tsRLQ (.clog2 (.bin .add (.var tsRK) (.const 2))),
        tsSet tsRCfg (.bin .add (.bin .add (.const 1) (.bin .mul (.const 4) (.var tsRLQ)))
          (.bin .add (.bin .mul (.const 2) (.bin .add (.var tsRK) (.const 1)))
            (.bin .add (.var tsRK) (.const 1)))),
        tsSet tsRLH (.bin .add (.bin .mul (.const 2) (.var tsRK))
          (.bin .mul (.const 3) (.var tsRCfg))),
        tsSet tsRB (.bin .mul (.const 2) (.var tsRLH)),
        tsSet tsRT0 (.bin .add (.bin .add (.const 2) (.var tsRLH))
          (.bin .mul (.var tsRNG) (.bin .add (.const 1) (.var tsRLH)))),
        tsSet tsRT1 (.bin .mul (.bin .add (.var tsRK) (.const 1))
          (.bin .add (.bin .add (.const 3) (.var tsRLH))
            (.bin .mul (.var tsRCfg) (.bin .add (.const 3) (.var tsRLH))))),
        tsSet tsRJTot (.bin .add (.bin .add (.var tsRT0) (.var tsRT1))
          (.bin .add (.bin .add (.bin .add (.const 1) (.var tsRCfg)) (.var tsRCfg))
            (.var tsRK)))])
      cfg dataBits witBits
      (fun s => s = ms0 ∧ MutFrameInv cfg OuterMut (fun _ => False) dataBits witBits fp 24
        s0 (fun j : Fin 24 => [k].getD j.1 0) vs cs 0 s)
      (fun s' => ∃ hdrPtr numGates outWire gatesPtr env,
        (buildQStepCircuit k).1.length = numGates ∧ (buildQStepCircuit k).2 = outWire ∧
        ms0.mem.length ≤ hdrPtr ∧ ms0.mem.length ≤ gatesPtr ∧
        gatesPtr + 3 * numGates ≤ s'.mem.length ∧
        QCircuitGatesMemOk cfg s'.mem gatesPtr (buildQStepCircuit k).1 ∧
        MutFrameInv cfg OuterMut (fun _ => False) dataBits witBits fp 24 s0 env vs cs
          (3000000 * (k + 2) ^ 3 + 201400) s' ∧
        env tsRK = k ∧ env tsRLQ = tsLQ k ∧ env tsRCfg = tsCfgBits k ∧
        env tsRLH = tsLHalf k ∧ env tsRB = tsB k ∧ env tsRHdr = hdrPtr ∧
        env tsRNG = numGates ∧ env tsROW = outWire ∧ env tsRGP = gatesPtr ∧
        env tsRJTot = tsSchedLen k numGates)
      (3000000 * (k + 2) ^ 3 + 201000) := by
  let nG := (buildQStepCircuit k).1.length
  let oW := (buildQStepCircuit k).2
  let lQ := tsLQ k
  let cfgB := tsCfgBits k
  let lH := tsLHalf k
  let b := tsB k
  let J := tsSchedLen k nG
  have hbw := buildQStep_bw_bounds k
  have hlQLe : lQ ≤ k + 2 := hbw.1
  have hcfgLe : cfgB ≤ 7 * (k + 2) := tsCfgBits_le k
  have hlHLe : lH ≤ 23 * (k + 2) := tsLHalf_le k
  have hnGLe : nG ≤ 4096 * (k + 2) ^ 3 := buildQStepCircuit_gates_le k
  have hJLe : J ≤ 100000 * (k + 2) ^ 4 := by dsimp only [J]; exact tsSchedLen_le k
  have hWires := buildQStepCircuit_wires_lt k
  have hOWLt : oW < 2 + lH + nG := hWires.1
  have hK : 2 ≤ k + 2 := by omega
  have h4W : 4 < 2 ^ cfg.W := ts_lt_powW (by decide)
  have h3W : 3 < 2 ^ cfg.W := by omega
  have h2W : 2 < 2 ^ cfg.W := by omega
  have h1W : 1 < 2 ^ cfg.W := by omega
  have hP34 := ts_pow3_mul2_le_pow4 k
  have hKP4 := ts_k_le_pow4 k
  have hnGW : nG < 2 ^ cfg.W := by omega
  have hoWW : oW < 2 ^ cfg.W := by omega
  let ΔQ := 3000000 * (k + 2) ^ 3 + 200200
  let env0 : Fin 24 → ℕ := fun j => [k].getD j.1 0
  let S1 : MiniState → Prop := fun s => ∃ hP gP,
    ms0.mem.length ≤ hP ∧ ms0.mem.length ≤ gP ∧
    ArrOk cfg s.mem hP [nG, oW, gP] ∧
    QCircuitGatesMemOk cfg s.mem gP (buildQStepCircuit k).1 ∧
    MutFrameInv cfg OuterMut (fun _ => False) dataBits witBits fp 24 s0
      (Function.update env0 tsRHdr hP) vs cs ΔQ s
  have hCall : MiniStateOk lib (tsCall qBuildOff tsRHdr [.var tsRK]) cfg dataBits witBits
      (fun s => s = ms0 ∧ MutFrameInv cfg OuterMut (fun _ => False) dataBits witBits fp 24
        s0 env0 vs cs 0 s) S1 (3000000 * (k + 2) ^ 3 + 200150) := by
    let argEs : List (MiniExpr 24) := [.var tsRK]
    have hKM : (MiniExpr.var tsRK : MiniExpr 24).memCost = 8 := rfl
    have hKT : (MiniExpr.var tsRK : MiniExpr 24).timeCost = 4 := rfl
    let P0 := fun s => s = ms0 ∧ MutFrameInv cfg OuterMut (fun _ => False) dataBits witBits
      fp 24 s0 env0 vs cs 0 s
    intro c_; exact miniStateOk_mono (P := P0) (Q := S1) (P' := P0) (Q' := S1)
      (c' := 3000000 * (k + 2) ^ 3 + 200150) (fun _ h => h) (fun _ h => h)
      (by dsimp only [qbBuildTime, qbBuildBodyTime, argEs, argsTimeCost]
          rw [hKT]; linarith only [])
      (mutStateOk_callSet (P := P0) (Q := S1) hQBuild
        (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
        (fun _ _ _ _ _ h01 _ ⟨k', oP, gP, ha, hr, ho, hg, hao, hgm⟩ =>
          ⟨k', oP, gP, ha, hr, le_trans h01.1 ho, le_trans h01.1 hg, hao, hgm⟩)
        (fun m0 _ m2 _ _ _ hfp1 hfr ⟨k', oP, gP, ha, hr, ho, hg, hao, hgm⟩ =>
          ⟨k', oP, gP, ha, hr, ho, hg,
            arrOk_frameDisj hfr (fun j hj => by omega) hao,
            qCircuitGatesMemOk_frameDisj hfr (fun a ha => by omega) hgm⟩)
        (fun _ _ _ _ ⟨_, _, _, _, hr, _⟩ => by rw [hr]; rfl)
        (i := tsRHdr) (argEs := argEs) (envOf := readEnv fp 24) (Δ := 0)
        (maxExtra := qbBuildMem k) (maxTime := qbBuildTime k)
        (fun s ⟨hsEq, hmf⟩ => by
          subst s
          rw [miniFrameOk_readEnv_eq hmf.1]
          have hEv : evalArgs cfg witBits ms0.mem env0 argEs = [k] := rfl
          have hSafe : argsSafe cfg witBits ms0.mem env0 argEs := by
            simp [argsSafe, argEs, MiniExpr.safe]
          have hPre : QBuildQStepPre cfg [k] := ⟨k, rfl, by omega⟩
          refine ⟨hmf, hSafe, by rw [hEv]; exact hPre, by rw [hEv]; exact le_rfl,
            by rw [hEv]; exact le_rfl, ?_⟩
          rw [hEv]; simp only [List.getD_cons_zero]
          dsimp only [qbBuildMem, qbBuildBodyMem, argEs, argsMemCost]
          rw [hKM]; linarith only [hMax])
        (fun s s' rv ⟨hsEq, hmf⟩ hf' _ hpost => by
          subst s
          rw [miniFrameOk_readEnv_eq hmf.1] at hf' hpost
          rcases hpost with ⟨k', hP, gP, ha, hr, ho, hg, hao, hgm⟩
          have hEv : evalArgs cfg witBits ms0.mem env0 argEs = [k] := rfl
          rw [hEv] at ha
          injection ha with ek _; subst ek; have hrv : rv = hP := (List.cons.inj hr).1
          rw [hrv] at hf'
          have hmf' := mutFrameInv_mono_delta (Δ2 := ΔQ) (by
            dsimp only [qbBuildMem, qbBuildBodyMem, argEs, argsMemCost, ΔQ]
            rw [hKM]; linarith only []) hf'
          exact ⟨hP, gP, ho, hg, hao, hgm, hmf'⟩))
  let StepInv (fn : ℕ → ℕ → (Fin 24 → ℕ) → Prop) (Δk : ℕ) : MiniState → Prop := fun s =>
    ∃ hP gP env, ms0.mem.length ≤ hP ∧ ms0.mem.length ≤ gP ∧
      ArrOk cfg s.mem hP [nG, oW, gP] ∧
      QCircuitGatesMemOk cfg s.mem gP (buildQStepCircuit k).1 ∧
      MutFrameInv cfg OuterMut (fun _ => False) dataBits witBits fp 24 s0 env vs cs Δk s ∧
      fn hP gP env
  have hStep : ∀ {r : Fin 24} {e : MiniExpr 24} {fn1 fn2 : ℕ → ℕ → (Fin 24 → ℕ) → Prop}
      {Δ1 : ℕ}, e.memCost ≤ 110 → e.timeCost ≤ 80 → Δ1 ≤ ΔQ + 1100 →
      (∀ hP gP env (s : MiniState),
        ms0.mem.length ≤ hP → ms0.mem.length ≤ gP →
        ArrOk cfg s.mem hP [nG, oW, gP] →
        MutFrameInv cfg OuterMut (fun _ => False) dataBits witBits fp 24 s0 env vs cs Δ1 s →
        fn1 hP gP env →
        e.safe cfg witBits s.mem env ∧
        fn2 hP gP (Function.update env r (e.eval cfg witBits s.mem env))) →
      MiniStateOk lib (tsSet r e) cfg dataBits witBits
        (StepInv fn1 Δ1) (StepInv fn2 (Δ1 + 120)) 85 := by
    intro r e fn1 fn2 Δ1 hmE htE hD hOk
    refine tsSet_mutStep (Mut := OuterMut) (OrigMut := fun _ => False) (fp := fp) (s0 := s0)
      (vs := vs) (cs := cs) (Δ := Δ1) hmE htE le_rfl
      (fun s ⟨hP, gP, env, ho, hg, hao, hgm, hmf, hfn⟩ => ?_)
    have hok := hOk hP gP env s ho hg hao hmf hfn
    have := hmf.2.2; dsimp only [ΔQ] at hD
    refine ⟨env, hmf, hok.1, by omega, fun s' hf' hfr => ?_⟩
    exact ⟨hP, gP, _, ho, hg,
      arrOk_frameDisj hfr (fun j hj => by omega) hao,
      qCircuitGatesMemOk_frameDisj hfr (fun a ha => by omega) hgm,
      hf', hok.2⟩
  have hLd1 : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
    hStep (r := tsRNG) (e := .load (.var tsRHdr))
    (fn1 := fun hP _ env => env tsRK = k ∧ env tsRHdr = hP)
    (fn2 := fun hP _ env => env tsRK = k ∧ env tsRHdr = hP ∧ env tsRNG = nG)
    (Δ1 := ΔQ) (by decide) (by decide) (by omega)
    (fun hP _ env s ho _ hao _ ⟨hk, hh⟩ => by
      have h0 := hao.2.2 0 (by simp)
      refine ⟨⟨trivial,
        by dsimp only [MiniExpr.eval]; rw [hh]; exact lt_of_lt_of_le (by simp) hao.1,
        by dsimp only [MiniExpr.eval]; rw [hh]; exact h0.1⟩, ?_⟩
      dsimp only [MiniExpr.eval]; rw [hh]
      refine ⟨(Function.update_of_ne (by decide) _ _).trans hk,
        (Function.update_of_ne (by decide) _ _).trans hh, ?_⟩
      rw [Function.update_self]; exact h0.2.1)
  have hLd2 : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
    hStep (r := tsROW) (e := .load (.bin .add (.var tsRHdr) (.const 1)))
    (fn1 := fun hP _ env => env tsRK = k ∧ env tsRHdr = hP ∧ env tsRNG = nG)
    (fn2 := fun hP _ env => env tsRK = k ∧ env tsRHdr = hP ∧ env tsRNG = nG ∧ env tsROW = oW)
    (Δ1 := ΔQ + 120) (by decide) (by decide) (by omega)
    (fun hP _ env s _ _ hao _ ⟨hk, hh, hng⟩ => by
      have h1 := hao.2.2 1 (by simp)
      refine ⟨⟨⟨by simp [isMiniBinOp], trivial, h1W,
        by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
           rw [hh]; have hlen := hao.2.1
           simp only [List.length_cons, List.length_nil] at hlen; omega⟩,
        by dsimp only [MiniExpr.eval, miniBinEval]; rw [hh]
           exact lt_of_lt_of_le (by simp only [List.length_cons, List.length_nil]; omega) hao.1,
        by dsimp only [MiniExpr.eval, miniBinEval]; rw [hh]; exact h1.1⟩, ?_⟩
      dsimp only [MiniExpr.eval, miniBinEval]; rw [hh]
      refine ⟨(Function.update_of_ne (by decide) _ _).trans hk,
        (Function.update_of_ne (by decide) _ _).trans hh,
        (Function.update_of_ne (by decide) _ _).trans hng, ?_⟩
      rw [Function.update_self]; exact h1.2.1)
  have hLd3 : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
    hStep (r := tsRGP) (e := .load (.bin .add (.var tsRHdr) (.const 2)))
    (fn1 := fun hP _ env => env tsRK = k ∧ env tsRHdr = hP ∧ env tsRNG = nG ∧ env tsROW = oW)
    (fn2 := fun hP gP env => env tsRK = k ∧ env tsRHdr = hP ∧ env tsRNG = nG ∧
      env tsROW = oW ∧ env tsRGP = gP)
    (Δ1 := ΔQ + 240) (by decide) (by decide) (by omega)
    (fun hP gP env s _ _ hao _ ⟨hk, hh, hng, how⟩ => by
      have h2 := hao.2.2 2 (by simp)
      refine ⟨⟨⟨by simp [isMiniBinOp], trivial, h2W,
        by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
           rw [hh]; have hlen := hao.2.1
           simp only [List.length_cons, List.length_nil] at hlen; omega⟩,
        by dsimp only [MiniExpr.eval, miniBinEval]; rw [hh]
           exact lt_of_lt_of_le (by simp only [List.length_cons, List.length_nil]; omega) hao.1,
        by dsimp only [MiniExpr.eval, miniBinEval]; rw [hh]; exact h2.1⟩, ?_⟩
      dsimp only [MiniExpr.eval, miniBinEval]; rw [hh]
      refine ⟨(Function.update_of_ne (by decide) _ _).trans hk,
        (Function.update_of_ne (by decide) _ _).trans hh,
        (Function.update_of_ne (by decide) _ _).trans hng,
        (Function.update_of_ne (by decide) _ _).trans how, ?_⟩
      rw [Function.update_self]; exact h2.2.1)
  have hSLQ : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
    hStep (r := tsRLQ) (e := .clog2 (.bin .add (.var tsRK) (.const 2)))
    (fn1 := fun hP gP env => env tsRK = k ∧ env tsRHdr = hP ∧ env tsRNG = nG ∧
      env tsROW = oW ∧ env tsRGP = gP)
    (fn2 := fun hP gP env => env tsRK = k ∧ env tsRHdr = hP ∧ env tsRNG = nG ∧
      env tsROW = oW ∧ env tsRGP = gP ∧ env tsRLQ = lQ)
    (Δ1 := ΔQ + 360) (by decide) (by decide) (by omega)
    (fun _ _ env _ _ _ _ _ ⟨hk, hh, hng, how, hgp⟩ => by
      refine ⟨⟨by simp [isMiniBinOp], trivial, h2W, by
        dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
        rw [hk]; omega⟩, ?_⟩
      dsimp only [MiniExpr.eval, miniBinEval]; rw [hk]
      refine ⟨(Function.update_of_ne (by decide) _ _).trans hk,
        (Function.update_of_ne (by decide) _ _).trans hh,
        (Function.update_of_ne (by decide) _ _).trans hng,
        (Function.update_of_ne (by decide) _ _).trans how,
        (Function.update_of_ne (by decide) _ _).trans hgp, ?_⟩
      rw [Function.update_self]; rfl)
  have hSCfg : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
    hStep (r := tsRCfg)
    (e := .bin .add (.bin .add (.const 1) (.bin .mul (.const 4) (.var tsRLQ)))
      (.bin .add (.bin .mul (.const 2) (.bin .add (.var tsRK) (.const 1)))
        (.bin .add (.var tsRK) (.const 1))))
    (fn1 := fun hP gP env => env tsRK = k ∧ env tsRHdr = hP ∧ env tsRNG = nG ∧
      env tsROW = oW ∧ env tsRGP = gP ∧ env tsRLQ = lQ)
    (fn2 := fun hP gP env => env tsRK = k ∧ env tsRHdr = hP ∧ env tsRNG = nG ∧
      env tsROW = oW ∧ env tsRGP = gP ∧ env tsRLQ = lQ ∧ env tsRCfg = cfgB)
    (Δ1 := ΔQ + 480) (by decide) (by decide) (by omega)
    (fun _ _ env _ _ _ _ _ ⟨hk, hh, hng, how, hgp, hlq⟩ => by
      refine ⟨?_, ?_⟩
      · simp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval,
          or_true, true_or, true_and]
        rw [hk, hlq]; repeat' apply And.intro
        all_goals omega
      · dsimp only [MiniExpr.eval, miniBinEval]; rw [hk, hlq]
        refine ⟨(Function.update_of_ne (by decide) _ _).trans hk,
          (Function.update_of_ne (by decide) _ _).trans hh,
          (Function.update_of_ne (by decide) _ _).trans hng,
          (Function.update_of_ne (by decide) _ _).trans how,
          (Function.update_of_ne (by decide) _ _).trans hgp,
          (Function.update_of_ne (by decide) _ _).trans hlq, ?_⟩
        rw [Function.update_self]; dsimp only [cfgB, tsCfgBits, lQ]; omega)
  have hSLH : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
    hStep (r := tsRLH)
    (e := .bin .add (.bin .mul (.const 2) (.var tsRK)) (.bin .mul (.const 3) (.var tsRCfg)))
    (fn1 := fun hP gP env => env tsRK = k ∧ env tsRHdr = hP ∧ env tsRNG = nG ∧
      env tsROW = oW ∧ env tsRGP = gP ∧ env tsRLQ = lQ ∧ env tsRCfg = cfgB)
    (fn2 := fun hP gP env => env tsRK = k ∧ env tsRHdr = hP ∧ env tsRNG = nG ∧
      env tsROW = oW ∧ env tsRGP = gP ∧ env tsRLQ = lQ ∧ env tsRCfg = cfgB ∧ env tsRLH = lH)
    (Δ1 := ΔQ + 600) (by decide) (by decide) (by omega)
    (fun _ _ env _ _ _ _ _ ⟨hk, hh, hng, how, hgp, hlq, hcfg⟩ => by
      refine ⟨?_, ?_⟩
      · simp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval,
          or_true, true_or, true_and]
        rw [hk, hcfg]; repeat' apply And.intro
        all_goals omega
      · dsimp only [MiniExpr.eval, miniBinEval]; rw [hk, hcfg]
        refine ⟨(Function.update_of_ne (by decide) _ _).trans hk,
          (Function.update_of_ne (by decide) _ _).trans hh,
          (Function.update_of_ne (by decide) _ _).trans hng,
          (Function.update_of_ne (by decide) _ _).trans how,
          (Function.update_of_ne (by decide) _ _).trans hgp,
          (Function.update_of_ne (by decide) _ _).trans hlq,
          (Function.update_of_ne (by decide) _ _).trans hcfg, ?_⟩
        rw [Function.update_self]; rfl)
  have hSB : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
    hStep (r := tsRB) (e := .bin .mul (.const 2) (.var tsRLH))
    (fn1 := fun hP gP env => env tsRK = k ∧ env tsRHdr = hP ∧ env tsRNG = nG ∧
      env tsROW = oW ∧ env tsRGP = gP ∧ env tsRLQ = lQ ∧ env tsRCfg = cfgB ∧ env tsRLH = lH)
    (fn2 := fun hP gP env => env tsRK = k ∧ env tsRHdr = hP ∧ env tsRNG = nG ∧
      env tsROW = oW ∧ env tsRGP = gP ∧ env tsRLQ = lQ ∧ env tsRCfg = cfgB ∧
      env tsRLH = lH ∧ env tsRB = b)
    (Δ1 := ΔQ + 720) (by decide) (by decide) (by omega)
    (fun _ _ env _ _ _ _ _ ⟨hk, hh, hng, how, hgp, hlq, hcfg, hlh⟩ => by
      refine ⟨⟨by simp [isMiniBinOp], h2W, trivial, by
        dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
        rw [hlh]; omega⟩, ?_⟩
      dsimp only [MiniExpr.eval, miniBinEval]; rw [hlh]
      refine ⟨(Function.update_of_ne (by decide) _ _).trans hk,
        (Function.update_of_ne (by decide) _ _).trans hh,
        (Function.update_of_ne (by decide) _ _).trans hng,
        (Function.update_of_ne (by decide) _ _).trans how,
        (Function.update_of_ne (by decide) _ _).trans hgp,
        (Function.update_of_ne (by decide) _ _).trans hlq,
        (Function.update_of_ne (by decide) _ _).trans hcfg,
        (Function.update_of_ne (by decide) _ _).trans hlh, ?_⟩
      rw [Function.update_self]; rfl)
  have hK2 : k + 2 ≤ (k + 2) ^ 2 := Nat.le_self_pow (by decide) _
  have hP24 : (k + 2) ^ 2 ≤ (k + 2) ^ 4 := by have := ts_pow2_mul4_le_pow4 k; omega
  have hMul0 : nG * (1 + lH) ≤ 98304 * (k + 2) ^ 4 := by
    have h := Nat.mul_le_mul hnGLe (show 1 + lH ≤ 24 * (k + 2) by omega)
    have hr : 4096 * (k + 2) ^ 3 * (24 * (k + 2)) = 98304 * (k + 2) ^ 4 := by ring
    linarith only [h, hr]
  have hMul1 : cfgB * (3 + lH) ≤ 175 * (k + 2) ^ 2 := by
    have h := Nat.mul_le_mul hcfgLe (show 3 + lH ≤ 25 * (k + 2) by omega)
    have hr : 7 * (k + 2) * (25 * (k + 2)) = 175 * (k + 2) ^ 2 := by ring
    linarith only [h, hr]
  have hMul2 : (k + 1) * (3 + lH + cfgB * (3 + lH)) ≤ 200 * (k + 2) ^ 3 := by
    have h := Nat.mul_le_mul (show k + 1 ≤ k + 2 by omega)
      (show 3 + lH + cfgB * (3 + lH) ≤ 200 * (k + 2) ^ 2 by omega)
    have hr : (k + 2) * (200 * (k + 2) ^ 2) = 200 * (k + 2) ^ 3 := by ring
    linarith only [h, hr]
  have hST0 : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
    hStep (r := tsRT0)
    (e := .bin .add (.bin .add (.const 2) (.var tsRLH))
      (.bin .mul (.var tsRNG) (.bin .add (.const 1) (.var tsRLH))))
    (fn1 := fun hP gP env => env tsRK = k ∧ env tsRHdr = hP ∧ env tsRNG = nG ∧
      env tsROW = oW ∧ env tsRGP = gP ∧ env tsRLQ = lQ ∧ env tsRCfg = cfgB ∧
      env tsRLH = lH ∧ env tsRB = b)
    (fn2 := fun hP gP env => env tsRK = k ∧ env tsRHdr = hP ∧ env tsRNG = nG ∧
      env tsROW = oW ∧ env tsRGP = gP ∧ env tsRLQ = lQ ∧ env tsRCfg = cfgB ∧
      env tsRLH = lH ∧ env tsRB = b ∧ env tsRT0 = (2 + lH) + nG * (1 + lH))
    (Δ1 := ΔQ + 840) (by decide) (by decide) (by omega)
    (fun _ _ env _ _ _ _ _ ⟨hk, hh, hng, how, hgp, hlq, hcfg, hlh, hb⟩ => by
      refine ⟨?_, ?_⟩
      · simp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval,
          or_true, true_or, true_and]
        rw [hlh, hng]; repeat' apply And.intro
        all_goals omega
      · dsimp only [MiniExpr.eval, miniBinEval]; rw [hlh, hng]
        refine ⟨(Function.update_of_ne (by decide) _ _).trans hk,
          (Function.update_of_ne (by decide) _ _).trans hh,
          (Function.update_of_ne (by decide) _ _).trans hng,
          (Function.update_of_ne (by decide) _ _).trans how,
          (Function.update_of_ne (by decide) _ _).trans hgp,
          (Function.update_of_ne (by decide) _ _).trans hlq,
          (Function.update_of_ne (by decide) _ _).trans hcfg,
          (Function.update_of_ne (by decide) _ _).trans hlh,
          (Function.update_of_ne (by decide) _ _).trans hb, Function.update_self _ _ _⟩)
  have hST1 : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
    hStep (r := tsRT1)
    (e := .bin .mul (.bin .add (.var tsRK) (.const 1))
      (.bin .add (.bin .add (.const 3) (.var tsRLH))
        (.bin .mul (.var tsRCfg) (.bin .add (.const 3) (.var tsRLH)))))
    (fn1 := fun hP gP env => env tsRK = k ∧ env tsRHdr = hP ∧ env tsRNG = nG ∧
      env tsROW = oW ∧ env tsRGP = gP ∧ env tsRLQ = lQ ∧ env tsRCfg = cfgB ∧
      env tsRLH = lH ∧ env tsRB = b ∧ env tsRT0 = (2 + lH) + nG * (1 + lH))
    (fn2 := fun hP gP env => env tsRK = k ∧ env tsRHdr = hP ∧ env tsRNG = nG ∧
      env tsROW = oW ∧ env tsRGP = gP ∧ env tsRLQ = lQ ∧ env tsRCfg = cfgB ∧
      env tsRLH = lH ∧ env tsRB = b ∧ env tsRT0 = (2 + lH) + nG * (1 + lH) ∧
      env tsRT1 = (k + 1) * (3 + lH + cfgB * (3 + lH)))
    (Δ1 := ΔQ + 960) (by decide) (by decide) (by omega)
    (fun _ _ env _ _ _ _ _ ⟨hk, hh, hng, how, hgp, hlq, hcfg, hlh, hb, ht0⟩ => by
      refine ⟨?_, ?_⟩
      · simp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval,
          or_true, true_or, true_and]
        rw [hk, hlh, hcfg]; repeat' apply And.intro
        all_goals omega
      · dsimp only [MiniExpr.eval, miniBinEval]; rw [hk, hlh, hcfg]
        refine ⟨(Function.update_of_ne (by decide) _ _).trans hk,
          (Function.update_of_ne (by decide) _ _).trans hh,
          (Function.update_of_ne (by decide) _ _).trans hng,
          (Function.update_of_ne (by decide) _ _).trans how,
          (Function.update_of_ne (by decide) _ _).trans hgp,
          (Function.update_of_ne (by decide) _ _).trans hlq,
          (Function.update_of_ne (by decide) _ _).trans hcfg,
          (Function.update_of_ne (by decide) _ _).trans hlh,
          (Function.update_of_ne (by decide) _ _).trans hb,
          (Function.update_of_ne (by decide) _ _).trans ht0, Function.update_self _ _ _⟩)
  have hSJ : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
    hStep (r := tsRJTot)
    (e := .bin .add (.bin .add (.var tsRT0) (.var tsRT1))
      (.bin .add (.bin .add (.bin .add (.const 1) (.var tsRCfg)) (.var tsRCfg)) (.var tsRK)))
    (fn1 := fun hP gP env => env tsRK = k ∧ env tsRHdr = hP ∧ env tsRNG = nG ∧
      env tsROW = oW ∧ env tsRGP = gP ∧ env tsRLQ = lQ ∧ env tsRCfg = cfgB ∧
      env tsRLH = lH ∧ env tsRB = b ∧ env tsRT0 = (2 + lH) + nG * (1 + lH) ∧
      env tsRT1 = (k + 1) * (3 + lH + cfgB * (3 + lH)))
    (fn2 := fun hP gP env => env tsRK = k ∧ env tsRHdr = hP ∧ env tsRNG = nG ∧
      env tsROW = oW ∧ env tsRGP = gP ∧ env tsRLQ = lQ ∧ env tsRCfg = cfgB ∧
      env tsRLH = lH ∧ env tsRB = b ∧ env tsRJTot = J)
    (Δ1 := ΔQ + 1080) (by decide) (by decide) (by omega)
    (fun _ _ env _ _ _ _ _ ⟨hk, hh, hng, how, hgp, hlq, hcfg, hlh, hb, ht0, ht1⟩ => by
      refine ⟨?_, ?_⟩
      · simp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval,
          true_or, true_and]
        rw [ht0, ht1, hcfg, hk]; repeat' apply And.intro
        all_goals omega
      · dsimp only [MiniExpr.eval, miniBinEval]; rw [ht0, ht1, hcfg, hk]
        refine ⟨(Function.update_of_ne (by decide) _ _).trans hk,
          (Function.update_of_ne (by decide) _ _).trans hh,
          (Function.update_of_ne (by decide) _ _).trans hng,
          (Function.update_of_ne (by decide) _ _).trans how,
          (Function.update_of_ne (by decide) _ _).trans hgp,
          (Function.update_of_ne (by decide) _ _).trans hlq,
          (Function.update_of_ne (by decide) _ _).trans hcfg,
          (Function.update_of_ne (by decide) _ _).trans hlh,
          (Function.update_of_ne (by decide) _ _).trans hb, ?_⟩
        rw [Function.update_self]; dsimp only [J, tsSchedLen, lH, cfgB]; omega)
  have hS01 : MiniStateOk lib (tsCall qBuildOff tsRHdr [.var tsRK]) cfg dataBits witBits
      (fun s => s = ms0 ∧ MutFrameInv cfg OuterMut (fun _ => False) dataBits witBits fp 24
        s0 env0 vs cs 0 s)
      (StepInv (fun hP _ env => env tsRK = k ∧ env tsRHdr = hP) ΔQ)
      (3000000 * (k + 2) ^ 3 + 200150) :=
    miniStateOk_mono (fun _ h => h)
      (fun _ ⟨hP, gP, ho, hg, hao, hgm, hmf⟩ =>
        ⟨hP, gP, _, ho, hg, hao, hgm, hmf, rfl, Function.update_self _ _ _⟩)
      le_rfl hCall
  have hChain : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
    miniStateOk_seq hS01 (miniStateOk_seq hLd1 (miniStateOk_seq hLd2
    (miniStateOk_seq hLd3 (miniStateOk_seq hSLQ (miniStateOk_seq hSCfg (miniStateOk_seq hSLH
    (miniStateOk_seq hSB (miniStateOk_seq hST0 (miniStateOk_seq hST1 hSJ)))))))))
  intro c_; exact miniStateOk_mono (fun _ h => h)
    (fun s ⟨hP, gP, env, ho, hg, _, hgm, hmf, hk, hh, hng, how, hgp, hlq, hcfg, hlh, hb, hj⟩ =>
      ⟨hP, nG, oW, gP, env, rfl, rfl, ho, hg, hgm.1, hgm, hmf,
        hk, hlq, hcfg, hlh, hb, hh, hng, how, hgp, hj⟩)
    (by omega) hChain
attribute [local irreducible] buildQStepCircuit in
private theorem tsP0_alloc_execOk {lib : List MiniInstr} {cfg : MiniCfg} {OuterMut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ} {k : ℕ}
    (hfpS0 : fp + 24 ≤ s0.mem.length)
    (hW : 2 ^ 28 * (k + 2) ^ 4 < 2 ^ cfg.W) :
    MiniStateOk lib
      (tsSeqs [tsAlloc tsRSVW (.var tsRB), tsAlloc tsRSUW (.var tsRB),
        tsAlloc tsROps (.bin .add (.bin .mul (.const 4) (.var tsRJTot)) (.const 1)),
        tsAlloc tsROut (.const 2),
        tsStore (.var tsROut) (.var tsRJTot),
        tsStore (.bin .add (.var tsROut) (.const 1)) (.var tsROps),
        tsSet tsRT0 (.bin .mul (.const 2) (.var tsRK)),
        tsSet tsRT1 (.bin .add (.var tsRT0) (.var tsRCfg)),
        tsSet tsRT2 (.bin .add (.var tsRT1) (.var tsRCfg))])
      cfg dataBits witBits
      (fun s => ∃ hP nG oW gP env,
        nG = (buildQStepCircuit k).1.length ∧ oW = (buildQStepCircuit k).2 ∧
        s0.mem.length ≤ gP ∧ gP + 3 * nG ≤ s.mem.length ∧
        QCircuitGatesMemOk cfg s.mem gP (buildQStepCircuit k).1 ∧
        MutFrameInv cfg OuterMut (fun _ => False) dataBits witBits fp 24 s0 env vs cs
          (3000000 * (k + 2) ^ 3 + 201400) s ∧
        s0.mem.length + 2000000 * (k + 2) ^ 4 ≤ cfg.maxMem ∧
        env tsRK = k ∧ env tsRLQ = tsLQ k ∧ env tsRCfg = tsCfgBits k ∧
        env tsRLH = tsLHalf k ∧ env tsRB = tsB k ∧ env tsRHdr = hP ∧
        env tsRNG = nG ∧ env tsROW = oW ∧ env tsRGP = gP ∧ env tsRJTot = tsSchedLen k nG)
      (fun s' => ∃ mt env, TSFixed cfg mt ∧ TSRegInv mt env ∧ mt.k = k ∧
        s0.mem.length ≤ mt.gatesPtr ∧ mt.outPtr + 2 ≤ s'.mem.length ∧
        MutFrameInv cfg (TSMut OuterMut mt) (fun _ => False) dataBits witBits fp 24
          s0 env vs cs (3000000 * (k + 2) ^ 3 + 4 * mt.J + 2 * mt.b + 201700) s' ∧
        ArrOk cfg s'.mem mt.outPtr [mt.J, mt.opsPtr] ∧
        QCircuitGatesMemOk cfg s'.mem mt.gatesPtr (buildQStepCircuit k).1 ∧
        env tsRT0 = 2 * mt.k ∧ env tsRT1 = 2 * mt.k + mt.cfgBits ∧
        env tsRT2 = 2 * mt.k + 2 * mt.cfgBits)
      220 := by
  intro code hext off ms b0 remFuel hc hrel hlen hpc
    ⟨hP, nG, oW, gP, env0, hnG, hoW, hgP0, hgPL, hgm0, hmf0, hMax,
      hk, hlq, hcfg, hlh, hb, hh, hng, how, hgp, hj⟩ hcont
  let b := tsB k
  let J := tsSchedLen k nG
  have h4W : 4 < 2 ^ cfg.W := ts_lt_powW (by decide)
  have h2W : 2 < 2 ^ cfg.W := by omega
  have h1W : 1 < 2 ^ cfg.W := by omega
  have hBLe : b ≤ 46 * (k + 2) := tsB_le k
  have hJLe : J ≤ 100000 * (k + 2) ^ 4 := by dsimp only [J]; rw [hnG]; exact tsSchedLen_le k
  have h4J1 : 4 * J + 1 < 2 ^ cfg.W := by nlinarith
  have hBaseM : s0.mem.length + 2000000 * (k + 2) ^ 4 ≤ cfg.maxMem := hMax
  have hP34 := ts_pow3_mul2_le_pow4 k
  have hKP4 := ts_k_le_pow4 k
  have hP16 := ts_pow4_ge16 k
  have hAllocMax : ∀ x, x ≤ 4 * J + 2 * b + 300 → x ≤ 450000 * (k + 2) ^ 4 := fun x hx => by
    have := ts_k_le_pow4 k; have := ts_pow4_ge16 k; omega
  let S1 := fun s => ∃ svw env1, s0.mem.length ≤ gP ∧ gP + 3 * nG ≤ svw ∧
    svw + b ≤ s.mem.length ∧ QCircuitGatesMemOk cfg s.mem gP (buildQStepCircuit k).1 ∧
    MutFrameInv cfg (fun a => OuterMut a ∨ svw ≤ a ∧ a < svw + b) (fun _ => False)
      dataBits witBits fp 24 s0 env1 vs cs
      (3000000 * (k + 2) ^ 3 + 201400 + b + 32) s ∧
    env1 tsRK = k ∧ env1 tsRLQ = tsLQ k ∧ env1 tsRCfg = tsCfgBits k ∧
    env1 tsRLH = tsLHalf k ∧ env1 tsRB = b ∧ env1 tsRHdr = hP ∧
    env1 tsRNG = nG ∧ env1 tsROW = oW ∧ env1 tsRGP = gP ∧ env1 tsRJTot = J ∧
    env1 tsRSVW = svw
  have hA1 : MiniStateOk lib (tsAlloc tsRSVW (.var tsRB)) cfg dataBits witBits
      (fun s => s = ms) S1 20 :=
    tsAlloc_execOk (r := tsRSVW) (lenE := .var tsRB) (len := b) (by decide) (by decide)
      (fun s hsEq => by
        subst s
        have := hmf0.2.2
        refine ⟨_, env0, hmf0, trivial, hb, by have := hAllocMax (b + 40) (by omega); omega,
          fun s' svw hf' hfr hsP hpL => ?_⟩
        refine ⟨svw, _, hgP0, le_trans hgPL hsP, hpL,
          qCircuitGatesMemOk_frameDisj hfr (fun a ha => by rw [← hnG] at ha; omega) hgm0, hf',
          (Function.update_of_ne (by decide) _ _).trans hk,
          (Function.update_of_ne (by decide) _ _).trans hlq,
          (Function.update_of_ne (by decide) _ _).trans hcfg,
          (Function.update_of_ne (by decide) _ _).trans hlh,
          (Function.update_of_ne (by decide) _ _).trans hb,
          (Function.update_of_ne (by decide) _ _).trans hh,
          (Function.update_of_ne (by decide) _ _).trans hng,
          (Function.update_of_ne (by decide) _ _).trans how,
          (Function.update_of_ne (by decide) _ _).trans hgp,
          (Function.update_of_ne (by decide) _ _).trans hj, Function.update_self _ _ _⟩)
  let S2 := fun s => ∃ svw suw env2, s0.mem.length ≤ gP ∧ gP + 3 * nG ≤ svw ∧
    svw + b ≤ suw ∧ suw + b ≤ s.mem.length ∧
    QCircuitGatesMemOk cfg s.mem gP (buildQStepCircuit k).1 ∧
    MutFrameInv cfg (fun a => (OuterMut a ∨ svw ≤ a ∧ a < svw + b) ∨ suw ≤ a ∧ a < suw + b)
      (fun _ => False) dataBits witBits fp 24 s0 env2 vs cs
      (3000000 * (k + 2) ^ 3 + 201400 + 2 * b + 64) s ∧
    env2 tsRK = k ∧ env2 tsRLQ = tsLQ k ∧ env2 tsRCfg = tsCfgBits k ∧
    env2 tsRLH = tsLHalf k ∧ env2 tsRB = b ∧ env2 tsRHdr = hP ∧
    env2 tsRNG = nG ∧ env2 tsROW = oW ∧ env2 tsRGP = gP ∧ env2 tsRJTot = J ∧
    env2 tsRSVW = svw ∧ env2 tsRSUW = suw
  have hA2 : MiniStateOk lib (tsAlloc tsRSUW (.var tsRB)) cfg dataBits witBits S1 S2 20 :=
    tsAlloc_execOk (r := tsRSUW) (lenE := .var tsRB) (len := b) (by decide) (by decide)
      (fun s ⟨svw, env1, hg0, ho0, hp1, hgm1, hmf1,
          hk1, hlq1, hcfg1, hlh1, hb1, hh1, hng1, how1, hgp1, hj1, hsvw1⟩ => by
        have := hmf1.2.2; have := hAllocMax (2 * b + 100) (by omega)
        refine ⟨_, env1, hmf1, trivial, hb1, by omega, fun s' suw hf' hfr hsP hpL => ?_⟩
        refine ⟨svw, suw, _, hg0, ho0, le_trans hp1 hsP, hpL,
          qCircuitGatesMemOk_frameDisj hfr (fun a ha => by rw [← hnG] at ha; omega) hgm1,
          mutFrameInv_mono_delta (by omega) hf',
          (Function.update_of_ne (by decide) _ _).trans hk1,
          (Function.update_of_ne (by decide) _ _).trans hlq1,
          (Function.update_of_ne (by decide) _ _).trans hcfg1,
          (Function.update_of_ne (by decide) _ _).trans hlh1,
          (Function.update_of_ne (by decide) _ _).trans hb1,
          (Function.update_of_ne (by decide) _ _).trans hh1,
          (Function.update_of_ne (by decide) _ _).trans hng1,
          (Function.update_of_ne (by decide) _ _).trans how1,
          (Function.update_of_ne (by decide) _ _).trans hgp1,
          (Function.update_of_ne (by decide) _ _).trans hj1,
          (Function.update_of_ne (by decide) _ _).trans hsvw1, Function.update_self _ _ _⟩)
  let S3 := fun s => ∃ svw suw opsP env3, s0.mem.length ≤ gP ∧ gP + 3 * nG ≤ svw ∧
    svw + b ≤ suw ∧ suw + b ≤ opsP ∧ opsP + (4 * J + 1) ≤ s.mem.length ∧
    QCircuitGatesMemOk cfg s.mem gP (buildQStepCircuit k).1 ∧
    MutFrameInv cfg (fun a => ((OuterMut a ∨ svw ≤ a ∧ a < svw + b) ∨ suw ≤ a ∧ a < suw + b) ∨
      opsP ≤ a ∧ a < opsP + (4 * J + 1)) (fun _ => False) dataBits witBits fp 24 s0 env3 vs cs
      (3000000 * (k + 2) ^ 3 + 4 * J + 2 * b + 201500) s ∧
    env3 tsRK = k ∧ env3 tsRLQ = tsLQ k ∧ env3 tsRCfg = tsCfgBits k ∧
    env3 tsRLH = tsLHalf k ∧ env3 tsRB = b ∧ env3 tsRHdr = hP ∧
    env3 tsRNG = nG ∧ env3 tsROW = oW ∧ env3 tsRGP = gP ∧ env3 tsRJTot = J ∧
    env3 tsRSVW = svw ∧ env3 tsRSUW = suw ∧ env3 tsROps = opsP
  have hA3 : MiniStateOk lib
      (tsAlloc tsROps (.bin .add (.bin .mul (.const 4) (.var tsRJTot)) (.const 1)))
      cfg dataBits witBits S2 S3 20 :=
    tsAlloc_execOk (r := tsROps)
      (lenE := .bin .add (.bin .mul (.const 4) (.var tsRJTot)) (.const 1))
      (len := 4 * J + 1) (by decide) (by decide)
      (fun s ⟨svw, suw, env2, hg0, ho0, ho1, hp2, hgm2, hmf2,
          hk2, hlq2, hcfg2, hlh2, hb2, hh2, hng2, how2, hgp2, hj2, hsvw2, hsuw2⟩ => by
        have hsf : (MiniExpr.bin .add (.bin .mul (.const 4) (.var tsRJTot))
            (.const 1) : MiniExpr 24).safe cfg witBits s.mem env2 := by
          refine ⟨by simp [isMiniBinOp], ⟨by simp [isMiniBinOp], h4W, trivial,
            by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]; rw [hj2]; omega⟩,
            h1W, by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]; rw [hj2]; exact h4J1⟩
        have hev : (MiniExpr.bin .add (.bin .mul (.const 4) (.var tsRJTot))
            (.const 1) : MiniExpr 24).eval cfg witBits s.mem env2 = 4 * J + 1 := by
          dsimp only [MiniExpr.eval, miniBinEval]; rw [hj2]
        have := hmf2.2.2; have := hAllocMax (4 * J + 2 * b + 180) (by omega)
        refine ⟨_, env2, hmf2, hsf, hev, by omega, fun s' opsP hf' hfr hsP hpL => ?_⟩
        refine ⟨svw, suw, opsP, _, hg0, ho0, ho1, le_trans hp2 hsP, hpL,
          qCircuitGatesMemOk_frameDisj hfr (fun a ha => by rw [← hnG] at ha; omega) hgm2,
          mutFrameInv_mono_delta (by omega) hf',
          (Function.update_of_ne (by decide) _ _).trans hk2,
          (Function.update_of_ne (by decide) _ _).trans hlq2,
          (Function.update_of_ne (by decide) _ _).trans hcfg2,
          (Function.update_of_ne (by decide) _ _).trans hlh2,
          (Function.update_of_ne (by decide) _ _).trans hb2,
          (Function.update_of_ne (by decide) _ _).trans hh2,
          (Function.update_of_ne (by decide) _ _).trans hng2,
          (Function.update_of_ne (by decide) _ _).trans how2,
          (Function.update_of_ne (by decide) _ _).trans hgp2,
          (Function.update_of_ne (by decide) _ _).trans hj2,
          (Function.update_of_ne (by decide) _ _).trans hsvw2,
          (Function.update_of_ne (by decide) _ _).trans hsuw2, Function.update_self _ _ _⟩)
  let S4 := fun s => ∃ mt env4, TSFixed cfg mt ∧ TSRegInv mt env4 ∧ mt.k = k ∧
    s0.mem.length ≤ mt.gatesPtr ∧ mt.outPtr + 2 ≤ s.mem.length ∧
    MutFrameInv cfg (TSMut OuterMut mt) (fun _ => False) dataBits witBits fp 24
      s0 env4 vs cs (3000000 * (k + 2) ^ 3 + 4 * mt.J + 2 * mt.b + 201550) s ∧
    QCircuitGatesMemOk cfg s.mem mt.gatesPtr (buildQStepCircuit k).1
  have hA4 : MiniStateOk lib (tsAlloc tsROut (.const 2)) cfg dataBits witBits S3 S4 20 :=
    tsAlloc_execOk (r := tsROut) (lenE := .const 2) (len := 2) (by decide) (by decide)
      (fun s ⟨svw, suw, opsP, env3, hg0, ho0, ho1, ho2, hp3, hgm3, hmf3,
          hk3, hlq3, hcfg3, hlh3, hb3, hh3, hng3, how3, hgp3, hj3, hsvw3, hsuw3, hops3⟩ => by
        have := hmf3.2.2; have := hAllocMax (4 * J + 2 * b + 200) (by omega)
        refine ⟨_, env3, hmf3, h2W, rfl, by omega, fun s' outP hf' hfr hsP hpL => ?_⟩
        let mt : TSMeta :=
          ⟨k, tsLQ k, tsCfgBits k, tsLHalf k, b, hP, nG, oW, gP, svw, suw, opsP, J, outP⟩
        have hfx : TSFixed cfg mt :=
          ⟨rfl, rfl, rfl, rfl, hnG.symm, hoW.symm, rfl, hW, ho0, ho1, ho2, le_trans hp3 hsP⟩
        have hrg : TSRegInv mt (Function.update env3 tsROut outP) :=
          ⟨(Function.update_of_ne (by decide) _ _).trans hk3,
           (Function.update_of_ne (by decide) _ _).trans hlq3,
           (Function.update_of_ne (by decide) _ _).trans hcfg3,
           (Function.update_of_ne (by decide) _ _).trans hlh3,
           (Function.update_of_ne (by decide) _ _).trans hb3,
           (Function.update_of_ne (by decide) _ _).trans hh3,
           (Function.update_of_ne (by decide) _ _).trans hng3,
           (Function.update_of_ne (by decide) _ _).trans how3,
           (Function.update_of_ne (by decide) _ _).trans hgp3,
           (Function.update_of_ne (by decide) _ _).trans hsvw3,
           (Function.update_of_ne (by decide) _ _).trans hsuw3,
           (Function.update_of_ne (by decide) _ _).trans hops3,
           (Function.update_of_ne (by decide) _ _).trans hj3, Function.update_self _ _ _⟩
        have hMutW : MutFrameInv cfg (TSMut OuterMut mt) (fun _ => False) dataBits witBits fp 24
            s0 (Function.update env3 tsROut outP) vs cs
            (3000000 * (k + 2) ^ 3 + 4 * mt.J + 2 * mt.b + 201550) s' := by
          have hMutEq : (fun a =>
              (((OuterMut a ∨ (svw ≤ a ∧ a < svw + b)) ∨ (suw ≤ a ∧ a < suw + b)) ∨
                (opsP ≤ a ∧ a < opsP + (4 * J + 1))) ∨
              (outP ≤ a ∧ a < outP + 2)) = TSMut OuterMut mt :=
            funext fun a => propext (by dsimp only [TSMut, mt]; simp only [or_assoc])
          rw [hMutEq] at hf'
          exact mutFrameInv_mono_delta (by dsimp only [mt]; omega) hf'
        exact ⟨mt, _, hfx, hrg, rfl, hg0, hpL, hMutW,
          qCircuitGatesMemOk_frameDisj hfr (fun a ha => by
            dsimp only [mt] at ha; rw [← hnG] at ha; omega) hgm3⟩)
  let S5 := fun s => ∃ mt env, TSFixed cfg mt ∧ TSRegInv mt env ∧ mt.k = k ∧
    s0.mem.length ≤ mt.gatesPtr ∧ mt.outPtr + 2 ≤ s.mem.length ∧
    MutFrameInv cfg (TSMut OuterMut mt) (fun _ => False) dataBits witBits fp 24
      s0 env vs cs (3000000 * (k + 2) ^ 3 + 4 * mt.J + 2 * mt.b + 201580) s ∧
    s.mem.getD mt.outPtr 0 = mt.J ∧
    QCircuitGatesMemOk cfg s.mem mt.gatesPtr (buildQStepCircuit k).1
  have hSt0 : MiniStateOk lib (tsStore (.var tsROut) (.var tsRJTot)) cfg dataBits witBits
      S4 S5 10 := by
    intro c' he' o' ms' b' r' hc' hr' hl' hp' ⟨mt, env, hfx, hrg, hmk, hs1, houtL, hmf, hgm⟩ hct'
    have hmv : (MiniExpr.var tsROut : MiniExpr 24).memCost = 8 := rfl
    have hmv2 : (MiniExpr.var tsRJTot : MiniExpr 24).memCost = 8 := rfl
    exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (mutStateOk_store_le (Mut := TSMut OuterMut mt) (envOf := readEnv fp 24)
        (Δ := 3000000 * (k + 2) ^ 3 + 4 * mt.J + 2 * mt.b + 201550)
        (P := fun s => s = ms') (Q := S5)
        (fun s hEq => by
          subst s; rw [miniFrameOk_readEnv_eq hmf.1]
          have := hmf.2.2; have := tsFixed_b_le hfx; have := tsFixed_J_le hfx; rw [hmk] at *
          refine ⟨hmf, trivial, trivial, by omega, ?_⟩
          rw [show (MiniExpr.var tsROut : MiniExpr 24).eval cfg witBits ms'.mem env = mt.outPtr
            from hrg.hout]
          have := hfx.hOrd0; have := hfx.hOrd1; have := hfx.hOrd2; have := hfx.hOrd3
          have := hmf.1.2.1; have := cfg.minAddr_ge
          exact ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨le_rfl, by omega⟩))), by omega,
            Or.inr (by omega), by omega⟩)
        (fun s s' hEq hf' hsl' _ hpres hval' => by
          subst s; rw [miniFrameOk_readEnv_eq hmf.1] at hf' hpres hval'
          have hevA : (MiniExpr.var tsROut : MiniExpr 24).eval cfg witBits ms'.mem env =
              mt.outPtr := hrg.hout
          have hevV : (MiniExpr.var tsRJTot : MiniExpr 24).eval cfg witBits ms'.mem env =
              mt.J := hrg.hj
          rw [hevA] at hpres hval'; rw [hevV] at hval'
          have hfr : MemFrame cfg.M (fun x => x = mt.outPtr) ms' s' :=
            ⟨hsl', fun a ha hna hne => hpres a ha (fun e => hna e) hne⟩
          have hg := qCircuitGatesMemOk_frameDisj hfr (fun a ha => by
            have := hfx.hOrd0; have := hfx.hOrd1; have := hfx.hOrd2; have := hfx.hOrd3
            rw [← hmk] at ha; rw [hfx.hgs] at ha; omega) hgm
          refine ⟨mt, env, hfx, hrg, hmk, hs1, le_trans houtL hsl',
            mutFrameInv_mono_delta (by rw [hmv, hmv2]; omega) hf', ?_, hg⟩
          rw [List.getD_eq_getElem?_getD, hval']; rfl)))
      he' hc' hr' hl' hp' rfl hct'
  let S6 := fun s => ∃ mt env, TSFixed cfg mt ∧ TSRegInv mt env ∧ mt.k = k ∧
    s0.mem.length ≤ mt.gatesPtr ∧ mt.outPtr + 2 ≤ s.mem.length ∧
    MutFrameInv cfg (TSMut OuterMut mt) (fun _ => False) dataBits witBits fp 24
      s0 env vs cs (3000000 * (k + 2) ^ 3 + 4 * mt.J + 2 * mt.b + 201610) s ∧
    ArrOk cfg s.mem mt.outPtr [mt.J, mt.opsPtr] ∧
    QCircuitGatesMemOk cfg s.mem mt.gatesPtr (buildQStepCircuit k).1
  have hSt1 : MiniStateOk lib (tsStore (.bin .add (.var tsROut) (.const 1)) (.var tsROps))
      cfg dataBits witBits S5 S6 14 := by
    intro c' he' o' ms' b' r' hc' hr' hl' hp' ⟨mt, env, hfx, hrg, hmk, hs1, houtL, hmf, h0, hgm⟩
      hct'
    have hmv : (MiniExpr.bin .add (.var tsROut) (.const 1) : MiniExpr 24).memCost = 12 := rfl
    have hmv2 : (MiniExpr.var tsROps : MiniExpr 24).memCost = 8 := rfl
    have hBJ : mt.b ≤ 46 * (k + 2) ∧ mt.J ≤ 100000 * (k + 2) ^ 4 := by
      have := tsFixed_b_le hfx; have := tsFixed_J_le hfx; rw [hmk] at *; exact ⟨by omega, by omega⟩
    exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (mutStateOk_store_le (Mut := TSMut OuterMut mt) (envOf := readEnv fp 24)
        (Δ := 3000000 * (k + 2) ^ 3 + 4 * mt.J + 2 * mt.b + 201580)
        (P := fun s => s = ms') (Q := S6)
        (fun s hEq => by
          subst s; rw [miniFrameOk_readEnv_eq hmf.1]
          have := hmf.2.2
          have houtW : mt.outPtr + 2 < 2 ^ cfg.W :=
            lt_of_le_of_lt houtL (lt_of_le_of_lt (by omega) cfg.hMaxW)
          have hsf : (MiniExpr.bin .add (.var tsROut) (.const 1) : MiniExpr 24).safe
              cfg witBits ms'.mem env :=
            ⟨by simp [isMiniBinOp], trivial, h1W,
              by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]; rw [hrg.hout]; omega⟩
          refine ⟨hmf, hsf, trivial, by omega, ?_⟩
          rw [show (MiniExpr.bin .add (.var tsROut) (.const 1) : MiniExpr 24).eval
              cfg witBits ms'.mem env = mt.outPtr + 1 from by
            dsimp only [MiniExpr.eval, miniBinEval]; rw [hrg.hout]]
          have := hfx.hOrd0; have := hfx.hOrd1; have := hfx.hOrd2; have := hfx.hOrd3
          have := hmf.1.2.1; have := cfg.minAddr_ge
          exact ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))), by omega,
            Or.inr (by omega), by omega⟩)
        (fun s s' hEq hf' hsl' _ hpres hval' => by
          subst s; rw [miniFrameOk_readEnv_eq hmf.1] at hf' hpres hval'
          have hevA : (MiniExpr.bin .add (.var tsROut) (.const 1) : MiniExpr 24).eval
              cfg witBits ms'.mem env = mt.outPtr + 1 := by
            dsimp only [MiniExpr.eval, miniBinEval]; rw [hrg.hout]
          have hevV : (MiniExpr.var tsROps : MiniExpr 24).eval cfg witBits ms'.mem env =
              mt.opsPtr := hrg.hops
          rw [hevA] at hpres hval'; rw [hevV] at hval'
          have hfr : MemFrame cfg.M (fun x => x = mt.outPtr + 1) ms' s' :=
            ⟨hsl', fun a ha hna hne => hpres a ha (fun e => hna e) hne⟩
          have hg := qCircuitGatesMemOk_frameDisj hfr (fun a ha => by
            have := hfx.hOrd0; have := hfx.hOrd1; have := hfx.hOrd2; have := hfx.hOrd3
            rw [← hmk] at ha; rw [hfx.hgs] at ha; omega) hgm
          have hmf' : MutFrameInv cfg (TSMut OuterMut mt) (fun _ => False) dataBits witBits fp 24
              s0 env vs cs (3000000 * (k + 2) ^ 3 + 4 * mt.J + 2 * mt.b + 201610) s' :=
            mutFrameInv_mono_delta (by rw [hmv, hmv2]; omega) hf'
          have houtW : mt.outPtr + 2 < 2 ^ cfg.W :=
            lt_of_le_of_lt (le_trans houtL hsl')
              (lt_of_le_of_lt (by have := hmf'.2.2; omega) cfg.hMaxW)
          have hOrd : s0.mem.length ≤ mt.outPtr := by
            have := hfx.hOrd0; have := hfx.hOrd1; have := hfx.hOrd2; have := hfx.hOrd3; omega
          have ha0 : s'.mem.getD mt.outPtr 0 = mt.J := by
            have hneM : mt.outPtr ≠ cfg.M :=
              by have := cfg.minAddr_ge; have := hmf.1.2.1; omega
            have hgp := hpres mt.outPtr (by omega) (by omega) hneM
            rw [List.getD_eq_getElem?_getD, hgp, ← List.getD_eq_getElem?_getD, h0]
          have ha1 : s'.mem.getD (mt.outPtr + 1) 0 = mt.opsPtr := by
            rw [List.getD_eq_getElem?_getD, hval']; rfl
          have hJW : mt.J < 2 ^ cfg.W := by have := hfx.hW; omega
          have hopsW : mt.opsPtr < 2 ^ cfg.W := by have := hfx.hOrd3; omega
          have hao : ArrOk cfg s'.mem mt.outPtr [mt.J, mt.opsPtr] := by
            refine ⟨le_trans houtL hsl', houtW, fun u hu => ?_⟩
            rcases (show u = 0 ∨ u = 1 by simp at hu; omega) with rfl | rfl
            · exact ⟨by have := cfg.minAddr_ge; have := hmf.1.2.1; omega, by simpa using ha0, hJW⟩
            · exact ⟨by have := cfg.minAddr_ge; have := hmf.1.2.1; omega,
                by simpa using ha1, hopsW⟩
          exact ⟨mt, env, hfx, hrg, hmk, hs1, le_trans houtL hsl', hmf', hao, hg⟩)))
      he' hc' hr' hl' hp' rfl hct'
  let SetInv (fn : TSMeta → (Fin 24 → ℕ) → Prop) (Δoff : ℕ) : MiniState → Prop := fun s =>
    ∃ mt env, TSFixed cfg mt ∧ TSRegInv mt env ∧ mt.k = k ∧
      s0.mem.length ≤ mt.gatesPtr ∧ mt.outPtr + 2 ≤ s.mem.length ∧
      MutFrameInv cfg (TSMut OuterMut mt) (fun _ => False) dataBits witBits fp 24
        s0 env vs cs (3000000 * (k + 2) ^ 3 + 4 * mt.J + 2 * mt.b + Δoff) s ∧
      ArrOk cfg s.mem mt.outPtr [mt.J, mt.opsPtr] ∧
      QCircuitGatesMemOk cfg s.mem mt.gatesPtr (buildQStepCircuit k).1 ∧ fn mt env
  have hStepT : ∀ {r : Fin 24} {e : MiniExpr 24} {fn1 fn2 : TSMeta → (Fin 24 → ℕ) → Prop}
      {Δoff : ℕ}, (12 ≤ r.1 ∧ r.1 ≤ 21) → e.memCost ≤ 20 → e.timeCost ≤ 20 →
      Δoff ≤ 201670 →
      (∀ mt env (s : MiniState), TSFixed cfg mt → TSRegInv mt env → mt.k = k → fn1 mt env →
        e.safe cfg witBits s.mem env ∧
        fn2 mt (Function.update env r (e.eval cfg witBits s.mem env))) →
      MiniStateOk lib (tsSet r e) cfg dataBits witBits
        (SetInv fn1 Δoff) (SetInv fn2 (Δoff + 30)) 25 := by
    intro r e fn1 fn2 Δoff hr hmE htE hD hOk c' he' o' ms' b' rem' hc' hr' hl' hp'
      ⟨mt, env, hfx, hrg, hmk, hs1, houtL, hmf, hao, hgm, hfn⟩ hct'
    have hok := hOk mt env ms' hfx hrg hmk hfn
    have hBJ : mt.b ≤ 46 * (k + 2) ∧ mt.J ≤ 100000 * (k + 2) ^ 4 := by
      have := tsFixed_b_le hfx; have := tsFixed_J_le hfx; rw [hmk] at *
      exact ⟨by omega, by omega⟩
    exact (tsSet_execOk (Mut := TSMut OuterMut mt)
      (Δ1 := 3000000 * (k + 2) ^ 3 + 4 * mt.J + 2 * mt.b + Δoff)
      (Δ2 := 3000000 * (k + 2) ^ 3 + 4 * mt.J + 2 * mt.b + (Δoff + 30))
      (P := fun s => s = ms') (Q := SetInv fn2 (Δoff + 30))
      (fun s hEq => by
        subst s; have := hmf.2.2
        refine ⟨env, hmf, hok.1, by omega, by omega, fun s' hf' hfr => ?_⟩
        exact ⟨mt, _, hfx, tsRegInv_upd _ hr hrg, hmk, hs1, le_trans houtL hfr.1,
          mutFrameInv_mono_delta (by omega) hf',
          arrOk_frameDisj hfr (fun j hj => by
            have := hfx.hOrd0; have := hfx.hOrd1; have := hfx.hOrd2; have := hfx.hOrd3; omega) hao,
          qCircuitGatesMemOk_frameDisj hfr (fun a ha => by
            rw [← hmk] at ha; rw [hfx.hgs] at ha; omega) hgm, hok.2⟩)
      (by omega)) he' hc' hr' hl' hp' rfl hct'
  have hSU : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
    hStepT (r := tsRT0) (e := .bin .mul (.const 2) (.var tsRK))
    (fn1 := fun _ _ => True) (fn2 := fun mt env => env tsRT0 = 2 * mt.k)
    (Δoff := 201610) (by decide) (by decide) (by decide) (by omega)
    (fun mt env _ hfx hrg hmk _ => by
      have hmk' : mt.k = k := hmk
      refine ⟨⟨by simp [isMiniBinOp], h2W, trivial,
        by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
           rw [hrg.hk, hmk']; have := ts_k_le_pow4 k; omega⟩, ?_⟩
      dsimp only [MiniExpr.eval, miniBinEval]; rw [Function.update_self, hrg.hk])
  have hSV : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
    hStepT (r := tsRT1) (e := .bin .add (.var tsRT0) (.var tsRCfg))
    (fn1 := fun mt env => env tsRT0 = 2 * mt.k)
    (fn2 := fun mt env => env tsRT0 = 2 * mt.k ∧ env tsRT1 = 2 * mt.k + mt.cfgBits)
    (Δoff := 201640) (by decide) (by decide) (by decide) (by omega)
    (fun mt env _ hfx hrg hmk h0 => by
      have hcfg := tsFixed_cfgBits_le hfx
      refine ⟨⟨by simp [isMiniBinOp], trivial, trivial,
        by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
           rw [h0, hrg.hcfg]; have := hfx.hW; rw [hmk] at *; omega⟩, ?_⟩
      dsimp only [MiniExpr.eval, miniBinEval]
      rw [Function.update_of_ne (by decide), Function.update_self, h0, hrg.hcfg]; exact ⟨rfl, rfl⟩)
  have hSW : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
    hStepT (r := tsRT2) (e := .bin .add (.var tsRT1) (.var tsRCfg))
    (fn1 := fun mt env => env tsRT0 = 2 * mt.k ∧ env tsRT1 = 2 * mt.k + mt.cfgBits)
    (fn2 := fun mt env => env tsRT0 = 2 * mt.k ∧ env tsRT1 = 2 * mt.k + mt.cfgBits ∧
      env tsRT2 = 2 * mt.k + 2 * mt.cfgBits)
    (Δoff := 201670) (by decide) (by decide) (by decide) (by omega)
    (fun mt env _ hfx hrg hmk ⟨h0, h1⟩ => by
      have hcfg := tsFixed_cfgBits_le hfx
      refine ⟨⟨by simp [isMiniBinOp], trivial, trivial,
        by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
           rw [h1, hrg.hcfg]; have := hfx.hW; rw [hmk] at *; omega⟩, ?_⟩
      dsimp only [MiniExpr.eval, miniBinEval]
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        Function.update_self, h1, hrg.hcfg]
      exact ⟨h0, rfl, by omega⟩)
  have hS6' : MiniStateOk lib (tsSet tsRT0 (.bin .mul (.const 2) (.var tsRK))) cfg dataBits witBits
      S6 (SetInv (fun mt env => env tsRT0 = 2 * mt.k) 201640) 25 :=
    miniStateOk_mono (fun s ⟨mt, env, hfx, hrg, hmk, hs1, houtL, hmf, hao, hgm⟩ =>
      ⟨mt, env, hfx, hrg, hmk, hs1, houtL, hmf, hao, hgm, trivial⟩) (fun _ h => h) le_rfl hSU
  exact (miniStateOk_mono (fun _ h => h)
    (fun s ⟨mt, env, hfx, hrg, hmk, hs1, houtL, hmf, hao, hgm, h0, h1, h2⟩ =>
      ⟨mt, env, hfx, hrg, hmk, hs1, houtL, hmf, hao, hgm, h0, h1, h2⟩)
    (by decide)
    (miniStateOk_seq hA1 (miniStateOk_seq hA2 (miniStateOk_seq hA3 (miniStateOk_seq hA4
      (miniStateOk_seq hSt0 (miniStateOk_seq hSt1 (miniStateOk_seq hS6'
        (miniStateOk_seq hSV hSW)))))))))
    hext hc hrel hlen hpc rfl hcont
attribute [local irreducible] buildQStepCircuit in
private theorem tsP0_execOk {lib : List MiniInstr} {offs : QBuildOffsets}
    {qBuildOff : ℕ} {cfg : MiniCfg} {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ} {origLen k : ℕ}
    (hQBuild : MiniSubSpec (buildQStepCircuitCode offs) lib qBuildOff cfg dataBits witBits
      (fun _ a => QBuildQStepPre cfg a) (fun m0 a m' r' => QBuildQStepPost cfg m0 m' a r')
      (fun a => qbBuildMem (a.getD 0 0)) (fun a => qbBuildTime (a.getD 0 0)))
    (hfpS0 : fp + 24 ≤ s0.mem.length) (ho1 : origLen ≤ s0.mem.length)
    (hW : 2 ^ 28 * (k + 2) ^ 4 < 2 ^ cfg.W) :
    MiniStateOk lib (tsP0Body qBuildOff) cfg dataBits witBits
      (fun s => MutFrameInv cfg OuterMut (fun _ => False) dataBits witBits fp 24
          s0 (fun j : Fin 24 => [k].getD j.1 0) vs cs 0 s ∧
        s.mem.length + 2000000 * (k + 2) ^ 4 ≤ cfg.maxMem)
      (fun s' => ∃ mt rStage0,
        mt.k = k ∧
        TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt [] 0 rStage0
          (2000000 * (k + 2) ^ 4) (fun _ => True) s')
      (1600000 * (k + 2) ^ 4) := by
  intro code hext off ms0 b0 remFuel hc hrel hlen hpc ⟨hmf0, hMax⟩ hcont
  have hMs0Eq : ms0.mem.length = s0.mem.length := le_antisymm hmf0.2.2 hmf0.2.1.1
  have hK : 2 ≤ k + 2 := by omega
  have hPow34 : 3000000 * (k + 2) ^ 3 + 202000 ≤ 1513000 * (k + 2) ^ 4 := by
    have := ts_pow4_ge16 k; have := ts_pow3_mul2_le_pow4 k; omega
  have hSetup : MiniStateOk lib
      (tsSeqs [tsCall qBuildOff tsRHdr [.var tsRK],
        tsSet tsRNG (.load (.var tsRHdr)),
        tsSet tsROW (.load (.bin .add (.var tsRHdr) (.const 1))),
        tsSet tsRGP (.load (.bin .add (.var tsRHdr) (.const 2))),
        tsSet tsRLQ (.clog2 (.bin .add (.var tsRK) (.const 2))),
        tsSet tsRCfg (.bin .add (.bin .add (.const 1) (.bin .mul (.const 4) (.var tsRLQ)))
          (.bin .add (.bin .mul (.const 2) (.bin .add (.var tsRK) (.const 1)))
            (.bin .add (.var tsRK) (.const 1)))),
        tsSet tsRLH (.bin .add (.bin .mul (.const 2) (.var tsRK))
          (.bin .mul (.const 3) (.var tsRCfg))),
        tsSet tsRB (.bin .mul (.const 2) (.var tsRLH)),
        tsSet tsRT0 (.bin .add (.bin .add (.const 2) (.var tsRLH))
          (.bin .mul (.var tsRNG) (.bin .add (.const 1) (.var tsRLH)))),
        tsSet tsRT1 (.bin .mul (.bin .add (.var tsRK) (.const 1))
          (.bin .add (.bin .add (.const 3) (.var tsRLH))
            (.bin .mul (.var tsRCfg) (.bin .add (.const 3) (.var tsRLH))))),
        tsSet tsRJTot (.bin .add (.bin .add (.var tsRT0) (.var tsRT1))
          (.bin .add (.bin .add (.bin .add (.const 1) (.var tsRCfg)) (.var tsRCfg))
            (.var tsRK)))])
      cfg dataBits witBits
      (fun s => s = ms0 ∧ MutFrameInv cfg OuterMut (fun _ => False) dataBits witBits fp 24
        s0 (fun j : Fin 24 => [k].getD j.1 0) vs cs 0 s)
      (fun s => ∃ hP nG oW gP env,
        nG = (buildQStepCircuit k).1.length ∧ oW = (buildQStepCircuit k).2 ∧
        s0.mem.length ≤ gP ∧ gP + 3 * nG ≤ s.mem.length ∧
        QCircuitGatesMemOk cfg s.mem gP (buildQStepCircuit k).1 ∧
        MutFrameInv cfg OuterMut (fun _ => False) dataBits witBits fp 24 s0 env vs cs
          (3000000 * (k + 2) ^ 3 + 201400) s ∧
        s0.mem.length + 2000000 * (k + 2) ^ 4 ≤ cfg.maxMem ∧
        env tsRK = k ∧ env tsRLQ = tsLQ k ∧ env tsRCfg = tsCfgBits k ∧
        env tsRLH = tsLHalf k ∧ env tsRB = tsB k ∧ env tsRHdr = hP ∧
        env tsRNG = nG ∧ env tsROW = oW ∧ env tsRGP = gP ∧ env tsRJTot = tsSchedLen k nG)
      (3000000 * (k + 2) ^ 3 + 201000) :=
    miniStateOk_mono (fun _ h => h)
      (fun s ⟨hP, nG, oW, gP, env, hnG, hoW, _, hg, hgl, hgm, hmf,
          hk, hlq, hcfg, hlh, hb, hh, hng, how, hgp, hj⟩ => by
        have := hmf.2.2; have := hmf0.2.1.1
        exact ⟨hP, nG, oW, gP, env, hnG.symm, hoW.symm, le_trans this hg, hgl, hgm, hmf,
          by omega, hk, hlq, hcfg, hlh, hb, hh, hng, how, hgp, hj⟩)
      le_rfl
      (tsP0_setup_execOk hQBuild hfpS0 hMs0Eq hW (by omega))
  let RestMid := fun s => ∃ mt env, TSFixed cfg mt ∧ TSRegInv mt env ∧ mt.k = k ∧
    s0.mem.length ≤ mt.gatesPtr ∧ mt.outPtr + 2 ≤ s.mem.length ∧
    MutFrameInv cfg (TSMut OuterMut mt) (fun _ => False) dataBits witBits fp 24
      s0 env vs cs (3000000 * (k + 2) ^ 3 + 4 * mt.J + 2 * mt.b + 201700) s ∧
    ArrOk cfg s.mem mt.outPtr [mt.J, mt.opsPtr] ∧
    QCircuitGatesMemOk cfg s.mem mt.gatesPtr (buildQStepCircuit k).1 ∧
    env tsRT0 = 2 * mt.k ∧ env tsRT1 = 2 * mt.k + mt.cfgBits ∧
    env tsRT2 = 2 * mt.k + 2 * mt.cfgBits
  have hSwapAndCur : MiniStateOk lib
      (tsSeqs [tsFillSwapProg tsRSVW tsRT1 tsRT2, tsFillSwapProg tsRSUW tsRT0 tsRT1,
        tsSet tsRCur (.const 0)])
      cfg dataBits witBits RestMid
      (fun s' => ∃ mt rStage0, mt.k = k ∧
        TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt [] 0 rStage0
          (2000000 * (k + 2) ^ 4) (fun _ => True) s')
      (40 + 2 * (46 * (k + 2) + 1) * 160) := by
    intro c1 he1 o1 ms1 b1 rem1 hc1 hrel1 hlen1 hpc1
      ⟨mt, env1, hfx, hrg1, hmk, hs1, houtL1, hmf1, hao1, hgm1, ht0, ht1, ht2⟩ hcont1
    subst hmk
    have hBLe : mt.b ≤ 46 * (mt.k + 2) := tsFixed_b_le hfx
    have hJLe : mt.J ≤ 100000 * (mt.k + 2) ^ 4 := tsFixed_J_le hfx
    have hP16 := ts_pow4_ge16 mt.k
    have hKP4 := ts_k_le_pow4 mt.k
    have hP34 := ts_pow3_mul2_le_pow4 mt.k
    have hΔBd : 3000000 * (mt.k + 2) ^ 3 + 4 * mt.J + 602 * mt.b + 202400 ≤
        2000000 * (mt.k + 2) ^ 4 := by omega
    have hVW : MiniStateOk lib (tsFillSwapProg tsRSVW tsRT1 tsRT2) cfg dataBits witBits
        (fun s => s = ms1 ∧
          MutFrameInv cfg (TSMut OuterMut mt) (fun _ => False) dataBits witBits fp 24
            s0 env1 vs cs (3000000 * (mt.k + 2) ^ 3 + 4 * mt.J + 2 * mt.b + 201700) s ∧
          mt.swapVWPtr + mt.b ≤ s.mem.length)
        (fun s2 => ∃ env2,
          MutFrameInv cfg (TSMut OuterMut mt) (fun _ => False) dataBits witBits fp 24
            s0 env2 vs cs (3000000 * (mt.k + 2) ^ 3 + 4 * mt.J + 302 * mt.b + 202050) s2 ∧
          TSRegInv mt env2 ∧
          env2 tsRT0 = 2 * mt.k ∧ env2 tsRT1 = 2 * mt.k + mt.cfgBits ∧
          env2 tsRT2 = 2 * mt.k + 2 * mt.cfgBits ∧
          mt.outPtr + 2 ≤ s2.mem.length ∧
          ArrOk cfg s2.mem mt.outPtr [mt.J, mt.opsPtr] ∧
          ArrOk cfg s2.mem mt.swapVWPtr (tsSwapVW mt.k) ∧
          QCircuitGatesMemOk cfg s2.mem mt.gatesPtr (buildQStepCircuit mt.k).1)
        (12 + (46 * (mt.k + 2) + 1) * 160) :=
      miniStateOk_mono (fun _ h => h)
        (fun s2 ⟨env2, hmf2, hkp, hasv2, hfrVW⟩ => by
          have hKeepAll : ∀ r : Fin 24, r.1 < 12 ∨ r = tsRJTot ∨ r = tsROut ∨ r = tsRT0 ∨
              r = tsRT1 ∨ r = tsRT2 → env2 r = env1 r := fun r hr =>
            hkp r (by rcases hr with h | rfl | rfl | rfl | rfl | rfl <;>
                
                  first | (rintro rfl; dsimp [tsRIdx, tsRT3, tsRT4, tsRT5] at h; omega) | decide)
              (by rcases hr with h | rfl | rfl | rfl | rfl | rfl <;>
                
                  first | (rintro rfl; dsimp [tsRIdx, tsRT3, tsRT4, tsRT5] at h; omega) | decide)
              (by rcases hr with h | rfl | rfl | rfl | rfl | rfl <;>
                
                  first | (rintro rfl; dsimp [tsRIdx, tsRT3, tsRT4, tsRT5] at h; omega) | decide)
              (by rcases hr with h | rfl | rfl | rfl | rfl | rfl <;>
                
                  first | (rintro rfl; dsimp [tsRIdx, tsRT3, tsRT4, tsRT5] at h; omega) | decide)
          have hrg2 : TSRegInv mt env2 :=
            ⟨(hKeepAll _ (Or.inl (by decide))).trans hrg1.hk,
             (hKeepAll _ (Or.inl (by decide))).trans hrg1.hlq,
             (hKeepAll _ (Or.inl (by decide))).trans hrg1.hcfg,
             (hKeepAll _ (Or.inl (by decide))).trans hrg1.hlh,
             (hKeepAll _ (Or.inl (by decide))).trans hrg1.hb,
             (hKeepAll _ (Or.inl (by decide))).trans hrg1.hhdr,
             (hKeepAll _ (Or.inl (by decide))).trans hrg1.hng,
             (hKeepAll _ (Or.inl (by decide))).trans hrg1.how,
             (hKeepAll _ (Or.inl (by decide))).trans hrg1.hgp,
             (hKeepAll _ (Or.inl (by decide))).trans hrg1.hsvw,
             (hKeepAll _ (Or.inl (by decide))).trans hrg1.hsuw,
             (hKeepAll _ (Or.inl (by decide))).trans hrg1.hops,
             (hKeepAll _ (Or.inr (Or.inl rfl))).trans hrg1.hj,
             (hKeepAll _ (Or.inr (Or.inr (Or.inl rfl)))).trans hrg1.hout⟩
          have hOut2 := arrOk_frameDisj hfrVW (fun j hj => by
            have := hfx.hOrd0; have := hfx.hOrd1; have := hfx.hOrd2; have := hfx.hOrd3; omega) hao1
          have hGm2 := qCircuitGatesMemOk_frameDisj hfrVW (fun a ha => by
            have := hfx.hOrd0; rw [hfx.hgs] at ha; omega) hgm1
          exact ⟨env2, mutFrameInv_mono_delta (by omega) hmf2, hrg2,
            (hKeepAll _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans ht0,
            (hKeepAll _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).trans ht1,
            (hKeepAll _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))).trans ht2,
            le_trans houtL1 hfrVW.1, hOut2, hasv2, hGm2⟩)
        (by exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
        (tsFillSwap_execOk (msInit := ms1) (arrReg := tsRSVW) (lo1Reg := tsRT1) (hi1Reg := tsRT2)
          (arrPtr := mt.swapVWPtr) (lo1 := 2 * mt.k + mt.cfgBits)
          (hi1 := 2 * mt.k + 2 * mt.cfgBits) (target := tsSwapVW mt.k)
          hfx hfpS0 (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)
          ⟨hrg1.hlh, hrg1.hb, hrg1.hsvw, ht1, ht2, ht2⟩ ⟨by omega, le_rfl⟩
          ((tsSwapVW_len mt.k).trans hfx.hb.symm)
          (fun idx hidx => by
            rw [hfx.hb] at hidx
            dsimp only [tsSwapVW]; rw [← hfx.hcfg, ← hfx.hlH]
            simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx]
            rfl)
          (fun _ ha => Or.inr (Or.inl ha)) (by have := hfx.hOrd0; omega) (by omega))
    have hChain2 : MiniStateOk lib
        (seqMini (tsFillSwapProg tsRSVW tsRT1 tsRT2)
          (seqMini (tsFillSwapProg tsRSUW tsRT0 tsRT1) (tsSet tsRCur (.const 0))))
        cfg dataBits witBits
        (fun s => s = ms1 ∧
          MutFrameInv cfg (TSMut OuterMut mt) (fun _ => False) dataBits witBits fp 24
            s0 env1 vs cs (3000000 * (mt.k + 2) ^ 3 + 4 * mt.J + 2 * mt.b + 201700) s ∧
          mt.swapVWPtr + mt.b ≤ s.mem.length)
        (fun s' => ∃ mt' rStage0, mt'.k = mt.k ∧
          TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt' [] 0 rStage0
            (2000000 * (mt.k + 2) ^ 4) (fun _ => True) s')
        (40 + 2 * (46 * (mt.k + 2) + 1) * 160) := by
      let S_VW := fun s2 => ∃ env2,
        MutFrameInv cfg (TSMut OuterMut mt) (fun _ => False) dataBits witBits fp 24
          s0 env2 vs cs (3000000 * (mt.k + 2) ^ 3 + 4 * mt.J + 302 * mt.b + 202050) s2 ∧
        TSRegInv mt env2 ∧ env2 tsRT0 = 2 * mt.k ∧ env2 tsRT1 = 2 * mt.k + mt.cfgBits ∧
        env2 tsRT2 = 2 * mt.k + 2 * mt.cfgBits ∧ mt.outPtr + 2 ≤ s2.mem.length ∧
        ArrOk cfg s2.mem mt.outPtr [mt.J, mt.opsPtr] ∧
        ArrOk cfg s2.mem mt.swapVWPtr (tsSwapVW mt.k) ∧
        QCircuitGatesMemOk cfg s2.mem mt.gatesPtr (buildQStepCircuit mt.k).1
      let S_UW := fun s3 => ∃ env3,
        MutFrameInv cfg (TSMut OuterMut mt) (fun _ => False) dataBits witBits fp 24
          s0 env3 vs cs (3000000 * (mt.k + 2) ^ 3 + 4 * mt.J + 602 * mt.b + 202380) s3 ∧
        TSRegInv mt env3 ∧ mt.outPtr + 2 ≤ s3.mem.length ∧
        ArrOk cfg s3.mem mt.outPtr [mt.J, mt.opsPtr] ∧
        ArrOk cfg s3.mem mt.swapVWPtr (tsSwapVW mt.k) ∧
        ArrOk cfg s3.mem mt.swapUWPtr (tsSwapUW mt.k) ∧
        QCircuitGatesMemOk cfg s3.mem mt.gatesPtr (buildQStepCircuit mt.k).1
      have hFUW : MiniStateOk lib (tsFillSwapProg tsRSUW tsRT0 tsRT1) cfg dataBits witBits
          S_VW S_UW (12 + (46 * (mt.k + 2) + 1) * 160) := by
        intro c2 he2 o2 ms2 b2 rem2 hc2 hrel2 hlen2 hpc2
          ⟨env2, hmf2, hrg2, h20, h21, h22, houtL2, hao2, hasv2, hgm2⟩ hcont2
        have hSub : MiniStateOk lib (tsFillSwapProg tsRSUW tsRT0 tsRT1) cfg dataBits witBits
            (fun s => s = ms2 ∧
              MutFrameInv cfg (TSMut OuterMut mt) (fun _ => False) dataBits witBits fp 24
                s0 env2 vs cs (3000000 * (mt.k + 2) ^ 3 + 4 * mt.J + 302 * mt.b + 202050) s ∧
              mt.swapUWPtr + mt.b ≤ s.mem.length)
            S_UW (12 + (46 * (mt.k + 2) + 1) * 160) :=
          miniStateOk_mono (fun _ h => h)
            (fun s3 ⟨env3, hmf3, hkp3, hasu3, hfrUW⟩ => by
              have hKeepAll : ∀ r : Fin 24, r.1 < 12 ∨ r = tsRJTot ∨ r = tsROut →
                  env3 r = env2 r := fun r hr =>
                hkp3 r (by rcases hr with h | rfl | rfl <;> 
                  first | (rintro rfl; dsimp [tsRIdx, tsRT3, tsRT4, tsRT5] at h; omega) | decide)
                  (by rcases hr with h | rfl | rfl <;> 
                  first | (rintro rfl; dsimp [tsRIdx, tsRT3, tsRT4, tsRT5] at h; omega) | decide)
                  (by rcases hr with h | rfl | rfl <;> 
                  first | (rintro rfl; dsimp [tsRIdx, tsRT3, tsRT4, tsRT5] at h; omega) | decide)
                  (by rcases hr with h | rfl | rfl <;> 
                  first | (rintro rfl; dsimp [tsRIdx, tsRT3, tsRT4, tsRT5] at h; omega) | decide)
              have hrg3 : TSRegInv mt env3 :=
                ⟨(hKeepAll _ (Or.inl (by decide))).trans hrg2.hk,
                 (hKeepAll _ (Or.inl (by decide))).trans hrg2.hlq,
                 (hKeepAll _ (Or.inl (by decide))).trans hrg2.hcfg,
                 (hKeepAll _ (Or.inl (by decide))).trans hrg2.hlh,
                 (hKeepAll _ (Or.inl (by decide))).trans hrg2.hb,
                 (hKeepAll _ (Or.inl (by decide))).trans hrg2.hhdr,
                 (hKeepAll _ (Or.inl (by decide))).trans hrg2.hng,
                 (hKeepAll _ (Or.inl (by decide))).trans hrg2.how,
                 (hKeepAll _ (Or.inl (by decide))).trans hrg2.hgp,
                 (hKeepAll _ (Or.inl (by decide))).trans hrg2.hsvw,
                 (hKeepAll _ (Or.inl (by decide))).trans hrg2.hsuw,
                 (hKeepAll _ (Or.inl (by decide))).trans hrg2.hops,
                 (hKeepAll _ (Or.inr (Or.inl rfl))).trans hrg2.hj,
                 (hKeepAll _ (Or.inr (Or.inr rfl))).trans hrg2.hout⟩
              exact ⟨env3, mutFrameInv_mono_delta (by omega) hmf3, hrg3, le_trans houtL2 hfrUW.1,
                arrOk_frameDisj hfrUW (fun j hj => by
                  have := hfx.hOrd0; have := hfx.hOrd1; have := hfx.hOrd2; have := hfx.hOrd3;
                  omega)
                  hao2,
                arrOk_frameDisj hfrUW (fun j hj => by
                  rw [tsSwapVW_len, ← hfx.hb] at hj; have := hfx.hOrd0; have := hfx.hOrd1;
                  omega) hasv2,
                hasu3,
                qCircuitGatesMemOk_frameDisj hfrUW (fun a ha => by
                  have := hfx.hOrd0; have := hfx.hOrd1; rw [hfx.hgs] at ha; omega) hgm2⟩)
            (by exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
            (tsFillSwap_execOk (msInit := ms2) (arrReg := tsRSUW) (lo1Reg := tsRT0)
              (hi1Reg := tsRT1) (arrPtr := mt.swapUWPtr) (lo1 := 2 * mt.k)
              (hi1 := 2 * mt.k + mt.cfgBits) (target := tsSwapUW mt.k)
              hfx hfpS0 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
              ⟨hrg2.hlh, hrg2.hb, hrg2.hsuw, h20, h21, h22⟩ ⟨by omega, by omega⟩
              ((tsSwapUW_len mt.k).trans hfx.hb.symm)
              (fun idx hidx => by
                rw [hfx.hb] at hidx
                dsimp only [tsSwapUW]; rw [← hfx.hcfg, ← hfx.hlH]
                simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx]
                rfl)
              (fun _ ha => Or.inr (Or.inr (Or.inl ha)))
              (by have := hfx.hOrd0; have := hfx.hOrd1; omega)
              (by omega))
        exact hSub he2 hc2 hrel2 hlen2 hpc2 ⟨rfl, hmf2, by
          have := hfx.hOrd2; have := hfx.hOrd3; omega⟩ hcont2
      have hSCur : MiniStateOk lib (tsSet tsRCur (.const 0)) cfg dataBits witBits S_UW
          (fun s' => ∃ mt' rStage0, mt'.k = mt.k ∧
            TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt' [] 0 rStage0
              (2000000 * (mt.k + 2) ^ 4) (fun _ => True) s') 10 :=
        tsSet_execOk (Δ1 := 3000000 * (mt.k + 2) ^ 3 + 4 * mt.J + 602 * mt.b + 202380)
          (Δ2 := 2000000 * (mt.k + 2) ^ 4)
          (fun s ⟨env3, hmf3, hrg3, houtL3, hao3, hasv3, hasu3, hgm3⟩ => by
            have := hmf3.2.2
            have hmc : (MiniExpr.const 0 : MiniExpr 24).memCost = 2 := rfl
            have htc : (MiniExpr.const 0 : MiniExpr 24).timeCost = 1 := rfl
            have : 1 < 2 ^ cfg.W := ts_lt_powW (by decide)
            refine ⟨env3, hmf3, by dsimp only [MiniExpr.safe]; omega,
              by dsimp only [MiniExpr.memCost]; omega, by omega, fun s' hf' hfr => ?_⟩
            have hOps : T5OpsMemOk cfg s'.mem mt.opsPtr [] := by
              refine ⟨lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5), ?_,
                fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
              have := hao3.2.1; have := hfx.hOrd3
              simp only [List.length_nil, List.length_cons] at *; omega
            have hOpsOut : ArrOk cfg s'.mem mt.outPtr [mt.J, mt.opsPtr] :=
              arrOk_frameDisj hfr (fun j hj => by
                have := hfx.hOrd0; have := hfx.hOrd1; have := hfx.hOrd2; have := hfx.hOrd3;
                  omega) hao3
            have hSv' := arrOk_frameDisj hfr (fun j hj => by
              rw [tsSwapVW_len, ← hfx.hb] at hj; have := hfx.hOrd0; omega) hasv3
            have hSu' := arrOk_frameDisj hfr (fun j hj => by
              rw [tsSwapUW_len, ← hfx.hb] at hj; have := hfx.hOrd0; have := hfx.hOrd1; omega) hasu3
            have hGm' := qCircuitGatesMemOk_frameDisj hfr (fun a ha => by
              have := hfx.hOrd0; rw [hfx.hgs] at ha; omega) hgm3
            refine ⟨mt, (Function.update env3 tsRCur 0) tsRSt, rfl, hfx, _,
              tsRegInv_upd 0 (by decide) hrg3, Function.update_self _ _ _, rfl,
              mutFrameInv_mono_delta (by rw [hmc]; omega) hf',
              by have := hfx.hOrd0; omega, hs1, le_trans houtL3 hfr.1, hOpsOut, hSv', hSu', hGm',
              hOps, fun _ hj => absurd hj (Nat.not_lt_zero _), rfl, Nat.zero_le _, trivial⟩)
          (by simp only [MiniExpr.memCost]; omega)
      intro c2; exact miniStateOk_mono (c' := 40 + 2 * (46 * (mt.k + 2) + 1) * 160)
        (fun _ h => h) (fun _ h => h) (by omega)
        (miniStateOk_seq hVW (miniStateOk_seq hFUW hSCur))
    exact hChain2 he1 hc1 hrel1 hlen1 hpc1 ⟨rfl, hmf1, by
      have := hfx.hOrd1; have := hfx.hOrd2; have := hfx.hOrd3; omega⟩ hcont1
  have hBodyEq : tsP0Body qBuildOff = seqMini
      (tsSeqs [tsCall qBuildOff tsRHdr [.var tsRK],
        tsSet tsRNG (.load (.var tsRHdr)),
        tsSet tsROW (.load (.bin .add (.var tsRHdr) (.const 1))),
        tsSet tsRGP (.load (.bin .add (.var tsRHdr) (.const 2))),
        tsSet tsRLQ (.clog2 (.bin .add (.var tsRK) (.const 2))),
        tsSet tsRCfg (.bin .add (.bin .add (.const 1) (.bin .mul (.const 4) (.var tsRLQ)))
          (.bin .add (.bin .mul (.const 2) (.bin .add (.var tsRK) (.const 1)))
            (.bin .add (.var tsRK) (.const 1)))),
        tsSet tsRLH (.bin .add (.bin .mul (.const 2) (.var tsRK))
          (.bin .mul (.const 3) (.var tsRCfg))),
        tsSet tsRB (.bin .mul (.const 2) (.var tsRLH)),
        tsSet tsRT0 (.bin .add (.bin .add (.const 2) (.var tsRLH))
          (.bin .mul (.var tsRNG) (.bin .add (.const 1) (.var tsRLH)))),
        tsSet tsRT1 (.bin .mul (.bin .add (.var tsRK) (.const 1))
          (.bin .add (.bin .add (.const 3) (.var tsRLH))
            (.bin .mul (.var tsRCfg) (.bin .add (.const 3) (.var tsRLH))))),
        tsSet tsRJTot (.bin .add (.bin .add (.var tsRT0) (.var tsRT1))
          (.bin .add (.bin .add (.bin .add (.const 1) (.var tsRCfg)) (.var tsRCfg))
            (.var tsRK)))])
      (seqMini (tsSeqs [tsAlloc tsRSVW (.var tsRB), tsAlloc tsRSUW (.var tsRB),
          tsAlloc tsROps (.bin .add (.bin .mul (.const 4) (.var tsRJTot)) (.const 1)),
          tsAlloc tsROut (.const 2), tsStore (.var tsROut) (.var tsRJTot),
          tsStore (.bin .add (.var tsROut) (.const 1)) (.var tsROps),
          tsSet tsRT0 (.bin .mul (.const 2) (.var tsRK)),
          tsSet tsRT1 (.bin .add (.var tsRT0) (.var tsRCfg)),
          tsSet tsRT2 (.bin .add (.var tsRT1) (.var tsRCfg))])
        (tsSeqs [tsFillSwapProg tsRSVW tsRT1 tsRT2, tsFillSwapProg tsRSUW tsRT0 tsRT1,
          tsSet tsRCur (.const 0)])) := by
    dsimp only [tsP0Body, tsSeqs]; simp only [seqMini_assoc]
  rw [hBodyEq] at hrel hlen hcont
  have hChain : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
    miniStateOk_seq hSetup (miniStateOk_seq (tsP0_alloc_execOk hfpS0 hW) hSwapAndCur)
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h)
    (by linarith only [ts_k_le_pow4 k, ts_pow4_ge16 k, ts_pow3_mul2_le_pow4 k]) hChain)
    hext hc hrel hlen hpc ⟨rfl, hmf0⟩ hcont
private theorem t5OpMemOk_constBool {cfg : MiniCfg} {mem : List ℕ} {opPtr : ℕ} {v : Bool}
    (hl : opPtr + 4 < mem.length) (hw : opPtr + 4 < 2 ^ cfg.W)
    (hne : ∀ u, u < 4 → opPtr + u ≠ cfg.M)
    (g0 : mem.getD opPtr 0 = 0) (g1 : mem.getD (opPtr + 1) 0 = if v then 1 else 0)
    (g2 : mem.getD (opPtr + 2) 0 = 0) (g3 : mem.getD (opPtr + 3) 0 = 0) :
    T5OpMemOk cfg mem opPtr (.constBool v) := by
  have h1W : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  refine ⟨hl, hw, fun u hu => ⟨hne u hu, ?_⟩, g0, g1, g2, g3⟩
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 by omega) with rfl | rfl | rfl | rfl
  · rw [Nat.add_zero, g0]; omega
  · rw [g1]; split_ifs <;> omega
  · rw [g2]; omega
  · rw [g3]; omega
private theorem t5OpMemOk_inputVar {cfg : MiniCfg} {mem : List ℕ} {opPtr idx : ℕ}
    (hl : opPtr + 4 < mem.length) (hw : opPtr + 4 < 2 ^ cfg.W)
    (hne : ∀ u, u < 4 → opPtr + u ≠ cfg.M) (hidx : idx < 2 ^ cfg.W)
    (g0 : mem.getD opPtr 0 = 1) (g1 : mem.getD (opPtr + 1) 0 = idx)
    (g2 : mem.getD (opPtr + 2) 0 = 0) (g3 : mem.getD (opPtr + 3) 0 = 0) :
    T5OpMemOk cfg mem opPtr (.inputVar idx) := by
  have h1W : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  refine ⟨hl, hw, fun u hu => ⟨hne u hu, ?_⟩, g0, g1, g2, g3⟩
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 by omega) with rfl | rfl | rfl | rfl
  · rw [Nat.add_zero, g0]; omega
  · rw [g1]; exact hidx
  · rw [g2]; omega
  · rw [g3]; omega
private theorem t5OpMemOk_rebind {cfg : MiniCfg} {mem : List ℕ} {opPtr jP mapPtr : ℕ}
    {mapIdx : List ℕ} (hl : opPtr + 4 < mem.length) (hw : opPtr + 4 < 2 ^ cfg.W)
    (hne : ∀ u, u < 4 → opPtr + u ≠ cfg.M)
    (hjP : jP < 2 ^ cfg.W) (hmp : mapPtr < 2 ^ cfg.W) (hln : mapIdx.length < 2 ^ cfg.W)
    (harr : ArrOk cfg mem mapPtr mapIdx)
    (g0 : mem.getD opPtr 0 = 4) (g1 : mem.getD (opPtr + 1) 0 = jP)
    (g2 : mem.getD (opPtr + 2) 0 = mapPtr) (g3 : mem.getD (opPtr + 3) 0 = mapIdx.length) :
    T5OpMemOk cfg mem opPtr (.rebind jP mapIdx) := by
  have h4W : 4 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  refine ⟨hl, hw, fun u hu => ⟨hne u hu, ?_⟩, g0, g1, g3, by rw [g3]; exact hln,
    by rw [g2]; exact harr.2.1, fun u hu => ?_⟩
  · rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 by omega) with rfl | rfl | rfl | rfl
    · rw [Nat.add_zero, g0]; omega
    · rw [g1]; exact hjP
    · rw [g2]; exact hmp
    · rw [g3]; exact hln
  · have := harr.2.2 u hu
    rw [g2]
    exact ⟨by have := harr.1; omega, this.1,
      this.2.1.trans (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu]; rfl),
      by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu]; exact this.2.2⟩
private theorem t5OpMemOk_project {cfg : MiniCfg} {mem : List ℕ} {opPtr jP vIdx : ℕ}
    {val : Bool} (hl : opPtr + 4 < mem.length) (hw : opPtr + 4 < 2 ^ cfg.W)
    (hne : ∀ u, u < 4 → opPtr + u ≠ cfg.M)
    (hjP : jP < 2 ^ cfg.W) (hvI : vIdx < 2 ^ cfg.W)
    (g0 : mem.getD opPtr 0 = 5) (g1 : mem.getD (opPtr + 1) 0 = jP)
    (g2 : mem.getD (opPtr + 2) 0 = vIdx) (g3 : mem.getD (opPtr + 3) 0 = if val then 1 else 0) :
    T5OpMemOk cfg mem opPtr (.project jP vIdx val) := by
  have h5W : 5 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  refine ⟨hl, hw, fun u hu => ⟨hne u hu, ?_⟩, g0, g1, g2, g3⟩
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 by omega) with rfl | rfl | rfl | rfl
  · rw [Nat.add_zero, g0]; omega
  · rw [g1]; exact hjP
  · rw [g2]; exact hvI
  · rw [g3]; split_ifs <;> omega
private theorem t5OpMemOk_xorElim {cfg : MiniCfg} {mem : List ℕ} {opPtr jP vIdx : ℕ}
    (hl : opPtr + 4 < mem.length) (hw : opPtr + 4 < 2 ^ cfg.W)
    (hne : ∀ u, u < 4 → opPtr + u ≠ cfg.M)
    (hjP : jP < 2 ^ cfg.W) (hvI : vIdx < 2 ^ cfg.W)
    (g0 : mem.getD opPtr 0 = 6) (g1 : mem.getD (opPtr + 1) 0 = jP)
    (g2 : mem.getD (opPtr + 2) 0 = vIdx) (g3 : mem.getD (opPtr + 3) 0 = 0) :
    T5OpMemOk cfg mem opPtr (.xorElim jP vIdx) := by
  have h6W : 6 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  refine ⟨hl, hw, fun u hu => ⟨hne u hu, ?_⟩, g0, g1, g2, g3⟩
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 by omega) with rfl | rfl | rfl | rfl
  · rw [Nat.add_zero, g0]; omega
  · rw [g1]; exact hjP
  · rw [g2]; exact hvI
  · rw [g3]; omega
attribute [local irreducible] buildQStepCircuit in
private theorem tsP1_execOk {lib : List MiniInstr} {tsEmitOff : ℕ} {cfg : MiniCfg}
    {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp : ℕ} {s0 : MiniState}
    {vs cs : List ℕ} {origLen : ℕ} {mt : TSMeta} {rStage0 Δ0 : ℕ}
    (hEmit : MiniMutSubSpec tsEmitFoldedBivarCode lib tsEmitOff cfg dataBits witBits
      tsEmitMutOf (TSEmitPre cfg) (TSEmitPost cfg)
      (fun a => tsEmitMem (a.getD 2 0)) (fun a => tsEmitTime (a.getD 2 0)))
    (hfpS0 : fp + 24 ≤ s0.mem.length)
    (hMax : s0.mem.length + Δ0 + 22000000 * (mt.k + 2) ^ 4 ≤ cfg.maxMem) :
    MiniStateOk lib (tsP1Body tsEmitOff) cfg dataBits witBits
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt [] 0 rStage0 Δ0
        (fun _ => True))
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
        (tsOpsAfterGates mt.k) (tsOpsAfterGates mt.k).length (tsReach0 mt.k)
        (Δ0 + 21800000 * (mt.k + 2) ^ 4) (fun _ => True))
      (16400000 * (mt.k + 2) ^ 4) := by
  intro code hext off ms0 b0 remFuel hc hrel hlen hpc hs0 hcont
  have hfx := hs0.1
  have hS0Le : s0.mem.length ≤ mt.swapVWPtr := by
    rcases hs0 with ⟨_, _, _, _, _, _, _, hs1, _⟩; have := hfx.hOrd0; omega
  let gs := (buildQStepCircuit mt.k).1
  have hK : 2 ≤ mt.k + 2 := by omega
  have hPow : 1 ≤ (mt.k + 2) ^ 4 ∧ (mt.k + 2) ≤ (mt.k + 2) ^ 4 ∧
      (mt.k + 2) ^ 3 * 2 ≤ (mt.k + 2) ^ 4 :=
    ⟨by have := ts_pow4_ge16 mt.k; omega, ts_k_le_pow4 mt.k, ts_pow3_mul2_le_pow4 mt.k⟩
  have hLHLe : mt.lHalf ≤ 23 * (mt.k + 2) := tsFixed_lHalf_le hfx
  have hnGLe : mt.numGates ≤ 4096 * (mt.k + 2) ^ 3 := tsFixed_numGates_le hfx
  have hWires := buildQStepCircuit_wires_lt mt.k
  have h1W : 1 < 2 ^ cfg.W := ts_lt_powW (by decide)
  have h0W : 0 < 2 ^ cfg.W := ts_lt_powW (by decide)
  have hP1_16 := ts_pow4_ge16 mt.k
  have hLHW : mt.lHalf < 2 ^ cfg.W := by have := hfx.hW; omega
  have hGateLen : (tsOpsAfterGates mt.k).length = 2 + mt.lHalf + mt.numGates * (1 + mt.lHalf) := by
    rw [tsOpsAfterGates_len, hfx.hgs, hfx.hlH]
  have hGateLeJ : 2 + mt.lHalf + mt.numGates * (1 + mt.lHalf) ≤ mt.J := by
    rw [hfx.hJ, ← hfx.hgs]; dsimp only [tsSchedLen]; rw [← hfx.hlH]; omega
  have hBaseBd : 2 + mt.lHalf ≤ mt.J := by omega
  have hMemSub : ∀ d, d ≤ 21900000 * (mt.k + 2) ^ 4 →
      s0.mem.length + (Δ0 + d) + 2000 ≤ cfg.maxMem := fun d hd => by
    have : 2000 ≤ 50000 * (mt.k + 2) ^ 4 := by omega
    omega
  have hcF : MiniStateOk lib (tsAppendOpProg (.const 0) (.const 0) (.const 0) (.const 0))
      cfg dataBits witBits
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt [] 0 rStage0 Δ0
        (fun _ => True))
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt [T5StageOp.constBool false]
        1 rStage0 (Δ0 + 160) (fun _ => True)) 116 :=
    tsState_appendOp (op := .constBool false) rfl rfl rfl rfl (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hfpS0
      (fun _ _ hfx' _ _ _ _ hsm houtW _ _ _ => by
        have := hMemSub 0 (Nat.zero_le _)
        refine ⟨by omega, by omega, h0W, h0W, h0W, h0W, trivial,
          fun mem' hml hne g0 g1 g2 g3 _ _ =>
            ⟨t5OpMemOk_constBool hml (by have := hfx'.hOrd3; omega) hne g0 g1 g2 g3,
              fun _ _ h => by cases h⟩⟩)
  have hcT : MiniStateOk lib (tsAppendOpProg (.const 0) (.const 1) (.const 0) (.const 0))
      cfg dataBits witBits
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt [T5StageOp.constBool false]
        1 rStage0 (Δ0 + 160) (fun _ => True))
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
        [T5StageOp.constBool false, T5StageOp.constBool true] 2 rStage0 (Δ0 + 320)
        (fun _ => True)) 116 :=
    tsState_appendOp (op := .constBool true) rfl rfl rfl rfl (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hfpS0
      (fun _ _ hfx' _ _ _ _ hsm houtW _ _ _ => by
        have := hMemSub 160 (by omega)
        refine ⟨by omega, by omega, h0W, h1W, h0W, h0W, trivial,
          fun mem' hml hne g0 g1 g2 g3 _ _ =>
            ⟨t5OpMemOk_constBool hml (by have := hfx'.hOrd3; omega) hne g0 g1 g2 g3,
              fun _ _ h => by cases h⟩⟩)
  let opsIn := fun i =>
    [T5StageOp.constBool false, T5StageOp.constBool true] ++
      (List.range i).map T5StageOp.inputVar
  have hOpsInLen : ∀ i, (opsIn i).length = 2 + i := fun i => by
    simp only [opsIn, List.length_append, List.length_cons, List.length_nil,
      List.length_map, List.length_range]
  let ΔIn := fun i => Δ0 + 340 + i * 200
  have hSInIdx : MiniStateOk lib (tsSet tsRIdx (.const 0)) cfg dataBits witBits
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
        [T5StageOp.constBool false, T5StageOp.constBool true] 2 rStage0 (Δ0 + 320) (fun _ => True))
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
        (opsIn 0) 2 rStage0 (ΔIn 0) (fun env => env tsRIdx = 0 ∧ env tsRLH = mt.lHalf)) 10 :=
    tsState_setReg (by decide) hfpS0 (fun env s _ hrg _ _ _ hsm _ _ _ => by
      have := hMemSub 320 (by omega)
      have hmc : (MiniExpr.const 0 : MiniExpr 24).memCost = 2 := rfl
      refine ⟨by omega, by decide, h0W, ?_, Function.update_of_ne (by decide) _ _,
        Function.update_of_ne (by decide) _ _⟩
      exact ⟨Function.update_self _ _ _, (Function.update_of_ne (by decide) _ _).trans hrg.hlh⟩)
      (by dsimp only [ΔIn]; simp only [MiniExpr.memCost]; omega)
  have hLpIn : MiniStateOk lib
      (whileMini ((MiniExpr.bin .lt (.var tsRIdx) (.var tsRLH) : MiniExpr 24).compile 0)
        (tsSeqs [tsAppendOpProg (.const 1) (.var tsRIdx) (.const 0) (.const 0),
          tsSet tsRIdx (.bin .add (.var tsRIdx) (.const 1))]))
      cfg dataBits witBits
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
        (opsIn 0) 2 rStage0 (ΔIn 0) (fun env => env tsRIdx = 0 ∧ env tsRLH = mt.lHalf))
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
        (opsIn mt.lHalf) (2 + mt.lHalf) rStage0 (ΔIn mt.lHalf + 18) (fun _ => True))
      ((mt.lHalf + 1) * 140) := by
    refine miniStateOk_mono
      (fun _ ⟨hfx', env, hrg, hcur, hrst, hmf, ho1, hs1, houtL, hao, hasv, hasu, hgm,
        hopsM, hreb, hlen, hcle, hex⟩ =>
        ⟨hfx', env, hrg, hcur, hrst, hmf, ho1, hs1, houtL, hao, hasv, hasu, hgm,
          hopsM, hreb, hlen, hcle, ⟨hex.1, hex.2, trivial⟩⟩)
      (fun _ h => h) (Nat.mul_le_mul_left _ (by decide))
      (tsState_while (lo := 0) (hi := mt.lHalf) (opsAt := opsIn) (curAt := fun i => 2 + i)
        (stAt := fun _ => rStage0) (ΔAt := ΔIn)
        (ExtraAt := fun _ _ => True) (stepTime := 129)
        (Nat.zero_le _) hfpS0 (fun i hi => by dsimp only [ΔIn]; omega)
        (by dsimp only [ΔIn]
            have : 340 + mt.lHalf * 200 ≤ 21900000 * (mt.k + 2) ^ 4 := by omega
            have := hMemSub (340 + mt.lHalf * 200) this; omega)
        (fun idx _ hlt => by
          have hApp : MiniStateOk lib
              (tsAppendOpProg (.const 1) (.var tsRIdx) (.const 0) (.const 0)) cfg dataBits witBits
              (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
                (opsIn idx) (2 + idx) rStage0 (ΔIn idx + 18)
                (fun env => env tsRIdx = idx ∧ env tsRLH = mt.lHalf ∧ True))
              (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
                (opsIn (idx + 1)) (2 + idx + 1) rStage0 (ΔIn idx + 178)
                (fun env => env tsRIdx = idx ∧ env tsRLH = mt.lHalf)) 116 :=
            miniStateOk_mono (fun _ h => h)
              (fun _ => by
                simp only [opsIn, List.range_succ, List.map_append, List.map_cons, List.map_nil,
                  List.append_assoc]; exact id) le_rfl
              (tsState_appendOp (op := .inputVar idx) rfl rfl rfl rfl (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hfpS0
                (fun env s hfx' _ _ _ _ hsm houtW _ _ hex => by
                  have hBd : ΔIn idx + 18 - Δ0 ≤ 21900000 * (mt.k + 2) ^ 4 := by
                    dsimp only [ΔIn]; have : idx * 200 ≤ mt.lHalf * 200 := Nat.mul_le_mul_right _
                      (by omega); omega
                  have := hMemSub (ΔIn idx + 18 - Δ0) hBd
                  have eIdx : (Function.update env tsRT4 (mt.opsPtr + 4 * (2 + idx))) tsRIdx =
                      idx := (Function.update_of_ne (by decide) _ _).trans hex.1
                  refine ⟨by omega, by dsimp only [ΔIn] at *; omega, h1W, trivial, h0W, h0W,
                    ?_, fun mem' hml hne g0 g1 g2 g3 _ _ => ?_⟩
                  · exact ⟨(Function.update_of_ne (by decide) _ _).trans eIdx,
                      (Function.update_of_ne (by decide) _ _).trans
                        ((Function.update_of_ne (by decide) _ _).trans hex.2.1)⟩
                  · dsimp only [MiniExpr.eval] at g1; rw [eIdx] at g1
                    exact ⟨t5OpMemOk_inputVar hml (by have := hfx'.hOrd3; omega) hne
                        (by omega) g0 g1 g2 g3, fun _ _ h => by cases h⟩))
          have hInc : MiniStateOk lib (tsSet tsRIdx (.bin .add (.var tsRIdx) (.const 1)))
              cfg dataBits witBits
              (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
                (opsIn (idx + 1)) (2 + idx + 1) rStage0 (ΔIn idx + 178)
                (fun env => env tsRIdx = idx ∧ env tsRLH = mt.lHalf))
              (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
                (opsIn (idx + 1)) (2 + (idx + 1)) rStage0 (ΔIn (idx + 1))
                (fun env => env tsRIdx = idx + 1 ∧ env tsRLH = mt.lHalf ∧ True)) 11 :=
            tsState_setReg (by decide) hfpS0 (fun env s _ _ _ _ _ hsm _ _ hex => by
              have hBd : ΔIn idx + 178 - Δ0 ≤ 21900000 * (mt.k + 2) ^ 4 := by
                dsimp only [ΔIn]; have : idx * 200 ≤ mt.lHalf * 200 := Nat.mul_le_mul_right _
                  (by omega); omega
              have := hMemSub (ΔIn idx + 178 - Δ0) hBd
              have hmc : (MiniExpr.bin .add (.var tsRIdx) (.const 1) : MiniExpr 24).memCost =
                12 := rfl
              refine ⟨by dsimp only [ΔIn] at *; omega, by decide,
                ⟨by simp [isMiniBinOp], trivial, h1W,
                  by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]; rw [hex.1]; omega⟩,
                ⟨by dsimp only [MiniExpr.eval, miniBinEval]; rw [Function.update_self, hex.1],
                 (Function.update_of_ne (by decide) _ _).trans hex.2, trivial⟩,
                Function.update_of_ne (by decide) _ _, Function.update_of_ne (by decide) _ _⟩)
              (by dsimp only [ΔIn]; have : (MiniExpr.bin .add (.var tsRIdx) (.const 1) :
                MiniExpr 24).memCost = 12 := rfl; omega)
          intro c_
          exact miniStateOk_mono (c' := 129) (fun _ h => h) (fun _ h => h) (by decide)
            (miniStateOk_seq hApp hInc)))
  have hBaseEq : opsIn mt.lHalf = tsBaseOps mt.lHalf := rfl
  let Δ1 := ΔIn mt.lHalf + 18
  let opsG := fun i => (gs.take i).foldl (tsGateStep mt.lHalf) (tsBaseOps mt.lHalf)
  let curG := fun i => 2 + mt.lHalf + i * (1 + mt.lHalf)
  let ΔG := fun i => Δ1 + 12 + i * (mt.lHalf * 210 + 834)
  have hOpsGLen : ∀ i, i ≤ mt.numGates → (opsG i).length = curG i := fun i hi => by
    have ht : (gs.take i).length = i := List.length_take_of_le (by rw [hfx.hgs]; exact hi)
    have hfl : ∀ (xs : List QCircuitGate) (o0 : List T5StageOp),
        (xs.foldl (tsGateStep mt.lHalf) o0).length = o0.length + xs.length * (1 + mt.lHalf) := by
      intro xs; induction xs with
      | nil => intro o0; simp
      | cons g xs ih =>
        intro o0; simp only [List.foldl_cons, List.length_cons, tsGateStep]
        rw [tsEmitFoldedBivarPure_eq, ih, List.length_append, tsEmitSuffix_length, Nat.succ_mul]
        omega
    rw [hfl, ht, tsBaseOps_len]
  have hSGateIdx : MiniStateOk lib (tsSet tsRIdx (.const 0)) cfg dataBits witBits
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
        (opsIn mt.lHalf) (2 + mt.lHalf) rStage0 Δ1 (fun _ => True))
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
        (opsG 0) (curG 0) rStage0 (ΔG 0) (fun env => env tsRIdx = 0 ∧ env tsRNG = mt.numGates))
      10 := by
    rw [show opsG 0 = tsBaseOps mt.lHalf from rfl, ← hBaseEq,
      show curG 0 = 2 + mt.lHalf by dsimp only [curG]; omega]
    exact tsState_setReg (by decide) hfpS0 (fun env s _ hrg _ _ _ hsm _ _ _ => by
      have hBd : Δ1 - Δ0 ≤ 21900000 * (mt.k + 2) ^ 4 := by dsimp only [Δ1, ΔIn]; omega
      have := hMemSub (Δ1 - Δ0) hBd
      have hmc : (MiniExpr.const 0 : MiniExpr 24).memCost = 2 := rfl
      refine ⟨by dsimp only [Δ1, ΔIn] at *; omega, by decide, h0W,
        ⟨Function.update_self _ _ _, (Function.update_of_ne (by decide) _ _).trans hrg.hng⟩,
        Function.update_of_ne (by decide) _ _, Function.update_of_ne (by decide) _ _⟩)
      (by dsimp only [ΔG]; have : (MiniExpr.const 0 : MiniExpr 24).memCost = 2 := rfl; omega)
  have hSGateIdx' : MiniStateOk lib (tsSet tsRIdx (.const 0)) cfg dataBits witBits
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
        (tsBaseOps mt.lHalf) (2 + mt.lHalf) rStage0 Δ1 (fun _ => True))
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
        (opsG 0) (curG 0) rStage0 (ΔG 0) (fun env => env tsRIdx = 0 ∧ env tsRNG = mt.numGates))
      10 := by
    rw [← hBaseEq]; exact hSGateIdx
  have hΔGMax : ΔG mt.numGates + 200 ≤ Δ0 + 21800000 * (mt.k + 2) ^ 4 := by
    dsimp only [ΔG, Δ1, ΔIn]
    have h1 : mt.numGates * (mt.lHalf * 210 + 834) ≤
        4096 * (mt.k + 2) ^ 3 * (5247 * (mt.k + 2)) := Nat.mul_le_mul hnGLe (by omega)
    have h2 : 4096 * (mt.k + 2) ^ 3 * (5247 * (mt.k + 2)) = 21491712 * (mt.k + 2) ^ 4 := by ring
    have h3 : mt.lHalf * 200 ≤ 4600 * (mt.k + 2) ^ 4 := by omega
    linarith only [h1, h2, h3, hP1_16]
  have hLpG : MiniStateOk lib
      (whileMini ((MiniExpr.bin .lt (.var tsRIdx) (.var tsRNG) : MiniExpr 24).compile 0)
        (tsSeqs [
          tsSet tsRT0 (.load (.bin .add (.var tsRGP) (.bin .mul (.const 3) (.var tsRIdx)))),
          tsSet tsRT1 (.load (.bin .add (.bin .add (.var tsRGP)
            (.bin .mul (.const 3) (.var tsRIdx))) (.const 1))),
          tsSet tsRT2 (.load (.bin .add (.bin .add (.var tsRGP)
            (.bin .mul (.const 3) (.var tsRIdx))) (.const 2))),
          tsSet tsRT3 (tsWireStageExpr (.var tsRT0)),
          tsSet tsRT5 (tsWireStageExpr (.var tsRT1)),
          tsCall tsEmitOff tsRCur
            [.var tsROps, .var tsRCur, .var tsRLH, .var tsRT3, .var tsRT5, .var tsRT2],
          tsSet tsRIdx (.bin .add (.var tsRIdx) (.const 1))]))
      cfg dataBits witBits
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
        (opsG 0) (curG 0) rStage0 (ΔG 0) (fun env => env tsRIdx = 0 ∧ env tsRNG = mt.numGates))
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
        (opsG mt.numGates) (curG mt.numGates) rStage0 (ΔG mt.numGates + 18) (fun _ => True))
      ((mt.numGates + 1) * (mt.lHalf * 160 + 615)) := by
    refine miniStateOk_mono
      (fun _ ⟨a, b, c, d, e, f, g, h, i, j, l, m, n, o, p, q, r, hex⟩ =>
        ⟨a, b, c, d, e, f, g, h, i, j, l, m, n, o, p, q, r, ⟨hex.1, hex.2, trivial⟩⟩)
      (fun _ h => h) (Nat.mul_le_mul_left _ (by omega))
      (tsState_while (lo := 0) (hi := mt.numGates) (opsAt := opsG) (curAt := curG)
        (stAt := fun _ => rStage0) (ΔAt := ΔG) (ExtraAt := fun _ _ => True)
        (stepTime := mt.lHalf * 160 + 604) (Nat.zero_le _) hfpS0
        (fun i hi => by dsimp only [ΔG]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _)
        (by have := hMemSub (ΔG mt.numGates - Δ0) (by omega); omega)
        (fun idx _ hlt => by
          have hgLen : idx < gs.length := by rw [hfx.hgs]; exact hlt
          let g := gs[idx]
          have hgIn : g ∈ gs := List.getElem_mem hgLen
          have hw1 : g.in1 < 2 + mt.lHalf + mt.numGates := by
            rw [hfx.hlH, ← hfx.hgs]; exact (hWires.2 g hgIn).1
          have hw2 : g.in2 < 2 + mt.lHalf + mt.numGates := by
            rw [hfx.hlH, ← hfx.hgs]; exact (hWires.2 g hgIn).2
          have hj1 : tsWireStage mt.lHalf g.in1 < 2 ^ cfg.W := by
            have := tsWireStage_lt_of_lt hw1
            have := hfx.hW; have := tsFixed_J_le hfx; omega
          have hj2 : tsWireStage mt.lHalf g.in2 < 2 ^ cfg.W := by
            have := tsWireStage_lt_of_lt hw2
            have := hfx.hW; have := tsFixed_J_le hfx; omega
          have hgM : gateMask g = qGateMask g.tt00 g.tt01 g.tt10 g.tt11 := rfl
          have h3W : 3 < 2 ^ cfg.W := ts_lt_powW (by decide)
          have h2W : 2 < 2 ^ cfg.W := by omega
          have hMulΔ : ΔG idx + (mt.lHalf * 210 + 834) ≤ ΔG mt.numGates := by
            dsimp only [ΔG]
            have hm := Nat.mul_le_mul_right (mt.lHalf * 210 + 834) hlt
            rw [Nat.add_one_mul idx] at hm; linarith only [hm]
          have hBdMax : ∀ {s : MiniState} {d : ℕ}, s.mem.length ≤ s0.mem.length + d →
              d ≤ ΔG idx + (mt.lHalf * 210 + 834) → s.mem.length + 700 ≤ cfg.maxMem :=
            fun {s d} hsl hd => by
            have h1 := hMemSub (ΔG mt.numGates - Δ0) (by omega)
            have h2 : ΔG mt.numGates - Δ0 + Δ0 = ΔG mt.numGates := by
              dsimp only [ΔG, Δ1, ΔIn]; omega
            linarith only [h1, h2, hsl, hd, hMulΔ]
          have hL0 : MiniStateOk lib
              (tsSet tsRT0 (.load (.bin .add (.var tsRGP) (.bin .mul (.const 3) (.var tsRIdx)))))
              cfg dataBits witBits
              (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
                (opsG idx) (curG idx) rStage0 (ΔG idx + 18)
                (fun env => env tsRIdx = idx ∧ env tsRNG = mt.numGates ∧ True))
              (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
                (opsG idx) (curG idx) rStage0 (ΔG idx + 56)
                (fun env => env tsRIdx = idx ∧ env tsRNG = mt.numGates ∧ env tsRT0 = g.in1))
              20 :=
            tsState_setReg (by decide) hfpS0 (fun env s _ hrg _ _ _ hsm _ hgm hex => by
              have hmG := hgm.2.2.2 idx hgLen
              have h3i : 3 * idx < 2 ^ cfg.W := by
                have := hgm.2.1; have := hfx.hgs; omega
              have hgp3i : mt.gatesPtr + 3 * idx < 2 ^ cfg.W := by
                have := hgm.2.1; have := hfx.hgs; omega
              have hsf : (MiniExpr.load (.bin .add (.var tsRGP)
                  (.bin .mul (.const 3) (.var tsRIdx))) : MiniExpr 24).safe
                  cfg witBits s.mem env := by
                refine ⟨⟨by simp [isMiniBinOp], trivial, ⟨by simp [isMiniBinOp], h3W, trivial,
                  by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]; rw [hex.1]; exact h3i⟩,
                  by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
                     rw [hrg.hgp, hex.1]; exact hgp3i⟩, ?_, ?_⟩
                · dsimp only [MiniExpr.eval, miniBinEval]; rw [hrg.hgp, hex.1]
                  have := hgm.1; rw [hfx.hgs] at this; omega
                · dsimp only [MiniExpr.eval, miniBinEval]; rw [hrg.hgp, hex.1]
                  exact hgm.2.2.1 _ ⟨Nat.le_add_right _ _, by rw [hfx.hgs]; omega⟩
              have hmc : (MiniExpr.load (.bin .add (.var tsRGP)
                  (.bin .mul (.const 3) (.var tsRIdx))) : MiniExpr 24).memCost ≤ 28 := by decide
              have htc : (MiniExpr.load (.bin .add (.var tsRGP)
                  (.bin .mul (.const 3) (.var tsRIdx))) : MiniExpr 24).timeCost ≤ 15 := by decide
              have := hBdMax hsm (by omega)
              refine ⟨by omega, by omega, hsf, ?_, Function.update_of_ne (by decide) _ _,
                Function.update_of_ne (by decide) _ _⟩
              refine ⟨(Function.update_of_ne (by decide) _ _).trans hex.1,
                (Function.update_of_ne (by decide) _ _).trans hex.2.1, ?_⟩
              dsimp only [MiniExpr.eval, miniBinEval]; rw [Function.update_self, hrg.hgp, hex.1]
              exact hmG.1) (by
                have : (MiniExpr.load (.bin .add (.var tsRGP)
                  (.bin .mul (.const 3) (.var tsRIdx))) : MiniExpr 24).memCost ≤ 28 := by decide
                omega)
          have hL1 : MiniStateOk lib
              (tsSet tsRT1 (.load (.bin .add (.bin .add (.var tsRGP)
                (.bin .mul (.const 3) (.var tsRIdx))) (.const 1))))
              cfg dataBits witBits
              (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
                (opsG idx) (curG idx) rStage0 (ΔG idx + 56)
                (fun env => env tsRIdx = idx ∧ env tsRNG = mt.numGates ∧ env tsRT0 = g.in1))
              (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
                (opsG idx) (curG idx) rStage0 (ΔG idx + 94)
                (fun env => env tsRIdx = idx ∧ env tsRNG = mt.numGates ∧ env tsRT0 = g.in1 ∧
                  env tsRT1 = g.in2)) 20 :=
            tsState_setReg (by decide) hfpS0 (fun env s _ hrg _ _ _ hsm _ hgm hex => by
              have hmG := hgm.2.2.2 idx hgLen
              have h3i : 3 * idx < 2 ^ cfg.W := by have := hgm.2.1; have := hfx.hgs; omega
              have hgp3i : mt.gatesPtr + 3 * idx < 2 ^ cfg.W := by
                have := hgm.2.1; have := hfx.hgs; omega
              have hgp3i1 : mt.gatesPtr + 3 * idx + 1 < 2 ^ cfg.W := by
                have := hgm.2.1; have := hfx.hgs; omega
              have hsf : (MiniExpr.load (.bin .add (.bin .add (.var tsRGP)
                  (.bin .mul (.const 3) (.var tsRIdx))) (.const 1)) : MiniExpr 24).safe
                  cfg witBits s.mem env := by
                refine ⟨⟨by simp [isMiniBinOp], ⟨by simp [isMiniBinOp], trivial,
                  ⟨by simp [isMiniBinOp], h3W, trivial,
                    by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
                       rw [hex.1]; exact h3i⟩,
                  by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
                     rw [hrg.hgp, hex.1]; exact hgp3i⟩, h1W,
                  by dsimp only [MiniExpr.eval, miniBinEval]; rw [hrg.hgp, hex.1]; exact hgp3i1⟩,
                  ?_, ?_⟩
                · dsimp only [MiniExpr.eval, miniBinEval]; rw [hrg.hgp, hex.1]
                  have := hgm.1; rw [hfx.hgs] at this; omega
                · dsimp only [MiniExpr.eval, miniBinEval]; rw [hrg.hgp, hex.1]
                  exact hgm.2.2.1 _ ⟨by omega, by rw [hfx.hgs]; omega⟩
              have hmc : (MiniExpr.load (.bin .add (.bin .add (.var tsRGP)
                  (.bin .mul (.const 3) (.var tsRIdx))) (.const 1)) : MiniExpr 24).memCost ≤
                  28 := by decide
              have htc : (MiniExpr.load (.bin .add (.bin .add (.var tsRGP)
                  (.bin .mul (.const 3) (.var tsRIdx))) (.const 1)) : MiniExpr 24).timeCost ≤
                  15 := by decide
              have := hBdMax hsm (by omega)
              refine ⟨by omega, by omega, hsf, ?_, Function.update_of_ne (by decide) _ _,
                Function.update_of_ne (by decide) _ _⟩
              refine ⟨(Function.update_of_ne (by decide) _ _).trans hex.1,
                (Function.update_of_ne (by decide) _ _).trans hex.2.1,
                (Function.update_of_ne (by decide) _ _).trans hex.2.2, ?_⟩
              dsimp only [MiniExpr.eval, miniBinEval]; rw [Function.update_self, hrg.hgp, hex.1]
              exact hmG.2.1) (by
                have : (MiniExpr.load (.bin .add (.bin .add (.var tsRGP)
                  (.bin .mul (.const 3) (.var tsRIdx))) (.const 1)) : MiniExpr 24).memCost ≤
                  28 := by decide
                omega)
          have hL2 : MiniStateOk lib
              (tsSet tsRT2 (.load (.bin .add (.bin .add (.var tsRGP)
                (.bin .mul (.const 3) (.var tsRIdx))) (.const 2))))
              cfg dataBits witBits
              (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
                (opsG idx) (curG idx) rStage0 (ΔG idx + 94)
                (fun env => env tsRIdx = idx ∧ env tsRNG = mt.numGates ∧ env tsRT0 = g.in1 ∧
                  env tsRT1 = g.in2))
              (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
                (opsG idx) (curG idx) rStage0 (ΔG idx + 132)
                (fun env => env tsRIdx = idx ∧ env tsRNG = mt.numGates ∧ env tsRT0 = g.in1 ∧
                  env tsRT1 = g.in2 ∧ env tsRT2 = gateMask g)) 20 :=
            tsState_setReg (by decide) hfpS0 (fun env s _ hrg _ _ _ hsm _ hgm hex => by
              have hmG := hgm.2.2.2 idx hgLen
              have h3i : 3 * idx < 2 ^ cfg.W := by have := hgm.2.1; have := hfx.hgs; omega
              have hgp3i : mt.gatesPtr + 3 * idx < 2 ^ cfg.W := by
                have := hgm.2.1; have := hfx.hgs; omega
              have hgp3i2 : mt.gatesPtr + 3 * idx + 2 < 2 ^ cfg.W := by
                have := hgm.2.1; have := hfx.hgs; omega
              have hsf : (MiniExpr.load (.bin .add (.bin .add (.var tsRGP)
                  (.bin .mul (.const 3) (.var tsRIdx))) (.const 2)) : MiniExpr 24).safe
                  cfg witBits s.mem env := by
                refine ⟨⟨by simp [isMiniBinOp], ⟨by simp [isMiniBinOp], trivial,
                  ⟨by simp [isMiniBinOp], h3W, trivial,
                    by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
                       rw [hex.1]; exact h3i⟩,
                  by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
                     rw [hrg.hgp, hex.1]; exact hgp3i⟩, h2W,
                  by dsimp only [MiniExpr.eval, miniBinEval]; rw [hrg.hgp, hex.1]; exact hgp3i2⟩,
                  ?_, ?_⟩
                · dsimp only [MiniExpr.eval, miniBinEval]; rw [hrg.hgp, hex.1]
                  have := hgm.1; rw [hfx.hgs] at this; omega
                · dsimp only [MiniExpr.eval, miniBinEval]; rw [hrg.hgp, hex.1]
                  exact hgm.2.2.1 _ ⟨by omega, by rw [hfx.hgs]; omega⟩
              have hmc : (MiniExpr.load (.bin .add (.bin .add (.var tsRGP)
                  (.bin .mul (.const 3) (.var tsRIdx))) (.const 2)) : MiniExpr 24).memCost ≤
                  28 := by decide
              have htc : (MiniExpr.load (.bin .add (.bin .add (.var tsRGP)
                  (.bin .mul (.const 3) (.var tsRIdx))) (.const 2)) : MiniExpr 24).timeCost ≤
                  15 := by decide
              have := hBdMax hsm (by omega)
              refine ⟨by omega, by omega, hsf, ?_, Function.update_of_ne (by decide) _ _,
                Function.update_of_ne (by decide) _ _⟩
              refine ⟨(Function.update_of_ne (by decide) _ _).trans hex.1,
                (Function.update_of_ne (by decide) _ _).trans hex.2.1,
                (Function.update_of_ne (by decide) _ _).trans hex.2.2.1,
                (Function.update_of_ne (by decide) _ _).trans hex.2.2.2, ?_⟩
              dsimp only [MiniExpr.eval, miniBinEval]; rw [Function.update_self, hrg.hgp, hex.1]
              exact hmG.2.2.1) (by
                have : (MiniExpr.load (.bin .add (.bin .add (.var tsRGP)
                  (.bin .mul (.const 3) (.var tsRIdx))) (.const 2)) : MiniExpr 24).memCost ≤
                  28 := by decide
                omega)
          have hW3 : MiniStateOk lib (tsSet tsRT3 (tsWireStageExpr (.var tsRT0))) cfg dataBits
              witBits
              (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
                (opsG idx) (curG idx) rStage0 (ΔG idx + 132)
                (fun env => env tsRIdx = idx ∧ env tsRNG = mt.numGates ∧ env tsRT0 = g.in1 ∧
                  env tsRT1 = g.in2 ∧ env tsRT2 = gateMask g))
              (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
                (opsG idx) (curG idx) rStage0 (ΔG idx + 262)
                (fun env => env tsRIdx = idx ∧ env tsRNG = mt.numGates ∧
                  env tsRT3 = tsWireStage mt.lHalf g.in1 ∧ env tsRT1 = g.in2 ∧
                  env tsRT2 = gateMask g)) 65 :=
            tsState_setReg (by decide) hfpS0 (fun env s hfx' hrg _ _ _ hsm _ _ hex => by
              have hwe := tsWireStageExpr_eval_safe (witBits := witBits)
                (k := mt.k) (lH := mt.lHalf) (nG := mt.numGates)
                (r := tsRT0) (m := s.mem) hrg.hlh hfx'.hlH hfx'.hW hnGLe (by rw [hex.2.2.1]; omega)
              have hmc : (tsWireStageExpr (.var tsRT0)).memCost ≤ 120 := by decide
              have htc : (tsWireStageExpr (.var tsRT0)).timeCost ≤ 60 := by decide
              have := hBdMax hsm (by omega)
              refine ⟨by omega, by omega, hwe.1, ?_, Function.update_of_ne (by decide) _ _,
                Function.update_of_ne (by decide) _ _⟩
              refine ⟨(Function.update_of_ne (by decide) _ _).trans hex.1,
                (Function.update_of_ne (by decide) _ _).trans hex.2.1, ?_,
                (Function.update_of_ne (by decide) _ _).trans hex.2.2.2.1,
                (Function.update_of_ne (by decide) _ _).trans hex.2.2.2.2⟩
              rw [Function.update_self, hwe.2, hex.2.2.1])
              (by
                have : (tsWireStageExpr (.var tsRT0)).memCost ≤ 120 := by decide
                omega)
          have hW5 : MiniStateOk lib (tsSet tsRT5 (tsWireStageExpr (.var tsRT1))) cfg dataBits
              witBits
              (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
                (opsG idx) (curG idx) rStage0 (ΔG idx + 262)
                (fun env => env tsRIdx = idx ∧ env tsRNG = mt.numGates ∧
                  env tsRT3 = tsWireStage mt.lHalf g.in1 ∧ env tsRT1 = g.in2 ∧
                  env tsRT2 = gateMask g))
              (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
                (opsG idx) (curG idx) rStage0 (ΔG idx + 392)
                (fun env => env tsRIdx = idx ∧ env tsRNG = mt.numGates ∧
                  env tsRT3 = tsWireStage mt.lHalf g.in1 ∧
                  env tsRT5 = tsWireStage mt.lHalf g.in2 ∧ env tsRT2 = gateMask g)) 65 :=
            tsState_setReg (by decide) hfpS0 (fun env s hfx' hrg _ _ _ hsm _ _ hex => by
              have hwe := tsWireStageExpr_eval_safe (witBits := witBits)
                (k := mt.k) (lH := mt.lHalf) (nG := mt.numGates)
                (r := tsRT1) (m := s.mem) hrg.hlh hfx'.hlH hfx'.hW hnGLe
                (by rw [hex.2.2.2.1]; omega)
              have hmc : (tsWireStageExpr (.var tsRT1)).memCost ≤ 120 := by decide
              have htc : (tsWireStageExpr (.var tsRT1)).timeCost ≤ 60 := by decide
              have := hBdMax hsm
                (Nat.add_le_add_left (le_trans (by decide : 262 ≤ 834) (Nat.le_add_left 834 _)) _)
              refine ⟨by omega, by omega, hwe.1, ?_, Function.update_of_ne (by decide) _ _,
                Function.update_of_ne (by decide) _ _⟩
              refine ⟨(Function.update_of_ne (by decide) _ _).trans hex.1,
                (Function.update_of_ne (by decide) _ _).trans hex.2.1,
                (Function.update_of_ne (by decide) _ _).trans hex.2.2.1, ?_,
                (Function.update_of_ne (by decide) _ _).trans hex.2.2.2.2⟩
              rw [Function.update_self, hwe.2, hex.2.2.2.1])
              (by
                have : (tsWireStageExpr (.var tsRT1)).memCost ≤ 120 := by decide
                omega)
          have hCallE : MiniStateOk lib
              (tsCall tsEmitOff tsRCur
                [.var tsROps, .var tsRCur, .var tsRLH, .var tsRT3, .var tsRT5, .var tsRT2])
              cfg dataBits witBits
              (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
                (opsG idx) (curG idx) rStage0 (ΔG idx + 392)
                (fun env => env tsRIdx = idx ∧ env tsRNG = mt.numGates ∧
                  env tsRT3 = tsWireStage mt.lHalf g.in1 ∧
                  env tsRT5 = tsWireStage mt.lHalf g.in2 ∧ env tsRT2 = gateMask g))
              (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
                (opsG (idx + 1)) (curG (idx + 1)) rStage0 (ΔG idx + 392 + mt.lHalf * 210 + 420)
                (fun env => env tsRIdx = idx ∧ env tsRNG = mt.numGates))
              (mt.lHalf * 160 + 400) := by
            have hStepEq : opsG idx ++ tsEmitSuffix mt.lHalf (curG idx)
                (tsWireStage mt.lHalf g.in1) (tsWireStage mt.lHalf g.in2)
                g.tt00 g.tt01 g.tt10 g.tt11 = opsG (idx + 1) := by
              dsimp only [opsG]
              rw [List.take_succ_eq_append_getElem hgLen, List.foldl_append, List.foldl_cons,
                List.foldl_nil, tsGateStep, tsEmitFoldedBivarPure_eq, hOpsGLen idx (by omega)]
            have hCurEq : curG idx + 1 + mt.lHalf = curG (idx + 1) := by
              dsimp only [curG]; rw [Nat.succ_mul]; omega
            rw [← hStepEq, ← hCurEq]; intro c_
            exact tsState_callEmit hEmit (e1 := .var tsRT3) (e2 := .var tsRT5)
              (eMask := .var tsRT2) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) hfpS0 (fun env s _ _ _ _ _ hsm _ hex => by
                have hcLe : curG idx + 1 + mt.lHalf ≤ mt.J := by
                  dsimp only [curG]
                  have hm := Nat.mul_le_mul_right (1 + mt.lHalf) hlt
                  rw [Nat.add_one_mul idx] at hm; omega
                have : s.mem.length + mt.lHalf * 210 + 460 ≤ cfg.maxMem := by
                  have h1 := hMemSub (ΔG mt.numGates - Δ0) (by omega)
                  have h2 : ΔG mt.numGates - Δ0 + Δ0 = ΔG mt.numGates := by
                    dsimp only [ΔG, Δ1, ΔIn]; omega
                  linarith only [h1, h2, hsm, hMulΔ]
                exact ⟨hcLe, this, trivial, trivial, trivial, hex.2.2.1, hex.2.2.2.1,
                  hex.2.2.2.2.trans hgM, hj1, hj2,
                  (Function.update_of_ne (by decide) _ _).trans hex.1,
                  (Function.update_of_ne (by decide) _ _).trans hex.2.1⟩)
          have hInc : MiniStateOk lib (tsSet tsRIdx (.bin .add (.var tsRIdx) (.const 1)))
              cfg dataBits witBits
              (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
                (opsG (idx + 1)) (curG (idx + 1)) rStage0 (ΔG idx + 392 + mt.lHalf * 210 + 420)
                (fun env => env tsRIdx = idx ∧ env tsRNG = mt.numGates))
              (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
                (opsG (idx + 1)) (curG (idx + 1)) rStage0 (ΔG (idx + 1))
                (fun env => env tsRIdx = idx + 1 ∧ env tsRNG = mt.numGates ∧ True)) 11 :=
            tsState_setReg (by decide) hfpS0 (fun env s _ _ _ _ _ hsm _ _ hex => by
              have := hBdMax hsm (by linarith only [])
              have hmc : (MiniExpr.bin .add (.var tsRIdx) (.const 1) : MiniExpr 24).memCost =
                12 := rfl
              refine ⟨by omega, by decide, ⟨by simp [isMiniBinOp], trivial, h1W,
                by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
                   rw [hex.1]; have := hfx.hW; have := hnGLe; omega⟩,
                ⟨by dsimp only [MiniExpr.eval, miniBinEval]; rw [Function.update_self, hex.1],
                 (Function.update_of_ne (by decide) _ _).trans hex.2, trivial⟩,
                Function.update_of_ne (by decide) _ _, Function.update_of_ne (by decide) _ _⟩)
              (by dsimp only [ΔG]; have : (MiniExpr.bin .add (.var tsRIdx) (.const 1) :
                MiniExpr 24).memCost = 12 := rfl; rw [Nat.add_one_mul idx]; omega)
          intro c_
          exact miniStateOk_mono (fun _ h => h) (fun _ h => h) (by linarith only [])
            (miniStateOk_seq hL0 (miniStateOk_seq hL1 (miniStateOk_seq hL2
              (miniStateOk_seq hW3 (miniStateOk_seq hW5 (miniStateOk_seq hCallE hInc))))))))
  have hSR0 : MiniStateOk lib (tsSet tsRSt (tsWireStageExpr (.var tsROW))) cfg dataBits witBits
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
        (opsG mt.numGates) (curG mt.numGates) rStage0 (ΔG mt.numGates + 18) (fun _ => True))
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
        (tsOpsAfterGates mt.k) (tsOpsAfterGates mt.k).length (tsReach0 mt.k)
        (Δ0 + 21800000 * (mt.k + 2) ^ 4) (fun _ => True)) 65 := by
    have hEqOps : opsG mt.numGates = tsOpsAfterGates mt.k := by
      dsimp only [opsG, gs, tsOpsAfterGates]; rw [← hfx.hgs, List.take_length, hfx.hlH]
    have hEqCur : curG mt.numGates = (tsOpsAfterGates mt.k).length := by
      rw [← hEqOps, hOpsGLen mt.numGates le_rfl]
    rw [hEqOps, hEqCur]
    intro c_; exact tsState_setCurOrSt (r := tsRSt) (e := tsWireStageExpr (.var tsROW))
      (by decide) hfpS0 (fun env s hfx' hrg hc _ _ hsm _ _ => by
      have hwe := tsWireStageExpr_eval_safe (witBits := witBits)
                (k := mt.k) (lH := mt.lHalf) (nG := mt.numGates)
        (r := tsROW) (m := s.mem) hrg.hlh hfx'.hlH hfx'.hW hnGLe
        (by rw [hrg.how, ← hfx'.how, hfx'.hlH, ← hfx'.hgs]; exact hWires.1)
      have hmc : (tsWireStageExpr (.var tsROW)).memCost ≤ 120 := by decide
      have htc : (tsWireStageExpr (.var tsROW)).timeCost ≤ 60 := by decide
      have h1 := hMemSub (ΔG mt.numGates - Δ0) (by omega)
      have h2 : ΔG mt.numGates - Δ0 + Δ0 = ΔG mt.numGates := by
        dsimp only [ΔG, Δ1, ΔIn]; omega
      have : s.mem.length + 700 ≤ cfg.maxMem := by linarith only [h1, h2, hsm]
      refine ⟨by omega, by omega, hwe.1,
        (Function.update_of_ne (by decide) _ _).trans hc, ?_, trivial⟩
      rw [Function.update_self, hwe.2, hrg.how, hfx'.hlH, ← hfx'.how]; rfl)
      (by rw [← hEqCur]; dsimp only [curG]; exact hGateLeJ) rfl
      (by
        have : (tsWireStageExpr (.var tsROW)).memCost ≤ 120 := by decide
        omega)
  have hBodyEq : tsP1Body tsEmitOff =
      seqMini (tsAppendOpProg (.const 0) (.const 0) (.const 0) (.const 0))
        (seqMini (tsAppendOpProg (.const 0) (.const 1) (.const 0) (.const 0))
          (seqMini (tsSet tsRIdx (.const 0))
            (seqMini (whileMini ((MiniExpr.bin .lt (.var tsRIdx) (.var tsRLH) :
                MiniExpr 24).compile 0)
              (tsSeqs [tsAppendOpProg (.const 1) (.var tsRIdx) (.const 0) (.const 0),
                tsSet tsRIdx (.bin .add (.var tsRIdx) (.const 1))]))
              (seqMini (tsSet tsRIdx (.const 0))
                (seqMini (whileMini ((MiniExpr.bin .lt (.var tsRIdx) (.var tsRNG) :
                    MiniExpr 24).compile 0)
                  (tsSeqs [
                    tsSet tsRT0 (.load (.bin .add (.var tsRGP)
                      (.bin .mul (.const 3) (.var tsRIdx)))),
                    tsSet tsRT1 (.load (.bin .add (.bin .add (.var tsRGP)
                      (.bin .mul (.const 3) (.var tsRIdx))) (.const 1))),
                    tsSet tsRT2 (.load (.bin .add (.bin .add (.var tsRGP)
                      (.bin .mul (.const 3) (.var tsRIdx))) (.const 2))),
                    tsSet tsRT3 (tsWireStageExpr (.var tsRT0)),
                    tsSet tsRT5 (tsWireStageExpr (.var tsRT1)),
                    tsCall tsEmitOff tsRCur
                      [.var tsROps, .var tsRCur, .var tsRLH, .var tsRT3, .var tsRT5, .var tsRT2],
                    tsSet tsRIdx (.bin .add (.var tsRIdx) (.const 1))]))
                  (tsSet tsRSt (tsWireStageExpr (.var tsROW)))))))) := by
    dsimp only [tsP1Body, tsSeqs]
    simp only [seqMini_assoc]
  rw [hBodyEq] at hrel hlen hcont
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h)
    (by have hm1 : (mt.numGates + 1) * (mt.lHalf * 160 + 615) ≤
            (4096 * (mt.k + 2) ^ 3 + 1) * (3680 * (mt.k + 2) + 615) :=
          Nat.mul_le_mul (by omega) (by omega)
        have hm2 : (4096 * (mt.k + 2) ^ 3 + 1) * (3680 * (mt.k + 2) + 615) ≤
            16350000 * (mt.k + 2) ^ 4 := by
          have hA : 3680 * (mt.k + 2) + 615 ≤ 3988 * (mt.k + 2) := by omega
          have hB : 4096 * (mt.k + 2) ^ 3 + 1 ≤ 4097 * (mt.k + 2) ^ 3 := by
            have : 8 ≤ (mt.k + 2) ^ 3 := Nat.pow_le_pow_left hK 3; omega
          have hM := Nat.mul_le_mul hB hA
          have hR : 4097 * (mt.k + 2) ^ 3 * (3988 * (mt.k + 2)) =
              16338836 * (mt.k + 2) ^ 4 := by ring
          linarith only [hM, hR, ts_pow4_ge16 mt.k]
        have : (mt.lHalf + 1) * 140 ≤ 4000 * (mt.k + 2) := by omega
        omega)
    (miniStateOk_seq hcF (miniStateOk_seq hcT (miniStateOk_seq hSInIdx
      (miniStateOk_seq hLpIn (miniStateOk_seq hSGateIdx' (miniStateOk_seq hLpG hSR0)))))))
    hext hc hrel hlen hpc hs0 hcont
attribute [local irreducible] buildQStepCircuit in
private theorem tsReachIn_inv (k r : ℕ) :
    let st := (List.range r).foldl (fun st _ => tsReachStep k (tsLHalf k) (tsCfgBits k) st)
      (tsOpsAfterGates k, tsReach0 k)
    st.2 < st.1.length ∧
    st.1.length = (tsOpsAfterGates k).length +
      r * (3 + tsLHalf k + tsCfgBits k * (3 + tsLHalf k)) ∧
    ∀ c, c ≤ tsCfgBits k →
      let ops0 := st.1
      let rStage := st.2
      let ops2 := ops0 ++ [T5StageOp.rebind rStage (tsSwapVW k),
        T5StageOp.rebind rStage (tsSwapUW k)]
      let ep := tsEmitFoldedBivarPure (tsLHalf k) ops2 ops0.length (ops0.length + 1)
        false false false true
      let stIn := (List.range c).foldl
        (tsProjPairStep (tsLHalf k) (2 * k + 2 * tsCfgBits k)) ep
      stIn.2 < stIn.1.length ∧
      stIn.1.length = ops0.length + (3 + tsLHalf k) + c * (3 + tsLHalf k) := by
  have hInner : ∀ (c : ℕ) (ep0 : List T5StageOp × ℕ), ep0.2 < ep0.1.length →
      let res := (List.range c).foldl (tsProjPairStep (tsLHalf k) (2 * k + 2 * tsCfgBits k)) ep0
      res.2 < res.1.length ∧ res.1.length = ep0.1.length + c * (3 + tsLHalf k) := by
    intro c
    induction c with
    | zero => intro ep0 h; exact ⟨h, by simp⟩
    | succ c ih =>
      intro ep0 h
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have h0 := ih ep0 h
      dsimp only [tsProjPairStep]
      rw [tsEmitFoldedBivarPure_eq]
      simp only [List.length_append, List.length_singleton, tsEmitSuffix_length]
      rw [Nat.add_one_mul c (3 + tsLHalf k)]; omega
  have hBase : tsReach0 k < (tsOpsAfterGates k).length := by
    dsimp only [tsReach0]
    rw [tsOpsAfterGates_len]
    have := (buildQStepCircuit_wires_lt k).1
    exact tsWireStage_lt_of_lt this
  have hStep : ∀ (st0 : List T5StageOp × ℕ), st0.2 < st0.1.length →
      let ops2 := st0.1 ++ [T5StageOp.rebind st0.2 (tsSwapVW k),
        T5StageOp.rebind st0.2 (tsSwapUW k)]
      let ep := tsEmitFoldedBivarPure (tsLHalf k) ops2 st0.1.length (st0.1.length + 1)
        false false false true
      ep.2 < ep.1.length ∧ ep.1.length = st0.1.length + (3 + tsLHalf k) := by
    intro st0 _
    dsimp only
    rw [tsEmitFoldedBivarPure_eq]
    simp [tsEmitSuffix_length]; omega
  suffices hR : ∀ r,
      let st := (List.range r).foldl (fun st _ => tsReachStep k (tsLHalf k) (tsCfgBits k) st)
        (tsOpsAfterGates k, tsReach0 k)
      st.2 < st.1.length ∧
      st.1.length = (tsOpsAfterGates k).length +
        r * (3 + tsLHalf k + tsCfgBits k * (3 + tsLHalf k)) by
    have hr := hR r
    refine ⟨hr.1, hr.2, fun c _ => ?_⟩
    have hs := hStep _ hr.1
    have hi := hInner c _ hs.1
    exact ⟨hi.1, by rw [hi.2, hs.2]⟩
  intro r
  induction r with
  | zero => exact ⟨hBase, by simp⟩
  | succ r ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st0 := (List.range r).foldl (fun st _ => tsReachStep k (tsLHalf k) (tsCfgBits k) st)
      (tsOpsAfterGates k, tsReach0 k)
    dsimp only [tsReachStep]
    simp only [List.append_assoc, List.singleton_append, List.length_append,
      List.length_singleton]
    have hs := hStep st0 ih.1
    have hi := hInner (tsCfgBits k) _ hs.1
    refine ⟨hi.1, ?_⟩
    rw [hi.2, hs.2, ih.2, Nat.succ_mul]
    omega
attribute [local irreducible] buildQStepCircuit in
private theorem tsP2_inner_execOk {lib : List MiniInstr} {tsEmitOff : ℕ} {cfg : MiniCfg}
    {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp : ℕ} {s0 : MiniState}
    {vs cs : List ℕ} {origLen : ℕ} {mt : TSMeta} {r len0 Δ0 : ℕ}
    {ep : List T5StageOp × ℕ}
    (hEmit : MiniMutSubSpec tsEmitFoldedBivarCode lib tsEmitOff cfg dataBits witBits
      tsEmitMutOf (TSEmitPre cfg) (TSEmitPost cfg)
      (fun a => tsEmitMem (a.getD 2 0)) (fun a => tsEmitTime (a.getD 2 0)))
    (hfpS0 : fp + 24 ≤ s0.mem.length) (hfx : TSFixed cfg mt)
    (hStInInv : ∀ c, c ≤ mt.cfgBits →
      let st := (List.range c).foldl (tsProjPairStep mt.lHalf (2 * mt.k + 2 * mt.cfgBits)) ep
      st.2 < st.1.length ∧ st.1.length = len0 + 3 + mt.lHalf + c * (3 + mt.lHalf))
    (hLen2 : len0 + 3 + mt.lHalf + mt.cfgBits * (3 + mt.lHalf) ≤ mt.J)
    (hTailMax : s0.mem.length + (Δ0 + mt.cfgBits * (mt.lHalf * 210 + 890)) + 36 ≤ cfg.maxMem)
    (hBdIn : ∀ {c : ℕ} {s : MiniState} {d : ℕ}, c < mt.cfgBits →
      s.mem.length ≤ s0.mem.length + d → d ≤ Δ0 + (c + 1) * (mt.lHalf * 210 + 890) →
      s.mem.length + mt.lHalf * 210 + 1000 ≤ cfg.maxMem) :
    MiniStateOk lib
      (whileMini ((MiniExpr.bin .lt (.var tsRSub) (.var tsRCfg) : MiniExpr 24).compile 0)
        (tsSeqs [
          tsSet tsRT2 (.bin .add (.bin .add (.bin .mul (.const 2) (.var tsRK))
            (.bin .mul (.const 2) (.var tsRCfg))) (.var tsRSub)),
          tsSet tsRT0 (.var tsRCur),
          tsAppendOpProg (.const 5) (.var tsRSt) (.var tsRT2) (.const 0),
          tsSet tsRT1 (.var tsRCur),
          tsAppendOpProg (.const 5) (.var tsRSt) (.var tsRT2) (.const 1),
          tsCall tsEmitOff tsRCur
            [.var tsROps, .var tsRCur, .var tsRLH, .var tsRT0, .var tsRT1, .const 14],
          tsSet tsRSt (.bin .sub (.var tsRCur) (.const 1)),
          tsSet tsRSub (.bin .add (.var tsRSub) (.const 1))]))
      cfg dataBits witBits
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
        ep.1 ep.1.length ep.2 (Δ0 + 0 * (mt.lHalf * 210 + 890))
        (fun env => env tsRSub = 0 ∧ env tsRCfg = mt.cfgBits ∧
          env tsRIdx = r ∧ env tsRT5 = mt.k + 1))
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
        ((List.range mt.cfgBits).foldl (tsProjPairStep mt.lHalf (2 * mt.k + 2 * mt.cfgBits)) ep).1
        ((List.range mt.cfgBits).foldl
          (tsProjPairStep mt.lHalf (2 * mt.k + 2 * mt.cfgBits)) ep).1.length
        ((List.range mt.cfgBits).foldl (tsProjPairStep mt.lHalf (2 * mt.k + 2 * mt.cfgBits)) ep).2
        (Δ0 + mt.cfgBits * (mt.lHalf * 210 + 890) + 18)
        (fun env => env tsRIdx = r ∧ env tsRT5 = mt.k + 1))
      ((mt.cfgBits + 1) * (mt.lHalf * 160 + 712)) := by
  intro c_outer
  have h2W : 2 < 2 ^ cfg.W := ts_lt_powW (by decide)
  have h1W : 1 < 2 ^ cfg.W := by omega
  have h0W : 0 < 2 ^ cfg.W := ts_lt_powW (by decide)
  have hCfgLe := tsFixed_cfgBits_le hfx; have hLHLe := tsFixed_lHalf_le hfx
  have hKP4 := ts_k_le_pow4 mt.k
  let stIn := fun c => (List.range c).foldl
    (tsProjPairStep mt.lHalf (2 * mt.k + 2 * mt.cfgBits)) ep
  let ΔIn := fun c => Δ0 + c * (mt.lHalf * 210 + 890)
  have hStInEq : ∀ c, c ≤ mt.cfgBits →
      (stIn c).1.length = len0 + 3 + mt.lHalf + c * (3 + mt.lHalf) := fun c hc =>
    (hStInInv c hc).2
  exact miniStateOk_mono (fun _ h => h) (fun _ h => h)
    (Nat.mul_le_mul_left (mt.cfgBits + 1)
      (show mt.lHalf * 160 + 701 + 11 ≤ mt.lHalf * 160 + 712 by omega))
    (tsState_while (lo := 0) (hi := mt.cfgBits) (opsAt := fun c => (stIn c).1)
      (curAt := fun c => (stIn c).1.length) (stAt := fun c => (stIn c).2) (ΔAt := ΔIn)
      (ExtraAt := fun _ env => env tsRIdx = r ∧ env tsRT5 = mt.k + 1)
      (stepTime := mt.lHalf * 160 + 701) (Nat.zero_le _) hfpS0
      (fun c hc => by dsimp only [ΔIn]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _)
      hTailMax
      (fun c _ hcLt => by
        set oC := (stIn c).1
        set sC := (stIn c).2
        set lC := oC.length
        have hSCLt : sC < lC := (hStInInv c (Nat.le_of_lt hcLt)).1
        let vIdx := 2 * mt.k + 2 * mt.cfgBits + c
        have hvIdxBd : vIdx < mt.lHalf := by
          dsimp only [vIdx]; rw [hfx.hlH]; dsimp only [tsLHalf]; rw [← hfx.hcfg]; omega
        have hLC1 : lC + 3 + mt.lHalf ≤ mt.J := by
          have hse := hStInEq c (Nat.le_of_lt hcLt); dsimp only [lC, oC]
          have hm := Nat.mul_le_mul_right (3 + mt.lHalf) hcLt
          rw [Nat.add_one_mul c] at hm; omega
        have hBdC : ∀ {s : MiniState} {d : ℕ}, s.mem.length ≤ s0.mem.length + d →
            d ≤ ΔIn c + (mt.lHalf * 210 + 890) →
            s.mem.length + mt.lHalf * 210 + 1000 ≤ cfg.maxMem := fun {s d} hsl hd =>
          hBdIn hcLt hsl (by dsimp only [ΔIn] at hd ⊢; rw [Nat.add_one_mul c]; linarith only [hd])
        have hC1 : MiniStateOk lib
            (tsSet tsRT2 (.bin .add (.bin .add (.bin .mul (.const 2) (.var tsRK))
              (.bin .mul (.const 2) (.var tsRCfg))) (.var tsRSub)))
            cfg dataBits witBits
            (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt oC lC sC
              (ΔIn c + 18)
              (fun env => env tsRSub = c ∧ env tsRCfg = mt.cfgBits ∧
                env tsRIdx = r ∧ env tsRT5 = mt.k + 1))
            (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt oC lC sC
              (ΔIn c + 64)
              (fun env => env tsRSub = c ∧ env tsRIdx = r ∧ env tsRT5 = mt.k + 1 ∧
                env tsRT2 = vIdx)) 25 :=
          tsState_setReg (by decide) hfpS0 (fun env s hfx' hrg _ _ _ hsm _ _ hex => by
            have := hBdC hsm (by omega)
            have hvW : vIdx < 2 ^ cfg.W := by have := hfx'.hW; omega
            have hsf : (MiniExpr.bin .add (.bin .add (.bin .mul (.const 2) (.var tsRK))
                (.bin .mul (.const 2) (.var tsRCfg))) (.var tsRSub) :
                MiniExpr 24).safe cfg witBits s.mem env := by
              simp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval,
                miniBinEval, or_true, true_or, true_and, h2W]
              rw [hrg.hk, hrg.hcfg, hex.1]; refine ⟨⟨by omega, by omega, by omega⟩, hvW⟩
            have hmc : (MiniExpr.bin .add (.bin .add (.bin .mul (.const 2) (.var tsRK))
                (.bin .mul (.const 2) (.var tsRCfg))) (.var tsRSub) :
                MiniExpr 24).memCost ≤ 36 := by decide
            have htc : (MiniExpr.bin .add (.bin .add (.bin .mul (.const 2) (.var tsRK))
                (.bin .mul (.const 2) (.var tsRCfg))) (.var tsRSub) :
                MiniExpr 24).timeCost ≤ 20 := by decide
            refine ⟨by omega, by omega, hsf, ?_, Function.update_of_ne (by decide) _ _,
              Function.update_of_ne (by decide) _ _⟩
            refine ⟨(Function.update_of_ne (by decide) _ _).trans hex.1,
              (Function.update_of_ne (by decide) _ _).trans hex.2.2.1,
              (Function.update_of_ne (by decide) _ _).trans hex.2.2.2, ?_⟩
            dsimp only [MiniExpr.eval, miniBinEval, vIdx]
            rw [Function.update_self, hrg.hk, hrg.hcfg, hex.1])
            (by
              have : (MiniExpr.bin .add (.bin .add (.bin .mul (.const 2) (.var tsRK))
                (.bin .mul (.const 2) (.var tsRCfg))) (.var tsRSub) :
                MiniExpr 24).memCost ≤ 36 := by decide
              omega)
        have hC2 : MiniStateOk lib (tsSet tsRT0 (.var tsRCur)) cfg dataBits witBits
            (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt oC lC sC
              (ΔIn c + 64)
              (fun env => env tsRSub = c ∧ env tsRIdx = r ∧ env tsRT5 = mt.k + 1 ∧
                env tsRT2 = vIdx))
            (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt oC lC sC
              (ΔIn c + 82)
              (fun env => env tsRSub = c ∧ env tsRIdx = r ∧ env tsRT5 = mt.k + 1 ∧
                env tsRT2 = vIdx ∧ env tsRT0 = lC)) 10 :=
          tsState_setReg (by decide) hfpS0 (fun env s _ _ hc _ _ hsm _ _ hex => by
            have := hBdC hsm (by omega)
            have hmc : (MiniExpr.var tsRCur : MiniExpr 24).memCost = 8 := rfl
            refine ⟨by omega, by decide, trivial,
              ⟨(Function.update_of_ne (by decide) _ _).trans hex.1,
               (Function.update_of_ne (by decide) _ _).trans hex.2.1,
               (Function.update_of_ne (by decide) _ _).trans hex.2.2.1,
               (Function.update_of_ne (by decide) _ _).trans hex.2.2.2,
               (Function.update_self _ _ _).trans hc⟩,
              Function.update_of_ne (by decide) _ _, Function.update_of_ne (by decide) _ _⟩)
            (by have : (MiniExpr.var tsRCur : MiniExpr 24).memCost = 8 := rfl; omega)
        let oC1 := oC ++ [T5StageOp.project sC vIdx false]
        let oC2 := oC1 ++ [T5StageOp.project sC vIdx true]
        have hC3 : MiniStateOk lib
            (tsAppendOpProg (.const 5) (.var tsRSt) (.var tsRT2) (.const 0))
            cfg dataBits witBits
            (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt oC lC sC
              (ΔIn c + 82)
              (fun env => env tsRSub = c ∧ env tsRIdx = r ∧ env tsRT5 = mt.k + 1 ∧
                env tsRT2 = vIdx ∧ env tsRT0 = lC))
            (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt oC1 (lC + 1) sC
              (ΔIn c + 242)
              (fun env => env tsRSub = c ∧ env tsRIdx = r ∧ env tsRT5 = mt.k + 1 ∧
                env tsRT2 = vIdx ∧ env tsRT0 = lC)) 116 :=
          tsState_appendOp (op := .project sC vIdx false) rfl rfl rfl rfl
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) hfpS0 (fun env s hfx' _ _ hrs _ hsm houtW _ _ hex => by
              have := hBdC hsm (by omega)
              have eSt : (Function.update env tsRT4 (mt.opsPtr + 4 * lC)) tsRSt = sC :=
                (Function.update_of_ne (by decide) _ _).trans hrs
              have eT2 : (Function.update env tsRT4 (mt.opsPtr + 4 * lC)) tsRT2 = vIdx :=
                (Function.update_of_ne (by decide) _ _).trans hex.2.2.2.1
              refine ⟨by omega, by omega, ts_lt_powW (by decide), trivial, trivial, h0W,
                ⟨(Function.update_of_ne (by decide) _ _).trans
                  ((Function.update_of_ne (by decide) _ _).trans hex.1),
                 (Function.update_of_ne (by decide) _ _).trans
                  ((Function.update_of_ne (by decide) _ _).trans hex.2.1),
                 (Function.update_of_ne (by decide) _ _).trans
                  ((Function.update_of_ne (by decide) _ _).trans hex.2.2.1),
                 (Function.update_of_ne (by decide) _ _).trans
                  ((Function.update_of_ne (by decide) _ _).trans hex.2.2.2.1),
                 (Function.update_of_ne (by decide) _ _).trans
                  ((Function.update_of_ne (by decide) _ _).trans hex.2.2.2.2)⟩,
                fun mem' hml hne g0 g1 g2 g3 _ _ => ?_⟩
              dsimp only [MiniExpr.eval] at g1 g2; rw [eSt] at g1; rw [eT2] at g2
              exact ⟨t5OpMemOk_project hml (by have := hfx'.hOrd3; omega) hne
                (by have := hfx'.hOrd3; omega)
                (by have := hfx'.hW; omega) g0 g1 g2 g3, fun _ _ h => by cases h⟩)
        have hC4 : MiniStateOk lib (tsSet tsRT1 (.var tsRCur)) cfg dataBits witBits
            (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt oC1 (lC + 1) sC
              (ΔIn c + 242)
              (fun env => env tsRSub = c ∧ env tsRIdx = r ∧ env tsRT5 = mt.k + 1 ∧
                env tsRT2 = vIdx ∧ env tsRT0 = lC))
            (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt oC1 (lC + 1) sC
              (ΔIn c + 260)
              (fun env => env tsRSub = c ∧ env tsRIdx = r ∧ env tsRT5 = mt.k + 1 ∧
                env tsRT2 = vIdx ∧ env tsRT0 = lC ∧ env tsRT1 = lC + 1)) 10 :=
          tsState_setReg (by decide) hfpS0 (fun env s _ _ hc _ _ hsm _ _ hex => by
            have := hBdC hsm (by omega)
            have hmc : (MiniExpr.var tsRCur : MiniExpr 24).memCost = 8 := rfl
            refine ⟨by omega, by decide, trivial,
              ⟨(Function.update_of_ne (by decide) _ _).trans hex.1,
               (Function.update_of_ne (by decide) _ _).trans hex.2.1,
               (Function.update_of_ne (by decide) _ _).trans hex.2.2.1,
               (Function.update_of_ne (by decide) _ _).trans hex.2.2.2.1,
               (Function.update_of_ne (by decide) _ _).trans hex.2.2.2.2,
               (Function.update_self _ _ _).trans hc⟩,
              Function.update_of_ne (by decide) _ _, Function.update_of_ne (by decide) _ _⟩)
            (by have : (MiniExpr.var tsRCur : MiniExpr 24).memCost = 8 := rfl; omega)
        have hC5 : MiniStateOk lib
            (tsAppendOpProg (.const 5) (.var tsRSt) (.var tsRT2) (.const 1))
            cfg dataBits witBits
            (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt oC1 (lC + 1) sC
              (ΔIn c + 260)
              (fun env => env tsRSub = c ∧ env tsRIdx = r ∧ env tsRT5 = mt.k + 1 ∧
                env tsRT2 = vIdx ∧ env tsRT0 = lC ∧ env tsRT1 = lC + 1))
            (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt oC2 (lC + 2) sC
              (ΔIn c + 420)
              (fun env => env tsRSub = c ∧ env tsRIdx = r ∧ env tsRT5 = mt.k + 1 ∧
                env tsRT0 = lC ∧ env tsRT1 = lC + 1)) 116 :=
          tsState_appendOp (op := .project sC vIdx true) rfl rfl rfl rfl
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) hfpS0 (fun env s hfx' _ _ hrs _ hsm houtW _ _ hex => by
              have := hBdC hsm (by omega)
              have eSt : (Function.update env tsRT4 (mt.opsPtr + 4 * (lC + 1))) tsRSt =
                  sC :=
                (Function.update_of_ne (by decide) _ _).trans hrs
              have eT2 : (Function.update env tsRT4 (mt.opsPtr + 4 * (lC + 1))) tsRT2 =
                  vIdx := (Function.update_of_ne (by decide) _ _).trans hex.2.2.2.1
              refine ⟨by omega, by omega, ts_lt_powW (by decide), trivial, trivial, h1W,
                ⟨(Function.update_of_ne (by decide) _ _).trans
                  ((Function.update_of_ne (by decide) _ _).trans hex.1),
                 (Function.update_of_ne (by decide) _ _).trans
                  ((Function.update_of_ne (by decide) _ _).trans hex.2.1),
                 (Function.update_of_ne (by decide) _ _).trans
                  ((Function.update_of_ne (by decide) _ _).trans hex.2.2.1),
                 (Function.update_of_ne (by decide) _ _).trans
                  ((Function.update_of_ne (by decide) _ _).trans hex.2.2.2.2.1),
                 (Function.update_of_ne (by decide) _ _).trans
                  ((Function.update_of_ne (by decide) _ _).trans hex.2.2.2.2.2)⟩,
                fun mem' hml hne g0 g1 g2 g3 _ _ => ?_⟩
              dsimp only [MiniExpr.eval] at g1 g2; rw [eSt] at g1; rw [eT2] at g2
              exact ⟨t5OpMemOk_project hml (by have := hfx'.hOrd3; omega) hne
                (by have := hfx'.hOrd3; omega)
                (by have := hfx'.hW; omega) g0 g1 g2 g3, fun _ _ h => by cases h⟩)
        have hC6 : MiniStateOk lib
            (tsCall tsEmitOff tsRCur
              [.var tsROps, .var tsRCur, .var tsRLH, .var tsRT0, .var tsRT1, .const 14])
            cfg dataBits witBits
            (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt oC2 (lC + 2) sC
              (ΔIn c + 420)
              (fun env => env tsRSub = c ∧ env tsRIdx = r ∧ env tsRT5 = mt.k + 1 ∧
                env tsRT0 = lC ∧ env tsRT1 = lC + 1))
            (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
              (stIn (c + 1)).1 (lC + 3 + mt.lHalf) sC
              (ΔIn c + 420 + mt.lHalf * 210 + 420)
              (fun env => env tsRSub = c ∧ env tsRIdx = r ∧ env tsRT5 = mt.k + 1))
            (mt.lHalf * 160 + 400) := by
          have hEp : oC2 ++ tsEmitSuffix mt.lHalf (lC + 2) lC (lC + 1)
              false true true true = (stIn (c + 1)).1 := by
            change _ = ((List.range (c + 1)).foldl _ ep).1
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            change _ = (tsProjPairStep mt.lHalf (2 * mt.k + 2 * mt.cfgBits) (stIn c) c).1
            dsimp only [tsProjPairStep, oC2, oC1, oC, sC, lC, vIdx]
            rw [tsEmitFoldedBivarPure_eq]; simp [List.append_assoc]
          rw [← hEp, ← show lC + 2 + 1 + mt.lHalf = lC + 3 + mt.lHalf by omega]
          intro c_
          exact tsState_callEmit hEmit (e1 := .var tsRT0) (e2 := .var tsRT1)
            (eMask := .const 14) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) hfpS0 (fun env s hfx' _ _ _ _ hsm houtW hex => by
              have := hBdC hsm (by omega)
              refine ⟨by omega, by omega, trivial, trivial, ts_lt_powW (by decide),
                hex.2.2.2.1, hex.2.2.2.2, rfl,
                by have := hfx'.hOrd3; omega, by have := hfx'.hOrd3; omega,
                (Function.update_of_ne (by decide) _ _).trans hex.1,
                (Function.update_of_ne (by decide) _ _).trans hex.2.1,
                (Function.update_of_ne (by decide) _ _).trans hex.2.2.1⟩)
        have hLenSIn1 : (stIn (c + 1)).1.length = lC + 3 + mt.lHalf := by
          have h1 := hStInEq (c + 1) hcLt; have h0 := hStInEq c (Nat.le_of_lt hcLt)
          rw [Nat.add_one_mul c] at h1; dsimp only [lC, oC]; omega
        have hStC1 : (stIn (c + 1)).2 = lC + 2 + mt.lHalf := by
          change ((List.range (c + 1)).foldl _ ep).2 = _
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          change (tsProjPairStep mt.lHalf
            (2 * mt.k + 2 * mt.cfgBits) (stIn c) c).2 = _
          dsimp only [tsProjPairStep]; rw [tsEmitFoldedBivarPure_eq]
          simp only [List.length_append, List.length_singleton]; dsimp only [lC, oC]
        have hC7 : MiniStateOk lib (tsSet tsRSt (.bin .sub (.var tsRCur) (.const 1)))
            cfg dataBits witBits
            (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
              (stIn (c + 1)).1 (lC + 3 + mt.lHalf) sC
              (ΔIn c + 420 + mt.lHalf * 210 + 420)
              (fun env => env tsRSub = c ∧ env tsRIdx = r ∧ env tsRT5 = mt.k + 1))
            (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
              (stIn (c + 1)).1 (stIn (c + 1)).1.length (stIn (c + 1)).2
              (ΔIn c + 442 + mt.lHalf * 210 + 420)
              (fun env => env tsRSub = c ∧ env tsRIdx = r ∧ env tsRT5 = mt.k + 1)) 12 := by
          rw [hLenSIn1]
          intro c_; exact tsState_setCurOrSt (r := tsRSt)
            (e := .bin .sub (.var tsRCur) (.const 1)) (by decide) hfpS0
            (fun env s _ _ hc _ _ hsm _ hex => by
            have := hBdC hsm (by omega)
            have hmc : (MiniExpr.bin .sub (.var tsRCur) (.const 1) : MiniExpr 24).memCost =
              12 := rfl
            refine ⟨by omega, by decide, ⟨by simp [isMiniBinOp], trivial, h1W, trivial⟩,
              (Function.update_of_ne (by decide) _ _).trans hc,
              by dsimp only [MiniExpr.eval, miniBinEval]
                 rw [Function.update_self, hc, hStC1]; omega,
              ⟨(Function.update_of_ne (by decide) _ _).trans hex.1,
               (Function.update_of_ne (by decide) _ _).trans hex.2.1,
               (Function.update_of_ne (by decide) _ _).trans hex.2.2⟩⟩)
            (by omega) hLenSIn1
            (by have : (MiniExpr.bin .sub (.var tsRCur) (.const 1) : MiniExpr 24).memCost =
              12 := rfl; omega)
        have hC8 : MiniStateOk lib (tsSet tsRSub (.bin .add (.var tsRSub) (.const 1)))
            cfg dataBits witBits
            (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
              (stIn (c + 1)).1 (stIn (c + 1)).1.length (stIn (c + 1)).2
              (ΔIn c + 442 + mt.lHalf * 210 + 420)
              (fun env => env tsRSub = c ∧ env tsRIdx = r ∧ env tsRT5 = mt.k + 1))
            (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
              (stIn (c + 1)).1 (stIn (c + 1)).1.length (stIn (c + 1)).2 (ΔIn (c + 1))
              (fun env => env tsRSub = c + 1 ∧ env tsRCfg = mt.cfgBits ∧
                env tsRIdx = r ∧ env tsRT5 = mt.k + 1)) 12 :=
          tsState_setReg (by decide) hfpS0 (fun env s hfx' hrg _ _ _ hsm _ _ hex => by
            have := hBdC hsm (by omega)
            have hmc : (MiniExpr.bin .add (.var tsRSub) (.const 1) : MiniExpr 24).memCost =
              12 := rfl
            refine ⟨by omega, by decide, ⟨by simp [isMiniBinOp], trivial, h1W,
              by
                dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
                rw [hex.1]; have := hfx'.hW; omega⟩,
              ⟨by dsimp only [MiniExpr.eval, miniBinEval]; rw [Function.update_self, hex.1],
               (Function.update_of_ne (by decide) _ _).trans hrg.hcfg,
               (Function.update_of_ne (by decide) _ _).trans hex.2.1,
               (Function.update_of_ne (by decide) _ _).trans hex.2.2⟩,
              Function.update_of_ne (by decide) _ _,
              Function.update_of_ne (by decide) _ _⟩)
            (by dsimp only [ΔIn]
                have : (MiniExpr.bin .add (.var tsRSub) (.const 1) : MiniExpr 24).memCost =
                  12 := rfl; rw [Nat.add_one_mul c]; omega)
        intro c_
        exact miniStateOk_mono (fun _ h => h) (fun _ h => h) (by linarith only [])
          (miniStateOk_seq hC1 (miniStateOk_seq hC2
            (miniStateOk_seq hC3 (miniStateOk_seq hC4
            (miniStateOk_seq hC5 (miniStateOk_seq hC6 (miniStateOk_seq hC7 hC8)))))))))
attribute [local irreducible] buildQStepCircuit in
private theorem tsP2_execOk {lib : List MiniInstr} {tsEmitOff : ℕ} {cfg : MiniCfg}
    {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp : ℕ} {s0 : MiniState}
    {vs cs : List ℕ} {origLen : ℕ} {mt : TSMeta} {Δ1 : ℕ}
    (hEmit : MiniMutSubSpec tsEmitFoldedBivarCode lib tsEmitOff cfg dataBits witBits
      tsEmitMutOf (TSEmitPre cfg) (TSEmitPost cfg)
      (fun a => tsEmitMem (a.getD 2 0)) (fun a => tsEmitTime (a.getD 2 0)))
    (hfpS0 : fp + 24 ≤ s0.mem.length)
    (hMax : s0.mem.length + Δ1 + 100000 * (mt.k + 2) ^ 4 ≤ cfg.maxMem) :
    MiniStateOk lib (tsP2Body tsEmitOff) cfg dataBits witBits
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
        (tsOpsAfterGates mt.k) (tsOpsAfterGates mt.k).length (tsReach0 mt.k) Δ1 (fun _ => True))
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
        (tsOpsAfterReach mt.k).1 (tsOpsAfterReach mt.k).1.length (tsOpsAfterReach mt.k).2
        (Δ1 + 50000 * (mt.k + 2) ^ 4) (fun _ => True))
      (50000 * (mt.k + 2) ^ 4) := by
  intro code hext off ms0 b0 remFuel hc hrel hlen hpc hs0 hcont
  have hfx := hs0.1
  have hS0Le : s0.mem.length ≤ mt.swapVWPtr := by
    rcases hs0 with ⟨_, _, _, _, _, _, _, hs1, _⟩; have := hfx.hOrd0; omega
  have hK : 2 ≤ mt.k + 2 := by omega
  have hPow : 1 ≤ (mt.k + 2) ^ 4 ∧ (mt.k + 2) ≤ (mt.k + 2) ^ 4 ∧
      (mt.k + 2) ^ 2 * 4 ≤ (mt.k + 2) ^ 4 ∧ (mt.k + 2) ^ 3 * 2 ≤ (mt.k + 2) ^ 4 :=
    ⟨by have := ts_pow4_ge16 mt.k; omega, ts_k_le_pow4 mt.k,
     ts_pow2_mul4_le_pow4 mt.k, ts_pow3_mul2_le_pow4 mt.k⟩
  have hCfgLe : mt.cfgBits ≤ 7 * (mt.k + 2) := tsFixed_cfgBits_le hfx
  have hLHLe : mt.lHalf ≤ 23 * (mt.k + 2) := tsFixed_lHalf_le hfx
  have hBLe : mt.b ≤ 46 * (mt.k + 2) := tsFixed_b_le hfx
  have hJLe : mt.J ≤ 100000 * (mt.k + 2) ^ 4 := tsFixed_J_le hfx
  have h4W : 4 < 2 ^ cfg.W := ts_lt_powW (by decide)
  have h2W : 2 < 2 ^ cfg.W := by omega
  have h1W : 1 < 2 ^ cfg.W := by omega
  have h0W : 0 < 2 ^ cfg.W := ts_lt_powW (by decide)
  have hReachLen : (tsOpsAfterReach mt.k).1.length ≤ mt.J := by
    rw [tsOpsAfterReach_len, tsOpsAfterGates_len, hfx.hJ, ← hfx.hgs]
    dsimp only [tsSchedLen]; rw [← hfx.hlH, ← hfx.hcfg]; omega
  let stR := fun r => (List.range r).foldl (fun st _ => tsReachStep mt.k mt.lHalf mt.cfgBits st)
    (tsOpsAfterGates mt.k, tsReach0 mt.k)
  have hStRLe : ∀ r, r ≤ mt.k + 1 → (stR r).1.length ≤ mt.J := fun r hr => by
    have hr1 : (stR r).1.length = (tsOpsAfterGates mt.k).length +
        r * (3 + mt.lHalf + mt.cfgBits * (3 + mt.lHalf)) := by
      dsimp only [stR]; rw [hfx.hlH, hfx.hcfg, (tsReachIn_inv mt.k r).2.1]
    have hr2 := tsOpsAfterReach_len mt.k
    rw [← hfx.hlH, ← hfx.hcfg] at hr2
    have hm : r * (3 + mt.lHalf + mt.cfgBits * (3 + mt.lHalf)) ≤
        (mt.k + 1) * (3 + mt.lHalf + mt.cfgBits * (3 + mt.lHalf)) := Nat.mul_le_mul_right _ hr
    omega
  let roundStepM := (mt.cfgBits + 1) * (mt.lHalf * 210 + 920) + 40
  let roundStepT := (mt.cfgBits + 2) * (mt.lHalf * 160 + 720)
  have hP2_16 := ts_pow4_ge16 mt.k
  have hK2Sq : 4 ≤ (mt.k + 2) ^ 2 := Nat.pow_le_pow_left hK 2
  have hRoundM : (mt.k + 1) * roundStepM + 200 ≤ 49000 * (mt.k + 2) ^ 4 := by
    have h1 : mt.lHalf * 210 + 920 ≤ 5290 * (mt.k + 2) := by omega
    have h2 : roundStepM ≤ 42400 * (mt.k + 2) ^ 2 := by
      dsimp only [roundStepM]
      have hmul : (mt.cfgBits + 1) * (mt.lHalf * 210 + 920) ≤
          (8 * (mt.k + 2)) * (5290 * (mt.k + 2)) := Nat.mul_le_mul (by omega) h1
      have hrw : (8 * (mt.k + 2)) * (5290 * (mt.k + 2)) = 42320 * (mt.k + 2) ^ 2 := by ring
      linarith only [hmul, hrw, hK2Sq]
    have h3 : (mt.k + 1) * roundStepM ≤ (mt.k + 2) * (42400 * (mt.k + 2) ^ 2) :=
      Nat.mul_le_mul (by omega) h2
    have hrw3 : (mt.k + 2) * (42400 * (mt.k + 2) ^ 2) = 42400 * (mt.k + 2) ^ 3 := by ring
    linarith only [h3, hrw3, hPow.2.2.2, hP2_16]
  have hRoundT : (mt.k + 2) * (roundStepT + 11) + 40 ≤ 49000 * (mt.k + 2) ^ 4 := by
    have h1 : mt.lHalf * 160 + 720 ≤ 4040 * (mt.k + 2) := by omega
    have h2 : roundStepT + 11 ≤ 32330 * (mt.k + 2) ^ 2 := by
      dsimp only [roundStepT]
      have hmul : (mt.cfgBits + 2) * (mt.lHalf * 160 + 720) ≤
          (8 * (mt.k + 2)) * (4040 * (mt.k + 2)) := Nat.mul_le_mul (by omega) h1
      have hrw : (8 * (mt.k + 2)) * (4040 * (mt.k + 2)) = 32320 * (mt.k + 2) ^ 2 := by ring
      linarith only [hmul, hrw, hK2Sq]
    have h3 : (mt.k + 2) * (roundStepT + 11) ≤ (mt.k + 2) * (32330 * (mt.k + 2) ^ 2) :=
      Nat.mul_le_mul_left _ h2
    have hrw3 : (mt.k + 2) * (32330 * (mt.k + 2) ^ 2) = 32330 * (mt.k + 2) ^ 3 := by ring
    linarith only [h3, hrw3, hPow.2.2.2, hP2_16]
  let ΔR := fun r => Δ1 + 34 + r * roundStepM
  have hInit0 : MiniStateOk lib (tsSet tsRIdx (.const 0)) cfg dataBits witBits
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
        (stR 0).1 (stR 0).1.length (stR 0).2 Δ1 (fun _ => True))
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
        (stR 0).1 (stR 0).1.length (stR 0).2 (Δ1 + 12) (fun env => env tsRIdx = 0)) 10 :=
    tsState_setReg (by decide) hfpS0 (fun env s _ _ _ _ _ hsm _ _ _ => by
      have hmc : (MiniExpr.const 0 : MiniExpr 24).memCost = 2 := rfl
      refine ⟨by omega, by decide, h0W, Function.update_self _ _ _,
        Function.update_of_ne (by decide) _ _, Function.update_of_ne (by decide) _ _⟩)
      (by have : (MiniExpr.const 0 : MiniExpr 24).memCost = 2 := rfl; omega)
  have hInit1 : MiniStateOk lib (tsSet tsRT5 (.bin .add (.var tsRK) (.const 1))) cfg dataBits
      witBits
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
        (stR 0).1 (stR 0).1.length (stR 0).2 (Δ1 + 12) (fun env => env tsRIdx = 0))
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
        (stR 0).1 (stR 0).1.length (stR 0).2 (ΔR 0)
        (fun env => env tsRIdx = 0 ∧ env tsRT5 = mt.k + 1)) 12 :=
    tsState_setReg (by decide) hfpS0 (fun env s hfx' hrg _ _ _ hsm _ _ hex => by
      have hk1W : mt.k + 1 < 2 ^ cfg.W := by have := hfx'.hW; omega
      have hmc : (MiniExpr.bin .add (.var tsRK) (.const 1) : MiniExpr 24).memCost = 12 := rfl
      refine ⟨by omega, by decide, ⟨by simp [isMiniBinOp], trivial, h1W,
        by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]; rw [hrg.hk]; omega⟩,
        ⟨(Function.update_of_ne (by decide) _ _).trans hex,
         by dsimp only [MiniExpr.eval, miniBinEval]; rw [Function.update_self, hrg.hk]⟩,
        Function.update_of_ne (by decide) _ _, Function.update_of_ne (by decide) _ _⟩)
      (by dsimp only [ΔR]; have : (MiniExpr.bin .add (.var tsRK) (.const 1) : MiniExpr 24).memCost =
        12 := rfl; omega)
  have hOuter : MiniStateOk lib
      (whileMini ((MiniExpr.bin .lt (.var tsRIdx) (.var tsRT5) : MiniExpr 24).compile 0)
        (tsSeqs [
          tsSet tsRT0 (.var tsRCur),
          tsAppendOpProg (.const 4) (.var tsRSt) (.var tsRSVW) (.var tsRB),
          tsSet tsRT1 (.var tsRCur),
          tsAppendOpProg (.const 4) (.var tsRSt) (.var tsRSUW) (.var tsRB),
          tsCall tsEmitOff tsRCur
            [.var tsROps, .var tsRCur, .var tsRLH, .var tsRT0, .var tsRT1, .const 8],
          tsSet tsRSt (.bin .sub (.var tsRCur) (.const 1)),
          tsSeqs [
            tsSet tsRSub (.const 0),
            whileMini ((MiniExpr.bin .lt (.var tsRSub) (.var tsRCfg) : MiniExpr 24).compile 0)
              (tsSeqs [
                tsSet tsRT2 (.bin .add (.bin .add (.bin .mul (.const 2) (.var tsRK))
                  (.bin .mul (.const 2) (.var tsRCfg))) (.var tsRSub)),
                tsSet tsRT0 (.var tsRCur),
                tsAppendOpProg (.const 5) (.var tsRSt) (.var tsRT2) (.const 0),
                tsSet tsRT1 (.var tsRCur),
                tsAppendOpProg (.const 5) (.var tsRSt) (.var tsRT2) (.const 1),
                tsCall tsEmitOff tsRCur
                  [.var tsROps, .var tsRCur, .var tsRLH, .var tsRT0, .var tsRT1, .const 14],
                tsSet tsRSt (.bin .sub (.var tsRCur) (.const 1)),
                tsSet tsRSub (.bin .add (.var tsRSub) (.const 1))])],
          tsSet tsRIdx (.bin .add (.var tsRIdx) (.const 1))]))
      cfg dataBits witBits
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
        (stR 0).1 (stR 0).1.length (stR 0).2 (ΔR 0)
        (fun env => env tsRIdx = 0 ∧ env tsRT5 = mt.k + 1 ∧ True))
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
        (stR (mt.k + 1)).1 (stR (mt.k + 1)).1.length (stR (mt.k + 1)).2
        (ΔR (mt.k + 1) + 18) (fun _ => True))
      ((mt.k + 2) * (roundStepT + 11)) := by
    refine tsState_while (lo := 0) (hi := mt.k + 1) (opsAt := fun r => (stR r).1)
      (curAt := fun r => (stR r).1.length) (stAt := fun r => (stR r).2) (ΔAt := ΔR)
      (ExtraAt := fun _ _ => True) (stepTime := roundStepT) (Nat.zero_le _) hfpS0
      (fun i hi => by dsimp only [ΔR]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _)
      (by dsimp only [ΔR]; omega)
      (fun r _ hrLt => by
        have hInvR := tsReachIn_inv mt.k r
        rw [← hfx.hlH, ← hfx.hcfg] at hInvR
        set ops0 := (stR r).1
        set rSt0 := (stR r).2
        set len0 := ops0.length
        have hRStLt : rSt0 < len0 := by
          dsimp only [rSt0, len0, ops0, stR]; rw [hfx.hlH, hfx.hcfg]
          exact (tsReachIn_inv mt.k r).1
        let ops1 := ops0 ++ [T5StageOp.rebind rSt0 (tsSwapVW mt.k)]
        let ops2 := ops1 ++ [T5StageOp.rebind rSt0 (tsSwapUW mt.k)]
        let ep := tsEmitFoldedBivarPure mt.lHalf ops2 len0 (len0 + 1) false false false true
        have hR1Len : (stR (r + 1)).1.length ≤ mt.J := hStRLe (r + 1) hrLt
        have hLen2 : len0 + 3 + mt.lHalf + mt.cfgBits * (3 + mt.lHalf) ≤ mt.J := by
          have h0l : len0 = (tsOpsAfterGates mt.k).length +
              r * (3 + mt.lHalf + mt.cfgBits * (3 + mt.lHalf)) := by
            dsimp only [len0, ops0, stR]; rw [hfx.hlH, hfx.hcfg, (tsReachIn_inv mt.k r).2.1]
          have hr' : (stR (r + 1)).1.length =
              len0 + (3 + mt.lHalf + mt.cfgBits * (3 + mt.lHalf)) := by
            have h1l : (stR (r + 1)).1.length = (tsOpsAfterGates mt.k).length +
                (r + 1) * (3 + mt.lHalf + mt.cfgBits * (3 + mt.lHalf)) := by
              dsimp only [stR]; rw [hfx.hlH, hfx.hcfg, (tsReachIn_inv mt.k (r + 1)).2.1]
            rw [h1l, h0l, Nat.add_one_mul r]; omega
          omega
        have hBdM : ∀ {s : MiniState} {d : ℕ}, s.mem.length ≤ s0.mem.length + d →
            d ≤ ΔR (r + 1) → s.mem.length + mt.lHalf * 210 + 1000 ≤ cfg.maxMem :=
          fun {s d} hsl hd => by
          have h1 : ΔR (r + 1) ≤ ΔR (mt.k + 1) := by
            dsimp only [ΔR]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hrLt) _
          have hLH4 : mt.lHalf * 210 ≤ 4830 * (mt.k + 2) ^ 4 := by
            linarith only [hLHLe, hPow.2.1]
          dsimp only [ΔR] at h1 hd; linarith only [h1, hd, hsl, hMax, hRoundM, hP2_16, hLH4]
        have hStep1 : mt.lHalf * 210 + 920 ≤ roundStepM := by
          dsimp only [roundStepM]; rw [Nat.add_one_mul mt.cfgBits]; omega
        have hBdR : ∀ {s : MiniState} {k0}, k0 ≤ 920 →
            s.mem.length ≤ s0.mem.length + (ΔR r + k0) → s.mem.length + 1000 ≤ cfg.maxMem :=
          fun {s k0} hk hsl => by
            have := hBdM hsl (by dsimp only [ΔR]; rw [Nat.add_one_mul r]; omega); omega
        have hRT0 : MiniStateOk lib (tsSet tsRT0 (.var tsRCur)) cfg dataBits witBits
            (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt ops0 len0 rSt0
              (ΔR r + 18) (fun env => env tsRIdx = r ∧ env tsRT5 = mt.k + 1 ∧ True))
            (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt ops0 len0 rSt0
              (ΔR r + 36) (fun env => env tsRIdx = r ∧ env tsRT5 = mt.k + 1 ∧ env tsRT0 = len0))
            10 :=
          tsState_setReg (by decide) hfpS0 (fun env s _ _ hc _ _ hsm _ _ hex => by
            have := hBdR (by omega) hsm
            have hmc : (MiniExpr.var tsRCur : MiniExpr 24).memCost = 8 := rfl
            refine ⟨by omega, by decide, trivial,
              ⟨(Function.update_of_ne (by decide) _ _).trans hex.1,
               (Function.update_of_ne (by decide) _ _).trans hex.2.1,
               (Function.update_self _ _ _).trans hc⟩,
              Function.update_of_ne (by decide) _ _, Function.update_of_ne (by decide) _ _⟩)
            (by have : (MiniExpr.var tsRCur : MiniExpr 24).memCost = 8 := rfl; omega)
        have hApVW : MiniStateOk lib
            (tsAppendOpProg (.const 4) (.var tsRSt) (.var tsRSVW) (.var tsRB))
            cfg dataBits witBits
            (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt ops0 len0 rSt0
              (ΔR r + 36) (fun env => env tsRIdx = r ∧ env tsRT5 = mt.k + 1 ∧ env tsRT0 = len0))
            (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt ops1 (len0 + 1) rSt0
              (ΔR r + 196) (fun env => env tsRIdx = r ∧ env tsRT5 = mt.k + 1 ∧ env tsRT0 = len0))
            116 :=
          tsState_appendOp (op := .rebind rSt0 (tsSwapVW mt.k)) rfl rfl rfl rfl
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) hfpS0 (fun env s hfx' hrg _ hrs _ hsm houtW hasv _ hex => by
              have := hBdM hsm (by dsimp only [ΔR]; rw [Nat.add_one_mul r]; omega)
              have eSt : (Function.update env tsRT4 (mt.opsPtr + 4 * len0)) tsRSt = rSt0 :=
                (Function.update_of_ne (by decide) _ _).trans hrs
              have eVW : (Function.update env tsRT4 (mt.opsPtr + 4 * len0)) tsRSVW =
                  mt.swapVWPtr := (Function.update_of_ne (by decide) _ _).trans hrg.hsvw
              have eB : (Function.update env tsRT4 (mt.opsPtr + 4 * len0)) tsRB = mt.b :=
                (Function.update_of_ne (by decide) _ _).trans hrg.hb
              refine ⟨by omega, by omega, h4W, trivial, trivial, trivial,
                ⟨(Function.update_of_ne (by decide) _ _).trans
                  ((Function.update_of_ne (by decide) _ _).trans hex.1),
                 (Function.update_of_ne (by decide) _ _).trans
                  ((Function.update_of_ne (by decide) _ _).trans hex.2.1),
                 (Function.update_of_ne (by decide) _ _).trans
                  ((Function.update_of_ne (by decide) _ _).trans hex.2.2)⟩,
                fun mem' hml hne g0 g1 g2 g3 hasv' _ => ?_⟩
              dsimp only [MiniExpr.eval] at g1 g2 g3; rw [eSt] at g1; rw [eVW] at g2; rw [eB] at g3
              have hswLen : (tsSwapVW mt.k).length = mt.b := (tsSwapVW_len mt.k).trans hfx'.hb.symm
              refine ⟨t5OpMemOk_rebind hml (by have := hfx'.hOrd3; omega) hne
                  (by have := hfx'.hOrd3; omega)
                  (by have := hfx'.hOrd1; have := hfx'.hOrd2; have := hfx'.hOrd3; omega)
                  (by rw [hswLen]; have := hfx'.hOrd1; have := hfx'.hOrd2
                      have := hfx'.hOrd3; omega)
                  hasv' g0 g1 g2 (by rw [g3, hswLen]), fun _ _ h => by
                    injection h with _ hmp; rw [← hmp, g2]
                    exact ⟨hS0Le, by rw [hswLen]; have := hfx'.hOrd1; have := hfx'.hOrd2; omega⟩⟩)
        have hRT1 : MiniStateOk lib (tsSet tsRT1 (.var tsRCur)) cfg dataBits witBits
            (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt ops1 (len0 + 1) rSt0
              (ΔR r + 196) (fun env => env tsRIdx = r ∧ env tsRT5 = mt.k + 1 ∧ env tsRT0 = len0))
            (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt ops1 (len0 + 1) rSt0
              (ΔR r + 214) (fun env => env tsRIdx = r ∧ env tsRT5 = mt.k + 1 ∧
                env tsRT0 = len0 ∧ env tsRT1 = len0 + 1)) 10 :=
          tsState_setReg (by decide) hfpS0 (fun env s _ _ hc _ _ hsm _ _ hex => by
            have := hBdR (by omega) hsm
            have hmc : (MiniExpr.var tsRCur : MiniExpr 24).memCost = 8 := rfl
            refine ⟨by omega, by decide, trivial,
              ⟨(Function.update_of_ne (by decide) _ _).trans hex.1,
               (Function.update_of_ne (by decide) _ _).trans hex.2.1,
               (Function.update_of_ne (by decide) _ _).trans hex.2.2,
               (Function.update_self _ _ _).trans hc⟩,
              Function.update_of_ne (by decide) _ _, Function.update_of_ne (by decide) _ _⟩)
            (by have : (MiniExpr.var tsRCur : MiniExpr 24).memCost = 8 := rfl; omega)
        have hApUW : MiniStateOk lib
            (tsAppendOpProg (.const 4) (.var tsRSt) (.var tsRSUW) (.var tsRB))
            cfg dataBits witBits
            (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt ops1 (len0 + 1) rSt0
              (ΔR r + 214) (fun env => env tsRIdx = r ∧ env tsRT5 = mt.k + 1 ∧
                env tsRT0 = len0 ∧ env tsRT1 = len0 + 1))
            (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt ops2 (len0 + 2) rSt0
              (ΔR r + 374) (fun env => env tsRIdx = r ∧ env tsRT5 = mt.k + 1 ∧
                env tsRT0 = len0 ∧ env tsRT1 = len0 + 1)) 116 :=
          tsState_appendOp (op := .rebind rSt0 (tsSwapUW mt.k)) rfl rfl rfl rfl
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) hfpS0 (fun env s hfx' hrg _ hrs _ hsm houtW _ hasu hex => by
              have := hBdM hsm (by dsimp only [ΔR]; rw [Nat.add_one_mul r]; omega)
              have eSt : (Function.update env tsRT4 (mt.opsPtr + 4 * (len0 + 1))) tsRSt = rSt0 :=
                (Function.update_of_ne (by decide) _ _).trans hrs
              have eUW : (Function.update env tsRT4 (mt.opsPtr + 4 * (len0 + 1))) tsRSUW =
                  mt.swapUWPtr := (Function.update_of_ne (by decide) _ _).trans hrg.hsuw
              have eB : (Function.update env tsRT4 (mt.opsPtr + 4 * (len0 + 1))) tsRB = mt.b :=
                (Function.update_of_ne (by decide) _ _).trans hrg.hb
              refine ⟨by omega, by omega, h4W, trivial, trivial, trivial,
                ⟨(Function.update_of_ne (by decide) _ _).trans
                  ((Function.update_of_ne (by decide) _ _).trans hex.1),
                 (Function.update_of_ne (by decide) _ _).trans
                  ((Function.update_of_ne (by decide) _ _).trans hex.2.1),
                 (Function.update_of_ne (by decide) _ _).trans
                  ((Function.update_of_ne (by decide) _ _).trans hex.2.2.1),
                 (Function.update_of_ne (by decide) _ _).trans
                  ((Function.update_of_ne (by decide) _ _).trans hex.2.2.2)⟩,
                fun mem' hml hne g0 g1 g2 g3 _ hasu' => ?_⟩
              dsimp only [MiniExpr.eval] at g1 g2 g3; rw [eSt] at g1; rw [eUW] at g2; rw [eB] at g3
              have hswLen : (tsSwapUW mt.k).length = mt.b := (tsSwapUW_len mt.k).trans hfx'.hb.symm
              refine ⟨t5OpMemOk_rebind hml (by have := hfx'.hOrd3; omega) hne
                  (by have := hfx'.hOrd3; omega)
                  (by have := hfx'.hOrd2; have := hfx'.hOrd3; omega)
                  (by rw [hswLen]; have := hfx'.hOrd2; have := hfx'.hOrd3; omega)
                  hasu' g0 g1 g2 (by rw [g3, hswLen]), fun _ _ h => by
                    injection h with _ hmp; rw [← hmp, g2]
                    exact ⟨le_trans hS0Le (by have := hfx'.hOrd1; omega),
                      by rw [hswLen]; exact hfx'.hOrd2⟩⟩)
        have hEmit1 : MiniStateOk lib
            (tsCall tsEmitOff tsRCur
              [.var tsROps, .var tsRCur, .var tsRLH, .var tsRT0, .var tsRT1, .const 8])
            cfg dataBits witBits
            (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt ops2 (len0 + 2) rSt0
              (ΔR r + 374) (fun env => env tsRIdx = r ∧ env tsRT5 = mt.k + 1 ∧
                env tsRT0 = len0 ∧ env tsRT1 = len0 + 1))
            (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
              ep.1 (len0 + 3 + mt.lHalf) rSt0 (ΔR r + 374 + mt.lHalf * 210 + 420)
              (fun env => env tsRIdx = r ∧ env tsRT5 = mt.k + 1))
            (mt.lHalf * 160 + 400) := by
          have hEp : ops2 ++ tsEmitSuffix mt.lHalf (len0 + 2) len0 (len0 + 1)
              false false false true = ep.1 := by
            dsimp only [ep, ops2, ops1]
            rw [tsEmitFoldedBivarPure_eq]; simp [len0]
          rw [← hEp, ← show len0 + 2 + 1 + mt.lHalf = len0 + 3 + mt.lHalf by omega]
          intro c_
          exact tsState_callEmit hEmit (e1 := .var tsRT0) (e2 := .var tsRT1)
            (eMask := .const 8) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) hfpS0 (fun env s hfx' _ _ _ _ hsm houtW hex => by
              have := hBdM hsm (by dsimp only [ΔR]; rw [Nat.add_one_mul r]; omega)
              refine ⟨by omega, by omega, trivial, trivial, ts_lt_powW (by decide),
                hex.2.2.1, hex.2.2.2, rfl,
                by have := hfx'.hOrd3; omega, by have := hfx'.hOrd3; omega,
                (Function.update_of_ne (by decide) _ _).trans hex.1,
                (Function.update_of_ne (by decide) _ _).trans hex.2.1⟩)
        let stIn := fun c => (List.range c).foldl
          (tsProjPairStep mt.lHalf (2 * mt.k + 2 * mt.cfgBits)) ep
        have hStInEq : ∀ c, c ≤ mt.cfgBits →
            (stIn c).1.length = len0 + 3 + mt.lHalf + c * (3 + mt.lHalf) := fun c hc => by
          have h0 := (tsReachIn_inv mt.k r).2.2 c (by rw [← hfx.hcfg]; exact hc)
          dsimp only [stIn, ep, ops2, ops1, ops0, rSt0, len0, stR]
          simp only [List.append_assoc, List.singleton_append]
          rw [hfx.hlH, hfx.hcfg]; have := h0.2; omega
        have hEp2 : ep.2 = len0 + 2 + mt.lHalf := by
          dsimp only [ep, ops2, ops1]; rw [tsEmitFoldedBivarPure_eq]
          simp only [List.length_append, List.length_singleton, len0]
        have hSetSt1 : MiniStateOk lib (tsSet tsRSt (.bin .sub (.var tsRCur) (.const 1)))
            cfg dataBits witBits
            (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
              ep.1 (len0 + 3 + mt.lHalf) rSt0 (ΔR r + 374 + mt.lHalf * 210 + 420)
              (fun env => env tsRIdx = r ∧ env tsRT5 = mt.k + 1))
            (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
              (stIn 0).1 (stIn 0).1.length (stIn 0).2 (ΔR r + 396 + mt.lHalf * 210 + 420)
              (fun env => env tsRIdx = r ∧ env tsRT5 = mt.k + 1)) 12 := by
          have : (stIn 0).1.length = len0 + 3 + mt.lHalf := by
            simp [stIn, ep, tsEmitFoldedBivarPure_eq, tsEmitSuffix_length, ops2, ops1, len0]; omega
          rw [this, show (stIn 0).1 = ep.1 from rfl]
          intro c_; exact tsState_setCurOrSt (r := tsRSt)
            (e := .bin .sub (.var tsRCur) (.const 1)) (by decide) hfpS0
            (fun env s _ _ hc _ _ hsm _ hex => by
            have hmc : (MiniExpr.bin .sub (.var tsRCur) (.const 1) : MiniExpr 24).memCost =
              12 := rfl
            have := hBdM hsm (by dsimp only [ΔR]; rw [Nat.add_one_mul r]; omega)
            refine ⟨by omega, by decide, ⟨by simp [isMiniBinOp], trivial, h1W, trivial⟩,
              (Function.update_of_ne (by decide) _ _).trans hc,
              by dsimp only [MiniExpr.eval, miniBinEval, stIn, List.range_zero, List.foldl_nil]
                 rw [Function.update_self, hc, hEp2]; omega,
              ⟨(Function.update_of_ne (by decide) _ _).trans hex.1,
               (Function.update_of_ne (by decide) _ _).trans hex.2⟩⟩)
            (by omega)
            (by dsimp only [stIn, List.range_zero, List.foldl_nil, ep]
                rw [tsEmitFoldedBivarPure_eq]
                simp [tsEmitSuffix_length, ops2, ops1, len0]; omega)
            (by have : (MiniExpr.bin .sub (.var tsRCur) (.const 1) : MiniExpr 24).memCost =
              12 := rfl; omega)
        let ΔIn := fun c => ΔR r + mt.lHalf * 210 + 830 + c * (mt.lHalf * 210 + 890)
        have hSetSub0 : MiniStateOk lib (tsSet tsRSub (.const 0)) cfg dataBits witBits
            (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
              (stIn 0).1 (stIn 0).1.length (stIn 0).2 (ΔR r + 396 + mt.lHalf * 210 + 420)
              (fun env => env tsRIdx = r ∧ env tsRT5 = mt.k + 1))
            (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
              (stIn 0).1 (stIn 0).1.length (stIn 0).2 (ΔIn 0)
              (fun env => env tsRSub = 0 ∧ env tsRIdx = r ∧ env tsRT5 = mt.k + 1)) 10 :=
          tsState_setReg (by decide) hfpS0 (fun env s _ _ _ _ _ hsm _ _ hex => by
            have := hBdM hsm (by dsimp only [ΔR]; rw [Nat.add_one_mul r]; omega)
            have hmc : (MiniExpr.const 0 : MiniExpr 24).memCost = 2 := rfl
            refine ⟨by omega, by decide, h0W,
              ⟨Function.update_self _ _ _,
               (Function.update_of_ne (by decide) _ _).trans hex.1,
               (Function.update_of_ne (by decide) _ _).trans hex.2⟩,
              Function.update_of_ne (by decide) _ _, Function.update_of_ne (by decide) _ _⟩)
            (by dsimp only [ΔIn]; have : (MiniExpr.const 0 : MiniExpr 24).memCost = 2 := rfl; omega)
        have hInner : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
          tsP2_inner_execOk (OuterMut := OuterMut) (vs := vs) (cs := cs) (origLen := origLen)
            (r := r) (len0 := len0) (Δ0 := ΔR r + mt.lHalf * 210 + 830)
            (ep := ep) hEmit hfpS0 hfx
            (fun c hc => by
              have h0 := (tsReachIn_inv mt.k r).2.2 c (by rw [← hfx.hcfg]; exact hc)
              dsimp only [ep, ops2, ops1, ops0, rSt0, len0, stR]
              simp only [List.append_assoc, List.singleton_append]
              rw [hfx.hlH, hfx.hcfg]; exact ⟨h0.1, by have := h0.2; omega⟩)
            hLen2
            (by
              have h1 : ΔR r + mt.lHalf * 210 + 830 + mt.cfgBits * (mt.lHalf * 210 + 890) + 36 ≤
                  ΔR (r + 1) := by
                dsimp only [ΔR]; rw [Nat.add_one_mul r]; dsimp only [roundStepM]
                rw [Nat.add_one_mul mt.cfgBits]
                have := Nat.mul_le_mul_left mt.cfgBits
                  (Nat.add_le_add_left (by decide : 890 ≤ 920) (mt.lHalf * 210)); omega
              have h2 : ΔR (r + 1) ≤ ΔR (mt.k + 1) := by
                dsimp only [ΔR]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hrLt) _
              dsimp only [ΔR] at h1 h2 ⊢; linarith only [h1, h2, hMax, hRoundM, hP2_16])
            (fun {c s d} hcLt hsl hd => by
              have h1 : ΔR r + mt.lHalf * 210 + 830 + (c + 1) * (mt.lHalf * 210 + 890) ≤
                  ΔR (r + 1) := by
                dsimp only [ΔR, roundStepM]
                have hm := Nat.mul_le_mul_right (mt.lHalf * 210 + 890) hcLt
                rw [Nat.add_one_mul r, Nat.add_one_mul mt.cfgBits]
                have := Nat.mul_le_mul_left mt.cfgBits
                  (Nat.add_le_add_left (by decide : 890 ≤ 920) (mt.lHalf * 210))
                linarith only [hm, this]
              exact hBdM hsl (le_trans hd h1))
        have hIncR : MiniStateOk lib (tsSet tsRIdx (.bin .add (.var tsRIdx) (.const 1)))
            cfg dataBits witBits
            (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
              (stIn mt.cfgBits).1 (stIn mt.cfgBits).1.length (stIn mt.cfgBits).2
              (ΔIn mt.cfgBits + 18) (fun env => env tsRIdx = r ∧ env tsRT5 = mt.k + 1))
            (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
              (stR (r + 1)).1 (stR (r + 1)).1.length (stR (r + 1)).2 (ΔR (r + 1))
              (fun env => env tsRIdx = r + 1 ∧ env tsRT5 = mt.k + 1 ∧ True)) 12 := by
          have hStREq : stIn mt.cfgBits = stR (r + 1) := by
            change _ = (List.range (r + 1)).foldl _ _
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            change _ = tsReachStep mt.k mt.lHalf mt.cfgBits (stR r)
            dsimp only [stIn, tsReachStep, ep, ops2, ops1, ops0, rSt0, len0]
            simp only [List.length_append, List.length_singleton]
          rw [hStREq]; intro c_
          exact tsState_setReg (r := tsRIdx) (e := .bin .add (.var tsRIdx) (.const 1))
            (by decide) hfpS0 (fun env s hfx' _ _ _ _ hsm _ _ hex => by
            have hmc : (MiniExpr.bin .add (.var tsRIdx) (.const 1) : MiniExpr 24).memCost =
              12 := rfl
            have := hBdM hsm (by
              dsimp only [ΔIn, ΔR]; rw [Nat.add_one_mul r]; dsimp only [roundStepM]
              rw [Nat.add_one_mul mt.cfgBits]
              have := Nat.mul_le_mul_left mt.cfgBits
                (Nat.add_le_add_left (by decide : 890 ≤ 920) (mt.lHalf * 210))
              linarith only [this])
            refine ⟨by omega, by decide, ⟨by simp [isMiniBinOp], trivial, h1W,
              by
                        dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
                        rw [hex.1]; have := hfx'.hW; omega⟩,
              ⟨by dsimp only [MiniExpr.eval, miniBinEval]; rw [Function.update_self, hex.1],
               (Function.update_of_ne (by decide) _ _).trans hex.2, trivial⟩,
              Function.update_of_ne (by decide) _ _, Function.update_of_ne (by decide) _ _⟩)
            (by dsimp only [ΔIn, ΔR, roundStepM]
                have hmc : (MiniExpr.bin .add (.var tsRIdx) (.const 1) : MiniExpr 24).memCost =
                  12 := rfl; rw [Nat.add_one_mul r, Nat.add_one_mul mt.cfgBits]
                have := Nat.mul_le_mul_left mt.cfgBits
                  (Nat.add_le_add_left (by decide : 890 ≤ 920) (mt.lHalf * 210))
                linarith only [hmc, this])
        have hInner' : MiniStateOk lib (tsSet tsRSub (.const 0)) cfg dataBits witBits
            (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
              (stIn 0).1 (stIn 0).1.length (stIn 0).2 (ΔR r + 396 + mt.lHalf * 210 + 420)
              (fun env => env tsRIdx = r ∧ env tsRT5 = mt.k + 1))
            (TSState cfg OuterMut dataBits witBits fp s0 vs cs origLen mt
              (stIn 0).1 (stIn 0).1.length (stIn 0).2 (ΔIn 0)
              (fun env => env tsRSub = 0 ∧ env tsRCfg = mt.cfgBits ∧
                env tsRIdx = r ∧ env tsRT5 = mt.k + 1)) 10 :=
          miniStateOk_mono (fun _ h => h)
            (fun s hs => by
              rcases hs with ⟨hfx', env, hrg, hcur, hrst, hmf, ho1, hs1, houtL, hao, hasv, hasu,
                hgm, hopsM, hreb, hlen, hcle, hex⟩
              exact ⟨hfx', env, hrg, hcur, hrst, hmf, ho1, hs1, houtL, hao, hasv, hasu,
                hgm, hopsM, hreb, hlen, hcle, ⟨hex.1, hrg.hcfg, hex.2⟩⟩)
            le_rfl hSetSub0
        intro c_; exact miniStateOk_mono (fun _ h => h) (fun _ h => h) (by
          dsimp only [roundStepT]; rw [Nat.add_one_mul (mt.cfgBits + 1)]
          have := Nat.mul_le_mul_left (mt.cfgBits + 1)
            (Nat.add_le_add_left (by decide : 712 ≤ 720) (mt.lHalf * 160))
          linarith only [this])
          (miniStateOk_seq hRT0 (miniStateOk_seq hApVW (miniStateOk_seq hRT1 (miniStateOk_seq hApUW
            (miniStateOk_seq hEmit1 (miniStateOk_seq hSetSt1
              (miniStateOk_seq (miniStateOk_seq hInner' hInner) hIncR))))))))
  have hBodyEq : tsP2Body tsEmitOff =
      seqMini (tsSet tsRIdx (.const 0))
        (seqMini (tsSet tsRT5 (.bin .add (.var tsRK) (.const 1)))
          (whileMini ((MiniExpr.bin .lt (.var tsRIdx) (.var tsRT5) : MiniExpr 24).compile 0)
            (tsSeqs [
              tsSet tsRT0 (.var tsRCur),
              tsAppendOpProg (.const 4) (.var tsRSt) (.var tsRSVW) (.var tsRB),
              tsSet tsRT1 (.var tsRCur),
              tsAppendOpProg (.const 4) (.var tsRSt) (.var tsRSUW) (.var tsRB),
              tsCall tsEmitOff tsRCur
                [.var tsROps, .var tsRCur, .var tsRLH, .var tsRT0, .var tsRT1, .const 8],
              tsSet tsRSt (.bin .sub (.var tsRCur) (.const 1)),
              tsSeqs [tsSet tsRSub (.const 0),
                whileMini ((MiniExpr.bin .lt (.var tsRSub) (.var tsRCfg) :
                    MiniExpr 24).compile 0)
                  (tsSeqs [tsSet tsRT2 (.bin .add (.bin .add (.bin .mul (.const 2) (.var tsRK))
                    (.bin .mul (.const 2) (.var tsRCfg))) (.var tsRSub)),
                    tsSet tsRT0 (.var tsRCur),
                    tsAppendOpProg (.const 5) (.var tsRSt) (.var tsRT2) (.const 0),
                    tsSet tsRT1 (.var tsRCur),
                    tsAppendOpProg (.const 5) (.var tsRSt) (.var tsRT2) (.const 1),
                    tsCall tsEmitOff tsRCur [.var tsROps, .var tsRCur, .var tsRLH,
                      .var tsRT0, .var tsRT1, .const 14],
                    tsSet tsRSt (.bin .sub (.var tsRCur) (.const 1)),
                    tsSet tsRSub (.bin .add (.var tsRSub) (.const 1))])],
              tsSet tsRIdx (.bin .add (.var tsRIdx) (.const 1))]))) := rfl
  have hFinal : stR (mt.k + 1) = tsOpsAfterReach mt.k := by
    dsimp only [stR, tsOpsAfterReach]; rw [← hfx.hlH, ← hfx.hcfg]
  rw [hBodyEq] at hrel hlen hcont
  refine miniStateOk_mono (fun _ h => h)
    (fun s hs => by
      rw [hFinal] at hs
      exact tsState_mono_delta (by dsimp only [ΔR]; omega) hs)
    (by omega)
    (miniStateOk_seq hInit0 (miniStateOk_seq
      (miniStateOk_mono (fun _ h => h) (fun s ⟨hfx', env, hrg, hcur, hrst, hmf, ho1, hs1,
        houtL, hao, hasv, hasu, hgm, hopsM, hreb, hlen, hcle, hex⟩ =>
        ⟨hfx', env, hrg, hcur, hrst, hmf, ho1, hs1, houtL, hao, hasv, hasu,
          hgm, hopsM, hreb, hlen, hcle, ⟨hex.1, hex.2, trivial⟩⟩) le_rfl hInit1)
      hOuter)) hext hc hrel hlen hpc hs0 hcont
attribute [local irreducible] buildQStepCircuit t5Schedule tsOpsFinal in
private theorem tsP3_ret_post {cfg : MiniCfg} {OuterMut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {orig s0 s s' : MiniState} {vs cs : List ℕ}
    {mt : TSMeta} {ops : List T5StageOp} {rSt0 ΔX : ℕ}
    (hfrOrig : MemFrame cfg.M (fun _ => False) orig s0)
    (hOpsEq : t5Schedule mt.k = ops) (hTotLen : ops.length = mt.J)
    (hs : TSState cfg OuterMut dataBits witBits fp s0 vs cs orig.mem.length mt
      ops ops.length rSt0 ΔX (fun _ => True) s)
    (hfrSelf : MemFrame cfg.M (fun _ => False) s s') :
    T5SchedulePost cfg orig.mem [mt.k] s'.mem
      [(MiniExpr.var tsROut : MiniExpr 24).eval cfg witBits s.mem (readEnv fp 24 s)] := by
  rcases hs with ⟨hfx', env, hrg, _, _, hmf, ho1, _, _, hao, _, _, _, hopsM, hreb, _, _, _⟩
  rw [miniFrameOk_readEnv_eq hmf.1]
  change T5SchedulePost cfg orig.mem [mt.k] s'.mem [env tsROut]
  rw [hrg.hout]
  have hArrS' : ArrOk cfg s'.mem mt.outPtr [ops.length, mt.opsPtr] :=
    arrOk_frameFalse hfrSelf (by rw [hTotLen]; exact hao)
  have hOpsS' := t5OpsMemOk_frameDisj (Mut := fun _ => False) hfrSelf hreb (fun _ _ h => h)
    hopsM
  have hOpsLe : orig.mem.length ≤ mt.opsPtr :=
    le_trans ho1 (le_trans (le_trans (Nat.le_add_right _ _) hfx'.hOrd1)
      (le_trans (Nat.le_add_right _ _) hfx'.hOrd2))
  have hOutLe : orig.mem.length ≤ mt.outPtr :=
    le_trans hOpsLe (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) hfx'.hOrd3))
  refine ⟨mt.k, mt.outPtr, mt.opsPtr, rfl, rfl, hOutLe, hOpsLe, ?_⟩
  rw [hOpsEq]
  exact ⟨hArrS', hOpsS'.1, fun j hj jP mI heq => le_trans hfrOrig.1 (hOpsS'.2 j hj jP mI heq).1⟩
private theorem tsP3_ret_execOk {lib : List MiniInstr} {cfg : MiniCfg} {OuterMut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {orig s0 : MiniState} {vs cs : List ℕ}
    {mt : TSMeta} {ops : List T5StageOp} {rSt0 ΔX ΔOut : ℕ}
    (hMutB : ∀ a, OuterMut a → cfg.minAddr ≤ a ∧ a < fp)
    (hfrOrig : MemFrame cfg.M (fun _ => False) orig s0)
    (hOpsEq : t5Schedule mt.k = ops) (hTotLen : ops.length = mt.J)
    (hMaxX : s0.mem.length + ΔX + 20 ≤ cfg.maxMem) (hOutX : ΔX + 12 ≤ ΔOut) :
    MiniStateOk lib (seqMini ((MiniExpr.var tsROut : MiniExpr 24).compile 0) freeFrameProg)
      cfg dataBits witBits
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs orig.mem.length mt
        ops ops.length rSt0 ΔX (fun _ => True))
      (fun s' => ∃ res, MiniMachineOk cfg OuterMut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 24) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + ΔOut ∧
        T5SchedulePost cfg orig.mem [mt.k] s'.mem res) 6 := by
  intro c_
  exact miniStateOk_mono (c' := 6) (fun _ h => h) (fun s' ⟨res, hok, hfr, hml, hpost⟩ => by
    have hmc : (MiniExpr.var tsROut : MiniExpr 24).memCost = 8 := rfl
    exact ⟨res, hok,
      ⟨hfr.1, fun a ha hna hne => hfr.2 a ha (fun h => hna (Or.elim h False.elim id)) hne⟩,
      by omega, hpost⟩)
    (show (MiniExpr.var tsROut : MiniExpr 24).timeCost + 2 ≤ 6 by decide)
    (mutStateOk_returnExpr_shrink (lib := lib) (cfg := cfg) (Mut := TSMut OuterMut mt)
      (OrigMut := fun _ => False) (OuterMut := OuterMut) (dataBits := dataBits)
      (witBits := witBits) (fp := fp) (K := 24) (s0 := s0) (vs := vs) (cs := cs)
      (e := (.var tsROut : MiniExpr 24))
      (P := TSState cfg OuterMut dataBits witBits fp s0 vs cs orig.mem.length mt
        ops ops.length rSt0 ΔX (fun _ => True))
      (envOf := readEnv fp 24) (Δ := ΔX)
      (PostMem := fun _ a m' r' => T5SchedulePost cfg orig.mem a m' r') (args := [mt.k])
      (fun _ h => Or.inl h) hMutB
      (fun s ⟨_, env, _, _, _, hmf, _⟩ => by
        rw [miniFrameOk_readEnv_eq hmf.1]
        have hmc : (MiniExpr.var tsROut : MiniExpr 24).memCost = 8 := rfl
        have := hmf.2.2; exact ⟨hmf, trivial, by omega⟩)
      (fun _ _ hs _ hfrSelf _ => tsP3_ret_post hfrOrig hOpsEq hTotLen hs hfrSelf))
attribute [local irreducible] buildQStepCircuit in
private theorem tsP3_xret_execOk {lib : List MiniInstr} {cfg : MiniCfg} {OuterMut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {orig s0 : MiniState} {vs cs : List ℕ}
    {mt : TSMeta} {Δ2 ΔV : ℕ}
    (hfpS0 : fp + 24 ≤ s0.mem.length)
    (hMutB : ∀ a, OuterMut a → cfg.minAddr ≤ a ∧ a < fp)
    (hfrOrig : MemFrame cfg.M (fun _ => False) orig s0)
    (hMax : s0.mem.length + Δ2 + 100000 * (mt.k + 2) ^ 4 ≤ cfg.maxMem)
    (hfx : TSFixed cfg mt) (_hTotLen : (t5Schedule mt.k).length = mt.J)
    (hFinalLen : (tsOpsFinal mt.k).length = (tsOpsAfterV mt.k).length + mt.k)
    (hFLJ : (tsOpsFinal mt.k).length = mt.J)
    (hΔV : Δ2 ≤ ΔV ∧ ΔV + 12 + mt.k * 200 + 36 ≤ Δ2 + 49000 * (mt.k + 2) ^ 4) :
    MiniStateOk lib
      (seqMini (tsSet tsRIdx (.const 0))
        (seqMini (whileMini ((MiniExpr.bin .lt (.var tsRIdx) (.var tsRK) : MiniExpr 24).compile 0)
          (tsSeqs [
            tsAppendOpProg (.const 6) (.bin .sub (.var tsRCur) (.const 1))
              (.bin .add (.var tsRK) (.var tsRIdx)) (.const 0),
            tsSet tsRIdx (.bin .add (.var tsRIdx) (.const 1))]))
          (seqMini ((MiniExpr.var tsROut : MiniExpr 24).compile 0) freeFrameProg)))
      cfg dataBits witBits
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs orig.mem.length mt
        (tsOpsAfterV mt.k) (tsOpsAfterV mt.k).length (tsOpsAfterReach mt.k).2 ΔV (fun _ => True))
      (fun s' => ∃ res, MiniMachineOk cfg OuterMut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 24) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + (Δ2 + 50000 * (mt.k + 2) ^ 4) ∧
        T5SchedulePost cfg orig.mem [mt.k] s'.mem res)
      (10 + ((mt.k + 1) * 140 + 6)) := by
  have h1W : 1 < 2 ^ cfg.W := ts_lt_powW (by decide)
  have h6W : 6 < 2 ^ cfg.W := ts_lt_powW (by decide)
  have h0W : 0 < 2 ^ cfg.W := ts_lt_powW (by decide)
  have hJLe : mt.J ≤ 100000 * (mt.k + 2) ^ 4 := tsFixed_J_le hfx
  have hP3_16 := ts_pow4_ge16 mt.k
  have hBdM : ∀ {s : MiniState} {d : ℕ}, s.mem.length ≤ s0.mem.length + d →
      d ≤ Δ2 + 49000 * (mt.k + 2) ^ 4 → s.mem.length + 1000 ≤ cfg.maxMem := fun {s d} _ _ => by
    omega
  let rSt0 := (tsOpsAfterReach mt.k).2
  let opsXAt := fun j => (List.range j).foldl
    (fun ops i => ops ++ [T5StageOp.xorElim (ops.length - 1) (mt.k + i)]) (tsOpsAfterV mt.k)
  have hOpsXLen : ∀ j, (opsXAt j).length = (tsOpsAfterV mt.k).length + j := fun j => by
    induction j with
    | zero => simp [opsXAt]
    | succ j ih => simp only [opsXAt, List.range_succ, List.foldl_append, List.foldl_cons,
        List.foldl_nil, List.length_append, List.length_singleton] at ih ⊢; omega
  have hSXIdx : MiniStateOk lib (tsSet tsRIdx (.const 0)) cfg dataBits witBits
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs orig.mem.length mt
        (tsOpsAfterV mt.k) (tsOpsAfterV mt.k).length rSt0 ΔV (fun _ => True))
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs orig.mem.length mt
        (opsXAt 0) (opsXAt 0).length rSt0 (ΔV + 12)
        (fun env => env tsRIdx = 0 ∧ env tsRK = mt.k ∧ True)) 10 := by
    have : opsXAt 0 = tsOpsAfterV mt.k := by simp [opsXAt]
    rw [this]; intro c_
    exact tsState_setReg (r := tsRIdx) (e := .const 0) (by decide) hfpS0
      (fun env s _ hrg _ _ _ hsm _ _ _ => by
      have : ΔV - Δ2 ≤ 49000 * (mt.k + 2) ^ 4 := by omega
      have := hBdM hsm (by omega)
      have hmc : (MiniExpr.const 0 : MiniExpr 24).memCost = 2 := rfl
      refine ⟨by omega, by decide, h0W,
        ⟨Function.update_self _ _ _, (Function.update_of_ne (by decide) _ _).trans hrg.hk,
         trivial⟩,
        Function.update_of_ne (by decide) _ _, Function.update_of_ne (by decide) _ _⟩)
      (by have : (MiniExpr.const 0 : MiniExpr 24).memCost = 2 := rfl; omega)
  have hLpX : MiniStateOk lib
      (whileMini ((MiniExpr.bin .lt (.var tsRIdx) (.var tsRK) : MiniExpr 24).compile 0)
        (tsSeqs [
          tsAppendOpProg (.const 6) (.bin .sub (.var tsRCur) (.const 1))
            (.bin .add (.var tsRK) (.var tsRIdx)) (.const 0),
          tsSet tsRIdx (.bin .add (.var tsRIdx) (.const 1))]))
      cfg dataBits witBits
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs orig.mem.length mt
        (opsXAt 0) (opsXAt 0).length rSt0 (ΔV + 12)
        (fun env => env tsRIdx = 0 ∧ env tsRK = mt.k ∧ True))
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs orig.mem.length mt
        (tsOpsFinal mt.k) (tsOpsFinal mt.k).length rSt0 (ΔV + 12 + mt.k * 200 + 18)
        (fun _ => True))
      ((mt.k + 1) * 140) := by
    have hXEq : opsXAt mt.k = tsOpsFinal mt.k := rfl
    have hXLenEq : (opsXAt mt.k).length = (tsOpsFinal mt.k).length := rfl
    rw [← hXEq]; intro c_
    refine miniStateOk_mono (fun _ h => h) (fun _ h => h)
      (Nat.mul_le_mul_left _ (by decide))
      (tsState_while (lo := 0) (hi := mt.k) (opsAt := opsXAt)
        (curAt := fun c => (opsXAt c).length) (stAt := fun _ => rSt0)
        (ΔAt := fun c => ΔV + 12 + c * 200) (ExtraAt := fun _ _ => True)
        (stepTime := 129) (Nat.zero_le _) hfpS0
        (fun i hi => Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _)
        (by omega)
        (fun c _ hcLt => by
          have hApp : MiniStateOk lib
              (tsAppendOpProg (.const 6) (.bin .sub (.var tsRCur) (.const 1))
                (.bin .add (.var tsRK) (.var tsRIdx)) (.const 0)) cfg dataBits witBits
              (TSState cfg OuterMut dataBits witBits fp s0 vs cs orig.mem.length mt
                (opsXAt c) (opsXAt c).length rSt0 (ΔV + 12 + c * 200 + 18)
                (fun env => env tsRIdx = c ∧ env tsRK = mt.k ∧ True))
              (TSState cfg OuterMut dataBits witBits fp s0 vs cs orig.mem.length mt
                (opsXAt (c + 1)) (opsXAt (c + 1)).length rSt0 (ΔV + 12 + c * 200 + 178)
                (fun env => env tsRIdx = c)) 116 := by
            have h1 : (opsXAt (c + 1)).length = (opsXAt c).length + 1 := by
              rw [hOpsXLen, hOpsXLen]; omega
            have hStepX : opsXAt (c + 1) = opsXAt c ++ [T5StageOp.xorElim
                ((opsXAt c).length - 1) (mt.k + c)] := by
              simp only [opsXAt, List.range_succ, List.foldl_append, List.foldl_cons,
                List.foldl_nil]
            rw [h1, hStepX]; intro c_
            exact tsState_appendOp (op := .xorElim ((opsXAt c).length - 1) (mt.k + c))
                rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) hfpS0
                (fun env s hfx' hrg hc _ _ hsm houtW _ _ hex => by
                  have hcBd : ΔV + 12 + c * 200 + 18 - Δ2 ≤ 49000 * (mt.k + 2) ^ 4 := by
                    have : c + 1 ≤ mt.k := hcLt; omega
                  have := hBdM hsm (by omega)
                  have eCur : (Function.update env tsRT4 (mt.opsPtr + 4 * (opsXAt c).length))
                      tsRCur = (opsXAt c).length := (Function.update_of_ne (by decide) _ _).trans hc
                  have eIdx : (Function.update env tsRT4 (mt.opsPtr + 4 * (opsXAt c).length))
                      tsRIdx = c := (Function.update_of_ne (by decide) _ _).trans hex.1
                  have eK : (Function.update env tsRT4 (mt.opsPtr + 4 * (opsXAt c).length)) tsRK =
                      mt.k := (Function.update_of_ne (by decide) _ _).trans hrg.hk
                  have hXLt : (opsXAt c).length < mt.J := by
                    rw [hOpsXLen]; omega
                  have hkcW : mt.k + c < 2 ^ cfg.W := by
                    have := hfx'.hW; omega
                  refine ⟨hXLt, by omega, h6W,
                    ⟨by simp [isMiniBinOp], trivial, h1W, trivial⟩,
                    ⟨by simp [isMiniBinOp], trivial, trivial,
                      by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
                         rw [eK, eIdx]; exact hkcW⟩,
                    h0W, (Function.update_of_ne (by decide) _ _).trans eIdx,
                    fun mem' hml hne g0 g1 g2 g3 _ _ => ?_⟩
                  dsimp only [MiniExpr.eval, miniBinEval] at g1 g2
                  rw [eCur] at g1; rw [eK, eIdx] at g2
                  exact ⟨t5OpMemOk_xorElim hml (by have := hfx'.hOrd3; omega) hne
                    (by have := hfx'.hOrd3; omega) hkcW g0 g1 g2 g3, fun _ _ h => by cases h⟩)
          have hInc : MiniStateOk lib (tsSet tsRIdx (.bin .add (.var tsRIdx) (.const 1)))
              cfg dataBits witBits
              (TSState cfg OuterMut dataBits witBits fp s0 vs cs orig.mem.length mt
                (opsXAt (c + 1)) (opsXAt (c + 1)).length rSt0 (ΔV + 12 + c * 200 + 178)
                (fun env => env tsRIdx = c))
              (TSState cfg OuterMut dataBits witBits fp s0 vs cs orig.mem.length mt
                (opsXAt (c + 1)) (opsXAt (c + 1)).length rSt0 (ΔV + 12 + (c + 1) * 200)
                (fun env => env tsRIdx = c + 1 ∧ env tsRK = mt.k ∧ True)) 11 :=
            tsState_setReg (by decide) hfpS0 (fun env s _ hrg _ _ _ hsm _ _ hex => by
              have hcBd : ΔV + 12 + c * 200 + 178 - Δ2 ≤ 49000 * (mt.k + 2) ^ 4 := by
                have : c + 1 ≤ mt.k := hcLt; omega
              have := hBdM hsm (by omega)
              have hmc : (MiniExpr.bin .add (.var tsRIdx) (.const 1) : MiniExpr 24).memCost =
                12 := rfl
              refine ⟨by omega, by decide, ⟨by simp [isMiniBinOp], trivial, h1W,
                by
                  dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
                  rw [hex]; have := hfx.hW; omega⟩,
                ⟨by dsimp only [MiniExpr.eval, miniBinEval]; rw [Function.update_self, hex],
                 (Function.update_of_ne (by decide) _ _).trans hrg.hk, trivial⟩,
                Function.update_of_ne (by decide) _ _, Function.update_of_ne (by decide) _ _⟩)
              (by have : (MiniExpr.bin .add (.var tsRIdx) (.const 1) : MiniExpr 24).memCost =
                12 := rfl; omega)
          intro c_
          exact miniStateOk_mono (c' := 129) (fun _ h => h) (fun _ h => h) (by decide)
            (miniStateOk_seq hApp hInc)))
  let ΔX := ΔV + 12 + mt.k * 200 + 18
  have hRet : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
    tsP3_ret_execOk (vs := vs) (cs := cs) (ops := tsOpsFinal mt.k)
      (rSt0 := (tsOpsAfterReach mt.k).2) (ΔX := ΔX) (ΔOut := Δ2 + 50000 * (mt.k + 2) ^ 4)
      hMutB hfrOrig (t5Schedule_eq mt.k) hFLJ
      (by dsimp only [ΔX]; omega) (by dsimp only [ΔX]; omega)
  intro c_; exact miniStateOk_seq hSXIdx (miniStateOk_seq hLpX hRet)
attribute [local irreducible] buildQStepCircuit in
private theorem tsP3_execOk {lib : List MiniInstr} {cfg : MiniCfg} {OuterMut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {orig s0 : MiniState} {vs cs : List ℕ}
    {mt : TSMeta} {Δ2 : ℕ}
    (hfpS0 : fp + 24 ≤ s0.mem.length)
    (hMutB : ∀ a, OuterMut a → cfg.minAddr ≤ a ∧ a < fp)
    (hfrOrig : MemFrame cfg.M (fun _ => False) orig s0)
    (hMax : s0.mem.length + Δ2 + 100000 * (mt.k + 2) ^ 4 ≤ cfg.maxMem) :
    MiniStateOk lib tsP3Body cfg dataBits witBits
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs orig.mem.length mt
        (tsOpsAfterReach mt.k).1 (tsOpsAfterReach mt.k).1.length (tsOpsAfterReach mt.k).2
        Δ2 (fun _ => True))
      (fun s' => ∃ res, MiniMachineOk cfg OuterMut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 24) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + (Δ2 + 50000 * (mt.k + 2) ^ 4) ∧
        T5SchedulePost cfg orig.mem [mt.k] s'.mem res)
      (50000 * (mt.k + 2) ^ 4) := by
  intro code hext off ms0 b0 remFuel hc hrel hlen hpc hs0 hcont
  have hfx := hs0.1
  have hS0Le : s0.mem.length ≤ mt.swapVWPtr := by
    rcases hs0 with ⟨_, _, _, _, _, _, _, hs1, _⟩; have := hfx.hOrd0; omega
  have hK : 2 ≤ mt.k + 2 := by omega
  have hPow : 1 ≤ (mt.k + 2) ^ 4 ∧ (mt.k + 2) ≤ (mt.k + 2) ^ 4 :=
    ⟨by have := ts_pow4_ge16 mt.k; omega, ts_k_le_pow4 mt.k⟩
  have hCfgGe : 1 ≤ mt.cfgBits := tsFixed_cfgBits_ge hfx
  have hCfgLe : mt.cfgBits ≤ 7 * (mt.k + 2) := tsFixed_cfgBits_le hfx
  have hLHLe : mt.lHalf ≤ 23 * (mt.k + 2) := tsFixed_lHalf_le hfx
  have hJLe : mt.J ≤ 100000 * (mt.k + 2) ^ 4 := tsFixed_J_le hfx
  have h1W : 1 < 2 ^ cfg.W := ts_lt_powW (by decide)
  have h5W : 5 < 2 ^ cfg.W := ts_lt_powW (by decide)
  have h6W : 6 < 2 ^ cfg.W := ts_lt_powW (by decide)
  have h0W : 0 < 2 ^ cfg.W := ts_lt_powW (by decide)
  have hReachSt : (tsOpsAfterReach mt.k).2 < (tsOpsAfterReach mt.k).1.length :=
    (tsReachIn_inv mt.k (mt.k + 1)).1
  have hTotLen : (t5Schedule mt.k).length = mt.J := by
    rw [hfx.hJ, ← hfx.hgs]; exact t5Schedule_len_exact mt.k
  have hULen : (tsOpsAfterU mt.k).length = (tsOpsAfterReach mt.k).1.length + (1 + mt.cfgBits) := by
    rw [tsOpsAfterU_len, hfx.hcfg]
  have hVLen : (tsOpsAfterV mt.k).length = (tsOpsAfterU mt.k).length + mt.cfgBits := by
    rw [tsOpsAfterV_len, hfx.hcfg]
  have hFinalLen : (tsOpsFinal mt.k).length = (tsOpsAfterV mt.k).length + mt.k := by
    rw [← t5Schedule_eq, hTotLen, hfx.hJ, ← hfx.hgs]; dsimp only [tsSchedLen]
    rw [tsOpsAfterV_len, tsOpsAfterU_len, tsOpsAfterReach_len, tsOpsAfterGates_len,
      ← hfx.hlH, ← hfx.hcfg]
  have hFLJ : (tsOpsFinal mt.k).length = mt.J := by rw [← t5Schedule_eq, hTotLen]
  have hULeJ : (tsOpsAfterU mt.k).length ≤ mt.J := by omega
  have hVLeJ : (tsOpsAfterV mt.k).length ≤ mt.J := by omega
  have hP3_16 := ts_pow4_ge16 mt.k
  have hBdM : ∀ {s : MiniState} {d : ℕ}, s.mem.length ≤ s0.mem.length + d →
      d ≤ Δ2 + 49000 * (mt.k + 2) ^ 4 → s.mem.length + 1000 ≤ cfg.maxMem := fun {s d} hsl hd => by
    omega
  let rSt0 := (tsOpsAfterReach mt.k).2
  have hSU0 : MiniStateOk lib (tsSet tsRT0 (.bin .mul (.const 2) (.var tsRK))) cfg dataBits witBits
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs orig.mem.length mt
        (tsOpsAfterReach mt.k).1 (tsOpsAfterReach mt.k).1.length rSt0 Δ2 (fun _ => True))
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs orig.mem.length mt
        (tsOpsAfterReach mt.k).1 (tsOpsAfterReach mt.k).1.length rSt0 (Δ2 + 22)
        (fun env => env tsRT0 = 2 * mt.k)) 12 :=
    tsState_setReg (by decide) hfpS0 (fun env s hfx' hrg _ _ _ hsm _ _ _ => by
      have := hBdM hsm (by omega)
      have hmc : (MiniExpr.bin .mul (.const 2) (.var tsRK) : MiniExpr 24).memCost = 12 := rfl
      refine ⟨by omega, by decide,
        ⟨by simp [isMiniBinOp], ts_lt_powW (by decide), trivial,
          by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
             rw [hrg.hk]; have := hfx'.hW; omega⟩,
        by dsimp only [MiniExpr.eval, miniBinEval]; rw [Function.update_self, hrg.hk],
        Function.update_of_ne (by decide) _ _, Function.update_of_ne (by decide) _ _⟩)
      (by have : (MiniExpr.bin .mul (.const 2) (.var tsRK) : MiniExpr 24).memCost = 12 := rfl
          omega)
  let opsU0 := (tsOpsAfterReach mt.k).1 ++ [T5StageOp.project rSt0 (2 * mt.k) false]
  have hPU0 : MiniStateOk lib
      (tsAppendOpProg (.const 5) (.var tsRSt) (.var tsRT0) (.const 0)) cfg dataBits witBits
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs orig.mem.length mt
        (tsOpsAfterReach mt.k).1 (tsOpsAfterReach mt.k).1.length rSt0 (Δ2 + 22)
        (fun env => env tsRT0 = 2 * mt.k))
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs orig.mem.length mt
        opsU0 ((tsOpsAfterReach mt.k).1.length + 1) rSt0 (Δ2 + 182)
        (fun env => env tsRT0 = 2 * mt.k)) 116 :=
    tsState_appendOp (op := .project rSt0 (2 * mt.k) false) rfl rfl rfl rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hfpS0 (fun env s hfx' _ _ hrs _ hsm houtW _ _ hex => by
        have := hBdM hsm (by omega)
        have eSt : (Function.update env tsRT4 (mt.opsPtr + 4 * (tsOpsAfterReach mt.k).1.length))
            tsRSt = rSt0 := (Function.update_of_ne (by decide) _ _).trans hrs
        have eT0 : (Function.update env tsRT4 (mt.opsPtr + 4 * (tsOpsAfterReach mt.k).1.length))
            tsRT0 = 2 * mt.k := (Function.update_of_ne (by decide) _ _).trans hex
        refine ⟨by omega, by omega, h5W, trivial, trivial, h0W,
          (Function.update_of_ne (by decide) _ _).trans
            ((Function.update_of_ne (by decide) _ _).trans hex),
          fun mem' hml hne g0 g1 g2 g3 _ _ => ?_⟩
        dsimp only [MiniExpr.eval] at g1 g2; rw [eSt] at g1; rw [eT0] at g2
        exact ⟨t5OpMemOk_project hml (by have := hfx'.hOrd3; omega) hne
          (by have := hfx'.hOrd3; omega) (by have := hfx'.hW; omega) g0 g1 g2 g3,
          fun _ _ h => by cases h⟩)
  let opsUAt := fun c => (List.range c).foldl
    (fun ops t => ops ++ [T5StageOp.project (ops.length - 1) (2 * mt.k + t) false]) opsU0
  have hOpsUALen : ∀ c, (opsUAt c).length = (tsOpsAfterReach mt.k).1.length + 1 + c := fun c => by
    induction c with
    | zero => simp [opsUAt, opsU0]
    | succ c ih => simp only [opsUAt, List.range_succ, List.foldl_append, List.foldl_cons,
        List.foldl_nil, List.length_append, List.length_singleton] at ih ⊢; omega
  have hSUIdx : MiniStateOk lib (tsSet tsRIdx (.const 0)) cfg dataBits witBits
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs orig.mem.length mt
        opsU0 ((tsOpsAfterReach mt.k).1.length + 1) rSt0 (Δ2 + 182)
        (fun env => env tsRT0 = 2 * mt.k))
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs orig.mem.length mt
        (opsUAt 0) (opsUAt 0).length rSt0 (Δ2 + 194)
        (fun env => env tsRIdx = 0 ∧ env tsRCfg = mt.cfgBits ∧ env tsRT0 = 2 * mt.k)) 10 := by
    rw [show opsUAt 0 = opsU0 from rfl,
      show opsU0.length = (tsOpsAfterReach mt.k).1.length + 1 by simp [opsU0]]
    exact tsState_setReg (by decide) hfpS0 (fun env s _ hrg _ _ _ hsm _ _ hex => by
      have := hBdM hsm (by omega)
      have hmc : (MiniExpr.const 0 : MiniExpr 24).memCost = 2 := rfl
      refine ⟨by omega, by decide, h0W,
        ⟨Function.update_self _ _ _, (Function.update_of_ne (by decide) _ _).trans hrg.hcfg,
         (Function.update_of_ne (by decide) _ _).trans hex⟩,
        Function.update_of_ne (by decide) _ _, Function.update_of_ne (by decide) _ _⟩)
      (by have : (MiniExpr.const 0 : MiniExpr 24).memCost = 2 := rfl; omega)
  have hLpU : MiniStateOk lib
      (whileMini ((MiniExpr.bin .lt (.var tsRIdx) (.var tsRCfg) : MiniExpr 24).compile 0)
        (tsSeqs [
          tsAppendOpProg (.const 5) (.bin .sub (.var tsRCur) (.const 1))
            (.bin .add (.var tsRT0) (.var tsRIdx)) (.const 0),
          tsSet tsRIdx (.bin .add (.var tsRIdx) (.const 1))]))
      cfg dataBits witBits
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs orig.mem.length mt
        (opsUAt 0) (opsUAt 0).length rSt0 (Δ2 + 194)
        (fun env => env tsRIdx = 0 ∧ env tsRCfg = mt.cfgBits ∧ env tsRT0 = 2 * mt.k))
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs orig.mem.length mt
        (tsOpsAfterU mt.k) (tsOpsAfterU mt.k).length rSt0
        (Δ2 + 194 + mt.cfgBits * 200 + 18) (fun env => env tsRT0 = 2 * mt.k))
      ((mt.cfgBits + 1) * 140) := by
    have hUEq : opsUAt mt.cfgBits = tsOpsAfterU mt.k := by
      dsimp only [opsUAt, opsU0, tsOpsAfterU]; rw [← hfx.hcfg]
    have hLenEq : (opsUAt mt.cfgBits).length = (tsOpsAfterU mt.k).length := by rw [hUEq]
    rw [← hUEq]; intro c_
    refine miniStateOk_mono (fun _ h => h) (fun _ h => h)
      (Nat.mul_le_mul_left _ (by decide))
      (tsState_while (lo := 0) (hi := mt.cfgBits) (opsAt := opsUAt)
        (curAt := fun c => (opsUAt c).length) (stAt := fun _ => rSt0)
        (ΔAt := fun c => Δ2 + 194 + c * 200) (ExtraAt := fun _ env => env tsRT0 = 2 * mt.k)
        (stepTime := 129) (Nat.zero_le _) hfpS0
        (fun i hi => Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _)
        (by have : 194 + mt.cfgBits * 200 + 36 ≤ 49000 * (mt.k + 2) ^ 4 := by omega
            omega)
        (fun c _ hcLt => by
          have hApp : MiniStateOk lib
              (tsAppendOpProg (.const 5) (.bin .sub (.var tsRCur) (.const 1))
                (.bin .add (.var tsRT0) (.var tsRIdx)) (.const 0)) cfg dataBits witBits
              (TSState cfg OuterMut dataBits witBits fp s0 vs cs orig.mem.length mt
                (opsUAt c) (opsUAt c).length rSt0 (Δ2 + 194 + c * 200 + 18)
                (fun env => env tsRIdx = c ∧ env tsRCfg = mt.cfgBits ∧ env tsRT0 = 2 * mt.k))
              (TSState cfg OuterMut dataBits witBits fp s0 vs cs orig.mem.length mt
                (opsUAt (c + 1)) (opsUAt (c + 1)).length rSt0 (Δ2 + 194 + c * 200 + 178)
                (fun env => env tsRIdx = c ∧ env tsRT0 = 2 * mt.k)) 116 := by
            have h1 : (opsUAt (c + 1)).length = (opsUAt c).length + 1 := by
              rw [hOpsUALen, hOpsUALen]; omega
            have hStepU : opsUAt (c + 1) = opsUAt c ++ [T5StageOp.project
                ((opsUAt c).length - 1) (2 * mt.k + c) false] := by
              simp only [opsUAt, List.range_succ, List.foldl_append, List.foldl_cons,
                List.foldl_nil]
            rw [h1, hStepU]; intro c_
            exact tsState_appendOp (op := .project ((opsUAt c).length - 1) (2 * mt.k + c) false)
                rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) hfpS0
                (fun env s hfx' _ hc _ _ hsm houtW _ _ hex => by
                  have hcBd : 194 + c * 200 + 18 ≤ 49000 * (mt.k + 2) ^ 4 := by
                    have : c ≤ mt.cfgBits := Nat.le_of_lt hcLt; omega
                  have := hBdM hsm (by omega)
                  have eCur : (Function.update env tsRT4 (mt.opsPtr + 4 * (opsUAt c).length))
                      tsRCur = (opsUAt c).length := (Function.update_of_ne (by decide) _ _).trans hc
                  have eIdx : (Function.update env tsRT4 (mt.opsPtr + 4 * (opsUAt c).length))
                      tsRIdx = c := (Function.update_of_ne (by decide) _ _).trans hex.1
                  have eT0 : (Function.update env tsRT4 (mt.opsPtr + 4 * (opsUAt c).length))
                      tsRT0 = 2 * mt.k := (Function.update_of_ne (by decide) _ _).trans hex.2.2
                  have hCLt : (opsUAt c).length < mt.J := by
                    rw [hOpsUALen]; have : c + 1 ≤ mt.cfgBits := hcLt; omega
                  have h2kW : 2 * mt.k + c < 2 ^ cfg.W := by have := hfx'.hW; omega
                  refine ⟨hCLt, by omega, h5W,
                    ⟨by simp [isMiniBinOp], trivial, h1W, trivial⟩,
                    ⟨by simp [isMiniBinOp], trivial, trivial,
                      by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
                         rw [eT0, eIdx]; exact h2kW⟩,
                    h0W, ⟨(Function.update_of_ne (by decide) _ _).trans eIdx,
                      (Function.update_of_ne (by decide) _ _).trans eT0⟩,
                    fun mem' hml hne g0 g1 g2 g3 _ _ => ?_⟩
                  dsimp only [MiniExpr.eval, miniBinEval] at g1 g2
                  rw [eCur] at g1; rw [eT0, eIdx] at g2
                  exact ⟨t5OpMemOk_project hml (by have := hfx'.hOrd3; omega) hne
                    (by have := hfx'.hOrd3; omega) h2kW g0 g1 g2 g3, fun _ _ h => by cases h⟩)
          have hInc : MiniStateOk lib (tsSet tsRIdx (.bin .add (.var tsRIdx) (.const 1)))
              cfg dataBits witBits
              (TSState cfg OuterMut dataBits witBits fp s0 vs cs orig.mem.length mt
                (opsUAt (c + 1)) (opsUAt (c + 1)).length rSt0 (Δ2 + 194 + c * 200 + 178)
                (fun env => env tsRIdx = c ∧ env tsRT0 = 2 * mt.k))
              (TSState cfg OuterMut dataBits witBits fp s0 vs cs orig.mem.length mt
                (opsUAt (c + 1)) (opsUAt (c + 1)).length rSt0 (Δ2 + 194 + (c + 1) * 200)
                (fun env => env tsRIdx = c + 1 ∧ env tsRCfg = mt.cfgBits ∧ env tsRT0 = 2 * mt.k))
              11 :=
            tsState_setReg (by decide) hfpS0 (fun env s _ hrg _ _ _ hsm _ _ hex => by
              have hcBd : 194 + c * 200 + 178 ≤ 49000 * (mt.k + 2) ^ 4 := by
                have : c ≤ mt.cfgBits := Nat.le_of_lt hcLt; omega
              have := hBdM hsm (by omega)
              have hmc : (MiniExpr.bin .add (.var tsRIdx) (.const 1) : MiniExpr 24).memCost =
                12 := rfl
              refine ⟨by omega, by decide, ⟨by simp [isMiniBinOp], trivial, h1W,
                by
                  dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
                  rw [hex.1]; have := hfx.hW; omega⟩,
                ⟨by dsimp only [MiniExpr.eval, miniBinEval]; rw [Function.update_self, hex.1],
                 (Function.update_of_ne (by decide) _ _).trans hrg.hcfg,
                 (Function.update_of_ne (by decide) _ _).trans hex.2⟩,
                Function.update_of_ne (by decide) _ _, Function.update_of_ne (by decide) _ _⟩)
              (by have : (MiniExpr.bin .add (.var tsRIdx) (.const 1) : MiniExpr 24).memCost =
                12 := rfl; omega)
          intro c_
          exact miniStateOk_mono (c' := 129) (fun _ h => h) (fun _ h => h) (by decide)
            (miniStateOk_seq hApp hInc)))
  let ΔU := Δ2 + 194 + mt.cfgBits * 200 + 18
  have hSV0 : MiniStateOk lib (tsSet tsRT1 (.bin .add (.var tsRT0) (.var tsRCfg))) cfg dataBits
      witBits
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs orig.mem.length mt
        (tsOpsAfterU mt.k) (tsOpsAfterU mt.k).length rSt0 ΔU (fun env => env tsRT0 = 2 * mt.k))
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs orig.mem.length mt
        (tsOpsAfterU mt.k) (tsOpsAfterU mt.k).length rSt0 (ΔU + 28)
        (fun env => env tsRT1 = 2 * mt.k + mt.cfgBits)) 15 :=
    tsState_setReg (by decide) hfpS0 (fun env s hfx' hrg _ _ _ hsm _ _ hex => by
      have : ΔU - Δ2 ≤ 49000 * (mt.k + 2) ^ 4 := by dsimp only [ΔU]; omega
      have := hBdM hsm (by omega)
      have hmc : (MiniExpr.bin .add (.var tsRT0) (.var tsRCfg) : MiniExpr 24).memCost = 18 := rfl
      refine ⟨by omega, by decide, ⟨by simp [isMiniBinOp], trivial, trivial,
        by
          dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
          rw [hex, hrg.hcfg]; have := hfx'.hW; omega⟩,
        by dsimp only [MiniExpr.eval, miniBinEval]; rw [Function.update_self, hex, hrg.hcfg],
        Function.update_of_ne (by decide) _ _, Function.update_of_ne (by decide) _ _⟩)
      (by have : (MiniExpr.bin .add (.var tsRT0) (.var tsRCfg) : MiniExpr 24).memCost = 18 := rfl
          omega)
  let opsV0 := tsOpsAfterU mt.k ++
    [T5StageOp.project ((tsOpsAfterU mt.k).length - 1) (2 * mt.k + mt.cfgBits) true]
  have hPV0 : MiniStateOk lib
      (tsAppendOpProg (.const 5) (.bin .sub (.var tsRCur) (.const 1)) (.var tsRT1) (.const 1))
      cfg dataBits witBits
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs orig.mem.length mt
        (tsOpsAfterU mt.k) (tsOpsAfterU mt.k).length rSt0 (ΔU + 28)
        (fun env => env tsRT1 = 2 * mt.k + mt.cfgBits))
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs orig.mem.length mt
        opsV0 ((tsOpsAfterU mt.k).length + 1) rSt0 (ΔU + 188)
        (fun env => env tsRT1 = 2 * mt.k + mt.cfgBits)) 116 :=
    tsState_appendOp (op := .project ((tsOpsAfterU mt.k).length - 1) (2 * mt.k + mt.cfgBits) true)
      rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hfpS0 (fun env s hfx' _ hc _ _ hsm houtW _ _ hex => by
        have : ΔU + 28 - Δ2 ≤ 49000 * (mt.k + 2) ^ 4 := by dsimp only [ΔU]; omega
        have := hBdM hsm (by omega)
        have eCur : (Function.update env tsRT4 (mt.opsPtr + 4 * (tsOpsAfterU mt.k).length)) tsRCur =
            (tsOpsAfterU mt.k).length := (Function.update_of_ne (by decide) _ _).trans hc
        have eT1 : (Function.update env tsRT4 (mt.opsPtr + 4 * (tsOpsAfterU mt.k).length)) tsRT1 =
            2 * mt.k + mt.cfgBits := (Function.update_of_ne (by decide) _ _).trans hex
        have hULt : (tsOpsAfterU mt.k).length < mt.J := by omega
        refine ⟨hULt, by omega, h5W, ⟨by simp [isMiniBinOp], trivial, h1W, trivial⟩, trivial, h1W,
          (Function.update_of_ne (by decide) _ _).trans
            ((Function.update_of_ne (by decide) _ _).trans hex),
          fun mem' hml hne g0 g1 g2 g3 _ _ => ?_⟩
        dsimp only [MiniExpr.eval, miniBinEval] at g1 g2; rw [eCur] at g1; rw [eT1] at g2
        exact ⟨t5OpMemOk_project hml (by have := hfx'.hOrd3; omega) hne
          (by have := hfx'.hOrd3; omega) (by have := hfx'.hW; omega) g0 g1 g2 g3,
          fun _ _ h => by cases h⟩)
  let opsVAt := fun i => (List.range (i - 1)).foldl
    (fun ops t =>
      ops ++ [T5StageOp.project (ops.length - 1) (2 * mt.k + mt.cfgBits + (1 + t)) false])
    opsV0
  have hOpsVALen : ∀ i, 1 ≤ i → (opsVAt i).length = (tsOpsAfterU mt.k).length + i := fun i hi => by
    have hfl : ∀ (cs : List ℕ) (o0 : List T5StageOp),
        (cs.foldl (fun ops t => ops ++ [T5StageOp.project (ops.length - 1)
          (2 * mt.k + mt.cfgBits + (1 + t)) false]) o0).length = o0.length + cs.length := by
      intro cs; induction cs with
      | nil => intro o0; simp
      | cons _ cs ih =>
        intro o0; simp only [List.foldl_cons, List.length_cons]; rw [ih]; simp; omega
    dsimp only [opsVAt]; rw [hfl, List.length_range]; simp [opsV0]; omega
  have hSVIdx : MiniStateOk lib (tsSet tsRIdx (.const 1)) cfg dataBits witBits
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs orig.mem.length mt
        opsV0 ((tsOpsAfterU mt.k).length + 1) rSt0 (ΔU + 188)
        (fun env => env tsRT1 = 2 * mt.k + mt.cfgBits))
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs orig.mem.length mt
        (opsVAt 1) (opsVAt 1).length rSt0 (ΔU + 200 + 1 * 200)
        (fun env => env tsRIdx = 1 ∧ env tsRCfg = mt.cfgBits ∧ env tsRT1 = 2 * mt.k + mt.cfgBits))
      10 := by
    have : opsVAt 1 = opsV0 := by simp [opsVAt]
    rw [this, show opsV0.length = (tsOpsAfterU mt.k).length + 1 by simp [opsV0]]; intro c_
    exact tsState_setReg (r := tsRIdx) (e := .const 1) (by decide) hfpS0
      (fun env s _ hrg _ _ _ hsm _ _ hex => by
      have : ΔU + 188 - Δ2 ≤ 49000 * (mt.k + 2) ^ 4 := by dsimp only [ΔU]; omega
      have := hBdM hsm (by omega)
      have hmc : (MiniExpr.const 1 : MiniExpr 24).memCost = 2 := rfl
      refine ⟨by omega, by decide, h1W,
        ⟨Function.update_self _ _ _, (Function.update_of_ne (by decide) _ _).trans hrg.hcfg,
         (Function.update_of_ne (by decide) _ _).trans hex⟩,
        Function.update_of_ne (by decide) _ _, Function.update_of_ne (by decide) _ _⟩)
      (by have : (MiniExpr.const 1 : MiniExpr 24).memCost = 2 := rfl; omega)
  have hLpV : MiniStateOk lib
      (whileMini ((MiniExpr.bin .lt (.var tsRIdx) (.var tsRCfg) : MiniExpr 24).compile 0)
        (tsSeqs [
          tsAppendOpProg (.const 5) (.bin .sub (.var tsRCur) (.const 1))
            (.bin .add (.var tsRT1) (.var tsRIdx)) (.const 0),
          tsSet tsRIdx (.bin .add (.var tsRIdx) (.const 1))]))
      cfg dataBits witBits
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs orig.mem.length mt
        (opsVAt 1) (opsVAt 1).length rSt0 (ΔU + 200 + 1 * 200)
        (fun env => env tsRIdx = 1 ∧ env tsRCfg = mt.cfgBits ∧ env tsRT1 = 2 * mt.k + mt.cfgBits))
      (TSState cfg OuterMut dataBits witBits fp s0 vs cs orig.mem.length mt
        (tsOpsAfterV mt.k) (tsOpsAfterV mt.k).length rSt0
        (ΔU + 200 + mt.cfgBits * 200 + 18) (fun _ => True))
      ((mt.cfgBits - 1 + 1) * 140) := by
    have hVEq : opsVAt mt.cfgBits = tsOpsAfterV mt.k := by
      rw [tsOpsAfterV_drop1]; dsimp only [opsVAt, opsV0]; rw [← hfx.hcfg]
    have hVLenEq : (opsVAt mt.cfgBits).length = (tsOpsAfterV mt.k).length := by rw [hVEq]
    rw [← hVEq]; intro c_
    refine miniStateOk_mono (fun _ h => h)
      (fun _ ⟨a, b, c, d, e, f, g, h, i, j, l, m, n, o, p, q, r, _⟩ =>
        ⟨a, b, c, d, e, f, g, h, i, j, l, m, n, o, p, q, r, trivial⟩)
      (Nat.mul_le_mul_left _ (by decide))
      (tsState_while (lo := 1) (hi := mt.cfgBits) (opsAt := opsVAt)
        (curAt := fun c => (opsVAt c).length) (stAt := fun _ => rSt0)
        (ΔAt := fun c => ΔU + 200 + c * 200)
        (ExtraAt := fun _ env => env tsRT1 = 2 * mt.k + mt.cfgBits)
        (stepTime := 129) hCfgGe hfpS0
        (fun i hi => Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _)
        (by dsimp only [ΔU]; have : 194 + mt.cfgBits * 200 + 18 + 200 + mt.cfgBits * 200 + 36 ≤
              49000 * (mt.k + 2) ^ 4 := by omega
            omega)
        (fun c hcGe hcLt => by
          have hApp : MiniStateOk lib
              (tsAppendOpProg (.const 5) (.bin .sub (.var tsRCur) (.const 1))
                (.bin .add (.var tsRT1) (.var tsRIdx)) (.const 0)) cfg dataBits witBits
              (TSState cfg OuterMut dataBits witBits fp s0 vs cs orig.mem.length mt
                (opsVAt c) (opsVAt c).length rSt0 (ΔU + 200 + c * 200 + 18)
                (fun env => env tsRIdx = c ∧ env tsRCfg = mt.cfgBits ∧
                  env tsRT1 = 2 * mt.k + mt.cfgBits))
              (TSState cfg OuterMut dataBits witBits fp s0 vs cs orig.mem.length mt
                (opsVAt (c + 1)) (opsVAt (c + 1)).length rSt0 (ΔU + 200 + c * 200 + 178)
                (fun env => env tsRIdx = c ∧ env tsRT1 = 2 * mt.k + mt.cfgBits)) 116 := by
            have h1 : (opsVAt (c + 1)).length = (opsVAt c).length + 1 := by
              rw [hOpsVALen (c + 1) (by omega), hOpsVALen c hcGe]; omega
            have hStepV : opsVAt (c + 1) = opsVAt c ++
                [T5StageOp.project ((opsVAt c).length - 1) (2 * mt.k + mt.cfgBits + c) false] := by
              dsimp only [opsVAt]
              have hEqR : c + 1 - 1 = (c - 1) + 1 := by omega
              rw [hEqR, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
                show 1 + (c - 1) = c by omega]
            rw [h1, hStepV]; intro c_
            exact tsState_appendOp (op := .project ((opsVAt c).length - 1)
                (2 * mt.k + mt.cfgBits + c) false) rfl rfl rfl rfl (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hfpS0
              (fun env s hfx' _ hc _ _ hsm houtW _ _ hex => by
                have hcBd : ΔU + 200 + c * 200 + 18 - Δ2 ≤ 49000 * (mt.k + 2) ^ 4 := by
                  dsimp only [ΔU]; have : c ≤ mt.cfgBits := Nat.le_of_lt hcLt; omega
                have := hBdM hsm (by omega)
                have eCur : (Function.update env tsRT4 (mt.opsPtr + 4 * (opsVAt c).length)) tsRCur =
                    (opsVAt c).length := (Function.update_of_ne (by decide) _ _).trans hc
                have eIdx : (Function.update env tsRT4 (mt.opsPtr + 4 * (opsVAt c).length)) tsRIdx =
                    c := (Function.update_of_ne (by decide) _ _).trans hex.1
                have eT1 : (Function.update env tsRT4 (mt.opsPtr + 4 * (opsVAt c).length)) tsRT1 =
                    2 * mt.k + mt.cfgBits := (Function.update_of_ne (by decide) _ _).trans hex.2.2
                have hVLt : (opsVAt c).length < mt.J := by
                  rw [hOpsVALen c hcGe]; omega
                have h2kW : 2 * mt.k + mt.cfgBits + c < 2 ^ cfg.W := by
                  have := hfx'.hW; omega
                refine ⟨hVLt, by omega, h5W,
                  ⟨by simp [isMiniBinOp], trivial, h1W, trivial⟩,
                  ⟨by simp [isMiniBinOp], trivial, trivial,
                    by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
                       rw [eT1, eIdx]; exact h2kW⟩,
                  h0W,
                  ⟨(Function.update_of_ne (by decide) _ _).trans eIdx,
                   (Function.update_of_ne (by decide) _ _).trans eT1⟩,
                  fun mem' hml hne g0 g1 g2 g3 _ _ => ?_⟩
                dsimp only [MiniExpr.eval, miniBinEval] at g1 g2
                rw [eCur] at g1; rw [eT1, eIdx] at g2
                exact ⟨t5OpMemOk_project hml (by have := hfx'.hOrd3; omega) hne
                  (by have := hfx'.hOrd3; omega) h2kW g0 g1 g2 g3, fun _ _ h => by cases h⟩)
          have hInc : MiniStateOk lib (tsSet tsRIdx (.bin .add (.var tsRIdx) (.const 1)))
              cfg dataBits witBits
              (TSState cfg OuterMut dataBits witBits fp s0 vs cs orig.mem.length mt
                (opsVAt (c + 1)) (opsVAt (c + 1)).length rSt0 (ΔU + 200 + c * 200 + 178)
                (fun env => env tsRIdx = c ∧ env tsRT1 = 2 * mt.k + mt.cfgBits))
              (TSState cfg OuterMut dataBits witBits fp s0 vs cs orig.mem.length mt
                (opsVAt (c + 1)) (opsVAt (c + 1)).length rSt0 (ΔU + 200 + (c + 1) * 200)
                (fun env => env tsRIdx = c + 1 ∧ env tsRCfg = mt.cfgBits ∧
                  env tsRT1 = 2 * mt.k + mt.cfgBits)) 11 :=
            tsState_setReg (by decide) hfpS0 (fun env s _ hrg _ _ _ hsm _ _ hex => by
              have hcBd : ΔU + 200 + c * 200 + 178 - Δ2 ≤ 49000 * (mt.k + 2) ^ 4 := by
                dsimp only [ΔU]; have : c ≤ mt.cfgBits := Nat.le_of_lt hcLt; omega
              have := hBdM hsm (by omega)
              have hmc : (MiniExpr.bin .add (.var tsRIdx) (.const 1) : MiniExpr 24).memCost =
                12 := rfl
              refine ⟨by omega, by decide, ⟨by simp [isMiniBinOp], trivial, h1W,
                by
                  dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
                  rw [hex.1]; have := hfx.hW; omega⟩,
                ⟨by dsimp only [MiniExpr.eval, miniBinEval]; rw [Function.update_self, hex.1],
                 (Function.update_of_ne (by decide) _ _).trans hrg.hcfg,
                 (Function.update_of_ne (by decide) _ _).trans hex.2⟩,
                Function.update_of_ne (by decide) _ _, Function.update_of_ne (by decide) _ _⟩)
              (by have : (MiniExpr.bin .add (.var tsRIdx) (.const 1) : MiniExpr 24).memCost =
                12 := rfl; omega)
          intro c_
          exact miniStateOk_mono (c' := 129) (fun _ h => h) (fun _ h => h) (by decide)
            (miniStateOk_seq hApp hInc)))
  let ΔV := ΔU + 200 + mt.cfgBits * 200 + 18
  have hTail : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
    tsP3_xret_execOk (vs := vs) (cs := cs) (Δ2 := Δ2) (ΔV := ΔV)
      hfpS0 hMutB hfrOrig hMax hfx hTotLen
      hFinalLen hFLJ ⟨by dsimp only [ΔV, ΔU]; omega, by dsimp only [ΔV, ΔU]; omega⟩
  have hBodyEq : tsP3Body =
      seqMini (tsSet tsRT0 (.bin .mul (.const 2) (.var tsRK)))
        (seqMini (tsAppendOpProg (.const 5) (.var tsRSt) (.var tsRT0) (.const 0))
          (seqMini (tsSet tsRIdx (.const 0))
            (seqMini (whileMini ((MiniExpr.bin .lt (.var tsRIdx) (.var tsRCfg) :
                MiniExpr 24).compile 0)
              (tsSeqs [
                tsAppendOpProg (.const 5) (.bin .sub (.var tsRCur) (.const 1))
                  (.bin .add (.var tsRT0) (.var tsRIdx)) (.const 0),
                tsSet tsRIdx (.bin .add (.var tsRIdx) (.const 1))]))
              (seqMini (tsSet tsRT1 (.bin .add (.var tsRT0) (.var tsRCfg)))
                (seqMini (tsAppendOpProg (.const 5) (.bin .sub (.var tsRCur) (.const 1))
                    (.var tsRT1) (.const 1))
                  (seqMini (tsSet tsRIdx (.const 1))
                    (seqMini (whileMini ((MiniExpr.bin .lt (.var tsRIdx) (.var tsRCfg) :
                        MiniExpr 24).compile 0)
                      (tsSeqs [
                        tsAppendOpProg (.const 5) (.bin .sub (.var tsRCur) (.const 1))
                          (.bin .add (.var tsRT1) (.var tsRIdx)) (.const 0),
                        tsSet tsRIdx (.bin .add (.var tsRIdx) (.const 1))]))
                      (seqMini (tsSet tsRIdx (.const 0))
                        (seqMini (whileMini ((MiniExpr.bin .lt (.var tsRIdx) (.var tsRK) :
                            MiniExpr 24).compile 0)
                          (tsSeqs [
                            tsAppendOpProg (.const 6) (.bin .sub (.var tsRCur) (.const 1))
                              (.bin .add (.var tsRK) (.var tsRIdx)) (.const 0),
                            tsSet tsRIdx (.bin .add (.var tsRIdx) (.const 1))]))
                          (seqMini ((MiniExpr.var tsROut : MiniExpr 24).compile 0)
                            freeFrameProg)))))))))) := by
    dsimp only [tsP3Body, tsSeqs]; simp only [seqMini_assoc]
  rw [hBodyEq] at hrel hlen hcont
  have hChain : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
    miniStateOk_seq hSU0 (miniStateOk_seq hPU0 (miniStateOk_seq hSUIdx
      (miniStateOk_seq hLpU (miniStateOk_seq hSV0 (miniStateOk_seq hPV0
        (miniStateOk_seq hSVIdx (miniStateOk_seq hLpV hTail)))))))
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by omega) hChain)
    hext hc hrel hlen hpc hs0 hcont

attribute [local irreducible] buildQStepCircuit in
theorem t5Schedule_execOk {lib : List MiniInstr} {offs : QBuildOffsets}
    {qBuildOff tsEmitOff : ℕ} {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hQBuild : MiniSubSpec (buildQStepCircuitCode offs) lib qBuildOff cfg dataBits witBits
      (fun _ a => QBuildQStepPre cfg a) (fun m0 a m' r' => QBuildQStepPost cfg m0 m' a r')
      (fun a => qbBuildMem (a.getD 0 0)) (fun a => qbBuildTime (a.getD 0 0)))
    (hEmit : MiniMutSubSpec tsEmitFoldedBivarCode lib tsEmitOff cfg dataBits witBits
      tsEmitMutOf (TSEmitPre cfg) (TSEmitPost cfg)
      (fun a => tsEmitMem (a.getD 2 0)) (fun a => tsEmitTime (a.getD 2 0))) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (t5ScheduleCode qBuildOff tsEmitOff) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          T5SchedulePre cfg args ∧
          s.mem.length + t5Mem (args.getD 0 0) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + t5Mem (args.getD 0 0) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ T5SchedulePost cfg s.mem args s'.mem res)
        (fun _ => t5Time (args.getD 0 0)) := by
  intro Mut args vs r cs code hext off ms b remFuel hc hrel hlen hpc ⟨hok, hp, hmm⟩ hcont
  let bodyMem : List ℕ → ℕ := fun a => t5BodyMem (a.getD 0 0)
  let bodyTime : List ℕ → ℕ := fun a => t5BodyTime (a.getD 0 0)
  refine miniMutExecBlockOk_frameSubBody_mem_at (lib := lib) (nArgs := 1) (K := 24)
    bodyMem bodyTime (body := t5ScheduleBody qBuildOff tsEmitOff) (cfg := cfg)
    (dataBits := dataBits) (witBits := witBits)
    (MutOf := fun _ _ => False) (PreMem := fun _ => T5SchedulePre cfg)
    (PostMem := T5SchedulePost cfg) (by decide) (fun _ _ ⟨k, ha, _⟩ => by rw [ha]; rfl) ?_
    Mut args vs r cs hext hc hrel hlen hpc ⟨hok, fun _ h => h.elim, hp, hmm⟩ hcont
  intro Mut' args' vs' cs' fp orig s0 _ _ _ hfpS0 hMutB _ hfrOrig hpre c' he' o' ms' b' rem'
    hc' hrel' hlen' hpc' ⟨hmsEq, hf0, hmm0⟩ hcont'
  subst ms'
  rcases hpre with ⟨k, rfl, hkW⟩
  have hs0Max : s0.mem.length + t5BodyMem k ≤ cfg.maxMem := by
    have := hf0.2.1.1; dsimp only [bodyMem] at hmm0
    simp only [List.getD_cons_zero] at hmm0; omega
  dsimp only [t5BodyMem] at hs0Max
  have hP0 : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
    tsP0_execOk (OuterMut := Mut') (fp := fp) (s0 := s0) (vs := vs') (cs := cs')
      (origLen := orig.mem.length) hQBuild hfpS0 hfrOrig.1 hkW
  have hRest : MiniStateOk lib (tsSeqs [tsP1Body tsEmitOff, tsP2Body tsEmitOff, tsP3Body])
      cfg dataBits witBits
      (fun s => ∃ mt rStage0, mt.k = k ∧
        TSState cfg Mut' dataBits witBits fp s0 vs' cs' orig.mem.length mt [] 0 rStage0
          (2000000 * (k + 2) ^ 4) (fun _ => True) s)
      (fun s' => ∃ res, MiniMachineOk cfg Mut' dataBits witBits s' (res ++ vs') cs' ∧
        MemFrame cfg.M (fun a => False ∨ (fp ≤ a ∧ a < fp + 24)) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + t5BodyMem k ∧
        T5SchedulePost cfg orig.mem [k] s'.mem res)
      (16500000 * (k + 2) ^ 4) := by
    intro c1 he1 o1 ms1 b1 rem1 hc1 hr1 hl1 hp1 ⟨mt, rSt0, hmk, hst⟩ hcont1
    subst hmk
    exact (miniStateOk_mono (fun _ h => h)
      (fun s' ⟨res, ho, hfr, hml, hpo⟩ => ⟨res, ho,
        ⟨hfr.1, fun a ha hna hne => hfr.2 a ha (fun h => hna (Or.inr h)) hne⟩,
        by dsimp only [t5BodyMem]; omega, hpo⟩) (by omega)
      (miniStateOk_seq (tsP1_execOk hEmit hfpS0 (by omega))
        (miniStateOk_seq (tsP2_execOk hEmit hfpS0 (by omega))
          (tsP3_execOk hfpS0 hMutB hfrOrig (by omega)))))
      he1 hc1 hr1 hl1 hp1 hst hcont1
  exact (miniStateOk_mono (fun _ h => ⟨h, by have := h.2.2; omega⟩) (fun _ h => h)
    (by dsimp only [bodyTime, t5BodyTime]; simp only [List.getD_cons_zero]; omega)
    (miniStateOk_seq hP0 hRest)) he' hc' hrel' hlen' hpc' hf0 hcont'

theorem t5Schedule_spec {lib : List MiniInstr} {offs : QBuildOffsets}
    {qBuildOff tsEmitOff entryOff : ℕ} {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hQBuild : MiniSubSpec (buildQStepCircuitCode offs) lib qBuildOff cfg dataBits witBits
      (fun _ a => QBuildQStepPre cfg a) (fun m0 a m' r' => QBuildQStepPost cfg m0 m' a r')
      (fun a => qbBuildMem (a.getD 0 0)) (fun a => qbBuildTime (a.getD 0 0)))
    (hEmit : MiniMutSubSpec tsEmitFoldedBivarCode lib tsEmitOff cfg dataBits witBits
      tsEmitMutOf (TSEmitPre cfg) (TSEmitPost cfg)
      (fun a => tsEmitMem (a.getD 2 0)) (fun a => tsEmitTime (a.getD 2 0)))
    (hLen : entryOff + (t5ScheduleCode qBuildOff tsEmitOff).length + 1 ≤ lib.length)
    (hRel : MiniRelocatesTo (t5ScheduleCode qBuildOff tsEmitOff ++ [⟨.ret, 0⟩]) lib entryOff) :
    MiniSubSpec (t5ScheduleCode qBuildOff tsEmitOff) lib entryOff cfg dataBits witBits
      (fun _ => T5SchedulePre cfg) (T5SchedulePost cfg)
      (fun a => t5Mem (a.getD 0 0)) (fun a => t5Time (a.getD 0 0)) :=
  miniSubSpec_of_execBlockOk _ _ _ _ hLen hRel (t5Schedule_execOk hQBuild hEmit)

end T5ScheduleSubroutine

/-! ### `T5Offsets`, `T5Specs`, and `t5Lib` -/

section T5LibAssembly

structure T5Offsets where
  offUnpackFieldQuery : ℕ
  offEvalT2PatAddr : ℕ
  offT5StageQueries : ℕ
  offEvalT5StageRule : ℕ
  qb : QBuildOffsets
  offBuildQStep : ℕ
  offTsEmit : ℕ
  offT5Schedule : ℕ

structure T5Specs (lib : List MiniInstr) (t5O : T5Offsets) (cfg : MiniCfg)
    (dataBits witBits : ℕ → Bool) : Prop where
  specUnpackFieldQuery : MiniSubSpec unpackFieldQueryCode lib t5O.offUnpackFieldQuery
    cfg dataBits witBits (UnpackFieldQueryPre cfg) (UnpackFieldQueryPost cfg)
    (fun a => ufqMem (a.getD 0 0) (a.getD 1 0))
    (fun a => ufqTime (a.getD 0 0) (a.getD 1 0))
  specEvalT2PatAddr : MiniSubSpec (evalT2PatAddrCode fieldOffs.offEvalDeg30)
    lib t5O.offEvalT2PatAddr cfg dataBits witBits
    (EvalT2PatAddrPre cfg) (EvalT2PatAddrPost cfg dataBits)
    (fun a => et2Mem (a.getD 1 0) (a.getD 4 0))
    (fun a => et2Time (a.getD 1 0) (a.getD 4 0))
  specT5StageQueries : MiniSubSpec t5StageQueriesCode lib t5O.offT5StageQueries
    cfg dataBits witBits (T5StageQueriesPre cfg) (T5StageQueriesPost cfg)
    (fun a => tsqMem (a.getD 0 0)) (fun a => tsqTime (a.getD 0 0))
  specEvalT5StageRule : MiniSubSpec (evalT5StageRuleCode fieldOffs.offGfMul)
    lib t5O.offEvalT5StageRule cfg dataBits witBits
    (EvalT5StageRulePre cfg) (EvalT5StageRulePost cfg)
    (fun a => etsrMem (a.getD 1 0)) (fun a => etsrTime (a.getD 1 0))
  specQBuild : QBuildSpecs lib t5O.qb cfg dataBits witBits
  specBuildQStep : MiniSubSpec (buildQStepCircuitCode t5O.qb) lib t5O.offBuildQStep
    cfg dataBits witBits (fun _ a => QBuildQStepPre cfg a)
    (fun m0 a m' r' => QBuildQStepPost cfg m0 m' a r')
    (fun a => qbBuildMem (a.getD 0 0)) (fun a => qbBuildTime (a.getD 0 0))
  specTsEmit : MiniMutSubSpec tsEmitFoldedBivarCode lib t5O.offTsEmit
    cfg dataBits witBits tsEmitMutOf (TSEmitPre cfg) (TSEmitPost cfg)
    (fun a => tsEmitMem (a.getD 2 0)) (fun a => tsEmitTime (a.getD 2 0))
  specT5Schedule : MiniSubSpec (t5ScheduleCode t5O.offBuildQStep t5O.offTsEmit)
    lib t5O.offT5Schedule cfg dataBits witBits (fun _ => T5SchedulePre cfg)
    (T5SchedulePost cfg) (fun a => t5Mem (a.getD 0 0)) (fun a => t5Time (a.getD 0 0))

theorem t5Specs_mono_lib {lib1 lib2 : List MiniInstr} {t5O : T5Offsets} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool}
    (hext : CodeExtends lib1 lib2)
    (h : T5Specs lib1 t5O cfg dataBits witBits) :
    T5Specs lib2 t5O cfg dataBits witBits :=
  ⟨miniSubSpec_mono_lib hext h.specUnpackFieldQuery,
   miniSubSpec_mono_lib hext h.specEvalT2PatAddr,
   miniSubSpec_mono_lib hext h.specT5StageQueries,
   miniSubSpec_mono_lib hext h.specEvalT5StageRule,
   qBuildSpecs_mono_lib hext h.specQBuild,
   miniSubSpec_mono_lib hext h.specBuildQStep,
   miniMutSubSpec_mono_lib hext h.specTsEmit,
   miniSubSpec_mono_lib hext h.specT5Schedule⟩

def t5Lib1 : List MiniInstr := appendSubLib t3Lib unpackFieldQueryCode
def t5Lib2 : List MiniInstr := appendSubLib t5Lib1 (evalT2PatAddrCode fieldOffs.offEvalDeg30)
def t5Lib3 : List MiniInstr := appendSubLib t5Lib2 t5StageQueriesCode
def t5Lib4 : List MiniInstr := appendSubLib t5Lib3 (evalT5StageRuleCode fieldOffs.offGfMul)
def t5Lib5 : List MiniInstr := appendSubLib t5Lib4 qbConstBECode
def t5Lib6 : List MiniInstr := appendSubLib t5Lib5 qbCopyPadCode
def t5Lib7 : List MiniInstr := appendSubLib t5Lib6 qbGateCode
def t5Lib8 : List MiniInstr := appendSubLib t5Lib7 (qbMuxCode t5Lib6.length)
def t5Lib9 : List MiniInstr := appendSubLib t5Lib8 (qbFoldCode t5Lib6.length)
def t5Lib10 : List MiniInstr := appendSubLib t5Lib9 (qbEqVecCode t5Lib6.length t5Lib8.length)
def t5Lib11 : List MiniInstr :=
  appendSubLib t5Lib10 (qbEqConstBECode t5Lib4.length t5Lib9.length)
def t5Lib12 : List MiniInstr := appendSubLib t5Lib11 (qbLtVecBECode t5Lib6.length)
def t5Lib13 : List MiniInstr := appendSubLib t5Lib12 (qbAddVecCInBECode t5Lib6.length)
def t5Lib14 : List MiniInstr :=
  appendSubLib t5Lib13 (qbSubVecBECode t5Lib6.length t5Lib12.length)
def t5Lib15 : List MiniInstr :=
  appendSubLib t5Lib14 (qbAddConstBECode t5Lib4.length t5Lib12.length)
def t5Lib16 : List MiniInstr :=
  appendSubLib t5Lib15 (qbMulConstBECode t5Lib5.length t5Lib12.length)
def t5Lib17 : List MiniInstr :=
  appendSubLib t5Lib16 (qbSelectArrCode t5Lib6.length t5Lib8.length t5Lib10.length)
def t5Lib18 : List MiniInstr :=
  appendSubLib t5Lib17 (qbMaskFoldCode t5Lib4.length t5Lib6.length t5Lib11.length)
def t5Lib19 : List MiniInstr :=
  appendSubLib t5Lib18 (qbEntFoldCode t5Lib14.length t5Lib16.length)
def t5Lib20 : List MiniInstr :=
  appendSubLib t5Lib19 (qbWtFoldCode t5Lib10.length t5Lib7.length t5Lib6.length)
def t5Lib21 : List MiniInstr :=
  appendSubLib t5Lib20
    (qbStepHeadCode t5Lib6.length t5Lib11.length t5Lib13.length t5Lib12.length t5Lib9.length)
def t5Lib22 : List MiniInstr :=
  appendSubLib t5Lib21
    (qbTapeSymCode t5Lib6.length t5Lib10.length t5Lib11.length t5Lib9.length t5Lib13.length
      t5Lib12.length t5Lib16.length)

def t5QBOffs : QBuildOffsets where
  offQBConstBE := t5Lib4.length
  offQBCopyPad := t5Lib5.length
  offQBGate := t5Lib6.length
  offQBMux := t5Lib7.length
  offQBFold := t5Lib8.length
  offQBEqVec := t5Lib9.length
  offQBEqConstBE := t5Lib10.length
  offQBLtVecBE := t5Lib11.length
  offQBAddVecCInBE := t5Lib12.length
  offQBSubVecBE := t5Lib13.length
  offQBAddConstBE := t5Lib14.length
  offQBMulConstBE := t5Lib15.length
  offQBSelectArr := t5Lib16.length
  offQBMaskFold := t5Lib17.length
  offQBEntFold := t5Lib18.length
  offQBWtFold := t5Lib19.length
  offQBStepHead := t5Lib20.length
  offQBTapeSym := t5Lib21.length

def t5Lib23 : List MiniInstr := appendSubLib t5Lib22 (buildQStepCircuitCode t5QBOffs)
def t5Lib24 : List MiniInstr := appendSubLib t5Lib23 tsEmitFoldedBivarCode
def t5Lib : List MiniInstr :=
  appendSubLib t5Lib24 (t5ScheduleCode t5Lib22.length t5Lib23.length)

def t5Offs : T5Offsets where
  offUnpackFieldQuery := t3Lib.length
  offEvalT2PatAddr := t5Lib1.length
  offT5StageQueries := t5Lib2.length
  offEvalT5StageRule := t5Lib3.length
  qb := t5QBOffs
  offBuildQStep := t5Lib22.length
  offTsEmit := t5Lib23.length
  offT5Schedule := t5Lib24.length

theorem codeExtends_t3Lib_t5Lib : CodeExtends t3Lib t5Lib := by
  have h0_1 : CodeExtends t3Lib t5Lib1 := codeExtends_appendSubLib _ _
  have h1_2 : CodeExtends t5Lib1 t5Lib2 := codeExtends_appendSubLib _ _
  have h2_3 : CodeExtends t5Lib2 t5Lib3 := codeExtends_appendSubLib _ _
  have h3_4 : CodeExtends t5Lib3 t5Lib4 := codeExtends_appendSubLib _ _
  have h4_5 : CodeExtends t5Lib4 t5Lib5 := codeExtends_appendSubLib _ _
  have h5_6 : CodeExtends t5Lib5 t5Lib6 := codeExtends_appendSubLib _ _
  have h6_7 : CodeExtends t5Lib6 t5Lib7 := codeExtends_appendSubLib _ _
  have h7_8 : CodeExtends t5Lib7 t5Lib8 := codeExtends_appendSubLib _ _
  have h8_9 : CodeExtends t5Lib8 t5Lib9 := codeExtends_appendSubLib _ _
  have h9_10 : CodeExtends t5Lib9 t5Lib10 := codeExtends_appendSubLib _ _
  have h10_11 : CodeExtends t5Lib10 t5Lib11 := codeExtends_appendSubLib _ _
  have h11_12 : CodeExtends t5Lib11 t5Lib12 := codeExtends_appendSubLib _ _
  have h12_13 : CodeExtends t5Lib12 t5Lib13 := codeExtends_appendSubLib _ _
  have h13_14 : CodeExtends t5Lib13 t5Lib14 := codeExtends_appendSubLib _ _
  have h14_15 : CodeExtends t5Lib14 t5Lib15 := codeExtends_appendSubLib _ _
  have h15_16 : CodeExtends t5Lib15 t5Lib16 := codeExtends_appendSubLib _ _
  have h16_17 : CodeExtends t5Lib16 t5Lib17 := codeExtends_appendSubLib _ _
  have h17_18 : CodeExtends t5Lib17 t5Lib18 := codeExtends_appendSubLib _ _
  have h18_19 : CodeExtends t5Lib18 t5Lib19 := codeExtends_appendSubLib _ _
  have h19_20 : CodeExtends t5Lib19 t5Lib20 := codeExtends_appendSubLib _ _
  have h20_21 : CodeExtends t5Lib20 t5Lib21 := codeExtends_appendSubLib _ _
  have h21_22 : CodeExtends t5Lib21 t5Lib22 := codeExtends_appendSubLib _ _
  have h22_23 : CodeExtends t5Lib22 t5Lib23 := codeExtends_appendSubLib _ _
  have h23_24 : CodeExtends t5Lib23 t5Lib24 := codeExtends_appendSubLib _ _
  have h24_25 : CodeExtends t5Lib24 t5Lib := codeExtends_appendSubLib _ _
  exact codeExtends_trans h0_1 (codeExtends_trans h1_2 (codeExtends_trans h2_3
    (codeExtends_trans h3_4 (codeExtends_trans h4_5 (codeExtends_trans h5_6
    (codeExtends_trans h6_7 (codeExtends_trans h7_8 (codeExtends_trans h8_9
    (codeExtends_trans h9_10 (codeExtends_trans h10_11 (codeExtends_trans h11_12
    (codeExtends_trans h12_13 (codeExtends_trans h13_14 (codeExtends_trans h14_15
    (codeExtends_trans h15_16 (codeExtends_trans h16_17 (codeExtends_trans h17_18
    (codeExtends_trans h18_19 (codeExtends_trans h19_20 (codeExtends_trans h20_21
    (codeExtends_trans h21_22 (codeExtends_trans h22_23
    (codeExtends_trans h23_24 h24_25)))))))))))))))))))))))

theorem t5Specs_t5Lib (cfg : MiniCfg) (dataBits witBits : ℕ → Bool) :
    T5Specs t5Lib t5Offs cfg dataBits witBits := by
  have he0_1 : CodeExtends t3Lib t5Lib1 := codeExtends_appendSubLib _ _
  have he1_2 : CodeExtends t5Lib1 t5Lib2 := codeExtends_appendSubLib _ _
  have he2_3 : CodeExtends t5Lib2 t5Lib3 := codeExtends_appendSubLib _ _
  have he3_4 : CodeExtends t5Lib3 t5Lib4 := codeExtends_appendSubLib _ _
  have he4_5 : CodeExtends t5Lib4 t5Lib5 := codeExtends_appendSubLib _ _
  have he5_6 : CodeExtends t5Lib5 t5Lib6 := codeExtends_appendSubLib _ _
  have he6_7 : CodeExtends t5Lib6 t5Lib7 := codeExtends_appendSubLib _ _
  have he7_8 : CodeExtends t5Lib7 t5Lib8 := codeExtends_appendSubLib _ _
  have he8_9 : CodeExtends t5Lib8 t5Lib9 := codeExtends_appendSubLib _ _
  have he9_10 : CodeExtends t5Lib9 t5Lib10 := codeExtends_appendSubLib _ _
  have he10_11 : CodeExtends t5Lib10 t5Lib11 := codeExtends_appendSubLib _ _
  have he11_12 : CodeExtends t5Lib11 t5Lib12 := codeExtends_appendSubLib _ _
  have he12_13 : CodeExtends t5Lib12 t5Lib13 := codeExtends_appendSubLib _ _
  have he13_14 : CodeExtends t5Lib13 t5Lib14 := codeExtends_appendSubLib _ _
  have he14_15 : CodeExtends t5Lib14 t5Lib15 := codeExtends_appendSubLib _ _
  have he15_16 : CodeExtends t5Lib15 t5Lib16 := codeExtends_appendSubLib _ _
  have he16_17 : CodeExtends t5Lib16 t5Lib17 := codeExtends_appendSubLib _ _
  have he17_18 : CodeExtends t5Lib17 t5Lib18 := codeExtends_appendSubLib _ _
  have he18_19 : CodeExtends t5Lib18 t5Lib19 := codeExtends_appendSubLib _ _
  have he19_20 : CodeExtends t5Lib19 t5Lib20 := codeExtends_appendSubLib _ _
  have he20_21 : CodeExtends t5Lib20 t5Lib21 := codeExtends_appendSubLib _ _
  have he21_22 : CodeExtends t5Lib21 t5Lib22 := codeExtends_appendSubLib _ _
  have he22_23 : CodeExtends t5Lib22 t5Lib23 := codeExtends_appendSubLib _ _
  have he23_24 : CodeExtends t5Lib23 t5Lib24 := codeExtends_appendSubLib _ _
  have he24_25 : CodeExtends t5Lib24 t5Lib := codeExtends_appendSubLib _ _
  have h24 : CodeExtends t5Lib24 t5Lib := he24_25
  have h23 : CodeExtends t5Lib23 t5Lib := codeExtends_trans he23_24 h24
  have h22 : CodeExtends t5Lib22 t5Lib := codeExtends_trans he22_23 h23
  have h21 : CodeExtends t5Lib21 t5Lib := codeExtends_trans he21_22 h22
  have h20 : CodeExtends t5Lib20 t5Lib := codeExtends_trans he20_21 h21
  have h19 : CodeExtends t5Lib19 t5Lib := codeExtends_trans he19_20 h20
  have h18 : CodeExtends t5Lib18 t5Lib := codeExtends_trans he18_19 h19
  have h17 : CodeExtends t5Lib17 t5Lib := codeExtends_trans he17_18 h18
  have h16 : CodeExtends t5Lib16 t5Lib := codeExtends_trans he16_17 h17
  have h15 : CodeExtends t5Lib15 t5Lib := codeExtends_trans he15_16 h16
  have h14 : CodeExtends t5Lib14 t5Lib := codeExtends_trans he14_15 h15
  have h13 : CodeExtends t5Lib13 t5Lib := codeExtends_trans he13_14 h14
  have h12 : CodeExtends t5Lib12 t5Lib := codeExtends_trans he12_13 h13
  have h11 : CodeExtends t5Lib11 t5Lib := codeExtends_trans he11_12 h12
  have h10 : CodeExtends t5Lib10 t5Lib := codeExtends_trans he10_11 h11
  have h9 : CodeExtends t5Lib9 t5Lib := codeExtends_trans he9_10 h10
  have h8 : CodeExtends t5Lib8 t5Lib := codeExtends_trans he8_9 h9
  have h7 : CodeExtends t5Lib7 t5Lib := codeExtends_trans he7_8 h8
  have h6 : CodeExtends t5Lib6 t5Lib := codeExtends_trans he6_7 h7
  have h5 : CodeExtends t5Lib5 t5Lib := codeExtends_trans he5_6 h6
  have h4 : CodeExtends t5Lib4 t5Lib := codeExtends_trans he4_5 h5
  have h3 : CodeExtends t5Lib3 t5Lib := codeExtends_trans he3_4 h4
  have h2 : CodeExtends t5Lib2 t5Lib := codeExtends_trans he2_3 h3
  have h1 : CodeExtends t5Lib1 t5Lib := codeExtends_trans he1_2 h2
  have h0_2 : CodeExtends t3Lib t5Lib2 := codeExtends_trans he0_1 he1_2
  have h0_4 : CodeExtends t3Lib t5Lib4 :=
    codeExtends_trans h0_2 (codeExtends_trans he2_3 he3_4)
  have hExtFB : CodeExtends fieldLib bstarLib :=
    codeExtends_trans codeExtends_fieldLib_cmnLib codeExtends_cmnLib_bstarLib
  have hExtFT : CodeExtends fieldLib t3Lib :=
    codeExtends_trans hExtFB codeExtends_bstarLib_t3Lib
  have hFld0 := fieldSpecs_mono_lib hExtFT (fieldSpecs_fieldLib cfg dataBits witBits)
  have hFld2 := fieldSpecs_mono_lib h0_2 hFld0
  have hFld4 := fieldSpecs_mono_lib h0_4 hFld0
  have sUfq1 := miniSubSpec_appendSubLib (dataBits := dataBits) (witBits := witBits)
    (lib := t3Lib) (sub := unpackFieldQueryCode)
    (UnpackFieldQueryPre cfg) (UnpackFieldQueryPost cfg)
    (fun a => ufqMem (a.getD 0 0) (a.getD 1 0))
    (fun a => ufqTime (a.getD 0 0) (a.getD 1 0))
    unpackFieldQuery_execOk
  have sEt2_2 := miniSubSpec_appendSubLib (dataBits := dataBits) (witBits := witBits)
    (lib := t5Lib1)
    (sub := evalT2PatAddrCode fieldOffs.offEvalDeg30)
    (EvalT2PatAddrPre cfg) (EvalT2PatAddrPost cfg dataBits)
    (fun a => et2Mem (a.getD 1 0) (a.getD 4 0))
    (fun a => et2Time (a.getD 1 0) (a.getD 4 0))
    (evalT2PatAddr_execOk hFld2.specEvalDeg30)
  have sTsq3 := miniSubSpec_appendSubLib (dataBits := dataBits) (witBits := witBits)
    (lib := t5Lib2) (sub := t5StageQueriesCode)
    (T5StageQueriesPre cfg) (T5StageQueriesPost cfg)
    (fun a => tsqMem (a.getD 0 0)) (fun a => tsqTime (a.getD 0 0)) t5StageQueries_execOk
  have sEtsr4 := miniSubSpec_appendSubLib (dataBits := dataBits) (witBits := witBits)
    (lib := t5Lib3)
    (sub := evalT5StageRuleCode fieldOffs.offGfMul)
    (EvalT5StageRulePre cfg) (EvalT5StageRulePost cfg)
    (fun a => etsrMem (a.getD 1 0)) (fun a => etsrTime (a.getD 1 0))
    (evalT5StageRule_execOk hFld4.specGfMul)
  have sConst5 := miniSubSpec_appendSubLib (dataBits := dataBits) (witBits := witBits)
    (lib := t5Lib4) (sub := qbConstBECode)
    (fun _ a => QBConstBEPre cfg a) (fun m0 a m' r' => QBConstBEPost cfg m0 m' a r')
    (fun a => qbConstBEMem (a.getD 0 0)) (fun a => qbConstBETime (a.getD 0 0)) qbConstBE_execOk
  have sCopy6 := miniSubSpec_appendSubLib (dataBits := dataBits) (witBits := witBits)
    (lib := t5Lib5) (sub := qbCopyPadCode)
    (QBCopyPadPre cfg) (fun m0 a m' r' => QBCopyPadPost cfg m0 m' a r')
    (fun a => qbCopyPadMem (a.getD 2 0) (a.getD 4 0)) (fun a => qbCopyPadTime (a.getD 2 0))
    qbCopyPad_execOk
  have sGate7 := miniMutSubSpec_appendSubLib (dataBits := dataBits) (witBits := witBits)
    (lib := t5Lib6) (sub := qbGateCode)
    builderMutOf (QBGatePre cfg) (QBGatePost cfg) (fun _ => qbGateMem) (fun _ => qbGateTime)
    qbGate_execOk
  have sGate8 := miniMutSubSpec_mono_lib he7_8 sGate7
  have sMux8 := miniMutSubSpec_appendSubLib (dataBits := dataBits) (witBits := witBits)
    (lib := t5Lib7) (sub := qbMuxCode t5Lib6.length)
    builderMutOf (QBMuxPre cfg) (QBMuxPost cfg) (fun _ => qbMuxMem) (fun _ => qbMuxTime)
    (qbMux_execOk sGate8)
  have sGate9 := miniMutSubSpec_mono_lib he8_9 sGate8
  have sFold9 := miniMutSubSpec_appendSubLib (dataBits := dataBits) (witBits := witBits)
    (lib := t5Lib8) (sub := qbFoldCode t5Lib6.length)
    builderMutOf (QBFoldPre cfg) (QBFoldPost cfg)
    (fun a => qbFoldMem (a.getD 4 0)) (fun a => qbFoldTime (a.getD 4 0)) (qbFold_execOk sGate9)
  have sGate10 := miniMutSubSpec_mono_lib he9_10 sGate9
  have sFold10 := miniMutSubSpec_mono_lib he9_10 sFold9
  have sEq10 := miniMutSubSpec_appendSubLib (dataBits := dataBits) (witBits := witBits)
    (lib := t5Lib9)
    (sub := qbEqVecCode t5Lib6.length t5Lib8.length) builderMutOf (QBEqVecPre cfg) (QBEqVecPost cfg)
    (fun a => qbEqVecMem (a.getD 5 0)) (fun a => qbEqVecTime (a.getD 5 0))
    (qbEqVec_execOk sGate10 sFold10)
  have sConst11 := miniSubSpec_mono_lib (codeExtends_trans he5_6 (codeExtends_trans he6_7
    (codeExtends_trans he7_8 (codeExtends_trans he8_9 (codeExtends_trans he9_10 he10_11)))))
    sConst5
  have sGate11 := miniMutSubSpec_mono_lib he10_11 sGate10
  have sFold11 := miniMutSubSpec_mono_lib he10_11 sFold10
  have sEq11 := miniMutSubSpec_mono_lib he10_11 sEq10
  have sEqC11 := miniMutSubSpec_appendSubLib (dataBits := dataBits) (witBits := witBits)
    (lib := t5Lib10)
    (sub := qbEqConstBECode t5Lib4.length t5Lib9.length) builderMutOf
    (QBEqConstBEPre cfg) (QBEqConstBEPost cfg)
    (fun a => qbEqConstBEMem (a.getD 4 0)) (fun a => qbEqConstBETime (a.getD 4 0))
    (qbEqConstBE_execOk sConst11 sEq11)
  have sGate12 := miniMutSubSpec_mono_lib he11_12 sGate11
  have sLt12 := miniMutSubSpec_appendSubLib (dataBits := dataBits) (witBits := witBits)
    (lib := t5Lib11) (sub := qbLtVecBECode t5Lib6.length)
    builderMutOf (QBLtVecBEPre cfg) (QBLtVecBEPost cfg)
    (fun a => qbLtVecBEMem (a.getD 5 0)) (fun a => qbLtVecBETime (a.getD 5 0))
    (qbLtVecBE_execOk sGate12)
  have sGate13 := miniMutSubSpec_mono_lib he12_13 sGate12
  have sLt13 := miniMutSubSpec_mono_lib he12_13 sLt12
  have sAdd13 := miniMutSubSpec_appendSubLib (dataBits := dataBits) (witBits := witBits)
    (lib := t5Lib12)
    (sub := qbAddVecCInBECode t5Lib6.length) builderMutOf (QBAddVecCInPre cfg) (QBAddVecCInPost cfg)
    (fun a => qbAddVecMem (a.getD 5 0)) (fun a => qbAddVecTime (a.getD 5 0))
    (qbAddVecCInBE_execOk sGate13)
  have sGate14 := miniMutSubSpec_mono_lib he13_14 sGate13
  have sAdd14 := miniMutSubSpec_mono_lib he13_14 sAdd13
  have sSub14 := miniMutSubSpec_appendSubLib (dataBits := dataBits) (witBits := witBits)
    (lib := t5Lib13)
    (sub := qbSubVecBECode t5Lib6.length t5Lib12.length) builderMutOf
    (QBSubVecBEPre cfg) (QBSubVecBEPost cfg)
    (fun a => qbSubVecMem (a.getD 5 0)) (fun a => qbSubVecTime (a.getD 5 0))
    (qbSubVecBE_execOk sGate14 sAdd14)
  have sConst15 := miniSubSpec_mono_lib (codeExtends_trans he11_12 (codeExtends_trans he12_13
    (codeExtends_trans he13_14 he14_15))) sConst11
  have sGate15 := miniMutSubSpec_mono_lib he14_15 sGate14
  have sAdd15 := miniMutSubSpec_mono_lib he14_15 sAdd14
  have sAddC15 := miniMutSubSpec_appendSubLib (dataBits := dataBits) (witBits := witBits)
    (lib := t5Lib14)
    (sub := qbAddConstBECode t5Lib4.length t5Lib12.length) builderMutOf
    (QBAddConstBEPre cfg) (QBAddConstBEPost cfg)
    (fun a => qbAddConstMem (a.getD 4 0)) (fun a => qbAddConstTime (a.getD 4 0))
    (qbAddConstBE_execOk sConst15 sAdd15)
  have sCopy16 := miniSubSpec_mono_lib (codeExtends_trans he6_7 (codeExtends_trans he7_8
    (codeExtends_trans he8_9 (codeExtends_trans he9_10 (codeExtends_trans he10_11
    (codeExtends_trans he11_12 (codeExtends_trans he12_13 (codeExtends_trans he13_14
    (codeExtends_trans he14_15 he15_16))))))))) sCopy6
  have sGate16 := miniMutSubSpec_mono_lib he15_16 sGate15
  have sAdd16 := miniMutSubSpec_mono_lib he15_16 sAdd15
  have sMulC16 := miniMutSubSpec_appendSubLib (dataBits := dataBits) (witBits := witBits)
    (lib := t5Lib15)
    (sub := qbMulConstBECode t5Lib5.length t5Lib12.length) builderMutOf
    (QBMulConstBEPre cfg) (QBMulConstBEPost cfg)
    (fun a => qbMulConstMem (a.getD 4 0)) (fun a => qbMulConstTime (a.getD 4 0))
    (qbMulConstBE_execOk sCopy16 sAdd16)
  have sGate17 := miniMutSubSpec_mono_lib he16_17 sGate16
  have sFold17 := miniMutSubSpec_mono_lib (codeExtends_trans he11_12 (codeExtends_trans he12_13
    (codeExtends_trans he13_14 (codeExtends_trans he14_15 (codeExtends_trans he15_16 he16_17)))))
    sFold11
  have sEqC17 := miniMutSubSpec_mono_lib (codeExtends_trans he11_12 (codeExtends_trans he12_13
    (codeExtends_trans he13_14 (codeExtends_trans he14_15 (codeExtends_trans he15_16 he16_17)))))
    sEqC11
  have sSel17 := miniMutSubSpec_appendSubLib (dataBits := dataBits) (witBits := witBits)
    (lib := t5Lib16)
    (sub := qbSelectArrCode t5Lib6.length t5Lib8.length t5Lib10.length) builderMutOf
    (QBSelectArrPre cfg) (QBSelectArrPost cfg)
    (fun a => qbSelectMem (a.getD 4 0) (a.getD 6 0))
    (fun a => qbSelectTime (a.getD 4 0) (a.getD 6 0))
    (qbSelectArr_execOk sGate17 sFold17 sEqC17)
  have sConst18 := miniSubSpec_mono_lib (codeExtends_trans he15_16 (codeExtends_trans he16_17
    he17_18)) sConst15
  have sGate18 := miniMutSubSpec_mono_lib he17_18 sGate17
  have sLt18 := miniMutSubSpec_mono_lib (codeExtends_trans he13_14 (codeExtends_trans he14_15
    (codeExtends_trans he15_16 (codeExtends_trans he16_17 he17_18)))) sLt13
  have sMask18 := miniMutSubSpec_appendSubLib (dataBits := dataBits) (witBits := witBits)
    (lib := t5Lib17)
    (sub := qbMaskFoldCode t5Lib4.length t5Lib6.length t5Lib11.length) builderMutOf
    (QBMaskFoldPre cfg) (QBMaskFoldPost cfg)
    (fun a => qbMaskFoldMem (a.getD 4 0) (a.getD 6 0))
    (fun a => qbMaskFoldTime (a.getD 4 0) (a.getD 6 0))
    (qbMaskFold_execOk sConst18 sGate18 sLt18)
  have sAddC19 := miniMutSubSpec_mono_lib (codeExtends_trans he15_16 (codeExtends_trans he16_17
    (codeExtends_trans he17_18 he18_19))) sAddC15
  have sSel19 := miniMutSubSpec_mono_lib (codeExtends_trans he17_18 he18_19) sSel17
  have sEnt19 := miniMutSubSpec_appendSubLib (dataBits := dataBits) (witBits := witBits)
    (lib := t5Lib18)
    (sub := qbEntFoldCode t5Lib14.length t5Lib16.length) builderMutOf
    (QBEntFoldPre cfg) (QBEntFoldPost cfg)
    (fun a => qbEntFoldMem (a.getD 4 0) (a.getD 6 0) (a.getD 7 0))
    (fun a => qbEntFoldTime (a.getD 4 0) (a.getD 6 0) (a.getD 7 0))
    (qbEntFold_execOk (_qbEqVecOff := t5Lib9.length) sAddC19 sSel19)
  have sGate20 := miniMutSubSpec_mono_lib (codeExtends_trans he18_19 he19_20) sGate18
  have sEqC20 := miniMutSubSpec_mono_lib (codeExtends_trans he17_18 (codeExtends_trans he18_19
    he19_20)) sEqC17
  have sMux20 := miniMutSubSpec_mono_lib (codeExtends_trans he8_9 (codeExtends_trans he9_10
    (codeExtends_trans he10_11 (codeExtends_trans he11_12 (codeExtends_trans he12_13
    (codeExtends_trans he13_14 (codeExtends_trans he14_15 (codeExtends_trans he15_16
    (codeExtends_trans he16_17 (codeExtends_trans he17_18 (codeExtends_trans he18_19
    he19_20))))))))))) sMux8
  have sWt20 := miniMutSubSpec_appendSubLib (dataBits := dataBits) (witBits := witBits)
    (lib := t5Lib19)
    (sub := qbWtFoldCode t5Lib10.length t5Lib7.length t5Lib6.length) builderMutOf
    (QBWtFoldPre cfg) (QBWtFoldPost cfg)
    (fun a => qbWtFoldMem (a.getD 4 0) (a.getD 9 0))
    (fun a => qbWtFoldTime (a.getD 4 0) (a.getD 9 0))
    (qbWtFold_execOk sGate20 sEqC20 sMux20)
  have sGate21 := miniMutSubSpec_mono_lib he20_21 sGate20
  have sLt21 := miniMutSubSpec_mono_lib (codeExtends_trans he18_19 (codeExtends_trans he19_20
    he20_21)) sLt18
  have sSub21 := miniMutSubSpec_mono_lib (codeExtends_trans he14_15 (codeExtends_trans he15_16
    (codeExtends_trans he16_17 (codeExtends_trans he17_18 (codeExtends_trans he18_19
    (codeExtends_trans he19_20 he20_21)))))) sSub14
  have sAdd21 := miniMutSubSpec_mono_lib (codeExtends_trans he16_17 (codeExtends_trans he17_18
    (codeExtends_trans he18_19 (codeExtends_trans he19_20 he20_21)))) sAdd16
  have sEq21 := miniMutSubSpec_mono_lib (codeExtends_trans he11_12 (codeExtends_trans he12_13
    (codeExtends_trans he13_14 (codeExtends_trans he14_15 (codeExtends_trans he15_16
    (codeExtends_trans he16_17 (codeExtends_trans he17_18 (codeExtends_trans he18_19
    (codeExtends_trans he19_20 he20_21))))))))) sEq11
  have sSH21 := miniMutSubSpec_appendSubLib (dataBits := dataBits) (witBits := witBits)
    (lib := t5Lib20)
    (sub := qbStepHeadCode t5Lib6.length t5Lib11.length t5Lib13.length t5Lib12.length
      t5Lib9.length)
    builderMutOf (QBStepHeadPre cfg) (QBStepHeadPost cfg)
    (fun a => qbStepHeadMem (a.getD 8 0)) (fun a => qbStepHeadTime (a.getD 8 0))
    (qbStepHead_execOk sGate21 sLt21 sSub21 sAdd21 sEq21)
  have sGate22 := miniMutSubSpec_mono_lib he21_22 sGate21
  have sEqC22 := miniMutSubSpec_mono_lib (codeExtends_trans he20_21 he21_22) sEqC20
  have sLt22 := miniMutSubSpec_mono_lib he21_22 sLt21
  have sEq22 := miniMutSubSpec_mono_lib he21_22 sEq21
  have sSub22 := miniMutSubSpec_mono_lib he21_22 sSub21
  have sAdd22 := miniMutSubSpec_mono_lib he21_22 sAdd21
  have sSel22 := miniMutSubSpec_mono_lib (codeExtends_trans he19_20 (codeExtends_trans he20_21
    he21_22)) sSel19
  have sTS22 := miniMutSubSpec_appendSubLib (dataBits := dataBits) (witBits := witBits)
    (lib := t5Lib21)
    (sub := qbTapeSymCode t5Lib6.length t5Lib10.length t5Lib11.length t5Lib9.length t5Lib13.length
      t5Lib12.length t5Lib16.length)
    builderMutOf (QBTapeSymPre cfg) (QBTapeSymPost cfg)
    (fun a => qbTapeSymMem (a.getD 7 0) (a.getD 9 0))
    (fun a => qbTapeSymTime (a.getD 7 0) (a.getD 9 0))
    (qbTapeSym_execOk sGate22 sEqC22 sLt22 sEq22 sSub22 sAdd22 sSel22)
  have hQB22 : QBuildSpecs t5Lib22 t5QBOffs cfg dataBits witBits :=
    ⟨miniSubSpec_mono_lib (codeExtends_trans he18_19 (codeExtends_trans he19_20
      (codeExtends_trans he20_21 he21_22))) sConst18,
     miniSubSpec_mono_lib (codeExtends_trans he16_17 (codeExtends_trans he17_18
      (codeExtends_trans he18_19 (codeExtends_trans he19_20
      (codeExtends_trans he20_21 he21_22))))) sCopy16,
     sGate22,
     miniMutSubSpec_mono_lib (codeExtends_trans he20_21 he21_22) sMux20,
     miniMutSubSpec_mono_lib (codeExtends_trans he17_18 (codeExtends_trans he18_19
      (codeExtends_trans he19_20 (codeExtends_trans he20_21 he21_22)))) sFold17,
     sEq22, sEqC22, sLt22, sAdd22, sSub22,
     miniMutSubSpec_mono_lib (codeExtends_trans he19_20 (codeExtends_trans he20_21 he21_22))
      sAddC19,
     miniMutSubSpec_mono_lib (codeExtends_trans he16_17 (codeExtends_trans he17_18
      (codeExtends_trans he18_19 (codeExtends_trans he19_20
      (codeExtends_trans he20_21 he21_22))))) sMulC16,
     sSel22,
     miniMutSubSpec_mono_lib (codeExtends_trans he18_19 (codeExtends_trans he19_20
      (codeExtends_trans he20_21 he21_22))) sMask18,
     miniMutSubSpec_mono_lib (codeExtends_trans he19_20 (codeExtends_trans he20_21 he21_22))
      sEnt19,
     miniMutSubSpec_mono_lib (codeExtends_trans he20_21 he21_22) sWt20,
     miniMutSubSpec_mono_lib he21_22 sSH21, sTS22⟩
  have hQB23 := qBuildSpecs_mono_lib he22_23 hQB22
  have sBuild23 := miniSubSpec_appendSubLib (dataBits := dataBits) (witBits := witBits)
    (lib := t5Lib22) (sub := buildQStepCircuitCode t5QBOffs)
    (fun _ a => QBuildQStepPre cfg a) (fun m0 a m' r' => QBuildQStepPost cfg m0 m' a r')
    (fun a => qbBuildMem (a.getD 0 0)) (fun a => qbBuildTime (a.getD 0 0))
    (buildQStepCircuit_execOk t5QBOffs hQB23)
  have sEmit24 := miniMutSubSpec_appendSubLib (dataBits := dataBits) (witBits := witBits)
    (lib := t5Lib23) (sub := tsEmitFoldedBivarCode)
    tsEmitMutOf (TSEmitPre cfg) (TSEmitPost cfg)
    (fun a => tsEmitMem (a.getD 2 0)) (fun a => tsEmitTime (a.getD 2 0))
    tsEmitFoldedBivar_execOk
  have sBuild25 := miniSubSpec_mono_lib (codeExtends_trans he23_24 he24_25) sBuild23
  have sEmit25 := miniMutSubSpec_mono_lib he24_25 sEmit24
  have sSched := miniSubSpec_appendSubLib (dataBits := dataBits) (witBits := witBits)
    (lib := t5Lib24)
    (sub := t5ScheduleCode t5Lib22.length t5Lib23.length)
    (fun _ => T5SchedulePre cfg) (T5SchedulePost cfg)
    (fun a => t5Mem (a.getD 0 0)) (fun a => t5Time (a.getD 0 0))
    (t5Schedule_execOk sBuild25 sEmit25)
  exact ⟨miniSubSpec_mono_lib h1 sUfq1,
   miniSubSpec_mono_lib h2 sEt2_2,
   miniSubSpec_mono_lib h3 sTsq3,
   miniSubSpec_mono_lib h4 sEtsr4,
   qBuildSpecs_mono_lib h22 hQB22,
   sBuild25, sEmit25, sSched⟩

end T5LibAssembly

end Superlinear.ComputationBridge.T5ScheduleLib

