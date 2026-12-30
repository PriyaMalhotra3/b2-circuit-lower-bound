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

public import Superlinear.ComputationBridge.TransferT4Base
public import Superlinear.ComputationBridge.UniversalNPAndDiag
public import ModelTransfer.T1Field
public import ModelTransfer.T1T3Glue
public import ModelTransfer.T4CircuitTransfer
public import ModelTransfer.T5Multilinear
import ModelTransfer.T2Predicate
import ModelTransfer.T3LocalDecode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete `T4` / `T1–T5` Bridge Verification (`TransferBridgeProp`)

Proves `TransferT4BridgeHyp computationLangs` unconditionally from the concrete definitions in
`Superlinear.ComputationBridge.UniversalNPAndDiag` and `TransferT4Base`, exporting:
- `transferT4BridgeHyp_proved : TransferT4BridgeHyp computationLangs`
- `transferBridgeProp_proved : Superlinear.TransferBridgeProp computationLangs`
-/

@[expose] public section

namespace Superlinear.ComputationBridge

open ModelTransfer Polynomial

section TransferVerifierBridge

local instance t4LogQ_neZero (M : ℕ) : NeZero (t4LogQ M) :=
  ⟨Nat.ne_of_gt (t4LogQ_pos M)⟩

private lemma t4N_eq (M : ℕ) : M / 2 = t4N M := rfl

private abbrev payToHalf {M : ℕ} (pay : Fin (t4N M) → Bool) : Fin (M / 2) → Bool :=
  fun idx => pay (Fin.cast (t4N_eq M) idx)

private lemma readFinBE_payToHalf (M len off : ℕ) (pay : Fin (t4N M) → Bool) :
    readFinBE (payToHalf pay) len off = readFinBE pay len off := rfl

private lemma finRange_all_payToHalf (M a : ℕ) (pay : Fin (t4N M) → Bool) :
    ((List.finRange (M / 2)).all fun idx =>
      if a ≤ idx.val then !payToHalf pay idx else true) =
    ((List.finRange (t4N M)).all fun idx =>
      if a ≤ idx.val then !pay idx else true) := rfl

private lemma list_getD_mid {α : Type*} (d : α) :
    ∀ (pre mid suf : List α) (i : ℕ) (hi : i < mid.length),
      (pre ++ mid ++ suf).getD (pre.length + i) d = mid[i]'hi
  | [], [], _, i, hi => absurd hi (Nat.not_lt_zero _)
  | [], _ :: _, _, 0, _ => rfl
  | [], _ :: xs, suf, i + 1, hi => list_getD_mid d [] xs suf i (Nat.lt_of_succ_lt_succ hi)
  | _ :: xs, mid, suf, i, hi => by
    rw [List.cons_append, List.cons_append, List.length_cons, Nat.succ_add]
    exact list_getD_mid d xs mid suf i hi

private lemma list_append_34 {α : Type*} (a b c d : List α) :
    a ++ (b ++ c) ++ d = a ++ b ++ (c ++ d) := by
  simp only [List.append_assoc]

private lemma list_append_4 {α : Type*} (a b c d : List α) :
    a ++ (b ++ c) ++ d = (a ++ b) ++ c ++ d := by
  simp only [List.append_assoc]

private lemma foldl_prefix_preserves {α β : Type*} (pfx : List α)
    (step : List α → β → List α)
    (hstep : ∀ acc x, (∃ s, acc = pfx ++ s) → ∃ s, step acc x = pfx ++ s)
    (xs : List β) (init : List α) (hinit : ∃ s, init = pfx ++ s) :
    ∃ s, xs.foldl step init = pfx ++ s := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons x xs ih => exact ih (step init x) (hstep init x hinit)

private lemma foldl_fst_prefix_preserves {α β γ : Type*} (pfx : List α)
    (step : List α × γ → β → List α × γ)
    (hstep : ∀ acc x, (∃ s, acc.1 = pfx ++ s) → ∃ s, (step acc x).1 = pfx ++ s)
    (xs : List β) (init : List α × γ) (hinit : ∃ s, init.1 = pfx ++ s) :
    ∃ s, (xs.foldl step init).1 = pfx ++ s := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons x xs ih => exact ih (step init x) (hstep init x hinit)

private lemma t5Schedule_prefix_base (k : ℕ) :
    ∃ suf : List T5StageOp,
      t5Schedule k = [T5StageOp.constBool false, T5StageOp.constBool true] ++ suf := by
  unfold t5Schedule
  generalize buildQStepCircuit k = q
  dsimp only
  let pfx : List T5StageOp := [T5StageOp.constBool false, T5StageOp.constBool true]
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 2 * (k + 1) + (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let b := 2 * lHalf
  let stepGates := q.1
  let outWire := q.2
  let baseOps : List T5StageOp := pfx ++ (List.range lHalf).map T5StageOp.inputVar
  let emitFoldedBivar : List T5StageOp → ℕ → ℕ → Bool → Bool → Bool → Bool →
      List T5StageOp × ℕ := fun ops j1 j2 t0 t1 t2 t3 =>
    let ops1 := ops ++ [T5StageOp.bivar j1 j2 t0 t1 t2 t3]
    let ops2 := (List.range lHalf).foldl
      (fun cur i => cur ++ [T5StageOp.coordFold (cur.length - 1) i lHalf]) ops1
    (ops2, ops2.length - 1)
  let wireStage : ℕ → ℕ := fun w =>
    if w < 2 + lHalf then w
    else (2 + lHalf) + (w - (2 + lHalf) + 1) * (1 + lHalf) - 1
  let opsAfterGates := stepGates.foldl (fun (ops : List T5StageOp) g =>
    (emitFoldedBivar ops (wireStage g.in1) (wireStage g.in2)
      g.tt00 g.tt01 g.tt10 g.tt11).1) baseOps
  let reach0 := wireStage outWire
  let uStart := 2 * k
  let vStart := 2 * k + cfgBits
  let wStart := 2 * k + 2 * cfgBits
  let swapVW := (List.range b).map fun idx =>
    if vStart ≤ idx ∧ idx < wStart then wStart + (idx - vStart)
    else if wStart ≤ idx ∧ idx < lHalf then vStart + (idx - wStart)
    else idx
  let swapUW := (List.range b).map fun idx =>
    if uStart ≤ idx ∧ idx < vStart then wStart + (idx - uStart)
    else if wStart ≤ idx ∧ idx < lHalf then uStart + (idx - wStart)
    else idx
  let reachStep : List T5StageOp × ℕ → ℕ → List T5StageOp × ℕ := fun st _ =>
    let ops0 := st.1
    let rStage := st.2
    let leftSt := ops0.length
    let ops1 := ops0 ++ [T5StageOp.rebind rStage swapVW]
    let rightSt := ops1.length
    let ops2 := ops1 ++ [T5StageOp.rebind rStage swapUW]
    let (ops3, prodSt) := emitFoldedBivar ops2 leftSt rightSt false false false true
    (List.range cfgBits).foldl (fun (stW : List T5StageOp × ℕ) c =>
      let o0 := stW.1
      let curSt := stW.2
      let p0 := o0.length
      let o1 := o0 ++ [T5StageOp.project curSt (wStart + c) false]
      let p1 := o1.length
      let o2 := o1 ++ [T5StageOp.project curSt (wStart + c) true]
      emitFoldedBivar o2 p0 p1 false true true true) (ops3, prodSt)
  let opsAfterReach := (List.range (k + 1)).foldl reachStep (opsAfterGates, reach0)
  let opsAfterU := (List.range cfgBits).foldl (fun ops c =>
    ops ++ [T5StageOp.project (ops.length - 1) (uStart + c) false])
    (opsAfterReach.1 ++ [T5StageOp.project opsAfterReach.2 uStart false])
  let opsAfterV := (List.range cfgBits).foldl (fun ops c =>
    if c = 0 then ops
    else ops ++ [T5StageOp.project (ops.length - 1) (vStart + c) false])
    (opsAfterU ++ [T5StageOp.project (opsAfterU.length - 1) vStart true])
  let opsFinal := (List.range k).foldl (fun ops j =>
    ops ++ [T5StageOp.xorElim (ops.length - 1) (k + j)]) opsAfterV
  have happ : ∀ (ops more : List T5StageOp),
      (∃ s, ops = pfx ++ s) → ∃ s, ops ++ more = pfx ++ s := by
    rintro ops more ⟨s, rfl⟩
    exact ⟨s ++ more, List.append_assoc pfx s more⟩
  have hemit : ∀ (ops : List T5StageOp) (j1 j2 : ℕ) (t0 t1 t2 t3 : Bool),
      (∃ s, ops = pfx ++ s) →
      ∃ s, (emitFoldedBivar ops j1 j2 t0 t1 t2 t3).1 = pfx ++ s := by
    intro ops j1 j2 t0 t1 t2 t3 hops
    exact foldl_prefix_preserves pfx _ (fun acc _ ha => happ acc _ ha)
      (List.range lHalf) _ (happ ops _ hops)
  have h1 : ∃ s, opsAfterGates = pfx ++ s :=
    foldl_prefix_preserves pfx _ (fun acc g ha => hemit acc _ _ _ _ _ _ ha)
      stepGates baseOps ⟨_, rfl⟩
  have h2 : ∃ s, opsAfterReach.1 = pfx ++ s :=
    foldl_fst_prefix_preserves pfx reachStep (fun acc _ ha => by
      dsimp only [reachStep]
      have ha3 : ∃ s, (emitFoldedBivar (acc.1 ++ [T5StageOp.rebind acc.2 swapVW] ++
          [T5StageOp.rebind acc.2 swapUW]) acc.1.length
          (acc.1 ++ [T5StageOp.rebind acc.2 swapVW]).length false false false true).1 =
          pfx ++ s :=
        hemit _ _ _ false false false true (happ _ _ (happ _ _ ha))
      exact foldl_fst_prefix_preserves pfx _ (fun stW c hstW =>
        hemit _ _ _ false true true true (happ _ _ (happ _ _ hstW)))
        (List.range cfgBits) _ ha3)
      (List.range (k + 1)) (opsAfterGates, reach0) h1
  have h3 : ∃ s, opsAfterU = pfx ++ s :=
    foldl_prefix_preserves pfx _ (fun acc _ ha => happ acc _ ha)
      (List.range cfgBits) _ (happ _ _ h2)
  have h4 : ∃ s, opsAfterV = pfx ++ s :=
    foldl_prefix_preserves pfx _ (fun acc c ha => by
      split_ifs <;> [exact ha; exact happ acc _ ha])
      (List.range cfgBits) _ (happ _ _ h3)
  have h5 : ∃ s, opsFinal = pfx ++ s :=
    foldl_prefix_preserves pfx _ (fun acc _ ha => happ acc _ ha)
      (List.range k) opsAfterV h4
  exact h5

private lemma t5Schedule_two_le (k : ℕ) : 2 ≤ (t5Schedule k).length := by
  obtain ⟨suf, hs⟩ := t5Schedule_prefix_base k
  rw [hs]
  simp

private lemma t5Poly_zero (k m : ℕ) [NeZero m] : t5Poly k m 0 = 0 := by
  obtain ⟨suf, hs⟩ := t5Schedule_prefix_base k
  rw [t5Poly_eq_of_ops k m hs 0, evalT5OpsList_prefix_getD _ m
    [T5StageOp.constBool false, T5StageOp.constBool true] suf 0 (by simp)]
  simp [evalT5OpsList, evalT5OpsStep, evalT5OpPoly, ModelTransfer.boolToField]

private lemma t5Poly_one (k m : ℕ) [NeZero m] : t5Poly k m 1 = 1 := by
  obtain ⟨suf, hs⟩ := t5Schedule_prefix_base k
  rw [t5Poly_eq_of_ops k m hs 1, evalT5OpsList_prefix_getD _ m
    [T5StageOp.constBool false, T5StageOp.constBool true] suf 1 (by simp)]
  simp [evalT5OpsList, evalT5OpsStep, evalT5OpPoly, ModelTransfer.boolToField]

private lemma t4Target_zero (M : ℕ) (x : Fin (t4B M) → ConcreteGF (t4M M)) (c : Fin (t4M M)) :
    t4Target M ⟨0, lt_of_lt_of_le (by decide : 0 < 2) (t5Schedule_two_le (t4K M))⟩ x c =
      false := by
  have : NeZero (t4M M) := t4M_neZero M
  unfold t4Target
  dsimp only
  rw [t5Poly_zero, map_zero, ← natToGF_zero (t4M M),
    gfToFin_natToGF (Nat.pow_pos (by decide : 0 < 2))]
  simp

private lemma t4Target_one_zero (M : ℕ) (x : Fin (t4B M) → ConcreteGF (t4M M)) :
    t4Target M ⟨1, lt_of_lt_of_le (by decide : 1 < 2) (t5Schedule_two_le (t4K M))⟩ x
      ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 40) (t4M_pos M)⟩ = true := by
  have : NeZero (t4M M) := t4M_neZero M
  have h1 : 1 < 2 ^ t4M M := Nat.one_lt_pow (NeZero.ne (t4M M)) (by decide)
  unfold t4Target
  dsimp only
  rw [t5Poly_one, map_one, ← natToGF_one (t4M M), gfToFin_natToGF h1]
  decide

private structure T4Asymp (M : ℕ) : Prop where
  hM4 : 4 ≤ M
  hn64 : 64 ≤ t4N M
  hK_pos : 1 ≤ t4K M
  hK200 : (t4K M + 2) ^ 200 ≤ 3 ^ 200 * M
  hJ_pos : 1 ≤ t4J M
  hJ_le : t4J M ≤ 100000 * (t4K M + 2) ^ 4
  hb_le : t4B M ≤ 100 * (t4K M + 2)
  hm_pos : 1 ≤ t4M M
  hb_pos : 1 ≤ t4B M
  ha_pos : 1 ≤ t4A M
  ha_eq : t4A M = (t4B M + 1) * t4M M
  hT_pos : 1 ≤ t4T M
  hDm : t4D M < 2 ^ t4M M
  hrec_le : 1 + t4N M + t4J M * t4RecBits M ≤ M
  hmode0_len : t4JReqBits M + t4CoordBits M + t4B M * t4M M ≤ t4N M
  hjBlk_pow : t4D M + 1 < 2 ^ t4JBlkBits M
  htPos_pow : t4WT M + t4WH M < 2 ^ t4TPosBits M
  hdens_pow : 128 * M ^ 4 < 2 ^ t4DensBits M
  hjReq_pow : t4J M < 2 ^ t4JReqBits M
  hcoord_pow : t4M M < 2 ^ t4CoordBits M
  ha_Q : t4A M + 2 ≤ t4Q M
  htbl_Q31 : t4TblEntries M + 2 ≤ (t4Q M) ^ 31
  hE_size : ∀ s ≤ Nat.floor ((M : ℝ) ^ ((3 : ℝ) / 2)),
    2 * t4HIdx M +
      (2 * t4M M * (s + 1) + 25 * t4M M ^ 2 + 3 * t4M M + 4) * (2 * t4HIdx M + 4) ≤ t4D M
  hreal_Fq : ((M + 2 : ℕ) : ℝ) ^ 40 ≤ ((2 ^ t4M M : ℕ) : ℝ)
  hreal_NL : ((M + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ t4L M
  hgapR : (1 / (M : ℝ) ^ 4) ≤
    2 * (1 / ((t4D M + 1 : ℕ) : ℝ) - 2 / ((M + 2 : ℕ) : ℝ) ^ 12) /
      ((t4WT M + t4WH M : ℕ) : ℝ)
  hq1R : (1 : ℝ) / ((2 ^ t4M M : ℕ) : ℝ) ≤
    min (((1 / (M : ℝ) ^ 4) / 128) / 2) ((1 / (M : ℝ) ^ 4) / 8)
  hq2R : 2 * (t4B M : ℝ) / ((2 ^ t4M M : ℕ) : ℝ) ≤ (1 / (M : ℝ) ^ 4) ^ 2 / 32
  ht6R : 4 / (((2 ^ t4M M : ℕ) : ℝ) * ((1 / (M : ℝ) ^ 4) / 128) ^ 2) +
    64 / (((2 ^ t4M M : ℕ) : ℝ) * (1 / (M : ℝ) ^ 4) ^ 2) +
    (32 * (1 / (M : ℝ) ^ 4)⁻¹ ^ 2 * (2 * (t4B M : ℝ))) / (((2 ^ t4M M : ℕ) : ℝ) - 1) ≤
    (1 : ℝ) / 64
  hunionR : (1 : ℝ) * ((2 ^ t4M M : ℕ) : ℝ) ^ t4B M * ((2 : ℝ)⁻¹) ^ (2 * t4T M) < 1
  hwit : (t4J M * t4TblEntries M * 2 ^ 31 + M + 1) *
    (t4M M + t3CertStride (t4M M) (2 * t4B M) (t4T M) (t4D M)) ≤ transferWitBound M
  htime : transferWitBound M ≤ transferTimeBound M

private lemma t4Asymp_exists : ∃ M₁ : ℕ, ∀ M ≥ M₁, T4Asymp M := by
  obtain ⟨M₁, hM₁⟩ := t4_asymptotic_bounds
  refine ⟨M₁, fun M hM => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩ := hM₁ M hM
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩

private lemma t4DensBits_eq (M : ℕ) :
    Nat.clog 2 (128 * M * M * M * M + 2) = t4DensBits M := by
  unfold t4DensBits
  congr 1
  ring

private lemma t4RecBits_pos (M : ℕ) : 1 ≤ t4RecBits M := by
  unfold t4RecBits
  omega

private lemma t4Q_pos (M : ℕ) : 1 ≤ t4Q M := by
  unfold t4Q
  exact Nat.one_le_pow _ 2 (by decide)

private lemma t4TrialBits_pos (M : ℕ) : 1 ≤ t4TrialBits M := by
  unfold t4TrialBits
  have hm := t4M_pos M
  have hb := t4B_pos M
  nlinarith

private def t4PadInput (M : ℕ) (mode : Bool) (pay : Fin (t4N M) → Bool)
    (pbits : Fin (t4J M) → Fin (t4RecBits M) → Bool) : Fin M → Bool := fun idx =>
  if _h0 : idx.val = 0 then mode
  else if h1 : idx.val < 1 + t4N M then pay ⟨idx.val - 1, by omega⟩
  else if h2 : idx.val < 1 + t4N M + t4J M * t4RecBits M then
    ModelTransfer.packParams pbits ⟨idx.val - (1 + t4N M), by omega⟩
  else false

private def t4PinMap (M : ℕ) (_hrec : 1 + (t4N M + t4J M * t4RecBits M) ≤ M) :
    Fin M → Fin (1 + (t4N M + t4J M * t4RecBits M)) ⊕ Bool := fun idx =>
  if h : idx.val < 1 + (t4N M + t4J M * t4RecBits M) then Sum.inl ⟨idx.val, h⟩
  else Sum.inr false

private lemma t4PadInput_eq_pinInput (M : ℕ) (hrec : 1 + (t4N M + t4J M * t4RecBits M) ≤ M)
    (mode : Bool) (pay : Fin (t4N M) → Bool)
    (pbits : Fin (t4J M) → Fin (t4RecBits M) → Bool) :
    ModelTransfer.pinInput (t4PinMap M hrec)
      (ModelTransfer.vecConcat (fun _ : Fin 1 => mode)
        (ModelTransfer.vecConcat pay (ModelTransfer.packParams pbits))) =
      t4PadInput M mode pay pbits := by
  funext idx
  dsimp only [ModelTransfer.pinInput, t4PinMap, t4PadInput]
  by_cases h0 : idx.val = 0
  · have hlt : idx.val < 1 + (t4N M + t4J M * t4RecBits M) := by omega
    rw [dif_pos hlt]
    dsimp only [Sum.elim, ModelTransfer.vecConcat]
    rw [dif_pos (show idx.val < 1 by omega), dif_pos h0]
  · by_cases h1 : idx.val < 1 + t4N M
    · have hlt : idx.val < 1 + (t4N M + t4J M * t4RecBits M) := by omega
      have hge1 : ¬ idx.val < 1 := by omega
      rw [dif_pos hlt]
      dsimp only [Sum.elim, ModelTransfer.vecConcat]
      rw [dif_neg hge1, dif_pos (show idx.val - 1 < t4N M by omega), dif_neg h0, dif_pos h1]
    · by_cases h2 : idx.val < 1 + t4N M + t4J M * t4RecBits M
      · have hlt : idx.val < 1 + (t4N M + t4J M * t4RecBits M) := by omega
        have hge1 : ¬ idx.val < 1 := by omega
        have hge2 : ¬ idx.val - 1 < t4N M := by omega
        rw [dif_pos hlt]
        dsimp only [Sum.elim, ModelTransfer.vecConcat]
        rw [dif_neg hge1, dif_neg hge2, dif_neg h0, dif_neg h1, dif_pos h2]
        congr 1; ext; dsimp only; omega
      · have hnlt : ¬ idx.val < 1 + (t4N M + t4J M * t4RecBits M) := by omega
        rw [dif_neg hnlt, dif_neg h0, dif_neg h1, dif_neg h2]
        rfl

private noncomputable def t4VerifyFn (M : ℕ) (mode : Bool) (pay : Fin (t4N M) → Bool)
    (pbits : Fin (t4J M) → Fin (t4RecBits M) → Bool) : Bool :=
  transferB M (t4PadInput M mode pay pbits)

private structure T4ParamData (D a wT wH Q T b m M4 : ℕ) where
  jBlk : Fin (D + 1)
  tPos : Fin (wT + wH)
  cBit : Bool
  rPref : Fin (wT + wH) → Bool
  arrExt : Fin a → Fin Q → Bool
  densInt : Fin (M4 + 1)
  trials : Fin T →
    {x : Fin (2 ^ m) // x.val ≠ 0} × (Fin b → Fin (2 ^ m)) ×
      (Fin b → Fin (2 ^ m)) × Fin (2 ^ m)

private abbrev T4StageParam (M : ℕ) :=
  T4ParamData (t4D M) (t4A M) (t4WT M) (t4WH M) (t4Q M) (t4T M) (t4B M) (t4M M) (128 * M ^ 4)

private def t4DummyParam (M : ℕ) : T4StageParam M :=
  have hm_nz : t4M M ≠ 0 := Nat.ne_of_gt (t4M_pos' M)
  have h1 : 1 < 2 ^ t4M M := Nat.one_lt_pow hm_nz (by decide)
  have h0 : 0 < 2 ^ t4M M := Nat.pow_pos (by decide)
  ⟨⟨0, Nat.succ_pos _⟩, ⟨0, by unfold t4WH; have := t4M_pos M; omega⟩, false,
    fun _ => false, fun _ _ => false, ⟨0, Nat.succ_pos _⟩,
    fun _ => (⟨⟨1, h1⟩, Nat.one_ne_zero⟩, fun _ => ⟨0, h0⟩, fun _ => ⟨0, h0⟩, ⟨0, h0⟩)⟩

private def t4EncodeTrialBit (M : ℕ) (p : T4StageParam M) (rel : ℕ) : Bool :=
  let m := t4M M
  let b := t4B M
  let trB := t4TrialBits M
  if ht : rel / trB < t4T M then
    let tr := p.trials ⟨rel / trB, ht⟩
    let sub := rel % trB
    if sub < m then bitBigEndian m tr.1.val.val sub
    else if sub < (b + 1) * m then
      let jVar := (sub - m) / m
      if hjv : jVar < b then
        bitBigEndian m (tr.2.1 ⟨jVar, hjv⟩).val ((sub - m) % m)
      else false
    else if sub < (2 * b + 1) * m then
      let jVar := (sub - (b + 1) * m) / m
      if hjv : jVar < b then
        bitBigEndian m (tr.2.2.1 ⟨jVar, hjv⟩).val ((sub - (b + 1) * m) % m)
      else false
    else bitBigEndian m tr.2.2.2.val (sub - (2 * b + 1) * m)
  else false

private def t4EncodeParamNat (M : ℕ) (p : T4StageParam M) (k : ℕ) : Bool :=
  if _h1 : k < t4JBlkBits M then bitBigEndian (t4JBlkBits M) p.jBlk.val k
  else if _h2 : k < t4JBlkBits M + t4TPosBits M then
    bitBigEndian (t4TPosBits M) p.tPos.val (k - t4JBlkBits M)
  else if _h3 : k = t4JBlkBits M + t4TPosBits M then p.cBit
  else if h4 : k < t4JBlkBits M + t4TPosBits M + 1 + t4RPrefLen M then
    p.rPref ⟨k - (t4JBlkBits M + t4TPosBits M + 1), by unfold t4RPrefLen at h4; omega⟩
  else if h5 : k < t4JBlkBits M + t4TPosBits M + 1 + t4RPrefLen M + t4A M * t4Q M then
    let rel := k - (t4JBlkBits M + t4TPosBits M + 1 + t4RPrefLen M)
    p.arrExt ⟨rel / t4Q M, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩
      ⟨rel % t4Q M, Nat.mod_lt _ (t4Q_pos M)⟩
  else if k < t4JBlkBits M + t4TPosBits M + 1 + t4RPrefLen M + t4A M * t4Q M +
      t4DensBits M then
    bitBigEndian (t4DensBits M) p.densInt.val
      (k - (t4JBlkBits M + t4TPosBits M + 1 + t4RPrefLen M + t4A M * t4Q M))
  else
    t4EncodeTrialBit M p
      (k - (t4JBlkBits M + t4TPosBits M + 1 + t4RPrefLen M + t4A M * t4Q M + t4DensBits M))

private def t4EncodeParam (M : ℕ) (p : T4StageParam M) : Fin (t4RecBits M) → Bool :=
  fun idx => t4EncodeParamNat M p idx.val

private lemma readFinBE_eq_of_eq {M len off v : ℕ} {x : Fin M → Bool}
    (hoff : off + len ≤ M) (hv : v < 2 ^ len)
    (hx : ∀ i (hi : i < len), x ⟨off + i, by omega⟩ = bitBigEndian len v i) :
    readFinBE x len off = v := by
  unfold readFinBE
  apply readBigEndian_bitBigEndian len v off hv _
  intro i hi
  rw [dif_pos (by omega)]
  exact hx i hi

private lemma t4EncodeMode0_decode (M : ℕ) (tb : T4Asymp M) (i : Fin (t4J M))
    (x : Fin (t4B M) → ConcreteGF (t4M M)) (coord : Fin (t4M M)) :
    let pay := t4EncodeMode0 M i x coord
    let jReqBits := t4JReqBits M
    let coordBits := t4CoordBits M
    readFinBE pay jReqBits 0 = i.val ∧
    readFinBE pay coordBits jReqBits = coord.val ∧
    (∀ idx : Fin (t4B M),
      readFinBE pay (t4M M) (jReqBits + coordBits + idx.val * t4M M) =
        (let _ : NeZero (t4M M) := t4M_neZero M; (gfToFin (x idx)).val)) ∧
    ((List.finRange (t4N M)).all fun idx =>
      if jReqBits + coordBits + t4B M * t4M M ≤ idx.val then !pay idx else true) = true := by
  have : NeZero (t4M M) := t4M_neZero M
  dsimp only
  have hm_pos := tb.hm_pos
  have hmode0 := tb.hmode0_len
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply readFinBE_eq_of_eq (by omega) (lt_trans i.isLt tb.hjReq_pow)
    intro b hb
    dsimp only [t4EncodeMode0]
    rw [if_pos (show 0 + b < t4JReqBits M by omega), Nat.zero_add]
  · apply readFinBE_eq_of_eq (by omega) (lt_trans coord.isLt tb.hcoord_pow)
    intro b hb
    have hnot : ¬ t4JReqBits M + b < t4JReqBits M := by omega
    have hlt : t4JReqBits M + b < t4JReqBits M + t4CoordBits M := by omega
    have hsub : t4JReqBits M + b - t4JReqBits M = b := Nat.add_sub_cancel_left _ _
    dsimp only [t4EncodeMode0]
    rw [if_neg hnot, if_pos hlt, hsub]
  · intro idx
    apply readFinBE_eq_of_eq (by have := idx.isLt; nlinarith) (gfToFin (x idx)).isLt
    intro b hb
    have hoff1 : ¬ t4JReqBits M + t4CoordBits M + idx.val * t4M M + b < t4JReqBits M := by omega
    have hoff2 :
        ¬ t4JReqBits M + t4CoordBits M + idx.val * t4M M + b <
          t4JReqBits M + t4CoordBits M := by omega
    have hoff3 :
        t4JReqBits M + t4CoordBits M + idx.val * t4M M + b <
          t4JReqBits M + t4CoordBits M + t4B M * t4M M := by
      have hi := idx.isLt
      nlinarith
    have hrel : t4JReqBits M + t4CoordBits M + idx.val * t4M M + b -
        (t4JReqBits M + t4CoordBits M) = idx.val * t4M M + b := by omega
    have hdiv : (idx.val * t4M M + b) / t4M M = idx.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt hb, zero_add]
    have hmod : (idx.val * t4M M + b) % t4M M = b := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
    dsimp only [t4EncodeMode0]
    rw [if_neg hoff1, if_neg hoff2, if_pos hoff3]
    rw [hrel, hdiv, hmod, dif_pos idx.isLt]
  · rw [List.all_eq_true]
    intro idx _
    split_ifs with hge
    · dsimp only [t4EncodeMode0]
      have h1 : ¬ idx.val < t4JReqBits M := by omega
      have h2 : ¬ idx.val < t4JReqBits M + t4CoordBits M := by omega
      have h3 : ¬ idx.val < t4JReqBits M + t4CoordBits M + t4B M * t4M M := by omega
      rw [if_neg h1, if_neg h2, if_neg h3]
      rfl
    · rfl

private def tvStagePrm (M : ℕ) (p : T4StageParam M) :
    StageAuditParam (t4D M) (t4A M) (t4WT M) (t4WH M) (t4Q M) (t4T M) (t4B M) :=
  { jBlk := p.jBlk.val
    tPos := p.tPos.val
    cBit := p.cBit
    rPref := p.rPref
    arrExt := p.arrExt
    densInt := p.densInt.val
    trials := fun t =>
      ((p.trials t).1.val.val,
       fun i => ((p.trials t).2.1 i).val,
       fun i => ((p.trials t).2.2.1 i).val,
       (p.trials t).2.2.2.val) }

private lemma t4PadInput_paramBit (M : ℕ) (tb : T4Asymp M) (mode : Bool)
    (pay : Fin (t4N M) → Bool) (params : Fin (t4J M) → T4StageParam M)
    (j : Fin (t4J M)) (k : ℕ) (hk : k < t4RecBits M) :
    let off := 1 + t4N M + j.val * t4RecBits M + k
    ∃ hlt : off < M,
      t4PadInput M mode pay (fun t => t4EncodeParam M (params t)) ⟨off, hlt⟩ =
        t4EncodeParam M (params j) ⟨k, hk⟩ := by
  have hjrec : j.val * t4RecBits M + k < t4J M * t4RecBits M := by
    have := j.isLt
    calc j.val * t4RecBits M + k < (j.val + 1) * t4RecBits M := by rw [Nat.succ_mul]; omega
      _ ≤ t4J M * t4RecBits M := Nat.mul_le_mul_right _ this
  have hlt : 1 + t4N M + j.val * t4RecBits M + k < M := by
    have := tb.hrec_le; omega
  refine ⟨hlt, ?_⟩
  dsimp only [t4PadInput, ModelTransfer.packParams]
  have h0 : 1 + t4N M + j.val * t4RecBits M + k ≠ 0 := by omega
  have h1 : ¬ 1 + t4N M + j.val * t4RecBits M + k < 1 + t4N M := by omega
  have h2 : 1 + t4N M + j.val * t4RecBits M + k < 1 + t4N M + t4J M * t4RecBits M := by omega
  have hrb0 : t4RecBits M ≠ 0 := Nat.ne_of_gt (t4RecBits_pos M)
  have hsub : 1 + t4N M + j.val * t4RecBits M + k - (1 + t4N M) =
      j.val * t4RecBits M + k := by omega
  have hdiv : (j.val * t4RecBits M + k) / t4RecBits M = j.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (t4RecBits_pos M), Nat.div_eq_of_lt hk, zero_add]
  have hmod : (j.val * t4RecBits M + k) % t4RecBits M = k := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
  rw [dif_neg h0, dif_neg h1, dif_pos h2, dif_neg hrb0]
  refine congr (congrArg (fun j' => t4EncodeParam M (params j')) ?_) ?_
  · ext; dsimp only; rw [hsub, hdiv]
  · ext; dsimp only; rw [hsub, hmod]

private lemma t4EncodeParam_jBlk (M : ℕ) (p : T4StageParam M) (i : ℕ) (hi : i < t4JBlkBits M) :
    t4EncodeParam M p ⟨i, by unfold t4RecBits; omega⟩ =
      bitBigEndian (t4JBlkBits M) p.jBlk.val i := by
  dsimp only [t4EncodeParam, t4EncodeParamNat]
  rw [dif_pos hi]

private lemma t4EncodeParam_tPos (M : ℕ) (p : T4StageParam M) (i : ℕ) (hi : i < t4TPosBits M) :
    t4EncodeParam M p ⟨t4JBlkBits M + i, by unfold t4RecBits; omega⟩ =
      bitBigEndian (t4TPosBits M) p.tPos.val i := by
  dsimp only [t4EncodeParam, t4EncodeParamNat]
  have h1 : ¬ t4JBlkBits M + i < t4JBlkBits M := by omega
  have h2 : t4JBlkBits M + i < t4JBlkBits M + t4TPosBits M := by omega
  have hsub : t4JBlkBits M + i - t4JBlkBits M = i := Nat.add_sub_cancel_left _ _
  rw [dif_neg h1, dif_pos h2, hsub]

private lemma t4EncodeParam_cBit (M : ℕ) (p : T4StageParam M) :
    t4EncodeParam M p ⟨t4JBlkBits M + t4TPosBits M, by unfold t4RecBits; omega⟩ = p.cBit := by
  dsimp only [t4EncodeParam, t4EncodeParamNat]
  have h1 : ¬ t4JBlkBits M + t4TPosBits M < t4JBlkBits M := by omega
  have h2 : ¬ t4JBlkBits M + t4TPosBits M < t4JBlkBits M + t4TPosBits M := by omega
  have h3 : t4JBlkBits M + t4TPosBits M = t4JBlkBits M + t4TPosBits M := rfl
  rw [dif_neg h1, dif_neg h2, dif_pos h3]

private lemma t4EncodeParam_rPref (M : ℕ) (p : T4StageParam M) (idx : Fin (t4RPrefLen M)) :
    t4EncodeParam M p ⟨t4JBlkBits M + t4TPosBits M + 1 + idx.val,
        by unfold t4RecBits; have := idx.isLt; omega⟩ = p.rPref idx := by
  dsimp only [t4EncodeParam, t4EncodeParamNat]
  have h1 : ¬ t4JBlkBits M + t4TPosBits M + 1 + idx.val < t4JBlkBits M := by omega
  have h2 : ¬ t4JBlkBits M + t4TPosBits M + 1 + idx.val < t4JBlkBits M + t4TPosBits M := by omega
  have h3 : t4JBlkBits M + t4TPosBits M + 1 + idx.val ≠ t4JBlkBits M + t4TPosBits M := by omega
  have h4 : t4JBlkBits M + t4TPosBits M + 1 + idx.val <
      t4JBlkBits M + t4TPosBits M + 1 + t4RPrefLen M := by
    have := idx.isLt; omega
  rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_pos h4]
  exact congrArg p.rPref (Fin.ext (by dsimp only; exact Nat.add_sub_cancel_left _ _))

private lemma t4EncodeParam_arrExt (M : ℕ) (p : T4StageParam M)
    (r : Fin (t4A M)) (col : Fin (t4Q M)) :
    t4EncodeParam M p ⟨t4JBlkBits M + t4TPosBits M + 1 + t4RPrefLen M + (r.val * t4Q M + col.val),
        by unfold t4RecBits; have hr := r.isLt; have hc := col.isLt; nlinarith⟩ =
      p.arrExt r col := by
  let base := t4JBlkBits M + t4TPosBits M + 1 + t4RPrefLen M
  let rel := r.val * t4Q M + col.val
  dsimp only [t4EncodeParam, t4EncodeParamNat]
  have h1 : ¬ base + rel < t4JBlkBits M := by dsimp only [base]; omega
  have h2 : ¬ base + rel < t4JBlkBits M + t4TPosBits M := by dsimp only [base]; omega
  have h3 : base + rel ≠ t4JBlkBits M + t4TPosBits M := by dsimp only [base]; omega
  have h4 : ¬ base + rel < t4JBlkBits M + t4TPosBits M + 1 + t4RPrefLen M := by
    dsimp only [base]; omega
  have h5 : base + rel < base + t4A M * t4Q M := by
    have hr := r.isLt; have hc := col.isLt; dsimp only [rel]; nlinarith
  have hsub : base + rel - (t4JBlkBits M + t4TPosBits M + 1 + t4RPrefLen M) = rel := by
    dsimp only [base]; omega
  have hdiv : rel / t4Q M = r.val := by
    dsimp only [rel]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (t4Q_pos M), Nat.div_eq_of_lt col.isLt, zero_add]
  have hmod : rel % t4Q M = col.val := by
    dsimp only [rel]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt col.isLt]
  rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_pos h5]
  refine congr (congrArg p.arrExt (Fin.ext ?_)) (Fin.ext ?_)
  · dsimp only; rw [hsub, hdiv]
  · dsimp only; rw [hsub, hmod]

private lemma t4EncodeParam_densInt (M : ℕ) (p : T4StageParam M) (i : ℕ) (hi : i < t4DensBits M) :
    t4EncodeParam M p ⟨t4JBlkBits M + t4TPosBits M + 1 + t4RPrefLen M + t4A M * t4Q M + i,
        by unfold t4RecBits; omega⟩ =
      bitBigEndian (t4DensBits M) p.densInt.val i := by
  let base := t4JBlkBits M + t4TPosBits M + 1 + t4RPrefLen M + t4A M * t4Q M
  dsimp only [t4EncodeParam, t4EncodeParamNat]
  have h1 : ¬ base + i < t4JBlkBits M := by dsimp only [base]; omega
  have h2 : ¬ base + i < t4JBlkBits M + t4TPosBits M := by dsimp only [base]; omega
  have h3 : base + i ≠ t4JBlkBits M + t4TPosBits M := by dsimp only [base]; omega
  have h4 : ¬ base + i < t4JBlkBits M + t4TPosBits M + 1 + t4RPrefLen M := by
    dsimp only [base]; omega
  have h5 : ¬ base + i < base := by omega
  have h6 : base + i < base + t4DensBits M := by omega
  have hsub : base + i - base = i := Nat.add_sub_cancel_left _ _
  rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_neg h5, if_pos h6, hsub]

private lemma t4EncodeParam_trialSub (M : ℕ) (p : T4StageParam M)
    (t : Fin (t4T M)) (sub : ℕ) (hsub : sub < t4TrialBits M) :
    let m := t4M M
    let b := t4B M
    let tr := p.trials t
    let off := t4JBlkBits M + t4TPosBits M + 1 + t4RPrefLen M + t4A M * t4Q M +
      t4DensBits M + t.val * t4TrialBits M + sub
    ∃ hrec : off < t4RecBits M,
      t4EncodeParam M p ⟨off, hrec⟩ =
        if sub < m then bitBigEndian m tr.1.val.val sub
        else if sub < (b + 1) * m then
          let jVar := (sub - m) / m
          if hjv : jVar < b then
            bitBigEndian m (tr.2.1 ⟨jVar, hjv⟩).val ((sub - m) % m)
          else false
        else if sub < (2 * b + 1) * m then
          let jVar := (sub - (b + 1) * m) / m
          if hjv : jVar < b then
            bitBigEndian m (tr.2.2.1 ⟨jVar, hjv⟩).val ((sub - (b + 1) * m) % m)
          else false
        else bitBigEndian m tr.2.2.2.val (sub - (2 * b + 1) * m) := by
  have htrec : t.val * t4TrialBits M + sub < t4T M * t4TrialBits M := by
    have ht := t.isLt
    calc t.val * t4TrialBits M + sub < (t.val + 1) * t4TrialBits M := by rw [Nat.succ_mul]; omega
      _ ≤ t4T M * t4TrialBits M := Nat.mul_le_mul_right _ ht
  have hrec : t4JBlkBits M + t4TPosBits M + 1 + t4RPrefLen M + t4A M * t4Q M +
      t4DensBits M + t.val * t4TrialBits M + sub < t4RecBits M := by
    unfold t4RecBits; omega
  refine ⟨hrec, ?_⟩
  let base := t4JBlkBits M + t4TPosBits M + 1 + t4RPrefLen M + t4A M * t4Q M + t4DensBits M
  let rel := t.val * t4TrialBits M + sub
  have h1 : ¬ base + rel < t4JBlkBits M := by dsimp only [base]; omega
  have h2 : ¬ base + rel < t4JBlkBits M + t4TPosBits M := by dsimp only [base]; omega
  have h3 : base + rel ≠ t4JBlkBits M + t4TPosBits M := by dsimp only [base]; omega
  have h4 : ¬ base + rel < t4JBlkBits M + t4TPosBits M + 1 + t4RPrefLen M := by
    dsimp only [base]; omega
  have h5 : ¬ base + rel < t4JBlkBits M + t4TPosBits M + 1 + t4RPrefLen M + t4A M * t4Q M := by
    dsimp only [base]; omega
  have h6 : ¬ base + rel < base := by omega
  have hrel_eq : base + rel - base = rel := by omega
  have hdiv : rel / t4TrialBits M = t.val := by
    dsimp only [rel]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (t4TrialBits_pos M), Nat.div_eq_of_lt hsub,
      zero_add]
  have hmod : rel % t4TrialBits M = sub := by
    dsimp only [rel]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsub]
  have htlt : rel / t4TrialBits M < t4T M := by rw [hdiv]; exact t.isLt
  have htr_eq : p.trials ⟨rel / t4TrialBits M, htlt⟩ = p.trials t :=
    congrArg p.trials (Fin.ext hdiv)
  have hstep : t4EncodeParam M p ⟨t4JBlkBits M + t4TPosBits M + 1 + t4RPrefLen M +
      t4A M * t4Q M + t4DensBits M + t.val * t4TrialBits M + sub, hrec⟩ =
      t4EncodeParamNat M p (base + rel) :=
    congrArg (t4EncodeParamNat M p) (by dsimp only [base, rel]; omega)
  rw [hstep]
  dsimp only [t4EncodeParamNat]
  rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_neg h5, if_neg h6]
  rw [hrel_eq]
  dsimp only [t4EncodeTrialBit]
  rw [dif_pos htlt]
  rw [htr_eq, hmod]

private lemma gfToFin_ne_zero {m : ℕ} [NeZero m] {a : ConcreteGF m} (ha : a ≠ 0) :
    (gfToFin a).val ≠ 0 := by
  intro hz
  apply ha
  calc a = natToGF m (gfToFin a).val := (natToGF_gfToFin a).symm
    _ = natToGF m 0 := by rw [hz]
    _ = 0 := natToGF_zero m

private lemma tvStagePrm_trials_decode (M : ℕ) (tb : T4Asymp M) (mode : Bool)
    (pay : Fin (t4N M) → Bool) (params : Fin (t4J M) → T4StageParam M)
    (j : Fin (t4J M)) (t : Fin (t4T M)) :
    let x := t4PadInput M mode pay (fun t => t4EncodeParam M (params t))
    let r0 := 1 + t4N M + j.val * t4RecBits M
    let off := r0 + t4JBlkBits M + t4TPosBits M + 1 + t4RPrefLen M + t4A M * t4Q M +
      t4DensBits M + t.val * t4TrialBits M
    let m := t4M M
    let b := t4B M
    (readFinBE x m off,
     fun idx : Fin b => readFinBE x m (off + m + idx.val * m),
     fun idx : Fin b => readFinBE x m (off + (b + 1) * m + idx.val * m),
     readFinBE x m (off + (2 * b + 1) * m)) = (tvStagePrm M (params j)).trials t := by
  dsimp only [tvStagePrm]
  let recBase := t4JBlkBits M + t4TPosBits M + 1 + t4RPrefLen M + t4A M * t4Q M +
    t4DensBits M + t.val * t4TrialBits M
  have hm_pos : 0 < t4M M := tb.hm_pos
  have hb_pos : 0 < t4B M := tb.hb_pos
  have hrec_lt : ∀ {sub : ℕ}, sub < t4TrialBits M → recBase + sub < t4RecBits M :=
    fun {sub} hsub => (t4EncodeParam_trialSub M (params j) t sub hsub).1
  have hsub_val : ∀ (pos sub : ℕ) (hsub : sub < t4TrialBits M)
      (hpos : pos = 1 + t4N M + j.val * t4RecBits M +
        (t4JBlkBits M + t4TPosBits M + 1 + t4RPrefLen M + t4A M * t4Q M +
          t4DensBits M + t.val * t4TrialBits M) + sub)
      (hlt : pos < M),
      t4PadInput M mode pay (fun t => t4EncodeParam M (params t)) ⟨pos, hlt⟩ =
        t4EncodeParam M (params j)
          ⟨t4JBlkBits M + t4TPosBits M + 1 + t4RPrefLen M + t4A M * t4Q M +
            t4DensBits M + t.val * t4TrialBits M + sub, hrec_lt hsub⟩ := by
    intro pos sub hsub hpos hlt
    obtain ⟨hlt0, hx0⟩ := t4PadInput_paramBit M tb mode pay params j (recBase + sub) (hrec_lt hsub)
    have hfe : (⟨pos, hlt⟩ : Fin M) =
        ⟨1 + t4N M + j.val * t4RecBits M + (recBase + sub), hlt0⟩ :=
      Fin.ext (by dsimp only [recBase] at hpos ⊢; omega)
    rw [hfe]
    exact hx0
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · apply readFinBE_eq_of_eq (by
      have hs : t4M M - 1 < t4TrialBits M := by
        unfold t4TrialBits
        calc t4M M - 1 < t4M M := by omega
          _ ≤ (2 * t4B M + 2) * t4M M := Nat.le_mul_of_pos_left _ (by omega)
      have hpad := (t4PadInput_paramBit M tb mode pay params j
        (recBase + (t4M M - 1)) (hrec_lt hs)).1
      dsimp only [recBase] at hpad; omega) ((params j).trials t).1.val.isLt
    intro bit hbit
    have hs : bit < t4TrialBits M := by
      unfold t4TrialBits
      calc bit < t4M M := hbit
        _ ≤ (2 * t4B M + 2) * t4M M := Nat.le_mul_of_pos_left _ (by omega)
    have hsub := (t4EncodeParam_trialSub M (params j) t bit hs).2
    refine Eq.trans (hsub_val _ bit hs (by omega) _) ?_
    rw [hsub, if_pos hbit]
  · funext idx
    apply readFinBE_eq_of_eq (by
      have hi := idx.isLt
      have hs : t4M M + idx.val * t4M M + (t4M M - 1) < t4TrialBits M := by
        unfold t4TrialBits
        calc t4M M + idx.val * t4M M + (t4M M - 1)
            < t4M M + idx.val * t4M M + t4M M := by omega
          _ = (idx.val + 2) * t4M M := by ring
          _ ≤ (2 * t4B M + 2) * t4M M := Nat.mul_le_mul_right _ (by omega)
      have hpad := (t4PadInput_paramBit M tb mode pay params j
        (recBase + (t4M M + idx.val * t4M M + (t4M M - 1))) (hrec_lt hs)).1
      dsimp only [recBase] at hpad; omega) (((params j).trials t).2.1 idx).isLt
    intro bit hbit
    have hs : t4M M + idx.val * t4M M + bit < t4TrialBits M := by
      have hi := idx.isLt; unfold t4TrialBits; nlinarith
    have hsub := (t4EncodeParam_trialSub M (params j) t (t4M M + idx.val * t4M M + bit) hs).2
    refine Eq.trans (hsub_val _ (t4M M + idx.val * t4M M + bit) hs
      (by omega) _) ?_
    rw [hsub]
    have hnm : ¬ t4M M + idx.val * t4M M + bit < t4M M := by omega
    have hbm : t4M M + idx.val * t4M M + bit < (t4B M + 1) * t4M M := by
      have hi := idx.isLt; nlinarith
    have hsub_m : t4M M + idx.val * t4M M + bit - t4M M = idx.val * t4M M + bit := by omega
    have hdiv : (idx.val * t4M M + bit) / t4M M = idx.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt hbit, zero_add]
    have hmod : (idx.val * t4M M + bit) % t4M M = bit := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hbit]
    rw [if_neg hnm, if_pos hbm]
    dsimp only
    rw [hsub_m, hdiv, hmod, dif_pos idx.isLt]
  · funext idx
    apply readFinBE_eq_of_eq (by
      have hi := idx.isLt
      have hs : (t4B M + 1) * t4M M + idx.val * t4M M + (t4M M - 1) < t4TrialBits M := by
        unfold t4TrialBits
        calc (t4B M + 1) * t4M M + idx.val * t4M M + (t4M M - 1)
            < (t4B M + 1) * t4M M + idx.val * t4M M + t4M M := by omega
          _ = (t4B M + idx.val + 2) * t4M M := by ring
          _ ≤ (2 * t4B M + 2) * t4M M := Nat.mul_le_mul_right _ (by omega)
      have hpad := (t4PadInput_paramBit M tb mode pay params j
        (recBase + ((t4B M + 1) * t4M M + idx.val * t4M M + (t4M M - 1))) (hrec_lt hs)).1
      dsimp only [recBase] at hpad; omega) (((params j).trials t).2.2.1 idx).isLt
    intro bit hbit
    have hs : (t4B M + 1) * t4M M + idx.val * t4M M + bit < t4TrialBits M := by
      have hi := idx.isLt; unfold t4TrialBits; nlinarith
    have hsub :=
      (t4EncodeParam_trialSub M (params j) t ((t4B M + 1) * t4M M + idx.val * t4M M + bit) hs).2
    refine Eq.trans (hsub_val _ ((t4B M + 1) * t4M M + idx.val * t4M M + bit) hs
      (by omega) _) ?_
    rw [hsub]
    have hn1 : ¬ (t4B M + 1) * t4M M + idx.val * t4M M + bit < t4M M := by nlinarith
    have hn2 : ¬ (t4B M + 1) * t4M M + idx.val * t4M M + bit < (t4B M + 1) * t4M M := by omega
    have hbm : (t4B M + 1) * t4M M + idx.val * t4M M + bit < (2 * t4B M + 1) * t4M M := by
      have hi := idx.isLt; nlinarith
    have hsub_m : (t4B M + 1) * t4M M + idx.val * t4M M + bit - (t4B M + 1) * t4M M =
        idx.val * t4M M + bit := by omega
    have hdiv : (idx.val * t4M M + bit) / t4M M = idx.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt hbit, zero_add]
    have hmod : (idx.val * t4M M + bit) % t4M M = bit := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hbit]
    rw [if_neg hn1, if_neg hn2, if_pos hbm]
    dsimp only
    rw [hsub_m, hdiv, hmod, dif_pos idx.isLt]
  · apply readFinBE_eq_of_eq (by
      have hs : (2 * t4B M + 1) * t4M M + (t4M M - 1) < t4TrialBits M := by
        unfold t4TrialBits
        calc (2 * t4B M + 1) * t4M M + (t4M M - 1)
            < (2 * t4B M + 1) * t4M M + t4M M := by omega
          _ = (2 * t4B M + 2) * t4M M := by ring
      have hpad := (t4PadInput_paramBit M tb mode pay params j
        (recBase + ((2 * t4B M + 1) * t4M M + (t4M M - 1))) (hrec_lt hs)).1
      dsimp only [recBase] at hpad; omega) ((params j).trials t).2.2.2.isLt
    intro bit hbit
    have hs : (2 * t4B M + 1) * t4M M + bit < t4TrialBits M := by
      unfold t4TrialBits
      calc (2 * t4B M + 1) * t4M M + bit < (2 * t4B M + 1) * t4M M + t4M M := by omega
        _ = (2 * t4B M + 2) * t4M M := by ring
    have hsub := (t4EncodeParam_trialSub M (params j) t ((2 * t4B M + 1) * t4M M + bit) hs).2
    refine Eq.trans (hsub_val _ ((2 * t4B M + 1) * t4M M + bit) hs
      (by omega) _) ?_
    rw [hsub]
    have hn1 : ¬ (2 * t4B M + 1) * t4M M + bit < t4M M := by nlinarith
    have hn2 : ¬ (2 * t4B M + 1) * t4M M + bit < (t4B M + 1) * t4M M := by nlinarith
    have hn3 : ¬ (2 * t4B M + 1) * t4M M + bit < (2 * t4B M + 1) * t4M M := by omega
    have hsub_m : (2 * t4B M + 1) * t4M M + bit - (2 * t4B M + 1) * t4M M = bit := by omega
    rw [if_neg hn1, if_neg hn2, if_neg hn3, hsub_m]

private def tvPatArr (M : ℕ) (arrExt : Fin (t4A M) → Fin (t4Q M) → Bool)
    (e : Fin (t4TblEntries M)) (cmn : List (Fin (t4A M)))
    (pat : Fin (2 ^ cmn.length)) : Fin (t4A M) → Fin (t4Q M) → Bool := fun r col =>
  match cmn.idxOf? r with
  | none => arrExt r col
  | some idx =>
    if col.val = evalDeg30Addr (findIrredF2 (t4LogQ M)) (t4LogQ M) e.val r.val then
      pat.val.testBit idx
    else arrExt r col

private def tvPatAddr (M : ℕ) (arrExt : Fin (t4A M) → Fin (t4Q M) → Bool)
    (e : Fin (t4TblEntries M)) (cmn : List (Fin (t4A M)))
    (pat : Fin (2 ^ cmn.length)) : Fin (t4A M) → Bool :=
  evalT2SampleAddr (findIrredF2 (t4LogQ M)) (t4LogQ M) e.val (tvPatArr M arrExt e cmn pat)

private def tvPatAddrCast (M : ℕ) (ha : t4A M = (t4B M + 1) * t4M M)
    (arrExt : Fin (t4A M) → Fin (t4Q M) → Bool) (e : Fin (t4TblEntries M))
    (cmn : List (Fin (t4A M))) (pat : Fin (2 ^ cmn.length)) :
    Fin ((t4B M + 1) * t4M M) → Bool := fun idx =>
  tvPatAddr M arrExt e cmn pat ⟨idx.val, by omega⟩

private lemma tvPatAddrCast_fun (M : ℕ) (ha : t4A M = (t4B M + 1) * t4M M)
    (arrExt : Fin (t4A M) → Fin (t4Q M) → Bool) (e : Fin (t4TblEntries M))
    (cmn : List (Fin (t4A M))) (pat : Fin (2 ^ cmn.length))
    (pf : ∀ idx : Fin ((t4B M + 1) * t4M M), idx.val < t4A M) :
    (fun idx : Fin ((t4B M + 1) * t4M M) =>
      tvPatAddr M arrExt e cmn pat ⟨idx.val, pf idx⟩) =
    tvPatAddrCast M ha arrExt e cmn pat := rfl

private def tvPatStepAux (M : ℕ) (ha : t4A M = (t4B M + 1) * t4M M)
    (wf : ℕ → Bool) (params : Fin (t4J M) → T4StageParam M) (jFin : Fin (t4J M))
    (prevTbls : Array (Array (Array Bool))) (cur : ℕ) (patArr : Array Bool)
    (op : T5StageOp) (xPt : Fin (t4B M) → ℕ) (uVal : ℕ) :
    Bool × ℕ × Array Bool :=
  let irred := findIrredF2 (t4M M)
  let irredQ := findIrredF2 (t4LogQ M)
  let useQ1 := opUsesQ1 op
  let useQ2 := opUsesQ2 op
  let ((j1, qPt1), (j2, qPt2)) := t5StageQueries (t4B M) op xPt
  let (ok1, cur1, r1) :=
    if useQ1 then
      if _hj1 : j1 < jFin.val then
        let j1Fin : Fin (t4J M) := ⟨j1, by omega⟩
        let qRep1 := readFieldElem (t4M M) wf cur
        let prm1 := tvStagePrm M (params j1Fin)
        let tbl1 := prevTbls.getD j1 #[]
        let (c1Ok, d1) := checkT3MajorityCert irred (t4M M) irredQ (t4LogQ M) M
          (2 * t4B M) (t4HIdx M) ha prm1 tbl1 wf (cur + t4M M) qPt1 qRep1
        (c1Ok, cur + t4M M + d1, qRep1)
      else (false, cur, 0)
    else (true, cur, 0)
  let (ok2, cur2, r2) :=
    if ok1 && useQ2 then
      if _hj2 : j2 < jFin.val then
        let j2Fin : Fin (t4J M) := ⟨j2, by omega⟩
        let qRep2 := readFieldElem (t4M M) wf cur1
        let prm2 := tvStagePrm M (params j2Fin)
        let tbl2 := prevTbls.getD j2 #[]
        let (c2Ok, d2) := checkT3MajorityCert irred (t4M M) irredQ (t4LogQ M) M
          (2 * t4B M) (t4HIdx M) ha prm2 tbl2 wf (cur1 + t4M M) qPt2 qRep2
        (c2Ok, cur1 + t4M M + d2, qRep2)
      else (false, cur1, 0)
    else (ok1, cur1, 0)
  let val := evalT5StageRule irred (t4M M) (t4B M) op xPt r1 r2
  let bit := gfLambda (gfMul irred (t4M M) uVal val)
  (ok2, cur2, patArr.push bit)

private def tvPatStep (M : ℕ) (ha : t4A M = (t4B M + 1) * t4M M)
    (prm : StageAuditParam (t4D M) (t4A M) (t4WT M) (t4WH M) (t4Q M) (t4T M) (t4B M))
    (wf : ℕ → Bool) (params : Fin (t4J M) → T4StageParam M) (jFin : Fin (t4J M))
    (prevTbls : Array (Array (Array Bool))) (e : Fin (t4TblEntries M))
    (cmn : List (Fin (t4A M))) (pst : Bool × ℕ × Array Bool)
    (pat : Fin (2 ^ cmn.length)) : Bool × ℕ × Array Bool :=
  if !pst.1 then pst
  else
    let op := (t5Schedule (t4K M)).getD jFin.val (T5StageOp.constBool false)
    let addrCast := tvPatAddrCast M ha prm.arrExt e cmn pat
    let (xPt, uVal) := unpackFieldQuery (t4M M) (t4B M) addrCast
    tvPatStepAux M ha wf params jFin prevTbls pst.2.1 pst.2.2 op xPt uVal

private def tvEntryStep (M : ℕ) (ha : t4A M = (t4B M + 1) * t4M M)
    (wf : ℕ → Bool) (params : Fin (t4J M) → T4StageParam M) (jFin : Fin (t4J M))
    (prevTbls : Array (Array (Array Bool)))
    (est : Bool × ℕ × Array (Array Bool)) (e : Fin (t4TblEntries M)) :
    Bool × ℕ × Array (Array Bool) :=
  if !est.1 then est
  else
    let prm := tvStagePrm M (params jFin)
    let targetPoly := prm.jBlk * (t4WT M + t4WH M) + prm.tPos
    let cmn := findCommonRows (findIrredF2 (t4LogQ M)) (t4LogQ M) (t4A M) e.val targetPoly
    if cmn.length > 30 then (false, est.2.1, est.2.2)
    else
      let (entOk, patCur, patArr) := (List.finRange (2 ^ cmn.length)).foldl
        (tvPatStep M ha prm wf params jFin prevTbls e cmn)
        (true, est.2.1, Array.mkEmpty (2 ^ cmn.length))
      (entOk, patCur, est.2.2.push patArr)

private def tvStageStep (M : ℕ) (ha : t4A M = (t4B M + 1) * t4M M)
    (wf : ℕ → Bool) (params : Fin (t4J M) → T4StageParam M) (hjpos : 1 ≤ t4J M)
    (st : Bool × ℕ × Array (Array (Array Bool))) (jVal : ℕ) :
    Bool × ℕ × Array (Array (Array Bool)) :=
  if !st.1 then st
  else
    let jFin : Fin (t4J M) := ⟨min jVal (t4J M - 1), by omega⟩
    let (stageOk, cur', curTbl) := (List.finRange (t4TblEntries M)).foldl
      (tvEntryStep M ha wf params jFin st.2.2)
      (true, st.2.1, Array.mkEmpty (t4TblEntries M))
    (stageOk, cur', st.2.2.push curTbl)

private def tvMode1FoldStep (M : ℕ) (ha : t4A M = (t4B M + 1) * t4M M)
    (wf : ℕ → Bool) (prmLast : StageAuditParam (t4D M) (t4A M) (t4WT M) (t4WH M)
      (t4Q M) (t4T M) (t4B M))
    (tblLast : Array (Array Bool))
    (acc : Bool × ℕ × List ((Fin (natRoot200 M) → Bool) × Bool))
    (jb : Fin (natRoot200 M) → Bool) :
    Bool × ℕ × List ((Fin (natRoot200 M) → Bool) × Bool) :=
  if !acc.1 then acc
  else
    let xJob : Fin (t4B M) → ℕ := fun idx =>
      if hidx : idx.val < natRoot200 M then (if jb ⟨idx.val, hidx⟩ then 1 else 0) else 0
    let cur := acc.2.1
    let rep := readFieldElem (t4M M) wf cur
    let (cOk, d) := checkT3MajorityCert (findIrredF2 (t4M M)) (t4M M)
      (findIrredF2 (t4LogQ M)) (t4LogQ M) M (2 * t4B M) (t4HIdx M) ha prmLast tblLast wf
      (cur + t4M M) xJob rep
    (cOk, cur + t4M M + d, acc.2.2 ++ [(jb, gfLambda rep)])

private def tvMode1Oracle (M : ℕ) (jobCerts : List ((Fin (natRoot200 M) → Bool) × Bool))
    (k' : ℕ) (jb : Fin k' → Bool) : Bool :=
  if hk : k' = natRoot200 M then
    let jbCast : Fin (natRoot200 M) → Bool := fun idx => jb ⟨idx.val, by omega⟩
    match jobCerts.find? (fun p =>
        (List.finRange (natRoot200 M)).all fun idx => decide (p.1 idx == jbCast idx)) with
    | some (_, ans) => ans
    | none => false
  else false

private lemma t4PadInput_stagePrm_eq (M : ℕ) (tb : T4Asymp M)
    (mode : Bool) (pay : Fin (t4N M) → Bool) (params : Fin (t4J M) → T4StageParam M)
    (j : Fin (t4J M)) :
    let x := t4PadInput M mode pay (fun t => t4EncodeParam M (params t))
    let r0 := 1 + t4N M + j.val * t4RecBits M
    (⟨readFinBE x (t4JBlkBits M) r0,
      readFinBE x (t4TPosBits M) (r0 + t4JBlkBits M),
      (if hc : r0 + t4JBlkBits M + t4TPosBits M < M then
        x ⟨r0 + t4JBlkBits M + t4TPosBits M, hc⟩ else false),
      (fun p => if hp : r0 + t4JBlkBits M + t4TPosBits M + 1 + p.val < M then
        x ⟨r0 + t4JBlkBits M + t4TPosBits M + 1 + p.val, hp⟩ else false),
      (fun r col => if ha : r0 + t4JBlkBits M + t4TPosBits M + 1 + t4RPrefLen M +
          (r.val * t4Q M + col.val) < M then
        x ⟨r0 + t4JBlkBits M + t4TPosBits M + 1 + t4RPrefLen M +
          (r.val * t4Q M + col.val), ha⟩ else false),
      readFinBE x (t4DensBits M) (r0 + t4JBlkBits M + t4TPosBits M + 1 + t4RPrefLen M +
        t4A M * t4Q M),
      fun t =>
        let off := r0 + t4JBlkBits M + t4TPosBits M + 1 + t4RPrefLen M + t4A M * t4Q M +
          t4DensBits M + t.val * t4TrialBits M
        (readFinBE x (t4M M) off,
         fun idx => readFinBE x (t4M M) (off + t4M M + idx.val * t4M M),
         fun idx => readFinBE x (t4M M) (off + (t4B M + 1) * t4M M + idx.val * t4M M),
         readFinBE x (t4M M) (off + (2 * t4B M + 1) * t4M M))⟩ :
        StageAuditParam (t4D M) (t4A M) (t4WT M) (t4WH M) (t4Q M) (t4T M) (t4B M)) =
      tvStagePrm M (params j) := by
  have : NeZero (t4M M) := t4M_neZero M
  let x := t4PadInput M mode pay (fun t => t4EncodeParam M (params t))
  let r0 := 1 + t4N M + j.val * t4RecBits M
  have hjB_pos : 1 ≤ t4JBlkBits M := Nat.clog_pos (by decide) (by omega)
  have hjB : readFinBE x (t4JBlkBits M) r0 = (params j).jBlk.val := by
    apply readFinBE_eq_of_eq (by
      have h := (t4PadInput_paramBit M tb mode pay params j (t4JBlkBits M - 1)
        (by unfold t4RecBits; omega)).1
      omega) (lt_trans (params j).jBlk.isLt tb.hjBlk_pow)
    intro i hi
    obtain ⟨hlt, hx⟩ := t4PadInput_paramBit M tb mode pay params j i
      (by unfold t4RecBits; omega)
    have hlt' : r0 + i < M := by omega
    dsimp only [x]
    rw [show (⟨r0 + i, hlt'⟩ : Fin M) = ⟨1 + t4N M + j.val * t4RecBits M + i, hlt⟩ by
      ext; dsimp only [r0], hx, t4EncodeParam_jBlk M (params j) i hi]
  have htP_pos : 1 ≤ t4TPosBits M := by
    have := tb.hm_pos
    exact Nat.clog_pos (by decide) (by unfold t4WH; omega)
  have htP : readFinBE x (t4TPosBits M) (r0 + t4JBlkBits M) = (params j).tPos.val := by
    apply readFinBE_eq_of_eq (by
      have h := (t4PadInput_paramBit M tb mode pay params j
        (t4JBlkBits M + (t4TPosBits M - 1)) (by unfold t4RecBits; omega)).1
      omega) (lt_trans (params j).tPos.isLt tb.htPos_pow)
    intro i hi
    obtain ⟨hlt, hx⟩ := t4PadInput_paramBit M tb mode pay params j (t4JBlkBits M + i)
      (by unfold t4RecBits; omega)
    have hlt' : r0 + t4JBlkBits M + i < M := by omega
    dsimp only [x]
    rw [show (⟨r0 + t4JBlkBits M + i, hlt'⟩ : Fin M) =
      ⟨1 + t4N M + j.val * t4RecBits M + (t4JBlkBits M + i), hlt⟩ by
        ext; dsimp only [r0]; omega, hx, t4EncodeParam_tPos M (params j) i hi]
  have hcB : (if hc : r0 + t4JBlkBits M + t4TPosBits M < M then
      x ⟨r0 + t4JBlkBits M + t4TPosBits M, hc⟩ else false) = (params j).cBit := by
    obtain ⟨hlt, hx⟩ := t4PadInput_paramBit M tb mode pay params j
      (t4JBlkBits M + t4TPosBits M) (by unfold t4RecBits; omega)
    have hlt' : r0 + t4JBlkBits M + t4TPosBits M < M := by omega
    dsimp only [x]
    rw [dif_pos hlt', show (⟨r0 + t4JBlkBits M + t4TPosBits M, hlt'⟩ : Fin M) =
      ⟨1 + t4N M + j.val * t4RecBits M + (t4JBlkBits M + t4TPosBits M), hlt⟩ by
        ext; dsimp only [r0]; omega, hx, t4EncodeParam_cBit]
  have hrP : (fun p : Fin (t4WT M + t4WH M) =>
      if hp : r0 + t4JBlkBits M + t4TPosBits M + 1 + p.val < M then
        x ⟨r0 + t4JBlkBits M + t4TPosBits M + 1 + p.val, hp⟩ else false) =
      (params j).rPref := by
    funext p
    obtain ⟨hlt, hx⟩ := t4PadInput_paramBit M tb mode pay params j
      (t4JBlkBits M + t4TPosBits M + 1 + p.val)
      (by unfold t4RecBits t4RPrefLen; have := p.isLt; omega)
    have hlt' : r0 + t4JBlkBits M + t4TPosBits M + 1 + p.val < M := by omega
    dsimp only [x]
    rw [dif_pos hlt', show (⟨r0 + t4JBlkBits M + t4TPosBits M + 1 + p.val, hlt'⟩ : Fin M) =
      ⟨1 + t4N M + j.val * t4RecBits M + (t4JBlkBits M + t4TPosBits M + 1 + p.val), hlt⟩ by
        ext; dsimp only [r0]; omega, hx]
    exact t4EncodeParam_rPref M (params j) ⟨p.val, by unfold t4RPrefLen; exact p.isLt⟩
  have haE : (fun r col => if ha : r0 + t4JBlkBits M + t4TPosBits M + 1 + t4RPrefLen M +
        (r.val * t4Q M + col.val) < M then
      x ⟨r0 + t4JBlkBits M + t4TPosBits M + 1 + t4RPrefLen M + (r.val * t4Q M + col.val), ha⟩
      else false) = (params j).arrExt := by
    funext r col
    obtain ⟨hlt, hx⟩ := t4PadInput_paramBit M tb mode pay params j
      (t4JBlkBits M + t4TPosBits M + 1 + t4RPrefLen M + (r.val * t4Q M + col.val))
      (by unfold t4RecBits; have hr := r.isLt; have hc := col.isLt; nlinarith)
    have hlt' : r0 + t4JBlkBits M + t4TPosBits M + 1 + t4RPrefLen M +
        (r.val * t4Q M + col.val) < M := by omega
    dsimp only [x]
    rw [dif_pos hlt',
      show (⟨r0 + t4JBlkBits M + t4TPosBits M + 1 + t4RPrefLen M +
          (r.val * t4Q M + col.val), hlt'⟩ : Fin M) =
        ⟨1 + t4N M + j.val * t4RecBits M + (t4JBlkBits M + t4TPosBits M + 1 +
          t4RPrefLen M + (r.val * t4Q M + col.val)), hlt⟩ by
          ext; dsimp only [r0]; omega, hx, t4EncodeParam_arrExt]
  have hdB_pos : 1 ≤ t4DensBits M := Nat.clog_pos (by decide) (by omega)
  have hdI : readFinBE x (t4DensBits M) (r0 + t4JBlkBits M + t4TPosBits M + 1 +
      t4RPrefLen M + t4A M * t4Q M) = (params j).densInt.val := by
    apply readFinBE_eq_of_eq (by
      have h := (t4PadInput_paramBit M tb mode pay params j
        (t4JBlkBits M + t4TPosBits M + 1 + t4RPrefLen M + t4A M * t4Q M +
          (t4DensBits M - 1)) (by unfold t4RecBits; omega)).1
      omega) (lt_of_le_of_lt (Nat.le_of_lt_succ (params j).densInt.isLt) tb.hdens_pow)
    intro i hi
    obtain ⟨hlt, hx⟩ := t4PadInput_paramBit M tb mode pay params j
      (t4JBlkBits M + t4TPosBits M + 1 + t4RPrefLen M + t4A M * t4Q M + i)
      (by unfold t4RecBits; omega)
    have hlt' : r0 + t4JBlkBits M + t4TPosBits M + 1 + t4RPrefLen M + t4A M * t4Q M + i < M := by
      omega
    dsimp only [x]
    rw [show (⟨r0 + t4JBlkBits M + t4TPosBits M + 1 + t4RPrefLen M + t4A M * t4Q M + i,
          hlt'⟩ : Fin M) =
        ⟨1 + t4N M + j.val * t4RecBits M + (t4JBlkBits M + t4TPosBits M + 1 +
          t4RPrefLen M + t4A M * t4Q M + i), hlt⟩ by
          ext; dsimp only [r0]; omega, hx, t4EncodeParam_densInt M (params j) i hi]
  have htr_eq : (fun t : Fin (t4T M) =>
      let off := r0 + t4JBlkBits M + t4TPosBits M + 1 + t4RPrefLen M + t4A M * t4Q M +
        t4DensBits M + t.val * t4TrialBits M
      (readFinBE x (t4M M) off,
       fun idx => readFinBE x (t4M M) (off + t4M M + idx.val * t4M M),
       fun idx => readFinBE x (t4M M) (off + (t4B M + 1) * t4M M + idx.val * t4M M),
       readFinBE x (t4M M) (off + (2 * t4B M + 1) * t4M M))) =
      (tvStagePrm M (params j)).trials := by
    funext t
    exact tvStagePrm_trials_decode M tb mode pay params j t
  dsimp only [x, r0] at hjB htP hcB hrP haE hdI htr_eq ⊢
  rw [hjB, htP, hcB, hrP, haE, hdI, htr_eq]
  rfl

private def padStagePrm (M : ℕ) (x : Fin M → Bool) (jVal : ℕ) :
    StageAuditParam (t4D M) (t4A M) (t4WT M) (t4WH M) (t4Q M) (t4T M) (t4B M) :=
  ⟨readFinBE x (t4JBlkBits M) (1 + t4N M + jVal * t4RecBits M),
   readFinBE x (t4TPosBits M) (1 + t4N M + jVal * t4RecBits M + t4JBlkBits M),
   (if hc : 1 + t4N M + jVal * t4RecBits M + t4JBlkBits M + t4TPosBits M < M then
     x ⟨1 + t4N M + jVal * t4RecBits M + t4JBlkBits M + t4TPosBits M, hc⟩ else false),
   (fun p => if hp : 1 + t4N M + jVal * t4RecBits M + t4JBlkBits M +
       t4TPosBits M + 1 + p.val < M then
     x ⟨1 + t4N M + jVal * t4RecBits M + t4JBlkBits M + t4TPosBits M + 1 + p.val, hp⟩
     else false),
   (fun r col => if ha : 1 + t4N M + jVal * t4RecBits M + t4JBlkBits M +
       t4TPosBits M + 1 + t4RPrefLen M + (r.val * t4Q M + col.val) < M then
     x ⟨1 + t4N M + jVal * t4RecBits M + t4JBlkBits M + t4TPosBits M + 1 +
       t4RPrefLen M + (r.val * t4Q M + col.val), ha⟩ else false),
   readFinBE x (t4DensBits M) (1 + t4N M + jVal * t4RecBits M + t4JBlkBits M +
     t4TPosBits M + 1 + t4RPrefLen M + t4A M * t4Q M),
   fun t =>
     let off := 1 + t4N M + jVal * t4RecBits M + t4JBlkBits M + t4TPosBits M + 1 +
       t4RPrefLen M + t4A M * t4Q M + t4DensBits M + t.val * t4TrialBits M
     (readFinBE x (t4M M) off,
      fun idx => readFinBE x (t4M M) (off + t4M M + idx.val * t4M M),
      fun idx => readFinBE x (t4M M) (off + (t4B M + 1) * t4M M + idx.val * t4M M),
      readFinBE x (t4M M) (off + (2 * t4B M + 1) * t4M M))⟩

private def t4RecBitsRaw (M : ℕ) : ℕ :=
  t4JBlkBits M + t4TPosBits M + 1 + t4RPrefLen M + t4A M * t4Q M +
    Nat.clog 2 (128 * M * M * M * M + 2) + t4T M * t4TrialBits M

private lemma t4RecBits_eq_raw (M : ℕ) : t4RecBits M = t4RecBitsRaw M := by
  unfold t4RecBits t4RecBitsRaw
  rw [t4DensBits_eq M]

private def padStagePrmRaw (M : ℕ) (x : Fin M → Bool) (jVal : ℕ) :
    StageAuditParam (t4D M) (t4A M) (t4WT M) (t4WH M) (t4Q M) (t4T M) (t4B M) :=
  ⟨readFinBE x (t4JBlkBits M) (1 + t4N M + jVal * t4RecBitsRaw M),
   readFinBE x (t4TPosBits M) (1 + t4N M + jVal * t4RecBitsRaw M + t4JBlkBits M),
   (if hc : 1 + t4N M + jVal * t4RecBitsRaw M + t4JBlkBits M + t4TPosBits M < M then
     x ⟨1 + t4N M + jVal * t4RecBitsRaw M + t4JBlkBits M + t4TPosBits M, hc⟩ else false),
   (fun p => if hp : 1 + t4N M + jVal * t4RecBitsRaw M + t4JBlkBits M +
       t4TPosBits M + 1 + p.val < M then
     x ⟨1 + t4N M + jVal * t4RecBitsRaw M + t4JBlkBits M + t4TPosBits M + 1 + p.val, hp⟩
     else false),
   (fun r col => if ha : 1 + t4N M + jVal * t4RecBitsRaw M + t4JBlkBits M +
       t4TPosBits M + 1 + t4RPrefLen M + (r.val * t4Q M + col.val) < M then
     x ⟨1 + t4N M + jVal * t4RecBitsRaw M + t4JBlkBits M + t4TPosBits M + 1 +
       t4RPrefLen M + (r.val * t4Q M + col.val), ha⟩ else false),
   readFinBE x (Nat.clog 2 (128 * M * M * M * M + 2))
     (1 + t4N M + jVal * t4RecBitsRaw M + t4JBlkBits M +
       t4TPosBits M + 1 + t4RPrefLen M + t4A M * t4Q M),
   fun t =>
     let off := 1 + t4N M + jVal * t4RecBitsRaw M + t4JBlkBits M + t4TPosBits M + 1 +
       t4RPrefLen M + t4A M * t4Q M + Nat.clog 2 (128 * M * M * M * M + 2) +
       t.val * t4TrialBits M
     (readFinBE x (t4M M) off,
      fun idx => readFinBE x (t4M M) (off + t4M M + idx.val * t4M M),
      fun idx => readFinBE x (t4M M) (off + (t4B M + 1) * t4M M + idx.val * t4M M),
      readFinBE x (t4M M) (off + (2 * t4B M + 1) * t4M M))⟩

private lemma padStagePrm_eq_raw (M : ℕ) (x : Fin M → Bool) (jVal : ℕ) :
    padStagePrm M x jVal = padStagePrmRaw M x jVal := by
  unfold padStagePrm padStagePrmRaw
  rw [t4RecBits_eq_raw M, t4DensBits_eq M]

private lemma padStagePrm_padInput (M : ℕ) (tb : T4Asymp M) (mode : Bool)
    (pay : Fin (t4N M) → Bool) (params : Fin (t4J M) → T4StageParam M)
    (jVal : ℕ) (hj : jVal < t4J M) :
    padStagePrm M (t4PadInput M mode pay (fun t => t4EncodeParam M (params t))) jVal =
      tvStagePrm M (params ⟨jVal, hj⟩) :=
  t4PadInput_stagePrm_eq M tb mode pay params ⟨jVal, hj⟩

private def padPatStepAux (M : ℕ) (x : Fin M → Bool)
    (ha : t4A M = (t4B M + 1) * t4M M) (wf : ℕ → Bool) (jFin : Fin (t4J M))
    (prevTbls : Array (Array (Array Bool))) (cur : ℕ) (patArr : Array Bool)
    (op : T5StageOp) (xPt : Fin (t4B M) → ℕ) (uVal : ℕ) : Bool × ℕ × Array Bool :=
  let irred := findIrredF2 (t4M M)
  let irredQ := findIrredF2 (t4LogQ M)
  let useQ1 := opUsesQ1 op
  let useQ2 := opUsesQ2 op
  let ((j1, qPt1), (j2, qPt2)) := t5StageQueries (t4B M) op xPt
  let (ok1, cur1, r1) :=
    if useQ1 then
      if _hj1 : j1 < jFin.val then
        let qRep1 := readFieldElem (t4M M) wf cur
        let prm1 := padStagePrm M x j1
        let tbl1 := prevTbls.getD j1 #[]
        let (c1Ok, d1) := checkT3MajorityCert irred (t4M M) irredQ (t4LogQ M) M
          (2 * t4B M) (t4HIdx M) ha prm1 tbl1 wf (cur + t4M M) qPt1 qRep1
        (c1Ok, cur + t4M M + d1, qRep1)
      else (false, cur, 0)
    else (true, cur, 0)
  let (ok2, cur2, r2) :=
    if ok1 && useQ2 then
      if _hj2 : j2 < jFin.val then
        let qRep2 := readFieldElem (t4M M) wf cur1
        let prm2 := padStagePrm M x j2
        let tbl2 := prevTbls.getD j2 #[]
        let (c2Ok, d2) := checkT3MajorityCert irred (t4M M) irredQ (t4LogQ M) M
          (2 * t4B M) (t4HIdx M) ha prm2 tbl2 wf (cur1 + t4M M) qPt2 qRep2
        (c2Ok, cur1 + t4M M + d2, qRep2)
      else (false, cur1, 0)
    else (ok1, cur1, 0)
  let val := evalT5StageRule irred (t4M M) (t4B M) op xPt r1 r2
  let bit := gfLambda (gfMul irred (t4M M) uVal val)
  (ok2, cur2, patArr.push bit)

private lemma padPatStepAux_q1 (M : ℕ) (tb : T4Asymp M)
    (mode : Bool) (pay : Fin (t4N M) → Bool) (params : Fin (t4J M) → T4StageParam M)
    (wf : ℕ → Bool) (jFin : Fin (t4J M)) (prevTbls : Array (Array (Array Bool)))
    (ha_valid : t4A M = (t4B M + 1) * t4M M) (cur : ℕ) (op : T5StageOp)
    (j1 : ℕ) (qPt1 : Fin (t4B M) → ℕ) :
    (if opUsesQ1 op then
      if hj1 : j1 < jFin.val then
        let qRep1 := readFieldElem (t4M M) wf cur
        let prm1 := padStagePrm M (t4PadInput M mode pay (fun t => t4EncodeParam M (params t))) j1
        let tbl1 := prevTbls.getD j1 #[]
        let (c1Ok, d1) := checkT3MajorityCert (findIrredF2 (t4M M)) (t4M M)
          (findIrredF2 (t4LogQ M)) (t4LogQ M) M (2 * t4B M) (t4HIdx M) ha_valid prm1 tbl1
          wf (cur + t4M M) qPt1 qRep1
        (c1Ok, cur + t4M M + d1, qRep1)
      else (false, cur, 0) else (true, cur, 0)) =
    (if opUsesQ1 op then
      if hj1 : j1 < jFin.val then
        let qRep1 := readFieldElem (t4M M) wf cur
        let prm1 := tvStagePrm M (params ⟨j1, by omega⟩)
        let tbl1 := prevTbls.getD j1 #[]
        let (c1Ok, d1) := checkT3MajorityCert (findIrredF2 (t4M M)) (t4M M)
          (findIrredF2 (t4LogQ M)) (t4LogQ M) M (2 * t4B M) (t4HIdx M) tb.ha_eq prm1 tbl1
          wf (cur + t4M M) qPt1 qRep1
        (c1Ok, cur + t4M M + d1, qRep1)
      else (false, cur, 0) else (true, cur, 0)) := by
  by_cases u1 : opUsesQ1 op = true
  · rw [if_pos u1, if_pos u1]
    by_cases hj1 : j1 < jFin.val
    · rw [dif_pos hj1, dif_pos hj1]
      dsimp only
      rw [padStagePrm_padInput M tb mode pay params j1 (lt_trans hj1 jFin.isLt)]
    · rw [dif_neg hj1, dif_neg hj1]
  · rw [if_neg u1, if_neg u1]

private lemma padPatStepAux_q2 (M : ℕ) (tb : T4Asymp M)
    (mode : Bool) (pay : Fin (t4N M) → Bool) (params : Fin (t4J M) → T4StageParam M)
    (wf : ℕ → Bool) (jFin : Fin (t4J M)) (prevTbls : Array (Array (Array Bool)))
    (ha_valid : t4A M = (t4B M + 1) * t4M M) (op : T5StageOp)
    (j2 : ℕ) (qPt2 : Fin (t4B M) → ℕ) (a1 : Bool) (c1 : ℕ) :
    (if a1 && opUsesQ2 op then
      if hj2 : j2 < jFin.val then
        let qRep2 := readFieldElem (t4M M) wf c1
        let prm2 := padStagePrm M (t4PadInput M mode pay (fun t => t4EncodeParam M (params t))) j2
        let tbl2 := prevTbls.getD j2 #[]
        let (c2Ok, d2) := checkT3MajorityCert (findIrredF2 (t4M M)) (t4M M)
          (findIrredF2 (t4LogQ M)) (t4LogQ M) M (2 * t4B M) (t4HIdx M) ha_valid prm2 tbl2
          wf (c1 + t4M M) qPt2 qRep2
        (c2Ok, c1 + t4M M + d2, qRep2)
      else (false, c1, 0) else (a1, c1, 0)) =
    (if a1 && opUsesQ2 op then
      if hj2 : j2 < jFin.val then
        let qRep2 := readFieldElem (t4M M) wf c1
        let prm2 := tvStagePrm M (params ⟨j2, by omega⟩)
        let tbl2 := prevTbls.getD j2 #[]
        let (c2Ok, d2) := checkT3MajorityCert (findIrredF2 (t4M M)) (t4M M)
          (findIrredF2 (t4LogQ M)) (t4LogQ M) M (2 * t4B M) (t4HIdx M) tb.ha_eq prm2 tbl2
          wf (c1 + t4M M) qPt2 qRep2
        (c2Ok, c1 + t4M M + d2, qRep2)
      else (false, c1, 0) else (a1, c1, 0)) := by
  by_cases u2 : (a1 && opUsesQ2 op) = true
  · rw [if_pos u2, if_pos u2]
    by_cases hj2 : j2 < jFin.val
    · rw [dif_pos hj2, dif_pos hj2]
      dsimp only
      rw [padStagePrm_padInput M tb mode pay params j2 (lt_trans hj2 jFin.isLt)]
    · rw [dif_neg hj2, dif_neg hj2]
  · rw [if_neg u2, if_neg u2]

private lemma padPatStepAux_eq_tvPatStepAux (M : ℕ) (tb : T4Asymp M)
    (mode : Bool) (pay : Fin (t4N M) → Bool) (params : Fin (t4J M) → T4StageParam M)
    (wf : ℕ → Bool) (jFin : Fin (t4J M)) (prevTbls : Array (Array (Array Bool)))
    (ha_valid : t4A M = (t4B M + 1) * t4M M) (cur : ℕ) (patArr : Array Bool)
    (op : T5StageOp) (xPt : Fin (t4B M) → ℕ) (uVal : ℕ) :
    padPatStepAux M (t4PadInput M mode pay (fun t => t4EncodeParam M (params t)))
      ha_valid wf jFin prevTbls cur patArr op xPt uVal =
    tvPatStepAux M tb.ha_eq wf params jFin prevTbls cur patArr op xPt uVal := by
  dsimp only [padPatStepAux, tvPatStepAux]
  have hq1 := padPatStepAux_q1 M tb mode pay params wf jFin prevTbls ha_valid cur op
    (t5StageQueries (t4B M) op xPt).1.1 (t5StageQueries (t4B M) op xPt).1.2
  have hq2 := fun a1 c1 => padPatStepAux_q2 M tb mode pay params wf jFin prevTbls ha_valid op
    (t5StageQueries (t4B M) op xPt).2.1 (t5StageQueries (t4B M) op xPt).2.2 a1 c1
  conv_lhs =>
    rw [hq1]
    rw [hq2 _ _]

private def tvRawPatStep (M : ℕ) (ha_valid : t4A M = (t4B M + 1) * t4M M)
    (x : Fin M → Bool) (wf : ℕ → Bool) (jFin : Fin (t4J M))
    (prmArr : Fin (t4A M) → Fin (t4Q M) → Bool)
    (prevTbls : Array (Array (Array Bool))) (e : Fin (t4TblEntries M))
    (cmn : List (Fin (t4A M))) (pst : Bool × ℕ × Array Bool)
    (pat : Fin (2 ^ cmn.length)) : Bool × ℕ × Array Bool :=
  let op := (t5Schedule (t4K M)).getD jFin.val (T5StageOp.constBool false)
  if !pst.1 then pst
  else
    let cur := pst.2.1
    let arrPat : Fin (t4A M) → Fin (t4Q M) → Bool := fun r col =>
      match cmn.idxOf? r with
      | none => prmArr r col
      | some idx =>
        if col.val = evalDeg30Addr (findIrredF2 (t4LogQ M)) (t4LogQ M) e.val r.val then
          pat.val.testBit idx
        else prmArr r col
    let addr := evalT2SampleAddr (findIrredF2 (t4LogQ M)) (t4LogQ M) e.val arrPat
    let addrCast : Fin ((t4B M + 1) * t4M M) → Bool :=
      fun idx => addr ⟨idx.val, by rw [ha_valid]; exact idx.isLt⟩
    let (xPt, uVal) := unpackFieldQuery (t4M M) (t4B M) addrCast
    padPatStepAux M x ha_valid wf jFin prevTbls cur pst.2.2 op xPt uVal

private def tvRawEntryStep (M : ℕ) (ha_valid : t4A M = (t4B M + 1) * t4M M)
    (x : Fin M → Bool) (wf : ℕ → Bool) (jFin : Fin (t4J M))
    (prm : StageAuditParam (t4D M) (t4A M) (t4WT M) (t4WH M) (t4Q M) (t4T M) (t4B M))
    (prevTbls : Array (Array (Array Bool)))
    (est : Bool × ℕ × Array (Array Bool)) (e : Fin (t4TblEntries M)) :
    Bool × ℕ × Array (Array Bool) :=
  if !est.1 then est
  else
    let cmn := findCommonRows (findIrredF2 (t4LogQ M)) (t4LogQ M) (t4A M) e.val
      (prm.jBlk * (t4WT M + t4WH M) + prm.tPos)
    if cmn.length > 30 then (false, est.2.1, est.2.2)
    else
      let (entOk, patCur, patArr) := (List.finRange (2 ^ cmn.length)).foldl
        (tvRawPatStep M ha_valid x wf jFin prm.arrExt prevTbls e cmn)
        (true, est.2.1, Array.mkEmpty (2 ^ cmn.length))
      (entOk, patCur, est.2.2.push patArr)

private def tvRawStageStep (M : ℕ) (ha_valid : t4A M = (t4B M + 1) * t4M M) (hJ : 1 ≤ t4J M)
    (x : Fin M → Bool) (wf : ℕ → Bool)
    (st : Bool × ℕ × Array (Array (Array Bool))) (jVal : ℕ) :
    Bool × ℕ × Array (Array (Array Bool)) :=
  if !st.1 then st
  else
    let jFin : Fin (t4J M) := ⟨min jVal (t4J M - 1), by have := hJ; omega⟩
    let prm := padStagePrm M x jFin.val
    let (stageOk, cur', curTbl) := (List.finRange (t4TblEntries M)).foldl
      (tvRawEntryStep M ha_valid x wf jFin prm st.2.2)
      (true, st.2.1, Array.mkEmpty (t4TblEntries M))
    (stageOk, cur', st.2.2.push curTbl)

private lemma tvPatStep_padInput_eq (M : ℕ) (tb : T4Asymp M)
    (mode : Bool) (pay : Fin (t4N M) → Bool) (params : Fin (t4J M) → T4StageParam M)
    (wf : ℕ → Bool) (jFin : Fin (t4J M))
    (prevTbls : Array (Array (Array Bool))) (e : Fin (t4TblEntries M))
    (cmn : List (Fin (t4A M))) (ha_valid : t4A M = (t4B M + 1) * t4M M)
    (pst : Bool × ℕ × Array Bool) (pat : Fin (2 ^ cmn.length)) :
    tvRawPatStep M ha_valid (t4PadInput M mode pay (fun t => t4EncodeParam M (params t)))
        wf jFin (tvStagePrm M (params jFin)).arrExt prevTbls e cmn pst pat =
      tvPatStep M tb.ha_eq (tvStagePrm M (params jFin)) wf params jFin prevTbls e cmn
        pst pat := by
  unfold tvRawPatStep
  by_cases hpst : !pst.1
  · rw [if_pos hpst]
    dsimp only [tvPatStep]
    rw [if_pos hpst]
  · rw [if_neg hpst]
    conv_rhs =>
      dsimp only [tvPatStep]
      rw [if_neg hpst]
      rw [← padPatStepAux_eq_tvPatStepAux M tb mode pay params wf jFin prevTbls ha_valid
        pst.2.1 pst.2.2]
    dsimp only
    rfl

private lemma tvEntryStep_padInput_step (M : ℕ) (tb : T4Asymp M)
    (mode : Bool) (pay : Fin (t4N M) → Bool) (params : Fin (t4J M) → T4StageParam M)
    (wf : ℕ → Bool) (jFin : Fin (t4J M))
    (prevTbls : Array (Array (Array Bool))) (ha_valid : t4A M = (t4B M + 1) * t4M M)
    (est : Bool × ℕ × Array (Array Bool)) (e : Fin (t4TblEntries M)) :
    tvRawEntryStep M ha_valid (t4PadInput M mode pay (fun t => t4EncodeParam M (params t)))
        wf jFin (tvStagePrm M (params jFin)) prevTbls est e =
      tvEntryStep M tb.ha_eq wf params jFin prevTbls est e := by
  unfold tvRawEntryStep tvEntryStep
  by_cases hest : !est.1
  · rw [if_pos hest, if_pos hest]
  · rw [if_neg hest, if_neg hest]
    dsimp only
    by_cases h30 : (findCommonRows (findIrredF2 (t4LogQ M)) (t4LogQ M) (t4A M) e.val
        ((tvStagePrm M (params jFin)).jBlk * (t4WT M + t4WH M) +
          (tvStagePrm M (params jFin)).tPos)).length > 30
    · rw [if_pos h30, if_pos h30]
    · rw [if_neg h30, if_neg h30]
      have hprod2 : ∀ {b1 b2 : Bool × ℕ × Array Bool} (s : Array (Array Bool)),
          b1 = b2 → (b1.1, b1.2.1, s.push b1.2.2) = (b2.1, b2.2.1, s.push b2.2.2) := by
        rintro _ _ s rfl; rfl
      apply hprod2
      apply list_foldl_congr
      intro pst pat _
      exact tvPatStep_padInput_eq M tb mode pay params wf jFin prevTbls e _ ha_valid pst pat

private lemma tvStageStep_padInput_step (M : ℕ) (tb : T4Asymp M)
    (mode : Bool) (pay : Fin (t4N M) → Bool) (params : Fin (t4J M) → T4StageParam M)
    (wf : ℕ → Bool) (ha_valid : t4A M = (t4B M + 1) * t4M M)
    (st : Bool × ℕ × Array (Array (Array Bool))) (jVal : ℕ) :
    tvRawStageStep M ha_valid tb.hJ_pos
        (t4PadInput M mode pay (fun t => t4EncodeParam M (params t))) wf st jVal =
      tvStageStep M tb.ha_eq wf params tb.hJ_pos st jVal := by
  unfold tvRawStageStep tvStageStep
  by_cases hst : !st.1
  · rw [if_pos hst, if_pos hst]
  · rw [if_neg hst, if_neg hst]
    dsimp only
    rw [padStagePrm_padInput M tb mode pay params _ (by have := tb.hJ_pos; omega)]
    have hprod3 : ∀ {a1 a2 : Bool × ℕ × Array (Array Bool)} (s : Array (Array (Array Bool))),
        a1 = a2 → (a1.1, a1.2.1, s.push a1.2.2) = (a2.1, a2.2.1, s.push a2.2.2) := by
      rintro _ _ s rfl; rfl
    apply hprod3
    apply list_foldl_congr
    intro est e _
    exact tvEntryStep_padInput_step M tb mode pay params wf
      ⟨min jVal (t4J M - 1), by have := tb.hJ_pos; omega⟩ st.2.2 ha_valid est e

private lemma tvStageStep_padInput_fold (M : ℕ) (tb : T4Asymp M)
    (mode : Bool) (pay : Fin (t4N M) → Bool) (params : Fin (t4J M) → T4StageParam M)
    (wf : ℕ → Bool) (stopStage : ℕ) (ha_valid : t4A M = (t4B M + 1) * t4M M) :
    (List.finRange (stopStage + 1)).foldl
      (fun st j => tvRawStageStep M ha_valid tb.hJ_pos
        (t4PadInput M mode pay (fun t => t4EncodeParam M (params t))) wf st j.val)
      (true, 0, Array.mkEmpty (stopStage + 1)) =
    (List.finRange (stopStage + 1)).foldl
      (fun st j => tvStageStep M tb.ha_eq wf params tb.hJ_pos st j.val)
      (true, 0, Array.mkEmpty (stopStage + 1)) := by
  apply list_foldl_congr
  intro st j _
  exact tvStageStep_padInput_step M tb mode pay params wf ha_valid st j.val

private def tvRawModeSt (M : ℕ) (ha_valid : t4A M = (t4B M + 1) * t4M M) (hJ : 1 ≤ t4J M)
    (mode : Bool) (payHalf : Fin (M / 2) → Bool) (x : Fin M → Bool) (wf : ℕ → Bool)
    (audSt : Bool × ℕ × Array (Array (Array Bool))) : Bool × ℕ :=
  let jReqBits := t4JReqBits M
  let coordBits := t4CoordBits M
  let jReq := readFinBE payHalf jReqBits 0
  let coordReq := readFinBE payHalf coordBits jReqBits
  let xReq : Fin (t4B M) → ℕ := fun idx =>
    readFinBE payHalf (t4M M) (jReqBits + coordBits + idx.val * t4M M)
  let mode0PayOk := decide (jReq < t4J M ∧ coordReq < t4M M ∧
      jReqBits + coordBits + t4B M * t4M M ≤ t4N M) &&
    (List.finRange (M / 2)).all fun idx =>
      if jReqBits + coordBits + t4B M * t4M M ≤ idx.val then !payHalf idx else true
  if mode then
    let jLast : Fin (t4J M) := ⟨t4J M - 1, Nat.sub_lt hJ (by decide)⟩
    let prmLast := padStagePrm M x jLast.val
    let tblLast := audSt.2.2.getD (t4J M - 1) #[]
    let jobs := extractDiagJobs M payHalf
    let modeFold := jobs.foldl (tvMode1FoldStep M ha_valid wf prmLast tblLast) (true, audSt.2.1, [])
    (modeFold.1 && diagHWithOracle (tvMode1Oracle M modeFold.2.2) M payHalf, modeFold.2.1)
  else if hjReq : jReq < t4J M then
    let prmReq := padStagePrm M x jReq
    let tblReq := audSt.2.2.getD jReq #[]
    let rep := readFieldElem (t4M M) wf audSt.2.1
    let certRes := checkT3MajorityCert (findIrredF2 (t4M M)) (t4M M)
      (findIrredF2 (t4LogQ M)) (t4LogQ M) M (2 * t4B M) (t4HIdx M) ha_valid prmReq tblReq
      wf (audSt.2.1 + t4M M) xReq rep
    (mode0PayOk && certRes.1 && rep.testBit coordReq, audSt.2.1 + t4M M + certRes.2)
  else (false, audSt.2.1)

private def tvMode1StepRaw (M m b a D hIdx wT wH logQ Q T : ℕ)
    (ha : a = (b + 1) * m) (wf : ℕ → Bool)
    (prmLast : StageAuditParam D a wT wH Q T b) (tblLast : Array (Array Bool))
    (acc : Bool × ℕ × List ((Fin (natRoot200 M) → Bool) × Bool))
    (jb : Fin (natRoot200 M) → Bool) :
    Bool × ℕ × List ((Fin (natRoot200 M) → Bool) × Bool) :=
  if !acc.1 then acc
  else
    let xJob : Fin b → ℕ := fun idx =>
      if hidx : idx.val < natRoot200 M then (if jb ⟨idx.val, hidx⟩ then 1 else 0) else 0
    let cur := acc.2.1
    let rep := readFieldElem m wf cur
    let (cOk, d) := checkT3MajorityCert (findIrredF2 m) m (findIrredF2 logQ) logQ M
      (2 * b) hIdx ha prmLast tblLast wf (cur + m) xJob rep
    (cOk, cur + m + d, acc.2.2 ++ [(jb, gfLambda rep)])

private def tvTailMatch (M m b a J D hIdx wT wH logQ Q T : ℕ)
    (ha : a = (b + 1) * m) (hJ : 1 ≤ J) (w : List Bool) (padOk paramsValid : Bool)
    (pay : Fin (M / 2) → Bool) (mode : Bool) (wf : ℕ → Bool)
    (jReq coordReq : ℕ) (xReq : Fin b → ℕ) (mode0PayOk : Bool)
    (readStageParam : Fin J → StageAuditParam D a wT wH Q T b)
    (audSt : Bool × ℕ × Array (Array (Array Bool))) : Bool :=
  let (auditOk, wCursor, storedTbls) := audSt
  let (modeOk, endCursor) :=
    if mode then
      let jLast : Fin J := ⟨J - 1, by omega⟩
      let prmLast := readStageParam jLast
      let tblLast := storedTbls.getD (J - 1) #[]
      let jobs := extractDiagJobs M pay
      let (jobsOk, wEnd, jobCerts) := jobs.foldl
        (tvMode1StepRaw M m b a D hIdx wT wH logQ Q T ha wf prmLast tblLast)
        (true, wCursor, [])
      (jobsOk && diagHWithOracle (tvMode1Oracle M jobCerts) M pay, wEnd)
    else if hjReq : jReq < J then
      let jFin : Fin J := ⟨jReq, hjReq⟩
      let prmReq := readStageParam jFin
      let tblReq := storedTbls.getD jReq #[]
      let rep := readFieldElem m wf wCursor
      let (cOk, d) := checkT3MajorityCert (findIrredF2 m) m (findIrredF2 logQ) logQ M
        (2 * b) hIdx ha prmReq tblReq wf (wCursor + m) xReq rep
      (mode0PayOk && cOk && rep.testBit coordReq, wCursor + m + d)
    else (false, wCursor)
  padOk && paramsValid && auditOk && modeOk &&
    decide (endCursor ≤ w.length ∧ endCursor ≤ transferTimeBound M)

private def tvTailProj (M m b a J D hIdx wT wH logQ Q T : ℕ)
    (ha : a = (b + 1) * m) (hJ : 1 ≤ J) (w : List Bool) (padOk paramsValid : Bool)
    (pay : Fin (M / 2) → Bool) (mode : Bool) (wf : ℕ → Bool)
    (jReq coordReq : ℕ) (xReq : Fin b → ℕ) (mode0PayOk : Bool)
    (readStageParam : Fin J → StageAuditParam D a wT wH Q T b)
    (audSt : Bool × ℕ × Array (Array (Array Bool))) : Bool :=
  let modeSt :=
    if mode then
      let jLast : Fin J := ⟨J - 1, by omega⟩
      let prmLast := readStageParam jLast
      let tblLast := audSt.2.2.getD (J - 1) #[]
      let jobs := extractDiagJobs M pay
      let modeFold := jobs.foldl
        (tvMode1StepRaw M m b a D hIdx wT wH logQ Q T ha wf prmLast tblLast)
        (true, audSt.2.1, [])
      (modeFold.1 && diagHWithOracle (tvMode1Oracle M modeFold.2.2) M pay, modeFold.2.1)
    else if hjReq : jReq < J then
      let prmReq := readStageParam ⟨jReq, hjReq⟩
      let tblReq := audSt.2.2.getD jReq #[]
      let rep := readFieldElem m wf audSt.2.1
      let certRes := checkT3MajorityCert (findIrredF2 m) m (findIrredF2 logQ) logQ M
        (2 * b) hIdx ha prmReq tblReq wf (audSt.2.1 + m) xReq rep
      (mode0PayOk && certRes.1 && rep.testBit coordReq, audSt.2.1 + m + certRes.2)
    else (false, audSt.2.1)
  padOk && paramsValid && audSt.1 && modeSt.1 &&
    decide (modeSt.2 ≤ w.length ∧ modeSt.2 ≤ transferTimeBound M)

private lemma tvTailMatch_eq_proj (M m b a J D hIdx wT wH logQ Q T : ℕ)
    (ha : a = (b + 1) * m) (hJ : 1 ≤ J) (w : List Bool) (padOk paramsValid : Bool)
    (pay : Fin (M / 2) → Bool) (mode : Bool) (wf : ℕ → Bool)
    (jReq coordReq : ℕ) (xReq : Fin b → ℕ) (mode0PayOk : Bool)
    (readStageParam : Fin J → StageAuditParam D a wT wH Q T b)
    (audSt : Bool × ℕ × Array (Array (Array Bool))) :
    tvTailMatch M m b a J D hIdx wT wH logQ Q T ha hJ w padOk paramsValid pay mode wf
      jReq coordReq xReq mode0PayOk readStageParam audSt =
    tvTailProj M m b a J D hIdx wT wH logQ Q T ha hJ w padOk paramsValid pay mode wf
      jReq coordReq xReq mode0PayOk readStageParam audSt := by
  unfold tvTailMatch tvTailProj
  rcases audSt with ⟨auditOk, wCursor, storedTbls⟩
  cases mode <;> dsimp only

private def tvPatAfterAddr (M m b J D a hIdx wT wH logQ Q T : ℕ)
    (ha : a = (b + 1) * m) (irred irredQ : ℕ) (wf : ℕ → Bool)
    (jFin : Fin J) (op : T5StageOp) (useQ1 useQ2 : Bool)
    (readPrm : Fin J → StageAuditParam D a wT wH Q T b)
    (prevTbls : Array (Array (Array Bool))) (cur : ℕ) (patArr : Array Bool)
    (addrCast : Fin ((b + 1) * m) → Bool) : Bool × ℕ × Array Bool :=
  let (xPt, uVal) := unpackFieldQuery m b addrCast
  let ((j1, qPt1), (j2, qPt2)) := t5StageQueries b op xPt
  let (ok1, cur1, r1) :=
    if useQ1 then
      if hj1 : j1 < jFin.val then
        let j1Fin : Fin J := ⟨j1, lt_trans hj1 jFin.isLt⟩
        let qRep1 := readFieldElem m wf cur
        let prm1 := readPrm j1Fin
        let tbl1 := prevTbls.getD j1 #[]
        let (c1Ok, d1) := checkT3MajorityCert irred m irredQ logQ M
          (2 * b) hIdx ha prm1 tbl1 wf (cur + m) qPt1 qRep1
        (c1Ok, cur + m + d1, qRep1)
      else (false, cur, 0)
    else (true, cur, 0)
  let (ok2, cur2, r2) :=
    if ok1 && useQ2 then
      if hj2 : j2 < jFin.val then
        let j2Fin : Fin J := ⟨j2, lt_trans hj2 jFin.isLt⟩
        let qRep2 := readFieldElem m wf cur1
        let prm2 := readPrm j2Fin
        let tbl2 := prevTbls.getD j2 #[]
        let (c2Ok, d2) := checkT3MajorityCert irred m irredQ logQ M
          (2 * b) hIdx ha prm2 tbl2 wf (cur1 + m) qPt2 qRep2
        (c2Ok, cur1 + m + d2, qRep2)
      else (false, cur1, 0)
    else (ok1, cur1, 0)
  let val := evalT5StageRule irred m b op xPt r1 r2
  let bit := gfLambda (gfMul irred m uVal val)
  (ok2, cur2, patArr.push bit)

private def tvAudSt (M m b a J D hIdx wT wH tblEntries logQ Q T : ℕ)
    (ha : a = (b + 1) * m) (hJ : 1 ≤ J) (sched : List T5StageOp) (wf : ℕ → Bool)
    (readStageParam : Fin J → StageAuditParam D a wT wH Q T b) (stopStage : ℕ) :
    Bool × ℕ × Array (Array (Array Bool)) :=
  let irred := findIrredF2 m
  let irredQ := findIrredF2 logQ
  (List.finRange (stopStage + 1)).foldl
    (fun (st : Bool × ℕ × Array (Array (Array Bool))) j =>
      if !st.1 then st
      else
        let jFin : Fin J := ⟨min j.val (J - 1), by omega⟩
        let prm := readStageParam jFin
        let targetPoly := prm.jBlk * (wT + wH) + prm.tPos
        let op := sched.getD jFin.val (T5StageOp.constBool false)
        let useQ1 := opUsesQ1 op
        let useQ2 := opUsesQ2 op
        let (stageOk, cur', curTbl) := (List.finRange tblEntries).foldl
          (fun (est : Bool × ℕ × Array (Array Bool)) e =>
            if !est.1 then est
            else
              let cmn := findCommonRows irredQ logQ a e.val targetPoly
              if cmn.length > 30 then (false, est.2.1, est.2.2)
              else
                let (entOk, patCur, patArr) := (List.finRange (2 ^ cmn.length)).foldl
                  (fun (pst : Bool × ℕ × Array Bool) pat =>
                    if !pst.1 then pst
                    else
                      let cur := pst.2.1
                      let arrPat : Fin a → Fin Q → Bool := fun r col =>
                        match cmn.idxOf? r with
                        | none => prm.arrExt r col
                        | some idx =>
                          if col.val = evalDeg30Addr irredQ logQ e.val r.val then
                            pat.val.testBit idx
                          else prm.arrExt r col
                      let addr : Fin a → Bool := evalT2SampleAddr irredQ logQ e.val arrPat
                      let addrCast : Fin ((b + 1) * m) → Bool := fun idx =>
                        addr ⟨idx.val, by omega⟩
                      tvPatAfterAddr M m b J D a hIdx wT wH logQ Q T ha irred irredQ wf jFin
                        op useQ1 useQ2 readStageParam st.2.2 cur pst.2.2 addrCast)
                  (true, est.2.1, Array.mkEmpty (2 ^ cmn.length))
                (entOk, patCur, est.2.2.push patArr))
          (true, st.2.1, Array.mkEmpty tblEntries)
        (stageOk, cur', st.2.2.push curTbl))
    (true, 0, Array.mkEmpty (stopStage + 1))

private def tvReadStageParam (M m b a J D wT wH jBlkBits tPosBits rPrefLen Q T
    densBits trialBits recBits : ℕ) (x : Fin M → Bool) :
    Fin J → StageAuditParam D a wT wH Q T b := fun j =>
  let recBase := 1 + M / 2 + j.val * recBits
  let jBlk := readFinBE x jBlkBits recBase
  let tPos := readFinBE x tPosBits (recBase + jBlkBits)
  let cOff := recBase + jBlkBits + tPosBits
  let cBit := if hc : cOff < M then x ⟨cOff, hc⟩ else false
  let rp0 := cOff + 1
  let rPref : Fin (wT + wH) → Bool := fun p =>
    if hp : rp0 + p.val < M then x ⟨rp0 + p.val, hp⟩ else false
  let a0 := rp0 + rPrefLen
  let arrExt : Fin a → Fin Q → Bool := fun r col =>
    let off := a0 + (r.val * Q + col.val)
    if ha : off < M then x ⟨off, ha⟩ else false
  let d0 := a0 + a * Q
  let densInt := readFinBE x densBits d0
  let t0 := d0 + densBits
  let trials : Fin T → ℕ × (Fin b → ℕ) × (Fin b → ℕ) × ℕ := fun t =>
    let off := t0 + t.val * trialBits
    let aV := readFinBE x m off
    let zV : Fin b → ℕ := fun idx => readFinBE x m (off + m + idx.val * m)
    let v1V : Fin b → ℕ := fun idx => readFinBE x m (off + (b + 1) * m + idx.val * m)
    let pzV := readFinBE x m (off + (2 * b + 1) * m)
    (aV, zV, v1V, pzV)
  ⟨jBlk, tPos, cBit, rPref, arrExt, densInt, trials⟩

private def tvFn (M : ℕ) (x : Fin M → Bool) (w : List Bool)
    (m b a : ℕ) (sched : List T5StageOp)
    (J D hIdx wT wH tblEntries jBlkBits tPosBits rPrefLen logQ Q T densBits trialBits
      recBits : ℕ)
    (hvalid : 1 + M / 2 + J * recBits ≤ M ∧ 1 ≤ m ∧ 1 ≤ J ∧ 1 ≤ b ∧ 1 ≤ M / 2 ∧
      a = (b + 1) * m) : Bool :=
  let mode := x ⟨0, by omega⟩
  let pay : Fin (M / 2) → Bool := fun j => x ⟨1 + j.val, by omega⟩
  let padOk := (List.finRange M).all fun idx =>
    if 1 + M / 2 + J * recBits ≤ idx.val then !x idx else true
  let readStageParam : Fin J → StageAuditParam D a wT wH Q T b :=
    tvReadStageParam M m b a J D wT wH jBlkBits tPosBits rPrefLen Q T densBits trialBits
      recBits x
  let paramsValid := (List.finRange J).all fun j =>
    let prm := readStageParam j
    decide (prm.jBlk < D + 1 ∧ prm.tPos < wT + wH) &&
      (List.finRange T).all fun t => decide ((prm.trials t).1 ≠ 0)
  let wf : ℕ → Bool := fun idx => w.getD idx false
  let jReqBits := Nat.clog 2 (J + 2)
  let coordBits := Nat.clog 2 (m + 2)
  let jReq := readFinBE pay jReqBits 0
  let coordReq := readFinBE pay coordBits jReqBits
  let xReq : Fin b → ℕ := fun idx =>
    readFinBE pay m (jReqBits + coordBits + idx.val * m)
  let mode0PayOk := decide (jReq < J ∧ coordReq < m ∧ jReqBits + coordBits + b * m ≤ M / 2) &&
    (List.finRange (M / 2)).all fun idx =>
      if jReqBits + coordBits + b * m ≤ idx.val then !pay idx else true
  let stopStage := if mode then J - 1 else min (J - 1) jReq
  let audSt := tvAudSt M m b a J D hIdx wT wH tblEntries logQ Q T
    hvalid.2.2.2.2.2 hvalid.2.2.1 sched wf readStageParam stopStage
  tvTailMatch M m b a J D hIdx wT wH logQ Q T hvalid.2.2.2.2.2 hvalid.2.2.1 w
    padOk paramsValid pay mode wf jReq coordReq xReq mode0PayOk readStageParam audSt

private lemma tvFn_densBits_congr {M : ℕ} {x : Fin M → Bool} {w : List Bool}
    {m b a : ℕ} {sched : List T5StageOp} {J D hIdx wT wH tblEntries jBlkBits tPosBits
      rPrefLen logQ Q T d1 d2 trialBits rest : ℕ}
    {hv1 : 1 + M / 2 + J * (rest + d1 + T * trialBits) ≤ M ∧ 1 ≤ m ∧ 1 ≤ J ∧ 1 ≤ b ∧
      1 ≤ M / 2 ∧ a = (b + 1) * m}
    {hv2 : 1 + M / 2 + J * (rest + d2 + T * trialBits) ≤ M ∧ 1 ≤ m ∧ 1 ≤ J ∧ 1 ≤ b ∧
      1 ≤ M / 2 ∧ a = (b + 1) * m}
    (hd : d1 = d2) :
    tvFn M x w m b a sched J D hIdx wT wH tblEntries jBlkBits tPosBits rPrefLen logQ Q T
      d1 trialBits (rest + d1 + T * trialBits) hv1 =
    tvFn M x w m b a sched J D hIdx wT wH tblEntries jBlkBits tPosBits rPrefLen logQ Q T
      d2 trialBits (rest + d2 + T * trialBits) hv2 := by
  subst hd
  rfl

private lemma dite_congr_eq {α : Sort _} {P : Prop} [Decidable P]
    {t₁ t₂ : P → α} {e₁ e₂ : ¬ P → α}
    (ht : ∀ h, t₁ h = t₂ h) (he : ∀ h, e₁ h = e₂ h) :
    dite P t₁ e₁ = dite P t₂ e₂ := by
  by_cases h : P
  · rw [dif_pos h, dif_pos h, ht h]
  · rw [dif_neg h, dif_neg h, he h]

private lemma fin_fn_app_congr {n : ℕ} {α : Type _}
    {f₁ f₂ : Fin n → α} (hf : f₁ = f₂)
    (i₁ i₂ : Fin n) (hi : i₁.val = i₂.val) : f₁ i₁ = f₂ i₂ := by
  subst hf
  exact congrArg f₁ (Fin.ext hi)

private lemma arrPat_match_congr {irredQ logQ eVal rVal colVal patVal : ℕ}
    {o₁ o₂ : Option ℕ} {a₁ a₂ : Bool} :
    o₁ = o₂ → a₁ = a₂ →
    (match o₁ with
      | none => a₁
      | some idx =>
        if colVal = evalDeg30Addr irredQ logQ eVal rVal then patVal.testBit idx else a₁) =
    (match o₂ with
      | none => a₂
      | some idx =>
        if colVal = evalDeg30Addr irredQ logQ eVal rVal then patVal.testBit idx else a₂) := by
  rintro rfl rfl; rfl

private lemma option_cases_congr {α β : Type _} {o₁ o₂ : Option α}
    {n₁ n₂ : β} {s₁ s₂ : α → β}
    (ho : o₁ = o₂) (hn : n₁ = n₂) (hs : ∀ x, s₁ x = s₂ x) :
    Option.casesOn (motive := fun _ => β) o₁ n₁ s₁ =
      Option.casesOn (motive := fun _ => β) o₂ n₂ s₂ := by
  subst ho; cases o₁
  · exact hn
  · exact hs _

private lemma list_foldl_congr2 {α β : Type _} {l : List α} {init₁ init₂ : β}
    {f₁ f₂ : β → α → β} (hinit : init₁ = init₂)
    (hf : ∀ acc a, a ∈ l → f₁ acc a = f₂ acc a) :
    l.foldl f₁ init₁ = l.foldl f₂ init₂ := by
  subst hinit
  exact list_foldl_congr l f₁ f₂ init₁ hf

private lemma tv_body_congr {α : Type _} (a₁ a₂ : α) (f₁ f₂ : α → Bool)
    (ha : a₁ = a₂) (hf : ∀ x : α, f₁ x = f₂ x) : f₁ a₁ = f₂ a₂ := by
  subst ha; exact hf a₁

private lemma tvTailProj_body_congr {pad₁ pad₂ params₁ params₂ aud₁ aud₂ : Bool}
    {m₁ m₂ : Bool × ℕ} {wb tb : ℕ}
    (hpad : pad₁ = pad₂) (hprm : params₁ = params₂) (haud : aud₁ = aud₂) (hm : m₁ = m₂) :
    (pad₁ && params₁ && aud₁ && m₁.1 && decide (m₁.2 ≤ wb ∧ m₁.2 ≤ tb)) =
    (pad₂ && params₂ && aud₂ && m₂.1 && decide (m₂.2 ≤ wb ∧ m₂.2 ≤ tb)) := by
  subst hpad; subst hprm; subst haud; subst hm; rfl

private lemma tv_stage_step_congr {st : Bool × ℕ × Array (Array (Array Bool))}
    {b₁ b₂ : Bool} {f₁ f₂ : Bool × ℕ × Array (Array Bool)}
    (hb : b₁ = b₂) (hf : f₁ = f₂) :
    (if b₁ then st else (f₁.1, f₁.2.1, st.2.2.push f₁.2.2)) =
    (if b₂ then st else (f₂.1, f₂.2.1, st.2.2.push f₂.2.2)) := by
  subst hb; subst hf; rfl

private lemma tv_mode1_step_congr {m : ℕ} {α : Type _} {c₁ c₂ : Bool × ℕ}
    {cur : ℕ} {l : List α} {x : α} (hc : c₁ = c₂) :
    (c₁.1, cur + m + c₁.2, l ++ [x]) = (c₂.1, cur + m + c₂.2, l ++ [x]) := by
  subst hc; rfl

private lemma tvPatAfterAddr_congr {M m b J D a hIdx wT wH jBlkBits tPosBits rPrefLen logQ
    Q T densBits trialBits recBits : ℕ} {x : Fin M → Bool}
    {ha₁ ha₂ : a = (b + 1) * m} {irred irredQ : ℕ} {wf : ℕ → Bool}
    {jVal₁ : ℕ} (hjVal₁ : jVal₁ < J) {jFin₂ : Fin J} (hjFin : jVal₁ = jFin₂.val)
    {op₁ op₂ : T5StageOp} (hop : op₁ = op₂)
    {u1₁ u1₂ u2₁ u2₂ : Bool} (hu1 : u1₁ = u1₂) (hu2 : u2₁ = u2₂)
    {readPrm₂ : Fin J → StageAuditParam D a wT wH Q T b}
    (hread : ∀ j : Fin J,
      tvReadStageParam M m b a J D wT wH jBlkBits tPosBits rPrefLen Q T densBits trialBits
        recBits x j = readPrm₂ j)
    {prevTbls : Array (Array (Array Bool))} {cur : ℕ} {patArr : Array Bool}
    {ac₁ ac₂ : Fin ((b + 1) * m) → Bool} (hac : ac₁ = ac₂) :
    (let (xPt, uVal) := unpackFieldQuery m b ac₁
     let ((j1, qPt1), (j2, qPt2)) := t5StageQueries b op₁ xPt
     let (ok1, cur1, r1) :=
       if u1₁ then
         if hj1 : j1 < jVal₁ then
           let j1Fin : Fin J := ⟨j1, lt_trans hj1 hjVal₁⟩
           let qRep1 := readFieldElem m wf cur
           let prm1 := tvReadStageParam M m b a J D wT wH jBlkBits tPosBits rPrefLen Q T
             densBits trialBits recBits x j1Fin
           let tbl1 := prevTbls.getD j1 #[]
           let (c1Ok, d1) := checkT3MajorityCert irred m irredQ logQ M
             (2 * b) hIdx ha₁ prm1 tbl1 wf (cur + m) qPt1 qRep1
           (c1Ok, cur + m + d1, qRep1)
         else (false, cur, 0)
       else (true, cur, 0)
     let (ok2, cur2, r2) :=
       if ok1 && u2₁ then
         if hj2 : j2 < jVal₁ then
           let j2Fin : Fin J := ⟨j2, lt_trans hj2 hjVal₁⟩
           let qRep2 := readFieldElem m wf cur1
           let prm2 := tvReadStageParam M m b a J D wT wH jBlkBits tPosBits rPrefLen Q T
             densBits trialBits recBits x j2Fin
           let tbl2 := prevTbls.getD j2 #[]
           let (c2Ok, d2) := checkT3MajorityCert irred m irredQ logQ M
             (2 * b) hIdx ha₁ prm2 tbl2 wf (cur1 + m) qPt2 qRep2
           (c2Ok, cur1 + m + d2, qRep2)
         else (false, cur1, 0)
       else (ok1, cur1, 0)
     let val := evalT5StageRule irred m b op₁ xPt r1 r2
     let bit := gfLambda (gfMul irred m uVal val)
     (ok2, cur2, patArr.push bit)) =
    tvPatAfterAddr M m b J D a hIdx wT wH logQ Q T ha₂ irred irredQ wf jFin₂ op₂
      u1₂ u2₂ readPrm₂ prevTbls cur patArr ac₂ := by
  cases jFin₂ with
  | mk v₂ hv₂ =>
    dsimp only at hjFin
    subst hjFin
    subst hop; subst hu1; subst hu2; subst hac
    have hread' : readPrm₂ = tvReadStageParam M m b a J D wT wH jBlkBits tPosBits rPrefLen Q T
        densBits trialBits recBits x := (funext hread).symm
    subst hread'
    rfl

private lemma tvPatAfterAddr_eq_raw (M : ℕ) (ha_valid : t4A M = (t4B M + 1) * t4M M)
    (x : Fin M → Bool) (wf : ℕ → Bool) (jFin : Fin (t4J M)) (op : T5StageOp)
    (useQ1 useQ2 : Bool) (hu1 : useQ1 = opUsesQ1 op) (hu2 : useQ2 = opUsesQ2 op)
    (readPrm : Fin (t4J M) →
      StageAuditParam (t4D M) (t4A M) (t4WT M) (t4WH M) (t4Q M) (t4T M) (t4B M))
    (hread : ∀ j : Fin (t4J M), readPrm j = padStagePrm M x j.val)
    (prevTbls : Array (Array (Array Bool))) (cur : ℕ) (patArr : Array Bool)
    {ac₁ ac₂ : Fin ((t4B M + 1) * t4M M) → Bool} (hac : ac₁ = ac₂) :
    tvPatAfterAddr M (t4M M) (t4B M) (t4J M) (t4D M) (t4A M) (t4HIdx M) (t4WT M) (t4WH M)
      (t4LogQ M) (t4Q M) (t4T M) ha_valid (findIrredF2 (t4M M)) (findIrredF2 (t4LogQ M))
      wf jFin op useQ1 useQ2 readPrm prevTbls cur patArr ac₁ =
    (let (xPt, uVal) := unpackFieldQuery (t4M M) (t4B M) ac₂
     padPatStepAux M x ha_valid wf jFin prevTbls cur patArr op xPt uVal) := by
  subst hu1; subst hu2; subst hac
  unfold tvPatAfterAddr padPatStepAux
  dsimp only
  have hite : ∀ {α : Sort _} {P : Prop} [Decidable P] {t₁ t₂ e₁ e₂ : α},
      t₁ = t₂ → e₁ = e₂ → (if P then t₁ else e₁) = (if P then t₂ else e₂) := by
    rintro _ _ _ _ _ _ _ rfl rfl; rfl
  have hq1 :
      (if opUsesQ1 op then
        if hj1 : (t5StageQueries (t4B M) op
            (unpackFieldQuery (t4M M) (t4B M) ac₁).1).1.1 < jFin.val then
          let j1 := (t5StageQueries (t4B M) op
            (unpackFieldQuery (t4M M) (t4B M) ac₁).1).1.1
          let qPt1 := (t5StageQueries (t4B M) op
            (unpackFieldQuery (t4M M) (t4B M) ac₁).1).1.2
          let j1Fin : Fin (t4J M) := ⟨j1, lt_trans hj1 jFin.isLt⟩
          let qRep1 := readFieldElem (t4M M) wf cur
          let prm1 := readPrm j1Fin
          let tbl1 := prevTbls.getD j1 #[]
          let (c1Ok, d1) := checkT3MajorityCert (findIrredF2 (t4M M)) (t4M M)
            (findIrredF2 (t4LogQ M)) (t4LogQ M) M (2 * t4B M) (t4HIdx M) ha_valid prm1 tbl1
            wf (cur + t4M M) qPt1 qRep1
          (c1Ok, cur + t4M M + d1, qRep1)
        else (false, cur, 0)
      else (true, cur, 0)) =
      (if opUsesQ1 op then
        if hj1 : (t5StageQueries (t4B M) op
            (unpackFieldQuery (t4M M) (t4B M) ac₁).1).1.1 < jFin.val then
          let j1 := (t5StageQueries (t4B M) op
            (unpackFieldQuery (t4M M) (t4B M) ac₁).1).1.1
          let qPt1 := (t5StageQueries (t4B M) op
            (unpackFieldQuery (t4M M) (t4B M) ac₁).1).1.2
          let qRep1 := readFieldElem (t4M M) wf cur
          let prm1 := padStagePrm M x j1
          let tbl1 := prevTbls.getD j1 #[]
          let (c1Ok, d1) := checkT3MajorityCert (findIrredF2 (t4M M)) (t4M M)
            (findIrredF2 (t4LogQ M)) (t4LogQ M) M (2 * t4B M) (t4HIdx M) ha_valid prm1 tbl1
            wf (cur + t4M M) qPt1 qRep1
          (c1Ok, cur + t4M M + d1, qRep1)
        else (false, cur, 0)
      else (true, cur, 0)) := by
    apply hite
    · apply dite_congr_eq
      · intro hj1
        dsimp only
        rw [hread ⟨_, lt_trans hj1 jFin.isLt⟩]
      · intro _; rfl
    · rfl
  have hq2 : ∀ (ok1 : Bool) (cur1 : ℕ),
      (if ok1 && opUsesQ2 op then
        if hj2 : (t5StageQueries (t4B M) op
            (unpackFieldQuery (t4M M) (t4B M) ac₁).1).2.1 < jFin.val then
          let j2 := (t5StageQueries (t4B M) op
            (unpackFieldQuery (t4M M) (t4B M) ac₁).1).2.1
          let qPt2 := (t5StageQueries (t4B M) op
            (unpackFieldQuery (t4M M) (t4B M) ac₁).1).2.2
          let j2Fin : Fin (t4J M) := ⟨j2, lt_trans hj2 jFin.isLt⟩
          let qRep2 := readFieldElem (t4M M) wf cur1
          let prm2 := readPrm j2Fin
          let tbl2 := prevTbls.getD j2 #[]
          let (c2Ok, d2) := checkT3MajorityCert (findIrredF2 (t4M M)) (t4M M)
            (findIrredF2 (t4LogQ M)) (t4LogQ M) M (2 * t4B M) (t4HIdx M) ha_valid prm2 tbl2
            wf (cur1 + t4M M) qPt2 qRep2
          (c2Ok, cur1 + t4M M + d2, qRep2)
        else (false, cur1, 0)
      else (ok1, cur1, 0)) =
      (if ok1 && opUsesQ2 op then
        if hj2 : (t5StageQueries (t4B M) op
            (unpackFieldQuery (t4M M) (t4B M) ac₁).1).2.1 < jFin.val then
          let j2 := (t5StageQueries (t4B M) op
            (unpackFieldQuery (t4M M) (t4B M) ac₁).1).2.1
          let qPt2 := (t5StageQueries (t4B M) op
            (unpackFieldQuery (t4M M) (t4B M) ac₁).1).2.2
          let qRep2 := readFieldElem (t4M M) wf cur1
          let prm2 := padStagePrm M x j2
          let tbl2 := prevTbls.getD j2 #[]
          let (c2Ok, d2) := checkT3MajorityCert (findIrredF2 (t4M M)) (t4M M)
            (findIrredF2 (t4LogQ M)) (t4LogQ M) M (2 * t4B M) (t4HIdx M) ha_valid prm2 tbl2
            wf (cur1 + t4M M) qPt2 qRep2
          (c2Ok, cur1 + t4M M + d2, qRep2)
        else (false, cur1, 0)
      else (ok1, cur1, 0)) := by
    intro ok1 cur1
    apply hite
    · apply dite_congr_eq
      · intro hj2
        dsimp only
        rw [hread ⟨_, lt_trans hj2 jFin.isLt⟩]
      · intro _; rfl
    · rfl
  conv_lhs =>
    rw [hq1]
    rw [hq2 _ _]

private lemma transferVerifies_hvalid_raw {M : ℕ}
    (hvalid : 1 + t4N M + t4J M * t4RecBits M ≤ M ∧ 1 ≤ t4M M ∧ 1 ≤ t4J M ∧
      1 ≤ t4B M ∧ 1 ≤ t4N M ∧ t4A M = (t4B M + 1) * t4M M) :
    1 + M / 2 + t4J M * (t4JBlkBits M + t4TPosBits M + 1 + t4RPrefLen M +
      t4A M * t4Q M + Nat.clog 2 (128 * M * M * M * M + 2) + t4T M * t4TrialBits M) ≤ M ∧
      1 ≤ t4M M ∧ 1 ≤ t4J M ∧ 1 ≤ t4B M ∧ 1 ≤ M / 2 ∧ t4A M = (t4B M + 1) * t4M M := by
  have h := hvalid
  unfold t4N t4RecBits at h
  rw [← t4DensBits_eq M] at h
  exact h

private lemma tv_checkT3_congr {irred m irredQ logQ M b2 hIdx a b D wT wH Q T : ℕ}
    {ha₁ ha₂ : a = (b + 1) * m} {prm₁ prm₂ : StageAuditParam D a wT wH Q T b}
    {tbl₁ tbl₂ : Array (Array Bool)} {wf : ℕ → Bool} {cur : ℕ}
    {qPt₁ qPt₂ : Fin b → ℕ} {qRep : ℕ}
    (hprm : prm₁ = prm₂) (htbl : tbl₁ = tbl₂) (hq : qPt₁ = qPt₂) :
    checkT3MajorityCert irred m irredQ logQ M b2 hIdx ha₁ prm₁ tbl₁ wf cur qPt₁ qRep =
    checkT3MajorityCert irred m irredQ logQ M b2 hIdx ha₂ prm₂ tbl₂ wf cur qPt₂ qRep := by
  subst hprm; subst htbl; subst hq; rfl

private lemma tv_mode0_step_congr {irred m irredQ logQ M b2 hIdx a b D wT wH Q T : ℕ}
    {ha₁ ha₂ : a = (b + 1) * m} {wf : ℕ → Bool}
    {payOk₁ payOk₂ : Bool} (hpay : payOk₁ = payOk₂)
    {prm₁ prm₂ : StageAuditParam D a wT wH Q T b} (hprm : prm₁ = prm₂)
    {aud₁ aud₂ : Bool × ℕ × Array (Array (Array Bool))} (haud : aud₁ = aud₂)
    {jReq₁ jReq₂ coord₁ coord₂ : ℕ} (hj : jReq₁ = jReq₂) (hc : coord₁ = coord₂)
    {xReq₁ xReq₂ : Fin b → ℕ} (hx : xReq₁ = xReq₂) :
    (payOk₁ && (checkT3MajorityCert irred m irredQ logQ M b2 hIdx ha₁ prm₁
        (aud₁.2.2.getD jReq₁ #[]) wf (aud₁.2.1 + m) xReq₁
        (readFieldElem m wf aud₁.2.1)).1 &&
      (readFieldElem m wf aud₁.2.1).testBit coord₁,
     aud₁.2.1 + m + (checkT3MajorityCert irred m irredQ logQ M b2 hIdx ha₁ prm₁
        (aud₁.2.2.getD jReq₁ #[]) wf (aud₁.2.1 + m) xReq₁
        (readFieldElem m wf aud₁.2.1)).2) =
    (payOk₂ && (checkT3MajorityCert irred m irredQ logQ M b2 hIdx ha₂ prm₂
        (aud₂.2.2.getD jReq₂ #[]) wf (aud₂.2.1 + m) xReq₂
        (readFieldElem m wf aud₂.2.1)).1 &&
      (readFieldElem m wf aud₂.2.1).testBit coord₂,
     aud₂.2.1 + m + (checkT3MajorityCert irred m irredQ logQ M b2 hIdx ha₂ prm₂
        (aud₂.2.2.getD jReq₂ #[]) wf (aud₂.2.1 + m) xReq₂
        (readFieldElem m wf aud₂.2.1)).2) := by
  subst hpay; subst hprm; subst haud; subst hj; subst hc; subst hx; rfl

private lemma tv_decide_bounds_congr {a₁ a₂ b₁ b₂ wb tb : ℕ}
    {d₁ : Decidable (a₁ ≤ wb ∧ a₂ ≤ tb)} {d₂ : Decidable (b₁ ≤ wb ∧ b₂ ≤ tb)}
    (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) :
    @decide (a₁ ≤ wb ∧ a₂ ≤ tb) d₁ = @decide (b₁ ≤ wb ∧ b₂ ≤ tb) d₂ := by
  rcases h₁ with rfl
  rcases h₂ with rfl
  exact congrArg (@decide _) (Subsingleton.elim d₁ d₂)

private lemma tv_getD_congr {α : Type _} {a₁ a₂ : Array α} {i₁ i₂ : ℕ} {d : α}
    (ha : a₁ = a₂) (hi : i₁ = i₂) : a₁.getD i₁ d = a₂.getD i₂ d := by
  subst ha; subst hi; rfl

private lemma tv_oracle_some {M : ℕ} {o : List ((Fin (natRoot200 M) → Bool) × Bool)}
    {k' : ℕ} (hk : k' = natRoot200 M) (jb : Fin k' → Bool)
    {fst : Fin (natRoot200 M) → Bool} {ans : Bool}
    (ho : o.find? (fun p => (List.finRange (natRoot200 M)).all fun idx =>
        decide (p.1 idx == jb ⟨idx.val, by omega⟩)) = some (fst, ans)) :
    tvMode1Oracle M o k' jb = ans := by
  unfold tvMode1Oracle
  rw [dif_pos hk]
  dsimp only
  rw [ho]

private lemma tv_oracle_none {M : ℕ} {o : List ((Fin (natRoot200 M) → Bool) × Bool)}
    {k' : ℕ} (hk : k' = natRoot200 M) (jb : Fin k' → Bool)
    (ho : o.find? (fun p => (List.finRange (natRoot200 M)).all fun idx =>
        decide (p.1 idx == jb ⟨idx.val, by omega⟩)) = none) :
    tvMode1Oracle M o k' jb = false := by
  unfold tvMode1Oracle
  rw [dif_pos hk]
  dsimp only
  rw [ho]

private lemma tv_oracle_neg {M : ℕ} {o : List ((Fin (natRoot200 M) → Bool) × Bool)}
    {k' : ℕ} (hk : k' ≠ natRoot200 M) (jb : Fin k' → Bool) :
    tvMode1Oracle M o k' jb = false := by
  unfold tvMode1Oracle
  exact dif_neg hk

private lemma tv_mode1_fold_body_congr {M m b a D hIdx wT wH logQ Q T : ℕ}
    {ha₁ ha₂ : a = (b + 1) * m} {irred irredQ : ℕ} {wf : ℕ → Bool}
    {prm₁ prm₂ : StageAuditParam D a wT wH Q T b} (hprm : prm₁ = prm₂)
    {tbl₁ tbl₂ : Array (Array Bool)} (htbl : tbl₁ = tbl₂)
    (hirr : irred = findIrredF2 m) (hirrQ : irredQ = findIrredF2 logQ)
    (acc : Bool × ℕ × List ((Fin (natRoot200 M) → Bool) × Bool))
    (jb : Fin (natRoot200 M) → Bool) :
    (if !acc.1 then acc
     else
       ((checkT3MajorityCert irred m irredQ logQ M (2 * b) hIdx ha₁ prm₁ tbl₁ wf
           (acc.2.1 + m)
           (fun idx => if hidx : idx.val < natRoot200 M then
             if jb ⟨idx.val, hidx⟩ then 1 else 0 else 0)
           (readFieldElem m wf acc.2.1)).1,
        acc.2.1 + m + (checkT3MajorityCert irred m irredQ logQ M (2 * b) hIdx ha₁ prm₁ tbl₁ wf
           (acc.2.1 + m)
           (fun idx => if hidx : idx.val < natRoot200 M then
             if jb ⟨idx.val, hidx⟩ then 1 else 0 else 0)
           (readFieldElem m wf acc.2.1)).2,
        acc.2.2 ++ [(jb, gfLambda (readFieldElem m wf acc.2.1))])) =
    tvMode1StepRaw M m b a D hIdx wT wH logQ Q T ha₂ wf prm₂ tbl₂ acc jb := by
  subst hprm; subst htbl; subst hirr; subst hirrQ; rfl

private lemma dite_nat_lt_congr {α : Sort _} {a₁ a₂ b₁ b₂ : ℕ}
    {t₁ : a₁ < b₁ → α} {t₂ : a₂ < b₂ → α} {e₁ e₂ : α}
    (ha : a₁ = a₂) (hb : b₁ = b₂)
    (ht : a₁ = a₂ → ∀ (h₁ : a₁ < b₁) (h₂ : a₂ < b₂), t₁ h₁ = t₂ h₂) (he : e₁ = e₂) :
    (if h₁ : a₁ < b₁ then t₁ h₁ else e₁) = (if h₂ : a₂ < b₂ then t₂ h₂ else e₂) := by
  subst ha; subst hb
  by_cases h : a₁ < b₁
  · rw [dif_pos h, dif_pos h]; exact ht rfl h h
  · rw [dif_neg h, dif_neg h]; exact he

private lemma bool_ite_congr {α : Sort _} {c₁ c₂ : Bool} {t₁ t₂ e₁ e₂ : α}
    (hc : c₁ = c₂) (ht : t₁ = t₂) (he : e₁ = e₂) :
    (if c₁ then t₁ else e₁) = (if c₂ then t₂ else e₂) := by
  subst hc; subst ht; subst he; rfl

private lemma tv_checkT3_full_congr {irred m irredQ logQ M b2 hIdx a b D wT wH Q T : ℕ}
    {ha₁ ha₂ : a = (b + 1) * m} {prm₁ prm₂ : StageAuditParam D a wT wH Q T b}
    {tbl₁ tbl₂ : Array (Array Bool)} {wf : ℕ → Bool} {cur₁ cur₂ : ℕ}
    {qPt₁ qPt₂ : Fin b → ℕ} {qRep₁ qRep₂ : ℕ}
    (hprm : prm₁ = prm₂) (htbl : tbl₁ = tbl₂) (hq : qPt₁ = qPt₂)
    (hcur : cur₁ = cur₂) (hr : qRep₁ = qRep₂) :
    checkT3MajorityCert irred m irredQ logQ M b2 hIdx ha₁ prm₁ tbl₁ wf cur₁ qPt₁ qRep₁ =
    checkT3MajorityCert irred m irredQ logQ M b2 hIdx ha₂ prm₂ tbl₂ wf cur₂ qPt₂ qRep₂ := by
  subst hprm; subst htbl; subst hq; subst hcur; subst hr; rfl

private lemma tv_q_res_congr {m : ℕ} {c₁ c₂ : Bool × ℕ} {cur₁ cur₂ r₁ r₂ : ℕ}
    (hc : c₁ = c₂) (hcur : cur₁ = cur₂) (hr : r₁ = r₂) :
    (c₁.1, cur₁ + m + c₁.2, r₁) = (c₂.1, cur₂ + m + c₂.2, r₂) := by
  subst hc; subst hcur; subst hr; rfl

private lemma tv_stageParam_base_congr
    {M m b a D wT wH jBlkBits tPosBits Q T densBits trialBits : ℕ}
    (x : Fin M → Bool) {r₁ r₂ : ℕ} (hr : r₁ = r₂) :
    ({ jBlk := readFinBE x jBlkBits r₁
       tPos := readFinBE x tPosBits (r₁ + jBlkBits)
       cBit := if hc : r₁ + jBlkBits + tPosBits < M then
         x ⟨r₁ + jBlkBits + tPosBits, hc⟩ else false
       rPref := fun p =>
         if hp : r₁ + jBlkBits + tPosBits + 1 + p.val < M then
           x ⟨r₁ + jBlkBits + tPosBits + 1 + p.val, hp⟩ else false
       arrExt := fun r col =>
         if ha : r₁ + jBlkBits + tPosBits + 1 + (wT + wH) + (r.val * Q + col.val) < M then
           x ⟨r₁ + jBlkBits + tPosBits + 1 + (wT + wH) + (r.val * Q + col.val), ha⟩ else false
       densInt := readFinBE x densBits (r₁ + jBlkBits + tPosBits + 1 + (wT + wH) + a * Q)
       trials := fun t =>
         (readFinBE x m (r₁ + jBlkBits + tPosBits + 1 + (wT + wH) + a * Q + densBits +
            t.val * trialBits),
          fun idx => readFinBE x m (r₁ + jBlkBits + tPosBits + 1 + (wT + wH) + a * Q + densBits +
            t.val * trialBits + m + idx.val * m),
          fun idx => readFinBE x m (r₁ + jBlkBits + tPosBits + 1 + (wT + wH) + a * Q + densBits +
            t.val * trialBits + (b + 1) * m + idx.val * m),
          readFinBE x m (r₁ + jBlkBits + tPosBits + 1 + (wT + wH) + a * Q + densBits +
            t.val * trialBits + (2 * b + 1) * m)) } :
      StageAuditParam D a wT wH Q T b) =
    { jBlk := readFinBE x jBlkBits r₂
      tPos := readFinBE x tPosBits (r₂ + jBlkBits)
      cBit := if hc : r₂ + jBlkBits + tPosBits < M then
        x ⟨r₂ + jBlkBits + tPosBits, hc⟩ else false
      rPref := fun p =>
        if hp : r₂ + jBlkBits + tPosBits + 1 + p.val < M then
          x ⟨r₂ + jBlkBits + tPosBits + 1 + p.val, hp⟩ else false
      arrExt := fun r col =>
        if ha : r₂ + jBlkBits + tPosBits + 1 + (wT + wH) + (r.val * Q + col.val) < M then
          x ⟨r₂ + jBlkBits + tPosBits + 1 + (wT + wH) + (r.val * Q + col.val), ha⟩ else false
      densInt := readFinBE x densBits (r₂ + jBlkBits + tPosBits + 1 + (wT + wH) + a * Q)
      trials := fun t =>
        (readFinBE x m (r₂ + jBlkBits + tPosBits + 1 + (wT + wH) + a * Q + densBits +
           t.val * trialBits),
         fun idx => readFinBE x m (r₂ + jBlkBits + tPosBits + 1 + (wT + wH) + a * Q + densBits +
           t.val * trialBits + m + idx.val * m),
         fun idx => readFinBE x m (r₂ + jBlkBits + tPosBits + 1 + (wT + wH) + a * Q + densBits +
           t.val * trialBits + (b + 1) * m + idx.val * m),
         readFinBE x m (r₂ + jBlkBits + tPosBits + 1 + (wT + wH) + a * Q + densBits +
           t.val * trialBits + (2 * b + 1) * m)) } := by
  subst hr; rfl

private lemma tv_pat_tuple_congr {irred m b : ℕ} {op₁ op₂ : T5StageOp}
    {patArr : Array Bool} {ac₁ ac₂ : Fin ((b + 1) * m) → Bool}
    {s01 s02 s1 s2 : Bool × ℕ × ℕ}
    (hop : op₁ = op₂) (hac : ac₁ = ac₂)
    (hs0 : op₁ = op₂ →
      t5StageQueries b op₁ (unpackFieldQuery m b ac₁).1 =
        t5StageQueries b op₂ (unpackFieldQuery m b ac₂).1 →
      s01 = s02)
    (hs : op₁ = op₂ →
      t5StageQueries b op₁ (unpackFieldQuery m b ac₁).1 =
        t5StageQueries b op₂ (unpackFieldQuery m b ac₂).1 →
      s01 = s02 → s1 = s2) :
    (s1.1, s1.2.1,
      patArr.push (gfLambda (gfMul irred m (unpackFieldQuery m b ac₁).2
        (evalT5StageRule irred m b op₁ (unpackFieldQuery m b ac₁).1 s01.2.2 s1.2.2)))) =
    (s2.1, s2.2.1,
      patArr.push (gfLambda (gfMul irred m (unpackFieldQuery m b ac₂).2
        (evalT5StageRule irred m b op₂ (unpackFieldQuery m b ac₂).1 s02.2.2 s2.2.2)))) := by
  have hxp : (unpackFieldQuery m b ac₁).1 = (unpackFieldQuery m b ac₂).1 :=
    congrArg (fun ac => (unpackFieldQuery m b ac).1) hac
  have hu : (unpackFieldQuery m b ac₁).2 = (unpackFieldQuery m b ac₂).2 :=
    congrArg (fun ac => (unpackFieldQuery m b ac).2) hac
  have htq : t5StageQueries b op₁ (unpackFieldQuery m b ac₁).1 =
      t5StageQueries b op₂ (unpackFieldQuery m b ac₂).1 := by
    rw [hop, hxp]
  have hs0' := hs0 hop htq
  have hs' := hs hop htq hs0'
  subst hop
  rw [hu, hxp, hs0', hs']

private lemma with_eq_arg {α : Type _} {a b : α} {P : Prop}
    (h : a = b → P) (hab : a = b) : P := h hab

private lemma transferVerifies_h1 (M : ℕ) (x : Fin M → Bool) (w : List Bool)
    (hM4 : ¬ M < 4) (hwlen : ¬ w.length > transferWitBound M)
    (hvalid : 1 + t4N M + t4J M * t4RecBits M ≤ M ∧ 1 ≤ t4M M ∧ 1 ≤ t4J M ∧
      1 ≤ t4B M ∧ 1 ≤ t4N M ∧ t4A M = (t4B M + 1) * t4M M) :
    let _n := M / 2
    let k := natRoot200 M
    let L := Nat.clog 2 (M + 2)
    let m := 40 * L
    let lQ := Nat.clog 2 (k + 2)
    let cfgBits := 1 + 4 * lQ + 2 * (k + 1) + (k + 1)
    let lHalf := 2 * k + 3 * cfgBits
    let b := 2 * lHalf
    let a := (b + 1) * m
    let sched := t5Schedule k
    let J := sched.length
    let D := (M + 2) ^ 2
    let hIdx := Nat.clog 2 (2 + a + D + 2)
    let wT := 32 * L
    let wH := 2 * m + 1
    let tblEntries := (D + 1) * (wT + wH)
    let jBlkBits := Nat.clog 2 (D + 2)
    let tPosBits := Nat.clog 2 (wT + wH + 2)
    let rPrefLen := wT + wH
    let logQ := max (Nat.clog 2 (a + 2)) ((Nat.clog 2 (tblEntries + 2) + 30) / 31)
    let Q := 2 ^ logQ
    let T := a + Nat.clog 2 (J + 1) + 2
    let densBits := Nat.clog 2 (128 * M * M * M * M + 2)
    let trialBits := (2 * b + 2) * m
    let recBits := jBlkBits + tPosBits + 1 + rPrefLen + a * Q + densBits + T * trialBits
    transferVerifies M x w =
      tvFn M x w m b a sched J D hIdx wT wH tblEntries jBlkBits tPosBits rPrefLen logQ Q T
        densBits trialBits recBits (by exact transferVerifies_hvalid_raw hvalid) := by
  intro _n _k _L m _lQ _cfgBits _lHalf b a sched J D hIdx wT wH tblEntries jBlkBits tPosBits
    rPrefLen logQ Q T densBits trialBits recBits
  have hvalid_exp := transferVerifies_hvalid_raw hvalid
  dsimp only [t4K, t4L, t4M, t4B, t4A, t4J, t4D, t4HIdx, t4WT, t4WH, t4TblEntries,
    t4JBlkBits, t4TPosBits, t4RPrefLen, t4LogQ, t4Q, t4T, t4TrialBits,
    t5VarCount, t5VarHalf] at hvalid_exp
  have hand : ∀ {a₁ a₂ b₁ b₂ : Bool}, a₁ = a₂ → b₁ = b₂ → (a₁ && b₁) = (a₂ && b₂) := by
    rintro _ _ _ _ rfl rfl; rfl
  have hite : ∀ {α : Sort _} {P : Prop} [Decidable P] {t₁ t₂ e₁ e₂ : α},
      t₁ = t₂ → e₁ = e₂ → (if P then t₁ else e₁) = (if P then t₂ else e₂) := by
    rintro _ _ _ _ _ _ _ rfl rfl; rfl
  have hprod2 : ∀ {b₁ b₂ : Bool × ℕ × Array Bool} (s : Array (Array Bool)),
      b₁ = b₂ → (b₁.1, b₁.2.1, s.push b₁.2.2) = (b₂.1, b₂.2.1, s.push b₂.2.2) := by
    rintro _ _ s rfl; rfl
  have hpair : ∀ {a₁ a₂ : Bool} {b₁ b₂ : ℕ},
      a₁ = a₂ → b₁ = b₂ → (a₁, b₁) = (a₂, b₂) := by
    rintro _ _ _ _ rfl rfl; rfl
  conv_lhs =>
    unfold transferVerifies
    rw [dif_neg hM4, dif_neg hwlen]
    dsimp only
    rw [dif_pos hvalid_exp]
  conv_rhs =>
    dsimp only [tvFn]
    rw [tvTailMatch_eq_proj]
    unfold tvTailProj
    dsimp only
  let rhsAud := tvAudSt M m b a J D hIdx wT wH tblEntries logQ Q T
    hvalid_exp.2.2.2.2.2 hvalid_exp.2.2.1 sched (fun idx => w.getD idx false)
    (tvReadStageParam M m b a J D wT wH jBlkBits tPosBits rPrefLen Q T densBits trialBits
      recBits x)
    (if x ⟨0, by omega⟩ then J - 1
      else min (J - 1) (readFinBE (fun j : Fin (M / 2) => x ⟨1 + j.val, by omega⟩)
        (Nat.clog 2 (J + 2)) 0))
  let rhsMode : Bool × ℕ :=
    if x ⟨0, by omega⟩ then
      let jLast : Fin J := ⟨J - 1, Nat.sub_lt hvalid_exp.2.2.1 (by decide)⟩
      let prmLast := tvReadStageParam M m b a J D wT wH jBlkBits tPosBits rPrefLen Q T
        densBits trialBits recBits x jLast
      let tblLast := rhsAud.2.2.getD (J - 1) #[]
      let jobs := extractDiagJobs M fun j => x ⟨1 + j.val, by omega⟩
      let modeFold := jobs.foldl
        (tvMode1StepRaw M m b a D hIdx wT wH logQ Q T hvalid_exp.2.2.2.2.2
          (fun idx => w.getD idx false) prmLast tblLast)
        (true, rhsAud.2.1, [])
      (modeFold.1 && diagHWithOracle (tvMode1Oracle M modeFold.2.2) M
        (fun j => x ⟨1 + j.val, by omega⟩), modeFold.2.1)
    else if hjReq : readFinBE (fun j : Fin (M / 2) => x ⟨1 + j.val, by omega⟩)
        (Nat.clog 2 (J + 2)) 0 < J then
      let pay : Fin (M / 2) → Bool := fun j => x ⟨1 + j.val, by omega⟩
      let jReqBits := Nat.clog 2 (J + 2)
      let coordBits := Nat.clog 2 (m + 2)
      let jReq := readFinBE pay jReqBits 0
      let coordReq := readFinBE pay coordBits jReqBits
      let xReq : Fin b → ℕ := fun idx =>
        readFinBE pay m (jReqBits + coordBits + idx.val * m)
      let mode0PayOk := decide (jReq < J ∧ coordReq < m ∧
        jReqBits + coordBits + b * m ≤ M / 2) &&
        (List.finRange (M / 2)).all fun idx =>
          if jReqBits + coordBits + b * m ≤ idx.val then !pay idx else true
      let prmReq := tvReadStageParam M m b a J D wT wH jBlkBits tPosBits rPrefLen Q T
        densBits trialBits recBits x ⟨jReq, hjReq⟩
      let tblReq := rhsAud.2.2.getD jReq #[]
      let rep := readFieldElem m (fun idx => w.getD idx false) rhsAud.2.1
      let certRes := checkT3MajorityCert (findIrredF2 m) m (findIrredF2 logQ) logQ M
        (2 * b) hIdx hvalid_exp.2.2.2.2.2 prmReq tblReq
        (fun idx => w.getD idx false) (rhsAud.2.1 + m) xReq rep
      (mode0PayOk && certRes.1 && rep.testBit coordReq, rhsAud.2.1 + m + certRes.2)
    else (false, rhsAud.2.1)
  apply with_eq_arg (b := rhsAud)
  · intro haud
    apply with_eq_arg (b := rhsMode)
    · intro hmode
      refine hand (hand (hand (hand rfl rfl) (congrArg Prod.fst haud))
        (congrArg Prod.fst hmode)) ?_
      with_reducible apply tv_decide_bounds_congr
      · exact congrArg Prod.snd hmode
      · exact congrArg Prod.snd hmode
    · with_reducible apply hite
      · let rhsMf := (extractDiagJobs M fun j => x ⟨1 + j.val, by omega⟩).foldl
          (tvMode1StepRaw M m b a D hIdx wT wH logQ Q T hvalid_exp.2.2.2.2.2
            (fun idx => w.getD idx false)
            (tvReadStageParam M m b a J D wT wH jBlkBits tPosBits rPrefLen Q T densBits
              trialBits recBits x ⟨J - 1, Nat.sub_lt hvalid_exp.2.2.1 (by decide)⟩)
            (rhsAud.2.2.getD (J - 1) #[]))
          (true, rhsAud.2.1, [])
        apply with_eq_arg (b := rhsMf)
        · intro hmf
          apply hpair
          · apply hand
            · exact congrArg Prod.fst hmf
            · apply congrArg (fun q => diagHWithOracle q M _)
              funext k' jb
              by_cases hk : k' = natRoot200 M
              · conv_lhs =>
                  rw [dif_pos hk, congrArg (fun mf => mf.2.2) hmf]
                split <;> rename_i hopt1
                · with_reducible exact (tv_oracle_some hk jb hopt1).symm
                · with_reducible exact (tv_oracle_none hk jb hopt1).symm
              · conv_lhs => rw [dif_neg hk]
                with_reducible exact (tv_oracle_neg hk jb).symm
          · exact congrArg (fun mf => mf.2.1) hmf
        · apply list_foldl_congr2
          · exact congrArg (fun a => (true, a.2.1, [])) haud
          · intro _acc _jb _
            apply tv_mode1_fold_body_congr
            · dsimp only [tvReadStageParam]; try rfl
            · with_reducible apply tv_getD_congr
              · exact congrArg (fun a => a.2.2) haud
              · rfl
            · rfl
            · rfl
      · apply dite_congr_eq
        · intro _hjReq
          exact tv_mode0_step_congr rfl (by dsimp only [tvReadStageParam]; try rfl) haud
            rfl rfl rfl
        · intro _
          exact congrArg (fun a => (false, a.2.1)) haud
  · conv_rhs =>
      dsimp only [rhsAud]
      unfold tvAudSt tvPatAfterAddr
      dsimp only [_n, _k, _L, m, _lQ, _cfgBits, _lHalf, b, a, sched, J, D, hIdx, wT, wH,
        tblEntries, jBlkBits, tPosBits, rPrefLen, logQ, Q, T, densBits, trialBits, recBits,
        tvReadStageParam]
    with_reducible apply list_foldl_congr; intro _st _j _
    with_reducible apply tv_stage_step_congr rfl
    with_reducible apply list_foldl_congr; intro _est _e _
    with_reducible apply hite rfl
    with_reducible apply hite rfl
    with_reducible apply hprod2
    with_reducible apply list_foldl_congr; intro _pst _pat _
    with_reducible apply hite rfl
    with_reducible apply tv_pat_tuple_congr
    · with_reducible rfl
    · funext idx
      with_reducible refine fin_fn_app_congr ?_ _ _ rfl
      with_reducible apply congrArg (evalT2SampleAddr _ _ _)
      funext r col
      apply arrPat_match_congr
      · with_reducible rfl
      · with_reducible rfl
    · intro hop htq
      have hj1' := congrArg (fun q => q.1.1) htq
      have hq1' := congrArg (fun q => q.1.2) htq
      with_reducible apply bool_ite_congr (congrArg opUsesQ1 hop) _ rfl
      with_reducible apply dite_nat_lt_congr hj1' rfl _ rfl
      intro hj1 _ _
      with_reducible apply tv_q_res_congr _ rfl rfl
      with_reducible apply tv_checkT3_full_congr _ (tv_getD_congr rfl hj1) hq1' rfl rfl
      with_reducible apply tv_stageParam_base_congr x
      rw [hj1]
    · intro hop htq hs0
      have hcur1 := congrArg (fun s : Bool × ℕ × ℕ => s.2.1) hs0
      have hj2' := congrArg (fun q => q.2.1) htq
      have hq2' := congrArg (fun q => q.2.2) htq
      have huse2 := hand (congrArg Prod.fst hs0) (congrArg opUsesQ2 hop)
      have hel1 := congrArg (fun s : Bool × ℕ × ℕ => (s.1, s.2.1, 0)) hs0
      have hel2 := congrArg (fun c => (false, c, 0)) hcur1
      with_reducible apply bool_ite_congr huse2 _ hel1
      with_reducible apply dite_nat_lt_congr hj2' rfl _ hel2
      intro hj2 _ _
      with_reducible apply tv_q_res_congr _ hcur1 _
      · with_reducible apply tv_checkT3_full_congr _ (tv_getD_congr rfl hj2) hq2' _ _
        · with_reducible apply tv_stageParam_base_congr x
          rw [hj2]
        · with_reducible exact congrArg (fun c => c + m) hcur1
        · with_reducible exact congrArg (readFieldElem m (fun idx => w.getD idx false)) hcur1
      · with_reducible exact congrArg (readFieldElem m (fun idx => w.getD idx false)) hcur1

private lemma transferVerifies_h2 (M : ℕ) (x : Fin M → Bool) (w : List Bool)
    (hvalid : 1 + t4N M + t4J M * t4RecBits M ≤ M ∧ 1 ≤ t4M M ∧ 1 ≤ t4J M ∧
      1 ≤ t4B M ∧ 1 ≤ t4N M ∧ t4A M = (t4B M + 1) * t4M M) :
    let _n := M / 2
    let k := natRoot200 M
    let L := Nat.clog 2 (M + 2)
    let m := 40 * L
    let lQ := Nat.clog 2 (k + 2)
    let cfgBits := 1 + 4 * lQ + 2 * (k + 1) + (k + 1)
    let lHalf := 2 * k + 3 * cfgBits
    let b := 2 * lHalf
    let a := (b + 1) * m
    let sched := t5Schedule k
    let J := sched.length
    let D := (M + 2) ^ 2
    let hIdx := Nat.clog 2 (2 + a + D + 2)
    let wT := 32 * L
    let wH := 2 * m + 1
    let tblEntries := (D + 1) * (wT + wH)
    let jBlkBits := Nat.clog 2 (D + 2)
    let tPosBits := Nat.clog 2 (wT + wH + 2)
    let rPrefLen := wT + wH
    let logQ := max (Nat.clog 2 (a + 2)) ((Nat.clog 2 (tblEntries + 2) + 30) / 31)
    let Q := 2 ^ logQ
    let T := a + Nat.clog 2 (J + 1) + 2
    let densBits := Nat.clog 2 (128 * M * M * M * M + 2)
    let trialBits := (2 * b + 2) * m
    let recBits := jBlkBits + tPosBits + 1 + rPrefLen + a * Q + densBits + T * trialBits
    tvFn M x w m b a sched J D hIdx wT wH tblEntries jBlkBits tPosBits rPrefLen logQ Q T
      densBits trialBits recBits (by exact transferVerifies_hvalid_raw hvalid) =
    tvFn M x w (t4M M) (t4B M) (t4A M) (t5Schedule (t4K M)) (t4J M) (t4D M) (t4HIdx M)
      (t4WT M) (t4WH M) (t4TblEntries M) (t4JBlkBits M) (t4TPosBits M) (t4RPrefLen M)
      (t4LogQ M) (t4Q M) (t4T M) (t4DensBits M) (t4TrialBits M) (t4RecBits M) hvalid := by
  dsimp only
  exact tvFn_densBits_congr (t4DensBits_eq M)

private lemma transferVerifies_open_valid (M : ℕ) (x : Fin M → Bool) (w : List Bool)
    (hM4 : ¬ M < 4) (hwlen : ¬ w.length > transferWitBound M)
    (hvalid : 1 + t4N M + t4J M * t4RecBits M ≤ M ∧ 1 ≤ t4M M ∧ 1 ≤ t4J M ∧
      1 ≤ t4B M ∧ 1 ≤ t4N M ∧ t4A M = (t4B M + 1) * t4M M) :
    let mode := x ⟨0, by have := hM4; omega⟩
    let payHalf : Fin (M / 2) → Bool := fun j =>
      x ⟨1 + j.val, by have := hvalid.1; have := t4N_eq M; omega⟩
    let padOk := (List.finRange M).all fun idx =>
      if 1 + t4N M + t4J M * t4RecBits M ≤ idx.val then !x idx else true
    let paramsValid := (List.finRange (t4J M)).all fun j =>
      let prm := padStagePrm M x j.val
      decide (prm.jBlk < t4D M + 1 ∧ prm.tPos < t4WT M + t4WH M) &&
        (List.finRange (t4T M)).all fun t => decide ((prm.trials t).1 ≠ 0)
    let wf := fun idx => w.getD idx false
    let stopStage := if mode then t4J M - 1
      else min (t4J M - 1) (readFinBE payHalf (t4JReqBits M) 0)
    let rawAudSt := (List.finRange (stopStage + 1)).foldl
      (fun st j => tvRawStageStep M hvalid.2.2.2.2.2 hvalid.2.2.1 x wf st j.val)
      (true, 0, Array.mkEmpty (stopStage + 1))
    let modeSt := tvRawModeSt M hvalid.2.2.2.2.2 hvalid.2.2.1 mode payHalf x wf rawAudSt
    transferVerifies M x w =
      (padOk && paramsValid && rawAudSt.1 && modeSt.1 &&
        decide (modeSt.2 ≤ w.length ∧ modeSt.2 ≤ transferTimeBound M)) := by
  intro mode0 payHalf0 padOk0 paramsValid0 wf0 stopStage0 rawAudSt0 modeSt0
  rw [transferVerifies_h1 M x w hM4 hwlen hvalid, transferVerifies_h2 M x w hvalid]
  unfold tvFn
  dsimp only
  rw [tvTailMatch_eq_proj]
  have hite : ∀ {α : Sort _} {P : Prop} [Decidable P] {t₁ t₂ e₁ e₂ : α},
      t₁ = t₂ → e₁ = e₂ → (if P then t₁ else e₁) = (if P then t₂ else e₂) := by
    rintro _ _ _ _ _ _ _ rfl rfl; rfl
  refine tv_body_congr _ rawAudSt0
    (tvTailProj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (fun audSt => padOk0 && paramsValid0 && audSt.1 &&
      (tvRawModeSt M hvalid.2.2.2.2.2 hvalid.2.2.1 mode0 payHalf0 x wf0 audSt).1 &&
      decide ((tvRawModeSt M hvalid.2.2.2.2.2 hvalid.2.2.1 mode0 payHalf0 x wf0 audSt).2 ≤
          w.length ∧
        (tvRawModeSt M hvalid.2.2.2.2.2 hvalid.2.2.1 mode0 payHalf0 x wf0 audSt).2 ≤
          transferTimeBound M)) ?_ ?_
  · unfold tvAudSt
    conv_rhs =>
      dsimp only [rawAudSt0, stopStage0, wf0, tvRawStageStep, tvRawEntryStep, tvRawPatStep,
        padStagePrm, t4N, t4JReqBits, t4CoordBits]
    apply list_foldl_congr
    intro st j _
    apply hite
    · rfl
    · have hprod3 : ∀ {a₁ a₂ : Bool × ℕ × Array (Array Bool)}
          (s : Array (Array (Array Bool))),
          a₁ = a₂ → (a₁.1, a₁.2.1, s.push a₁.2.2) = (a₂.1, a₂.2.1, s.push a₂.2.2) := by
        rintro _ _ s rfl; rfl
      apply hprod3
      apply list_foldl_congr
      intro est e _
      apply hite
      · rfl
      · apply hite
        · rfl
        · have hprod2 : ∀ {b₁ b₂ : Bool × ℕ × Array Bool} (s : Array (Array Bool)),
              b₁ = b₂ → (b₁.1, b₁.2.1, s.push b₁.2.2) = (b₂.1, b₂.2.1, s.push b₂.2.2) := by
            rintro _ _ s rfl; rfl
          apply hprod2
          apply list_foldl_congr
          intro pst pat _
          apply hite
          · rfl
          · apply tvPatAfterAddr_eq_raw M hvalid.2.2.2.2.2 x wf0 _ _ _ _ rfl rfl _
              (fun _ => rfl)
            funext idx
            refine fin_fn_app_congr ?_ _ _ rfl
            apply congrArg (evalT2SampleAddr _ _ _)
            funext r col
            exact arrPat_match_congr rfl rfl
  · intro audSt
    unfold tvTailProj
    conv_rhs =>
      dsimp only [paramsValid0, padOk0, payHalf0, mode0, wf0, tvRawModeSt,
        tvMode1FoldStep, padStagePrm, t4N, t4JReqBits, t4CoordBits]
    dsimp only [tvMode1StepRaw]
    apply tvTailProj_body_congr rfl rfl rfl
    apply hite
    · apply congrArg (fun mf : Bool × ℕ × List ((Fin (t4K M) → Bool) × Bool) =>
        (mf.1 && diagHWithOracle (tvMode1Oracle M mf.2.2) M payHalf0, mf.2.1))
      apply list_foldl_congr
      intro _acc _jb _
      apply hite <;> rfl
    · apply dite_congr_eq <;> intro <;> rfl

private lemma transferVerifies_t4PadInput_pre (M : ℕ) (tb : T4Asymp M)
    (mode : Bool) (pay : Fin (t4N M) → Bool) (params : Fin (t4J M) → T4StageParam M)
    (w : List Bool) (hw : w.length ≤ transferWitBound M) :
    let x := t4PadInput M mode pay (fun t => t4EncodeParam M (params t))
    let wf := fun idx => w.getD idx false
    let stopStage := if mode then t4J M - 1
      else min (t4J M - 1) (readFinBE (payToHalf pay) (t4JReqBits M) 0)
    let rawAudSt := (List.finRange (stopStage + 1)).foldl
      (fun st j => tvRawStageStep M tb.ha_eq tb.hJ_pos x wf st j.val)
      (true, 0, Array.mkEmpty (stopStage + 1))
    let modeSt := tvRawModeSt M tb.ha_eq tb.hJ_pos mode (payToHalf pay) x wf rawAudSt
    transferVerifies M x w =
      (rawAudSt.1 && modeSt.1 &&
        decide (modeSt.2 ≤ w.length ∧ modeSt.2 ≤ transferTimeBound M)) := by
  have : NeZero (t4M M) := t4M_neZero M
  intro x0 wf0 stopStage0 rawAudSt0 modeSt0
  have hM4 : ¬ M < 4 := by have := tb.hM4; omega
  have hwlen : ¬ w.length > transferWitBound M := by omega
  have hvalid : 1 + t4N M + t4J M * t4RecBits M ≤ M ∧ 1 ≤ t4M M ∧ 1 ≤ t4J M ∧
      1 ≤ t4B M ∧ 1 ≤ t4N M ∧ t4A M = (t4B M + 1) * t4M M :=
    ⟨tb.hrec_le, tb.hm_pos, tb.hJ_pos, tb.hb_pos, by have := tb.hn64; omega, tb.ha_eq⟩
  rw [transferVerifies_open_valid M x0 w hM4 hwlen hvalid]
  have hmode_x : x0 ⟨0, by have := hM4; omega⟩ = mode := by
    simp [x0, t4PadInput]
  have hpay_x : (fun j : Fin (t4N M) => x0 ⟨1 + j.val, by have := tb.hrec_le; omega⟩) = pay := by
    funext j
    have h1 : 1 + j.val < 1 + t4N M := by have := j.isLt; omega
    simp [x0, t4PadInput, h1]
  have hpay_half : (fun j : Fin (M / 2) =>
      x0 ⟨1 + j.val, by have := hvalid.1; have := t4N_eq M; omega⟩) = payToHalf pay := by
    funext j
    exact congrFun hpay_x (Fin.cast (t4N_eq M) j)
  have hpadOk : ((List.finRange M).all fun idx =>
      if 1 + t4N M + t4J M * t4RecBits M ≤ idx.val then !x0 idx else true) = true := by
    rw [List.all_eq_true]
    intro idx _
    split_ifs with hge
    · have h0 : idx.val ≠ 0 := by omega
      have h1 : ¬ idx.val < 1 + t4N M := by omega
      have h2 : ¬ idx.val < 1 + t4N M + t4J M * t4RecBits M := by omega
      simp [x0, t4PadInput, h0, h1, h2]
    · rfl
  have hparamsValid : ((List.finRange (t4J M)).all fun j =>
      let prm := padStagePrm M x0 j.val
      decide (prm.jBlk < t4D M + 1 ∧ prm.tPos < t4WT M + t4WH M) &&
        (List.finRange (t4T M)).all fun t => decide ((prm.trials t).1 ≠ 0)) = true := by
    rw [List.all_eq_true]
    intro j _
    dsimp only
    rw [show padStagePrm M x0 j.val = tvStagePrm M (params j) from
      padStagePrm_padInput M tb mode pay params j.val j.isLt]
    rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨(params j).jBlk.isLt, (params j).tPos.isLt⟩, fun t _ => ?_⟩
    rw [decide_eq_true_eq]
    exact ((params j).trials t).1.property
  dsimp only [rawAudSt0, modeSt0, stopStage0, wf0]
  rw [hmode_x, hpay_half, hpadOk, Bool.true_and, hparamsValid, Bool.true_and]

private lemma tvRawModeSt_eq (M : ℕ) (tb : T4Asymp M)
    (mode : Bool) (pay : Fin (t4N M) → Bool) (params : Fin (t4J M) → T4StageParam M)
    (wf : ℕ → Bool) (audVal : Bool × ℕ × Array (Array (Array Bool))) :
    let x := t4PadInput M mode pay (fun t => t4EncodeParam M (params t))
    let jReq := readFinBE pay (t4JReqBits M) 0
    let coordReq := readFinBE pay (t4CoordBits M) (t4JReqBits M)
    let xReq : Fin (t4B M) → ℕ := fun idx =>
      readFinBE pay (t4M M) (t4JReqBits M + t4CoordBits M + idx.val * t4M M)
    let mode0PayOk := decide (jReq < t4J M ∧ coordReq < t4M M ∧
      t4JReqBits M + t4CoordBits M + t4B M * t4M M ≤ t4N M) &&
      (List.finRange (t4N M)).all fun idx =>
        if t4JReqBits M + t4CoordBits M + t4B M * t4M M ≤ idx.val then !pay idx else true
    tvRawModeSt M tb.ha_eq tb.hJ_pos mode (payToHalf pay) x wf audVal =
      if mode then
        let jLast : Fin (t4J M) := ⟨t4J M - 1, Nat.sub_lt tb.hJ_pos (by decide)⟩
        let prmLast := tvStagePrm M (params jLast)
        let tblLast := audVal.2.2.getD (t4J M - 1) #[]
        let jobs := extractDiagJobs M (payToHalf pay)
        let modeFold := jobs.foldl
          (tvMode1FoldStep M tb.ha_eq wf prmLast tblLast) (true, audVal.2.1, [])
        (modeFold.1 && diagHWithOracle (tvMode1Oracle M modeFold.2.2) M (payToHalf pay),
         modeFold.2.1)
      else if hjReq : jReq < t4J M then
        let jFin : Fin (t4J M) := ⟨jReq, hjReq⟩
        let prmReq := tvStagePrm M (params jFin)
        let tblReq := audVal.2.2.getD jReq #[]
        let rep := readFieldElem (t4M M) wf audVal.2.1
        let certRes := checkT3MajorityCert (findIrredF2 (t4M M)) (t4M M)
          (findIrredF2 (t4LogQ M)) (t4LogQ M) M (2 * t4B M) (t4HIdx M) tb.ha_eq prmReq tblReq
          wf (audVal.2.1 + t4M M) xReq rep
        (mode0PayOk && certRes.1 && rep.testBit coordReq, audVal.2.1 + t4M M + certRes.2)
      else (false, audVal.2.1) := by
  have : NeZero (t4M M) := t4M_neZero M
  intro x0 jReq0 coordReq0 xReq0 mode0PayOk0
  cases mode
  · conv_lhs =>
      unfold tvRawModeSt
      dsimp only [x0]
      rw [if_neg Bool.false_ne_true]
    conv_rhs =>
      dsimp only [jReq0, coordReq0, xReq0, mode0PayOk0]
      rw [if_neg Bool.false_ne_true]
    by_cases hjr : readFinBE pay (t4JReqBits M) 0 < t4J M
    · have hjr' : readFinBE (payToHalf pay) (t4JReqBits M) 0 < t4J M := hjr
      conv_lhs =>
        rw [dif_pos hjr']
        rw [padStagePrm_padInput M tb false pay params _ hjr']
      conv_rhs =>
        rw [dif_pos hjr]
      rfl
    · have hjr' : ¬ readFinBE (payToHalf pay) (t4JReqBits M) 0 < t4J M := hjr
      rw [dif_neg hjr', dif_neg hjr]
  · conv_lhs =>
      unfold tvRawModeSt
      dsimp only [x0]
      rw [if_pos rfl]
      rw [padStagePrm_padInput M tb true pay params (t4J M - 1) (Nat.sub_lt tb.hJ_pos (by decide))]
    conv_rhs =>
      rw [if_pos rfl]
      dsimp only

private lemma transferVerifies_t4PadInput (M : ℕ) (tb : T4Asymp M)
    (mode : Bool) (pay : Fin (t4N M) → Bool) (params : Fin (t4J M) → T4StageParam M)
    (w : List Bool) (hw : w.length ≤ transferWitBound M) :
    let x := t4PadInput M mode pay (fun t => t4EncodeParam M (params t))
    let wf := fun idx => w.getD idx false
    let jReq := readFinBE pay (t4JReqBits M) 0
    let coordReq := readFinBE pay (t4CoordBits M) (t4JReqBits M)
    let xReq : Fin (t4B M) → ℕ := fun idx =>
      readFinBE pay (t4M M) (t4JReqBits M + t4CoordBits M + idx.val * t4M M)
    let mode0PayOk := decide (jReq < t4J M ∧ coordReq < t4M M ∧
      t4JReqBits M + t4CoordBits M + t4B M * t4M M ≤ t4N M) &&
      (List.finRange (t4N M)).all fun idx =>
        if t4JReqBits M + t4CoordBits M + t4B M * t4M M ≤ idx.val then !pay idx else true
    let stopStage := if mode then t4J M - 1 else min (t4J M - 1) jReq
    let audSt := (List.finRange (stopStage + 1)).foldl
      (fun st j => tvStageStep M tb.ha_eq wf params tb.hJ_pos st j.val)
      (true, 0, Array.mkEmpty (stopStage + 1))
    let modeSt :=
      if mode then
        let jLast : Fin (t4J M) := ⟨t4J M - 1, Nat.sub_lt tb.hJ_pos (by decide)⟩
        let prmLast := tvStagePrm M (params jLast)
        let tblLast := audSt.2.2.getD (t4J M - 1) #[]
        let jobs := extractDiagJobs M (payToHalf pay)
        let modeFold := jobs.foldl
          (tvMode1FoldStep M tb.ha_eq wf prmLast tblLast) (true, audSt.2.1, [])
        (modeFold.1 && diagHWithOracle (tvMode1Oracle M modeFold.2.2) M (payToHalf pay),
         modeFold.2.1)
      else if hjReq : jReq < t4J M then
        let jFin : Fin (t4J M) := ⟨jReq, hjReq⟩
        let prmReq := tvStagePrm M (params jFin)
        let tblReq := audSt.2.2.getD jReq #[]
        let rep := readFieldElem (t4M M) wf audSt.2.1
        let certRes := checkT3MajorityCert (findIrredF2 (t4M M)) (t4M M)
          (findIrredF2 (t4LogQ M)) (t4LogQ M) M (2 * t4B M) (t4HIdx M) tb.ha_eq prmReq tblReq
          wf (audSt.2.1 + t4M M) xReq rep
        (mode0PayOk && certRes.1 && rep.testBit coordReq, audSt.2.1 + t4M M + certRes.2)
      else (false, audSt.2.1)
    transferVerifies M x w =
      (audSt.1 && modeSt.1 && decide (modeSt.2 ≤ w.length ∧ modeSt.2 ≤ transferTimeBound M)) := by
  intro _x0 wf0 jReq0 coordReq0 xReq0 mode0PayOk0 stopStage0 audSt0 modeSt0
  rw [transferVerifies_t4PadInput_pre M tb mode pay params w hw]
  conv_lhs =>
    rw [tvStageStep_padInput_fold M tb mode pay params (fun idx => w.getD idx false) _ tb.ha_eq]
    rw [readFinBE_payToHalf]
    rw [tvRawModeSt_eq M tb mode pay params (fun idx => w.getD idx false)]

private noncomputable def t4UOfParam (M : ℕ) (j : Fin (t4J M)) (p : T4StageParam M) :
    (Fin (t4B M) → ConcreteGF (t4M M)) → ConcreteGF (t4M M) → Bool :=
  let _ : NeZero (t4M M) := t4M_neZero M
  let _ : NeZero (t4LogQ M) := ⟨Nat.ne_of_gt (t4LogQ_pos M)⟩
  t3BStarPred (t4HIdx M) (t4Q_eq M) (t5StageFun M j.val)
    p.jBlk.val p.tPos.val p.jBlk.isLt p.tPos.isLt p.cBit
    (fun idx => p.rPref idx) p.arrExt rfl (t4WH_eq M)

private noncomputable def t4GoodParam (M : ℕ) (j : Fin (t4J M)) (p : T4StageParam M) : Prop :=
  let _ : NeZero (t4M M) := t4M_neZero M
  let m := t4M M
  let b := t4B M
  let T := t4T M
  let P := t5Poly (t4K M) m j.val
  let U := t4UOfParam M j p
  let muHat : ℝ := ((p.densInt.val : ℝ)) / (128 * (M : ℝ) ^ 4)
  let delta : ℝ := 1 / (M : ℝ) ^ 4
  let rho : ℝ := delta / 128
  (uniformAvg (fun y : Fin b → ConcreteGF m =>
      corrScore concreteGFLam U y (MvPolynomial.eval y P)) ≥ delta) ∧
  (uniformAvg (fun pt : (Fin b → ConcreteGF m) × ConcreteGF m =>
      if U pt.1 pt.2 then (1 : ℝ) else 0) - rho ≤ muHat) ∧
  (muHat ≤ uniformAvg (fun pt : (Fin b → ConcreteGF m) × ConcreteGF m =>
      if U pt.1 pt.2 then (1 : ℝ) else 0)) ∧
  (∀ t : Fin T, natToGF m ((p.trials t).2.2.2).val =
    MvPolynomial.eval (fun i => natToGF m ((p.trials t).2.1 i).val) P) ∧
  (∀ x : Fin b → ConcreteGF m,
    T < 2 * (letI := Classical.propDecidable; Finset.univ.filter fun t : Fin T =>
      ∃ G tildeU, ModelTransfer.PassesT5 concreteGFLam P U x
        (fun i => natToGF m ((p.trials t).2.1 i).val)
        (fun i => natToGF m ((p.trials t).2.2.1 i).val)
        (natToGF m ((p.trials t).1.val).val)
        muHat rho delta (MvPolynomial.eval x P) G tildeU).card ∧
    ∀ v : ConcreteGF m, v ≠ MvPolynomial.eval x P →
      2 * (letI := Classical.propDecidable; Finset.univ.filter fun t : Fin T =>
        ∃ G tildeU, ModelTransfer.PassesT5 concreteGFLam P U x
          (fun i => natToGF m ((p.trials t).2.1 i).val)
          (fun i => natToGF m ((p.trials t).2.2.1 i).val)
          (natToGF m ((p.trials t).1.val).val)
          muHat rho delta v G tildeU).card < T)

private lemma uniformAvg_equiv_local {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : β → ℝ) :
    ModelTransfer.uniformAvg (fun a : α => f (e a)) = ModelTransfer.uniformAvg f := by
  simp only [ModelTransfer.uniformAvg, Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

private lemma t4_stage_goodParam (M : ℕ) (tb : T4Asymp M) (j : ℕ)
    (hcov : ModelTransfer.StageCovered (Nat.floor ((M : ℝ) ^ ((3 : ℝ) / 2)) + 1)
      (t4EncodeMode0 M) (t4Target M) j)
    (hj : j < t4J M) : ∃ p : T4StageParam M, t4GoodParam M ⟨j, hj⟩ p := by
  have : NeZero (t4M M) := t4M_neZero M
  have : NeZero (t4LogQ M) := ⟨Nat.ne_of_gt (t4LogQ_pos M)⟩
  have hlam : (concreteGFLam (m := t4M M)) ≠ 0 := by
    intro h0
    have h1 := concreteGFLam_one (m := t4M M)
    rw [h0, AddMonoidHom.zero_apply] at h1
    exact absurd h1 (by decide)
  obtain ⟨pStar, hpStar⟩ := stageCovered_implies_exists_E_flat M
    (Nat.floor ((M : ℝ) ^ ((3 : ℝ) / 2)) + 1) j hj
    (tb.hE_size (Nat.floor ((M : ℝ) ^ ((3 : ℝ) / 2))) le_rfl) hcov
  have hN : 2 ≤ M + 2 := by have := tb.hM4; omega
  have hFq : ((M + 2 : ℕ) : ℝ) ^ 40 ≤ (Fintype.card (ConcreteGF (t4M M)) : ℝ) := by
    rw [concreteGF_card]; exact tb.hreal_Fq
  let rowIdx : Fin (t4A M) → ConcreteGF (t4LogQ M) := fun r => natToGF (t4LogQ M) r.val
  let π : Fin ((M + 2) ^ 2 + 1) → Fin (32 * t4L M + t4WH M) → Polynomial (ConcreteGF (t4LogQ M)) :=
    fun j' s => deg30Poly (t4LogQ M) (j'.val * (t4WT M + t4WH M) + s.val)
  obtain ⟨jBlk, tPos, cBit, rPref, Aext, hcorr⟩ :=
    ModelTransfer.t2_block_refresh_to_hybrid_correlation hN tb.hreal_NL hFq
      (concreteGFLam (m := t4M M)) hlam (E_flat (t4D M) (t4HIdx M) (t4A M))
      (t5StageFun M j) pStar hpStar rowIdx π (decodeHash (t4M M)) tb.hgapR
  let rPrefFull : Fin (t4RPrefLen M) → Bool := fun p =>
    if hp : p.val < tPos.val then rPref ⟨p.val, hp⟩ else false
  let arrExt : Fin (t4A M) → Fin (t4Q M) → Bool := fun r col =>
    Aext r (natToGF (t4LogQ M) col.val)
  let U : (Fin (t4B M) → ConcreteGF (t4M M)) → ConcreteGF (t4M M) → Bool :=
    t3BStarPred (t4HIdx M) (t4Q_eq M) (t5StageFun M j)
      jBlk.val tPos.val jBlk.isLt tPos.isLt cBit rPrefFull arrExt rfl (t4WH_eq M)
  have hrPref_eq : (fun p : Fin tPos.val => rPrefFull ⟨p.val, by
      have ht := tPos.isLt
      change p.val < t4WT M + t4WH M
      change tPos.val < 32 * t4L M + t4WH M at ht
      change tPos.val < t4WT M + t4WH M at ht
      exact lt_trans p.isLt ht⟩) = rPref := by
    funext p; simp [rPrefFull, p.isLt]
  have harr_eq : arrExtOf (t4Q_eq M) arrExt = Aext := by
    funext r col; simp [arrExtOf, arrExt, natToGF_gfToFin]
  let eP := packFieldEquiv (t4M M) (t4B M)
  have hU_eq : ∀ pt : (Fin (t4B M) → ConcreteGF (t4M M)) × ConcreteGF (t4M M),
      let y := eP.symm pt
      let A' := ModelTransfer.substPolyAddr rowIdx Aext (π jBlk tPos) y
      let L' := ModelTransfer.hybridLbls (t5StageFun M j) rowIdx Aext π jBlk tPos rPref cBit y
      let i : Fin (t4D M + 2) :=
        if tPos.val < t4WT M then jBlk.castSucc else jBlk.succ
      @decide (ModelTransfer.BStar concreteGFLam (E_flat (t4D M) (t4HIdx M) (t4A M))
        (fun j' k => ModelTransfer.evalPolyAddr rowIdx A' (π j' (Fin.castAdd (t4WH M) k)))
        (fun j' k => L' j' (Fin.castAdd (t4WH M) k))
        (fun j' => decodeHash (t4M M) (fun k => L' j' (Fin.natAdd (32 * t4L M) k))) i)
        (Classical.propDecidable _) = U pt.1 pt.2 := by
    intro pt
    dsimp only [U, t3BStarPred, π]
    have hy : (fun idx : Fin (t4A M) => eP.symm pt ⟨idx.val, idx.isLt⟩) = eP.symm pt := rfl
    rw [harr_eq, hrPref_eq, hy]
    rfl
  have hf_eq : ∀ pt : (Fin (t4B M) → ConcreteGF (t4M M)) × ConcreteGF (t4M M),
      t5StageFun M j (eP.symm pt) =
        decide (concreteGFLam (pt.2 * MvPolynomial.eval pt.1 (t5Poly (t4K M) (t4M M) j)) = 1) := by
    intro pt
    have hlam' := t5StageFun_eq_lam M j hj (eP.symm pt)
    dsimp only at hlam'
    have hy : (fun idx : Fin ((t4B M + 1) * t4M M) => eP.symm pt ⟨idx.val, idx.isLt⟩) =
        eP.symm pt := rfl
    rw [hy, Equiv.apply_symm_apply] at hlam'
    exact hlam'
  have hcorr_pt : 1 / (M : ℝ) ^ 4 ≤ |ModelTransfer.uniformAvg
      (fun pt : (Fin (t4B M) → ConcreteGF (t4M M)) × ConcreteGF (t4M M) =>
        ModelTransfer.pmOne (xor (U pt.1 pt.2)
          (decide (concreteGFLam (pt.2 * MvPolynomial.eval pt.1 (t5Poly (t4K M) (t4M M) j)) =
            1))))| := by
    rw [← uniformAvg_equiv_local eP]
    dsimp only at hcorr
    convert hcorr using 3
    ext y
    rw [← hU_eq (eP y), ← hf_eq (eP y), eP.symm_apply_apply]
    rfl
  have hscore := ModelTransfer.t2_correlation_implies_t4_score concreteGFLam
    (t5Poly (t4K M) (t4M M) j) U hcorr_pt
  let exactMu : ℝ := ModelTransfer.uniformAvg
    (fun pt : (Fin (t4B M) → ConcreteGF (t4M M)) × ConcreteGF (t4M M) =>
      if U pt.1 pt.2 then (1 : ℝ) else 0)
  have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr (by have := tb.hM4; omega)
  have hMpos : (0 : ℝ) < 128 * (M : ℝ) ^ 4 := mul_pos (by norm_num) (pow_pos hMp 4)
  have hmu_ge0 : 0 ≤ exactMu := by
    refine div_nonneg (Finset.sum_nonneg fun _ _ => ?_) (Nat.cast_nonneg _)
    split_ifs <;> norm_num
  have hmu_le1 : exactMu ≤ 1 := by
    dsimp only [exactMu, ModelTransfer.uniformAvg]
    refine (div_le_one (Nat.cast_pos.mpr Fintype.card_pos)).mpr ?_
    calc ∑ pt : (Fin (t4B M) → ConcreteGF (t4M M)) × ConcreteGF (t4M M),
          (if U pt.1 pt.2 then (1 : ℝ) else 0)
        ≤ Finset.univ.card • (1 : ℝ) :=
          Finset.sum_le_card_nsmul Finset.univ _ 1 (fun _ _ => by split_ifs <;> norm_num)
      _ = (Fintype.card ((Fin (t4B M) → ConcreteGF (t4M M)) × ConcreteGF (t4M M)) : ℝ) := by
          rw [Finset.card_univ, nsmul_eq_mul, mul_one]
  let densNat := Nat.floor (exactMu * (128 * (M : ℝ) ^ 4))
  have hdens_le : densNat ≤ 128 * M ^ 4 := by
    have h1 : ((densNat : ℕ) : ℝ) ≤ exactMu * (128 * (M : ℝ) ^ 4) :=
      Nat.floor_le (mul_nonneg hmu_ge0 hMpos.le)
    have h2 : exactMu * (128 * (M : ℝ) ^ 4) ≤ ((128 * M ^ 4 : ℕ) : ℝ) := by
      calc exactMu * (128 * (M : ℝ) ^ 4) ≤ 1 * (128 * (M : ℝ) ^ 4) :=
            mul_le_mul_of_nonneg_right hmu_le1 hMpos.le
        _ = ((128 * M ^ 4 : ℕ) : ℝ) := by push_cast; ring
    exact Nat.cast_le.mp (le_trans h1 h2)
  let densInt : Fin (128 * M ^ 4 + 1) := ⟨densNat, Nat.lt_succ_of_le hdens_le⟩
  let muHat : ℝ := (densNat : ℝ) / (128 * (M : ℝ) ^ 4)
  have hmu1 : exactMu - (1 / (M : ℝ) ^ 4) / 128 ≤ muHat := by
    have hlt := Nat.lt_floor_add_one (exactMu * (128 * (M : ℝ) ^ 4))
    rw [sub_le_iff_le_add]
    have hsum : exactMu ≤ muHat + (1 / (M : ℝ) ^ 4) / 128 := by
      have hdiv := (div_le_div_iff_of_pos_right hMpos).mpr hlt.le
      calc exactMu = (exactMu * (128 * (M : ℝ) ^ 4)) / (128 * (M : ℝ) ^ 4) := by
            field_simp [hMpos.ne']
        _ ≤ ((densNat : ℝ) + 1) / (128 * (M : ℝ) ^ 4) := hdiv
        _ = muHat + (1 / (M : ℝ) ^ 4) / 128 := by dsimp only [muHat]; ring
    exact hsum
  have hmu2 : muHat ≤ exactMu := by
    exact (div_le_iff₀ hMpos).mpr (Nat.floor_le (mul_nonneg hmu_ge0 hMpos.le))
  have hF : 2 ≤ Fintype.card (ConcreteGF (t4M M)) := by
    rw [concreteGF_card]
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ t4M M := Nat.pow_le_pow_right (by decide) tb.hm_pos
  have hq1 : (1 : ℝ) / (Fintype.card (ConcreteGF (t4M M)) : ℝ) ≤
      min (((1 / (M : ℝ) ^ 4) / 128) / 2) ((1 / (M : ℝ) ^ 4) / 8) := by
    rw [concreteGF_card]; exact tb.hq1R
  have hq2 : 2 * (t4B M : ℝ) / (Fintype.card (ConcreteGF (t4M M)) : ℝ) ≤
      (1 / (M : ℝ) ^ 4) ^ 2 / 32 := by
    rw [concreteGF_card]; exact tb.hq2R
  have ht6 : 4 / ((Fintype.card (ConcreteGF (t4M M)) : ℝ) * ((1 / (M : ℝ) ^ 4) / 128) ^ 2) +
      64 / ((Fintype.card (ConcreteGF (t4M M)) : ℝ) * (1 / (M : ℝ) ^ 4) ^ 2) +
      (32 * (1 / (M : ℝ) ^ 4)⁻¹ ^ 2 * (2 * (t4B M : ℝ))) /
        ((Fintype.card (ConcreteGF (t4M M)) : ℝ) - 1) ≤ (1 : ℝ) / 64 := by
    rw [concreteGF_card]; exact tb.ht6R
  have hunion : (Fintype.card (Fin 1) : ℝ) *
      (Fintype.card (ConcreteGF (t4M M)) : ℝ) ^ t4B M * ((2 : ℝ)⁻¹) ^ (2 * t4T M) < 1 := by
    rw [Fintype.card_fin, Nat.cast_one, concreteGF_card]; exact tb.hunionR
  obtain ⟨trials, htrials⟩ := ModelTransfer.t3_end_to_end_simultaneous_decoding
    (J := 1) (b := t4B M) (T := t4T M) hF tb.hT_pos concreteGFLam hlam
    (fun _ => t5Poly (t4K M) (t4M M) j) (fun _ => t5Poly_totalDegree_le (t4K M) (t4M M) j)
    (fun _ => U) (fun _ => muHat) (div_pos one_pos (pow_pos hMp 4)) hq1 hq2 ht6 hunion
    (fun _ => hmu1) (fun _ => hmu2) (fun _ => hscore)
  let p : T4StageParam M :=
    ⟨jBlk, tPos, cBit, rPrefFull, arrExt, densInt, fun t =>
      (⟨gfToFin (trials t 0).1.val, gfToFin_ne_zero (trials t 0).1.property⟩,
       fun i => gfToFin ((trials t 0).2.1 i),
       fun i => gfToFin ((trials t 0).2.2 i),
       gfToFin (MvPolynomial.eval (trials t 0).2.1 (t5Poly (t4K M) (t4M M) j)))⟩
  refine ⟨p, ?_⟩
  have hU_prm : t4UOfParam M ⟨j, hj⟩ p = U := rfl
  refine ⟨by rw [hU_prm]; exact hscore, by rw [hU_prm]; exact hmu1,
    by rw [hU_prm]; exact hmu2, fun t => ?_, fun x => ?_⟩
  · dsimp only [p]
    have hfn : (fun i => natToGF (t4M M) (gfToFin ((trials t 0).2.1 i)).val) = (trials t 0).2.1 :=
      funext fun i => natToGF_gfToFin _
    rw [natToGF_gfToFin, hfn]
  · have htx := htrials 0 x
    have hfn1 : ∀ t : Fin (t4T M),
        (fun i => natToGF (t4M M) ((p.trials t).2.1 i).val) = (trials t 0).2.1 := fun t =>
      funext fun i => natToGF_gfToFin _
    have hfn2 : ∀ t : Fin (t4T M),
        (fun i => natToGF (t4M M) ((p.trials t).2.2.1 i).val) = (trials t 0).2.2 := fun t =>
      funext fun i => natToGF_gfToFin _
    have ha1 : ∀ t : Fin (t4T M),
        natToGF (t4M M) ((p.trials t).1.val).val = (trials t 0).1.val := fun t =>
      natToGF_gfToFin _
    have hdens_eq : ((p.densInt.val : ℝ)) / (128 * (M : ℝ) ^ 4) = muHat := rfl
    dsimp only
    rw [hU_prm, hdens_eq]
    have hfilt_eq : ∀ v : ConcreteGF (t4M M),
        (letI := Classical.propDecidable;
          Finset.univ.filter fun t : Fin (t4T M) =>
            ∃ G tildeU, ModelTransfer.PassesT5 concreteGFLam (t5Poly (t4K M) (t4M M) j) U x
              (fun i => natToGF (t4M M) ((p.trials t).2.1 i).val)
              (fun i => natToGF (t4M M) ((p.trials t).2.2.1 i).val)
              (natToGF (t4M M) ((p.trials t).1.val).val)
              muHat ((1 / (M : ℝ) ^ 4) / 128) (1 / (M : ℝ) ^ 4) v G tildeU).card =
        (letI := Classical.propDecidable;
          Finset.univ.filter fun t : Fin (t4T M) =>
            ∃ G tildeU, ModelTransfer.PassesT5 concreteGFLam (t5Poly (t4K M) (t4M M) j) U x
              (trials t 0).2.1 (trials t 0).2.2 (trials t 0).1.val
              muHat ((1 / (M : ℝ) ^ 4) / 128) (1 / (M : ℝ) ^ 4) v G tildeU).card := by
      intro v
      refine congrArg Finset.card (Finset.ext fun t => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfn1, hfn2, ha1]
    refine ⟨?_, fun v hv => ?_⟩
    · rw [hfilt_eq]; exact htx.1
    · rw [hfilt_eq]; exact htx.2 v hv

private lemma list_foldl_false_stay {α β : Type*}
    (step : Bool × ℕ × Array β → α → Bool × ℕ × Array β)
    (hfalse : ∀ st x, st.1 = false → step st x = st) (L : List α) (c : ℕ) (arr : Array β) :
    (L.foldl step (false, c, arr)).1 = false := by
  induction L with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, hfalse _ x rfl]; exact ih

private lemma finRange_foldl_array_inv {N : ℕ} {β : Type*}
    (step : Bool × ℕ × Array β → Fin N → Bool × ℕ × Array β)
    (Inv : ℕ → Array β → Prop)
    (hfalse : ∀ st i, st.1 = false → step st i = st)
    (hstep : ∀ c arr (i : Fin N), arr.size = i.val → Inv i.val arr →
      (step (true, c, arr) i).1 = true →
      ∃ c' v, step (true, c, arr) i = (true, c', arr.push v) ∧ Inv (i.val + 1) (arr.push v))
    (c0 : ℕ) (arr0 : Array β) (hsz0 : arr0.size = 0) (hinv0 : Inv 0 arr0)
    (htrue : ((List.finRange N).foldl step (true, c0, arr0)).1 = true) :
    ((List.finRange N).foldl step (true, c0, arr0)).2.2.size = N ∧
      Inv N ((List.finRange N).foldl step (true, c0, arr0)).2.2 := by
  suffices h : ∀ k (hk : k ≤ N),
      (((List.finRange N).take k).foldl step (true, c0, arr0)).1 = true ∧
      (((List.finRange N).take k).foldl step (true, c0, arr0)).2.2.size = k ∧
      Inv k (((List.finRange N).take k).foldl step (true, c0, arr0)).2.2 by
    have hN := h N le_rfl
    rw [List.take_of_length_le (by simp)] at hN
    exact ⟨hN.2.1, hN.2.2⟩
  intro k hk
  induction k with
  | zero => simp [hsz0, hinv0]
  | succ k ih =>
    have hkn : k < N := hk
    have hsplit : (List.finRange N).take (k + 1) = (List.finRange N).take k ++ [⟨k, hkn⟩] := by
      rw [List.take_succ_eq_append_getElem (by simp only [List.length_finRange]; exact hkn)]
      simp
    have hdrop : (List.finRange N).take (k + 1) ++ (List.finRange N).drop (k + 1) =
        List.finRange N := List.take_append_drop (k + 1) (List.finRange N)
    have hres_true : (((List.finRange N).take (k + 1)).foldl step (true, c0, arr0)).1 = true := by
      by_contra hf
      have hf' : (((List.finRange N).take (k + 1)).foldl step (true, c0, arr0)).1 = false :=
        Bool.eq_false_iff.mpr hf
      have htot : ((List.finRange N).foldl step (true, c0, arr0)).1 = false := by
        rw [← hdrop, List.foldl_append]
        generalize ((List.finRange N).take (k + 1)).foldl step (true, c0, arr0) = st at hf' ⊢
        rcases st with ⟨b, c, arr⟩
        dsimp only at hf'
        subst hf'
        exact list_foldl_false_stay step hfalse _ _ _
      rw [htrue] at htot
      exact absurd htot (by decide)
    have ihk := ih (Nat.le_of_lt hkn)
    rw [hsplit, List.foldl_append, List.foldl_cons, List.foldl_nil] at hres_true ⊢
    generalize ((List.finRange N).take k).foldl step (true, c0, arr0) = st at ihk hres_true ⊢
    rcases st with ⟨ok, c, arr⟩
    dsimp only at ihk hres_true ⊢
    obtain ⟨hok, hsz, hinv⟩ := ihk
    subst hok
    obtain ⟨c', v, hst_eq, hinv'⟩ := hstep c arr ⟨k, hkn⟩ hsz hinv hres_true
    rw [hst_eq]
    refine ⟨rfl, by simp [hsz], hinv'⟩

private noncomputable def buildFinRangeFold {N : ℕ} {S : Type*}
    (build : Fin N → S → List Bool × S) (k : ℕ) (hk : k ≤ N) (s : S) : List Bool × S :=
  match k with
  | 0 => ([], s)
  | k' + 1 =>
    let r1 := buildFinRangeFold build k' (Nat.le_of_lt hk) s
    let r2 := build ⟨k', hk⟩ r1.2
    (r1.1 ++ r2.1, r2.2)

private lemma buildFinRangeFold_length_le {N : ℕ} {S : Type*}
    (build : Fin N → S → List Bool × S) (C : ℕ) (hC : ∀ i s, (build i s).1.length ≤ C) :
    ∀ k (hk : k ≤ N) (s : S), (buildFinRangeFold build k hk s).1.length ≤ k * C := by
  intro k
  induction k with
  | zero => intro _ s; simp [buildFinRangeFold]
  | succ k ih =>
    intro hk s
    dsimp only [buildFinRangeFold]
    rw [List.length_append]
    have h1 := ih (Nat.le_of_lt hk) s
    have h2 := hC ⟨k, hk⟩ (buildFinRangeFold build k (Nat.le_of_lt hk) s).2
    calc (buildFinRangeFold build k _ s).1.length + (build ⟨k, hk⟩ _).1.length
        ≤ k * C + C := Nat.add_le_add h1 h2
      _ = (k + 1) * C := by ring

private lemma buildFinRangeFold_spec {N : ℕ} {S : Type*}
    (step : (ℕ → Bool) → Bool × ℕ × S → Fin N → Bool × ℕ × S)
    (build : Fin N → S → List Bool × S) (Inv : ℕ → S → Prop)
    (hstep : ∀ (i : Fin N) (s : S), Inv i.val s →
      Inv (i.val + 1) (build i s).2 ∧
      ∀ (wPre suf : List Bool),
        step (fun idx => (wPre ++ (build i s).1 ++ suf).getD idx false)
          (true, wPre.length, s) i =
        (true, wPre.length + (build i s).1.length, (build i s).2)) :
    ∀ k (hk : k ≤ N) (s0 : S) (_ : Inv 0 s0) (wPre suf : List Bool),
      let res := buildFinRangeFold build k hk s0
      Inv k res.2 ∧
      ((List.finRange N).take k).foldl
        (step (fun idx => (wPre ++ res.1 ++ suf).getD idx false)) (true, wPre.length, s0) =
        (true, wPre.length + res.1.length, res.2) := by
  intro k
  induction k with
  | zero =>
    intro hk s0 hs0 wPre suf
    simp [buildFinRangeFold, hs0]
  | succ k ih =>
    intro hk s0 hs0 wPre suf
    dsimp only [buildFinRangeFold]
    have hsplit : (List.finRange N).take (k + 1) = (List.finRange N).take k ++ [⟨k, hk⟩] := by
      rw [List.take_succ_eq_append_getElem (by simp only [List.length_finRange]; exact hk)]
      simp
    have hih := ih (Nat.le_of_lt hk) s0 hs0 wPre
      ((build ⟨k, hk⟩ (buildFinRangeFold build k (Nat.le_of_lt hk) s0).2).1 ++ suf)
    dsimp only at hih
    have hassoc : ∀ a b : List Bool, wPre ++ (a ++ b) ++ suf = wPre ++ a ++ (b ++ suf) :=
      fun _ _ => by simp [List.append_assoc]
    have h2 := hstep ⟨k, hk⟩ (buildFinRangeFold build k (Nat.le_of_lt hk) s0).2 hih.1
    refine ⟨h2.1, ?_⟩
    rw [hassoc, hsplit, List.foldl_append, List.foldl_cons, List.foldl_nil, hih.2]
    have h2' := h2.2 (wPre ++ (buildFinRangeFold build k (Nat.le_of_lt hk) s0).1) suf
    rw [List.length_append] at h2'
    have hassoc2 : wPre ++ (buildFinRangeFold build k (Nat.le_of_lt hk) s0).1 ++
        ((build ⟨k, hk⟩ (buildFinRangeFold build k (Nat.le_of_lt hk) s0).2).1 ++ suf) =
        (wPre ++ (buildFinRangeFold build k (Nat.le_of_lt hk) s0).1) ++
          (build ⟨k, hk⟩ (buildFinRangeFold build k (Nat.le_of_lt hk) s0).2).1 ++ suf := by
      simp [List.append_assoc]
    rw [hassoc2, h2', List.length_append, Nat.add_assoc]

private noncomputable def buildFoldList {α S : Type*}
    (build : α → S → List Bool × S) : List α → S → List Bool × S
  | [], s => ([], s)
  | x :: xs, s =>
    let r1 := build x s
    let r2 := buildFoldList build xs r1.2
    (r1.1 ++ r2.1, r2.2)

private lemma buildFoldList_length_le {α S : Type*}
    (build : α → S → List Bool × S) (C : ℕ) (hC : ∀ x s, (build x s).1.length ≤ C) :
    ∀ (xs : List α) (s : S), (buildFoldList build xs s).1.length ≤ xs.length * C := by
  intro xs
  induction xs with
  | nil => intro s; simp [buildFoldList]
  | cons x xs ih =>
    intro s
    dsimp only [buildFoldList]
    rw [List.length_append, List.length_cons]
    have h1 := hC x s
    have h2 := ih (build x s).2
    calc (build x s).1.length + (buildFoldList build xs (build x s).2).1.length
        ≤ C + xs.length * C := Nat.add_le_add h1 h2
      _ = (xs.length + 1) * C := by ring

private lemma buildFoldList_spec {α S : Type*}
    (step : (ℕ → Bool) → Bool × ℕ × S → α → Bool × ℕ × S)
    (build : α → S → List Bool × S) (Inv : S → Prop)
    (hstep : ∀ (x : α) (s : S), Inv s →
      Inv (build x s).2 ∧
      ∀ (wPre suf : List Bool),
        step (fun idx => (wPre ++ (build x s).1 ++ suf).getD idx false)
          (true, wPre.length, s) x =
        (true, wPre.length + (build x s).1.length, (build x s).2)) :
    ∀ (xs : List α) (s0 : S) (_ : Inv s0) (wPre suf : List Bool),
      let res := buildFoldList build xs s0
      Inv res.2 ∧
      xs.foldl (step (fun idx => (wPre ++ res.1 ++ suf).getD idx false)) (true, wPre.length, s0) =
        (true, wPre.length + res.1.length, res.2) := by
  intro xs
  induction xs with
  | nil =>
    intro s0 hs0 wPre suf
    simp [buildFoldList, hs0]
  | cons x xs ih =>
    intro s0 hs0 wPre suf
    dsimp only [buildFoldList]
    set r1 := build x s0
    set r2 := buildFoldList build xs r1.2
    have hassoc : wPre ++ (r1.1 ++ r2.1) ++ suf = wPre ++ r1.1 ++ (r2.1 ++ suf) := by
      simp [List.append_assoc]
    have h1 := hstep x s0 hs0
    have hih := ih r1.2 h1.1 (wPre ++ r1.1) suf
    refine ⟨hih.1, ?_⟩
    rw [List.foldl_cons, hassoc]
    have h1' := h1.2 wPre (r2.1 ++ suf)
    rw [show wPre ++ r1.1 ++ (r2.1 ++ suf) = (wPre ++ r1.1) ++ r2.1 ++ suf by
      simp [List.append_assoc]] at h1' ⊢
    rw [h1']
    have hlen : (wPre ++ r1.1).length = wPre.length + r1.1.length := List.length_append
    rw [← hlen, hih.2, hlen]
    dsimp only [r2]
    rw [List.length_append, Nat.add_assoc]

private lemma findCommonRows_nodup (irredQ logQ a p1 p2 : ℕ) :
    (findCommonRows irredQ logQ a p1 p2).Nodup := by
  unfold findCommonRows
  split_ifs
  · exact List.nodup_nil
  · exact (List.nodup_finRange a).filter _

private lemma t5StageQueries_lt {m b : ℕ} [NeZero m] (op : T5StageOp) (x : Fin b → ℕ)
    (hx : ∀ i, x i < 2 ^ m) :
    (∀ i, (t5StageQueries b op x).1.2 i < 2 ^ m) ∧
      (∀ i, (t5StageQueries b op x).2.2 i < 2 ^ m) := by
  have h0 : 0 < 2 ^ m := Nat.pow_pos (by decide)
  have h1 : 1 < 2 ^ m := Nat.one_lt_pow (NeZero.ne m) (by decide)
  cases op <;> dsimp only [t5StageQueries] <;> constructor <;> intro i <;>
    (try split_ifs) <;> first | exact hx _ | exact h0 | exact h1

private lemma evalT5StageRule_qUses (irred m b : ℕ) (op : T5StageOp) (x : Fin b → ℕ)
    (q1 q2 r1 r2 : ℕ) (h1 : opUsesQ1 op = true → r1 = q1) (h2 : opUsesQ2 op = true → r2 = q2) :
    evalT5StageRule irred m b op x r1 r2 = evalT5StageRule irred m b op x q1 q2 := by
  cases op <;> simp [opUsesQ1, opUsesQ2, evalT5StageRule] at h1 h2 ⊢ <;> simp [h1, h2]

private lemma tv_evalT2SampleAddr_pat {logQ a Q : ℕ} [NeZero logQ] (hQ : Q = 2 ^ logQ)
    (arrExt : Fin a → Fin Q → Bool) (targetPoly eIdx : ℕ)
    (hne : eIdx ≠ targetPoly) (yQuery : Fin a → Bool) :
    let irredQ := findIrredF2 logQ
    let cmn := findCommonRows irredQ logQ a eIdx targetPoly
    let pat := commonRowsPattern cmn yQuery
    let arrPat : Fin a → Fin Q → Bool := fun r col =>
      match cmn.idxOf? r with
      | none => arrExt r col
      | some idx =>
        if col.val = evalDeg30Addr irredQ logQ eIdx r.val then pat.testBit idx
        else arrExt r col
    evalT2SampleAddr irredQ logQ eIdx arrPat =
      ModelTransfer.evalPolyAddr (fun r => natToGF logQ r.val)
        (ModelTransfer.substPolyAddr (fun r => natToGF logQ r.val)
          (arrExtOf hQ arrExt) (deg30Poly logQ targetPoly) yQuery)
        (deg30Poly logQ eIdx) := by
  rw [← evalT2SampleAddr_eq_evalPolyAddr hQ arrExt targetPoly eIdx yQuery]
  funext r
  unfold evalT2SampleAddr
  dsimp only
  set irredQ := findIrredF2 logQ
  set cmn := findCommonRows irredQ logQ a eIdx targetPoly
  set pat := commonRowsPattern cmn yQuery
  have hcol : evalDeg30Addr irredQ logQ eIdx r.val < Q := by
    rw [hQ]; exact evalDeg30Addr_lt eIdx r.val
  rw [dif_pos hcol, dif_pos hcol]
  have htb := commonRowsPattern_testBit cmn (findCommonRows_nodup _ _ _ _ _) yQuery r
  cases hidx : cmn.idxOf? r with
  | none =>
    rw [hidx] at htb
    dsimp only
    have hneq_col : evalDeg30Addr irredQ logQ eIdx r.val ≠
        evalDeg30Addr irredQ logQ targetPoly r.val := by
      intro heq
      apply htb
      simp only [cmn, findCommonRows, hne, ↓reduceIte, List.mem_filter, List.mem_finRange,
        decide_eq_true_eq, true_and]
      exact heq
    rw [if_neg hneq_col]
  | some idx =>
    rw [hidx] at htb
    dsimp only
    rw [if_pos rfl, htb.2]
    have heq_col : evalDeg30Addr irredQ logQ eIdx r.val =
        evalDeg30Addr irredQ logQ targetPoly r.val := by
      have hmem := htb.1
      simp only [cmn, findCommonRows, hne, ↓reduceIte, List.mem_filter, List.mem_finRange,
        decide_eq_true_eq, true_and] at hmem
      exact hmem
    rw [if_pos heq_col]

private def tvCheckQuery (M : ℕ) (ha : t4A M = (t4B M + 1) * t4M M) (wf : ℕ → Bool)
    (prm : StageAuditParam (t4D M) (t4A M) (t4WT M) (t4WH M) (t4Q M) (t4T M) (t4B M))
    (tbl : Array (Array Bool)) (cur : ℕ) (qPt : Fin (t4B M) → ℕ) : Bool × ℕ × ℕ :=
  let qRep := readFieldElem (t4M M) wf cur
  let (cOk, d) := checkT3MajorityCert (findIrredF2 (t4M M)) (t4M M)
    (findIrredF2 (t4LogQ M)) (t4LogQ M) M (2 * t4B M) (t4HIdx M) ha prm tbl wf
    (cur + t4M M) qPt qRep
  (cOk, cur + t4M M + d, qRep)

private def tvPatStepAuxQ (M : ℕ) (ha : t4A M = (t4B M + 1) * t4M M)
    (wf : ℕ → Bool) (params : Fin (t4J M) → T4StageParam M) (jFin : Fin (t4J M))
    (prevTbls : Array (Array (Array Bool))) (cur : ℕ) (patArr : Array Bool)
    (op : T5StageOp) (xPt : Fin (t4B M) → ℕ) (uVal : ℕ)
    (j1 : ℕ) (qPt1 : Fin (t4B M) → ℕ) (j2 : ℕ) (qPt2 : Fin (t4B M) → ℕ) :
    Bool × ℕ × Array Bool :=
  let (ok1, cur1, r1) :=
    if opUsesQ1 op then
      if _hj1 : j1 < jFin.val then
        tvCheckQuery M ha wf (tvStagePrm M (params ⟨j1, by omega⟩))
          (prevTbls.getD j1 #[]) cur qPt1
      else (false, cur, 0)
    else (true, cur, 0)
  let (ok2, cur2, r2) :=
    if ok1 && opUsesQ2 op then
      if _hj2 : j2 < jFin.val then
        tvCheckQuery M ha wf (tvStagePrm M (params ⟨j2, by omega⟩))
          (prevTbls.getD j2 #[]) cur1 qPt2
      else (false, cur1, 0)
    else (ok1, cur1, 0)
  let val := evalT5StageRule (findIrredF2 (t4M M)) (t4M M) (t4B M) op xPt r1 r2
  let bit := gfLambda (gfMul (findIrredF2 (t4M M)) (t4M M) uVal val)
  (ok2, cur2, patArr.push bit)

private lemma tvPatStepAux_eq_Q (M : ℕ) (ha : t4A M = (t4B M + 1) * t4M M)
    (wf : ℕ → Bool) (params : Fin (t4J M) → T4StageParam M) (jFin : Fin (t4J M))
    (prevTbls : Array (Array (Array Bool))) (cur : ℕ) (patArr : Array Bool)
    (op : T5StageOp) (xPt : Fin (t4B M) → ℕ) (uVal : ℕ)
    {j1 : ℕ} {qPt1 : Fin (t4B M) → ℕ} {j2 : ℕ} {qPt2 : Fin (t4B M) → ℕ}
    (hqs : t5StageQueries (t4B M) op xPt = ((j1, qPt1), (j2, qPt2))) :
    tvPatStepAux M ha wf params jFin prevTbls cur patArr op xPt uVal =
      tvPatStepAuxQ M ha wf params jFin prevTbls cur patArr op xPt uVal
        j1 qPt1 j2 qPt2 := by
  have hfn : tvPatStepAux M ha wf params jFin prevTbls cur patArr op xPt uVal =
      (fun qs : (ℕ × (Fin (t4B M) → ℕ)) × (ℕ × (Fin (t4B M) → ℕ)) =>
        let ((q1j, q1p), (q2j, q2p)) := qs
        tvPatStepAuxQ M ha wf params jFin prevTbls cur patArr op xPt uVal
          q1j q1p q2j q2p) (t5StageQueries (t4B M) op xPt) := by
    dsimp only [tvPatStepAux, tvPatStepAuxQ, tvCheckQuery]
    rfl
  exact hfn.trans (congrArg
    (fun qs : (ℕ × (Fin (t4B M) → ℕ)) × (ℕ × (Fin (t4B M) → ℕ)) =>
      let ((q1j, q1p), (q2j, q2p)) := qs
      tvPatStepAuxQ M ha wf params jFin prevTbls cur patArr op xPt uVal
        q1j q1p q2j q2p) hqs)

private lemma tvPatStepAuxQ_of_eq (M : ℕ) (ha : t4A M = (t4B M + 1) * t4M M)
    (wf : ℕ → Bool) (params : Fin (t4J M) → T4StageParam M) (jFin : Fin (t4J M))
    (prevTbls : Array (Array (Array Bool))) (cur : ℕ) (patArr : Array Bool)
    (op : T5StageOp) (xPt : Fin (t4B M) → ℕ) (uVal : ℕ)
    (j1 : ℕ) (qPt1 : Fin (t4B M) → ℕ) (j2 : ℕ) (qPt2 : Fin (t4B M) → ℕ)
    {ok1 : Bool} {cur1 r1 : ℕ} {ok2 : Bool} {cur2 r2 : ℕ}
    (hs1 : (if opUsesQ1 op then
      if hj1 : j1 < jFin.val then
        tvCheckQuery M ha wf (tvStagePrm M (params ⟨j1, by omega⟩))
          (prevTbls.getD j1 #[]) cur qPt1
      else (false, cur, 0) else (true, cur, 0)) = (ok1, cur1, r1))
    (hs2 : (if ok1 && opUsesQ2 op then
      if hj2 : j2 < jFin.val then
        tvCheckQuery M ha wf (tvStagePrm M (params ⟨j2, by omega⟩))
          (prevTbls.getD j2 #[]) cur1 qPt2
      else (false, cur1, 0) else (ok1, cur1, 0)) = (ok2, cur2, r2)) :
    tvPatStepAuxQ M ha wf params jFin prevTbls cur patArr op xPt uVal
        j1 qPt1 j2 qPt2 =
      (ok2, cur2, patArr.push (gfLambda (gfMul (findIrredF2 (t4M M)) (t4M M) uVal
        (evalT5StageRule (findIrredF2 (t4M M)) (t4M M) (t4B M) op xPt r1 r2)))) := by
  unfold tvPatStepAuxQ
  rw [hs1]
  dsimp only
  rw [hs2]

private lemma tvCheckQuery_sound (M : ℕ) (tb : T4Asymp M) (wf : ℕ → Bool)
    (j : Fin (t4J M)) (p : T4StageParam M) (hp : t4GoodParam M j p)
    (tbl : Array (Array Bool))
    (htbl : StoredTblValid (t4LogQ M) (t4A M) (t4WT M) (t4WH M) (t4D M)
      (t5StageFun M j.val) (arrExtOf (t4Q_eq M) p.arrExt)
      (p.jBlk.val * (t4WT M + t4WH M) + p.tPos.val) tbl)
    (cur : ℕ) (qPt : Fin (t4B M) → ℕ) (hqPt : ∀ i, qPt i < 2 ^ t4M M)
    (hok : (tvCheckQuery M tb.ha_eq wf (tvStagePrm M p) tbl cur qPt).1 = true) :
    let _ : NeZero (t4M M) := t4M_neZero M
    (tvCheckQuery M tb.ha_eq wf (tvStagePrm M p) tbl cur qPt).2.2 =
      (gfToFin (MvPolynomial.eval (fun i => natToGF (t4M M) (qPt i))
        (t5Poly (t4K M) (t4M M) j.val))).val := by
  have : NeZero (t4M M) := t4M_neZero M
  have : NeZero (t4LogQ M) := ⟨Nat.ne_of_gt (t4LogQ_pos M)⟩
  dsimp only [tvCheckQuery] at hok ⊢
  set qRep := readFieldElem (t4M M) wf cur
  have hqRep : qRep < 2 ^ t4M M := readFieldElem_lt (t4M M) wf cur
  have hpz : ∀ t : Fin (t4T M), ((tvStagePrm M p).trials t).2.2.2 =
      (gfToFin (MvPolynomial.eval (fun i => natToGF (t4M M) (((tvStagePrm M p).trials t).2.1 i))
        (t5Poly (t4K M) (t4M M) j.val))).val := by
    intro t
    dsimp only [tvStagePrm]
    have ht := hp.2.2.2.1 t
    rw [← ht, gfToFin_natToGF ((p.trials t).2.2.2.isLt)]
  have hsound := checkT3MajorityCert_sound M (2 * t4B M) (t4HIdx M) tb.ha_eq
    (le_trans (by decide : 1 ≤ 4) tb.hM4) tb.hDm (t4Q_eq M)
    (t4WH_eq M) le_rfl (t5StageFun M j.val)
    (t5Poly (t4K M) (t4M M) j.val) (tvStagePrm M p) p.jBlk.isLt p.tPos.isLt tbl htbl
    wf (cur + t4M M) qPt hqPt qRep hqRep hpz hok
  have hlt_uniq : ∀ v : ConcreteGF (t4M M),
      v ≠ MvPolynomial.eval (fun i => natToGF (t4M M) (qPt i)) (t5Poly (t4K M) (t4M M) j.val) →
      2 * (letI := Classical.propDecidable; Finset.univ.filter fun t : Fin (t4T M) =>
        ∃ G tildeU, ModelTransfer.PassesT5 concreteGFLam (t5Poly (t4K M) (t4M M) j.val)
          (t4UOfParam M j p) (fun i => natToGF (t4M M) (qPt i))
          (fun i => natToGF (t4M M) ((p.trials t).2.1 i).val)
          (fun i => natToGF (t4M M) ((p.trials t).2.2.1 i).val)
          (natToGF (t4M M) ((p.trials t).1.val).val)
          (((p.densInt.val : ℝ)) / (128 * (M : ℝ) ^ 4))
          ((1 / (M : ℝ) ^ 4) / 128) (1 / (M : ℝ) ^ 4) v G tildeU).card < t4T M :=
    (hp.2.2.2.2 (fun i => natToGF (t4M M) (qPt i))).2
  have heq_gf : natToGF (t4M M) qRep =
      MvPolynomial.eval (fun i => natToGF (t4M M) (qPt i)) (t5Poly (t4K M) (t4M M) j.val) := by
    by_contra hne
    have hlow := hlt_uniq (natToGF (t4M M) qRep) hne
    have hcard_eq : (letI := Classical.propDecidable; Finset.univ.filter fun t : Fin (t4T M) =>
        ∃ G tildeU, ModelTransfer.PassesT5 concreteGFLam (t5Poly (t4K M) (t4M M) j.val)
          (t3BStarPred (t4HIdx M) (t4Q_eq M) (t5StageFun M j.val)
            (tvStagePrm M p).jBlk (tvStagePrm M p).tPos p.jBlk.isLt p.tPos.isLt
            (tvStagePrm M p).cBit (tvStagePrm M p).rPref (tvStagePrm M p).arrExt tb.ha_eq
            (t4WH_eq M))
          (fun i => natToGF (t4M M) (qPt i))
          (fun i => natToGF (t4M M) (((tvStagePrm M p).trials t).2.1 i))
          (fun i => natToGF (t4M M) (((tvStagePrm M p).trials t).2.2.1 i))
          (natToGF (t4M M) ((tvStagePrm M p).trials t).1)
          (((tvStagePrm M p).densInt : ℝ) / (128 * (M : ℝ) ^ 4))
          ((1 / (M : ℝ) ^ 4) / 128) (1 / (M : ℝ) ^ 4)
          (natToGF (t4M M) qRep) G tildeU).card =
        (letI := Classical.propDecidable; Finset.univ.filter fun t : Fin (t4T M) =>
          ∃ G tildeU, ModelTransfer.PassesT5 concreteGFLam (t5Poly (t4K M) (t4M M) j.val)
            (t4UOfParam M j p) (fun i => natToGF (t4M M) (qPt i))
            (fun i => natToGF (t4M M) ((p.trials t).2.1 i).val)
            (fun i => natToGF (t4M M) ((p.trials t).2.2.1 i).val)
            (natToGF (t4M M) ((p.trials t).1.val).val)
            (((p.densInt.val : ℝ)) / (128 * (M : ℝ) ^ 4))
            ((1 / (M : ℝ) ^ 4) / 128) (1 / (M : ℝ) ^ 4)
            (natToGF (t4M M) qRep) G tildeU).card := by
      have hU : t3BStarPred (t4HIdx M) (t4Q_eq M) (t5StageFun M j.val)
          (tvStagePrm M p).jBlk (tvStagePrm M p).tPos p.jBlk.isLt p.tPos.isLt
          (tvStagePrm M p).cBit (tvStagePrm M p).rPref (tvStagePrm M p).arrExt tb.ha_eq
          (t4WH_eq M) = t4UOfParam M j p := rfl
      rw [hU]
      dsimp only [tvStagePrm]
      rfl
    rw [hcard_eq] at hsound
    omega
  rw [← heq_gf, gfToFin_natToGF hqRep]

private lemma tvCheckQuery_sound_cert (M : ℕ) (tb : T4Asymp M) (wf : ℕ → Bool)
    (j : Fin (t4J M)) (p : T4StageParam M) (hp : t4GoodParam M j p)
    (tbl : Array (Array Bool))
    (htbl : StoredTblValid (t4LogQ M) (t4A M) (t4WT M) (t4WH M) (t4D M)
      (t5StageFun M j.val) (arrExtOf (t4Q_eq M) p.arrExt)
      (p.jBlk.val * (t4WT M + t4WH M) + p.tPos.val) tbl)
    (cur : ℕ) (qPt : Fin (t4B M) → ℕ) (hqPt : ∀ i, qPt i < 2 ^ t4M M)
    (hok : (checkT3MajorityCert (findIrredF2 (t4M M)) (t4M M)
      (findIrredF2 (t4LogQ M)) (t4LogQ M) M (2 * t4B M) (t4HIdx M) tb.ha_eq
      (tvStagePrm M p) tbl wf (cur + t4M M) qPt (readFieldElem (t4M M) wf cur)).1 = true) :
    let _ : NeZero (t4M M) := t4M_neZero M
    readFieldElem (t4M M) wf cur =
      (gfToFin (MvPolynomial.eval (fun i => natToGF (t4M M) (qPt i))
        (t5Poly (t4K M) (t4M M) j.val))).val :=
  tvCheckQuery_sound M tb wf j p hp tbl htbl cur qPt hqPt hok

private noncomputable def queryPassFlag (M : ℕ) (j : Fin (t4J M)) (p : T4StageParam M)
    (qPt : Fin (t4B M) → ℕ) (t : Fin (t4T M)) : Bool :=
  let _ : NeZero (t4M M) := t4M_neZero M
  let m := t4M M
  let P := t5Poly (t4K M) m j.val
  let U := t4UOfParam M j p
  let xGF : Fin (t4B M) → ConcreteGF m := fun i => natToGF m (qPt i)
  let muHat : ℝ := ((p.densInt.val : ℝ)) / (128 * (M : ℝ) ^ 4)
  let delta : ℝ := 1 / (M : ℝ) ^ 4
  let rho : ℝ := delta / 128
  @decide (∃ G tildeU, ModelTransfer.PassesT5 concreteGFLam P U xGF
    (fun i => natToGF m ((p.trials t).2.1 i).val)
    (fun i => natToGF m ((p.trials t).2.2.1 i).val)
    (natToGF m ((p.trials t).1.val).val)
    muHat rho delta (MvPolynomial.eval xGF P) G tildeU) (Classical.propDecidable _)

private noncomputable def queryG (M : ℕ) (j : Fin (t4J M)) (p : T4StageParam M)
    (qPt : Fin (t4B M) → ℕ) (t : Fin (t4T M)) : Polynomial (ConcreteGF (t4M M)) :=
  let _ : NeZero (t4M M) := t4M_neZero M
  letI := Classical.propDecidable
  let m := t4M M
  let P := t5Poly (t4K M) m j.val
  let U := t4UOfParam M j p
  let xGF : Fin (t4B M) → ConcreteGF m := fun i => natToGF m (qPt i)
  let muHat : ℝ := ((p.densInt.val : ℝ)) / (128 * (M : ℝ) ^ 4)
  let delta : ℝ := 1 / (M : ℝ) ^ 4
  let rho : ℝ := delta / 128
  if h : ∃ G tildeU, ModelTransfer.PassesT5 concreteGFLam P U xGF
      (fun i => natToGF m ((p.trials t).2.1 i).val)
      (fun i => natToGF m ((p.trials t).2.2.1 i).val)
      (natToGF m ((p.trials t).1.val).val)
      muHat rho delta (MvPolynomial.eval xGF P) G tildeU
  then Classical.choose h else 0

private noncomputable def queryTildeU (M : ℕ) (j : Fin (t4J M)) (p : T4StageParam M)
    (qPt : Fin (t4B M) → ℕ) (t : Fin (t4T M)) :
    ConcreteGF (t4M M) → ConcreteGF (t4M M) → Bool :=
  let _ : NeZero (t4M M) := t4M_neZero M
  letI := Classical.propDecidable
  let m := t4M M
  let P := t5Poly (t4K M) m j.val
  let U := t4UOfParam M j p
  let xGF : Fin (t4B M) → ConcreteGF m := fun i => natToGF m (qPt i)
  let muHat : ℝ := ((p.densInt.val : ℝ)) / (128 * (M : ℝ) ^ 4)
  let delta : ℝ := 1 / (M : ℝ) ^ 4
  let rho : ℝ := delta / 128
  if h : ∃ G tildeU, ModelTransfer.PassesT5 concreteGFLam P U xGF
      (fun i => natToGF m ((p.trials t).2.1 i).val)
      (fun i => natToGF m ((p.trials t).2.2.1 i).val)
      (natToGF m ((p.trials t).1.val).val)
      muHat rho delta (MvPolynomial.eval xGF P) G tildeU
  then Classical.choose (Classical.choose_spec h) else fun _ _ => false

private noncomputable def queryPWit (M : ℕ) (tb : T4Asymp M)
    (j : Fin (t4J M)) (p : T4StageParam M) (tbl : Array (Array Bool))
    (htbl : StoredTblValid (t4LogQ M) (t4A M) (t4WT M) (t4WH M) (t4D M)
      (t5StageFun M j.val) (arrExtOf (t4Q_eq M) p.arrExt)
      (p.jBlk.val * (t4WT M + t4WH M) + p.tPos.val) tbl)
    (qPt : Fin (t4B M) → ℕ) (t : Fin (t4T M))
    (tGF uGF : ConcreteGF (t4M M)) : Fin (t4D M) → ZMod 2 :=
  let _ : NeZero (t4M M) := t4M_neZero M
  let _ : NeZero (t4LogQ M) := ⟨Nat.ne_of_gt (t4LogQ_pos M)⟩
  let m := t4M M
  let P := t5Poly (t4K M) m j.val
  let U := t4UOfParam M j p
  let xGF : Fin (t4B M) → ConcreteGF m := fun i => natToGF m (qPt i)
  let muHat : ℝ := ((p.densInt.val : ℝ)) / (128 * (M : ℝ) ^ 4)
  let delta : ℝ := 1 / (M : ℝ) ^ 4
  let rho : ℝ := delta / 128
  if h : queryTildeU M j p qPt t tGF uGF = true then
    let hu : U (ModelTransfer.curveY xGF (fun i => natToGF m ((p.trials t).2.2.1 i).val)
        (ModelTransfer.curveV2 xGF (fun i => natToGF m ((p.trials t).2.1 i).val)
          (fun i => natToGF m ((p.trials t).2.2.1 i).val)
          (natToGF m ((p.trials t).1.val).val)) tGF) uGF = true := by
      have hpass : ∃ G tildeU, ModelTransfer.PassesT5 concreteGFLam P U xGF
          (fun i => natToGF m ((p.trials t).2.1 i).val)
          (fun i => natToGF m ((p.trials t).2.2.1 i).val)
          (natToGF m ((p.trials t).1.val).val)
          muHat rho delta (MvPolynomial.eval xGF P) G tildeU := by
        by_contra hc
        have hfalse : queryTildeU M j p qPt t tGF uGF = false := by
          dsimp only [queryTildeU]; rw [dif_neg hc]
        rw [hfalse] at h; exact absurd h Bool.false_ne_true
      have ht5 := Classical.choose_spec (Classical.choose_spec hpass)
      have htu_eq : queryTildeU M j p qPt t = Classical.choose (Classical.choose_spec hpass) := by
        dsimp only [queryTildeU]; rw [dif_pos hpass]
      rw [htu_eq] at h
      exact ht5.2.2.2.1 tGF uGF h
    Classical.choose (t3BStarPred_implies_exists_p tb.hDm (t4HIdx M) (t4Q_eq M)
      (t5StageFun M j.val) tbl p.jBlk.val p.tPos.val p.jBlk.isLt p.tPos.isLt p.cBit p.rPref
      p.arrExt rfl (t4WH_eq M) htbl _ uGF hu)
  else fun _ => 0

private noncomputable def buildQueryChunk (M : ℕ) (tb : T4Asymp M)
    (j : Fin (t4J M)) (p : T4StageParam M) (_hp : t4GoodParam M j p)
    (tbl : Array (Array Bool))
    (htbl : StoredTblValid (t4LogQ M) (t4A M) (t4WT M) (t4WH M) (t4D M)
      (t5StageFun M j.val) (arrExtOf (t4Q_eq M) p.arrExt)
      (p.jBlk.val * (t4WT M + t4WH M) + p.tPos.val) tbl)
    (qPt : Fin (t4B M) → ℕ) : List Bool :=
  let _ : NeZero (t4M M) := t4M_neZero M
  let m := t4M M
  let repVal : ℕ := (gfToFin (MvPolynomial.eval (fun i => natToGF m (qPt i))
    (t5Poly (t4K M) m j.val))).val
  bitsOfNatLSB m repVal ++ certBitsOfT3Witness m (2 * t4B M) (t4T M)
    (queryPassFlag M j p qPt) (queryG M j p qPt) (queryTildeU M j p qPt)
    (queryPWit M tb j p tbl htbl qPt)

private lemma buildQueryChunk_length (M : ℕ) (tb : T4Asymp M)
    (j : Fin (t4J M)) (p : T4StageParam M) (hp : t4GoodParam M j p)
    (tbl : Array (Array Bool))
    (htbl : StoredTblValid (t4LogQ M) (t4A M) (t4WT M) (t4WH M) (t4D M)
      (t5StageFun M j.val) (arrExtOf (t4Q_eq M) p.arrExt)
      (p.jBlk.val * (t4WT M + t4WH M) + p.tPos.val) tbl)
    (qPt : Fin (t4B M) → ℕ) :
    (buildQueryChunk M tb j p hp tbl htbl qPt).length =
      t4M M + t3CertStride (t4M M) (2 * t4B M) (t4T M) (t4D M) := by
  have : NeZero (t4M M) := t4M_neZero M
  unfold buildQueryChunk
  rw [List.length_append, bitsOfNatLSB_length, certBitsOfT3Witness_length]

private lemma buildQueryChunk_spec (M : ℕ) (tb : T4Asymp M)
    (j : Fin (t4J M)) (p : T4StageParam M) (hp : t4GoodParam M j p)
    (tbl : Array (Array Bool))
    (htbl : StoredTblValid (t4LogQ M) (t4A M) (t4WT M) (t4WH M) (t4D M)
      (t5StageFun M j.val) (arrExtOf (t4Q_eq M) p.arrExt)
      (p.jBlk.val * (t4WT M + t4WH M) + p.tPos.val) tbl)
    (qPt : Fin (t4B M) → ℕ) (hqPt : ∀ i, qPt i < 2 ^ t4M M)
    (wPre suf : List Bool) :
    let _ : NeZero (t4M M) := t4M_neZero M
    let ch := buildQueryChunk M tb j p hp tbl htbl qPt
    let wf := fun idx => (wPre ++ ch ++ suf).getD idx false
    let repVal := (gfToFin (MvPolynomial.eval (fun i => natToGF (t4M M) (qPt i))
      (t5Poly (t4K M) (t4M M) j.val))).val
    tvCheckQuery M tb.ha_eq wf (tvStagePrm M p) tbl wPre.length qPt =
      (true, wPre.length + ch.length, repVal) := by
  have : NeZero (t4M M) := t4M_neZero M
  have : NeZero (t4LogQ M) := ⟨Nat.ne_of_gt (t4LogQ_pos M)⟩
  dsimp only [tvCheckQuery]
  unfold buildQueryChunk
  dsimp only
  let repVal : ℕ := (gfToFin (MvPolynomial.eval (fun i => natToGF (t4M M) (qPt i))
    (t5Poly (t4K M) (t4M M) j.val))).val
  have hrep : repVal < 2 ^ t4M M := (gfToFin _).isLt
  let bits := bitsOfNatLSB (t4M M) repVal
  let cert := certBitsOfT3Witness (t4M M) (2 * t4B M) (t4T M)
    (queryPassFlag M j p qPt) (queryG M j p qPt) (queryTildeU M j p qPt)
    (queryPWit M tb j p tbl htbl qPt)
  let wf := fun idx => (wPre ++ (bits ++ cert) ++ suf).getD idx false
  have hbits_len : bits.length = t4M M := bitsOfNatLSB_length (t4M M) repVal
  have hcert_len : cert.length = t3CertStride (t4M M) (2 * t4B M) (t4T M) (t4D M) :=
    certBitsOfT3Witness_length (t4M M) (2 * t4B M) (t4T M) _ _ _ _
  have hrep_read : readFieldElem (t4M M) wf wPre.length = repVal := by
    apply readFieldElem_of_bitsOfNatLSB hrep wf
    intro i hi
    have hlt : i < bits.length := by rw [hbits_len]; exact hi
    dsimp only [wf]
    rw [list_append_34, list_getD_mid false wPre bits (cert ++ suf) i hlt]
    simp [bits, bitsOfNatLSB]
  have hcert_match : ∀ i (hi : i < t3CertStride (t4M M) (2 * t4B M) (t4T M) (t4D M)),
      wf (wPre.length + t4M M + i) = cert[i]'(by rw [hcert_len]; exact hi) := by
    intro i hi
    have hlt : i < cert.length := by rw [hcert_len]; exact hi
    dsimp only [wf]
    have hidx_eq : wPre.length + t4M M + i = (wPre ++ bits).length + i := by
      rw [List.length_append, hbits_len]
    rw [list_append_4, hidx_eq]
    exact list_getD_mid false (wPre ++ bits) cert suf i hlt
  have hpz : ∀ t : Fin (t4T M), ((tvStagePrm M p).trials t).2.2.2 =
      (gfToFin (MvPolynomial.eval (fun i => natToGF (t4M M) (((tvStagePrm M p).trials t).2.1 i))
        (t5Poly (t4K M) (t4M M) j.val))).val := by
    intro t
    dsimp only [tvStagePrm]
    have ht := hp.2.2.2.1 t
    rw [← ht, gfToFin_natToGF ((p.trials t).2.2.2.isLt)]
  have hpass_spec : ∀ t : Fin (t4T M), queryPassFlag M j p qPt t = true →
      (queryG M j p qPt t).natDegree ≤ 2 * t4B M ∧
      ModelTransfer.PassesT5 concreteGFLam (t5Poly (t4K M) (t4M M) j.val)
        (t3BStarPred (t4HIdx M) (t4Q_eq M) (t5StageFun M j.val)
          (tvStagePrm M p).jBlk (tvStagePrm M p).tPos p.jBlk.isLt p.tPos.isLt
          (tvStagePrm M p).cBit (tvStagePrm M p).rPref (tvStagePrm M p).arrExt tb.ha_eq
          (t4WH_eq M))
        (fun i => natToGF (t4M M) (qPt i))
        (fun i => natToGF (t4M M) (((tvStagePrm M p).trials t).2.1 i))
        (fun i => natToGF (t4M M) (((tvStagePrm M p).trials t).2.2.1 i))
        (natToGF (t4M M) ((tvStagePrm M p).trials t).1)
        (((tvStagePrm M p).densInt : ℝ) / (128 * (M : ℝ) ^ 4))
        ((1 / (M : ℝ) ^ 4) / 128) (1 / (M : ℝ) ^ 4)
        (natToGF (t4M M) repVal) (queryG M j p qPt t) (queryTildeU M j p qPt t) ∧
      ∀ tGF uGF : ConcreteGF (t4M M), queryTildeU M j p qPt t tGF uGF = true →
        checkBStarWitness (findIrredF2 (t4M M)) (t4M M) (findIrredF2 (t4LogQ M)) (t4LogQ M)
          (t4HIdx M) (t4D M) (t4A M) (t4WT M) (t4WH M) (t4Q M)
          (tvStagePrm M p).jBlk (tvStagePrm M p).tPos (tvStagePrm M p).cBit
          (tvStagePrm M p).rPref (tvStagePrm M p).arrExt tbl
          (fun idx => (packFieldEquiv (t4M M) (t4B M)).symm
            (ModelTransfer.curveY (fun i => natToGF (t4M M) (qPt i))
              (fun i => natToGF (t4M M) (((tvStagePrm M p).trials t).2.2.1 i))
              (ModelTransfer.curveV2 (fun i => natToGF (t4M M) (qPt i))
                (fun i => natToGF (t4M M) (((tvStagePrm M p).trials t).2.1 i))
                (fun i => natToGF (t4M M) (((tvStagePrm M p).trials t).2.2.1 i))
                (natToGF (t4M M) ((tvStagePrm M p).trials t).1))
              tGF, uGF) ⟨idx.val, tb.ha_eq ▸ idx.isLt⟩)
          (encodeZMod2Vec (queryPWit M tb j p tbl htbl qPt t tGF uGF)) = true := by
    intro t ht
    dsimp only [queryPassFlag] at ht
    have hpt := @of_decide_eq_true _ (Classical.propDecidable _) ht
    have hGt : queryG M j p qPt t = Classical.choose hpt := by
      dsimp only [queryG]; rw [dif_pos hpt]
    have hUt : queryTildeU M j p qPt t = Classical.choose (Classical.choose_spec hpt) := by
      dsimp only [queryTildeU]; rw [dif_pos hpt]
    have ht5 := Classical.choose_spec (Classical.choose_spec hpt)
    rw [← hUt] at ht5
    rw [← hGt] at ht5
    have hrep_gf : natToGF (t4M M) repVal =
        MvPolynomial.eval (fun i => natToGF (t4M M) (qPt i)) (t5Poly (t4K M) (t4M M) j.val) :=
      natToGF_gfToFin _
    have hU_eq : t3BStarPred (t4HIdx M) (t4Q_eq M) (t5StageFun M j.val)
        p.jBlk.val p.tPos.val p.jBlk.isLt p.tPos.isLt
        p.cBit p.rPref p.arrExt tb.ha_eq (t4WH_eq M) = t4UOfParam M j p := rfl
    refine ⟨ht5.1, ?_, fun tGF uGF htu => ?_⟩
    · dsimp only [tvStagePrm]
      rw [hU_eq, hrep_gf]
      exact ht5
    · have hu : t4UOfParam M j p
          (ModelTransfer.curveY (fun i => natToGF (t4M M) (qPt i))
            (fun i => natToGF (t4M M) ((p.trials t).2.2.1 i).val)
            (ModelTransfer.curveV2 (fun i => natToGF (t4M M) (qPt i))
              (fun i => natToGF (t4M M) ((p.trials t).2.1 i).val)
              (fun i => natToGF (t4M M) ((p.trials t).2.2.1 i).val)
              (natToGF (t4M M) ((p.trials t).1.val).val)) tGF) uGF = true :=
        ht5.2.2.2.1 tGF uGF htu
      have hch := Classical.choose_spec (t3BStarPred_implies_exists_p tb.hDm (t4HIdx M)
        (t4Q_eq M) (t5StageFun M j.val) tbl p.jBlk.val p.tPos.val
        p.jBlk.isLt p.tPos.isLt p.cBit p.rPref p.arrExt rfl (t4WH_eq M) htbl _ uGF hu)
      dsimp only [queryPWit]
      rw [dif_pos htu]
      exact hch
  have hmaj : t4T M < 2 * (Finset.univ.filter fun t : Fin (t4T M) =>
      queryPassFlag M j p qPt t = true).card := by
    have hm1 := (hp.2.2.2.2 (fun i => natToGF (t4M M) (qPt i))).1
    have hfilt : (Finset.univ.filter fun t : Fin (t4T M) =>
        queryPassFlag M j p qPt t = true) =
        (letI := Classical.propDecidable; Finset.univ.filter fun t : Fin (t4T M) =>
          ∃ G tildeU, ModelTransfer.PassesT5 concreteGFLam (t5Poly (t4K M) (t4M M) j.val)
            (t4UOfParam M j p) (fun i => natToGF (t4M M) (qPt i))
            (fun i => natToGF (t4M M) ((p.trials t).2.1 i).val)
            (fun i => natToGF (t4M M) ((p.trials t).2.2.1 i).val)
            (natToGF (t4M M) ((p.trials t).1.val).val)
            (((p.densInt.val : ℝ)) / (128 * (M : ℝ) ^ 4))
            ((1 / (M : ℝ) ^ 4) / 128) (1 / (M : ℝ) ^ 4)
            (MvPolynomial.eval (fun i => natToGF (t4M M) (qPt i))
              (t5Poly (t4K M) (t4M M) j.val)) G tildeU) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [queryPassFlag]
      exact @decide_eq_true_iff _ (Classical.propDecidable _)
    rw [hfilt]
    exact hm1
  have hcomp := checkT3MajorityCert_complete M (2 * t4B M) (t4HIdx M) tb.ha_eq
    (le_trans (by decide : 1 ≤ 4) tb.hM4) tb.hDm (t4Q_eq M)
    (t4WH_eq M) (t5StageFun M j.val) (t5Poly (t4K M) (t4M M) j.val)
    (tvStagePrm M p) p.jBlk.isLt p.tPos.isLt tbl htbl qPt hqPt repVal hrep hpz
    (queryPassFlag M j p qPt) (queryG M j p qPt) (queryTildeU M j p qPt)
    (queryPWit M tb j p tbl htbl qPt) hpass_spec hmaj wf (wPre.length + t4M M) hcert_match
  rw [hrep_read, hcomp]
  simp only [List.length_append, bitsOfNatLSB_length, certBitsOfT3Witness_length, Nat.add_assoc]
  rfl

private lemma op_queries_lt (M : ℕ) (j : ℕ) (hj : j < t4J M) (xPt : Fin (t4B M) → ℕ)
    (op : T5StageOp) (hop : op = (t5Schedule (t4K M)).getD j (T5StageOp.constBool false)) :
    (opUsesQ1 op = true → (t5StageQueries (t4B M) op xPt).1.1 < j) ∧
    (opUsesQ2 op = true → (t5StageQueries (t4B M) op xPt).2.1 < j) := by
  have h1 := t5Schedule_queries_lt_q1 M j hj
  have h2 := t5Schedule_queries_lt_q2 M j hj
  dsimp only at h1 h2
  rw [← hop, t5StageQueries_fst_fst (t4B M) op (fun _ => 0) xPt] at h1
  rw [← hop, t5StageQueries_snd_fst (t4B M) op (fun _ => 0) xPt] at h2
  exact ⟨h1, h2⟩

private lemma tvPatStepAux_sound_qs (M : ℕ) (tb : T4Asymp M) (wf : ℕ → Bool)
    (params : Fin (t4J M) → T4StageParam M) (jFin : Fin (t4J M))
    (hgoodLt : ∀ s : Fin (t4J M), s.val ≤ jFin.val → t4GoodParam M s (params s))
    (prevTbls : Array (Array (Array Bool)))
    (hprev : ∀ s (hs : s < jFin.val),
      StoredTblValid (t4LogQ M) (t4A M) (t4WT M) (t4WH M) (t4D M)
        (t5StageFun M s) (arrExtOf (t4Q_eq M) (params ⟨s,
          lt_trans hs jFin.isLt⟩).arrExt)
        ((params ⟨s, lt_trans hs jFin.isLt⟩).jBlk.val * (t4WT M + t4WH M) +
          (params ⟨s, lt_trans hs jFin.isLt⟩).tPos.val)
        (prevTbls.getD s #[]))
    (pstCur : ℕ) (patArr : Array Bool)
    (op : T5StageOp) (xPt : Fin (t4B M) → ℕ) (uVal : ℕ)
    (j1 j2 : ℕ) (qPt1 qPt2 : Fin (t4B M) → ℕ)
    (hqs : t5StageQueries (t4B M) op xPt = ((j1, qPt1), (j2, qPt2)))
    (hq1_lt : ∀ i : Fin (t4B M), qPt1 i < 2 ^ t4M M)
    (hq2_lt : ∀ i : Fin (t4B M), qPt2 i < 2 ^ t4M M)
    (hp1 : (tvPatStepAux M tb.ha_eq wf params jFin prevTbls pstCur patArr op xPt uVal).1 = true) :
    ∃ c' r1 r2,
      tvPatStepAux M tb.ha_eq wf params jFin prevTbls pstCur patArr op xPt uVal =
        (true, c', patArr.push (gfLambda (gfMul (findIrredF2 (t4M M)) (t4M M) uVal
          (evalT5StageRule (findIrredF2 (t4M M)) (t4M M) (t4B M) op xPt r1 r2)))) ∧
      let _ : NeZero (t4M M) := t4M_neZero M
      (opUsesQ1 op = true → r1 = (gfToFin (MvPolynomial.eval
        (fun i => natToGF (t4M M) (qPt1 i)) (t5Poly (t4K M) (t4M M) j1))).val) ∧
      (opUsesQ2 op = true → r2 = (gfToFin (MvPolynomial.eval
        (fun i => natToGF (t4M M) (qPt2 i)) (t5Poly (t4K M) (t4M M) j2))).val) := by
  have : NeZero (t4M M) := t4M_neZero M
  have : NeZero (t4LogQ M) := ⟨Nat.ne_of_gt (t4LogQ_pos M)⟩
  let s1 := if opUsesQ1 op then
    if hj1 : j1 < jFin.val then
      tvCheckQuery M tb.ha_eq wf (tvStagePrm M (params ⟨j1, by omega⟩))
        (prevTbls.getD j1 #[]) pstCur qPt1
    else (false, pstCur, 0) else (true, pstCur, 0)
  rcases hs1_dec : s1 with ⟨ok1, cur1, r1⟩
  let s2_raw := if ok1 && opUsesQ2 op then
    if hj2 : j2 < jFin.val then
      tvCheckQuery M tb.ha_eq wf (tvStagePrm M (params ⟨j2, by omega⟩))
        (prevTbls.getD j2 #[]) cur1 qPt2
    else (false, cur1, 0) else (ok1, cur1, 0)
  rcases hs2_dec : s2_raw with ⟨ok2, cur2, r2⟩
  rw [tvPatStepAux_eq_Q (hqs := hqs), tvPatStepAuxQ_of_eq M tb.ha_eq wf params jFin prevTbls
    pstCur patArr op xPt uVal j1 qPt1 j2 qPt2 hs1_dec hs2_dec] at hp1 ⊢
  have hok2 : ok2 = true := hp1
  have hok1 : ok1 = true := by
    by_contra hf
    have hf' : ok1 = false := Bool.eq_false_iff.mpr hf
    have hfalse : (ok2, cur2, r2) = (false, cur1, 0) := by
      rw [← hs2_dec]
      dsimp only [s2_raw]
      rw [hf', Bool.false_and, if_neg Bool.false_ne_true]
    exact absurd ((congrArg Prod.fst hfalse).symm.trans hok2) Bool.false_ne_true
  let s2 := if opUsesQ2 op then
    if hj2 : j2 < jFin.val then
      tvCheckQuery M tb.ha_eq wf (tvStagePrm M (params ⟨j2, by omega⟩))
        (prevTbls.getD j2 #[]) cur1 qPt2
    else (false, cur1, 0) else (true, cur1, 0)
  have hs2_eq_s2 : s2 = (ok2, cur2, r2) := by
    dsimp only [s2]
    rw [← hs2_dec]
    dsimp only [s2_raw]
    rw [hok1, Bool.true_and]
  rw [hok2]
  have hs1_t : s1.1 = true := by rw [hs1_dec]; exact hok1
  have hs2_t : s2.1 = true := by rw [hs2_eq_s2]; exact hok2
  have hr1 : opUsesQ1 op = true → r1 = (gfToFin (MvPolynomial.eval
      (fun i => natToGF (t4M M) (qPt1 i)) (t5Poly (t4K M) (t4M M) j1))).val := by
    intro hq1
    have hr1_eq : r1 = s1.2.2 := by rw [hs1_dec]
    rw [hr1_eq]
    dsimp only [s1] at hs1_t ⊢
    rw [if_pos hq1] at hs1_t ⊢
    by_cases hj1 : j1 < jFin.val
    · rw [dif_pos hj1] at hs1_t ⊢
      have hg1 := hgoodLt ⟨j1, lt_trans hj1 jFin.isLt⟩ (Nat.le_of_lt hj1)
      have ht1 := hprev j1 hj1
      exact tvCheckQuery_sound M tb wf ⟨j1, lt_trans hj1 jFin.isLt⟩
        (params ⟨j1, lt_trans hj1 jFin.isLt⟩) hg1 (prevTbls.getD j1 #[]) ht1
        pstCur qPt1 hq1_lt hs1_t
    · rw [dif_neg hj1] at hs1_t; exact absurd hs1_t Bool.false_ne_true
  have hr2 : opUsesQ2 op = true → r2 = (gfToFin (MvPolynomial.eval
      (fun i => natToGF (t4M M) (qPt2 i)) (t5Poly (t4K M) (t4M M) j2))).val := by
    intro hq2
    have hr2_eq : r2 = s2.2.2 := by rw [hs2_eq_s2]
    rw [hr2_eq]
    dsimp only [s2] at hs2_t ⊢
    rw [if_pos hq2] at hs2_t ⊢
    by_cases hj2 : j2 < jFin.val
    · rw [dif_pos hj2] at hs2_t ⊢
      have hg2 := hgoodLt ⟨j2, lt_trans hj2 jFin.isLt⟩ (Nat.le_of_lt hj2)
      have ht2 := hprev j2 hj2
      exact tvCheckQuery_sound M tb wf ⟨j2, lt_trans hj2 jFin.isLt⟩
        (params ⟨j2, lt_trans hj2 jFin.isLt⟩) hg2 (prevTbls.getD j2 #[]) ht2
        cur1 qPt2 hq2_lt hs2_t
    · rw [dif_neg hj2] at hs2_t; exact absurd hs2_t Bool.false_ne_true
  exact ⟨cur2, r1, r2, rfl, hr1, hr2⟩

private lemma tvPatStepAux_sound (M : ℕ) (tb : T4Asymp M) (wf : ℕ → Bool)
    (params : Fin (t4J M) → T4StageParam M) (jFin : Fin (t4J M))
    (hgoodLt : ∀ s : Fin (t4J M), s.val ≤ jFin.val → t4GoodParam M s (params s))
    (prevTbls : Array (Array (Array Bool)))
    (hprev : ∀ s (hs : s < jFin.val),
      StoredTblValid (t4LogQ M) (t4A M) (t4WT M) (t4WH M) (t4D M)
        (t5StageFun M s) (arrExtOf (t4Q_eq M) (params ⟨s,
          lt_trans hs jFin.isLt⟩).arrExt)
        ((params ⟨s, lt_trans hs jFin.isLt⟩).jBlk.val * (t4WT M + t4WH M) +
          (params ⟨s, lt_trans hs jFin.isLt⟩).tPos.val)
        (prevTbls.getD s #[]))
    (pstCur : ℕ) (patArr : Array Bool)
    (op : T5StageOp) (xPt : Fin (t4B M) → ℕ) (uVal : ℕ)
    (hxPt_lt : ∀ i : Fin (t4B M), xPt i < 2 ^ t4M M)
    (hp1 : (tvPatStepAux M tb.ha_eq wf params jFin prevTbls pstCur patArr op xPt uVal).1 = true) :
    ∃ c' r1 r2,
      tvPatStepAux M tb.ha_eq wf params jFin prevTbls pstCur patArr op xPt uVal =
        (true, c', patArr.push (gfLambda (gfMul (findIrredF2 (t4M M)) (t4M M) uVal
          (evalT5StageRule (findIrredF2 (t4M M)) (t4M M) (t4B M) op xPt r1 r2)))) ∧
      let _ : NeZero (t4M M) := t4M_neZero M
      (opUsesQ1 op = true → r1 = (gfToFin (MvPolynomial.eval
        (fun i => natToGF (t4M M) ((t5StageQueries (t4B M) op xPt).1.2 i))
        (t5Poly (t4K M) (t4M M) (t5StageQueries (t4B M) op xPt).1.1))).val) ∧
      (opUsesQ2 op = true → r2 = (gfToFin (MvPolynomial.eval
        (fun i => natToGF (t4M M) ((t5StageQueries (t4B M) op xPt).2.2 i))
        (t5Poly (t4K M) (t4M M) (t5StageQueries (t4B M) op xPt).2.1))).val) := by
  have : NeZero (t4M M) := t4M_neZero M
  have hqs_lt := t5StageQueries_lt op xPt hxPt_lt
  exact tvPatStepAux_sound_qs M tb wf params jFin hgoodLt prevTbls hprev pstCur patArr op
    xPt uVal _ _ _ _ rfl hqs_lt.1 hqs_lt.2 hp1

private lemma tvPatStep_sound (M : ℕ) (tb : T4Asymp M) (wf : ℕ → Bool)
    (params : Fin (t4J M) → T4StageParam M) (jFin : Fin (t4J M))
    (hgoodLt : ∀ s : Fin (t4J M), s.val ≤ jFin.val → t4GoodParam M s (params s))
    (prevTbls : Array (Array (Array Bool)))
    (hprev : ∀ s (hs : s < jFin.val),
      StoredTblValid (t4LogQ M) (t4A M) (t4WT M) (t4WH M) (t4D M)
        (t5StageFun M s) (arrExtOf (t4Q_eq M) (params ⟨s,
          lt_trans hs jFin.isLt⟩).arrExt)
        ((params ⟨s, lt_trans hs jFin.isLt⟩).jBlk.val * (t4WT M + t4WH M) +
          (params ⟨s, lt_trans hs jFin.isLt⟩).tPos.val)
        (prevTbls.getD s #[]))
    (e : Fin (t4TblEntries M)) (cmn : List (Fin (t4A M)))
    (pstCur : ℕ) (patArr : Array Bool) (pat : Fin (2 ^ cmn.length))
    (hp1 : (tvPatStep M tb.ha_eq (tvStagePrm M (params jFin)) wf params jFin prevTbls e cmn
      (true, pstCur, patArr) pat).1 = true) :
    ∃ c' bit,
      tvPatStep M tb.ha_eq (tvStagePrm M (params jFin)) wf params jFin prevTbls e cmn
        (true, pstCur, patArr) pat = (true, c', patArr.push bit) ∧
      bit =
        let arrPat : Fin (t4A M) → Fin (t4Q M) → Bool := fun r col =>
          match cmn.idxOf? r with
          | none => (tvStagePrm M (params jFin)).arrExt r col
          | some idx =>
            if col.val = evalDeg30Addr (findIrredF2 (t4LogQ M)) (t4LogQ M) e.val r.val then
              pat.val.testBit idx
            else (tvStagePrm M (params jFin)).arrExt r col
        t5StageFun M jFin.val (evalT2SampleAddr (findIrredF2 (t4LogQ M)) (t4LogQ M)
          e.val arrPat) := by
  have : NeZero (t4M M) := t4M_neZero M
  have : NeZero (t4LogQ M) := ⟨Nat.ne_of_gt (t4LogQ_pos M)⟩
  dsimp only [tvPatStep] at hp1 ⊢
  rw [if_neg (by decide)] at hp1 ⊢
  generalize hop_eq :
    (t5Schedule (t4K M)).getD jFin.val (T5StageOp.constBool false) = op at hp1 ⊢
  let prm := tvStagePrm M (params jFin)
  let addr := tvPatAddr M prm.arrExt e cmn pat
  let addrCast := tvPatAddrCast M tb.ha_eq prm.arrExt e cmn pat
  generalize hxu_eq : unpackFieldQuery (t4M M) (t4B M)
    (tvPatAddrCast M tb.ha_eq (tvStagePrm M (params jFin)).arrExt e cmn pat) = xpu at hp1 ⊢
  rcases xpu with ⟨xPt, uVal⟩
  dsimp only at hp1 ⊢
  have hunpack := unpackFieldQuery_eq (t4M M) (t4B M) addrCast
  rw [hxu_eq] at hunpack
  have hxPt_lt : ∀ i : Fin (t4B M), xPt i < 2 ^ t4M M := fun i => by
    rw [show xPt i = _ from congrFun (congrArg Prod.fst hunpack) i]
    exact bitsToNatLSB_lt _ _
  obtain ⟨c', r1, r2, heq, hr1, hr2⟩ := tvPatStepAux_sound M tb wf params jFin hgoodLt
    prevTbls hprev pstCur patArr op xPt uVal hxPt_lt hp1
  refine ⟨c', _, heq, ?_⟩
  have haddr_rhs : (let arrPat : Fin (t4A M) → Fin (t4Q M) → Bool := fun r col =>
      match cmn.idxOf? r with
      | none => prm.arrExt r col
      | some idx =>
        if col.val = evalDeg30Addr (findIrredF2 (t4LogQ M)) (t4LogQ M) e.val r.val then
          pat.val.testBit idx
        else prm.arrExt r col;
      evalT2SampleAddr (findIrredF2 (t4LogQ M)) (t4LogQ M) e.val arrPat) = addr := rfl
  rw [haddr_rhs, t5StageFun_pos_op M jFin.val jFin.isLt addr]
  dsimp only [t5StageFunOp, addr, Fin.cast]
  rw [hop_eq, tvPatAddrCast_fun M tb.ha_eq prm.arrExt e cmn pat, hxu_eq]
  dsimp only
  exact congrArg (fun z => gfLambda (gfMul (findIrredF2 (t4M M)) (t4M M) uVal z))
    (evalT5StageRule_qUses (findIrredF2 (t4M M)) (t4M M) (t4B M) op xPt
      (if opUsesQ1 op then (gfToFin (MvPolynomial.eval
        (fun i => natToGF (t4M M) ((t5StageQueries (t4B M) op xPt).1.2 i))
        (t5Poly (t4K M) (t4M M) (t5StageQueries (t4B M) op xPt).1.1))).val else 0)
      (if opUsesQ2 op then (gfToFin (MvPolynomial.eval
        (fun i => natToGF (t4M M) ((t5StageQueries (t4B M) op xPt).2.2 i))
        (t5Poly (t4K M) (t4M M) (t5StageQueries (t4B M) op xPt).2.1))).val else 0)
      r1 r2 (fun hq1 => by rw [if_pos hq1]; exact hr1 hq1)
      (fun hq2 => by rw [if_pos hq2]; exact hr2 hq2))

private lemma tvEntryStep_sound (M : ℕ) (tb : T4Asymp M) (wf : ℕ → Bool)
    (params : Fin (t4J M) → T4StageParam M) (jFin : Fin (t4J M))
    (hgoodLt : ∀ s : Fin (t4J M), s.val ≤ jFin.val → t4GoodParam M s (params s))
    (prevTbls : Array (Array (Array Bool)))
    (hprev : ∀ s (hs : s < jFin.val),
      StoredTblValid (t4LogQ M) (t4A M) (t4WT M) (t4WH M) (t4D M)
        (t5StageFun M s) (arrExtOf (t4Q_eq M) (params ⟨s,
          lt_trans hs jFin.isLt⟩).arrExt)
        ((params ⟨s, lt_trans hs jFin.isLt⟩).jBlk.val * (t4WT M + t4WH M) +
          (params ⟨s, lt_trans hs jFin.isLt⟩).tPos.val)
        (prevTbls.getD s #[]))
    (cur : ℕ) (he1 : ((List.finRange (t4TblEntries M)).foldl
      (tvEntryStep M tb.ha_eq wf params jFin prevTbls)
      (true, cur, Array.mkEmpty (t4TblEntries M))).1 = true) :
    let tbl := ((List.finRange (t4TblEntries M)).foldl
      (tvEntryStep M tb.ha_eq wf params jFin prevTbls)
      (true, cur, Array.mkEmpty (t4TblEntries M))).2.2
    StoredTblValid (t4LogQ M) (t4A M) (t4WT M) (t4WH M) (t4D M)
      (t5StageFun M jFin.val)
      (arrExtOf (t4Q_eq M) (params jFin).arrExt)
      ((params jFin).jBlk.val * (t4WT M + t4WH M) + (params jFin).tPos.val) tbl := by
  have : NeZero (t4M M) := t4M_neZero M
  have : NeZero (t4LogQ M) := ⟨Nat.ne_of_gt (t4LogQ_pos M)⟩
  let InvEnt : ℕ → Array (Array Bool) → Prop := fun ke curTbl =>
    ∀ eIdx (he : eIdx < ke),
      eIdx ≠ (tvStagePrm M (params jFin)).jBlk * (t4WT M + t4WH M) +
        (tvStagePrm M (params jFin)).tPos →
      ∀ yQuery : Fin (t4A M) → Bool,
        let cmn := findCommonRows (findIrredF2 (t4LogQ M)) (t4LogQ M) (t4A M) eIdx
          ((tvStagePrm M (params jFin)).jBlk * (t4WT M + t4WH M) +
            (tvStagePrm M (params jFin)).tPos)
        (curTbl.getD eIdx #[]).getD (commonRowsPattern cmn yQuery) false =
          t5StageFun M jFin.val (ModelTransfer.evalPolyAddr
            (fun r => natToGF (t4LogQ M) r.val)
            (ModelTransfer.substPolyAddr (fun r => natToGF (t4LogQ M) r.val)
              (arrExtOf (t4Q_eq M) (params jFin).arrExt)
              (deg30Poly (t4LogQ M) ((tvStagePrm M (params jFin)).jBlk * (t4WT M + t4WH M) +
                (tvStagePrm M (params jFin)).tPos)) yQuery)
            (deg30Poly (t4LogQ M) eIdx))
  have hent := finRange_foldl_array_inv
    (tvEntryStep M tb.ha_eq wf params jFin prevTbls) InvEnt
    (fun est _ hf => by
      dsimp only [tvEntryStep]
      have hneg : (!est.1) = true := by rw [hf]; rfl
      rw [if_pos hneg])
    (fun estCur curTbl e hszE hinvE he_step => by
      dsimp only [tvEntryStep] at he_step ⊢
      let prm := tvStagePrm M (params jFin)
      let targetPoly := prm.jBlk * (t4WT M + t4WH M) + prm.tPos
      let cmn := findCommonRows (findIrredF2 (t4LogQ M)) (t4LogQ M) (t4A M) e.val targetPoly
      have hnot30 : ¬ cmn.length > 30 := by
        intro hgt
        rw [if_neg (by decide), if_pos hgt] at he_step
        exact absurd he_step Bool.false_ne_true
      rw [if_neg (by decide), if_neg hnot30] at he_step ⊢
      generalize hresP : (List.finRange (2 ^ cmn.length)).foldl
        (tvPatStep M tb.ha_eq prm wf params jFin prevTbls e cmn)
        (true, estCur, Array.mkEmpty (2 ^ cmn.length)) = resP at he_step ⊢
      rcases resP with ⟨pOk, pCur, pArr⟩
      dsimp only at he_step ⊢
      have hpOk : pOk = true := he_step
      subst hpOk
      have he_step' : ((List.finRange (2 ^ cmn.length)).foldl
          (tvPatStep M tb.ha_eq prm wf params jFin prevTbls e cmn)
          (true, estCur, Array.mkEmpty (2 ^ cmn.length))).1 = true := by rw [hresP]
      let InvPat : ℕ → Array Bool → Prop := fun kp patArr =>
        ∀ (q : ℕ) (hq : q < kp),
          patArr.getD q false =
            let arrPat : Fin (t4A M) → Fin (t4Q M) → Bool := fun r col =>
              match cmn.idxOf? r with
              | none => prm.arrExt r col
              | some idx =>
                if col.val = evalDeg30Addr (findIrredF2 (t4LogQ M)) (t4LogQ M) e.val r.val then
                  q.testBit idx
                else prm.arrExt r col
            t5StageFun M jFin.val (evalT2SampleAddr (findIrredF2 (t4LogQ M)) (t4LogQ M)
              e.val arrPat)
      have hpat := finRange_foldl_array_inv
        (tvPatStep M tb.ha_eq prm wf params jFin prevTbls e cmn) InvPat
        (fun pst _ hf => by
          dsimp only [tvPatStep]
          have hneg : (!pst.1) = true := by rw [hf]; rfl
          rw [if_pos hneg])
        (fun pstCur patArr pat hszP hinvP hp1 => by
          obtain ⟨c', bit, hstep_eq, hbit_eq⟩ := tvPatStep_sound M tb wf params jFin
            hgoodLt prevTbls hprev e cmn pstCur patArr pat hp1
          refine ⟨c', bit, hstep_eq, fun q hq => ?_⟩
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_push, hszP]
          by_cases hqp : q = pat.val
          · subst hqp; rw [if_pos rfl, Option.getD_some]; exact hbit_eq
          · rw [if_neg hqp, ← Array.getD_eq_getD_getElem?]; exact hinvP q (by omega))
        estCur (Array.mkEmpty (2 ^ cmn.length))
        (by simp) (fun q hq => absurd hq (by omega)) he_step'
      rw [hresP] at hpat
      dsimp only at hpat
      refine ⟨pCur, pArr, rfl, fun eIdx heIdx => ?_⟩
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_push, hszE]
      by_cases hee : eIdx = e.val
      · subst hee
        rw [if_pos rfl, Option.getD_some]
        intro hne yQuery
        have hltP : commonRowsPattern cmn yQuery < 2 ^ cmn.length :=
          commonRowsPattern_lt cmn yQuery
        have hpq := hpat.2 (commonRowsPattern cmn yQuery) hltP
        dsimp only [tvStagePrm]
        dsimp only [cmn, targetPoly, prm, tvStagePrm] at hpq
        rw [hpq, tv_evalT2SampleAddr_pat (t4Q_eq M) (params jFin).arrExt
          ((params jFin).jBlk.val * (t4WT M + t4WH M) + (params jFin).tPos.val)
          e.val hne yQuery]
      · rw [if_neg hee, ← Array.getD_eq_getD_getElem?]
        exact hinvE eIdx (by omega))
    cur (Array.mkEmpty (t4TblEntries M)) (by simp) (fun e he => absurd he (by omega)) he1
  dsimp only
  intro eIdx heIdx hne yQuery
  exact hent.2 eIdx heIdx hne yQuery

private lemma tvStageStep_sound (M : ℕ) (tb : T4Asymp M) (wf : ℕ → Bool)
    (params : Fin (t4J M) → T4StageParam M) (stopStage : ℕ) (hstop : stopStage < t4J M)
    (hgood : ∀ s : Fin (t4J M), s.val ≤ stopStage → t4GoodParam M s (params s))
    (htrue : ((List.finRange (stopStage + 1)).foldl
      (fun st j => tvStageStep M tb.ha_eq wf params tb.hJ_pos st j.val)
      (true, 0, Array.mkEmpty (stopStage + 1))).1 = true) :
    let tbls := ((List.finRange (stopStage + 1)).foldl
      (fun st j => tvStageStep M tb.ha_eq wf params tb.hJ_pos st j.val)
      (true, 0, Array.mkEmpty (stopStage + 1))).2.2
    tbls.size = stopStage + 1 ∧
      ∀ s (hs : s ≤ stopStage), StoredTblValid (t4LogQ M) (t4A M) (t4WT M) (t4WH M) (t4D M)
        (t5StageFun M s)
        (arrExtOf (t4Q_eq M) (params ⟨s, lt_of_le_of_lt hs hstop⟩).arrExt)
        ((params ⟨s, lt_of_le_of_lt hs hstop⟩).jBlk.val * (t4WT M + t4WH M) +
          (params ⟨s, lt_of_le_of_lt hs hstop⟩).tPos.val)
        (tbls.getD s #[]) := by
  let InvSt : ℕ → Array (Array (Array Bool)) → Prop := fun k tbls =>
    ∀ (hk : k ≤ stopStage + 1) (s : ℕ) (hs : s < k),
      StoredTblValid (t4LogQ M) (t4A M) (t4WT M) (t4WH M) (t4D M)
        (t5StageFun M s)
        (arrExtOf (t4Q_eq M)
          (params ⟨s, lt_of_lt_of_le hs (Nat.le_trans hk hstop)⟩).arrExt)
        ((params ⟨s, lt_of_lt_of_le hs (Nat.le_trans hk hstop)⟩).jBlk.val * (t4WT M + t4WH M) +
          (params ⟨s, lt_of_lt_of_le hs (Nat.le_trans hk hstop)⟩).tPos.val)
        (tbls.getD s #[])
  have hst := finRange_foldl_array_inv
    (fun st (j : Fin (stopStage + 1)) => tvStageStep M tb.ha_eq wf params tb.hJ_pos st j.val)
    InvSt
    (fun st _ hf => by
      dsimp only [tvStageStep]
      have hneg : (!st.1) = true := by rw [hf]; rfl
      rw [if_pos hneg])
    (fun cur prevTbls jFin_raw hsz hinv hst1 => by
      have hj_lt : jFin_raw.val < t4J M := by omega
      have hmin : min jFin_raw.val (t4J M - 1) = jFin_raw.val := by omega
      let jFin : Fin (t4J M) := ⟨jFin_raw.val, hj_lt⟩
      dsimp only [tvStageStep] at hst1 ⊢
      have hjF_eq : (⟨min jFin_raw.val (t4J M - 1), by omega⟩ : Fin (t4J M)) = jFin :=
        Fin.ext hmin
      rw [if_neg (by decide), hjF_eq] at hst1 ⊢
      generalize hresE : (List.finRange (t4TblEntries M)).foldl
        (tvEntryStep M tb.ha_eq wf params jFin prevTbls)
        (true, cur, Array.mkEmpty (t4TblEntries M)) = resE at hst1 ⊢
      rcases resE with ⟨sOk, sCur, sTbl⟩
      dsimp only at hst1 ⊢
      have hsOk : sOk = true := hst1
      subst hsOk
      have hst1' : ((List.finRange (t4TblEntries M)).foldl
          (tvEntryStep M tb.ha_eq wf params jFin prevTbls)
          (true, cur, Array.mkEmpty (t4TblEntries M))).1 = true := by rw [hresE]
      have hent := tvEntryStep_sound M tb wf params jFin
        (fun s hs => hgood s (by dsimp only [jFin] at hs; omega))
        prevTbls (fun s hs => hinv (Nat.le_of_lt jFin_raw.isLt) s hs) cur hst1'
      rw [hresE] at hent
      refine ⟨sCur, sTbl, rfl, fun _ s hs => ?_⟩
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_push, hsz]
      by_cases hse : s = jFin_raw.val
      · subst hse; rw [if_pos rfl, Option.getD_some]; exact hent
      · rw [if_neg hse, ← Array.getD_eq_getD_getElem?]
        exact hinv (Nat.le_of_lt jFin_raw.isLt) s (by omega))
    0 (Array.mkEmpty (stopStage + 1)) (by simp) (fun _ _ hs => absurd hs (by omega)) htrue
  exact ⟨hst.1, fun s hs => hst.2 le_rfl s (Nat.lt_succ_of_le hs)⟩

private noncomputable def buildPatOpChunkAux (M : ℕ) (tb : T4Asymp M)
    (params : Fin (t4J M) → T4StageParam M) (jFin : Fin (t4J M))
    (hgoodLt : ∀ s : Fin (t4J M), s.val < jFin.val → t4GoodParam M s (params s))
    (prevTbls : Array (Array (Array Bool)))
    (hprev : ∀ s (hs : s < jFin.val),
      StoredTblValid (t4LogQ M) (t4A M) (t4WT M) (t4WH M) (t4D M)
        (t5StageFun M s) (arrExtOf (t4Q_eq M) (params ⟨s,
          lt_trans hs jFin.isLt⟩).arrExt)
        ((params ⟨s, lt_trans hs jFin.isLt⟩).jBlk.val * (t4WT M + t4WH M) +
          (params ⟨s, lt_trans hs jFin.isLt⟩).tPos.val)
        (prevTbls.getD s #[]))
    (patArr : Array Bool) (op : T5StageOp)
    (hop : op = (t5Schedule (t4K M)).getD jFin.val (T5StageOp.constBool false))
    (xPt : Fin (t4B M) → ℕ) (addr : Fin (t4A M) → Bool) :
    List Bool × Array Bool :=
  let _ : NeZero (t4M M) := t4M_neZero M
  let _ : NeZero (t4LogQ M) := ⟨Nat.ne_of_gt (t4LogQ_pos M)⟩
  let qs := t5StageQueries (t4B M) op xPt
  let j1 := qs.1.1
  let qPt1 := qs.1.2
  let j2 := qs.2.1
  let qPt2 := qs.2.2
  let hq_lt := op_queries_lt M jFin.val jFin.isLt xPt op hop
  let w1 :=
    if hq1 : opUsesQ1 op = true then
      have hj1 : j1 < jFin.val := hq_lt.1 hq1
      let j1Fin : Fin (t4J M) := ⟨j1, lt_trans hj1 jFin.isLt⟩
      buildQueryChunk M tb j1Fin (params j1Fin) (hgoodLt j1Fin hj1)
        (prevTbls.getD j1 #[]) (hprev j1 hj1) qPt1
    else []
  let w2 :=
    if hq2 : opUsesQ2 op = true then
      have hj2 : j2 < jFin.val := hq_lt.2 hq2
      let j2Fin : Fin (t4J M) := ⟨j2, lt_trans hj2 jFin.isLt⟩
      buildQueryChunk M tb j2Fin (params j2Fin) (hgoodLt j2Fin hj2)
        (prevTbls.getD j2 #[]) (hprev j2 hj2) qPt2
    else []
  let bit := t5StageFun M jFin.val addr
  (w1 ++ w2, patArr.push bit)

private noncomputable def buildPatOpChunkAuxQ (M : ℕ) (tb : T4Asymp M)
    (params : Fin (t4J M) → T4StageParam M) (jFin : Fin (t4J M))
    (hgoodLt : ∀ s : Fin (t4J M), s.val < jFin.val → t4GoodParam M s (params s))
    (prevTbls : Array (Array (Array Bool)))
    (hprev : ∀ s (hs : s < jFin.val),
      StoredTblValid (t4LogQ M) (t4A M) (t4WT M) (t4WH M) (t4D M)
        (t5StageFun M s) (arrExtOf (t4Q_eq M) (params ⟨s,
          lt_trans hs jFin.isLt⟩).arrExt)
        ((params ⟨s, lt_trans hs jFin.isLt⟩).jBlk.val * (t4WT M + t4WH M) +
          (params ⟨s, lt_trans hs jFin.isLt⟩).tPos.val)
        (prevTbls.getD s #[]))
    (patArr : Array Bool) (op : T5StageOp)
    (addr : Fin (t4A M) → Bool)
    (j1 : ℕ) (qPt1 : Fin (t4B M) → ℕ) (j2 : ℕ) (qPt2 : Fin (t4B M) → ℕ)
    (hj1_lt : opUsesQ1 op = true → j1 < jFin.val)
    (hj2_lt : opUsesQ2 op = true → j2 < jFin.val) :
    List Bool × Array Bool :=
  let _ : NeZero (t4M M) := t4M_neZero M
  let _ : NeZero (t4LogQ M) := ⟨Nat.ne_of_gt (t4LogQ_pos M)⟩
  let w1 :=
    if hq1 : opUsesQ1 op = true then
      have hj1 : j1 < jFin.val := hj1_lt hq1
      let j1Fin : Fin (t4J M) := ⟨j1, lt_trans hj1 jFin.isLt⟩
      buildQueryChunk M tb j1Fin (params j1Fin) (hgoodLt j1Fin hj1)
        (prevTbls.getD j1 #[]) (hprev j1 hj1) qPt1
    else []
  let w2 :=
    if hq2 : opUsesQ2 op = true then
      have hj2 : j2 < jFin.val := hj2_lt hq2
      let j2Fin : Fin (t4J M) := ⟨j2, lt_trans hj2 jFin.isLt⟩
      buildQueryChunk M tb j2Fin (params j2Fin) (hgoodLt j2Fin hj2)
        (prevTbls.getD j2 #[]) (hprev j2 hj2) qPt2
    else []
  let bit := t5StageFun M jFin.val addr
  (w1 ++ w2, patArr.push bit)

private lemma buildPatOpChunkAux_eq_Q (M : ℕ) (tb : T4Asymp M)
    (params : Fin (t4J M) → T4StageParam M) (jFin : Fin (t4J M))
    (hgoodLt : ∀ s : Fin (t4J M), s.val < jFin.val → t4GoodParam M s (params s))
    (prevTbls : Array (Array (Array Bool)))
    (hprev : ∀ s (hs : s < jFin.val),
      StoredTblValid (t4LogQ M) (t4A M) (t4WT M) (t4WH M) (t4D M)
        (t5StageFun M s) (arrExtOf (t4Q_eq M) (params ⟨s,
          lt_trans hs jFin.isLt⟩).arrExt)
        ((params ⟨s, lt_trans hs jFin.isLt⟩).jBlk.val * (t4WT M + t4WH M) +
          (params ⟨s, lt_trans hs jFin.isLt⟩).tPos.val)
        (prevTbls.getD s #[]))
    (patArr : Array Bool) (op : T5StageOp)
    (hop : op = (t5Schedule (t4K M)).getD jFin.val (T5StageOp.constBool false))
    (xPt : Fin (t4B M) → ℕ) (addr : Fin (t4A M) → Bool)
    {j1 : ℕ} {qPt1 : Fin (t4B M) → ℕ} {j2 : ℕ} {qPt2 : Fin (t4B M) → ℕ}
    (hqs : t5StageQueries (t4B M) op xPt = ((j1, qPt1), (j2, qPt2)))
    (hj1_lt : opUsesQ1 op = true → j1 < jFin.val)
    (hj2_lt : opUsesQ2 op = true → j2 < jFin.val) :
    buildPatOpChunkAux M tb params jFin hgoodLt prevTbls hprev patArr op hop xPt addr =
      buildPatOpChunkAuxQ M tb params jFin hgoodLt prevTbls hprev patArr op addr
        j1 qPt1 j2 qPt2 hj1_lt hj2_lt := by
  have hj1_raw : j1 = (t5StageQueries (t4B M) op xPt).1.1 := by rw [hqs]
  have hq1_raw : qPt1 = (t5StageQueries (t4B M) op xPt).1.2 := by rw [hqs]
  have hj2_raw : j2 = (t5StageQueries (t4B M) op xPt).2.1 := by rw [hqs]
  have hq2_raw : qPt2 = (t5StageQueries (t4B M) op xPt).2.2 := by rw [hqs]
  subst hj1_raw hq1_raw hj2_raw hq2_raw
  rfl

private noncomputable def buildPatOpChunk (M : ℕ) (tb : T4Asymp M)
    (params : Fin (t4J M) → T4StageParam M) (jFin : Fin (t4J M))
    (hgoodLt : ∀ s : Fin (t4J M), s.val < jFin.val → t4GoodParam M s (params s))
    (prevTbls : Array (Array (Array Bool)))
    (hprev : ∀ s (hs : s < jFin.val),
      StoredTblValid (t4LogQ M) (t4A M) (t4WT M) (t4WH M) (t4D M)
        (t5StageFun M s) (arrExtOf (t4Q_eq M) (params ⟨s,
          lt_trans hs jFin.isLt⟩).arrExt)
        ((params ⟨s, lt_trans hs jFin.isLt⟩).jBlk.val * (t4WT M + t4WH M) +
          (params ⟨s, lt_trans hs jFin.isLt⟩).tPos.val)
        (prevTbls.getD s #[]))
    (e : Fin (t4TblEntries M)) (cmn : List (Fin (t4A M)))
    (pat : Fin (2 ^ cmn.length)) (patArr : Array Bool)
    (op : T5StageOp) (hop : op = (t5Schedule (t4K M)).getD jFin.val (T5StageOp.constBool false)) :
    List Bool × Array Bool :=
  let prm := tvStagePrm M (params jFin)
  let addr := tvPatAddr M prm.arrExt e cmn pat
  let addrCast := tvPatAddrCast M tb.ha_eq prm.arrExt e cmn pat
  let xPt := (unpackFieldQuery (t4M M) (t4B M) addrCast).1
  buildPatOpChunkAux M tb params jFin hgoodLt prevTbls hprev patArr op hop xPt addr

private noncomputable def buildPatChunk (M : ℕ) (tb : T4Asymp M)
    (params : Fin (t4J M) → T4StageParam M) (jFin : Fin (t4J M))
    (hgoodLt : ∀ s : Fin (t4J M), s.val < jFin.val → t4GoodParam M s (params s))
    (prevTbls : Array (Array (Array Bool)))
    (hprev : ∀ s (hs : s < jFin.val),
      StoredTblValid (t4LogQ M) (t4A M) (t4WT M) (t4WH M) (t4D M)
        (t5StageFun M s) (arrExtOf (t4Q_eq M) (params ⟨s,
          lt_trans hs jFin.isLt⟩).arrExt)
        ((params ⟨s, lt_trans hs jFin.isLt⟩).jBlk.val * (t4WT M + t4WH M) +
          (params ⟨s, lt_trans hs jFin.isLt⟩).tPos.val)
        (prevTbls.getD s #[]))
    (e : Fin (t4TblEntries M)) (cmn : List (Fin (t4A M)))
    (pat : Fin (2 ^ cmn.length)) (patArr : Array Bool) : List Bool × Array Bool :=
  buildPatOpChunk M tb params jFin hgoodLt prevTbls hprev e cmn pat patArr
    ((t5Schedule (t4K M)).getD jFin.val (T5StageOp.constBool false)) rfl

private lemma buildPatOpChunk_length_le (M : ℕ) (tb : T4Asymp M)
    (params : Fin (t4J M) → T4StageParam M) (jFin : Fin (t4J M))
    (hgoodLt : ∀ s : Fin (t4J M), s.val < jFin.val → t4GoodParam M s (params s))
    (prevTbls : Array (Array (Array Bool)))
    (hprev : ∀ s (hs : s < jFin.val),
      StoredTblValid (t4LogQ M) (t4A M) (t4WT M) (t4WH M) (t4D M)
        (t5StageFun M s) (arrExtOf (t4Q_eq M) (params ⟨s,
          lt_trans hs jFin.isLt⟩).arrExt)
        ((params ⟨s, lt_trans hs jFin.isLt⟩).jBlk.val * (t4WT M + t4WH M) +
          (params ⟨s, lt_trans hs jFin.isLt⟩).tPos.val)
        (prevTbls.getD s #[]))
    (e : Fin (t4TblEntries M)) (cmn : List (Fin (t4A M)))
    (pat : Fin (2 ^ cmn.length)) (patArr : Array Bool)
    (op : T5StageOp) (hop : op = (t5Schedule (t4K M)).getD jFin.val (T5StageOp.constBool false)) :
    (buildPatOpChunk M tb params jFin hgoodLt prevTbls hprev e cmn pat patArr op hop).1.length ≤
      2 * (t4M M + t3CertStride (t4M M) (2 * t4B M) (t4T M) (t4D M)) := by
  dsimp only [buildPatOpChunk, buildPatOpChunkAux]
  rw [List.length_append, Nat.two_mul]
  refine Nat.add_le_add ?_ ?_
  · split_ifs
    · exact le_of_eq (buildQueryChunk_length _ _ _ _ _ _ _ _)
    · exact Nat.zero_le _
  · split_ifs
    · exact le_of_eq (buildQueryChunk_length _ _ _ _ _ _ _ _)
    · exact Nat.zero_le _

private lemma buildPatChunk_length_le (M : ℕ) (tb : T4Asymp M)
    (params : Fin (t4J M) → T4StageParam M) (jFin : Fin (t4J M))
    (hgoodLt : ∀ s : Fin (t4J M), s.val < jFin.val → t4GoodParam M s (params s))
    (prevTbls : Array (Array (Array Bool)))
    (hprev : ∀ s (hs : s < jFin.val),
      StoredTblValid (t4LogQ M) (t4A M) (t4WT M) (t4WH M) (t4D M)
        (t5StageFun M s) (arrExtOf (t4Q_eq M) (params ⟨s,
          lt_trans hs jFin.isLt⟩).arrExt)
        ((params ⟨s, lt_trans hs jFin.isLt⟩).jBlk.val * (t4WT M + t4WH M) +
          (params ⟨s, lt_trans hs jFin.isLt⟩).tPos.val)
        (prevTbls.getD s #[]))
    (e : Fin (t4TblEntries M)) (cmn : List (Fin (t4A M)))
    (pat : Fin (2 ^ cmn.length)) (patArr : Array Bool) :
    (buildPatChunk M tb params jFin hgoodLt prevTbls hprev e cmn pat patArr).1.length ≤
      2 * (t4M M + t3CertStride (t4M M) (2 * t4B M) (t4T M) (t4D M)) :=
  buildPatOpChunk_length_le M tb params jFin hgoodLt prevTbls hprev e cmn pat patArr _ rfl

private lemma buildPatOpChunkAux_spec_qs (M : ℕ) (tb : T4Asymp M)
    (params : Fin (t4J M) → T4StageParam M) (jFin : Fin (t4J M))
    (hgoodLt : ∀ s : Fin (t4J M), s.val < jFin.val → t4GoodParam M s (params s))
    (prevTbls : Array (Array (Array Bool)))
    (hprev : ∀ s (hs : s < jFin.val),
      StoredTblValid (t4LogQ M) (t4A M) (t4WT M) (t4WH M) (t4D M)
        (t5StageFun M s) (arrExtOf (t4Q_eq M) (params ⟨s,
          lt_trans hs jFin.isLt⟩).arrExt)
        ((params ⟨s, lt_trans hs jFin.isLt⟩).jBlk.val * (t4WT M + t4WH M) +
          (params ⟨s, lt_trans hs jFin.isLt⟩).tPos.val)
        (prevTbls.getD s #[]))
    (patArr : Array Bool) (op : T5StageOp)
    (hop : op = (t5Schedule (t4K M)).getD jFin.val (T5StageOp.constBool false))
    (xPt : Fin (t4B M) → ℕ) (uVal : ℕ) (addr : Fin (t4A M) → Bool)
    (hxPt_eq : (unpackFieldQuery (t4M M) (t4B M)
      (fun idx => addr ⟨idx.val, by have := tb.ha_eq; omega⟩)).1 = xPt)
    (huVal_eq : (unpackFieldQuery (t4M M) (t4B M)
      (fun idx => addr ⟨idx.val, by have := tb.ha_eq; omega⟩)).2 = uVal)
    (j1 j2 : ℕ) (qPt1 qPt2 : Fin (t4B M) → ℕ)
    (hqs : t5StageQueries (t4B M) op xPt = ((j1, qPt1), (j2, qPt2)))
    (hq1_lt : ∀ i : Fin (t4B M), qPt1 i < 2 ^ t4M M)
    (hq2_lt : ∀ i : Fin (t4B M), qPt2 i < 2 ^ t4M M)
    (hj1_lt : opUsesQ1 op = true → j1 < jFin.val)
    (hj2_lt : opUsesQ2 op = true → j2 < jFin.val)
    (wPre suf : List Bool) :
    let res := buildPatOpChunkAux M tb params jFin hgoodLt prevTbls hprev patArr op hop xPt addr
    let wf := fun idx => (wPre ++ res.1 ++ suf).getD idx false
    tvPatStepAux M tb.ha_eq wf params jFin prevTbls wPre.length patArr op xPt uVal =
      (true, wPre.length + res.1.length, res.2) := by
  have : NeZero (t4M M) := t4M_neZero M
  have : NeZero (t4LogQ M) := ⟨Nat.ne_of_gt (t4LogQ_pos M)⟩
  let w1 := if hq1 : opUsesQ1 op = true then
    have hj1 : j1 < jFin.val := hj1_lt hq1
    buildQueryChunk M tb ⟨j1, lt_trans hj1 jFin.isLt⟩ (params ⟨j1, _⟩) (hgoodLt _ hj1)
      (prevTbls.getD j1 #[]) (hprev j1 hj1) qPt1
    else []
  let w2 := if hq2 : opUsesQ2 op = true then
    have hj2 : j2 < jFin.val := hj2_lt hq2
    buildQueryChunk M tb ⟨j2, lt_trans hj2 jFin.isLt⟩ (params ⟨j2, _⟩) (hgoodLt _ hj2)
      (prevTbls.getD j2 #[]) (hprev j2 hj2) qPt2
    else []
  let wf := fun idx => (wPre ++ (w1 ++ w2) ++ suf).getD idx false
  have hres_eq : buildPatOpChunkAux M tb params jFin hgoodLt prevTbls hprev patArr op hop xPt addr =
      (w1 ++ w2, patArr.push (t5StageFun M jFin.val addr)) := by
    rw [buildPatOpChunkAux_eq_Q (hqs := hqs) (hj1_lt := hj1_lt) (hj2_lt := hj2_lt)]
    rfl
  rw [hres_eq]
  change tvPatStepAux M tb.ha_eq wf params jFin prevTbls wPre.length patArr op xPt uVal =
    (true, wPre.length + (w1 ++ w2).length, patArr.push (t5StageFun M jFin.val addr))
  have hs1 : (if opUsesQ1 op then
      if hj1 : j1 < jFin.val then
        tvCheckQuery M tb.ha_eq wf (tvStagePrm M (params ⟨j1, by omega⟩))
          (prevTbls.getD j1 #[]) wPre.length qPt1
      else (false, wPre.length, 0) else (true, wPre.length, 0)) =
      (true, wPre.length + w1.length,
        if opUsesQ1 op then (gfToFin (MvPolynomial.eval (fun i => natToGF (t4M M) (qPt1 i))
          (t5Poly (t4K M) (t4M M) j1))).val else 0) := by
    by_cases hq1 : opUsesQ1 op = true
    · have hj1 : j1 < jFin.val := hj1_lt hq1
      rw [if_pos hq1, if_pos hq1, dif_pos hj1]
      have hw1 : w1 = buildQueryChunk M tb ⟨j1, lt_trans hj1 jFin.isLt⟩
          (params ⟨j1, lt_trans hj1 jFin.isLt⟩) (hgoodLt _ hj1) (prevTbls.getD j1 #[])
          (hprev j1 hj1) qPt1 := by dsimp only [w1]; rw [dif_pos hq1]
      have hwf_eq : (fun idx => (wPre ++ buildQueryChunk M tb ⟨j1, lt_trans hj1 jFin.isLt⟩
          (params ⟨j1, lt_trans hj1 jFin.isLt⟩) (hgoodLt _ hj1) (prevTbls.getD j1 #[])
          (hprev j1 hj1) qPt1 ++ (w2 ++ suf)).getD idx false) = wf := by
        funext idx; simp only [wf, ← hw1, List.append_assoc]
      have hlen1 : (buildQueryChunk M tb ⟨j1, lt_trans hj1 jFin.isLt⟩
          (params ⟨j1, lt_trans hj1 jFin.isLt⟩) (hgoodLt _ hj1) (prevTbls.getD j1 #[])
          (hprev j1 hj1) qPt1).length = w1.length :=
        congrArg List.length hw1.symm
      have hsp := buildQueryChunk_spec M tb ⟨j1, lt_trans hj1 jFin.isLt⟩
        (params ⟨j1, lt_trans hj1 jFin.isLt⟩) (hgoodLt _ hj1) (prevTbls.getD j1 #[])
        (hprev j1 hj1) qPt1 hq1_lt wPre (w2 ++ suf)
      dsimp only at hsp
      rw [hwf_eq, hlen1] at hsp
      exact hsp
    · have hw1 : w1 = [] := by dsimp only [w1]; rw [dif_neg hq1]
      have hq1f : opUsesQ1 op = false := Bool.eq_false_iff.mpr hq1
      simp [hq1f, hw1]
  have hs2 : (if true && opUsesQ2 op then
      if hj2 : j2 < jFin.val then
        tvCheckQuery M tb.ha_eq wf (tvStagePrm M (params ⟨j2, by omega⟩))
          (prevTbls.getD j2 #[]) (wPre.length + w1.length) qPt2
      else (false, wPre.length + w1.length, 0) else (true, wPre.length + w1.length, 0)) =
      (true, wPre.length + (w1 ++ w2).length,
        if opUsesQ2 op then (gfToFin (MvPolynomial.eval (fun i => natToGF (t4M M) (qPt2 i))
          (t5Poly (t4K M) (t4M M) j2))).val else 0) := by
    rw [Bool.true_and]
    by_cases hq2 : opUsesQ2 op = true
    · have hj2 : j2 < jFin.val := hj2_lt hq2
      rw [if_pos hq2, if_pos hq2, dif_pos hj2]
      have hw2 : w2 = buildQueryChunk M tb ⟨j2, lt_trans hj2 jFin.isLt⟩
          (params ⟨j2, lt_trans hj2 jFin.isLt⟩) (hgoodLt _ hj2) (prevTbls.getD j2 #[])
          (hprev j2 hj2) qPt2 := by dsimp only [w2]; rw [dif_pos hq2]
      have hwf_eq : (fun idx => ((wPre ++ w1) ++ buildQueryChunk M tb
          ⟨j2, lt_trans hj2 jFin.isLt⟩ (params ⟨j2, lt_trans hj2 jFin.isLt⟩)
          (hgoodLt _ hj2) (prevTbls.getD j2 #[]) (hprev j2 hj2) qPt2 ++ suf).getD idx
          false) = wf := by
        funext idx; simp only [wf, ← hw2, List.append_assoc]
      have hlen2 : (buildQueryChunk M tb ⟨j2, lt_trans hj2 jFin.isLt⟩
          (params ⟨j2, lt_trans hj2 jFin.isLt⟩) (hgoodLt _ hj2) (prevTbls.getD j2 #[])
          (hprev j2 hj2) qPt2).length = w2.length :=
        congrArg List.length hw2.symm
      have hsp := buildQueryChunk_spec M tb ⟨j2, lt_trans hj2 jFin.isLt⟩
        (params ⟨j2, lt_trans hj2 jFin.isLt⟩) (hgoodLt _ hj2) (prevTbls.getD j2 #[])
        (hprev j2 hj2) qPt2 hq2_lt (wPre ++ w1) suf
      dsimp only at hsp
      rw [hwf_eq, hlen2, List.length_append] at hsp
      rw [hsp, List.length_append, Nat.add_assoc]
    · have hw2 : w2 = [] := by dsimp only [w2]; rw [dif_neg hq2]
      have hq2f : opUsesQ2 op = false := Bool.eq_false_iff.mpr hq2
      simp [hq2f, hw2]
  rw [tvPatStepAux_eq_Q (hqs := hqs), tvPatStepAuxQ_of_eq M tb.ha_eq wf params jFin prevTbls
    wPre.length patArr op xPt uVal j1 qPt1 j2 qPt2 hs1 hs2]
  refine congrArg (fun b => (true, wPre.length + (w1 ++ w2).length, patArr.push b)) ?_
  rw [t5StageFun_pos_op M jFin.val jFin.isLt addr, ← hop]
  dsimp only [t5StageFunOp, Fin.cast]
  rw [hxPt_eq, huVal_eq, hqs]

private lemma buildPatOpChunkAux_spec (M : ℕ) (tb : T4Asymp M)
    (params : Fin (t4J M) → T4StageParam M) (jFin : Fin (t4J M))
    (hgoodLt : ∀ s : Fin (t4J M), s.val < jFin.val → t4GoodParam M s (params s))
    (prevTbls : Array (Array (Array Bool)))
    (hprev : ∀ s (hs : s < jFin.val),
      StoredTblValid (t4LogQ M) (t4A M) (t4WT M) (t4WH M) (t4D M)
        (t5StageFun M s) (arrExtOf (t4Q_eq M) (params ⟨s,
          lt_trans hs jFin.isLt⟩).arrExt)
        ((params ⟨s, lt_trans hs jFin.isLt⟩).jBlk.val * (t4WT M + t4WH M) +
          (params ⟨s, lt_trans hs jFin.isLt⟩).tPos.val)
        (prevTbls.getD s #[]))
    (patArr : Array Bool) (op : T5StageOp)
    (hop : op = (t5Schedule (t4K M)).getD jFin.val (T5StageOp.constBool false))
    (xPt : Fin (t4B M) → ℕ) (uVal : ℕ) (addr : Fin (t4A M) → Bool)
    (hxPt_lt : ∀ i : Fin (t4B M), xPt i < 2 ^ t4M M)
    (hxPt_eq : (unpackFieldQuery (t4M M) (t4B M)
      (fun idx => addr ⟨idx.val, by have := tb.ha_eq; omega⟩)).1 = xPt)
    (huVal_eq : (unpackFieldQuery (t4M M) (t4B M)
      (fun idx => addr ⟨idx.val, by have := tb.ha_eq; omega⟩)).2 = uVal)
    (wPre suf : List Bool) :
    let res := buildPatOpChunkAux M tb params jFin hgoodLt prevTbls hprev patArr op hop xPt addr
    let wf := fun idx => (wPre ++ res.1 ++ suf).getD idx false
    tvPatStepAux M tb.ha_eq wf params jFin prevTbls wPre.length patArr op xPt uVal =
      (true, wPre.length + res.1.length, res.2) := by
  have : NeZero (t4M M) := t4M_neZero M
  have hqs_lt := t5StageQueries_lt op xPt hxPt_lt
  have hq_lt := op_queries_lt M jFin.val jFin.isLt xPt op hop
  exact buildPatOpChunkAux_spec_qs M tb params jFin hgoodLt prevTbls hprev patArr op hop
    xPt uVal addr hxPt_eq huVal_eq _ _ _ _ rfl hqs_lt.1 hqs_lt.2 hq_lt.1 hq_lt.2 wPre suf

private lemma buildPatOpChunk_spec (M : ℕ) (tb : T4Asymp M)
    (params : Fin (t4J M) → T4StageParam M) (jFin : Fin (t4J M))
    (hgoodLt : ∀ s : Fin (t4J M), s.val < jFin.val → t4GoodParam M s (params s))
    (prevTbls : Array (Array (Array Bool)))
    (hprev : ∀ s (hs : s < jFin.val),
      StoredTblValid (t4LogQ M) (t4A M) (t4WT M) (t4WH M) (t4D M)
        (t5StageFun M s) (arrExtOf (t4Q_eq M) (params ⟨s,
          lt_trans hs jFin.isLt⟩).arrExt)
        ((params ⟨s, lt_trans hs jFin.isLt⟩).jBlk.val * (t4WT M + t4WH M) +
          (params ⟨s, lt_trans hs jFin.isLt⟩).tPos.val)
        (prevTbls.getD s #[]))
    (e : Fin (t4TblEntries M)) (cmn : List (Fin (t4A M)))
    (pat : Fin (2 ^ cmn.length)) (patArr : Array Bool)
    (op : T5StageOp) (hop : op = (t5Schedule (t4K M)).getD jFin.val (T5StageOp.constBool false))
    (wPre suf : List Bool) :
    let res := buildPatOpChunk M tb params jFin hgoodLt prevTbls hprev e cmn pat patArr op hop
    let wf := fun idx => (wPre ++ res.1 ++ suf).getD idx false
    tvPatStep M tb.ha_eq (tvStagePrm M (params jFin)) wf params jFin prevTbls e cmn
      (true, wPre.length, patArr) pat = (true, wPre.length + res.1.length, res.2) := by
  have : NeZero (t4M M) := t4M_neZero M
  have : NeZero (t4LogQ M) := ⟨Nat.ne_of_gt (t4LogQ_pos M)⟩
  dsimp only [buildPatOpChunk, tvPatStep]
  rw [if_neg (by decide), ← hop]
  let prm := tvStagePrm M (params jFin)
  let addr := tvPatAddr M prm.arrExt e cmn pat
  let addrCast := tvPatAddrCast M tb.ha_eq prm.arrExt e cmn pat
  let xPt := (unpackFieldQuery (t4M M) (t4B M) addrCast).1
  have hunpack := unpackFieldQuery_eq (t4M M) (t4B M) addrCast
  have hxPt_lt : ∀ i : Fin (t4B M), xPt i < 2 ^ t4M M := fun i => by
    rw [show xPt i = _ from congrFun (congrArg Prod.fst hunpack) i]
    exact bitsToNatLSB_lt _ _
  exact buildPatOpChunkAux_spec M tb params jFin hgoodLt prevTbls hprev patArr op hop xPt _ addr
    hxPt_lt rfl rfl wPre suf

private lemma buildPatChunk_spec (M : ℕ) (tb : T4Asymp M)
    (params : Fin (t4J M) → T4StageParam M) (jFin : Fin (t4J M))
    (hgoodLt : ∀ s : Fin (t4J M), s.val < jFin.val → t4GoodParam M s (params s))
    (prevTbls : Array (Array (Array Bool)))
    (hprev : ∀ s (hs : s < jFin.val),
      StoredTblValid (t4LogQ M) (t4A M) (t4WT M) (t4WH M) (t4D M)
        (t5StageFun M s) (arrExtOf (t4Q_eq M) (params ⟨s,
          lt_trans hs jFin.isLt⟩).arrExt)
        ((params ⟨s, lt_trans hs jFin.isLt⟩).jBlk.val * (t4WT M + t4WH M) +
          (params ⟨s, lt_trans hs jFin.isLt⟩).tPos.val)
        (prevTbls.getD s #[]))
    (e : Fin (t4TblEntries M)) (cmn : List (Fin (t4A M)))
    (pat : Fin (2 ^ cmn.length)) (patArr : Array Bool) (wPre suf : List Bool) :
    let res := buildPatChunk M tb params jFin hgoodLt prevTbls hprev e cmn pat patArr
    let wf := fun idx => (wPre ++ res.1 ++ suf).getD idx false
    tvPatStep M tb.ha_eq (tvStagePrm M (params jFin)) wf params jFin prevTbls e cmn
      (true, wPre.length, patArr) pat = (true, wPre.length + res.1.length, res.2) :=
  buildPatOpChunk_spec M tb params jFin hgoodLt prevTbls hprev e cmn pat patArr _ rfl wPre suf

private noncomputable def buildEntryChunk (M : ℕ) (tb : T4Asymp M)
    (params : Fin (t4J M) → T4StageParam M) (jFin : Fin (t4J M))
    (hgoodLt : ∀ s : Fin (t4J M), s.val < jFin.val → t4GoodParam M s (params s))
    (prevTbls : Array (Array (Array Bool)))
    (hprev : ∀ s (hs : s < jFin.val),
      StoredTblValid (t4LogQ M) (t4A M) (t4WT M) (t4WH M) (t4D M)
        (t5StageFun M s) (arrExtOf (t4Q_eq M) (params ⟨s,
          lt_trans hs jFin.isLt⟩).arrExt)
        ((params ⟨s, lt_trans hs jFin.isLt⟩).jBlk.val * (t4WT M + t4WH M) +
          (params ⟨s, lt_trans hs jFin.isLt⟩).tPos.val)
        (prevTbls.getD s #[]))
    (e : Fin (t4TblEntries M)) (curTbl : Array (Array Bool)) :
    List Bool × Array (Array Bool) :=
  let prm := tvStagePrm M (params jFin)
  let targetPoly := prm.jBlk * (t4WT M + t4WH M) + prm.tPos
  let cmn := findCommonRows (findIrredF2 (t4LogQ M)) (t4LogQ M) (t4A M) e.val targetPoly
  let rPat := buildFinRangeFold (buildPatChunk M tb params jFin hgoodLt prevTbls hprev e cmn)
    (2 ^ cmn.length) le_rfl (Array.mkEmpty (2 ^ cmn.length))
  (rPat.1, curTbl.push rPat.2)

private lemma buildEntryChunk_cmn_le_30 (M : ℕ) (tb : T4Asymp M) (p : T4StageParam M)
    (e : Fin (t4TblEntries M)) :
    (findCommonRows (findIrredF2 (t4LogQ M)) (t4LogQ M) (t4A M) e.val
      (p.jBlk.val * (t4WT M + t4WH M) + p.tPos.val)).length ≤ 30 := by
  have : NeZero (t4LogQ M) := ⟨Nat.ne_of_gt (t4LogQ_pos M)⟩
  have haQ : t4A M ≤ 2 ^ t4LogQ M := by have := tb.ha_Q; exact le_trans (by omega) this
  have hQ31 : t4TblEntries M < (2 ^ t4LogQ M) ^ 31 := by
    have := tb.htbl_Q31; exact lt_of_lt_of_le (by omega) this
  have htp_lt : p.jBlk.val * (t4WT M + t4WH M) + p.tPos.val < t4TblEntries M := by
    have hjb := p.jBlk.isLt
    have htp := p.tPos.isLt
    calc p.jBlk.val * (t4WT M + t4WH M) + p.tPos.val
        < p.jBlk.val * (t4WT M + t4WH M) + (t4WT M + t4WH M) := Nat.add_lt_add_left htp _
      _ = (p.jBlk.val + 1) * (t4WT M + t4WH M) := by ring
      _ ≤ (t4D M + 1) * (t4WT M + t4WH M) := Nat.mul_le_mul_right _ hjb
  exact findCommonRows_length_le_30 haQ (lt_trans e.isLt hQ31) (lt_trans htp_lt hQ31)

private lemma buildEntryChunk_length_le (M : ℕ) (tb : T4Asymp M)
    (params : Fin (t4J M) → T4StageParam M) (jFin : Fin (t4J M))
    (hgoodLt : ∀ s : Fin (t4J M), s.val < jFin.val → t4GoodParam M s (params s))
    (prevTbls : Array (Array (Array Bool)))
    (hprev : ∀ s (hs : s < jFin.val),
      StoredTblValid (t4LogQ M) (t4A M) (t4WT M) (t4WH M) (t4D M)
        (t5StageFun M s) (arrExtOf (t4Q_eq M) (params ⟨s,
          lt_trans hs jFin.isLt⟩).arrExt)
        ((params ⟨s, lt_trans hs jFin.isLt⟩).jBlk.val * (t4WT M + t4WH M) +
          (params ⟨s, lt_trans hs jFin.isLt⟩).tPos.val)
        (prevTbls.getD s #[]))
    (e : Fin (t4TblEntries M)) (curTbl : Array (Array Bool)) :
    (buildEntryChunk M tb params jFin hgoodLt prevTbls hprev e curTbl).1.length ≤
      2 ^ 31 * (t4M M + t3CertStride (t4M M) (2 * t4B M) (t4T M) (t4D M)) := by
  dsimp only [buildEntryChunk]
  set cmn := findCommonRows (findIrredF2 (t4LogQ M)) (t4LogQ M) (t4A M) e.val
    ((tvStagePrm M (params jFin)).jBlk * (t4WT M + t4WH M) + (tvStagePrm M (params jFin)).tPos)
  have h1 := buildFinRangeFold_length_le
    (buildPatChunk M tb params jFin hgoodLt prevTbls hprev e cmn)
    (2 * (t4M M + t3CertStride (t4M M) (2 * t4B M) (t4T M) (t4D M)))
    (fun pat patArr => buildPatChunk_length_le M tb params jFin hgoodLt prevTbls hprev e cmn pat
      patArr)
    (2 ^ cmn.length) le_rfl (Array.mkEmpty (2 ^ cmn.length))
  have h30 : cmn.length ≤ 30 := buildEntryChunk_cmn_le_30 M tb (params jFin) e
  have hpow : 2 ^ cmn.length ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) h30
  calc _ ≤ 2 ^ cmn.length * (2 * (t4M M + t3CertStride (t4M M) (2 * t4B M) (t4T M) (t4D M))) := h1
    _ ≤ 2 ^ 30 * (2 * (t4M M + t3CertStride (t4M M) (2 * t4B M) (t4T M) (t4D M))) :=
        Nat.mul_le_mul_right _ hpow
    _ = 2 ^ 31 * (t4M M + t3CertStride (t4M M) (2 * t4B M) (t4T M) (t4D M)) := by ring

private lemma buildEntryChunk_spec (M : ℕ) (tb : T4Asymp M)
    (params : Fin (t4J M) → T4StageParam M) (jFin : Fin (t4J M))
    (hgoodLt : ∀ s : Fin (t4J M), s.val < jFin.val → t4GoodParam M s (params s))
    (prevTbls : Array (Array (Array Bool)))
    (hprev : ∀ s (hs : s < jFin.val),
      StoredTblValid (t4LogQ M) (t4A M) (t4WT M) (t4WH M) (t4D M)
        (t5StageFun M s) (arrExtOf (t4Q_eq M) (params ⟨s,
          lt_trans hs jFin.isLt⟩).arrExt)
        ((params ⟨s, lt_trans hs jFin.isLt⟩).jBlk.val * (t4WT M + t4WH M) +
          (params ⟨s, lt_trans hs jFin.isLt⟩).tPos.val)
        (prevTbls.getD s #[]))
    (e : Fin (t4TblEntries M)) (curTbl : Array (Array Bool)) (wPre suf : List Bool) :
    let res := buildEntryChunk M tb params jFin hgoodLt prevTbls hprev e curTbl
    let wf := fun idx => (wPre ++ res.1 ++ suf).getD idx false
    (∀ yQuery : Fin (t4A M) → Bool,
      let targetPoly := (params jFin).jBlk.val * (t4WT M + t4WH M) + (params jFin).tPos.val
      e.val ≠ targetPoly →
      let cmn := findCommonRows (findIrredF2 (t4LogQ M)) (t4LogQ M) (t4A M) e.val targetPoly
      let pat := commonRowsPattern cmn yQuery
      (res.2.getD curTbl.size #[]).getD pat false =
        t5StageFun M jFin.val (ModelTransfer.evalPolyAddr
          (fun r => natToGF (t4LogQ M) r.val)
          (ModelTransfer.substPolyAddr (fun r => natToGF (t4LogQ M) r.val)
            (arrExtOf (t4Q_eq M) (params jFin).arrExt)
            (deg30Poly (t4LogQ M) targetPoly) yQuery)
          (deg30Poly (t4LogQ M) e.val))) ∧
    tvEntryStep M tb.ha_eq wf params jFin prevTbls (true, wPre.length, curTbl) e =
      (true, wPre.length + res.1.length, res.2) := by
  have : NeZero (t4LogQ M) := ⟨Nat.ne_of_gt (t4LogQ_pos M)⟩
  dsimp only [buildEntryChunk, tvEntryStep]
  set prm := tvStagePrm M (params jFin)
  set targetPoly := prm.jBlk * (t4WT M + t4WH M) + prm.tPos
  set cmn := findCommonRows (findIrredF2 (t4LogQ M)) (t4LogQ M) (t4A M) e.val targetPoly
  have hcmn : ¬ cmn.length > 30 := by
    have h30 : cmn.length ≤ 30 := buildEntryChunk_cmn_le_30 M tb (params jFin) e
    omega
  let InvPat : ℕ → Array Bool → Prop := fun kp patArr =>
    patArr.size = kp ∧
    ∀ q (hq : q < kp),
      patArr.getD q false =
        let arrPat : Fin (t4A M) → Fin (t4Q M) → Bool := fun r col =>
          match cmn.idxOf? r with
          | none => prm.arrExt r col
          | some idx =>
            if col.val = evalDeg30Addr (findIrredF2 (t4LogQ M)) (t4LogQ M) e.val r.val then
              q.testBit idx
            else prm.arrExt r col
        t5StageFun M jFin.val (evalT2SampleAddr (findIrredF2 (t4LogQ M)) (t4LogQ M) e.val arrPat)
  have hpat := buildFinRangeFold_spec
    (fun wf => tvPatStep M tb.ha_eq prm wf params jFin prevTbls e cmn)
    (buildPatChunk M tb params jFin hgoodLt prevTbls hprev e cmn)
    InvPat (fun pat patArr ⟨hszP, hinvP⟩ => by
      refine ⟨⟨by dsimp only [buildPatChunk, buildPatOpChunk, buildPatOpChunkAux];
                  rw [Array.size_push, hszP],
          fun q hq => ?_⟩,
        fun wP s => buildPatChunk_spec M tb params jFin hgoodLt prevTbls hprev e cmn pat patArr
          wP s⟩
      dsimp only [buildPatChunk, buildPatOpChunk, buildPatOpChunkAux]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_push, hszP]
      by_cases hqp : q = pat.val
      · subst hqp; rw [if_pos rfl, Option.getD_some]; rfl
      · rw [if_neg hqp, ← Array.getD_eq_getD_getElem?]; exact hinvP q (by omega))
    (2 ^ cmn.length) le_rfl (Array.mkEmpty (2 ^ cmn.length))
    ⟨by simp, fun q hq => absurd hq (by omega)⟩ wPre suf
  dsimp only at hpat
  have htake : (List.finRange (2 ^ cmn.length)).take (2 ^ cmn.length) =
      List.finRange (2 ^ cmn.length) := List.take_of_length_le (by simp)
  rw [htake] at hpat
  refine ⟨fun yQuery hne => ?_, ?_⟩
  · have hpush_get : ∀ {α : Type} (arr : Array α) (v d : α),
        (arr.push v).getD arr.size d = v := fun arr v d => by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_push, if_pos rfl, Option.getD_some]
    rw [hpush_get]
    have hlt := commonRowsPattern_lt cmn yQuery
    have hq := hpat.1.2 (commonRowsPattern cmn yQuery) hlt
    dsimp only [cmn, targetPoly, prm, tvStagePrm] at hq ⊢
    rw [hq, tv_evalT2SampleAddr_pat (t4Q_eq M) (params jFin).arrExt
      ((params jFin).jBlk.val * (t4WT M + t4WH M) + (params jFin).tPos.val) e.val hne yQuery]
  · rw [if_neg (by decide), if_neg hcmn]
    rw [hpat.2]

private noncomputable def buildStageChunk (M : ℕ) (tb : T4Asymp M)
    (params : Fin (t4J M) → T4StageParam M) (jFin : Fin (t4J M))
    (hgoodLt : ∀ s : Fin (t4J M), s.val < jFin.val → t4GoodParam M s (params s))
    (prevTbls : Array (Array (Array Bool)))
    (hprev : ∀ s (hs : s < jFin.val),
      StoredTblValid (t4LogQ M) (t4A M) (t4WT M) (t4WH M) (t4D M)
        (t5StageFun M s) (arrExtOf (t4Q_eq M) (params ⟨s,
          lt_trans hs jFin.isLt⟩).arrExt)
        ((params ⟨s, lt_trans hs jFin.isLt⟩).jBlk.val * (t4WT M + t4WH M) +
          (params ⟨s, lt_trans hs jFin.isLt⟩).tPos.val)
        (prevTbls.getD s #[])) :
    List Bool × Array (Array Bool) :=
  buildFinRangeFold (buildEntryChunk M tb params jFin hgoodLt prevTbls hprev)
    (t4TblEntries M) le_rfl (Array.mkEmpty (t4TblEntries M))

private lemma buildStageChunk_length_le (M : ℕ) (tb : T4Asymp M)
    (params : Fin (t4J M) → T4StageParam M) (jFin : Fin (t4J M))
    (hgoodLt : ∀ s : Fin (t4J M), s.val < jFin.val → t4GoodParam M s (params s))
    (prevTbls : Array (Array (Array Bool)))
    (hprev : ∀ s (hs : s < jFin.val),
      StoredTblValid (t4LogQ M) (t4A M) (t4WT M) (t4WH M) (t4D M)
        (t5StageFun M s) (arrExtOf (t4Q_eq M) (params ⟨s,
          lt_trans hs jFin.isLt⟩).arrExt)
        ((params ⟨s, lt_trans hs jFin.isLt⟩).jBlk.val * (t4WT M + t4WH M) +
          (params ⟨s, lt_trans hs jFin.isLt⟩).tPos.val)
        (prevTbls.getD s #[])) :
    (buildStageChunk M tb params jFin hgoodLt prevTbls hprev).1.length ≤
      t4TblEntries M * 2 ^ 31 * (t4M M + t3CertStride (t4M M) (2 * t4B M) (t4T M) (t4D M)) := by
  dsimp only [buildStageChunk]
  rw [Nat.mul_assoc]
  exact buildFinRangeFold_length_le
    (buildEntryChunk M tb params jFin hgoodLt prevTbls hprev) _
    (fun e curTbl => buildEntryChunk_length_le M tb params jFin hgoodLt prevTbls hprev e curTbl)
    (t4TblEntries M) le_rfl (Array.mkEmpty (t4TblEntries M))

private lemma buildStageChunk_spec (M : ℕ) (tb : T4Asymp M)
    (params : Fin (t4J M) → T4StageParam M) (jFin : Fin (t4J M))
    (hgoodLt : ∀ s : Fin (t4J M), s.val < jFin.val → t4GoodParam M s (params s))
    (prevTbls : Array (Array (Array Bool)))
    (hprev : ∀ s (hs : s < jFin.val),
      StoredTblValid (t4LogQ M) (t4A M) (t4WT M) (t4WH M) (t4D M)
        (t5StageFun M s) (arrExtOf (t4Q_eq M) (params ⟨s,
          lt_trans hs jFin.isLt⟩).arrExt)
        ((params ⟨s, lt_trans hs jFin.isLt⟩).jBlk.val * (t4WT M + t4WH M) +
          (params ⟨s, lt_trans hs jFin.isLt⟩).tPos.val)
        (prevTbls.getD s #[]))
    (wPre suf : List Bool) :
    let res := buildStageChunk M tb params jFin hgoodLt prevTbls hprev
    let wf := fun idx => (wPre ++ res.1 ++ suf).getD idx false
    StoredTblValid (t4LogQ M) (t4A M) (t4WT M) (t4WH M) (t4D M)
      (t5StageFun M jFin.val) (arrExtOf (t4Q_eq M) (params jFin).arrExt)
      ((params jFin).jBlk.val * (t4WT M + t4WH M) + (params jFin).tPos.val) res.2 ∧
    tvStageStep M tb.ha_eq wf params tb.hJ_pos (true, wPre.length, prevTbls) jFin.val =
      (true, wPre.length + res.1.length, prevTbls.push res.2) := by
  have : NeZero (t4LogQ M) := ⟨Nat.ne_of_gt (t4LogQ_pos M)⟩
  dsimp only [buildStageChunk, tvStageStep]
  let InvEnt : ℕ → Array (Array Bool) → Prop := fun ke curTbl =>
    curTbl.size = ke ∧
    ∀ eIdx (he : eIdx < ke),
      let targetPoly := (params jFin).jBlk.val * (t4WT M + t4WH M) + (params jFin).tPos.val
      eIdx ≠ targetPoly →
      ∀ yQuery : Fin (t4A M) → Bool,
        let cmn := findCommonRows (findIrredF2 (t4LogQ M)) (t4LogQ M) (t4A M) eIdx targetPoly
        let pat := commonRowsPattern cmn yQuery
        (curTbl.getD eIdx #[]).getD pat false =
          t5StageFun M jFin.val (ModelTransfer.evalPolyAddr
            (fun r => natToGF (t4LogQ M) r.val)
            (ModelTransfer.substPolyAddr (fun r => natToGF (t4LogQ M) r.val)
              (arrExtOf (t4Q_eq M) (params jFin).arrExt)
              (deg30Poly (t4LogQ M) targetPoly) yQuery)
            (deg30Poly (t4LogQ M) eIdx))
  have hent := buildFinRangeFold_spec
    (fun wf => tvEntryStep M tb.ha_eq wf params jFin prevTbls)
    (buildEntryChunk M tb params jFin hgoodLt prevTbls hprev)
    InvEnt (fun e curTbl ⟨hszE, hinvE⟩ => by
      refine ⟨⟨by dsimp only [buildEntryChunk]; rw [Array.size_push, hszE],
          fun eIdx heIdx hne yQuery => ?_⟩,
        fun wP s => (buildEntryChunk_spec M tb params jFin hgoodLt prevTbls hprev e curTbl wP s).2⟩
      have hsp := (buildEntryChunk_spec M tb params jFin hgoodLt prevTbls hprev e curTbl [] []).1
      by_cases hee : eIdx = e.val
      · subst hee
        have hget : (buildEntryChunk M tb params jFin hgoodLt prevTbls hprev e curTbl).2.getD
              e.val #[] =
            (buildEntryChunk M tb params jFin hgoodLt prevTbls hprev e curTbl).2.getD
              curTbl.size #[] := by rw [hszE]
        rw [hget]
        exact hsp yQuery hne
      · rw [show (buildEntryChunk M tb params jFin hgoodLt prevTbls hprev e curTbl).2.getD
              eIdx #[] = curTbl.getD eIdx #[] by
            dsimp only [buildEntryChunk]
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_push, hszE, if_neg hee,
              ← Array.getD_eq_getD_getElem?]]
        exact hinvE eIdx (by omega) hne yQuery)
    (t4TblEntries M) le_rfl (Array.mkEmpty (t4TblEntries M))
    ⟨by simp, fun e he => absurd he (by omega)⟩ wPre suf
  dsimp only at hent
  have htake : (List.finRange (t4TblEntries M)).take (t4TblEntries M) =
      List.finRange (t4TblEntries M) := List.take_of_length_le (by simp)
  rw [htake] at hent
  refine ⟨fun eIdx he => hent.1.2 eIdx he, ?_⟩
  have hjlt := jFin.isLt
  have hmin : (⟨min jFin.val (t4J M - 1), by omega⟩ : Fin (t4J M)) = jFin :=
    Fin.ext (by dsimp only; omega)
  rw [if_neg (by decide), hmin, hent.2]

private noncomputable def buildAuditWitness (M : ℕ) (tb : T4Asymp M)
    (params : Fin (t4J M) → T4StageParam M) (stopStage : ℕ) (hstop : stopStage < t4J M)
    (hgood : ∀ s : Fin (t4J M), s.val ≤ stopStage → t4GoodParam M s (params s)) :
    ∀ (k : ℕ) (_hk : k ≤ stopStage + 1),
      { p : List Bool × Array (Array (Array Bool)) //
        p.1.length ≤ k * t4TblEntries M * 2 ^ 31 *
          (t4M M + t3CertStride (t4M M) (2 * t4B M) (t4T M) (t4D M)) ∧
        p.2.size = k ∧
        (∀ s (hs : s < k),
          StoredTblValid (t4LogQ M) (t4A M) (t4WT M) (t4WH M) (t4D M)
            (t5StageFun M s) (arrExtOf (t4Q_eq M)
              (params ⟨s, lt_of_lt_of_le hs (by omega)⟩).arrExt)
            ((params ⟨s, lt_of_lt_of_le hs (by omega)⟩).jBlk.val * (t4WT M + t4WH M) +
              (params ⟨s, lt_of_lt_of_le hs (by omega)⟩).tPos.val)
            (p.2.getD s #[])) ∧
        ∀ suf : List Bool,
          ((List.finRange (stopStage + 1)).take k).foldl
            (fun st j => tvStageStep M tb.ha_eq
              (fun idx => (p.1 ++ suf).getD idx false) params tb.hJ_pos st j.val)
            (true, 0, Array.mkEmpty (stopStage + 1)) =
            (true, p.1.length, p.2) }
  | 0, _ => ⟨([], Array.mkEmpty (stopStage + 1)), by simp, by simp,
      fun _ hs => absurd hs (by omega), fun _ => by simp⟩
  | k' + 1, hk =>
    have hk_le : k' ≤ stopStage := Nat.le_of_lt_succ hk
    let prev := buildAuditWitness M tb params stopStage hstop hgood k' (Nat.le_of_lt hk)
    let jFin : Fin (t4J M) := ⟨k', lt_of_le_of_lt hk_le hstop⟩
    let hgoodLt : ∀ s : Fin (t4J M), s.val < jFin.val → t4GoodParam M s (params s) :=
      fun s hs => hgood s (by dsimp only [jFin] at hs; omega)
    let hprev : ∀ s (hs : s < jFin.val),
        StoredTblValid (t4LogQ M) (t4A M) (t4WT M) (t4WH M) (t4D M)
          (t5StageFun M s) (arrExtOf (t4Q_eq M)
            (params ⟨s, lt_trans hs jFin.isLt⟩).arrExt)
          ((params ⟨s, lt_trans hs jFin.isLt⟩).jBlk.val * (t4WT M + t4WH M) +
            (params ⟨s, lt_trans hs jFin.isLt⟩).tPos.val)
          (prev.1.2.getD s #[]) := fun s hs => prev.2.2.2.1 s hs
    let stage := buildStageChunk M tb params jFin hgoodLt prev.1.2 hprev
    ⟨(prev.1.1 ++ stage.1, prev.1.2.push stage.2), by
      refine ⟨?_, ?_, fun s hs => ?_, fun suf => ?_⟩
      · rw [List.length_append]
        have h1 := prev.2.1
        have h2 := buildStageChunk_length_le M tb params jFin hgoodLt prev.1.2 hprev
        calc prev.1.1.length + stage.1.length
            ≤ k' * t4TblEntries M * 2 ^ 31 *
                (t4M M + t3CertStride (t4M M) (2 * t4B M) (t4T M) (t4D M)) +
              t4TblEntries M * 2 ^ 31 *
                (t4M M + t3CertStride (t4M M) (2 * t4B M) (t4T M) (t4D M)) :=
                Nat.add_le_add h1 h2
          _ = (k' + 1) * t4TblEntries M * 2 ^ 31 *
                (t4M M + t3CertStride (t4M M) (2 * t4B M) (t4T M) (t4D M)) := by ring
      · rw [Array.size_push, prev.2.2.1]
      · rw [Array.getD_eq_getD_getElem?, Array.getElem?_push, prev.2.2.1]
        by_cases hsk : s = k'
        · rw [if_pos hsk, Option.getD_some]
          have heq : (⟨s, lt_of_lt_of_le hs (Nat.le_trans hk (by omega))⟩ : Fin (t4J M)) = jFin :=
            Fin.ext (by dsimp only [jFin]; exact hsk)
          have hsp := (buildStageChunk_spec M tb params jFin hgoodLt prev.1.2 hprev [] []).1
          have hres : StoredTblValid (t4LogQ M) (t4A M) (t4WT M) (t4WH M) (t4D M)
              (t5StageFun M s) (arrExtOf (t4Q_eq M)
                (params ⟨s, lt_of_lt_of_le hs (Nat.le_trans hk (by omega))⟩).arrExt)
              ((params ⟨s, lt_of_lt_of_le hs (Nat.le_trans hk (by omega))⟩).jBlk.val *
                  (t4WT M + t4WH M) +
                (params ⟨s, lt_of_lt_of_le hs (Nat.le_trans hk (by omega))⟩).tPos.val)
              stage.2 := by
            rw [heq, hsk]
            exact hsp
          exact hres
        · rw [if_neg hsk, ← Array.getD_eq_getD_getElem?]
          exact prev.2.2.2.1 s (by omega)
      · have hsplit : (List.finRange (stopStage + 1)).take (k' + 1) =
            (List.finRange (stopStage + 1)).take k' ++ [⟨k', hk⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp only [List.length_finRange]; exact hk)]
          simp
        have hassoc : (fun idx => ((prev.1.1 ++ stage.1) ++ suf).getD idx false) =
            fun idx => (prev.1.1 ++ (stage.1 ++ suf)).getD idx false := by
          ext idx; simp [List.append_assoc]
        rw [hsplit, List.foldl_append, List.foldl_cons, List.foldl_nil, hassoc,
          prev.2.2.2.2 (stage.1 ++ suf)]
        have hsp := (buildStageChunk_spec M tb params jFin hgoodLt prev.1.2 hprev
          prev.1.1 suf).2
        dsimp only [stage] at hassoc ⊢
        rw [hassoc] at hsp
        rw [hsp, List.length_append]⟩
termination_by k _ => k

private lemma extractJobStream_length_le (w k : ℕ) (outBits : ℕ → Bool) (totBits : ℕ) :
    ∀ (remFuel pos : ℕ),
      (extractJobStream w k outBits totBits pos remFuel).length ≤ totBits - pos := by
  intro remFuel
  induction remFuel with
  | zero => intro pos; simp [extractJobStream]
  | succ rem' ih =>
    intro pos
    unfold extractJobStream
    dsimp only
    split_ifs with h1 h2
    · rw [List.length_cons]
      have hsub := ih (pos + 1 + w + readBigEndian w outBits (pos + 1))
      omega
    · simp
    · simp

private lemma extractDiagJobs_length_le (M : ℕ) (pay : Fin (M / 2) → Bool) :
    (extractDiagJobs M pay).length ≤ M := by
  unfold extractDiagJobs
  by_cases h1 : 64 ≤ M / 2 ∧ 4 * (64 * Nat.clog 2 (M / 2 + 2)) ≤ M / 2
  · rw [if_pos h1]
    set w := 64 * Nat.clog 2 (M / 2 + 2)
    set R := readFinBE pay w 0
    set A := readFinBE pay w w
    set u := readFinBE pay w (2 * w)
    set i := readFinBE pay w (3 * w)
    by_cases h2 : (isPow2Bool R && isPow2Bool A && isPow2Bool u &&
        decide (R ≤ M / 2 ∧ A ≤ M / 2 ∧ u ≤ M / 2 ∧ 16 ≤ u ∧ A ≤ u / 16 ∧ i < R)) = true
    · rw [if_pos h2]
      set L := Nat.clog 2 R + Nat.clog 2 u
      set numLayers := Compression.bitonicLayerCount L
      set rowWords := 31 + 5 * numLayers
      set hdrBits := (4 + A) * w
      set traceBits := 4 * L * u * rowWords * w
      by_cases h3 : 1 ≤ L ∧ (bitonicSchedule L).length = numLayers ∧ hdrBits + traceBits ≤ M / 2
      · rw [if_pos h3]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        exact le_trans (extractJobStream_length_le _ _ _ _ _ _) (by have := h2.2.2.2.1; omega)
      · rw [if_neg h3]; simp
    · rw [if_neg h2]; simp
  · rw [if_neg h1]; simp

private lemma checkJobStreamWith_congr_of_mem
    (q1 q2 : (k : ℕ) → (Fin k → Bool) → Bool)
    (w k : ℕ) (outBits : ℕ → Bool) (totBits : ℕ) :
    ∀ (remFuel pos : ℕ),
      (∀ jb ∈ extractJobStream w k outBits totBits pos remFuel, q1 k jb = q2 k jb) →
      checkJobStreamWith q1 w k outBits totBits pos remFuel =
        checkJobStreamWith q2 w k outBits totBits pos remFuel := by
  intro remFuel
  induction remFuel with
  | zero => intro pos _; rfl
  | succ rem' ih =>
    intro pos hmem
    unfold checkJobStreamWith
    unfold extractJobStream at hmem
    by_cases hposEq : pos = totBits
    · rw [if_pos hposEq, if_pos hposEq]
    · rw [if_neg hposEq, if_neg hposEq]
      by_cases hposLt : pos < totBits
      · rw [if_pos hposLt, if_pos hposLt]
        by_cases hout : outBits pos = false
        · rw [if_pos hout, if_pos hout]
        · rw [if_neg hout, if_neg hout]
          by_cases hfit : pos + 1 + w ≤ totBits
          · rw [if_pos hfit, if_pos hfit]
            set len := readBigEndian w outBits (pos + 1)
            by_cases hjob : len ≤ k ∧ pos + 1 + w + len ≤ totBits
            · rw [if_pos hjob, if_pos hjob]
              have houtT : outBits pos = true := Bool.eq_true_of_not_eq_false hout
              rw [if_pos ⟨hposLt, houtT, hfit⟩] at hmem
              dsimp only at hmem
              rw [if_pos hjob] at hmem
              dsimp only
              rw [hmem _ (List.mem_cons.mpr (Or.inl rfl))]
              congr 1
              exact ih _ fun jb hjb => hmem jb (List.mem_cons.mpr (Or.inr hjb))
            · rw [if_neg hjob, if_neg hjob]
          · rw [if_neg hfit, if_neg hfit]
      · rw [if_neg hposLt, if_neg hposLt]

private lemma diag_outBits_eq (M : ℕ) (pay : Fin (M / 2) → Bool)
    (w u L rowWords hdrBits : ℕ) :
    (fun j : ℕ =>
      if j < u / 16 then
        if _hrow : u - u / 16 + j < u then
          decide (readFinBE pay w (hdrBits + (((u - u / 16 + j) * (4 * L) + 0) * rowWords +
            29) * w) % 2 = 1)
        else false
      else false) =
    (fun j : ℕ =>
      if j < u / 16 then
        if u - u / 16 + j < u then
          decide (readFinBE pay w (hdrBits + ((u - u / 16 + j) * (4 * L) * rowWords + 29) * w) %
            2 = 1)
        else false
      else false) := by
  funext j
  by_cases hj : j < u / 16
  · rw [if_pos hj, if_pos hj]
    by_cases hrow : u - u / 16 + j < u
    · rw [dif_pos hrow, if_pos hrow]
      rfl
    · rw [dif_neg hrow, if_neg hrow]
  · rw [if_neg hj, if_neg hj]

private lemma diagHWithOracle_congr_of_jobs
    (q1 q2 : (k : ℕ) → (Fin k → Bool) → Bool)
    (M : ℕ) (pay : Fin (M / 2) → Bool)
    (hq : ∀ jb ∈ extractDiagJobs M pay, q1 (natRoot200 M) jb = q2 (natRoot200 M) jb) :
    diagHWithOracle q1 M pay = diagHWithOracle q2 M pay := by
  unfold diagHWithOracle
  unfold extractDiagJobs at hq
  by_cases hn4 : M / 2 < 64
  · rw [if_pos hn4, if_pos hn4]
  · rw [if_neg hn4, if_neg hn4]
    set w := 64 * Nat.clog 2 (M / 2 + 2)
    by_cases hw4 : 4 * w ≤ M / 2
    · rw [if_pos hw4, if_pos hw4]
      set R := readFinBE pay w 0
      set A := readFinBE pay w w
      set u := readFinBE pay w (2 * w)
      set i := readFinBE pay w (3 * w)
      by_cases hpow : (isPow2Bool R && isPow2Bool A && isPow2Bool u &&
          decide (R ≤ M / 2 ∧ A ≤ M / 2 ∧ u ≤ M / 2 ∧ 16 ≤ u ∧ A ≤ u / 16 ∧ i < R)) = true
      · rw [if_pos hpow, if_pos hpow]
        set L := Nat.clog 2 R + Nat.clog 2 u
        set numLayers := Compression.bitonicLayerCount L
        set rowWords := 31 + 5 * numLayers
        set hdrBits := (4 + A) * w
        set traceBits := 4 * L * u * rowWords * w
        by_cases htr : 1 ≤ L ∧ (bitonicSchedule L).length = numLayers ∧ hdrBits + traceBits ≤ M / 2
        · rw [if_pos htr, if_pos htr]
          have hno4 : 64 ≤ M / 2 := by omega
          rw [if_pos ⟨hno4, hw4⟩] at hq
          dsimp only at hq
          rw [if_pos hpow] at hq
          rw [if_pos htr] at hq
          dsimp only at hq ⊢
          rw [checkJobStreamWith_congr_of_mem q1 q2]
          have hmem_congr : ∀ {w1 w2 : ℕ} {f1 f2 : ℕ → Bool} {tot1 tot2 fuel : ℕ},
              w1 = w2 → f1 = f2 → tot1 = tot2 →
              ∀ jb, jb ∈ extractJobStream w1 (natRoot200 M) f1 tot1 0 fuel →
                jb ∈ extractJobStream w2 (natRoot200 M) f2 tot2 0 fuel := by
            rintro _ _ _ _ _ _ _ rfl rfl rfl jb hjb; exact hjb
          refine fun jb hjb => hq jb (hmem_congr ?_ ?_ ?_ jb hjb)
          · dsimp only [w]
          · rw [diag_outBits_eq]
          · dsimp only [u, w]
        · rw [if_neg htr, if_neg htr]
      · rw [if_neg hpow, if_neg hpow]
    · rw [if_neg hw4, if_neg hw4]

private lemma packQStateVec_only_job {k : ℕ} (job : Fin k → Bool)
    (i : Fin (t5VarCount k)) :
    packQStateVec k job (fun _ => false) (fun _ => false) (fun _ => false)
      (fun _ => false) i = if h : i.val < k then job ⟨i.val, h⟩ else false := by
  dsimp only [packQStateVec]
  by_cases h1 : i.val < k
  · rw [dif_pos h1, dif_pos h1]
  · rw [dif_neg h1, dif_neg h1]
    by_cases h2 : i.val < 2 * k
    · rw [dif_pos h2]
    · rw [dif_neg h2]
      by_cases h3 : i.val < 2 * k + qCfgBits k
      · rw [dif_pos h3]
      · rw [dif_neg h3]
        by_cases h4 : i.val < 2 * k + 2 * qCfgBits k
        · rw [dif_pos h4]
        · rw [dif_neg h4]
          by_cases h5 : i.val < 2 * k + 3 * qCfgBits k
          · rw [dif_pos h5]
          · rw [dif_neg h5]

private lemma qLang_cast_eq {k1 k2 : ℕ} (hk : k1 = k2) (f1 : Fin k1 → Bool)
    (f2 : Fin k2 → Bool) (hf : ∀ idx : Fin k1, f1 idx = f2 ⟨idx.val, hk ▸ idx.isLt⟩) :
    qLang k1 f1 = qLang k2 f2 := by
  subst hk
  congr 1
  exact funext hf

private lemma tvMode1_eval_job (M : ℕ) (jb : Fin (natRoot200 M) → Bool) :
    let _ : NeZero (t4M M) := t4M_neZero M
    let xJob : Fin (t4B M) → ℕ := fun idx =>
      if hidx : idx.val < natRoot200 M then (if jb ⟨idx.val, hidx⟩ then 1 else 0) else 0
    gfLambda (gfToFin (MvPolynomial.eval (fun i => natToGF (t4M M) (xJob i))
      (t5Poly (t4K M) (t4M M) (t4J M - 1)))).val = qLang (natRoot200 M) jb := by
  have : NeZero (t4M M) := t4M_neZero M
  dsimp only
  let xJob : Fin (t4B M) → ℕ := fun idx =>
    if hidx : idx.val < natRoot200 M then (if jb ⟨idx.val, hidx⟩ then 1 else 0) else 0
  let jbK : Fin (t4K M) → Bool := jb
  have hx_pack : ∀ i : Fin (t4B M), xJob i =
      if packQStateVec (t4K M) jbK (fun _ => false) (fun _ => false)
        (fun _ => false) (fun _ => false) i then 1 else 0 := by
    intro i
    rw [packQStateVec_only_job]
    by_cases h1 : i.val < t4K M
    · have h1' : i.val < natRoot200 M := h1
      rw [dif_pos h1]
      dsimp only [xJob]
      rw [dif_pos h1']
      rfl
    · have h1' : ¬ i.val < natRoot200 M := h1
      rw [dif_neg h1]
      dsimp only [xJob]
      rw [dif_neg h1']
      rfl
  have hfin := t5Poly_final_eval_nat (t4K M) (t4M M) jbK
  have hfn : (fun v => natToGF (t4M M) (if packQStateVec (t4K M) jbK (fun _ => false)
      (fun _ => false) (fun _ => false) (fun _ => false) v then 1 else 0)) =
      fun v => natToGF (t4M M) (xJob v) := funext fun v => by rw [hx_pack v]
  have hJ_def : (t5Schedule (t4K M)).length - 1 = t4J M - 1 := rfl
  have hq_eq : qLang (t4K M) jbK = qLang (natRoot200 M) jb :=
    qLang_cast_eq rfl jbK jb (fun _ => rfl)
  rw [hfn, hJ_def, hq_eq] at hfin
  rw [hfin]
  cases qLang (natRoot200 M) jb <;> decide

private lemma tvMode1Fold_sound (M : ℕ) (tb : T4Asymp M) (wf : ℕ → Bool)
    (pLast : T4StageParam M) (hpLast : t4GoodParam M ⟨t4J M - 1,
      Nat.sub_lt tb.hJ_pos (by decide)⟩ pLast)
    (tblLast : Array (Array Bool))
    (htbl : StoredTblValid (t4LogQ M) (t4A M) (t4WT M) (t4WH M) (t4D M)
      (t5StageFun M (t4J M - 1)) (arrExtOf (t4Q_eq M) pLast.arrExt)
      (pLast.jBlk.val * (t4WT M + t4WH M) + pLast.tPos.val) tblLast)
    (jobs : List (Fin (natRoot200 M) → Bool)) (wC : ℕ)
    (hok : (jobs.foldl (tvMode1FoldStep M tb.ha_eq wf (tvStagePrm M pLast) tblLast)
      (true, wC, [])).1 = true) :
    ∀ jb ∈ jobs,
      tvMode1Oracle M (jobs.foldl (tvMode1FoldStep M tb.ha_eq wf (tvStagePrm M pLast) tblLast)
        (true, wC, [])).2.2 (natRoot200 M) jb = qLang (natRoot200 M) jb := by
  have : NeZero (t4M M) := t4M_neZero M
  have hfold_stay : ∀ (L : List (Fin (natRoot200 M) → Bool)) c cert,
      ((L.foldl (tvMode1FoldStep M tb.ha_eq wf (tvStagePrm M pLast) tblLast)
        (false, c, cert)).1 = false) := by
    intro L
    induction L with
    | nil => intro c cert; rfl
    | cons j xs ih =>
      intro c cert
      rw [List.foldl_cons]
      dsimp only [tvMode1FoldStep]
      rw [if_pos (by decide)]
      exact ih c cert
  have hstep_sound : ∀ (c : ℕ) (certs : List ((Fin (natRoot200 M) → Bool) × Bool))
      (jb : Fin (natRoot200 M) → Bool),
      (tvMode1FoldStep M tb.ha_eq wf (tvStagePrm M pLast) tblLast (true, c, certs) jb).1 = true →
      ∃ c' ans,
        tvMode1FoldStep M tb.ha_eq wf (tvStagePrm M pLast) tblLast (true, c, certs) jb =
          (true, c', certs ++ [(jb, ans)]) ∧ ans = qLang (natRoot200 M) jb := by
    intro c certs jb h1
    dsimp only [tvMode1FoldStep] at h1 ⊢
    rw [if_neg (by decide)] at h1 ⊢
    dsimp only at h1 ⊢
    let xJob : Fin (t4B M) → ℕ := fun idx =>
      if hidx : idx.val < natRoot200 M then (if jb ⟨idx.val, hidx⟩ then 1 else 0) else 0
    have hxJob_lt : ∀ i, xJob i < 2 ^ t4M M := fun i => by
      have h1lt : 1 < 2 ^ t4M M := Nat.one_lt_pow (NeZero.ne (t4M M)) (by decide)
      dsimp only [xJob]; split_ifs <;> omega
    have hq := tvCheckQuery_sound M tb wf ⟨t4J M - 1, Nat.sub_lt tb.hJ_pos (by decide)⟩
      pLast hpLast tblLast htbl c xJob hxJob_lt h1
    dsimp only [tvCheckQuery] at hq
    rcases hres : checkT3MajorityCert (findIrredF2 (t4M M)) (t4M M)
        (findIrredF2 (t4LogQ M)) (t4LogQ M) M (2 * t4B M) (t4HIdx M) tb.ha_eq
        (tvStagePrm M pLast) tblLast wf (c + t4M M) xJob (readFieldElem (t4M M) wf c) with
      ⟨cOk, d⟩
    rw [hres] at h1
    dsimp only at h1 ⊢
    rw [h1]
    refine ⟨c + t4M M + d, gfLambda (readFieldElem (t4M M) wf c), rfl, ?_⟩
    rw [hq]
    exact tvMode1_eval_job M jb
  have hinv : ∀ (L : List (Fin (natRoot200 M) → Bool)) (c : ℕ)
      (certs : List ((Fin (natRoot200 M) → Bool) × Bool)),
      (∀ p ∈ certs, p.2 = qLang (natRoot200 M) p.1) →
      (L.foldl (tvMode1FoldStep M tb.ha_eq wf (tvStagePrm M pLast) tblLast)
        (true, c, certs)).1 = true →
      (∀ p ∈ (L.foldl (tvMode1FoldStep M tb.ha_eq wf (tvStagePrm M pLast) tblLast)
        (true, c, certs)).2.2, p.2 = qLang (natRoot200 M) p.1) ∧
      ∀ jb ∈ L, ∃ ans, (jb, ans) ∈ (L.foldl
        (tvMode1FoldStep M tb.ha_eq wf (tvStagePrm M pLast) tblLast) (true, c, certs)).2.2 := by
    intro L
    induction L with
    | nil => intro c certs hcerts _; exact ⟨hcerts, fun _ h => nomatch h⟩
    | cons j xs ih =>
      intro c certs hcerts htot
      rw [List.foldl_cons] at htot ⊢
      have h1 : (tvMode1FoldStep M tb.ha_eq wf (tvStagePrm M pLast) tblLast
          (true, c, certs) j).1 = true := by
        by_contra hf
        have hf' := Bool.eq_false_iff.mpr hf
        generalize tvMode1FoldStep M tb.ha_eq wf (tvStagePrm M pLast) tblLast
          (true, c, certs) j = st at hf' htot
        rcases st with ⟨b, c1, l1⟩
        dsimp only at hf'
        subst hf'
        rw [hfold_stay] at htot
        exact absurd htot (by decide)
      obtain ⟨c', ans, heq, hans⟩ := hstep_sound c certs j h1
      rw [heq] at htot ⊢
      have hcerts' : ∀ p ∈ certs ++ [(j, ans)], p.2 = qLang (natRoot200 M) p.1 := by
        intro p hp
        rw [List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · exact hcerts p hp
        · exact hans
      obtain ⟨ih1, ih2⟩ := ih c' (certs ++ [(j, ans)]) hcerts' htot
      refine ⟨ih1, fun jb hmem => ?_⟩
      rw [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · have hmon : ∀ (L' : List (Fin (natRoot200 M) → Bool)) c0
            (l0 : List ((Fin (natRoot200 M) → Bool) × Bool)),
            (L'.foldl (tvMode1FoldStep M tb.ha_eq wf (tvStagePrm M pLast) tblLast)
              (true, c0, l0)).1 = true →
            ∀ p ∈ l0, p ∈ (L'.foldl
              (tvMode1FoldStep M tb.ha_eq wf (tvStagePrm M pLast) tblLast) (true, c0, l0)).2.2 := by
          intro L'
          induction L' with
          | nil => intro _ l0 _ p hp; exact hp
          | cons y ys ihy =>
            intro c0 l0 htrue p hp
            rw [List.foldl_cons] at htrue ⊢
            have hy1 : (tvMode1FoldStep M tb.ha_eq wf (tvStagePrm M pLast) tblLast
                (true, c0, l0) y).1 = true := by
              by_contra hyf
              have hyf' := Bool.eq_false_iff.mpr hyf
              generalize tvMode1FoldStep M tb.ha_eq wf (tvStagePrm M pLast) tblLast
                (true, c0, l0) y = sy at hyf' htrue
              rcases sy with ⟨by0, cy0, ly0⟩
              dsimp only at hyf'; subst hyf'; rw [hfold_stay] at htrue
              exact absurd htrue (by decide)
            obtain ⟨cy', ay', hey, _⟩ := hstep_sound c0 l0 y hy1
            rw [hey] at htrue ⊢
            exact ihy cy' (l0 ++ [(y, ay')]) htrue p (List.mem_append_left _ hp)
        exact ⟨ans, hmon xs c' (certs ++ [(jb, ans)]) htot _ (by simp)⟩
      · exact ih2 jb hmem
  obtain ⟨hcerts_all, hmem_all⟩ := hinv jobs wC [] (fun _ h => nomatch h) hok
  intro jb hjb
  dsimp only [tvMode1Oracle]
  rw [dif_pos rfl]
  obtain ⟨ans, hans⟩ := hmem_all jb hjb
  set certs := (jobs.foldl (tvMode1FoldStep M tb.ha_eq wf (tvStagePrm M pLast) tblLast)
    (true, wC, [])).2.2
  have hpred : (List.finRange (natRoot200 M)).all
      (fun idx => decide ((jb, ans).1 idx == jb idx)) = true := by
    rw [List.all_eq_true]; intro idx _; simp
  cases hfind : certs.find? (fun p =>
      (List.finRange (natRoot200 M)).all fun idx => decide (p.1 idx == jb idx)) with
  | none =>
    have hnone := List.find?_eq_none.mp hfind _ hans
    exact absurd hnone (by rw [hpred]; decide)
  | some p =>
    have hp_mem := List.mem_of_find?_eq_some hfind
    have hp_eq : p.1 = jb := by
      have hsat := List.find?_some hfind
      rw [List.all_eq_true] at hsat
      funext idx
      have hi := hsat idx (List.mem_finRange idx)
      simpa using hi
    dsimp only
    rw [hcerts_all p hp_mem, hp_eq]

private lemma transferVerifies_t4PadInput_mode0 (M : ℕ) (tb : T4Asymp M)
    (pay : Fin (t4N M) → Bool) (params : Fin (t4J M) → T4StageParam M)
    (w : List Bool) (hw : w.length ≤ transferWitBound M)
    (i : Fin (t4J M)) (hjr : readFinBE pay (t4JReqBits M) 0 = i.val) :
    let x := t4PadInput M false pay (fun t => t4EncodeParam M (params t))
    let wf := fun idx => w.getD idx false
    let coordReq := readFinBE pay (t4CoordBits M) (t4JReqBits M)
    let xReq : Fin (t4B M) → ℕ := fun idx =>
      readFinBE pay (t4M M) (t4JReqBits M + t4CoordBits M + idx.val * t4M M)
    let mode0PayOk := decide (i.val < t4J M ∧ coordReq < t4M M ∧
      t4JReqBits M + t4CoordBits M + t4B M * t4M M ≤ t4N M) &&
      (List.finRange (t4N M)).all fun idx =>
        if t4JReqBits M + t4CoordBits M + t4B M * t4M M ≤ idx.val then !pay idx else true
    let audSt := (List.finRange (i.val + 1)).foldl
      (fun st j => tvStageStep M tb.ha_eq wf params tb.hJ_pos st j.val)
      (true, 0, Array.mkEmpty (i.val + 1))
    let rep := readFieldElem (t4M M) wf audSt.2.1
    let certRes := checkT3MajorityCert (findIrredF2 (t4M M)) (t4M M)
      (findIrredF2 (t4LogQ M)) (t4LogQ M) M (2 * t4B M) (t4HIdx M) tb.ha_eq
      (tvStagePrm M (params i)) (audSt.2.2.getD i.val #[]) wf (audSt.2.1 + t4M M) xReq rep
    let ok := mode0PayOk && certRes.1 && rep.testBit coordReq
    let steps := audSt.2.1 + t4M M + certRes.2
    transferVerifies M x w =
      (audSt.1 && ok && decide (steps ≤ w.length ∧ steps ≤ transferTimeBound M)) := by
  have : NeZero (t4M M) := t4M_neZero M
  have htv := transferVerifies_t4PadInput M tb false pay params w hw
  intro x0 wf0 coordReq0 xReq0 mode0PayOk0 audSt0 rep0 certRes0 ok0 steps0
  have hjlt : readFinBE pay (t4JReqBits M) 0 < t4J M := by rw [hjr]; exact i.isLt
  have hjFin : (⟨readFinBE pay (t4JReqBits M) 0, hjlt⟩ : Fin (t4J M)) = i := Fin.ext hjr
  have hstop : min (t4J M - 1) (readFinBE pay (t4JReqBits M) 0) = i.val := by
    rw [hjr]; have := i.isLt; omega
  have haud_eq : (List.finRange (min (t4J M - 1) (readFinBE pay (t4JReqBits M) 0) + 1)).foldl
      (fun st j => tvStageStep M tb.ha_eq (fun idx => w.getD idx false)
        params tb.hJ_pos st j.val)
      (true, 0, Array.mkEmpty (min (t4J M - 1) (readFinBE pay (t4JReqBits M) 0) + 1)) =
      audSt0 := by
    dsimp only [audSt0, wf0]
    rw [hstop]
  conv_lhs =>
    rw [htv]
    dsimp only [x0]
    rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, dif_pos hjlt]
    dsimp only
    rw [haud_eq, hjFin, hjr]

private lemma transferVerifies_t4PadInput_mode1 (M : ℕ) (tb : T4Asymp M)
    (pay : Fin (t4N M) → Bool) (params : Fin (t4J M) → T4StageParam M)
    (w : List Bool) (hw : w.length ≤ transferWitBound M) :
    let x := t4PadInput M true pay (fun t => t4EncodeParam M (params t))
    let wf := fun idx => w.getD idx false
    let jLast : Fin (t4J M) := ⟨t4J M - 1, Nat.sub_lt tb.hJ_pos (by decide)⟩
    let audSt := (List.finRange (t4J M - 1 + 1)).foldl
      (fun st j => tvStageStep M tb.ha_eq wf params tb.hJ_pos st j.val)
      (true, 0, Array.mkEmpty (t4J M - 1 + 1))
    let modeFold := (extractDiagJobs M (payToHalf pay)).foldl
      (tvMode1FoldStep M tb.ha_eq wf (tvStagePrm M (params jLast))
        (audSt.2.2.getD (t4J M - 1) #[]))
      (true, audSt.2.1, [])
    transferVerifies M x w =
      (audSt.1 && (modeFold.1 &&
        diagHWithOracle (tvMode1Oracle M modeFold.2.2) M (payToHalf pay)) &&
       decide (modeFold.2.1 ≤ w.length ∧ modeFold.2.1 ≤ transferTimeBound M)) := by
  have : NeZero (t4M M) := t4M_neZero M
  have htv := transferVerifies_t4PadInput M tb true pay params w hw
  intro x0 wf0 jLast0 audSt0 modeFold0
  conv_lhs =>
    rw [htv]
    dsimp only [x0]
    rw [if_pos rfl, if_pos rfl]

private lemma t4_isT4Verifier_mode0 (M : ℕ) (tb : T4Asymp M) :
    ∀ (j : ℕ) (params : Fin (t4J M) → T4StageParam M),
      (∀ s : Fin (t4J M), s.val ≤ j → t4GoodParam M s (params s)) →
      ∀ (i : Fin (t4J M)) (x : Fin (t4B M) → ConcreteGF (t4M M)) (coord : Fin (t4M M)),
        i.val ≤ j →
        t4VerifyFn M false (t4EncodeMode0 M i x coord) (fun t => t4EncodeParam M (params t)) =
          t4Target M i x coord := by
  have : NeZero (t4M M) := t4M_neZero M
  have : NeZero (t4LogQ M) := ⟨Nat.ne_of_gt (t4LogQ_pos M)⟩
  intro j params hgood i x coord hi
  let pay := t4EncodeMode0 M i x coord
  have hdec := t4EncodeMode0_decode M tb i x coord
  dsimp only at hdec
  have hmode0Pay : (decide (i.val < t4J M ∧
      readFinBE pay (t4CoordBits M) (t4JReqBits M) < t4M M ∧
      t4JReqBits M + t4CoordBits M + t4B M * t4M M ≤ t4N M) &&
      (List.finRange (t4N M)).all fun idx =>
        if t4JReqBits M + t4CoordBits M + t4B M * t4M M ≤ idx.val then !pay idx else true) =
      true := by
    rw [hdec.2.1, hdec.2.2.2, Bool.and_true, decide_eq_true_eq]
    exact ⟨i.isLt, coord.isLt, tb.hmode0_len⟩
  have hxReq : (fun idx : Fin (t4B M) => natToGF (t4M M) (readFinBE pay (t4M M)
      (t4JReqBits M + t4CoordBits M + idx.val * t4M M))) = x := by
    funext idx; rw [hdec.2.2.1 idx, natToGF_gfToFin]
  have hxReq_lt : ∀ idx : Fin (t4B M),
      readFinBE pay (t4M M) (t4JReqBits M + t4CoordBits M + idx.val * t4M M) < 2 ^ t4M M := by
    intro idx; rw [hdec.2.2.1 idx]; exact (gfToFin (x idx)).isLt
  dsimp only [t4VerifyFn, transferB]
  rw [if_neg (by have := tb.hM4; omega), Bool.eq_iff_iff,
    @decide_eq_true_eq _ (Classical.propDecidable _)]
  constructor
  · rintro ⟨w, hw, htv⟩
    rw [transferVerifies_t4PadInput_mode0 M tb pay params w hw i hdec.1] at htv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htv
    rcases htv with ⟨⟨haudit, ⟨⟨_, hcOk⟩, hbit⟩⟩, _⟩
    let wf := fun idx => w.getD idx false
    have hst := tvStageStep_sound M tb wf params i.val i.isLt
      (fun s hs => hgood s (le_trans hs hi)) haudit
    let audSt := (List.finRange (i.val + 1)).foldl
      (fun st j => tvStageStep M tb.ha_eq wf params tb.hJ_pos st j.val)
      (true, 0, Array.mkEmpty (i.val + 1))
    have htbl_i : StoredTblValid (t4LogQ M) (t4A M) (t4WT M) (t4WH M) (t4D M)
        (t5StageFun M i.val) (arrExtOf (t4Q_eq M) (params i).arrExt)
        ((params i).jBlk.val * (t4WT M + t4WH M) + (params i).tPos.val)
        (audSt.2.2.getD i.val #[]) := hst.2 i.val le_rfl
    let xReq : Fin (t4B M) → ℕ := fun idx =>
      readFinBE pay (t4M M) (t4JReqBits M + t4CoordBits M + idx.val * t4M M)
    have hq := tvCheckQuery_sound_cert M tb wf i (params i) (hgood i hi)
      (audSt.2.2.getD i.val #[]) htbl_i audSt.2.1 xReq hxReq_lt hcOk
    rw [hxReq] at hq
    unfold t4Target
    dsimp only
    rw [← hq, ← hdec.2.1]
    exact hbit
  · intro htarg
    have hstop_good : ∀ s : Fin (t4J M), s.val ≤ i.val → t4GoodParam M s (params s) :=
      fun s hs => hgood s (le_trans hs hi)
    let aud := buildAuditWitness M tb params i.val i.isLt hstop_good
      (i.val + 1) le_rfl
    let tbls := aud.1.2
    have htbl_i : StoredTblValid (t4LogQ M) (t4A M) (t4WT M) (t4WH M) (t4D M)
        (t5StageFun M i.val) (arrExtOf (t4Q_eq M) (params i).arrExt)
        ((params i).jBlk.val * (t4WT M + t4WH M) + (params i).tPos.val)
        (tbls.getD i.val #[]) :=
      aud.2.2.2.1 i.val (Nat.lt_succ_self _)
    let xReq : Fin (t4B M) → ℕ := fun idx =>
      readFinBE pay (t4M M) (t4JReqBits M + t4CoordBits M + idx.val * t4M M)
    let qCh := buildQueryChunk M tb i (params i) (hgood i hi) (tbls.getD i.val #[])
      htbl_i xReq
    let w := aud.1.1 ++ qCh
    have hw_len : w.length ≤ transferWitBound M := by
      rw [List.length_append]
      have h1 := aud.2.1
      have h2 := buildQueryChunk_length M tb i (params i) (hgood i hi)
        (tbls.getD i.val #[]) htbl_i xReq
      have hiJ : i.val + 1 ≤ t4J M := i.isLt
      let stride := t4M M + t3CertStride (t4M M) (2 * t4B M) (t4T M) (t4D M)
      let base := t4J M * t4TblEntries M * 2 ^ 31
      have h3 : (i.val + 1) * t4TblEntries M * 2 ^ 31 * stride ≤ base * stride := by
        dsimp only [base]
        gcongr
      have h4 : base * stride + stride ≤ (base + M + 1) * stride := by
        calc base * stride + stride = (base + 1) * stride := by ring
          _ ≤ (base + M + 1) * stride := Nat.mul_le_mul_right _ (by omega)
      have hadd := le_trans (Nat.add_le_add h1 (le_of_eq h2))
        (le_trans (Nat.add_le_add_right h3 _) h4)
      exact le_trans hadd tb.hwit
    refine ⟨w, hw_len, ?_⟩
    rw [transferVerifies_t4PadInput_mode0 M tb pay params w hw_len i hdec.1]
    have htake : (List.finRange (i.val + 1)).take (i.val + 1) = List.finRange (i.val + 1) :=
      List.take_of_length_le (by simp)
    have haud_res : (List.finRange (i.val + 1)).foldl
        (fun st j => tvStageStep M tb.ha_eq (fun idx => (aud.1.1 ++ qCh).getD idx false)
          params tb.hJ_pos st j.val)
        (true, 0, Array.mkEmpty (i.val + 1)) = (true, aud.1.1.length, aud.1.2) :=
      (congrArg (List.foldl _ _) htake.symm).trans (aud.2.2.2.2 qCh)
    have ha1 := congrArg Prod.fst haud_res
    have ha2 := congrArg (fun p => p.2.1) haud_res
    have ha3 := congrArg (fun p => p.2.2) haud_res
    dsimp only at ha1 ha2 ha3
    have hq_sp := buildQueryChunk_spec M tb i (params i) (hgood i hi)
      (tbls.getD i.val #[]) htbl_i xReq hxReq_lt aud.1.1 []
    simp only [List.append_nil] at hq_sp
    dsimp only [tvCheckQuery] at hq_sp
    have hq1 := congrArg Prod.fst hq_sp
    have hq2 := congrArg (fun p => p.2.1) hq_sp
    have hq3 := congrArg (fun p => p.2.2) hq_sp
    dsimp only at hq1 hq2 hq3
    rw [ha1, ha2, ha3, hq1, hq2, hq3, hxReq]
    have hrep_bit : (gfToFin (MvPolynomial.eval x (t5Poly (t4K M) (t4M M) i.val))).val.testBit
        (readFinBE pay (t4CoordBits M) (t4JReqBits M)) = true := by
      rw [hdec.2.1]
      exact htarg
    rw [hmode0Pay, hrep_bit]
    simp only [Bool.true_and, decide_eq_true_eq]
    have hw_sum : aud.1.1.length + (buildQueryChunk M tb i (params i) (hgood i hi)
        (tbls.getD i.val #[]) htbl_i xReq).length ≤ w.length :=
      le_of_eq List.length_append.symm
    refine ⟨hw_sum, le_trans (le_trans hw_sum hw_len) tb.htime⟩

private lemma t4_isT4Verifier_mode1 (M : ℕ) (tb : T4Asymp M) :
    ∀ params : Fin (t4J M) → T4StageParam M,
      (∀ s : Fin (t4J M), t4GoodParam M s (params s)) →
      ∀ pay : Fin (t4N M) → Bool,
        t4VerifyFn M true pay (fun t => t4EncodeParam M (params t)) = diagH M pay := by
  have : NeZero (t4M M) := t4M_neZero M
  have : NeZero (t4LogQ M) := ⟨Nat.ne_of_gt (t4LogQ_pos M)⟩
  intro params hgood pay
  dsimp only [t4VerifyFn, transferB]
  rw [if_neg (by have := tb.hM4; omega), Bool.eq_iff_iff,
    @decide_eq_true_eq _ (Classical.propDecidable _)]
  constructor
  · rintro ⟨w, hw, htv⟩
    rw [transferVerifies_t4PadInput_mode1 M tb pay params w hw] at htv
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at htv
    rcases htv with ⟨⟨haudit, ⟨hjobs, hdiag⟩⟩, _⟩
    have hst := tvStageStep_sound M tb (fun idx => w.getD idx false) params (t4J M - 1)
      (Nat.sub_lt tb.hJ_pos (by decide)) (fun s _ => hgood s) haudit
    have htbl_last := hst.2 (t4J M - 1) le_rfl
    have h_orac := tvMode1Fold_sound M tb (fun idx => w.getD idx false)
      (params ⟨t4J M - 1, Nat.sub_lt tb.hJ_pos (by decide)⟩) (hgood _) _ htbl_last
      (extractDiagJobs M (payToHalf pay)) _ hjobs
    rw [diagHWithOracle_congr_of_jobs _ qLang M (payToHalf pay) h_orac] at hdiag
    exact hdiag
  · intro hdiag
    have hJ_sub : t4J M - 1 < t4J M := Nat.sub_lt tb.hJ_pos (by decide)
    have hJ_add : t4J M - 1 + 1 = t4J M := Nat.sub_add_cancel tb.hJ_pos
    let aud := buildAuditWitness M tb params (t4J M - 1) hJ_sub (fun s _ => hgood s)
      (t4J M - 1 + 1) le_rfl
    let tblLast := aud.1.2.getD (t4J M - 1) #[]
    have htbl_last : StoredTblValid (t4LogQ M) (t4A M) (t4WT M) (t4WH M) (t4D M)
        (t5StageFun M (t4J M - 1))
        (arrExtOf (t4Q_eq M) (params ⟨t4J M - 1, hJ_sub⟩).arrExt)
        ((params ⟨t4J M - 1, hJ_sub⟩).jBlk.val * (t4WT M + t4WH M) +
          (params ⟨t4J M - 1, hJ_sub⟩).tPos.val) tblLast :=
      aud.2.2.2.1 (t4J M - 1) (Nat.lt_succ_self _)
    let jLast : Fin (t4J M) := ⟨t4J M - 1, hJ_sub⟩
    let buildJob : (Fin (natRoot200 M) → Bool) → List ((Fin (natRoot200 M) → Bool) × Bool) →
        List Bool × List ((Fin (natRoot200 M) → Bool) × Bool) := fun jb acc =>
      let xJob : Fin (t4B M) → ℕ := fun idx =>
        if hidx : idx.val < natRoot200 M then (if jb ⟨idx.val, hidx⟩ then 1 else 0) else 0
      (buildQueryChunk M tb jLast (params jLast) (hgood jLast) tblLast htbl_last xJob,
       acc ++ [(jb, qLang (natRoot200 M) jb)])
    let rJobs := buildFoldList buildJob (extractDiagJobs M (payToHalf pay)) []
    let w := aud.1.1 ++ rJobs.1
    have hw_len : w.length ≤ transferWitBound M := by
      rw [List.length_append]
      have h1 : aud.1.1.length ≤
          t4J M * t4TblEntries M * 2 ^ 31 *
            (t4M M + t3CertStride (t4M M) (2 * t4B M) (t4T M) (t4D M)) := by
        calc aud.1.1.length
            ≤ (t4J M - 1 + 1) * t4TblEntries M * 2 ^ 31 *
                (t4M M + t3CertStride (t4M M) (2 * t4B M) (t4T M) (t4D M)) := aud.2.1
          _ = t4J M * t4TblEntries M * 2 ^ 31 *
                (t4M M + t3CertStride (t4M M) (2 * t4B M) (t4T M) (t4D M)) := by
              rw [hJ_add]
      have h2 := buildFoldList_length_le buildJob
        (t4M M + t3CertStride (t4M M) (2 * t4B M) (t4T M) (t4D M))
        (fun jb _ => le_of_eq (buildQueryChunk_length M tb jLast (params jLast) (hgood jLast)
          tblLast htbl_last _))
        (extractDiagJobs M (payToHalf pay)) []
      have hjobs_le := extractDiagJobs_length_le M (payToHalf pay)
      have h3 : rJobs.1.length ≤ M * (t4M M + t3CertStride (t4M M) (2 * t4B M) (t4T M)
          (t4D M)) :=
        le_trans h2 (Nat.mul_le_mul_right _ hjobs_le)
      calc aud.1.1.length + rJobs.1.length
          ≤ t4J M * t4TblEntries M * 2 ^ 31 *
              (t4M M + t3CertStride (t4M M) (2 * t4B M) (t4T M) (t4D M)) +
            M * (t4M M + t3CertStride (t4M M) (2 * t4B M) (t4T M) (t4D M)) :=
              Nat.add_le_add h1 h3
        _ ≤ (t4J M * t4TblEntries M * 2 ^ 31 + M + 1) *
              (t4M M + t3CertStride (t4M M) (2 * t4B M) (t4T M) (t4D M)) := by nlinarith
        _ ≤ transferWitBound M := tb.hwit
    refine ⟨w, hw_len, ?_⟩
    have htake : (List.finRange (t4J M - 1 + 1)).take (t4J M - 1 + 1) =
        List.finRange (t4J M - 1 + 1) := List.take_of_length_le (by simp)
    have haud_res : (List.finRange (t4J M - 1 + 1)).foldl
        (fun st j => tvStageStep M tb.ha_eq
          (fun idx => (aud.1.1 ++ rJobs.1).getD idx false)
          params tb.hJ_pos st j.val)
        (true, 0, Array.mkEmpty (t4J M - 1 + 1)) = (true, aud.1.1.length, aud.1.2) :=
      (congrArg (List.foldl _ _) htake.symm).trans (aud.2.2.2.2 rJobs.1)
    have ha1 := congrArg Prod.fst haud_res
    have ha2 := congrArg (fun p => p.2.1) haud_res
    have ha3 := congrArg (fun p => p.2.2) haud_res
    dsimp only at ha1 ha2 ha3
    have hjobs_sp := buildFoldList_spec
      (fun wf => tvMode1FoldStep M tb.ha_eq wf (tvStagePrm M (params jLast)) tblLast)
      buildJob (fun _ => True)
      (fun jb acc _ => by
        refine ⟨trivial, fun wP s => ?_⟩
        dsimp only [tvMode1FoldStep, buildJob]
        rw [if_neg (by decide)]
        set xJob : Fin (t4B M) → ℕ := fun idx =>
          if hidx : idx.val < natRoot200 M then (if jb ⟨idx.val, hidx⟩ then 1 else 0) else 0
        have hxJob_lt : ∀ i, xJob i < 2 ^ t4M M := fun i => by
          have h1lt : 1 < 2 ^ t4M M := Nat.one_lt_pow (NeZero.ne (t4M M)) (by decide)
          dsimp only [xJob]; split_ifs <;> omega
        have hq := buildQueryChunk_spec M tb jLast (params jLast) (hgood jLast) tblLast
          htbl_last xJob hxJob_lt wP s
        dsimp only [tvCheckQuery] at hq
        have hq1 := congrArg Prod.fst hq
        have hq2 := congrArg (fun p => p.2.1) hq
        have hq3 := congrArg (fun p => p.2.2) hq
        dsimp only at hq1 hq2 hq3
        rw [hq1, hq2, hq3]
        dsimp only [jLast]
        exact congrArg (fun b => (true, wP.length + (buildQueryChunk M tb jLast (params jLast)
            (hgood jLast) tblLast htbl_last xJob).length, acc ++ [(jb, b)]))
          (tvMode1_eval_job M jb))
      (extractDiagJobs M (payToHalf pay)) [] trivial aud.1.1 []
    simp only [List.append_nil] at hjobs_sp
    have hj1 := congrArg Prod.fst hjobs_sp.2
    have hj2 := congrArg (fun p => p.2.1) hjobs_sp.2
    dsimp only at hj1 hj2
    have hdiag' : diagHWithOracle qLang M (payToHalf pay) = true := hdiag
    change transferVerifies M (t4PadInput M true pay (fun t => t4EncodeParam M (params t)))
      (aud.1.1 ++ rJobs.1) = true
    rw [transferVerifies_t4PadInput_mode1 M tb pay params (aud.1.1 ++ rJobs.1) hw_len]
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨ha1, ?_, ?_⟩, decide_eq_true ?_⟩
    · rw [ha2, ha3]
      exact hj1
    · rw [ha2, ha3]
      have h_orac := tvMode1Fold_sound M tb
        (fun idx => (aud.1.1 ++ rJobs.1).getD idx false)
        (params jLast) (hgood jLast) tblLast htbl_last
        (extractDiagJobs M (payToHalf pay)) aud.1.1.length hj1
      rw [diagHWithOracle_congr_of_jobs _ qLang M (payToHalf pay) h_orac]
      exact hdiag'
    · rw [ha2, ha3, hj2]
      exact ⟨le_of_eq List.length_append.symm,
        by rw [← List.length_append]; exact le_trans hw_len tb.htime⟩

private lemma t4_isT4Verifier (M : ℕ) (tb : T4Asymp M) :
    ModelTransfer.IsT4Verifier (t4VerifyFn M) (t4EncodeMode0 M) (t4EncodeParam M)
      (t4Target M) (diagH M) (t4GoodParam M) :=
  ⟨t4_isT4Verifier_mode0 M tb, t4_isT4Verifier_mode1 M tb⟩

theorem transferT4BridgeHyp_proved : TransferT4BridgeHyp computationLangs := by
  obtain ⟨M₁, hM₁⟩ := t4Asymp_exists
  refine ⟨M₁, fun M hM s hs hB => ?_⟩
  have tb := hM₁ M hM
  have : NeZero (t4M M) := t4M_neZero M
  have hV := t4_isT4Verifier M tb
  have hstep := t4_stage_goodParam M tb
  obtain ⟨C, hC_size, hC_eval⟩ := hB
  let S := Nat.floor ((M : ℝ) ^ ((3 : ℝ) / 2)) + 1
  let C0 : ModelTransfer.B2Circuit (t4N M) :=
    { numGates := 1
      gates := fun _ => ⟨⟨0, by have := tb.hn64; omega⟩, ⟨0, by have := tb.hn64; omega⟩,
        fun _ _ => false⟩
      out := ⟨t4N M, by omega⟩ }
  have hC0_size : C0.numGates ≤ S := by dsimp only [C0, S]; omega
  have hC0_eval : ∀ y : Fin (t4N M) → Bool, C0.eval y = false := by
    intro y
    dsimp only [ModelTransfer.B2Circuit.eval, C0]
    conv_lhs => rw [ModelTransfer.B2Circuit.evalWire]
    rw [dif_neg (Nat.lt_irrefl _)]
  obtain ⟨p0, hp0⟩ := hstep 0 ⟨C0, hC0_size, fun i _ _ hi => absurd hi (by omega)⟩
    (lt_of_lt_of_le (by decide : 0 < 2) (t5Schedule_two_le (t4K M)))
  obtain ⟨p1, hp1⟩ := hstep 1 ⟨C0, hC0_size, fun i x c hi => by
      have hi0 : i = ⟨0, lt_of_lt_of_le (by decide : 0 < 2) (t5Schedule_two_le (t4K M))⟩ :=
        Fin.ext (Nat.lt_one_iff.mp hi)
      subst hi0
      rw [hC0_eval, t4Target_zero]⟩
    (lt_of_lt_of_le (by decide : 1 < 2) (t5Schedule_two_le (t4K M)))
  let params : Fin (t4J M) → T4StageParam M := fun t =>
    if t.val = 0 then p0 else if t.val = 1 then p1 else t4DummyParam M
  have hgood1 : ∀ i : Fin (t4J M), i.val ≤ 1 → t4GoodParam M i (params i) := by
    intro i hi
    rcases Nat.lt_or_eq_of_le hi with hi0 | hi1
    · have hi0' : i = ⟨0, lt_of_lt_of_le (by decide : 0 < 2) (t5Schedule_two_le (t4K M))⟩ :=
        Fin.ext (Nat.lt_one_iff.mp hi0)
      subst hi0'; simpa [params] using hp0
    · have hi1' : i = ⟨1, lt_of_lt_of_le (by decide : 1 < 2) (t5Schedule_two_le (t4K M))⟩ :=
        Fin.ext hi1
      subst hi1'; simpa [params] using hp1
  let pbits : Fin (t4J M) → Fin (t4RecBits M) → Bool := fun t => t4EncodeParam M (params t)
  let σ := t4PinMap M (show 1 + (t4N M + t4J M * t4RecBits M) ≤ M by have := tb.hrec_le; omega)
  let x₀ := ModelTransfer.vecConcat (fun _ : Fin 1 => false)
    (ModelTransfer.vecConcat (t4EncodeMode0 M ⟨0, lt_of_lt_of_le (by decide : 0 < 2)
      (t5Schedule_two_le (t4K M))⟩ (fun _ => 0) ⟨0, lt_of_lt_of_le (by decide : 0 < 40)
      (t4M_pos M)⟩) (ModelTransfer.packParams pbits))
  let x₁ := ModelTransfer.vecConcat (fun _ : Fin 1 => false)
    (ModelTransfer.vecConcat (t4EncodeMode0 M ⟨1, lt_of_lt_of_le (by decide : 1 < 2)
      (t5Schedule_two_le (t4K M))⟩ (fun _ => 0) ⟨0, lt_of_lt_of_le (by decide : 0 < 40)
      (t4M_pos M)⟩) (ModelTransfer.packParams pbits))
  have hnc : C.eval (ModelTransfer.pinInput σ x₀) ≠ C.eval (ModelTransfer.pinInput σ x₁) := by
    rw [hC_eval, hC_eval]
    dsimp only [σ, x₀, x₁]
    change transferB M (ModelTransfer.pinInput _ _) ≠ transferB M (ModelTransfer.pinInput _ _)
    rw [t4PadInput_eq_pinInput, t4PadInput_eq_pinInput]
    change t4VerifyFn M false _ (fun t => t4EncodeParam M (params t)) ≠
      t4VerifyFn M false _ (fun t => t4EncodeParam M (params t))
    rw [hV.1 1 params hgood1 ⟨0, lt_of_lt_of_le (by decide : 0 < 2) (t5Schedule_two_le (t4K M))⟩
        (fun _ => 0) ⟨0, lt_of_lt_of_le (by decide : 0 < 40) (t4M_pos M)⟩ (Nat.zero_le 1),
      hV.1 1 params hgood1 ⟨1, lt_of_lt_of_le (by decide : 1 < 2) (t5Schedule_two_le (t4K M))⟩
        (fun _ => 0) ⟨0, lt_of_lt_of_le (by decide : 0 < 40) (t4M_pos M)⟩ le_rfl,
      t4Target_zero, t4Target_one_zero]
    exact Bool.false_ne_true
  obtain ⟨C_B, hCB_le, hCB_ev⟩ := b2_pin_nonconst_size_le (by omega) C σ ⟨x₀, x₁, hnc⟩
  have hcb_aux : ∀ (mode : Bool) (pay : Fin (t4N M) → Bool)
      (pb : Fin (t4J M) → Fin (t4RecBits M) → Bool),
      C_B.eval (ModelTransfer.vecConcat (fun _ : Fin 1 => mode)
        (ModelTransfer.vecConcat pay (ModelTransfer.packParams pb))) =
        t4VerifyFn M mode pay pb := fun mode pay pb => by
    rw [hCB_ev, t4PadInput_eq_pinInput]
    exact hC_eval _
  refine ⟨{
    J := t4J M
    m := t4M M
    nParam := t4RecBits M
    α := Fin (t4B M) → ConcreteGF (t4M M)
    Param := T4StageParam M
    hnPay := by have := tb.hn64; exact le_trans (by decide : 1 ≤ 64) this
    hs := by omega
    verifyFn := t4VerifyFn M
    encodeMode0 := t4EncodeMode0 M
    encodeParam := t4EncodeParam M
    target := t4Target M
    GoodParam := t4GoodParam M
    hV := hV
    hdummy := t4DummyParam M
    hstep := hstep
    C_B := C_B
    hCB_size := le_trans hCB_le hC_size
    hCB_eval := fun mode pay pb => hcb_aux mode pay pb }⟩

theorem transferBridgeProp_proved : Superlinear.TransferBridgeProp computationLangs :=
  transferBridgeProp_of_t4_verifier transferT4BridgeHyp_proved

end TransferVerifierBridge

end Superlinear.ComputationBridge
