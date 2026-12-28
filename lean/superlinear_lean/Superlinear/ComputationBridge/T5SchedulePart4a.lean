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

public import Superlinear.ComputationBridge.T5SchedulePart3

@[expose] public section

namespace Superlinear.ComputationBridge.T5ScheduleSubroutines

open Superlinear Superlinear.ComputationBridge Superlinear.ComputationBridge.MiniCEK
open Superlinear.ComputationBridge.MiniLib CoreSubroutines FieldSubroutines
open CircuitAndRAMSubroutines CheckBStarSubroutines CheckT3Subroutines

section BuildQStepCircuit

/-! ### Full `buildQStepCircuit` subroutine & phase decomposition -/

def qGateInv (b0 b : QCircuitBuilder) : Prop :=
  b0.gates.length ≤ b.gates.length ∧ b.nextWire + b0.gates.length = b0.nextWire + b.gates.length

theorem qGateInv_refl (b : QCircuitBuilder) : qGateInv b b := ⟨le_rfl, rfl⟩

theorem qGateInv_trans {b0 b1 b2 : QCircuitBuilder}
    (h01 : qGateInv b0 b1) (h12 : qGateInv b1 b2) : qGateInv b0 b2 :=
  ⟨le_trans h01.1 h12.1, by have := h01.2; have := h12.2; omega⟩

theorem qBuildGate_gateInv (b : QCircuitBuilder) (w1 w2 : ℕ) (t0 t1 t2 t3 : Bool) :
    qGateInv b (qBuildGate b w1 w2 t0 t1 t2 t3).1 := by
  simp [qGateInv, qBuildGate]; omega

theorem qBuildGateMask_gateInv (b : QCircuitBuilder) (w1 w2 mask : ℕ) :
    qGateInv b (qBuildGateMask b w1 w2 mask).1 :=
  qBuildGate_gateInv b w1 w2 _ _ _ _

theorem qBuildNot_gateInv (b : QCircuitBuilder) (w : ℕ) :
    qGateInv b (qBuildNot b w).1 :=
  qBuildGate_gateInv b w w true true false false

theorem qBuildAnd_gateInv (b : QCircuitBuilder) (w1 w2 : ℕ) :
    qGateInv b (qBuildAnd b w1 w2).1 :=
  qBuildGate_gateInv b w1 w2 false false false true

theorem qBuildOr_gateInv (b : QCircuitBuilder) (w1 w2 : ℕ) :
    qGateInv b (qBuildOr b w1 w2).1 :=
  qBuildGate_gateInv b w1 w2 false true true true

theorem qBuildXor_gateInv (b : QCircuitBuilder) (w1 w2 : ℕ) :
    qGateInv b (qBuildXor b w1 w2).1 :=
  qBuildGate_gateInv b w1 w2 false true true false

theorem qBuildEq_gateInv (b : QCircuitBuilder) (w1 w2 : ℕ) :
    qGateInv b (qBuildEq b w1 w2).1 :=
  qBuildGate_gateInv b w1 w2 true false false true

theorem qBuildMux_gateInv (b : QCircuitBuilder) (sel w1 w0 : ℕ) :
    qGateInv b (qBuildMux b sel w1 w0).1 := by
  simp [qGateInv, qBuildMux, qBuildNot, qBuildAnd, qBuildOr, qBuildGate]; omega

theorem qFoldListPure_gateInv (b : QCircuitBuilder) (ws : List ℕ) (mask initW : ℕ) :
    qGateInv b (qFoldListPure b ws mask initW).1 := by
  dsimp only [qFoldListPure]
  induction ws generalizing b initW with
  | nil => exact qGateInv_refl b
  | cons w ws ih =>
    exact qGateInv_trans (qBuildGateMask_gateInv b initW w mask) (ih _ _)

theorem qEqPairs_gateInv (b : QCircuitBuilder) (ps : List (ℕ × ℕ)) :
    qGateInv b (qEqPairs b ps).1 := by
  dsimp only [qEqPairs]
  suffices ∀ (zs : List (ℕ × ℕ)) (b0 : QCircuitBuilder) (acc : List ℕ),
      qGateInv b0 (zs.foldl (fun (st : QCircuitBuilder × List ℕ) q =>
        let (b1, w) := qBuildEq st.1 q.1 q.2; (b1, st.2 ++ [w])) (b0, acc)).1 from
    this ps b []
  intro zs; induction zs with
  | nil => intro b0 _; exact qGateInv_refl b0
  | cons p zs ih =>
    intro b0 acc; simp only [List.foldl_cons]
    exact qGateInv_trans (qBuildEq_gateInv b0 p.1 p.2) (ih _ _)

theorem qBuildEqVec_gateInv (b : QCircuitBuilder) (xs ys : List ℕ) :
    qGateInv b (qBuildEqVec b xs ys).1 := by
  dsimp only [qBuildEqVec]; rw [qFoldListPure_and]
  exact qGateInv_trans (qEqPairs_gateInv b (xs.zip ys)) (qFoldListPure_gateInv _ _ 8 1)

theorem qBuildEqConstBE_gateInv (b : QCircuitBuilder) (xs : List ℕ) (val : ℕ) :
    qGateInv b (qBuildEqConstBE b xs val).1 :=
  qBuildEqVec_gateInv b xs _

theorem qBuildLtVecBE_gateInv (b : QCircuitBuilder) (xs ys : List ℕ) :
    qGateInv b (qBuildLtVecBE b xs ys).1 := by
  rw [qbLtVecBE_fold_eq]
  suffices ∀ (zs : List (ℕ × ℕ)) (b0 : QCircuitBuilder) (e l : ℕ),
      qGateInv b0 (zs.foldl qbLtStep (b0, e, l)).1 from this (xs.zip ys) b 1 0
  intro zs; induction zs with
  | nil => intro b0 _ _; exact qGateInv_refl b0
  | cons p zs ih =>
    intro b0 e l
    have hStep : qGateInv b0 (qbLtStep (b0, e, l) p).1 := by
      dsimp only [qbLtStep]
      set r1 := qBuildGateMask b0 p.1 p.1 3
      set r2 := qBuildGateMask r1.1 r1.2 p.2 8
      set r3 := qBuildGateMask r2.1 e r2.2 8
      set r4 := qBuildGateMask r3.1 l r3.2 14
      set r5 := qBuildGateMask r4.1 p.1 p.2 9
      exact qGateInv_trans (qBuildGateMask_gateInv b0 p.1 p.1 3)
        (qGateInv_trans (qBuildGateMask_gateInv r1.1 r1.2 p.2 8)
        (qGateInv_trans (qBuildGateMask_gateInv r2.1 e r2.2 8)
        (qGateInv_trans (qBuildGateMask_gateInv r3.1 l r3.2 14)
        (qGateInv_trans (qBuildGateMask_gateInv r4.1 p.1 p.2 9)
          (qBuildGateMask_gateInv r5.1 e r5.2 8)))))
    exact qGateInv_trans hStep (ih _ _ _)

theorem qAddVecCInBE_gateInv (b : QCircuitBuilder) (xs ys : List ℕ) (cIn : ℕ) :
    qGateInv b (qAddVecCInBE b xs ys cIn).1 := by
  dsimp only [qAddVecCInBE]
  suffices ∀ (zs : List (ℕ × ℕ)) (b0 : QCircuitBuilder) (c : ℕ) (r : List ℕ),
      qGateInv b0 (zs.foldl qbAddStep (b0, c, r)).1 from
    this (xs.zip ys).reverse b cIn []
  intro zs; induction zs with
  | nil => intro b0 _ _; exact qGateInv_refl b0
  | cons p zs ih =>
    intro b0 c r
    have hStep : qGateInv b0 (qbAddStep (b0, c, r) p).1 :=
      qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
        (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
        (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
        (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
        (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
        (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _) (qBuildGateMask_gateInv _ _ _ _))))))
    exact qGateInv_trans hStep (ih _ _ _)

theorem qBuildAddVecBE_gateInv (b : QCircuitBuilder) (xs ys : List ℕ) :
    qGateInv b (qBuildAddVecBE b xs ys).1 := by
  rw [← qAddVecCInBE_zero]; exact qAddVecCInBE_gateInv b xs ys 0

theorem qBuildSubVecBE_gateInv (b : QCircuitBuilder) (xs ys : List ℕ) :
    qGateInv b (qBuildSubVecBE b xs ys).1 := by
  rw [qBuildSubVecBE_eq]
  have h1 : ∀ (zs : List ℕ) (b0 : QCircuitBuilder) (acc : List ℕ),
      qGateInv b0 (zs.foldl qSubNotStep (b0, acc)).1 := by
    intro zs; induction zs with
    | nil => intro b0 _; exact qGateInv_refl b0
    | cons y zs ih =>
      intro b0 acc; exact qGateInv_trans (qBuildGateMask_gateInv b0 y y 3) (ih _ _)
  exact qGateInv_trans (h1 ys b []) (qAddVecCInBE_gateInv _ xs _ 1)

theorem qBuildAddConstBE_gateInv (b : QCircuitBuilder) (xs : List ℕ) (c : ℕ) :
    qGateInv b (qBuildAddConstBE b xs c).1 :=
  qBuildAddVecBE_gateInv b xs _

theorem qBuildMulConstBE_gateInv (b : QCircuitBuilder) (xs : List ℕ) (c : ℕ) :
    qGateInv b (qBuildMulConstBE b xs c).1 := by
  dsimp only [qBuildMulConstBE]
  suffices ∀ (bs : List ℕ) (b0 : QCircuitBuilder) (acc : List ℕ),
      qGateInv b0 (bs.foldl (fun (st : QCircuitBuilder × List ℕ) bit =>
        if c.testBit bit then
          qBuildAddVecBE st.1 st.2 (xs.drop bit ++ List.replicate (min bit xs.length) 0)
        else st) (b0, acc)).1 from this (List.range xs.length) b (List.replicate xs.length 0)
  intro bs; induction bs with
  | nil => intro b0 _; exact qGateInv_refl b0
  | cons bit bs ih =>
    intro b0 acc; simp only [List.foldl_cons]
    split_ifs
    · exact qGateInv_trans (qBuildAddVecBE_gateInv b0 acc _) (ih _ _)
    · exact ih b0 acc

theorem qBuildSelectFromArray_gateInv (b : QCircuitBuilder) (idxBits arr : List ℕ) :
    qGateInv b (qBuildSelectFromArray b idxBits arr).1 := by
  rw [qBuildSelectFromArray_eq]; dsimp only [qBuildSelectFromArray]
  have h1 : ∀ (ps : List (ℕ × ℕ)) (b0 : QCircuitBuilder) (acc : List ℕ),
      qGateInv b0 (ps.foldl (qSelectStep idxBits) (b0, acc)).1 := by
    intro ps; induction ps with
    | nil => intro b0 _; exact qGateInv_refl b0
    | cons p ps ih =>
      intro b0 acc
      have hs : qGateInv b0 (qSelectStep idxBits (b0, acc) p).1 :=
        qGateInv_trans (qBuildEqConstBE_gateInv _ _ _) (qBuildGateMask_gateInv _ _ _ _)
      exact qGateInv_trans hs (ih _ _)
  exact qGateInv_trans (h1 (arr.zipIdx) b []) (qFoldListPure_gateInv _ _ 14 0)

theorem qMaskFold_gateInv (vecW ws : List ℕ) (b : QCircuitBuilder) (initW : ℕ) (is : List ℕ) :
    qGateInv b (is.foldl (qMaskFoldStep vecW ws) (b, initW)).1 := by
  induction is generalizing b initW with
  | nil => exact qGateInv_refl b
  | cons i is ih =>
    have hs : qGateInv b (qMaskFoldStep vecW ws (b, initW) i).1 :=
      qGateInv_trans (qBuildLtVecBE_gateInv b vecW _)
        (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
        (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
        (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _) (qBuildGateMask_gateInv _ _ _ _))))
    exact qGateInv_trans hs (ih _ _)

theorem qEntFold_gateInv (entOff jobSlice : List ℕ) (b : QCircuitBuilder) (js : List ℕ) :
    qGateInv b (js.foldl (qEntStep entOff jobSlice) (b, [])).1 := by
  suffices ∀ (xs : List ℕ) (b0 : QCircuitBuilder) (acc : List ℕ),
      qGateInv b0 (xs.foldl (qEntStep entOff jobSlice) (b0, acc)).1 from this js b []
  intro xs; induction xs with
  | nil => intro b0 _; exact qGateInv_refl b0
  | cons j xs ih =>
    intro b0 acc
    have hs : qGateInv b0 (qEntStep entOff jobSlice (b0, acc) j).1 :=
      qGateInv_trans (qBuildAddConstBE_gateInv _ _ _) (qBuildSelectFromArray_gateInv _ _ _)
    exact qGateInv_trans hs (ih _ _)

theorem qWtFold_gateInv (uKH uWt vWt : List ℕ) (ww0 ww1 : ℕ) (b : QCircuitBuilder)
    (initW : ℕ) (cs : List ℕ) :
    qGateInv b (cs.foldl (qWtStep uKH uWt vWt ww0 ww1) (b, initW)).1 := by
  induction cs generalizing b initW with
  | nil => exact qGateInv_refl b
  | cons c cs ih =>
    have hs : qGateInv b (qWtStep uKH uWt vWt ww0 ww1 (b, initW) c).1 :=
      qGateInv_trans (qBuildEqConstBE_gateInv _ _ _)
        (qGateInv_trans (qBuildMux_gateInv _ _ _ _)
        (qGateInv_trans (qBuildMux_gateInv _ _ _ _)
        (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
        (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
        (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _) (qBuildGateMask_gateInv _ _ _ _))))))
    exact qGateInv_trans hs (ih _ _)

theorem qStepHeadCore_gateInv (b : QCircuitBuilder) (posW maxW nextW zeroW oneW : List ℕ)
    (m0 m1 : ℕ) : qGateInv b (qStepHeadCore b posW maxW nextW zeroW oneW m0 m1).1 := by
  dsimp only [qStepHeadCore]
  exact qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
    (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
    (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
    (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
    (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
    (qGateInv_trans (qBuildLtVecBE_gateInv _ _ _)
    (qGateInv_trans (qBuildLtVecBE_gateInv _ _ _)
    (qGateInv_trans (qBuildSubVecBE_gateInv _ _ _)
    (qGateInv_trans (qAddVecCInBE_gateInv _ _ _ _)
    (qGateInv_trans (qBuildEqVec_gateInv _ _ _)
    (qGateInv_trans (qBuildEqVec_gateInv _ _ _)
    (qGateInv_trans (qBuildEqVec_gateInv _ _ _)
    (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
    (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
    (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
    (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
    (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
    (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
    (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
    (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
    (qBuildGateMask_gateInv _ _ _ _))))))))))))))))))))

theorem qTapeSymCore_gateInv (b : QCircuitBuilder) (posW maxW oneW hdrW tapeSlice : List ℕ)
    (useHdr : Bool) : qGateInv b (qTapeSymCore b posW maxW oneW hdrW tapeSlice useHdr).1 := by
  dsimp only [qTapeSymCore]
  have h8 : ∀ b6 b7 : QCircuitBuilder, qGateInv b7
      (if useHdr then qAddVecCInBE b7 hdrW (qBuildSubVecBE b6 posW oneW).2 0
       else (b7, (qBuildSubVecBE b6 posW oneW).2)).1 := by
    intro b6 b7; cases useHdr
    · exact qGateInv_refl b7
    · exact qAddVecCInBE_gateInv b7 hdrW _ 0
  exact qGateInv_trans (qBuildEqConstBE_gateInv _ _ _)
    (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
    (qGateInv_trans (qBuildLtVecBE_gateInv _ _ _)
    (qGateInv_trans (qBuildEqVec_gateInv _ _ _)
    (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
    (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
    (qGateInv_trans (qBuildSubVecBE_gateInv _ _ _)
    (qGateInv_trans (h8 _ _)
    (qGateInv_trans (qBuildSelectFromArray_gateInv _ _ _)
    (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
    (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
    (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
    (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
    (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
      (qBuildGateMask_gateInv _ _ _ _))))))))))))))

/-- Pure phase decomposition of `buildQStepCircuit` matching the compiled `MiniCEK` steps. -/
def qbP2Pure (k : ℕ) : QCircuitBuilder × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
  let initW := (List.range lHalf).map (2 + ·)
  let pad : List ℕ → List ℕ := fun xs => List.replicate (bw - xs.length) 0 ++ xs
  let jobSlice := (initW.drop 0).take k
  let yVec := (initW.drop k).take k
  let _uSlice := (initW.drop (2 * k)).take cfgBits
  let vSlice := (initW.drop (2 * k + cfgBits)).take cfgBits
  let vProg := (initW.drop 0).take lQ
  let dLen := (initW.drop lQ).take lQ
  let hLen := (initW.drop (2 * lQ)).take lQ
  let vProgW := pad vProg
  let dLenW := pad dLen
  let hLenW := pad hLen
  let vec0 := qBuildConstVecBE bw 0
  let vecKP1 := qBuildConstVecBE bw (k + 1)
  let b0 : QCircuitBuilder := ⟨2 + lHalf, []⟩
  let kGe2 := if k < 2 then 0 else 1
  let (b2, vPos) := qBuildLtVecBE b0 vec0 vProgW
  let (b3, vLeK) := qBuildLtVecBE b2 vProgW vecKP1
  let (b4, dLeK) := qBuildLtVecBE b3 dLenW vecKP1
  let (b5, hLeK) := qBuildLtVecBE b4 hLenW vecKP1
  let (b6, v48) := qBuildMulConstBE b5 vProgW (48 * (8 + lQ))
  let (b7, hdrW) := qBuildAddConstBE b6 v48 (3 * lQ)
  let (b8, totW) := qAddVecCInBE b7 hdrW dLenW 0
  let (b9, totLeK) := qBuildLtVecBE b8 totW vecKP1
  let (b10, padOk) := (List.range k).foldl (qMaskFoldStep totW jobSlice) (b9, 1)
  let (b11, yMaskOk) := (List.range k).foldl (qMaskFoldStep hLenW yVec) (b10, 1)
  let (b12, hdrOk) := qFoldListPure b11
    [kGe2, vPos, vLeK, dLeK, hLeK, totLeK, padOk, yMaskOk] 8 1
  let cfgSink := [1] ++ List.replicate (cfgBits - 1) 0
  let (b13, vIsSink) := qBuildEqVec b12 vSlice cfgSink
  let uSt := (initW.drop (2 * k + 1)).take lQ
  let (b14, uStEqV) := qBuildEqVec b13 uSt vProg
  let uClkOff := 1 + 4 * lQ + 2 * (k + 1)
  let uClk := (initW.drop (2 * k + uClkOff)).take (k + 1)
  let (b14a, nuClk0) := qBuildGateMask b14 (uClk.getD 0 0) (uClk.getD 0 0) 3
  let (b14b, uClkLowZero) := qBuildEqConstBE b14a (uClk.drop 1) 0
  let (b14c, uClkLePow) := qBuildGateMask b14b nuClk0 uClkLowZero 14
  let (b14d, uAccOk) := qBuildGateMask b14c uStEqV uClkLePow 8
  let uHalt := initW.getD (2 * k) 0
  let vHalt := initW.getD (2 * k + cfgBits) 0
  let (b15, isAcceptLike) := qBuildGateMask b14d uHalt uAccOk 14
  let (b16, acceptStepOk) := qBuildGateMask b15 isAcceptLike vIsSink 8
  let uStW := pad uSt
  let (b17, uStLtV) := qBuildLtVecBE b16 uStW vProgW
  let (b18, nuHalt) := qBuildGateMask b17 uHalt uHalt 3
  let (b19, nvHalt) := qBuildGateMask b18 vHalt vHalt 3
  let (b20, canStep) := qFoldListPure b19 [nuHalt, nvHalt, uStLtV] 8 1
  (b20, hdrOk, acceptStepOk, canStep, nuClk0, hdrW, uStW)

def qbP3Pure (k : ℕ) (b20 : QCircuitBuilder) (hdrW uStW : List ℕ) :
    QCircuitBuilder × ℕ × List ℕ :=
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
  let initW := (List.range lHalf).map (2 + ·)
  let pad : List ℕ → List ℕ := fun xs => List.replicate (bw - xs.length) 0 ++ xs
  let jobSlice := (initW.drop 0).take k
  let yVec := (initW.drop k).take k
  let dLenW := pad ((initW.drop lQ).take lQ)
  let uDHW := pad ((initW.drop (2 * k + 1 + lQ)).take lQ)
  let uWHW := pad ((initW.drop (2 * k + 1 + 2 * lQ)).take lQ)
  let uKHW := pad ((initW.drop (2 * k + 1 + 3 * lQ)).take lQ)
  let vec1 := qBuildConstVecBE bw 1
  let vecK := qBuildConstVecBE bw k
  let wtHiArr := (List.range (k + 1)).map fun c => 2 + 2 * k + 1 + 4 * lQ + 2 * c
  let wtLoArr := (List.range (k + 1)).map fun c => 2 + 2 * k + 1 + 4 * lQ + (2 * c + 1)
  let (b35, dsHi, dsLo) := qTapeSymCore b20 uDHW dLenW vec1 hdrW jobSlice true
  let (b49, wsHi, wsLo) := qTapeSymCore b35 uWHW vecK vec1 hdrW yVec false
  let (b50, wksHi) := qBuildSelectFromArray b49 uKHW wtHiArr
  let (b51, wksLo) := qBuildSelectFromArray b50 uKHW wtLoArr
  let (b52, wkValid1) := qBuildGateMask b51 wksHi wksLo 8
  let (b53, wkValid) := qBuildGateMask b52 wkValid1 wkValid1 3
  let (b54, st48) := qBuildMulConstBE b53 uStW 48
  let (b55, ds12) := qBuildMulConstBE b54 (pad [dsHi, dsLo]) 12
  let (b56, ws3) := qBuildMulConstBE b55 (pad [wsHi, wsLo]) 3
  let (b57, e1) := qAddVecCInBE b56 st48 ds12 0
  let (b58, e2) := qAddVecCInBE b57 e1 ws3 0
  let (b59, entIdx) := qAddVecCInBE b58 e2 (pad [wksHi, wksLo]) 0
  let (b60, entMul) := qBuildMulConstBE b59 entIdx (8 + lQ)
  let (b61, entOff) := qBuildAddConstBE b60 entMul (3 * lQ)
  (b61, wkValid, entOff)

def qbP4Pure (k : ℕ) (b61 : QCircuitBuilder)
    (hdrOk acceptStepOk canStep nuClk0 wkValid : ℕ) (entOff : List ℕ) :
    QCircuitBuilder × ℕ :=
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
  let initW := (List.range lHalf).map (2 + ·)
  let pad : List ℕ → List ℕ := fun xs => List.replicate (bw - xs.length) 0 ++ xs
  let jobSlice := (initW.drop 0).take k
  let vProgW := pad ((initW.drop 0).take lQ)
  let dLenW := pad ((initW.drop lQ).take lQ)
  let vec0 := qBuildConstVecBE bw 0
  let vec1 := qBuildConstVecBE bw 1
  let vecK := qBuildConstVecBE bw k
  let vecKP1 := qBuildConstVecBE bw (k + 1)
  let uDHW := pad ((initW.drop (2 * k + 1 + lQ)).take lQ)
  let uWHW := pad ((initW.drop (2 * k + 1 + 2 * lQ)).take lQ)
  let uKHW := pad ((initW.drop (2 * k + 1 + 3 * lQ)).take lQ)
  let vSt := (initW.drop (2 * k + cfgBits + 1)).take lQ
  let vDHW := pad ((initW.drop (2 * k + cfgBits + 1 + lQ)).take lQ)
  let vWHW := pad ((initW.drop (2 * k + cfgBits + 1 + 2 * lQ)).take lQ)
  let vKHW := pad ((initW.drop (2 * k + cfgBits + 1 + 3 * lQ)).take lQ)
  let uWt := (initW.drop (2 * k + 1 + 4 * lQ)).take (2 * (k + 1))
  let vWt := (initW.drop (2 * k + cfgBits + 1 + 4 * lQ)).take (2 * (k + 1))
  let uClkOff := 1 + 4 * lQ + 2 * (k + 1)
  let uClk := (initW.drop (2 * k + uClkOff)).take (k + 1)
  let vClk := (initW.drop (2 * k + cfgBits + uClkOff)).take (k + 1)
  let (b62, entBits) := (List.range (8 + lQ)).foldl (qEntStep entOff jobSlice) (b61, [])
  let nb := fun bi x y =>
    let (bi1, xy) := qBuildGateMask bi x y 8
    qBuildGateMask bi1 xy xy 3
  let (b63, wwOk) := nb b62 (entBits.getD 0 0) (entBits.getD 1 0)
  let (b64, mdOk) := nb b63 (entBits.getD 2 0) (entBits.getD 3 0)
  let (b65, mwOk) := nb b64 (entBits.getD 4 0) (entBits.getD 5 0)
  let (b66, mkOk) := nb b65 (entBits.getD 6 0) (entBits.getD 7 0)
  let (b67, vp2) := qBuildAddConstBE b66 vProgW 2
  let nsSlice := (entBits.drop 8).take lQ
  let (b68, nsOk) := qBuildLtVecBE b67 (pad nsSlice) vp2
  let (b69, vStOk) := qBuildEqVec b68 vSt nsSlice
  let (b70, dMax) := qBuildAddConstBE b69 dLenW 1
  let (b71, dhOk) :=
    qStepHeadCore b70 uDHW dMax vDHW vec0 vec1 (entBits.getD 2 0) (entBits.getD 3 0)
  let (b72, whOk) :=
    qStepHeadCore b71 uWHW vecKP1 vWHW vec0 vec1 (entBits.getD 4 0) (entBits.getD 5 0)
  let (b73, khOk) :=
    qStepHeadCore b72 uKHW vecK vKHW vec0 vec1 (entBits.getD 6 0) (entBits.getD 7 0)
  let (b74, wtOk) := (List.range (k + 1)).foldl
    (qWtStep uKHW uWt vWt (entBits.getD 0 0) (entBits.getD 1 0)) (b73, 1)
  let (b74a, uClkP1) := qBuildAddConstBE b74 uClk 1
  let (b74b, vClkEq) := qBuildEqVec b74a vClk uClkP1
  let (b74c, clkStepOk) := qBuildGateMask b74b nuClk0 vClkEq 8
  let (b75, realStepOk) := qFoldListPure b74c
    [canStep, clkStepOk, wkValid, wwOk, mdOk, mwOk, mkOk, nsOk, vStOk, dhOk, whOk, khOk, wtOk]
    8 1
  let (b76, stepOrAccept) := qBuildGateMask b75 acceptStepOk realStepOk 14
  qBuildGateMask b76 hdrOk stepOrAccept 8

private theorem list_foldl_eq_of_mem {α β : Type} (xs : List β) (init : α) (f g : α → β → α)
    (h : ∀ a b, b ∈ xs → f a b = g a b) : xs.foldl f init = xs.foldl g init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [h init x List.mem_cons_self]
    exact ih _ fun a b hb => h a b (List.mem_cons_of_mem x hb)

private theorem initSlice_eq_map (n a len : ℕ) (h : a + len ≤ n) :
    ((((List.range n).map (2 + ·)).drop a).take len) = (List.range len).map (2 + a + ·) := by
  refine List.ext_getElem (by simp [List.length_take]; omega) fun j hj1 hj2 => ?_
  simp only [List.length_map, List.length_range] at hj2
  simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
  omega

private theorem entSlice_drop_take (xs : List ℕ) (len : ℕ) (hl : xs.length = 8 + len) :
    (List.range len).map (fun i => xs.getD (8 + i) 0) = (xs.drop 8).take len := by
  refine List.ext_getElem (by simp [List.length_take]; omega) fun j hj1 hj2 => ?_
  simp only [List.length_map, List.length_range] at hj1
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem_take, List.getElem_drop]
  rw [List.getElem?_eq_getElem (by omega)]; rfl

attribute [local irreducible] qBuildLtVecBE qBuildMulConstBE qBuildAddConstBE
  qBuildAddVecBE qAddVecCInBE qBuildEqConstBE qBuildEqVec qBuildGateMask
  qBuildSubVecBE qFoldListPure qBuildSelectFromArray qBuildAnd qBuildOr
  qBuildNot qBuildAndList qBuildMux qBuildEq qBuildConstVecBE
  qTapeSymCore qStepHeadCore qMaskFoldStep qWtStep in
theorem buildQStepCircuit_eq_phases (k : ℕ) :
    buildQStepCircuit k =
      let p2 := qbP2Pure k
      let p3 := qbP3Pure k p2.1 p2.2.2.2.2.2.1 p2.2.2.2.2.2.2
      let p4 := qbP4Pure k p3.1 p2.2.1 p2.2.2.1 p2.2.2.2.1 p2.2.2.2.2.1 p3.2.1 p3.2.2
      (p4.1.gates, p4.2) := by
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 2 * (k + 1) + (k + 1)
  have hcfgEq : 1 + 4 * lQ + 3 * (k + 1) = cfgBits := by dsimp only [cfgBits]; omega
  let lHalf := 2 * k + 3 * cfgBits
  let jobW : ℕ → ℕ := fun i => 2 + i
  let yW : ℕ → ℕ := fun i => 2 + k + i
  let uBase := 2 + 2 * k
  let vBase := 2 + 2 * k + cfgBits
  let jobSlice := (List.range k).map jobW
  let uSlice := (List.range cfgBits).map fun i => uBase + i
  let vSlice := (List.range cfgBits).map fun i => vBase + i
  let vProg := (List.range lQ).map jobW
  let dLen := (List.range lQ).map fun i => jobW (lQ + i)
  let hLen := (List.range lQ).map fun i => jobW (2 * lQ + i)
  let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
  let padBE : List ℕ → List ℕ := fun xs => List.replicate (bw - xs.length) 0 ++ xs
  let vProgW := padBE vProg
  let dLenW := padBE dLen
  let hLenW := padBE hLen
  let kVec := qBuildConstVecBE bw k
  let oneVec := qBuildConstVecBE bw 1
  let uHalt := uSlice.getD 0 0
  let uSt := (List.range lQ).map fun i => uSlice.getD (1 + i) 0
  let uDH := (List.range lQ).map fun i => uSlice.getD (1 + lQ + i) 0
  let uWH := (List.range lQ).map fun i => uSlice.getD (1 + 2 * lQ + i) 0
  let uKH := (List.range lQ).map fun i => uSlice.getD (1 + 3 * lQ + i) 0
  let uWt : ℕ → ℕ := fun idx => uSlice.getD (1 + 4 * lQ + idx) 0
  let uClkOff := 1 + 4 * lQ + 2 * (k + 1)
  let uClk := (List.range (k + 1)).map fun i => uSlice.getD (uClkOff + i) 0
  let vHalt := vSlice.getD 0 0
  let vSt := (List.range lQ).map fun i => vSlice.getD (1 + i) 0
  let vDH := (List.range lQ).map fun i => vSlice.getD (1 + lQ + i) 0
  let vWH := (List.range lQ).map fun i => vSlice.getD (1 + 2 * lQ + i) 0
  let vKH := (List.range lQ).map fun i => vSlice.getD (1 + 3 * lQ + i) 0
  let vWt : ℕ → ℕ := fun idx => vSlice.getD (1 + 4 * lQ + idx) 0
  let vClk := (List.range (k + 1)).map fun i => vSlice.getD (uClkOff + i) 0
  let uDHW := padBE uDH
  let uWHW := padBE uWH
  let uKHW := padBE uKH
  let b0 : QCircuitBuilder := ⟨2 + lHalf, []⟩
  let _p_b1 := if k < 2 then (b0, 0) else (b0, 1)
  let b1 := _p_b1.1
  let kGe2 := _p_b1.2
  let _p_b2 := qBuildLtVecBE b1 (qBuildConstVecBE bw 0) vProgW
  let b2 := _p_b2.1
  let vPos := _p_b2.2
  let _p_b3 := qBuildLtVecBE b2 vProgW (qBuildConstVecBE bw (k + 1))
  let b3 := _p_b3.1
  let vLeK := _p_b3.2
  let _p_b4 := qBuildLtVecBE b3 dLenW (qBuildConstVecBE bw (k + 1))
  let b4 := _p_b4.1
  let dLeK := _p_b4.2
  let _p_b5 := qBuildLtVecBE b4 hLenW (qBuildConstVecBE bw (k + 1))
  let b5 := _p_b5.1
  let hLeK := _p_b5.2
  let _p_b6 := qBuildMulConstBE b5 vProgW (48 * (8 + lQ))
  let b6 := _p_b6.1
  let v48 := _p_b6.2
  let _p_b7 := qBuildAddConstBE b6 v48 (3 * lQ)
  let b7 := _p_b7.1
  let hdrW := _p_b7.2
  let _p_b8 := qBuildAddVecBE b7 hdrW dLenW
  let b8 := _p_b8.1
  let totW := _p_b8.2
  let _p_b9 := qBuildLtVecBE b8 totW (qBuildConstVecBE bw (k + 1))
  let b9 := _p_b9.1
  let totLeK := _p_b9.2
  let _p_b10 := (List.range k).foldl (fun (acc : QCircuitBuilder × ℕ) i =>
    let (bi, iGeTot) := qBuildLtVecBE acc.1 totW (qBuildConstVecBE bw (i + 1))
    let (bi2, nj) := qBuildNot bi (jobW i)
    let (bi3, niGe) := qBuildNot bi2 iGeTot
    let (bi4, okI) := qBuildOr bi3 niGe nj
    let (bi5, okAll) := qBuildAnd bi4 acc.2 okI
    (bi5, okAll)) (b9, 1)
  let b10 := _p_b10.1
  let padOk := _p_b10.2
  let _p_b11 := (List.range k).foldl (fun (acc : QCircuitBuilder × ℕ) j =>
    let (bi, jGeH) := qBuildLtVecBE acc.1 hLenW (qBuildConstVecBE bw (j + 1))
    let (bi2, ny) := qBuildNot bi (yW j)
    let (bi3, njGe) := qBuildNot bi2 jGeH
    let (bi4, okJ) := qBuildOr bi3 njGe ny
    let (bi5, okAll) := qBuildAnd bi4 acc.2 okJ
    (bi5, okAll)) (b10, 1)
  let b11 := _p_b11.1
  let yMaskOk := _p_b11.2
  let _p_b12 := qBuildAndList b11 [kGe2, vPos, vLeK, dLeK, hLeK, totLeK, padOk, yMaskOk]
  let b12 := _p_b12.1
  let hdrOk := _p_b12.2
  let cfgSinkVec := [1] ++ List.replicate (cfgBits - 1) 0
  let _p_b13 := qBuildEqVec b12 vSlice cfgSinkVec
  let b13 := _p_b13.1
  let vIsSink := _p_b13.2
  let _p_b14 := qBuildEqVec b13 uSt vProg
  let b14 := _p_b14.1
  let uStEqV := _p_b14.2
  let _p_b14a := qBuildNot b14 (uClk.getD 0 0)
  let b14a := _p_b14a.1
  let nuClk0 := _p_b14a.2
  let _p_b14b := qBuildEqConstBE b14a (uClk.drop 1) 0
  let b14b := _p_b14b.1
  let uClkLowZero := _p_b14b.2
  let _p_b14c := qBuildOr b14b nuClk0 uClkLowZero
  let b14c := _p_b14c.1
  let uClkLePow := _p_b14c.2
  let _p_b14d := qBuildAnd b14c uStEqV uClkLePow
  let b14d := _p_b14d.1
  let uAccOk := _p_b14d.2
  let _p_b15 := qBuildOr b14d uHalt uAccOk
  let b15 := _p_b15.1
  let isAcceptLike := _p_b15.2
  let _p_b16 := qBuildAnd b15 isAcceptLike vIsSink
  let b16 := _p_b16.1
  let acceptStepOk := _p_b16.2
  let uStW := padBE uSt
  let _p_b17 := qBuildLtVecBE b16 uStW vProgW
  let b17 := _p_b17.1
  let uStLtV := _p_b17.2
  let _p_b18 := qBuildNot b17 uHalt
  let b18 := _p_b18.1
  let nuHalt := _p_b18.2
  let _p_b19 := qBuildNot b18 vHalt
  let b19 := _p_b19.1
  let nvHalt := _p_b19.2
  let _p_b20 := qBuildAndList b19 [nuHalt, nvHalt, uStLtV]
  let b20 := _p_b20.1
  let canStep := _p_b20.2
  let F2 : QCircuitBuilder × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
    (b20, hdrOk, acceptStepOk, canStep, nuClk0, hdrW, uStW)
  let readTape : QCircuitBuilder → List ℕ → List ℕ → (ℕ → ℕ) → QCircuitBuilder × ℕ × ℕ :=
    fun bi posW lenW tapeAt =>
      let (bi1, pos0) := qBuildEqConstBE bi posW 0
      let (bi2, posLeLen) := qBuildLtVecBE bi1 posW lenW
      let (bi3, notPos0) := qBuildNot bi2 pos0
      let (bi4, inBody) := qBuildAnd bi3 notPos0 posLeLen
      let (bi5, posM1) := qBuildSubVecBE bi4 posW oneVec
      let (bi6, bitAt) := tapeAt 0 |> fun _ =>
        let ws := (List.range k).map tapeAt
        qBuildSelectFromArray bi5 posM1 ws
      let (bi7, isRight) := qBuildNot bi6 posLeLen
      let (bi8, symHi) := qBuildOr bi7 isRight (0)
      let (bi9, bodyBit0) := qBuildAnd bi8 inBody bitAt
      let (bi10, nBitAt) := qBuildNot bi9 bitAt
      let (bi11, bodyBit1) := qBuildAnd bi10 inBody nBitAt
      let (bi12, s0) := qBuildOr bi11 isRight bodyBit0
      let (bi13, s1) := qBuildOr bi12 isRight bodyBit1
      let _ := symHi
      (bi13, s0, s1)
  let stepHeadCheck : QCircuitBuilder → List ℕ → List ℕ → List ℕ → ℕ → ℕ →
      QCircuitBuilder × ℕ := fun bi posW maxW nextW m0 m1 =>
    let (bi1, nm0) := qBuildNot bi m0
    let (bi2, nm1) := qBuildNot bi1 m1
    let (bi3, isLeft) := qBuildAnd bi2 nm0 nm1
    let (bi4, isStay) := qBuildAnd bi3 nm0 m1
    let (bi5, isRight) := qBuildAnd bi4 m0 nm1
    let (bi6, posGt0) := qBuildLtVecBE bi5 (qBuildConstVecBE bw 0) posW
    let (bi7, posLtMax) := qBuildLtVecBE bi6 posW maxW
    let (bi8, pM1) := qBuildSubVecBE bi7 posW oneVec
    let (bi9, pP1) := qBuildAddVecBE bi8 posW oneVec
    let (bi10, eqPM1) := qBuildEqVec bi9 nextW pM1
    let (bi11, eqStay) := qBuildEqVec bi10 nextW posW
    let (bi12, eqPP1) := qBuildEqVec bi11 nextW pP1
    let (bi13, okL) := qBuildAndList bi12 [isLeft, posGt0, eqPM1]
    let (bi14, okS) := qBuildAnd bi13 isStay eqStay
    let (bi15, okR) := qBuildAndList bi14 [isRight, posLtMax, eqPP1]
    let (bi16, okLS) := qBuildOr bi15 okL okS
    qBuildOr bi16 okLS okR
  let _p_b21 := qBuildEqConstBE b20 uDHW 0
  let b21 := _p_b21.1
  let dPos0 := _p_b21.2
  let _p_b22 := qBuildNot b21 dPos0
  let b22 := _p_b22.1
  let ndPos0 := _p_b22.2
  let _p_b23 := qBuildLtVecBE b22 uDHW dLenW
  let b23 := _p_b23.1
  let dLe := _p_b23.2
  let _p_b24 := qBuildEqVec b23 uDHW dLenW
  let b24 := _p_b24.1
  let dEq := _p_b24.2
  let _p_b25 := qBuildOr b24 dLe dEq
  let b25 := _p_b25.1
  let dLeEq := _p_b25.2
  let _p_b26 := qBuildAnd b25 ndPos0 dLeEq
  let b26 := _p_b26.1
  let dInBody := _p_b26.2
  let _p_b27 := qBuildSubVecBE b26 uDHW oneVec
  let b27 := _p_b27.1
  let dSub1 := _p_b27.2
  let _p_b28 := qBuildAddVecBE b27 hdrW dSub1
  let b28 := _p_b28.1
  let dIdx := _p_b28.2
  let _p_b29 := qBuildSelectFromArray b28 dIdx jobSlice
  let b29 := _p_b29.1
  let dBit := _p_b29.2
  let _p_b30 := qBuildNot b29 dBit
  let b30 := _p_b30.1
  let ndBit := _p_b30.2
  let _p_b31 := qBuildNot b30 dLeEq
  let b31 := _p_b31.1
  let ndLeEq := _p_b31.2
  let _p_b32 := qBuildAnd b31 dInBody dBit
  let b32 := _p_b32.1
  let dBody1 := _p_b32.2
  let _p_b33 := qBuildAnd b32 dInBody ndBit
  let b33 := _p_b33.1
  let dBody0 := _p_b33.2
  let _p_b34 := qBuildOr b33 ndLeEq dBody1
  let b34 := _p_b34.1
  let dsHi := _p_b34.2
  let _p_b35 := qBuildOr b34 ndLeEq dBody0
  let b35 := _p_b35.1
  let dsLo := _p_b35.2
  let _p_b36 := qBuildEqConstBE b35 uWHW 0
  let b36 := _p_b36.1
  let wPos0 := _p_b36.2
  let _p_b37 := qBuildNot b36 wPos0
  let b37 := _p_b37.1
  let nwPos0 := _p_b37.2
  let _p_b38 := qBuildLtVecBE b37 uWHW kVec
  let b38 := _p_b38.1
  let wLe := _p_b38.2
  let _p_b39 := qBuildEqVec b38 uWHW kVec
  let b39 := _p_b39.1
  let wEq := _p_b39.2
  let _p_b40 := qBuildOr b39 wLe wEq
  let b40 := _p_b40.1
  let wLeEq := _p_b40.2
  let _p_b41 := qBuildAnd b40 nwPos0 wLeEq
  let b41 := _p_b41.1
  let wInBody := _p_b41.2
  let _p_b42 := qBuildSubVecBE b41 uWHW oneVec
  let b42 := _p_b42.1
  let wSub1 := _p_b42.2
  let yVec := (List.range k).map yW
  let _p_b43 := qBuildSelectFromArray b42 wSub1 yVec
  let b43 := _p_b43.1
  let wBit := _p_b43.2
  let _p_b44 := qBuildNot b43 wBit
  let b44 := _p_b44.1
  let nwBit := _p_b44.2
  let _p_b45 := qBuildNot b44 wLeEq
  let b45 := _p_b45.1
  let nwLeEq := _p_b45.2
  let _p_b46 := qBuildAnd b45 wInBody wBit
  let b46 := _p_b46.1
  let wBody1 := _p_b46.2
  let _p_b47 := qBuildAnd b46 wInBody nwBit
  let b47 := _p_b47.1
  let wBody0 := _p_b47.2
  let _p_b48 := qBuildOr b47 nwLeEq wBody1
  let b48 := _p_b48.1
  let wsHi := _p_b48.2
  let _p_b49 := qBuildOr b48 nwLeEq wBody0
  let b49 := _p_b49.1
  let wsLo := _p_b49.2
  let _ := readTape
  let wtHiArr := (List.range (k + 1)).map fun c => uWt (2 * c)
  let wtLoArr := (List.range (k + 1)).map fun c => uWt (2 * c + 1)
  let _p_b50 := qBuildSelectFromArray b49 uKHW wtHiArr
  let b50 := _p_b50.1
  let wksHi := _p_b50.2
  let _p_b51 := qBuildSelectFromArray b50 uKHW wtLoArr
  let b51 := _p_b51.1
  let wksLo := _p_b51.2
  let _p_b52 := qBuildAnd b51 wksHi wksLo
  let b52 := _p_b52.1
  let wkValid1 := _p_b52.2
  let _p_b53 := qBuildNot b52 wkValid1
  let b53 := _p_b53.1
  let wkValid := _p_b53.2
  let _p_b54 := qBuildMulConstBE b53 uStW 48
  let b54 := _p_b54.1
  let st48 := _p_b54.2
  let dsVec := List.replicate (bw - 2) 0 ++ [dsHi, dsLo]
  let wsVec := List.replicate (bw - 2) 0 ++ [wsHi, wsLo]
  let _p_b55 := qBuildMulConstBE b54 dsVec 12
  let b55 := _p_b55.1
  let ds12 := _p_b55.2
  let _p_b56 := qBuildMulConstBE b55 wsVec 3
  let b56 := _p_b56.1
  let ws3 := _p_b56.2
  let wksVec := List.replicate (bw - 2) 0 ++ [wksHi, wksLo]
  let _p_b57 := qBuildAddVecBE b56 st48 ds12
  let b57 := _p_b57.1
  let e1 := _p_b57.2
  let _p_b58 := qBuildAddVecBE b57 e1 ws3
  let b58 := _p_b58.1
  let e2 := _p_b58.2
  let _p_b59 := qBuildAddVecBE b58 e2 wksVec
  let b59 := _p_b59.1
  let entIdx := _p_b59.2
  let _p_b60 := qBuildMulConstBE b59 entIdx (8 + lQ)
  let b60 := _p_b60.1
  let entMul := _p_b60.2
  let _p_b61 := qBuildAddConstBE b60 entMul (3 * lQ)
  let b61 := _p_b61.1
  let entOff := _p_b61.2
  let _p_b62 := (List.range (8 + lQ)).foldl
    (fun (acc : QCircuitBuilder × List ℕ) j =>
      let (bi, offJ) := qBuildAddConstBE acc.1 entOff j
      let (bi2, bitJ) := qBuildSelectFromArray bi offJ jobSlice
      (bi2, acc.2 ++ [bitJ])) (b61, [])
  let b62 := _p_b62.1
  let entBits := _p_b62.2
  let ww0 := entBits.getD 0 0
  let ww1 := entBits.getD 1 0
  let md0 := entBits.getD 2 0
  let md1 := entBits.getD 3 0
  let mw0 := entBits.getD 4 0
  let mw1 := entBits.getD 5 0
  let mk0 := entBits.getD 6 0
  let mk1 := entBits.getD 7 0
  let nsSlice := (List.range lQ).map fun i => entBits.getD (8 + i) 0
  let notBoth : QCircuitBuilder → ℕ → ℕ → QCircuitBuilder × ℕ := fun bi x y =>
    let (bi1, xy) := qBuildAnd bi x y
    qBuildNot bi1 xy
  let _p_b63 := notBoth b62 ww0 ww1
  let b63 := _p_b63.1
  let wwOk := _p_b63.2
  let _p_b64 := notBoth b63 md0 md1
  let b64 := _p_b64.1
  let mdOk := _p_b64.2
  let _p_b65 := notBoth b64 mw0 mw1
  let b65 := _p_b65.1
  let mwOk := _p_b65.2
  let _p_b66 := notBoth b65 mk0 mk1
  let b66 := _p_b66.1
  let mkOk := _p_b66.2
  let _p_b67 := qBuildAddConstBE b66 vProgW 2
  let b67 := _p_b67.1
  let vp2 := _p_b67.2
  let _p_b68 := qBuildLtVecBE b67 (padBE nsSlice) vp2
  let b68 := _p_b68.1
  let nsOk := _p_b68.2
  let _p_b69 := qBuildEqVec b68 vSt nsSlice
  let b69 := _p_b69.1
  let vStOk := _p_b69.2
  let _p_b70 := qBuildAddConstBE b69 dLenW 1
  let b70 := _p_b70.1
  let dMax := _p_b70.2
  let _p_b71 := stepHeadCheck b70 uDHW dMax (padBE vDH) md0 md1
  let b71 := _p_b71.1
  let dhOk := _p_b71.2
  let _p_b72 := stepHeadCheck b71 uWHW (qBuildConstVecBE bw (k + 1)) (padBE vWH) mw0 mw1
  let b72 := _p_b72.1
  let whOk := _p_b72.2
  let _p_b73 := stepHeadCheck b72 uKHW kVec (padBE vKH) mk0 mk1
  let b73 := _p_b73.1
  let khOk := _p_b73.2
  let _p_b74 := (List.range (k + 1)).foldl (fun (acc : QCircuitBuilder × ℕ) c =>
    let (bi1, atKh) := qBuildEqConstBE acc.1 uKHW c
    let (bi2, expHi) := qBuildMux bi1 atKh ww0 (uWt (2 * c))
    let (bi3, expLo) := qBuildMux bi2 atKh ww1 (uWt (2 * c + 1))
    let (bi4, okHi) := qBuildEq bi3 (vWt (2 * c)) expHi
    let (bi5, okLo) := qBuildEq bi4 (vWt (2 * c + 1)) expLo
    let (bi6, okC) := qBuildAnd bi5 okHi okLo
    let (bi7, okAll) := qBuildAnd bi6 acc.2 okC
    (bi7, okAll)) (b73, 1)
  let b74 := _p_b74.1
  let wtOk := _p_b74.2
  let _p_b74a := qBuildAddConstBE b74 uClk 1
  let b74a := _p_b74a.1
  let uClkP1 := _p_b74a.2
  let _p_b74b := qBuildEqVec b74a vClk uClkP1
  let b74b := _p_b74b.1
  let vClkEq := _p_b74b.2
  let _p_b74c := qBuildAnd b74b nuClk0 vClkEq
  let b74c := _p_b74c.1
  let clkStepOk := _p_b74c.2
  let _p_b75 := qBuildAndList b74c
    [canStep, clkStepOk, wkValid, wwOk, mdOk, mwOk, mkOk, nsOk, vStOk, dhOk, whOk, khOk,
     wtOk]
  let b75 := _p_b75.1
  let realStepOk := _p_b75.2
  let _p_b76 := qBuildOr b75 acceptStepOk realStepOk
  let b76 := _p_b76.1
  let stepOrAccept := _p_b76.2
  let _p_b77 := qBuildAnd b76 hdrOk stepOrAccept
  let b77 := _p_b77.1
  let outW := _p_b77.2
  have hLHS : buildQStepCircuit k = (b77.gates, outW) := by
    unfold buildQStepCircuit
    try extract_lets
    rename_i _nb _shc
    rewrite [show _nb = notBoth from rfl, show _shc = stepHeadCheck from rfl]
    clear _nb _shc
    conv_lhs =>
      tactic =>
        rcases _xh : (if k < 2 then (b0, 0) else (b0, 1)) with ⟨_xa, _xc⟩
        rewrite [show _xa = b1 from (congrArg Prod.fst _xh).symm,
          show _xc = kGe2 from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildLtVecBE b1 (qBuildConstVecBE bw 0) vProgW with ⟨_xa, _xc⟩
        rewrite [show _xa = b2 from (congrArg Prod.fst _xh).symm,
          show _xc = vPos from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildLtVecBE b2 vProgW (qBuildConstVecBE bw (k + 1)) with ⟨_xa, _xc⟩
        rewrite [show _xa = b3 from (congrArg Prod.fst _xh).symm,
          show _xc = vLeK from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildLtVecBE b3 dLenW (qBuildConstVecBE bw (k + 1)) with ⟨_xa, _xc⟩
        rewrite [show _xa = b4 from (congrArg Prod.fst _xh).symm,
          show _xc = dLeK from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildLtVecBE b4 hLenW (qBuildConstVecBE bw (k + 1)) with ⟨_xa, _xc⟩
        rewrite [show _xa = b5 from (congrArg Prod.fst _xh).symm,
          show _xc = hLeK from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildMulConstBE b5 vProgW (48 * (8 + lQ)) with ⟨_xa, _xc⟩
        rewrite [show _xa = b6 from (congrArg Prod.fst _xh).symm,
          show _xc = v48 from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildAddConstBE b6 v48 (3 * lQ) with ⟨_xa, _xc⟩
        rewrite [show _xa = b7 from (congrArg Prod.fst _xh).symm,
          show _xc = hdrW from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildAddVecBE b7 hdrW dLenW with ⟨_xa, _xc⟩
        rewrite [show _xa = b8 from (congrArg Prod.fst _xh).symm,
          show _xc = totW from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildLtVecBE b8 totW (qBuildConstVecBE bw (k + 1)) with ⟨_xa, _xc⟩
        rewrite [show _xa = b9 from (congrArg Prod.fst _xh).symm,
          show _xc = totLeK from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : ((List.range k).foldl (fun (acc : QCircuitBuilder × ℕ) i =>
          let (bi, iGeTot) := qBuildLtVecBE acc.1 totW (qBuildConstVecBE bw (i + 1))
          let (bi2, nj) := qBuildNot bi (jobW i)
          let (bi3, niGe) := qBuildNot bi2 iGeTot
          let (bi4, okI) := qBuildOr bi3 niGe nj
          let (bi5, okAll) := qBuildAnd bi4 acc.2 okI
          (bi5, okAll)) (b9, 1)) with ⟨_xa, _xc⟩
        rewrite [show _xa = b10 from (congrArg Prod.fst _xh).symm,
          show _xc = padOk from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : ((List.range k).foldl (fun (acc : QCircuitBuilder × ℕ) j =>
          let (bi, jGeH) := qBuildLtVecBE acc.1 hLenW (qBuildConstVecBE bw (j + 1))
          let (bi2, ny) := qBuildNot bi (yW j)
          let (bi3, njGe) := qBuildNot bi2 jGeH
          let (bi4, okJ) := qBuildOr bi3 njGe ny
          let (bi5, okAll) := qBuildAnd bi4 acc.2 okJ
          (bi5, okAll)) (b10, 1)) with ⟨_xa, _xc⟩
        rewrite [show _xa = b11 from (congrArg Prod.fst _xh).symm,
          show _xc = yMaskOk from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildAndList b11 [kGe2, vPos, vLeK, dLeK, hLeK, totLeK, padOk, yMaskOk]
          with ⟨_xa, _xc⟩
        rewrite [show _xa = b12 from (congrArg Prod.fst _xh).symm,
          show _xc = hdrOk from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic => try extract_lets
      tactic =>
        rcases _xh : qBuildEqVec b12 vSlice cfgSinkVec with ⟨_xa, _xc⟩
        rewrite [show _xa = b13 from (congrArg Prod.fst _xh).symm,
          show _xc = vIsSink from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildEqVec b13 uSt vProg with ⟨_xa, _xc⟩
        rewrite [show _xa = b14 from (congrArg Prod.fst _xh).symm,
          show _xc = uStEqV from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildNot b14 (uClk.getD 0 0) with ⟨_xa, _xc⟩
        rewrite [show _xa = b14a from (congrArg Prod.fst _xh).symm,
          show _xc = nuClk0 from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildEqConstBE b14a (uClk.drop 1) 0 with ⟨_xa, _xc⟩
        rewrite [show _xa = b14b from (congrArg Prod.fst _xh).symm,
          show _xc = uClkLowZero from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildOr b14b nuClk0 uClkLowZero with ⟨_xa, _xc⟩
        rewrite [show _xa = b14c from (congrArg Prod.fst _xh).symm,
          show _xc = uClkLePow from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildAnd b14c uStEqV uClkLePow with ⟨_xa, _xc⟩
        rewrite [show _xa = b14d from (congrArg Prod.fst _xh).symm,
          show _xc = uAccOk from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildOr b14d uHalt uAccOk with ⟨_xa, _xc⟩
        rewrite [show _xa = b15 from (congrArg Prod.fst _xh).symm,
          show _xc = isAcceptLike from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildAnd b15 isAcceptLike vIsSink with ⟨_xa, _xc⟩
        rewrite [show _xa = b16 from (congrArg Prod.fst _xh).symm,
          show _xc = acceptStepOk from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic => try extract_lets
      tactic =>
        rcases _xh : qBuildLtVecBE b16 uStW vProgW with ⟨_xa, _xc⟩
        rewrite [show _xa = b17 from (congrArg Prod.fst _xh).symm,
          show _xc = uStLtV from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildNot b17 uHalt with ⟨_xa, _xc⟩
        rewrite [show _xa = b18 from (congrArg Prod.fst _xh).symm,
          show _xc = nuHalt from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildNot b18 vHalt with ⟨_xa, _xc⟩
        rewrite [show _xa = b19 from (congrArg Prod.fst _xh).symm,
          show _xc = nvHalt from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildAndList b19 [nuHalt, nvHalt, uStLtV] with ⟨_xa, _xc⟩
        rewrite [show _xa = b20 from (congrArg Prod.fst _xh).symm,
          show _xc = canStep from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic => try extract_lets
      tactic =>
        rcases _xh : qBuildEqConstBE b20 uDHW 0 with ⟨_xa, _xc⟩
        rewrite [show _xa = b21 from (congrArg Prod.fst _xh).symm,
          show _xc = dPos0 from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildNot b21 dPos0 with ⟨_xa, _xc⟩
        rewrite [show _xa = b22 from (congrArg Prod.fst _xh).symm,
          show _xc = ndPos0 from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildLtVecBE b22 uDHW dLenW with ⟨_xa, _xc⟩
        rewrite [show _xa = b23 from (congrArg Prod.fst _xh).symm,
          show _xc = dLe from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildEqVec b23 uDHW dLenW with ⟨_xa, _xc⟩
        rewrite [show _xa = b24 from (congrArg Prod.fst _xh).symm,
          show _xc = dEq from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildOr b24 dLe dEq with ⟨_xa, _xc⟩
        rewrite [show _xa = b25 from (congrArg Prod.fst _xh).symm,
          show _xc = dLeEq from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildAnd b25 ndPos0 dLeEq with ⟨_xa, _xc⟩
        rewrite [show _xa = b26 from (congrArg Prod.fst _xh).symm,
          show _xc = dInBody from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildSubVecBE b26 uDHW oneVec with ⟨_xa, _xc⟩
        rewrite [show _xa = b27 from (congrArg Prod.fst _xh).symm,
          show _xc = dSub1 from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildAddVecBE b27 hdrW dSub1 with ⟨_xa, _xc⟩
        rewrite [show _xa = b28 from (congrArg Prod.fst _xh).symm,
          show _xc = dIdx from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildSelectFromArray b28 dIdx jobSlice with ⟨_xa, _xc⟩
        rewrite [show _xa = b29 from (congrArg Prod.fst _xh).symm,
          show _xc = dBit from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildNot b29 dBit with ⟨_xa, _xc⟩
        rewrite [show _xa = b30 from (congrArg Prod.fst _xh).symm,
          show _xc = ndBit from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildNot b30 dLeEq with ⟨_xa, _xc⟩
        rewrite [show _xa = b31 from (congrArg Prod.fst _xh).symm,
          show _xc = ndLeEq from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildAnd b31 dInBody dBit with ⟨_xa, _xc⟩
        rewrite [show _xa = b32 from (congrArg Prod.fst _xh).symm,
          show _xc = dBody1 from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildAnd b32 dInBody ndBit with ⟨_xa, _xc⟩
        rewrite [show _xa = b33 from (congrArg Prod.fst _xh).symm,
          show _xc = dBody0 from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildOr b33 ndLeEq dBody1 with ⟨_xa, _xc⟩
        rewrite [show _xa = b34 from (congrArg Prod.fst _xh).symm,
          show _xc = dsHi from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildOr b34 ndLeEq dBody0 with ⟨_xa, _xc⟩
        rewrite [show _xa = b35 from (congrArg Prod.fst _xh).symm,
          show _xc = dsLo from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildEqConstBE b35 uWHW 0 with ⟨_xa, _xc⟩
        rewrite [show _xa = b36 from (congrArg Prod.fst _xh).symm,
          show _xc = wPos0 from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildNot b36 wPos0 with ⟨_xa, _xc⟩
        rewrite [show _xa = b37 from (congrArg Prod.fst _xh).symm,
          show _xc = nwPos0 from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildLtVecBE b37 uWHW kVec with ⟨_xa, _xc⟩
        rewrite [show _xa = b38 from (congrArg Prod.fst _xh).symm,
          show _xc = wLe from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildEqVec b38 uWHW kVec with ⟨_xa, _xc⟩
        rewrite [show _xa = b39 from (congrArg Prod.fst _xh).symm,
          show _xc = wEq from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildOr b39 wLe wEq with ⟨_xa, _xc⟩
        rewrite [show _xa = b40 from (congrArg Prod.fst _xh).symm,
          show _xc = wLeEq from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildAnd b40 nwPos0 wLeEq with ⟨_xa, _xc⟩
        rewrite [show _xa = b41 from (congrArg Prod.fst _xh).symm,
          show _xc = wInBody from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildSubVecBE b41 uWHW oneVec with ⟨_xa, _xc⟩
        rewrite [show _xa = b42 from (congrArg Prod.fst _xh).symm,
          show _xc = wSub1 from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildSelectFromArray b42 wSub1 yVec with ⟨_xa, _xc⟩
        rewrite [show _xa = b43 from (congrArg Prod.fst _xh).symm,
          show _xc = wBit from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildNot b43 wBit with ⟨_xa, _xc⟩
        rewrite [show _xa = b44 from (congrArg Prod.fst _xh).symm,
          show _xc = nwBit from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildNot b44 wLeEq with ⟨_xa, _xc⟩
        rewrite [show _xa = b45 from (congrArg Prod.fst _xh).symm,
          show _xc = nwLeEq from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildAnd b45 wInBody wBit with ⟨_xa, _xc⟩
        rewrite [show _xa = b46 from (congrArg Prod.fst _xh).symm,
          show _xc = wBody1 from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildAnd b46 wInBody nwBit with ⟨_xa, _xc⟩
        rewrite [show _xa = b47 from (congrArg Prod.fst _xh).symm,
          show _xc = wBody0 from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildOr b47 nwLeEq wBody1 with ⟨_xa, _xc⟩
        rewrite [show _xa = b48 from (congrArg Prod.fst _xh).symm,
          show _xc = wsHi from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildOr b48 nwLeEq wBody0 with ⟨_xa, _xc⟩
        rewrite [show _xa = b49 from (congrArg Prod.fst _xh).symm,
          show _xc = wsLo from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic => try extract_lets
      tactic =>
        rcases _xh : qBuildSelectFromArray b49 uKHW wtHiArr with ⟨_xa, _xc⟩
        rewrite [show _xa = b50 from (congrArg Prod.fst _xh).symm,
          show _xc = wksHi from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildSelectFromArray b50 uKHW wtLoArr with ⟨_xa, _xc⟩
        rewrite [show _xa = b51 from (congrArg Prod.fst _xh).symm,
          show _xc = wksLo from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildAnd b51 wksHi wksLo with ⟨_xa, _xc⟩
        rewrite [show _xa = b52 from (congrArg Prod.fst _xh).symm,
          show _xc = wkValid1 from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildNot b52 wkValid1 with ⟨_xa, _xc⟩
        rewrite [show _xa = b53 from (congrArg Prod.fst _xh).symm,
          show _xc = wkValid from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildMulConstBE b53 uStW 48 with ⟨_xa, _xc⟩
        rewrite [show _xa = b54 from (congrArg Prod.fst _xh).symm,
          show _xc = st48 from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic => try extract_lets
      tactic =>
        rcases _xh : qBuildMulConstBE b54 dsVec 12 with ⟨_xa, _xc⟩
        rewrite [show _xa = b55 from (congrArg Prod.fst _xh).symm,
          show _xc = ds12 from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildMulConstBE b55 wsVec 3 with ⟨_xa, _xc⟩
        rewrite [show _xa = b56 from (congrArg Prod.fst _xh).symm,
          show _xc = ws3 from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic => try extract_lets
      tactic =>
        rcases _xh : qBuildAddVecBE b56 st48 ds12 with ⟨_xa, _xc⟩
        rewrite [show _xa = b57 from (congrArg Prod.fst _xh).symm,
          show _xc = e1 from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildAddVecBE b57 e1 ws3 with ⟨_xa, _xc⟩
        rewrite [show _xa = b58 from (congrArg Prod.fst _xh).symm,
          show _xc = e2 from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildAddVecBE b58 e2 wksVec with ⟨_xa, _xc⟩
        rewrite [show _xa = b59 from (congrArg Prod.fst _xh).symm,
          show _xc = entIdx from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildMulConstBE b59 entIdx (8 + lQ) with ⟨_xa, _xc⟩
        rewrite [show _xa = b60 from (congrArg Prod.fst _xh).symm,
          show _xc = entMul from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildAddConstBE b60 entMul (3 * lQ) with ⟨_xa, _xc⟩
        rewrite [show _xa = b61 from (congrArg Prod.fst _xh).symm,
          show _xc = entOff from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : ((List.range (8 + lQ)).foldl
          (fun (acc : QCircuitBuilder × List ℕ) j =>
          let (bi, offJ) := qBuildAddConstBE acc.1 entOff j
          let (bi2, bitJ) := qBuildSelectFromArray bi offJ jobSlice
          (bi2, acc.2 ++ [bitJ])) (b61, [])) with ⟨_xa, _xc⟩
        rewrite [show _xa = b62 from (congrArg Prod.fst _xh).symm,
          show _xc = entBits from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic => try extract_lets
      tactic =>
        rcases _xh : notBoth b62 ww0 ww1 with ⟨_xa, _xc⟩
        rewrite [show _xa = b63 from (congrArg Prod.fst _xh).symm,
          show _xc = wwOk from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : notBoth b63 md0 md1 with ⟨_xa, _xc⟩
        rewrite [show _xa = b64 from (congrArg Prod.fst _xh).symm,
          show _xc = mdOk from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : notBoth b64 mw0 mw1 with ⟨_xa, _xc⟩
        rewrite [show _xa = b65 from (congrArg Prod.fst _xh).symm,
          show _xc = mwOk from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : notBoth b65 mk0 mk1 with ⟨_xa, _xc⟩
        rewrite [show _xa = b66 from (congrArg Prod.fst _xh).symm,
          show _xc = mkOk from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildAddConstBE b66 vProgW 2 with ⟨_xa, _xc⟩
        rewrite [show _xa = b67 from (congrArg Prod.fst _xh).symm,
          show _xc = vp2 from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildLtVecBE b67 (padBE nsSlice) vp2 with ⟨_xa, _xc⟩
        rewrite [show _xa = b68 from (congrArg Prod.fst _xh).symm,
          show _xc = nsOk from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildEqVec b68 vSt nsSlice with ⟨_xa, _xc⟩
        rewrite [show _xa = b69 from (congrArg Prod.fst _xh).symm,
          show _xc = vStOk from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic => try extract_lets
      tactic =>
        rcases _xh : qBuildAddConstBE b69 dLenW 1 with ⟨_xa, _xc⟩
        rewrite [show _xa = b70 from (congrArg Prod.fst _xh).symm,
          show _xc = dMax from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : stepHeadCheck b70 uDHW dMax (padBE vDH) md0 md1 with ⟨_xa, _xc⟩
        rewrite [show _xa = b71 from (congrArg Prod.fst _xh).symm,
          show _xc = dhOk from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : stepHeadCheck b71 uWHW (qBuildConstVecBE bw (k + 1)) (padBE vWH) mw0 mw1
          with ⟨_xa, _xc⟩
        rewrite [show _xa = b72 from (congrArg Prod.fst _xh).symm,
          show _xc = whOk from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : stepHeadCheck b72 uKHW kVec (padBE vKH) mk0 mk1 with ⟨_xa, _xc⟩
        rewrite [show _xa = b73 from (congrArg Prod.fst _xh).symm,
          show _xc = khOk from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : ((List.range (k + 1)).foldl (fun (acc : QCircuitBuilder × ℕ) c =>
          let (bi1, atKh) := qBuildEqConstBE acc.1 uKHW c
          let (bi2, expHi) := qBuildMux bi1 atKh ww0 (uWt (2 * c))
          let (bi3, expLo) := qBuildMux bi2 atKh ww1 (uWt (2 * c + 1))
          let (bi4, okHi) := qBuildEq bi3 (vWt (2 * c)) expHi
          let (bi5, okLo) := qBuildEq bi4 (vWt (2 * c + 1)) expLo
          let (bi6, okC) := qBuildAnd bi5 okHi okLo
          let (bi7, okAll) := qBuildAnd bi6 acc.2 okC
          (bi7, okAll)) (b73, 1)) with ⟨_xa, _xc⟩
        rewrite [show _xa = b74 from (congrArg Prod.fst _xh).symm,
          show _xc = wtOk from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildAddConstBE b74 uClk 1 with ⟨_xa, _xc⟩
        rewrite [show _xa = b74a from (congrArg Prod.fst _xh).symm,
          show _xc = uClkP1 from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildEqVec b74a vClk uClkP1 with ⟨_xa, _xc⟩
        rewrite [show _xa = b74b from (congrArg Prod.fst _xh).symm,
          show _xc = vClkEq from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildAnd b74b nuClk0 vClkEq with ⟨_xa, _xc⟩
        rewrite [show _xa = b74c from (congrArg Prod.fst _xh).symm,
          show _xc = clkStepOk from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : (qBuildAndList b74c
          [canStep, clkStepOk, wkValid, wwOk, mdOk, mwOk, mkOk, nsOk, vStOk, dhOk, whOk, khOk,
          wtOk]) with ⟨_xa, _xc⟩
        rewrite [show _xa = b75 from (congrArg Prod.fst _xh).symm,
          show _xc = realStepOk from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildOr b75 acceptStepOk realStepOk with ⟨_xa, _xc⟩
        rewrite [show _xa = b76 from (congrArg Prod.fst _xh).symm,
          show _xc = stepOrAccept from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
      tactic =>
        rcases _xh : qBuildAnd b76 hdrOk stepOrAccept with ⟨_xa, _xc⟩
        rewrite [show _xa = b77 from (congrArg Prod.fst _xh).symm,
          show _xc = outW from (congrArg Prod.snd _xh).symm]
        clear _xh _xa _xc
      try dsimp (config := { zeta := false, etaStruct := .none }) only
  have hlQPos : 1 ≤ lQ := Nat.clog_pos (by decide) (by omega)
  have hbwB := buildQStep_bw_bounds k
  have h3lQ : 3 * lQ ≤ lHalf := by dsimp only [lHalf, cfgBits]; omega
  have hJ : jobSlice = (((List.range lHalf).map (2 + ·)).drop 0).take k :=
    (initSlice_eq_map lHalf 0 k (by dsimp only [lHalf, cfgBits]; omega)).symm
  have hY : (List.range k).map yW = (((List.range lHalf).map (2 + ·)).drop k).take k :=
    (initSlice_eq_map lHalf k k (by dsimp only [lHalf, cfgBits]; omega)).symm
  have hVP : vProg = (((List.range lHalf).map (2 + ·)).drop 0).take lQ :=
    (initSlice_eq_map lHalf 0 lQ (by omega)).symm
  have hDL : dLen = (((List.range lHalf).map (2 + ·)).drop lQ).take lQ := by
    rw [initSlice_eq_map lHalf lQ lQ (by omega)]; dsimp only [dLen, jobW]
    congr 1; funext i; omega
  have hHL : hLen = (((List.range lHalf).map (2 + ·)).drop (2 * lQ)).take lQ := by
    rw [initSlice_eq_map lHalf (2 * lQ) lQ (by omega)]; dsimp only [hLen, jobW]
    congr 1; funext i; omega
  have hVSl : vSlice = (((List.range lHalf).map (2 + ·)).drop (2 * k + cfgBits)).take cfgBits := by
    rw [initSlice_eq_map lHalf (2 * k + cfgBits) cfgBits (by dsimp only [lHalf]; omega)]
    dsimp only [vSlice, vBase]; congr 1; funext i; omega
  have hSubSlice : ∀ base off len, off + len ≤ cfgBits → base + cfgBits ≤ lHalf →
      (((List.range lHalf).map (2 + ·)).drop (base + off)).take len =
      (List.range len).map fun i => ((List.range cfgBits).map (2 + base + ·)).getD (off + i) 0 := by
    intro base off len hbd1 hbd2
    rw [initSlice_eq_map lHalf (base + off) len (by omega)]
    refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
    simp only [List.length_map, List.length_range] at hj1
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
    have hlt : off + j < cfgBits := by omega
    simp [hlt]; omega
  have hSubGet : ∀ base idx, idx < cfgBits → base + cfgBits ≤ lHalf →
      ((List.range cfgBits).map (2 + base + ·)).getD idx 0 =
      ((List.range lHalf).map (2 + ·)).getD (base + idx) 0 := by
    intro base idx h1 h2
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)]
    simp; omega
  have huSl : uSlice = (List.range cfgBits).map (2 + 2 * k + ·) := rfl
  have hvSl' : vSlice = (List.range cfgBits).map (2 + 2 * k + cfgBits + ·) := rfl
  have huSt : uSt = (((List.range lHalf).map (2 + ·)).drop (2 * k + 1)).take lQ :=
    (hSubSlice (2 * k) 1 lQ (by dsimp only [cfgBits]; omega)
      (by dsimp only [lHalf]; omega)).symm
  have huDH : uDH = (((List.range lHalf).map (2 + ·)).drop (2 * k + 1 + lQ)).take lQ := by
    dsimp only [uDH, huSl]
    rw [← hSubSlice (2 * k) (1 + lQ) lQ (by dsimp only [cfgBits]; omega)
      (by dsimp only [lHalf]; omega), show 2 * k + (1 + lQ) = 2 * k + 1 + lQ by omega]
  have huWH : uWH = (((List.range lHalf).map (2 + ·)).drop (2 * k + 1 + 2 * lQ)).take lQ := by
    dsimp only [uWH, huSl]
    rw [← hSubSlice (2 * k) (1 + 2 * lQ) lQ (by dsimp only [cfgBits]; omega)
      (by dsimp only [lHalf]; omega), show 2 * k + (1 + 2 * lQ) = 2 * k + 1 + 2 * lQ by omega]
  have huKH : uKH = (((List.range lHalf).map (2 + ·)).drop (2 * k + 1 + 3 * lQ)).take lQ := by
    dsimp only [uKH, huSl]
    rw [← hSubSlice (2 * k) (1 + 3 * lQ) lQ (by dsimp only [cfgBits]; omega)
      (by dsimp only [lHalf]; omega), show 2 * k + (1 + 3 * lQ) = 2 * k + 1 + 3 * lQ by omega]
  have huClk : uClk = (((List.range lHalf).map (2 + ·)).drop
      (2 * k + (1 + 4 * lQ + 2 * (k + 1)))).take (k + 1) :=
    (hSubSlice (2 * k) (1 + 4 * lQ + 2 * (k + 1)) (k + 1) (by dsimp only [cfgBits]; omega)
      (by dsimp only [lHalf]; omega)).symm
  have hvSl'' : vSlice = (List.range cfgBits).map (2 + (2 * k + cfgBits) + ·) := by
    rw [hvSl']; congr 1; funext i; omega
  have hvSt : vSt = (((List.range lHalf).map (2 + ·)).drop (2 * k + cfgBits + 1)).take lQ := by
    dsimp only [vSt]; rw [hvSl'']
    exact (hSubSlice (2 * k + cfgBits) 1 lQ (by dsimp only [cfgBits]; omega)
      (by dsimp only [lHalf]; omega)).symm
  have hvDH : vDH =
      (((List.range lHalf).map (2 + ·)).drop (2 * k + cfgBits + 1 + lQ)).take lQ := by
    dsimp only [vDH]; rw [hvSl'',
      ← hSubSlice (2 * k + cfgBits) (1 + lQ) lQ (by dsimp only [cfgBits]; omega)
        (by dsimp only [lHalf]; omega),
      show 2 * k + cfgBits + (1 + lQ) = 2 * k + cfgBits + 1 + lQ by omega]
  have hvWH : vWH =
      (((List.range lHalf).map (2 + ·)).drop (2 * k + cfgBits + 1 + 2 * lQ)).take lQ := by
    dsimp only [vWH]; rw [hvSl'',
      ← hSubSlice (2 * k + cfgBits) (1 + 2 * lQ) lQ (by dsimp only [cfgBits]; omega)
        (by dsimp only [lHalf]; omega),
      show 2 * k + cfgBits + (1 + 2 * lQ) = 2 * k + cfgBits + 1 + 2 * lQ by omega]
  have hvKH : vKH =
      (((List.range lHalf).map (2 + ·)).drop (2 * k + cfgBits + 1 + 3 * lQ)).take lQ := by
    dsimp only [vKH]; rw [hvSl'',
      ← hSubSlice (2 * k + cfgBits) (1 + 3 * lQ) lQ (by dsimp only [cfgBits]; omega)
        (by dsimp only [lHalf]; omega),
      show 2 * k + cfgBits + (1 + 3 * lQ) = 2 * k + cfgBits + 1 + 3 * lQ by omega]
  have hvClk : vClk = (((List.range lHalf).map (2 + ·)).drop
      (2 * k + cfgBits + (1 + 4 * lQ + 2 * (k + 1)))).take (k + 1) := by
    dsimp only [vClk]; rw [hvSl'']
    exact (hSubSlice (2 * k + cfgBits) (1 + 4 * lQ + 2 * (k + 1)) (k + 1)
      (by dsimp only [cfgBits]; omega) (by dsimp only [lHalf]; omega)).symm
  have hwtH : (List.range (k + 1)).map (fun c => uWt (2 * c)) =
      (List.range (k + 1)).map (fun c => 2 + 2 * k + 1 + 4 * lQ + 2 * c) := by
    refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
    simp only [List.length_map, List.length_range] at hj1
    simp only [uWt, huSl, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
    have hIdxLt : 1 + 4 * lQ + 2 * j < ((List.range cfgBits).map (2 + 2 * k + ·)).length := by
      simp only [List.length_map, List.length_range, cfgBits]; omega
    rw [List.getElem?_eq_getElem hIdxLt]; simp; omega
  have hwtL : (List.range (k + 1)).map (fun c => uWt (2 * c + 1)) =
      (List.range (k + 1)).map (fun c => 2 + 2 * k + 1 + 4 * lQ + (2 * c + 1)) := by
    refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
    simp only [List.length_map, List.length_range] at hj1
    simp only [uWt, huSl, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
    have hIdxLt :
        1 + 4 * lQ + (2 * j + 1) < ((List.range cfgBits).map (2 + 2 * k + ·)).length := by
      simp only [List.length_map, List.length_range, cfgBits]; omega
    rw [List.getElem?_eq_getElem hIdxLt]; simp; omega
  have hb1 : (if k < 2 then ((⟨2 + lHalf, []⟩ : QCircuitBuilder), 0)
      else (⟨2 + lHalf, []⟩, 1)) = (⟨2 + lHalf, []⟩, if k < 2 then 0 else 1) := by
    split_ifs <;> rfl
  have huH : uHalt = ((List.range lHalf).map (2 + ·)).getD (2 * k) 0 := by
    simpa [uHalt, huSl] using hSubGet (2 * k) 0
      (by dsimp only [cfgBits]; omega) (by dsimp only [lHalf]; omega)
  have hvH : vHalt = ((List.range lHalf).map (2 + ·)).getD (2 * k + cfgBits) 0 := by
    have h := hSubGet (2 * k + cfgBits) 0
      (by dsimp only [cfgBits]; omega) (by dsimp only [lHalf]; omega)
    rw [Nat.add_zero] at h; rw [← h]; dsimp only [vHalt]; rw [hvSl']
    congr 2
  have hMask : ∀ (v : List ℕ) (hv : v.length = bw) (off : ℕ) (ho : off + k ≤ lHalf)
      (b0 : QCircuitBuilder) (init : ℕ),
      (List.range k).foldl (fun (acc : QCircuitBuilder × ℕ) i =>
        let (bi, iGe) := qBuildLtVecBE acc.1 v (qBuildConstVecBE bw (i + 1))
        let (bi2, nj) := qBuildNot bi (2 + off + i)
        let (bi3, niGe) := qBuildNot bi2 iGe
        let (bi4, okI) := qBuildOr bi3 niGe nj
        let (bi5, okAll) := qBuildAnd bi4 acc.2 okI
        (bi5, okAll)) (b0, init) =
      (List.range k).foldl
        (qMaskFoldStep v ((((List.range lHalf).map (2 + ·)).drop off).take k)) (b0, init) := by
    intro v hv off ho b0 init
    rw [initSlice_eq_map lHalf off k ho]
    refine list_foldl_eq_of_mem _ _ _ _ fun acc i hi => ?_
    rw [List.mem_range] at hi
    have hgd : ((List.range k).map (2 + off + ·)).getD i 0 = 2 + off + i := by
      simp [List.getD_eq_getElem?_getD, hi]
    unfold qMaskFoldStep
    simp only [hgd, hv, qBuildNot_eq_mask, qBuildOr_eq_mask, qBuildAnd_eq_mask]
  have hMaskJ : ∀ (v : List ℕ) (hv : v.length = bw) (b0 : QCircuitBuilder) (init : ℕ),
      (List.range k).foldl (fun (acc : QCircuitBuilder × ℕ) i =>
        let (bi, iGe) := qBuildLtVecBE acc.1 v (qBuildConstVecBE bw (i + 1))
        let (bi2, nj) := qBuildNot bi (jobW i)
        let (bi3, niGe) := qBuildNot bi2 iGe
        let (bi4, okI) := qBuildOr bi3 niGe nj
        let (bi5, okAll) := qBuildAnd bi4 acc.2 okI
        (bi5, okAll)) (b0, init) =
      (List.range k).foldl
        (qMaskFoldStep v ((((List.range lHalf).map (2 + ·)).drop 0).take k)) (b0, init) :=
    fun v hv b0 init => hMask v hv 0 (by dsimp only [lHalf, cfgBits]; omega) b0 init
  have hMaskY : ∀ (v : List ℕ) (hv : v.length = bw) (b0 : QCircuitBuilder) (init : ℕ),
      (List.range k).foldl (fun (acc : QCircuitBuilder × ℕ) j =>
        let (bi, jGe) := qBuildLtVecBE acc.1 v (qBuildConstVecBE bw (j + 1))
        let (bi2, ny) := qBuildNot bi (yW j)
        let (bi3, njGe) := qBuildNot bi2 jGe
        let (bi4, okJ) := qBuildOr bi3 njGe ny
        let (bi5, okAll) := qBuildAnd bi4 acc.2 okJ
        (bi5, okAll)) (b0, init) =
      (List.range k).foldl
        (qMaskFoldStep v ((((List.range lHalf).map (2 + ·)).drop k).take k)) (b0, init) := by
    intro v hv b0 init
    have := hMask v hv k (by dsimp only [lHalf, cfgBits]; omega) b0 init
    simpa [yW, Nat.add_assoc] using this
  have hDLWLen : dLenW.length = bw := by
    dsimp only [dLenW, padBE]; rw [hDL]; simp [List.length_take]; omega
  have hVPWLen : vProgW.length = bw := by
    dsimp only [vProgW, padBE]; rw [hVP]; simp [List.length_take]; omega
  have hHLWLen : hLenW.length = bw := by
    dsimp only [hLenW, padBE]; rw [hHL]; simp [List.length_take]; omega
  have hP2 : F2 = qbP2Pure k := by
    let initW := (List.range lHalf).map (2 + ·)
    let pad : List ℕ → List ℕ := fun xs => List.replicate (bw - xs.length) 0 ++ xs
    let F2A := fun (lQ0 : ℕ) =>
      let b0 : QCircuitBuilder := ⟨2 + lHalf, []⟩
      let (b1, kGe2) := if k < 2 then (b0, 0) else (b0, 1)
      let (b2, vPos) := qBuildLtVecBE b1 (qBuildConstVecBE bw 0) vProgW
      let (b3, vLeK) := qBuildLtVecBE b2 vProgW (qBuildConstVecBE bw (k + 1))
      let (b4, dLeK) := qBuildLtVecBE b3 dLenW (qBuildConstVecBE bw (k + 1))
      let (b5, hLeK) := qBuildLtVecBE b4 hLenW (qBuildConstVecBE bw (k + 1))
      let (b6, v48) := qBuildMulConstBE b5 vProgW (48 * (8 + lQ0))
      let (b7, hdrW) := qBuildAddConstBE b6 v48 (3 * lQ0)
      let (b8, totW) := qBuildAddVecBE b7 hdrW dLenW
      let (b9, totLeK) := qBuildLtVecBE b8 totW (qBuildConstVecBE bw (k + 1))
      (b9, kGe2, vPos, vLeK, dLeK, hLeK, hdrW, totW, totLeK)
    let F2B := fun (b9 : QCircuitBuilder) (kGe2 vPos vLeK dLeK hLeK totLeK : ℕ)
        (totW : List ℕ) =>
      let (b10, padOk) := (List.range k).foldl (fun (acc : QCircuitBuilder × ℕ) i =>
        let (bi, iGeTot) := qBuildLtVecBE acc.1 totW (qBuildConstVecBE bw (i + 1))
        let (bi2, nj) := qBuildNot bi (jobW i)
        let (bi3, niGe) := qBuildNot bi2 iGeTot
        let (bi4, okI) := qBuildOr bi3 niGe nj
        let (bi5, okAll) := qBuildAnd bi4 acc.2 okI
        (bi5, okAll)) (b9, 1)
      let (b11, yMaskOk) := (List.range k).foldl (fun (acc : QCircuitBuilder × ℕ) j =>
        let (bi, jGeH) := qBuildLtVecBE acc.1 hLenW (qBuildConstVecBE bw (j + 1))
        let (bi2, ny) := qBuildNot bi (yW j)
        let (bi3, njGe) := qBuildNot bi2 jGeH
        let (bi4, okJ) := qBuildOr bi3 njGe ny
        let (bi5, okAll) := qBuildAnd bi4 acc.2 okJ
        (bi5, okAll)) (b10, 1)
      qBuildAndList b11 [kGe2, vPos, vLeK, dLeK, hLeK, totLeK, padOk, yMaskOk]
    let F2C := fun (b12 : QCircuitBuilder) (hdrOk : ℕ) (hdrW : List ℕ) =>
      let cfgSinkVec := [1] ++ List.replicate (cfgBits - 1) 0
      let (b13, vIsSink) := qBuildEqVec b12 vSlice cfgSinkVec
      let (b14, uStEqV) := qBuildEqVec b13 uSt vProg
      let (b14a, nuClk0) := qBuildNot b14 (uClk.getD 0 0)
      let (b14b, uClkLowZero) := qBuildEqConstBE b14a (uClk.drop 1) 0
      let (b14c, uClkLePow) := qBuildOr b14b nuClk0 uClkLowZero
      let (b14d, uAccOk) := qBuildAnd b14c uStEqV uClkLePow
      let (b15, isAcceptLike) := qBuildOr b14d uHalt uAccOk
      let (b16, acceptStepOk) := qBuildAnd b15 isAcceptLike vIsSink
      let uStW := padBE uSt
      let (b17, uStLtV) := qBuildLtVecBE b16 uStW vProgW
      let (b18, nuHalt) := qBuildNot b17 uHalt
      let (b19, nvHalt) := qBuildNot b18 vHalt
      let (b20, canStep) := qBuildAndList b19 [nuHalt, nvHalt, uStLtV]
      (b20, hdrOk, acceptStepOk, canStep, nuClk0, hdrW, uStW)
    let P2A : QCircuitBuilder × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × ℕ :=
      let b0 : QCircuitBuilder := ⟨2 + lHalf, []⟩
      let kGe2 := if k < 2 then 0 else 1
      let (b2, vPos) := qBuildLtVecBE b0 (qBuildConstVecBE bw 0) (pad ((initW.drop 0).take lQ))
      let (b3, vLeK) :=
         qBuildLtVecBE b2 (pad ((initW.drop 0).take lQ)) (qBuildConstVecBE bw (k + 1))
      let (b4, dLeK) :=
         qBuildLtVecBE b3 (pad ((initW.drop lQ).take lQ)) (qBuildConstVecBE bw (k + 1))
      let (b5, hLeK) := qBuildLtVecBE b4 (pad ((initW.drop (2 * lQ)).take lQ))
        (qBuildConstVecBE bw (k + 1))
      let (b6, v48) := qBuildMulConstBE b5 (pad ((initW.drop 0).take lQ)) (48 * (8 + lQ))
      let (b7, hdrW) := qBuildAddConstBE b6 v48 (3 * lQ)
      let (b8, totW) := qAddVecCInBE b7 hdrW (pad ((initW.drop lQ).take lQ)) 0
      let (b9, totLeK) := qBuildLtVecBE b8 totW (qBuildConstVecBE bw (k + 1))
      (b9, kGe2, vPos, vLeK, dLeK, hLeK, hdrW, totW, totLeK)
    let P2B := fun (b9 : QCircuitBuilder) (kGe2 vPos vLeK dLeK hLeK totLeK : ℕ)
        (totW : List ℕ) =>
      let (b10, padOk) := (List.range k).foldl (qMaskFoldStep totW ((initW.drop 0).take k)) (b9, 1)
      let (b11, yMaskOk) :=
        (List.range k).foldl (qMaskFoldStep (pad ((initW.drop (2 * lQ)).take lQ))
          ((initW.drop k).take k)) (b10, 1)
      qFoldListPure b11 [kGe2, vPos, vLeK, dLeK, hLeK, totLeK, padOk, yMaskOk] 8 1
    let P2C := fun (b12 : QCircuitBuilder) (hdrOk : ℕ) (hdrW : List ℕ) =>
      let cfgSink := [1] ++ List.replicate (cfgBits - 1) 0
      let (b13, vIsSink) := qBuildEqVec b12 ((initW.drop (2 * k + cfgBits)).take cfgBits) cfgSink
      let uStP := (initW.drop (2 * k + 1)).take lQ
      let (b14, uStEqV) := qBuildEqVec b13 uStP ((initW.drop 0).take lQ)
      let uClkP := (initW.drop (2 * k + (1 + 4 * lQ + 2 * (k + 1)))).take (k + 1)
      let (b14a, nuClk0) := qBuildGateMask b14 (uClkP.getD 0 0) (uClkP.getD 0 0) 3
      let (b14b, uClkLowZero) := qBuildEqConstBE b14a (uClkP.drop 1) 0
      let (b14c, uClkLePow) := qBuildGateMask b14b nuClk0 uClkLowZero 14
      let (b14d, uAccOk) := qBuildGateMask b14c uStEqV uClkLePow 8
      let uH := initW.getD (2 * k) 0
      let vH := initW.getD (2 * k + cfgBits) 0
      let (b15, isAcceptLike) := qBuildGateMask b14d uH uAccOk 14
      let (b16, acceptStepOk) := qBuildGateMask b15 isAcceptLike vIsSink 8
      let uStW := pad uStP
      let (b17, uStLtV) := qBuildLtVecBE b16 uStW (pad ((initW.drop 0).take lQ))
      let (b18, nuHalt) := qBuildGateMask b17 uH uH 3
      let (b19, nvHalt) := qBuildGateMask b18 vH vH 3
      let (b20, canStep) := qFoldListPure b19 [nuHalt, nvHalt, uStLtV] 8 1
      (b20, hdrOk, acceptStepOk, canStep, nuClk0, hdrW, uStW)
    have hA : F2A lQ = P2A := by
      dsimp only [F2A, P2A, vProgW, dLenW, hLenW, padBE, pad, initW]
      simp only [hb1, hVP, hDL, hHL, qAddVecCInBE_zero]
    have hB : ∀ b9 kGe2 vPos vLeK dLeK hLeK totLeK totW, totW.length = bw →
        F2B b9 kGe2 vPos vLeK dLeK hLeK totLeK totW =
        P2B b9 kGe2 vPos vLeK dLeK hLeK totLeK totW := by
      intro b9 kGe2 vPos vLeK dLeK hLeK totLeK totW htw
      dsimp only [F2B, P2B, initW, pad]
      rw [hMaskJ totW htw, hMaskY hLenW hHLWLen, qFoldListPure_and]
      dsimp only [hLenW, padBE]; rw [hHL]
    have hC : ∀ b12 hdrOk hdrW, F2C b12 hdrOk hdrW = P2C b12 hdrOk hdrW := by
      intro b12 hdrOk hdrW
      dsimp only [F2C, P2C, vProgW, padBE, pad, initW]
      simp only [hVSl, huSt, hVP, huClk, huH, hvH, qBuildNot_eq_mask, qBuildOr_eq_mask,
        qBuildAnd_eq_mask, qFoldListPure_and]
    have hTot : (F2A lQ).2.2.2.2.2.2.2.1.length = bw := by
      dsimp only [F2A]
      rw [(qBuildAddVecBE_gates_len _ _ _).2, (qBuildAddConstBE_gates_len _ _ _).2,
        (qBuildMulConstBE_gates_len _ _ _).2, hVPWLen, hDLWLen, min_self]
    have hFA_eq : F2A lQ =
        (b9, kGe2, vPos, vLeK, dLeK, hLeK, hdrW, totW, totLeK) := rfl
    have hFB_eq : F2B b9 kGe2 vPos vLeK dLeK hLeK totLeK totW = (b12, hdrOk) := rfl
    have hF2 : F2 = let a := F2A lQ
        let b := F2B a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1
          a.2.2.2.2.2.2.2.2 a.2.2.2.2.2.2.2.1
        F2C b.1 b.2 a.2.2.2.2.2.2.1 := by
      dsimp only
    have hP2d : ∀ (cb : ℕ), cb = cfgBits →
        (let lH := 2 * k + 3 * cb
         let iW := (List.range lH).map (2 + ·)
         let pd : List ℕ → List ℕ := fun xs => List.replicate (bw - xs.length) 0 ++ xs
         let b0 : QCircuitBuilder := ⟨2 + lH, []⟩
         let kGe2 := if k < 2 then 0 else 1
         let (b2, vPos) := qBuildLtVecBE b0 (qBuildConstVecBE bw 0) (pd ((iW.drop 0).take lQ))
         let (b3, vLeK) := qBuildLtVecBE b2 (pd ((iW.drop 0).take lQ)) (qBuildConstVecBE bw (k + 1))
         let (b4, dLeK) :=
            qBuildLtVecBE b3 (pd ((iW.drop lQ).take lQ)) (qBuildConstVecBE bw (k + 1))
         let (b5, hLeK) := qBuildLtVecBE b4 (pd ((iW.drop (2 * lQ)).take lQ))
           (qBuildConstVecBE bw (k + 1))
         let (b6, v48) := qBuildMulConstBE b5 (pd ((iW.drop 0).take lQ)) (48 * (8 + lQ))
         let (b7, hdrW) := qBuildAddConstBE b6 v48 (3 * lQ)
         let (b8, totW) := qAddVecCInBE b7 hdrW (pd ((iW.drop lQ).take lQ)) 0
         let (b9, totLeK) := qBuildLtVecBE b8 totW (qBuildConstVecBE bw (k + 1))
         let (b10, padOk) := (List.range k).foldl (qMaskFoldStep totW ((iW.drop 0).take k)) (b9, 1)
         let (b11, yMaskOk) := (List.range k).foldl
           (qMaskFoldStep (pd ((iW.drop (2 * lQ)).take lQ)) ((iW.drop k).take k)) (b10, 1)
         let (b12, hdrOk) := qFoldListPure b11
           [kGe2, vPos, vLeK, dLeK, hLeK, totLeK, padOk, yMaskOk] 8 1
         let cfgSink := [1] ++ List.replicate (cb - 1) 0
         let (b13, vIsSink) := qBuildEqVec b12 ((iW.drop (2 * k + cb)).take cb) cfgSink
         let uStP := (iW.drop (2 * k + 1)).take lQ
         let (b14, uStEqV) := qBuildEqVec b13 uStP ((iW.drop 0).take lQ)
         let uClkP := (iW.drop (2 * k + (1 + 4 * lQ + 2 * (k + 1)))).take (k + 1)
         let (b14a, nuClk0) := qBuildGateMask b14 (uClkP.getD 0 0) (uClkP.getD 0 0) 3
         let (b14b, uClkLowZero) := qBuildEqConstBE b14a (uClkP.drop 1) 0
         let (b14c, uClkLePow) := qBuildGateMask b14b nuClk0 uClkLowZero 14
         let (b14d, uAccOk) := qBuildGateMask b14c uStEqV uClkLePow 8
         let uH := iW.getD (2 * k) 0
         let vH := iW.getD (2 * k + cb) 0
         let (b15, isAcceptLike) := qBuildGateMask b14d uH uAccOk 14
         let (b16, acceptStepOk) := qBuildGateMask b15 isAcceptLike vIsSink 8
         let uStW := pd uStP
         let (b17, uStLtV) := qBuildLtVecBE b16 uStW (pd ((iW.drop 0).take lQ))
         let (b18, nuHalt) := qBuildGateMask b17 uH uH 3
         let (b19, nvHalt) := qBuildGateMask b18 vH vH 3
         let (b20, canStep) := qFoldListPure b19 [nuHalt, nvHalt, uStLtV] 8 1
         (b20, hdrOk, acceptStepOk, canStep, nuClk0, hdrW, uStW)) =
        let a := P2A
        let b := P2B a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1
          a.2.2.2.2.2.2.2.2 a.2.2.2.2.2.2.2.1
        P2C b.1 b.2 a.2.2.2.2.2.2.1 := by
      intro cb hcb; rw [hcb]
    refine hF2.trans (Eq.trans ?_ (hP2d (1 + 4 * lQ + 3 * (k + 1)) hcfgEq).symm)
    dsimp only
    rw [hC, hB _ _ _ _ _ _ _ _ hTot, hA]
  have hTape1M : ∀ b0 p m o h t,
      (let (b21, dPos0) := qBuildEqConstBE b0 p 0
       let (b22, ndPos0) := qBuildNot b21 dPos0
       let (b23, dLe) := qBuildLtVecBE b22 p m
       let (b24, dEq) := qBuildEqVec b23 p m
       let (b25, dLeEq) := qBuildOr b24 dLe dEq
       let (b26, dInBody) := qBuildAnd b25 ndPos0 dLeEq
       let (b27, dSub1) := qBuildSubVecBE b26 p o
       let (b28, dIdx) := qBuildAddVecBE b27 h dSub1
       let (b29, dBit) := qBuildSelectFromArray b28 dIdx t
       let (b30, ndBit) := qBuildNot b29 dBit
       let (b31, ndLeEq) := qBuildNot b30 dLeEq
       let (b32, dBody1) := qBuildAnd b31 dInBody dBit
       let (b33, dBody0) := qBuildAnd b32 dInBody ndBit
       let (b34, dsHi) := qBuildOr b33 ndLeEq dBody1
       let (b35, dsLo) := qBuildOr b34 ndLeEq dBody0
       (b35, dsHi, dsLo)) = qTapeSymCore b0 p m o h t true := by
    intro b0 p m o h t
    let LA := let (b21, dPos0) := qBuildEqConstBE b0 p 0
      let (b22, ndPos0) := qBuildNot b21 dPos0
      let (b23, dLe) := qBuildLtVecBE b22 p m
      let (b24, dEq) := qBuildEqVec b23 p m
      let (b25, dLeEq) := qBuildOr b24 dLe dEq
      let (b26, dInBody) := qBuildAnd b25 ndPos0 dLeEq
      let (b27, dSub1) := qBuildSubVecBE b26 p o
      let (b28, dIdx) := qBuildAddVecBE b27 h dSub1
      (b28, dIdx, dLeEq, dInBody)
    let RA := let (b1, pos0) := qBuildEqConstBE b0 p 0
      let (b2, ndPos0) := qBuildGateMask b1 pos0 pos0 3
      let (b3, pLe) := qBuildLtVecBE b2 p m
      let (b4, pEq) := qBuildEqVec b3 p m
      let (b5, pLeEq) := qBuildGateMask b4 pLe pEq 14
      let (b6, inBody) := qBuildGateMask b5 ndPos0 pLeEq 8
      let (b7, sub1) := qBuildSubVecBE b6 p o
      let (b8, idxVec) := qAddVecCInBE b7 h sub1 0
      (b8, idxVec, pLeEq, inBody)
    have hA : LA = RA := by
      dsimp only [LA, RA]
      simp only [qBuildNot_eq_mask, qBuildOr_eq_mask, qBuildAnd_eq_mask, qAddVecCInBE_zero]
    let TB := fun (b8 : QCircuitBuilder) (idxVec : List ℕ) (pLeEq inBody : ℕ) =>
      let (b9, bitW) := qBuildSelectFromArray b8 idxVec t
      let (b10, nBit) := qBuildGateMask b9 bitW bitW 3
      let (b11, nLeEq) := qBuildGateMask b10 pLeEq pLeEq 3
      let (b12, body1) := qBuildGateMask b11 inBody bitW 8
      let (b13, body0) := qBuildGateMask b12 inBody nBit 8
      let (b14, sHi) := qBuildGateMask b13 nLeEq body1 14
      let (b15, sLo) := qBuildGateMask b14 nLeEq body0 14
      (b15, sHi, sLo)
    have hB : ∀ b8 idxVec pLeEq inBody,
        (let (b9, bitW) := qBuildSelectFromArray b8 idxVec t
         let (b10, nBit) := qBuildNot b9 bitW
         let (b11, nLeEq) := qBuildNot b10 pLeEq
         let (b12, body1) := qBuildAnd b11 inBody bitW
         let (b13, body0) := qBuildAnd b12 inBody nBit
         let (b14, sHi) := qBuildOr b13 nLeEq body1
         let (b15, sLo) := qBuildOr b14 nLeEq body0
         (b15, sHi, sLo)) = TB b8 idxVec pLeEq inBody := fun _ _ _ _ => by
      dsimp only [TB]; simp only [qBuildNot_eq_mask, qBuildOr_eq_mask, qBuildAnd_eq_mask]
    have hL : (let a := LA; TB a.1 a.2.1 a.2.2.1 a.2.2.2) = qTapeSymCore b0 p m o h t true := by
      rw [hA]; unfold qTapeSymCore; dsimp only [TB, RA]
      simp only [↓reduceIte]
    exact (hB LA.1 LA.2.1 LA.2.2.1 LA.2.2.2).trans hL
  have hTape0M : ∀ b0 p m o h t,
      (let (b36, wPos0) := qBuildEqConstBE b0 p 0
       let (b37, nwPos0) := qBuildNot b36 wPos0
       let (b38, wLe) := qBuildLtVecBE b37 p m
       let (b39, wEq) := qBuildEqVec b38 p m
       let (b40, wLeEq) := qBuildOr b39 wLe wEq
       let (b41, wInBody) := qBuildAnd b40 nwPos0 wLeEq
       let (b42, wSub1) := qBuildSubVecBE b41 p o
       let (b43, wBit) := qBuildSelectFromArray b42 wSub1 t
       let (b44, nwBit) := qBuildNot b43 wBit
       let (b45, nwLeEq) := qBuildNot b44 wLeEq
       let (b46, wBody1) := qBuildAnd b45 wInBody wBit
       let (b47, wBody0) := qBuildAnd b46 wInBody nwBit
       let (b48, wsHi) := qBuildOr b47 nwLeEq wBody1
       let (b49, wsLo) := qBuildOr b48 nwLeEq wBody0
       (b49, wsHi, wsLo)) = qTapeSymCore b0 p m o h t false := by
    intro b0 p m o h t
    let LA := let (b21, dPos0) := qBuildEqConstBE b0 p 0
      let (b22, ndPos0) := qBuildNot b21 dPos0
      let (b23, dLe) := qBuildLtVecBE b22 p m
      let (b24, dEq) := qBuildEqVec b23 p m
      let (b25, dLeEq) := qBuildOr b24 dLe dEq
      let (b26, dInBody) := qBuildAnd b25 ndPos0 dLeEq
      let (b27, dSub1) := qBuildSubVecBE b26 p o
      (b27, dSub1, dLeEq, dInBody)
    let RA := let (b1, pos0) := qBuildEqConstBE b0 p 0
      let (b2, ndPos0) := qBuildGateMask b1 pos0 pos0 3
      let (b3, pLe) := qBuildLtVecBE b2 p m
      let (b4, pEq) := qBuildEqVec b3 p m
      let (b5, pLeEq) := qBuildGateMask b4 pLe pEq 14
      let (b6, inBody) := qBuildGateMask b5 ndPos0 pLeEq 8
      let (b7, sub1) := qBuildSubVecBE b6 p o
      (b7, sub1, pLeEq, inBody)
    have hA : LA = RA := by
      dsimp only [LA, RA]; simp only [qBuildNot_eq_mask, qBuildOr_eq_mask, qBuildAnd_eq_mask]
    let TB := fun (b8 : QCircuitBuilder) (idxVec : List ℕ) (pLeEq inBody : ℕ) =>
      let (b9, bitW) := qBuildSelectFromArray b8 idxVec t
      let (b10, nBit) := qBuildGateMask b9 bitW bitW 3
      let (b11, nLeEq) := qBuildGateMask b10 pLeEq pLeEq 3
      let (b12, body1) := qBuildGateMask b11 inBody bitW 8
      let (b13, body0) := qBuildGateMask b12 inBody nBit 8
      let (b14, sHi) := qBuildGateMask b13 nLeEq body1 14
      let (b15, sLo) := qBuildGateMask b14 nLeEq body0 14
      (b15, sHi, sLo)
    have hB : ∀ b8 idxVec pLeEq inBody,
        (let (b9, bitW) := qBuildSelectFromArray b8 idxVec t
         let (b10, nBit) := qBuildNot b9 bitW
         let (b11, nLeEq) := qBuildNot b10 pLeEq
         let (b12, body1) := qBuildAnd b11 inBody bitW
         let (b13, body0) := qBuildAnd b12 inBody nBit
         let (b14, sHi) := qBuildOr b13 nLeEq body1
         let (b15, sLo) := qBuildOr b14 nLeEq body0
         (b15, sHi, sLo)) = TB b8 idxVec pLeEq inBody := fun _ _ _ _ => by
      dsimp only [TB]; simp only [qBuildNot_eq_mask, qBuildOr_eq_mask, qBuildAnd_eq_mask]
    have hL : (let a := LA; TB a.1 a.2.1 a.2.2.1 a.2.2.2) = qTapeSymCore b0 p m o h t false := by
      rw [hA]; unfold qTapeSymCore; dsimp only [TB, RA]
      simp only [Bool.false_eq_true, ↓reduceIte]
    exact (hB LA.1 LA.2.1 LA.2.2.1 LA.2.2.2).trans hL
  have hP3 : (b61, wkValid, entOff) = qbP3Pure k b20 hdrW uStW := by
    have hT1 : (b35, dsHi, dsLo) = qTapeSymCore b20 uDHW dLenW oneVec hdrW jobSlice true := by
      have h := hTape1M b20 uDHW dLenW oneVec hdrW jobSlice; dsimp only at h; exact h
    have hT0 : (b49, wsHi, wsLo) =
        qTapeSymCore b35 uWHW kVec oneVec hdrW ((List.range k).map yW) false := by
      have h := hTape0M b35 uWHW kVec oneVec hdrW ((List.range k).map yW); dsimp only at h; exact h
    let initW := (List.range lHalf).map (2 + ·)
    let pad : List ℕ → List ℕ := fun xs => List.replicate (bw - xs.length) 0 ++ xs
    let F3B := fun (dsHi_ dsLo_ : ℕ) (b49_ : QCircuitBuilder) (wsHi_ wsLo_ : ℕ) =>
      let (b50, wksHi) :=
         qBuildSelectFromArray b49_ uKHW ((List.range (k + 1)).map fun c => uWt (2 * c))
      let (b51, wksLo) := qBuildSelectFromArray b50 uKHW
        ((List.range (k + 1)).map fun c => uWt (2 * c + 1))
      let (b52, wkValid1) := qBuildAnd b51 wksHi wksLo
      let (b53, wkValid) := qBuildNot b52 wkValid1
      let (b54, st48) := qBuildMulConstBE b53 uStW 48
      let (b55, ds12) := qBuildMulConstBE b54 (padBE [dsHi_, dsLo_]) 12
      let (b56, ws3) := qBuildMulConstBE b55 (padBE [wsHi_, wsLo_]) 3
      let (b57, e1) := qBuildAddVecBE b56 st48 ds12
      let (b58, e2) := qBuildAddVecBE b57 e1 ws3
      let (b59, entIdx) := qBuildAddVecBE b58 e2 (padBE [wksHi, wksLo])
      let (b60, entMul) := qBuildMulConstBE b59 entIdx (8 + lQ)
      let (b61, entOff) := qBuildAddConstBE b60 entMul (3 * lQ)
      (b61, wkValid, entOff)
    let P3B := fun (dsHi_ dsLo_ : ℕ) (b49_ : QCircuitBuilder) (wsHi_ wsLo_ : ℕ) =>
      let wtHiArr := (List.range (k + 1)).map fun c => 2 + 2 * k + 1 + 4 * lQ + 2 * c
      let wtLoArr := (List.range (k + 1)).map fun c => 2 + 2 * k + 1 + 4 * lQ + (2 * c + 1)
      let (b50, wksHi) :=
         qBuildSelectFromArray b49_ (pad ((initW.drop (2 * k + 1 + 3 * lQ)).take lQ))
        wtHiArr
      let (b51, wksLo) :=
         qBuildSelectFromArray b50 (pad ((initW.drop (2 * k + 1 + 3 * lQ)).take lQ))
        wtLoArr
      let (b52, wkValid1) := qBuildGateMask b51 wksHi wksLo 8
      let (b53, wkValid) := qBuildGateMask b52 wkValid1 wkValid1 3
      let (b54, st48) := qBuildMulConstBE b53 uStW 48
      let (b55, ds12) := qBuildMulConstBE b54 (pad [dsHi_, dsLo_]) 12
      let (b56, ws3) := qBuildMulConstBE b55 (pad [wsHi_, wsLo_]) 3
      let (b57, e1) := qAddVecCInBE b56 st48 ds12 0
      let (b58, e2) := qAddVecCInBE b57 e1 ws3 0
      let (b59, entIdx) := qAddVecCInBE b58 e2 (pad [wksHi, wksLo]) 0
      let (b60, entMul) := qBuildMulConstBE b59 entIdx (8 + lQ)
      let (b61, entOff) := qBuildAddConstBE b60 entMul (3 * lQ)
      (b61, wkValid, entOff)
    have h3B : ∀ dsHi_ dsLo_ b49_ wsHi_ wsLo_,
        F3B dsHi_ dsLo_ b49_ wsHi_ wsLo_ = P3B dsHi_ dsLo_ b49_ wsHi_ wsLo_ := by
      intro _ _ _ _ _
      dsimp only [F3B, P3B, uKHW, padBE, pad, initW]
      simp only [huKH, hwtH, hwtL, qBuildAnd_eq_mask, qBuildNot_eq_mask, qAddVecCInBE_zero]
    have hP3d : ∀ cb : ℕ, cb = cfgBits →
        (let lH := 2 * k + 3 * cb
         let iW := (List.range lH).map (2 + ·)
         let pd : List ℕ → List ℕ := fun xs => List.replicate (bw - xs.length) 0 ++ xs
         let t1 := qTapeSymCore b20 (pd ((iW.drop (2 * k + 1 + lQ)).take lQ))
           (pd ((iW.drop lQ).take lQ)) (qBuildConstVecBE bw 1) hdrW ((iW.drop 0).take k) true
         let t0 := qTapeSymCore t1.1 (pd ((iW.drop (2 * k + 1 + 2 * lQ)).take lQ))
           (qBuildConstVecBE bw k) (qBuildConstVecBE bw 1) hdrW ((iW.drop k).take k) false
         let wtHiArr := (List.range (k + 1)).map fun c => 2 + 2 * k + 1 + 4 * lQ + 2 * c
         let wtLoArr := (List.range (k + 1)).map fun c => 2 + 2 * k + 1 + 4 * lQ + (2 * c + 1)
         let (b50, wksHi) := qBuildSelectFromArray t0.1
           (pd ((iW.drop (2 * k + 1 + 3 * lQ)).take lQ)) wtHiArr
         let (b51, wksLo) := qBuildSelectFromArray b50
           (pd ((iW.drop (2 * k + 1 + 3 * lQ)).take lQ)) wtLoArr
         let (b52, wkValid1) := qBuildGateMask b51 wksHi wksLo 8
         let (b53, wkValid) := qBuildGateMask b52 wkValid1 wkValid1 3
         let (b54, st48) := qBuildMulConstBE b53 uStW 48
         let (b55, ds12) := qBuildMulConstBE b54 (pd [t1.2.1, t1.2.2]) 12
         let (b56, ws3) := qBuildMulConstBE b55 (pd [t0.2.1, t0.2.2]) 3
         let (b57, e1) := qAddVecCInBE b56 st48 ds12 0
         let (b58, e2) := qAddVecCInBE b57 e1 ws3 0
         let (b59, entIdx) := qAddVecCInBE b58 e2 (pd [wksHi, wksLo]) 0
         let (b60, entMul) := qBuildMulConstBE b59 entIdx (8 + lQ)
         let (b61, entOff) := qBuildAddConstBE b60 entMul (3 * lQ)
         (b61, wkValid, entOff)) =
        let t1 := qTapeSymCore b20 uDHW dLenW oneVec hdrW jobSlice true
        let t0 := qTapeSymCore t1.1 uWHW kVec oneVec hdrW ((List.range k).map yW) false
        P3B t1.2.1 t1.2.2 t0.1 t0.2.1 t0.2.2 := by
      intro cb hcb; rw [hcb]
      have h1 : qTapeSymCore b20 (pad ((initW.drop (2 * k + 1 + lQ)).take lQ))
          (pad ((initW.drop lQ).take lQ)) (qBuildConstVecBE bw 1) hdrW
          ((initW.drop 0).take k) true =
          qTapeSymCore b20 uDHW dLenW oneVec hdrW jobSlice true := by
        dsimp only [initW, pad, uDHW, dLenW, padBE, oneVec]; rw [huDH, hDL, hJ]
      have h2 : ∀ b_, qTapeSymCore b_ (pad ((initW.drop (2 * k + 1 + 2 * lQ)).take lQ))
          (qBuildConstVecBE bw k) (qBuildConstVecBE bw 1) hdrW
          ((initW.drop k).take k) false =
          qTapeSymCore b_ uWHW kVec oneVec hdrW ((List.range k).map yW) false := fun _ => by
        dsimp only [initW, pad, uWHW, padBE, kVec, oneVec]; rw [huWH, hY]
      let t1 := qTapeSymCore b20 uDHW dLenW oneVec hdrW jobSlice true
      let t0 := qTapeSymCore t1.1 uWHW kVec oneVec hdrW ((List.range k).map yW) false
      let t1p := qTapeSymCore b20 (pad ((initW.drop (2 * k + 1 + lQ)).take lQ))
        (pad ((initW.drop lQ).take lQ)) (qBuildConstVecBE bw 1) hdrW
        ((initW.drop 0).take k) true
      have ht1e : t1p = t1 := h1
      let H : QCircuitBuilder × ℕ × ℕ → QCircuitBuilder × ℕ × ℕ →
          QCircuitBuilder × ℕ × List ℕ := fun a b => P3B a.2.1 a.2.2 b.1 b.2.1 b.2.2
      let t0p := qTapeSymCore t1p.1 (pad ((initW.drop (2 * k + 1 + 2 * lQ)).take lQ))
        (qBuildConstVecBE bw k) (qBuildConstVecBE bw 1) hdrW
        ((initW.drop k).take k) false
      have ht0e : t0p = t0 := by dsimp only [t0p, t0]; rw [h2, ht1e]
      have hH : H t1p t0p = H t1 t0 :=
        (congrFun (congrArg H ht1e) t0p).trans (congrArg (H t1) ht0e)
      exact hH
    have hF3 : (b61, wkValid, entOff) = F3B dsHi dsLo b49 wsHi wsLo := rfl
    refine (hF3.trans (h3B _ _ _ _ _)).trans
      (Eq.trans ?_ (hP3d (1 + 4 * lQ + 3 * (k + 1)) hcfgEq).symm)
    let H : QCircuitBuilder × ℕ × ℕ → QCircuitBuilder × ℕ × ℕ →
        QCircuitBuilder × ℕ × List ℕ := fun a b => P3B a.2.1 a.2.2 b.1 b.2.1 b.2.2
    have hT0' : (b49, wsHi, wsLo) = qTapeSymCore
        (qTapeSymCore b20 uDHW dLenW oneVec hdrW jobSlice true).1
        uWHW kVec oneVec hdrW ((List.range k).map yW) false :=
      hT0.trans (congrArg (fun x => qTapeSymCore x.1 uWHW kVec oneVec hdrW
        ((List.range k).map yW) false) hT1)
    exact (congrFun (congrArg H hT1) (b49, wsHi, wsLo)).trans (congrArg (H _) hT0')
  have hStepHM : ∀ b0 p m n m0 m1, stepHeadCheck b0 p m n m0 m1 =
      qStepHeadCore b0 p m n (qBuildConstVecBE bw 0) (qBuildConstVecBE bw 1) m0 m1 := by
    intro b0 p m n m0 m1
    let SA := let (bi1, nm0) := qBuildNot b0 m0
      let (bi2, nm1) := qBuildNot bi1 m1
      let (bi3, isLeft) := qBuildAnd bi2 nm0 nm1
      let (bi4, isStay) := qBuildAnd bi3 nm0 m1
      let (bi5, isRight) := qBuildAnd bi4 m0 nm1
      let (bi6, posGt0) := qBuildLtVecBE bi5 (qBuildConstVecBE bw 0) p
      let (bi7, posLtMax) := qBuildLtVecBE bi6 p m
      let (bi8, pM1) := qBuildSubVecBE bi7 p oneVec
      let (bi9, pP1) := qBuildAddVecBE bi8 p oneVec
      (bi9, pM1, pP1, isLeft, isStay, isRight, posGt0, posLtMax)
    let QA := let (b1, nm0) := qBuildGateMask b0 m0 m0 3
      let (b2, nm1) := qBuildGateMask b1 m1 m1 3
      let (b3, isLeft) := qBuildGateMask b2 nm0 nm1 8
      let (b4, isStay) := qBuildGateMask b3 nm0 m1 8
      let (b5, isRight) := qBuildGateMask b4 m0 nm1 8
      let (b6, posGt0) := qBuildLtVecBE b5 (qBuildConstVecBE bw 0) p
      let (b7, posLtMax) := qBuildLtVecBE b6 p m
      let (b8, pM1) := qBuildSubVecBE b7 p (qBuildConstVecBE bw 1)
      let (b9, pP1) := qAddVecCInBE b8 p (qBuildConstVecBE bw 1) 0
      (b9, pM1, pP1, isLeft, isStay, isRight, posGt0, posLtMax)
    have hA : SA = QA := by
      dsimp only [SA, QA, oneVec]
      simp only [qBuildNot_eq_mask, qBuildAnd_eq_mask, qAddVecCInBE_zero]
    let QB := fun (b9 : QCircuitBuilder) (pM1 pP1 : List ℕ)
        (isLeft isStay isRight posGt0 posLtMax : ℕ) =>
      let (b10, eqPM1) := qBuildEqVec b9 n pM1
      let (b11, eqStay) := qBuildEqVec b10 n p
      let (b12, eqPP1) := qBuildEqVec b11 n pP1
      let (b13, okL) := qBuildAnd3 b12 isLeft posGt0 eqPM1
      let (b14, okS) := qBuildGateMask b13 isStay eqStay 8
      let (b15, okR) := qBuildAnd3 b14 isRight posLtMax eqPP1
      let (b16, okLS) := qBuildGateMask b15 okL okS 14
      qBuildGateMask b16 okLS okR 14
    have hB : ∀ b9 pM1 pP1 isLeft isStay isRight posGt0 posLtMax,
        (let (b10, eqPM1) := qBuildEqVec b9 n pM1
         let (b11, eqStay) := qBuildEqVec b10 n p
         let (b12, eqPP1) := qBuildEqVec b11 n pP1
         let (b13, okL) := qBuildAndList b12 [isLeft, posGt0, eqPM1]
         let (b14, okS) := qBuildAnd b13 isStay eqStay
         let (b15, okR) := qBuildAndList b14 [isRight, posLtMax, eqPP1]
         let (b16, okLS) := qBuildOr b15 okL okS
         qBuildOr b16 okLS okR) = QB b9 pM1 pP1 isLeft isStay isRight posGt0 posLtMax :=
      fun _ _ _ _ _ _ _ _ => by
        dsimp only [QB]
        simp only [qBuildAndList_three, qBuildAnd_eq_mask, qBuildOr_eq_mask]
    exact (hB SA.1 SA.2.1 SA.2.2.1 SA.2.2.2.1 SA.2.2.2.2.1 SA.2.2.2.2.2.1
      SA.2.2.2.2.2.2.1 SA.2.2.2.2.2.2.2).trans (by rw [hA]; unfold qStepHeadCore; rfl)
  have hWt : ∀ (b0 : QCircuitBuilder) (uKHW' : List ℕ) (ww0 ww1 : ℕ),
      (List.range (k + 1)).foldl (fun (acc : QCircuitBuilder × ℕ) c =>
        let (bi1, atKh) := qBuildEqConstBE acc.1 uKHW' c
        let (bi2, expHi) := qBuildMux bi1 atKh ww0 (uWt (2 * c))
        let (bi3, expLo) := qBuildMux bi2 atKh ww1 (uWt (2 * c + 1))
        let (bi4, okHi) := qBuildEq bi3 (vWt (2 * c)) expHi
        let (bi5, okLo) := qBuildEq bi4 (vWt (2 * c + 1)) expLo
        let (bi6, okC) := qBuildAnd bi5 okHi okLo
        let (bi7, okAll) := qBuildAnd bi6 acc.2 okC
        (bi7, okAll)) (b0, 1) =
      (List.range (k + 1)).foldl (qWtStep uKHW'
        ((((List.range lHalf).map (2 + ·)).drop (2 * k + 1 + 4 * lQ)).take (2 * (k + 1)))
        ((((List.range lHalf).map (2 + ·)).drop (2 * k + cfgBits + 1 + 4 * lQ)).take
          (2 * (k + 1))) ww0 ww1) (b0, 1) := by
    intro b0 uKHW' ww0 ww1
    have huW := (hSubSlice (2 * k) (1 + 4 * lQ) (2 * (k + 1))
      (by dsimp only [cfgBits]; omega) (by dsimp only [lHalf]; omega)).symm
    have hvW := (hSubSlice (2 * k + cfgBits) (1 + 4 * lQ) (2 * (k + 1))
      (by dsimp only [cfgBits]; omega) (by dsimp only [lHalf]; omega)).symm
    rw [show 2 * k + 1 + 4 * lQ = 2 * k + (1 + 4 * lQ) by omega,
      show 2 * k + cfgBits + 1 + 4 * lQ = 2 * k + cfgBits + (1 + 4 * lQ) by omega, ← huW, ← hvW]
    refine list_foldl_eq_of_mem _ _ _ _ fun acc c hc => ?_
    rw [List.mem_range] at hc
    unfold qWtStep
    have hgu0 : ((List.range (2 * (k + 1))).map fun i =>
        ((List.range cfgBits).map (2 + 2 * k + ·)).getD (1 + 4 * lQ + i) 0).getD (2 * c) 0 =
        uWt (2 * c) := by
      dsimp only [uWt]; rw [huSl]
      simp [List.getD_eq_getElem?_getD, show 2 * c < 2 * (k + 1) by omega]
    have hgu1 : ((List.range (2 * (k + 1))).map fun i =>
        ((List.range cfgBits).map (2 + 2 * k + ·)).getD (1 + 4 * lQ + i) 0).getD
          (2 * c + 1) 0 = uWt (2 * c + 1) := by
      dsimp only [uWt]; rw [huSl]
      simp [List.getD_eq_getElem?_getD, show 2 * c + 1 < 2 * (k + 1) by omega]
    have hgv0 : ((List.range (2 * (k + 1))).map fun i =>
        ((List.range cfgBits).map (2 + (2 * k + cfgBits) + ·)).getD (1 + 4 * lQ + i) 0).getD
          (2 * c) 0 = vWt (2 * c) := by
      dsimp only [vWt]; rw [hvSl'']
      simp [List.getD_eq_getElem?_getD, show 2 * c < 2 * (k + 1) by omega]
    have hgv1 : ((List.range (2 * (k + 1))).map fun i =>
        ((List.range cfgBits).map (2 + (2 * k + cfgBits) + ·)).getD (1 + 4 * lQ + i) 0).getD
          (2 * c + 1) 0 = vWt (2 * c + 1) := by
      dsimp only [vWt]; rw [hvSl'']
      simp [List.getD_eq_getElem?_getD, show 2 * c + 1 < 2 * (k + 1) by omega]
    simp only [hgu0, hgu1, hgv0, hgv1, qBuildEq_eq_mask, qBuildAnd_eq_mask]
  have hP4 : (b77.gates, outW) =
      let r := qbP4Pure k b61 hdrOk acceptStepOk canStep nuClk0 wkValid entOff
      (r.1.gates, r.2) := by
    have hEntL : entBits.length = 8 + lQ := by
      have hs := (qEntFold_stats entOff jobSlice b61 (List.range (8 + lQ))).2.2.1
      rw [List.length_range] at hs; exact hs
    have hnsEq : nsSlice = (entBits.drop 8).take lQ := entSlice_drop_take entBits lQ hEntL
    let initW := (List.range lHalf).map (2 + ·)
    let pad : List ℕ → List ℕ := fun xs => List.replicate (bw - xs.length) 0 ++ xs
    let F4A := fun (b62_ : QCircuitBuilder) (eb : List ℕ) =>
      let nb := fun bi x y => let (bi1, xy) := qBuildAnd bi x y; qBuildNot bi1 xy
      let (b63, wwOk) := nb b62_ (eb.getD 0 0) (eb.getD 1 0)
      let (b64, mdOk) := nb b63 (eb.getD 2 0) (eb.getD 3 0)
      let (b65, mwOk) := nb b64 (eb.getD 4 0) (eb.getD 5 0)
      let (b66, mkOk) := nb b65 (eb.getD 6 0) (eb.getD 7 0)
      let ns := (List.range lQ).map fun i => eb.getD (8 + i) 0
      let (b67, vp2) := qBuildAddConstBE b66 vProgW 2
      let (b68, nsOk) := qBuildLtVecBE b67 (padBE ns) vp2
      let (b69, vStOk) := qBuildEqVec b68 vSt ns
      let (b70, dMax) := qBuildAddConstBE b69 dLenW 1
      (b70, dMax, wwOk, mdOk, mwOk, mkOk, nsOk, vStOk)
    let P4A := fun (b62_ : QCircuitBuilder) (eb : List ℕ) =>
      let nb := fun bi x y =>
        let (bi1, xy) := qBuildGateMask bi x y 8; qBuildGateMask bi1 xy xy 3
      let (b63, wwOk) := nb b62_ (eb.getD 0 0) (eb.getD 1 0)
      let (b64, mdOk) := nb b63 (eb.getD 2 0) (eb.getD 3 0)
      let (b65, mwOk) := nb b64 (eb.getD 4 0) (eb.getD 5 0)
      let (b66, mkOk) := nb b65 (eb.getD 6 0) (eb.getD 7 0)
      let ns := (eb.drop 8).take lQ
      let (b67, vp2) := qBuildAddConstBE b66 (pad ((initW.drop 0).take lQ)) 2
      let (b68, nsOk) := qBuildLtVecBE b67 (pad ns) vp2
      let (b69, vStOk) := qBuildEqVec b68 ((initW.drop (2 * k + cfgBits + 1)).take lQ) ns
      let (b70, dMax) := qBuildAddConstBE b69 (pad ((initW.drop lQ).take lQ)) 1
      (b70, dMax, wwOk, mdOk, mwOk, mkOk, nsOk, vStOk)
    let F4B := fun (b70_ : QCircuitBuilder) (dMax_ : List ℕ)
        (md0_ md1_ mw0_ mw1_ mk0_ mk1_ ww0_ ww1_ : ℕ) =>
      let (b71, dhOk) := stepHeadCheck b70_ uDHW dMax_ (padBE vDH) md0_ md1_
      let (b72, whOk) := stepHeadCheck b71 uWHW (qBuildConstVecBE bw (k + 1)) (padBE vWH) mw0_ mw1_
      let (b73, khOk) := stepHeadCheck b72 uKHW kVec (padBE vKH) mk0_ mk1_
      let (b74, wtOk) := (List.range (k + 1)).foldl (fun (acc : QCircuitBuilder × ℕ) c =>
        let (bi1, atKh) := qBuildEqConstBE acc.1 uKHW c
        let (bi2, expHi) := qBuildMux bi1 atKh ww0_ (uWt (2 * c))
        let (bi3, expLo) := qBuildMux bi2 atKh ww1_ (uWt (2 * c + 1))
        let (bi4, okHi) := qBuildEq bi3 (vWt (2 * c)) expHi
        let (bi5, okLo) := qBuildEq bi4 (vWt (2 * c + 1)) expLo
        let (bi6, okC) := qBuildAnd bi5 okHi okLo
        let (bi7, okAll) := qBuildAnd bi6 acc.2 okC
        (bi7, okAll)) (b73, 1)
      (b74, dhOk, whOk, khOk, wtOk)
    let P4B := fun (b70_ : QCircuitBuilder) (dMax_ : List ℕ)
        (md0_ md1_ mw0_ mw1_ mk0_ mk1_ ww0_ ww1_ : ℕ) =>
      let uK := pad ((initW.drop (2 * k + 1 + 3 * lQ)).take lQ)
      let (b71, dhOk) := qStepHeadCore b70_ (pad ((initW.drop (2 * k + 1 + lQ)).take lQ)) dMax_
        (pad ((initW.drop (2 * k + cfgBits + 1 + lQ)).take lQ))
        (qBuildConstVecBE bw 0) (qBuildConstVecBE bw 1) md0_ md1_
      let (b72, whOk) := qStepHeadCore b71 (pad ((initW.drop (2 * k + 1 + 2 * lQ)).take lQ))
        (qBuildConstVecBE bw (k + 1)) (pad ((initW.drop (2 * k + cfgBits + 1 + 2 * lQ)).take lQ))
        (qBuildConstVecBE bw 0) (qBuildConstVecBE bw 1) mw0_ mw1_
      let (b73, khOk) := qStepHeadCore b72 uK (qBuildConstVecBE bw k)
        (pad ((initW.drop (2 * k + cfgBits + 1 + 3 * lQ)).take lQ))
        (qBuildConstVecBE bw 0) (qBuildConstVecBE bw 1) mk0_ mk1_
      let (b74, wtOk) := (List.range (k + 1)).foldl (qWtStep uK
        ((initW.drop (2 * k + 1 + 4 * lQ)).take (2 * (k + 1)))
        ((initW.drop (2 * k + cfgBits + 1 + 4 * lQ)).take (2 * (k + 1))) ww0_ ww1_) (b73, 1)
      (b74, dhOk, whOk, khOk, wtOk)
    let P4C := fun (b74_ : QCircuitBuilder)
        (wwOk_ mdOk_ mwOk_ mkOk_ nsOk_ vStOk_ dhOk_ whOk_ khOk_ wtOk_ : ℕ) =>
      let (b74a, uClkP1) := qBuildAddConstBE b74_
        ((initW.drop (2 * k + (1 + 4 * lQ + 2 * (k + 1)))).take (k + 1)) 1
      let (b74b, vClkEq) := qBuildEqVec b74a
        ((initW.drop (2 * k + cfgBits + (1 + 4 * lQ + 2 * (k + 1)))).take (k + 1)) uClkP1
      let (b74c, clkStepOk) := qBuildGateMask b74b nuClk0 vClkEq 8
      let (b75, realStepOk) := qFoldListPure b74c
        [canStep, clkStepOk, wkValid, wwOk_, mdOk_, mwOk_, mkOk_, nsOk_, vStOk_,
         dhOk_, whOk_, khOk_, wtOk_] 8 1
      let (b76, stepOrAccept) := qBuildGateMask b75 acceptStepOk realStepOk 14
      let (b77, outW_) := qBuildGateMask b76 hdrOk stepOrAccept 8
      (b77.gates, outW_)
    have hA : F4A b62 entBits = P4A b62 entBits := by
      dsimp only [F4A, P4A, vProgW, dLenW, padBE, pad, initW]
      have hns' : (List.range lQ).map (fun i => entBits.getD (8 + i) 0) =
          (entBits.drop 8).take lQ := hnsEq
      rw [hns']
      simp only [qBuildAnd_eq_mask, qBuildNot_eq_mask, hVP, hvSt, hDL]
    have hB : ∀ b70_ dMax_ md0_ md1_ mw0_ mw1_ mk0_ mk1_ ww0_ ww1_,
        F4B b70_ dMax_ md0_ md1_ mw0_ mw1_ mk0_ mk1_ ww0_ ww1_ =
        P4B b70_ dMax_ md0_ md1_ mw0_ mw1_ mk0_ mk1_ ww0_ ww1_ := by
      intro _ _ _ _ _ _ _ _ _ _
      dsimp only [F4B, P4B, uDHW, uWHW, uKHW, padBE, pad, initW, kVec]
      rw [hStepHM, hStepHM, hStepHM, hWt _ uKHW]
      dsimp only [uKHW, padBE]
      simp only [huDH, huWH, huKH, hvDH, hvWH, hvKH]
    have hC : ∀ b74_ wwOk_ mdOk_ mwOk_ mkOk_ nsOk_ vStOk_ dhOk_ whOk_ khOk_ wtOk_,
        (let (b74a, uClkP1) := qBuildAddConstBE b74_ uClk 1
         let (b74b, vClkEq) := qBuildEqVec b74a vClk uClkP1
         let (b74c, clkStepOk) := qBuildAnd b74b nuClk0 vClkEq
         let (b75, realStepOk) := qBuildAndList b74c
           [canStep, clkStepOk, wkValid, wwOk_, mdOk_, mwOk_, mkOk_, nsOk_, vStOk_,
            dhOk_, whOk_, khOk_, wtOk_]
         let (b76, stepOrAccept) := qBuildOr b75 acceptStepOk realStepOk
         let (b77, outW_) := qBuildAnd b76 hdrOk stepOrAccept
         (b77.gates, outW_)) =
        P4C b74_ wwOk_ mdOk_ mwOk_ mkOk_ nsOk_ vStOk_ dhOk_ whOk_ khOk_ wtOk_ := by
      intro _ _ _ _ _ _ _ _ _ _ _
      dsimp only [P4C, initW]
      simp only [huClk, hvClk, qBuildAnd_eq_mask, qBuildOr_eq_mask, qFoldListPure_and]
    have hP4d : ∀ cb : ℕ, cb = cfgBits →
        (let lH := 2 * k + 3 * cb
         let iW := (List.range lH).map (2 + ·)
         let pd : List ℕ → List ℕ := fun xs => List.replicate (bw - xs.length) 0 ++ xs
         let (b62_, eb) := (List.range (8 + lQ)).foldl
           (qEntStep entOff ((iW.drop 0).take k)) (b61, [])
         let nb := fun bi x y =>
           let (bi1, xy) := qBuildGateMask bi x y 8; qBuildGateMask bi1 xy xy 3
         let (b63, wwOk) := nb b62_ (eb.getD 0 0) (eb.getD 1 0)
         let (b64, mdOk) := nb b63 (eb.getD 2 0) (eb.getD 3 0)
         let (b65, mwOk) := nb b64 (eb.getD 4 0) (eb.getD 5 0)
         let (b66, mkOk) := nb b65 (eb.getD 6 0) (eb.getD 7 0)
         let (b67, vp2) := qBuildAddConstBE b66 (pd ((iW.drop 0).take lQ)) 2
         let ns := (eb.drop 8).take lQ
         let (b68, nsOk) := qBuildLtVecBE b67 (pd ns) vp2
         let (b69, vStOk) := qBuildEqVec b68 ((iW.drop (2 * k + cb + 1)).take lQ) ns
         let (b70, dMax) := qBuildAddConstBE b69 (pd ((iW.drop lQ).take lQ)) 1
         let uK := pd ((iW.drop (2 * k + 1 + 3 * lQ)).take lQ)
         let (b71, dhOk) := qStepHeadCore b70 (pd ((iW.drop (2 * k + 1 + lQ)).take lQ)) dMax
           (pd ((iW.drop (2 * k + cb + 1 + lQ)).take lQ))
           (qBuildConstVecBE bw 0) (qBuildConstVecBE bw 1) (eb.getD 2 0) (eb.getD 3 0)
         let (b72, whOk) := qStepHeadCore b71 (pd ((iW.drop (2 * k + 1 + 2 * lQ)).take lQ))
           (qBuildConstVecBE bw (k + 1)) (pd ((iW.drop (2 * k + cb + 1 + 2 * lQ)).take lQ))
           (qBuildConstVecBE bw 0) (qBuildConstVecBE bw 1) (eb.getD 4 0) (eb.getD 5 0)
         let (b73, khOk) := qStepHeadCore b72 uK (qBuildConstVecBE bw k)
           (pd ((iW.drop (2 * k + cb + 1 + 3 * lQ)).take lQ))
           (qBuildConstVecBE bw 0) (qBuildConstVecBE bw 1) (eb.getD 6 0) (eb.getD 7 0)
         let (b74, wtOk) := (List.range (k + 1)).foldl (qWtStep uK
           ((iW.drop (2 * k + 1 + 4 * lQ)).take (2 * (k + 1)))
           ((iW.drop (2 * k + cb + 1 + 4 * lQ)).take (2 * (k + 1)))
           (eb.getD 0 0) (eb.getD 1 0)) (b73, 1)
         let (b74a, uClkP1) := qBuildAddConstBE b74
           ((iW.drop (2 * k + (1 + 4 * lQ + 2 * (k + 1)))).take (k + 1)) 1
         let (b74b, vClkEq) := qBuildEqVec b74a
           ((iW.drop (2 * k + cb + (1 + 4 * lQ + 2 * (k + 1)))).take (k + 1)) uClkP1
         let (b74c, clkStepOk) := qBuildGateMask b74b nuClk0 vClkEq 8
         let (b75, realStepOk) := qFoldListPure b74c
           [canStep, clkStepOk, wkValid, wwOk, mdOk, mwOk, mkOk, nsOk, vStOk,
            dhOk, whOk, khOk, wtOk] 8 1
         let (b76, stepOrAccept) := qBuildGateMask b75 acceptStepOk realStepOk 14
         let (b77, outW_) := qBuildGateMask b76 hdrOk stepOrAccept 8
         (b77.gates, outW_)) =
        let e := (List.range (8 + lQ)).foldl (qEntStep entOff jobSlice) (b61, [])
        let a := P4A e.1 e.2
        let b := P4B a.1 a.2.1 (e.2.getD 2 0) (e.2.getD 3 0) (e.2.getD 4 0) (e.2.getD 5 0)
          (e.2.getD 6 0) (e.2.getD 7 0) (e.2.getD 0 0) (e.2.getD 1 0)
        P4C b.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1
          a.2.2.2.2.2.2.2 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2 := by
      intro cb hcb; rw [hcb]
      have hEntEq : (List.range (8 + lQ)).foldl
          (qEntStep entOff ((initW.drop 0).take k)) (b61, []) =
          (List.range (8 + lQ)).foldl (qEntStep entOff jobSlice) (b61, []) := by
        dsimp only [initW]; rw [hJ]
      let G : QCircuitBuilder × List ℕ → List QCircuitGate × ℕ := fun e =>
        let a := P4A e.1 e.2
        let b := P4B a.1 a.2.1 (e.2.getD 2 0) (e.2.getD 3 0) (e.2.getD 4 0) (e.2.getD 5 0)
          (e.2.getD 6 0) (e.2.getD 7 0) (e.2.getD 0 0) (e.2.getD 1 0)
        P4C b.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1
          a.2.2.2.2.2.2.2 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2
      exact congrArg G hEntEq
    have hEntF : (b62, entBits) =
        (List.range (8 + lQ)).foldl (qEntStep entOff jobSlice) (b61, []) := rfl
    have hFA : (b70, dMax, wwOk, mdOk, mwOk, mkOk, nsOk, vStOk) = F4A b62 entBits := rfl
    have hFB : (b74, dhOk, whOk, khOk, wtOk) =
        F4B b70 dMax md0 md1 mw0 mw1 mk0 mk1 ww0 ww1 := rfl
    refine (hC b74 wwOk mdOk mwOk mkOk nsOk vStOk dhOk whOk khOk wtOk).trans
      (Eq.trans ?_ (hP4d (1 + 4 * lQ + 3 * (k + 1)) hcfgEq).symm)
    have hA' := hFA.trans hA
    have hB' : (b74, dhOk, whOk, khOk, wtOk) =
        P4B (P4A b62 entBits).1 (P4A b62 entBits).2.1 md0 md1 mw0 mw1 mk0 mk1 ww0 ww1 :=
      (hFB.trans (hB _ _ _ _ _ _ _ _ _ _)).trans
        (congrArg (fun a => P4B a.1 a.2.1 md0 md1 mw0 mw1 mk0 mk1 ww0 ww1) hA')
    let K := fun (a : QCircuitBuilder × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
        (b : QCircuitBuilder × ℕ × ℕ × ℕ × ℕ) =>
      P4C b.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1
        a.2.2.2.2.2.2.2 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2
    have hK := (congrFun (congrArg K hA') (b74, dhOk, whOk, khOk, wtOk)).trans
      (congrArg (K (P4A b62 entBits)) hB')
    refine hK.trans ?_
    let G : QCircuitBuilder × List ℕ → List QCircuitGate × ℕ := fun e =>
      let a := P4A e.1 e.2
      let b := P4B a.1 a.2.1 (e.2.getD 2 0) (e.2.getD 3 0) (e.2.getD 4 0) (e.2.getD 5 0)
        (e.2.getD 6 0) (e.2.getD 7 0) (e.2.getD 0 0) (e.2.getD 1 0)
      P4C b.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1
        a.2.2.2.2.2.2.2 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2
    exact congrArg G hEntF
  rw [hLHS, hP4]
  have hP2' : qbP2Pure k = (b20, hdrOk, acceptStepOk, canStep, nuClk0, hdrW, uStW) := hP2.symm
  rw [hP2']; dsimp only; rw [← hP3]
private theorem qBuildGateMask_gates_len (b : QCircuitBuilder) (w1 w2 m : ℕ) :
    (qBuildGateMask b w1 w2 m).1.gates.length = b.gates.length + 1 := by
  simp [qBuildGateMask, qBuildGate]

private theorem gates_step {a b c d bound : ℕ} (h1 : a ≤ b + c)
    (h2 : b + (c + d) ≤ bound) : a + d ≤ bound :=
  Nat.le_trans (Nat.add_le_add_right h1 d) (by rw [Nat.add_assoc]; exact h2)

private theorem gates_step_eq {a b c d bound : ℕ} (h1 : a = b + c)
    (h2 : b + (c + d) ≤ bound) : a + d ≤ bound :=
  Nat.le_trans (Nat.add_le_add_right (le_of_eq h1) d) (by rw [Nat.add_assoc]; exact h2)

private theorem le_of_add_zero_le {a b : ℕ} (h : a + 0 ≤ b) : a ≤ b := by omega

private theorem qBuildLtVecBE_gates_len_of (b : QCircuitBuilder) (xs ys : List ℕ) {n : ℕ}
    (hx : xs.length = n) :
    (qBuildLtVecBE b xs ys).1.gates.length ≤ b.gates.length + 6 * n := by
  have h := qBuildLtVecBE_gates_len b xs ys; rw [hx] at h; exact h

private theorem qBuildEqVec_gates_len_of (b : QCircuitBuilder) (xs ys : List ℕ) {n : ℕ}
    (hx : xs.length = n) :
    (qBuildEqVec b xs ys).1.gates.length ≤ b.gates.length + 2 * n := by
  have h := qBuildEqVec_gates_len b xs ys; rw [hx] at h; exact h

private theorem qBuildEqConstBE_gates_len_of (b : QCircuitBuilder) (xs : List ℕ) (val : ℕ)
    {n : ℕ} (hx : xs.length = n) :
    (qBuildEqConstBE b xs val).1.gates.length ≤ b.gates.length + 2 * n := by
  have h := qBuildEqConstBE_gates_len b xs val; rw [hx] at h; exact h

private theorem qBuildAddConstBE_gates_len_of (b : QCircuitBuilder) (xs : List ℕ) (c : ℕ)
    {n : ℕ} (hx : xs.length = n) :
    (qBuildAddConstBE b xs c).1.gates.length ≤ b.gates.length + 7 * n := by
  have h := (qBuildAddConstBE_gates_len b xs c).1; rw [hx] at h; exact h

private theorem qBuildMulConstBE_gates_len_of (b : QCircuitBuilder) (xs : List ℕ) (c : ℕ)
    {n : ℕ} (hx : xs.length = n) :
    (qBuildMulConstBE b xs c).1.gates.length ≤ b.gates.length + 7 * n * n := by
  have h := (qBuildMulConstBE_gates_len b xs c).1; rw [hx] at h; exact h

private theorem qAddVecCInBE0_gates_len_of (b : QCircuitBuilder) (xs ys : List ℕ) {n : ℕ}
    (hx : xs.length = n) :
    (qAddVecCInBE b xs ys 0).1.gates.length ≤ b.gates.length + 7 * n := by
  rw [qAddVecCInBE_zero]
  have h := (qBuildAddVecBE_gates_len b xs ys).1; rw [hx] at h; exact h

private theorem qBuildSelectFromArray_gates_len_of (b : QCircuitBuilder)
    (idxBits arr : List ℕ) {n m : ℕ} (hi : idxBits.length = n) (ha : arr.length = m) :
    (qBuildSelectFromArray b idxBits arr).1.gates.length ≤
      b.gates.length + m * (2 * n + 2) := by
  have h := qBuildSelectFromArray_gates_len b idxBits arr; rw [hi, ha] at h; exact h

private theorem qMaskFold_gates_len_of (vecW ws : List ℕ) (b : QCircuitBuilder) (initW : ℕ)
    {k bw : ℕ} (hbw : vecW.length = bw) :
    ((List.range k).foldl (qMaskFoldStep vecW ws) (b, initW)).1.gates.length ≤
      b.gates.length + k * (6 * bw + 4) := by
  have h := (qMaskFold_stats vecW ws b initW (List.range k)).1
  rw [List.length_range, hbw] at h; exact h

private theorem qFoldListPure_gates_len_of (b : QCircuitBuilder) (ws : List ℕ)
    (mask initW : ℕ) {n : ℕ} (hw : ws.length = n) :
    (qFoldListPure b ws mask initW).1.gates.length = b.gates.length + n := by
  have h := qFoldListPure_gates_len b ws mask initW; rw [hw] at h; exact h

private theorem qEntFold_gates_len_of (entOff jobSlice : List ℕ) (b : QCircuitBuilder)
    {m bw k : ℕ} (he : entOff.length = bw) (hj : jobSlice.length = k) :
    ((List.range m).foldl (qEntStep entOff jobSlice) (b, [])).1.gates.length ≤
      b.gates.length + m * (7 * bw + k * (2 * bw + 2)) := by
  have h := (qEntFold_stats entOff jobSlice b (List.range m)).1
  rw [List.length_range, he, hj] at h; exact h

private theorem qWtFold_gates_len_of (uKH uWt vWt : List ℕ) (ww0 ww1 : ℕ)
    (b : QCircuitBuilder) (initW : ℕ) {m bw : ℕ} (hk : uKH.length = bw) :
    ((List.range m).foldl (qWtStep uKH uWt vWt ww0 ww1) (b, initW)).1.gates.length ≤
      b.gates.length + m * (2 * bw + 12) := by
  have h := (qWtFold_stats uKH uWt vWt ww0 ww1 b initW (List.range m)).1
  rw [List.length_range, hk] at h; exact h

private theorem qTapeSymCore_gates_len_of (b : QCircuitBuilder)
    (posW maxW oneW hdrW tapeSlice : List ℕ) (useHdr : Bool) (bw k : ℕ)
    (hpl : posW.length = bw) (hol : oneW.length = bw) (hhl : hdrW.length = bw)
    (htl : tapeSlice.length = k) :
    (qTapeSymCore b posW maxW oneW hdrW tapeSlice useHdr).1.gates.length ≤
      b.gates.length + (25 * bw + k * (2 * bw + 2) + 9) := by
  have h := (qTapeSymCore_stats b posW maxW oneW hdrW tapeSlice useHdr bw k hpl hol hhl htl).1
  omega

private theorem qStepHeadCore_gates_len_of (b : QCircuitBuilder)
    (posW maxW nextW zeroW oneW : List ℕ) (m0 m1 bw : ℕ) (hpl : posW.length = bw)
    (hzl : zeroW.length = bw) (hol : oneW.length = bw) (hnl : nextW.length = bw) :
    (qStepHeadCore b posW maxW nextW zeroW oneW m0 m1).1.gates.length ≤
      b.gates.length + (33 * bw + 14) := by
  have h := (qStepHeadCore_stats b posW maxW nextW zeroW oneW m0 m1 bw hpl hzl hol hnl).1
  omega

attribute [local irreducible] qBuildLtVecBE qBuildMulConstBE qBuildAddConstBE
  qBuildAddVecBE qAddVecCInBE qBuildEqConstBE qBuildEqVec qBuildGateMask
  qBuildSubVecBE qFoldListPure qMaskFoldStep qBuildSelectFromArray
  qTapeSymCore qStepHeadCore qEntStep qWtStep in
private theorem qbP2Pure_gates_only (k : ℕ) :
    let lQ := Nat.clog 2 (k + 2)
    let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
    let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
    (qbP2Pure k).1.gates.length ≤
      7 * bw * bw + 50 * bw + 12 * k * bw + 10 * k + 2 * cfgBits + 2 * lQ + 18 := by
  intro lQ cfgBits bw
  let lHalf := 2 * k + 3 * cfgBits
  have hbwB := buildQStep_bw_bounds k
  have hlQbw : lQ ≤ bw := hbwB.2.1
  have hTakeL : ∀ a n, a + n ≤ lHalf →
      ((((List.range lHalf).map (2 + ·)).drop a).take n).length = n := by
    intro a n han; simp only [List.length_take, List.length_drop, List.length_map,
      List.length_range]; omega
  have hPadL : ∀ xs : List ℕ, xs.length ≤ bw →
      (List.replicate (bw - xs.length) 0 ++ xs).length = bw := by
    intro xs hx; simp only [List.length_append, List.length_replicate]; omega
  have hVSl : ((((List.range lHalf).map (2 + ·)).drop (2 * k + cfgBits)).take cfgBits).length =
      cfgBits := hTakeL _ _ (by dsimp only [lHalf]; omega)
  have hUStL : ((((List.range lHalf).map (2 + ·)).drop (2 * k + 1)).take lQ).length = lQ :=
    hTakeL _ _ (by dsimp only [lHalf, cfgBits]; omega)
  have hUClk : ((((List.range lHalf).map (2 + ·)).drop
      (2 * k + (1 + 4 * lQ + 2 * (k + 1)))).take (k + 1)).length = k + 1 :=
    hTakeL _ _ (by dsimp only [lHalf, cfgBits]; omega)
  have hVPW : (List.replicate (bw - ((((List.range lHalf).map (2 + ·)).drop 0).take lQ).length)
      0 ++ (((List.range lHalf).map (2 + ·)).drop 0).take lQ).length = bw :=
    hPadL _ (by rw [hTakeL 0 lQ (by dsimp only [lHalf, cfgBits]; omega)]; exact hlQbw)
  have hDLW : (List.replicate (bw - ((((List.range lHalf).map (2 + ·)).drop lQ).take lQ).length)
      0 ++ (((List.range lHalf).map (2 + ·)).drop lQ).take lQ).length = bw :=
    hPadL _ (by rw [hTakeL lQ lQ (by dsimp only [lHalf, cfgBits]; omega)]; exact hlQbw)
  have hHLW : (List.replicate (bw -
      ((((List.range lHalf).map (2 + ·)).drop (2 * lQ)).take lQ).length) 0 ++
      (((List.range lHalf).map (2 + ·)).drop (2 * lQ)).take lQ).length = bw :=
    hPadL _ (by rw [hTakeL (2 * lQ) lQ (by dsimp only [lHalf, cfgBits]; omega)]; exact hlQbw)
  have hUStW : (List.replicate (bw -
      ((((List.range lHalf).map (2 + ·)).drop (2 * k + 1)).take lQ).length) 0 ++
      (((List.range lHalf).map (2 + ·)).drop (2 * k + 1)).take lQ).length = bw :=
    hPadL _ (by rw [hUStL]; exact hlQbw)
  have hVec0 : (qBuildConstVecBE bw 0).length = bw := by simp [qBuildConstVecBE]
  have hClkDrop : (((((List.range lHalf).map (2 + ·)).drop
      (2 * k + (1 + 4 * lQ + 2 * (k + 1)))).take (k + 1)).drop 1).length = k := by
    rw [List.length_drop, hUClk]; omega
  have hv48L : ∀ b, (qBuildMulConstBE b (List.replicate (bw -
      ((((List.range lHalf).map (2 + ·)).drop 0).take lQ).length) 0 ++
      (((List.range lHalf).map (2 + ·)).drop 0).take lQ) (48 * (8 + lQ))).2.length = bw :=
    fun b => by rw [(qBuildMulConstBE_gates_len b _ _).2, hVPW]
  have hhdrWL : ∀ b xs, xs.length = bw → (qBuildAddConstBE b xs (3 * lQ)).2.length = bw :=
    fun b xs hx => by rw [(qBuildAddConstBE_gates_len b xs _).2, hx]
  have htotWL : ∀ b xs ys, xs.length = bw → ys.length = bw →
      (qAddVecCInBE b xs ys 0).2.length = bw :=
    fun b xs ys hx hy => by
      rw [qAddVecCInBE_zero, (qBuildAddVecBE_gates_len b xs ys).2, hx, hy, min_self]
  dsimp only [qbP2Pure]
  refine le_of_add_zero_le ?_
  refine gates_step_eq (qFoldListPure_gates_len_of _ _ 8 1 (n := 3) rfl) ?_
  refine gates_step_eq (qBuildGateMask_gates_len _ _ _ 3) ?_
  refine gates_step_eq (qBuildGateMask_gates_len _ _ _ 3) ?_
  refine gates_step (qBuildLtVecBE_gates_len_of _ _ _ hUStW) ?_
  refine gates_step_eq (qBuildGateMask_gates_len _ _ _ 8) ?_
  refine gates_step_eq (qBuildGateMask_gates_len _ _ _ 14) ?_
  refine gates_step_eq (qBuildGateMask_gates_len _ _ _ 8) ?_
  refine gates_step_eq (qBuildGateMask_gates_len _ _ _ 14) ?_
  refine gates_step (qBuildEqConstBE_gates_len_of _ _ 0 hClkDrop) ?_
  refine gates_step_eq (qBuildGateMask_gates_len _ _ _ 3) ?_
  refine gates_step (qBuildEqVec_gates_len_of _ _ _ hUStL) ?_
  refine gates_step (qBuildEqVec_gates_len_of _ _ _ hVSl) ?_
  refine gates_step_eq (qFoldListPure_gates_len_of _ _ 8 1 (n := 8) rfl) ?_
  refine gates_step (qMaskFold_gates_len_of _ _ _ 1 hHLW) ?_
  refine gates_step (qMaskFold_gates_len_of _ _ _ 1 (htotWL _ _ _ (hhdrWL _ _ (hv48L _))
    hDLW)) ?_
  refine gates_step (qBuildLtVecBE_gates_len_of _ _ _ (htotWL _ _ _ (hhdrWL _ _ (hv48L _))
    hDLW)) ?_
  refine gates_step (qAddVecCInBE0_gates_len_of _ _ _ (hhdrWL _ _ (hv48L _))) ?_
  refine gates_step (qBuildAddConstBE_gates_len_of _ _ (3 * lQ) (hv48L _)) ?_
  refine gates_step (qBuildMulConstBE_gates_len_of _ _ (48 * (8 + lQ)) hVPW) ?_
  refine gates_step (qBuildLtVecBE_gates_len_of _ _ _ hHLW) ?_
  refine gates_step (qBuildLtVecBE_gates_len_of _ _ _ hDLW) ?_
  refine gates_step (qBuildLtVecBE_gates_len_of _ _ _ hVPW) ?_
  refine gates_step (qBuildLtVecBE_gates_len_of _ _ _ hVec0) ?_
  have hb0G : (⟨2 + lHalf, []⟩ : QCircuitBuilder).gates.length = 0 := rfl
  rw [hb0G]
  have hKM : k * (6 * bw + 4) = 6 * (k * bw) + 4 * k := by ring
  have hKB : 12 * k * bw = 12 * (k * bw) := by ring
  linarith only [hKM, hKB]

attribute [local irreducible] qBuildLtVecBE qBuildMulConstBE qBuildAddConstBE
  qBuildAddVecBE qAddVecCInBE qBuildEqConstBE qBuildEqVec qBuildGateMask
  qBuildSubVecBE qFoldListPure qMaskFoldStep qBuildSelectFromArray
  qTapeSymCore qStepHeadCore qEntStep qWtStep in
private theorem qbP2Pure_gates_le (k : ℕ) :
    let lQ := Nat.clog 2 (k + 2)
    let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
    let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
    let p2 := qbP2Pure k
    p2.1.gates.length ≤
      7 * bw * bw + 50 * bw + 12 * k * bw + 10 * k + 2 * cfgBits + 2 * lQ + 18 ∧
    p2.2.2.2.2.2.1.length = bw ∧ p2.2.2.2.2.2.2.length = bw := by
  refine ⟨qbP2Pure_gates_only k, ?_, ?_⟩
  · dsimp only [qbP2Pure]
    have hbwB := buildQStep_bw_bounds k
    rw [(qBuildAddConstBE_gates_len _ _ _).2, (qBuildMulConstBE_gates_len _ _ _).2]
    simp only [List.length_append, List.length_replicate, List.length_take,
      List.length_drop, List.length_map, List.length_range]
    have := hbwB.2.1; omega
  · dsimp only [qbP2Pure]
    have hbwB := buildQStep_bw_bounds k
    simp only [List.length_append, List.length_replicate, List.length_take,
      List.length_drop, List.length_map, List.length_range]
    have := hbwB.2.1; omega

attribute [local irreducible] qBuildLtVecBE qBuildMulConstBE qBuildAddConstBE
  qBuildAddVecBE qAddVecCInBE qBuildEqConstBE qBuildEqVec qBuildGateMask
  qBuildSubVecBE qFoldListPure qMaskFoldStep qBuildSelectFromArray
  qTapeSymCore qStepHeadCore qEntStep qWtStep in
private theorem qbP3Pure_gates_only (k : ℕ) (b20 : QCircuitBuilder)
    (hdrW uStW : List ℕ)
    (hHdr : hdrW.length = max (2 * Nat.clog 2 (k + 2) + 4)
      (Nat.clog 2 (48 * (k + 2) * (8 + Nat.clog 2 (k + 2)) + k + 4)))
    (hUSt : uStW.length = max (2 * Nat.clog 2 (k + 2) + 4)
      (Nat.clog 2 (48 * (k + 2) * (8 + Nat.clog 2 (k + 2)) + k + 4))) :
    let bw := max (2 * Nat.clog 2 (k + 2) + 4)
      (Nat.clog 2 (48 * (k + 2) * (8 + Nat.clog 2 (k + 2)) + k + 4))
    (qbP3Pure k b20 hdrW uStW).1.gates.length ≤
      b20.gates.length + (28 * bw * bw + 82 * bw + 8 * k * bw + 8 * k + 24) := by
  intro bw
  change hdrW.length = bw at hHdr; change uStW.length = bw at hUSt
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  have hbwB := buildQStep_bw_bounds k
  have hlQbw : lQ ≤ bw := hbwB.2.1
  have hbw2 : 2 ≤ bw := hbwB.2.2.1
  have hTakeL : ∀ a n, a + n ≤ lHalf →
      ((((List.range lHalf).map (2 + ·)).drop a).take n).length = n := by
    intro a n han; simp only [List.length_take, List.length_drop, List.length_map,
      List.length_range]; omega
  have hPadL : ∀ xs : List ℕ, xs.length ≤ bw →
      (List.replicate (bw - xs.length) 0 ++ xs).length = bw := by
    intro xs hx; simp only [List.length_append, List.length_replicate]; omega
  have hJ : ((((List.range lHalf).map (2 + ·)).drop 0).take k).length = k :=
    hTakeL 0 k (by dsimp only [lHalf, cfgBits]; omega)
  have hY : ((((List.range lHalf).map (2 + ·)).drop k).take k).length = k :=
    hTakeL k k (by dsimp only [lHalf, cfgBits]; omega)
  have hUDH : (List.replicate (bw -
      ((((List.range lHalf).map (2 + ·)).drop (2 * k + 1 + lQ)).take lQ).length) 0 ++
      (((List.range lHalf).map (2 + ·)).drop (2 * k + 1 + lQ)).take lQ).length = bw :=
    hPadL _ (by rw [hTakeL (2 * k + 1 + lQ) lQ (by dsimp only [lHalf, cfgBits]; omega)]
                exact hlQbw)
  have hUWH : (List.replicate (bw -
      ((((List.range lHalf).map (2 + ·)).drop (2 * k + 1 + 2 * lQ)).take lQ).length) 0 ++
      (((List.range lHalf).map (2 + ·)).drop (2 * k + 1 + 2 * lQ)).take lQ).length = bw :=
    hPadL _ (by rw [hTakeL (2 * k + 1 + 2 * lQ) lQ (by dsimp only [lHalf, cfgBits]; omega)]
                exact hlQbw)
  have hUKH : (List.replicate (bw -
      ((((List.range lHalf).map (2 + ·)).drop (2 * k + 1 + 3 * lQ)).take lQ).length) 0 ++
      (((List.range lHalf).map (2 + ·)).drop (2 * k + 1 + 3 * lQ)).take lQ).length = bw :=
    hPadL _ (by rw [hTakeL (2 * k + 1 + 3 * lQ) lQ (by dsimp only [lHalf, cfgBits]; omega)]
                exact hlQbw)
  have hVec1 : (qBuildConstVecBE bw 1).length = bw := by simp [qBuildConstVecBE]
  have hPad2L : ∀ a b0 : ℕ, (List.replicate (bw - ([a, b0] : List ℕ).length) 0 ++
      [a, b0]).length = bw := fun a b0 => hPadL _ (by simp; omega)
  have hWtArrL : ∀ f : ℕ → ℕ, ((List.range (k + 1)).map f).length = k + 1 := fun f => by
    simp only [List.length_map, List.length_range]
  have hMulL : ∀ b xs c, xs.length = bw → (qBuildMulConstBE b xs c).2.length = bw :=
    fun b xs c hx => by rw [(qBuildMulConstBE_gates_len b xs c).2, hx]
  have hAddVL : ∀ b xs ys, xs.length = bw → ys.length = bw →
      (qAddVecCInBE b xs ys 0).2.length = bw := fun b xs ys hx hy => by
    rw [qAddVecCInBE_zero, (qBuildAddVecBE_gates_len b xs ys).2, hx, hy, min_self]
  have hAddCL : ∀ b xs c, xs.length = bw → (qBuildAddConstBE b xs c).2.length = bw :=
    fun b xs c hx => by rw [(qBuildAddConstBE_gates_len b xs c).2, hx]
  dsimp only [qbP3Pure]
  refine le_of_add_zero_le ?_
  refine gates_step (qBuildAddConstBE_gates_len_of _ _ (3 * lQ) (hMulL _ _ (8 + lQ)
    (hAddVL _ _ _ (hAddVL _ _ _ (hAddVL _ _ _ (hMulL _ _ 48 hUSt) (hMulL _ _ 12 (hPad2L _ _)))
      (hMulL _ _ 3 (hPad2L _ _))) (hPad2L _ _)))) ?_
  refine gates_step (qBuildMulConstBE_gates_len_of _ _ (8 + lQ)
    (hAddVL _ _ _ (hAddVL _ _ _ (hAddVL _ _ _ (hMulL _ _ 48 hUSt) (hMulL _ _ 12 (hPad2L _ _)))
      (hMulL _ _ 3 (hPad2L _ _))) (hPad2L _ _))) ?_
  refine gates_step (qAddVecCInBE0_gates_len_of _ _ _
    (hAddVL _ _ _ (hAddVL _ _ _ (hMulL _ _ 48 hUSt) (hMulL _ _ 12 (hPad2L _ _)))
      (hMulL _ _ 3 (hPad2L _ _)))) ?_
  refine gates_step (qAddVecCInBE0_gates_len_of _ _ _
    (hAddVL _ _ _ (hMulL _ _ 48 hUSt) (hMulL _ _ 12 (hPad2L _ _)))) ?_
  refine gates_step (qAddVecCInBE0_gates_len_of _ _ _ (hMulL _ _ 48 hUSt)) ?_
  refine gates_step (qBuildMulConstBE_gates_len_of _ _ 3 (hPad2L _ _)) ?_
  refine gates_step (qBuildMulConstBE_gates_len_of _ _ 12 (hPad2L _ _)) ?_
  refine gates_step (qBuildMulConstBE_gates_len_of _ _ 48 hUSt) ?_
  refine gates_step_eq (qBuildGateMask_gates_len _ _ _ 3) ?_
  refine gates_step_eq (qBuildGateMask_gates_len _ _ _ 8) ?_
  refine gates_step (qBuildSelectFromArray_gates_len_of _ _ _ hUKH (hWtArrL _)) ?_
  refine gates_step (qBuildSelectFromArray_gates_len_of _ _ _ hUKH (hWtArrL _)) ?_
  refine gates_step (qTapeSymCore_gates_len_of _ _ _ _ _ _ false bw k
    hUWH hVec1 hHdr hY) ?_
  refine gates_step (qTapeSymCore_gates_len_of _ _ _ _ _ _ true bw k
    hUDH hVec1 hHdr hJ) ?_
  have hMul1 : 2 * ((k + 1) * (2 * bw + 2)) = 4 * (k * bw) + 4 * bw + 4 * k + 4 := by ring
  have hMul2 : k * (2 * bw + 2) = 2 * (k * bw) + 2 * k := by ring
  have hKB : 8 * k * bw = 8 * (k * bw) := by ring
  linarith only [hMul1, hMul2, hKB]

attribute [local irreducible] qBuildLtVecBE qBuildMulConstBE qBuildAddConstBE
  qBuildAddVecBE qAddVecCInBE qBuildEqConstBE qBuildEqVec qBuildGateMask
  qBuildSubVecBE qFoldListPure qMaskFoldStep qBuildSelectFromArray
  qTapeSymCore qStepHeadCore qEntStep qWtStep in
private theorem qbP3Pure_gates_le (k : ℕ) (b20 : QCircuitBuilder) (hdrW uStW : List ℕ)
    (hHdr : hdrW.length = max (2 * Nat.clog 2 (k + 2) + 4)
      (Nat.clog 2 (48 * (k + 2) * (8 + Nat.clog 2 (k + 2)) + k + 4)))
    (hUSt : uStW.length = max (2 * Nat.clog 2 (k + 2) + 4)
      (Nat.clog 2 (48 * (k + 2) * (8 + Nat.clog 2 (k + 2)) + k + 4))) :
    let bw := max (2 * Nat.clog 2 (k + 2) + 4)
      (Nat.clog 2 (48 * (k + 2) * (8 + Nat.clog 2 (k + 2)) + k + 4))
    let r := qbP3Pure k b20 hdrW uStW
    r.1.gates.length ≤
      b20.gates.length + (28 * bw * bw + 82 * bw + 8 * k * bw + 8 * k + 24) ∧
    r.2.2.length = bw := by
  intro bw
  refine ⟨qbP3Pure_gates_only k b20 hdrW uStW hHdr hUSt, ?_⟩
  have hbw2 : 2 ≤ bw := (buildQStep_bw_bounds k).2.2.1
  have hP2 : ∀ a b : ℕ, (List.replicate (bw - ([a, b] : List ℕ).length) 0 ++
      [a, b]).length = bw := fun _ _ => by
    simp only [List.length_append, List.length_replicate, List.length_cons,
      List.length_nil]; omega
  dsimp only [qbP3Pure]
  rw [(qBuildAddConstBE_gates_len _ _ _).2, (qBuildMulConstBE_gates_len _ _ _).2,
    qAddVecCInBE_zero, (qBuildAddVecBE_gates_len _ _ _).2,
    qAddVecCInBE_zero, (qBuildAddVecBE_gates_len _ _ _).2,
    qAddVecCInBE_zero, (qBuildAddVecBE_gates_len _ _ _).2,
    (qBuildMulConstBE_gates_len _ _ _).2, (qBuildMulConstBE_gates_len _ _ _).2,
    (qBuildMulConstBE_gates_len _ _ _).2, hUSt, hP2, hP2, hP2, min_self, min_self, min_self]

private theorem qbP4Pure_gates_le (k : ℕ) (b61 : QCircuitBuilder)
    (hdrOk acceptStepOk canStep nuClk0 wkValid : ℕ) (entOff : List ℕ)
    (hEntL : entOff.length = max (2 * Nat.clog 2 (k + 2) + 4)
      (Nat.clog 2 (48 * (k + 2) * (8 + Nat.clog 2 (k + 2)) + k + 4))) :
    let lQ := Nat.clog 2 (k + 2)
    let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
    (qbP4Pure k b61 hdrOk acceptStepOk canStep nuClk0 wkValid entOff).1.gates.length ≤
      b61.gates.length +
        ((8 + lQ) * (7 * bw + k * (2 * bw + 2)) +
          119 * bw + 2 * lQ + 2 * (k + 1) * bw + 21 * k + 87) := by
  intro lQ bw
  let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  have hbwB := buildQStep_bw_bounds k
  have hlQbw : lQ ≤ bw := hbwB.2.1
  have hTakeL : ∀ a n, a + n ≤ lHalf →
      ((((List.range lHalf).map (2 + ·)).drop a).take n).length = n := by
    intro a n han; simp only [List.length_take, List.length_drop, List.length_map,
      List.length_range]; omega
  have hPadL : ∀ xs : List ℕ, xs.length ≤ bw →
      (List.replicate (bw - xs.length) 0 ++ xs).length = bw := by
    intro xs hx; simp only [List.length_append, List.length_replicate]; omega
  have hJ : ((((List.range lHalf).map (2 + ·)).drop 0).take k).length = k :=
    hTakeL 0 k (by dsimp only [lHalf, cfgBits]; omega)
  have hVPW : (List.replicate (bw - ((((List.range lHalf).map (2 + ·)).drop 0).take lQ).length)
      0 ++ (((List.range lHalf).map (2 + ·)).drop 0).take lQ).length = bw :=
    hPadL _ (by rw [hTakeL 0 lQ (by dsimp only [lHalf, cfgBits]; omega)]; exact hlQbw)
  have hDLW : (List.replicate (bw - ((((List.range lHalf).map (2 + ·)).drop lQ).take lQ).length)
      0 ++ (((List.range lHalf).map (2 + ·)).drop lQ).take lQ).length = bw :=
    hPadL _ (by rw [hTakeL lQ lQ (by dsimp only [lHalf, cfgBits]; omega)]; exact hlQbw)
  have hUDH : (List.replicate (bw -
      ((((List.range lHalf).map (2 + ·)).drop (2 * k + 1 + lQ)).take lQ).length) 0 ++
      (((List.range lHalf).map (2 + ·)).drop (2 * k + 1 + lQ)).take lQ).length = bw :=
    hPadL _ (by rw [hTakeL (2 * k + 1 + lQ) lQ (by dsimp only [lHalf, cfgBits]; omega)]
                exact hlQbw)
  have hUWH : (List.replicate (bw -
      ((((List.range lHalf).map (2 + ·)).drop (2 * k + 1 + 2 * lQ)).take lQ).length) 0 ++
      (((List.range lHalf).map (2 + ·)).drop (2 * k + 1 + 2 * lQ)).take lQ).length = bw :=
    hPadL _ (by rw [hTakeL (2 * k + 1 + 2 * lQ) lQ (by dsimp only [lHalf, cfgBits]; omega)]
                exact hlQbw)
  have hUKH : (List.replicate (bw -
      ((((List.range lHalf).map (2 + ·)).drop (2 * k + 1 + 3 * lQ)).take lQ).length) 0 ++
      (((List.range lHalf).map (2 + ·)).drop (2 * k + 1 + 3 * lQ)).take lQ).length = bw :=
    hPadL _ (by rw [hTakeL (2 * k + 1 + 3 * lQ) lQ (by dsimp only [lHalf, cfgBits]; omega)]
                exact hlQbw)
  have hVSt : ((((List.range lHalf).map (2 + ·)).drop (2 * k + cfgBits + 1)).take lQ).length =
      lQ := hTakeL _ _ (by dsimp only [lHalf, cfgBits]; omega)
  have hVDH : (List.replicate (bw -
      ((((List.range lHalf).map (2 + ·)).drop (2 * k + cfgBits + 1 + lQ)).take lQ).length) 0 ++
      (((List.range lHalf).map (2 + ·)).drop (2 * k + cfgBits + 1 + lQ)).take lQ).length = bw :=
    hPadL _ (by rw [hTakeL (2 * k + cfgBits + 1 + lQ) lQ (by dsimp only [lHalf, cfgBits]; omega)]
                exact hlQbw)
  have hVWH : (List.replicate (bw -
      ((((List.range lHalf).map (2 + ·)).drop (2 * k + cfgBits + 1 + 2 * lQ)).take lQ).length)
        0 ++ (((List.range lHalf).map (2 + ·)).drop
          (2 * k + cfgBits + 1 + 2 * lQ)).take lQ).length = bw :=
    hPadL _ (by rw [hTakeL (2 * k + cfgBits + 1 + 2 * lQ) lQ
                  (by dsimp only [lHalf, cfgBits]; omega)]; exact hlQbw)
  have hVKH : (List.replicate (bw -
      ((((List.range lHalf).map (2 + ·)).drop (2 * k + cfgBits + 1 + 3 * lQ)).take lQ).length)
        0 ++ (((List.range lHalf).map (2 + ·)).drop
          (2 * k + cfgBits + 1 + 3 * lQ)).take lQ).length = bw :=
    hPadL _ (by rw [hTakeL (2 * k + cfgBits + 1 + 3 * lQ) lQ
                  (by dsimp only [lHalf, cfgBits]; omega)]; exact hlQbw)
  have hUClk : ((((List.range lHalf).map (2 + ·)).drop
      (2 * k + (1 + 4 * lQ + 2 * (k + 1)))).take (k + 1)).length = k + 1 :=
    hTakeL _ _ (by dsimp only [lHalf, cfgBits]; omega)
  have hVClk : ((((List.range lHalf).map (2 + ·)).drop
      (2 * k + cfgBits + (1 + 4 * lQ + 2 * (k + 1)))).take (k + 1)).length = k + 1 :=
    hTakeL _ _ (by dsimp only [lHalf, cfgBits]; omega)
  have hVec0 : (qBuildConstVecBE bw 0).length = bw := by simp [qBuildConstVecBE]
  have hVec1 : (qBuildConstVecBE bw 1).length = bw := by simp [qBuildConstVecBE]
  have hEntBitsL : ∀ b, ((List.range (8 + lQ)).foldl (qEntStep entOff
      ((((List.range lHalf).map (2 + ·)).drop 0).take k)) (b, [])).2.length = 8 + lQ :=
    fun b => by rw [(qEntFold_stats _ _ b _).2.2.1, List.length_range]
  have hNsPad : ∀ b, (List.replicate (bw - (((((List.range (8 + lQ)).foldl (qEntStep entOff
      ((((List.range lHalf).map (2 + ·)).drop 0).take k)) (b, [])).2).drop 8).take lQ).length)
      0 ++ (((((List.range (8 + lQ)).foldl (qEntStep entOff
      ((((List.range lHalf).map (2 + ·)).drop 0).take k)) (b, [])).2).drop 8).take lQ)).length =
      bw := fun b => hPadL _ (by
    have hL : (((((List.range (8 + lQ)).foldl (qEntStep entOff
        ((((List.range lHalf).map (2 + ·)).drop 0).take k)) (b, [])).2).drop 8).take
        lQ).length = lQ := by simp only [List.length_take, List.length_drop, hEntBitsL b]; omega
    rw [hL]; exact hlQbw)
  have hDMaxL : ∀ b, (qBuildAddConstBE b (List.replicate (bw -
      ((((List.range lHalf).map (2 + ·)).drop lQ).take lQ).length) 0 ++
      (((List.range lHalf).map (2 + ·)).drop lQ).take lQ) 1).2.length = bw := fun b => by
    rw [(qBuildAddConstBE_gates_len b _ 1).2, hDLW]
  have hVecKP1 : (qBuildConstVecBE bw (k + 1)).length = bw := by simp [qBuildConstVecBE]
  have hVecK : (qBuildConstVecBE bw k).length = bw := by simp [qBuildConstVecBE]
  dsimp only [qbP4Pure]
  refine le_of_add_zero_le ?_
  refine gates_step_eq (qBuildGateMask_gates_len _ _ _ 8) ?_
  refine gates_step_eq (qBuildGateMask_gates_len _ _ _ 14) ?_
  refine gates_step_eq (qFoldListPure_gates_len_of _ _ 8 1 (n := 13) rfl) ?_
  refine gates_step_eq (qBuildGateMask_gates_len _ _ _ 8) ?_
  refine gates_step (qBuildEqVec_gates_len_of _ _ _ hVClk) ?_
  refine gates_step (qBuildAddConstBE_gates_len_of _ _ 1 hUClk) ?_
  refine gates_step (qWtFold_gates_len_of _ _ _ _ _ _ _ hUKH) ?_
  refine gates_step (qStepHeadCore_gates_len_of _ _ _ _ _ _ _ _ bw
    hUKH hVec0 hVec1 hVKH) ?_
  refine gates_step (qStepHeadCore_gates_len_of _ _ _ _ _ _ _ _ bw
    hUWH hVec0 hVec1 hVWH) ?_
  refine gates_step (qStepHeadCore_gates_len_of _ _ _ _ _ _ _ _ bw
    hUDH hVec0 hVec1 hVDH) ?_
  refine gates_step (qBuildAddConstBE_gates_len_of _ _ 1 hDLW) ?_
  refine gates_step (qBuildEqVec_gates_len_of _ _ _ hVSt) ?_
  refine gates_step (qBuildLtVecBE_gates_len_of _ _ _ (hNsPad _)) ?_
  refine gates_step (qBuildAddConstBE_gates_len_of _ _ 2 hVPW) ?_
  refine gates_step_eq (qBuildGateMask_gates_len _ _ _ 3) ?_
  refine gates_step_eq (qBuildGateMask_gates_len _ _ _ 8) ?_
  refine gates_step_eq (qBuildGateMask_gates_len _ _ _ 3) ?_
  refine gates_step_eq (qBuildGateMask_gates_len _ _ _ 8) ?_
  refine gates_step_eq (qBuildGateMask_gates_len _ _ _ 3) ?_
  refine gates_step_eq (qBuildGateMask_gates_len _ _ _ 8) ?_
  refine gates_step_eq (qBuildGateMask_gates_len _ _ _ 3) ?_
  refine gates_step_eq (qBuildGateMask_gates_len _ _ _ 8) ?_
  refine gates_step (qEntFold_gates_len_of _ _ _ hEntL hJ) ?_
  have hMulWt : (k + 1) * (2 * bw + 12) = 2 * ((k + 1) * bw) + 12 * k + 12 := by ring
  have hAssocWt : 2 * (k + 1) * bw = 2 * ((k + 1) * bw) := by ring
  have hEntEq : (8 + Nat.clog 2 (k + 2)) *
      (7 * max (2 * Nat.clog 2 (k + 2) + 4)
        (Nat.clog 2 (48 * (k + 2) * (8 + Nat.clog 2 (k + 2)) + k + 4)) +
      k * (2 * max (2 * Nat.clog 2 (k + 2) + 4)
        (Nat.clog 2 (48 * (k + 2) * (8 + Nat.clog 2 (k + 2)) + k + 4)) + 2)) =
      (8 + lQ) * (7 * bw + k * (2 * bw + 2)) := rfl
  rw [hEntEq]; linarith only [hMulWt, hAssocWt]

private theorem qbP4Pure_total_gates_le (k : ℕ) :
    let p2 := qbP2Pure k
    let p3 := qbP3Pure k p2.1 p2.2.2.2.2.2.1 p2.2.2.2.2.2.2
    let p4 := qbP4Pure k p3.1 p2.2.1 p2.2.2.1 p2.2.2.2.1 p2.2.2.2.2.1 p3.2.1 p3.2.2
    p4.1.gates.length ≤ 4096 * (k + 2) ^ 3 := by
  set lQ := Nat.clog 2 (k + 2)
  set cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  set bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
  have hP2 := qbP2Pure_gates_le k
  have hP3 := qbP3Pure_gates_le k (qbP2Pure k).1
    (qbP2Pure k).2.2.2.2.2.1 (qbP2Pure k).2.2.2.2.2.2 hP2.2.1 hP2.2.2
  have hP4 := qbP4Pure_gates_le k
    (qbP3Pure k (qbP2Pure k).1 (qbP2Pure k).2.2.2.2.2.1 (qbP2Pure k).2.2.2.2.2.2).1
    (qbP2Pure k).2.1 (qbP2Pure k).2.2.1 (qbP2Pure k).2.2.2.1 (qbP2Pure k).2.2.2.2.1
    (qbP3Pure k (qbP2Pure k).1 (qbP2Pure k).2.2.2.2.2.1 (qbP2Pure k).2.2.2.2.2.2).2.1
    (qbP3Pure k (qbP2Pure k).1 (qbP2Pure k).2.2.2.2.2.1 (qbP2Pure k).2.2.2.2.2.2).2.2 hP3.2
  dsimp only at hP2 hP3 hP4
  have hlQDef : Nat.clog 2 (k + 2) = lQ := rfl
  have hcfgDef : 1 + 4 * lQ + 3 * (k + 1) = cfgBits := rfl
  have hbwDef : max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4)) = bw := rfl
  rw [hlQDef, hbwDef] at hP2 hP3 hP4
  rw [hcfgDef] at hP2
  have hbwB := buildQStep_bw_bounds k
  dsimp only at hbwB
  have hlQle : lQ ≤ k + 2 := hbwB.1
  have hbwLe : bw ≤ 7 * (k + 2) := hbwB.2.2.2
  have hcfgLe : cfgBits ≤ 7 * (k + 2) := by dsimp only [cfgBits]; omega
  let K := k + 2
  have hKDef : K = k + 2 := rfl
  have hK2 : 2 ≤ K := by omega
  have h2K2 : 2 * K ^ 2 ≤ K ^ 3 := by
    calc 2 * K ^ 2 ≤ K * K ^ 2 := Nat.mul_le_mul_right _ hK2
      _ = K ^ 3 := by ring
  have h4K : 4 * K ≤ K ^ 3 := by
    calc 4 * K ≤ (2 * K) * K := Nat.mul_le_mul_right K (by omega)
      _ = 2 * K ^ 2 := by ring
      _ ≤ K ^ 3 := h2K2
  have hbwSq : bw * bw ≤ 49 * K ^ 2 := by
    calc bw * bw ≤ (7 * K) * (7 * K) := Nat.mul_le_mul hbwLe hbwLe
      _ = 49 * K ^ 2 := by ring
  have hkbw : k * bw ≤ 7 * K ^ 2 := by
    calc k * bw ≤ K * (7 * K) := Nat.mul_le_mul (by omega) hbwLe
      _ = 7 * K ^ 2 := by ring
  have hk1bw : (k + 1) * bw ≤ 7 * K ^ 2 := by
    calc (k + 1) * bw ≤ K * (7 * K) := Nat.mul_le_mul (by omega) hbwLe
      _ = 7 * K ^ 2 := by ring
  have hlQ8 : (8 + lQ) * (7 * bw + k * (2 * bw + 2)) ≤ 325 * K ^ 3 := by
    have h8lQ : 8 + lQ ≤ 5 * K := by omega
    have hk2 : k * (2 * bw + 2) ≤ K * (14 * K + 2) := Nat.mul_le_mul (by omega) (by omega)
    have h14 : K * (14 * K + 2) = 14 * K ^ 2 + 2 * K := by ring
    have hKK2 : K ≤ K ^ 2 := by nlinarith
    have hinner : 7 * bw + k * (2 * bw + 2) ≤ 65 * K ^ 2 := by omega
    calc (8 + lQ) * (7 * bw + k * (2 * bw + 2)) ≤ (5 * K) * (65 * K ^ 2) :=
          Nat.mul_le_mul h8lQ hinner
      _ = 325 * K ^ 3 := by ring
  have hQuad : 35 * (bw * bw) + 20 * (k * bw) + 2 * ((k + 1) * bw) ≤ 950 * K ^ 3 := by
    calc 35 * (bw * bw) + 20 * (k * bw) + 2 * ((k + 1) * bw)
        ≤ 1869 * K ^ 2 := by omega
      _ ≤ 950 * 2 * K ^ 2 := by omega
      _ ≤ 950 * K * K ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = 950 * K ^ 3 := by ring
  have hLin : 251 * bw + 39 * k + 2 * cfgBits + 4 * lQ + 129 ≤ 500 * K ^ 3 := by omega
  have hAssoc1 : 7 * bw * bw = 7 * (bw * bw) := by ring
  have hAssoc2 : 28 * bw * bw = 28 * (bw * bw) := by ring
  have hAssoc3 : 12 * k * bw = 12 * (k * bw) := by ring
  have hAssoc4 : 8 * k * bw = 8 * (k * bw) := by ring
  have hAssoc5 : 2 * (k + 1) * bw = 2 * ((k + 1) * bw) := by ring
  have hK3Eq : K ^ 3 = (k + 2) ^ 3 := by rw [hKDef]
  linarith only [hP2.1, hP3.1, hP4, hlQ8, hQuad, hLin, hAssoc1, hAssoc2, hAssoc3, hAssoc4,
    hAssoc5, hK3Eq]

theorem buildQStepCircuit_gates_le (k : ℕ) :
    (buildQStepCircuit k).1.length ≤ 4096 * (k + 2) ^ 3 := by
  have heq := congrArg Prod.fst (buildQStepCircuit_eq_phases k)
  dsimp only at heq
  rw [heq]
  exact qbP4Pure_total_gates_le k

private theorem foldl_coordFold_len (xs : List ℕ) (ops : List T5StageOp) (lH : ℕ)
    (_h : True) :
    (xs.foldl (fun cur i => cur ++ [T5StageOp.coordFold (cur.length - 1) i lH]) ops).length =
      ops.length + xs.length := by
  induction xs generalizing ops with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]; simp; omega

private theorem foldl_projectPair_len (xs : List ℕ) (ops : List T5StageOp) (st0 wStart lH : ℕ) :
    (xs.foldl (fun (stW : List T5StageOp × ℕ) c =>
      let o0 := stW.1; let curSt := stW.2; let p0 := o0.length
      let o1 := o0 ++ [T5StageOp.project curSt (wStart + c) false]
      let p1 := o1.length
      let o2 := o1 ++ [T5StageOp.project curSt (wStart + c) true]
      let o3 := o2 ++ [T5StageOp.bivar p0 p1 false true true true]
      let o4 := (List.range lH).foldl
        (fun cur i => cur ++ [T5StageOp.coordFold (cur.length - 1) i lH]) o3
      (o4, o4.length - 1)) (ops, st0)).1.length = ops.length + xs.length * (3 + lH) := by
  induction xs generalizing ops st0 with
  | nil => simp
  | cons c xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, foldl_coordFold_len _ _ _ trivial]
    simp only [List.length_append, List.length_singleton, List.length_range]
    rw [Nat.succ_mul]
    omega

theorem t5Schedule_length_le (k : ℕ) :
    (t5Schedule k).length ≤ 100000 * (k + 2) ^ 4 := by
  dsimp only [t5Schedule]
  set lQ := Nat.clog 2 (k + 2)
  set cfgBits := 1 + 4 * lQ + 2 * (k + 1) + (k + 1)
  set lHalf := 2 * k + 3 * cfgBits
  have hbwB := buildQStep_bw_bounds k
  dsimp only at hbwB
  have hlQle : lQ ≤ k + 2 := hbwB.1
  have hcfgLe : cfgBits ≤ 7 * (k + 2) := by omega
  have hlHalfLe : lHalf ≤ 23 * (k + 2) := by omega
  have hgLen : (buildQStepCircuit k).1.length ≤ 4096 * (k + 2) ^ 3 :=
    buildQStepCircuit_gates_le k
  have hbase : ([T5StageOp.constBool false, T5StageOp.constBool true] ++
      (List.range lHalf).map T5StageOp.inputVar).length = 2 + lHalf := by simp; omega
  let mapW := fun gW : ℕ => if gW < 2 + lHalf then gW
    else 2 + lHalf + (gW - (2 + lHalf) + 1) * (1 + lHalf) - 1
  have hGates : ∀ (gs : List QCircuitGate) (ops0 : List T5StageOp),
      (gs.foldl (fun (ops : List T5StageOp) g =>
        let ops1 := ops ++ [T5StageOp.bivar (mapW g.in1) (mapW g.in2) g.tt00 g.tt01 g.tt10 g.tt11]
        (List.range lHalf).foldl
          (fun cur i => cur ++ [T5StageOp.coordFold (cur.length - 1) i lHalf]) ops1)
        ops0).length = ops0.length + gs.length * (1 + lHalf) := by
    intro gs
    induction gs with
    | nil => intro ops0; simp
    | cons g gs ih =>
      intro ops0
      simp only [List.foldl_cons, List.length_cons]
      rw [ih, foldl_coordFold_len _ _ _ trivial]
      simp only [List.length_append, List.length_singleton, List.length_range]
      rw [Nat.succ_mul]
      omega
  have hProjPair' : ∀ (xs : List ℕ) (ops0 : List T5StageOp) (st0 : ℕ),
      (xs.foldl (fun (stW : List T5StageOp × ℕ) c =>
        (List.foldl (fun cur i => cur ++ [T5StageOp.coordFold (cur.length - 1) i lHalf])
            (stW.1 ++ [T5StageOp.project stW.2 (2 * k + 2 * cfgBits + c) false] ++
              [T5StageOp.project stW.2 (2 * k + 2 * cfgBits + c) true] ++
              [T5StageOp.bivar stW.1.length
                (stW.1 ++ [T5StageOp.project stW.2 (2 * k + 2 * cfgBits + c) false]).length
                false true true true])
            (List.range lHalf),
          (List.foldl (fun cur i => cur ++ [T5StageOp.coordFold (cur.length - 1) i lHalf])
            (stW.1 ++ [T5StageOp.project stW.2 (2 * k + 2 * cfgBits + c) false] ++
              [T5StageOp.project stW.2 (2 * k + 2 * cfgBits + c) true] ++
              [T5StageOp.bivar stW.1.length
                (stW.1 ++ [T5StageOp.project stW.2 (2 * k + 2 * cfgBits + c) false]).length
                false true true true])
            (List.range lHalf)).length - 1)) (ops0, st0)).1.length =
      ops0.length + xs.length * (3 + lHalf) := by
    intro xs
    induction xs with
    | nil => intro ops0 st0; simp
    | cons _ xs ih =>
      intro ops0 st0
      simp only [List.foldl_cons, List.length_cons]
      rw [ih, foldl_coordFold_len _ _ _ trivial]
      simp only [List.length_append, List.length_singleton, List.length_range]
      rw [Nat.succ_mul]; omega
  have hReach : ∀ (L1 L2 : List ℕ) (rs : List ℕ) (ops0 : List T5StageOp) (r0 : ℕ),
      (rs.foldl (fun (st : List T5StageOp × ℕ) _ =>
        (List.range cfgBits).foldl (fun (stW : List T5StageOp × ℕ) c =>
          (List.foldl (fun cur i => cur ++ [T5StageOp.coordFold (cur.length - 1) i lHalf])
              (stW.1 ++ [T5StageOp.project stW.2 (2 * k + 2 * cfgBits + c) false] ++
                [T5StageOp.project stW.2 (2 * k + 2 * cfgBits + c) true] ++
                [T5StageOp.bivar stW.1.length
                  (stW.1 ++ [T5StageOp.project stW.2 (2 * k + 2 * cfgBits + c) false]).length
                  false true true true])
              (List.range lHalf),
            (List.foldl (fun cur i => cur ++ [T5StageOp.coordFold (cur.length - 1) i lHalf])
              (stW.1 ++ [T5StageOp.project stW.2 (2 * k + 2 * cfgBits + c) false] ++
                [T5StageOp.project stW.2 (2 * k + 2 * cfgBits + c) true] ++
                [T5StageOp.bivar stW.1.length
                  (stW.1 ++ [T5StageOp.project stW.2 (2 * k + 2 * cfgBits + c) false]).length
                  false true true true])
              (List.range lHalf)).length - 1))
          (List.foldl (fun cur i => cur ++ [T5StageOp.coordFold (cur.length - 1) i lHalf])
              (st.1 ++ [T5StageOp.rebind st.2 L1] ++ [T5StageOp.rebind st.2 L2] ++
                [T5StageOp.bivar st.1.length
                  (st.1 ++ [T5StageOp.rebind st.2 L1]).length false false false true])
              (List.range lHalf),
            (List.foldl (fun cur i => cur ++ [T5StageOp.coordFold (cur.length - 1) i lHalf])
              (st.1 ++ [T5StageOp.rebind st.2 L1] ++ [T5StageOp.rebind st.2 L2] ++
                [T5StageOp.bivar st.1.length
                  (st.1 ++ [T5StageOp.rebind st.2 L1]).length false false false true])
              (List.range lHalf)).length - 1)) (ops0, r0)).1.length =
      ops0.length + rs.length * ((3 + lHalf) + cfgBits * (3 + lHalf)) := by
    intro L1 L2 rs
    induction rs with
    | nil => intro ops0 r0; simp
    | cons _ rs ih =>
      intro ops0 r0
      simp only [List.foldl_cons, List.length_cons]
      rw [ih, hProjPair', foldl_coordFold_len _ _ _ trivial]
      simp only [List.length_append, List.length_singleton, List.length_range]
      rw [Nat.succ_mul]
      omega
  have hProjU : ∀ (cs : List ℕ) (ops0 : List T5StageOp),
      (cs.foldl (fun ops c =>
        ops ++ [T5StageOp.project (ops.length - 1) (2 * k + c) false]) ops0).length =
      ops0.length + cs.length := by
    intro cs
    induction cs with
    | nil => intro ops0; simp
    | cons c cs ih =>
      intro ops0; simp only [List.foldl_cons, List.length_cons]; rw [ih]; simp; omega
  have hProjV : ∀ (cs : List ℕ) (ops0 : List T5StageOp),
      (cs.foldl (fun ops c =>
        if c = 0 then ops
        else ops ++ [T5StageOp.project (ops.length - 1) (2 * k + cfgBits + c) false])
        ops0).length ≤ ops0.length + cs.length := by
    intro cs
    induction cs with
    | nil => intro ops0; simp
    | cons c cs ih =>
      intro ops0
      simp only [List.foldl_cons, List.length_cons]
      split_ifs
      · have := ih ops0; omega
      · have := ih (ops0 ++ [T5StageOp.project (ops0.length - 1)
          (2 * k + cfgBits + c) false])
        simp only [List.length_append, List.length_singleton] at this; omega
  have hXor : ∀ (js : List ℕ) (ops0 : List T5StageOp),
      (js.foldl (fun ops j =>
        ops ++ [T5StageOp.xorElim (ops.length - 1) (k + j)]) ops0).length =
      ops0.length + js.length := by
    intro js
    induction js with
    | nil => intro ops0; simp
    | cons j js ih =>
      intro ops0; simp only [List.foldl_cons, List.length_cons]; rw [ih]; simp; omega
  rw [hXor (List.range k)]
  refine le_trans (Nat.add_le_add_right (hProjV (List.range cfgBits) _) _) ?_
  simp only [List.length_append, List.length_singleton]
  rw [hProjU]
  simp only [List.length_append, List.length_singleton]
  simp only [List.length_append, List.length_singleton] at hReach
  rw [hReach, hGates, hbase]
  simp only [List.length_range]
  set K := k + 2
  have hK1 : 1 ≤ K := by omega
  have hK2 : K ≤ K ^ 2 := by
    calc K = 1 * K := (Nat.one_mul K).symm
      _ ≤ K * K := Nat.mul_le_mul_right K hK1
      _ = K ^ 2 := by ring
  have hK3 : K ^ 2 ≤ K ^ 3 := by
    calc K ^ 2 = 1 * K ^ 2 := (Nat.one_mul _).symm
      _ ≤ K * K ^ 2 := Nat.mul_le_mul_right _ hK1
      _ = K ^ 3 := by ring
  have hK4 : K ^ 3 ≤ K ^ 4 := by
    calc K ^ 3 = 1 * K ^ 3 := (Nat.one_mul _).symm
      _ ≤ K * K ^ 3 := Nat.mul_le_mul_right _ hK1
      _ = K ^ 4 := by ring
  have hK14 : K ≤ K ^ 4 := le_trans hK2 (le_trans hK3 hK4)
  have hK34 : K ^ 3 ≤ K ^ 4 := hK4
  have h1K4 : 1 ≤ K ^ 4 := le_trans hK1 hK14
  have hProd1 : (buildQStepCircuit k).1.length * (1 + lHalf) ≤ 98304 * K ^ 4 := by
    calc (buildQStepCircuit k).1.length * (1 + lHalf)
        ≤ (4096 * K ^ 3) * (24 * K) := Nat.mul_le_mul hgLen (by omega)
      _ = 98304 * K ^ 4 := by ring
  have hProd2 : (k + 1) * (3 + lHalf + cfgBits * (3 + lHalf)) ≤ 210 * K ^ 3 := by
    have ha : 3 + lHalf ≤ 26 * K := by omega
    have hb : cfgBits * (3 + lHalf) ≤ 7 * K * (26 * K) := Nat.mul_le_mul hcfgLe ha
    have hc : 7 * K * (26 * K) = 182 * K ^ 2 := by ring
    have hd : 3 + lHalf + cfgBits * (3 + lHalf) ≤ 210 * K ^ 2 := by omega
    calc (k + 1) * (3 + lHalf + cfgBits * (3 + lHalf))
        ≤ K * (210 * K ^ 2) := Nat.mul_le_mul (by omega) hd
      _ = 210 * K ^ 3 := by ring
  omega

theorem t5Schedule_natRoot200_len (M : ℕ) :
    (t5Schedule (natRoot200 M)).length ≤ 25600000 * (M + 2) := by
  calc (t5Schedule (natRoot200 M)).length
      ≤ 100000 * (natRoot200 M + 2) ^ 4 := t5Schedule_length_le (natRoot200 M)
    _ ≤ 100000 * (256 * (M + 2)) := Nat.mul_le_mul_left _ (natRoot200_pow4_le M)
    _ = 25600000 * (M + 2) := by ring


private theorem qbP2Pure_gateInv (k : ℕ) :
    let lHalf := 2 * k + 3 * (1 + 4 * Nat.clog 2 (k + 2) + 3 * (k + 1))
    qGateInv ⟨2 + lHalf, []⟩ (qbP2Pure k).1 := by
  intro lHalf
  dsimp only [qbP2Pure]
  refine qGateInv_trans ?_ (qFoldListPure_gateInv _ _ 8 1)
  refine qGateInv_trans ?_ (qBuildGateMask_gateInv _ _ _ 3)
  refine qGateInv_trans ?_ (qBuildGateMask_gateInv _ _ _ 3)
  refine qGateInv_trans ?_ (qBuildLtVecBE_gateInv _ _ _)
  refine qGateInv_trans ?_ (qBuildGateMask_gateInv _ _ _ 8)
  refine qGateInv_trans ?_ (qBuildGateMask_gateInv _ _ _ 14)
  refine qGateInv_trans ?_ (qBuildGateMask_gateInv _ _ _ 8)
  refine qGateInv_trans ?_ (qBuildGateMask_gateInv _ _ _ 14)
  refine qGateInv_trans ?_ (qBuildEqConstBE_gateInv _ _ 0)
  refine qGateInv_trans ?_ (qBuildGateMask_gateInv _ _ _ 3)
  refine qGateInv_trans ?_ (qBuildEqVec_gateInv _ _ _)
  refine qGateInv_trans ?_ (qBuildEqVec_gateInv _ _ _)
  refine qGateInv_trans ?_ (qFoldListPure_gateInv _ _ 8 1)
  refine qGateInv_trans ?_ (qMaskFold_gateInv _ _ _ 1 _)
  refine qGateInv_trans ?_ (qMaskFold_gateInv _ _ _ 1 _)
  refine qGateInv_trans ?_ (qBuildLtVecBE_gateInv _ _ _)
  refine qGateInv_trans ?_ (qAddVecCInBE_gateInv _ _ _ 0)
  refine qGateInv_trans ?_ (qBuildAddConstBE_gateInv _ _ _)
  refine qGateInv_trans ?_ (qBuildMulConstBE_gateInv _ _ _)
  refine qGateInv_trans ?_ (qBuildLtVecBE_gateInv _ _ _)
  refine qGateInv_trans ?_ (qBuildLtVecBE_gateInv _ _ _)
  refine qGateInv_trans ?_ (qBuildLtVecBE_gateInv _ _ _)
  exact qBuildLtVecBE_gateInv ⟨2 + lHalf, []⟩ _ _

private theorem qbP3Pure_gateInv (k : ℕ) (b20 : QCircuitBuilder) (hdrW uStW : List ℕ) :
    qGateInv b20 (qbP3Pure k b20 hdrW uStW).1 := by
  dsimp only [qbP3Pure]
  refine qGateInv_trans ?_ (qBuildAddConstBE_gateInv _ _ _)
  refine qGateInv_trans ?_ (qBuildMulConstBE_gateInv _ _ _)
  refine qGateInv_trans ?_ (qAddVecCInBE_gateInv _ _ _ 0)
  refine qGateInv_trans ?_ (qAddVecCInBE_gateInv _ _ _ 0)
  refine qGateInv_trans ?_ (qAddVecCInBE_gateInv _ _ _ 0)
  refine qGateInv_trans ?_ (qBuildMulConstBE_gateInv _ _ 3)
  refine qGateInv_trans ?_ (qBuildMulConstBE_gateInv _ _ 12)
  refine qGateInv_trans ?_ (qBuildMulConstBE_gateInv _ uStW 48)
  refine qGateInv_trans ?_ (qBuildGateMask_gateInv _ _ _ 3)
  refine qGateInv_trans ?_ (qBuildGateMask_gateInv _ _ _ 8)
  refine qGateInv_trans ?_ (qBuildSelectFromArray_gateInv _ _ _)
  refine qGateInv_trans ?_ (qBuildSelectFromArray_gateInv _ _ _)
  refine qGateInv_trans ?_ (qTapeSymCore_gateInv _ _ _ _ hdrW _ false)
  exact qTapeSymCore_gateInv b20 _ _ _ hdrW _ true

private theorem qbP4Pure_gateInv (k : ℕ) (b61 : QCircuitBuilder)
    (hdrOk acceptStepOk canStep nuClk0 wkValid : ℕ) (entOff : List ℕ) :
    qGateInv b61 (qbP4Pure k b61 hdrOk acceptStepOk canStep nuClk0 wkValid entOff).1 := by
  dsimp only [qbP4Pure]
  refine qGateInv_trans ?_ (qBuildGateMask_gateInv _ _ _ 8)
  refine qGateInv_trans ?_ (qBuildGateMask_gateInv _ _ _ 14)
  refine qGateInv_trans ?_ (qFoldListPure_gateInv _ _ 8 1)
  refine qGateInv_trans ?_ (qBuildGateMask_gateInv _ _ _ 8)
  refine qGateInv_trans ?_ (qBuildEqVec_gateInv _ _ _)
  refine qGateInv_trans ?_ (qBuildAddConstBE_gateInv _ _ _)
  refine qGateInv_trans ?_ (qWtFold_gateInv _ _ _ _ _ _ 1 _)
  refine qGateInv_trans ?_ (qStepHeadCore_gateInv _ _ _ _ _ _ _ _)
  refine qGateInv_trans ?_ (qStepHeadCore_gateInv _ _ _ _ _ _ _ _)
  refine qGateInv_trans ?_ (qStepHeadCore_gateInv _ _ _ _ _ _ _ _)
  refine qGateInv_trans ?_ (qBuildAddConstBE_gateInv _ _ _)
  refine qGateInv_trans ?_ (qBuildEqVec_gateInv _ _ _)
  refine qGateInv_trans ?_ (qBuildLtVecBE_gateInv _ _ _)
  refine qGateInv_trans ?_ (qBuildAddConstBE_gateInv _ _ _)
  refine qGateInv_trans ?_ (qBuildGateMask_gateInv _ _ _ 3)
  refine qGateInv_trans ?_ (qBuildGateMask_gateInv _ _ _ 8)
  refine qGateInv_trans ?_ (qBuildGateMask_gateInv _ _ _ 3)
  refine qGateInv_trans ?_ (qBuildGateMask_gateInv _ _ _ 8)
  refine qGateInv_trans ?_ (qBuildGateMask_gateInv _ _ _ 3)
  refine qGateInv_trans ?_ (qBuildGateMask_gateInv _ _ _ 8)
  refine qGateInv_trans ?_ (qBuildGateMask_gateInv _ _ _ 3)
  refine qGateInv_trans ?_ (qBuildGateMask_gateInv _ _ _ 8)
  exact qEntFold_gateInv entOff _ b61 _

attribute [local irreducible] qbP2Pure qbP3Pure qbP4Pure in
theorem qbPhases_bounds (k : ℕ) :
    let lQ := Nat.clog 2 (k + 2)
    let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
    let lHalf := 2 * k + 3 * cfgBits
    let b0 : QCircuitBuilder := ⟨2 + lHalf, []⟩
    let p2 := qbP2Pure k
    let p3 := qbP3Pure k p2.1 p2.2.2.2.2.2.1 p2.2.2.2.2.2.2
    let p4 := qbP4Pure k p3.1 p2.2.1 p2.2.2.1 p2.2.2.2.1 p2.2.2.2.2.1 p3.2.1 p3.2.2
    qGateInv b0 p2.1 ∧ qGateInv p2.1 p3.1 ∧ qGateInv p3.1 p4.1 ∧
    p4.1.gates.length ≤ 4096 * (k + 2) ^ 3 ∧
    (∀ b, qGateInv b0 b → qGateInv b p4.1 →
      b.gates.length ≤ 4096 * (k + 2) ^ 3 ∧ b.nextWire = 2 + lHalf + b.gates.length) := by
  intro lQ cfgBits lHalf b0 p2 p3 p4
  have h02 : qGateInv b0 p2.1 := qbP2Pure_gateInv k
  have h23 : qGateInv p2.1 p3.1 :=
    qbP3Pure_gateInv k p2.1 p2.2.2.2.2.2.1 p2.2.2.2.2.2.2
  have h34 : qGateInv p3.1 p4.1 :=
    qbP4Pure_gateInv k p3.1 p2.2.1 p2.2.2.1 p2.2.2.2.1 p2.2.2.2.2.1 p3.2.1 p3.2.2
  have h4le : p4.1.gates.length ≤ 4096 * (k + 2) ^ 3 := qbP4Pure_total_gates_le k
  refine ⟨h02, h23, h34, h4le, fun b hb0 hb4 => ?_⟩
  exact ⟨le_trans hb4.1 h4le, by have := hb0.2; dsimp only [b0] at this; omega⟩

/-- Offsets of all circuit-builder helper subroutines used by `buildQStepCircuitCode`. -/
structure QBuildOffsets where
  offQBConstBE : ℕ
  offQBCopyPad : ℕ
  offQBGate : ℕ
  offQBMux : ℕ
  offQBFold : ℕ
  offQBEqVec : ℕ
  offQBEqConstBE : ℕ
  offQBLtVecBE : ℕ
  offQBAddVecCInBE : ℕ
  offQBSubVecBE : ℕ
  offQBAddConstBE : ℕ
  offQBMulConstBE : ℕ
  offQBSelectArr : ℕ
  offQBMaskFold : ℕ
  offQBEntFold : ℕ
  offQBWtFold : ℕ
  offQBStepHead : ℕ
  offQBTapeSym : ℕ

structure QBuildSpecs (lib : List MiniInstr) (offs : QBuildOffsets) (cfg : MiniCfg)
    (dataBits witBits : ℕ → Bool) : Prop where
  hConst : MiniSubSpec qbConstBECode lib offs.offQBConstBE cfg dataBits witBits
    (fun _ a => QBConstBEPre cfg a) (fun m0 a m' r' => QBConstBEPost cfg m0 m' a r')
    (fun a => qbConstBEMem (a.getD 0 0)) (fun a => qbConstBETime (a.getD 0 0))
  hCopy : MiniSubSpec qbCopyPadCode lib offs.offQBCopyPad cfg dataBits witBits
    (QBCopyPadPre cfg) (fun m0 a m' r' => QBCopyPadPost cfg m0 m' a r')
    (fun a => qbCopyPadMem (a.getD 2 0) (a.getD 4 0))
    (fun a => qbCopyPadTime (a.getD 2 0))
  hGate : MiniMutSubSpec qbGateCode lib offs.offQBGate cfg dataBits witBits builderMutOf
    (QBGatePre cfg) (QBGatePost cfg) (fun _ => qbGateMem) (fun _ => qbGateTime)
  hMux : MiniMutSubSpec (qbMuxCode offs.offQBGate) lib offs.offQBMux cfg dataBits witBits
    builderMutOf (QBMuxPre cfg) (QBMuxPost cfg) (fun _ => qbMuxMem) (fun _ => qbMuxTime)
  hFold : MiniMutSubSpec (qbFoldCode offs.offQBGate) lib offs.offQBFold cfg dataBits witBits
    builderMutOf (QBFoldPre cfg) (QBFoldPost cfg)
    (fun a => qbFoldMem (a.getD 4 0)) (fun a => qbFoldTime (a.getD 4 0))
  hEq : MiniMutSubSpec (qbEqVecCode offs.offQBGate offs.offQBFold) lib offs.offQBEqVec
    cfg dataBits witBits builderMutOf (QBEqVecPre cfg) (QBEqVecPost cfg)
    (fun a => qbEqVecMem (a.getD 5 0)) (fun a => qbEqVecTime (a.getD 5 0))
  hEqC : MiniMutSubSpec (qbEqConstBECode offs.offQBConstBE offs.offQBEqVec) lib
    offs.offQBEqConstBE cfg dataBits witBits builderMutOf (QBEqConstBEPre cfg)
    (QBEqConstBEPost cfg)
    (fun a => qbEqConstBEMem (a.getD 4 0)) (fun a => qbEqConstBETime (a.getD 4 0))
  hLt : MiniMutSubSpec (qbLtVecBECode offs.offQBGate) lib offs.offQBLtVecBE
    cfg dataBits witBits builderMutOf (QBLtVecBEPre cfg) (QBLtVecBEPost cfg)
    (fun a => qbLtVecBEMem (a.getD 5 0)) (fun a => qbLtVecBETime (a.getD 5 0))
  hAdd : MiniMutSubSpec (qbAddVecCInBECode offs.offQBGate) lib offs.offQBAddVecCInBE
    cfg dataBits witBits builderMutOf (QBAddVecCInPre cfg) (QBAddVecCInPost cfg)
    (fun a => qbAddVecMem (a.getD 5 0)) (fun a => qbAddVecTime (a.getD 5 0))
  hSub : MiniMutSubSpec (qbSubVecBECode offs.offQBGate offs.offQBAddVecCInBE) lib
    offs.offQBSubVecBE cfg dataBits witBits builderMutOf (QBSubVecBEPre cfg) (QBSubVecBEPost cfg)
    (fun a => qbSubVecMem (a.getD 5 0)) (fun a => qbSubVecTime (a.getD 5 0))
  hAddC : MiniMutSubSpec (qbAddConstBECode offs.offQBConstBE offs.offQBAddVecCInBE) lib
    offs.offQBAddConstBE cfg dataBits witBits builderMutOf (QBAddConstBEPre cfg)
    (QBAddConstBEPost cfg)
    (fun a => qbAddConstMem (a.getD 4 0)) (fun a => qbAddConstTime (a.getD 4 0))
  hMulC : MiniMutSubSpec (qbMulConstBECode offs.offQBCopyPad offs.offQBAddVecCInBE) lib
    offs.offQBMulConstBE cfg dataBits witBits builderMutOf (QBMulConstBEPre cfg)
    (QBMulConstBEPost cfg)
    (fun a => qbMulConstMem (a.getD 4 0)) (fun a => qbMulConstTime (a.getD 4 0))
  hSel : MiniMutSubSpec
    (qbSelectArrCode offs.offQBGate offs.offQBFold offs.offQBEqConstBE) lib
    offs.offQBSelectArr cfg dataBits witBits builderMutOf (QBSelectArrPre cfg)
    (QBSelectArrPost cfg)
    (fun a => qbSelectMem (a.getD 4 0) (a.getD 6 0))
    (fun a => qbSelectTime (a.getD 4 0) (a.getD 6 0))
  hMask : MiniMutSubSpec
    (qbMaskFoldCode offs.offQBConstBE offs.offQBGate offs.offQBLtVecBE) lib
    offs.offQBMaskFold cfg dataBits witBits builderMutOf (QBMaskFoldPre cfg)
    (QBMaskFoldPost cfg)
    (fun a => qbMaskFoldMem (a.getD 4 0) (a.getD 6 0))
    (fun a => qbMaskFoldTime (a.getD 4 0) (a.getD 6 0))
  hEnt : MiniMutSubSpec (qbEntFoldCode offs.offQBAddConstBE offs.offQBSelectArr) lib
    offs.offQBEntFold cfg dataBits witBits builderMutOf (QBEntFoldPre cfg) (QBEntFoldPost cfg)
    (fun a => qbEntFoldMem (a.getD 4 0) (a.getD 6 0) (a.getD 7 0))
    (fun a => qbEntFoldTime (a.getD 4 0) (a.getD 6 0) (a.getD 7 0))
  hWt : MiniMutSubSpec (qbWtFoldCode offs.offQBEqConstBE offs.offQBMux offs.offQBGate) lib
    offs.offQBWtFold cfg dataBits witBits builderMutOf (QBWtFoldPre cfg) (QBWtFoldPost cfg)
    (fun a => qbWtFoldMem (a.getD 4 0) (a.getD 9 0))
    (fun a => qbWtFoldTime (a.getD 4 0) (a.getD 9 0))
  hSH : MiniMutSubSpec
    (qbStepHeadCode offs.offQBGate offs.offQBLtVecBE offs.offQBSubVecBE
      offs.offQBAddVecCInBE offs.offQBEqVec) lib
    offs.offQBStepHead cfg dataBits witBits builderMutOf (QBStepHeadPre cfg) (QBStepHeadPost cfg)
    (fun a => qbStepHeadMem (a.getD 8 0)) (fun a => qbStepHeadTime (a.getD 8 0))
  hTS : MiniMutSubSpec
    (qbTapeSymCode offs.offQBGate offs.offQBEqConstBE offs.offQBLtVecBE offs.offQBEqVec
      offs.offQBSubVecBE offs.offQBAddVecCInBE offs.offQBSelectArr) lib
    offs.offQBTapeSym cfg dataBits witBits builderMutOf (QBTapeSymPre cfg) (QBTapeSymPost cfg)
    (fun a => qbTapeSymMem (a.getD 7 0) (a.getD 9 0))
    (fun a => qbTapeSymTime (a.getD 7 0) (a.getD 9 0))

theorem qBuildSpecs_mono_lib {lib1 lib2 : List MiniInstr} {offs : QBuildOffsets}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hext : CodeExtends lib1 lib2) (h : QBuildSpecs lib1 offs cfg dataBits witBits) :
    QBuildSpecs lib2 offs cfg dataBits witBits :=
  ⟨miniSubSpec_mono_lib hext h.hConst, miniSubSpec_mono_lib hext h.hCopy,
   miniMutSubSpec_mono_lib hext h.hGate, miniMutSubSpec_mono_lib hext h.hMux,
   miniMutSubSpec_mono_lib hext h.hFold, miniMutSubSpec_mono_lib hext h.hEq,
   miniMutSubSpec_mono_lib hext h.hEqC, miniMutSubSpec_mono_lib hext h.hLt,
   miniMutSubSpec_mono_lib hext h.hAdd, miniMutSubSpec_mono_lib hext h.hSub,
   miniMutSubSpec_mono_lib hext h.hAddC, miniMutSubSpec_mono_lib hext h.hMulC,
   miniMutSubSpec_mono_lib hext h.hSel, miniMutSubSpec_mono_lib hext h.hMask,
   miniMutSubSpec_mono_lib hext h.hEnt, miniMutSubSpec_mono_lib hext h.hWt,
   miniMutSubSpec_mono_lib hext h.hSH, miniMutSubSpec_mono_lib hext h.hTS⟩

/-- Memory invariant for a read-only gate array `[in1_0, in2_0, mask_0, ...]`. -/
def QCircuitGatesMemOk (cfg : MiniCfg) (mem : List ℕ)
    (gatesPtr : ℕ) (gs : List QCircuitGate) : Prop :=
  gatesPtr + 3 * gs.length ≤ mem.length ∧ gatesPtr + 3 * gs.length < 2 ^ cfg.W ∧
  (∀ a, gatesPtr ≤ a ∧ a < gatesPtr + 3 * gs.length → a ≠ cfg.M) ∧
  ∀ j (hj : j < gs.length),
    mem.getD (gatesPtr + 3 * j) 0 = gs[j].in1 ∧
    mem.getD (gatesPtr + 3 * j + 1) 0 = gs[j].in2 ∧
    mem.getD (gatesPtr + 3 * j + 2) 0 = gateMask gs[j] ∧
    gs[j].in1 < 2 ^ cfg.W ∧ gs[j].in2 < 2 ^ cfg.W

def QBuildQStepPre (cfg : MiniCfg) (args : List ℕ) : Prop :=
  ∃ k, args = [k] ∧ 65536 * (k + 2) ^ 3 < 2 ^ cfg.W

def QBuildQStepPost (cfg : MiniCfg) (m0 mem : List ℕ) (args res : List ℕ) : Prop :=
  ∃ k outPtr gatesPtr, args = [k] ∧ res = [outPtr] ∧ m0.length ≤ outPtr ∧ m0.length ≤ gatesPtr ∧
    ArrOk cfg mem outPtr [(buildQStepCircuit k).1.length, (buildQStepCircuit k).2, gatesPtr] ∧
    QCircuitGatesMemOk cfg mem gatesPtr (buildQStepCircuit k).1

theorem qCircuitGatesMemOk_frameFalse {cfg : MiniCfg} {s0 s1 : MiniState}
    {gatesPtr : ℕ} {gs : List QCircuitGate} (hfr : MemFrame cfg.M (fun _ => False) s0 s1)
    (hg : QCircuitGatesMemOk cfg s0.mem gatesPtr gs) :
    QCircuitGatesMemOk cfg s1.mem gatesPtr gs := by
  rcases hg with ⟨h1, h2, hnm, hgs⟩
  refine ⟨le_trans h1 hfr.1, h2, hnm, fun j hj => ?_⟩
  have gj := hgs j hj
  have heq : ∀ a, a < s0.mem.length → a ≠ cfg.M → s1.mem.getD a 0 = s0.mem.getD a 0 :=
    fun a ha hne => by
      have h := hfr.2 a ha (fun x => x) hne
      rw [List.getD_eq_getElem?_getD, h, ← List.getD_eq_getElem?_getD]
  refine ⟨?_, ?_, ?_, gj.2.2.2.1, gj.2.2.2.2⟩
  · rw [heq _ (by omega) (hnm _ (by omega))]; exact gj.1
  · rw [heq _ (by omega) (hnm _ (by omega))]; exact gj.2.1
  · rw [heq _ (by omega) (hnm _ (by omega))]; exact gj.2.2.1

theorem qCircuitGatesMemOk_frameDisj {cfg : MiniCfg} {Mut : ℕ → Prop} {s0 s1 : MiniState}
    {gatesPtr : ℕ} {gs : List QCircuitGate} (hfr : MemFrame cfg.M Mut s0 s1)
    (hdisj : ∀ a, gatesPtr ≤ a ∧ a < gatesPtr + 3 * gs.length → ¬ Mut a)
    (hg : QCircuitGatesMemOk cfg s0.mem gatesPtr gs) :
    QCircuitGatesMemOk cfg s1.mem gatesPtr gs := by
  rcases hg with ⟨h1, h2, hnm, hgs⟩
  refine ⟨le_trans h1 hfr.1, h2, hnm, fun j hj => ?_⟩
  have gj := hgs j hj
  have heq : ∀ a, gatesPtr ≤ a → a < gatesPtr + 3 * gs.length → a ≠ cfg.M →
      s1.mem.getD a 0 = s0.mem.getD a 0 := fun a ha1 ha2 hne => by
    have h := hfr.2 a (by omega) (hdisj a ⟨ha1, ha2⟩) hne
    rw [List.getD_eq_getElem?_getD, h, ← List.getD_eq_getElem?_getD]
  refine ⟨?_, ?_, ?_, gj.2.2.2.1, gj.2.2.2.2⟩
  · rw [heq _ (by omega) (by omega) (hnm _ (by omega))]; exact gj.1
  · rw [heq _ (by omega) (by omega) (hnm _ (by omega))]; exact gj.2.1
  · rw [heq _ (by omega) (by omega) (hnm _ (by omega))]; exact gj.2.2.1

theorem qbBuildQStepPost_frame {cfg : MiniCfg} {m0 m1 m2 : MiniState} {args res : List ℕ}
    (h01 : MemFrame cfg.M (fun _ => False) m0 m1)
    (h12 : MemFrame cfg.M (fun _ => False) m1 m2)
    (hp : QBuildQStepPost cfg m1.mem m1.mem args res) :
    QBuildQStepPost cfg m0.mem m2.mem args res := by
  rcases hp with ⟨k, oP, gP, ha, hr, ho, hg0, harr, hg⟩
  exact ⟨k, oP, gP, ha, hr, le_trans h01.1 ho, le_trans h01.1 hg0, arrOk_frameFalse h12 harr,
    qCircuitGatesMemOk_frameFalse h12 hg⟩

abbrev rK : Fin 56 := 0
abbrev rLQ : Fin 56 := 1
abbrev rCfgBits : Fin 56 := 2
abbrev rLHalf : Fin 56 := 3
abbrev rBw : Fin 56 := 4
abbrev rBPtr : Fin 56 := 5
abbrev rGPtr : Fin 56 := 6
abbrev rMaxG : Fin 56 := 7
abbrev rInit : Fin 56 := 8
abbrev rWtHi : Fin 56 := 9
abbrev rWtLo : Fin 56 := 10
abbrev rCfgSink : Fin 56 := 11
abbrev rVec0 : Fin 56 := 12
abbrev rVec1 : Fin 56 := 13
abbrev rVecK : Fin 56 := 14
abbrev rVecKP1 : Fin 56 := 15
abbrev rVProgW : Fin 56 := 16
abbrev rDLenW : Fin 56 := 17
abbrev rHLenW : Fin 56 := 18
abbrev rUDHW : Fin 56 := 19
abbrev rUWHW : Fin 56 := 20
abbrev rUKHW : Fin 56 := 21
abbrev rUBase : Fin 56 := 22
abbrev rVBase : Fin 56 := 23
abbrev rHdrW : Fin 56 := 24
abbrev rHdrOk : Fin 56 := 25
abbrev rAcceptStepOk : Fin 56 := 26
abbrev rW0 : Fin 56 := 27
abbrev rW1 : Fin 56 := 28
abbrev rW2 : Fin 56 := 29
abbrev rW3 : Fin 56 := 30
abbrev rW4 : Fin 56 := 31
abbrev rW5 : Fin 56 := 32
abbrev rW6 : Fin 56 := 33
abbrev rW7 : Fin 56 := 34
abbrev rW8 : Fin 56 := 35
abbrev rW9 : Fin 56 := 36
abbrev rW10 : Fin 56 := 37
abbrev rW11 : Fin 56 := 38
abbrev rW12 : Fin 56 := 39
abbrev rT0 : Fin 56 := 40
abbrev rT1 : Fin 56 := 41
abbrev rT2 : Fin 56 := 42
abbrev rT3 : Fin 56 := 43
abbrev rT4 : Fin 56 := 44
abbrev rT5 : Fin 56 := 45
abbrev rT6 : Fin 56 := 46
abbrev rT7 : Fin 56 := 47
abbrev rT8 : Fin 56 := 48
abbrev rT9 : Fin 56 := 49
abbrev rA0 : Fin 56 := 50
abbrev rA1 : Fin 56 := 51
abbrev rA2 : Fin 56 := 52
abbrev rA3 : Fin 56 := 53
abbrev rA4 : Fin 56 := 54
abbrev rA5 : Fin 56 := 55

def qbSet (i : Fin 56) (e : MiniExpr 56) : List MiniInstr :=
  seqMini (e.compile 0) (setLocalProg 0 i.1)

def qbAlloc (i : Fin 56) (lenE : MiniExpr 56) : List MiniInstr :=
  seqMini (lenE.compile 0) (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 i.1))

def qbStore (addrE valE : MiniExpr 56) : List MiniInstr :=
  seqMini (addrE.compile 0) (seqMini (valE.compile 1) [⟨.store, 0⟩])

def qbCall (off : ℕ) (iOut : Fin 56) (args : List (MiniExpr 56)) : List MiniInstr :=
  seqMini (compileArgs 0 args) (seqMini [⟨.call, off⟩] (setLocalProg 0 iOut.1))

def qbCallB (off : ℕ) (iOut : Fin 56) (args : List (MiniExpr 56)) : List MiniInstr :=
  qbCall off iOut ([.var rBPtr, .var rGPtr, .var rMaxG] ++ args)

def qbG (off : ℕ) (iOut : Fin 56) (w1E w2E : MiniExpr 56) (mask : ℕ) :
    List MiniInstr :=
  qbCallB off iOut [w1E, w2E, .const mask]

def qbNotBoth (off : ℕ) (iOut : Fin 56) (xE yE : MiniExpr 56) : List MiniInstr :=
  seqMini (qbG off rT9 xE yE 8) (qbG off iOut (.var rT9) (.var rT9) 3)

def qbAndFoldList (off : ℕ) (iOut : Fin 56) : List (Fin 56) → List MiniInstr
  | [] => []
  | w :: ws => seqMini (qbG off iOut (.var iOut) (.var w) 8) (qbAndFoldList off iOut ws)

def qbAndFold (off : ℕ) (iOut : Fin 56) (ws : List (Fin 56)) : List MiniInstr :=
  seqMini (qbSet iOut (.const 1)) (qbAndFoldList off iOut ws)

def qbSeqs : List (List MiniInstr) → List MiniInstr
  | [] => []
  | [x] => x
  | x :: xs => seqMini x (qbSeqs xs)

def qbP0Body : List MiniInstr :=
  let s1 := qbSet rLQ (.clog2 (.bin .add (.var rK) (.const 2)))
  let s2 := qbSet rCfgBits
    (.bin .add (.bin .add (.const 1) (.bin .mul (.const 4) (.var rLQ)))
      (.bin .mul (.const 3) (.bin .add (.var rK) (.const 1))))
  let s3 := qbSet rLHalf
    (.bin .add (.bin .mul (.const 2) (.var rK)) (.bin .mul (.const 3) (.var rCfgBits)))
  let s4a := qbSet rT0 (.bin .add (.bin .mul (.const 2) (.var rLQ)) (.const 4))
  let s4b := qbSet rT1 (.clog2 (.bin .add (.bin .add
    (.bin .mul (.bin .mul (.const 48) (.bin .add (.var rK) (.const 2)))
      (.bin .add (.const 8) (.var rLQ)))
    (.var rK)) (.const 4)))
  let s4c := seqMini ((MiniExpr.bin .lt (.var rT0) (.var rT1) : MiniExpr 56).compile 0)
    (ifJzMini (qbSet rBw (.var rT0)) (qbSet rBw (.var rT1)))
  let s5a := qbSet rT0 (.bin .add (.var rK) (.const 2))
  let s5b := qbSet rMaxG (.bin .mul (.const 8192)
    (.bin .mul (.bin .mul (.var rT0) (.var rT0)) (.var rT0)))
  let s6a := qbAlloc rBPtr (.const 2)
  let s6b := qbStore (.var rBPtr) (.bin .add (.const 2) (.var rLHalf))
  let s7 := qbAlloc rGPtr (.bin .mul (.const 3) (.var rMaxG))
  let s8a := qbAlloc rInit (.var rLHalf)
  let s8b := qbSet rT2 (.const 0)
  let s8c := whileMini ((MiniExpr.bin .lt (.var rT2) (.var rLHalf) : MiniExpr 56).compile 0)
    (seqMini (qbStore (.bin .add (.var rInit) (.var rT2)) (.bin .add (.const 2) (.var rT2)))
      (qbSet rT2 (.bin .add (.var rT2) (.const 1))))
  let s9a := qbSet rUBase (.bin .add (.var rInit) (.bin .mul (.const 2) (.var rK)))
  let s9b := qbSet rVBase (.bin .add (.var rUBase) (.var rCfgBits))
  let s10a := qbSet rT1 (.bin .add (.var rK) (.const 1))
  let s10b := qbAlloc rWtHi (.var rT1)
  let s10c := qbAlloc rWtLo (.var rT1)
  let s10d := qbSet rT0
    (.bin .add (.bin .add (.const 3) (.bin .mul (.const 2) (.var rK)))
      (.bin .mul (.const 4) (.var rLQ)))
  let s10e := qbSet rT2 (.const 0)
  let s10f := whileMini ((MiniExpr.bin .lt (.var rT2) (.var rT1) : MiniExpr 56).compile 0)
    (qbSeqs [
      qbStore (.bin .add (.var rWtHi) (.var rT2))
        (.bin .add (.var rT0) (.bin .mul (.const 2) (.var rT2))),
      qbStore (.bin .add (.var rWtLo) (.var rT2))
        (.bin .add (.bin .add (.var rT0) (.bin .mul (.const 2) (.var rT2))) (.const 1)),
      qbSet rT2 (.bin .add (.var rT2) (.const 1))])
  let s11a := qbAlloc rCfgSink (.var rCfgBits)
  let s11b := qbStore (.var rCfgSink) (.const 1)
  qbSeqs [s1, s2, s3, s4a, s4b, s4c, s5a, s5b, s6a, s6b, s7, s8a, s8b, s8c, s9a, s9b,
    s10a, s10b, s10c, s10d, s10e, s10f, s11a, s11b]

def qbP1Body (offs : QBuildOffsets) : List MiniInstr :=
  let c0 := qbCall offs.offQBConstBE rVec0 [.var rBw, .const 0]
  let c1 := qbCall offs.offQBConstBE rVec1 [.var rBw, .const 1]
  let ck := qbCall offs.offQBConstBE rVecK [.var rBw, .var rK]
  let sk1 := qbSet rA0 (.bin .add (.var rK) (.const 1))
  let ck1 := qbCall offs.offQBConstBE rVecKP1 [.var rBw, .var rA0]
  let sPad := qbSet rA4 (.bin .sub (.var rBw) (.var rLQ))
  let pVP := qbCall offs.offQBCopyPad rVProgW
    [.var rInit, .const 0, .var rLQ, .var rA4, .var rBw]
  let sDL := qbSet rA0 (.bin .add (.var rInit) (.var rLQ))
  let pDL := qbCall offs.offQBCopyPad rDLenW [.var rA0, .const 0, .var rLQ, .var rA4, .var rBw]
  let sHL := qbSet rA0 (.bin .add (.var rInit) (.bin .mul (.const 2) (.var rLQ)))
  let pHL := qbCall offs.offQBCopyPad rHLenW [.var rA0, .const 0, .var rLQ, .var rA4, .var rBw]
  let sUS := qbSet rA0 (.bin .add (.var rUBase) (.const 1))
  let pUS := qbCall offs.offQBCopyPad rT0 [.var rA0, .const 0, .var rLQ, .var rA4, .var rBw]
  let sUD := qbSet rA0 (.bin .add (.var rUBase) (.bin .add (.const 1) (.var rLQ)))
  let pUD := qbCall offs.offQBCopyPad rUDHW [.var rA0, .const 0, .var rLQ, .var rA4, .var rBw]
  let sUW := qbSet rA0
    (.bin .add (.var rUBase) (.bin .add (.const 1) (.bin .mul (.const 2) (.var rLQ))))
  let pUW := qbCall offs.offQBCopyPad rUWHW [.var rA0, .const 0, .var rLQ, .var rA4, .var rBw]
  let sUK := qbSet rA0
    (.bin .add (.var rUBase) (.bin .add (.const 1) (.bin .mul (.const 3) (.var rLQ))))
  let pUK := qbCall offs.offQBCopyPad rUKHW [.var rA0, .const 0, .var rLQ, .var rA4, .var rBw]
  qbSeqs [c0, c1, ck, sk1, ck1, sPad, pVP, sDL, pDL, sHL, pHL, sUS, pUS, sUD, pUD, sUW, pUW,
    sUK, pUK]

def qbP2Body (offs : QBuildOffsets) : List MiniInstr :=
  let b1 := qbSet rT1 (.bin .eq (.bin .lt (.var rK) (.const 2)) (.const 0))
  let b2 := qbCallB offs.offQBLtVecBE rT2 [.var rVec0, .var rVProgW, .var rBw]
  let b3 := qbCallB offs.offQBLtVecBE rT4 [.var rVProgW, .var rVecKP1, .var rBw]
  let b4 := qbCallB offs.offQBLtVecBE rT5 [.var rDLenW, .var rVecKP1, .var rBw]
  let b5 := qbCallB offs.offQBLtVecBE rT6 [.var rHLenW, .var rVecKP1, .var rBw]
  let s6 := qbSet rA0 (.bin .mul (.const 48) (.bin .add (.const 8) (.var rLQ)))
  let b6 := qbCallB offs.offQBMulConstBE rT7 [.var rVProgW, .var rBw, .var rA0]
  let s7 := qbSet rA0 (.bin .mul (.const 3) (.var rLQ))
  let b7 := qbCallB offs.offQBAddConstBE rHdrW [.var rT7, .var rBw, .var rA0]
  let b8 := qbCallB offs.offQBAddVecCInBE rT7 [.var rHdrW, .var rDLenW, .var rBw, .const 0]
  let b9 := qbCallB offs.offQBLtVecBE rT8 [.var rT7, .var rVecKP1, .var rBw]
  let b10 := qbCallB offs.offQBMaskFold rT7 [.var rT7, .var rBw, .var rInit, .var rK]
  let s11 := qbSet rA0 (.bin .add (.var rInit) (.var rK))
  let b11 := qbCallB offs.offQBMaskFold rT9 [.var rHLenW, .var rBw, .var rA0, .var rK]
  let b12 := qbAndFold offs.offQBGate rHdrOk [rT1, rT2, rT4, rT5, rT6, rT8, rT7, rT9]
  let b13 := qbCallB offs.offQBEqVec rT1 [.var rVBase, .var rCfgSink, .var rCfgBits]
  let s14 := qbSet rA0 (.bin .add (.var rUBase) (.const 1))
  let b14 := qbCallB offs.offQBEqVec rT2 [.var rA0, .var rInit, .var rLQ]
  let sUC := qbSet rT4
    (.bin .add (.var rUBase)
      (.bin .add (.bin .add (.const 1) (.bin .mul (.const 4) (.var rLQ)))
        (.bin .mul (.const 2) (.bin .add (.var rK) (.const 1)))))
  let sUC0 := qbSet rT5 (.load (.var rT4))
  let b14a := qbG offs.offQBGate rT3 (.var rT5) (.var rT5) 3
  let s14b := qbSet rA0 (.bin .add (.var rT4) (.const 1))
  let b14b := qbCallB offs.offQBEqConstBE rT5 [.var rA0, .var rK, .const 0]
  let b14c := qbG offs.offQBGate rT5 (.var rT3) (.var rT5) 14
  let b14d := qbG offs.offQBGate rT2 (.var rT2) (.var rT5) 8
  let sUH := qbSet rT5 (.load (.var rUBase))
  let b15 := qbG offs.offQBGate rT2 (.var rT5) (.var rT2) 14
  let b16 := qbG offs.offQBGate rAcceptStepOk (.var rT2) (.var rT1) 8
  let b17 := qbCallB offs.offQBLtVecBE rT1 [.var rT0, .var rVProgW, .var rBw]
  let sUH2 := qbSet rT2 (.load (.var rUBase))
  let b18 := qbG offs.offQBGate rT2 (.var rT2) (.var rT2) 3
  let sVH := qbSet rT4 (.load (.var rVBase))
  let b19 := qbG offs.offQBGate rT4 (.var rT4) (.var rT4) 3
  let b20 := qbAndFold offs.offQBGate rW0 [rT2, rT4, rT1]
  qbSeqs [b1, b2, b3, b4, b5, s6, b6, s7, b7, b8, b9, b10, s11, b11, b12, b13, s14, b14,
    sUC, sUC0, b14a, s14b, b14b, b14c, b14d, sUH, b15, b16, b17, sUH2, b18, sVH, b19, b20]

def qbP3Body (offs : QBuildOffsets) : List MiniInstr :=
  let b35 := qbCallB offs.offQBTapeSym rT1
    [.var rUDHW, .var rDLenW, .var rVec1, .var rHdrW, .var rBw, .var rInit, .var rK, .const 1]
  let sP2 := qbSet rA4 (.bin .sub (.var rBw) (.const 2))
  let pDS := qbCall offs.offQBCopyPad rT1 [.var rT1, .const 0, .const 2, .var rA4, .var rBw]
  let sY := qbSet rA0 (.bin .add (.var rInit) (.var rK))
  let b49 := qbCallB offs.offQBTapeSym rT2
    [.var rUWHW, .var rVecK, .var rVec1, .var rHdrW, .var rBw, .var rA0, .var rK, .const 0]
  let pWS := qbCall offs.offQBCopyPad rT2 [.var rT2, .const 0, .const 2, .var rA4, .var rBw]
  let sKP1 := qbSet rA0 (.bin .add (.var rK) (.const 1))
  let b50 := qbCallB offs.offQBSelectArr rT4 [.var rUKHW, .var rBw, .var rWtHi, .var rA0]
  let b51 := qbCallB offs.offQBSelectArr rT5 [.var rUKHW, .var rBw, .var rWtLo, .var rA0]
  let b52 := qbG offs.offQBGate rT6 (.var rT4) (.var rT5) 8
  let b53 := qbG offs.offQBGate rW2 (.var rT6) (.var rT6) 3
  let aWk := qbAlloc rT6 (.const 2)
  let stW0 := qbStore (.var rT6) (.var rT4)
  let stW1 := qbStore (.bin .add (.var rT6) (.const 1)) (.var rT5)
  let pWK := qbCall offs.offQBCopyPad rT4 [.var rT6, .const 0, .const 2, .var rA4, .var rBw]
  let b54 := qbCallB offs.offQBMulConstBE rT0 [.var rT0, .var rBw, .const 48]
  let b55 := qbCallB offs.offQBMulConstBE rT1 [.var rT1, .var rBw, .const 12]
  let b56 := qbCallB offs.offQBMulConstBE rT2 [.var rT2, .var rBw, .const 3]
  let b57 := qbCallB offs.offQBAddVecCInBE rT0 [.var rT0, .var rT1, .var rBw, .const 0]
  let b58 := qbCallB offs.offQBAddVecCInBE rT0 [.var rT0, .var rT2, .var rBw, .const 0]
  let b59 := qbCallB offs.offQBAddVecCInBE rT0 [.var rT0, .var rT4, .var rBw, .const 0]
  let s60 := qbSet rA0 (.bin .add (.const 8) (.var rLQ))
  let b60 := qbCallB offs.offQBMulConstBE rT0 [.var rT0, .var rBw, .var rA0]
  let s61 := qbSet rA0 (.bin .mul (.const 3) (.var rLQ))
  let b61 := qbCallB offs.offQBAddConstBE rT0 [.var rT0, .var rBw, .var rA0]
  qbSeqs [b35, sP2, pDS, sY, b49, pWS, sKP1, b50, b51, b52, b53, aWk, stW0, stW1, pWK,
    b54, b55, b56, b57, b58, b59, s60, b60, s61, b61]

def qbP4Body (offs : QBuildOffsets) : List MiniInstr :=
  let s62 := qbSet rA0 (.bin .add (.const 8) (.var rLQ))
  let b62 := qbCallB offs.offQBEntFold rT0 [.var rT0, .var rBw, .var rInit, .var rK, .var rA0]
  let lW0 := qbSet rT1 (.load (.var rT0))
  let lW1 := qbSet rT2 (.load (.bin .add (.var rT0) (.const 1)))
  let b63 := qbNotBoth offs.offQBGate rW3 (.var rT1) (.var rT2)
  let lM0 := qbSet rT4 (.load (.bin .add (.var rT0) (.const 2)))
  let lM1 := qbSet rT5 (.load (.bin .add (.var rT0) (.const 3)))
  let b64 := qbNotBoth offs.offQBGate rW4 (.var rT4) (.var rT5)
  let lM2 := qbSet rT4 (.load (.bin .add (.var rT0) (.const 4)))
  let lM3 := qbSet rT5 (.load (.bin .add (.var rT0) (.const 5)))
  let b65 := qbNotBoth offs.offQBGate rW5 (.var rT4) (.var rT5)
  let lM4 := qbSet rT4 (.load (.bin .add (.var rT0) (.const 6)))
  let lM5 := qbSet rT5 (.load (.bin .add (.var rT0) (.const 7)))
  let b66 := qbNotBoth offs.offQBGate rW6 (.var rT4) (.var rT5)
  let b67 := qbCallB offs.offQBAddConstBE rT4 [.var rVProgW, .var rBw, .const 2]
  let sPLQ := qbSet rA4 (.bin .sub (.var rBw) (.var rLQ))
  let pNs := qbCall offs.offQBCopyPad rT5 [.var rT0, .const 8, .var rLQ, .var rA4, .var rBw]
  let b68 := qbCallB offs.offQBLtVecBE rW7 [.var rT5, .var rT4, .var rBw]
  let sVS := qbSet rA0 (.bin .add (.var rVBase) (.const 1))
  let sNS := qbSet rA1 (.bin .add (.var rT0) (.const 8))
  let b69 := qbCallB offs.offQBEqVec rW8 [.var rA0, .var rA1, .var rLQ]
  let b70 := qbCallB offs.offQBAddConstBE rT4 [.var rDLenW, .var rBw, .const 1]
  let sVD := qbSet rA0 (.bin .add (.var rVBase) (.bin .add (.const 1) (.var rLQ)))
  let pVD := qbCall offs.offQBCopyPad rT5 [.var rA0, .const 0, .var rLQ, .var rA4, .var rBw]
  let lD0 := qbSet rT6 (.load (.bin .add (.var rT0) (.const 2)))
  let lD1 := qbSet rT7 (.load (.bin .add (.var rT0) (.const 3)))
  let b71 := qbCallB offs.offQBStepHead rW9
    [.var rUDHW, .var rT4, .var rT5, .var rT6, .var rT7, .var rBw, .var rVec0, .var rVec1]
  let sVW := qbSet rA0
    (.bin .add (.var rVBase) (.bin .add (.const 1) (.bin .mul (.const 2) (.var rLQ))))
  let pVW := qbCall offs.offQBCopyPad rT5 [.var rA0, .const 0, .var rLQ, .var rA4, .var rBw]
  let lW2 := qbSet rT6 (.load (.bin .add (.var rT0) (.const 4)))
  let lW3 := qbSet rT7 (.load (.bin .add (.var rT0) (.const 5)))
  let b72 := qbCallB offs.offQBStepHead rW10
    [.var rUWHW, .var rVecKP1, .var rT5, .var rT6, .var rT7, .var rBw, .var rVec0, .var rVec1]
  let sVK := qbSet rA0
    (.bin .add (.var rVBase) (.bin .add (.const 1) (.bin .mul (.const 3) (.var rLQ))))
  let pVK := qbCall offs.offQBCopyPad rT5 [.var rA0, .const 0, .var rLQ, .var rA4, .var rBw]
  let lK0 := qbSet rT6 (.load (.bin .add (.var rT0) (.const 6)))
  let lK1 := qbSet rT7 (.load (.bin .add (.var rT0) (.const 7)))
  let b73 := qbCallB offs.offQBStepHead rW11
    [.var rUKHW, .var rVecK, .var rT5, .var rT6, .var rT7, .var rBw, .var rVec0, .var rVec1]
  let sUWt := qbSet rA0
    (.bin .add (.var rUBase) (.bin .add (.const 1) (.bin .mul (.const 4) (.var rLQ))))
  let sVWt := qbSet rA1
    (.bin .add (.var rVBase) (.bin .add (.const 1) (.bin .mul (.const 4) (.var rLQ))))
  let sKP1 := qbSet rA2 (.bin .add (.var rK) (.const 1))
  let b74 := qbCallB offs.offQBWtFold rW12
    [.var rUKHW, .var rBw, .var rA0, .var rA1, .var rT1, .var rT2, .var rA2]
  let sUC := qbSet rA0
    (.bin .add (.var rUBase)
      (.bin .add (.bin .add (.const 1) (.bin .mul (.const 4) (.var rLQ)))
        (.bin .mul (.const 2) (.var rA2))))
  let b74a := qbCallB offs.offQBAddConstBE rT0 [.var rA0, .var rA2, .const 1]
  let sVC := qbSet rA1
    (.bin .add (.var rVBase)
      (.bin .add (.bin .add (.const 1) (.bin .mul (.const 4) (.var rLQ)))
        (.bin .mul (.const 2) (.var rA2))))
  let b74b := qbCallB offs.offQBEqVec rT0 [.var rA1, .var rT0, .var rA2]
  let b74c := qbG offs.offQBGate rW1 (.var rT3) (.var rT0) 8
  let b75 := qbAndFold offs.offQBGate rT0
    [rW0, rW1, rW2, rW3, rW4, rW5, rW6, rW7, rW8, rW9, rW10, rW11, rW12]
  let b76 := qbG offs.offQBGate rT0 (.var rAcceptStepOk) (.var rT0) 14
  let b77 := qbG offs.offQBGate rT0 (.var rHdrOk) (.var rT0) 8
  let sNG := qbSet rT1 (.load (.bin .add (.var rBPtr) (.const 1)))
  let aOut := qbAlloc rT2 (.const 3)
  let st0 := qbStore (.var rT2) (.var rT1)
  let st1 := qbStore (.bin .add (.var rT2) (.const 1)) (.var rT0)
  let st2 := qbStore (.bin .add (.var rT2) (.const 2)) (.var rGPtr)
  let ret := seqMini ((MiniExpr.var rT2 : MiniExpr 56).compile 0) freeFrameProg
  qbSeqs [s62, b62, lW0, lW1, b63, lM0, lM1, b64, lM2, lM3, b65, lM4, lM5, b66,
    b67, sPLQ, pNs, b68, sVS, sNS, b69, b70, sVD, pVD, lD0, lD1, b71,
    sVW, pVW, lW2, lW3, b72, sVK, pVK, lK0, lK1, b73, sUWt, sVWt, sKP1, b74,
    sUC, b74a, sVC, b74b, b74c, b75, b76, b77, sNG, aOut, st0, st1, st2, ret]

def buildQStepCircuitBody (offs : QBuildOffsets) : List MiniInstr :=
  qbSeqs [qbP0Body, qbP1Body offs, qbP2Body offs, qbP3Body offs, qbP4Body offs]

def buildQStepCircuitCode (offs : QBuildOffsets) : List MiniInstr :=
  seqMini (allocFrameProg 1 56) (buildQStepCircuitBody offs)

def qbBuildBodyMem (k : ℕ) : ℕ := 3000000 * (k + 2) ^ 3 + 200000
def qbBuildBodyTime (k : ℕ) : ℕ := 3000000 * (k + 2) ^ 3 + 200000
def qbBuildMem (k : ℕ) : ℕ := 56 + 4 + 14 * 1 + qbBuildBodyMem k
def qbBuildTime (k : ℕ) : ℕ := 2 + 6 * 1 + qbBuildBodyTime k


end BuildQStepCircuit

end Superlinear.ComputationBridge.T5ScheduleSubroutines
