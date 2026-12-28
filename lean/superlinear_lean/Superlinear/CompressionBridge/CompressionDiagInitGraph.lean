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

public import Superlinear.CompressionBridge.CompressionDiagInitGraphPart1

/-!
# Compression-to-Diag Initial Vertex Ops and `hBuildInit` (`§4B.2c.3b`, Part 2b)
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

section MemStmtDiag

/-- Reserve `7 * dvS1MaxWc` heap words for `dvS1OpsPtr`, reset `dvS1OpsLen := 0`, and write the
`4`-word ops row `[dvS1Tot, dvS1MaxA, dvS1OpsPtr, dvS1MaxWc]` at `dvCurOpsPtr + 4 * dvQ`. -/
def hAllocOpsRow : MemStmt :=
  mSeqList [
    hAssign dvS1OpsPtr (eV dvHeap),
    hAssign dvS1OpsLen (eC 0),
    hAssign dvHeap (eAdd (eV dvHeap) (eMul (eC 7) (eV dvS1MaxWc))),
    hAssign dvTmpD (eAdd (eV dvCurOpsPtr) (eMul (eC 4) (eV dvQ))),
    hStore (eV dvTmpD) (eV dvS1Tot),
    hStore (eAdd (eV dvTmpD) (eC 1)) (eV dvS1MaxA),
    hStore (eAdd (eV dvTmpD) (eC 2)) (eV dvS1OpsPtr),
    hStore (eAdd (eV dvTmpD) (eC 3)) (eV dvS1MaxWc)
  ]

/-- Emit ops for an `.inPin` vertex `dvI < dvN` with `wireUses ≠ []` and `dvP3 = 0` (`none`). -/
def hEmitInitInPinFixed : MemStmt :=
  hIfZero (eUlt (eV dvI) (eMul (eC 4) (eV dvW)))
    (hIfZero (eUlt (eV dvI) (eMul (eAdd (eC 4) (eV dvA)) (eV dvW)))
      (mSeqList [
        hAssign dvS1MaxA (eC 0),
        hAssign dvS1MaxWc (eC 1),
        hAllocOpsRow,
        hPushOp1 (eV dvB0) (eC 0) (eC 0) (eC 1)
      ])
      (mSeqList [
        hAssign dvP0 (eDiv (eSub (eV dvI) (eMul (eC 4) (eV dvW))) (eV dvW)),
        hAssign dvScore1 (eSub (eSub (eV dvW) (eC 1))
          (eMod (eSub (eV dvI) (eMul (eC 4) (eV dvW))) (eV dvW))),
        hAssign dvP1 (eC 1),
        hForRange dvE dvEBnd (eC 0) (eV dvB0) (mSeqList [
          hAssign dvTmp2 (eAnd (eShr (eDescr (eAdd (eAdd (eMul (eV dvR) (eV dvP0))
            (eMul (eV dvB0) (eV dvScore0))) (eV dvE))) (eV dvScore1)) (eC 1)),
          hIfZero (eV dvTmp2) .nop (hAssign dvP1 (eC 0))
        ]),
        hIfZero (eV dvP1)
          (mSeqList [
            hAssign dvS1MaxA (eC 0),
            hAssign dvS1MaxWc (eV dvB0),
            hAllocOpsRow,
            hForRange dvE dvEBnd (eC 0) (eV dvB0) (mSeqList [
              hAssign dvTmp2 (eAnd (eShr (eDescr (eAdd (eAdd (eMul (eV dvR) (eV dvP0))
                (eMul (eV dvB0) (eV dvScore0))) (eV dvE))) (eV dvScore1)) (eC 1)),
              hPushOp1 (eC 1) (eV dvTmp2) (eV dvE) (eC 1)
            ])
          ])
          (mSeqList [
            hAssign dvS1MaxA (eC 0),
            hAssign dvS1MaxWc (eC 1),
            hAllocOpsRow,
            hPushOp1 (eV dvB0) (eC 0) (eC 0) (eC 1)
          ])
      ]))
    (mSeqList [
      hAssign dvTmp2 (eDiv (eV dvI) (eV dvW)),
      hAssign dvTmp3 (eSub (eSub (eV dvW) (eC 1)) (eMod (eV dvI) (eV dvW))),
      hIfZero (eSub (eV dvTmp2) (eC 3))
        (hIfZero (eUlt (eV dvTmp3) (eV dvEBeta))
          (mSeqList [
            hAssign dvS1MaxA (eC 0),
            hAssign dvS1MaxWc (eC 1),
            hAllocOpsRow,
            hAssign dvTmp2 (eAnd (eShr (eV dvScore0) (eSub (eV dvTmp3) (eV dvEBeta))) (eC 1)),
            hPushOp1 (eV dvB0) (eV dvTmp2) (eC 0) (eC 1)
          ])
          (mSeqList [
            hAssign dvS1MaxA (eC 0),
            hAssign dvS1MaxWc (eMul (eC 2) (eShl (eC 1)
              (eSub (eSub (eV dvEBeta) (eC 1)) (eV dvTmp3)))),
            hAllocOpsRow,
            hAssign dvTmpA (eC 0),
            hAssign dvTmpB (eV dvTmp3),
            hEmitBitTestOps
          ]))
        (mSeqList [
          hIfZero (eV dvTmp2) (hAssign dvTmp2 (eV dvR))
            (hIfZero (eSub (eV dvTmp2) (eC 1)) (hAssign dvTmp2 (eV dvA))
              (hAssign dvTmp2 (eV dvU))),
          hAssign dvS1MaxA (eC 0),
          hAssign dvS1MaxWc (eC 1),
          hAllocOpsRow,
          hAssign dvTmp2 (eAnd (eShr (eV dvTmp2) (eV dvTmp3)) (eC 1)),
          hPushOp1 (eV dvB0) (eV dvTmp2) (eC 0) (eC 1)
        ])
    ])

/-- Emit row + ops for an `.inPin` vertex `dvI < dvN` on side `0`. -/
def hEmitInitInPin : MemStmt :=
  mSeqList [
    hAssign dvTmp2 (eLoad (eAdd (eV dvWUCnt) (eV dvI))),
    hIfZero (eV dvTmp2)
      (mSeqList [
        hAssign dvS1MaxA (eC 0),
        hAssign dvS1MaxWc (eC 0),
        hAllocOpsRow
      ])
      (mSeqList [
        hAssign dvTmp1 (eV dvI),
        hDecodeTracePin,
        hIfZero (eMod (eV dvP3) (eC 2))
          (hIfZero (eV dvP3) hEmitInitInPinFixed
            (hIfZero (eSub (eV dvP3) (eC 2))
              (mSeqList [
                hAssign dvS1MaxA (eC 0),
                hAssign dvS1MaxWc (eC 1),
                hAllocOpsRow,
                hPushOp2 (eV dvB0) (eC 2) (eC 0) (eC 1)
                  (eMul (eLoad (eAdd (eV dvTermSPtr) (eV dvI))) (eV dvB0)) (eC 1)
              ])
              (mSeqList [
                hAssign dvS1MaxA (eMul (eV dvEBeta) (eV dvB0)),
                hIfZero (eV dvEBeta) (hAssign dvS1MaxWc (eC 1))
                  (hAssign dvS1MaxWc (eAdd (eMul (eC 2) (eV dvEBeta)) (eC 1))),
                hAllocOpsRow,
                hAssign dvTmpA (eC 0),
                hAssign dvTmpB (eMul (eLoad (eAdd (eV dvTermSPtr) (eV dvI))) (eV dvB0)),
                hAssign dvTmpC (eV dvS1Tot),
                hAssign dvTmpD (eV dvP2),
                hEmitXorEqOps
              ])))
          (mSeqList [
            hAssign dvS1MaxA (eC 0),
            hAssign dvS1MaxWc (eC 1),
            hAllocOpsRow,
            hPushOp2 (eV dvB0) (eC 2) (eC 0) (eC 1) (eV dvB0) (eC 1)
          ])
      ])
  ]

/-- Emit row + ops for a `.gateSite` vertex `dvN ≤ dvI < dvN + dvNumGates` on side `0`. -/
def hEmitInitGate : MemStmt :=
  mSeqList [
    hAssign dvTmp2 (eLoad (eAdd (eV dvWUCnt) (eV dvI))),
    hIfZero (eV dvTmp2)
      (mSeqList [
        hAssign dvS1MaxA (eC 0),
        hAssign dvS1MaxWc (eC 0),
        hAllocOpsRow
      ])
      (mSeqList [
        hAssign dvS1MaxA (eC 0),
        hAssign dvS1MaxWc (eC 1),
        hAllocOpsRow,
        hAssign dvTmp3 (eAdd (eV dvCircDc0) (eAdd (eC 3) (eMul (eC 6) (eSub (eV dvI) (eV dvN))))),
        hAssign dvTmp2 (eAdd (eAdd (eAdd (eC 3) (eDescr (eAdd (eV dvTmp3) (eC 2))))
            (eMul (eC 2) (eDescr (eAdd (eV dvTmp3) (eC 3)))))
          (eAdd (eMul (eC 4) (eDescr (eAdd (eV dvTmp3) (eC 4))))
            (eMul (eC 8) (eDescr (eAdd (eV dvTmp3) (eC 5)))))),
        hPushOp3 (eV dvB0) (eV dvTmp2) (eC 0) (eC 1) (eV dvB0) (eC 1)
          (eMul (eC 2) (eV dvB0)) (eC 1)
      ])
  ]

/-- Emit row + ops for a `.chainSite` or `.outSite` vertex on side `0`. -/
def hEmitInitChainOut : MemStmt :=
  mSeqList [
    hAssign dvTmpA (eAdd (eV dvN) (eV dvNumGates)),
    hAssign dvTmpB (eAdd (eMul (eC 2) (eV dvNumGates)) (eC 1)),
    hIfZero (eUlt (eV dvI) (eAdd (eV dvTmpA) (eV dvTmpB)))
      (mSeqList [
        hAssign dvS1MaxA (eC 0),
        hAssign dvS1MaxWc (eC 1),
        hAllocOpsRow,
        hPushOp1 (eV dvB0) (eC 1) (eC 0) (eC 1)
      ])
      (mSeqList [
        hAssign dvTmpE (eLoad (eAdd (eV dvTermSPtr) (eV dvI))),
        hAssign dvS1MaxA (eC 0),
        hAssign dvS1MaxWc (eV dvTmpE),
        hAllocOpsRow,
        hIfZero (eSub (eV dvTmpE) (eC 1))
          (hPushOp2 (eV dvB0) (eC 2) (eV dvB0) (eC 1) (eC 0) (eC 1))
          (mSeqList [
            hPushOp2 (eV dvB0) (eC 2) (eMul (eC 2) (eV dvB0)) (eC 1) (eC 0) (eC 1),
            hPushOp2 (eV dvB0) (eC 2) (eMul (eC 2) (eV dvB0)) (eC 1) (eV dvB0) (eC 1)
          ])
      ])
  ]

/-- Reserve `dvCurOpsPtr` (`4 * dvCurNumPos`) and emit `pairedInitCanonSymFactorsWith` for all
positions `dvQ = 0 .. dvCurNumPos - 1`. -/
def hEmitInitVertOps : MemStmt :=
  mSeqList [
    hAssign dvCurOpsPtr (eV dvHeap),
    hAssign dvHeap (eAdd (eV dvHeap) (eMul (eC 4) (eV dvCurNumPos))),
    hForRange dvQ dvQBnd (eC 0) (eV dvCurNumPos) (mSeqList [
      hAssign dvScore0 (eMod (eV dvQ) (eV dvJobOutPtr)),
      hAssign dvTmp2 (eDiv (eV dvQ) (eV dvJobOutPtr)),
      hAssign dvI (eDiv (eV dvTmp2) (eC 2)),
      hIfZero (eMod (eV dvTmp2) (eC 2))
        (mSeqList [
          hAssign dvS1Tot (eMul (eAdd (eLoad (eAdd (eV dvTermSPtr) (eV dvI)))
            (eLoad (eAdd (eAdd (eV dvTermSPtr) (eV dvTermBase)) (eV dvI)))) (eV dvB0)),
          hIfZero (eUlt (eV dvI) (eV dvN))
            (hIfZero (eUlt (eV dvI) (eAdd (eV dvN) (eV dvNumGates)))
              hEmitInitChainOut
              hEmitInitGate)
            hEmitInitInPin
        ])
        (mSeqList [
          hAssign dvS1Tot (eC 0),
          hAssign dvS1MaxA (eC 0),
          hAssign dvS1MaxWc (eC 0),
          hAllocOpsRow
        ])
    ])
  ]

/-- Full initial `SymGraphMem` builder from circuit descriptor words. -/
def hBuildInit : MemStmt :=
  mSeqList [
    hBuildCircuitInfo,
    hFillInitGraph,
    hFillInitWidths,
    hEmitInitVertOps
  ]

def emitInitVertOpsBaseCost (eBeta w : ℕ) : ℕ :=
  decodeTraceCost w + eBeta * (400 * w + 6000) + 5000 * w + 15000

def emitInitVertOpsStepCost (A twoPowEHigh eBeta B0 w q : ℕ) : ℕ :=
  emitInitVertOpsBaseCost eBeta w +
    if q < 2 * ((4 + A) * w) * twoPowEHigh then B0 * (1000 * w + 5000) else 0

def emitInitVertOpsCost (numPos A twoPowEHigh eBeta B0 w : ℕ) : ℕ :=
  numPos * (emitInitVertOpsBaseCost eBeta w + 200) +
    (4 + A) * w * twoPowEHigh * B0 * (2000 * w + 10000) + 500 * w + 1000

def buildInitCost (n numGates A twoPowEHigh eBeta B0 w : ℕ) : ℕ :=
  buildCircuitInfoCost n numGates w + fillInitGraphCost n numGates w +
    fillInitWidthsCost n numGates twoPowEHigh w +
    emitInitVertOpsCost (2 * (n + 3 * numGates + 2) * twoPowEHigh) A twoPowEHigh eBeta B0 w + 500

private lemma ig2_not_mem {B : ℕ} {xs : List ℕ} {x : ℕ}
    (hxs : ∀ y ∈ xs, y < B) (hx : B ≤ x) : x ∉ xs :=
  fun hm => by have := hxs x hm; omega

private lemma ig2_not_mem_sub {xs ys : List ℕ} {x : ℕ}
    (hx : x ∉ ys) (hsub : ∀ y ∈ xs, y ∈ ys := by decide) : x ∉ xs :=
  fun h => hx (hsub x h)

private lemma ig2_eV {w R A : ℕ} {Dc : ℕ → ℕ} {wm : ℕ → ℕ} {s v : ℕ} (h : wm s = v) :
    evalHExpr w R A Dc wm (eV s) = some v := by
  rw [evalHExpr, h]

private lemma ig2_eC {w R A : ℕ} {Dc : ℕ → ℕ} {wm : ℕ → ℕ} {c : ℕ} (hc : c < 2 ^ w) :
    evalHExpr w R A Dc wm (eC c) = some c :=
  evalHExpr_const hc

private def ig2VarsInB (lo hi : ℕ) : HExpr → Bool
  | .const _ => true
  | .var s => decide (lo ≤ s ∧ s < hi)
  | .bin _ e₁ e₂ => ig2VarsInB lo hi e₁ && ig2VarsInB lo hi e₂
  | .load e => ig2VarsInB lo hi e
  | .descr e => ig2VarsInB lo hi e

private lemma ig2_varsIn {B w : ℕ} (hB : B ≤ 2 ^ w) {e : HExpr}
    (h : ig2VarsInB 32 B e = true := by decide) : e.VarsIn 32 (2 ^ w) := by
  induction e with
  | const _ => exact trivial
  | var _ =>
    simp only [ig2VarsInB, decide_eq_true_eq] at h
    exact ⟨h.1, Nat.lt_of_lt_of_le h.2 hB⟩
  | bin _ _ _ ih1 ih2 =>
    simp only [ig2VarsInB, Bool.and_eq_true] at h
    exact ⟨ih1 h.1, ih2 h.2⟩
  | load _ ih => exact ih h
  | descr _ ih => exact ih h

private def ig2NoLoadB : HExpr → Bool
  | .const _ | .var _ => true
  | .bin _ e₁ e₂ => ig2NoLoadB e₁ && ig2NoLoadB e₂
  | .load _ => false
  | .descr e => ig2NoLoadB e

private lemma ig2_loadsGe {lo w R A : ℕ} {Dc wm : ℕ → ℕ} {e : HExpr}
    (h : ig2NoLoadB e = true) : e.LoadsGe lo w R A Dc wm := by
  induction e with
  | const _ => exact trivial
  | var _ => exact trivial
  | bin _ _ _ ih1 ih2 =>
    simp only [ig2NoLoadB, Bool.and_eq_true] at h
    exact ⟨ih1 h.1, ih2 h.2⟩
  | load _ _ => simp [ig2NoLoadB] at h
  | descr _ ih => exact ih h

private lemma ig2_assign_slots {B w dst : ℕ} {e : HExpr}
    (h32 : 32 ≤ 2 ^ w) (hB : B ≤ 2 ^ w)
    (hdst : dst < B := by decide) (hsp : e.depth ≤ 32 := by decide)
    (hv : ig2VarsInB 32 B e = true := by decide) :
    (hAssign dst e).AllSlotsLt (2 ^ w) :=
  hAssign_allSlotsLt w dst e (Nat.lt_of_lt_of_le hdst hB) h32 hsp (ig2_varsIn hB hv)

private lemma ig2_store_slots {B w : ℕ} {a v : HExpr}
    (h32 : 32 ≤ 2 ^ w) (hB : B ≤ 2 ^ w)
    (h1 : a.depth ≤ 32 := by decide) (h2 : 1 + v.depth ≤ 32 := by decide)
    (hv1 : ig2VarsInB 32 B a = true := by decide)
    (hv2 : ig2VarsInB 32 B v = true := by decide) :
    (hStore a v).AllSlotsLt (2 ^ w) :=
  hStore_allSlotsLt w a v h32 h1 h2 (ig2_varsIn hB hv1) (ig2_varsIn hB hv2)

private lemma ig2_ifZero_slots {B w : ℕ} {e : HExpr} {s1 s2 : MemStmt}
    (h32 : 32 ≤ 2 ^ w) (hB : B ≤ 2 ^ w)
    (ht : s1.AllSlotsLt (2 ^ w)) (he : s2.AllSlotsLt (2 ^ w))
    (hsp : e.depth ≤ 32 := by decide)
    (hv : ig2VarsInB 32 B e = true := by decide) :
    (hIfZero e s1 s2).AllSlotsLt (2 ^ w) :=
  hIfZero_allSlotsLt w e s1 s2 h32 hsp (ig2_varsIn hB hv) ht he

private lemma ig2_forRange_slots {B w idx bnd : ℕ} {lo hi : HExpr} {s : MemStmt}
    (h32 : 32 ≤ 2 ^ w) (hB : B ≤ 2 ^ w) (hs : s.AllSlotsLt (2 ^ w))
    (hi1 : 32 ≤ idx := by decide) (hi2 : idx < B := by decide)
    (hb : bnd < B := by decide) (hlo : lo.depth ≤ 32 := by decide)
    (hhi : hi.depth ≤ 32 := by decide)
    (hv1 : ig2VarsInB 32 B lo = true := by decide)
    (hv2 : ig2VarsInB 32 B hi = true := by decide) :
    (hForRange idx bnd lo hi s).AllSlotsLt (2 ^ w) :=
  hForRange_allSlotsLt w idx bnd lo hi s h32 ⟨hi1, Nat.lt_of_lt_of_le hi2 hB⟩
    (Nat.lt_of_lt_of_le hb hB) hlo hhi (ig2_varsIn hB hv1) (ig2_varsIn hB hv2) hs

private lemma ig2_push1_slots {w : ℕ} {c t o0 s0 : HExpr}
    (h32 : 32 ≤ 2 ^ w) (h270 : 270 ≤ 2 ^ w)
    (dc : c.depth ≤ 31 := by decide) (dt : t.depth ≤ 31 := by decide)
    (do0 : o0.depth ≤ 31 := by decide) (ds0 : s0.depth ≤ 31 := by decide)
    (vc : ig2VarsInB 32 270 c = true := by decide)
    (vt : ig2VarsInB 32 270 t = true := by decide)
    (vo0 : ig2VarsInB 32 270 o0 = true := by decide)
    (vs0 : ig2VarsInB 32 270 s0 = true := by decide) :
    (hPushOp1 c t o0 s0).AllSlotsLt (2 ^ w) :=
  hPushOp1_allSlotsLt w h32 (by omega) dc dt do0 ds0
    (ig2_varsIn h270 vc) (ig2_varsIn h270 vt) (ig2_varsIn h270 vo0) (ig2_varsIn h270 vs0)

private lemma ig2_push2_slots {w : ℕ} {c t o0 s0 o1 s1 : HExpr}
    (h32 : 32 ≤ 2 ^ w) (h270 : 270 ≤ 2 ^ w)
    (dc : c.depth ≤ 31 := by decide) (dt : t.depth ≤ 31 := by decide)
    (do0 : o0.depth ≤ 31 := by decide) (ds0 : s0.depth ≤ 31 := by decide)
    (do1 : o1.depth ≤ 31 := by decide) (ds1 : s1.depth ≤ 31 := by decide)
    (vc : ig2VarsInB 32 270 c = true := by decide)
    (vt : ig2VarsInB 32 270 t = true := by decide)
    (vo0 : ig2VarsInB 32 270 o0 = true := by decide)
    (vs0 : ig2VarsInB 32 270 s0 = true := by decide)
    (vo1 : ig2VarsInB 32 270 o1 = true := by decide)
    (vs1 : ig2VarsInB 32 270 s1 = true := by decide) :
    (hPushOp2 c t o0 s0 o1 s1).AllSlotsLt (2 ^ w) :=
  hPushOp2_allSlotsLt w h32 (by omega) dc dt do0 ds0 do1 ds1
    (ig2_varsIn h270 vc) (ig2_varsIn h270 vt) (ig2_varsIn h270 vo0) (ig2_varsIn h270 vs0)
    (ig2_varsIn h270 vo1) (ig2_varsIn h270 vs1)

private lemma ig2_push3_slots {w : ℕ} {c t o0 s0 o1 s1 o2 s2 : HExpr}
    (h32 : 32 ≤ 2 ^ w) (h270 : 270 ≤ 2 ^ w)
    (dc : c.depth ≤ 31 := by decide) (dt : t.depth ≤ 31 := by decide)
    (do0 : o0.depth ≤ 31 := by decide) (ds0 : s0.depth ≤ 31 := by decide)
    (do1 : o1.depth ≤ 31 := by decide) (ds1 : s1.depth ≤ 31 := by decide)
    (do2 : o2.depth ≤ 31 := by decide) (ds2 : s2.depth ≤ 31 := by decide)
    (vc : ig2VarsInB 32 270 c = true := by decide)
    (vt : ig2VarsInB 32 270 t = true := by decide)
    (vo0 : ig2VarsInB 32 270 o0 = true := by decide)
    (vs0 : ig2VarsInB 32 270 s0 = true := by decide)
    (vo1 : ig2VarsInB 32 270 o1 = true := by decide)
    (vs1 : ig2VarsInB 32 270 s1 = true := by decide)
    (vo2 : ig2VarsInB 32 270 o2 = true := by decide)
    (vs2 : ig2VarsInB 32 270 s2 = true := by decide) :
    (hPushOp3 c t o0 s0 o1 s1 o2 s2).AllSlotsLt (2 ^ w) :=
  hPushOp3_allSlotsLt w h32 (by omega) dc dt do0 ds0 do1 ds1 do2 ds2
    (ig2_varsIn h270 vc) (ig2_varsIn h270 vt) (ig2_varsIn h270 vo0) (ig2_varsIn h270 vs0)
    (ig2_varsIn h270 vo1) (ig2_varsIn h270 vs1) (ig2_varsIn h270 vo2) (ig2_varsIn h270 vs2)

private lemma ig2_mc_assign {Bnd dst : ℕ} {e : HExpr} (h10 : 10 ≤ Bnd)
    (he : e.maxConst ≤ 9 := by decide) : (hAssign dst e).maxConst < Bnd := by
  rw [hAssign_maxConst]; omega

private lemma ig2_mc_store {Bnd : ℕ} {a v : HExpr} (h10 : 10 ≤ Bnd)
    (ha : a.maxConst ≤ 9 := by decide) (hv : v.maxConst ≤ 9 := by decide) :
    (hStore a v).maxConst < Bnd := by
  rw [hStore_maxConst]; omega

private lemma ig2_mc_ifZero {Bnd : ℕ} {e : HExpr} {s1 s2 : MemStmt} (h10 : 10 ≤ Bnd)
    (h1 : s1.maxConst < Bnd) (h2 : s2.maxConst < Bnd)
    (he : e.maxConst ≤ 9 := by decide) : (hIfZero e s1 s2).maxConst < Bnd := by
  rw [hIfZero_maxConst]; omega

private lemma ig2_mc_forRange {Bnd idx bnd : ℕ} {lo hi : HExpr} {s : MemStmt} (h10 : 10 ≤ Bnd)
    (hs : s.maxConst < Bnd) (hlo : lo.maxConst ≤ 9 := by decide)
    (hhi : hi.maxConst ≤ 9 := by decide) :
    (hForRange idx bnd lo hi s).maxConst < Bnd := by
  rw [hForRange_maxConst]; omega

private lemma ig2_mc_nop {Bnd : ℕ} (h10 : 10 ≤ Bnd) : MemStmt.nop.maxConst < Bnd := by
  dsimp only [MemStmt.maxConst]; omega

private lemma ig2_mc_push1 {Bnd : ℕ} {c t o0 s0 : HExpr} (h10 : 10 ≤ Bnd)
    (hc : c.maxConst ≤ 9 := by decide) (ht : t.maxConst ≤ 9 := by decide)
    (ho0 : o0.maxConst ≤ 9 := by decide) (hs0 : s0.maxConst ≤ 9 := by decide) :
    (hPushOp1 c t o0 s0).maxConst < Bnd :=
  hPushOp1_maxConst (by omega) (by omega) (by omega) (by omega) (by omega)

private lemma ig2_mc_push2 {Bnd : ℕ} {c t o0 s0 o1 s1 : HExpr} (h10 : 10 ≤ Bnd)
    (hc : c.maxConst ≤ 9 := by decide) (ht : t.maxConst ≤ 9 := by decide)
    (ho0 : o0.maxConst ≤ 9 := by decide) (hs0 : s0.maxConst ≤ 9 := by decide)
    (ho1 : o1.maxConst ≤ 9 := by decide) (hs1 : s1.maxConst ≤ 9 := by decide) :
    (hPushOp2 c t o0 s0 o1 s1).maxConst < Bnd :=
  hPushOp2_maxConst (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

private lemma ig2_mc_push3 {Bnd : ℕ} {c t o0 s0 o1 s1 o2 s2 : HExpr} (h10 : 10 ≤ Bnd)
    (hc : c.maxConst ≤ 9 := by decide) (ht : t.maxConst ≤ 9 := by decide)
    (ho0 : o0.maxConst ≤ 9 := by decide) (hs0 : s0.maxConst ≤ 9 := by decide)
    (ho1 : o1.maxConst ≤ 9 := by decide) (hs1 : s1.maxConst ≤ 9 := by decide)
    (ho2 : o2.maxConst ≤ 9 := by decide) (hs2 : s2.maxConst ≤ 9 := by decide) :
    (hPushOp3 c t o0 s0 o1 s1 o2 s2).maxConst < Bnd :=
  hPushOp3_maxConst (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)

private lemma ig2_assign_raw {B w : ℕ} (R A : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (hB : B ≤ 2 ^ w)
    (u dst : ℕ) {e : HExpr} {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hl : e.LoadsGe 32 w R A Dc wm)
    (hev : evalHExpr w R A Dc wm e = some val)
    (hrem : hExprCost w e + 24 ≤ rem)
    (hsp : e.depth ≤ 32 := by decide)
    (hv : ig2VarsInB 32 B e = true := by decide) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst e) wm om rem = some (wm', om, rem') ∧
      rem ≤ rem' + (hExprCost w e + 24) ∧
      (∀ a, wm' a < 2 ^ w) ∧
      wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) := by
  obtain ⟨wm', rem', h1, h2, h3, h4⟩ :=
    evalMemStmt_hAssign (u := u) (om := om) (rem := rem) hw hsp (ig2_varsIn hB hv) hwm hl hev hrem
  exact ⟨wm', rem', h1, Nat.sub_le_iff_le_add.mp h2,
    (evalMemStmt_props w R A u Dc hw rem _ wm om wm' om rem' h1 hwm).2, h3, h4⟩

private lemma ig2_assign {B w : ℕ} (R A : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (hB : B ≤ 2 ^ w)
    (u dst : ℕ) {e : HExpr} {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hev : evalHExpr w R A Dc wm e = some val)
    (hrem : hExprCost w e + 24 ≤ rem)
    (hl : ig2NoLoadB e = true := by decide)
    (hsp : e.depth ≤ 32 := by decide)
    (hv : ig2VarsInB 32 B e = true := by decide) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst e) wm om rem = some (wm', om, rem') ∧
      rem ≤ rem' + (hExprCost w e + 24) ∧
      (∀ a, wm' a < 2 ^ w) ∧
      wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  ig2_assign_raw R A Dc hw hB u dst om rem hwm (ig2_loadsGe hl) hev hrem hsp hv

private lemma ig2_assign_load {B w : ℕ} (R A : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (hB : B ≤ 2 ^ w)
    (u dst : ℕ) {addrE : HExpr} {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {addr val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (ha : evalHExpr w R A Dc wm addrE = some addr)
    (ha32 : 32 ≤ addr) (hval : wm addr = val)
    (hrem : hExprCost w (eLoad addrE) + 24 ≤ rem)
    (hl : ig2NoLoadB addrE = true := by decide)
    (hsp : (eLoad addrE).depth ≤ 32 := by decide)
    (hv : ig2VarsInB 32 B (eLoad addrE) = true := by decide) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eLoad addrE)) wm om rem = some (wm', om, rem') ∧
      rem ≤ rem' + (hExprCost w (eLoad addrE) + 24) ∧
      (∀ a, wm' a < 2 ^ w) ∧
      wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  ig2_assign_raw R A Dc hw hB u dst om rem hwm ⟨ig2_loadsGe hl, addr, ha, ha32⟩
    (by rw [evalHExpr_load ha, hval]) hrem hsp hv

private lemma ig2_store {B w : ℕ} (R A : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (hB : B ≤ 2 ^ w)
    (u : ℕ) {addrE valE : HExpr} {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {addr val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w)
    (he1 : evalHExpr w R A Dc wm addrE = some addr)
    (he2 : evalHExpr w R A Dc wm valE = some val)
    (hrem : hExprCost w addrE + hExprCost w valE + 30 ≤ rem)
    (hl1 : ig2NoLoadB addrE = true := by decide)
    (hl2 : ig2NoLoadB valE = true := by decide)
    (h1 : addrE.depth ≤ 32 := by decide) (h2 : 1 + valE.depth ≤ 32 := by decide)
    (hv1 : ig2VarsInB 32 B addrE = true := by decide)
    (hv2 : ig2VarsInB 32 B valE = true := by decide) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hStore addrE valE) wm om rem = some (wm', om, rem') ∧
      rem ≤ rem' + (hExprCost w addrE + hExprCost w valE + 30) ∧
      (∀ a, wm' a < 2 ^ w) ∧
      wm' addr = val ∧
      (∀ a, 32 ≤ a → a ≠ addr → wm' a = wm a) := by
  obtain ⟨wm', rem', e1, e2, e3, e4⟩ :=
    evalMemStmt_hStore (u := u) (om := om) (rem := rem) hw h1 h2
      (ig2_varsIn hB hv1) (ig2_varsIn hB hv2) hwm
      (ig2_loadsGe hl1) (ig2_loadsGe hl2) he1 he2 hrem
  exact ⟨wm', rem', e1, Nat.sub_le_iff_le_add.mp e2,
    (evalMemStmt_props w R A u Dc hw rem _ wm om wm' om rem' e1 hwm).2, e3, e4⟩

private lemma ig2_ifZero {B w : ℕ} (R A : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (hB : B ≤ 2 ^ w)
    (u : ℕ) {e : HExpr} (sThen sElse : MemStmt) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hev : evalHExpr w R A Dc wm e = some val)
    (hrem24 : hExprCost w e + 24 ≤ rem)
    (hl : ig2NoLoadB e = true := by decide)
    (hd : e.depth ≤ 32 := by decide)
    (hv : ig2VarsInB 32 B e = true := by decide) :
    ∃ wm1 rem1,
      evalMemStmt w R A u Dc (hIfZero e sThen sElse) wm om rem =
        evalMemStmt w R A u Dc (if val = 0 then sThen else sElse) wm1 om rem1 ∧
      rem ≤ rem1 + (hExprCost w e + 24) ∧
      (∀ a, wm1 a < 2 ^ w) ∧
      (∀ a, 32 ≤ a → wm1 a = wm a) := by
  obtain ⟨wm1, rem1, e1, e2, e3, e4⟩ :=
    hRun_hIfZero (u := u) (om := om) (rem := rem) hw hd (ig2_varsIn hB hv) hwm
      (ig2_loadsGe hl) hev hrem24
  exact ⟨wm1, rem1, e1, Nat.sub_le_iff_le_add.mp e2, e3, e4⟩

private lemma ig2_nop {w R A u : ℕ} {Dc : ℕ → ℕ} (wm om : ℕ → ℕ) (rem : ℕ) :
    evalMemStmt w R A u Dc .nop wm om rem = some (wm, om, rem) := by
  simp [evalMemStmt]

private lemma ig2_bit_eq (x b : ℕ) :
    (x >>> b) &&& 1 = if x.testBit b then 1 else 0 := by
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  have h := Nat.mod_lt (x / 2 ^ b) (by decide : 0 < 2)
  by_cases h1 : (x / 2 ^ b) % 2 = 1
  · simp [h1]
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

private lemma ig2_pow2_lt_exp {a b : ℕ} (h : 2 ^ a < 2 ^ b) : a < b := by
  by_contra hge
  have := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_not_lt hge)
  omega

private lemma ig2_flatMap_len2 {α β : Type*} (xs : List α) (f : α → List β)
    (hf : ∀ x ∈ xs, (f x).length = 2) : (xs.flatMap f).length = 2 * xs.length := by
  induction xs with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      hf _ List.mem_cons_self, ih fun x hx => hf x (List.mem_cons_of_mem _ hx)]
    omega

private lemma ig2_push_clob_lt300 :
    ∀ y ∈ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap], y < 300 := by decide

private lemma ig2_push_var {w R A : ℕ} {Dc wm wm' : ℕ → ℕ} {a1 a2 b1 b2 s v : ℕ}
    (ha : 300 ≤ a1) (hb : 300 ≤ b1) (hs : wm s = v)
    (hm' : ∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
      (x < a1 ∨ a2 ≤ x) → (x < b1 ∨ b2 ≤ x) → wm' x = wm x)
    (h1 : 32 ≤ s := by decide) (h2 : s < 300 := by decide)
    (h3 : s ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] := by decide) :
    (eV s).LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' (eV s) = some v :=
  ⟨trivial, ig2_eV ((hm' s h1 h3 (Or.inl (lt_of_lt_of_le h2 ha))
    (Or.inl (lt_of_lt_of_le h2 hb))).trans hs)⟩

private lemma ig2_ci_frame {n eBeta eHigh eu w A L : ℕ} {hL : 1 ≤ L}
    {hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n}
    {C : ModelTransfer.B2Circuit n} {hpCI : ℕ} {wm wm' : ℕ → ℕ} {xs : List ℕ}
    (hCI : CircuitInfoMemOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C hpCI wm)
    (h300 : 300 ≤ hpCI) (hHp : wm dvHeap ≤ wm' dvHeap)
    (hfr : ∀ x, 32 ≤ x → x ∉ xs →
      x < wm dvTermSPtr + 2 * (n + 3 * C.numGates + 2) → wm' x = wm x)
    (hxs : ∀ y ∈ xs, y < 300 := by decide)
    (hd : ∀ s ∈ [dvWUCnt, dvArcPtr, dvTermSPtr, dvWUMaskPtr, dvWUOffPtr,
      dvJobOutPtr, dvTermBase], s ∉ xs := by decide) :
    CircuitInfoMemOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C hpCI wm' := by
  have hwu300 : 300 ≤ wm dvWUCnt := le_trans h300 hCI.hpLo_le
  have hts300 : 300 ≤ wm dvTermSPtr + 2 * (n + 3 * C.numGates + 2) := by
    have := hCI.wuCnt_ptr; have := hCI.arc_ptr; omega
  have hsc : ∀ s, 32 ≤ s → s < 300 → s ∉ xs → wm' s = wm s :=
    fun s h1 h2 h3 => hfr s h1 h3 (lt_of_lt_of_le h2 hts300)
  refine circuitInfoMemOK_frame hCI hHp
    ⟨hsc _ (by decide) (by decide) (hd _ (by decide)),
     hsc _ (by decide) (by decide) (hd _ (by decide)),
     hsc _ (by decide) (by decide) (hd _ (by decide)),
     hsc _ (by decide) (by decide) (hd _ (by decide)),
     hsc _ (by decide) (by decide) (hd _ (by decide)),
     hsc _ (by decide) (by decide) (hd _ (by decide)),
     hsc _ (by decide) (by decide) (hd _ (by decide))⟩
    (fun x hx1 hx2 => hfr x (by omega) (ig2_not_mem hxs (by omega)) hx2)

private lemma ig2_whileLt_forRange_sum {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w)
    (idxVar boundVar : ℕ) (hidx : 32 ≤ idxVar ∧ idxVar < 2 ^ w) (_hne : idxVar ≠ boundVar)
    (sBody : MemStmt) (stepCost : ℕ → ℕ) (hi lo : ℕ) (_hle_lh : lo ≤ hi)
    (Inv : ℕ → (ℕ → ℕ) → Prop)
    (hInv_frame : ∀ n wm₁ wm₂, (∀ a, 32 ≤ a → wm₁ a = wm₂ a) → Inv n wm₁ → Inv n wm₂)
    (hInv_lo : ∀ n wm, Inv n wm → wm boundVar = hi ∧ wm idxVar = hi - n ∧
      (0 < n → wm idxVar < hi))
    (hhi_w : hi < 2 ^ w)
    (hStep : ∀ n wm om rem, 0 < n → n ≤ hi - lo → Inv n wm → (∀ a, wm a < 2 ^ w) →
      stepCost (hi - n) ≤ rem →
      ∃ wm1 om1 rem1,
        evalMemStmt w R A u Dc sBody wm om rem = some (wm1, om1, rem1) ∧
        rem - stepCost (hi - n) ≤ rem1 ∧
        wm1 idxVar = wm idxVar ∧ wm1 boundVar = wm boundVar ∧
        Inv (n - 1) (Function.update wm1 idxVar (wm idxVar + 1))) :
    ∀ (n : ℕ) (_hn : n ≤ hi - lo) (wm om : ℕ → ℕ) (rem : ℕ),
      Inv n wm → (∀ a, wm a < 2 ^ w) →
      (∑ k : Fin n, (stepCost (hi - n + k.val) + 174)) + 36 ≤ rem →
      ∃ wm' om' rem',
        evalMemStmt w R A u Dc (.whileLt idxVar boundVar
          (.seq sBody (hAssign idxVar (.bin .add (.var idxVar) (.const 1))))) wm om rem =
          some (wm', om', rem') ∧
        rem - ((∑ k : Fin n, (stepCost (hi - n + k.val) + 174)) + 36) ≤ rem' ∧
        Inv 0 wm' := by
  intro n
  induction n with
  | zero =>
    intro _ wm om rem hI _ hrem
    obtain ⟨hb, hi0, _⟩ := hInv_lo 0 wm hI
    rw [evalMemStmt, dif_neg (by omega), if_neg (by omega)]
    exact ⟨wm, om, rem - 36, rfl, by omega, hI⟩
  | succ n ih =>
    intro hn wm om rem hI hwm hrem
    obtain ⟨hb, _, hlt_hi⟩ := hInv_lo (n + 1) wm hI
    have hlt : wm idxVar < wm boundVar := by rw [hb]; exact hlt_hi (Nat.succ_pos n)
    have hidx1_lt : wm idxVar + 1 < 2 ^ w := by rw [hb] at hlt; omega
    have hsum_rec :
        (∑ k : Fin (n + 1), (stepCost (hi - (n + 1) + k.val) + 174)) =
          (stepCost (hi - (n + 1)) + 174) +
            (∑ k : Fin n, (stepCost (hi - n + k.val) + 174)) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show hi - (n + 1) + (k.val + 1) = hi - n + k.val by omega]
    obtain ⟨wm1, om1, rem1, hev1, hrem1, hi1, _, hInext⟩ :=
      hStep (n + 1) wm om (rem - 36) (Nat.succ_pos n) hn hI hwm (by omega)
    have hwm1_lt := (evalMemStmt_props w R A u Dc hw (rem - 36) sBody wm om wm1 om1 rem1 hev1
      hwm).2
    have heinc : evalHExpr w R A Dc wm1 (.bin .add (.var idxVar) (.const 1)) =
        some (wm idxVar + 1) := by
      have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
      simp [evalHExpr, hi1, evalMemBinOp, ramWordMask, Nat.mod_eq_of_lt h1,
        Nat.mod_eq_of_lt hidx1_lt]
    obtain ⟨wm2, rem2, hev2, hrem2, hval2, hfr2⟩ :=
      evalMemStmt_hAssign (dst := idxVar) (e := .bin .add (.var idxVar) (.const 1))
        (R := R) (A := A) (u := u) (Dc := Dc)
        (om := om1) (rem := rem1) hw (by simp [HExpr.depth]) ⟨hidx, trivial⟩ hwm1_lt
        ⟨trivial, trivial⟩ heinc (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hrem2
    have hI2 : Inv n wm2 := by
      refine hInv_frame n (Function.update wm1 idxVar (wm idxVar + 1)) wm2 (fun a ha => ?_) hInext
      by_cases hia : a = idxVar
      · subst hia; rw [Function.update_self, hval2]
      · rw [Function.update_of_ne hia, hfr2 a ha hia]
    have hwm2_lt :=
      (evalMemStmt_props w R A u Dc hw rem1 _ wm1 om1 wm2 om1 rem2 hev2 hwm1_lt).2
    have hseq := hMemStmt_seq_eq hw hwm hev1 hev2
    have hrem2_le : rem2 ≤ rem - 36 :=
      (evalMemStmt_props w R A u Dc hw (rem - 36) _ wm om wm2 om1 rem2 hseq hwm).1
    obtain ⟨wm', om', rem', hevRec, hremRec, hIF⟩ :=
      ih (Nat.le_of_succ_le hn) wm2 om1 (rem2 - 30) hI2 hwm2_lt (by omega)
    rw [evalMemStmt, dif_neg (by omega), if_pos hlt, hseq]
    dsimp only
    rw [dif_neg (by omega), hevRec]
    exact ⟨wm', om', rem', rfl, by omega, hIF⟩

private lemma ig2_hForRange_run_sum {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w)
    (idxVar boundVar : ℕ) (hidx : 32 ≤ idxVar ∧ idxVar < 2 ^ w)
    (_hbnd : 32 ≤ boundVar ∧ boundVar < 2 ^ w) (hne : idxVar ≠ boundVar)
    (loE hiE : HExpr) (sBody : MemStmt) (stepCost : ℕ → ℕ)
    (hlo_d : loE.depth ≤ 32) (hhi_d : hiE.depth ≤ 32)
    (hlo_v : loE.VarsIn 32 (2 ^ w)) (hhi_v : hiE.VarsIn 32 (2 ^ w))
    (wm om : ℕ → ℕ) (rem lo hi : ℕ)
    (hwm : ∀ a, wm a < 2 ^ w)
    (hlo_l : loE.LoadsGe 32 w R A Dc wm) (hlo_ev : evalHExpr w R A Dc wm loE = some lo)
    (hhi_ev1 : ∀ wm1, (∀ a, 32 ≤ a → a ≠ idxVar → wm1 a = wm a) →
      hiE.LoadsGe 32 w R A Dc wm1 ∧ evalHExpr w R A Dc wm1 hiE = some hi)
    (hle_lh : lo ≤ hi) (hhi_w : hi < 2 ^ w)
    (Inv : ℕ → (ℕ → ℕ) → Prop)
    (hInv_frame : ∀ n wm₁ wm₂, (∀ a, 32 ≤ a → wm₁ a = wm₂ a) → Inv n wm₁ → Inv n wm₂)
    (hInv_init : ∀ wm2, (∀ a, 32 ≤ a → wm2 a =
        Function.update (Function.update wm idxVar lo) boundVar hi a) →
      Inv (hi - lo) wm2)
    (hInv_lo : ∀ n wm', Inv n wm' → wm' boundVar = hi ∧ wm' idxVar = hi - n ∧
      (0 < n → wm' idxVar < hi))
    (hStep : ∀ n wm' om' rem', 0 < n → n ≤ hi - lo → Inv n wm' → (∀ a, wm' a < 2 ^ w) →
      stepCost (hi - n) ≤ rem' →
      ∃ wm1 om1 rem1,
        evalMemStmt w R A u Dc sBody wm' om' rem' = some (wm1, om1, rem1) ∧
        rem' - stepCost (hi - n) ≤ rem1 ∧
        wm1 idxVar = wm' idxVar ∧ wm1 boundVar = wm' boundVar ∧
        Inv (n - 1) (Function.update wm1 idxVar (wm' idxVar + 1)))
    (hrem : (hExprCost w loE + 24) + (hExprCost w hiE + 24) +
      ((∑ k : Fin (hi - lo), (stepCost (lo + k.val) + 174)) + 36) ≤ rem) :
    ∃ wm' om' rem',
      evalMemStmt w R A u Dc (hForRange idxVar boundVar loE hiE sBody) wm om rem =
        some (wm', om', rem') ∧
      rem - ((hExprCost w loE + 24) + (hExprCost w hiE + 24) +
        ((∑ k : Fin (hi - lo), (stepCost (lo + k.val) + 174)) + 36)) ≤ rem' ∧
      Inv 0 wm' := by
  obtain ⟨wm1, rem1, hev1, hrem1, hv1, hfr1⟩ :=
    evalMemStmt_hAssign (dst := idxVar) (e := loE)
      (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem)
      hw hlo_d hlo_v hwm hlo_l hlo_ev (by omega)
  have hwm1_lt := (evalMemStmt_props w R A u Dc hw rem _ wm om wm1 om rem1 hev1 hwm).2
  obtain ⟨hhi_l, hhi_ev⟩ := hhi_ev1 wm1 hfr1
  obtain ⟨wm2, rem2, hev2, hrem2, hv2, hfr2⟩ :=
    evalMemStmt_hAssign (dst := boundVar) (e := hiE)
      (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem1)
      hw hhi_d hhi_v hwm1_lt hhi_l hhi_ev (by omega)
  have hwm2_lt := (evalMemStmt_props w R A u Dc hw rem1 _ wm1 om wm2 om rem2 hev2 hwm1_lt).2
  have hI0 : Inv (hi - lo) wm2 := by
    refine hInv_init wm2 fun a ha => ?_
    by_cases hba : a = boundVar
    · subst hba; rw [Function.update_self, hv2]
    · rw [Function.update_of_ne hba, hfr2 a ha hba]
      by_cases hia : a = idxVar
      · subst hia; rw [Function.update_self, hv1]
      · rw [Function.update_of_ne hia, hfr1 a ha hia]
  have hsub_eq : hi - (hi - lo) = lo := by omega
  have hsum_eq : (∑ k : Fin (hi - lo), (stepCost (hi - (hi - lo) + k.val) + 174)) =
      ∑ k : Fin (hi - lo), (stepCost (lo + k.val) + 174) := by rw [hsub_eq]
  obtain ⟨wm', om', rem', hevW, hremW, hIF⟩ :=
    ig2_whileLt_forRange_sum hw idxVar boundVar hidx hne sBody stepCost hi lo hle_lh Inv
      hInv_frame hInv_lo hhi_w hStep (hi - lo) le_rfl wm2 om rem2 hI0 hwm2_lt
      (by rw [hsum_eq]; omega)
  rw [hsum_eq] at hremW
  exact ⟨wm', om', rem', hMemStmt_seq_eq hw hwm hev1 (hMemStmt_seq_eq hw hwm1_lt hev2 hevW),
    by omega, hIF⟩

private lemma ig2_sum_ite_lt_le (N T K : ℕ) :
    (∑ q : Fin N, if q.val < T then K else 0) ≤ T * K := by
  induction N generalizing T with
  | zero => simp
  | succ N ih =>
    cases T with
    | zero => simp
    | succ T =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte, Fin.val_succ, Nat.succ_lt_succ_iff]
      have h := ih T
      rw [Nat.succ_mul]
      omega

private lemma ig2_vertOps_sum_le (numPos A tpEH eBeta B0 w : ℕ) :
    (∑ k : Fin numPos, (emitInitVertOpsStepCost A tpEH eBeta B0 w (0 + k.val) + 174)) +
      (500 * w + 1000) ≤ emitInitVertOpsCost numPos A tpEH eBeta B0 w := by
  have hsplit :
      (∑ k : Fin numPos, (emitInitVertOpsStepCost A tpEH eBeta B0 w (0 + k.val) + 174)) =
        (∑ _k : Fin numPos, (emitInitVertOpsBaseCost eBeta w + 174)) +
        (∑ k : Fin numPos,
          if k.val < 2 * ((4 + A) * w) * tpEH then B0 * (1000 * w + 5000) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [emitInitVertOpsStepCost]
    rw [Nat.zero_add]; omega
  rw [hsplit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have h1 : numPos * (emitInitVertOpsBaseCost eBeta w + 174) ≤
      numPos * (emitInitVertOpsBaseCost eBeta w + 200) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 := ig2_sum_ite_lt_le numPos (2 * ((4 + A) * w) * tpEH) (B0 * (1000 * w + 5000))
  have h3 : 2 * ((4 + A) * w) * tpEH * (B0 * (1000 * w + 5000)) =
      (4 + A) * w * tpEH * B0 * (2000 * w + 10000) := by ring
  dsimp only [emitInitVertOpsCost]
  omega

lemma hAllocOpsRow_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h270 : 270 ≤ 2 ^ w) :
    hAllocOpsRow.AllSlotsLt (2 ^ w) := by
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ig2_assign_slots h32 h270
  · exact ig2_assign_slots h32 h270
  · exact ig2_assign_slots h32 h270
  · exact ig2_assign_slots h32 h270
  · exact ig2_store_slots h32 h270
  · exact ig2_store_slots h32 h270
  · exact ig2_store_slots h32 h270
  · exact ig2_store_slots h32 h270

private lemma ig2_alloc0_slots {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h270 : 270 ≤ 2 ^ w) :
    (mSeqList [hAssign dvS1MaxA (eC 0), hAssign dvS1MaxWc (eC 0), hAllocOpsRow]).AllSlotsLt
      (2 ^ w) := by
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact ig2_assign_slots h32 h270
  · exact ig2_assign_slots h32 h270
  · exact hAllocOpsRow_allSlotsLt w h32 h270

private lemma ig2_alloc1_p1_slots {w : ℕ} (t : ℕ) (h32 : 32 ≤ 2 ^ w) (h270 : 270 ≤ 2 ^ w) :
    (mSeqList [hAssign dvS1MaxA (eC 0), hAssign dvS1MaxWc (eC 1), hAllocOpsRow,
      hPushOp1 (eV dvB0) (eC t) (eC 0) (eC 1)]).AllSlotsLt (2 ^ w) := by
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact ig2_assign_slots h32 h270
  · exact ig2_assign_slots h32 h270
  · exact hAllocOpsRow_allSlotsLt w h32 h270
  · exact ig2_push1_slots h32 h270 (dt := by simp [HExpr.depth]) (vt := rfl)

lemma hEmitInitInPinFixed_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w)
    (h270 : 270 ≤ 2 ^ w) : hEmitInitInPinFixed.AllSlotsLt (2 ^ w) := by
  have ha := hAllocOpsRow_allSlotsLt w h32 h270
  dsimp only [hEmitInitInPinFixed]
  refine ig2_ifZero_slots h32 h270 ?_ ?_
  · refine ig2_ifZero_slots h32 h270 (ig2_alloc1_p1_slots 0 h32 h270) ?_
    refine hAllSlotsLt_mSeqList _ fun s hs => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact ig2_assign_slots h32 h270
    · exact ig2_assign_slots h32 h270
    · exact ig2_assign_slots h32 h270
    · refine ig2_forRange_slots h32 h270 (hAllSlotsLt_mSeqList _ fun u hu => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact ig2_assign_slots h32 h270
      · exact ig2_ifZero_slots h32 h270 trivial (ig2_assign_slots h32 h270)
    · refine ig2_ifZero_slots h32 h270 ?_ (ig2_alloc1_p1_slots 0 h32 h270)
      refine hAllSlotsLt_mSeqList _ fun u hu => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact ig2_assign_slots h32 h270
      · exact ig2_assign_slots h32 h270
      · exact ha
      · refine ig2_forRange_slots h32 h270 (hAllSlotsLt_mSeqList _ fun v hv => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact ig2_assign_slots h32 h270
        · exact ig2_push1_slots h32 h270
  · refine hAllSlotsLt_mSeqList _ fun s hs => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact ig2_assign_slots h32 h270
    · exact ig2_assign_slots h32 h270
    · refine ig2_ifZero_slots h32 h270 ?_ ?_
      · refine ig2_ifZero_slots h32 h270 ?_ ?_
        · refine hAllSlotsLt_mSeqList _ fun u hu => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl
          · exact ig2_assign_slots h32 h270
          · exact ig2_assign_slots h32 h270
          · exact ha
          · exact ig2_assign_slots h32 h270
          · exact ig2_push1_slots h32 h270
        · refine hAllSlotsLt_mSeqList _ fun u hu => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ig2_assign_slots h32 h270
          · exact ig2_assign_slots h32 h270
          · exact ha
          · exact ig2_assign_slots h32 h270
          · exact ig2_assign_slots h32 h270
          · exact hEmitBitTestOps_allSlotsLt w h32 (by omega)
      · refine hAllSlotsLt_mSeqList _ fun u hu => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ig2_ifZero_slots h32 h270 (ig2_assign_slots h32 h270)
            (ig2_ifZero_slots h32 h270 (ig2_assign_slots h32 h270) (ig2_assign_slots h32 h270))
        · exact ig2_assign_slots h32 h270
        · exact ig2_assign_slots h32 h270
        · exact ha
        · exact ig2_assign_slots h32 h270
        · exact ig2_push1_slots h32 h270

private lemma ig2_inPin_slots {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h270 : 270 ≤ 2 ^ w) :
    hEmitInitInPin.AllSlotsLt (2 ^ w) := by
  have ha := hAllocOpsRow_allSlotsLt w h32 h270
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact ig2_assign_slots h32 h270
  · refine ig2_ifZero_slots h32 h270 (ig2_alloc0_slots h32 h270) ?_
    refine hAllSlotsLt_mSeqList _ fun u hu => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact ig2_assign_slots h32 h270
    · exact hDecodeTracePin_allSlotsLt w h32 h270
    · refine ig2_ifZero_slots h32 h270 ?_ ?_
      · refine ig2_ifZero_slots h32 h270 (hEmitInitInPinFixed_allSlotsLt w h32 h270) ?_
        refine ig2_ifZero_slots h32 h270 ?_ ?_
        · refine hAllSlotsLt_mSeqList _ fun v hv => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ig2_assign_slots h32 h270
          · exact ig2_assign_slots h32 h270
          · exact ha
          · exact ig2_push2_slots h32 h270
        · refine hAllSlotsLt_mSeqList _ fun v hv => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ig2_assign_slots h32 h270
          · exact ig2_ifZero_slots h32 h270 (ig2_assign_slots h32 h270) (ig2_assign_slots h32 h270)
          · exact ha
          · exact ig2_assign_slots h32 h270
          · exact ig2_assign_slots h32 h270
          · exact ig2_assign_slots h32 h270
          · exact ig2_assign_slots h32 h270
          · exact hEmitXorEqOps_allSlotsLt w h32 (by omega)
      · refine hAllSlotsLt_mSeqList _ fun v hv => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ig2_assign_slots h32 h270
        · exact ig2_assign_slots h32 h270
        · exact ha
        · exact ig2_push2_slots h32 h270

private lemma ig2_gate_slots {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h270 : 270 ≤ 2 ^ w) :
    hEmitInitGate.AllSlotsLt (2 ^ w) := by
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact ig2_assign_slots h32 h270
  · refine ig2_ifZero_slots h32 h270 (ig2_alloc0_slots h32 h270) ?_
    refine hAllSlotsLt_mSeqList _ fun u hu => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ig2_assign_slots h32 h270
    · exact ig2_assign_slots h32 h270
    · exact hAllocOpsRow_allSlotsLt w h32 h270
    · exact ig2_assign_slots h32 h270
    · exact ig2_assign_slots h32 h270
    · exact ig2_push3_slots h32 h270

private lemma ig2_chainOut_slots {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h270 : 270 ≤ 2 ^ w) :
    hEmitInitChainOut.AllSlotsLt (2 ^ w) := by
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact ig2_assign_slots h32 h270
  · exact ig2_assign_slots h32 h270
  · refine ig2_ifZero_slots h32 h270 (ig2_alloc1_p1_slots 1 h32 h270) ?_
    refine hAllSlotsLt_mSeqList _ fun u hu => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact ig2_assign_slots h32 h270
    · exact ig2_assign_slots h32 h270
    · exact ig2_assign_slots h32 h270
    · exact hAllocOpsRow_allSlotsLt w h32 h270
    · refine ig2_ifZero_slots h32 h270 (ig2_push2_slots h32 h270) ?_
      refine hAllSlotsLt_mSeqList _ fun v hv => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact ig2_push2_slots h32 h270
      · exact ig2_push2_slots h32 h270

lemma hEmitInitVertOps_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h270 : 270 ≤ 2 ^ w) :
    hEmitInitVertOps.AllSlotsLt (2 ^ w) := by
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact ig2_assign_slots h32 h270
  · exact ig2_assign_slots h32 h270
  · refine ig2_forRange_slots h32 h270 (hAllSlotsLt_mSeqList _ fun u hu => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact ig2_assign_slots h32 h270
    · exact ig2_assign_slots h32 h270
    · exact ig2_assign_slots h32 h270
    · refine ig2_ifZero_slots h32 h270 ?_ ?_
      · refine hAllSlotsLt_mSeqList _ fun v hv => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact ig2_assign_slots h32 h270
        · exact ig2_ifZero_slots h32 h270
            (ig2_ifZero_slots h32 h270 (ig2_chainOut_slots h32 h270) (ig2_gate_slots h32 h270))
            (ig2_inPin_slots h32 h270)
      · refine hAllSlotsLt_mSeqList _ fun v hv => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ig2_assign_slots h32 h270
        · exact ig2_assign_slots h32 h270
        · exact ig2_assign_slots h32 h270
        · exact hAllocOpsRow_allSlotsLt w h32 h270

lemma hBuildInit_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h270 : 270 ≤ 2 ^ w) :
    hBuildInit.AllSlotsLt (2 ^ w) := by
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact hBuildCircuitInfo_allSlotsLt w h32 h270
  · exact hFillInitGraph_allSlotsLt w h32 h270
  · exact hFillInitWidths_allSlotsLt w h32 h270
  · exact hEmitInitVertOps_allSlotsLt w h32 h270

lemma hAllocOpsRow_maxConst {Bnd : ℕ} (h10 : 10 ≤ Bnd) : hAllocOpsRow.maxConst < Bnd := by
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ig2_mc_assign h10
  · exact ig2_mc_assign h10
  · exact ig2_mc_assign h10
  · exact ig2_mc_assign h10
  · exact ig2_mc_store h10
  · exact ig2_mc_store h10
  · exact ig2_mc_store h10
  · exact ig2_mc_store h10

private lemma ig2_alloc0_mc {Bnd : ℕ} (h10 : 10 ≤ Bnd) :
    (mSeqList [hAssign dvS1MaxA (eC 0), hAssign dvS1MaxWc (eC 0), hAllocOpsRow]).maxConst <
      Bnd := by
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact ig2_mc_assign h10
  · exact ig2_mc_assign h10
  · exact hAllocOpsRow_maxConst h10

private lemma ig2_alloc1_p1_mc {Bnd t : ℕ} (h10 : 10 ≤ Bnd) (ht : t ≤ 9) :
    (mSeqList [hAssign dvS1MaxA (eC 0), hAssign dvS1MaxWc (eC 1), hAllocOpsRow,
      hPushOp1 (eV dvB0) (eC t) (eC 0) (eC 1)]).maxConst < Bnd := by
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact ig2_mc_assign h10
  · exact ig2_mc_assign h10
  · exact hAllocOpsRow_maxConst h10
  · exact ig2_mc_push1 h10 (ht := ht)

private lemma ig2_fixed_mc {Bnd : ℕ} (h10 : 10 ≤ Bnd) :
    hEmitInitInPinFixed.maxConst < Bnd := by
  have ha := hAllocOpsRow_maxConst h10
  dsimp only [hEmitInitInPinFixed]
  refine ig2_mc_ifZero h10 ?_ ?_
  · refine ig2_mc_ifZero h10 (ig2_alloc1_p1_mc h10 (by decide)) ?_
    refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact ig2_mc_assign h10
    · exact ig2_mc_assign h10
    · exact ig2_mc_assign h10
    · refine ig2_mc_forRange h10 (mSeqList_maxConst_lt _ (by omega) fun u hu => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact ig2_mc_assign h10
      · exact ig2_mc_ifZero h10 (ig2_mc_nop h10) (ig2_mc_assign h10)
    · refine ig2_mc_ifZero h10 ?_ (ig2_alloc1_p1_mc h10 (by decide))
      refine mSeqList_maxConst_lt _ (by omega) fun u hu => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact ig2_mc_assign h10
      · exact ig2_mc_assign h10
      · exact ha
      · refine ig2_mc_forRange h10 (mSeqList_maxConst_lt _ (by omega) fun v hv => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact ig2_mc_assign h10
        · exact ig2_mc_push1 h10
  · refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact ig2_mc_assign h10
    · exact ig2_mc_assign h10
    · refine ig2_mc_ifZero h10 ?_ ?_
      · refine ig2_mc_ifZero h10 ?_ ?_
        · refine mSeqList_maxConst_lt _ (by omega) fun u hu => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl
          · exact ig2_mc_assign h10
          · exact ig2_mc_assign h10
          · exact ha
          · exact ig2_mc_assign h10
          · exact ig2_mc_push1 h10
        · refine mSeqList_maxConst_lt _ (by omega) fun u hu => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ig2_mc_assign h10
          · exact ig2_mc_assign h10
          · exact ha
          · exact ig2_mc_assign h10
          · exact ig2_mc_assign h10
          · exact hEmitBitTestOps_maxConst (by omega)
      · refine mSeqList_maxConst_lt _ (by omega) fun u hu => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ig2_mc_ifZero h10 (ig2_mc_assign h10)
            (ig2_mc_ifZero h10 (ig2_mc_assign h10) (ig2_mc_assign h10))
        · exact ig2_mc_assign h10
        · exact ig2_mc_assign h10
        · exact ha
        · exact ig2_mc_assign h10
        · exact ig2_mc_push1 h10

private lemma ig2_inPin_mc {Bnd : ℕ} (h10 : 10 ≤ Bnd) : hEmitInitInPin.maxConst < Bnd := by
  have ha := hAllocOpsRow_maxConst h10
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact ig2_mc_assign h10
  · refine ig2_mc_ifZero h10 (ig2_alloc0_mc h10) ?_
    refine mSeqList_maxConst_lt _ (by omega) fun u hu => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact ig2_mc_assign h10
    · exact hDecodeTracePin_maxConst (by omega)
    · refine ig2_mc_ifZero h10 ?_ ?_
      · refine ig2_mc_ifZero h10 (ig2_fixed_mc h10) ?_
        refine ig2_mc_ifZero h10 ?_ ?_
        · refine mSeqList_maxConst_lt _ (by omega) fun v hv => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ig2_mc_assign h10
          · exact ig2_mc_assign h10
          · exact ha
          · exact ig2_mc_push2 h10
        · refine mSeqList_maxConst_lt _ (by omega) fun v hv => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ig2_mc_assign h10
          · exact ig2_mc_ifZero h10 (ig2_mc_assign h10) (ig2_mc_assign h10)
          · exact ha
          · exact ig2_mc_assign h10
          · exact ig2_mc_assign h10
          · exact ig2_mc_assign h10
          · exact ig2_mc_assign h10
          · exact hEmitXorEqOps_maxConst (by omega)
      · refine mSeqList_maxConst_lt _ (by omega) fun v hv => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ig2_mc_assign h10
        · exact ig2_mc_assign h10
        · exact ha
        · exact ig2_mc_push2 h10

private lemma ig2_gate_mc {Bnd : ℕ} (h10 : 10 ≤ Bnd) : hEmitInitGate.maxConst < Bnd := by
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact ig2_mc_assign h10
  · refine ig2_mc_ifZero h10 (ig2_alloc0_mc h10) ?_
    refine mSeqList_maxConst_lt _ (by omega) fun u hu => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ig2_mc_assign h10
    · exact ig2_mc_assign h10
    · exact hAllocOpsRow_maxConst h10
    · exact ig2_mc_assign h10
    · exact ig2_mc_assign h10
    · exact ig2_mc_push3 h10

private lemma ig2_chainOut_mc {Bnd : ℕ} (h10 : 10 ≤ Bnd) : hEmitInitChainOut.maxConst < Bnd := by
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact ig2_mc_assign h10
  · exact ig2_mc_assign h10
  · refine ig2_mc_ifZero h10 (ig2_alloc1_p1_mc h10 (by decide)) ?_
    refine mSeqList_maxConst_lt _ (by omega) fun u hu => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact ig2_mc_assign h10
    · exact ig2_mc_assign h10
    · exact ig2_mc_assign h10
    · exact hAllocOpsRow_maxConst h10
    · refine ig2_mc_ifZero h10 (ig2_mc_push2 h10) ?_
      refine mSeqList_maxConst_lt _ (by omega) fun v hv => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact ig2_mc_push2 h10
      · exact ig2_mc_push2 h10

lemma hEmitInitVertOps_maxConst {Bnd : ℕ} (h65 : 65 ≤ Bnd) :
    hEmitInitVertOps.maxConst < Bnd := by
  have h10 : 10 ≤ Bnd := by omega
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact ig2_mc_assign h10
  · exact ig2_mc_assign h10
  · refine ig2_mc_forRange h10 (mSeqList_maxConst_lt _ (by omega) fun u hu => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact ig2_mc_assign h10
    · exact ig2_mc_assign h10
    · exact ig2_mc_assign h10
    · refine ig2_mc_ifZero h10 ?_ ?_
      · refine mSeqList_maxConst_lt _ (by omega) fun v hv => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact ig2_mc_assign h10
        · exact ig2_mc_ifZero h10
            (ig2_mc_ifZero h10 (ig2_chainOut_mc h10) (ig2_gate_mc h10))
            (ig2_inPin_mc h10)
      · refine mSeqList_maxConst_lt _ (by omega) fun v hv => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ig2_mc_assign h10
        · exact ig2_mc_assign h10
        · exact ig2_mc_assign h10
        · exact hAllocOpsRow_maxConst h10

lemma hBuildInit_maxConst {Bnd : ℕ} (h65 : 65 ≤ Bnd) : hBuildInit.maxConst < Bnd := by
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact hBuildCircuitInfo_maxConst (by omega)
  · exact hFillInitGraph_maxConst h65
  · exact hFillInitWidths_maxConst h65
  · exact hEmitInitVertOps_maxConst h65

lemma hAllocOpsRow_noStoreOut : hAllocOpsRow.NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hStore_noStoreOut _ _
  · exact hStore_noStoreOut _ _
  · exact hStore_noStoreOut _ _
  · exact hStore_noStoreOut _ _

private lemma ig2_alloc0_nso :
    (mSeqList [hAssign dvS1MaxA (eC 0), hAssign dvS1MaxWc (eC 0), hAllocOpsRow]).NoStoreOut =
      true := by
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAllocOpsRow_noStoreOut

private lemma ig2_alloc1_p1_nso (t : ℕ) :
    (mSeqList [hAssign dvS1MaxA (eC 0), hAssign dvS1MaxWc (eC 1), hAllocOpsRow,
      hPushOp1 (eV dvB0) (eC t) (eC 0) (eC 1)]).NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAllocOpsRow_noStoreOut
  · exact hPushOp1_noStoreOut _ _ _ _

private lemma ig2_scanBody_nso :
    (mSeqList [
      hAssign dvTmp2 (eAnd (eShr (eDescr (eAdd (eAdd (eMul (eV dvR) (eV dvP0))
        (eMul (eV dvB0) (eV dvScore0))) (eV dvE))) (eV dvScore1)) (eC 1)),
      hIfZero (eV dvTmp2) .nop (hAssign dvP1 (eC 0))
    ]).NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact hAssign_noStoreOut _ _
  · exact hIfZero_noStoreOut _ rfl (hAssign_noStoreOut _ _)

private lemma ig2_emitBody_nso :
    (mSeqList [
      hAssign dvTmp2 (eAnd (eShr (eDescr (eAdd (eAdd (eMul (eV dvR) (eV dvP0))
        (eMul (eV dvB0) (eV dvScore0))) (eV dvE))) (eV dvScore1)) (eC 1)),
      hPushOp1 (eC 1) (eV dvTmp2) (eV dvE) (eC 1)
    ]).NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact hAssign_noStoreOut _ _
  · exact hPushOp1_noStoreOut _ _ _ _

private lemma ig2_fixed_nso : hEmitInitInPinFixed.NoStoreOut = true := by
  refine hIfZero_noStoreOut _ (hIfZero_noStoreOut _ (ig2_alloc1_p1_nso 0) ?_) ?_
  · refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact hAssign_noStoreOut _ _
    · exact hAssign_noStoreOut _ _
    · exact hAssign_noStoreOut _ _
    · exact hForRange_noStoreOut _ _ _ _ ig2_scanBody_nso
    · refine hIfZero_noStoreOut _ ?_ (ig2_alloc1_p1_nso 0)
      refine MemStmt.noStoreOut_mSeqList _ fun u hu => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact hAssign_noStoreOut _ _
      · exact hAssign_noStoreOut _ _
      · exact hAllocOpsRow_noStoreOut
      · exact hForRange_noStoreOut _ _ _ _ ig2_emitBody_nso
  · refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact hAssign_noStoreOut _ _
    · exact hAssign_noStoreOut _ _
    · refine hIfZero_noStoreOut _ (hIfZero_noStoreOut _ ?_ ?_) ?_
      · refine MemStmt.noStoreOut_mSeqList _ fun u hu => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl
        · exact hAssign_noStoreOut _ _
        · exact hAssign_noStoreOut _ _
        · exact hAllocOpsRow_noStoreOut
        · exact hAssign_noStoreOut _ _
        · exact hPushOp1_noStoreOut _ _ _ _
      · refine MemStmt.noStoreOut_mSeqList _ fun u hu => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hAssign_noStoreOut _ _
        · exact hAssign_noStoreOut _ _
        · exact hAllocOpsRow_noStoreOut
        · exact hAssign_noStoreOut _ _
        · exact hAssign_noStoreOut _ _
        · exact hEmitBitTestOps_noStoreOut
      · refine MemStmt.noStoreOut_mSeqList _ fun u hu => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hIfZero_noStoreOut _ (hAssign_noStoreOut _ _)
            (hIfZero_noStoreOut _ (hAssign_noStoreOut _ _) (hAssign_noStoreOut _ _))
        · exact hAssign_noStoreOut _ _
        · exact hAssign_noStoreOut _ _
        · exact hAllocOpsRow_noStoreOut
        · exact hAssign_noStoreOut _ _
        · exact hPushOp1_noStoreOut _ _ _ _

private lemma ig2_inPin_nso : hEmitInitInPin.NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact hAssign_noStoreOut _ _
  · refine hIfZero_noStoreOut _ ig2_alloc0_nso ?_
    refine MemStmt.noStoreOut_mSeqList _ fun u hu => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact hAssign_noStoreOut _ _
    · exact hDecodeTracePin_noStoreOut
    · refine hIfZero_noStoreOut _ (hIfZero_noStoreOut _ ig2_fixed_nso
        (hIfZero_noStoreOut _ ?_ ?_)) ?_
      · refine MemStmt.noStoreOut_mSeqList _ fun v hv => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact hAssign_noStoreOut _ _
        · exact hAssign_noStoreOut _ _
        · exact hAllocOpsRow_noStoreOut
        · exact hPushOp2_noStoreOut _ _ _ _ _ _
      · refine MemStmt.noStoreOut_mSeqList _ fun v hv => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hAssign_noStoreOut _ _
        · exact hIfZero_noStoreOut _ (hAssign_noStoreOut _ _) (hAssign_noStoreOut _ _)
        · exact hAllocOpsRow_noStoreOut
        · exact hAssign_noStoreOut _ _
        · exact hAssign_noStoreOut _ _
        · exact hAssign_noStoreOut _ _
        · exact hAssign_noStoreOut _ _
        · exact hEmitXorEqOps_noStoreOut
      · refine MemStmt.noStoreOut_mSeqList _ fun v hv => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact hAssign_noStoreOut _ _
        · exact hAssign_noStoreOut _ _
        · exact hAllocOpsRow_noStoreOut
        · exact hPushOp2_noStoreOut _ _ _ _ _ _

private lemma ig2_gate_nso : hEmitInitGate.NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact hAssign_noStoreOut _ _
  · refine hIfZero_noStoreOut _ ig2_alloc0_nso ?_
    refine MemStmt.noStoreOut_mSeqList _ fun u hu => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hAssign_noStoreOut _ _
    · exact hAssign_noStoreOut _ _
    · exact hAllocOpsRow_noStoreOut
    · exact hAssign_noStoreOut _ _
    · exact hAssign_noStoreOut _ _
    · exact hPushOp3_noStoreOut _ _ _ _ _ _ _ _

private lemma ig2_chainOut_nso : hEmitInitChainOut.NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · refine hIfZero_noStoreOut _ (ig2_alloc1_p1_nso 1) ?_
    refine MemStmt.noStoreOut_mSeqList _ fun u hu => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact hAssign_noStoreOut _ _
    · exact hAssign_noStoreOut _ _
    · exact hAssign_noStoreOut _ _
    · exact hAllocOpsRow_noStoreOut
    · refine hIfZero_noStoreOut _ (hPushOp2_noStoreOut _ _ _ _ _ _) ?_
      refine MemStmt.noStoreOut_mSeqList _ fun v hv => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact hPushOp2_noStoreOut _ _ _ _ _ _
      · exact hPushOp2_noStoreOut _ _ _ _ _ _

private lemma ig2_vertBody_nso :
    (mSeqList [
      hAssign dvScore0 (eMod (eV dvQ) (eV dvJobOutPtr)),
      hAssign dvTmp2 (eDiv (eV dvQ) (eV dvJobOutPtr)),
      hAssign dvI (eDiv (eV dvTmp2) (eC 2)),
      hIfZero (eMod (eV dvTmp2) (eC 2))
        (mSeqList [
          hAssign dvS1Tot (eMul (eAdd (eLoad (eAdd (eV dvTermSPtr) (eV dvI)))
            (eLoad (eAdd (eAdd (eV dvTermSPtr) (eV dvTermBase)) (eV dvI)))) (eV dvB0)),
          hIfZero (eUlt (eV dvI) (eV dvN))
            (hIfZero (eUlt (eV dvI) (eAdd (eV dvN) (eV dvNumGates)))
              hEmitInitChainOut
              hEmitInitGate)
            hEmitInitInPin
        ])
        (mSeqList [
          hAssign dvS1Tot (eC 0),
          hAssign dvS1MaxA (eC 0),
          hAssign dvS1MaxWc (eC 0),
          hAllocOpsRow
        ])
    ]).NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · refine hIfZero_noStoreOut _ ?_ ?_
    · refine MemStmt.noStoreOut_mSeqList _ fun v hv => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact hAssign_noStoreOut _ _
      · exact hIfZero_noStoreOut _ (hIfZero_noStoreOut _ ig2_chainOut_nso ig2_gate_nso)
          ig2_inPin_nso
    · refine MemStmt.noStoreOut_mSeqList _ fun v hv => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact hAssign_noStoreOut _ _
      · exact hAssign_noStoreOut _ _
      · exact hAssign_noStoreOut _ _
      · exact hAllocOpsRow_noStoreOut

lemma hEmitInitVertOps_noStoreOut : hEmitInitVertOps.NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hForRange_noStoreOut _ _ _ _ ig2_vertBody_nso

lemma hBuildInit_noStoreOut : hBuildInit.NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact hBuildCircuitInfo_noStoreOut
  · exact hFillInitGraph_noStoreOut
  · exact hFillInitWidths_noStoreOut
  · exact hEmitInitVertOps_noStoreOut

lemma evalHExpr_sub_ne {w R A : ℕ} {Dc : ℕ → ℕ} {wm : ℕ → ℕ} {e₁ e₂ : HExpr} {a b : ℕ}
    (h1 : evalHExpr w R A Dc wm e₁ = some a) (h2 : evalHExpr w R A Dc wm e₂ = some b)
    (ha : a < 2 ^ w) (hb : b < 2 ^ w) (hne : a ≠ b) :
    ∃ v, evalHExpr w R A Dc wm (eSub e₁ e₂) = some v ∧ v ≠ 0 := by
  refine ⟨(a + (2 ^ w - b)) % 2 ^ w, ?_, ?_⟩
  · simp only [evalHExpr, h1, h2, evalMemBinOp, ramWordMask, Nat.mod_eq_of_lt hb]
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · have heq : a + (2 ^ w - b) = (a - b) + 2 ^ w := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega

def allocOpsRowCost (w : ℕ) : ℕ := 132 * w + 1000

lemma evalMemStmt_hAllocOpsRow {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 12 ≤ w)
    {opsP numPos posIdx hp0 nIn nHid maxWc : ℕ} {wm om : ℕ → ℕ} {rem : ℕ}
    (h300 : 300 ≤ opsP) (hPos : posIdx < numPos)
    (hOpsHp : opsP + 4 * numPos ≤ hp0)
    (hHpEnd : hp0 + 7 * maxWc < 2 ^ (w - 1))
    (hwm : ∀ a, wm a < 2 ^ w)
    (_hNP : wm dvCurNumPos = numPos) (hOpsP : wm dvCurOpsPtr = opsP)
    (hQ : wm dvQ = posIdx) (hHp : wm dvHeap = hp0)
    (hTot : wm dvS1Tot = nIn) (hMA : wm dvS1MaxA = nHid) (hMW : wm dvS1MaxWc = maxWc)
    (hrem : allocOpsRowCost w ≤ rem) :
    let row := opsP + 4 * posIdx
    ∃ wm' rem',
      evalMemStmt w R A u Dc hAllocOpsRow wm om rem = some (wm', om, rem') ∧
      rem - allocOpsRowCost w ≤ rem' ∧
      wm' dvS1OpsPtr = hp0 ∧ wm' dvS1OpsLen = 0 ∧
      wm' dvHeap = hp0 + 7 * maxWc ∧
      wm' dvS1Tot = nIn ∧ wm' dvS1MaxA = nHid ∧ wm' dvS1MaxWc = maxWc ∧
      wm' row = nIn ∧ wm' (row + 1) = nHid ∧ wm' (row + 2) = hp0 ∧ wm' (row + 3) = maxWc ∧
      SymOpsMem wm' hp0 (opsP + 4 * numPos) (hp0 + 7 * maxWc) [] ∧
      (∀ x, 32 ≤ x → x ∉ [dvS1OpsPtr, dvS1OpsLen, dvHeap, dvTmpD] →
        (x < row ∨ row + 4 ≤ x) → wm' x = wm x) := by
  intro row
  have hw1 : 1 ≤ w := by omega
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hRow300 : 300 ≤ row := by dsimp only [row]; omega
  have hRowBnd : row + 4 ≤ hp0 := by dsimp only [row]; omega
  have hRowW : row + 3 < 2 ^ w := by omega
  have hMW_half : maxWc < 2 ^ (w - 1) := by omega
  have hQ_half : posIdx < 2 ^ (w - 1) := by omega
  dsimp only [allocOpsRowCost] at hrem ⊢
  obtain ⟨w1, r1, e1, hr1, hw1_lt, hv1, fr1⟩ :=
    ig2_assign R A Dc hw1 h2_12 u dvS1OpsPtr om rem hwm (ig2_eV hHp)
      (by dsimp only [hExprCost]; linarith only [hrem])
  dsimp only [hExprCost] at hr1
  obtain ⟨w2, r2, e2, hr2, hw2_lt, hv2, fr2⟩ :=
    ig2_assign R A Dc hw1 h2_12 u dvS1OpsLen om r1 hw1_lt (ig2_eC (c := 0) (by omega))
      (by dsimp only [hExprCost]; linarith only [hrem, hr1])
  dsimp only [hExprCost] at hr2
  have h2_hp : w2 dvHeap = hp0 :=
    (fr2 dvHeap (by decide) (by decide)).trans ((fr1 dvHeap (by decide) (by decide)).trans hHp)
  have h2_mw : w2 dvS1MaxWc = maxWc :=
    (fr2 dvS1MaxWc (by decide) (by decide)).trans
      ((fr1 dvS1MaxWc (by decide) (by decide)).trans hMW)
  obtain ⟨w3, r3, e3, hr3, hw3_lt, hv3, fr3⟩ :=
    ig2_assign R A Dc hw1 h2_12 u dvHeap om r2 hw2_lt
      (evalHExpr_add (ig2_eV h2_hp)
        (evalHExpr_mul (ig2_eC (c := 7) (by omega)) (ig2_eV h2_mw) (by omega) hMW_half)
        (by omega))
      (by dsimp only [hExprCost]; linarith only [hrem, hr1, hr2])
  dsimp only [hExprCost] at hr3
  have h3_op : w3 dvCurOpsPtr = opsP :=
    (fr3 _ (by decide) (by decide)).trans ((fr2 _ (by decide) (by decide)).trans
      ((fr1 _ (by decide) (by decide)).trans hOpsP))
  have h3_q : w3 dvQ = posIdx :=
    (fr3 _ (by decide) (by decide)).trans ((fr2 _ (by decide) (by decide)).trans
      ((fr1 _ (by decide) (by decide)).trans hQ))
  obtain ⟨w4, r4, e4, hr4, hw4_lt, hv4, fr4⟩ :=
    ig2_assign R A Dc hw1 h2_12 u dvTmpD om r3 hw3_lt
      (evalHExpr_add (ig2_eV h3_op)
        (evalHExpr_mul (ig2_eC (c := 4) (by omega)) (ig2_eV h3_q) (by omega) hQ_half)
        (by dsimp only [row] at hRowW; omega))
      (by dsimp only [hExprCost]; linarith only [hrem, hr1, hr2, hr3])
  dsimp only [hExprCost] at hr4
  have hkeep4 : ∀ x, 32 ≤ x → x ∉ [dvS1OpsPtr, dvS1OpsLen, dvHeap, dvTmpD] → w4 x = wm x :=
    fun x hx hn =>
      (fr4 x hx (fun h => hn (by simp [h]))).trans
        ((fr3 x hx (fun h => hn (by simp [h]))).trans
          ((fr2 x hx (fun h => hn (by simp [h]))).trans
            (fr1 x hx (fun h => hn (by simp [h])))))
  have h4_tot : w4 dvS1Tot = nIn := (hkeep4 _ (by decide) (by decide)).trans hTot
  have h4_ma : w4 dvS1MaxA = nHid := (hkeep4 _ (by decide) (by decide)).trans hMA
  have h4_mw : w4 dvS1MaxWc = maxWc := (hkeep4 _ (by decide) (by decide)).trans hMW
  have h4_op : w4 dvS1OpsPtr = hp0 :=
    (fr4 _ (by decide) (by decide)).trans ((fr3 _ (by decide) (by decide)).trans
      ((fr2 _ (by decide) (by decide)).trans hv1))
  have h4_ol : w4 dvS1OpsLen = 0 :=
    (fr4 _ (by decide) (by decide)).trans ((fr3 _ (by decide) (by decide)).trans hv2)
  have h4_hp : w4 dvHeap = hp0 + 7 * maxWc := (fr4 _ (by decide) (by decide)).trans hv3
  have h4_td : w4 dvTmpD = row := hv4
  obtain ⟨w5, r5, e5, hr5, hw5_lt, hv5, fr5⟩ :=
    ig2_store R A Dc hw1 h2_12 u om r4 hw4_lt (ig2_eV h4_td) (ig2_eV h4_tot)
      (by dsimp only [hExprCost]; linarith only [hrem, hr1, hr2, hr3, hr4])
  dsimp only [hExprCost] at hr5
  have hne0 : ∀ s, s < 300 → s ≠ row := fun s hs => by omega
  have hne : ∀ s j, s < 300 → s ≠ row + j := fun s j hs => by omega
  have h5_td : w5 dvTmpD = row :=
    (fr5 _ (by decide) (hne0 _ (by decide))).trans h4_td
  have h5_ma : w5 dvS1MaxA = nHid :=
    (fr5 _ (by decide) (hne0 _ (by decide))).trans h4_ma
  obtain ⟨w6, r6, e6, hr6, hw6_lt, hv6, fr6⟩ :=
    ig2_store R A Dc hw1 h2_12 u om r5 hw5_lt
      (evalHExpr_add (ig2_eV h5_td) (ig2_eC (c := 1) (by omega)) (by omega)) (ig2_eV h5_ma)
      (by dsimp only [hExprCost]; linarith only [hrem, hr1, hr2, hr3, hr4, hr5])
  dsimp only [hExprCost] at hr6
  have h6_td : w6 dvTmpD = row := (fr6 _ (by decide) (hne _ 1 (by decide))).trans h5_td
  have h6_op : w6 dvS1OpsPtr = hp0 :=
    (fr6 _ (by decide) (hne _ 1 (by decide))).trans
      ((fr5 _ (by decide) (hne0 _ (by decide))).trans h4_op)
  obtain ⟨w7, r7, e7, hr7, hw7_lt, hv7, fr7⟩ :=
    ig2_store R A Dc hw1 h2_12 u om r6 hw6_lt
      (evalHExpr_add (ig2_eV h6_td) (ig2_eC (c := 2) (by omega)) (by omega)) (ig2_eV h6_op)
      (by dsimp only [hExprCost]; linarith only [hrem, hr1, hr2, hr3, hr4, hr5, hr6])
  dsimp only [hExprCost] at hr7
  have h7_td : w7 dvTmpD = row := (fr7 _ (by decide) (hne _ 2 (by decide))).trans h6_td
  have h7_mw : w7 dvS1MaxWc = maxWc :=
    (fr7 _ (by decide) (hne _ 2 (by decide))).trans
      ((fr6 _ (by decide) (hne _ 1 (by decide))).trans
        ((fr5 _ (by decide) (hne0 _ (by decide))).trans h4_mw))
  obtain ⟨w8, r8, e8, hr8, _, hv8, fr8⟩ :=
    ig2_store R A Dc hw1 h2_12 u om r7 hw7_lt
      (evalHExpr_add (ig2_eV h7_td) (ig2_eC (c := 3) (by omega)) hRowW) (ig2_eV h7_mw)
      (by dsimp only [hExprCost]; linarith only [hrem, hr1, hr2, hr3, hr4, hr5, hr6, hr7])
  dsimp only [hExprCost] at hr8
  have hev : evalMemStmt w R A u Dc hAllocOpsRow wm om rem = some (w8, om, r8) :=
    hMemStmt_seq_eq hw1 hwm e1 (hMemStmt_seq_eq hw1 hw1_lt e2 (hMemStmt_seq_eq hw1 hw2_lt e3
      (hMemStmt_seq_eq hw1 hw3_lt e4 (hMemStmt_seq_eq hw1 hw4_lt e5
        (hMemStmt_seq_eq hw1 hw5_lt e6 (hMemStmt_seq_eq hw1 hw6_lt e7 e8))))))
  have hkeep58 : ∀ x, 32 ≤ x → (x < row ∨ row + 4 ≤ x) → w8 x = w4 x := fun x hx hrg =>
    (fr8 x hx (by omega)).trans ((fr7 x hx (by omega)).trans
      ((fr6 x hx (by omega)).trans (fr5 x hx (by omega))))
  have hkv : ∀ x, 32 ≤ x → x < 300 → w8 x = w4 x := fun x hx1 hx2 =>
    hkeep58 x hx1 (Or.inl (lt_of_lt_of_le hx2 hRow300))
  refine ⟨w8, r8, hev,
    Nat.sub_le_iff_le_add.mpr (by linarith only [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8]),
    (hkv _ (by decide) (by decide)).trans h4_op,
    (hkv _ (by decide) (by decide)).trans h4_ol,
    (hkv _ (by decide) (by decide)).trans h4_hp,
    (hkv _ (by decide) (by decide)).trans h4_tot,
    (hkv _ (by decide) (by decide)).trans h4_ma,
    (hkv _ (by decide) (by decide)).trans h4_mw,
    (fr8 row (by omega) (by omega)).trans ((fr7 row (by omega) (by omega)).trans
      ((fr6 row (by omega) (by omega)).trans hv5)),
    (fr8 (row + 1) (by omega) (by omega)).trans ((fr7 (row + 1) (by omega) (by omega)).trans hv6),
    (fr8 (row + 2) (by omega) (by omega)).trans hv7,
    hv8, symOpsMem_nil _ _ _ _,
    fun x hx hn hrg => (hkeep58 x hx hrg).trans (hkeep4 x hx hn)⟩

private lemma ig2_alloc_c {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 12 ≤ w)
    {opsP numPos posIdx hp0 nIn : ℕ} (maxWc : ℕ) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ)
    (h300 : 300 ≤ opsP) (hPos : posIdx < numPos) (hOpsHp : opsP + 4 * numPos ≤ hp0)
    (hHpEnd : hp0 + 7 * maxWc < 2 ^ (w - 1))
    (hwm : ∀ a, wm a < 2 ^ w)
    (hNP : wm dvCurNumPos = numPos) (hOpsP : wm dvCurOpsPtr = opsP)
    (hQ : wm dvQ = posIdx) (hHp : wm dvHeap = hp0) (hTot : wm dvS1Tot = nIn)
    (hrem : 132 * w + 1100 ≤ rem) :
    let row := opsP + 4 * posIdx
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (mSeqList [hAssign dvS1MaxA (eC 0), hAssign dvS1MaxWc (eC maxWc), hAllocOpsRow])
        wm om rem = some (wm', om, rem') ∧
      (∀ (sTail : MemStmt) (wF : ℕ → ℕ) (rF : ℕ),
        evalMemStmt w R A u Dc sTail wm' om rem' = some (wF, om, rF) →
        evalMemStmt w R A u Dc
          (.seq (hAssign dvS1MaxA (eC 0))
            (.seq (hAssign dvS1MaxWc (eC maxWc)) (.seq hAllocOpsRow sTail)))
          wm om rem = some (wF, om, rF)) ∧
      rem ≤ rem' + (132 * w + 1100) ∧
      (∀ a, wm' a < 2 ^ w) ∧
      wm' dvS1OpsPtr = hp0 ∧ wm' dvS1OpsLen = 0 ∧ wm' dvHeap = hp0 + 7 * maxWc ∧
      wm' row = nIn ∧ wm' (row + 1) = 0 ∧ wm' (row + 2) = hp0 ∧ wm' (row + 3) = maxWc ∧
      (∀ x, 32 ≤ x → x ∉ [dvS1MaxA, dvS1MaxWc, dvS1OpsPtr, dvS1OpsLen, dvHeap, dvTmpD] →
        (x < row ∨ row + 4 ≤ x) → wm' x = wm x) := by
  intro row
  have hw1 : 1 ≤ w := by omega
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ']; congr 1; omega
  obtain ⟨w1, r1, e1, hr1, hw1_lt, hv1, fr1⟩ :=
    ig2_assign R A Dc hw1 h2_12 u dvS1MaxA om rem hwm (ig2_eC (c := 0) (by omega))
      (by dsimp only [hExprCost]; linarith only [hrem])
  dsimp only [hExprCost] at hr1
  obtain ⟨w2, r2, e2, hr2, hw2_lt, hv2, fr2⟩ :=
    ig2_assign R A Dc hw1 h2_12 u dvS1MaxWc om r1 hw1_lt (ig2_eC (c := maxWc) (by omega))
      (by dsimp only [hExprCost]; linarith only [hrem, hr1])
      (hl := rfl) (hsp := by simp [HExpr.depth]) (hv := rfl)
  dsimp only [hExprCost] at hr2
  have hk2 : ∀ x, 32 ≤ x → x ∉ [dvS1MaxA, dvS1MaxWc] → w2 x = wm x := fun x hx hn =>
    (fr2 x hx (fun h => hn (by simp [h]))).trans (fr1 x hx (fun h => hn (by simp [h])))
  obtain ⟨w3, r3, e3, hr3, h3_op, h3_ol, h3_hp, _, _, _, h3_r0, h3_r1, h3_r2, h3_r3, _, fr3⟩ :=
    evalMemStmt_hAllocOpsRow (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r2)
      hw h300 hPos hOpsHp hHpEnd hw2_lt
      ((hk2 _ (by decide) (by decide)).trans hNP)
      ((hk2 _ (by decide) (by decide)).trans hOpsP)
      ((hk2 _ (by decide) (by decide)).trans hQ)
      ((hk2 _ (by decide) (by decide)).trans hHp)
      ((hk2 _ (by decide) (by decide)).trans hTot)
      ((fr2 _ (by decide) (by decide)).trans hv1) hv2
      (by dsimp only [allocOpsRowCost]; linarith only [hrem, hr1, hr2])
  have hr3' := Nat.sub_le_iff_le_add.mp hr3
  dsimp only [allocOpsRowCost] at hr3'
  have hw3_lt := (evalMemStmt_props w R A u Dc hw1 r2 _ w2 om w3 om r3 e3 hw2_lt).2
  refine ⟨w3, r3, hMemStmt_seq_eq hw1 hwm e1 (hMemStmt_seq_eq hw1 hw1_lt e2 e3),
    fun _ _ _ eT => hMemStmt_seq_eq hw1 hwm e1 (hMemStmt_seq_eq hw1 hw1_lt e2
      (hMemStmt_seq_eq hw1 hw2_lt e3 eT)),
    by linarith only [hr1, hr2, hr3'], hw3_lt, h3_op, h3_ol, h3_hp,
    h3_r0, h3_r1, h3_r2, h3_r3,
    fun x hx hn hro => (fr3 x hx (ig2_not_mem_sub hn) hro).trans (hk2 x hx (ig2_not_mem_sub hn))⟩

private lemma ig2_alloc1_push1 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 12 ≤ w)
    {opsP numPos posIdx hp0 nIn b0 : ℕ} (t : ℕ) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ)
    (h300 : 300 ≤ opsP) (hPos : posIdx < numPos) (hOpsHp : opsP + 4 * numPos ≤ hp0)
    (hHpEnd : hp0 + 9 < 2 ^ (w - 1)) (hb0_w : b0 < 2 ^ w) (ht_w : t < 2 ^ w)
    (hwm : ∀ a, wm a < 2 ^ w) (hB0 : wm dvB0 = b0)
    (hNP : wm dvCurNumPos = numPos) (hOpsP : wm dvCurOpsPtr = opsP)
    (hQ : wm dvQ = posIdx) (hHp : wm dvHeap = hp0) (hTot : wm dvS1Tot = nIn)
    (hrem : 264 * w + 2950 ≤ rem) :
    let row := opsP + 4 * posIdx
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (mSeqList [hAssign dvS1MaxA (eC 0), hAssign dvS1MaxWc (eC 1), hAllocOpsRow,
          hPushOp1 (eV dvB0) (eC t) (eC 0) (eC 1)]) wm om rem = some (wm', om, rem') ∧
      rem ≤ rem' + (264 * w + 2950) ∧
      wm' dvHeap = hp0 + 9 ∧
      wm' row = nIn ∧ wm' (row + 1) = 0 ∧ wm' (row + 2) = hp0 ∧ wm' (row + 3) = 1 ∧
      SymOpsMem wm' hp0 (opsP + 4 * numPos) (hp0 + 9) [.repeatBlock b0 false t [(0, 1)]] ∧
      (∀ x, 32 ≤ x →
        x ∉ [dvS1MaxA, dvS1MaxWc, dvS1OpsPtr, dvS1OpsLen, dvHeap, dvTmpD,
          dvTmp7, dvTmp8, dvAcc2] →
        (x < row ∨ row + 4 ≤ x) → (x < hp0 ∨ hp0 + 9 ≤ x) → wm' x = wm x) := by
  intro row
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hRow300 : 300 ≤ row := by dsimp only [row]; omega
  have hRowHp : row + 4 ≤ hp0 := by dsimp only [row]; omega
  obtain ⟨w1, r1, _, hwrap, hr1, hw1_lt, h1_op, h1_ol, h1_hp, h1_r0, h1_r1, h1_r2, h1_r3, fr1⟩ :=
    ig2_alloc_c (R := R) (A := A) (u := u) (Dc := Dc) hw 1 om rem h300 hPos hOpsHp (by omega)
      hwm hNP hOpsP hQ hHp hTot (by linarith only [hrem])
  have h1_b0 : w1 dvB0 = b0 :=
    (fr1 _ (by decide) (by decide) (Or.inl (lt_of_lt_of_le (by decide) hRow300))).trans hB0
  obtain ⟨w2, r2, e2, hr2, _, h2_hp, h2_sym, fr2⟩ :=
    evalMemStmt_hPushOp1_symOp (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r1)
      (hpLo := hp0 + 7) (preOps := [])
      (cE := eV dvB0) (tE := eC t) (o0E := eC 0) (s0E := eC 1)
      (by omega) (by omega) (by simp) le_rfl (by omega)
      (by simp only [List.length_nil]; omega)
      hw1_lt h1_op h1_ol (by simpa using h1_hp) (symOpsMem_nil _ _ _ _)
      (by decide) (by simp [HExpr.depth]) (by decide) (by decide)
      (ig2_varsIn h2_12) trivial trivial trivial
      (fun _ hm' => ig2_push_var (by omega) (by omega) h1_b0 hm')
      (fun _ _ => ⟨trivial, ig2_eC ht_w⟩)
      (fun _ _ => ⟨trivial, ig2_eC (by omega)⟩)
      (fun _ _ => ⟨trivial, ig2_eC (by omega)⟩)
      hb0_w ht_w
      (by dsimp only [pushOpHdrCost, hExprCost]; linarith only [hrem, hr1])
  have hr2' := Nat.sub_le_iff_le_add.mp hr2
  dsimp only [pushOpHdrCost, hExprCost] at hr2'
  have hkr : ∀ j < 4, w2 (row + j) = w1 (row + j) := fun j hj =>
    fr2 (row + j) (by omega) (ig2_not_mem ig2_push_clob_lt300 (by omega))
      (Or.inl (by omega)) (Or.inl (by omega))
  refine ⟨w2, r2, hwrap _ w2 r2 e2, by linarith only [hr1, hr2'],
    by omega, (hkr 0 (by omega)).trans h1_r0, (hkr 1 (by omega)).trans h1_r1,
    (hkr 2 (by omega)).trans h1_r2, (hkr 3 (by omega)).trans h1_r3,
    by simpa [List.nil_append, Nat.add_assoc] using symOpsMem_mono (by omega) le_rfl h2_sym,
    fun x hx hn hro hhp =>
      (fr2 x hx (ig2_not_mem_sub hn) (by simp only [List.length_nil]; omega) (by omega)).trans
        (fr1 x hx (ig2_not_mem_sub hn) hro)⟩

private lemma ig2_alloc1_assign_push1 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 12 ≤ w)
    {opsP numPos posIdx hp0 nIn b0 tVal : ℕ} {bitE : HExpr}
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ)
    (h300 : 300 ≤ opsP) (hPos : posIdx < numPos) (hOpsHp : opsP + 4 * numPos ≤ hp0)
    (hHpEnd : hp0 + 9 < 2 ^ (w - 1)) (hb0_w : b0 < 2 ^ w) (ht_w : tVal < 2 ^ w)
    (hwm : ∀ a, wm a < 2 ^ w) (hB0 : wm dvB0 = b0)
    (hNP : wm dvCurNumPos = numPos) (hOpsP : wm dvCurOpsPtr = opsP)
    (hQ : wm dvQ = posIdx) (hHp : wm dvHeap = hp0) (hTot : wm dvS1Tot = nIn)
    (hbit : ∀ wm1,
      (∀ x, 32 ≤ x → x ∉ [dvS1MaxA, dvS1MaxWc, dvS1OpsPtr, dvS1OpsLen, dvHeap, dvTmpD] →
        x < 300 → wm1 x = wm x) →
      evalHExpr w R A Dc wm1 bitE = some tVal)
    (hrem : 264 * w + 3000 + hExprCost w bitE ≤ rem)
    (hl : ig2NoLoadB bitE = true := by decide)
    (hsp : bitE.depth ≤ 32 := by decide)
    (hv : ig2VarsInB 32 4096 bitE = true := by decide) :
    let row := opsP + 4 * posIdx
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (mSeqList [hAssign dvS1MaxA (eC 0), hAssign dvS1MaxWc (eC 1), hAllocOpsRow,
          hAssign dvTmp2 bitE, hPushOp1 (eV dvB0) (eV dvTmp2) (eC 0) (eC 1)])
        wm om rem = some (wm', om, rem') ∧
      rem ≤ rem' + (264 * w + 3000 + hExprCost w bitE) ∧
      wm' dvHeap = hp0 + 9 ∧
      wm' row = nIn ∧ wm' (row + 1) = 0 ∧ wm' (row + 2) = hp0 ∧ wm' (row + 3) = 1 ∧
      SymOpsMem wm' hp0 (opsP + 4 * numPos) (hp0 + 9) [.repeatBlock b0 false tVal [(0, 1)]] ∧
      (∀ x, 32 ≤ x →
        x ∉ [dvS1MaxA, dvS1MaxWc, dvS1OpsPtr, dvS1OpsLen, dvHeap, dvTmpD,
          dvTmp2, dvTmp7, dvTmp8, dvAcc2] →
        (x < row ∨ row + 4 ≤ x) → (x < hp0 ∨ hp0 + 9 ≤ x) → wm' x = wm x) := by
  intro row
  have hw1 : 1 ≤ w := by omega
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hRow300 : 300 ≤ row := by dsimp only [row]; omega
  have hRowHp : row + 4 ≤ hp0 := by dsimp only [row]; omega
  obtain ⟨w1, r1, _, hwrap, hr1, hw1_lt, h1_op, h1_ol, h1_hp, h1_r0, h1_r1, h1_r2, h1_r3, fr1⟩ :=
    ig2_alloc_c (R := R) (A := A) (u := u) (Dc := Dc) hw 1 om rem h300 hPos hOpsHp (by omega)
      hwm hNP hOpsP hQ hHp hTot (by linarith only [hrem])
  have hev_b := hbit w1 fun x hx hn hlt => fr1 x hx hn (Or.inl (lt_of_lt_of_le hlt hRow300))
  obtain ⟨w2, r2, e2, hr2, hw2_lt, hv2, fr2⟩ :=
    ig2_assign R A Dc hw1 h2_12 u dvTmp2 om r1 hw1_lt hev_b (by linarith only [hrem, hr1]) hl hsp hv
  have h2_b0 : w2 dvB0 = b0 :=
    (fr2 _ (by decide) (by decide)).trans
      ((fr1 _ (by decide) (by decide) (Or.inl (lt_of_lt_of_le (by decide) hRow300))).trans hB0)
  have h2_op : w2 dvS1OpsPtr = hp0 := (fr2 _ (by decide) (by decide)).trans h1_op
  have h2_ol : w2 dvS1OpsLen = 0 := (fr2 _ (by decide) (by decide)).trans h1_ol
  have h2_hp : w2 dvHeap = hp0 + 7 := by
    simpa using (fr2 dvHeap (by decide) (by decide)).trans h1_hp
  obtain ⟨w3, r3, e3, hr3, _, h3_hp, h3_sym, fr3⟩ :=
    evalMemStmt_hPushOp1_symOp (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r2)
      (hpLo := hp0 + 7) (preOps := [])
      (cE := eV dvB0) (tE := eV dvTmp2) (o0E := eC 0) (s0E := eC 1)
      (by omega) (by omega) (by simp) le_rfl (by omega)
      (by simp only [List.length_nil]; omega)
      hw2_lt h2_op h2_ol h2_hp (symOpsMem_nil _ _ _ _)
      (by decide) (by decide) (by decide) (by decide)
      (ig2_varsIn h2_12) (ig2_varsIn h2_12) trivial trivial
      (fun _ hm' => ig2_push_var (by omega) (by omega) h2_b0 hm')
      (fun _ hm' => ig2_push_var (by omega) (by omega) hv2 hm')
      (fun _ _ => ⟨trivial, ig2_eC (by omega)⟩)
      (fun _ _ => ⟨trivial, ig2_eC (by omega)⟩)
      hb0_w ht_w
      (by dsimp only [pushOpHdrCost, hExprCost]; linarith only [hrem, hr1, hr2])
  have hr3' := Nat.sub_le_iff_le_add.mp hr3
  dsimp only [pushOpHdrCost, hExprCost] at hr3'
  have hkr : ∀ j < 4, w3 (row + j) = w1 (row + j) := fun j hj =>
    (fr3 (row + j) (by omega) (ig2_not_mem ig2_push_clob_lt300 (by omega))
      (Or.inl (by omega)) (Or.inl (by omega))).trans
      (fr2 (row + j) (by omega) (ne_of_gt (lt_of_lt_of_le (b := 300) (by decide) (by omega))))
  refine ⟨w3, r3, hwrap _ w3 r3 (hMemStmt_seq_eq hw1 hw1_lt e2 e3),
    by linarith only [hr1, hr2, hr3'],
    by omega, (hkr 0 (by omega)).trans h1_r0, (hkr 1 (by omega)).trans h1_r1,
    (hkr 2 (by omega)).trans h1_r2, (hkr 3 (by omega)).trans h1_r3,
    by simpa [List.nil_append, Nat.add_assoc] using symOpsMem_mono (by omega) le_rfl h3_sym,
    fun x hx hn hro hhp =>
      (fr3 x hx (ig2_not_mem_sub hn) (by simp only [List.length_nil]; omega) (by omega)).trans
        ((fr2 x hx (fun h => hn (by simp [h]))).trans (fr1 x hx (ig2_not_mem_sub hn) hro))⟩

lemma baseArc64OutNum_val_eq_of_val_eq {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) (a : BaseArc64 eBeta eHigh eu w A L hL hfit C)
    {v₁ v₂ : CircuitSite n C.numGates × Fin 2}
    (h1 : baseArc64Src (eBeta := eBeta) (eHigh := eHigh) (hL := hL) (hfit := hfit) (C := C) a =
      v₁) (h2 : v₁ = v₂) :
    (baseArc64OutNum (eBeta := eBeta) (eHigh := eHigh) hL hfit C v₁ ⟨a, h1⟩).val =
      (baseArc64OutNum (eBeta := eBeta) (eHigh := eHigh) hL hfit C v₂ ⟨a, h1.trans h2⟩).val := by
  subst h2; rfl

lemma baseArc64OutNum_idx {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) (v : CircuitSite n C.numGates × Fin 2)
    (a : BaseArc64 eBeta eHigh eu w A L hL hfit C)
    (ha : baseArc64Src (eBeta := eBeta) (eHigh := eHigh) (hL := hL) (hfit := hfit) (C := C) a =
      v) :
    (baseArc64OutNum (eBeta := eBeta) (eHigh := eHigh) hL hfit C v ⟨a, ha⟩).val =
      (baseArc64OutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C v).idxOf ⟨a, ha⟩ := by
  set l := baseArc64OutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C v
  set k := baseArc64OutNum (eBeta := eBeta) (eHigh := eHigh) hL hfit C v ⟨a, ha⟩
  have hlt : k.val < l.length := by
    dsimp only [l]; rw [baseArc64OutList_length]; exact k.isLt
  have hget : l[k.val]'hlt = ⟨a, ha⟩ :=
    (baseArc64OutNum (eBeta := eBeta) (eHigh := eHigh) hL hfit C v).symm_apply_apply ⟨a, ha⟩
  exact ((baseArc64OutList_nodup (eBeta := eBeta) (eHigh := eHigh) hL hfit C v).idxOf_getElem
    k.val hlt).symm.trans (congrArg (fun x => l.idxOf x) hget)

lemma baseArc64OutNum_real {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) (site : CircuitSite n C.numGates)
    (e : BaseCircuitArc n C.numGates eu w L C)
    (he : baseArcSrc hL hfit C e = site) :
    (baseArc64OutNum (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 0)
      ⟨.real e, Prod.ext he rfl⟩).val =
      (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).idxOf ⟨e, he⟩ := by
  set outL := baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site
  have hmem : ⟨e, he⟩ ∈ outL := baseArcOutList_mem hL hfit C site ⟨e, he⟩
  set idx := outL.idxOf ⟨e, he⟩
  have hidx_lt : idx < outL.length := List.idxOf_lt_length_iff.mpr hmem
  have hget : outL[idx]'hidx_lt = ⟨e, he⟩ := List.getElem_idxOf hidx_lt
  have hidx_lt' : idx <
      (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).length := hidx_lt
  have hdeg := baseArcSiteDeg_le_three (eBeta := eBeta) (eHigh := eHigh) hL hfit C site
  rw [← baseArcOutIn_length_add (eBeta := eBeta) (eHigh := eHigh) hL hfit C site] at hdeg
  have hlen0 : idx <
      (baseArc64OutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 0)).length := by
    rw [baseArc64OutList_length]; omega
  have hg0 : (baseArc64OutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 0))[idx]'hlen0 =
      ⟨.real e, Prod.ext he rfl⟩ := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hlen0]
    dsimp only [baseArc64OutList]
    rw [List.getElem?_append_left (by simp only [List.length_append, List.length_map]; omega),
      List.getElem?_append_left (by simp only [List.length_map]; exact hidx_lt),
      List.getElem?_map, List.getElem?_eq_getElem hidx_lt, hget]
    rfl
  exact (baseArc64OutNum_idx (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 0)
    (.real e) (Prod.ext he rfl)).trans
    ((congrArg (fun x =>
      (baseArc64OutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 0)).idxOf x)
      hg0).symm.trans ((baseArc64OutList_nodup (eBeta := eBeta) (eHigh := eHigh)
        hL hfit C (site, 0)).idxOf_getElem idx hlen0))

def edgeBaseArc {n numGates eHigh eu w L : ℕ} {C : ModelTransfer.B2Circuit n} :
    PairedCircuitEdge n numGates eHigh eu w L C → BaseCircuitArc n numGates eu w L C
  | .src _ k => .src k
  | .chain _ c => .chain c
  | .tap _ c => .tap c
  | .localTrace _ j d b => .localTrace j d b
  | .commTrace _ j m d b => .commTrace j m d b

private def ig2_edgeHigh {n numGates eHigh eu w L : ℕ} {C : ModelTransfer.B2Circuit n} :
    PairedCircuitEdge n numGates eHigh eu w L C → Fin (2 ^ eHigh)
  | .src vh _ => vh
  | .chain vh _ => vh
  | .tap vh _ => vh
  | .localTrace vh _ _ _ => vh
  | .commTrace vh _ _ _ _ => vh

lemma pullSlotOffsets_outOff_edge {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) (site : CircuitSite n C.numGates) (g : Fin eHigh → ZMod 2)
    (ed : PairedCircuitEdge n C.numGates eHigh eu w L C)
    (hsrc : (pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).arcSrc
      (realArcOfEdge eBeta eHigh eu w A L hL hfit C ed) = ((site, 0), g)) :
    let e0 := edgeBaseArc ed
    let he : baseArcSrc hL hfit C e0 = site := by
      have hs : (pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).arcSrc
          (realArcOfEdge eBeta eHigh eu w A L hL hfit C ed) =
          (((pairedCircuitEdgeSrc hL hfit C ed).2, 0),
            (finVecEquiv eHigh).symm (pairedCircuitEdgeSrc hL hfit C ed).1) :=
        realArcOfEdge_arcSrc eBeta eHigh eu w A L hL hfit C ed
      rw [hsrc] at hs
      have hfst : (pairedCircuitEdgeSrc hL hfit C ed).2 = site :=
        congrArg (fun p => p.1.1) hs.symm
      cases ed <;> exact hfst
    (pullSlotOffsets eBeta eHigh eu w A L hL hfit C ((site, 0), g)).outOff
        ((realArcOfEdge eBeta eHigh eu w A L hL hfit C ed).1.2) =
      (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).idxOf ⟨e0, he⟩ *
        2 ^ eBeta := by
  intro e0 he
  let G0 := pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C
  let G0w := pairedInitGraphWith eBeta eHigh eu w A L hL hfit C
  let b0w := pairedInitWidthsWith eBeta eHigh eu w A L hL hfit C
  let φ := pairedInitToFlatArc eBeta eHigh eu w A L hL hfit C
  let eW := pairedInitArcEquiv eBeta eHigh eu w A L hL hfit C
  let pos : G0.Pos := ((site, 0), g)
  let f := realArcOfEdge eBeta eHigh eu w A L hL hfit C ed
  have hf : f = pairedArcEquiv eBeta eHigh eu w A L hL hfit C
      (.real e0, (finVecEquiv eHigh).symm (ig2_edgeHigh ed)) := by
    cases ed <;> rfl
  have hInv : φ.symm (G0.outArc pos f.1.2) =
      eW (.real e0, (finVecEquiv eHigh).symm (ig2_edgeHigh ed)) := by
    have hsrc' : G0.arcSrc f = pos := hsrc
    rw [G0.outArc_eq_of_arcSrc hsrc', hf]
    change eW ((pairedArcEquiv eBeta eHigh eu w A L hL hfit C).symm _) = _
    rw [Equiv.symm_apply_apply]
  have hσ_val : ((pairedInitOutSlotPerm eBeta eHigh eu w A L hL hfit C pos).symm f.1.2).val =
      (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).idxOf ⟨e0, he⟩ := by
    change (φ.symm (G0.outArc pos f.1.2)).1.2.val = _
    rw [hInv]
    change (baseArc64OutNum (eBeta := eBeta) (eHigh := eHigh) hL hfit C
      (baseArc64Src (eBeta := eBeta) (eHigh := eHigh) (hL := hL) (hfit := hfit) (C := C)
        (.real e0)) ⟨.real e0, rfl⟩).val = _
    have hs64 : baseArc64Src (eBeta := eBeta) (eHigh := eHigh) (hL := hL) (hfit := hfit)
        (C := C) (.real e0) = (site, 0) := by
      change (baseArcSrc hL hfit C e0, (0 : Fin 2)) = (site, 0); rw [he]
    exact (baseArc64OutNum_val_eq_of_val_eq (eBeta := eBeta) (eHigh := eHigh) hL hfit C
      (.real e0) rfl hs64).trans
      (baseArc64OutNum_real (eBeta := eBeta) (eHigh := eHigh) hL hfit C site e0 he)
  have hlt : ((pairedInitOutSlotPerm eBeta eHigh eu w A L hL hfit C pos).symm f.1.2).val <
      (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).length := by
    rw [hσ_val]
    exact List.idxOf_lt_length_iff.mpr (baseArcOutList_mem hL hfit C site ⟨e0, he⟩)
  change (laneCanonSlots G0w b0w).outOff ((site, 0), g)
    ((pairedInitOutSlotPerm eBeta eHigh eu w A L hL hfit C pos).symm f.1.2) = _
  rw [laneCanonSlots_outOff_real hL hfit C site g _ hlt, hσ_val]

lemma pullSlotOffsets_inOff_edge {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) (site : CircuitSite n C.numGates) (g : Fin eHigh → ZMod 2)
    (ed : PairedCircuitEdge n C.numGates eHigh eu w L C)
    (hdst : (pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).arcDst
      (realArcOfEdge eBeta eHigh eu w A L hL hfit C ed) = ((site, 0), g)) :
    let e0 := edgeBaseArc ed
    let he : baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C e0 = site := by
      have hd : (pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).arcDst
          (realArcOfEdge eBeta eHigh eu w A L hL hfit C ed) =
          (((pairedCircuitEdgeDst (eBeta := eBeta) hL hfit C ed).2, 0),
            (finVecEquiv eHigh).symm (pairedCircuitEdgeDst (eBeta := eBeta) hL hfit C ed).1) :=
        realArcOfEdge_arcDst eBeta eHigh eu w A L hL hfit C ed
      rw [hdst] at hd
      have hfst : (pairedCircuitEdgeDst (eBeta := eBeta) hL hfit C ed).2 = site :=
        congrArg (fun p => p.1.1) hd.symm
      cases ed <;> exact hfst
    (pullSlotOffsets eBeta eHigh eu w A L hL hfit C ((site, 0), g)).inOff
        ((pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).inSlot
          (realArcOfEdge eBeta eHigh eu w A L hL hfit C ed).1) =
      ((baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).length +
        (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).idxOf ⟨e0, he⟩) *
        2 ^ eBeta := by
  intro e0 he
  let G0 := pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C
  let G0w := pairedInitGraphWith eBeta eHigh eu w A L hL hfit C
  let b0w := pairedInitWidthsWith eBeta eHigh eu w A L hL hfit C
  let φ := pairedInitToFlatArc eBeta eHigh eu w A L hL hfit C
  let eW := pairedInitArcEquiv eBeta eHigh eu w A L hL hfit C
  let pos : G0.Pos := ((site, 0), g)
  let f := realArcOfEdge eBeta eHigh eu w A L hL hfit C ed
  have hf : f = pairedArcEquiv eBeta eHigh eu w A L hL hfit C
      (.real e0, (finVecEquiv eHigh).symm (ig2_edgeHigh ed)) := by
    cases ed <;> rfl
  have hInv : φ.symm (G0.inArc pos (G0.inSlot f.1)) =
      eW (.real e0, (finVecEquiv eHigh).symm (ig2_edgeHigh ed)) := by
    have hdst' : G0.arcDst f = pos := hdst
    rw [G0.inArc_eq_of_arcDst hdst', hf]
    change eW ((pairedArcEquiv eBeta eHigh eu w A L hL hfit C).symm _) = _
    rw [Equiv.symm_apply_apply]
  have hin_eq : G0w.inSlot (eW (.real e0, (finVecEquiv eHigh).symm (ig2_edgeHigh ed))).1 =
      baseArc64InNum (eBeta := eBeta) (eHigh := eHigh) hL hfit C
        (baseArc64Dst (eBeta := eBeta) (eHigh := eHigh) (hL := hL) (hfit := hfit) (C := C)
          (.real e0)) ⟨.real e0, rfl⟩ := by
    let eS := arcSlotEquiv
      (baseArc64Src (eBeta := eBeta) (eHigh := eHigh) (hL := hL) (hfit := hfit) (C := C))
      (baseArc64OutNum (eBeta := eBeta) (eHigh := eHigh) hL hfit C)
    let eD := arcSlotEquiv
      (baseArc64Dst (eBeta := eBeta) (eHigh := eHigh) (hL := hL) (hfit := hfit) (C := C))
      (baseArc64InNum (eBeta := eBeta) (eHigh := eHigh) hL hfit C)
    exact congrArg (fun a => (eD a).2) (eS.symm_apply_apply (.real e0))
  have hσ_val : ((pairedInitInSlotPerm eBeta eHigh eu w A L hL hfit C pos).symm
      (G0.inSlot f.1)).val =
      (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).idxOf ⟨e0, he⟩ := by
    change (G0w.inSlot (φ.symm (G0.inArc pos (G0.inSlot f.1))).1).val = _
    rw [hInv, hin_eq]
    have hd64 : baseArc64Dst (eBeta := eBeta) (eHigh := eHigh) (hL := hL) (hfit := hfit)
        (C := C) (.real e0) = (site, 0) := by
      change (baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C e0, (0 : Fin 2)) = (site, 0)
      rw [he]
    exact (baseArc64InNum_val_eq_of_val_eq (eBeta := eBeta) (eHigh := eHigh) hL hfit C
      rfl rfl hd64).trans
      (baseArc64InNum_real (eBeta := eBeta) (eHigh := eHigh) hL hfit C site e0 he).1
  have hlt : ((pairedInitInSlotPerm eBeta eHigh eu w A L hL hfit C pos).symm
      (G0.inSlot f.1)).val <
      (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).length := by
    rw [hσ_val]
    exact List.idxOf_lt_length_iff.mpr (baseArcInList_mem hL hfit C site ⟨e0, he⟩)
  change (laneCanonSlots G0w b0w).inOff ((site, 0), g)
    ((pairedInitInSlotPerm eBeta eHigh eu w A L hL hfit C pos).symm (G0.inSlot f.1)) = _
  rw [laneCanonSlots_inOff_real hL hfit C site g _ hlt, hσ_val]

private lemma ig2_inPin_sOff {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) (k : Fin n)
    (hwu : wireUses C ⟨k.val, by omega⟩ ≠ []) (gFin : Fin (2 ^ eHigh)) :
    (pullSlotOffsets eBeta eHigh eu w A L hL hfit C
      ((.inPin k, 0), (finVecEquiv eHigh).symm gFin)).outOff
      ((realArcOfEdge eBeta eHigh eu w A L hL hfit C
        (.src gFin ⟨⟨k.val, by omega⟩, hwu⟩)).1.2) = 0 := by
  have hsrc : (pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).arcSrc
      (realArcOfEdge eBeta eHigh eu w A L hL hfit C
        (.src gFin ⟨⟨k.val, by omega⟩, hwu⟩)) =
      ((.inPin k, 0), (finVecEquiv eHigh).symm gFin) := by
    rw [realArcOfEdge_arcSrc]; simp [pairedCircuitEdgeSrc, wireSourceSite]; rfl
  rw [pullSlotOffsets_outOff_edge hL hfit C (.inPin k) _ _ hsrc]
  have h := inPin_lists_of_traceSlot (eBeta := eBeta) (eHigh := eHigh) hL hfit C k
  have hhead : ∃ tl, baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.inPin k) =
      ⟨.src ⟨⟨k.val, by omega⟩, hwu⟩, by simp [baseArcSrc, wireSourceSite]⟩ :: tl := by
    cases hts : traceBitSlotInfo w A (2 ^ eu) L k.val with
    | none =>
      dsimp only at h; rw [hts] at h; have ho := h.1; rw [dif_pos hwu] at ho; exact ⟨[], ho⟩
    | some sl =>
      cases sl with
      | local0 _ _ _ =>
        dsimp only at h; rw [hts] at h; rcases h with ⟨_, ho, _⟩
        rw [dif_pos hwu] at ho; exact ⟨_, ho⟩
      | local1 _ _ _ =>
        dsimp only at h; rw [hts] at h; rcases h with ⟨_, ho, _⟩
        rw [dif_pos hwu] at ho; exact ⟨[], ho⟩
      | commSend _ _ _ _ =>
        dsimp only at h; rw [hts] at h; rcases h with ⟨_, ho, _⟩
        rw [dif_pos hwu] at ho; exact ⟨_, ho⟩
      | commRecv _ _ _ _ =>
        dsimp only at h; rw [hts] at h; rcases h with ⟨_, ho, _⟩
        rw [dif_pos hwu] at ho; exact ⟨[], ho⟩
  rcases hhead with ⟨tl, htl⟩
  dsimp only [edgeBaseArc]
  rw [htl, List.idxOf_cons_self, Nat.zero_mul]

private lemma ig2_prog_eq_of_lane {M w eBeta eHigh eu A L : ℕ} {hL : 1 ≤ L}
    {hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ M / 2}
    {C : ModelTransfer.B2Circuit (M / 2)} {DcFin : Fin (2 ^ (eBeta + eHigh) * A) → ℕ}
    (site : CircuitSite (M / 2) C.numGates) (gFin : Fin (2 ^ eHigh))
    {nh : ℕ} {ops : List SymOp}
    (h : pairedInitProgAt M w eBeta eHigh eu A L hL hfit C DcFin
        ((site, 0), (finVecEquiv eHigh).symm gFin)
        (pullSlotOffsets eBeta eHigh eu w A L hL hfit C
          ((site, 0), (finVecEquiv eHigh).symm gFin)) =
      ⟨(pullSlotOffsets eBeta eHigh eu w A L hL hfit C
          ((site, 0), (finVecEquiv eHigh).symm gFin)).nIn, nh, initLib, [], ops⟩) :
    let pos : (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).Pos :=
      ((site, 0), (finVecEquiv eHigh).symm gFin)
    pairedInitProgAt M w eBeta eHigh eu A L hL hfit C DcFin pos
      (pullSlotOffsets eBeta eHigh eu w A L hL hfit C pos) =
    ⟨(pullSlotOffsets eBeta eHigh eu w A L hL hfit C pos).nIn, nh, initLib, [], ops⟩ := h

private lemma ig2_fx_cost_se (w : ℕ) :
    132 * w + 824 + (264 * w + 2574) ≤ 1000 * w + 5000 := by omega

private lemma ig2_fx_cost_s (w : ℕ) : 132 * w + 824 ≤ 1000 * w + 5000 := by omega

private def ig2_sAlloc0 : MemStmt :=
  mSeqList [
    hAssign dvS1MaxA (eC 0),
    hAssign dvS1MaxWc (eC 0),
    hAllocOpsRow
  ]

private def ig2_sAlloc1P1 (t : ℕ) : MemStmt :=
  mSeqList [
    hAssign dvS1MaxA (eC 0),
    hAssign dvS1MaxWc (eC 1),
    hAllocOpsRow,
    hPushOp1 (eV dvB0) (eC t) (eC 0) (eC 1)
  ]

private def ig2_sFxEmit : MemStmt :=
  mSeqList [
    hAssign dvS1MaxA (eC 0),
    hAssign dvS1MaxWc (eV dvB0),
    hAllocOpsRow,
    hForRange dvE dvEBnd (eC 0) (eV dvB0) (mSeqList [
      hAssign dvTmp2 (eAnd (eShr (eDescr (eAdd (eAdd (eMul (eV dvR) (eV dvP0))
        (eMul (eV dvB0) (eV dvScore0))) (eV dvE))) (eV dvScore1)) (eC 1)),
      hPushOp1 (eC 1) (eV dvTmp2) (eV dvE) (eC 1)
    ])
  ]

private def ig2_sFxDescr : MemStmt :=
  mSeqList [
    hAssign dvP0 (eDiv (eSub (eV dvI) (eMul (eC 4) (eV dvW))) (eV dvW)),
    hAssign dvScore1 (eSub (eSub (eV dvW) (eC 1))
      (eMod (eSub (eV dvI) (eMul (eC 4) (eV dvW))) (eV dvW))),
    hAssign dvP1 (eC 1),
    hForRange dvE dvEBnd (eC 0) (eV dvB0) (mSeqList [
      hAssign dvTmp2 (eAnd (eShr (eDescr (eAdd (eAdd (eMul (eV dvR) (eV dvP0))
        (eMul (eV dvB0) (eV dvScore0))) (eV dvE))) (eV dvScore1)) (eC 1)),
      hIfZero (eV dvTmp2) .nop (hAssign dvP1 (eC 0))
    ]),
    hIfZero (eV dvP1) ig2_sFxEmit (ig2_sAlloc1P1 0)
  ]

private def ig2_sFxGe4w : MemStmt :=
  hIfZero (eUlt (eV dvI) (eMul (eAdd (eC 4) (eV dvA)) (eV dvW)))
    (ig2_sAlloc1P1 0) ig2_sFxDescr

private def ig2_sFxW3Hi : MemStmt :=
  mSeqList [
    hAssign dvS1MaxA (eC 0),
    hAssign dvS1MaxWc (eC 1),
    hAllocOpsRow,
    hAssign dvTmp2 (eAnd (eShr (eV dvScore0) (eSub (eV dvTmp3) (eV dvEBeta))) (eC 1)),
    hPushOp1 (eV dvB0) (eV dvTmp2) (eC 0) (eC 1)
  ]

private def ig2_sFxW3Lo : MemStmt :=
  mSeqList [
    hAssign dvS1MaxA (eC 0),
    hAssign dvS1MaxWc (eMul (eC 2) (eShl (eC 1)
      (eSub (eSub (eV dvEBeta) (eC 1)) (eV dvTmp3)))),
    hAllocOpsRow,
    hAssign dvTmpA (eC 0),
    hAssign dvTmpB (eV dvTmp3),
    hEmitBitTestOps
  ]

private def ig2_sFxW3 : MemStmt :=
  hIfZero (eUlt (eV dvTmp3) (eV dvEBeta)) ig2_sFxW3Hi ig2_sFxW3Lo

private def ig2_sFxW012 : MemStmt :=
  mSeqList [
    hIfZero (eV dvTmp2) (hAssign dvTmp2 (eV dvR))
      (hIfZero (eSub (eV dvTmp2) (eC 1)) (hAssign dvTmp2 (eV dvA))
        (hAssign dvTmp2 (eV dvU))),
    hAssign dvS1MaxA (eC 0),
    hAssign dvS1MaxWc (eC 1),
    hAllocOpsRow,
    hAssign dvTmp2 (eAnd (eShr (eV dvTmp2) (eV dvTmp3)) (eC 1)),
    hPushOp1 (eV dvB0) (eV dvTmp2) (eC 0) (eC 1)
  ]

private def ig2_sFxLt4w : MemStmt :=
  mSeqList [
    hAssign dvTmp2 (eDiv (eV dvI) (eV dvW)),
    hAssign dvTmp3 (eSub (eSub (eV dvW) (eC 1)) (eMod (eV dvI) (eV dvW))),
    hIfZero (eSub (eV dvTmp2) (eC 3)) ig2_sFxW3 ig2_sFxW012
  ]

private def ig2_sIpP2 : MemStmt :=
  mSeqList [
    hAssign dvS1MaxA (eC 0),
    hAssign dvS1MaxWc (eC 1),
    hAllocOpsRow,
    hPushOp2 (eV dvB0) (eC 2) (eC 0) (eC 1)
      (eMul (eLoad (eAdd (eV dvTermSPtr) (eV dvI))) (eV dvB0)) (eC 1)
  ]

private def ig2_sIpP4 : MemStmt :=
  mSeqList [
    hAssign dvS1MaxA (eMul (eV dvEBeta) (eV dvB0)),
    hIfZero (eV dvEBeta) (hAssign dvS1MaxWc (eC 1))
      (hAssign dvS1MaxWc (eAdd (eMul (eC 2) (eV dvEBeta)) (eC 1))),
    hAllocOpsRow,
    hAssign dvTmpA (eC 0),
    hAssign dvTmpB (eMul (eLoad (eAdd (eV dvTermSPtr) (eV dvI))) (eV dvB0)),
    hAssign dvTmpC (eV dvS1Tot),
    hAssign dvTmpD (eV dvP2),
    hEmitXorEqOps
  ]

private def ig2_sIpP24 : MemStmt :=
  hIfZero (eSub (eV dvP3) (eC 2)) ig2_sIpP2 ig2_sIpP4

private def ig2_sIpEven : MemStmt :=
  hIfZero (eV dvP3) hEmitInitInPinFixed ig2_sIpP24

private def ig2_sIpOdd : MemStmt :=
  mSeqList [
    hAssign dvS1MaxA (eC 0),
    hAssign dvS1MaxWc (eC 1),
    hAllocOpsRow,
    hPushOp2 (eV dvB0) (eC 2) (eC 0) (eC 1) (eV dvB0) (eC 1)
  ]

private def ig2_sIpUsed : MemStmt :=
  mSeqList [
    hAssign dvTmp1 (eV dvI),
    hDecodeTracePin,
    hIfZero (eMod (eV dvP3) (eC 2)) ig2_sIpEven ig2_sIpOdd
  ]

private def ig2_sGateUsed : MemStmt :=
  mSeqList [
    hAssign dvS1MaxA (eC 0),
    hAssign dvS1MaxWc (eC 1),
    hAllocOpsRow,
    hAssign dvTmp3 (eAdd (eV dvCircDc0) (eAdd (eC 3) (eMul (eC 6) (eSub (eV dvI) (eV dvN))))),
    hAssign dvTmp2 (eAdd (eAdd (eAdd (eC 3) (eDescr (eAdd (eV dvTmp3) (eC 2))))
        (eMul (eC 2) (eDescr (eAdd (eV dvTmp3) (eC 3)))))
      (eAdd (eMul (eC 4) (eDescr (eAdd (eV dvTmp3) (eC 4))))
        (eMul (eC 8) (eDescr (eAdd (eV dvTmp3) (eC 5)))))),
    hPushOp3 (eV dvB0) (eV dvTmp2) (eC 0) (eC 1) (eV dvB0) (eC 1)
      (eMul (eC 2) (eV dvB0)) (eC 1)
  ]

private def ig2_sCh1 : MemStmt :=
  hPushOp2 (eV dvB0) (eC 2) (eV dvB0) (eC 1) (eC 0) (eC 1)

private def ig2_sCh2 : MemStmt :=
  mSeqList [
    hPushOp2 (eV dvB0) (eC 2) (eMul (eC 2) (eV dvB0)) (eC 1) (eC 0) (eC 1),
    hPushOp2 (eV dvB0) (eC 2) (eMul (eC 2) (eV dvB0)) (eC 1) (eV dvB0) (eC 1)
  ]

private def ig2_sChBody : MemStmt :=
  mSeqList [
    hAssign dvTmpE (eLoad (eAdd (eV dvTermSPtr) (eV dvI))),
    hAssign dvS1MaxA (eC 0),
    hAssign dvS1MaxWc (eV dvTmpE),
    hAllocOpsRow,
    hIfZero (eSub (eV dvTmpE) (eC 1)) ig2_sCh1 ig2_sCh2
  ]

private def ig2_sVertGeN : MemStmt :=
  hIfZero (eUlt (eV dvI) (eAdd (eV dvN) (eV dvNumGates)))
    hEmitInitChainOut hEmitInitGate

private def ig2_sVertS0 : MemStmt :=
  mSeqList [
    hAssign dvS1Tot (eMul (eAdd (eLoad (eAdd (eV dvTermSPtr) (eV dvI)))
      (eLoad (eAdd (eAdd (eV dvTermSPtr) (eV dvTermBase)) (eV dvI)))) (eV dvB0)),
    hIfZero (eUlt (eV dvI) (eV dvN)) ig2_sVertGeN hEmitInitInPin
  ]

private def ig2_sVertS1 : MemStmt :=
  mSeqList [
    hAssign dvS1Tot (eC 0),
    hAssign dvS1MaxA (eC 0),
    hAssign dvS1MaxWc (eC 0),
    hAllocOpsRow
  ]

private def ig2_sVertBody : MemStmt :=
  mSeqList [
    hAssign dvScore0 (eMod (eV dvQ) (eV dvJobOutPtr)),
    hAssign dvTmp2 (eDiv (eV dvQ) (eV dvJobOutPtr)),
    hAssign dvI (eDiv (eV dvTmp2) (eC 2)),
    hIfZero (eMod (eV dvTmp2) (eC 2)) ig2_sVertS0 ig2_sVertS1
  ]

def emitInitInPinFixedCost (B0 w : ℕ) : ℕ :=
  B0 * (1000 * w + 5000) + 2000 * w + 5000

private lemma ig2_fx_sub_a1p1 {x : ℕ}
    (h : x ∉ [dvS1MaxA, dvS1MaxWc, dvS1OpsPtr, dvS1OpsLen, dvHeap, dvTmpD, dvTmpA, dvTmpB,
      dvTmpC, dvTmpE, dvTmpF, dvJ, dvJBnd, dvP0, dvP1, dvScore1, dvE, dvEBnd,
      dvTmp2, dvTmp3, dvTmp7, dvTmp8, dvAcc2]) :
    x ∉ [dvS1MaxA, dvS1MaxWc, dvS1OpsPtr, dvS1OpsLen, dvHeap, dvTmpD,
      dvTmp7, dvTmp8, dvAcc2] := ig2_not_mem_sub h

private lemma ig2_fx_sub_a1ap1 {x : ℕ}
    (h : x ∉ [dvS1MaxA, dvS1MaxWc, dvS1OpsPtr, dvS1OpsLen, dvHeap, dvTmpD, dvTmpA, dvTmpB,
      dvTmpC, dvTmpE, dvTmpF, dvJ, dvJBnd, dvP0, dvP1, dvScore1, dvE, dvEBnd,
      dvTmp2, dvTmp3, dvTmp7, dvTmp8, dvAcc2]) :
    x ∉ [dvS1MaxA, dvS1MaxWc, dvS1OpsPtr, dvS1OpsLen, dvHeap, dvTmpD,
      dvTmp2, dvTmp7, dvTmp8, dvAcc2] := ig2_not_mem_sub h

private lemma ig2_fx_sub_bt {x : ℕ}
    (h : x ∉ [dvS1MaxA, dvS1MaxWc, dvS1OpsPtr, dvS1OpsLen, dvHeap, dvTmpD, dvTmpA, dvTmpB,
      dvTmpC, dvTmpE, dvTmpF, dvJ, dvJBnd, dvP0, dvP1, dvScore1, dvE, dvEBnd,
      dvTmp2, dvTmp3, dvTmp7, dvTmp8, dvAcc2]) :
    x ∉ [dvS1MaxA, dvS1MaxWc, dvS1OpsPtr, dvS1OpsLen, dvHeap, dvTmpD, dvTmpA, dvTmpB,
      dvTmpC, dvTmpE, dvTmpF, dvJ, dvJBnd, dvTmp7, dvTmp8, dvAcc2] := ig2_not_mem_sub h

private lemma ig2_fx_sub_t23 {x : ℕ}
    (h : x ∉ [dvS1MaxA, dvS1MaxWc, dvS1OpsPtr, dvS1OpsLen, dvHeap, dvTmpD, dvTmpA, dvTmpB,
      dvTmpC, dvTmpE, dvTmpF, dvJ, dvJBnd, dvP0, dvP1, dvScore1, dvE, dvEBnd,
      dvTmp2, dvTmp3, dvTmp7, dvTmp8, dvAcc2]) :
    x ∉ [dvTmp2, dvTmp3] := ig2_not_mem_sub h

private lemma ig2_fx_sub_ge {x : ℕ}
    (h : x ∉ [dvS1MaxA, dvS1MaxWc, dvS1OpsPtr, dvS1OpsLen, dvHeap, dvTmpD, dvTmpA, dvTmpB,
      dvTmpC, dvTmpE, dvTmpF, dvJ, dvJBnd, dvP0, dvP1, dvScore1, dvE, dvEBnd,
      dvTmp2, dvTmp3, dvTmp7, dvTmp8, dvAcc2]) :
    x ∉ [dvP0, dvScore1, dvP1, dvE, dvEBnd, dvTmp2] ∧
    x ∉ [dvS1MaxA, dvS1MaxWc, dvS1OpsPtr, dvS1OpsLen, dvHeap, dvTmpD] ∧
    x ∉ [dvE, dvEBnd, dvTmp2, dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] :=
  ⟨ig2_not_mem_sub h, ig2_not_mem_sub h, ig2_not_mem_sub h⟩

private lemma ig2_bt_clob_lt300 :
    ∀ y ∈ [dvTmpC, dvTmpD, dvTmpE, dvTmpF, dvJ, dvJBnd,
      dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap], y < 300 := by decide

private lemma ig2_emit_clob_lt300 :
    ∀ y ∈ [dvE, dvEBnd, dvTmp2, dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap], y < 300 := by decide

private lemma ig2_fixed_bitTest {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 12 ≤ w)
    {eBeta bPos opsP numPos posIdx hp0 nIn : ℕ} {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ)
    (hb : bPos < eBeta) (hEB_w : eBeta < w - 1) (hB0_half : 2 ^ eBeta < 2 ^ (w - 1))
    (h300 : 300 ≤ opsP) (hPos : posIdx < numPos) (hOpsHp : opsP + 4 * numPos ≤ hp0)
    (hHpEnd : hp0 + 9 * 2 ^ eBeta < 2 ^ (w - 1))
    (hwm : ∀ a, wm a < 2 ^ w) (hT3 : wm dvTmp3 = bPos) (hEB : wm dvEBeta = eBeta)
    (hNP : wm dvCurNumPos = numPos) (hOpsP : wm dvCurOpsPtr = opsP)
    (hQ : wm dvQ = posIdx) (hHp : wm dvHeap = hp0) (hTot : wm dvS1Tot = nIn)
    (hrem : 2 ^ eBeta * (330 * w + 4200) + 200 * w + 2200 ≤ rem) :
    let row := opsP + 4 * posIdx
    let ops := bitTestOps 0 eBeta bPos
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mSeqList [
        hAssign dvS1MaxA (eC 0),
        hAssign dvS1MaxWc (eMul (eC 2) (eShl (eC 1)
          (eSub (eSub (eV dvEBeta) (eC 1)) (eV dvTmp3)))),
        hAllocOpsRow,
        hAssign dvTmpA (eC 0),
        hAssign dvTmpB (eV dvTmp3),
        hEmitBitTestOps
      ]) wm om rem = some (wm', om, rem') ∧
      rem ≤ rem' + (2 ^ eBeta * (330 * w + 4200) + 200 * w + 2200) ∧
      wm' row = nIn ∧ wm' (row + 1) = 0 ∧ wm' (row + 2) = hp0 ∧ wm' (row + 3) = ops.length ∧
      hp0 + 7 * ops.length ≤ wm' dvHeap ∧ wm' dvHeap ≤ hp0 + 9 * ops.length ∧
      SymOpsMem wm' hp0 (opsP + 4 * numPos) (wm' dvHeap) ops ∧
      (∀ x, 32 ≤ x →
        x ∉ [dvS1MaxA, dvS1MaxWc, dvS1OpsPtr, dvS1OpsLen, dvHeap, dvTmpD, dvTmpA, dvTmpB,
          dvTmpC, dvTmpE, dvTmpF, dvJ, dvJBnd, dvTmp7, dvTmp8, dvAcc2] →
        (x < row ∨ row + 4 ≤ x) → (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro row ops
  have hw1 : 1 ≤ w := by omega
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hw_lt : w < 2 ^ w := Nat.lt_two_pow_self
  have hRow300 : 300 ≤ row := by dsimp only [row]; omega
  have hRowHp : row + 4 ≤ hp0 := by dsimp only [row]; omega
  set q := 2 ^ (eBeta - 1 - bPos)
  have h2q_le : 2 * q ≤ 2 ^ eBeta := by
    have h1 : 2 * q = 2 ^ (eBeta - 1 - bPos + 1) := by dsimp only [q]; rw [pow_succ']
    rw [h1]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hq_half : q < 2 ^ (w - 1) := by omega
  have hq_w : q < 2 ^ w := by omega
  have h2q_half : 2 * q < 2 ^ (w - 1) := by omega
  have h18q : hp0 + 7 * (2 * q) + 4 * q < 2 ^ (w - 1) := by
    have : 7 * (2 * q) + 4 * q = 9 * (2 * q) := by ring
    omega
  have hops_len : ops.length = 2 * q := by
    dsimp only [ops, bitTestOps]
    rw [ig2_flatMap_len2 _ _ (fun _ _ => rfl), List.length_range]
  have hrem_lo : 200 * w + 2200 ≤ rem :=
    le_trans (Nat.le_add_left _ (2 ^ eBeta * (330 * w + 4200))) (by rwa [← Nat.add_assoc])
  have hbt_le : emitBitTestCost w eBeta bPos ≤ 2 ^ eBeta * (330 * w + 4200) + 700 := by
    dsimp only [emitBitTestCost, pushOpHdrCost]
    have hmul : q * (2 * (132 * w + 1500) + 66 * w + 1200) ≤
        2 ^ eBeta * (330 * w + 4200) := Nat.mul_le_mul (by omega) (by omega)
    exact Nat.add_le_add_right hmul 700
  obtain ⟨w1, r1, e1, hr1, hw1_lt, hv1, fr1⟩ :=
    ig2_assign R A Dc hw1 h2_12 u dvS1MaxA om rem hwm (ig2_eC (c := 0) (by omega))
      (by dsimp only [hExprCost]; linarith only [hrem_lo])
  dsimp only [hExprCost] at hr1
  have h1_eb : w1 dvEBeta = eBeta := (fr1 _ (by decide) (by decide)).trans hEB
  have h1_t3 : w1 dvTmp3 = bPos := (fr1 _ (by decide) (by decide)).trans hT3
  have he_shl : evalHExpr w R A Dc w1
      (eShl (eC 1) (eSub (eSub (eV dvEBeta) (eC 1)) (eV dvTmp3))) = some q := by
    rw [evalHExpr_shl (ig2_eC (c := 1) (by omega))
      (evalHExpr_sub
        (evalHExpr_sub (ig2_eV h1_eb) (ig2_eC (c := 1) (by omega))
          (by omega) (by omega) (by omega))
        (ig2_eV h1_t3) (by omega) (by omega) (by omega)) (by omega),
      Nat.one_shiftLeft, Nat.mod_eq_of_lt hq_w]
  obtain ⟨w2, r2, e2, hr2, hw2_lt, hv2, fr2⟩ :=
    ig2_assign R A Dc hw1 h2_12 u dvS1MaxWc om r1 hw1_lt
      (evalHExpr_mul (ig2_eC (c := 2) (by omega)) he_shl (by omega) hq_half)
      (by dsimp only [hExprCost]; linarith only [hrem_lo, hr1])
  dsimp only [hExprCost] at hr2
  have hk2 : ∀ x, 32 ≤ x → x ∉ [dvS1MaxA, dvS1MaxWc] → w2 x = wm x := fun x hx hn =>
    (fr2 x hx (fun h => hn (by simp [h]))).trans (fr1 x hx (fun h => hn (by simp [h])))
  obtain ⟨w3, r3, e3, hr3, h3_op, h3_ol, h3_hp, _, _, _, h3_r0, h3_r1, h3_r2, h3_r3, _, fr3⟩ :=
    evalMemStmt_hAllocOpsRow (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r2)
      hw h300 hPos hOpsHp (by omega) hw2_lt
      ((hk2 _ (by decide) (by decide)).trans hNP)
      ((hk2 _ (by decide) (by decide)).trans hOpsP)
      ((hk2 _ (by decide) (by decide)).trans hQ)
      ((hk2 _ (by decide) (by decide)).trans hHp)
      ((hk2 _ (by decide) (by decide)).trans hTot)
      ((fr2 _ (by decide) (by decide)).trans hv1) hv2
      (by dsimp only [allocOpsRowCost]; linarith only [hrem_lo, hr1, hr2])
  have hr3' := Nat.sub_le_iff_le_add.mp hr3; clear hr3
  dsimp only [allocOpsRowCost] at hr3'
  have hw3_lt := (evalMemStmt_props w R A u Dc hw1 r2 _ w2 om w3 om r3 e3 hw2_lt).2
  obtain ⟨w4, r4, e4, hr4, hw4_lt, hv4, fr4⟩ :=
    ig2_assign R A Dc hw1 h2_12 u dvTmpA om r3 hw3_lt (ig2_eC (c := 0) (by omega))
      (by dsimp only [hExprCost]; linarith only [hrem_lo, hr1, hr2, hr3'])
  dsimp only [hExprCost] at hr4
  have h4_t3 : w4 dvTmp3 = bPos :=
    (fr4 _ (by decide) (by decide)).trans
      ((fr3 _ (by decide) (by decide) (Or.inl (lt_of_lt_of_le (by decide) hRow300))).trans
        ((hk2 _ (by decide) (by decide)).trans hT3))
  obtain ⟨w5, r5, e5, hr5, hw5_lt, hv5, fr5⟩ :=
    ig2_assign R A Dc hw1 h2_12 u dvTmpB om r4 hw4_lt (ig2_eV h4_t3)
      (by dsimp only [hExprCost]; linarith only [hrem_lo, hr1, hr2, hr3', hr4])
  dsimp only [hExprCost] at hr5
  have hk45 : ∀ x, 32 ≤ x → x ∉ [dvTmpA, dvTmpB] → w5 x = w3 x := fun x hx hn =>
    (fr5 x hx (fun h => hn (by simp [h]))).trans (fr4 x hx (fun h => hn (by simp [h])))
  have h5_eb : w5 dvEBeta = eBeta :=
    (hk45 _ (by decide) (by decide)).trans
      ((fr3 _ (by decide) (by decide) (Or.inl (lt_of_lt_of_le (by decide) hRow300))).trans
        ((hk2 _ (by decide) (by decide)).trans hEB))
  obtain ⟨w6, r6, e6, hr6, _, h6_hp, h6_sym, fr6⟩ :=
    evalMemStmt_hEmitBitTestOps (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r5)
      (hpLo := hp0 + 7 * (2 * q)) (preOps := [])
      (by omega) hb hEB_w (by omega)
      (by simp only [List.length_nil, Nat.zero_add]; exact le_rfl) le_rfl
      (by omega) (by omega) (by simp only [List.length_nil, Nat.zero_add]; exact h2q_half)
      hw5_lt ((fr5 _ (by decide) (by decide)).trans hv4) hv5 h5_eb
      ((hk45 _ (by decide) (by decide)).trans h3_op)
      ((hk45 _ (by decide) (by decide)).trans h3_ol)
      ((hk45 _ (by decide) (by decide)).trans h3_hp)
      (symOpsMem_nil _ _ _ _)
      (by linarith only [hrem, hbt_le, hr1, hr2, hr3', hr4, hr5])
  have hr6' := Nat.sub_le_iff_le_add.mp hr6; clear hr6
  have hev := hMemStmt_seq_eq hw1 hwm e1 (hMemStmt_seq_eq hw1 hw1_lt e2
    (hMemStmt_seq_eq hw1 hw2_lt e3 (hMemStmt_seq_eq hw1 hw3_lt e4
      (hMemStmt_seq_eq hw1 hw4_lt e5 e6))))
  have hkr : ∀ j < 4, w6 (row + j) = w3 (row + j) := fun j hj =>
    (fr6 (row + j) (by omega) (ig2_not_mem ig2_bt_clob_lt300 (by omega))
      (Or.inl (by omega)) (Or.inl (by omega))).trans
      (hk45 (row + j) (by omega) (ig2_not_mem (B := 300) (by decide) (by omega)))
  refine ⟨w6, r6, hev, by linarith only [hbt_le, hr1, hr2, hr3', hr4, hr5, hr6'],
    (hkr 0 (by omega)).trans h3_r0, (hkr 1 (by omega)).trans h3_r1,
    (hkr 2 (by omega)).trans h3_r2, ((hkr 3 (by omega)).trans h3_r3).trans hops_len.symm,
    by rw [h6_hp, hops_len]; omega, by rw [h6_hp, hops_len]; omega,
    by rw [h6_hp]; simpa [List.nil_append, ops] using symOpsMem_mono (by omega) le_rfl h6_sym,
    fun x hx hn hro hhp => ?_⟩
  rw [h6_hp] at hhp
  exact (fr6 x hx (ig2_not_mem_sub hn)
    (by simp only [List.length_nil, Nat.zero_add]; omega) (by omega)).trans
    ((hk45 x hx (ig2_not_mem_sub hn)).trans
      ((fr3 x hx (ig2_not_mem_sub hn) hro).trans (hk2 x hx (ig2_not_mem_sub hn))))

private lemma ig2_fixed_selWord {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 12 ≤ w)
    {wi : ℕ} {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ)
    (hwi_w : wi < 2 ^ w) (hwm : ∀ a, wm a < 2 ^ w)
    (hT2 : wm dvTmp2 = wi) (hR_m : wm dvR = R) (hA_m : wm dvA = A) (hU_m : wm dvU = u)
    (hrem : 220 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (hIfZero (eV dvTmp2) (hAssign dvTmp2 (eV dvR))
          (hIfZero (eSub (eV dvTmp2) (eC 1)) (hAssign dvTmp2 (eV dvA))
            (hAssign dvTmp2 (eV dvU)))) wm om rem = some (wm', om, rem') ∧
      rem ≤ rem' + 220 ∧ (∀ a, wm' a < 2 ^ w) ∧
      wm' dvTmp2 = (if wi = 0 then R else if wi = 1 then A else u) ∧
      (∀ x, 32 ≤ x → x ≠ dvTmp2 → wm' x = wm x) := by
  have hw1 : 1 ≤ w := by omega
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  obtain ⟨w1, r1, e1, hr1, hw1_lt, fr1⟩ :=
    ig2_ifZero R A Dc hw1 h2_12 u (hAssign dvTmp2 (eV dvR))
      (hIfZero (eSub (eV dvTmp2) (eC 1)) (hAssign dvTmp2 (eV dvA)) (hAssign dvTmp2 (eV dvU)))
      om rem hwm (ig2_eV hT2) (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr1
  by_cases h0 : wi = 0
  · rw [if_pos h0] at e1 ⊢
    obtain ⟨w2, r2, e2, hr2, hw2_lt, hv2, fr2⟩ :=
      ig2_assign R A Dc hw1 h2_12 u dvTmp2 om r1 hw1_lt (ig2_eV ((fr1 _ (by decide)).trans hR_m))
        (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hr2
    exact ⟨w2, r2, e1.trans e2, by omega, hw2_lt, hv2,
      fun x hx hn => (fr2 x hx hn).trans (fr1 x hx)⟩
  · rw [if_neg h0] at e1 ⊢
    have h1_t2 : w1 dvTmp2 = wi := (fr1 _ (by decide)).trans hT2
    obtain ⟨w2, r2, e2, hr2, hw2_lt, fr2⟩ :=
      ig2_ifZero R A Dc hw1 h2_12 u (hAssign dvTmp2 (eV dvA)) (hAssign dvTmp2 (eV dvU))
        om r1 hw1_lt
        (evalHExpr_sub (ig2_eV h1_t2) (ig2_eC (c := 1) (by omega)) hwi_w (by omega) (by omega))
        (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hr2
    by_cases h1 : wi = 1
    · rw [if_pos (by omega)] at e2; rw [if_pos h1]
      obtain ⟨w3, r3, e3, hr3, hw3_lt, hv3, fr3⟩ :=
        ig2_assign R A Dc hw1 h2_12 u dvTmp2 om r2 hw2_lt
          (ig2_eV ((fr2 _ (by decide)).trans ((fr1 _ (by decide)).trans hA_m)))
          (by dsimp only [hExprCost]; omega)
      dsimp only [hExprCost] at hr3
      exact ⟨w3, r3, e1.trans (e2.trans e3), by omega, hw3_lt, hv3,
        fun x hx hn => (fr3 x hx hn).trans ((fr2 x hx).trans (fr1 x hx))⟩
    · rw [if_neg (by omega)] at e2; rw [if_neg h1]
      obtain ⟨w3, r3, e3, hr3, hw3_lt, hv3, fr3⟩ :=
        ig2_assign R A Dc hw1 h2_12 u dvTmp2 om r2 hw2_lt
          (ig2_eV ((fr2 _ (by decide)).trans ((fr1 _ (by decide)).trans hU_m)))
          (by dsimp only [hExprCost]; omega)
      dsimp only [hExprCost] at hr3
      exact ⟨w3, r3, e1.trans (e2.trans e3), by omega, hw3_lt, hv3,
        fun x hx hn => (fr3 x hx hn).trans ((fr2 x hx).trans (fr1 x hx))⟩

lemma evalMemStmt_hEmitInitInPinFixed_lt4w {M w R A u eBeta eHigh eu L : ℕ}
    {Dc : ℕ → ℕ} (hw : 12 ≤ w) (hL : 1 ≤ L) (h2Lw : 2 ^ L < 2 ^ (w - 1))
    (hE : eBeta + eHigh + eu = L) (hR : R = 2 ^ (eBeta + eHigh)) (hu : u = 2 ^ eu)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ M / 2)
    (C : ModelTransfer.B2Circuit (M / 2)) (DcFin : Fin (2 ^ (eBeta + eHigh) * A) → ℕ)
    (hNHalf : M / 2 < 2 ^ (w - 1))
    {k : Fin (M / 2)} (hk4 : k.val < 4 * w)
    (hwu : wireUses C ⟨k.val, by omega⟩ ≠ [])
    (gFin : Fin (2 ^ eHigh))
    {opsP numPos posIdx hp0 nIn : ℕ} {wm om : ℕ → ℕ} {rem : ℕ}
    (h300 : 300 ≤ opsP) (hPos : posIdx < numPos) (hOpsHp : opsP + 4 * numPos ≤ hp0)
    (hHpEnd : hp0 + 9 * 2 ^ eBeta < 2 ^ (w - 1))
    (hwm : ∀ a, wm a < 2 ^ w)
    (hI : wm dvI = k.val) (hScore0 : wm dvScore0 = gFin.val)
    (hW : wm dvW = w) (hA : wm dvA = A) (hEB : wm dvEBeta = eBeta)
    (hB0 : wm dvB0 = 2 ^ eBeta) (hR_m : wm dvR = R) (hU_m : wm dvU = u)
    (hNP : wm dvCurNumPos = numPos) (hOpsP : wm dvCurOpsPtr = opsP)
    (hQ : wm dvQ = posIdx) (hHp : wm dvHeap = hp0) (hTot : wm dvS1Tot = nIn)
    (hnone : traceBitSlotInfo w A (2 ^ eu) L k.val = none)
    (hrem : emitInitInPinFixedCost (2 ^ eBeta) w ≤ rem) :
    let pos : (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).Pos :=
      ((.inPin k, 0), (finVecEquiv eHigh).symm gFin)
    let p := pairedInitProgAt M w eBeta eHigh eu A L hL hfit C DcFin pos
      (pullSlotOffsets eBeta eHigh eu w A L hL hfit C pos)
    let row := opsP + 4 * posIdx
    ∃ wm' rem',
      evalMemStmt w R A u Dc hEmitInitInPinFixed wm om rem = some (wm', om, rem') ∧
      rem - emitInitInPinFixedCost (2 ^ eBeta) w ≤ rem' ∧
      wm' row = nIn ∧ wm' (row + 1) = p.numHid ∧
      wm' (row + 2) = hp0 ∧ wm' (row + 3) = p.ops.length ∧
      hp0 + 7 * p.ops.length ≤ wm' dvHeap ∧
      wm' dvHeap ≤ hp0 + 9 * p.ops.length ∧
      SymOpsMem wm' hp0 (opsP + 4 * numPos) (wm' dvHeap) p.ops ∧
      (∀ x, 32 ≤ x →
        x ∉ [dvS1MaxA, dvS1MaxWc, dvS1OpsPtr, dvS1OpsLen, dvHeap, dvTmpD, dvTmpA, dvTmpB,
          dvTmpC, dvTmpE, dvTmpF, dvJ, dvJBnd, dvP0, dvP1, dvScore1, dvE, dvEBnd,
          dvTmp2, dvTmp3, dvTmp7, dvTmp8, dvAcc2] →
        (x < row ∨ row + 4 ≤ x) → (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro pos p row
  have hw1 : 1 ≤ w := by omega
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hB0_half : 2 ^ eBeta < 2 ^ (w - 1) :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) h2Lw
  have hB0_1 : 1 ≤ 2 ^ eBeta := Nat.one_le_two_pow
  have hHp9 : hp0 + 9 < 2 ^ (w - 1) := by omega
  have hLw : L < w - 1 := ig2_pow2_lt_exp h2Lw
  have hEB_w : eBeta < w - 1 := by omega
  have h4Aw_le : (4 + A) * w ≤ M / 2 := le_trans (Nat.le_add_right _ _) hfit
  have h4w_le : 4 * w ≤ (4 + A) * w := Nat.mul_le_mul_right w (by omega)
  have hw_half : w < 2 ^ (w - 1) := by omega
  have hk_half : k.val < 2 ^ (w - 1) := lt_trans k.isLt hNHalf
  have hR_w : R < 2 ^ w := by
    have : R < 2 ^ (w - 1) := by
      rw [hR]; exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) h2Lw
    omega
  have hU_w : u < 2 ^ w := by
    have : u < 2 ^ (w - 1) := by
      rw [hu]; exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) h2Lw
    omega
  have hA_w : A < 2 ^ w := by
    have : 4 + A ≤ (4 + A) * w := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hg_w : gFin.val < 2 ^ w := by
    have : 2 ^ eHigh < 2 ^ (w - 1) :=
      lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) h2Lw
    exact lt_trans gFin.isLt (by omega)
  have hSOff := ig2_inPin_sOff (eBeta := eBeta) (eHigh := eHigh) hL hfit C k hwu gFin
  have hcost_lo : 2000 * w + 5000 ≤ emitInitInPinFixedCost (2 ^ eBeta) w := by
    dsimp only [emitInitInPinFixedCost]; rw [Nat.add_assoc]; exact Nat.le_add_left _ _
  have hrem_lo : 2000 * w + 5000 ≤ rem := le_trans hcost_lo hrem
  set wi := k.val / w
  set bp := w - 1 - k.val % w
  have hwi_lt4 : wi < 4 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk4)
  have hmod_lt : k.val % w < w := Nat.mod_lt _ (by omega)
  have hbp_lt : bp < w := by dsimp only [bp]; omega
  obtain ⟨w0, r0, e0, hr0, hw0_lt, fr0⟩ :=
    ig2_ifZero R A Dc hw1 h2_12 u ig2_sFxGe4w ig2_sFxLt4w om rem hwm
      (evalHExpr_ult (ig2_eV hI)
        (evalHExpr_mul (ig2_eC (c := 4) (by omega)) (ig2_eV hW) (by omega) hw_half))
      (by dsimp only [hExprCost]; linarith only [hrem_lo])
  dsimp only [hExprCost] at hr0
  rw [if_pos hk4, if_neg (by decide)] at e0
  obtain ⟨w1, r1, e1, hr1, hw1_lt, hv1, fr1⟩ :=
    ig2_assign R A Dc hw1 h2_12 u dvTmp2 om r0 hw0_lt
      (evalHExpr_div (ig2_eV ((fr0 _ (by decide)).trans hI))
        (ig2_eV ((fr0 _ (by decide)).trans hW)) hk_half (by omega) (by omega))
      (by dsimp only [hExprCost]; linarith only [hrem_lo, hr0])
  dsimp only [hExprCost] at hr1
  have h1_i : w1 dvI = k.val :=
    (fr1 _ (by decide) (by decide)).trans ((fr0 _ (by decide)).trans hI)
  have h1_w : w1 dvW = w :=
    (fr1 _ (by decide) (by decide)).trans ((fr0 _ (by decide)).trans hW)
  obtain ⟨w2, r2, e2, hr2, hw2_lt, hv2, fr2⟩ :=
    ig2_assign R A Dc hw1 h2_12 u dvTmp3 om r1 hw1_lt
      (evalHExpr_sub
        (evalHExpr_sub (ig2_eV h1_w) (ig2_eC (c := 1) (by omega))
          (by omega) (by omega) (by omega))
        (evalHExpr_mod (ig2_eV h1_i) (ig2_eV h1_w) hk_half (by omega) (by omega))
        (by omega) (by omega) (by omega))
      (by dsimp only [hExprCost]; linarith only [hrem_lo, hr0, hr1])
  dsimp only [hExprCost] at hr2
  have hk2 : ∀ x, 32 ≤ x → x ∉ [dvTmp2, dvTmp3] → w2 x = wm x := fun x hx hn =>
    (fr2 x hx (fun h => hn (by simp [h]))).trans
      ((fr1 x hx (fun h => hn (by simp [h]))).trans (fr0 x hx))
  have h2_t2 : w2 dvTmp2 = wi := (fr2 _ (by decide) (by decide)).trans hv1
  have h2_t3 : w2 dvTmp3 = bp := hv2
  by_cases hw3 : wi = 3
  · obtain ⟨w3, r3, e3, hr3, hw3_lt, fr3⟩ :=
      ig2_ifZero R A Dc hw1 h2_12 u ig2_sFxW3 ig2_sFxW012 om r2 hw2_lt
        (evalHExpr_sub (ig2_eV h2_t2) (ig2_eC (c := 3) (by omega))
          (by omega) (by omega) (by omega))
        (by dsimp only [hExprCost]; linarith only [hrem_lo, hr0, hr1, hr2])
    dsimp only [hExprCost] at hr3
    rw [if_pos (by omega)] at e3
    have h3_t3 : w3 dvTmp3 = bp := (fr3 _ (by decide)).trans h2_t3
    have h3_eb : w3 dvEBeta = eBeta :=
      (fr3 _ (by decide)).trans ((hk2 _ (by decide) (by decide)).trans hEB)
    obtain ⟨w4, r4, e4, hr4, hw4_lt, fr4⟩ :=
      ig2_ifZero R A Dc hw1 h2_12 u ig2_sFxW3Hi ig2_sFxW3Lo om r3 hw3_lt
        (evalHExpr_ult (ig2_eV h3_t3) (ig2_eV h3_eb))
        (by dsimp only [hExprCost]; linarith only [hrem_lo, hr0, hr1, hr2, hr3])
    dsimp only [hExprCost] at hr4
    have hk4' : ∀ x, 32 ≤ x → x ∉ [dvTmp2, dvTmp3] → w4 x = wm x := fun x hx hn =>
      (fr4 x hx).trans ((fr3 x hx).trans (hk2 x hx hn))
    by_cases hbp : bp < eBeta
    · rw [if_pos hbp, if_neg (by decide)] at e4
      have hcost_bt : 2 ^ eBeta * (330 * w + 4200) + 2000 * w + 5000 ≤
          emitInitInPinFixedCost (2 ^ eBeta) w := by
        dsimp only [emitInitInPinFixedCost]
        have := Nat.mul_le_mul_left (2 ^ eBeta) (show 330 * w + 4200 ≤ 1000 * w + 5000 by omega)
        linarith only [this]
      obtain ⟨w5, r5, e5, hr5, h5_r0, h5_r1, h5_r2, h5_r3, h5_hp1, h5_hp2, h5_sym, fr5⟩ :=
        ig2_fixed_bitTest (R := R) (A := A) (u := u) (Dc := Dc) hw om r4
          hbp hEB_w hB0_half h300 hPos hOpsHp hHpEnd hw4_lt
          ((fr4 _ (by decide)).trans h3_t3) ((fr4 _ (by decide)).trans h3_eb)
          ((hk4' _ (by decide) (by decide)).trans hNP)
          ((hk4' _ (by decide) (by decide)).trans hOpsP)
          ((hk4' _ (by decide) (by decide)).trans hQ)
          ((hk4' _ (by decide) (by decide)).trans hHp)
          ((hk4' _ (by decide) (by decide)).trans hTot)
          (by linarith only [hrem, hcost_bt, hr0, hr1, hr2, hr3, hr4])
      have hp_eq : p = ⟨(pullSlotOffsets eBeta eHigh eu w A L hL hfit C pos).nIn,
          0, initLib, [], bitTestOps 0 eBeta bp⟩ := by
        refine ig2_prog_eq_of_lane (.inPin k) gFin ?_
        dsimp only [pairedInitProgAt]
        rw [if_pos rfl, dif_pos hwu, hnone]; dsimp only
        rw [Equiv.apply_symm_apply, hSOff,
          if_pos (show k.val < 4 * w ∧ k.val / w = 3 ∧ w - 1 - k.val % w < eBeta from
            ⟨hk4, hw3, hbp⟩)]
      refine ⟨w5, r5, e0.trans (hMemStmt_seq_eq hw1 hw0_lt e1
          (hMemStmt_seq_eq hw1 hw1_lt e2 (e3.trans (e4.trans e5)))),
        Nat.sub_le_iff_le_add.mpr (by linarith only [hcost_bt, hr0, hr1, hr2, hr3, hr4, hr5]),
        h5_r0, by rw [hp_eq]; exact h5_r1, h5_r2, by rw [hp_eq]; exact h5_r3,
        by rw [hp_eq]; exact h5_hp1, by rw [hp_eq]; exact h5_hp2,
        by rw [hp_eq]; exact h5_sym,
        fun x hx hn hro hhp =>
          (fr5 x hx (ig2_fx_sub_bt hn) hro hhp).trans (hk4' x hx (ig2_fx_sub_t23 hn))⟩
    · rw [if_neg hbp, if_pos rfl] at e4
      set tVal := if gFin.val.testBit (bp - eBeta) then 1 else 0
      have ht_w : tVal < 2 ^ w := by dsimp only [tVal]; split_ifs <;> omega
      have h4_t3 : w4 dvTmp3 = bp := (fr4 _ (by decide)).trans h3_t3
      have h4_eb : w4 dvEBeta = eBeta := (fr4 _ (by decide)).trans h3_eb
      have h4_sc0 : w4 dvScore0 = gFin.val := (hk4' _ (by decide) (by decide)).trans hScore0
      obtain ⟨w5, r5, e5, hr5, h5_hp, h5_r0, h5_r1, h5_r2, h5_r3, h5_sym, fr5⟩ :=
        ig2_alloc1_assign_push1 (R := R) (A := A) (u := u) (Dc := Dc)
          (bitE := eAnd (eShr (eV dvScore0) (eSub (eV dvTmp3) (eV dvEBeta))) (eC 1))
          hw om r4 h300 hPos hOpsHp hHp9 (by omega) ht_w hw4_lt
          ((hk4' _ (by decide) (by decide)).trans hB0)
          ((hk4' _ (by decide) (by decide)).trans hNP)
          ((hk4' _ (by decide) (by decide)).trans hOpsP)
          ((hk4' _ (by decide) (by decide)).trans hQ)
          ((hk4' _ (by decide) (by decide)).trans hHp)
          ((hk4' _ (by decide) (by decide)).trans hTot)
          (fun wm1 hm1 => by
            rw [evalHExpr_band
              (evalHExpr_shr
                (ig2_eV ((hm1 _ (by decide) (by decide) (by decide)).trans h4_sc0))
                (evalHExpr_sub
                  (ig2_eV ((hm1 _ (by decide) (by decide) (by decide)).trans h4_t3))
                  (ig2_eV ((hm1 _ (by decide) (by decide) (by decide)).trans h4_eb))
                  (by omega) (by omega) (by omega))
                (by omega) hg_w)
              (ig2_eC (c := 1) (by omega)), ig2_bit_eq])
          (by dsimp only [hExprCost]; linarith only [hrem_lo, hr0, hr1, hr2, hr3, hr4])
      dsimp only [hExprCost] at hr5
      have hbit_eq : pairedInputFixedBit M w eBeta eHigh (2 ^ eu) A L DcFin
          ⟨0, Nat.two_pow_pos _⟩ gFin k = gFin.val.testBit (bp - eBeta) := by
        rw [pairedInputFixedBit_word3_eq DcFin gFin k hk4 hw3, if_neg hbp]
      have hp_eq : p = ⟨(pullSlotOffsets eBeta eHigh eu w A L hL hfit C pos).nIn,
          0, initLib, [], [.repeatBlock (2 ^ eBeta) false tVal [(0, 1)]]⟩ := by
        refine ig2_prog_eq_of_lane (.inPin k) gFin ?_
        dsimp only [pairedInitProgAt]
        rw [if_pos rfl, dif_pos hwu, hnone]; dsimp only
        rw [Equiv.apply_symm_apply, hSOff,
          if_neg (show ¬ (k.val < 4 * w ∧ k.val / w = 3 ∧ w - 1 - k.val % w < eBeta) from
            fun h => hbp h.2.2),
          if_neg (show ¬ (4 * w ≤ k.val ∧ k.val < (4 + A) * w) from
            fun h => Nat.not_le_of_lt hk4 h.1),
          hbit_eq]
      refine ⟨w5, r5, e0.trans (hMemStmt_seq_eq hw1 hw0_lt e1
          (hMemStmt_seq_eq hw1 hw1_lt e2 (e3.trans (e4.trans e5)))),
        Nat.sub_le_iff_le_add.mpr (by linarith only [hcost_lo, hr0, hr1, hr2, hr3, hr4, hr5]),
        h5_r0, by rw [hp_eq]; exact h5_r1, h5_r2, by rw [hp_eq]; exact h5_r3,
        by rw [hp_eq, h5_hp]; simp, by rw [hp_eq, h5_hp]; simp,
        by rw [hp_eq, h5_hp]; exact h5_sym,
        fun x hx hn hro hhp => by
          rw [h5_hp] at hhp
          exact (fr5 x hx (ig2_fx_sub_a1ap1 hn) hro hhp).trans (hk4' x hx (ig2_fx_sub_t23 hn))⟩
  · obtain ⟨sv, he_sv, hsv_ne⟩ := evalHExpr_sub_ne (w := w) (R := R) (A := A) (Dc := Dc)
      (ig2_eV h2_t2) (ig2_eC (c := 3) (by omega)) (by omega) (by omega) hw3
    obtain ⟨w3, r3, e3, hr3, hw3_lt, fr3⟩ :=
      ig2_ifZero R A Dc hw1 h2_12 u ig2_sFxW3 ig2_sFxW012 om r2 hw2_lt he_sv
        (by dsimp only [hExprCost]; linarith only [hrem_lo, hr0, hr1, hr2])
    dsimp only [hExprCost] at hr3
    rw [if_neg hsv_ne] at e3
    have hk3 : ∀ x, 32 ≤ x → x ∉ [dvTmp2, dvTmp3] → w3 x = wm x := fun x hx hn =>
      (fr3 x hx).trans (hk2 x hx hn)
    obtain ⟨w4, r4, e4, hr4, hw4_lt, hv4, fr4⟩ :=
      ig2_fixed_selWord (R := R) (A := A) (u := u) (Dc := Dc) hw om r3 (by omega) hw3_lt
        ((fr3 _ (by decide)).trans h2_t2)
        ((hk3 _ (by decide) (by decide)).trans hR_m)
        ((hk3 _ (by decide) (by decide)).trans hA)
        ((hk3 _ (by decide) (by decide)).trans hU_m)
        (by linarith only [hrem_lo, hr0, hr1, hr2, hr3])
    have hk4' : ∀ x, 32 ≤ x → x ∉ [dvTmp2, dvTmp3] → w4 x = wm x := fun x hx hn =>
      (fr4 x hx (fun h => hn (by simp [h]))).trans (hk3 x hx hn)
    set wv := if wi = 0 then R else if wi = 1 then A else u
    have hwv_w : wv < 2 ^ w := by dsimp only [wv]; split_ifs <;> assumption
    set tVal := if wv.testBit bp then 1 else 0
    have ht_w : tVal < 2 ^ w := by dsimp only [tVal]; split_ifs <;> omega
    have h4_t3 : w4 dvTmp3 = bp :=
      (fr4 _ (by decide) (by decide)).trans ((fr3 _ (by decide)).trans h2_t3)
    obtain ⟨w5, r5, e5, hr5, h5_hp, h5_r0, h5_r1, h5_r2, h5_r3, h5_sym, fr5⟩ :=
      ig2_alloc1_assign_push1 (R := R) (A := A) (u := u) (Dc := Dc)
        (bitE := eAnd (eShr (eV dvTmp2) (eV dvTmp3)) (eC 1))
        hw om r4 h300 hPos hOpsHp hHp9 (by omega) ht_w hw4_lt
        ((hk4' _ (by decide) (by decide)).trans hB0)
        ((hk4' _ (by decide) (by decide)).trans hNP)
        ((hk4' _ (by decide) (by decide)).trans hOpsP)
        ((hk4' _ (by decide) (by decide)).trans hQ)
        ((hk4' _ (by decide) (by decide)).trans hHp)
        ((hk4' _ (by decide) (by decide)).trans hTot)
        (fun wm1 hm1 => by
          rw [evalHExpr_band
            (evalHExpr_shr
              (ig2_eV ((hm1 _ (by decide) (by decide) (by decide)).trans hv4))
              (ig2_eV ((hm1 _ (by decide) (by decide) (by decide)).trans h4_t3))
              hbp_lt hwv_w)
            (ig2_eC (c := 1) (by omega)), ig2_bit_eq])
        (by dsimp only [hExprCost]; linarith only [hrem_lo, hr0, hr1, hr2, hr3, hr4])
    dsimp only [hExprCost] at hr5
    have hbit_eq : pairedInputFixedBit M w eBeta eHigh (2 ^ eu) A L DcFin
        ⟨0, Nat.two_pow_pos _⟩ gFin k = wv.testBit bp := by
      dsimp only [pairedInputFixedBit]
      rw [if_pos hk4]
      dsimp only [wv, bp, wi]
      congr 1
      by_cases h0 : wi = 0
      · simp only [wi] at h0; rw [if_pos h0, if_pos h0, hR]
      · by_cases h1 : wi = 1
        · simp only [wi] at h0 h1; rw [if_neg h0, if_pos h1, if_neg h0, if_pos h1]
        · have h2 : wi = 2 := by omega
          simp only [wi] at h0 h1 h2
          rw [if_neg h0, if_neg h1, if_pos h2, if_neg h0, if_neg h1, hu]
    have hp_eq : p = ⟨(pullSlotOffsets eBeta eHigh eu w A L hL hfit C pos).nIn,
        0, initLib, [], [.repeatBlock (2 ^ eBeta) false tVal [(0, 1)]]⟩ := by
      refine ig2_prog_eq_of_lane (.inPin k) gFin ?_
      dsimp only [pairedInitProgAt]
      rw [if_pos rfl, dif_pos hwu, hnone]; dsimp only
      rw [Equiv.apply_symm_apply, hSOff,
        if_neg (show ¬ (k.val < 4 * w ∧ k.val / w = 3 ∧ w - 1 - k.val % w < eBeta) from
          fun h => hw3 h.2.1),
        if_neg (show ¬ (4 * w ≤ k.val ∧ k.val < (4 + A) * w) from
          fun h => Nat.not_le_of_lt hk4 h.1),
        hbit_eq]
    refine ⟨w5, r5, e0.trans (hMemStmt_seq_eq hw1 hw0_lt e1
        (hMemStmt_seq_eq hw1 hw1_lt e2 (e3.trans (hMemStmt_seq_eq hw1 hw3_lt e4 e5)))),
      Nat.sub_le_iff_le_add.mpr (by linarith only [hcost_lo, hr0, hr1, hr2, hr3, hr4, hr5]),
      h5_r0, by rw [hp_eq]; exact h5_r1, h5_r2, by rw [hp_eq]; exact h5_r3,
      by rw [hp_eq, h5_hp]; simp, by rw [hp_eq, h5_hp]; simp,
      by rw [hp_eq, h5_hp]; exact h5_sym,
      fun x hx hn hro hhp => by
        rw [h5_hp] at hhp
        exact (fr5 x hx (ig2_fx_sub_a1ap1 hn) hro hhp).trans (hk4' x hx (ig2_fx_sub_t23 hn))⟩

private lemma ig2_fixed_bitExpr_ev {w R A eBeta eHigh aIdx gVal eVal bp : ℕ}
    {Dc wm : ℕ → ℕ} (h2_12 : 4096 ≤ 2 ^ w)
    (hR : R = 2 ^ (eBeta + eHigh)) (hRA_le : R * A ≤ 2 ^ w)
    (hDcW : ∀ a < R * A, Dc a < 2 ^ w)
    (ha : aIdx < A) (ha_half : aIdx < 2 ^ (w - 1))
    (hg : gVal < 2 ^ eHigh) (hg_half : gVal < 2 ^ (w - 1))
    (he : eVal < 2 ^ eBeta) (hbp : bp < w)
    (hR_m : wm dvR = R) (hP0 : wm dvP0 = aIdx) (hB0 : wm dvB0 = 2 ^ eBeta)
    (hSc0 : wm dvScore0 = gVal) (hE : wm dvE = eVal) (hSc1 : wm dvScore1 = bp) :
    evalHExpr w R A Dc wm
      (eAnd (eShr (eDescr (eAdd (eAdd (eMul (eV dvR) (eV dvP0))
        (eMul (eV dvB0) (eV dvScore0))) (eV dvE))) (eV dvScore1)) (eC 1)) =
      some (if (Dc (R * aIdx + 2 ^ eBeta * gVal + eVal)).testBit bp then 1 else 0) := by
  have hi_lt : 2 ^ eBeta * gVal + eVal < R := by
    have h1 := Nat.mul_le_mul_left (2 ^ eBeta) (Nat.succ_le_of_lt hg)
    rw [Nat.mul_succ, ← pow_add, ← hR] at h1; omega
  have hadr_lt : R * aIdx + 2 ^ eBeta * gVal + eVal < R * A := by
    have h1 := Nat.mul_le_mul_left R (Nat.succ_le_of_lt ha)
    rw [Nat.mul_succ] at h1; omega
  rw [evalHExpr_band
    (evalHExpr_shr
      (evalHExpr_descr
        (evalHExpr_add
          (evalHExpr_add
            (evalHExpr_mul (ig2_eV hR_m) (ig2_eV hP0) (by omega) ha_half)
            (evalHExpr_mul (ig2_eV hB0) (ig2_eV hSc0) (by omega) hg_half)
            (by omega))
          (ig2_eV hE) (by omega))
        hadr_lt (hDcW _ hadr_lt))
      (ig2_eV hSc1) hbp (hDcW _ hadr_lt))
    (ig2_eC (c := 1) (by omega)), ig2_bit_eq]

private lemma ig2_fixed_scan {w R A u eBeta eHigh aIdx gVal bp : ℕ} {Dc : ℕ → ℕ}
    (hw : 12 ≤ w) (hR : R = 2 ^ (eBeta + eHigh)) (hRA_le : R * A ≤ 2 ^ w)
    (hDcW : ∀ a < R * A, Dc a < 2 ^ w) (hB0_w : 2 ^ eBeta < 2 ^ w)
    (ha : aIdx < A) (ha_half : aIdx < 2 ^ (w - 1))
    (hg : gVal < 2 ^ eHigh) (hg_half : gVal < 2 ^ (w - 1)) (hbp : bp < w)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) (hwm : ∀ a, wm a < 2 ^ w)
    (hR_m : wm dvR = R) (hP0 : wm dvP0 = aIdx) (hB0 : wm dvB0 = 2 ^ eBeta)
    (hSc0 : wm dvScore0 = gVal) (hSc1 : wm dvScore1 = bp) (hP1 : wm dvP1 = 1)
    (hrem : 2 ^ eBeta * (132 * w + 824) + 126 ≤ rem) :
    let bitAt : ℕ → Bool := fun j => (Dc (R * aIdx + 2 ^ eBeta * gVal + j)).testBit bp
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hForRange dvE dvEBnd (eC 0) (eV dvB0) (mSeqList [
        hAssign dvTmp2 (eAnd (eShr (eDescr (eAdd (eAdd (eMul (eV dvR) (eV dvP0))
          (eMul (eV dvB0) (eV dvScore0))) (eV dvE))) (eV dvScore1)) (eC 1)),
        hIfZero (eV dvTmp2) .nop (hAssign dvP1 (eC 0))
      ])) wm om rem = some (wm', om, rem') ∧
      rem ≤ rem' + (2 ^ eBeta * (132 * w + 824) + 126) ∧
      (∀ a, wm' a < 2 ^ w) ∧
      wm' dvP1 = (if (List.range (2 ^ eBeta)).all (fun j => !bitAt j) then 1 else 0) ∧
      (∀ x, 32 ≤ x → x ∉ [dvE, dvEBnd, dvTmp2, dvP1] → wm' x = wm x) := by
  intro bitAt
  have hw1 : 1 ≤ w := by omega
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  set B0 := 2 ^ eBeta
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun m w' =>
    m ≤ B0 ∧ w' dvEBnd = B0 ∧ w' dvE = B0 - m ∧ (0 < m → w' dvE < B0) ∧
    w' dvP1 = (if (List.range (B0 - m)).all (fun j => !bitAt j) then 1 else 0) ∧
    (∀ x, 32 ≤ x → x ∉ [dvE, dvEBnd, dvTmp2, dvP1] → w' x = wm x)
  obtain ⟨wF, omF, rF, eF, hrF, hIF⟩ :=
    evalMemStmt_hForRange_run (R := R) (A := A) (u := u) (Dc := Dc) hw1
      dvE dvEBnd ⟨by decide, lt_of_lt_of_le (by decide) h2_12⟩
      ⟨by decide, lt_of_lt_of_le (by decide) h2_12⟩ (by decide)
      (eC 0) (eV dvB0) _ (132 * w + 650) (by decide) (by decide)
      trivial (ig2_varsIn h2_12) wm om rem 0 B0 hwm trivial (ig2_eC (by omega))
      (fun wm1 hm1 => ⟨trivial, ig2_eV ((hm1 _ (by decide) (by decide)).trans hB0)⟩)
      (Nat.zero_le _) hB0_w Inv
      (fun _ wa wb heq ⟨hmle, hb, he, hlt, hp1, hfr⟩ =>
        ⟨hmle, (heq _ (by decide)).symm.trans hb, (heq _ (by decide)).symm.trans he,
         fun hm => lt_of_eq_of_lt (heq dvE (by decide)).symm (hlt hm),
         (heq _ (by decide)).symm.trans hp1,
         fun x hx hn => (heq x hx).symm.trans (hfr x hx hn)⟩)
      (fun wb heq => by
        have hB : B0 - (B0 - 0) = 0 := by omega
        refine ⟨by omega, by rw [heq _ (by decide), Function.update_self],
          by rw [heq _ (by decide), Function.update_of_ne (by decide), Function.update_self, hB],
          fun hm => by
            rw [heq _ (by decide), Function.update_of_ne (by decide), Function.update_self]; omega,
          by rw [heq _ (by decide), Function.update_of_ne (by decide),
               Function.update_of_ne (by decide), hP1, hB]; rfl,
          fun x hx hn => by
            rw [heq x hx, Function.update_of_ne (fun h => hn (by simp [h])),
              Function.update_of_ne (fun h => hn (by simp [h]))]⟩)
      (fun _ _ ⟨_, hb, he, hlt, _, _⟩ => ⟨hb, he, hlt⟩)
      (fun m w' om' r' hm ⟨hmle, hb, he, hlt, hp1, hfr⟩ hw' hr' => by
        set j := B0 - m
        have hj_lt : j < B0 := he ▸ hlt hm
        have hev_b := ig2_fixed_bitExpr_ev h2_12 hR hRA_le hDcW ha ha_half hg hg_half hj_lt hbp
          ((hfr _ (by decide) (by decide)).trans hR_m)
          ((hfr _ (by decide) (by decide)).trans hP0)
          ((hfr _ (by decide) (by decide)).trans hB0)
          ((hfr _ (by decide) (by decide)).trans hSc0)
          he ((hfr _ (by decide) (by decide)).trans hSc1)
        obtain ⟨w1, r1, e1, hr1, hw1_lt, hv1, fr1⟩ :=
          ig2_assign R A Dc hw1 h2_12 u dvTmp2 om' r' hw' hev_b
            (by dsimp only [hExprCost]; linarith only [hr'])
        dsimp only [hExprCost] at hr1
        obtain ⟨w2, r2, e2, hr2, hw2_lt, fr2⟩ :=
          ig2_ifZero R A Dc hw1 h2_12 u .nop (hAssign dvP1 (eC 0)) om' r1 hw1_lt (ig2_eV hv1)
            (by dsimp only [hExprCost]; linarith only [hr', hr1])
        dsimp only [hExprCost] at hr2
        have hstep_all : (List.range (j + 1)).all (fun t => !bitAt t) =
            ((List.range j).all (fun t => !bitAt t) && !bitAt j) := by
          rw [List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
        have hm1 : B0 - (m - 1) = j + 1 := by omega
        by_cases hbj : bitAt j = false
        · have hbj' : (Dc (R * aIdx + 2 ^ eBeta * gVal + j)).testBit bp = false := hbj
          rw [hbj'] at e2; simp only [Bool.false_eq_true, ↓reduceIte] at e2
          have h2_e : w2 dvE = w' dvE :=
            (fr2 _ (by decide)).trans (fr1 _ (by decide) (by decide))
          have h2_eb : w2 dvEBnd = w' dvEBnd :=
            (fr2 _ (by decide)).trans (fr1 _ (by decide) (by decide))
          refine ⟨w2, om', r2, hMemStmt_seq_eq hw1 hw' e1 (e2.trans (ig2_nop _ _ _)),
            Nat.sub_le_iff_le_add.mpr (by linarith only [hr1, hr2]), h2_e, h2_eb, by omega,
            by rw [Function.update_of_ne (by decide), h2_eb, hb],
            by rw [Function.update_self, he, hm1],
            fun hm' => by rw [Function.update_self, he]; omega,
            by rw [Function.update_of_ne (by decide), fr2 _ (by decide),
                 fr1 _ (by decide) (by decide), hp1, hm1, hstep_all, hbj,
                 Bool.not_false, Bool.and_true],
            fun x hx hn => by
              rw [Function.update_of_ne (fun h => hn (by simp [h])), fr2 x hx,
                fr1 x hx (fun h => hn (by simp [h])), hfr x hx hn]⟩
        · have hbj' : bitAt j = true := Bool.eq_true_of_not_eq_false hbj
          have hbj'' : (Dc (R * aIdx + 2 ^ eBeta * gVal + j)).testBit bp = true := hbj'
          rw [hbj''] at e2; simp only [↓reduceIte, one_ne_zero] at e2
          obtain ⟨w3, r3, e3, hr3, _, hv3, fr3⟩ :=
            ig2_assign R A Dc hw1 h2_12 u dvP1 om' r2 hw2_lt (ig2_eC (c := 0) (by omega))
              (by dsimp only [hExprCost]; linarith only [hr', hr1, hr2])
          dsimp only [hExprCost] at hr3
          have h3_e : w3 dvE = w' dvE :=
            (fr3 _ (by decide) (by decide)).trans
              ((fr2 _ (by decide)).trans (fr1 _ (by decide) (by decide)))
          have h3_eb : w3 dvEBnd = w' dvEBnd :=
            (fr3 _ (by decide) (by decide)).trans
              ((fr2 _ (by decide)).trans (fr1 _ (by decide) (by decide)))
          refine ⟨w3, om', r3, hMemStmt_seq_eq hw1 hw' e1 (e2.trans e3),
            Nat.sub_le_iff_le_add.mpr (by linarith only [hr1, hr2, hr3]), h3_e, h3_eb, by omega,
            by rw [Function.update_of_ne (by decide), h3_eb, hb],
            by rw [Function.update_self, he, hm1],
            fun hm' => by rw [Function.update_self, he]; omega,
            by rw [Function.update_of_ne (by decide), hv3, hm1, hstep_all, hbj',
                 Bool.not_true, Bool.and_false]; rfl,
            fun x hx hn => by
              rw [Function.update_of_ne (fun h => hn (by simp [h])),
                fr3 x hx (fun h => hn (by simp [h])), fr2 x hx,
                fr1 x hx (fun h => hn (by simp [h])), hfr x hx hn]⟩)
      (by dsimp only [hExprCost]; rw [Nat.sub_zero,
            show 132 * w + 650 + 174 = 132 * w + 824 by omega]; linarith only [hrem])
  have homF : omF = om := evalMemStmt_hForRange_om_eq hw1 ig2_scanBody_nso eF
  subst omF
  have hrF' := Nat.sub_le_iff_le_add.mp hrF
  dsimp only [hExprCost] at hrF'
  rw [Nat.sub_zero, show 132 * w + 650 + 174 = 132 * w + 824 by omega] at hrF'
  rcases hIF with ⟨_, _, _, _, hF_p1, hF_fr⟩
  rw [Nat.sub_zero] at hF_p1
  exact ⟨wF, rF, eF, by linarith only [hrF'],
    (evalMemStmt_props w R A u Dc hw1 rem _ wm om wF om rF eF hwm).2, hF_p1, hF_fr⟩

private lemma ig2_fixed_emit {w R A u eBeta eHigh aIdx gVal bp hp0 : ℕ} {Dc : ℕ → ℕ}
    (hw : 12 ≤ w) (hR : R = 2 ^ (eBeta + eHigh)) (hRA_le : R * A ≤ 2 ^ w)
    (hDcW : ∀ a < R * A, Dc a < 2 ^ w) (hB0_half : 2 ^ eBeta < 2 ^ (w - 1))
    (h300 : 300 ≤ hp0) (hHpEnd : hp0 + 9 * 2 ^ eBeta < 2 ^ (w - 1))
    (ha : aIdx < A) (ha_half : aIdx < 2 ^ (w - 1))
    (hg : gVal < 2 ^ eHigh) (hg_half : gVal < 2 ^ (w - 1)) (hbp : bp < w)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) (hwm : ∀ a, wm a < 2 ^ w)
    (hR_m : wm dvR = R) (hP0 : wm dvP0 = aIdx) (hB0 : wm dvB0 = 2 ^ eBeta)
    (hSc0 : wm dvScore0 = gVal) (hSc1 : wm dvScore1 = bp)
    (hOP : wm dvS1OpsPtr = hp0) (hOL : wm dvS1OpsLen = 0)
    (hHp : wm dvHeap = hp0 + 7 * 2 ^ eBeta)
    (hrem : 2 ^ eBeta * (264 * w + 2574) + 126 ≤ rem) :
    let bitAt : ℕ → Bool := fun j => (Dc (R * aIdx + 2 ^ eBeta * gVal + j)).testBit bp
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hForRange dvE dvEBnd (eC 0) (eV dvB0) (mSeqList [
        hAssign dvTmp2 (eAnd (eShr (eDescr (eAdd (eAdd (eMul (eV dvR) (eV dvP0))
          (eMul (eV dvB0) (eV dvScore0))) (eV dvE))) (eV dvScore1)) (eC 1)),
        hPushOp1 (eC 1) (eV dvTmp2) (eV dvE) (eC 1)
      ])) wm om rem = some (wm', om, rem') ∧
      rem ≤ rem' + (2 ^ eBeta * (264 * w + 2574) + 126) ∧
      wm' dvHeap = hp0 + 9 * 2 ^ eBeta ∧
      SymOpsMem wm' hp0 (hp0 + 7 * 2 ^ eBeta) (hp0 + 9 * 2 ^ eBeta)
        ((List.finRange (2 ^ eBeta)).map fun low =>
          SymOp.repeatBlock 1 false (if bitAt low.val then 1 else 0) [(0 + low.val, 1)]) ∧
      (∀ x, 32 ≤ x →
        x ∉ [dvE, dvEBnd, dvTmp2, dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
        (x < hp0 ∨ hp0 + 9 * 2 ^ eBeta ≤ x) → wm' x = wm x) := by
  intro bitAt
  have hw1 : 1 ≤ w := by omega
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ']; congr 1; omega
  set B0 := 2 ^ eBeta
  let opsPref : ℕ → List SymOp := fun t =>
    (List.range t).map fun j => SymOp.repeatBlock 1 false (if bitAt j then 1 else 0) [(j, 1)]
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun m w' =>
    m ≤ B0 ∧ w' dvEBnd = B0 ∧ w' dvE = B0 - m ∧ (0 < m → w' dvE < B0) ∧
    w' dvS1OpsLen = B0 - m ∧ w' dvHeap = hp0 + 7 * B0 + 2 * (B0 - m) ∧
    SymOpsMem w' hp0 (hp0 + 7 * B0) (hp0 + 7 * B0 + 2 * (B0 - m)) (opsPref (B0 - m)) ∧
    (∀ x, 32 ≤ x →
      x ∉ [dvE, dvEBnd, dvTmp2, dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
      (x < hp0 ∨ hp0 + 7 * B0 + 2 * (B0 - m) ≤ x) → w' x = wm x)
  obtain ⟨wF, omF, rF, eF, hrF, hIF⟩ :=
    evalMemStmt_hForRange_run (R := R) (A := A) (u := u) (Dc := Dc) hw1
      dvE dvEBnd ⟨by decide, lt_of_lt_of_le (by decide) h2_12⟩
      ⟨by decide, lt_of_lt_of_le (by decide) h2_12⟩ (by decide)
      (eC 0) (eV dvB0) _ (264 * w + 2400) (by decide) (by decide)
      trivial (ig2_varsIn h2_12) wm om rem 0 B0 hwm trivial (ig2_eC (by omega))
      (fun wm1 hm1 => ⟨trivial, ig2_eV ((hm1 _ (by decide) (by decide)).trans hB0)⟩)
      (Nat.zero_le _) (by omega) Inv
      (fun _ wa wb heq ⟨hmle, hb, he, hlt, hol, hhp, hsym, hfr⟩ =>
        ⟨hmle, (heq _ (by decide)).symm.trans hb, (heq _ (by decide)).symm.trans he,
         fun hm => lt_of_eq_of_lt (heq dvE (by decide)).symm (hlt hm),
         (heq _ (by decide)).symm.trans hol, (heq _ (by decide)).symm.trans hhp,
         symOpsMem_frame hsym (fun x hx1 _ => (heq x (by omega)).symm)
           (fun x hx1 _ => (heq x (by omega)).symm),
         fun x hx hn hrg => (heq x hx).symm.trans (hfr x hx hn hrg)⟩)
      (fun wb heq => by
        have hB : B0 - (B0 - 0) = 0 := by omega
        refine ⟨by omega, by rw [heq _ (by decide), Function.update_self],
          by rw [heq _ (by decide), Function.update_of_ne (by decide), Function.update_self, hB],
          fun hm => by
            rw [heq _ (by decide), Function.update_of_ne (by decide), Function.update_self]; omega,
          by rw [heq _ (by decide), Function.update_of_ne (by decide),
               Function.update_of_ne (by decide), hOL, hB],
          by rw [heq _ (by decide), Function.update_of_ne (by decide),
               Function.update_of_ne (by decide), hHp, hB, Nat.mul_zero, Nat.add_zero],
          by rw [hB]; exact symOpsMem_nil _ _ _ _,
          fun x hx hn _ => by
            rw [heq x hx, Function.update_of_ne (fun h => hn (by simp [h])),
              Function.update_of_ne (fun h => hn (by simp [h]))]⟩)
      (fun _ _ ⟨_, hb, he, hlt, _, _, _, _⟩ => ⟨hb, he, hlt⟩)
      (fun m w' om' r' hm ⟨hmle, hb, he, hlt, hol, hhp, hsym, hfr⟩ hw' hr' => by
        set j := B0 - m
        have hj_lt : j < B0 := he ▸ hlt hm
        have hfv : ∀ s, 32 ≤ s → s < 300 →
            s ∉ [dvE, dvEBnd, dvTmp2, dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
            w' s = wm s := fun s h1 h2 h3 => hfr s h1 h3 (Or.inl (lt_of_lt_of_le h2 h300))
        have hev_b := ig2_fixed_bitExpr_ev h2_12 hR hRA_le hDcW ha ha_half hg hg_half hj_lt hbp
          ((hfv _ (by decide) (by decide) (by decide)).trans hR_m)
          ((hfv _ (by decide) (by decide) (by decide)).trans hP0)
          ((hfv _ (by decide) (by decide) (by decide)).trans hB0)
          ((hfv _ (by decide) (by decide) (by decide)).trans hSc0)
          he ((hfv _ (by decide) (by decide) (by decide)).trans hSc1)
        obtain ⟨w1, r1, e1, hr1, hw1_lt, hv1, fr1⟩ :=
          ig2_assign R A Dc hw1 h2_12 u dvTmp2 om' r' hw' hev_b
            (by dsimp only [hExprCost]; linarith only [hr'])
        dsimp only [hExprCost] at hr1
        have hlen_j : (opsPref j).length = j := by simp [opsPref]
        have h1_sym : SymOpsMem w1 hp0 (hp0 + 7 * B0) (hp0 + 7 * B0 + 2 * j) (opsPref j) :=
          symOpsMem_frame hsym
            (fun x hx1 _ => fr1 x (by omega)
              (ne_of_gt (lt_of_lt_of_le (b := 300) (by decide) (by omega))))
            (fun x hx1 _ => fr1 x (by omega)
              (ne_of_gt (lt_of_lt_of_le (b := 300) (by decide) (by omega))))
        have h1_e : w1 dvE = j := (fr1 _ (by decide) (by decide)).trans he
        have h1_op : w1 dvS1OpsPtr = hp0 :=
          (fr1 _ (by decide) (by decide)).trans
            ((hfv _ (by decide) (by decide) (by decide)).trans hOP)
        have h1_ol : w1 dvS1OpsLen = (opsPref j).length :=
          ((fr1 _ (by decide) (by decide)).trans hol).trans hlen_j.symm
        have h1_hp : w1 dvHeap = hp0 + 7 * B0 + 2 * j :=
          (fr1 _ (by decide) (by decide)).trans hhp
        have ht_w : (if bitAt j then 1 else 0) < 2 ^ w := by split_ifs <;> omega
        obtain ⟨w2, r2, e2, hr2, h2_ol, h2_hp, h2_sym, fr2⟩ :=
          evalMemStmt_hPushOp1_symOp (R := R) (A := A) (u := u) (Dc := Dc) (om := om') (rem := r1)
            (hpLo := hp0 + 7 * B0) (preOps := opsPref j)
            (cE := eC 1) (tE := eV dvTmp2) (o0E := eV dvE) (s0E := eC 1)
            (by omega) (by omega) (by rw [hlen_j]; omega) (by omega) (by omega)
            (by rw [hlen_j]; omega) hw1_lt h1_op h1_ol h1_hp h1_sym
            (by decide) (by decide) (by decide) (by decide)
            trivial (ig2_varsIn h2_12) (ig2_varsIn h2_12) trivial
            (fun _ _ => ⟨trivial, ig2_eC (by omega)⟩)
            (fun _ hm' => ig2_push_var (by omega) (by omega) hv1 hm')
            (fun _ hm' => ig2_push_var (by omega) (by omega) h1_e hm')
            (fun _ _ => ⟨trivial, ig2_eC (by omega)⟩)
            (by omega) ht_w
            (by dsimp only [pushOpHdrCost, hExprCost]; linarith only [hr', hr1])
        have hr2' := Nat.sub_le_iff_le_add.mp hr2; clear hr2
        dsimp only [pushOpHdrCost, hExprCost] at hr2'
        have hm1 : B0 - (m - 1) = j + 1 := by omega
        have h2_e : w2 dvE = w' dvE :=
          (fr2 _ (by decide) (by decide) (Or.inl (lt_of_lt_of_le (b := 300) (by decide) (by omega)))
            (Or.inl (lt_of_lt_of_le (b := 300) (by decide) (by omega)))).trans
            (fr1 _ (by decide) (by decide))
        have h2_eb : w2 dvEBnd = w' dvEBnd :=
          (fr2 _ (by decide) (by decide) (Or.inl (lt_of_lt_of_le (b := 300) (by decide) (by omega)))
            (Or.inl (lt_of_lt_of_le (b := 300) (by decide) (by omega)))).trans
            (fr1 _ (by decide) (by decide))
        have hops_succ : opsPref (j + 1) = opsPref j ++
            [SymOp.repeatBlock 1 false (if bitAt j then 1 else 0) [(j, 1)]] := by
          simp [opsPref, List.range_succ, List.map_append]
        have hhp_eq : hp0 + 7 * B0 + 2 * j + 2 = hp0 + 7 * B0 + 2 * (j + 1) := by omega
        refine ⟨w2, om', r2, hMemStmt_seq_eq hw1 hw' e1 e2,
          Nat.sub_le_iff_le_add.mpr (by linarith only [hr1, hr2']), h2_e, h2_eb, by omega,
          by rw [Function.update_of_ne (by decide), h2_eb, hb],
          by rw [Function.update_self, he, hm1],
          fun hm' => by rw [Function.update_self, he]; omega,
          by rw [Function.update_of_ne (by decide), h2_ol, hlen_j, hm1],
          by rw [Function.update_of_ne (by decide), h2_hp, hm1, hhp_eq],
          by rw [hm1, hops_succ, ← hhp_eq]
             exact symOpsMem_frame h2_sym
               (fun x hx1 _ => Function.update_of_ne
                 (ne_of_gt (lt_of_lt_of_le (b := 300) (by decide) (by omega))) _ _)
               (fun x hx1 _ => Function.update_of_ne
                 (ne_of_gt (lt_of_lt_of_le (b := 300) (by decide) (by omega))) _ _),
          fun x hx hn hrg => by
            rw [hm1] at hrg
            rw [Function.update_of_ne (fun h => hn (by simp [h]))]
            exact (fr2 x hx (ig2_not_mem_sub hn) (by rw [hlen_j]; omega) (by omega)).trans
              ((fr1 x hx (fun h => hn (by simp [h]))).trans (hfr x hx hn (by omega)))⟩)
      (by dsimp only [hExprCost]; rw [Nat.sub_zero,
            show 264 * w + 2400 + 174 = 264 * w + 2574 by omega]; linarith only [hrem])
  have homF : omF = om := evalMemStmt_hForRange_om_eq hw1 ig2_emitBody_nso eF
  subst omF
  have hrF' := Nat.sub_le_iff_le_add.mp hrF
  dsimp only [hExprCost] at hrF'
  rw [Nat.sub_zero, show 264 * w + 2400 + 174 = 264 * w + 2574 by omega] at hrF'
  rcases hIF with ⟨_, _, _, _, _, hF_hp, hF_sym, hF_fr⟩
  rw [Nat.sub_zero] at hF_hp hF_sym hF_fr
  have h9 : hp0 + 7 * B0 + 2 * B0 = hp0 + 9 * B0 := by omega
  have hops_eq : opsPref B0 = (List.finRange B0).map fun low =>
      SymOp.repeatBlock 1 false (if bitAt low.val then 1 else 0) [(0 + low.val, 1)] := by
    apply List.ext_getElem
    · simp [opsPref]
    · intro i h1 h2
      simp [opsPref]
  rw [h9] at hF_hp hF_sym hF_fr
  rw [hops_eq] at hF_sym
  exact ⟨wF, rF, eF, by linarith only [hrF'], hF_hp, hF_sym, hF_fr⟩

lemma evalMemStmt_hEmitInitInPinFixed_ge4w {M w R A u eBeta eHigh eu L : ℕ}
    {Dc : ℕ → ℕ} (hw : 12 ≤ w) (hL : 1 ≤ L) (h2Lw : 2 ^ L < 2 ^ (w - 1))
    (hE : eBeta + eHigh + eu = L) (hR : R = 2 ^ (eBeta + eHigh)) (_hu : u = 2 ^ eu)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ M / 2)
    (C : ModelTransfer.B2Circuit (M / 2)) (DcFin : Fin (2 ^ (eBeta + eHigh) * A) → ℕ)
    (hDcEq : ∀ a : Fin (2 ^ (eBeta + eHigh) * A), Dc a.val = DcFin a)
    (hDcW : ∀ a < R * A, Dc a < 2 ^ w)
    (hNHalf : M / 2 < 2 ^ (w - 1)) (hRA_le : R * A ≤ 2 ^ w)
    {k : Fin (M / 2)} (hk4 : 4 * w ≤ k.val)
    (hwu : wireUses C ⟨k.val, by omega⟩ ≠ [])
    (gFin : Fin (2 ^ eHigh))
    {opsP numPos posIdx hp0 nIn : ℕ} {wm om : ℕ → ℕ} {rem : ℕ}
    (h300 : 300 ≤ opsP) (hPos : posIdx < numPos) (hOpsHp : opsP + 4 * numPos ≤ hp0)
    (hHpEnd : hp0 + 9 * 2 ^ eBeta < 2 ^ (w - 1))
    (hwm : ∀ a, wm a < 2 ^ w)
    (hI : wm dvI = k.val) (hScore0 : wm dvScore0 = gFin.val)
    (hW : wm dvW = w) (hA : wm dvA = A)
    (hB0 : wm dvB0 = 2 ^ eBeta) (hR_m : wm dvR = R)
    (hNP : wm dvCurNumPos = numPos) (hOpsP : wm dvCurOpsPtr = opsP)
    (hQ : wm dvQ = posIdx) (hHp : wm dvHeap = hp0) (hTot : wm dvS1Tot = nIn)
    (hnone : traceBitSlotInfo w A (2 ^ eu) L k.val = none)
    (hrem : emitInitInPinFixedCost (if k.val < (4 + A) * w then 2 ^ eBeta else 0) w ≤ rem) :
    let pos : (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).Pos :=
      ((.inPin k, 0), (finVecEquiv eHigh).symm gFin)
    let p := pairedInitProgAt M w eBeta eHigh eu A L hL hfit C DcFin pos
      (pullSlotOffsets eBeta eHigh eu w A L hL hfit C pos)
    let row := opsP + 4 * posIdx
    ∃ wm' rem',
      evalMemStmt w R A u Dc hEmitInitInPinFixed wm om rem = some (wm', om, rem') ∧
      rem - emitInitInPinFixedCost (if k.val < (4 + A) * w then 2 ^ eBeta else 0) w ≤ rem' ∧
      wm' row = nIn ∧ wm' (row + 1) = p.numHid ∧
      wm' (row + 2) = hp0 ∧ wm' (row + 3) = p.ops.length ∧
      hp0 + 7 * p.ops.length ≤ wm' dvHeap ∧
      wm' dvHeap ≤ hp0 + 9 * p.ops.length ∧
      SymOpsMem wm' hp0 (opsP + 4 * numPos) (wm' dvHeap) p.ops ∧
      (∀ x, 32 ≤ x →
        x ∉ [dvS1MaxA, dvS1MaxWc, dvS1OpsPtr, dvS1OpsLen, dvHeap, dvTmpD, dvTmpA, dvTmpB,
          dvTmpC, dvTmpE, dvTmpF, dvJ, dvJBnd, dvP0, dvP1, dvScore1, dvE, dvEBnd,
          dvTmp2, dvTmp3, dvTmp7, dvTmp8, dvAcc2] →
        (x < row ∨ row + 4 ≤ x) → (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro pos p row
  have hw1 : 1 ≤ w := by omega
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hRow300 : 300 ≤ row := by dsimp only [row]; omega
  have hRowHp : row + 4 ≤ hp0 := by dsimp only [row]; omega
  have hB0_half : 2 ^ eBeta < 2 ^ (w - 1) :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) h2Lw
  have hB0_1 : 1 ≤ 2 ^ eBeta := Nat.one_le_two_pow
  have hHp9 : hp0 + 9 < 2 ^ (w - 1) := by omega
  have h4Aw_le : (4 + A) * w ≤ M / 2 := le_trans (Nat.le_add_right _ _) hfit
  have h4Aw_half : (4 + A) * w < 2 ^ (w - 1) := lt_of_le_of_lt h4Aw_le hNHalf
  have h4w_le : 4 * w ≤ (4 + A) * w := Nat.mul_le_mul_right w (by omega)
  have hw_half : w < 2 ^ (w - 1) := by omega
  have h4A_le : 4 + A ≤ (4 + A) * w := Nat.le_mul_of_pos_right _ (by omega)
  have hA_half : A < 2 ^ (w - 1) := by omega
  have hk_half : k.val < 2 ^ (w - 1) := lt_trans k.isLt hNHalf
  have hg_half : gFin.val < 2 ^ (w - 1) :=
    lt_trans gFin.isLt (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) h2Lw)
  have hSOff := ig2_inPin_sOff (eBeta := eBeta) (eHigh := eHigh) hL hfit C k hwu gFin
  have hcost_lo : 2000 * w + 5000 ≤
      emitInitInPinFixedCost (if k.val < (4 + A) * w then 2 ^ eBeta else 0) w := by
    dsimp only [emitInitInPinFixedCost]; rw [Nat.add_assoc]; exact Nat.le_add_left _ _
  have hrem_lo : 2000 * w + 5000 ≤ rem := le_trans hcost_lo hrem
  obtain ⟨w0, r0, e0, hr0, hw0_lt, fr0⟩ :=
    ig2_ifZero R A Dc hw1 h2_12 u ig2_sFxGe4w ig2_sFxLt4w om rem hwm
      (evalHExpr_ult (ig2_eV hI)
        (evalHExpr_mul (ig2_eC (c := 4) (by omega)) (ig2_eV hW) (by omega) hw_half))
      (by dsimp only [hExprCost]; linarith only [hrem_lo])
  dsimp only [hExprCost] at hr0
  have hnk4 : ¬ k.val < 4 * w := by omega
  rw [if_neg hnk4, if_pos rfl] at e0
  obtain ⟨w1, r1, e1, hr1, hw1_lt, fr1⟩ :=
    ig2_ifZero R A Dc hw1 h2_12 u (ig2_sAlloc1P1 0) ig2_sFxDescr om r0 hw0_lt
      (evalHExpr_ult (ig2_eV ((fr0 _ (by decide)).trans hI))
        (evalHExpr_mul
          (evalHExpr_add (ig2_eC (c := 4) (by omega)) (ig2_eV ((fr0 _ (by decide)).trans hA))
            (by omega))
          (ig2_eV ((fr0 _ (by decide)).trans hW)) (by omega) hw_half))
      (by dsimp only [hExprCost]; linarith only [hrem_lo, hr0])
  dsimp only [hExprCost] at hr1
  have hk1 : ∀ x, 32 ≤ x → w1 x = wm x := fun x hx => (fr1 x hx).trans (fr0 x hx)
  by_cases hkA : k.val < (4 + A) * w
  · rw [if_pos hkA, if_neg (by decide)] at e1
    rw [if_pos hkA] at hrem ⊢
    set aIdx := (k.val - 4 * w) / w
    set bp := w - 1 - (k.val - 4 * w) % w
    have ha_lt : aIdx < A := by
      refine Nat.div_lt_of_lt_mul ?_
      have : (4 + A) * w = 4 * w + w * A := by ring
      omega
    have hmod_lt : (k.val - 4 * w) % w < w := Nat.mod_lt _ (by omega)
    have hbp_lt : bp < w := by dsimp only [bp]; omega
    have hcost_se : 2 ^ eBeta * (132 * w + 824) + 2 ^ eBeta * (264 * w + 2574) +
        (2000 * w + 5000) ≤ emitInitInPinFixedCost (2 ^ eBeta) w := by
      dsimp only [emitInitInPinFixedCost]
      rw [← Nat.mul_add, Nat.add_assoc (2 ^ eBeta * (1000 * w + 5000))]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (ig2_fx_cost_se w)) _
    have hcost_s : 2 ^ eBeta * (132 * w + 824) + (2000 * w + 5000) ≤
        emitInitInPinFixedCost (2 ^ eBeta) w := by
      dsimp only [emitInitInPinFixedCost]
      rw [Nat.add_assoc (2 ^ eBeta * (1000 * w + 5000))]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (ig2_fx_cost_s w)) _
    have hrem_s : 2 ^ eBeta * (132 * w + 824) + (2000 * w + 5000) ≤ rem :=
      le_trans hcost_s hrem
    have hrem_se : 2 ^ eBeta * (132 * w + 824) + 2 ^ eBeta * (264 * w + 2574) +
        (2000 * w + 5000) ≤ rem := le_trans hcost_se hrem
    obtain ⟨w2, r2, e2, hr2, hw2_lt, hv2, fr2⟩ :=
      ig2_assign R A Dc hw1 h2_12 u dvP0 om r1 hw1_lt
        (evalHExpr_div
          (evalHExpr_sub (ig2_eV ((hk1 _ (by decide)).trans hI))
            (evalHExpr_mul (ig2_eC (c := 4) (by omega)) (ig2_eV ((hk1 _ (by decide)).trans hW))
              (by omega) hw_half)
            (by omega) (by omega) hk4)
          (ig2_eV ((hk1 _ (by decide)).trans hW)) (by omega) (by omega) (by omega))
        (by dsimp only [hExprCost]; linarith only [hrem_lo, hr0, hr1])
    dsimp only [hExprCost] at hr2
    have h2_i : w2 dvI = k.val :=
      (fr2 _ (by decide) (by decide)).trans ((hk1 _ (by decide)).trans hI)
    have h2_w : w2 dvW = w := (fr2 _ (by decide) (by decide)).trans ((hk1 _ (by decide)).trans hW)
    obtain ⟨w3, r3, e3, hr3, hw3_lt, hv3, fr3⟩ :=
      ig2_assign R A Dc hw1 h2_12 u dvScore1 om r2 hw2_lt
        (evalHExpr_sub
          (evalHExpr_sub (ig2_eV h2_w) (ig2_eC (c := 1) (by omega))
            (by omega) (by omega) (by omega))
          (evalHExpr_mod
            (evalHExpr_sub (ig2_eV h2_i)
              (evalHExpr_mul (ig2_eC (c := 4) (by omega)) (ig2_eV h2_w) (by omega) hw_half)
              (by omega) (by omega) hk4)
            (ig2_eV h2_w) (by omega) (by omega) (by omega))
          (by omega) (by omega) (by omega))
        (by dsimp only [hExprCost]; linarith only [hrem_lo, hr0, hr1, hr2])
    dsimp only [hExprCost] at hr3
    obtain ⟨w4, r4, e4, hr4, hw4_lt, hv4, fr4⟩ :=
      ig2_assign R A Dc hw1 h2_12 u dvP1 om r3 hw3_lt (ig2_eC (c := 1) (by omega))
        (by dsimp only [hExprCost]; linarith only [hrem_lo, hr0, hr1, hr2, hr3])
    dsimp only [hExprCost] at hr4
    have hk4' : ∀ x, 32 ≤ x → x ∉ [dvP0, dvScore1, dvP1] → w4 x = wm x := fun x hx hn =>
      (fr4 x hx (fun h => hn (by simp [h]))).trans
        ((fr3 x hx (fun h => hn (by simp [h]))).trans
          ((fr2 x hx (fun h => hn (by simp [h]))).trans (hk1 x hx)))
    have h4_p0 : w4 dvP0 = aIdx :=
      (fr4 _ (by decide) (by decide)).trans ((fr3 _ (by decide) (by decide)).trans hv2)
    have h4_sc1 : w4 dvScore1 = bp := (fr4 _ (by decide) (by decide)).trans hv3
    obtain ⟨w5, r5, e5, hr5, hw5_lt, h5_p1, fr5⟩ :=
      ig2_fixed_scan (u := u) hw hR hRA_le hDcW (by omega) ha_lt (by omega)
        gFin.isLt hg_half hbp_lt om r4 hw4_lt
        ((hk4' _ (by decide) (by decide)).trans hR_m) h4_p0
        ((hk4' _ (by decide) (by decide)).trans hB0)
        ((hk4' _ (by decide) (by decide)).trans hScore0) h4_sc1 hv4
        (by linarith only [hrem_s, hr0, hr1, hr2, hr3, hr4])
    obtain ⟨w6, r6, e6, hr6, hw6_lt, fr6⟩ :=
      ig2_ifZero R A Dc hw1 h2_12 u ig2_sFxEmit (ig2_sAlloc1P1 0) om r5 hw5_lt (ig2_eV h5_p1)
        (by dsimp only [hExprCost]; linarith only [hrem_s, hr0, hr1, hr2, hr3, hr4, hr5])
    dsimp only [hExprCost] at hr6
    have hk6 : ∀ x, 32 ≤ x → x ∉ [dvP0, dvScore1, dvP1, dvE, dvEBnd, dvTmp2] → w6 x = wm x :=
      fun x hx hn => (fr6 x hx).trans
        ((fr5 x hx (ig2_not_mem_sub hn)).trans (hk4' x hx (ig2_not_mem_sub hn)))
    let bitAt : ℕ → Bool := fun j => (Dc (R * aIdx + 2 ^ eBeta * gFin.val + j)).testBit bp
    have hbit_eq : ∀ low : Fin (2 ^ eBeta),
        pairedInputFixedBit M w eBeta eHigh (2 ^ eu) A L DcFin low gFin k = bitAt low.val := by
      intro low
      dsimp only [pairedInputFixedBit, bitAt]
      rw [if_neg (by omega), if_pos hkA]
      set i := (splitProcEquiv eBeta eHigh).symm (low, gFin)
      have hi_val : i.val = low.val + 2 ^ eBeta * gFin.val := rfl
      have hi_lt : i.val + 2 ^ (eBeta + eHigh) * aIdx < 2 ^ (eBeta + eHigh) * A := by
        have h1 := Nat.mul_le_mul_left (2 ^ (eBeta + eHigh)) (Nat.succ_le_of_lt ha_lt)
        rw [Nat.mul_succ] at h1; have := i.isLt; omega
      rw [dif_pos hi_lt, ← hDcEq]
      congr 2; dsimp only [aIdx]; rw [hi_val, hR]; ring
    have hall_eq : allFixedZeroAt M w eBeta eHigh eu A L DcFin gFin k =
        (List.range (2 ^ eBeta)).all (fun j => !bitAt j) := by
      apply Bool.eq_iff_iff.mpr
      simp only [allFixedZeroAt, List.all_eq_true, List.mem_finRange, true_implies,
        List.mem_range, hbit_eq]
      exact ⟨fun h j hj => h ⟨j, hj⟩, fun h low => h low.val low.isLt⟩
    by_cases haz : (List.range (2 ^ eBeta)).all (fun j => !bitAt j) = true
    · have haz' : (List.range (2 ^ eBeta)).all
          (fun j => !(Dc (R * aIdx + 2 ^ eBeta * gFin.val + j)).testBit bp) = true := haz
      rw [if_pos haz', if_neg (by decide)] at e6
      obtain ⟨w7, r7, e7, hr7, h7_hp, h7_r0, h7_r1, h7_r2, h7_r3, h7_sym, fr7⟩ :=
        ig2_alloc1_push1 (R := R) (A := A) (u := u) (Dc := Dc) hw 0 om r6
          h300 hPos hOpsHp hHp9 (by omega) (by omega) hw6_lt
          ((hk6 _ (by decide) (by decide)).trans hB0)
          ((hk6 _ (by decide) (by decide)).trans hNP)
          ((hk6 _ (by decide) (by decide)).trans hOpsP)
          ((hk6 _ (by decide) (by decide)).trans hQ)
          ((hk6 _ (by decide) (by decide)).trans hHp)
          ((hk6 _ (by decide) (by decide)).trans hTot)
          (by linarith only [hrem_s, hr0, hr1, hr2, hr3, hr4, hr5, hr6])
      have hp_eq : p = ⟨(pullSlotOffsets eBeta eHigh eu w A L hL hfit C pos).nIn,
          0, initLib, [], [.repeatBlock (2 ^ eBeta) false 0 [(0, 1)]]⟩ := by
        refine ig2_prog_eq_of_lane (.inPin k) gFin ?_
        dsimp only [pairedInitProgAt]
        rw [if_pos rfl, dif_pos hwu, hnone]; dsimp only
        rw [Equiv.apply_symm_apply, hSOff,
          if_neg (show ¬ (k.val < 4 * w ∧ k.val / w = 3 ∧ w - 1 - k.val % w < eBeta) from
            fun h => Nat.not_lt_of_ge hk4 h.1),
          if_pos ⟨hk4, hkA⟩, hall_eq, if_pos haz]
      refine ⟨w7, r7, e0.trans (e1.trans (hMemStmt_seq_eq hw1 hw1_lt e2
          (hMemStmt_seq_eq hw1 hw2_lt e3 (hMemStmt_seq_eq hw1 hw3_lt e4
            (hMemStmt_seq_eq hw1 hw4_lt e5 (e6.trans e7)))))),
        Nat.sub_le_iff_le_add.mpr
          (by linarith only [hcost_s, hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7]),
        h7_r0, by rw [hp_eq]; exact h7_r1, h7_r2, by rw [hp_eq]; exact h7_r3,
        by rw [hp_eq, h7_hp]; simp, by rw [hp_eq, h7_hp]; simp,
        by rw [hp_eq, h7_hp]; exact h7_sym,
        fun x hx hn hro hhp => by
          rw [h7_hp] at hhp
          exact (fr7 x hx (ig2_fx_sub_a1p1 hn) hro hhp).trans (hk6 x hx (ig2_fx_sub_ge hn).1)⟩
    · have haz' : (List.range (2 ^ eBeta)).all
          (fun j => !(Dc (R * aIdx + 2 ^ eBeta * gFin.val + j)).testBit bp) ≠ true := haz
      rw [if_neg haz', if_pos rfl] at e6
      obtain ⟨w7, r7, e7, hr7, hw7_lt, hv7, fr7⟩ :=
        ig2_assign R A Dc hw1 h2_12 u dvS1MaxA om r6 hw6_lt (ig2_eC (c := 0) (by omega))
          (by dsimp only [hExprCost]; linarith only [hrem_s, hr0, hr1, hr2, hr3, hr4, hr5, hr6])
      dsimp only [hExprCost] at hr7
      obtain ⟨w8, r8, e8, hr8, hw8_lt, hv8, fr8⟩ :=
        ig2_assign R A Dc hw1 h2_12 u dvS1MaxWc om r7 hw7_lt
          (ig2_eV ((fr7 _ (by decide) (by decide)).trans
            ((hk6 _ (by decide) (by decide)).trans hB0)))
          (by
            dsimp only [hExprCost]
            linarith only [hrem_s, hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7])
      dsimp only [hExprCost] at hr8
      have hk78 : ∀ x, 32 ≤ x → x ∉ [dvS1MaxA, dvS1MaxWc] → w8 x = w6 x := fun x hx hn =>
        (fr8 x hx (fun h => hn (by simp [h]))).trans (fr7 x hx (fun h => hn (by simp [h])))
      obtain ⟨w9, r9, e9, hr9, h9_op, h9_ol, h9_hp, _, _, _, h9_r0, h9_r1, h9_r2, h9_r3, _,
          fr9⟩ :=
        evalMemStmt_hAllocOpsRow (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r8)
          hw h300 hPos hOpsHp (by omega) hw8_lt
          ((hk78 _ (by decide) (by decide)).trans ((hk6 _ (by decide) (by decide)).trans hNP))
          ((hk78 _ (by decide) (by decide)).trans ((hk6 _ (by decide) (by decide)).trans hOpsP))
          ((hk78 _ (by decide) (by decide)).trans ((hk6 _ (by decide) (by decide)).trans hQ))
          ((hk78 _ (by decide) (by decide)).trans ((hk6 _ (by decide) (by decide)).trans hHp))
          ((hk78 _ (by decide) (by decide)).trans ((hk6 _ (by decide) (by decide)).trans hTot))
          ((fr8 _ (by decide) (by decide)).trans hv7) hv8
          (by dsimp only [allocOpsRowCost]
              linarith only [hrem_s, hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8])
      have hr9' := Nat.sub_le_iff_le_add.mp hr9; clear hr9
      dsimp only [allocOpsRowCost] at hr9'
      have hw9_lt := (evalMemStmt_props w R A u Dc hw1 r8 _ w8 om w9 om r9 e9 hw8_lt).2
      have hk9_6 : ∀ x, 32 ≤ x →
          x ∉ [dvS1MaxA, dvS1MaxWc, dvS1OpsPtr, dvS1OpsLen, dvHeap, dvTmpD] →
          (x < row ∨ row + 4 ≤ x) → w9 x = w6 x := fun x hx hn hro =>
        (fr9 x hx (ig2_not_mem_sub hn) hro).trans (hk78 x hx (ig2_not_mem_sub hn))
      have h9v : ∀ s, 32 ≤ s → s < 300 →
          s ∉ [dvS1MaxA, dvS1MaxWc, dvS1OpsPtr, dvS1OpsLen, dvHeap, dvTmpD] →
          w9 s = w6 s := fun s h1 h2 h3 => hk9_6 s h1 h3 (Or.inl (lt_of_lt_of_le h2 hRow300))
      have h6_p0 : w6 dvP0 = aIdx :=
        (fr6 _ (by decide)).trans ((fr5 _ (by decide) (by decide)).trans h4_p0)
      have h6_sc1 : w6 dvScore1 = bp :=
        (fr6 _ (by decide)).trans ((fr5 _ (by decide) (by decide)).trans h4_sc1)
      obtain ⟨w10, r10, e10, hr10, h10_hp, h10_sym, fr10⟩ :=
        ig2_fixed_emit (u := u) hw hR hRA_le hDcW hB0_half
          (le_trans h300 (le_trans (Nat.le_add_right _ _) hOpsHp)) hHpEnd
          ha_lt (lt_trans ha_lt hA_half) gFin.isLt hg_half hbp_lt om r9 hw9_lt
          ((h9v _ (by decide) (by decide) (by decide)).trans
            ((hk6 _ (by decide) (by decide)).trans hR_m))
          ((h9v _ (by decide) (by decide) (by decide)).trans h6_p0)
          ((h9v _ (by decide) (by decide) (by decide)).trans
            ((hk6 _ (by decide) (by decide)).trans hB0))
          ((h9v _ (by decide) (by decide) (by decide)).trans
            ((hk6 _ (by decide) (by decide)).trans hScore0))
          ((h9v _ (by decide) (by decide) (by decide)).trans h6_sc1)
          h9_op h9_ol h9_hp
          (by linarith only [hrem_se, hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9'])
      have hp_eq : p = ⟨(pullSlotOffsets eBeta eHigh eu w A L hL hfit C pos).nIn,
          0, initLib, [], (List.finRange (2 ^ eBeta)).map fun low =>
            SymOp.repeatBlock 1 false (if bitAt low.val then 1 else 0) [(0 + low.val, 1)]⟩ := by
        refine ig2_prog_eq_of_lane (.inPin k) gFin ?_
        dsimp only [pairedInitProgAt]
        rw [if_pos rfl, dif_pos hwu, hnone]; dsimp only
        rw [Equiv.apply_symm_apply, hSOff,
          if_neg (show ¬ (k.val < 4 * w ∧ k.val / w = 3 ∧ w - 1 - k.val % w < eBeta) from
            fun h => Nat.not_lt_of_ge hk4 h.1),
          if_pos ⟨hk4, hkA⟩, hall_eq, if_neg haz]
        simp only [hbit_eq]
      have hkr : ∀ j < 4, w10 (row + j) = w9 (row + j) := fun j hj => by
        have hrj : 300 ≤ row + j := le_trans hRow300 (Nat.le_add_right _ j)
        exact fr10 (row + j) (le_trans (by decide) hrj)
          (ig2_not_mem ig2_emit_clob_lt300 hrj)
          (Or.inl (lt_of_lt_of_le (Nat.add_lt_add_left hj row) hRowHp))
      refine ⟨w10, r10, e0.trans (e1.trans (hMemStmt_seq_eq hw1 hw1_lt e2
          (hMemStmt_seq_eq hw1 hw2_lt e3 (hMemStmt_seq_eq hw1 hw3_lt e4
            (hMemStmt_seq_eq hw1 hw4_lt e5 (e6.trans (hMemStmt_seq_eq hw1 hw6_lt e7
              (hMemStmt_seq_eq hw1 hw7_lt e8 (hMemStmt_seq_eq hw1 hw8_lt e9 e10))))))))),
        Nat.sub_le_iff_le_add.mpr
          (by linarith only [hcost_se, hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9', hr10]),
        (hkr 0 (by omega)).trans h9_r0, by rw [hp_eq]; exact (hkr 1 (by omega)).trans h9_r1,
        (hkr 2 (by omega)).trans h9_r2,
        by rw [hp_eq]; simpa using (hkr 3 (by omega)).trans h9_r3,
        by rw [hp_eq, h10_hp]; simp only [List.length_map, List.length_finRange]; omega,
        by rw [hp_eq, h10_hp]; simp only [List.length_map, List.length_finRange]; omega,
        by rw [hp_eq, h10_hp]; exact symOpsMem_mono (by omega) le_rfl h10_sym,
        fun x hx hn hro hhp => by
          rw [h10_hp] at hhp
          have hsg := ig2_fx_sub_ge hn
          exact (fr10 x hx hsg.2.2 hhp).trans ((hk9_6 x hx hsg.2.1 hro).trans (hk6 x hx hsg.1))⟩
  · rw [if_neg hkA, if_pos rfl] at e1
    obtain ⟨w2, r2, e2, hr2, h2_hp, h2_r0, h2_r1, h2_r2, h2_r3, h2_sym, fr2⟩ :=
      ig2_alloc1_push1 (R := R) (A := A) (u := u) (Dc := Dc) hw 0 om r1
        h300 hPos hOpsHp hHp9 (by omega) (by omega) hw1_lt
        ((hk1 _ (by decide)).trans hB0) ((hk1 _ (by decide)).trans hNP)
        ((hk1 _ (by decide)).trans hOpsP) ((hk1 _ (by decide)).trans hQ)
        ((hk1 _ (by decide)).trans hHp) ((hk1 _ (by decide)).trans hTot)
        (by linarith only [hrem_lo, hr0, hr1])
    have hbit_f : pairedInputFixedBit M w eBeta eHigh (2 ^ eu) A L DcFin
        ⟨0, Nat.two_pow_pos _⟩ gFin k = false := by
      dsimp only [pairedInputFixedBit]
      rw [if_neg (by omega), if_neg hkA]
      split_ifs <;> rfl
    have hp_eq : p = ⟨(pullSlotOffsets eBeta eHigh eu w A L hL hfit C pos).nIn,
        0, initLib, [], [.repeatBlock (2 ^ eBeta) false 0 [(0, 1)]]⟩ := by
      refine ig2_prog_eq_of_lane (.inPin k) gFin ?_
      dsimp only [pairedInitProgAt]
      rw [if_pos rfl, dif_pos hwu, hnone]; dsimp only
      rw [Equiv.apply_symm_apply, hSOff,
        if_neg (show ¬ (k.val < 4 * w ∧ k.val / w = 3 ∧ w - 1 - k.val % w < eBeta) from
          fun h => Nat.not_lt_of_ge hk4 h.1),
        if_neg (show ¬ (4 * w ≤ k.val ∧ k.val < (4 + A) * w) from fun h => hkA h.2),
        hbit_f, if_neg (by decide : ¬ (false = true))]
    refine ⟨w2, r2, e0.trans (e1.trans e2),
      Nat.sub_le_iff_le_add.mpr (by linarith only [hcost_lo, hr0, hr1, hr2]),
      h2_r0, by rw [hp_eq]; exact h2_r1, h2_r2, by rw [hp_eq]; exact h2_r3,
      by rw [hp_eq, h2_hp]; simp, by rw [hp_eq, h2_hp]; simp,
      by rw [hp_eq, h2_hp]; exact h2_sym,
      fun x hx hn hro hhp => by
        rw [h2_hp] at hhp
        exact (fr2 x hx (ig2_fx_sub_a1p1 hn) hro hhp).trans (hk1 x hx)⟩

lemma evalMemStmt_hEmitInitInPinFixed {M w R A u eBeta eHigh eu L : ℕ}
    {Dc : ℕ → ℕ} (hw : 12 ≤ w) (hL : 1 ≤ L) (h2Lw : 2 ^ L < 2 ^ (w - 1))
    (hE : eBeta + eHigh + eu = L) (hR : R = 2 ^ (eBeta + eHigh)) (hu : u = 2 ^ eu)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ M / 2)
    (C : ModelTransfer.B2Circuit (M / 2)) (DcFin : Fin (2 ^ (eBeta + eHigh) * A) → ℕ)
    (hDcEq : ∀ a : Fin (2 ^ (eBeta + eHigh) * A), Dc a.val = DcFin a)
    (hDcW : ∀ a < R * A, Dc a < 2 ^ w)
    (hNHalf : M / 2 < 2 ^ (w - 1)) (hRA_le : R * A ≤ 2 ^ w)
    (k : Fin (M / 2)) (hwu : wireUses C ⟨k.val, by omega⟩ ≠ [])
    (gFin : Fin (2 ^ eHigh))
    {opsP numPos posIdx hp0 nIn : ℕ} {wm om : ℕ → ℕ} {rem : ℕ}
    (h300 : 300 ≤ opsP) (hPos : posIdx < numPos) (hOpsHp : opsP + 4 * numPos ≤ hp0)
    (hHpEnd : hp0 + 9 * 2 ^ eBeta < 2 ^ (w - 1))
    (hwm : ∀ a, wm a < 2 ^ w)
    (hI : wm dvI = k.val) (hScore0 : wm dvScore0 = gFin.val)
    (hW : wm dvW = w) (hA : wm dvA = A) (hEB : wm dvEBeta = eBeta)
    (hB0 : wm dvB0 = 2 ^ eBeta) (hR_m : wm dvR = R) (hU_m : wm dvU = u)
    (hNP : wm dvCurNumPos = numPos) (hOpsP : wm dvCurOpsPtr = opsP)
    (hQ : wm dvQ = posIdx) (hHp : wm dvHeap = hp0) (hTot : wm dvS1Tot = nIn)
    (hnone : traceBitSlotInfo w A (2 ^ eu) L k.val = none)
    (hrem : emitInitInPinFixedCost (if k.val < (4 + A) * w then 2 ^ eBeta else 0) w ≤ rem) :
    let pos : (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).Pos :=
      ((.inPin k, 0), (finVecEquiv eHigh).symm gFin)
    let p := pairedInitProgAt M w eBeta eHigh eu A L hL hfit C DcFin pos
      (pullSlotOffsets eBeta eHigh eu w A L hL hfit C pos)
    let row := opsP + 4 * posIdx
    ∃ wm' rem',
      evalMemStmt w R A u Dc hEmitInitInPinFixed wm om rem = some (wm', om, rem') ∧
      rem - emitInitInPinFixedCost (if k.val < (4 + A) * w then 2 ^ eBeta else 0) w ≤ rem' ∧
      wm' row = nIn ∧ wm' (row + 1) = p.numHid ∧
      wm' (row + 2) = hp0 ∧ wm' (row + 3) = p.ops.length ∧
      hp0 + 7 * p.ops.length ≤ wm' dvHeap ∧
      wm' dvHeap ≤ hp0 + 9 * p.ops.length ∧
      SymOpsMem wm' hp0 (opsP + 4 * numPos) (wm' dvHeap) p.ops ∧
      (∀ x, 32 ≤ x →
        x ∉ [dvS1MaxA, dvS1MaxWc, dvS1OpsPtr, dvS1OpsLen, dvHeap, dvTmpD, dvTmpA, dvTmpB,
          dvTmpC, dvTmpE, dvTmpF, dvJ, dvJBnd, dvP0, dvP1, dvScore1, dvE, dvEBnd,
          dvTmp2, dvTmp3, dvTmp7, dvTmp8, dvAcc2] →
        (x < row ∨ row + 4 ≤ x) → (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  by_cases hk4 : k.val < 4 * w
  · have hkA : k.val < (4 + A) * w := lt_of_lt_of_le hk4 (Nat.mul_le_mul_right w (by omega))
    rw [if_pos hkA] at hrem ⊢
    exact evalMemStmt_hEmitInitInPinFixed_lt4w hw hL h2Lw hE hR hu hfit C DcFin hNHalf hk4
      hwu gFin h300 hPos hOpsHp hHpEnd hwm hI hScore0 hW hA hEB hB0 hR_m hU_m hNP hOpsP hQ hHp
      hTot hnone hrem
  · exact evalMemStmt_hEmitInitInPinFixed_ge4w hw hL h2Lw hE hR hu hfit C DcFin hDcEq hDcW
      hNHalf hRA_le (Nat.le_of_not_lt hk4) hwu gFin h300 hPos hOpsHp hHpEnd hwm hI hScore0 hW hA
      hB0 hR_m hNP hOpsP hQ hHp hTot hnone hrem

def emitInitSiteClobbers : List ℕ :=
  [dvS1MaxA, dvS1MaxWc, dvS1OpsPtr, dvS1OpsLen, dvHeap, dvTmpD, dvTmpA, dvTmpB, dvTmpC,
   dvTmpE, dvTmpF, dvAux0, dvAux1, dvAux2, dvAux3, dvJ, dvJBnd, dvP0, dvP1, dvP2, dvP3,
   dvScore1, dvE, dvEBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8,
   dvAcc1, dvAcc2]

def emitInitInPinCost (A eBeta w k : ℕ) : ℕ :=
  decodeTraceCost w +
    (if k < (4 + A) * w then 2 ^ eBeta * (1000 * w + 5000) else 0) +
    eBeta * (400 * w + 6000) + 3000 * w + 10000

private lemma ig2_inPin_cost_bounds (A eBeta w k : ℕ) :
    decodeTraceCost w + 3000 * w + 10000 ≤ emitInitInPinCost A eBeta w k ∧
    decodeTraceCost w +
      emitInitInPinFixedCost (if k < (4 + A) * w then 2 ^ eBeta else 0) w +
      1000 * w + 5000 ≤ emitInitInPinCost A eBeta w k ∧
    decodeTraceCost w + eBeta * (400 * w + 6000) + 3000 * w + 10000 ≤
      emitInitInPinCost A eBeta w k := by
  dsimp only [emitInitInPinCost, emitInitInPinFixedCost]
  split_ifs
  · omega
  · rw [Nat.zero_mul]; omega

private lemma ig2_site_sub_alloc {x : ℕ} (h : x ∉ emitInitSiteClobbers) :
    x ∉ [dvS1MaxA, dvS1MaxWc, dvS1OpsPtr, dvS1OpsLen, dvHeap, dvTmpD] := ig2_not_mem_sub h

private lemma ig2_site_sub_a1p {x : ℕ} (h : x ∉ emitInitSiteClobbers) :
    x ∉ [dvS1MaxA, dvS1MaxWc, dvS1OpsPtr, dvS1OpsLen, dvHeap, dvTmpD,
      dvTmp7, dvTmp8, dvAcc2] := ig2_not_mem_sub h

private lemma ig2_site_sub_dt {x : ℕ} (h : x ∉ emitInitSiteClobbers) :
    x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8,
      dvAcc1, dvAcc2, dvP0, dvP1, dvP2, dvP3] := ig2_not_mem_sub h

private lemma ig2_site_sub_fx {x : ℕ} (h : x ∉ emitInitSiteClobbers) :
    x ∉ [dvS1MaxA, dvS1MaxWc, dvS1OpsPtr, dvS1OpsLen, dvHeap, dvTmpD, dvTmpA, dvTmpB,
      dvTmpC, dvTmpE, dvTmpF, dvJ, dvJBnd, dvP0, dvP1, dvScore1, dvE, dvEBnd,
      dvTmp2, dvTmp3, dvTmp7, dvTmp8, dvAcc2] := ig2_not_mem_sub h

private lemma ig2_site_sub_cr {x : ℕ} (h : x ∉ emitInitSiteClobbers) :
    x ∉ [dvS1MaxA, dvS1MaxWc, dvS1OpsPtr, dvS1OpsLen, dvHeap, dvTmpA, dvTmpB, dvTmpC,
      dvTmpD, dvTmpE, dvTmpF, dvAux0, dvAux1, dvAux2, dvAux3, dvJ, dvJBnd,
      dvTmp7, dvTmp8, dvAcc2] := ig2_not_mem_sub h

private lemma ig2_site_sub_push {x : ℕ} (h : x ∉ emitInitSiteClobbers) :
    x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] := ig2_not_mem_sub h

private lemma ig2_site_sub_co {x : ℕ} (h : x ∉ emitInitSiteClobbers) :
    x ∉ [dvTmpA, dvTmpB] ∧ x ∉ [dvTmpE, dvS1MaxA, dvS1MaxWc, dvS1OpsPtr, dvS1OpsLen,
      dvHeap, dvTmpD] := ⟨ig2_not_mem_sub h, ig2_not_mem_sub h⟩

private lemma ig2_site_ne_t2 {x : ℕ} (h : x ∉ emitInitSiteClobbers) : x ≠ dvTmp2 :=
  fun he => h (by rw [he]; decide)

private lemma ig2_site_ne_t3 {x : ℕ} (h : x ∉ emitInitSiteClobbers) : x ≠ dvTmp3 :=
  fun he => h (by rw [he]; decide)

private lemma ig2_xe_clob_lt300 :
    ∀ y ∈ [dvTmpE, dvTmpF, dvAux0, dvAux1, dvAux2, dvAux3, dvJ, dvJBnd,
      dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap], y < 300 := by decide

private lemma ig2_alloc_clob_lt300 :
    ∀ y ∈ [dvS1MaxA, dvS1MaxWc, dvS1OpsPtr, dvS1OpsLen, dvHeap, dvTmpD], y < 300 := by decide

private lemma ig2_dt_clob_lt300 :
    ∀ y ∈ [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8,
      dvAcc1, dvAcc2, dvP0, dvP1, dvP2, dvP3], y < 300 := by decide

private lemma ig2_two_mul_add_one_lt_pow : ∀ m, 3 ≤ m → 2 * m + 1 < 2 ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h3 : 3 ≤ m
    · have := ih h3; rw [pow_succ]; omega
    · have : m = 2 := by omega
      subst this; decide

lemma pairedInitProgAt_numIn_zero {M w eBeta eHigh eu A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ M / 2)
    (C : ModelTransfer.B2Circuit (M / 2)) (DcFin : Fin (2 ^ (eBeta + eHigh) * A) → ℕ)
    (site : CircuitSite (M / 2) C.numGates) (g : Fin eHigh → ZMod 2) :
    (pairedInitProgAt M w eBeta eHigh eu A L hL hfit C DcFin ((site, 0), g)
      (pullSlotOffsets eBeta eHigh eu w A L hL hfit C ((site, 0), g))).numIn =
      ((baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).length +
        (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).length) *
        2 ^ eBeta :=
  (pairedInitProgAt_fields M w eBeta eHigh eu A L hL hfit C DcFin ((site, 0), g) _).2.2.trans
    (laneCanonSlots_nBits_zero hL hfit C site g)

lemma outSite_lists {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) :
    baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C .outSite = [] ∧
    baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C .outSite =
      [⟨.tap .circOut, rfl⟩] := by
  have hlen := baseArcOutIn_outSite_len (eBeta := eBeta) (eHigh := eHigh) hL hfit C
  refine ⟨List.eq_nil_iff_length_eq_zero.mpr hlen.1, ?_⟩
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen.2
  have hm := baseArcInList_mem (eBeta := eBeta) (eHigh := eHigh) hL hfit C .outSite
    ⟨.tap .circOut, rfl⟩
  rw [ha] at hm ⊢
  rw [List.mem_singleton.mp hm]

private lemma ig2_inPin_odd {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 12 ≤ w)
    {opsP numPos posIdx hp0 nIn b0 : ℕ} {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ)
    (h300 : 300 ≤ opsP) (hPos : posIdx < numPos) (hOpsHp : opsP + 4 * numPos ≤ hp0)
    (hHpEnd : hp0 + 11 < 2 ^ (w - 1)) (hb0_w : b0 < 2 ^ w)
    (hwm : ∀ a, wm a < 2 ^ w) (hB0 : wm dvB0 = b0)
    (hNP : wm dvCurNumPos = numPos) (hOpsP : wm dvCurOpsPtr = opsP)
    (hQ : wm dvQ = posIdx) (hHp : wm dvHeap = hp0) (hTot : wm dvS1Tot = nIn)
    (hrem : 264 * w + 3300 ≤ rem) :
    let row := opsP + 4 * posIdx
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mSeqList [
        hAssign dvS1MaxA (eC 0), hAssign dvS1MaxWc (eC 1), hAllocOpsRow,
        hPushOp2 (eV dvB0) (eC 2) (eC 0) (eC 1) (eV dvB0) (eC 1)
      ]) wm om rem = some (wm', om, rem') ∧
      rem ≤ rem' + (264 * w + 3300) ∧
      wm' dvHeap = hp0 + 11 ∧
      wm' row = nIn ∧ wm' (row + 1) = 0 ∧ wm' (row + 2) = hp0 ∧ wm' (row + 3) = 1 ∧
      SymOpsMem wm' hp0 (opsP + 4 * numPos) (hp0 + 11)
        [.repeatBlock b0 false 2 [(0, 1), (b0, 1)]] ∧
      (∀ x, 32 ≤ x →
        x ∉ [dvS1MaxA, dvS1MaxWc, dvS1OpsPtr, dvS1OpsLen, dvHeap, dvTmpD,
          dvTmp7, dvTmp8, dvAcc2] →
        (x < row ∨ row + 4 ≤ x) → (x < hp0 ∨ hp0 + 11 ≤ x) → wm' x = wm x) := by
  intro row
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hRow300 : 300 ≤ row := by dsimp only [row]; omega
  have hRowHp : row + 4 ≤ hp0 := by dsimp only [row]; omega
  obtain ⟨w1, r1, _, hwrap, hr1, hw1_lt, h1_op, h1_ol, h1_hp, h1_r0, h1_r1, h1_r2, h1_r3, fr1⟩ :=
    ig2_alloc_c (R := R) (A := A) (u := u) (Dc := Dc) hw 1 om rem h300 hPos hOpsHp (by omega)
      hwm hNP hOpsP hQ hHp hTot (by linarith only [hrem])
  have h1_b0 : w1 dvB0 = b0 :=
    (fr1 _ (by decide) (by decide) (Or.inl (lt_of_lt_of_le (by decide) hRow300))).trans hB0
  obtain ⟨w2, r2, e2, hr2, _, h2_hp, h2_sym, fr2⟩ :=
    evalMemStmt_hPushOp2_symOp (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r1)
      (hpLo := hp0 + 7) (preOps := [])
      (cE := eV dvB0) (tE := eC 2) (o0E := eC 0) (s0E := eC 1) (o1E := eV dvB0) (s1E := eC 1)
      (by omega) (by omega) (by simp) le_rfl (by omega)
      (by simp only [List.length_nil]; omega)
      hw1_lt h1_op h1_ol (by simpa using h1_hp) (symOpsMem_nil _ _ _ _)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (ig2_varsIn h2_12) trivial trivial trivial (ig2_varsIn h2_12) trivial
      (fun _ hm' => ig2_push_var (by omega) (by omega) h1_b0 hm')
      (fun _ _ => ⟨trivial, ig2_eC (by omega)⟩)
      (fun _ _ => ⟨trivial, ig2_eC (by omega)⟩)
      (fun _ _ => ⟨trivial, ig2_eC (by omega)⟩)
      (fun _ hm' => ig2_push_var (by omega) (by omega) h1_b0 hm')
      (fun _ _ => ⟨trivial, ig2_eC (by omega)⟩)
      hb0_w (by omega)
      (by dsimp only [pushOpHdrCost, hExprCost]; linarith only [hrem, hr1])
  have hr2' := Nat.sub_le_iff_le_add.mp hr2
  dsimp only [pushOpHdrCost, hExprCost] at hr2'
  have hkr : ∀ j < 4, w2 (row + j) = w1 (row + j) := fun j hj =>
    fr2 (row + j) (by omega) (ig2_not_mem ig2_push_clob_lt300 (by omega))
      (Or.inl (by omega)) (Or.inl (by omega))
  refine ⟨w2, r2, hwrap _ w2 r2 e2, by linarith only [hr1, hr2'], by omega,
    (hkr 0 (by omega)).trans h1_r0, (hkr 1 (by omega)).trans h1_r1,
    (hkr 2 (by omega)).trans h1_r2, (hkr 3 (by omega)).trans h1_r3,
    by simpa [List.nil_append, Nat.add_assoc] using symOpsMem_mono (by omega) le_rfl h2_sym,
    fun x hx hn hro hhp =>
      (fr2 x hx (ig2_not_mem_sub hn) (by simp only [List.length_nil]; omega) (by omega)).trans
        (fr1 x hx (ig2_not_mem_sub hn) hro)⟩

private lemma ig2_inPin_local1 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 12 ≤ w)
    {opsP numPos posIdx hp0 nIn b0 tsp kVal dOut : ℕ} {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ)
    (h300 : 300 ≤ opsP) (hPos : posIdx < numPos) (hOpsHp : opsP + 4 * numPos ≤ hp0)
    (hHpEnd : hp0 + 11 < 2 ^ (w - 1)) (hb0_half : b0 < 2 ^ (w - 1))
    (hdOut_w : dOut * b0 < 2 ^ w) (htsp300 : 300 ≤ tsp) (htsp_lt : tsp + kVal < opsP)
    (hwm : ∀ a, wm a < 2 ^ w) (hB0 : wm dvB0 = b0) (hTsp : wm dvTermSPtr = tsp)
    (hI : wm dvI = kVal) (hMem : wm (tsp + kVal) = dOut)
    (hNP : wm dvCurNumPos = numPos) (hOpsP : wm dvCurOpsPtr = opsP)
    (hQ : wm dvQ = posIdx) (hHp : wm dvHeap = hp0) (hTot : wm dvS1Tot = nIn)
    (hrem : 330 * w + 3500 ≤ rem) :
    let row := opsP + 4 * posIdx
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mSeqList [
        hAssign dvS1MaxA (eC 0), hAssign dvS1MaxWc (eC 1), hAllocOpsRow,
        hPushOp2 (eV dvB0) (eC 2) (eC 0) (eC 1)
          (eMul (eLoad (eAdd (eV dvTermSPtr) (eV dvI))) (eV dvB0)) (eC 1)
      ]) wm om rem = some (wm', om, rem') ∧
      rem ≤ rem' + (330 * w + 3500) ∧
      wm' dvHeap = hp0 + 11 ∧
      wm' row = nIn ∧ wm' (row + 1) = 0 ∧ wm' (row + 2) = hp0 ∧ wm' (row + 3) = 1 ∧
      SymOpsMem wm' hp0 (opsP + 4 * numPos) (hp0 + 11)
        [.repeatBlock b0 false 2 [(0, 1), (dOut * b0, 1)]] ∧
      (∀ x, 32 ≤ x →
        x ∉ [dvS1MaxA, dvS1MaxWc, dvS1OpsPtr, dvS1OpsLen, dvHeap, dvTmpD,
          dvTmp7, dvTmp8, dvAcc2] →
        (x < row ∨ row + 4 ≤ x) → (x < hp0 ∨ hp0 + 11 ≤ x) → wm' x = wm x) := by
  intro row
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hRow300 : 300 ≤ row := by dsimp only [row]; omega
  have hRowHp : row + 4 ≤ hp0 := by dsimp only [row]; omega
  obtain ⟨w1, r1, _, hwrap, hr1, hw1_lt, h1_op, h1_ol, h1_hp, h1_r0, h1_r1, h1_r2, h1_r3, fr1⟩ :=
    ig2_alloc_c (R := R) (A := A) (u := u) (Dc := Dc) hw 1 om rem h300 hPos hOpsHp (by omega)
      hwm hNP hOpsP hQ hHp hTot (by linarith only [hrem])
  have h1v : ∀ s, 32 ≤ s → s < 300 →
      s ∉ [dvS1MaxA, dvS1MaxWc, dvS1OpsPtr, dvS1OpsLen, dvHeap, dvTmpD] → w1 s = wm s :=
    fun s h1 h2 h3 => fr1 s h1 h3 (Or.inl (lt_of_lt_of_le h2 hRow300))
  have h1_b0 : w1 dvB0 = b0 := (h1v _ (by decide) (by decide) (by decide)).trans hB0
  have h1_tsp : w1 dvTermSPtr = tsp := (h1v _ (by decide) (by decide) (by decide)).trans hTsp
  have h1_i : w1 dvI = kVal := (h1v _ (by decide) (by decide) (by decide)).trans hI
  have h1_mem : w1 (tsp + kVal) = dOut :=
    (fr1 _ (by omega) (ig2_not_mem ig2_alloc_clob_lt300 (by omega))
      (Or.inl (by omega))).trans hMem
  obtain ⟨w2, r2, e2, hr2, _, h2_hp, h2_sym, fr2⟩ :=
    evalMemStmt_hPushOp2_symOp (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r1)
      (hpLo := hp0 + 7) (preOps := [])
      (cE := eV dvB0) (tE := eC 2) (o0E := eC 0) (s0E := eC 1)
      (o1E := eMul (eLoad (eAdd (eV dvTermSPtr) (eV dvI))) (eV dvB0)) (s1E := eC 1)
      (by omega) (by omega) (by simp) le_rfl (by omega)
      (by simp only [List.length_nil]; omega)
      hw1_lt h1_op h1_ol (by simpa using h1_hp) (symOpsMem_nil _ _ _ _)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (ig2_varsIn h2_12) trivial trivial trivial (ig2_varsIn h2_12) trivial
      (fun _ hm' => ig2_push_var (by omega) (by omega) h1_b0 hm')
      (fun _ _ => ⟨trivial, ig2_eC (by omega)⟩)
      (fun _ _ => ⟨trivial, ig2_eC (by omega)⟩)
      (fun _ _ => ⟨trivial, ig2_eC (by omega)⟩)
      (fun m' hm' => by
        have hm_tsp := (ig2_push_var (w := w) (R := R) (A := A) (Dc := Dc)
          (by omega) (by omega) h1_tsp hm').2
        have hm_i := (ig2_push_var (w := w) (R := R) (A := A) (Dc := Dc)
          (by omega) (by omega) h1_i hm').2
        have hm_b0 := (ig2_push_var (w := w) (R := R) (A := A) (Dc := Dc)
          (by omega) (by omega) h1_b0 hm').2
        have ha : evalHExpr w R A Dc m' (eAdd (eV dvTermSPtr) (eV dvI)) = some (tsp + kVal) :=
          evalHExpr_add hm_tsp hm_i (by omega)
        have hm_val : m' (tsp + kVal) = dOut :=
          (hm' _ (by omega) (ig2_not_mem ig2_push_clob_lt300 (by omega))
            (Or.inl (by omega)) (Or.inl (by omega))).trans h1_mem
        exact ⟨⟨⟨⟨trivial, trivial⟩, tsp + kVal, ha, by omega⟩, trivial⟩,
          evalHExpr_mul ((evalHExpr_load ha).trans (congrArg some hm_val))
            hm_b0 hdOut_w hb0_half⟩)
      (fun _ _ => ⟨trivial, ig2_eC (by omega)⟩)
      (by omega) (by omega)
      (by dsimp only [pushOpHdrCost, hExprCost]; linarith only [hrem, hr1])
  have hr2' := Nat.sub_le_iff_le_add.mp hr2
  dsimp only [pushOpHdrCost, hExprCost] at hr2'
  have hkr : ∀ j < 4, w2 (row + j) = w1 (row + j) := fun j hj =>
    fr2 (row + j) (by omega) (ig2_not_mem ig2_push_clob_lt300 (by omega))
      (Or.inl (by omega)) (Or.inl (by omega))
  refine ⟨w2, r2, hwrap _ w2 r2 e2, by linarith only [hr1, hr2'], by omega,
    (hkr 0 (by omega)).trans h1_r0, (hkr 1 (by omega)).trans h1_r1,
    (hkr 2 (by omega)).trans h1_r2, (hkr 3 (by omega)).trans h1_r3,
    by simpa [List.nil_append, Nat.add_assoc] using symOpsMem_mono (by omega) le_rfl h2_sym,
    fun x hx hn hro hhp =>
      (fr2 x hx (ig2_not_mem_sub hn) (by simp only [List.length_nil]; omega) (by omega)).trans
        (fr1 x hx (ig2_not_mem_sub hn) hro)⟩

private lemma ig2_inPin_commRecv {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 12 ≤ w)
    {eBeta mLow opsP numPos posIdx hp0 nIn tsp kVal : ℕ} {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ)
    (hEB_w : eBeta < w - 1) (hB0_half : 2 ^ eBeta < 2 ^ (w - 1))
    (hHidW : (3 + eBeta) * 2 ^ eBeta < 2 ^ w) (hnIn_eq : nIn = 2 * 2 ^ eBeta)
    (h300 : 300 ≤ opsP) (hPos : posIdx < numPos) (hOpsHp : opsP + 4 * numPos ≤ hp0)
    (hHpEnd : hp0 + 13 * (if eBeta = 0 then 1 else 2 * eBeta + 1) < 2 ^ (w - 1))
    (htsp300 : 300 ≤ tsp) (htsp_lt : tsp + kVal < opsP)
    (hwm : ∀ a, wm a < 2 ^ w)
    (hEB : wm dvEBeta = eBeta) (hB0 : wm dvB0 = 2 ^ eBeta)
    (hTsp : wm dvTermSPtr = tsp) (hI : wm dvI = kVal) (hMem : wm (tsp + kVal) = 1)
    (hP2 : wm dvP2 = mLow)
    (hNP : wm dvCurNumPos = numPos) (hOpsP : wm dvCurOpsPtr = opsP)
    (hQ : wm dvQ = posIdx) (hHp : wm dvHeap = hp0) (hTot : wm dvS1Tot = nIn)
    (hrem : eBeta * (400 * w + 6000) + 600 * w + 5000 ≤ rem) :
    let row := opsP + 4 * posIdx
    let ops := xorEqOps eBeta mLow 0 (1 * 2 ^ eBeta) nIn
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mSeqList [
        hAssign dvS1MaxA (eMul (eV dvEBeta) (eV dvB0)),
        hIfZero (eV dvEBeta) (hAssign dvS1MaxWc (eC 1))
          (hAssign dvS1MaxWc (eAdd (eMul (eC 2) (eV dvEBeta)) (eC 1))),
        hAllocOpsRow,
        hAssign dvTmpA (eC 0),
        hAssign dvTmpB (eMul (eLoad (eAdd (eV dvTermSPtr) (eV dvI))) (eV dvB0)),
        hAssign dvTmpC (eV dvS1Tot),
        hAssign dvTmpD (eV dvP2),
        hEmitXorEqOps
      ]) wm om rem = some (wm', om, rem') ∧
      rem ≤ rem' + (eBeta * (400 * w + 6000) + 600 * w + 5000) ∧
      wm' row = nIn ∧ wm' (row + 1) = eBeta * 2 ^ eBeta ∧
      wm' (row + 2) = hp0 ∧ wm' (row + 3) = ops.length ∧
      hp0 + 7 * ops.length ≤ wm' dvHeap ∧ wm' dvHeap ≤ hp0 + 13 * ops.length ∧
      SymOpsMem wm' hp0 (opsP + 4 * numPos) (wm' dvHeap) ops ∧
      (∀ x, 32 ≤ x →
        x ∉ [dvS1MaxA, dvS1MaxWc, dvS1OpsPtr, dvS1OpsLen, dvHeap, dvTmpA, dvTmpB, dvTmpC,
          dvTmpD, dvTmpE, dvTmpF, dvAux0, dvAux1, dvAux2, dvAux3, dvJ, dvJBnd,
          dvTmp7, dvTmp8, dvAcc2] →
        (x < row ∨ row + 4 ≤ x) → (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro row ops
  have hw1 : 1 ≤ w := by omega
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hRow300 : 300 ≤ row := by dsimp only [row]; omega
  have hRowHp : row + 4 ≤ hp0 := by dsimp only [row]; omega
  set mwVal := if eBeta = 0 then 1 else 2 * eBeta + 1
  have h2eb1_half : 2 * eBeta + 1 < 2 ^ (w - 1) :=
    lt_trans (by omega) (ig2_two_mul_add_one_lt_pow (w - 1) (by omega))
  have hmw_half : mwVal < 2 ^ (w - 1) := by dsimp only [mwVal]; split_ifs <;> omega
  have hma_w : eBeta * 2 ^ eBeta < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hHidW
  have hhi_w : nIn + eBeta * 2 ^ eBeta < 2 ^ w := by
    rw [hnIn_eq, ← Nat.add_mul]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hHidW
  have hops_len : ops.length = mwVal := by
    dsimp only [ops, xorEqOps, mwVal]
    split_ifs with he
    · rfl
    · rw [List.length_append, ig2_flatMap_len2 _ _ (fun _ _ => rfl),
        List.length_finRange, List.length_singleton]
  have hrem_lo : 600 * w + 5000 ≤ rem :=
    le_trans (Nat.le_add_left _ (eBeta * (400 * w + 6000))) (by rwa [← Nat.add_assoc])
  have hxe_le : emitXorEqCost w eBeta ≤ eBeta * (400 * w + 6000) + 198 * w + 2900 := by
    dsimp only [emitXorEqCost, pushOpHdrCost]
    have hm : eBeta * (2 * (132 * w + 1500) + 132 * w + 2700) ≤ eBeta * (400 * w + 6000) :=
      Nat.mul_le_mul_left _ (by omega)
    linarith only [hm]
  obtain ⟨w1, r1, e1, hr1, hw1_lt, hv1, fr1⟩ :=
    ig2_assign R A Dc hw1 h2_12 u dvS1MaxA om rem hwm
      (evalHExpr_mul (ig2_eV hEB) (ig2_eV hB0) hma_w hB0_half)
      (by dsimp only [hExprCost]; linarith only [hrem_lo])
  dsimp only [hExprCost] at hr1
  have h1_eb : w1 dvEBeta = eBeta := (fr1 _ (by decide) (by decide)).trans hEB
  obtain ⟨w2, r2, e2, hr2, hw2_lt, hv2, fr2⟩ : ∃ w2 r2,
      evalMemStmt w R A u Dc
        (hIfZero (eV dvEBeta) (hAssign dvS1MaxWc (eC 1))
          (hAssign dvS1MaxWc (eAdd (eMul (eC 2) (eV dvEBeta)) (eC 1))))
        w1 om r1 = some (w2, om, r2) ∧
      r1 ≤ r2 + (66 * w + 250) ∧ (∀ a, w2 a < 2 ^ w) ∧ w2 dvS1MaxWc = mwVal ∧
      (∀ x, 32 ≤ x → x ≠ dvS1MaxWc → w2 x = w1 x) := by
    obtain ⟨wa, ra, ea, hra, hwa_lt, fra⟩ :=
      ig2_ifZero R A Dc hw1 h2_12 u (hAssign dvS1MaxWc (eC 1))
        (hAssign dvS1MaxWc (eAdd (eMul (eC 2) (eV dvEBeta)) (eC 1)))
        om r1 hw1_lt (ig2_eV h1_eb) (by dsimp only [hExprCost]; linarith only [hrem_lo, hr1])
    dsimp only [hExprCost] at hra
    by_cases he0 : eBeta = 0
    · rw [if_pos he0] at ea
      obtain ⟨wb, rb, eb, hrb, hwb_lt, hvb, frb⟩ :=
        ig2_assign R A Dc hw1 h2_12 u dvS1MaxWc om ra hwa_lt (ig2_eC (c := 1) (by omega))
          (by dsimp only [hExprCost]; linarith only [hrem_lo, hr1, hra])
      dsimp only [hExprCost] at hrb
      exact ⟨wb, rb, ea.trans eb, by linarith only [hra, hrb], hwb_lt,
        by rw [hvb]; simp [mwVal, he0], fun x hx hn => (frb x hx hn).trans (fra x hx)⟩
    · rw [if_neg he0] at ea
      obtain ⟨wb, rb, eb, hrb, hwb_lt, hvb, frb⟩ :=
        ig2_assign R A Dc hw1 h2_12 u dvS1MaxWc om ra hwa_lt
          (evalHExpr_add
            (evalHExpr_mul (ig2_eC (c := 2) (by omega))
              (ig2_eV ((fra _ (by decide)).trans h1_eb)) (by omega) (by omega))
            (ig2_eC (c := 1) (by omega)) (by omega))
          (by dsimp only [hExprCost]; linarith only [hrem_lo, hr1, hra])
      dsimp only [hExprCost] at hrb
      exact ⟨wb, rb, ea.trans eb, by linarith only [hra, hrb], hwb_lt,
        by rw [hvb]; simp [mwVal, he0], fun x hx hn => (frb x hx hn).trans (fra x hx)⟩
  have hk2 : ∀ x, 32 ≤ x → x ∉ [dvS1MaxA, dvS1MaxWc] → w2 x = wm x := fun x hx hn =>
    (fr2 x hx (fun h => hn (by simp [h]))).trans (fr1 x hx (fun h => hn (by simp [h])))
  obtain ⟨w3, r3, e3, hr3, h3_op, h3_ol, h3_hp, h3_tot, _, _, h3_r0, h3_r1, h3_r2, h3_r3, _,
      fr3⟩ :=
    evalMemStmt_hAllocOpsRow (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r2)
      hw h300 hPos hOpsHp (by omega) hw2_lt
      ((hk2 _ (by decide) (by decide)).trans hNP)
      ((hk2 _ (by decide) (by decide)).trans hOpsP)
      ((hk2 _ (by decide) (by decide)).trans hQ)
      ((hk2 _ (by decide) (by decide)).trans hHp)
      ((hk2 _ (by decide) (by decide)).trans hTot)
      ((fr2 _ (by decide) (by decide)).trans hv1) hv2
      (by dsimp only [allocOpsRowCost]; linarith only [hrem_lo, hr1, hr2])
  have hr3' := Nat.sub_le_iff_le_add.mp hr3; clear hr3
  dsimp only [allocOpsRowCost] at hr3'
  have hw3_lt := (evalMemStmt_props w R A u Dc hw1 r2 _ w2 om w3 om r3 e3 hw2_lt).2
  have hk3 : ∀ x, 32 ≤ x → x ∉ [dvS1MaxA, dvS1MaxWc, dvS1OpsPtr, dvS1OpsLen, dvHeap, dvTmpD] →
      (x < row ∨ row + 4 ≤ x) → w3 x = wm x := fun x hx hn hro =>
    (fr3 x hx (ig2_not_mem_sub hn) hro).trans (hk2 x hx (ig2_not_mem_sub hn))
  have h3v : ∀ s, 32 ≤ s → s < 300 →
      s ∉ [dvS1MaxA, dvS1MaxWc, dvS1OpsPtr, dvS1OpsLen, dvHeap, dvTmpD] → w3 s = wm s :=
    fun s h1 h2 h3 => hk3 s h1 h3 (Or.inl (lt_of_lt_of_le h2 hRow300))
  obtain ⟨w4, r4, e4, hr4, hw4_lt, hv4, fr4⟩ :=
    ig2_assign R A Dc hw1 h2_12 u dvTmpA om r3 hw3_lt (ig2_eC (c := 0) (by omega))
      (by dsimp only [hExprCost]; linarith only [hrem_lo, hr1, hr2, hr3'])
  dsimp only [hExprCost] at hr4
  have h4_tsp : w4 dvTermSPtr = tsp :=
    (fr4 _ (by decide) (by decide)).trans ((h3v _ (by decide) (by decide) (by decide)).trans hTsp)
  have h4_i : w4 dvI = kVal :=
    (fr4 _ (by decide) (by decide)).trans ((h3v _ (by decide) (by decide) (by decide)).trans hI)
  have h4_b0 : w4 dvB0 = 2 ^ eBeta :=
    (fr4 _ (by decide) (by decide)).trans ((h3v _ (by decide) (by decide) (by decide)).trans hB0)
  have h4_mem : w4 (tsp + kVal) = 1 :=
    (fr4 _ (by omega) (ne_of_gt (lt_of_lt_of_le (b := 300) (by decide) (by omega)))).trans
      ((hk3 _ (by omega) (ig2_not_mem ig2_alloc_clob_lt300 (by omega))
        (Or.inl (by dsimp only [row]; omega))).trans hMem)
  have ha4 : evalHExpr w R A Dc w4 (eAdd (eV dvTermSPtr) (eV dvI)) = some (tsp + kVal) :=
    evalHExpr_add (ig2_eV h4_tsp) (ig2_eV h4_i) (by omega)
  obtain ⟨w5, r5, e5, hr5, hw5_lt, hv5, fr5⟩ :=
    ig2_assign_raw R A Dc (e := eMul (eLoad (eAdd (eV dvTermSPtr) (eV dvI))) (eV dvB0))
      hw1 h2_12 u dvTmpB om r4 hw4_lt
      ⟨⟨⟨trivial, trivial⟩, tsp + kVal, ha4, by omega⟩, trivial⟩
      (evalHExpr_mul ((evalHExpr_load ha4).trans (congrArg some h4_mem))
        (ig2_eV h4_b0) (by omega) hB0_half)
      (by dsimp only [hExprCost]; linarith only [hrem_lo, hr1, hr2, hr3', hr4])
  dsimp only [hExprCost] at hr5
  obtain ⟨w6, r6, e6, hr6, hw6_lt, hv6, fr6⟩ :=
    ig2_assign R A Dc hw1 h2_12 u dvTmpC om r5 hw5_lt
      (ig2_eV ((fr5 _ (by decide) (by decide)).trans
        ((fr4 _ (by decide) (by decide)).trans h3_tot)))
      (by dsimp only [hExprCost]; linarith only [hrem_lo, hr1, hr2, hr3', hr4, hr5])
  dsimp only [hExprCost] at hr6
  obtain ⟨w7, r7, e7, hr7, hw7_lt, hv7, fr7⟩ :=
    ig2_assign R A Dc hw1 h2_12 u dvTmpD om r6 hw6_lt
      (ig2_eV ((fr6 _ (by decide) (by decide)).trans ((fr5 _ (by decide) (by decide)).trans
        ((fr4 _ (by decide) (by decide)).trans
          ((h3v _ (by decide) (by decide) (by decide)).trans hP2)))))
      (by dsimp only [hExprCost]; linarith only [hrem_lo, hr1, hr2, hr3', hr4, hr5, hr6])
  dsimp only [hExprCost] at hr7
  have hk47 : ∀ x, 32 ≤ x → x ∉ [dvTmpA, dvTmpB, dvTmpC, dvTmpD] → w7 x = w3 x :=
    fun x hx hn => (fr7 x hx (fun h => hn (by simp [h]))).trans
      ((fr6 x hx (fun h => hn (by simp [h]))).trans
        ((fr5 x hx (fun h => hn (by simp [h]))).trans (fr4 x hx (fun h => hn (by simp [h])))))
  have hdelta_le : 7 * mwVal + (if eBeta = 0 then 4 else 8 * eBeta + 4) ≤ 13 * mwVal := by
    dsimp only [mwVal]; split_ifs <;> omega
  obtain ⟨w8, r8, e8, hr8, _, h8_hp, h8_sym, fr8⟩ :=
    evalMemStmt_hEmitXorEqOps (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r7)
      (hpLo := hp0 + 7 * mwVal) (preOps := [])
      (by omega) hEB_w (by omega)
      (by simp only [List.length_nil, Nat.zero_add]; exact le_rfl) le_rfl
      (by omega) (by omega) hhi_w (by omega)
      (by simp only [List.length_nil, Nat.zero_add]; exact hmw_half) hw7_lt
      ((hk47 _ (by decide) (by decide)).trans ((h3v _ (by decide) (by decide) (by decide)).trans
        hEB))
      ((hk47 _ (by decide) (by decide)).trans ((h3v _ (by decide) (by decide) (by decide)).trans
        hB0))
      ((fr7 _ (by decide) (by decide)).trans ((fr6 _ (by decide) (by decide)).trans
        ((fr5 _ (by decide) (by decide)).trans hv4)))
      ((fr7 _ (by decide) (by decide)).trans ((fr6 _ (by decide) (by decide)).trans hv5))
      ((fr7 _ (by decide) (by decide)).trans hv6) hv7
      ((hk47 _ (by decide) (by decide)).trans h3_op)
      ((hk47 _ (by decide) (by decide)).trans h3_ol)
      ((hk47 _ (by decide) (by decide)).trans h3_hp)
      (symOpsMem_nil _ _ _ _)
      (by linarith only [hrem, hxe_le, hr1, hr2, hr3', hr4, hr5, hr6, hr7])
  have hr8' := Nat.sub_le_iff_le_add.mp hr8; clear hr8
  have hev := hMemStmt_seq_eq hw1 hwm e1 (hMemStmt_seq_eq hw1 hw1_lt e2
    (hMemStmt_seq_eq hw1 hw2_lt e3 (hMemStmt_seq_eq hw1 hw3_lt e4
      (hMemStmt_seq_eq hw1 hw4_lt e5 (hMemStmt_seq_eq hw1 hw5_lt e6
        (hMemStmt_seq_eq hw1 hw6_lt e7 e8))))))
  have hkr : ∀ j < 4, w8 (row + j) = w3 (row + j) := fun j hj =>
    (fr8 (row + j) (by omega) (ig2_not_mem ig2_xe_clob_lt300 (by omega))
      (Or.inl (by omega)) (Or.inl (by omega))).trans
      (hk47 (row + j) (by omega) (ig2_not_mem (B := 300) (by decide) (by omega)))
  refine ⟨w8, r8, hev, by linarith only [hxe_le, hr1, hr2, hr3', hr4, hr5, hr6, hr7, hr8'],
    (hkr 0 (by omega)).trans h3_r0, (hkr 1 (by omega)).trans h3_r1,
    (hkr 2 (by omega)).trans h3_r2, ((hkr 3 (by omega)).trans h3_r3).trans hops_len.symm,
    by rw [h8_hp, hops_len]; omega, by rw [h8_hp, hops_len]; omega,
    by rw [h8_hp]; simpa [List.nil_append, ops] using symOpsMem_mono (by omega) le_rfl h8_sym,
    fun x hx hn hro hhp => ?_⟩
  rw [h8_hp] at hhp
  exact (fr8 x hx (ig2_not_mem_sub hn)
    (by simp only [List.length_nil, Nat.zero_add]; omega) (by omega)).trans
    ((hk47 x hx (ig2_not_mem_sub hn)).trans (hk3 x hx (ig2_not_mem_sub hn) hro))

lemma evalMemStmt_hEmitInitInPin {M w R A u eBeta eHigh eu L : ℕ}
    {Dc : ℕ → ℕ} (hw : 12 ≤ w) (hL : 1 ≤ L) (hLw : L < w - 1) (h2Lw : 2 ^ L < 2 ^ (w - 1))
    (hE : eBeta + eHigh + eu = L) (hR : R = 2 ^ (eBeta + eHigh)) (hu : u = 2 ^ eu)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ M / 2)
    (C : ModelTransfer.B2Circuit (M / 2)) (DcFin : Fin (2 ^ (eBeta + eHigh) * A) → ℕ)
    (hDcEq : ∀ a : Fin (2 ^ (eBeta + eHigh) * A), Dc a.val = DcFin a)
    (hDcW : ∀ a < R * A, Dc a < 2 ^ w)
    (hNHalf : M / 2 < 2 ^ (w - 1)) (hRA_le : R * A ≤ 2 ^ w)
    (hHidW : (3 + eBeta) * 2 ^ eBeta < 2 ^ w)
    {hpCI opsP numPos posIdx hp0 : ℕ} {wm om : ℕ → ℕ} {rem : ℕ}
    (hCI : CircuitInfoMemOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C hpCI wm)
    (hCI_lt : wm dvTermSPtr + 2 * (M / 2 + 3 * C.numGates + 2) ≤ opsP)
    (h300 : 300 ≤ hpCI) (hPos : posIdx < numPos) (hOpsHp : opsP + 4 * numPos ≤ hp0)
    (k : Fin (M / 2)) (gFin : Fin (2 ^ eHigh))
    (hHpEnd : hp0 + 13 * (pairedInitProgAt M w eBeta eHigh eu A L hL hfit C DcFin
      ((.inPin k, 0), (finVecEquiv eHigh).symm gFin)
      (pullSlotOffsets eBeta eHigh eu w A L hL hfit C
        ((.inPin k, 0), (finVecEquiv eHigh).symm gFin))).ops.length +
      9 * 2 ^ eBeta + 30 < 2 ^ (w - 1))
    (hwm : ∀ a, wm a < 2 ^ w)
    (hI : wm dvI = k.val) (hScore0 : wm dvScore0 = gFin.val)
    (hW : wm dvW = w) (hA : wm dvA = A) (hL_m : wm dvL = L) (hEB : wm dvEBeta = eBeta)
    (hB0 : wm dvB0 = 2 ^ eBeta) (hR_m : wm dvR = R) (hU_m : wm dvU = u)
    (hNP : wm dvCurNumPos = numPos) (hOpsP : wm dvCurOpsPtr = opsP)
    (hQ : wm dvQ = posIdx) (hHp : wm dvHeap = hp0)
    (hTot : wm dvS1Tot = ((baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
      (.inPin k)).length + (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
        (.inPin k)).length) * 2 ^ eBeta)
    (hrem : emitInitInPinCost A eBeta w k.val ≤ rem) :
    let pos : (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).Pos :=
      ((.inPin k, 0), (finVecEquiv eHigh).symm gFin)
    let p := pairedInitProgAt M w eBeta eHigh eu A L hL hfit C DcFin pos
      (pullSlotOffsets eBeta eHigh eu w A L hL hfit C pos)
    let row := opsP + 4 * posIdx
    ∃ wm' rem',
      evalMemStmt w R A u Dc hEmitInitInPin wm om rem = some (wm', om, rem') ∧
      rem - emitInitInPinCost A eBeta w k.val ≤ rem' ∧
      wm' row = p.numIn ∧ wm' (row + 1) = p.numHid ∧
      wm' (row + 2) = hp0 ∧ wm' (row + 3) = p.ops.length ∧
      hp0 + 7 * p.ops.length ≤ wm' dvHeap ∧
      wm' dvHeap ≤ hp0 + 13 * p.ops.length ∧
      SymOpsMem wm' hp0 (opsP + 4 * numPos) (wm' dvHeap) p.ops ∧
      (∀ x, 32 ≤ x → x ∉ emitInitSiteClobbers →
        (x < row ∨ row + 4 ≤ x) → (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro pos p row
  have hw1 : 1 ≤ w := by omega
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hB0_half : 2 ^ eBeta < 2 ^ (w - 1) :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) h2Lw
  have hwu300 : 300 ≤ wm dvWUCnt := le_trans h300 hCI.hpLo_le
  have htsp300 : 300 ≤ wm dvTermSPtr := by
    have := hCI.wuCnt_ptr; have := hCI.arc_ptr; omega
  have h300_ops : 300 ≤ opsP := by omega
  have htsp_k : wm dvTermSPtr + k.val < opsP := by have := k.isLt; omega
  have hwu_k_w : wm dvWUCnt + k.val < 2 ^ w := by
    have := hCI.wuCnt_ptr; have := hCI.arc_ptr; have := k.isLt; omega
  have hp_nIn : p.numIn = ((baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
      (.inPin k)).length + (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
        (.inPin k)).length) * 2 ^ eBeta :=
    pairedInitProgAt_numIn_zero hL hfit C DcFin (.inPin k) _
  have hTot_p : wm dvS1Tot = p.numIn := hTot.trans hp_nIn.symm
  have hTrW : (4 + A) * w + 4 * L * u * (31 + 5 * Compression.bitonicLayerCount L) * w <
      2 ^ (w - 1) := by rw [hu]; exact lt_of_le_of_lt hfit hNHalf
  obtain ⟨hc_base, hc_fx, hc_cr⟩ := ig2_inPin_cost_bounds A eBeta w k.val
  have hrem_b := le_trans hc_base hrem
  have hrem_fx := le_trans hc_fx hrem
  have hrem_cr := le_trans hc_cr hrem
  have hk_nw : k.val < M / 2 + C.numGates := lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)
  have hwu_eq : wm (wm dvWUCnt + k.val) = (wireUses C ⟨k.val, hk_nw⟩).length :=
    hCI.wuCnt_eq ⟨k.val, hk_nw⟩
  obtain ⟨w1, r1, e1, hr1, hw1_lt, hv1, fr1⟩ :=
    ig2_assign_load R A Dc hw1 h2_12 u dvTmp2 om rem hwm
      (evalHExpr_add (ig2_eV (s := dvWUCnt) rfl) (ig2_eV hI) hwu_k_w) (by omega) hwu_eq
      (by dsimp only [hExprCost]; linarith only [hrem_b])
  dsimp only [hExprCost] at hr1
  obtain ⟨w2, r2, e2, hr2, hw2_lt, fr2⟩ :=
    ig2_ifZero R A Dc hw1 h2_12 u ig2_sAlloc0 ig2_sIpUsed om r1 hw1_lt (ig2_eV hv1)
      (by dsimp only [hExprCost]; linarith only [hrem_b, hr1])
  dsimp only [hExprCost] at hr2
  have hk2 : ∀ x, 32 ≤ x → x ≠ dvTmp2 → w2 x = wm x := fun x hx hn =>
    (fr2 x hx).trans (fr1 x hx hn)
  by_cases hwu : wireUses C ⟨k.val, hk_nw⟩ = []
  · rw [hwu, List.length_nil, if_pos rfl] at e2
    have hp_nil : p = emptySymProg (pullSlotOffsets eBeta eHigh eu w A L hL hfit C pos).nIn
        initLib [] := by
      dsimp only [p, pos, pairedInitProgAt]
      rw [if_pos rfl]
      rw [dif_neg (fun h => h hwu)]
    obtain ⟨w3, r3, e3, _, hr3, _, _, _, h3_hp, h3_r0, h3_r1, h3_r2, h3_r3, fr3⟩ :=
      ig2_alloc_c (R := R) (A := A) (u := u) (Dc := Dc) hw 0 om r2 h300_ops hPos hOpsHp
        (by omega) hw2_lt
        ((hk2 _ (by decide) (by decide)).trans hNP)
        ((hk2 _ (by decide) (by decide)).trans hOpsP)
        ((hk2 _ (by decide) (by decide)).trans hQ)
        ((hk2 _ (by decide) (by decide)).trans hHp)
        ((hk2 _ (by decide) (by decide)).trans hTot_p)
        (by linarith only [hrem_b, hr1, hr2])
    refine ⟨w3, r3, hMemStmt_seq_eq hw1 hwm e1 (e2.trans e3),
      Nat.sub_le_iff_le_add.mpr (by linarith only [hc_base, hr1, hr2, hr3]),
      h3_r0, by rw [hp_nil]; exact h3_r1, h3_r2, by rw [hp_nil]; exact h3_r3,
      by rw [hp_nil, h3_hp]; simp [emptySymProg], by rw [hp_nil, h3_hp]; simp [emptySymProg],
      by rw [hp_nil]; exact symOpsMem_nil _ _ _ _,
      fun x hx hn hro _ =>
        (fr3 x hx (ig2_site_sub_alloc hn) hro).trans (hk2 x hx (ig2_site_ne_t2 hn))⟩
  · have hwu_ne : wireUses C ⟨k.val, hk_nw⟩ ≠ [] := hwu
    rw [if_neg (List.length_pos_of_ne_nil hwu_ne).ne'] at e2
    have hSOff := ig2_inPin_sOff (eBeta := eBeta) (eHigh := eHigh) hL hfit C k hwu_ne gFin
    have hdOut_mem : wm (wm dvTermSPtr + k.val) =
        (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.inPin k)).length := by
      have hs : siteFinEquiv (M / 2) C.numGates ⟨k.val, by have := k.isLt; omega⟩ = .inPin k := by
        dsimp only [siteFinEquiv, Equiv.coe_fn_mk]; rw [dif_pos k.isLt]
      have h := hCI.siteDOut_eq ⟨k.val, by have := k.isLt; omega⟩
      rwa [hs] at h
    obtain ⟨w3, r3, e3, hr3, hw3_lt, hv3, fr3⟩ :=
      ig2_assign R A Dc hw1 h2_12 u dvTmp1 om r2 hw2_lt
        (ig2_eV ((hk2 _ (by decide) (by decide)).trans hI))
        (by dsimp only [hExprCost]; linarith only [hrem_b, hr1, hr2])
    dsimp only [hExprCost] at hr3
    have hk3 : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2] → w3 x = wm x := fun x hx hn =>
      (fr3 x hx (fun h => hn (by simp [h]))).trans (hk2 x hx (fun h => hn (by simp [h])))
    obtain ⟨w4, r4, e4, hr4, fr4, hdt⟩ :=
      evalMemStmt_hDecodeTracePin (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r3)
        hw hL hLw h2Lw hE hR hu (lt_trans k.isLt hNHalf) hTrW hw3_lt hv3
        ((hk3 _ (by decide) (by decide)).trans hW)
        ((hk3 _ (by decide) (by decide)).trans hA)
        ((hk3 _ (by decide) (by decide)).trans hL_m)
        ((hk3 _ (by decide) (by decide)).trans hB0)
        ((hk3 _ (by decide) (by decide)).trans hR_m)
        ((hk3 _ (by decide) (by decide)).trans hU_m)
        ((hk3 _ (by decide) (by decide)).trans hCI.twoPowEHigh_eq)
        ((hk3 _ (by decide) (by decide)).trans hCI.rowWords_eq)
        (by linarith only [hrem_b, hr1, hr2, hr3])
    have hr4' := Nat.sub_le_iff_le_add.mp hr4; clear hr4
    have hw4_lt := (evalMemStmt_props w R A u Dc hw1 r3 _ w3 om w4 om r4 e4 hw3_lt).2
    rw [hu] at hdt
    have hk4 : ∀ x, 32 ≤ x →
        x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8,
          dvAcc1, dvAcc2, dvP0, dvP1, dvP2, dvP3] → w4 x = wm x := fun x hx hn =>
      (fr4 x hx (ig2_not_mem_sub hn)).trans (hk3 x hx (ig2_not_mem_sub hn))
    have hwrap4 : ∀ {sTail : MemStmt} {wF rF},
        evalMemStmt w R A u Dc sTail w4 om r4 = some (wF, om, rF) →
        evalMemStmt w R A u Dc
          (mSeqList [hAssign dvTmp1 (eV dvI), hDecodeTracePin, sTail]) w2 om r2 =
            some (wF, om, rF) :=
      fun eT => hMemStmt_seq_eq hw1 hw2_lt e3 (hMemStmt_seq_eq hw1 hw3_lt e4 eT)
    have hin := inPin_lists_of_traceSlot (eBeta := eBeta) (eHigh := eHigh) hL hfit C k
    dsimp only at hin
    have hodd : ∀ (p3v : ℕ), w4 dvP3 = p3v → p3v % 2 = 1 → p3v < 2 ^ (w - 1) →
        p = ⟨(pullSlotOffsets eBeta eHigh eu w A L hL hfit C pos).nIn, 0, initLib, [],
          [.repeatBlock (2 ^ eBeta) false 2 [(0, 1), (2 ^ eBeta, 1)]]⟩ →
        ∃ wm' rem',
          evalMemStmt w R A u Dc hEmitInitInPin wm om rem = some (wm', om, rem') ∧
          rem - emitInitInPinCost A eBeta w k.val ≤ rem' ∧
          wm' row = p.numIn ∧ wm' (row + 1) = p.numHid ∧
          wm' (row + 2) = hp0 ∧ wm' (row + 3) = p.ops.length ∧
          hp0 + 7 * p.ops.length ≤ wm' dvHeap ∧
          wm' dvHeap ≤ hp0 + 13 * p.ops.length ∧
          SymOpsMem wm' hp0 (opsP + 4 * numPos) (wm' dvHeap) p.ops ∧
          (∀ x, 32 ≤ x → x ∉ emitInitSiteClobbers →
            (x < row ∨ row + 4 ≤ x) → (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
      intro p3v hp3 hmod1 hp3h hp_eq
      obtain ⟨w5, r5, e5, hr5, hw5_lt, fr5⟩ :=
        ig2_ifZero R A Dc hw1 h2_12 u ig2_sIpEven ig2_sIpOdd om r4 hw4_lt
          (evalHExpr_mod (ig2_eV hp3) (ig2_eC (c := 2) (by omega)) hp3h (by omega) (by omega))
          (by dsimp only [hExprCost]; linarith only [hrem_b, hr1, hr2, hr3, hr4'])
      dsimp only [hExprCost] at hr5
      rw [hmod1, if_neg (by decide)] at e5
      have hk5 : ∀ x, 32 ≤ x →
          x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8,
            dvAcc1, dvAcc2, dvP0, dvP1, dvP2, dvP3] → w5 x = wm x :=
        fun x hx hn => (fr5 x hx).trans (hk4 x hx hn)
      obtain ⟨w6, r6, e6, hr6, h6_hp, h6_r0, h6_r1, h6_r2, h6_r3, h6_sym, fr6⟩ :=
        ig2_inPin_odd (R := R) (A := A) (u := u) (Dc := Dc) hw om r5
          h300_ops hPos hOpsHp (by omega) (by omega) hw5_lt
          ((hk5 _ (by decide) (by decide)).trans hB0)
          ((hk5 _ (by decide) (by decide)).trans hNP)
          ((hk5 _ (by decide) (by decide)).trans hOpsP)
          ((hk5 _ (by decide) (by decide)).trans hQ)
          ((hk5 _ (by decide) (by decide)).trans hHp)
          ((hk5 _ (by decide) (by decide)).trans hTot_p)
          (by linarith only [hrem_b, hr1, hr2, hr3, hr4', hr5])
      refine ⟨w6, r6, hMemStmt_seq_eq hw1 hwm e1 (e2.trans (hwrap4 (e5.trans e6))),
        Nat.sub_le_iff_le_add.mpr (by linarith only [hc_base, hr1, hr2, hr3, hr4', hr5, hr6]),
        h6_r0, by rw [hp_eq]; exact h6_r1, h6_r2, by rw [hp_eq]; exact h6_r3,
        by rw [hp_eq, h6_hp]; simp, by rw [hp_eq, h6_hp]; simp,
        by rw [hp_eq, h6_hp]; exact h6_sym,
        fun x hx hn hro hhp => by
          rw [h6_hp] at hhp
          exact (fr6 x hx (ig2_site_sub_a1p hn) hro hhp).trans (hk5 x hx (ig2_site_sub_dt hn))⟩
    cases hts : traceBitSlotInfo w A (2 ^ eu) L k.val with
    | none =>
      rw [hts] at hdt
      obtain ⟨w5, r5, e5, hr5, hw5_lt, fr5⟩ :=
        ig2_ifZero R A Dc hw1 h2_12 u ig2_sIpEven ig2_sIpOdd om r4 hw4_lt
          (evalHExpr_mod (ig2_eV hdt) (ig2_eC (c := 2) (by omega))
            (by omega) (by omega) (by omega))
          (by dsimp only [hExprCost]; linarith only [hrem_b, hr1, hr2, hr3, hr4'])
      dsimp only [hExprCost] at hr5
      rw [if_pos rfl] at e5
      obtain ⟨w6, r6, e6, hr6, hw6_lt, fr6⟩ :=
        ig2_ifZero R A Dc hw1 h2_12 u hEmitInitInPinFixed ig2_sIpP24 om r5 hw5_lt
          (ig2_eV ((fr5 _ (by decide)).trans hdt))
          (by dsimp only [hExprCost]; linarith only [hrem_b, hr1, hr2, hr3, hr4', hr5])
      dsimp only [hExprCost] at hr6
      rw [if_pos rfl] at e6
      have hk6 : ∀ x, 32 ≤ x →
          x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8,
            dvAcc1, dvAcc2, dvP0, dvP1, dvP2, dvP3] → w6 x = wm x :=
        fun x hx hn => (fr6 x hx).trans ((fr5 x hx).trans (hk4 x hx hn))
      obtain ⟨w7, r7, e7, hr7, h7_r0, h7_r1, h7_r2, h7_r3, h7_hp1, h7_hp2, h7_sym, fr7⟩ :=
        evalMemStmt_hEmitInitInPinFixed (om := om) (rem := r6)
          hw hL h2Lw hE hR hu hfit C DcFin hDcEq hDcW hNHalf hRA_le k hwu_ne gFin
          h300_ops hPos hOpsHp (by omega) hw6_lt
          ((hk6 _ (by decide) (by decide)).trans hI)
          ((hk6 _ (by decide) (by decide)).trans hScore0)
          ((hk6 _ (by decide) (by decide)).trans hW)
          ((hk6 _ (by decide) (by decide)).trans hA)
          ((hk6 _ (by decide) (by decide)).trans hEB)
          ((hk6 _ (by decide) (by decide)).trans hB0)
          ((hk6 _ (by decide) (by decide)).trans hR_m)
          ((hk6 _ (by decide) (by decide)).trans hU_m)
          ((hk6 _ (by decide) (by decide)).trans hNP)
          ((hk6 _ (by decide) (by decide)).trans hOpsP)
          ((hk6 _ (by decide) (by decide)).trans hQ)
          ((hk6 _ (by decide) (by decide)).trans hHp)
          ((hk6 _ (by decide) (by decide)).trans hTot_p) hts
          (by linarith only [hrem_fx, hr1, hr2, hr3, hr4', hr5, hr6])
      have hr7' := Nat.sub_le_iff_le_add.mp hr7; clear hr7
      exact ⟨w7, r7, hMemStmt_seq_eq hw1 hwm e1 (e2.trans (hwrap4 (e5.trans (e6.trans e7)))),
        Nat.sub_le_iff_le_add.mpr (by linarith only [hc_fx, hr1, hr2, hr3, hr4', hr5, hr6, hr7']),
        h7_r0, h7_r1, h7_r2, h7_r3, h7_hp1,
        le_trans h7_hp2 (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide)) _), h7_sym,
        fun x hx hn hro hhp =>
          (fr7 x hx (ig2_site_sub_fx hn) hro hhp).trans (hk6 x hx (ig2_site_sub_dt hn))⟩
    | some sl =>
      cases sl with
      | local0 j d b =>
        rw [hts] at hdt hin; rcases hin with ⟨hS, houtL, _⟩
        rw [dif_pos hwu_ne] at houtL
        have hsrc : (pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).arcSrc
            (realArcOfEdge eBeta eHigh eu w A L hL hfit C (.localTrace gFin j d b)) =
            ((.inPin k, 0), (finVecEquiv eHigh).symm gFin) := by
          rw [realArcOfEdge_arcSrc]
          exact Prod.ext (Prod.ext hS rfl) rfl
        have hDOff : (pullSlotOffsets eBeta eHigh eu w A L hL hfit C
            ((.inPin k, 0), (finVecEquiv eHigh).symm gFin)).outOff
            ((realArcOfEdge eBeta eHigh eu w A L hL hfit C (.localTrace gFin j d b)).1.2) =
            2 ^ eBeta := by
          rw [pullSlotOffsets_outOff_edge hL hfit C (.inPin k) _ _ hsrc]
          dsimp only [edgeBaseArc]
          rw [houtL, List.singleton_append, List.idxOf_cons_ne _ (by intro h; cases h),
            List.idxOf_cons_self, Nat.one_mul]
        refine hodd 1 hdt.1 rfl (by omega) ?_
        refine ig2_prog_eq_of_lane (.inPin k) gFin ?_
        dsimp only [pairedInitProgAt]
        rw [if_pos rfl, dif_pos hwu_ne, hts]; dsimp only
        rw [Equiv.apply_symm_apply, hSOff, hDOff]
      | commSend j m d b =>
        rw [hts] at hdt hin; rcases hin with ⟨hS, houtL, _⟩
        rw [dif_pos hwu_ne] at houtL
        have hsrc : (pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).arcSrc
            (realArcOfEdge eBeta eHigh eu w A L hL hfit C (.commTrace gFin j m d b)) =
            ((.inPin k, 0), (finVecEquiv eHigh).symm gFin) := by
          rw [realArcOfEdge_arcSrc]
          exact Prod.ext (Prod.ext hS rfl) rfl
        have hDOff : (pullSlotOffsets eBeta eHigh eu w A L hL hfit C
            ((.inPin k, 0), (finVecEquiv eHigh).symm gFin)).outOff
            ((realArcOfEdge eBeta eHigh eu w A L hL hfit C (.commTrace gFin j m d b)).1.2) =
            2 ^ eBeta := by
          rw [pullSlotOffsets_outOff_edge hL hfit C (.inPin k) _ _ hsrc]
          dsimp only [edgeBaseArc]
          rw [houtL, List.singleton_append, List.idxOf_cons_ne _ (by intro h; cases h),
            List.idxOf_cons_self, Nat.one_mul]
        refine hodd 3 hdt.1 rfl (by omega) ?_
        refine ig2_prog_eq_of_lane (.inPin k) gFin ?_
        dsimp only [pairedInitProgAt]
        rw [if_pos rfl, dif_pos hwu_ne, hts]; dsimp only
        rw [Equiv.apply_symm_apply, hSOff, hDOff]
      | local1 j d b =>
        rw [hts] at hdt hin; rcases hin with ⟨hD, houtL, hinL⟩
        rw [dif_pos hwu_ne] at houtL
        have hdOut1 : (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
            (.inPin k)).length = 1 := by rw [houtL]; rfl
        have hdst : (pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).arcDst
            (realArcOfEdge eBeta eHigh eu w A L hL hfit C (.localTrace gFin j d b)) =
            ((.inPin k, 0), (finVecEquiv eHigh).symm gFin) := by
          rw [realArcOfEdge_arcDst]
          exact Prod.ext (Prod.ext hD rfl) rfl
        have hDOff : (pullSlotOffsets eBeta eHigh eu w A L hL hfit C
            ((.inPin k, 0), (finVecEquiv eHigh).symm gFin)).inOff
            ((pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).inSlot
              (realArcOfEdge eBeta eHigh eu w A L hL hfit C (.localTrace gFin j d b)).1) =
            1 * 2 ^ eBeta := by
          rw [pullSlotOffsets_inOff_edge hL hfit C (.inPin k) _ _ hdst]
          dsimp only [edgeBaseArc]
          rw [hdOut1, hinL, List.idxOf_cons_self, Nat.add_zero]
        have hp_eq : p = ⟨(pullSlotOffsets eBeta eHigh eu w A L hL hfit C pos).nIn,
            0, initLib, [], [.repeatBlock (2 ^ eBeta) false 2 [(0, 1), (1 * 2 ^ eBeta, 1)]]⟩ := by
          refine ig2_prog_eq_of_lane (.inPin k) gFin ?_
          dsimp only [pairedInitProgAt]
          rw [if_pos rfl, dif_pos hwu_ne, hts]; dsimp only
          rw [Equiv.apply_symm_apply, hSOff, hDOff]
        obtain ⟨w5, r5, e5, hr5, hw5_lt, fr5⟩ :=
          ig2_ifZero R A Dc hw1 h2_12 u ig2_sIpEven ig2_sIpOdd om r4 hw4_lt
            (evalHExpr_mod (ig2_eV hdt.1) (ig2_eC (c := 2) (by omega))
              (by omega) (by omega) (by omega))
            (by dsimp only [hExprCost]; linarith only [hrem_b, hr1, hr2, hr3, hr4'])
        dsimp only [hExprCost] at hr5; rw [if_pos rfl] at e5
        obtain ⟨w6, r6, e6, hr6, hw6_lt, fr6⟩ :=
          ig2_ifZero R A Dc hw1 h2_12 u hEmitInitInPinFixed ig2_sIpP24 om r5 hw5_lt
            (ig2_eV ((fr5 _ (by decide)).trans hdt.1))
            (by dsimp only [hExprCost]; linarith only [hrem_b, hr1, hr2, hr3, hr4', hr5])
        dsimp only [hExprCost] at hr6; rw [if_neg (by decide)] at e6
        obtain ⟨w7, r7, e7, hr7, hw7_lt, fr7⟩ :=
          ig2_ifZero R A Dc hw1 h2_12 u ig2_sIpP2 ig2_sIpP4 om r6 hw6_lt
            (evalHExpr_sub (ig2_eV ((fr6 _ (by decide)).trans ((fr5 _ (by decide)).trans hdt.1)))
              (ig2_eC (c := 2) (by omega)) (by omega) (by omega) le_rfl)
            (by dsimp only [hExprCost]; linarith only [hrem_b, hr1, hr2, hr3, hr4', hr5, hr6])
        dsimp only [hExprCost] at hr7; rw [if_pos rfl] at e7
        have hk7 : ∀ x, 32 ≤ x →
            x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8,
              dvAcc1, dvAcc2, dvP0, dvP1, dvP2, dvP3] → w7 x = wm x :=
          fun x hx hn => (fr7 x hx).trans ((fr6 x hx).trans ((fr5 x hx).trans (hk4 x hx hn)))
        obtain ⟨w8, r8, e8, hr8, h8_hp, h8_r0, h8_r1, h8_r2, h8_r3, h8_sym, fr8⟩ :=
          ig2_inPin_local1 (R := R) (A := A) (u := u) (Dc := Dc) (dOut := 1) hw om r7
            h300_ops hPos hOpsHp (by omega) hB0_half (by omega) htsp300 htsp_k hw7_lt
            ((hk7 _ (by decide) (by decide)).trans hB0)
            (hk7 _ (by decide) (by decide))
            ((hk7 _ (by decide) (by decide)).trans hI)
            ((hk7 _ (by omega) (ig2_not_mem ig2_dt_clob_lt300 (by omega))).trans
              (hdOut_mem.trans hdOut1))
            ((hk7 _ (by decide) (by decide)).trans hNP)
            ((hk7 _ (by decide) (by decide)).trans hOpsP)
            ((hk7 _ (by decide) (by decide)).trans hQ)
            ((hk7 _ (by decide) (by decide)).trans hHp)
            ((hk7 _ (by decide) (by decide)).trans hTot_p)
            (by linarith only [hrem_b, hr1, hr2, hr3, hr4', hr5, hr6, hr7])
        refine ⟨w8, r8, hMemStmt_seq_eq hw1 hwm e1
            (e2.trans (hwrap4 (e5.trans (e6.trans (e7.trans e8))))),
          Nat.sub_le_iff_le_add.mpr
            (by linarith only [hc_base, hr1, hr2, hr3, hr4', hr5, hr6, hr7, hr8]),
          h8_r0, by rw [hp_eq]; exact h8_r1, h8_r2, by rw [hp_eq]; exact h8_r3,
          by rw [hp_eq, h8_hp]; simp, by rw [hp_eq, h8_hp]; simp,
          by rw [hp_eq, h8_hp]; exact h8_sym,
          fun x hx hn hro hhp => by
            rw [h8_hp] at hhp
            exact (fr8 x hx (ig2_site_sub_a1p hn) hro hhp).trans (hk7 x hx (ig2_site_sub_dt hn))⟩
      | commRecv j m d b =>
        rw [hts] at hdt hin; rcases hdt with ⟨h4_p3, h4_p2, _, _⟩
        rcases hin with ⟨hD, houtL, hinL⟩
        rw [dif_pos hwu_ne] at houtL
        set mLow := ((diagMaskList L).getD m.val 0) % 2 ^ eBeta
        have hdOut1 : (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
            (.inPin k)).length = 1 := by rw [houtL]; rfl
        have hdIn1 : (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
            (.inPin k)).length = 1 := by rw [hinL]; rfl
        set pm := commMateHighJ eBeta eHigh eu L gFin j m
        have hdst : (pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).arcDst
            (realArcOfEdge eBeta eHigh eu w A L hL hfit C (.commTrace pm.1 pm.2 m d b)) =
            ((.inPin k, 0), (finVecEquiv eHigh).symm gFin) := by
          rw [realArcOfEdge_arcDst]
          have hcm : commMateHighJ eBeta eHigh eu L pm.1 pm.2 m = (gFin, j) :=
            commMateHighJ_involutive eBeta eHigh eu L gFin j m
          refine Prod.ext (Prod.ext hD rfl) ?_
          dsimp only [pairedCircuitEdgeDst]
          rw [hcm]
        have hDOff : (pullSlotOffsets eBeta eHigh eu w A L hL hfit C
            ((.inPin k, 0), (finVecEquiv eHigh).symm gFin)).inOff
            ((pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).inSlot
              (realArcOfEdge eBeta eHigh eu w A L hL hfit C (.commTrace pm.1 pm.2 m d b)).1) =
            1 * 2 ^ eBeta := by
          rw [pullSlotOffsets_inOff_edge hL hfit C (.inPin k) _ _ hdst]
          have hidx0 : ∀ (x : { e : BaseCircuitArc (M / 2) C.numGates eu w L C //
              baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C e = .inPin k }),
              (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.inPin k)).idxOf x =
                0 := fun x => by
            have hm := baseArcInList_mem hL hfit C (.inPin k) x
            rw [hinL] at hm ⊢
            rw [List.mem_singleton.mp hm, List.idxOf_cons_self]
          rw [hdOut1, hidx0, Nat.add_zero]
        have hp_off : p.numIn = (pullSlotOffsets eBeta eHigh eu w A L hL hfit C pos).nIn :=
          (pairedInitProgAt_fields M w eBeta eHigh eu A L hL hfit C DcFin pos _).2.2
        have hp_eq : p = ⟨p.numIn, eBeta * 2 ^ eBeta, initLib, [],
            xorEqOps eBeta mLow 0 (1 * 2 ^ eBeta) p.numIn⟩ := by
          rw [hp_off]
          change pairedInitProgAt M w eBeta eHigh eu A L hL hfit C DcFin
              ((.inPin k, 0), (finVecEquiv eHigh).symm gFin)
              (pullSlotOffsets eBeta eHigh eu w A L hL hfit C
                ((.inPin k, 0), (finVecEquiv eHigh).symm gFin)) =
            ⟨(pullSlotOffsets eBeta eHigh eu w A L hL hfit C
                ((.inPin k, 0), (finVecEquiv eHigh).symm gFin)).nIn,
              eBeta * 2 ^ eBeta, initLib, [],
              xorEqOps eBeta mLow 0 (1 * 2 ^ eBeta)
                (pullSlotOffsets eBeta eHigh eu w A L hL hfit C
                  ((.inPin k, 0), (finVecEquiv eHigh).symm gFin)).nIn⟩
          dsimp only [pairedInitProgAt]
          rw [if_pos rfl, dif_pos hwu_ne, hts]; dsimp only
          dsimp only [pm] at hDOff
          rw [Equiv.apply_symm_apply, hSOff, hDOff]
        have hlen_p : p.ops.length = if eBeta = 0 then 1 else 2 * eBeta + 1 := by
          rw [hp_eq]; dsimp only [xorEqOps]
          split_ifs
          · rfl
          · rw [List.length_append, ig2_flatMap_len2 _ _ (fun _ _ => rfl),
              List.length_finRange, List.length_singleton]
        obtain ⟨w5, r5, e5, hr5, hw5_lt, fr5⟩ :=
          ig2_ifZero R A Dc hw1 h2_12 u ig2_sIpEven ig2_sIpOdd om r4 hw4_lt
            (evalHExpr_mod (ig2_eV h4_p3) (ig2_eC (c := 2) (by omega))
              (by omega) (by omega) (by omega))
            (by dsimp only [hExprCost]; linarith only [hrem_b, hr1, hr2, hr3, hr4'])
        dsimp only [hExprCost] at hr5; rw [if_pos rfl] at e5
        obtain ⟨w6, r6, e6, hr6, hw6_lt, fr6⟩ :=
          ig2_ifZero R A Dc hw1 h2_12 u hEmitInitInPinFixed ig2_sIpP24 om r5 hw5_lt
            (ig2_eV ((fr5 _ (by decide)).trans h4_p3))
            (by dsimp only [hExprCost]; linarith only [hrem_b, hr1, hr2, hr3, hr4', hr5])
        dsimp only [hExprCost] at hr6; rw [if_neg (by decide)] at e6
        obtain ⟨w7, r7, e7, hr7, hw7_lt, fr7⟩ :=
          ig2_ifZero R A Dc hw1 h2_12 u ig2_sIpP2 ig2_sIpP4 om r6 hw6_lt
            (evalHExpr_sub (ig2_eV ((fr6 _ (by decide)).trans ((fr5 _ (by decide)).trans h4_p3)))
              (ig2_eC (c := 2) (by omega)) (by omega) (by omega) (by omega))
            (by dsimp only [hExprCost]; linarith only [hrem_b, hr1, hr2, hr3, hr4', hr5, hr6])
        dsimp only [hExprCost] at hr7; rw [if_neg (by decide)] at e7
        have hk7 : ∀ x, 32 ≤ x →
            x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8,
              dvAcc1, dvAcc2, dvP0, dvP1, dvP2, dvP3] → w7 x = wm x :=
          fun x hx hn => (fr7 x hx).trans ((fr6 x hx).trans ((fr5 x hx).trans (hk4 x hx hn)))
        have hHp_cr : hp0 + 13 * (if eBeta = 0 then 1 else 2 * eBeta + 1) < 2 ^ (w - 1) := by
          rw [← hlen_p]
          exact lt_of_le_of_lt (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hHpEnd
        obtain ⟨w8, r8, e8, hr8, h8_r0, h8_r1, h8_r2, h8_r3, h8_hp1, h8_hp2, h8_sym, fr8⟩ :=
          ig2_inPin_commRecv (R := R) (A := A) (u := u) (Dc := Dc) hw om r7
            (by omega) hB0_half hHidW (by rw [hp_nIn, hdOut1, hdIn1])
            h300_ops hPos hOpsHp hHp_cr htsp300 htsp_k hw7_lt
            ((hk7 _ (by decide) (by decide)).trans hEB)
            ((hk7 _ (by decide) (by decide)).trans hB0)
            (hk7 _ (by decide) (by decide))
            ((hk7 _ (by decide) (by decide)).trans hI)
            ((hk7 _ (by omega) (ig2_not_mem ig2_dt_clob_lt300 (by omega))).trans
              (hdOut_mem.trans hdOut1))
            ((fr7 _ (by decide)).trans ((fr6 _ (by decide)).trans ((fr5 _ (by decide)).trans
              h4_p2)))
            ((hk7 _ (by decide) (by decide)).trans hNP)
            ((hk7 _ (by decide) (by decide)).trans hOpsP)
            ((hk7 _ (by decide) (by decide)).trans hQ)
            ((hk7 _ (by decide) (by decide)).trans hHp)
            ((hk7 _ (by decide) (by decide)).trans hTot_p)
            (by linarith only [hrem_cr, hr1, hr2, hr3, hr4', hr5, hr6, hr7])
        refine ⟨w8, r8, hMemStmt_seq_eq hw1 hwm e1
            (e2.trans (hwrap4 (e5.trans (e6.trans (e7.trans e8))))),
          Nat.sub_le_iff_le_add.mpr
            (by linarith only [hc_cr, hr1, hr2, hr3, hr4', hr5, hr6, hr7, hr8]),
          h8_r0, by rw [hp_eq]; exact h8_r1, h8_r2, by rw [hp_eq]; exact h8_r3,
          by rw [hp_eq]; exact h8_hp1, by rw [hp_eq]; exact h8_hp2,
          by rw [hp_eq]; exact h8_sym,
          fun x hx hn hro hhp =>
            (fr8 x hx (ig2_site_sub_cr hn) hro hhp).trans (hk7 x hx (ig2_site_sub_dt hn))⟩

def emitInitGateCost (w : ℕ) : ℕ := 1000 * w + 7000

private lemma ig2_gate_used {w R A u n : ℕ} {Dc : ℕ → ℕ} (hw : 12 ≤ w)
    (C : ModelTransfer.B2Circuit n) (g : Fin C.numGates)
    {dc0 opsP numPos posIdx hp0 nIn b0 : ℕ} {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ)
    (hCDc_ra : dc0 + (3 + 6 * C.numGates) ≤ R * A)
    (hCDc_w : dc0 + (3 + 6 * C.numGates) < 2 ^ (w - 1))
    (hDcC : ∀ m (hm : m < 3 + 6 * C.numGates),
      Dc (dc0 + m) = (dcCircuitWords C)[m]'(by rw [dcCircuitWords_length]; exact hm))
    (hng_w : n + g.val < 2 ^ w) (hb0_half : b0 < 2 ^ (w - 1))
    (h300 : 300 ≤ opsP) (hPos : posIdx < numPos) (hOpsHp : opsP + 4 * numPos ≤ hp0)
    (hHpEnd : hp0 + 13 < 2 ^ (w - 1))
    (hwm : ∀ a, wm a < 2 ^ w) (hDc0 : wm dvCircDc0 = dc0)
    (hI : wm dvI = n + g.val) (hN : wm dvN = n) (hB0 : wm dvB0 = b0)
    (hNP : wm dvCurNumPos = numPos) (hOpsP : wm dvCurOpsPtr = opsP)
    (hQ : wm dvQ = posIdx) (hHp : wm dvHeap = hp0) (hTot : wm dvS1Tot = nIn)
    (hrem : 650 * w + 5200 ≤ rem) :
    let row := opsP + 4 * posIdx
    let tag := 3 + (gateTTIdx (C.gates g)).val
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mSeqList [
        hAssign dvS1MaxA (eC 0),
        hAssign dvS1MaxWc (eC 1),
        hAllocOpsRow,
        hAssign dvTmp3 (eAdd (eV dvCircDc0)
          (eAdd (eC 3) (eMul (eC 6) (eSub (eV dvI) (eV dvN))))),
        hAssign dvTmp2 (eAdd (eAdd (eAdd (eC 3) (eDescr (eAdd (eV dvTmp3) (eC 2))))
            (eMul (eC 2) (eDescr (eAdd (eV dvTmp3) (eC 3)))))
          (eAdd (eMul (eC 4) (eDescr (eAdd (eV dvTmp3) (eC 4))))
            (eMul (eC 8) (eDescr (eAdd (eV dvTmp3) (eC 5)))))),
        hPushOp3 (eV dvB0) (eV dvTmp2) (eC 0) (eC 1) (eV dvB0) (eC 1)
          (eMul (eC 2) (eV dvB0)) (eC 1)
      ]) wm om rem = some (wm', om, rem') ∧
      rem ≤ rem' + (650 * w + 5200) ∧
      wm' dvHeap = hp0 + 13 ∧
      wm' row = nIn ∧ wm' (row + 1) = 0 ∧ wm' (row + 2) = hp0 ∧ wm' (row + 3) = 1 ∧
      SymOpsMem wm' hp0 (opsP + 4 * numPos) (hp0 + 13)
        [.repeatBlock b0 false tag [(0, 1), (b0, 1), (2 * b0, 1)]] ∧
      (∀ x, 32 ≤ x → x ∉ emitInitSiteClobbers →
        (x < row ∨ row + 4 ≤ x) → (x < hp0 ∨ hp0 + 13 ≤ x) → wm' x = wm x) := by
  intro row tag
  have hw1 : 1 ≤ w := by omega
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hRow300 : 300 ≤ row := by dsimp only [row]; omega
  have hRowHp : row + 4 ≤ hp0 := by dsimp only [row]; omega
  have hg_lt := g.isLt
  obtain ⟨w1, r1, _, hwrap, hr1, hw1_lt, h1_op, h1_ol, h1_hp, h1_r0, h1_r1, h1_r2, h1_r3, fr1⟩ :=
    ig2_alloc_c (R := R) (A := A) (u := u) (Dc := Dc) hw 1 om rem h300 hPos hOpsHp (by omega)
      hwm hNP hOpsP hQ hHp hTot (by linarith only [hrem])
  have h1v : ∀ s, 32 ≤ s → s < 300 →
      s ∉ [dvS1MaxA, dvS1MaxWc, dvS1OpsPtr, dvS1OpsLen, dvHeap, dvTmpD] → w1 s = wm s :=
    fun s h1 h2 h3 => fr1 s h1 h3 (Or.inl (lt_of_lt_of_le h2 hRow300))
  have h1_dc0 : w1 dvCircDc0 = dc0 := (h1v _ (by decide) (by decide) (by decide)).trans hDc0
  have h1_i : w1 dvI = n + g.val := (h1v _ (by decide) (by decide) (by decide)).trans hI
  have h1_n : w1 dvN = n := (h1v _ (by decide) (by decide) (by decide)).trans hN
  have h1_b0 : w1 dvB0 = b0 := (h1v _ (by decide) (by decide) (by decide)).trans hB0
  set base := dc0 + (3 + 6 * g.val)
  have he_sub : evalHExpr w R A Dc w1 (eSub (eV dvI) (eV dvN)) = some g.val := by
    rw [evalHExpr_sub (ig2_eV h1_i) (ig2_eV h1_n) hng_w (by omega) (by omega),
      Nat.add_sub_cancel_left]
  obtain ⟨w2, r2, e2, hr2, hw2_lt, hv2, fr2⟩ :=
    ig2_assign R A Dc hw1 h2_12 u dvTmp3 om r1 hw1_lt
      (evalHExpr_add (ig2_eV h1_dc0)
        (evalHExpr_add (ig2_eC (c := 3) (by omega))
          (evalHExpr_mul (ig2_eC (c := 6) (by omega)) he_sub (by omega) (by omega))
          (by omega))
        (by omega))
      (by dsimp only [hExprCost]; linarith only [hrem, hr1])
  dsimp only [hExprCost] at hr2
  have h2_t3 : w2 dvTmp3 = base := hv2
  obtain ⟨_, _, hg2, hg3, hg4, hg5⟩ := dcCircuitWords_gate C g
  set gt := C.gates g
  set d2 := if gt.tt false false then 1 else 0
  set d3 := if gt.tt false true then 1 else 0
  set d4 := if gt.tt true false then 1 else 0
  set d5 := if gt.tt true true then 1 else 0
  have hd2_le : d2 ≤ 1 := by dsimp only [d2]; split_ifs <;> decide
  have hd3_le : d3 ≤ 1 := by dsimp only [d3]; split_ifs <;> decide
  have hd4_le : d4 ≤ 1 := by dsimp only [d4]; split_ifs <;> decide
  have hd5_le : d5 ≤ 1 := by dsimp only [d5]; split_ifs <;> decide
  have hdescr : ∀ (j v : ℕ), j ≤ 5 → v ≤ 1 →
      (∀ hm : 3 + 6 * g.val + j < 3 + 6 * C.numGates,
        (dcCircuitWords C)[3 + 6 * g.val + j]'(by rw [dcCircuitWords_length]; exact hm) = v) →
      evalHExpr w R A Dc w2 (eDescr (eAdd (eV dvTmp3) (eC j))) = some v := by
    intro j v hj hv hcw
    have hm : 3 + 6 * g.val + j < 3 + 6 * C.numGates := by omega
    have hdv : Dc (base + j) = v := by
      dsimp only [base]; rw [Nat.add_assoc, hDcC _ hm]; exact hcw hm
    have hra : base + j < R * A := by dsimp only [base]; omega
    rw [evalHExpr_descr
      (evalHExpr_add (ig2_eV h2_t3) (ig2_eC (c := j) (by omega)) (by dsimp only [base]; omega))
      hra (by rw [hdv]; omega), hdv]
  have he_d2 := hdescr 2 d2 (by decide) hd2_le (fun _ => hg2)
  have he_d3 := hdescr 3 d3 (by decide) hd3_le (fun _ => hg3)
  have he_d4 := hdescr 4 d4 (by decide) hd4_le (fun _ => hg4)
  have he_d5 := hdescr 5 d5 (by decide) hd5_le (fun _ => hg5)
  have htag_eq : ((3 + d2) + 2 * d3) + (4 * d4 + 8 * d5) = tag := by
    dsimp only [tag, gateTTIdx, d2, d3, d4, d5, gt]
    cases (C.gates g).tt false false <;> cases (C.gates g).tt false true <;>
      cases (C.gates g).tt true false <;> cases (C.gates g).tt true true <;> rfl
  obtain ⟨w3, r3, e3, hr3, hw3_lt, hv3, fr3⟩ :=
    ig2_assign R A Dc hw1 h2_12 u dvTmp2 om r2 hw2_lt
      (evalHExpr_add
        (evalHExpr_add
          (evalHExpr_add (ig2_eC (c := 3) (by omega)) he_d2 (by omega))
          (evalHExpr_mul (ig2_eC (c := 2) (by omega)) he_d3 (by omega) (by omega))
          (by omega))
        (evalHExpr_add
          (evalHExpr_mul (ig2_eC (c := 4) (by omega)) he_d4 (by omega) (by omega))
          (evalHExpr_mul (ig2_eC (c := 8) (by omega)) he_d5 (by omega) (by omega))
          (by omega))
        (by omega))
      (by dsimp only [hExprCost]; linarith only [hrem, hr1, hr2])
  dsimp only [hExprCost] at hr3
  have h3_t2 : w3 dvTmp2 = tag := hv3.trans htag_eq
  have h3_b0 : w3 dvB0 = b0 :=
    (fr3 _ (by decide) (by decide)).trans ((fr2 _ (by decide) (by decide)).trans h1_b0)
  have h3_op : w3 dvS1OpsPtr = hp0 :=
    (fr3 _ (by decide) (by decide)).trans ((fr2 _ (by decide) (by decide)).trans h1_op)
  have h3_ol : w3 dvS1OpsLen = 0 :=
    (fr3 _ (by decide) (by decide)).trans ((fr2 _ (by decide) (by decide)).trans h1_ol)
  have h3_hp : w3 dvHeap = hp0 + 7 := by
    simpa using (fr3 dvHeap (by decide) (by decide)).trans
      ((fr2 dvHeap (by decide) (by decide)).trans h1_hp)
  obtain ⟨w4, r4, e4, hr4, _, h4_hp, h4_sym, fr4⟩ :=
    evalMemStmt_hPushOp3_symOp (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r3)
      (hpLo := hp0 + 7) (preOps := [])
      (cE := eV dvB0) (tE := eV dvTmp2) (o0E := eC 0) (s0E := eC 1)
      (o1E := eV dvB0) (s1E := eC 1) (o2E := eMul (eC 2) (eV dvB0)) (s2E := eC 1)
      (by omega) (by omega) (by simp) le_rfl (by omega)
      (by simp only [List.length_nil]; omega)
      hw3_lt h3_op h3_ol h3_hp (symOpsMem_nil _ _ _ _)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (ig2_varsIn h2_12) (ig2_varsIn h2_12) trivial trivial
      (ig2_varsIn h2_12) trivial (ig2_varsIn h2_12) trivial
      (fun _ hm' => ig2_push_var (by omega) (by omega) h3_b0 hm')
      (fun _ hm' => ig2_push_var (by omega) (by omega) h3_t2 hm')
      (fun _ _ => ⟨trivial, ig2_eC (by omega)⟩)
      (fun _ _ => ⟨trivial, ig2_eC (by omega)⟩)
      (fun _ hm' => ig2_push_var (by omega) (by omega) h3_b0 hm')
      (fun _ _ => ⟨trivial, ig2_eC (by omega)⟩)
      (fun _ hm' => ⟨⟨trivial, trivial⟩,
        evalHExpr_mul (ig2_eC (c := 2) (by omega))
          (ig2_push_var (by omega) (by omega) h3_b0 hm').2 (by omega) hb0_half⟩)
      (fun _ _ => ⟨trivial, ig2_eC (by omega)⟩)
      (by omega) (by omega)
      (by dsimp only [pushOpHdrCost, hExprCost]; linarith only [hrem, hr1, hr2, hr3])
  have hr4' := Nat.sub_le_iff_le_add.mp hr4
  dsimp only [pushOpHdrCost, hExprCost] at hr4'
  have hkr : ∀ j < 4, w4 (row + j) = w1 (row + j) := fun j hj =>
    (fr4 (row + j) (by omega) (ig2_not_mem ig2_push_clob_lt300 (by omega))
      (Or.inl (by omega)) (Or.inl (by omega))).trans
      ((fr3 (row + j) (by omega)
          (ne_of_gt (lt_of_lt_of_le (b := 300) (by decide) (by omega)))).trans
        (fr2 (row + j) (by omega) (ne_of_gt (lt_of_lt_of_le (b := 300) (by decide) (by omega)))))
  refine ⟨w4, r4, hwrap _ w4 r4 (hMemStmt_seq_eq hw1 hw1_lt e2 (hMemStmt_seq_eq hw1 hw2_lt e3 e4)),
    by linarith only [hr1, hr2, hr3, hr4'], by omega,
    (hkr 0 (by omega)).trans h1_r0, (hkr 1 (by omega)).trans h1_r1,
    (hkr 2 (by omega)).trans h1_r2, (hkr 3 (by omega)).trans h1_r3,
    by simpa [List.nil_append, Nat.add_assoc] using symOpsMem_mono (by omega) le_rfl h4_sym,
    fun x hx hn hro hhp =>
      (fr4 x hx (ig2_site_sub_push hn) (by simp only [List.length_nil]; omega) (by omega)).trans
        ((fr3 x hx (ig2_site_ne_t2 hn)).trans
          ((fr2 x hx (ig2_site_ne_t3 hn)).trans (fr1 x hx (ig2_site_sub_alloc hn) hro)))⟩

lemma evalMemStmt_hEmitInitGate {M w R A u eBeta eHigh eu L : ℕ}
    {Dc : ℕ → ℕ} (hw : 12 ≤ w) (hL : 1 ≤ L) (h2Lw : 2 ^ L < 2 ^ (w - 1))
    (hE : eBeta + eHigh + eu = L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ M / 2)
    (C : ModelTransfer.B2Circuit (M / 2)) (DcFin : Fin (2 ^ (eBeta + eHigh) * A) → ℕ)
    {hpCI opsP numPos posIdx hp0 : ℕ} {wm om : ℕ → ℕ} {rem : ℕ}
    (hCDc_ra : wm dvCircDc0 + (3 + 6 * C.numGates) ≤ R * A)
    (hCDc_w : wm dvCircDc0 + (3 + 6 * C.numGates) < 2 ^ (w - 1))
    (hDcC : ∀ m (hm : m < 3 + 6 * C.numGates),
      Dc (wm dvCircDc0 + m) = (dcCircuitWords C)[m]'(by rw [dcCircuitWords_length]; exact hm))
    (hCI : CircuitInfoMemOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C hpCI wm)
    (hCI300 : 300 ≤ hpCI)
    (h300 : 300 ≤ opsP) (hPos : posIdx < numPos) (hOpsHp : opsP + 4 * numPos ≤ hp0)
    (g : Fin C.numGates) (gFin : Fin (2 ^ eHigh))
    (hHpEnd : hp0 + 13 < 2 ^ (w - 1)) (hwm : ∀ a, wm a < 2 ^ w)
    (hI : wm dvI = M / 2 + g.val) (hN : wm dvN = M / 2) (hB0 : wm dvB0 = 2 ^ eBeta)
    (hNP : wm dvCurNumPos = numPos) (hOpsP : wm dvCurOpsPtr = opsP)
    (hQ : wm dvQ = posIdx) (hHp : wm dvHeap = hp0)
    (hTot : wm dvS1Tot = ((baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
      (.gateSite g)).length + (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
        (.gateSite g)).length) * 2 ^ eBeta)
    (hrem : emitInitGateCost w ≤ rem) :
    let pos : (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).Pos :=
      ((.gateSite g, 0), (finVecEquiv eHigh).symm gFin)
    let p := pairedInitProgAt M w eBeta eHigh eu A L hL hfit C DcFin pos
      (pullSlotOffsets eBeta eHigh eu w A L hL hfit C pos)
    let row := opsP + 4 * posIdx
    ∃ wm' rem',
      evalMemStmt w R A u Dc hEmitInitGate wm om rem = some (wm', om, rem') ∧
      rem - emitInitGateCost w ≤ rem' ∧
      wm' row = p.numIn ∧ wm' (row + 1) = p.numHid ∧
      wm' (row + 2) = hp0 ∧ wm' (row + 3) = p.ops.length ∧
      hp0 + 7 * p.ops.length ≤ wm' dvHeap ∧
      wm' dvHeap ≤ hp0 + 13 * p.ops.length ∧
      SymOpsMem wm' hp0 (opsP + 4 * numPos) (wm' dvHeap) p.ops ∧
      (∀ x, 32 ≤ x → x ∉ emitInitSiteClobbers →
        (x < row ∨ row + 4 ≤ x) → (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro pos p row
  have hw1 : 1 ≤ w := by omega
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hB0_half : 2 ^ eBeta < 2 ^ (w - 1) :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) h2Lw
  have hp_nIn : p.numIn = ((baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
      (.gateSite g)).length + (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
        (.gateSite g)).length) * 2 ^ eBeta :=
    pairedInitProgAt_numIn_zero hL hfit C DcFin (.gateSite g) _
  have hTot_p : wm dvS1Tot = p.numIn := hTot.trans hp_nIn.symm
  have hg_lt : M / 2 + g.val < M / 2 + C.numGates := Nat.add_lt_add_left g.isLt _
  have hwu300 : 300 ≤ wm dvWUCnt := le_trans hCI300 hCI.hpLo_le
  have hwu_w : wm dvWUCnt + (M / 2 + g.val) < 2 ^ w := by
    have := hCI.wuCnt_ptr; have := hCI.arc_ptr; have := hCI.termS_ptr; omega
  have hng_w : M / 2 + g.val < 2 ^ w := by omega
  have hwu_eq : wm (wm dvWUCnt + (M / 2 + g.val)) =
      (wireUses C ⟨M / 2 + g.val, hg_lt⟩).length := hCI.wuCnt_eq ⟨M / 2 + g.val, hg_lt⟩
  dsimp only [emitInitGateCost] at hrem ⊢
  obtain ⟨w1, r1, e1, hr1, hw1_lt, hv1, fr1⟩ :=
    ig2_assign_load R A Dc hw1 h2_12 u dvTmp2 om rem hwm
      (evalHExpr_add (ig2_eV (s := dvWUCnt) rfl) (ig2_eV hI) hwu_w) (by omega) hwu_eq
      (by dsimp only [hExprCost]; linarith only [hrem])
  dsimp only [hExprCost] at hr1
  obtain ⟨w2, r2, e2, hr2, hw2_lt, fr2⟩ :=
    ig2_ifZero R A Dc hw1 h2_12 u ig2_sAlloc0 ig2_sGateUsed om r1 hw1_lt (ig2_eV hv1)
      (by dsimp only [hExprCost]; linarith only [hrem, hr1])
  dsimp only [hExprCost] at hr2
  have hk2 : ∀ x, 32 ≤ x → x ≠ dvTmp2 → w2 x = wm x := fun x hx hn =>
    (fr2 x hx).trans (fr1 x hx hn)
  by_cases hwu : wireUses C ⟨M / 2 + g.val, hg_lt⟩ = []
  · rw [hwu, List.length_nil, if_pos rfl] at e2
    have hp_nil : p = emptySymProg (pullSlotOffsets eBeta eHigh eu w A L hL hfit C pos).nIn
        initLib [] := by
      dsimp only [p, pos, pairedInitProgAt]
      rw [if_pos rfl, dif_neg (fun h => h hwu)]
    obtain ⟨w3, r3, e3, _, hr3, _, _, _, h3_hp, h3_r0, h3_r1, h3_r2, h3_r3, fr3⟩ :=
      ig2_alloc_c (R := R) (A := A) (u := u) (Dc := Dc) hw 0 om r2 h300 hPos hOpsHp
        (by omega) hw2_lt
        ((hk2 _ (by decide) (by decide)).trans hNP)
        ((hk2 _ (by decide) (by decide)).trans hOpsP)
        ((hk2 _ (by decide) (by decide)).trans hQ)
        ((hk2 _ (by decide) (by decide)).trans hHp)
        ((hk2 _ (by decide) (by decide)).trans hTot_p)
        (by linarith only [hrem, hr1, hr2])
    refine ⟨w3, r3, hMemStmt_seq_eq hw1 hwm e1 (e2.trans e3),
      Nat.sub_le_iff_le_add.mpr (by linarith only [hr1, hr2, hr3]),
      h3_r0, by rw [hp_nil]; exact h3_r1, h3_r2, by rw [hp_nil]; exact h3_r3,
      by rw [hp_nil, h3_hp]; simp [emptySymProg], by rw [hp_nil, h3_hp]; simp [emptySymProg],
      by rw [hp_nil]; exact symOpsMem_nil _ _ _ _,
      fun x hx hn hro _ =>
        (fr3 x hx (ig2_site_sub_alloc hn) hro).trans (hk2 x hx (ig2_site_ne_t2 hn))⟩
  · have hwu_ne : wireUses C ⟨M / 2 + g.val, hg_lt⟩ ≠ [] := hwu
    rw [if_neg (List.length_pos_of_ne_nil hwu_ne).ne'] at e2
    have houtL := gateSite_outList_eq (eBeta := eBeta) (eHigh := eHigh) hL hfit C g
    rw [dif_pos hwu_ne] at houtL
    have hinL := gateSite_inList_eq (eBeta := eBeta) (eHigh := eHigh) hL hfit C g
    have hSOff : (pullSlotOffsets eBeta eHigh eu w A L hL hfit C
        ((.gateSite g, 0), (finVecEquiv eHigh).symm gFin)).outOff
        ((realArcOfEdge eBeta eHigh eu w A L hL hfit C
          (.src gFin ⟨⟨M / 2 + g.val, hg_lt⟩, hwu_ne⟩)).1.2) = 0 := by
      have hsrc : (pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).arcSrc
          (realArcOfEdge eBeta eHigh eu w A L hL hfit C
            (.src gFin ⟨⟨M / 2 + g.val, hg_lt⟩, hwu_ne⟩)) =
          ((.gateSite g, 0), (finVecEquiv eHigh).symm gFin) := by
        rw [realArcOfEdge_arcSrc]; simp [pairedCircuitEdgeSrc, wireSourceSite]; rfl
      rw [pullSlotOffsets_outOff_edge hL hfit C (.gateSite g) _ _ hsrc]
      dsimp only [edgeBaseArc]; rw [houtL, List.idxOf_cons_self, Nat.zero_mul]
    have hT1Off : (pullSlotOffsets eBeta eHigh eu w A L hL hfit C
        ((.gateSite g, 0), (finVecEquiv eHigh).symm gFin)).inOff
        ((pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).inSlot
          (realArcOfEdge eBeta eHigh eu w A L hL hfit C (.tap gFin (.gateIn1 g))).1) =
        2 ^ eBeta := by
      have hdst : (pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).arcDst
          (realArcOfEdge eBeta eHigh eu w A L hL hfit C (.tap gFin (.gateIn1 g))) =
          ((.gateSite g, 0), (finVecEquiv eHigh).symm gFin) := by
        rw [realArcOfEdge_arcDst]; rfl
      rw [pullSlotOffsets_inOff_edge hL hfit C (.gateSite g) _ _ hdst]
      dsimp only [edgeBaseArc]
      rw [houtL, hinL, List.length_singleton, List.idxOf_cons_self, Nat.add_zero, Nat.one_mul]
    have hT2Off : (pullSlotOffsets eBeta eHigh eu w A L hL hfit C
        ((.gateSite g, 0), (finVecEquiv eHigh).symm gFin)).inOff
        ((pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).inSlot
          (realArcOfEdge eBeta eHigh eu w A L hL hfit C (.tap gFin (.gateIn2 g))).1) =
        2 * 2 ^ eBeta := by
      have hdst : (pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).arcDst
          (realArcOfEdge eBeta eHigh eu w A L hL hfit C (.tap gFin (.gateIn2 g))) =
          ((.gateSite g, 0), (finVecEquiv eHigh).symm gFin) := by
        rw [realArcOfEdge_arcDst]; rfl
      rw [pullSlotOffsets_inOff_edge hL hfit C (.gateSite g) _ _ hdst]
      dsimp only [edgeBaseArc]
      rw [houtL, hinL, List.length_singleton,
        List.idxOf_cons_ne _ (by intro h; cases h), List.idxOf_cons_self]
    have hp_eq : p = ⟨(pullSlotOffsets eBeta eHigh eu w A L hL hfit C pos).nIn, 0, initLib, [],
        [.repeatBlock (2 ^ eBeta) false (3 + (gateTTIdx (C.gates g)).val)
          [(0, 1), (2 ^ eBeta, 1), (2 * 2 ^ eBeta, 1)]]⟩ := by
      refine ig2_prog_eq_of_lane (.gateSite g) gFin ?_
      dsimp only [pairedInitProgAt]
      rw [if_pos rfl, dif_pos hwu_ne]
      rw [Equiv.apply_symm_apply, hSOff, hT1Off, hT2Off]
    obtain ⟨w3, r3, e3, hr3, h3_hp, h3_r0, h3_r1, h3_r2, h3_r3, h3_sym, fr3⟩ :=
      ig2_gate_used (u := u) hw C g om r2 hCDc_ra hCDc_w hDcC hng_w hB0_half
        h300 hPos hOpsHp hHpEnd hw2_lt
        (hk2 _ (by decide) (by decide))
        ((hk2 _ (by decide) (by decide)).trans hI)
        ((hk2 _ (by decide) (by decide)).trans hN)
        ((hk2 _ (by decide) (by decide)).trans hB0)
        ((hk2 _ (by decide) (by decide)).trans hNP)
        ((hk2 _ (by decide) (by decide)).trans hOpsP)
        ((hk2 _ (by decide) (by decide)).trans hQ)
        ((hk2 _ (by decide) (by decide)).trans hHp)
        ((hk2 _ (by decide) (by decide)).trans hTot_p)
        (by linarith only [hrem, hr1, hr2])
    refine ⟨w3, r3, hMemStmt_seq_eq hw1 hwm e1 (e2.trans e3),
      Nat.sub_le_iff_le_add.mpr (by linarith only [hr1, hr2, hr3]),
      h3_r0, by rw [hp_eq]; exact h3_r1, h3_r2, by rw [hp_eq]; exact h3_r3,
      by rw [hp_eq, h3_hp]; simp, by rw [hp_eq, h3_hp]; simp,
      by rw [hp_eq, h3_hp]; exact h3_sym,
      fun x hx hn hro hhp => by
        rw [h3_hp] at hhp
        exact (fr3 x hx hn hro hhp).trans (hk2 x hx (ig2_site_ne_t2 hn))⟩

def emitInitChainOutCost (w : ℕ) : ℕ := 800 * w + 7000

private lemma ig2_chain_prog {M w eBeta eHigh eu A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ M / 2)
    (C : ModelTransfer.B2Circuit (M / 2)) (DcFin : Fin (2 ^ (eBeta + eHigh) * A) → ℕ)
    (c : WireConsumer (M / 2) C.numGates) (gFin : Fin (2 ^ eHigh)) :
    let pos : (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).Pos :=
      ((.chainSite c, 0), (finVecEquiv eHigh).symm gFin)
    let p := pairedInitProgAt M w eBeta eHigh eu A L hL hfit C DcFin pos
      (pullSlotOffsets eBeta eHigh eu w A L hL hfit C pos)
    let dOut := (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.chainSite c)).length
    (dOut = 1 ∨ dOut = 2) ∧ p.numHid = 0 ∧
    p.ops = (if dOut = 1 then
        [SymOp.repeatBlock (2 ^ eBeta) false 2 [(2 ^ eBeta, 1), (0, 1)]]
      else
        [SymOp.repeatBlock (2 ^ eBeta) false 2 [(2 * 2 ^ eBeta, 1), (0, 1)],
         SymOp.repeatBlock (2 ^ eBeta) false 2 [(2 * 2 ^ eBeta, 1), (2 ^ eBeta, 1)]]) := by
  intro pos p dOut
  have hTOff : (pullSlotOffsets eBeta eHigh eu w A L hL hfit C
      ((.chainSite c, 0), (finVecEquiv eHigh).symm gFin)).outOff
      ((realArcOfEdge eBeta eHigh eu w A L hL hfit C (.tap gFin c)).1.2) =
      (if consumerChainIdx C c + 1 < (wireUses C (consumerWire C c)).length then 1 else 0) *
        2 ^ eBeta := by
    have hsrc : (pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).arcSrc
        (realArcOfEdge eBeta eHigh eu w A L hL hfit C (.tap gFin c)) =
        ((.chainSite c, 0), (finVecEquiv eHigh).symm gFin) := by
      rw [realArcOfEdge_arcSrc]; rfl
    rw [pullSlotOffsets_outOff_edge hL hfit C (.chainSite c) _ _ hsrc]
    dsimp only [edgeBaseArc]
    rw [chainSite_tap_idxOf hL hfit C c]
  obtain ⟨e0, hd0, hinL, _⟩ := chainSite_inList_eq (eBeta := eBeta) (eHigh := eHigh) hL hfit C c
  have hiOff_fn : ∀ (ed : PairedCircuitEdge (M / 2) C.numGates eHigh eu w L C),
      (pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).arcDst
        (realArcOfEdge eBeta eHigh eu w A L hL hfit C ed) =
        ((.chainSite c, 0), (finVecEquiv eHigh).symm gFin) →
      (pullSlotOffsets eBeta eHigh eu w A L hL hfit C
        ((.chainSite c, 0), (finVecEquiv eHigh).symm gFin)).inOff
        ((pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).inSlot
          (realArcOfEdge eBeta eHigh eu w A L hL hfit C ed).1) = dOut * 2 ^ eBeta := by
    intro ed hdst
    rw [pullSlotOffsets_inOff_edge hL hfit C (.chainSite c) _ _ hdst]
    have hidx0 : ∀ (x : { e : BaseCircuitArc (M / 2) C.numGates eu w L C //
        baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C e = .chainSite c }),
        (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.chainSite c)).idxOf x = 0 :=
      fun x => by
        have hm := baseArcInList_mem hL hfit C (.chainSite c) x
        rw [hinL] at hm ⊢
        rw [List.mem_singleton.mp hm, List.idxOf_cons_self]
    rw [hidx0, Nat.add_zero]
  have hIOff : (if h0 : consumerChainIdx C c = 0 then
        if hk : wireUses C (consumerWire C c) ≠ [] then
          (pullSlotOffsets eBeta eHigh eu w A L hL hfit C
            ((.chainSite c, 0), (finVecEquiv eHigh).symm gFin)).inOff
            ((pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).inSlot
              (realArcOfEdge eBeta eHigh eu w A L hL hfit C (.src gFin ⟨consumerWire C c, hk⟩)).1)
        else (pullSlotOffsets eBeta eHigh eu w A L hL hfit C
          ((.chainSite c, 0), (finVecEquiv eHigh).symm gFin)).outOff
          ((realArcOfEdge eBeta eHigh eu w A L hL hfit C (.tap gFin c)).1.2)
      else
        let cp := (wireUses C (consumerWire C c))[consumerChainIdx C c - 1]'(by
          have := consumerChainIdx_lt C c; omega)
        if hcPrev : consumerChainIdx C cp + 1 < (wireUses C (consumerWire C cp)).length then
          (pullSlotOffsets eBeta eHigh eu w A L hL hfit C
            ((.chainSite c, 0), (finVecEquiv eHigh).symm gFin)).inOff
            ((pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).inSlot
              (realArcOfEdge eBeta eHigh eu w A L hL hfit C (.chain gFin ⟨cp, hcPrev⟩)).1)
        else (pullSlotOffsets eBeta eHigh eu w A L hL hfit C
          ((.chainSite c, 0), (finVecEquiv eHigh).symm gFin)).outOff
          ((realArcOfEdge eBeta eHigh eu w A L hL hfit C (.tap gFin c)).1.2)) =
      dOut * 2 ^ eBeta := by
    have hmem : c ∈ wireUses C (consumerWire C c) := (mem_wireUses_iff C _ c).mpr rfl
    have hne : wireUses C (consumerWire C c) ≠ [] := List.ne_nil_of_mem hmem
    have hlt : consumerChainIdx C c < (wireUses C (consumerWire C c)).length :=
      consumerChainIdx_lt C c
    have hget : (wireUses C (consumerWire C c))[consumerChainIdx C c]'hlt = c :=
      List.getElem_idxOf hlt
    by_cases h0 : consumerChainIdx C c = 0
    · rw [dif_pos h0, dif_pos hne]
      refine hiOff_fn _ ?_
      rw [realArcOfEdge_arcDst]; dsimp only [pairedCircuitEdgeDst]
      have hhd : (wireUses C (consumerWire C c)).head hne = c := by
        apply Option.some.inj
        rw [List.head_eq_getElem_zero, ← List.getElem?_eq_getElem, ← h0,
          List.getElem?_eq_getElem hlt, hget]
      rw [hhd]
    · rw [dif_neg h0]
      set cp := (wireUses C (consumerWire C c))[consumerChainIdx C c - 1]'(by omega)
      have hpwire : consumerWire C cp = consumerWire C c :=
        (mem_wireUses_iff C _ cp).mp (List.getElem_mem _)
      have hpidx : consumerChainIdx C cp = consumerChainIdx C c - 1 := by
        dsimp only [consumerChainIdx]; rw [hpwire]
        exact (wireUses_nodup C _).idxOf_getElem _ (by omega)
      have hplt : consumerChainIdx C cp + 1 < (wireUses C (consumerWire C cp)).length := by
        rw [hpwire, hpidx]; omega
      dsimp only; rw [dif_pos hplt]
      refine hiOff_fn _ ?_
      rw [realArcOfEdge_arcDst]; dsimp only [pairedCircuitEdgeDst]
      have hsucc : (wireUses C (consumerWire C cp))[consumerChainIdx C cp + 1]'hplt = c := by
        apply Option.some.inj
        rw [← List.getElem?_eq_getElem hplt, hpwire, hpidx,
          Nat.sub_add_cancel (Nat.pos_of_ne_zero h0), List.getElem?_eq_getElem hlt, hget]
      rw [hsucc]
  dsimp only at hIOff
  have hout := chainSite_outList_eq (eBeta := eBeta) (eHigh := eHigh) hL hfit C c
  by_cases hc : consumerChainIdx C c + 1 < (wireUses C (consumerWire C c)).length
  · have hd2 : dOut = 2 := by dsimp only [dOut]; rw [hout, dif_pos hc]; rfl
    have hOOff : (pullSlotOffsets eBeta eHigh eu w A L hL hfit C
        ((.chainSite c, 0), (finVecEquiv eHigh).symm gFin)).outOff
        ((realArcOfEdge eBeta eHigh eu w A L hL hfit C (.chain gFin ⟨c, hc⟩)).1.2) = 0 := by
      have hsrc : (pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).arcSrc
          (realArcOfEdge eBeta eHigh eu w A L hL hfit C (.chain gFin ⟨c, hc⟩)) =
          ((.chainSite c, 0), (finVecEquiv eHigh).symm gFin) := by
        rw [realArcOfEdge_arcSrc]; rfl
      rw [pullSlotOffsets_outOff_edge hL hfit C (.chainSite c) _ _ hsrc]
      dsimp only [edgeBaseArc]; rw [hout, dif_pos hc, List.idxOf_cons_self, Nat.zero_mul]
    rw [if_pos hc, Nat.one_mul] at hTOff
    rw [hd2] at hIOff ⊢
    refine ⟨Or.inr rfl, ?_, ?_⟩
    · dsimp only [p, pos, pairedInitProgAt]; rw [if_pos rfl]
    · change (pairedInitProgAt M w eBeta eHigh eu A L hL hfit C DcFin
          ((.chainSite c, 0), (finVecEquiv eHigh).symm gFin)
          (pullSlotOffsets eBeta eHigh eu w A L hL hfit C
            ((.chainSite c, 0), (finVecEquiv eHigh).symm gFin))).ops = _
      dsimp only [pairedInitProgAt]; rw [if_pos rfl]; dsimp only
      rw [Equiv.apply_symm_apply, dif_pos hc]
      rw [hIOff, hOOff, hTOff, if_neg (by decide : ¬ (2 = 1))]
  · have hd1 : dOut = 1 := by dsimp only [dOut]; rw [hout, dif_neg hc]; rfl
    rw [if_neg hc, Nat.zero_mul] at hTOff
    rw [hd1, Nat.one_mul] at hIOff
    rw [hd1]
    refine ⟨Or.inl rfl, ?_, ?_⟩
    · dsimp only [p, pos, pairedInitProgAt]; rw [if_pos rfl]
    · change (pairedInitProgAt M w eBeta eHigh eu A L hL hfit C DcFin
          ((.chainSite c, 0), (finVecEquiv eHigh).symm gFin)
          (pullSlotOffsets eBeta eHigh eu w A L hL hfit C
            ((.chainSite c, 0), (finVecEquiv eHigh).symm gFin))).ops = _
      dsimp only [pairedInitProgAt]; rw [if_pos rfl]; dsimp only
      rw [Equiv.apply_symm_apply, dif_neg hc]
      rw [hIOff, hTOff, if_pos (rfl : (1 : ℕ) = 1)]

private lemma ig2_chain_emit_two {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 12 ≤ w)
    {hp0 b0 : ℕ} {w5 : ℕ → ℕ} (om : ℕ → ℕ) (r5 : ℕ)
    (hb0_half : b0 < 2 ^ (w - 1)) (hhp300 : 300 ≤ hp0) (hHpEnd : hp0 + 26 < 2 ^ (w - 1))
    (hw5_lt : ∀ a, w5 a < 2 ^ w)
    (h5_b0 : w5 dvB0 = b0) (h5_op : w5 dvS1OpsPtr = hp0)
    (h5_ol : w5 dvS1OpsLen = 0) (h5_hp : w5 dvHeap = hp0 + 14)
    (hrem : 2 * pushOpHdrCost w + 132 * w + 1530 ≤ r5) :
    ∃ w7 r7,
      evalMemStmt w R A u Dc (mSeqList [
        hPushOp2 (eV dvB0) (eC 2) (eMul (eC 2) (eV dvB0)) (eC 1) (eC 0) (eC 1),
        hPushOp2 (eV dvB0) (eC 2) (eMul (eC 2) (eV dvB0)) (eC 1) (eV dvB0) (eC 1)
      ]) w5 om r5 = some (w7, om, r7) ∧
      r5 ≤ r7 + (2 * pushOpHdrCost w + 132 * w + 1530) ∧
      w7 dvHeap = hp0 + 22 ∧
      SymOpsMem w7 hp0 (hp0 + 14) (hp0 + 22)
        [SymOp.repeatBlock b0 false 2 [(2 * b0, 1), (0, 1)],
         SymOp.repeatBlock b0 false 2 [(2 * b0, 1), (b0, 1)]] ∧
      (∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
        (x < hp0 ∨ hp0 + 22 ≤ x) → w7 x = w5 x) := by
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ']; congr 1; omega
  have h0w : 0 < 2 ^ w := lt_of_lt_of_le (by decide) h2_12
  have h1w : 1 < 2 ^ w := lt_of_lt_of_le (by decide) h2_12
  have h2w : 2 < 2 ^ w := lt_of_lt_of_le (by decide) h2_12
  have hb0w : b0 < 2 ^ w := by omega
  have h2b0w : 2 * b0 < 2 ^ w := by omega
  have hhp14_300 : 300 ≤ hp0 + 14 := le_trans hhp300 (Nat.le_add_right _ _)
  have hhp18_300 : 300 ≤ hp0 + 14 + 4 := le_trans hhp14_300 (Nat.le_add_right _ _)
  have hhp0_300 : 300 ≤ hp0 + 7 * 0 := le_trans hhp300 (Nat.le_add_right _ _)
  have hhp7_300 : 300 ≤ hp0 + 7 * 1 := le_trans hhp300 (Nat.le_add_right _ _)
  have hph0 : 0 ≤ pushOpHdrCost w := Nat.zero_le _
  obtain ⟨w6, r6, e6, hr6, h6_ol, h6_hp, h6_sym, fr6⟩ :=
    evalMemStmt_hPushOp2_symOp (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r5)
      (hpLo := hp0 + 14) (preOps := [])
      (cE := eV dvB0) (tE := eC 2) (o0E := eMul (eC 2) (eV dvB0)) (s0E := eC 1)
      (o1E := eC 0) (s1E := eC 1)
      (by omega) (by omega) (by simp) le_rfl (by omega)
      (by simp only [List.length_nil]; omega)
      hw5_lt h5_op h5_ol h5_hp (symOpsMem_nil _ _ _ _)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (ig2_varsIn h2_12) trivial (ig2_varsIn h2_12) trivial trivial trivial
      (fun _ hm' => ig2_push_var hhp0_300 hhp14_300 h5_b0 hm')
      (fun _ _ => ⟨trivial, ig2_eC h2w⟩)
      (fun _ hm' => ⟨⟨trivial, trivial⟩,
        evalHExpr_mul (ig2_eC (c := 2) h2w)
          (ig2_push_var hhp0_300 hhp14_300 h5_b0 hm').2 h2b0w hb0_half⟩)
      (fun _ _ => ⟨trivial, ig2_eC h1w⟩)
      (fun _ _ => ⟨trivial, ig2_eC h0w⟩)
      (fun _ _ => ⟨trivial, ig2_eC h1w⟩)
      hb0w h2w
      (by dsimp only [hExprCost]; linarith only [hrem, hph0])
  have hr6' := Nat.sub_le_iff_le_add.mp hr6; clear hr6
  dsimp only [hExprCost] at hr6'
  have hw6_lt := (evalMemStmt_props w R A u Dc hw1 r5 _ w5 om w6 om r6 e6 hw5_lt).2
  have h6_b0 : w6 dvB0 = b0 :=
    (fr6 _ (by decide) (by decide) (Or.inl (lt_of_lt_of_le (by decide) hhp0_300))
      (Or.inl (lt_of_lt_of_le (by decide) hhp14_300))).trans h5_b0
  have h6_op : w6 dvS1OpsPtr = hp0 :=
    (fr6 _ (by decide) (by decide) (Or.inl (lt_of_lt_of_le (by decide) hhp0_300))
      (Or.inl (lt_of_lt_of_le (by decide) hhp14_300))).trans h5_op
  obtain ⟨w7, r7, e7, hr7, _, h7_hp, h7_sym, fr7⟩ :=
    evalMemStmt_hPushOp2_symOp (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r6)
      (hpLo := hp0 + 14) (preOps := [SymOp.repeatBlock b0 false 2 [(2 * b0, 1), (0, 1)]])
      (cE := eV dvB0) (tE := eC 2) (o0E := eMul (eC 2) (eV dvB0)) (s0E := eC 1)
      (o1E := eV dvB0) (s1E := eC 1)
      (by omega) (by omega) (by simp) (Nat.le_add_right _ _) (by omega)
      (by simp only [List.length_singleton]; omega)
      hw6_lt h6_op h6_ol h6_hp h6_sym
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (ig2_varsIn h2_12) trivial (ig2_varsIn h2_12) trivial (ig2_varsIn h2_12) trivial
      (fun _ hm' => ig2_push_var hhp7_300 hhp18_300 h6_b0 hm')
      (fun _ _ => ⟨trivial, ig2_eC h2w⟩)
      (fun _ hm' => ⟨⟨trivial, trivial⟩,
        evalHExpr_mul (ig2_eC (c := 2) h2w)
          (ig2_push_var hhp7_300 hhp18_300 h6_b0 hm').2 h2b0w hb0_half⟩)
      (fun _ _ => ⟨trivial, ig2_eC h1w⟩)
      (fun _ hm' => ig2_push_var hhp7_300 hhp18_300 h6_b0 hm')
      (fun _ _ => ⟨trivial, ig2_eC h1w⟩)
      hb0w h2w
      (by dsimp only [hExprCost]; linarith only [hrem, hr6'])
  have hr7' := Nat.sub_le_iff_le_add.mp hr7
  dsimp only [hExprCost] at hr7'
  have h22 : hp0 + 14 + 4 + 4 = hp0 + 22 := by omega
  exact ⟨w7, r7, hMemStmt_seq_eq hw1 hw5_lt e6 e7,
    by linarith only [hr6', hr7'],
    h7_hp.trans h22,
    by rw [← h22]; exact h7_sym,
    fun x hx hn hhp =>
      (fr7 x hx hn (by simp only [List.length_singleton]; omega) (by omega)).trans
        (fr6 x hx hn (by simp only [List.length_nil]; omega) (by omega))⟩

private lemma ig2_chain_emit {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 12 ≤ w)
    {opsP numPos posIdx hp0 nIn b0 tsp sIdx dOut : ℕ} {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ)
    (hd12 : dOut = 1 ∨ dOut = 2) (hb0_half : b0 < 2 ^ (w - 1))
    (h300 : 300 ≤ opsP) (hPos : posIdx < numPos) (hOpsHp : opsP + 4 * numPos ≤ hp0)
    (hHpEnd : hp0 + 26 < 2 ^ (w - 1)) (htsp300 : 300 ≤ tsp) (htsp_w : tsp + sIdx < 2 ^ w)
    (hwm : ∀ a, wm a < 2 ^ w) (hTsp : wm dvTermSPtr = tsp) (hI : wm dvI = sIdx)
    (hMem : wm (tsp + sIdx) = dOut) (hB0 : wm dvB0 = b0)
    (hNP : wm dvCurNumPos = numPos) (hOpsP : wm dvCurOpsPtr = opsP)
    (hQ : wm dvQ = posIdx) (hHp : wm dvHeap = hp0) (hTot : wm dvS1Tot = nIn)
    (hrem : 600 * w + 6000 ≤ rem) :
    let row := opsP + 4 * posIdx
    let ops : List SymOp := if dOut = 1 then
        [.repeatBlock b0 false 2 [(b0, 1), (0, 1)]]
      else
        [.repeatBlock b0 false 2 [(2 * b0, 1), (0, 1)],
         .repeatBlock b0 false 2 [(2 * b0, 1), (b0, 1)]]
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mSeqList [
        hAssign dvTmpE (eLoad (eAdd (eV dvTermSPtr) (eV dvI))),
        hAssign dvS1MaxA (eC 0),
        hAssign dvS1MaxWc (eV dvTmpE),
        hAllocOpsRow,
        hIfZero (eSub (eV dvTmpE) (eC 1))
          (hPushOp2 (eV dvB0) (eC 2) (eV dvB0) (eC 1) (eC 0) (eC 1))
          (mSeqList [
            hPushOp2 (eV dvB0) (eC 2) (eMul (eC 2) (eV dvB0)) (eC 1) (eC 0) (eC 1),
            hPushOp2 (eV dvB0) (eC 2) (eMul (eC 2) (eV dvB0)) (eC 1) (eV dvB0) (eC 1)
          ])
      ]) wm om rem = some (wm', om, rem') ∧
      rem ≤ rem' + (600 * w + 6000) ∧
      wm' row = nIn ∧ wm' (row + 1) = 0 ∧ wm' (row + 2) = hp0 ∧ wm' (row + 3) = ops.length ∧
      hp0 + 7 * ops.length ≤ wm' dvHeap ∧ wm' dvHeap ≤ hp0 + 13 * ops.length ∧
      SymOpsMem wm' hp0 (opsP + 4 * numPos) (wm' dvHeap) ops ∧
      (∀ x, 32 ≤ x → x ∉ emitInitSiteClobbers →
        (x < row ∨ row + 4 ≤ x) → (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro row ops
  have hw1 : 1 ≤ w := by omega
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hRow300 : 300 ≤ row := by dsimp only [row]; omega
  have hRowHp : row + 4 ≤ hp0 := by dsimp only [row]; omega
  obtain ⟨w1, r1, e1, hr1, hw1_lt, hv1, fr1⟩ :=
    ig2_assign_load R A Dc hw1 h2_12 u dvTmpE om rem hwm
      (evalHExpr_add (ig2_eV hTsp) (ig2_eV hI) htsp_w) (by omega) hMem
      (by dsimp only [hExprCost]; linarith only [hrem])
  dsimp only [hExprCost] at hr1
  obtain ⟨w2, r2, e2, hr2, hw2_lt, hv2, fr2⟩ :=
    ig2_assign R A Dc hw1 h2_12 u dvS1MaxA om r1 hw1_lt (ig2_eC (c := 0) (by omega))
      (by dsimp only [hExprCost]; linarith only [hrem, hr1])
  dsimp only [hExprCost] at hr2
  have h2_te : w2 dvTmpE = dOut := (fr2 _ (by decide) (by decide)).trans hv1
  obtain ⟨w3, r3, e3, hr3, hw3_lt, hv3, fr3⟩ :=
    ig2_assign R A Dc hw1 h2_12 u dvS1MaxWc om r2 hw2_lt (ig2_eV h2_te)
      (by dsimp only [hExprCost]; linarith only [hrem, hr1, hr2])
  dsimp only [hExprCost] at hr3
  have hk3 : ∀ x, 32 ≤ x → x ∉ [dvTmpE, dvS1MaxA, dvS1MaxWc] → w3 x = wm x := fun x hx hn =>
    (fr3 x hx (fun h => hn (by simp [h]))).trans
      ((fr2 x hx (fun h => hn (by simp [h]))).trans (fr1 x hx (fun h => hn (by simp [h]))))
  obtain ⟨w4, r4, e4, hr4, h4_op, h4_ol, h4_hp, _, _, _, h4_r0, h4_r1, h4_r2, h4_r3, _, fr4⟩ :=
    evalMemStmt_hAllocOpsRow (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r3)
      hw h300 hPos hOpsHp (by omega) hw3_lt
      ((hk3 _ (by decide) (by decide)).trans hNP)
      ((hk3 _ (by decide) (by decide)).trans hOpsP)
      ((hk3 _ (by decide) (by decide)).trans hQ)
      ((hk3 _ (by decide) (by decide)).trans hHp)
      ((hk3 _ (by decide) (by decide)).trans hTot)
      ((fr3 _ (by decide) (by decide)).trans hv2) hv3
      (by dsimp only [allocOpsRowCost]; linarith only [hrem, hr1, hr2, hr3])
  have hr4' := Nat.sub_le_iff_le_add.mp hr4; clear hr4
  dsimp only [allocOpsRowCost] at hr4'
  have hw4_lt := (evalMemStmt_props w R A u Dc hw1 r3 _ w3 om w4 om r4 e4 hw3_lt).2
  have hk4 : ∀ x, 32 ≤ x →
      x ∉ [dvTmpE, dvS1MaxA, dvS1MaxWc, dvS1OpsPtr, dvS1OpsLen, dvHeap, dvTmpD] →
      (x < row ∨ row + 4 ≤ x) → w4 x = wm x := fun x hx hn hro =>
    (fr4 x hx (ig2_not_mem_sub hn) hro).trans (hk3 x hx (ig2_not_mem_sub hn))
  have h4_te : w4 dvTmpE = dOut :=
    (fr4 _ (by decide) (by decide) (Or.inl (lt_of_lt_of_le (by decide) hRow300))).trans
      ((fr3 _ (by decide) (by decide)).trans h2_te)
  have h4_b0 : w4 dvB0 = b0 :=
    (hk4 _ (by decide) (by decide) (Or.inl (lt_of_lt_of_le (by decide) hRow300))).trans hB0
  obtain ⟨w5, r5, e5, hr5, hw5_lt, fr5⟩ :=
    ig2_ifZero R A Dc hw1 h2_12 u ig2_sCh1 ig2_sCh2 om r4 hw4_lt
      (evalHExpr_sub (ig2_eV h4_te) (ig2_eC (c := 1) (by omega))
        (by omega) (by omega) (by omega))
      (by dsimp only [hExprCost]; linarith only [hrem, hr1, hr2, hr3, hr4'])
  dsimp only [hExprCost] at hr5
  have h5_b0 : w5 dvB0 = b0 := (fr5 _ (by decide)).trans h4_b0
  have h5_op : w5 dvS1OpsPtr = hp0 := (fr5 _ (by decide)).trans h4_op
  have h5_ol : w5 dvS1OpsLen = 0 := (fr5 _ (by decide)).trans h4_ol
  have h5_hp : w5 dvHeap = hp0 + 7 * dOut := (fr5 _ (by decide)).trans h4_hp
  rcases hd12 with rfl | rfl
  · rw [if_pos rfl] at e5
    obtain ⟨w6, r6, e6, hr6, _, h6_hp, h6_sym, fr6⟩ :=
      evalMemStmt_hPushOp2_symOp (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r5)
        (hpLo := hp0 + 7) (preOps := [])
        (cE := eV dvB0) (tE := eC 2) (o0E := eV dvB0) (s0E := eC 1) (o1E := eC 0) (s1E := eC 1)
        (by omega) (by omega) (by simp) le_rfl (by omega)
        (by simp only [List.length_nil]; omega)
        hw5_lt h5_op h5_ol (by simpa using h5_hp) (symOpsMem_nil _ _ _ _)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (ig2_varsIn h2_12) trivial (ig2_varsIn h2_12) trivial trivial trivial
        (fun _ hm' => ig2_push_var (by omega) (by omega) h5_b0 hm')
        (fun _ _ => ⟨trivial, ig2_eC (by omega)⟩)
        (fun _ hm' => ig2_push_var (by omega) (by omega) h5_b0 hm')
        (fun _ _ => ⟨trivial, ig2_eC (by omega)⟩)
        (fun _ _ => ⟨trivial, ig2_eC (by omega)⟩)
        (fun _ _ => ⟨trivial, ig2_eC (by omega)⟩)
        (by omega) (by omega)
        (by dsimp only [pushOpHdrCost, hExprCost]; linarith only [hrem, hr1, hr2, hr3, hr4', hr5])
    have hr6' := Nat.sub_le_iff_le_add.mp hr6
    dsimp only [pushOpHdrCost, hExprCost] at hr6'
    have hkr : ∀ j < 4, w6 (row + j) = w4 (row + j) := fun j hj =>
      (fr6 (row + j) (by omega) (ig2_not_mem ig2_push_clob_lt300 (by omega))
        (Or.inl (by omega)) (Or.inl (by omega))).trans (fr5 (row + j) (by omega))
    refine ⟨w6, r6, hMemStmt_seq_eq hw1 hwm e1 (hMemStmt_seq_eq hw1 hw1_lt e2
        (hMemStmt_seq_eq hw1 hw2_lt e3 (hMemStmt_seq_eq hw1 hw3_lt e4 (e5.trans e6)))),
      by linarith only [hr1, hr2, hr3, hr4', hr5, hr6'],
      (hkr 0 (by omega)).trans h4_r0, (hkr 1 (by omega)).trans h4_r1,
      (hkr 2 (by omega)).trans h4_r2, (hkr 3 (by omega)).trans h4_r3,
      by rw [h6_hp]; simp [ops], by rw [h6_hp]; simp [ops],
      by rw [h6_hp]; simpa [ops] using symOpsMem_mono (by omega) le_rfl h6_sym,
      fun x hx hn hro hhp => by
        rw [h6_hp] at hhp
        exact (fr6 x hx (ig2_site_sub_push hn) (by simp only [List.length_nil]; omega)
          (by omega)).trans ((fr5 x hx).trans (hk4 x hx (ig2_site_sub_co hn).2 hro))⟩
  · rw [if_neg (by decide)] at e5
    obtain ⟨w7, r7, e7, hr7, h7_hp, h7_sym, fr7⟩ :=
      ig2_chain_emit_two R A u Dc hw om r5 hb0_half (by omega) hHpEnd hw5_lt
        h5_b0 h5_op h5_ol h5_hp
        (by dsimp only [pushOpHdrCost]; linarith only [hrem, hr1, hr2, hr3, hr4', hr5])
    dsimp only [pushOpHdrCost] at hr7
    have hkr : ∀ j < 4, w7 (row + j) = w4 (row + j) := fun j hj =>
      (fr7 (row + j) (by omega) (ig2_not_mem ig2_push_clob_lt300 (by omega))
        (Or.inl (by omega))).trans (fr5 (row + j) (by omega))
    refine ⟨w7, r7, hMemStmt_seq_eq hw1 hwm e1 (hMemStmt_seq_eq hw1 hw1_lt e2
        (hMemStmt_seq_eq hw1 hw2_lt e3 (hMemStmt_seq_eq hw1 hw3_lt e4 (e5.trans e7)))),
      by linarith only [hr1, hr2, hr3, hr4', hr5, hr7],
      (hkr 0 (by decide)).trans h4_r0, (hkr 1 (by decide)).trans h4_r1,
      (hkr 2 (by decide)).trans h4_r2, (hkr 3 (by decide)).trans h4_r3,
      by rw [h7_hp]; simp [ops], by rw [h7_hp]; simp [ops],
      by rw [h7_hp]; simpa [ops] using symOpsMem_mono (by omega) le_rfl h7_sym,
      fun x hx hn hro hhp => by
        rw [h7_hp] at hhp
        exact (fr7 x hx (ig2_site_sub_push hn) hhp).trans
          ((fr5 x hx).trans (hk4 x hx (ig2_site_sub_co hn).2 hro))⟩

lemma evalMemStmt_hEmitInitChainOut {M w R A u eBeta eHigh eu L : ℕ}
    {Dc : ℕ → ℕ} (hw : 12 ≤ w) (hL : 1 ≤ L) (h2Lw : 2 ^ L < 2 ^ (w - 1))
    (hE : eBeta + eHigh + eu = L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ M / 2)
    (C : ModelTransfer.B2Circuit (M / 2)) (DcFin : Fin (2 ^ (eBeta + eHigh) * A) → ℕ)
    (hNHalf : M / 2 + 3 * C.numGates + 2 < 2 ^ (w - 1))
    {hpCI opsP numPos posIdx hp0 sIdx : ℕ} {wm om : ℕ → ℕ} {rem : ℕ}
    (hCI : CircuitInfoMemOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C hpCI wm)
    (hCI300 : 300 ≤ hpCI)
    (h300 : 300 ≤ opsP) (hPos : posIdx < numPos) (hOpsHp : opsP + 4 * numPos ≤ hp0)
    (hSLo : M / 2 + C.numGates ≤ sIdx) (hSHi : sIdx < M / 2 + 3 * C.numGates + 2)
    (gFin : Fin (2 ^ eHigh))
    (hHpEnd : hp0 + 26 < 2 ^ (w - 1)) (hwm : ∀ a, wm a < 2 ^ w)
    (hI : wm dvI = sIdx) (hN : wm dvN = M / 2) (hNG : wm dvNumGates = C.numGates)
    (hB0 : wm dvB0 = 2 ^ eBeta)
    (hNP : wm dvCurNumPos = numPos) (hOpsP : wm dvCurOpsPtr = opsP)
    (hQ : wm dvQ = posIdx) (hHp : wm dvHeap = hp0)
    (hTot : wm dvS1Tot = ((baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
      (siteFinEquiv (M / 2) C.numGates ⟨sIdx, hSHi⟩)).length +
      (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
        (siteFinEquiv (M / 2) C.numGates ⟨sIdx, hSHi⟩)).length) * 2 ^ eBeta)
    (hrem : emitInitChainOutCost w ≤ rem) :
    let site := siteFinEquiv (M / 2) C.numGates ⟨sIdx, hSHi⟩
    let pos : (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).Pos :=
      ((site, 0), (finVecEquiv eHigh).symm gFin)
    let p := pairedInitProgAt M w eBeta eHigh eu A L hL hfit C DcFin pos
      (pullSlotOffsets eBeta eHigh eu w A L hL hfit C pos)
    let row := opsP + 4 * posIdx
    ∃ wm' rem',
      evalMemStmt w R A u Dc hEmitInitChainOut wm om rem = some (wm', om, rem') ∧
      rem - emitInitChainOutCost w ≤ rem' ∧
      wm' row = p.numIn ∧ wm' (row + 1) = p.numHid ∧
      wm' (row + 2) = hp0 ∧ wm' (row + 3) = p.ops.length ∧
      hp0 + 7 * p.ops.length ≤ wm' dvHeap ∧
      wm' dvHeap ≤ hp0 + 13 * p.ops.length ∧
      SymOpsMem wm' hp0 (opsP + 4 * numPos) (wm' dvHeap) p.ops ∧
      (∀ x, 32 ≤ x → x ∉ emitInitSiteClobbers →
        (x < row ∨ row + 4 ≤ x) → (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro site pos p row
  have hw1 : 1 ≤ w := by omega
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hB0_half : 2 ^ eBeta < 2 ^ (w - 1) :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) h2Lw
  have hp_nIn : p.numIn = ((baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
      site).length + (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
        site).length) * 2 ^ eBeta :=
    pairedInitProgAt_numIn_zero hL hfit C DcFin site _
  have hTot_p : wm dvS1Tot = p.numIn := hTot.trans hp_nIn.symm
  dsimp only [emitInitChainOutCost] at hrem ⊢
  obtain ⟨w1, r1, e1, hr1, hw1_lt, hv1, fr1⟩ :=
    ig2_assign R A Dc hw1 h2_12 u dvTmpA om rem hwm
      (evalHExpr_add (ig2_eV hN) (ig2_eV hNG) (by omega))
      (by dsimp only [hExprCost]; linarith only [hrem])
  dsimp only [hExprCost] at hr1
  obtain ⟨w2, r2, e2, hr2, hw2_lt, hv2, fr2⟩ :=
    ig2_assign R A Dc hw1 h2_12 u dvTmpB om r1 hw1_lt
      (evalHExpr_add
        (evalHExpr_mul (ig2_eC (c := 2) (by omega))
          (ig2_eV ((fr1 _ (by decide) (by decide)).trans hNG)) (by omega) (by omega))
        (ig2_eC (c := 1) (by omega)) (by omega))
      (by dsimp only [hExprCost]; linarith only [hrem, hr1])
  dsimp only [hExprCost] at hr2
  have hk2 : ∀ x, 32 ≤ x → x ∉ [dvTmpA, dvTmpB] → w2 x = wm x := fun x hx hn =>
    (fr2 x hx (fun h => hn (by simp [h]))).trans (fr1 x hx (fun h => hn (by simp [h])))
  obtain ⟨w3, r3, e3, hr3, hw3_lt, fr3⟩ :=
    ig2_ifZero R A Dc hw1 h2_12 u (ig2_sAlloc1P1 1) ig2_sChBody om r2 hw2_lt
      (evalHExpr_ult (ig2_eV ((hk2 _ (by decide) (by decide)).trans hI))
        (evalHExpr_add (ig2_eV ((fr2 _ (by decide) (by decide)).trans hv1))
          (ig2_eV hv2) (by omega)))
      (by dsimp only [hExprCost]; linarith only [hrem, hr1, hr2])
  dsimp only [hExprCost] at hr3
  have hk3 : ∀ x, 32 ≤ x → x ∉ [dvTmpA, dvTmpB] → w3 x = wm x := fun x hx hn =>
    (fr3 x hx).trans (hk2 x hx hn)
  by_cases hch : sIdx < M / 2 + 3 * C.numGates + 1
  · have hch' : sIdx < M / 2 + C.numGates + (2 * C.numGates + 1) := by omega
    rw [if_pos hch', if_neg (by decide)] at e3
    set cIdx := sIdx - (M / 2 + C.numGates)
    set c := consFinEquiv (M / 2) C.numGates ⟨cIdx, by omega⟩
    have hsite_c : site = .chainSite c := by
      apply (siteFinEquiv (M / 2) C.numGates).symm.injective
      dsimp only [site]; rw [Equiv.symm_apply_apply]
      apply Fin.ext; rw [siteFinEquiv_symm_chain]; dsimp only [cIdx]; omega
    obtain ⟨hd12, hp_hid, hp_ops⟩ :=
      ig2_chain_prog (M := M) (eBeta := eBeta) (eHigh := eHigh) hL hfit C DcFin c gFin
    have htsp300 : 300 ≤ wm dvTermSPtr := by
      have := hCI.hpLo_le; have := hCI.wuCnt_ptr; have := hCI.arc_ptr; omega
    have htsp_w : wm dvTermSPtr + sIdx < 2 ^ w := by have := hCI.termS_ptr; omega
    have hdOut_mem : wm (wm dvTermSPtr + sIdx) =
        (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.chainSite c)).length := by
      have h := hCI.siteDOut_eq ⟨sIdx, hSHi⟩
      change wm (wm dvTermSPtr + sIdx) =
        (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).length at h
      rwa [hsite_c] at h
    obtain ⟨w4, r4, e4, hr4, h4_r0, h4_r1, h4_r2, h4_r3, h4_hp1, h4_hp2, h4_sym, fr4⟩ :=
      ig2_chain_emit (R := R) (A := A) (u := u) (Dc := Dc) hw om r3
        hd12 hB0_half h300 hPos hOpsHp hHpEnd htsp300 htsp_w hw3_lt
        (hk3 _ (by decide) (by decide))
        ((hk3 _ (by decide) (by decide)).trans hI)
        ((hk3 _ (by omega) (ig2_not_mem (B := 300) (by decide) (by omega))).trans hdOut_mem)
        ((hk3 _ (by decide) (by decide)).trans hB0)
        ((hk3 _ (by decide) (by decide)).trans hNP)
        ((hk3 _ (by decide) (by decide)).trans hOpsP)
        ((hk3 _ (by decide) (by decide)).trans hQ)
        ((hk3 _ (by decide) (by decide)).trans hHp)
        ((hk3 _ (by decide) (by decide)).trans hTot_p)
        (by linarith only [hrem, hr1, hr2, hr3])
    have hp_hid' : p.numHid = 0 := by dsimp only [p, pos]; rw [hsite_c]; exact hp_hid
    have hp_ops' : p.ops =
        (if (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.chainSite c)).length = 1
          then [SymOp.repeatBlock (2 ^ eBeta) false 2 [(2 ^ eBeta, 1), (0, 1)]]
          else [SymOp.repeatBlock (2 ^ eBeta) false 2 [(2 * 2 ^ eBeta, 1), (0, 1)],
                SymOp.repeatBlock (2 ^ eBeta) false 2 [(2 * 2 ^ eBeta, 1), (2 ^ eBeta, 1)]]) := by
      dsimp only [p, pos]; rw [hsite_c]; exact hp_ops
    exact ⟨w4, r4, hMemStmt_seq_eq hw1 hwm e1 (hMemStmt_seq_eq hw1 hw1_lt e2 (e3.trans e4)),
      Nat.sub_le_iff_le_add.mpr (by linarith only [hr1, hr2, hr3, hr4]),
      h4_r0, h4_r1.trans hp_hid'.symm, h4_r2, by rw [hp_ops']; exact h4_r3,
      by rw [hp_ops']; exact h4_hp1, by rw [hp_ops']; exact h4_hp2,
      by rw [hp_ops']; exact h4_sym,
      fun x hx hn hro hhp => (fr4 x hx hn hro hhp).trans (hk3 x hx (ig2_site_sub_co hn).1)⟩
  · have hch' : ¬ sIdx < M / 2 + C.numGates + (2 * C.numGates + 1) := by omega
    rw [if_neg hch', if_pos rfl] at e3
    have hsite_o : site = .outSite := by
      dsimp only [site, siteFinEquiv, Equiv.coe_fn_mk]
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
        dif_neg (by omega), dif_neg (by omega)]
    have hTOff : (pullSlotOffsets eBeta eHigh eu w A L hL hfit C
        ((.outSite, 0), (finVecEquiv eHigh).symm gFin)).inOff
        ((pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).inSlot
          (realArcOfEdge eBeta eHigh eu w A L hL hfit C (.tap gFin .circOut)).1) = 0 := by
      have hdst : (pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).arcDst
          (realArcOfEdge eBeta eHigh eu w A L hL hfit C (.tap gFin .circOut)) =
          ((.outSite, 0), (finVecEquiv eHigh).symm gFin) := by
        rw [realArcOfEdge_arcDst]; rfl
      rw [pullSlotOffsets_inOff_edge hL hfit C .outSite _ _ hdst]
      obtain ⟨hout, hin⟩ := outSite_lists (eBeta := eBeta) (eHigh := eHigh) hL hfit C
      dsimp only [edgeBaseArc]
      rw [hout, hin, List.length_nil, List.idxOf_cons_self, Nat.zero_add, Nat.zero_mul]
    have hp_eq : p = ⟨(pullSlotOffsets eBeta eHigh eu w A L hL hfit C pos).nIn, 0, initLib, [],
        [.repeatBlock (2 ^ eBeta) false 1 [(0, 1)]]⟩ := by
      dsimp only [p, pos]; rw [hsite_o]
      refine ig2_prog_eq_of_lane .outSite gFin ?_
      dsimp only [pairedInitProgAt]; rw [if_pos rfl]
      rw [Equiv.apply_symm_apply, hTOff]
    obtain ⟨w4, r4, e4, hr4, h4_hp, h4_r0, h4_r1, h4_r2, h4_r3, h4_sym, fr4⟩ :=
      ig2_alloc1_push1 (R := R) (A := A) (u := u) (Dc := Dc) hw 1 om r3
        h300 hPos hOpsHp (by omega) (by omega) (by omega) hw3_lt
        ((hk3 _ (by decide) (by decide)).trans hB0)
        ((hk3 _ (by decide) (by decide)).trans hNP)
        ((hk3 _ (by decide) (by decide)).trans hOpsP)
        ((hk3 _ (by decide) (by decide)).trans hQ)
        ((hk3 _ (by decide) (by decide)).trans hHp)
        ((hk3 _ (by decide) (by decide)).trans hTot_p)
        (by linarith only [hrem, hr1, hr2, hr3])
    refine ⟨w4, r4, hMemStmt_seq_eq hw1 hwm e1 (hMemStmt_seq_eq hw1 hw1_lt e2 (e3.trans e4)),
      Nat.sub_le_iff_le_add.mpr (by linarith only [hr1, hr2, hr3, hr4]),
      h4_r0, by rw [hp_eq]; exact h4_r1, h4_r2, by rw [hp_eq]; exact h4_r3,
      by rw [hp_eq, h4_hp]; simp, by rw [hp_eq, h4_hp]; simp,
      by rw [hp_eq, h4_hp]; exact h4_sym,
      fun x hx hn hro hhp => by
        rw [h4_hp] at hhp
        exact (fr4 x hx (ig2_site_sub_a1p hn) hro hhp).trans (hk3 x hx (ig2_site_sub_co hn).1)⟩

def emitInitVertClobbers : List ℕ :=
  [dvCurOpsPtr, dvQ, dvQBnd, dvScore0, dvI, dvS1Tot] ++ emitInitSiteClobbers

private lemma ig2_vert_lt300 : ∀ y ∈ emitInitVertClobbers, y < 300 := by decide

private lemma ig2_vert_disj_ci :
    ∀ s ∈ [dvWUCnt, dvArcPtr, dvTermSPtr, dvWUMaskPtr, dvWUOffPtr, dvJobOutPtr, dvTermBase],
      s ∉ emitInitVertClobbers := by decide

private lemma ig2_vert_sub_site {x : ℕ} (h : x ∉ emitInitVertClobbers) :
    x ∉ emitInitSiteClobbers := ig2_not_mem_sub h

private lemma ig2_vert_sub_pre {x : ℕ} (h : x ∉ emitInitVertClobbers) :
    x ∉ [dvScore0, dvTmp2, dvI, dvS1Tot] := ig2_not_mem_sub h

private lemma ig2_vert_sub_alloc {x : ℕ} (h : x ∉ emitInitVertClobbers) :
    x ∉ [dvS1MaxA, dvS1MaxWc, dvS1OpsPtr, dvS1OpsLen, dvHeap, dvTmpD] := ig2_not_mem_sub h

private lemma ig2_vert_sub_hdr {x : ℕ} (h : x ∉ emitInitVertClobbers) :
    x ∉ [dvCurOpsPtr, dvHeap] := ig2_not_mem_sub h

private lemma ig2_vert_ne_q {x : ℕ} (h : x ∉ emitInitVertClobbers) : x ≠ dvQ :=
  fun he => h (by rw [he]; decide)

private lemma ig2_vert_ne_qb {x : ℕ} (h : x ∉ emitInitVertClobbers) : x ≠ dvQBnd :=
  fun he => h (by rw [he]; decide)

private lemma ig2_vert_step_cost_bounds (A tpEH eBeta w q : ℕ) (htp : 0 < tpEH) :
    5000 * w + 15000 ≤ emitInitVertOpsStepCost A tpEH eBeta (2 ^ eBeta) w q ∧
    emitInitInPinCost A eBeta w ((q / tpEH) / 2) + (2000 * w + 5000) ≤
      emitInitVertOpsStepCost A tpEH eBeta (2 ^ eBeta) w q ∧
    emitInitGateCost w + (2000 * w + 5000) ≤
      emitInitVertOpsStepCost A tpEH eBeta (2 ^ eBeta) w q ∧
    emitInitChainOutCost w + (2000 * w + 5000) ≤
      emitInitVertOpsStepCost A tpEH eBeta (2 ^ eBeta) w q := by
  have hcond : (q / tpEH) / 2 < (4 + A) * w → q < 2 * ((4 + A) * w) * tpEH := by
    intro h
    have h1 : q / tpEH + 1 ≤ 2 * ((4 + A) * w) := by omega
    have h2 : tpEH * (q / tpEH + 1) ≤ tpEH * (2 * ((4 + A) * w)) :=
      Nat.mul_le_mul_left tpEH h1
    rw [Nat.mul_succ, Nat.mul_comm tpEH (2 * ((4 + A) * w))] at h2
    have hdm := Nat.div_add_mod q tpEH
    have hm := Nat.mod_lt q htp
    omega
  dsimp only [emitInitVertOpsStepCost, emitInitVertOpsBaseCost, emitInitInPinCost,
    emitInitGateCost, emitInitChainOutCost]
  by_cases hs : (q / tpEH) / 2 < (4 + A) * w
  · rw [if_pos hs, if_pos (hcond hs)]; omega
  · rw [if_neg hs]; split_ifs <;> omega

lemma pairedInitProgAt_side_one {M w eBeta eHigh eu A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ M / 2)
    (C : ModelTransfer.B2Circuit (M / 2)) (DcFin : Fin (2 ^ (eBeta + eHigh) * A) → ℕ)
    (site : CircuitSite (M / 2) C.numGates) (g : Fin eHigh → ZMod 2) :
    let p := pairedInitProgAt M w eBeta eHigh eu A L hL hfit C DcFin ((site, 1), g)
      (pullSlotOffsets eBeta eHigh eu w A L hL hfit C ((site, 1), g))
    p.numIn = 0 ∧ p.numHid = 0 ∧ p.ops = [] := by
  have hnIn : (pairedInitProgAt M w eBeta eHigh eu A L hL hfit C DcFin ((site, 1), g)
      (pullSlotOffsets eBeta eHigh eu w A L hL hfit C ((site, 1), g))).numIn = 0 :=
    (pairedInitProgAt_fields M w eBeta eHigh eu A L hL hfit C DcFin ((site, 1), g) _).2.2.trans
      (laneCanonSlots_nBits_one hL hfit C site g)
  refine ⟨hnIn, ?_, ?_⟩
  · dsimp only [pairedInitProgAt]; rw [if_neg (by decide)]; rfl
  · dsimp only [pairedInitProgAt]; rw [if_neg (by decide)]; rfl

private lemma ig2_vertOps_step {M w R A u eBeta eHigh eu L : ℕ}
    {Dc : ℕ → ℕ} (hw : 12 ≤ w) (hL : 1 ≤ L) (hLw : L < w - 1) (h2Lw : 2 ^ L < 2 ^ (w - 1))
    (hE : eBeta + eHigh + eu = L) (hR : R = 2 ^ (eBeta + eHigh)) (hu : u = 2 ^ eu)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ M / 2)
    (C : ModelTransfer.B2Circuit (M / 2)) (DcFin : Fin (2 ^ (eBeta + eHigh) * A) → ℕ)
    (hDcEq : ∀ a : Fin (2 ^ (eBeta + eHigh) * A), Dc a.val = DcFin a)
    (hDcW : ∀ a < R * A, Dc a < 2 ^ w)
    (hNHalf : M / 2 + 3 * C.numGates + 2 < 2 ^ (w - 1)) (hRA_le : R * A ≤ 2 ^ w)
    (hHidW : (3 + eBeta) * 2 ^ eBeta < 2 ^ w)
    {dc0 hpCI opsP numPos kPos hpStart : ℕ}
    (hCDc_ra : dc0 + (3 + 6 * C.numGates) ≤ R * A)
    (hCDc_w : dc0 + (3 + 6 * C.numGates) < 2 ^ (w - 1))
    (hDcC : ∀ m (hm : m < 3 + 6 * C.numGates),
      Dc (dc0 + m) = (dcCircuitWords C)[m]'(by rw [dcCircuitWords_length]; exact hm))
    (lib : List TermCircuit) (hLibPref : ∀ i < initLib.length, lib[i]? = initLib[i]?)
    (hLibOK : LibTrieOK lib [])
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ)
    (_hnp_eq : numPos = 2 * (M / 2 + 3 * C.numGates + 2) * 2 ^ eHigh)
    (hk_lt : kPos < numPos)
    (hCI : CircuitInfoMemOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C hpCI wm)
    (hCI_lt : wm dvTermSPtr + 2 * (M / 2 + 3 * C.numGates + 2) ≤ opsP)
    (h300 : 300 ≤ hpCI) (hOpsHp : opsP + 4 * numPos ≤ hpStart)
    (ix0 : Fin (pairedInitCanonCfgWith eBeta eHigh eu w A L hL hfit C).nX)
    (ig0 : Fin (2 ^ eHigh))
    (hix_eq : ix0.val = kPos / 2 ^ eHigh) (hig_eq : ig0.val = kPos % 2 ^ eHigh)
    (hHpAvail : hpStart + 13 *
        ((pairedInitCanonSymFactorsWith M w eBeta eHigh eu A L hL (by rw [← pow_add, hE])
          hfit C DcFin lib hLibPref hLibOK).p
          ((pairedInitCanonCfgWith eBeta eHigh eu w A L hL hfit C).eX ix0,
            (finVecEquiv eHigh).symm ig0)).ops.length +
        9 * 2 ^ eBeta + 30 < 2 ^ (w - 1))
    (hwm : ∀ a, wm a < 2 ^ w)
    (hQ : wm dvQ = kPos) (hQB : wm dvQBnd = numPos) (hCop : wm dvCurOpsPtr = opsP)
    (hHp : wm dvHeap = hpStart) (hNP : wm dvCurNumPos = numPos) (hDc0 : wm dvCircDc0 = dc0)
    (hN : wm dvN = M / 2) (hNG : wm dvNumGates = C.numGates)
    (hW : wm dvW = w) (hA : wm dvA = A) (hL_m : wm dvL = L) (hEB : wm dvEBeta = eBeta)
    (hB0 : wm dvB0 = 2 ^ eBeta) (hR_m : wm dvR = R) (hU_m : wm dvU = u)
    (hrem : emitInitVertOpsStepCost A (2 ^ eHigh) eBeta (2 ^ eBeta) w kPos ≤ rem) :
    let cf := pairedInitCanonCfgWith eBeta eHigh eu w A L hL hfit C
    let Cinit := pairedInitCanonSymFactorsWith M w eBeta eHigh eu A L hL (by rw [← pow_add, hE])
      hfit C DcFin lib hLibPref hLibOK
    let p0 := Cinit.p (cf.eX ix0, (finVecEquiv eHigh).symm ig0)
    let row := opsP + 4 * kPos
    ∃ wN rN,
      evalMemStmt w R A u Dc (mSeqList [
        hAssign dvScore0 (eMod (eV dvQ) (eV dvJobOutPtr)),
        hAssign dvTmp2 (eDiv (eV dvQ) (eV dvJobOutPtr)),
        hAssign dvI (eDiv (eV dvTmp2) (eC 2)),
        hIfZero (eMod (eV dvTmp2) (eC 2))
          (mSeqList [
            hAssign dvS1Tot (eMul (eAdd (eLoad (eAdd (eV dvTermSPtr) (eV dvI)))
              (eLoad (eAdd (eAdd (eV dvTermSPtr) (eV dvTermBase)) (eV dvI)))) (eV dvB0)),
            hIfZero (eUlt (eV dvI) (eV dvN))
              (hIfZero (eUlt (eV dvI) (eAdd (eV dvN) (eV dvNumGates)))
                hEmitInitChainOut
                hEmitInitGate)
              hEmitInitInPin
          ])
          (mSeqList [
            hAssign dvS1Tot (eC 0),
            hAssign dvS1MaxA (eC 0),
            hAssign dvS1MaxWc (eC 0),
            hAllocOpsRow
          ])
      ]) wm om rem = some (wN, om, rN) ∧
      rem - emitInitVertOpsStepCost A (2 ^ eHigh) eBeta (2 ^ eBeta) w kPos ≤ rN ∧
      wN dvQ = kPos ∧ wN dvQBnd = numPos ∧ wN dvCurOpsPtr = opsP ∧
      wN row = p0.numIn ∧ wN (row + 1) = p0.numHid ∧
      wN (row + 2) = hpStart ∧ wN (row + 3) = p0.ops.length ∧
      hpStart + 7 * p0.ops.length ≤ wN dvHeap ∧
      wN dvHeap ≤ hpStart + 13 * p0.ops.length ∧
      SymOpsMem wN hpStart (opsP + 4 * numPos) (wN dvHeap) p0.ops ∧
      (∀ x, 32 ≤ x → x ∉ emitInitVertClobbers →
        (x < row ∨ row + 4 ≤ x) → (x < hpStart ∨ wN dvHeap ≤ x) → wN x = wm x) := by
  intro cf Cinit p0 row
  have hw1 : 1 ≤ w := by omega
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ']; congr 1; omega
  set numSites := M / 2 + 3 * C.numGates + 2
  let tpEH := 2 ^ eHigh
  have hix_eq' : ix0.val = kPos / tpEH := hix_eq
  have htp_pos : 0 < tpEH := Nat.two_pow_pos eHigh
  have h2eh_half : tpEH < 2 ^ (w - 1) :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) h2Lw
  have hB0_half : 2 ^ eBeta < 2 ^ (w - 1) :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) h2Lw
  have htsp300 : 300 ≤ wm dvTermSPtr := by
    have := hCI.hpLo_le; have := hCI.wuCnt_ptr; have := hCI.arc_ptr; omega
  have h300_ops : 300 ≤ opsP := by omega
  have hRow300 : 300 ≤ row := by dsimp only [row]; omega
  have hHp300 : 300 ≤ hpStart := by omega
  have hk_half : kPos < 2 ^ (w - 1) := by omega
  have hix_half : kPos / tpEH < 2 ^ (w - 1) := lt_of_le_of_lt (Nat.div_le_self _ _) hk_half
  have hHpAvail' : hpStart + 13 * p0.ops.length + 9 * 2 ^ eBeta + 30 < 2 ^ (w - 1) := hHpAvail
  obtain ⟨hc_b, hc_ip, hc_gt, hc_co⟩ :=
    ig2_vert_step_cost_bounds A (2 ^ eHigh) eBeta w kPos htp_pos
  have hrem_b := le_trans hc_b hrem
  have hjob : wm dvJobOutPtr = tpEH := hCI.twoPowEHigh_eq
  obtain ⟨w1, r1, e1, hr1, hw1_lt, hv1, fr1⟩ :=
    ig2_assign R A Dc hw1 h2_12 u dvScore0 om rem hwm
      (evalHExpr_mod (ig2_eV hQ) (ig2_eV hjob) hk_half htp_pos (by omega))
      (by dsimp only [hExprCost]; linarith only [hrem_b])
  dsimp only [hExprCost] at hr1
  obtain ⟨w2, r2, e2, hr2, hw2_lt, hv2, fr2⟩ :=
    ig2_assign R A Dc hw1 h2_12 u dvTmp2 om r1 hw1_lt
      (evalHExpr_div (ig2_eV ((fr1 _ (by decide) (by decide)).trans hQ))
        (ig2_eV ((fr1 _ (by decide) (by decide)).trans hjob)) hk_half htp_pos (by omega))
      (by dsimp only [hExprCost]; linarith only [hrem_b, hr1])
  dsimp only [hExprCost] at hr2
  obtain ⟨w3, r3, e3, hr3, hw3_lt, hv3, fr3⟩ :=
    ig2_assign R A Dc hw1 h2_12 u dvI om r2 hw2_lt
      (evalHExpr_div (ig2_eV hv2) (ig2_eC (c := 2) (by omega)) hix_half (by omega) (by omega))
      (by dsimp only [hExprCost]; linarith only [hrem_b, hr1, hr2])
  dsimp only [hExprCost] at hr3
  obtain ⟨w4, r4, e4, hr4, hw4_lt, fr4⟩ :=
    ig2_ifZero R A Dc hw1 h2_12 u ig2_sVertS0 ig2_sVertS1 om r3 hw3_lt
      (evalHExpr_mod (ig2_eV ((fr3 _ (by decide) (by decide)).trans hv2))
        (ig2_eC (c := 2) (by omega)) hix_half (by omega) (by omega))
      (by dsimp only [hExprCost]; linarith only [hrem_b, hr1, hr2, hr3])
  dsimp only [hExprCost] at hr4
  have hk4 : ∀ x, 32 ≤ x → x ∉ [dvScore0, dvTmp2, dvI] → w4 x = wm x := fun x hx hn =>
    (fr4 x hx).trans ((fr3 x hx (fun h => hn (by simp [h]))).trans
      ((fr2 x hx (fun h => hn (by simp [h]))).trans (fr1 x hx (fun h => hn (by simp [h])))))
  have h4_sc0 : w4 dvScore0 = ig0.val :=
    ((fr4 _ (by decide)).trans ((fr3 _ (by decide) (by decide)).trans
      ((fr2 _ (by decide) (by decide)).trans hv1))).trans hig_eq.symm
  have hix_lt : ix0.val < numSites * 2 := ix0.isLt
  have hs_lt : ix0.val / 2 < numSites := by omega
  set sFin : Fin numSites := ⟨ix0.val / 2, hs_lt⟩
  set sideFin : Fin 2 := ⟨ix0.val % 2, Nat.mod_lt _ (by decide)⟩
  set site0 := siteFinEquiv (M / 2) C.numGates sFin
  have hex_eq : cf.eX ix0 = (site0, sideFin) := rfl
  have h4_i : w4 dvI = sFin.val := by
    rw [fr4 _ (by decide), hv3]; dsimp only [sFin]; rw [hix_eq']
  have hwrap : ∀ {sIf : MemStmt} {wN rN},
      evalMemStmt w R A u Dc sIf w3 om r3 = some (wN, om, rN) →
      evalMemStmt w R A u Dc (mSeqList [
        hAssign dvScore0 (eMod (eV dvQ) (eV dvJobOutPtr)),
        hAssign dvTmp2 (eDiv (eV dvQ) (eV dvJobOutPtr)),
        hAssign dvI (eDiv (eV dvTmp2) (eC 2)), sIf]) wm om rem = some (wN, om, rN) :=
    fun eI => hMemStmt_seq_eq hw1 hwm e1 (hMemStmt_seq_eq hw1 hw1_lt e2
      (hMemStmt_seq_eq hw1 hw2_lt e3 eI))
  by_cases hside : (kPos / tpEH) % 2 = 0
  · rw [if_pos hside] at e4
    have hside0 : sideFin = 0 := Fin.ext (by dsimp only [sideFin]; rw [hix_eq']; exact hside)
    set dOut := (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site0).length
    set dIn := (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site0).length
    have hdSum3 : dOut + dIn ≤ 3 := by
      dsimp only [dOut, dIn]; rw [baseArcOutIn_length_add]; exact baseArcSiteDeg_le_three _ _ _ _
    have hTot_w : (dOut + dIn) * 2 ^ eBeta < 2 ^ w :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : dOut + dIn ≤ 3 + eBeta)) hHidW
    have h4_tsp : w4 dvTermSPtr = wm dvTermSPtr := hk4 _ (by decide) (by decide)
    have h4_tb : w4 dvTermBase = numSites :=
      (hk4 _ (by decide) (by decide)).trans hCI.numSites_eq
    have h4_b0 : w4 dvB0 = 2 ^ eBeta := (hk4 _ (by decide) (by decide)).trans hB0
    have hdo300 : 300 ≤ wm dvTermSPtr + sFin.val := le_trans htsp300 (Nat.le_add_right _ _)
    have hdi300 : 300 ≤ wm dvTermSPtr + numSites + sFin.val :=
      le_trans (le_trans htsp300 (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
    have h4_do : w4 (wm dvTermSPtr + sFin.val) = dOut :=
      (hk4 _ (le_trans (by decide) hdo300)
        (ig2_not_mem (B := 300) (by decide) hdo300)).trans (hCI.siteDOut_eq sFin)
    have h4_di : w4 (wm dvTermSPtr + numSites + sFin.val) = dIn :=
      (hk4 _ (le_trans (by decide) hdi300)
        (ig2_not_mem (B := 300) (by decide) hdi300)).trans (hCI.siteDIn_eq sFin)
    have ha_o : evalHExpr w R A Dc w4 (eAdd (eV dvTermSPtr) (eV dvI)) =
        some (wm dvTermSPtr + sFin.val) :=
      evalHExpr_add (ig2_eV h4_tsp) (ig2_eV h4_i) (by omega)
    have ha_i : evalHExpr w R A Dc w4 (eAdd (eAdd (eV dvTermSPtr) (eV dvTermBase)) (eV dvI)) =
        some (wm dvTermSPtr + numSites + sFin.val) :=
      evalHExpr_add (evalHExpr_add (ig2_eV h4_tsp) (ig2_eV h4_tb) (by omega))
        (ig2_eV h4_i) (by omega)
    obtain ⟨w5, r5, e5, hr5, hw5_lt, hv5, fr5⟩ :=
      ig2_assign_raw R A Dc
        (e := eMul (eAdd (eLoad (eAdd (eV dvTermSPtr) (eV dvI)))
          (eLoad (eAdd (eAdd (eV dvTermSPtr) (eV dvTermBase)) (eV dvI)))) (eV dvB0))
        hw1 h2_12 u dvS1Tot om r4 hw4_lt
        ⟨⟨⟨⟨trivial, trivial⟩, _, ha_o, by omega⟩,
          ⟨⟨⟨trivial, trivial⟩, trivial⟩, _, ha_i, by omega⟩⟩, trivial⟩
        (evalHExpr_mul
          (evalHExpr_add ((evalHExpr_load ha_o).trans (congrArg some h4_do))
            ((evalHExpr_load ha_i).trans (congrArg some h4_di)) (by omega))
          (ig2_eV h4_b0) hTot_w hB0_half)
        (by dsimp only [hExprCost]; linarith only [hrem_b, hr1, hr2, hr3, hr4])
    dsimp only [hExprCost] at hr5
    have hk5 : ∀ x, 32 ≤ x → x ∉ [dvScore0, dvTmp2, dvI, dvS1Tot] → w5 x = wm x :=
      fun x hx hn => (fr5 x hx (fun h => hn (by simp [h]))).trans
        (hk4 x hx (ig2_not_mem_sub hn))
    have h5_i : w5 dvI = sFin.val := (fr5 _ (by decide) (by decide)).trans h4_i
    have h5_n : w5 dvN = M / 2 := (hk5 _ (by decide) (by decide)).trans hN
    obtain ⟨w6, r6, e6, hr6, hw6_lt, fr6⟩ :=
      ig2_ifZero R A Dc hw1 h2_12 u ig2_sVertGeN hEmitInitInPin om r5 hw5_lt
        (evalHExpr_ult (ig2_eV h5_i) (ig2_eV h5_n))
        (by dsimp only [hExprCost]; linarith only [hrem_b, hr1, hr2, hr3, hr4, hr5])
    dsimp only [hExprCost] at hr6
    have hk6 : ∀ x, 32 ≤ x → x ∉ [dvScore0, dvTmp2, dvI, dvS1Tot] → w6 x = wm x :=
      fun x hx hn => (fr6 x hx).trans (hk5 x hx hn)
    have h6_hp : w6 dvHeap = hpStart := (hk6 _ (by decide) (by decide)).trans hHp
    have hCI6 : CircuitInfoMemOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C hpCI w6 :=
      ig2_ci_frame hCI h300 (by rw [h6_hp, hHp]) (fun x hx hn _ => hk6 x hx hn)
    have h6_i : w6 dvI = sFin.val := (fr6 _ (by decide)).trans h5_i
    have h6_tot : w6 dvS1Tot = (dOut + dIn) * 2 ^ eBeta := (fr6 _ (by decide)).trans hv5
    have hkeep_q : ∀ {wN : ℕ → ℕ},
        (∀ x, 32 ≤ x → x ∉ emitInitSiteClobbers →
          (x < row ∨ row + 4 ≤ x) → (x < hpStart ∨ wN dvHeap ≤ x) → wN x = w6 x) →
        wN dvQ = kPos ∧ wN dvQBnd = numPos ∧ wN dvCurOpsPtr = opsP := fun hfr =>
      ⟨(hfr _ (by decide) (by decide) (Or.inl (lt_of_lt_of_le (by decide) hRow300))
          (Or.inl (lt_of_lt_of_le (by decide) hHp300))).trans
          ((hk6 _ (by decide) (by decide)).trans hQ),
       (hfr _ (by decide) (by decide) (Or.inl (lt_of_lt_of_le (by decide) hRow300))
          (Or.inl (lt_of_lt_of_le (by decide) hHp300))).trans
          ((hk6 _ (by decide) (by decide)).trans hQB),
       (hfr _ (by decide) (by decide) (Or.inl (lt_of_lt_of_le (by decide) hRow300))
          (Or.inl (lt_of_lt_of_le (by decide) hHp300))).trans
          ((hk6 _ (by decide) (by decide)).trans hCop)⟩
    by_cases hsM : sFin.val < M / 2
    · rw [if_pos hsM, if_neg (by decide)] at e6
      set kFin : Fin (M / 2) := ⟨sFin.val, hsM⟩
      have hsite_k : site0 = .inPin kFin := by
        dsimp only [site0, siteFinEquiv, Equiv.coe_fn_mk]; rw [dif_pos hsM]
      set pk := pairedInitProgAt M w eBeta eHigh eu A L hL hfit C DcFin
        ((.inPin kFin, 0), (finVecEquiv eHigh).symm ig0)
        (pullSlotOffsets eBeta eHigh eu w A L hL hfit C
          ((.inPin kFin, 0), (finVecEquiv eHigh).symm ig0))
      have hp_f : p0.numIn = pk.numIn ∧ p0.numHid = pk.numHid ∧ p0.ops = pk.ops := by
        dsimp only [p0, Cinit, pairedInitCanonSymFactorsWith, pairedInitProgAtWith]
        rw [hex_eq, hside0, hsite_k]; exact ⟨rfl, rfl, rfl⟩
      have hrem_ip := le_trans hc_ip hrem
      have hkv_eq : kFin.val = (kPos / 2 ^ eHigh) / 2 := by
        dsimp only [kFin, sFin]; rw [hix_eq]
      obtain ⟨w7, r7, e7, hr7, h7_r0, h7_r1, h7_r2, h7_r3, h7_hp1, h7_hp2, h7_sym, fr7⟩ :=
        evalMemStmt_hEmitInitInPin (om := om) (rem := r6)
          hw hL hLw h2Lw hE hR hu hfit C DcFin hDcEq hDcW (by omega) hRA_le hHidW
          hCI6 (by rw [hk6 dvTermSPtr (by decide) (by decide)]; exact hCI_lt)
          h300 hk_lt hOpsHp kFin ig0
          (by change hpStart + 13 * pk.ops.length + 9 * 2 ^ eBeta + 30 < 2 ^ (w - 1)
              rw [← hp_f.2.2]; exact hHpAvail')
          hw6_lt h6_i
          ((fr6 _ (by decide)).trans ((fr5 _ (by decide) (by decide)).trans h4_sc0))
          ((hk6 _ (by decide) (by decide)).trans hW)
          ((hk6 _ (by decide) (by decide)).trans hA)
          ((hk6 _ (by decide) (by decide)).trans hL_m)
          ((hk6 _ (by decide) (by decide)).trans hEB)
          ((hk6 _ (by decide) (by decide)).trans hB0)
          ((hk6 _ (by decide) (by decide)).trans hR_m)
          ((hk6 _ (by decide) (by decide)).trans hU_m)
          ((hk6 _ (by decide) (by decide)).trans hNP)
          ((hk6 _ (by decide) (by decide)).trans hCop)
          ((hk6 _ (by decide) (by decide)).trans hQ) h6_hp
          (by rw [h6_tot]; dsimp only [dOut, dIn]; rw [hsite_k])
          (by rw [hkv_eq]; linarith only [hrem_ip, hr1, hr2, hr3, hr4, hr5, hr6])
      have hr7' := Nat.sub_le_iff_le_add.mp hr7; clear hr7
      rw [hkv_eq] at hr7'
      obtain ⟨hq7, hqb7, hcop7⟩ := hkeep_q fr7
      exact ⟨w7, r7, hwrap (e4.trans (hMemStmt_seq_eq hw1 hw4_lt e5 (e6.trans e7))),
        Nat.sub_le_iff_le_add.mpr (by linarith only [hc_ip, hr1, hr2, hr3, hr4, hr5, hr6, hr7']),
        hq7, hqb7, hcop7, h7_r0.trans hp_f.1.symm, h7_r1.trans hp_f.2.1.symm, h7_r2,
        h7_r3.trans (congrArg List.length hp_f.2.2.symm),
        by rw [hp_f.2.2]; exact h7_hp1, by rw [hp_f.2.2]; exact h7_hp2,
        by rw [hp_f.2.2]; exact h7_sym,
        fun x hx hn hro hhp =>
          (fr7 x hx (ig2_vert_sub_site hn) hro hhp).trans (hk6 x hx (ig2_vert_sub_pre hn))⟩
    · rw [if_neg hsM, if_pos rfl] at e6
      have h6_n : w6 dvN = M / 2 := (fr6 _ (by decide)).trans h5_n
      have h6_ng : w6 dvNumGates = C.numGates := (hk6 _ (by decide) (by decide)).trans hNG
      obtain ⟨w7, r7, e7, hr7, hw7_lt, fr7⟩ :=
        ig2_ifZero R A Dc hw1 h2_12 u hEmitInitChainOut hEmitInitGate om r6 hw6_lt
          (evalHExpr_ult (ig2_eV h6_i)
            (evalHExpr_add (ig2_eV h6_n) (ig2_eV h6_ng) (by omega)))
          (by dsimp only [hExprCost]; linarith only [hrem_b, hr1, hr2, hr3, hr4, hr5, hr6])
      dsimp only [hExprCost] at hr7
      have hk7 : ∀ x, 32 ≤ x → x ∉ [dvScore0, dvTmp2, dvI, dvS1Tot] → w7 x = wm x :=
        fun x hx hn => (fr7 x hx).trans (hk6 x hx hn)
      have h7_hp : w7 dvHeap = hpStart := (fr7 _ (by decide)).trans h6_hp
      have hCI7 : CircuitInfoMemOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C hpCI w7 :=
        ig2_ci_frame hCI h300 (by rw [h7_hp, hHp]) (fun x hx hn _ => hk7 x hx hn)
      by_cases hsG : sFin.val < M / 2 + C.numGates
      · rw [if_pos hsG, if_neg (by decide)] at e7
        set gFin : Fin C.numGates := ⟨sFin.val - M / 2, by omega⟩
        have hsite_g : site0 = .gateSite gFin := by
          dsimp only [site0, siteFinEquiv, Equiv.coe_fn_mk]; rw [dif_neg hsM, dif_pos hsG]
        set pg := pairedInitProgAt M w eBeta eHigh eu A L hL hfit C DcFin
          ((.gateSite gFin, 0), (finVecEquiv eHigh).symm ig0)
          (pullSlotOffsets eBeta eHigh eu w A L hL hfit C
            ((.gateSite gFin, 0), (finVecEquiv eHigh).symm ig0))
        have hp_f : p0.numIn = pg.numIn ∧ p0.numHid = pg.numHid ∧ p0.ops = pg.ops := by
          dsimp only [p0, Cinit, pairedInitCanonSymFactorsWith, pairedInitProgAtWith]
          rw [hex_eq, hside0, hsite_g]; exact ⟨rfl, rfl, rfl⟩
        have h7_dc0 : w7 dvCircDc0 = dc0 := (hk7 _ (by decide) (by decide)).trans hDc0
        have hrem_gt := le_trans hc_gt hrem
        obtain ⟨w8, r8, e8, hr8, h8_r0, h8_r1, h8_r2, h8_r3, h8_hp1, h8_hp2, h8_sym, fr8⟩ :=
          evalMemStmt_hEmitInitGate (u := u) (om := om) (rem := r7)
            hw hL h2Lw hE hfit C DcFin
            (by rw [h7_dc0]; exact hCDc_ra) (by rw [h7_dc0]; exact hCDc_w)
            (fun m hm => by rw [h7_dc0]; exact hDcC m hm)
            hCI7 h300 h300_ops hk_lt hOpsHp gFin ig0 (by omega) hw7_lt
            (by rw [fr7 _ (by decide), h6_i]; dsimp only [gFin]; omega)
            ((fr7 _ (by decide)).trans h6_n)
            ((hk7 _ (by decide) (by decide)).trans hB0)
            ((hk7 _ (by decide) (by decide)).trans hNP)
            ((hk7 _ (by decide) (by decide)).trans hCop)
            ((hk7 _ (by decide) (by decide)).trans hQ) h7_hp
            (by rw [fr7 _ (by decide), h6_tot]; dsimp only [dOut, dIn]; rw [hsite_g])
            (by linarith only [hrem_gt, hr1, hr2, hr3, hr4, hr5, hr6, hr7])
        have hr8' := Nat.sub_le_iff_le_add.mp hr8; clear hr8
        obtain ⟨hq8, hqb8, hcop8⟩ := hkeep_q (fun x hx hn hro hhp =>
          (fr8 x hx hn hro hhp).trans (fr7 x hx))
        exact ⟨w8, r8, hwrap (e4.trans (hMemStmt_seq_eq hw1 hw4_lt e5
            (e6.trans (e7.trans e8)))),
          Nat.sub_le_iff_le_add.mpr
            (by linarith only [hc_gt, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8']),
          hq8, hqb8, hcop8, h8_r0.trans hp_f.1.symm, h8_r1.trans hp_f.2.1.symm, h8_r2,
          h8_r3.trans (congrArg List.length hp_f.2.2.symm),
          by rw [hp_f.2.2]; exact h8_hp1, by rw [hp_f.2.2]; exact h8_hp2,
          by rw [hp_f.2.2]; exact h8_sym,
          fun x hx hn hro hhp =>
            (fr8 x hx (ig2_vert_sub_site hn) hro hhp).trans (hk7 x hx (ig2_vert_sub_pre hn))⟩
      · rw [if_neg hsG, if_pos rfl] at e7
        set pc := pairedInitProgAt M w eBeta eHigh eu A L hL hfit C DcFin
          ((site0, 0), (finVecEquiv eHigh).symm ig0)
          (pullSlotOffsets eBeta eHigh eu w A L hL hfit C
            ((site0, 0), (finVecEquiv eHigh).symm ig0))
        have hp_f : p0.numIn = pc.numIn ∧ p0.numHid = pc.numHid ∧ p0.ops = pc.ops := by
          dsimp only [p0, Cinit, pairedInitCanonSymFactorsWith, pairedInitProgAtWith]
          rw [hex_eq, hside0]; exact ⟨rfl, rfl, rfl⟩
        have hrem_co := le_trans hc_co hrem
        obtain ⟨w8, r8, e8, hr8, h8_r0, h8_r1, h8_r2, h8_r3, h8_hp1, h8_hp2, h8_sym, fr8⟩ :=
          evalMemStmt_hEmitInitChainOut (R := R) (u := u) (Dc := Dc) (om := om) (rem := r7)
            hw hL h2Lw hE hfit C DcFin hNHalf hCI7 h300 h300_ops hk_lt hOpsHp
            (Nat.le_of_not_lt hsG) sFin.isLt ig0 (by omega) hw7_lt
            ((fr7 _ (by decide)).trans h6_i) ((fr7 _ (by decide)).trans h6_n)
            ((fr7 _ (by decide)).trans h6_ng)
            ((hk7 _ (by decide) (by decide)).trans hB0)
            ((hk7 _ (by decide) (by decide)).trans hNP)
            ((hk7 _ (by decide) (by decide)).trans hCop)
            ((hk7 _ (by decide) (by decide)).trans hQ) h7_hp
            ((fr7 _ (by decide)).trans h6_tot)
            (by linarith only [hrem_co, hr1, hr2, hr3, hr4, hr5, hr6, hr7])
        have hr8' := Nat.sub_le_iff_le_add.mp hr8; clear hr8
        obtain ⟨hq8, hqb8, hcop8⟩ := hkeep_q (fun x hx hn hro hhp =>
          (fr8 x hx hn hro hhp).trans (fr7 x hx))
        exact ⟨w8, r8, hwrap (e4.trans (hMemStmt_seq_eq hw1 hw4_lt e5
            (e6.trans (e7.trans e8)))),
          Nat.sub_le_iff_le_add.mpr
            (by linarith only [hc_co, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8']),
          hq8, hqb8, hcop8, h8_r0.trans hp_f.1.symm, h8_r1.trans hp_f.2.1.symm, h8_r2,
          h8_r3.trans (congrArg List.length hp_f.2.2.symm),
          by rw [hp_f.2.2]; exact h8_hp1, by rw [hp_f.2.2]; exact h8_hp2,
          by rw [hp_f.2.2]; exact h8_sym,
          fun x hx hn hro hhp =>
            (fr8 x hx (ig2_vert_sub_site hn) hro hhp).trans (hk7 x hx (ig2_vert_sub_pre hn))⟩
  · rw [if_neg hside] at e4
    have hside1 : sideFin = 1 := Fin.ext (by
      dsimp only [sideFin]; rw [hix_eq']
      have := Nat.mod_lt (kPos / tpEH) (by decide : 0 < 2); omega)
    have hp_f : p0.numIn = 0 ∧ p0.numHid = 0 ∧ p0.ops = [] := by
      dsimp only [p0, Cinit, pairedInitCanonSymFactorsWith, pairedInitProgAtWith]
      rw [hex_eq, hside1]
      exact pairedInitProgAt_side_one hL hfit C DcFin site0 _
    obtain ⟨w5, r5, e5, hr5, hw5_lt, hv5, fr5⟩ :=
      ig2_assign R A Dc hw1 h2_12 u dvS1Tot om r4 hw4_lt (ig2_eC (c := 0) (by omega))
        (by dsimp only [hExprCost]; linarith only [hrem_b, hr1, hr2, hr3, hr4])
    dsimp only [hExprCost] at hr5
    have hk5 : ∀ x, 32 ≤ x → x ∉ [dvScore0, dvTmp2, dvI, dvS1Tot] → w5 x = wm x :=
      fun x hx hn => (fr5 x hx (fun h => hn (by simp [h]))).trans
        (hk4 x hx (ig2_not_mem_sub hn))
    obtain ⟨w6, r6, e6, _, hr6, _, _, _, h6_hp, h6_r0, h6_r1, h6_r2, h6_r3, fr6⟩ :=
      ig2_alloc_c (R := R) (A := A) (u := u) (Dc := Dc) hw 0 om r5 h300_ops hk_lt hOpsHp
        (by omega) hw5_lt
        ((hk5 _ (by decide) (by decide)).trans hNP)
        ((hk5 _ (by decide) (by decide)).trans hCop)
        ((hk5 _ (by decide) (by decide)).trans hQ)
        ((hk5 _ (by decide) (by decide)).trans hHp) hv5
        (by linarith only [hrem_b, hr1, hr2, hr3, hr4, hr5])
    have h6v : ∀ s, 32 ≤ s → s < 300 →
        s ∉ [dvS1MaxA, dvS1MaxWc, dvS1OpsPtr, dvS1OpsLen, dvHeap, dvTmpD] →
        s ∉ [dvScore0, dvTmp2, dvI, dvS1Tot] → w6 s = wm s := fun s h1 h2 h3 h4 =>
      (fr6 s h1 h3 (Or.inl (lt_of_lt_of_le h2 hRow300))).trans (hk5 s h1 h4)
    refine ⟨w6, r6, hwrap (e4.trans (hMemStmt_seq_eq hw1 hw4_lt e5 e6)),
      Nat.sub_le_iff_le_add.mpr (by linarith only [hc_b, hr1, hr2, hr3, hr4, hr5, hr6]),
      (h6v _ (by decide) (by decide) (by decide) (by decide)).trans hQ,
      (h6v _ (by decide) (by decide) (by decide) (by decide)).trans hQB,
      (h6v _ (by decide) (by decide) (by decide) (by decide)).trans hCop,
      h6_r0.trans hp_f.1.symm, h6_r1.trans hp_f.2.1.symm, h6_r2,
      by rw [hp_f.2.2]; exact h6_r3,
      by rw [hp_f.2.2, h6_hp]; simp, by rw [hp_f.2.2, h6_hp]; simp,
      by rw [hp_f.2.2]; exact symOpsMem_nil _ _ _ _,
      fun x hx hn hro _ =>
        (fr6 x hx (ig2_vert_sub_alloc hn) hro).trans (hk5 x hx (ig2_vert_sub_pre hn))⟩

lemma evalMemStmt_hEmitInitVertOps {M w R A u eBeta eHigh eu L : ℕ}
    {Dc : ℕ → ℕ} (hw : 12 ≤ w) (hL : 1 ≤ L) (hLw : L < w - 1) (h2Lw : 2 ^ L < 2 ^ (w - 1))
    (hE : eBeta + eHigh + eu = L) (hR : R = 2 ^ (eBeta + eHigh)) (hu : u = 2 ^ eu)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ M / 2)
    (C : ModelTransfer.B2Circuit (M / 2)) (DcFin : Fin (2 ^ (eBeta + eHigh) * A) → ℕ)
    (hDcEq : ∀ a : Fin (2 ^ (eBeta + eHigh) * A), Dc a.val = DcFin a)
    (hDcW : ∀ a < R * A, Dc a < 2 ^ w)
    (hNHalf : M / 2 + 3 * C.numGates + 2 < 2 ^ (w - 1)) (hRA_le : R * A ≤ 2 ^ w)
    (hHidW : (3 + eBeta) * 2 ^ eBeta < 2 ^ w)
    {hpCI opsP : ℕ} {wm om : ℕ → ℕ} {rem : ℕ}
    (hCDc_ra : wm dvCircDc0 + (3 + 6 * C.numGates) ≤ R * A)
    (hCDc_w : wm dvCircDc0 + (3 + 6 * C.numGates) < 2 ^ (w - 1))
    (hDcC : ∀ m (hm : m < 3 + 6 * C.numGates),
      Dc (wm dvCircDc0 + m) = (dcCircuitWords C)[m]'(by rw [dcCircuitWords_length]; exact hm))
    (lib : List TermCircuit) (hLibPref : ∀ i < initLib.length, lib[i]? = initLib[i]?)
    (hLibOK : LibTrieOK lib [])
    (hCI : CircuitInfoMemOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C hpCI wm)
    (hCI_lt : wm dvTermSPtr + 2 * (M / 2 + 3 * C.numGates + 2) ≤ opsP)
    (h300 : 300 ≤ hpCI)
    (hHpEnd : opsP + 4 * (2 * (M / 2 + 3 * C.numGates + 2) * 2 ^ eHigh) +
      13 * (∑ pos : (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).Pos,
        ((pairedInitCanonSymFactorsWith M w eBeta eHigh eu A L hL (by rw [← pow_add, hE])
          hfit C DcFin lib hLibPref hLibOK).p pos).ops.length) +
      9 * 2 ^ eBeta + 30 < 2 ^ (w - 1))
    (hwm : ∀ a, wm a < 2 ^ w)
    (hHp : wm dvHeap = opsP) (hNP : wm dvCurNumPos = 2 * (M / 2 + 3 * C.numGates + 2) * 2 ^ eHigh)
    (hN : wm dvN = M / 2) (hNG : wm dvNumGates = C.numGates)
    (hW : wm dvW = w) (hA : wm dvA = A) (hL_m : wm dvL = L) (hEB : wm dvEBeta = eBeta)
    (hB0 : wm dvB0 = 2 ^ eBeta) (hR_m : wm dvR = R) (hU_m : wm dvU = u)
    (hrem : emitInitVertOpsCost (2 * (M / 2 + 3 * C.numGates + 2) * 2 ^ eHigh)
      A (2 ^ eHigh) eBeta (2 ^ eBeta) w ≤ rem) :
    let cf := pairedInitCanonCfgWith eBeta eHigh eu w A L hL hfit C
    let Cinit := pairedInitCanonSymFactorsWith M w eBeta eHigh eu A L hL (by rw [← pow_add, hE])
      hfit C DcFin lib hLibPref hLibOK
    let numPos := cf.nX * 2 ^ eHigh
    ∃ wm' rem',
      evalMemStmt w R A u Dc hEmitInitVertOps wm om rem = some (wm', om, rem') ∧
      rem - emitInitVertOpsCost numPos A (2 ^ eHigh) eBeta (2 ^ eBeta) w ≤ rem' ∧
      wm' dvCurOpsPtr = opsP ∧
      opsP + 4 * numPos ≤ wm' dvHeap ∧
      wm' dvHeap ≤ opsP + 4 * numPos +
        13 * (∑ pos : cf.G.Pos, (Cinit.p pos).ops.length) ∧
      (∀ (ix : Fin cf.nX) (ig : Fin (2 ^ eHigh)),
        let posIdx := ix.val * 2 ^ eHigh + ig.val
        let pos : cf.G.Pos := (cf.eX ix, (finVecEquiv eHigh).symm ig)
        let p := Cinit.p pos
        let row := opsP + 4 * posIdx
        wm' row = p.numIn ∧ wm' (row + 1) = p.numHid ∧
        opsP + 4 * numPos ≤ wm' (row + 2) ∧
        wm' (row + 2) + 7 * p.ops.length ≤ wm' dvHeap ∧
        SymOpsMem wm' (wm' (row + 2)) (opsP + 4 * numPos) (wm' dvHeap) p.ops ∧
        wm' (row + 3) = p.ops.length) ∧
      (∀ x, 32 ≤ x → x ∉ emitInitVertClobbers →
        (x < opsP ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro cf Cinit numPos
  have hw1 : 1 ≤ w := by omega
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ']; congr 1; omega
  set numSites := M / 2 + 3 * C.numGates + 2
  set tpEH := 2 ^ eHigh
  have htp_pos : 0 < tpEH := Nat.two_pow_pos eHigh
  have hcf_nX : cf.nX = 2 * numSites := Nat.mul_comm _ _
  have hnp_eq : numPos = 2 * numSites * tpEH := by dsimp only [numPos, tpEH]; rw [hcf_nX]
  have h300_ops : 300 ≤ opsP := by
    have := hCI.hpLo_le; have := hCI.wuCnt_ptr; have := hCI.arc_ptr; omega
  have hHpEnd' : opsP + 4 * numPos +
      13 * (∑ pos : cf.G.Pos, (Cinit.p pos).ops.length) + 9 * 2 ^ eBeta + 30 < 2 ^ (w - 1) := by
    rw [hnp_eq]; exact hHpEnd
  have hnp_half : numPos < 2 ^ (w - 1) := by omega
  have hNP' : wm dvCurNumPos = numPos := hNP.trans hnp_eq.symm
  have hrem' : emitInitVertOpsCost numPos A tpEH eBeta (2 ^ eBeta) w ≤ rem := by
    rw [hnp_eq]; exact hrem
  have hsum_le := ig2_vertOps_sum_le numPos A tpEH eBeta (2 ^ eBeta) w
  have hrem_sum := le_trans hsum_le hrem'
  have hrem_lo : 500 * w + 1000 ≤ rem := le_trans (Nat.le_add_left _ _) hrem_sum
  have hidx_lt : ∀ (ix : Fin cf.nX) (ig : Fin tpEH), ix.val * tpEH + ig.val < numPos := by
    intro ix ig
    have hm := Nat.mul_le_mul_right tpEH (Nat.succ_le_of_lt ix.isLt)
    rw [Nat.succ_mul] at hm
    have := ig.isLt
    change ix.val * tpEH + ig.val < cf.nX * tpEH; omega
  have huniq : ∀ (ix1 ix2 : Fin cf.nX) (ig1 ig2 : Fin tpEH),
      ix1.val * tpEH + ig1.val = ix2.val * tpEH + ig2.val ↔ ix1 = ix2 ∧ ig1 = ig2 := by
    intro ix1 ix2 ig1 ig2
    refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
    have hd := congrArg (· / tpEH) h
    have hm := congrArg (· % tpEH) h
    rw [Nat.mul_comm ix1.val, Nat.mul_add_div htp_pos, Nat.div_eq_of_lt ig1.isLt, Nat.add_zero,
      Nat.mul_comm ix2.val, Nat.mul_add_div htp_pos, Nat.div_eq_of_lt ig2.isLt,
      Nat.add_zero] at hd
    rw [Nat.add_comm _ ig1.val, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ig1.isLt,
      Nat.add_comm _ ig2.val, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ig2.isLt] at hm
    exact ⟨Fin.ext hd, Fin.ext hm⟩
  let opsPref : ℕ → ℕ := fun m =>
    ∑ ix : Fin cf.nX, ∑ ig : Fin tpEH,
      if ix.val * tpEH + ig.val < m then
        (Cinit.p (cf.eX ix, (finVecEquiv eHigh).symm ig)).ops.length
      else 0
  have hopsPref_full : opsPref numPos = ∑ pos : cf.G.Pos, (Cinit.p pos).ops.length := by
    have h2 : opsPref numPos = ∑ ix : Fin cf.nX, ∑ ig : Fin tpEH,
        (Cinit.p (cf.eX ix, (finVecEquiv eHigh).symm ig)).ops.length :=
      Finset.sum_congr rfl fun ix _ => Finset.sum_congr rfl fun ig _ => if_pos (hidx_lt ix ig)
    rw [h2]
    refine (Fintype.sum_prod_type (fun q : Fin cf.nX × Fin tpEH =>
      (Cinit.p (cf.eX q.1, (finVecEquiv eHigh).symm q.2)).ops.length)).symm.trans ?_
    exact Fintype.sum_equiv (Equiv.prodCongr cf.eX (finVecEquiv eHigh).symm) _
      (fun pos => (Cinit.p pos).ops.length) fun _ => rfl
  have hopsPref_step : ∀ (ix0 : Fin cf.nX) (ig0 : Fin tpEH),
      let k := ix0.val * tpEH + ig0.val
      opsPref (k + 1) = opsPref k +
        (Cinit.p (cf.eX ix0, (finVecEquiv eHigh).symm ig0)).ops.length ∧
      opsPref (k + 1) ≤ opsPref numPos := by
    intro ix0 ig0 k
    have hle_np : k + 1 ≤ numPos := hidx_lt ix0 ig0
    have heq_sum : opsPref (k + 1) = opsPref k + ∑ ix : Fin cf.nX, ∑ ig : Fin tpEH,
        if ix = ix0 ∧ ig = ig0 then
          (Cinit.p (cf.eX ix0, (finVecEquiv eHigh).symm ig0)).ops.length
        else 0 := by
      dsimp only [opsPref]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ix _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ig _ => ?_
      by_cases he : ix = ix0 ∧ ig = ig0
      · rcases he with ⟨rfl, rfl⟩
        rw [if_pos (Nat.lt_succ_self _), if_neg (Nat.lt_irrefl _),
          if_pos ⟨rfl, rfl⟩, Nat.zero_add]
      · have hne : ix.val * tpEH + ig.val ≠ k := fun h => he ((huniq ix ix0 ig ig0).mp h)
        by_cases hlt : ix.val * tpEH + ig.val < k
        · rw [if_pos (by omega), if_pos hlt, if_neg he, Nat.add_zero]
        · rw [if_neg (by omega), if_neg hlt, if_neg he, Nat.add_zero]
    have hdelta : (∑ ix : Fin cf.nX, ∑ ig : Fin tpEH,
        if ix = ix0 ∧ ig = ig0 then
          (Cinit.p (cf.eX ix0, (finVecEquiv eHigh).symm ig0)).ops.length
        else 0) = (Cinit.p (cf.eX ix0, (finVecEquiv eHigh).symm ig0)).ops.length := by
      rw [Finset.sum_eq_single ix0
        (fun ix _ hne => Finset.sum_eq_zero fun _ _ => if_neg fun h => hne h.1)
        (fun h => absurd (Finset.mem_univ _) h)]
      rw [Finset.sum_eq_single ig0
        (fun ig _ hne => if_neg fun h => hne h.2)
        (fun h => absurd (Finset.mem_univ _) h), if_pos ⟨rfl, rfl⟩]
    refine ⟨by rw [heq_sum, hdelta], Finset.sum_le_sum fun ix _ => Finset.sum_le_sum fun ig _ => ?_⟩
    by_cases h : ix.val * tpEH + ig.val < k + 1
    · rw [if_pos h, if_pos (lt_of_lt_of_le h hle_np)]
    · rw [if_neg h]; exact Nat.zero_le _
  obtain ⟨w1, r1, e1, hr1, hw1_lt, hv1, fr1⟩ :=
    ig2_assign R A Dc hw1 h2_12 u dvCurOpsPtr om rem hwm (ig2_eV hHp)
      (by dsimp only [hExprCost]; linarith only [hrem_lo])
  dsimp only [hExprCost] at hr1
  obtain ⟨w2, r2, e2, hr2, hw2_lt, hv2, fr2⟩ :=
    ig2_assign R A Dc hw1 h2_12 u dvHeap om r1 hw1_lt
      (evalHExpr_add (ig2_eV ((fr1 _ (by decide) (by decide)).trans hHp))
        (evalHExpr_mul (ig2_eC (c := 4) (by omega))
          (ig2_eV ((fr1 _ (by decide) (by decide)).trans hNP')) (by omega) hnp_half)
        (by omega))
      (by dsimp only [hExprCost]; linarith only [hrem_lo, hr1])
  dsimp only [hExprCost] at hr2
  have hk2 : ∀ x, 32 ≤ x → x ∉ [dvCurOpsPtr, dvHeap] → w2 x = wm x := fun x hx hn =>
    (fr2 x hx (fun h => hn (by simp [h]))).trans (fr1 x hx (fun h => hn (by simp [h])))
  have h2_cop : w2 dvCurOpsPtr = opsP := (fr2 _ (by decide) (by decide)).trans hv1
  have h2_np : w2 dvCurNumPos = numPos := (hk2 _ (by decide) (by decide)).trans hNP'
  let InvQ : ℕ → (ℕ → ℕ) → Prop := fun m w' =>
    w' dvQBnd = numPos ∧ w' dvQ = numPos - m ∧ (0 < m → w' dvQ < numPos) ∧
    w' dvCurOpsPtr = opsP ∧
    opsP + 4 * numPos ≤ w' dvHeap ∧
    w' dvHeap ≤ opsP + 4 * numPos + 13 * opsPref (numPos - m) ∧
    (∀ (ix : Fin cf.nX) (ig : Fin tpEH), ix.val * tpEH + ig.val < numPos - m →
      let posIdx := ix.val * tpEH + ig.val
      let p := Cinit.p (cf.eX ix, (finVecEquiv eHigh).symm ig)
      let row := opsP + 4 * posIdx
      w' row = p.numIn ∧ w' (row + 1) = p.numHid ∧
      opsP + 4 * numPos ≤ w' (row + 2) ∧
      w' (row + 2) + 7 * p.ops.length ≤ w' dvHeap ∧
      SymOpsMem w' (w' (row + 2)) (opsP + 4 * numPos) (w' dvHeap) p.ops ∧
      w' (row + 3) = p.ops.length) ∧
    (∀ x, 32 ≤ x → x ∉ emitInitVertClobbers → (x < opsP ∨ w' dvHeap ≤ x) → w' x = w2 x)
  obtain ⟨w3, om3, r3, e3, hr3, hIF3⟩ :=
    ig2_hForRange_run_sum (R := R) (A := A) (u := u) (Dc := Dc) hw1
      dvQ dvQBnd ⟨by decide, lt_of_lt_of_le (by decide) h2_12⟩
      ⟨by decide, lt_of_lt_of_le (by decide) h2_12⟩ (by decide)
      (eC 0) (eV dvCurNumPos) ig2_sVertBody (emitInitVertOpsStepCost A tpEH eBeta (2 ^ eBeta) w)
      (by decide) (by decide) trivial (ig2_varsIn h2_12) w2 om r2 0 numPos hw2_lt
      trivial (ig2_eC (by omega))
      (fun wm1 hm1 => ⟨trivial, ig2_eV ((hm1 _ (by decide) (by decide)).trans h2_np)⟩)
      (Nat.zero_le _) (by omega) InvQ
      (fun _ wa wb heq ⟨hb, hq, hlt, hcop, hhp1, hhp2, hrows, hfr⟩ => by
        have hhp_eq : wb dvHeap = wa dvHeap := (heq _ (by decide)).symm
        refine ⟨(heq _ (by decide)).symm.trans hb, (heq _ (by decide)).symm.trans hq,
          fun hm => lt_of_eq_of_lt (heq dvQ (by decide)).symm (hlt hm),
          (heq _ (by decide)).symm.trans hcop, hhp_eq ▸ hhp1, hhp_eq ▸ hhp2,
          fun ix ig hlt' => ?_,
          fun x hx hn hrg => (heq x hx).symm.trans (hfr x hx hn (hhp_eq ▸ hrg))⟩
        obtain ⟨s0, s1, s2, s3, ssym, slen⟩ := hrows ix ig hlt'
        have hre : ∀ j, wb (opsP + 4 * (ix.val * tpEH + ig.val) + j) =
            wa (opsP + 4 * (ix.val * tpEH + ig.val) + j) := fun j => (heq _ (by omega)).symm
        refine ⟨(hre 0).trans s0, (hre 1).trans s1, by rw [hre 2]; exact s2,
          by rw [hre 2, hhp_eq]; exact s3,
          by rw [hre 2, hhp_eq]
             exact symOpsMem_frame ssym (fun x hx1 _ => (heq x (by omega)).symm)
               (fun x hx1 _ => (heq x (by omega)).symm),
          (hre 3).trans slen⟩)
      (fun wb heq => by
        have h0 : numPos - (numPos - 0) = 0 := by omega
        refine ⟨by rw [heq _ (by decide), Function.update_self],
          by rw [heq _ (by decide), Function.update_of_ne (by decide), Function.update_self, h0],
          fun hm => by
            rw [heq _ (by decide), Function.update_of_ne (by decide), Function.update_self]; omega,
          by rw [heq _ (by decide), Function.update_of_ne (by decide),
               Function.update_of_ne (by decide), h2_cop],
          by rw [heq _ (by decide), Function.update_of_ne (by decide),
               Function.update_of_ne (by decide), hv2],
          by rw [heq _ (by decide), Function.update_of_ne (by decide),
               Function.update_of_ne (by decide), hv2]; exact Nat.le_add_right _ _,
          fun _ _ h => absurd h (by omega),
          fun x hx hn _ => by
            rw [heq x hx, Function.update_of_ne (ig2_vert_ne_qb hn),
              Function.update_of_ne (ig2_vert_ne_q hn)]⟩)
      (fun _ _ ⟨hb, hq, hlt, _, _, _, _, _⟩ => ⟨hb, hq, hlt⟩)
      (fun m w' omW remW hm _ ⟨hb_eq, hq_eq, hlt_q, hcop_eq, hhp_lo, hhp_hi, hrows, hfr_w⟩
          hwlt hrmW => by
        set kPos := numPos - m
        have hk_lt : kPos < numPos := hq_eq ▸ hlt_q hm
        have hix_lt : kPos / tpEH < cf.nX :=
          Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk_lt)
        set ix0 : Fin cf.nX := ⟨kPos / tpEH, hix_lt⟩
        set ig0 : Fin tpEH := ⟨kPos % tpEH, Nat.mod_lt _ htp_pos⟩
        have hk_dec : ix0.val * tpEH + ig0.val = kPos := by
          dsimp only [ix0, ig0]; rw [Nat.mul_comm, Nat.div_add_mod]
        obtain ⟨hstep_eq, hstep_le⟩ := hopsPref_step ix0 ig0
        rw [hk_dec] at hstep_eq hstep_le
        have hkw : ∀ x, 32 ≤ x → x ∉ emitInitVertClobbers →
            (x < opsP ∨ w' dvHeap ≤ x) → w' x = wm x := fun x hx hn hrg =>
          (hfr_w x hx hn hrg).trans (hk2 x hx (ig2_vert_sub_hdr hn))
        have hkv : ∀ s, 32 ≤ s → s < 300 → s ∉ emitInitVertClobbers → w' s = wm s :=
          fun s h1 h2 h3 => hkw s h1 h3 (Or.inl (lt_of_lt_of_le h2 h300_ops))
        have hCI_w : CircuitInfoMemOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C hpCI w' :=
          ig2_ci_frame hCI h300 (by rw [hHp]; exact le_trans (Nat.le_add_right _ _) hhp_lo)
            (fun x hx hn hlt' => hkw x hx hn (Or.inl (lt_of_lt_of_le hlt' hCI_lt)))
            ig2_vert_lt300 ig2_vert_disj_ci
        set hpStart := w' dvHeap
        have hHpAv : hpStart +
            13 * (Cinit.p (cf.eX ix0, (finVecEquiv eHigh).symm ig0)).ops.length +
            9 * 2 ^ eBeta + 30 < 2 ^ (w - 1) := by
          rw [← hopsPref_full] at hHpEnd'; omega
        obtain ⟨wN, rN, eN, hrN, hN_q, hN_qb, hN_cop, hN_r0, hN_r1, hN_r2, hN_r3,
            hN_hp1, hN_hp2, hN_sym, frN⟩ :=
          ig2_vertOps_step hw hL hLw h2Lw hE hR hu hfit C DcFin hDcEq hDcW hNHalf hRA_le hHidW
            hCDc_ra hCDc_w hDcC lib hLibPref hLibOK omW remW hnp_eq hk_lt hCI_w
            (by rw [hkv dvTermSPtr (by decide) (by decide) (by decide)]; exact hCI_lt)
            h300 hhp_lo ix0 ig0 rfl rfl hHpAv hwlt hq_eq hb_eq hcop_eq rfl
            ((hkv _ (by decide) (by decide) (by decide)).trans hNP')
            (hkv _ (by decide) (by decide) (by decide))
            ((hkv _ (by decide) (by decide) (by decide)).trans hN)
            ((hkv _ (by decide) (by decide) (by decide)).trans hNG)
            ((hkv _ (by decide) (by decide) (by decide)).trans hW)
            ((hkv _ (by decide) (by decide) (by decide)).trans hA)
            ((hkv _ (by decide) (by decide) (by decide)).trans hL_m)
            ((hkv _ (by decide) (by decide) (by decide)).trans hEB)
            ((hkv _ (by decide) (by decide) (by decide)).trans hB0)
            ((hkv _ (by decide) (by decide) (by decide)).trans hR_m)
            ((hkv _ (by decide) (by decide) (by decide)).trans hU_m) hrmW
        have hk_succ : numPos - (m - 1) = kPos + 1 := by omega
        have hhp_ge : hpStart ≤ wN dvHeap := le_trans (Nat.le_add_right _ _) hN_hp1
        have hupd_ge : ∀ x, 300 ≤ x →
            Function.update wN dvQ (w' dvQ + 1) x = wN x := fun x hx =>
          Function.update_of_ne (ne_of_gt (lt_of_lt_of_le (b := 300) (by decide) hx)) _ _
        have hN_hp2' : wN dvHeap ≤ hpStart +
            13 * (Cinit.p (cf.eX ix0, (finVecEquiv eHigh).symm ig0)).ops.length := hN_hp2
        have hhp_hi' : hpStart ≤ opsP + 4 * numPos + 13 * opsPref kPos := hhp_hi
        refine ⟨wN, omW, rN, eN, hrN, hN_q.trans hq_eq.symm, hN_qb.trans hb_eq.symm,
          by rw [Function.update_of_ne (by decide), hN_qb],
          by rw [Function.update_self, hq_eq, hk_succ],
          fun hm' => by rw [Function.update_self, hq_eq]; omega,
          by rw [Function.update_of_ne (by decide), hN_cop],
          by rw [Function.update_of_ne (by decide)]; exact le_trans hhp_lo hhp_ge,
          by rw [Function.update_of_ne (by decide), hk_succ, hstep_eq, Nat.mul_add,
               ← Nat.add_assoc (opsP + 4 * numPos)]
             exact le_trans hN_hp2' (Nat.add_le_add_right hhp_hi' _),
          fun ix ig hlt' => ?_, fun x hx hn hrg => ?_⟩
        · rw [hk_succ] at hlt'
          dsimp only
          rw [Function.update_of_ne (by decide : dvHeap ≠ dvQ)]
          have h300_tbl : 300 ≤ opsP + 4 * numPos := le_trans h300_ops (Nat.le_add_right _ _)
          have h300_hp : 300 ≤ hpStart := le_trans h300_tbl hhp_lo
          have h300_r : 300 ≤ opsP + 4 * (ix.val * tpEH + ig.val) :=
            le_trans h300_ops (Nat.le_add_right _ _)
          have hru0 : Function.update wN dvQ (w' dvQ + 1)
              (opsP + 4 * (ix.val * tpEH + ig.val)) =
              wN (opsP + 4 * (ix.val * tpEH + ig.val)) := hupd_ge _ h300_r
          have hru : ∀ j, Function.update wN dvQ (w' dvQ + 1)
              (opsP + 4 * (ix.val * tpEH + ig.val) + j) =
              wN (opsP + 4 * (ix.val * tpEH + ig.val) + j) :=
            fun j => hupd_ge _ (le_trans h300_r (Nat.le_add_right _ j))
          by_cases hcur : ix.val * tpEH + ig.val = kPos
          · obtain ⟨rfl, rfl⟩ := (huniq ix ix0 ig ig0).mp (hcur.trans hk_dec.symm)
            rw [hru0, hru 1, hru 2, hru 3, hk_dec]
            exact ⟨hN_r0, hN_r1, by rw [hN_r2]; exact hhp_lo,
              by rw [hN_r2]; exact hN_hp1,
              by rw [hN_r2]
                 exact symOpsMem_frame hN_sym
                   (fun x hx1 _ => hupd_ge x (le_trans h300_hp hx1))
                   (fun x hx1 _ => hupd_ge x (le_trans h300_tbl hx1)),
              hN_r3⟩
          · have hold : ix.val * tpEH + ig.val < kPos := by omega
            obtain ⟨s0, s1, s2, s3, ssym, slen⟩ := hrows ix ig hold
            have hrow_end : opsP + 4 * kPos + 4 ≤ opsP + 4 * numPos := by
              rw [Nat.add_assoc, ← Nat.mul_succ]
              exact Nat.add_le_add_left (Nat.mul_le_mul_left 4 hk_lt) opsP
            have hrow_old : opsP + 4 * (ix.val * tpEH + ig.val) + 4 ≤ opsP + 4 * kPos := by
              rw [Nat.add_assoc, ← Nat.mul_succ]
              exact Nat.add_le_add_left (Nat.mul_le_mul_left 4 hold) opsP
            have hhp_lo' : opsP + 4 * numPos ≤ hpStart := hhp_lo
            have hrk : ∀ j < 4, wN (opsP + 4 * (ix.val * tpEH + ig.val) + j) =
                w' (opsP + 4 * (ix.val * tpEH + ig.val) + j) := fun j hj => by
              have hrj := le_trans h300_r (Nat.le_add_right _ j)
              have hlt_rk : opsP + 4 * (ix.val * tpEH + ig.val) + j < opsP + 4 * kPos :=
                lt_of_lt_of_le (Nat.add_lt_add_left hj _) hrow_old
              exact frN _ (le_trans (by decide) hrj) (ig2_not_mem ig2_vert_lt300 hrj)
                (Or.inl hlt_rk)
                (Or.inl (lt_of_lt_of_le hlt_rk
                  (le_trans (Nat.le_add_right _ 4) (le_trans hrow_end hhp_lo'))))
            have hsf : SymOpsMem wN (w' (opsP + 4 * (ix.val * tpEH + ig.val) + 2))
                (opsP + 4 * numPos) (wN dvHeap) _ :=
              symOpsMem_mono le_rfl hhp_ge (symOpsMem_frame ssym
                (fun x hx1 hx2 => by
                  have hx3 := le_trans (le_trans h300_tbl s2) hx1
                  exact frN x (le_trans (by decide) hx3) (ig2_not_mem ig2_vert_lt300 hx3)
                    (Or.inr (le_trans hrow_end (le_trans s2 hx1)))
                    (Or.inl (lt_of_lt_of_le hx2 s3)))
                (fun x hx1 hx2 => by
                  have hx3 := le_trans h300_tbl hx1
                  exact frN x (le_trans (by decide) hx3) (ig2_not_mem ig2_vert_lt300 hx3)
                    (Or.inr (le_trans hrow_end hx1)) (Or.inl hx2)))
            have hrk0 : wN (opsP + 4 * (ix.val * tpEH + ig.val)) =
                w' (opsP + 4 * (ix.val * tpEH + ig.val)) := hrk 0 (by decide)
            rw [hru0, hru 1, hru 2, hru 3, hrk0, hrk 1 (by decide),
              hrk 2 (by decide), hrk 3 (by decide)]
            exact ⟨s0, s1, s2, le_trans s3 hhp_ge,
              symOpsMem_frame hsf
                (fun x hx1 _ => hupd_ge x (le_trans (le_trans h300_tbl s2) hx1))
                (fun x hx1 _ => hupd_ge x (le_trans h300_tbl hx1)), slen⟩
        · rw [Function.update_of_ne (by decide : dvHeap ≠ dvQ)] at hrg
          rw [Function.update_of_ne (ig2_vert_ne_q hn)]
          exact (frN x hx hn (hrg.imp (fun h => by omega) (fun h => by omega))
            (hrg.imp (fun h => by omega) id)).trans
            (hfr_w x hx hn (hrg.imp id (fun h => le_trans hhp_ge h))))
      (by dsimp only [hExprCost]; rw [Nat.sub_zero]; linarith only [hrem_sum, hr1, hr2])
  have hom3 : om3 = om := evalMemStmt_hForRange_om_eq hw1 ig2_vertBody_nso e3
  subst om3
  have hr3' := Nat.sub_le_iff_le_add.mp hr3; clear hr3
  dsimp only [hExprCost] at hr3'; rw [Nat.sub_zero] at hr3'
  rcases hIF3 with ⟨_, _, _, h3_cop, h3_hp1, h3_hp2, h3_rows, h3_fr⟩
  rw [Nat.sub_zero, hopsPref_full] at h3_hp2
  rw [Nat.sub_zero] at h3_rows
  exact ⟨w3, r3, hMemStmt_seq_eq hw1 hwm e1 (hMemStmt_seq_eq hw1 hw1_lt e2 e3),
    Nat.sub_le_iff_le_add.mpr (by
      change rem ≤ r3 + emitInitVertOpsCost numPos A tpEH eBeta (2 ^ eBeta) w
      linarith only [hsum_le, hr1, hr2, hr3']),
    h3_cop, h3_hp1, h3_hp2, fun ix ig => h3_rows ix ig (hidx_lt ix ig),
    fun x hx hn hrg => (h3_fr x hx hn hrg).trans (hk2 x hx (ig2_vert_sub_hdr hn))⟩

def buildInitClobbers : List ℕ :=
  [dvWUMaskPtr, dvWUOffPtr, dvJobOutPtr, dvTermBase, dvWUCnt, dvArcPtr, dvTermSPtr,
   dvCurNX, dvCurD, dvCurL, dvCurNumPos, dvCurGraph, dvCurWidths, dvIBnd] ++
    emitInitVertClobbers ++ fillInitSiteClobbers

private lemma ig2_bi_noPersistent :
    ∀ s ∈ [46, 47, 52, 53, 201, 202, 203, 204, 205, 265, 276],
      s ∉ buildInitClobbers := by decide

private lemma ig2_bi_sub_bci {x : ℕ} (h : x ∉ buildInitClobbers) :
    x ∉ [dvWUMaskPtr, dvWUOffPtr, dvJobOutPtr, dvTermBase, dvWUCnt, dvArcPtr, dvTermSPtr,
      dvHeap, dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8,
      dvAcc1, dvAcc2, dvP0, dvP1, dvP2, dvP3, dvTmpA, dvTmpB, dvTmpC, dvTmpD, dvE,
      dvTmpE, dvTmpF] := ig2_not_mem_sub h

private lemma ig2_bi_sub_fig {x : ℕ} (h : x ∉ buildInitClobbers) :
    x ∉ [dvCurNX, dvCurD, dvCurL, dvCurNumPos, dvCurGraph, dvHeap, dvTmpA, dvTmpB, dvI,
      dvIBnd] ++ fillInitSiteClobbers := ig2_not_mem_sub h

private lemma ig2_bi_sub_fiw {x : ℕ} (h : x ∉ buildInitClobbers) :
    x ∉ [dvCurWidths, dvHeap, dvI, dvIBnd, dvJ, dvJBnd, dvE, dvEBnd, dvTmpC, dvTmpD] :=
  ig2_not_mem_sub h

private lemma ig2_bi_sub_vert {x : ℕ} (h : x ∉ buildInitClobbers) :
    x ∉ emitInitVertClobbers := ig2_not_mem_sub h

private lemma ig2_fig_lt300 :
    ∀ y ∈ [dvCurNX, dvCurD, dvCurL, dvCurNumPos, dvCurGraph, dvHeap, dvTmpA, dvTmpB, dvI,
      dvIBnd] ++ fillInitSiteClobbers, y < 300 := by decide

private lemma ig2_fig_disj_ci :
    ∀ s ∈ [dvWUCnt, dvArcPtr, dvTermSPtr, dvWUMaskPtr, dvWUOffPtr, dvJobOutPtr, dvTermBase],
      s ∉ [dvCurNX, dvCurD, dvCurL, dvCurNumPos, dvCurGraph, dvHeap, dvTmpA, dvTmpB, dvI,
        dvIBnd] ++ fillInitSiteClobbers := by decide

private lemma ig2_fiw_lt300 :
    ∀ y ∈ [dvCurWidths, dvHeap, dvI, dvIBnd, dvJ, dvJBnd, dvE, dvEBnd, dvTmpC, dvTmpD],
      y < 300 := by decide

private lemma ig2_fiw_disj_ci :
    ∀ s ∈ [dvWUCnt, dvArcPtr, dvTermSPtr, dvWUMaskPtr, dvWUOffPtr, dvJobOutPtr, dvTermBase],
      s ∉ [dvCurWidths, dvHeap, dvI, dvIBnd, dvJ, dvJBnd, dvE, dvEBnd, dvTmpC, dvTmpD] := by
  decide

lemma evalMemStmt_hBuildInit {M w R A u eBeta eHigh eu L : ℕ}
    {Dc : ℕ → ℕ} (hw : 12 ≤ w) (hL : 1 ≤ L) (hLw : L < w - 1) (h2Lw : 2 ^ L < 2 ^ (w - 1))
    (hE : eBeta + eHigh + eu = L) (hR : R = 2 ^ (eBeta + eHigh)) (hu : u = 2 ^ eu)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ M / 2)
    (C : ModelTransfer.B2Circuit (M / 2)) (DcFin : Fin (2 ^ (eBeta + eHigh) * A) → ℕ)
    (hDcEq : ∀ a : Fin (2 ^ (eBeta + eHigh) * A), Dc a.val = DcFin a)
    (hDcW : ∀ a < R * A, Dc a < 2 ^ w)
    (hRA_le : R * A ≤ 2 ^ w) (hHidW : (3 + eBeta) * 2 ^ eBeta < 2 ^ w)
    (lib : List TermCircuit) (hLibPref : ∀ i < initLib.length, lib[i]? = initLib[i]?)
    (hLibOK : LibTrieOK lib [])
    {circDc0 hp0 : ℕ} (h300 : 300 ≤ hp0)
    (hCDc_ra : circDc0 + (3 + 6 * C.numGates) ≤ R * A)
    (hCDc_w : circDc0 + (3 + 6 * C.numGates) < 2 ^ (w - 1))
    (hDcC : ∀ m (hm : m < 3 + 6 * C.numGates),
      Dc (circDc0 + m) = (dcCircuitWords C)[m]'(by rw [dcCircuitWords_length]; exact hm))
    (hNHalf : M / 2 + 3 * C.numGates + 2 < 2 ^ (w - 1))
    (hHpEnd : hp0 + 5 * (M / 2) + 17 * C.numGates + 8 +
        6 * (2 * (M / 2 + 3 * C.numGates + 2) * 64) +
        64 * (2 * (M / 2 + 3 * C.numGates + 2) * 2 ^ eHigh) +
        4 * (2 * (M / 2 + 3 * C.numGates + 2) * 2 ^ eHigh) +
        13 * (∑ pos : (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).Pos,
          ((pairedInitCanonSymFactorsWith M w eBeta eHigh eu A L hL (by rw [← pow_add, hE])
            hfit C DcFin lib hLibPref hLibOK).p pos).ops.length) +
        9 * 2 ^ eBeta + 30 < 2 ^ (w - 1))
    {wm om : ℕ → ℕ} {rem : ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (hN : wm dvN = M / 2) (hNG : wm dvNumGates = C.numGates) (hOW : wm dvOutWire = C.out.val)
    (hEB : wm dvEBeta = eBeta) (hEu : wm dvEu = eu) (hA : wm dvA = A)
    (hL_m : wm dvL = L) (hW : wm dvW = w) (hB0_m : wm dvB0 = 2 ^ eBeta)
    (hR_m : wm dvR = R) (hU_m : wm dvU = u) (hDc0 : wm dvCircDc0 = circDc0)
    (hHp : wm dvHeap = hp0)
    (hrem : buildInitCost (M / 2) C.numGates A (2 ^ eHigh) eBeta (2 ^ eBeta) w ≤ rem) :
    let cf := pairedInitCanonCfgWith eBeta eHigh eu w A L hL hfit C
    let b0w := pairedInitWidthsWith eBeta eHigh eu w A L hL hfit C
    let Cinit := pairedInitCanonSymFactorsWith M w eBeta eHigh eu A L hL (by rw [← pow_add, hE])
      hfit C DcFin lib hLibPref hLibOK
    ∃ wm' rem',
      evalMemStmt w R A u Dc hBuildInit wm om rem = some (wm', om, rem') ∧
      rem - buildInitCost (M / 2) C.numGates A (2 ^ eHigh) eBeta (2 ^ eBeta) w ≤ rem' ∧
      SymGraphMem wm' cf b0w Cinit hp0 ∧
      wm' dvHeap ≤ hp0 + 5 * (M / 2) + 17 * C.numGates + 8 +
        6 * (cf.nX * 64) + 64 * cf.G.numPos + 4 * cf.G.numPos +
        13 * (∑ pos : cf.G.Pos, (Cinit.p pos).ops.length) ∧
      (∀ x, 32 ≤ x → x ∉ buildInitClobbers → (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro cf b0w Cinit
  have hw1 : 1 ≤ w := by omega
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ']; congr 1; omega
  set numSites := M / 2 + 3 * C.numGates + 2
  set nX := 2 * numSites
  set numPos := nX * 2 ^ eHigh
  have hcf_nX : cf.nX = nX := Nat.mul_comm _ _
  have hcf_np' : cf.nX * 2 ^ eHigh = numPos := by rw [hcf_nX]
  have hcf_np : cf.G.numPos = numPos := by rw [canonCfg_numPos]; exact hcf_np'
  have hTrW : (4 + A) * w + 4 * L * u * (31 + 5 * Compression.bitonicLayerCount L) * w <
      2 ^ (w - 1) := by
    rw [hu]; exact lt_of_le_of_lt hfit (lt_of_le_of_lt (by omega) hNHalf)
  set graphP := hp0 + 5 * (M / 2) + 17 * C.numGates + 8
  set widthsP := graphP + 6 * (nX * 64)
  set opsP := widthsP + 64 * numPos
  have hhp_gr : hp0 ≤ graphP := by dsimp only [graphP]; omega
  have hgr_wd : graphP ≤ widthsP := Nat.le_add_right _ _
  have hwd_op : widthsP ≤ opsP := Nat.le_add_right _ _
  have hHpEnd' : opsP + 4 * numPos +
      13 * (∑ pos : cf.G.Pos, (Cinit.p pos).ops.length) + 9 * 2 ^ eBeta + 30 < 2 ^ (w - 1) :=
    hHpEnd
  have hop_lt : opsP + 4 * numPos < 2 ^ (w - 1) :=
    lt_of_le_of_lt (le_trans (Nat.le_add_right _ _)
      (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) hHpEnd'
  have hwd_lt : widthsP + 64 * numPos < 2 ^ (w - 1) :=
    lt_of_le_of_lt (Nat.le_add_right _ _) hop_lt
  have hgr_lt : graphP + 6 * (64 * nX) < 2 ^ (w - 1) := by
    rw [Nat.mul_comm 64 nX]; exact lt_of_le_of_lt hwd_op hwd_lt
  have hci_lt_w : graphP < 2 ^ (w - 1) := lt_of_le_of_lt (Nat.le_add_right _ _) hgr_lt
  have hnp_w : numPos < 2 ^ w := by linarith only [hop_lt, hpow]
  dsimp only [buildInitCost] at hrem ⊢
  obtain ⟨w1, r1, e1, hr1, h1_hp, hCI1, fr1⟩ :=
    evalMemStmt_hBuildCircuitInfo (om := om) (rem := rem)
      hw hL hLw h2Lw hE hR hu hfit C h300 hci_lt_w hCDc_ra hCDc_w hDcC hTrW hwm
      hN hNG hOW hEB hEu hA hL_m hW hB0_m hR_m hU_m hDc0 hHp (by linarith only [hrem])
  have hr1' := Nat.sub_le_iff_le_add.mp hr1; clear hr1
  have hw1_lt := (evalMemStmt_props w R A u Dc hw1 rem _ wm om w1 om r1 e1 hwm).2
  have h1v : ∀ s, 32 ≤ s → s < 300 → s ∉ buildInitClobbers → w1 s = wm s :=
    fun s h1 h2 h3 => fr1 s h1 (ig2_bi_sub_bci h3) (Or.inl (lt_of_lt_of_le h2 h300))
  have h1_ci_lt : w1 dvTermSPtr + 2 * numSites ≤ graphP :=
    le_of_le_of_eq hCI1.termS_ptr h1_hp
  obtain ⟨w2, r2, e2, hr2, h2_nx, h2_d, h2_l, h2_np, h2_gr, h2_hp, h2_G, fr2⟩ :=
    evalMemStmt_hFillInitGraph (Dc := Dc) (om := om) (rem := r1)
      hw hL hLw h2Lw hE hR hu hfit C hCI1 h300 h1_ci_lt hgr_lt hnp_w hTrW hw1_lt h1_hp
      ((h1v _ (by decide) (by decide) (by decide)).trans hN)
      ((h1v _ (by decide) (by decide) (by decide)).trans hNG)
      ((h1v _ (by decide) (by decide) (by decide)).trans hW)
      ((h1v _ (by decide) (by decide) (by decide)).trans hA)
      ((h1v _ (by decide) (by decide) (by decide)).trans hL_m)
      ((h1v _ (by decide) (by decide) (by decide)).trans hB0_m)
      ((h1v _ (by decide) (by decide) (by decide)).trans hR_m)
      ((h1v _ (by decide) (by decide) (by decide)).trans hU_m)
      (by linarith only [hrem, hr1'])
  have hr2' := Nat.sub_le_iff_le_add.mp hr2; clear hr2
  have hw2_lt := (evalMemStmt_props w R A u Dc hw1 r1 _ w1 om w2 om r2 e2 hw1_lt).2
  have hwd_eq : graphP + 6 * (cf.nX * 64) = widthsP := by dsimp only [widthsP]; rw [hcf_nX]
  have h2_hp' : w2 dvHeap = widthsP := h2_hp.trans hwd_eq
  have hCI2 : CircuitInfoMemOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C hp0 w2 :=
    ig2_ci_frame hCI1 h300 (by rw [h1_hp, h2_hp']; exact hgr_wd)
      (fun x hx hn hlt => fr2 x hx hn (Or.inl (lt_of_lt_of_le hlt h1_ci_lt)))
      ig2_fig_lt300 ig2_fig_disj_ci
  have h2v : ∀ s, 32 ≤ s → s < 300 → s ∉ buildInitClobbers → w2 s = wm s :=
    fun s h1 h2 h3 =>
      (fr2 s h1 (ig2_bi_sub_fig h3)
        (Or.inl (lt_of_lt_of_le h2 (le_trans h300 hhp_gr)))).trans (h1v s h1 h2 h3)
  have h2_ci_lt : w2 dvTermSPtr + 2 * numSites ≤ widthsP := h2_hp' ▸ hCI2.termS_ptr
  obtain ⟨w3, r3, e3, hr3, h3_wd, h3_hp, h3_W, fr3⟩ :=
    evalMemStmt_hFillInitWidths (R := R) (u := u) (Dc := Dc) (om := om) (rem := r2)
      hw hL h2Lw hE hfit C hCI2 h300 h2_ci_lt hwd_lt hw2_lt h2_hp'
      ((h2v _ (by decide) (by decide) (by decide)).trans hB0_m)
      (h2_nx.trans hcf_nX) (h2_np.trans hcf_np')
      (by linarith only [hrem, hr1', hr2'])
  have hr3' := Nat.sub_le_iff_le_add.mp hr3; clear hr3
  have hw3_lt := (evalMemStmt_props w R A u Dc hw1 r2 _ w2 om w3 om r3 e3 hw2_lt).2
  have hop_eq : widthsP + 64 * (cf.nX * 2 ^ eHigh) = opsP := by dsimp only [opsP]; rw [hcf_np']
  have h3_hp' : w3 dvHeap = opsP := h3_hp.trans hop_eq
  have hCI3 : CircuitInfoMemOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C hp0 w3 :=
    ig2_ci_frame hCI2 h300 (by rw [h2_hp', h3_hp']; exact hwd_op)
      (fun x hx hn hlt => fr3 x hx hn (Or.inl (lt_of_lt_of_le hlt h2_ci_lt)))
      ig2_fiw_lt300 ig2_fiw_disj_ci
  have h300_wd : 300 ≤ widthsP := le_trans (le_trans h300 hhp_gr) hgr_wd
  have h300_op : 300 ≤ opsP := le_trans h300_wd hwd_op
  have h3v : ∀ s, 32 ≤ s → s < 300 → s ∉ buildInitClobbers → w3 s = wm s :=
    fun s h1 h2 h3 =>
      (fr3 s h1 (ig2_bi_sub_fiw h3) (Or.inl (lt_of_lt_of_le h2 h300_wd))).trans (h2v s h1 h2 h3)
  have h3_dc0 : w3 dvCircDc0 = circDc0 :=
    (h3v _ (by decide) (by decide) (by decide)).trans hDc0
  have h3_np : w3 dvCurNumPos = numPos :=
    (fr3 _ (by decide) (by decide) (Or.inl (lt_of_lt_of_le (by decide) h300_wd))).trans
      (h2_np.trans hcf_np')
  obtain ⟨w4, r4, e4, hr4, h4_cop, h4_hp1, h4_hp2, h4_ops, fr4⟩ :=
    evalMemStmt_hEmitInitVertOps (om := om) (rem := r3)
      hw hL hLw h2Lw hE hR hu hfit C DcFin hDcEq hDcW hNHalf hRA_le hHidW
      (by rw [h3_dc0]; exact hCDc_ra) (by rw [h3_dc0]; exact hCDc_w)
      (fun m hm => by rw [h3_dc0]; exact hDcC m hm)
      lib hLibPref hLibOK hCI3 (h3_hp' ▸ hCI3.termS_ptr) h300 hHpEnd' hw3_lt h3_hp' h3_np
      ((h3v _ (by decide) (by decide) (by decide)).trans hN)
      ((h3v _ (by decide) (by decide) (by decide)).trans hNG)
      ((h3v _ (by decide) (by decide) (by decide)).trans hW)
      ((h3v _ (by decide) (by decide) (by decide)).trans hA)
      ((h3v _ (by decide) (by decide) (by decide)).trans hL_m)
      ((h3v _ (by decide) (by decide) (by decide)).trans hEB)
      ((h3v _ (by decide) (by decide) (by decide)).trans hB0_m)
      ((h3v _ (by decide) (by decide) (by decide)).trans hR_m)
      ((h3v _ (by decide) (by decide) (by decide)).trans hU_m)
      (by linarith only [hrem, hr1', hr2', hr3'])
  have hr4' := Nat.sub_le_iff_le_add.mp hr4; clear hr4
  have hr4'' : r3 ≤ r4 + emitInitVertOpsCost (2 * (M / 2 + 3 * C.numGates + 2) * 2 ^ eHigh)
      A (2 ^ eHigh) eBeta (2 ^ eBeta) w := by
    change r3 ≤ r4 + emitInitVertOpsCost numPos A (2 ^ eHigh) eBeta (2 ^ eBeta) w
    rwa [← hcf_np']
  have h4_3 : ∀ s, 32 ≤ s → s < 300 → s ∉ emitInitVertClobbers → w4 s = w3 s :=
    fun s h1 h2 h3 => fr4 s h1 h3 (Or.inl (lt_of_lt_of_le h2 h300_op))
  have h4_2 : ∀ s, 32 ≤ s → s < 300 → s ∉ emitInitVertClobbers →
      s ∉ [dvCurWidths, dvHeap, dvI, dvIBnd, dvJ, dvJBnd, dvE, dvEBnd, dvTmpC, dvTmpD] →
      w4 s = w2 s := fun s h1 h2 h3 h4 =>
    (h4_3 s h1 h2 h3).trans (fr3 s h1 h4 (Or.inl (lt_of_lt_of_le h2 h300_wd)))
  have h4_nx : w4 dvCurNX = cf.nX :=
    (h4_2 _ (by decide) (by decide) (by decide) (by decide)).trans h2_nx
  have h4_d : w4 dvCurD = 64 :=
    (h4_2 _ (by decide) (by decide) (by decide) (by decide)).trans h2_d
  have h4_l : w4 dvCurL = eHigh :=
    (h4_2 _ (by decide) (by decide) (by decide) (by decide)).trans h2_l
  have h4_np : w4 dvCurNumPos = cf.nX * 2 ^ eHigh :=
    ((h4_3 _ (by decide) (by decide) (by decide)).trans h3_np).trans hcf_np'.symm
  have h4_gr : w4 dvCurGraph = graphP :=
    (h4_2 _ (by decide) (by decide) (by decide) (by decide)).trans h2_gr
  have h4_wd : w4 dvCurWidths = widthsP :=
    (h4_3 _ (by decide) (by decide) (by decide)).trans h3_wd
  have hS : SymGraphMem w4 cf b0w Cinit hp0 := by
    refine ⟨h4_nx, h4_d, h4_l, h4_np, h4_gr ▸ hhp_gr,
      by rw [h4_gr, h4_wd]; exact le_of_eq hwd_eq,
      by rw [h4_wd, h4_cop]
         change widthsP + cf.nX * 2 ^ eHigh * 64 ≤ widthsP + 64 * numPos
         rw [hcf_np', Nat.mul_comm],
      by rw [h4_cop]; exact h4_hp1,
      fun ix h => ?_, fun ix ig h => ?_, fun ix ig => ?_⟩
    · dsimp only; rw [h4_gr]
      have hil : ix.val * 64 + h.val + 1 ≤ cf.nX * 64 := by
        have hm := Nat.mul_le_mul_right 64 (Nat.succ_le_of_lt ix.isLt)
        rw [Nat.succ_mul] at hm; have hh : h.val < 64 := h.isLt; linarith only [hm, hh]
      have hsub : ∀ r < 6, w4 (graphP + 6 * (ix.val * 64 + h.val) + r) =
          w2 (graphP + 6 * (ix.val * 64 + h.val) + r) := fun r hr => by
        have hlt_wd : graphP + 6 * (ix.val * 64 + h.val) + r < widthsP := by
          rw [← hwd_eq]; linarith only [hil, hr]
        have hge300 : 300 ≤ graphP + 6 * (ix.val * 64 + h.val) + r :=
          le_trans (le_trans h300 hhp_gr) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
        exact (fr4 _ (le_trans (by decide) hge300) (ig2_not_mem ig2_vert_lt300 hge300)
          (Or.inl (lt_of_lt_of_le hlt_wd hwd_op))).trans
          (fr3 _ (le_trans (by decide) hge300) (ig2_not_mem ig2_fiw_lt300 hge300)
            (Or.inl hlt_wd))
      have hg := h2_G ix h
      exact ⟨(hsub 0 (by decide)).trans hg.1, (hsub 1 (by decide)).trans hg.2.1,
        (hsub 2 (by decide)).trans hg.2.2.1, (hsub 3 (by decide)).trans hg.2.2.2.1,
        (hsub 4 (by decide)).trans hg.2.2.2.2.1, (hsub 5 (by decide)).trans hg.2.2.2.2.2⟩
    · dsimp only; rw [h4_wd]
      have hil : ix.val * 2 ^ eHigh + ig.val + 1 ≤ cf.nX * 2 ^ eHigh := by
        have hm := Nat.mul_le_mul_right (2 ^ eHigh) (Nat.succ_le_of_lt ix.isLt)
        rw [Nat.succ_mul] at hm; have hig : ig.val < 2 ^ eHigh := ig.isLt
        linarith only [hm, hig]
      have hlt_op : widthsP + (ix.val * 2 ^ eHigh + ig.val) * 64 + h.val < opsP := by
        rw [← hop_eq]; have hh : h.val < 64 := h.isLt; linarith only [hil, hh]
      have hge300 : 300 ≤ widthsP + (ix.val * 2 ^ eHigh + ig.val) * 64 + h.val :=
        le_trans h300_wd (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      exact (fr4 _ (le_trans (by decide) hge300) (ig2_not_mem ig2_vert_lt300 hge300)
        (Or.inl hlt_op)).trans (h3_W ix ig h)
    · dsimp only; rw [h4_cop]; exact h4_ops ix ig
  have hop_w4 : opsP ≤ w4 dvHeap := le_trans (Nat.le_add_right _ _) h4_hp1
  have hwd_w4 : widthsP ≤ w4 dvHeap := le_trans hwd_op hop_w4
  have hgr_w4 : graphP ≤ w4 dvHeap := le_trans hgr_wd hwd_w4
  refine ⟨w4, r4, hMemStmt_seq_eq hw1 hwm e1 (hMemStmt_seq_eq hw1 hw1_lt e2
      (hMemStmt_seq_eq hw1 hw2_lt e3 e4)),
    Nat.sub_le_iff_le_add.mpr (by linarith only [hr1', hr2', hr3', hr4'']),
    hS, ?_, fun x hx hn hrg => ?_⟩
  · have hbound : opsP + 4 * (cf.nX * 2 ^ eHigh) =
        hp0 + 5 * (M / 2) + 17 * C.numGates + 8 +
          6 * (cf.nX * 64) + 64 * cf.G.numPos + 4 * cf.G.numPos := by
      rw [← hop_eq, ← hwd_eq, hcf_np', hcf_np]
    rwa [← hbound]
  · exact (fr4 x hx (ig2_bi_sub_vert hn)
      (hrg.imp (fun h => lt_of_lt_of_le h (le_trans (le_trans hhp_gr hgr_wd) hwd_op)) id)).trans
      ((fr3 x hx (ig2_bi_sub_fiw hn)
        (by
          rw [hop_eq]
          exact hrg.imp
            (fun h => lt_of_lt_of_le h (le_trans hhp_gr hgr_wd))
            (fun h => le_trans hop_w4 h))).trans
        ((fr2 x hx (ig2_bi_sub_fig hn)
          (by
            rw [hwd_eq]
            exact hrg.imp
              (fun h => lt_of_lt_of_le h hhp_gr)
              (fun h => le_trans hwd_w4 h))).trans
          (fr1 x hx (ig2_bi_sub_bci hn)
            (hrg.imp id (fun h => le_trans hgr_w4 h)))))

end MemStmtDiag

end Superlinear.CompressionBridge
