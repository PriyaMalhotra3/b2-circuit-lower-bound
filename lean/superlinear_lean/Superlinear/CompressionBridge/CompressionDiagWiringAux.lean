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

public import Superlinear.CompressionBridge.CompressionDiagSubstDefs
public import Superlinear.CompressionBridge.CompressionDiagTermEmit
public import Superlinear.CompressionBridge.CompressionDiagCanonPure3

/-!
# Compression-to-Diag Top-Level Wiring Auxiliaries (`§4B.4a`)

Shared `MemStmt`-level and pure helpers supporting `CompressionDiagLoop` and
`CompressionDiagWiring`:
1. `initLib` / `combLibOf` equality-checker and prefix lemmas.
2. `compileMemStmt` instruction-count independence of `w` and immediate constants,
   scalar-batch initialization via `hTermSetConsts`, and `Dc` payload packing
   (`wiring_dcPack_spec`).
3. Sequence and loop execution/rejection combinators for unrolled `Fin s₀` stages and `hForRange`.
4. Tight pointwise and `R * A`-based sum bounds on `pairedInitCanonSymFactorsWith` `ops.length`
   (independent of the nonzero count of `Dc`).
5. Generic `S1EmitOK` discharge from a single `O_{S, E}(1)` constant.
6. Terminal `symTotalLen`, `symWorkCells`, `termEmitProgArgs`, and `∑ numIn = 2 * ∑ b` bounds.
7. `decodeLEBits` / `decodeSubstChoice` / `substIterGood` bridge to `substIdxGood`.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

section WiringAuxLibAndDc

/-! ### 1. `initLib` and `combLibOf` lemmas -/

lemma wiring_initLib_eq2 :
    initLib[2]? = some (ofFun 2 (fun b => b 0 == b 1)) := by
  dsimp only [initLib, compileLib, initFLib, basicLib]
  rfl

lemma wiring_combLib_pref (EB : ExplicitLaneSymBlockParams) :
    ∀ i < initLib.length,
      (EB.toLaneSymBlockParams.combLibOf initLib)[i]? = initLib[i]? := by
  intro i hi
  have h := combLib_get_init initLib EB.lib₆ EB.libD hi
  rw [List.getElem?_eq_getElem hi]
  simpa [LaneSymBlockParams.combLibOf, Nat.zero_add] using h

lemma wiring_combLib_eq2 (EB : ExplicitLaneSymBlockParams) :
    (EB.toLaneSymBlockParams.combLibOf initLib)[2]? =
      some (ofFun 2 (fun b => b 0 == b 1)) :=
  combLib_heqLib EB.toLaneSymBlockParams initLib 2 wiring_initLib_eq2

/-! ### 2. `compileMemStmt` instruction-count independence and `Dc` packing -/

lemma wiring_compileMemStmt_instrCount_w (w₁ w₂ : ℕ) (ms : MemStmt) :
    (compileMemStmt w₁ ms).instrCount = (compileMemStmt w₂ ms).instrCount := by
  induction ms with
  | nop => rfl
  | setConst _ _ => rfl
  | copy _ _ => rfl
  | binOp op _ _ _ => cases op <;> rfl
  | loadInd _ _ => rfl
  | storeInd _ _ => rfl
  | loadDescr _ _ => rfl
  | storeOut _ _ => rfl
  | assertNZ _ => rfl
  | ifZero _ _ _ ih1 ih2 =>
    simp only [compileMemStmt, rSeqList, RStmt.instrCount, ih1, ih2]
  | whileLt _ _ _ ih =>
    simp only [compileMemStmt, rSeqList, RStmt.instrCount, ih]
  | seq _ _ ih1 ih2 =>
    simp only [compileMemStmt, RStmt.instrCount, ih1, ih2]

lemma wiring_compileMemStmt_seq_instrCount (w : ℕ) (s₁ s₂ : MemStmt) :
    (compileMemStmt w (.seq s₁ s₂)).instrCount =
      (compileMemStmt w s₁).instrCount + (compileMemStmt w s₂).instrCount := rfl

lemma wiring_mSeqList_instrCount (w : ℕ) :
    ∀ ss : List MemStmt,
      (compileMemStmt w (mSeqList ss)).instrCount =
        (ss.map fun s => (compileMemStmt w s).instrCount).sum
  | [] => rfl
  | [s] => by simp [mSeqList]
  | s :: t :: rest => by
    have ih := wiring_mSeqList_instrCount w (t :: rest)
    change (compileMemStmt w s).instrCount +
      (compileMemStmt w (mSeqList (t :: rest))).instrCount = _
    rw [ih]
    simp

lemma wiring_hAssign_const_instrCount (w d v₁ v₂ : ℕ) :
    (compileMemStmt w (hAssign d (eC v₁))).instrCount =
      (compileMemStmt w (hAssign d (eC v₂))).instrCount := rfl

lemma wiring_hForRange_const_instrCount (w iv bv lo₁ hi₁ lo₂ hi₂ : ℕ)
    {s₁ s₂ : MemStmt}
    (hs : (compileMemStmt w s₁).instrCount = (compileMemStmt w s₂).instrCount) :
    (compileMemStmt w (hForRange iv bv (eC lo₁) (eC hi₁) s₁)).instrCount =
      (compileMemStmt w (hForRange iv bv (eC lo₂) (eC hi₂) s₂)).instrCount := by
  dsimp only [hForRange, mSeqList, compileMemStmt, rSeqList, RStmt.instrCount]
  rw [hs]
  rfl

lemma wiring_hWriteStaticList_instrCount (w sPtr : ℕ) :
    ∀ (xs ys : List ℕ), xs.length = ys.length →
      (compileMemStmt w (hWriteStaticList sPtr xs)).instrCount =
        (compileMemStmt w (hWriteStaticList sPtr ys)).instrCount
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    have ih := wiring_hWriteStaticList_instrCount w sPtr xs ys (by simpa using h)
    dsimp only [hWriteStaticList, compileMemStmt, RStmt.instrCount]
    rw [ih]
    rfl

lemma wiring_hBuildStaticTables_instrCount (w : ℕ) (EB : ExplicitLaneSymBlockParams)
    (lib0 : ℕ) :
    (compileMemStmt w (hBuildStaticTables EB lib0)).instrCount =
      (compileMemStmt 0 (hBuildStaticTables EB 0)).instrCount := by
  rw [wiring_compileMemStmt_instrCount_w w 0]
  dsimp only [hBuildStaticTables]
  rw [wiring_mSeqList_instrCount, wiring_mSeqList_instrCount]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have hw := wiring_hWriteStaticList_instrCount 0 dvHeap
    (allStaticWords EB lib0) (allStaticWords EB 0)
    ((allStaticWords_length EB lib0).trans (allStaticWords_length EB 0).symm)
  have ha : ∀ d v, (compileMemStmt 0 (hAssign d (eC v))).instrCount =
      (compileMemStmt 0 (hAssign d (eC 0))).instrCount := fun _ _ => rfl
  rw [hw, ha dvHeap lib0, ha dvLibOff lib0, ha dvSixTbl (diagBase6 EB lib0),
    ha dvSixTbl (diagBase6 EB 0), ha dvDTbl (diagBaseD EB lib0), ha dvDTbl (diagBaseD EB 0),
    ha dvSixIdxPtr (diagSixIdxP EB lib0), ha dvSixIdxPtr (diagSixIdxP EB 0),
    ha dvDIdxPtr (diagDIdxP EB lib0), ha dvDIdxPtr (diagDIdxP EB 0),
    ha dvDeg4Ptr (diagDeg4P EB lib0), ha dvDeg4Ptr (diagDeg4P EB 0)]

lemma wiring_hBuildCanonEquivTables_instrCount (w : ℕ) (EB : ExplicitLaneSymBlockParams)
    (eqPtr : ℕ) :
    (compileMemStmt w (hBuildCanonEquivTables EB eqPtr)).instrCount =
      (compileMemStmt 0 (hBuildCanonEquivTables EB 0)).instrCount := by
  rw [wiring_compileMemStmt_instrCount_w w 0]
  dsimp only [hBuildCanonEquivTables]
  rw [wiring_mSeqList_instrCount, wiring_mSeqList_instrCount]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have hw := wiring_hWriteStaticList_instrCount 0 dvHeap
    (canonEquivWords EB eqPtr) (canonEquivWords EB 0)
    ((canonEquivWords_length EB eqPtr).trans (canonEquivWords_length EB 0).symm)
  have ha : ∀ d v, (compileMemStmt 0 (hAssign d (eC v))).instrCount =
      (compileMemStmt 0 (hAssign d (eC 0))).instrCount := fun _ _ => rfl
  rw [hw, ha dvEqTblPtr eqPtr,
    ha dvHeap (eqPtr + canonEquivSize EB.kD EB.s₀),
    ha dvHeap (0 + canonEquivSize EB.kD EB.s₀)]

lemma wiring_hTermSetConsts_instrCount (w : ℕ) :
    ∀ (ps qs : List (ℕ × ℕ)), ps.length = qs.length →
      (compileMemStmt w (hTermSetConsts ps)).instrCount =
        (compileMemStmt w (hTermSetConsts qs)).instrCount
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | (_, _) :: ps, (_, _) :: qs, h => by
    have ih := wiring_hTermSetConsts_instrCount w ps qs (by simpa using h)
    dsimp only [hTermSetConsts, compileMemStmt, RStmt.instrCount]
    rw [ih]
    rfl

lemma wiring_hTermEmit_instrCount (w wVal RVal u16Val kQ nLib : ℕ) :
    (compileMemStmt w (hTermEmit wVal RVal u16Val kQ nLib)).instrCount =
      (compileMemStmt 0 (hTermEmit 0 0 0 0 0)).instrCount := by
  rw [wiring_compileMemStmt_instrCount_w w 0]
  dsimp only [hTermEmit, hTermEmitInitRegs, compileMemStmt, RStmt.instrCount]
  have hc := wiring_hTermSetConsts_instrCount 0
    (termEmitConstPairs wVal RVal u16Val kQ nLib) (termEmitConstPairs 0 0 0 0 0)
    (by simp only [termEmitConstPairs, List.length_cons, List.length_nil])
  rw [hc]

lemma wiring_rCollectChoices_instrCount (N base : ℕ) :
    (rCollectChoices N base bridgeRegIdx bridgeRegBound bridgeRegAddr
      bridgeRegVal bridgeRegOne).instrCount =
      (rCollectChoices 0 0 bridgeRegIdx bridgeRegBound bridgeRegAddr
        bridgeRegVal bridgeRegOne).instrCount := rfl

lemma wiring_bridgeWrappedProg_instrCount (w N base : ℕ) (ms : MemStmt) :
    (bridgeWrappedProg w N base ms).instrCount =
      (bridgeWrappedProg 0 0 0 .nop).instrCount + (compileMemStmt 0 ms).instrCount := by
  have hms := wiring_compileMemStmt_instrCount_w w 0 ms
  have hcol := wiring_rCollectChoices_instrCount N base
  dsimp only [bridgeWrappedProg, diagProgWrapper, rSeqList, RStmt.instrCount]
  rw [hms, hcol]
  have hnop : (compileMemStmt 0 .nop).instrCount = 0 := rfl
  rw [hnop]
  omega

lemma wiring_bridgeWrappedProg_pc_bound (w N base : ℕ) (ms : MemStmt) :
    10 + 5 * (rCollectChoices N base bridgeRegIdx bridgeRegBound bridgeRegAddr
        bridgeRegVal bridgeRegOne).instrCount +
      5 * (compileMemStmt w ms).instrCount ≤
      5 * (bridgeWrappedProg w N base ms).instrCount := by
  dsimp only [bridgeWrappedProg, diagProgWrapper, rSeqList, RStmt.instrCount,
    rChoice, rAccept, rReject]
  omega

lemma wiring_hTermSetConsts_allSlotsLt {B : ℕ} :
    ∀ (ps : List (ℕ × ℕ)), (∀ p ∈ ps, p.1 < B) → (hTermSetConsts ps).AllSlotsLt B
  | [], _ => trivial
  | (d, v) :: rest, h =>
    ⟨h (d, v) List.mem_cons_self,
      wiring_hTermSetConsts_allSlotsLt rest fun p hp => h p (List.mem_cons_of_mem _ hp)⟩

lemma wiring_hTermSetConsts_maxConst_lt {B : ℕ} (h0 : 0 < B) :
    ∀ (ps : List (ℕ × ℕ)), (∀ p ∈ ps, p.2 < B) → (hTermSetConsts ps).maxConst < B
  | [], _ => h0
  | (d, v) :: rest, h => by
    dsimp only [hTermSetConsts, MemStmt.maxConst]
    exact max_lt (h (d, v) List.mem_cons_self)
      (wiring_hTermSetConsts_maxConst_lt h0 rest fun p hp => h p (List.mem_cons_of_mem _ hp))

lemma wiring_evalMemStmt_hTermSetConsts {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w) :
    ∀ (ps : List (ℕ × ℕ)) (wm om : ℕ → ℕ) (rem : ℕ),
      (ps.map Prod.fst).Nodup →
      (∀ p ∈ ps, p.2 < 2 ^ w) →
      (∀ a, wm a < 2 ^ w) →
      18 * ps.length ≤ rem →
      ∃ wm',
        evalMemStmt w R A u Dc (hTermSetConsts ps) wm om rem =
          some (wm', om, rem - 18 * ps.length) ∧
        (∀ a, wm' a < 2 ^ w) ∧
        (∀ p ∈ ps, wm' p.1 = p.2) ∧
        (∀ a, a ∉ ps.map Prod.fst → wm' a = wm a)
  | [], wm, om, rem, _, _, hwm, _ => by
    refine ⟨wm, ?_, hwm, fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl⟩
    simp [hTermSetConsts, evalMemStmt]
  | (d, v) :: rest, wm, om, rem, hnd, hlt, hwm, hrem => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hv : v < 2 ^ w := hlt (d, v) List.mem_cons_self
    have hrem18 : ¬ rem < 18 := by simp only [List.length_cons] at hrem; omega
    let wm1 := Function.update wm d v
    have hmask : ramWordMask w v = v := Nat.mod_eq_of_lt hv
    have hev1 : evalMemStmt w R A u Dc (.setConst d v) wm om rem =
        some (wm1, om, rem - 18) := by
      rw [evalMemStmt, if_neg hrem18, hmask]
    have hwm1 : ∀ a, wm1 a < 2 ^ w := fun a => by
      by_cases ha : a = d
      · subst ha; simpa [wm1] using hv
      · simpa [wm1, ha] using hwm a
    have hrem' : 18 * rest.length ≤ rem - 18 := by
      simp only [List.length_cons] at hrem; omega
    obtain ⟨wm', hev2, hwm', hset, hfr⟩ :=
      wiring_evalMemStmt_hTermSetConsts hw rest wm1 om (rem - 18) hnd.2
        (fun p hp => hlt p (List.mem_cons_of_mem _ hp)) hwm1 hrem'
    have hsub : rem - 18 - 18 * rest.length = rem - 18 * ((d, v) :: rest).length := by
      simp only [List.length_cons]; omega
    refine ⟨wm', ?_, hwm', ?_, ?_⟩
    · dsimp only [hTermSetConsts]
      rw [← hsub]
      exact hMemStmt_seq_eq hw hwm hev1 hev2
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hpr
      · exact (hfr d hnd.1).trans (Function.update_self d v wm)
      · exact hset p hpr
    · intro a ha
      simp only [List.map_cons, List.mem_cons, not_or] at ha
      exact (hfr a ha.2).trans (Function.update_of_ne ha.1 v wm)

/-- Self-referential `Dc` payload offsets and word vector for a `MemStmt` parameterized by
`(tblDc0, circDc0)` whose compiled `instrCount` does not depend on those two constants. -/
noncomputable def wiringProgLen (mkMs : ℕ → ℕ → MemStmt) : ℕ :=
  (bridgeWrappedProg 0 0 0 (mkMs 0 0)).instrCount

noncomputable def wiringTblDc0 (mkMs : ℕ → ℕ → MemStmt) : ℕ :=
  5 * wiringProgLen mkMs

noncomputable def wiringCircDc0 (mkMs : ℕ → ℕ → MemStmt) (kQ : ℕ) : ℕ :=
  wiringTblDc0 mkMs + (symTableBits kQ).length

/-- Pack `compileRStmt 0 (bridgeWrappedProg w N base (mkMs tblDc0 circDc0))`, `symTableBits kQ`,
and `dcCircuitWords C` into `Dc : Fin (R * A) → ℕ` and verify all `CompMemStmtData`,
`hBuildInit`, and `hTermEmit` descriptor-memory obligations at once. -/
theorem wiring_dcPack_spec {w R A N base kQ n : ℕ} (C : ModelTransfer.B2Circuit n)
    (mkMs : ℕ → ℕ → MemStmt)
    (hcnt : ∀ t0 c0, (compileMemStmt 0 (mkMs t0 c0)).instrCount =
      (compileMemStmt 0 (mkMs 0 0)).instrCount)
    (hw5 : 5 ≤ w)
    (hN : N < 2 ^ w) (hbase : base < 2 ^ w)
    (hnC : n + C.numGates + 1 < 2 ^ w)
    (hfit_ra : wiringCircDc0 mkMs kQ + (3 + 6 * C.numGates) ≤ R * A)
    (hRA_w : R * A < 2 ^ w)
    (hms_lt : (mkMs (wiringTblDc0 mkMs) (wiringCircDc0 mkMs kQ)).AllSlotsLt (2 ^ w))
    (hms_mc : (mkMs (wiringTblDc0 mkMs) (wiringCircDc0 mkMs kQ)).maxConst < 2 ^ w) :
    let tblDc0 := wiringTblDc0 mkMs
    let circDc0 := wiringCircDc0 mkMs kQ
    let ms := mkMs tblDc0 circDc0
    let wp := bridgeWrappedProg w N base ms
    let prog := compileRStmt 0 wp
    let Dc := dcPayload R A prog (symTableBits kQ) C
    let DcNat : ℕ → ℕ := fun a => if h : a < R * A then Dc ⟨a, h⟩ else 0
    wp.instrCount = wiringProgLen mkMs ∧
    5 * wp.instrCount < 2 ^ w ∧
    10 + 5 * (rCollectChoices N base bridgeRegIdx bridgeRegBound bridgeRegAddr
        bridgeRegVal bridgeRegOne).instrCount +
      5 * (compileMemStmt w ms).instrCount < 2 ^ w ∧
    (∀ a, Dc a < 2 ^ w) ∧
    ProgramLoaded R A 0 DcNat prog ∧
    tblDc0 + (symTableBits kQ).length ≤ R * A ∧
    (∀ m < (symTableBits kQ).length,
      DcNat (tblDc0 + m) = if (symTableBits kQ).getD m false then 1 else 0) ∧
    circDc0 + (3 + 6 * C.numGates) ≤ R * A ∧
    (∀ (m : ℕ) (hm : m < 3 + 6 * C.numGates),
      DcNat (circDc0 + m) = (dcCircuitWords C)[m]'(by rw [dcCircuitWords_length]; exact hm)) := by
  intro tblDc0 circDc0 ms wp prog Dc DcNat
  have hwp_eq : wp.instrCount = wiringProgLen mkMs := by
    dsimp only [wp, wiringProgLen]
    rw [wiring_bridgeWrappedProg_instrCount w N base ms,
      wiring_bridgeWrappedProg_instrCount 0 0 0 (mkMs 0 0), hcnt tblDc0 circDc0]
  have hplen : prog.length = wiringProgLen mkMs :=
    (compileRStmt_length 0 wp).trans hwp_eq
  have htbl_eq : tblDc0 = 5 * prog.length := by
    dsimp only [tblDc0, wiringTblDc0]; rw [hplen]
  have hcirc_eq : circDc0 = 5 * prog.length + (symTableBits kQ).length := by
    dsimp only [circDc0, wiringCircDc0]; rw [← htbl_eq]
  have htbl_ra : tblDc0 + (symTableBits kQ).length ≤ R * A := by
    dsimp only [circDc0, wiringCircDc0] at hfit_ra; omega
  have h5_ra : 5 * prog.length ≤ R * A := by omega
  have h5_w : 5 * wp.instrCount < 2 ^ w := by rw [hwp_eq]; omega
  have hpc_w : 10 + 5 * (rCollectChoices N base bridgeRegIdx bridgeRegBound bridgeRegAddr
        bridgeRegVal bridgeRegOne).instrCount +
      5 * (compileMemStmt w ms).instrCount < 2 ^ w :=
    lt_of_le_of_lt (wiring_bridgeWrappedProg_pc_bound w N base ms) h5_w
  have h17 : 17 ≤ 2 ^ w := by
    have : 2 ^ 5 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw5; omega
  have h0 : 0 < 2 ^ w := by omega
  have h1 : 1 < 2 ^ w := by omega
  have hms_ac : ms.AllConstsLt (2 ^ w) := memStmt_allConstsLt_of_maxConst_lt h0 ms hms_mc
  have hwp_imm : wp.AllImmLt (2 ^ w) :=
    diagProgWrapper_allImmLt h0
      ⟨rCollectChoices_allImmLt h1 hN hbase,
        compileMemStmt_allImmLt (by omega) ms hms_lt hms_ac, h0⟩
  have hprog_lt := compileRStmt_imm_lt h17 wp 0 hwp_imm (by omega)
  refine ⟨hwp_eq, h5_w, hpc_w, dcPayload_lt prog (symTableBits kQ) C hw5 hnC hprog_lt,
    dcPayload_programLoaded prog (symTableBits kQ) C h5_ra, htbl_ra, ?_, hfit_ra, ?_⟩
  · intro m hm
    have hb := dcPayload_tmTbl_bits (R := R) (A := A) prog (symTableBits kQ) C (by omega) m hm
    dsimp only [DcNat, Dc]
    rw [htbl_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]
    exact hb
  · intro m hm
    dsimp only [DcNat, Dc]
    rw [hcirc_eq]
    exact dcPayload_circuitWords (R := R) (A := A) prog (symTableBits kQ) C (by omega) m hm

end WiringAuxLibAndDc

section WiringAuxCombinators

/-! ### 3. Sequence and loop execution / rejection combinators -/

lemma wiring_hReject_seq_left {w R A u : ℕ} {Dc : ℕ → ℕ}
    (p q : MemStmt) (m : SeqMachine) (r rem : ℕ)
    (hp : evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w p) m r rem = none) :
    evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w (.seq p q)) m r rem = none := by
  rw [compileMemStmt, evalRStmt_seq, hp]

lemma wiring_evalMemStmt_mSeqList_list {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w) :
    ∀ (ss : List MemStmt) (costs : List ℕ) (Inv : ℕ → (ℕ → ℕ) → Prop)
      (wm om : ℕ → ℕ) (rem : ℕ),
      costs.length = ss.length →
      (∀ a, wm a < 2 ^ w) →
      Inv 0 wm →
      costs.sum ≤ rem →
      (∀ (i : ℕ) (hi : i < ss.length) (wm' : ℕ → ℕ) (rem' : ℕ),
        (∀ a, wm' a < 2 ^ w) → Inv i wm' → costs.getD i 0 ≤ rem' →
        ∃ wm1 rem1,
          evalMemStmt w R A u Dc (ss[i]'hi) wm' om rem' = some (wm1, om, rem1) ∧
          rem' - costs.getD i 0 ≤ rem1 ∧
          Inv (i + 1) wm1) →
      ∃ wm' rem',
        evalMemStmt w R A u Dc (mSeqList ss) wm om rem = some (wm', om, rem') ∧
        rem - costs.sum ≤ rem' ∧
        Inv ss.length wm'
  | [], [], Inv, wm, om, rem, _, _, h0, _, _ => by
    refine ⟨wm, rem, ?_, by simp, h0⟩
    simp [mSeqList, evalMemStmt]
  | [], _ :: _, _, _, _, _, h, _, _, _, _ => by simp at h
  | _ :: _, [], _, _, _, _, h, _, _, _, _ => by simp at h
  | s :: ss, c :: cs, Inv, wm, om, rem, hlen, hwm, h0, hrem, hstep => by
    simp only [List.sum_cons] at hrem ⊢
    obtain ⟨wm1, rem1, hev1, hr1, hI1⟩ :=
      hstep 0 (by simp) wm rem hwm h0 (by simp; omega)
    simp only [List.getElem_cons_zero, List.getD_cons_zero] at hev1 hr1
    have hwm1 := (evalMemStmt_props w R A u Dc hw rem s wm om wm1 om rem1 hev1 hwm).2
    cases ss with
    | nil =>
      cases cs with
      | nil =>
        refine ⟨wm1, rem1, hev1, by simp; omega, hI1⟩
      | cons _ _ => simp at hlen
    | cons t ts =>
      obtain ⟨wm2, rem2, hev2, hr2, hI2⟩ :=
        wiring_evalMemStmt_mSeqList_list hw (t :: ts) cs (fun i => Inv (i + 1)) wm1 om rem1
          (by simpa using hlen) hwm1 hI1 (by omega)
          (fun i hi wm' rem' hwm' hI' hc' => by
            have hs := hstep (i + 1) (by simpa using hi) wm' rem' hwm' hI'
              (by simpa using hc')
            simpa using hs)
      refine ⟨wm2, rem2, hMemStmt_seq_eq hw hwm hev1 hev2, by omega, ?_⟩
      simpa using hI2

lemma wiring_hReject_mSeqList_at {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 2 ≤ w) :
    ∀ (ss : List MemStmt) (costs : List ℕ) (k : ℕ) (Inv : ℕ → (ℕ → ℕ) → Prop)
      (m : SeqMachine) (r rem : ℕ),
      costs.length = ss.length →
      ∀ (hk : k < ss.length),
      (∀ s ∈ ss, s.AllSlotsLt (2 ^ w)) →
      (∀ a, m.workMem a < 2 ^ w) →
      m.padded = false → m.halted = none → m.regs rZeroReg = 0 →
      Inv 0 m.workMem →
      costs.sum ≤ rem →
      m.pc + 5 * (compileMemStmt w (mSeqList ss)).instrCount < 2 ^ w →
      (∀ (i : ℕ) (hi : i < k) (wm' om' : ℕ → ℕ) (rem' : ℕ),
        (∀ a, wm' a < 2 ^ w) → Inv i wm' → costs.getD i 0 ≤ rem' →
        ∃ wm1 rem1,
          evalMemStmt w R A u Dc (ss[i]'(lt_trans hi hk)) wm' om' rem' =
            some (wm1, om', rem1) ∧
          rem' - costs.getD i 0 ≤ rem1 ∧
          Inv (i + 1) wm1) →
      (∀ (m1 : SeqMachine) (r1 rem1 : ℕ),
        m1.padded = false → m1.halted = none → m1.regs rZeroReg = 0 →
        (∀ a, m1.workMem a < 2 ^ w) → Inv k m1.workMem →
        costs.getD k 0 ≤ rem1 →
        m1.pc + 5 * (compileMemStmt w (ss[k]'hk)).instrCount < 2 ^ w →
        evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w (ss[k]'hk))
          m1 r1 rem1 = none) →
      evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w (mSeqList ss)) m r rem = none
  | [], _, _, _, _, _, _, _, hk, _, _, _, _, _, _, _, _, _, _ => by simp at hk
  | _ :: _, [], _, _, _, _, _, hlen, _, _, _, _, _, _, _, _, _, _, _ => by simp at hlen
  | s :: ss, c :: cs, k, Inv, m, r, rem, hlen, hk, hsl, hwm, hp, hh, hz, h0, hrem, hpc,
      hstep, hrej => by
    simp only [List.sum_cons] at hrem
    cases k with
    | zero =>
      cases ss with
      | nil =>
        exact hrej m r rem hp hh hz hwm h0 (by simp; omega) hpc
      | cons t ts =>
        have hpc_s : m.pc + 5 * (compileMemStmt w s).instrCount < 2 ^ w := by
          change m.pc + 5 * ((compileMemStmt w s).instrCount +
            (compileMemStmt w (mSeqList (t :: ts))).instrCount) < 2 ^ w at hpc
          omega
        exact wiring_hReject_seq_left s (mSeqList (t :: ts)) m r rem
          (hrej m r rem hp hh hz hwm h0 (by simp; omega) hpc_s)
    | succ k' =>
      cases ss with
      | nil => simp at hk
      | cons t ts =>
        obtain ⟨wm1, rem1, hev1, hr1, hI1⟩ :=
          hstep 0 (Nat.succ_pos k') m.workMem m.outMem rem hwm h0 (by simp; omega)
        simp only [List.getElem_cons_zero, List.getD_cons_zero] at hev1 hr1
        have hwm1 := (evalMemStmt_props w R A u Dc (by omega) rem s m.workMem m.outMem
          wm1 m.outMem rem1 hev1 hwm).2
        refine hReject_seq_right hw s (mSeqList (t :: ts)) (hsl s List.mem_cons_self)
          m r rem hwm hp hh hz hpc hev1 ?_
        intro m1 r1 rem1' hp1 hh1 hz1 hpc1 hm1 _ hrem1' _
        have hpc_tl : m1.pc + 5 * (compileMemStmt w (mSeqList (t :: ts))).instrCount < 2 ^ w := by
          change m.pc + 5 * ((compileMemStmt w s).instrCount +
            (compileMemStmt w (mSeqList (t :: ts))).instrCount) < 2 ^ w at hpc
          omega
        exact wiring_hReject_mSeqList_at hw (t :: ts) cs k' (fun i => Inv (i + 1))
          m1 r1 rem1' (by simpa using hlen) (by simpa using hk)
          (fun x hx => hsl x (List.mem_cons_of_mem _ hx))
          (hm1 ▸ hwm1) hp1 hh1 hz1 (hm1 ▸ hI1) (by omega) hpc_tl
          (fun i hi wm' om' rem' hwm' hI' hc' => by
            have hs := hstep (i + 1) (Nat.succ_lt_succ hi) wm' om' rem' hwm' hI'
              (by simpa using hc')
            simpa using hs)
          (fun m2 r2 rem2 hp2 hh2 hz2 hwm2 hI2 hc2 hpc2 =>
            hrej m2 r2 rem2 hp2 hh2 hz2 hwm2 hI2 (by simpa using hc2) hpc2)

lemma wiring_evalMemStmt_hForRange_zero_om {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w)
    (idxVar boundVar : ℕ) (hidx : 32 ≤ idxVar ∧ idxVar < 2 ^ w)
    (hbnd : 32 ≤ boundVar ∧ boundVar < 2 ^ w) (hne : idxVar ≠ boundVar)
    (t : ℕ) (ht_w : t < 2 ^ w) (sBody : MemStmt) (stepCost : ℕ)
    (wm om : ℕ → ℕ) (rem : ℕ) (hwm : ∀ a, wm a < 2 ^ w)
    (Inv : ℕ → (ℕ → ℕ) → Prop)
    (hInv_frame : ∀ j wm₁ wm₂, (∀ a, 32 ≤ a → a ≠ idxVar → a ≠ boundVar → wm₁ a = wm₂ a) →
      Inv j wm₁ → Inv j wm₂)
    (hInv0 : Inv 0 wm)
    (hStep : ∀ j wm' om' rem', j < t → Inv j wm' → (∀ a, wm' a < 2 ^ w) → stepCost ≤ rem' →
      ∃ wm1 rem1,
        evalMemStmt w R A u Dc sBody wm' om' rem' = some (wm1, om', rem1) ∧
        rem' - stepCost ≤ rem1 ∧
        wm1 idxVar = wm' idxVar ∧ wm1 boundVar = wm' boundVar ∧
        Inv (j + 1) wm1)
    (hrem : 120 + t * (stepCost + 174) ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hForRange idxVar boundVar (eC 0) (eC t) sBody) wm om rem =
        some (wm', om, rem') ∧
      rem - (120 + t * (stepCost + 174)) ≤ rem' ∧
      Inv t wm' := by
  let I : ℕ → (ℕ → ℕ) → Prop := fun n wm' =>
    n ≤ t ∧ wm' boundVar = t ∧ wm' idxVar = t - n ∧ Inv (t - n) wm'
  have hcost : (hExprCost w (eC 0) + 24) + (hExprCost w (eC t) + 24) +
      ((t - 0) * (stepCost + 174) + 36) = 120 + t * (stepCost + 174) := by
    dsimp only [hExprCost]; rw [Nat.sub_zero]; omega
  obtain ⟨wm', rem', hev, hr, hIf⟩ :=
    evalMemStmt_hForRange_run_om (R := R) (A := A) (u := u) (Dc := Dc) hw
      idxVar boundVar hidx hbnd hne (eC 0) (eC t) sBody stepCost
      (by simp [HExpr.depth]) (by simp [HExpr.depth]) trivial trivial
      wm om rem 0 t hwm trivial (evalHExpr_const (Nat.two_pow_pos w))
      (fun _ _ => ⟨trivial, evalHExpr_const ht_w⟩) (Nat.zero_le t) ht_w I
      (fun n wm₁ wm₂ hfe ⟨hn, hb, hi, hI⟩ =>
        ⟨hn, (hfe _ hbnd.1).symm.trans hb, (hfe _ hidx.1).symm.trans hi,
          hInv_frame _ wm₁ wm₂ (fun a ha _ _ => hfe a ha) hI⟩)
      (fun wm2 h2 => by
        refine ⟨by omega, ?_, ?_, ?_⟩
        · rw [h2 _ hbnd.1, Function.update_self]
        · rw [h2 _ hidx.1, Function.update_of_ne hne, Function.update_self]; omega
        · rw [show t - (t - 0) = 0 by omega]
          exact hInv_frame 0 wm wm2 (fun a ha hai hab => by
            rw [h2 a ha, Function.update_of_ne hab, Function.update_of_ne hai]) hInv0)
      (fun n wm' ⟨hn, hb, hi, _⟩ => ⟨hb, hi, fun hpos => by omega⟩)
      (fun n wm' om' rem' hpos ⟨hn, hb, hi, hI⟩ hwm' hsc => by
        obtain ⟨wm1, rem1, hev1, hr1, hix1, hbn1, hI1⟩ :=
          hStep (t - n) wm' om' rem' (by omega) hI hwm' hsc
        refine ⟨wm1, rem1, hev1, hr1, hix1, hbn1, by omega, ?_, ?_, ?_⟩
        · rw [Function.update_of_ne hne.symm, hbn1, hb]
        · rw [Function.update_self, hi]; omega
        · rw [show t - (n - 1) = t - n + 1 by omega]
          exact hInv_frame _ wm1 _ (fun a _ hai _ => (Function.update_of_ne hai _ _).symm) hI1)
      (by rw [hcost]; exact hrem)
  exact ⟨wm', rem', hev, by rwa [hcost] at hr, by simpa [I] using hIf.2.2.2⟩

lemma wiring_hReject_hForRange_zero {w R A u : ℕ} {Dc : ℕ → ℕ}
    (hw : 2 ≤ w) (h32 : 32 ≤ 2 ^ w)
    (idxVar boundVar : ℕ) (hidx : 32 ≤ idxVar ∧ idxVar < 2 ^ w)
    (hbnd : 32 ≤ boundVar ∧ boundVar < 2 ^ w) (hne : idxVar ≠ boundVar)
    (t k : ℕ) (hk : k < t) (ht_w : t < 2 ^ w)
    (sBody : MemStmt) (hsB : sBody.AllSlotsLt (2 ^ w)) (stepCost : ℕ)
    (m : SeqMachine) (r rem : ℕ)
    (hwm : ∀ a, m.workMem a < 2 ^ w) (hp : m.padded = false) (hh : m.halted = none)
    (hz : m.regs rZeroReg = 0)
    (Inv : ℕ → (ℕ → ℕ) → Prop)
    (hInv_frame : ∀ j wm₁ wm₂, (∀ a, 32 ≤ a → a ≠ idxVar → a ≠ boundVar → wm₁ a = wm₂ a) →
      Inv j wm₁ → Inv j wm₂)
    (hInv0 : Inv 0 m.workMem)
    (hStep : ∀ j wm' om' rem', j < k → Inv j wm' → (∀ a, wm' a < 2 ^ w) → stepCost ≤ rem' →
      ∃ wm1 rem1,
        evalMemStmt w R A u Dc sBody wm' om' rem' = some (wm1, om', rem1) ∧
        rem' - stepCost ≤ rem1 ∧
        wm1 idxVar = wm' idxVar ∧ wm1 boundVar = wm' boundVar ∧
        Inv (j + 1) wm1)
    (hRej : ∀ m1 r1 rem1, m1.padded = false → m1.halted = none → m1.regs rZeroReg = 0 →
      (∀ a, m1.workMem a < 2 ^ w) → Inv k m1.workMem → stepCost ≤ rem1 →
      m1.pc + 5 * (compileMemStmt w sBody).instrCount < 2 ^ w →
      evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w sBody) m1 r1 rem1 = none)
    (hrem : 120 + t * (stepCost + 174) ≤ rem)
    (hpc : m.pc + 5 * (compileMemStmt w
      (hForRange idxVar boundVar (eC 0) (eC t) sBody)).instrCount < 2 ^ w) :
    evalRStmt w R A u Dc (fun _ => false)
      (compileMemStmt w (hForRange idxVar boundVar (eC 0) (eC t) sBody)) m r rem = none := by
  let I : ℕ → (ℕ → ℕ) → Prop := fun n wm' =>
    n ≤ t ∧ wm' boundVar = t ∧ wm' idxVar = t - n ∧ Inv (t - n) wm'
  have hneed : (hExprCost w (eC 0) + 24) + (hExprCost w (eC t) + 24) +
      (k * (stepCost + 150) + (24 + 12 + stepCost)) ≤ rem := by
    have h1 : (k + 1) * (stepCost + 174) ≤ t * (stepCost + 174) :=
      Nat.mul_le_mul_right _ hk
    have h2 : k * (stepCost + 150) ≤ k * (stepCost + 174) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    dsimp only [hExprCost]
    omega
  exact hReject_hForRange_at hw h32 idxVar boundVar hidx hbnd hne (eC 0) (eC t) sBody hsB
    stepCost stepCost (by simp [HExpr.depth]) (by simp [HExpr.depth]) trivial trivial
    m r rem k 0 t hwm hp hh hz trivial (evalHExpr_const (Nat.two_pow_pos w))
    (fun _ _ => ⟨trivial, evalHExpr_const ht_w⟩) (by omega) ht_w I
    (fun n wm₁ wm₂ hfe ⟨hn, hb, hi, hI⟩ =>
      ⟨hn, (hfe _ hbnd.1).symm.trans hb, (hfe _ hidx.1).symm.trans hi,
        hInv_frame _ wm₁ wm₂ (fun a ha _ _ => hfe a ha) hI⟩)
    (fun wm2 h2 => by
      refine ⟨by omega, ?_, ?_, ?_⟩
      · rw [h2 _ hbnd.1, Function.update_self]
      · rw [h2 _ hidx.1, Function.update_of_ne hne, Function.update_self]; omega
      · rw [show t - (t - 0) = 0 by omega]
        exact hInv_frame 0 m.workMem wm2 (fun a ha hai hab => by
          rw [h2 a ha, Function.update_of_ne hab, Function.update_of_ne hai]) hInv0)
    (fun n wm' ⟨hn, hb, hi, _⟩ => ⟨hb, hi, fun hpos => by omega⟩)
    (fun n wm' om' rem' hgt ⟨hn, hb, hi, hI⟩ hwm' hsc => by
      obtain ⟨wm1, rem1, hev1, hr1, hix1, hbn1, hI1⟩ :=
        hStep (t - n) wm' om' rem' (by omega) hI hwm' hsc
      refine ⟨wm1, om', rem1, hev1, hr1, hix1, hbn1, by omega, ?_, ?_, ?_⟩
      · rw [Function.update_of_ne hne.symm, hbn1, hb]
      · rw [Function.update_self, hi]; omega
      · rw [show t - (n - 1) = t - n + 1 by omega]
        exact hInv_frame _ wm1 _ (fun a _ hai _ => (Function.update_of_ne hai _ _).symm) hI1)
    (fun m1 r1 rem1 hp1 hh1 hz1 hwm1 hIk hsc hpc1 => by
      have hI' : Inv k m1.workMem := by
        have h := hIk.2.2.2
        rwa [show t - (t - 0 - k) = k by omega] at h
      exact hRej m1 r1 rem1 hp1 hh1 hz1 hwm1 hI' hsc hpc1)
    hneed hpc

end WiringAuxCombinators

section WiringAuxInitBounds

/-! ### 4. Tight `pairedInitCanonSymFactorsWith` `ops.length` bounds (independent of `Dc`) -/

private def wa_isHdrPin {n numGates : ℕ} (w A : ℕ)
    (site : CircuitSite n numGates) (side : Fin 2) : Bool :=
  match site with
  | .inPin k => decide (side = 0 ∧ k.val < (4 + A) * w)
  | _ => false

private lemma wa_pairedInitProgAt_ops_le (M w eBeta eHigh eu A L : ℕ) (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ M / 2)
    (C : ModelTransfer.B2Circuit (M / 2))
    (Dc : Fin (2 ^ (eBeta + eHigh) * A) → ℕ)
    (pos : (pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).Pos)
    (off : SlotOffsets (pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C)
      (pairedInitWidths eBeta eHigh eu w A L hL hfit C) pos) :
    (pairedInitProgAt M w eBeta eHigh eu A L hL hfit C Dc pos off).ops.length ≤
      (2 * eBeta + 2) + (if wa_isHdrPin w A pos.1.1 pos.1.2 then 2 ^ eBeta else 0) := by
  dsimp only [pairedInitProgAt]
  by_cases hb0 : pos.1.2 = 0
  · rw [if_pos hb0]
    cases hsite : pos.1.1 with
    | inPin k =>
      dsimp only
      by_cases huse : wireUses C ⟨k.val, by omega⟩ ≠ []
      · rw [dif_pos huse]
        cases hslot : traceBitSlotInfo w A (2 ^ eu) L k.val with
        | some kind =>
          cases kind with
          | local0 | local1 | commSend =>
            dsimp only [List.length_singleton]; omega
          | commRecv j m d b =>
            have hle := xorEqOps_length_le eBeta
              (((diagMaskList L).getD m.val 0) % 2 ^ eBeta)
              (off.outOff (realArcOfEdge eBeta eHigh eu w A L hL hfit C
                (.src (finVecEquiv eHigh pos.2) ⟨⟨k.val, by omega⟩, huse⟩)).1.2)
              (off.inOff ((pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).inSlot
                (realArcOfEdge eBeta eHigh eu w A L hL hfit C
                  (.commTrace (commMateHighJ eBeta eHigh eu L (finVecEquiv eHigh pos.2) j m).1
                    (commMateHighJ eBeta eHigh eu L (finVecEquiv eHigh pos.2) j m).2 m d b)).1))
              off.nIn
            exact (hle.trans (by omega : 2 * eBeta + 1 ≤ 2 * eBeta + 2)).trans
              (Nat.le_add_right _ _)
        | none =>
          dsimp only
          by_cases hb3 : k.val < 4 * w ∧ k.val / w = 3 ∧ w - 1 - k.val % w < eBeta
          · rw [if_pos hb3]
            have h1 := bitTestOps_length_le hb3.2.2
              (off.outOff (realArcOfEdge eBeta eHigh eu w A L hL hfit C
                (.src (finVecEquiv eHigh pos.2) ⟨⟨k.val, by omega⟩, huse⟩)).1.2)
            have hlt : k.val < (4 + A) * w := by
              have : 4 * w ≤ (4 + A) * w := Nat.mul_le_mul_right w (by omega); omega
            have hhdr : wa_isHdrPin (numGates := C.numGates) w A (.inPin k) pos.1.2 = true := by
              simp [wa_isHdrPin, hb0, hlt]
            rw [hhdr, if_pos rfl]
            exact h1.trans (Nat.le_add_left _ _)
          · rw [if_neg hb3]
            by_cases h4w : 4 * w ≤ k.val ∧ k.val < (4 + A) * w
            · rw [if_pos h4w]
              by_cases hall0 : allFixedZeroAt M w eBeta eHigh eu A L Dc
                  (finVecEquiv eHigh pos.2) k = true
              · rw [if_pos hall0]; dsimp only [List.length_singleton]; omega
              · rw [if_neg hall0]
                have hhdr : wa_isHdrPin (numGates := C.numGates) w A (.inPin k) pos.1.2 = true := by
                  simp [wa_isHdrPin, hb0, h4w.2]
                rw [hhdr, if_pos rfl]
                simp only [List.length_map, List.length_finRange]
                omega
            · rw [if_neg h4w]; dsimp only [List.length_singleton]; omega
      · rw [dif_neg huse]; simp [emptySymProg]
    | gateSite g =>
      dsimp only
      by_cases huse : wireUses C ⟨M / 2 + g.val, by omega⟩ ≠ []
      · rw [dif_pos huse]; dsimp only [List.length_singleton]; omega
      · rw [dif_neg huse]; simp [emptySymProg]
    | chainSite c =>
      dsimp only
      by_cases hc : consumerChainIdx C c + 1 < (wireUses C (consumerWire C c)).length
      · rw [dif_pos hc]; dsimp only [List.length_cons, List.length_nil]; omega
      · rw [dif_neg hc]; dsimp only [List.length_cons, List.length_nil]; omega
    | outSite => dsimp only [List.length_singleton]; omega
  · rw [if_neg hb0]; simp [emptySymProg]

lemma wiring_pairedInitCanonSymFactorsWith_ops_ptw_le (M w eBeta eHigh eu A L : ℕ)
    (hL : 1 ≤ L) (hRu : 2 ^ (eBeta + eHigh) * 2 ^ eu = 2 ^ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ M / 2)
    (C : ModelTransfer.B2Circuit (M / 2))
    (Dc : Fin (2 ^ (eBeta + eHigh) * A) → ℕ)
    (lib : List TermCircuit)
    (hLibPref : ∀ i < initLib.length, lib[i]? = initLib[i]?)
    (hLibOK : LibTrieOK lib [])
    (pos : (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).Pos) :
    ((pairedInitCanonSymFactorsWith M w eBeta eHigh eu A L hL hRu hfit C Dc
      lib hLibPref hLibOK).p pos).ops.length ≤ 2 * eBeta + 2 + 2 ^ eBeta := by
  have h := wa_pairedInitProgAt_ops_le M w eBeta eHigh eu A L hL hfit C Dc pos
    (pullSlotOffsets eBeta eHigh eu w A L hL hfit C pos)
  change (pairedInitProgAt M w eBeta eHigh eu A L hL hfit C Dc pos _).ops.length ≤ _
  refine h.trans ?_
  cases wa_isHdrPin w A pos.1.1 pos.1.2 <;> simp

lemma wiring_pairedInitCanonSymFactorsWith_sum_ops_le (M w eBeta eHigh eu A L : ℕ)
    (hL : 1 ≤ L) (hRu : 2 ^ (eBeta + eHigh) * 2 ^ eu = 2 ^ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ M / 2)
    (C : ModelTransfer.B2Circuit (M / 2))
    (Dc : Fin (2 ^ (eBeta + eHigh) * A) → ℕ)
    (lib : List TermCircuit)
    (hLibPref : ∀ i < initLib.length, lib[i]? = initLib[i]?)
    (hLibOK : LibTrieOK lib []) :
    let G0w := pairedInitGraphWith eBeta eHigh eu w A L hL hfit C
    let Cinit := pairedInitCanonSymFactorsWith M w eBeta eHigh eu A L hL hRu hfit C Dc
      lib hLibPref hLibOK
    ∑ pos : G0w.Pos, (Cinit.p pos).ops.length ≤
      (4 + A) * w * 2 ^ (eBeta + eHigh) + G0w.numPos * (2 * eBeta + 2) := by
  intro G0w Cinit
  let G0 := pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C
  have hle : ∑ pos : G0w.Pos, (Cinit.p pos).ops.length ≤
      ∑ pos : G0.Pos, ((2 * eBeta + 2) +
        if wa_isHdrPin w A pos.1.1 pos.1.2 then 2 ^ eBeta else 0) :=
    Finset.sum_le_sum fun pos _ =>
      wa_pairedInitProgAt_ops_le M w eBeta eHigh eu A L hL hfit C Dc pos
        (pullSlotOffsets eBeta eHigh eu w A L hL hfit C pos)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Finset.sum_filter, Finset.sum_const, smul_eq_mul] at hle
  let S : Finset G0.Pos := Finset.univ.filter fun pos : G0.Pos =>
    wa_isHdrPin w A pos.1.1 pos.1.2 = true
  have hcard : S.card ≤ (4 + A) * w * 2 ^ eHigh := by
    let f : Fin ((4 + A) * w) × (Fin eHigh → ZMod 2) → G0.Pos :=
      fun p => ((.inPin ⟨p.1.val, by have := p.1.isLt; omega⟩, 0), p.2)
    have hsub : S ⊆ Finset.univ.image f := by
      intro pos hpos
      have hh := (Finset.mem_filter.mp hpos).2
      rcases pos with ⟨⟨site, side⟩, g⟩
      cases site with
      | inPin k =>
        simp only [wa_isHdrPin, decide_eq_true_eq] at hh
        rcases hh with ⟨rfl, hk⟩
        exact Finset.mem_image.mpr ⟨(⟨k.val, hk⟩, g), Finset.mem_univ _, rfl⟩
      | gateSite _ | chainSite _ | outSite => simp [wa_isHdrPin] at hh
    calc S.card ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin ((4 + A) * w) × (Fin eHigh → ZMod 2))).card :=
          Finset.card_image_le
      _ = (4 + A) * w * 2 ^ eHigh := by simp [Fintype.card_prod]
  have hnp : Fintype.card G0.Pos = G0w.numPos := by
    change Fintype.card ((CircuitSite (M / 2) C.numGates × Fin 2) × (Fin eHigh → ZMod 2)) =
      Fintype.card (CircuitSite (M / 2) C.numGates × Fin 2) * 2 ^ eHigh
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hmul : S.card * 2 ^ eBeta ≤ (4 + A) * w * 2 ^ (eBeta + eHigh) := by
    calc S.card * 2 ^ eBeta ≤ (4 + A) * w * 2 ^ eHigh * 2 ^ eBeta :=
          Nat.mul_le_mul_right _ hcard
      _ = (4 + A) * w * (2 ^ eBeta * 2 ^ eHigh) := by ring
      _ = (4 + A) * w * 2 ^ (eBeta + eHigh) := by rw [← pow_add]
  change ∑ pos : G0w.Pos, (Cinit.p pos).ops.length ≤
    Fintype.card G0.Pos * (2 * eBeta + 2) + S.card * 2 ^ eBeta at hle
  rw [hnp] at hle
  omega

lemma wiring_pairedInitCanonCfgWith_spec {n : ℕ} (eBeta eHigh eu w A L : ℕ) (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) :
    let cf := pairedInitCanonCfgWith eBeta eHigh eu w A L hL hfit C
    cf.G.d = 64 ∧ cf.G.L = eHigh ∧ cf.nX = (n + 3 * C.numGates + 2) * 2 ∧
    cf.G.numPos = (n + 3 * C.numGates + 2) * 2 * 2 ^ eHigh := by
  intro cf
  refine ⟨rfl, rfl, rfl, ?_⟩
  exact canonCfg_numPos cf

end WiringAuxInitBounds

section WiringAuxS1Emit

/-! ### 5. Generic `S1EmitOK` discharge -/

private lemma wa_pickWidthBound_mono (c : PickConsts) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    pickWidthBound c r₁ ≤ pickWidthBound c r₂ := by
  dsimp only [pickWidthBound]
  refine max_le_max (Nat.mul_le_mul_right _ h) ?_
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h) 2)

private lemma wa_pickWidthBound_le (c : PickConsts) (r : ℕ) :
    pickWidthBound c r ≤
      (2 ^ (2 * c.ib) +
        max (2 ^ pickWP c) (2 ^ pickWL c * (∑ e' : Fin c.nE, c.B e' + 1)) *
          (2 ^ c.ib) ^ 2) * (r + 1) ^ 2 := by
  have hr1 : r ≤ (r + 1) ^ 2 := by nlinarith
  have hr2 : r ^ 2 ≤ (r + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ r) 2
  set K1 := 2 ^ (2 * c.ib)
  set K2 := max (2 ^ pickWP c) (2 ^ pickWL c * (∑ e' : Fin c.nE, c.B e' + 1))
  dsimp only [pickWidthBound]
  rw [Nat.add_mul]
  refine max_le ?_ ?_
  · calc r * K1 = K1 * r := Nat.mul_comm _ _
      _ ≤ K1 * (r + 1) ^ 2 := Nat.mul_le_mul_left _ hr1
      _ ≤ _ := Nat.le_add_right _ _
  · calc K2 * (r * 2 ^ c.ib) ^ 2 = K2 * (2 ^ c.ib) ^ 2 * r ^ 2 := by ring
      _ ≤ K2 * (2 ^ c.ib) ^ 2 * (r + 1) ^ 2 := Nat.mul_le_mul_left _ hr2
      _ ≤ _ := Nat.le_add_left _ _

/-- Single `O_{S, E, libOff}(1)` constant controlling all `S1EmitOK` overflow conditions. -/
noncomputable def wiringS1EmitConst {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S) (libOff : ℕ) : ℕ :=
  let nI := Fintype.card N.I
  let nE := Fintype.card N.E
  let nV := Fintype.card N.V
  let dK := E.C_d * E.T.j₀ + 1
  let dM := E.C_d * (E.T.j₀ * E.T.M_nat) + 1
  let pSum := ∑ i : N.I, S.pInv i
  let qSum := ∑ e : N.E, S.qMul e
  let ss := E.P.W.sm + E.P.W.Sm + 1
  let dVecMax := (gIList N E.T.KI).toFinset.sup fun gI =>
    Finset.univ.sup fun i : N.I => E.T.d_vec gI i
  let pc := pickConstsOf E.T E.P.W.ib
  let CS := pickCS pc
  let pwK := 2 ^ (2 * pc.ib) +
    max (2 ^ pickWP pc) (2 ^ pickWL pc * (∑ e' : Fin pc.nE, pc.B e' + 1)) * (2 ^ pc.ib) ^ 2
  let recSize := E.P.W.bj + E.P.W.bs + nE * E.P.W.bS + nE * E.P.W.ib
  let totK := 2 * nI + 2 * nE * (dK * ss) + dK * recSize + dK * (CS + 2) +
    (dK + 1) * (dK * ss + 2 * ss + 1) * (E.P.W.bs + 3) +
    2 * nE * ((dK + 1) * (dK * ss + 2 * ss + 1) * (E.P.W.bS + 3)) +
    2 * nI * ((dK + 1) * E.P.W.dm) + dK * ss + 64
  let smallK := E.P.W.arity nE nI + nV + nE + nI + (gIList N E.T.KI).length +
    2 * E.P.W.bs + 2 * E.P.W.bS + E.P.W.sm + E.P.W.Sm + 4 * (CS + 2) + nE * E.P.W.ib + 65
  1 + pSum + 2 * E.C_d + E.T.j₀ * E.T.M_nat + dM ^ 2 +
    (qSum + 1) * (dK * ss) ^ 2 + (S.hScale * pSum + S.qScale * E.C0_nat) +
    E.C0_nat + (gIList N E.T.KI).length * nI + dK * (dVecMax + 1) +
    (dK * 2 ^ E.P.W.ib) ^ 2 + pwK * (dK + 1) ^ 2 +
    totK + smallK + (libOff + S1Inst.tagRec E.P + (S1Inst.recKeys E.T).length)

private lemma wa_le_s1_cap {a K M W B : ℕ} (ha : a ≤ K) (hW : 1 ≤ W)
    (hB : K * M * W < B) : a * M < B := by
  have h1 : a * M ≤ K * M := Nat.mul_le_mul_right M ha
  have h2 : K * M ≤ K * M * W := Nat.le_mul_of_pos_right _ hW
  exact lt_of_le_of_lt (h1.trans h2) hB

private lemma wa_le_sq (x : ℕ) : x ≤ x ^ 2 := by
  rw [sq]; exact Nat.le_mul_self x

private lemma wa_mul3_le (a b c : ℕ) : a * b * c ≤ (a * c + 1) * b := by
  calc a * b * c = (a * c) * b := by ring
    _ ≤ (a * c + 1) * b := Nat.mul_le_mul_right b (Nat.le_succ _)

private lemma wa_grid_le {depCap dK A1 s ss : ℕ} (hA1 : 1 ≤ A1)
    (hdep : depCap ≤ dK * A1) (hs : s ≤ ss) :
    (depCap + 1) * (depCap * s + s + 1) + s ≤ (dK + 1) * (dK * ss + 2 * ss + 1) * A1 ^ 2 := by
  have hdep1 : depCap + 1 ≤ (dK + 1) * A1 := by
    rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add hdep hA1
  have hds : depCap * s ≤ dK * ss * A1 := by
    calc depCap * s ≤ (dK * A1) * ss := Nat.mul_le_mul hdep hs
      _ = dK * ss * A1 := by ring
  have h2s : s + 1 + s ≤ (2 * ss + 1) * A1 :=
    le_trans (by omega) (Nat.le_mul_of_pos_right _ hA1)
  have hinner : depCap * s + s + 1 + s ≤ (dK * ss + 2 * ss + 1) * A1 := by
    have heq : (dK * ss + 2 * ss + 1) * A1 = dK * ss * A1 + (2 * ss + 1) * A1 := by ring
    rw [heq]; omega
  have hprod : (depCap + 1) * (depCap * s + s + 1) + s ≤
      (depCap + 1) * (depCap * s + s + 1 + s) := by
    rw [Nat.mul_add (depCap + 1) (depCap * s + s + 1) s]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_left s (Nat.succ_pos _)) _
  calc _ ≤ (depCap + 1) * (depCap * s + s + 1 + s) := hprod
    _ ≤ ((dK + 1) * A1) * ((dK * ss + 2 * ss + 1) * A1) := Nat.mul_le_mul hdep1 hinner
    _ = (dK + 1) * (dK * ss + 2 * ss + 1) * A1 ^ 2 := by ring

lemma wiring_s1EmitOK_of_bounds {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {libOff w maxA : ℕ}
    (hw1 : 1 ≤ w)
    (hib : 2 * E.P.W.ib < w - 1)
    (hcap : wiringS1EmitConst S E libOff * (maxA + 1) ^ 2 * (w + 1) < 2 ^ (w - 1)) :
    S1EmitOK S E libOff w maxA w := by
  set nI := Fintype.card N.I
  set nE := Fintype.card N.E
  set nV := Fintype.card N.V
  set A1 := maxA + 1
  set M := A1 ^ 2
  set W := w + 1
  set K := wiringS1EmitConst S E libOff
  set dK := E.C_d * E.T.j₀ + 1
  set dM := E.C_d * (E.T.j₀ * E.T.M_nat) + 1
  set pSum := ∑ i : N.I, S.pInv i
  set qSum := ∑ e : N.E, S.qMul e
  set ss := E.P.W.sm + E.P.W.Sm + 1
  set dVecMax := (gIList N E.T.KI).toFinset.sup fun gI =>
    Finset.univ.sup fun i : N.I => E.T.d_vec gI i
  set pc := pickConstsOf E.T E.P.W.ib
  set CS := pickCS pc
  set pwK := 2 ^ (2 * pc.ib) +
    max (2 ^ pickWP pc) (2 ^ pickWL pc * (∑ e' : Fin pc.nE, pc.B e' + 1)) * (2 ^ pc.ib) ^ 2
  set recSize := E.P.W.bj + E.P.W.bs + nE * E.P.W.bS + nE * E.P.W.ib
  set totK := 2 * nI + 2 * nE * (dK * ss) + dK * recSize + dK * (CS + 2) +
    (dK + 1) * (dK * ss + 2 * ss + 1) * (E.P.W.bs + 3) +
    2 * nE * ((dK + 1) * (dK * ss + 2 * ss + 1) * (E.P.W.bS + 3)) +
    2 * nI * ((dK + 1) * E.P.W.dm) + dK * ss + 64
  set smallK := E.P.W.arity nE nI + nV + nE + nI + (gIList N E.T.KI).length +
    2 * E.P.W.bs + 2 * E.P.W.bS + E.P.W.sm + E.P.W.Sm + 4 * (CS + 2) + nE * E.P.W.ib + 65
  set libK := libOff + S1Inst.tagRec E.P + (S1Inst.recKeys E.T).length
  have hKeq : K = 1 + pSum + 2 * E.C_d + E.T.j₀ * E.T.M_nat + dM ^ 2 +
      (qSum + 1) * (dK * ss) ^ 2 + (S.hScale * pSum + S.qScale * E.C0_nat) +
      E.C0_nat + (gIList N E.T.KI).length * nI + dK * (dVecMax + 1) +
      (dK * 2 ^ E.P.W.ib) ^ 2 + pwK * (dK + 1) ^ 2 + totK + smallK + libK := rfl
  have hA1 : 1 ≤ A1 := Nat.succ_pos _
  have hM : 1 ≤ M := Nat.one_le_pow 2 A1 hA1
  have hW : 1 ≤ W := Nat.succ_pos _
  have hA1_M : A1 ≤ M := wa_le_sq A1
  have hmaxSq : maxA ^ 2 ≤ M := Nat.pow_le_pow_left (Nat.le_succ maxA) 2
  have hhalf : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (Nat.sub_le w 1)
  have hfit : ∀ {x c : ℕ}, c ≤ K → x ≤ c * M → x < 2 ^ (w - 1) := fun hc hx =>
    lt_of_le_of_lt hx (wa_le_s1_cap hc hW hcap)
  have hfit0 : ∀ {c : ℕ}, c ≤ K → c < 2 ^ (w - 1) := fun hc =>
    hfit hc (Nat.le_mul_of_pos_right _ hM)
  set depCap := E.C_d * A1 * E.T.j₀
  have hdep : depCap ≤ dK * A1 := wa_mul3_le E.C_d A1 E.T.j₀
  have hdep1 : depCap + 1 ≤ (dK + 1) * A1 := by
    rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add hdep hA1
  have hbin : E.C_d * A1 * (E.T.j₀ * E.T.M_nat) ≤ dM * A1 :=
    wa_mul3_le E.C_d A1 (E.T.j₀ * E.T.M_nat)
  have hbinSq : (E.C_d * A1 * (E.T.j₀ * E.T.M_nat)) ^ 2 ≤ dM ^ 2 * M := by
    calc _ ≤ (dM * A1) ^ 2 := Nat.pow_le_pow_left hbin 2
      _ = dM ^ 2 * M := by ring
  have hss_le : depCap * (E.P.W.sm + E.P.W.Sm) ≤ (dK * ss) * A1 := by
    have h1 : E.P.W.sm + E.P.W.Sm ≤ ss := by dsimp only [ss]; omega
    calc depCap * (E.P.W.sm + E.P.W.Sm) ≤ (dK * A1) * ss := Nat.mul_le_mul hdep h1
      _ = (dK * ss) * A1 := by ring
  have hssSq : (depCap * (E.P.W.sm + E.P.W.Sm)) ^ 2 ≤ (dK * ss) ^ 2 * M := by
    calc _ ≤ ((dK * ss) * A1) ^ 2 := Nat.pow_le_pow_left hss_le 2
      _ = (dK * ss) ^ 2 * M := by ring
  have hdkss_K : (dK * ss) ^ 2 ≤ K := by
    have : (dK * ss) ^ 2 ≤ (qSum + 1) * (dK * ss) ^ 2 :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    omega
  have hpwb : pickWidthBound pc depCap < 2 ^ (w - 1) := by
    refine hfit (c := pwK * (dK + 1) ^ 2) (by omega) ?_
    calc pickWidthBound pc depCap ≤ pwK * (depCap + 1) ^ 2 := wa_pickWidthBound_le pc depCap
      _ ≤ pwK * ((dK + 1) * A1) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdep1 2)
      _ = pwK * (dK + 1) ^ 2 * M := by ring
  have hss_lt : depCap * (E.P.W.sm + E.P.W.Sm) < 2 ^ (w - 1) := by
    refine hfit hdkss_K (hss_le.trans ?_)
    exact Nat.mul_le_mul (wa_le_sq (dK * ss)) hA1_M
  have hibSq : (depCap * 2 ^ E.P.W.ib) ^ 2 < 2 ^ (w - 1) := by
    refine hfit (c := (dK * 2 ^ E.P.W.ib) ^ 2) (by omega) ?_
    calc (depCap * 2 ^ E.P.W.ib) ^ 2 ≤ (dK * A1 * 2 ^ E.P.W.ib) ^ 2 :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hdep) 2
      _ = (dK * 2 ^ E.P.W.ib) ^ 2 * M := by ring
  have hArith : S1ArithOK S E w maxA :=
    { max1_lt := hfit (c := 1) (by omega) (by rw [Nat.one_mul]; exact hA1_M)
      maxSq_lt := hfit (c := 1) (by omega) (by simpa using hmaxSq)
      normCap_lt := hfit (c := pSum) (by omega) (Nat.mul_le_mul_left _ hmaxSq)
      cd2_lt := hfit (c := 2 * E.C_d) (by omega) (by
        calc 2 * (E.C_d * A1) = 2 * E.C_d * A1 := by ring
          _ ≤ 2 * E.C_d * M := Nat.mul_le_mul_left _ hA1_M)
      j0M_lt := hfit0 (by omega)
      binMul_lt := hfit (c := dM ^ 2) (by omega) (hbin.trans
        (Nat.mul_le_mul (wa_le_sq dM) hA1_M))
      binSq_lt := lt_of_lt_of_le (hfit (c := dM ^ 2) (by omega) hbinSq) hhalf
      sm_lt := hfit0 (by dsimp only [smallK] at hKeq; omega)
      smMul_lt := lt_of_le_of_lt (Nat.mul_le_mul_left depCap (Nat.le_add_right _ _))
        (lt_of_lt_of_le hss_lt hhalf)
      Sm_lt := hfit0 (by dsimp only [smallK] at hKeq; omega)
      SmMul_lt := lt_of_le_of_lt (Nat.mul_le_mul_left depCap (Nat.le_add_left _ _))
        (lt_of_lt_of_le hss_lt hhalf)
      smSM_lt := hss_lt
      ssSq_lt := hfit hdkss_K hssSq
      enQ_lt := lt_of_lt_of_le (hfit (c := (qSum + 1) * (dK * ss) ^ 2) (by omega) (by
        calc qSum * (depCap * (E.P.W.sm + E.P.W.Sm)) ^ 2
            ≤ (qSum + 1) * ((dK * ss) ^ 2 * M) := Nat.mul_le_mul (Nat.le_succ _) hssSq
          _ = (qSum + 1) * (dK * ss) ^ 2 * M := by ring)) hhalf
      enH_lt := lt_of_lt_of_le (hfit (c := S.hScale * pSum + S.qScale * E.C0_nat) (by omega) (by
        calc S.hScale * (pSum * maxA ^ 2) + S.qScale * E.C0_nat
            ≤ S.hScale * (pSum * M) + S.qScale * E.C0_nat * M :=
              Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hmaxSq))
                (Nat.le_mul_of_pos_right _ hM)
          _ = (S.hScale * pSum + S.qScale * E.C0_nat) * M := by ring)) hhalf
      c0_lt := hfit0 (by omega)
      nI_lt := hfit0 (by dsimp only [smallK] at hKeq; omega)
      gINI_lt := lt_of_lt_of_le
        (hfit0 (by change (gIList N E.T.KI).length * nI ≤ K; omega)) hhalf
      dVec_lt := fun gI hgI i => by
        have hdv : E.T.d_vec gI i ≤ dVecMax :=
          le_trans (Finset.le_sup (f := fun j => E.T.d_vec gI j) (Finset.mem_univ i))
            (Finset.le_sup (f := fun g => Finset.univ.sup fun j => E.T.d_vec g j)
              (List.mem_toFinset.mpr hgI))
        have h1 : E.T.d_vec gI i ≤ dK * (dVecMax + 1) :=
          (hdv.trans (Nat.le_succ _)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
        have h2 : depCap * E.T.d_vec gI i ≤ dK * (dVecMax + 1) * M := by
          calc depCap * E.T.d_vec gI i ≤ (dK * A1) * (dVecMax + 1) :=
                Nat.mul_le_mul hdep (by omega)
            _ = dK * (dVecMax + 1) * A1 := by ring
            _ ≤ dK * (dVecMax + 1) * M := Nat.mul_le_mul_left _ hA1_M
        exact ⟨hfit0 (by omega),
          lt_of_lt_of_le (hfit (c := dK * (dVecMax + 1)) (by omega) h2) hhalf⟩
      ib2_lt := hib
      ibPow_lt :=
        lt_of_le_of_lt (wa_le_sq (depCap * 2 ^ E.P.W.ib)) (lt_of_lt_of_le hibSq hhalf)
      ibSq_lt := hibSq
      pwb_lt := hpwb }
  refine ⟨hArith, ?_, ?_, ?_, ?_⟩
  · intro d hd
    dsimp only [S1Inst.cntWidth]
    have h1 : pickWidthBound pc d + 1 ≤ 2 ^ (w - 1) :=
      Nat.succ_le_of_lt (lt_of_le_of_lt (wa_pickWidthBound_mono pc hd) hpwb)
    have h2 : Nat.clog 2 (pickWidthBound pc d + 1) ≤ w - 1 :=
      (Nat.clog_le_iff_le_pow (by decide)).mpr h1
    change Nat.clog 2 (pickWidthBound pc d + 1) + 1 ≤ w
    omega
  · have htot : s1MaxTotalCap S E maxA w ≤ totK * M * W := by
      have hMW : M ≤ M * W := Nat.le_mul_of_pos_right _ hW
      have hA1_MW : A1 ≤ M * W := hA1_M.trans hMW
      have h1_MW : 1 ≤ M * W := hM.trans hMW
      have hgrid : ∀ s : ℕ, s ≤ E.P.W.sm + E.P.W.Sm →
          (depCap + 1) * (depCap * s + s + 1) + s ≤ (dK + 1) * (dK * ss + 2 * ss + 1) * M :=
        fun s hs => wa_grid_le hA1 hdep (hs.trans (Nat.le_succ _))
      have ht1 : 2 * nI * maxA ≤ 2 * nI * (M * W) :=
        Nat.mul_le_mul_left _ ((Nat.le_succ _).trans hA1_MW)
      have ht2 : 2 * nE * (depCap * (E.P.W.sm + E.P.W.Sm)) ≤ 2 * nE * (dK * ss) * (M * W) := by
        calc _ ≤ 2 * nE * (dK * ss * A1) := Nat.mul_le_mul_left _ hss_le
          _ = 2 * nE * (dK * ss) * A1 := by ring
          _ ≤ 2 * nE * (dK * ss) * (M * W) := Nat.mul_le_mul_left _ hA1_MW
      have ht3 : depCap * recSize ≤ dK * recSize * (M * W) := by
        calc _ ≤ dK * A1 * recSize := Nat.mul_le_mul_right _ hdep
          _ = dK * recSize * A1 := by ring
          _ ≤ dK * recSize * (M * W) := Nat.mul_le_mul_left _ hA1_MW
      have ht4 : depCap * w * (CS + 2) ≤ dK * (CS + 2) * (M * W) := by
        calc depCap * w * (CS + 2) ≤ (dK * A1) * W * (CS + 2) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul hdep (Nat.le_succ w))
          _ = dK * (CS + 2) * (A1 * W) := by ring
          _ ≤ dK * (CS + 2) * (M * W) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right W hA1_M)
      have ht5 : ((depCap + 1) * (depCap * E.P.W.sm + E.P.W.sm + 1) + E.P.W.sm) *
          (E.P.W.bs + 3) ≤ (dK + 1) * (dK * ss + 2 * ss + 1) * (E.P.W.bs + 3) * (M * W) := by
        calc _ ≤ (dK + 1) * (dK * ss + 2 * ss + 1) * M * (E.P.W.bs + 3) :=
              Nat.mul_le_mul_right _ (hgrid E.P.W.sm (Nat.le_add_right _ _))
          _ = (dK + 1) * (dK * ss + 2 * ss + 1) * (E.P.W.bs + 3) * M := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hMW
      have ht6 : 2 * nE * (((depCap + 1) * (depCap * E.P.W.Sm + E.P.W.Sm + 1) + E.P.W.Sm) *
          (E.P.W.bS + 3)) ≤
          2 * nE * ((dK + 1) * (dK * ss + 2 * ss + 1) * (E.P.W.bS + 3)) * (M * W) := by
        calc _ ≤ 2 * nE * ((dK + 1) * (dK * ss + 2 * ss + 1) * M * (E.P.W.bS + 3)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
                (hgrid E.P.W.Sm (Nat.le_add_left _ _)))
          _ = 2 * nE * ((dK + 1) * (dK * ss + 2 * ss + 1) * (E.P.W.bS + 3)) * M := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hMW
      have ht7 : 2 * nI * ((depCap + 1) * E.P.W.dm) ≤ 2 * nI * ((dK + 1) * E.P.W.dm) * (M * W) := by
        calc _ ≤ 2 * nI * ((dK + 1) * A1 * E.P.W.dm) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hdep1)
          _ = 2 * nI * ((dK + 1) * E.P.W.dm) * A1 := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hA1_MW
      have ht8 : depCap * E.P.W.Sm ≤ dK * ss * (M * W) :=
        (Nat.mul_le_mul_left depCap (Nat.le_add_left _ _)).trans
          (hss_le.trans (Nat.mul_le_mul_left _ hA1_MW))
      have ht9 : 64 ≤ 64 * (M * W) := Nat.le_mul_of_pos_right _ h1_MW
      dsimp only [s1MaxTotalCap]
      have hrhs : totK * M * W =
          2 * nI * (M * W) + 2 * nE * (dK * ss) * (M * W) + dK * recSize * (M * W) +
          dK * (CS + 2) * (M * W) +
          (dK + 1) * (dK * ss + 2 * ss + 1) * (E.P.W.bs + 3) * (M * W) +
          2 * nE * ((dK + 1) * (dK * ss + 2 * ss + 1) * (E.P.W.bS + 3)) * (M * W) +
          2 * nI * ((dK + 1) * E.P.W.dm) * (M * W) + dK * ss * (M * W) + 64 * (M * W) := by
        dsimp only [totK]; ring
      rw [hrhs]
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          ht1 ht2) ht3) ht4) ht5) ht6) ht7) ht8) ht9
    exact lt_of_le_of_lt htot (lt_of_le_of_lt
      (Nat.mul_le_mul_right W (Nat.mul_le_mul_right M (by omega))) hcap)
  · exact lt_of_lt_of_le (hfit0 (by omega)) hhalf
  · have hsm : E.P.W.arity nE nI + nV + nE + nI + (gIList N E.T.KI).length +
        2 * E.P.W.bs + 2 * E.P.W.bS + E.P.W.sm + E.P.W.Sm +
        4 * (CS + 2) + nE * E.P.W.ib + w + 64 ≤ smallK * M * W := by
      have h2 : smallK * W ≤ smallK * M * W := by
        calc smallK * W = smallK * 1 * W := by ring
          _ ≤ smallK * M * W := Nat.mul_le_mul_right W (Nat.mul_le_mul_left _ hM)
      refine le_trans ?_ h2
      have hsw : smallK * W = smallK * w + smallK := by dsimp only [W]; ring
      have hsk1 : 1 ≤ smallK := by dsimp only [smallK]; omega
      have hwl : w ≤ smallK * w := Nat.le_mul_of_pos_left w hsk1
      rw [hsw]
      dsimp only [smallK] at hwl ⊢
      omega
    exact lt_of_le_of_lt hsm (lt_of_le_of_lt
      (Nat.mul_le_mul_right W (Nat.mul_le_mul_right M (by omega))) hcap)

end WiringAuxS1Emit

section WiringAuxTermBounds

/-! ### 6. Terminal `symTotalLen`, `symWorkCells`, `termEmitProgArgs`, and `∑ numIn` bounds -/

lemma wiring_symOpLen_le (l : ℕ) (op : SymOp) {maxArgs : ℕ} (h : op.argsLen ≤ maxArgs) :
    symOpLen l op ≤ (4 + 2 * maxArgs) * (l + 1) := by
  cases op with
  | repeatBlock _ _ _ args =>
    dsimp only [SymOp.argsLen] at h
    dsimp only [symOpLen]
    nlinarith
  | s1Repeat _ _ _ _ args =>
    dsimp only [SymOp.argsLen] at h
    dsimp only [symOpLen]
    nlinarith

lemma wiring_symTotalLen_le (p : SymbolicTermProg) (k : ℕ) {lib : List TermCircuit}
    {maxArgs : ℕ} (hlib : p.lib = lib) (htrie : p.trie = [])
    (hargs : ∀ op ∈ p.ops, op.argsLen ≤ maxArgs) :
    let l := Nat.clog 2 (k + 2)
    let libG := (lib.map fun c => c.gates.length).sum
    symTotalLen p k ≤
      (48 * vSymTM * 8 + 2 * lib.length + 5 * libG + 10) * (l + 1) +
        2 * p.numIn + p.ops.length * ((4 + 2 * maxArgs) * (l + 1)) := by
  intro l libG
  have hops : (p.ops.map (symOpLen l)).sum ≤ p.ops.length * ((4 + 2 * maxArgs) * (l + 1)) := by
    have aux : ∀ os : List SymOp, (∀ op ∈ os, op.argsLen ≤ maxArgs) →
        (os.map (symOpLen l)).sum ≤ os.length * ((4 + 2 * maxArgs) * (l + 1)) := by
      intro os
      induction os with
      | nil => intro _; simp
      | cons o os ih =>
        intro ho
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        rw [Nat.add_mul os.length 1, Nat.one_mul]
        have h1 := wiring_symOpLen_le l o (ho o List.mem_cons_self)
        have h2 := ih fun x hx => ho x (List.mem_cons_of_mem _ hx)
        omega
    exact aux p.ops hargs
  dsimp only [symTotalLen, symHdrLen, symDataLen, totalLibGates]
  rw [hlib, htrie, List.length_nil, Nat.zero_mul]
  change (3 * l + 48 * vSymTM * (8 + l)) +
      ((l + 1) + l + (2 * p.numIn + 1) + (0 + 1) +
        (2 * lib.length + libG * (2 * l + 5) + 1) + ((p.ops.map (symOpLen l)).sum + 1)) ≤ _
  nlinarith

lemma wiring_maxLibWires_le (p : SymbolicTermProg) {W : ℕ}
    (h : ∀ c ∈ p.lib, c.numIn + c.gates.length ≤ W) : maxLibWires p ≤ W := by
  have aux : ∀ (cs : List TermCircuit) (acc : ℕ), acc ≤ W →
      (∀ c ∈ cs, c.numIn + c.gates.length ≤ W) →
      cs.foldl (fun a c => max a (c.numIn + c.gates.length)) acc ≤ W := by
    intro cs
    induction cs with
    | nil => intro acc ha _; exact ha
    | cons c cs ih =>
      intro acc ha hc
      exact ih _ (max_le ha (hc c List.mem_cons_self))
        (fun x hx => hc x (List.mem_cons_of_mem _ hx))
  exact aux p.lib 0 (Nat.zero_le W) h

lemma wiring_symWorkCells_le (p : SymbolicTermProg) (k : ℕ) {libW : ℕ}
    (hlibW : ∀ c ∈ p.lib, c.numIn + c.gates.length ≤ libW) :
    symWorkCells p k ≤
      14 * Nat.clog 2 (k + 2) + 2 * p.numIn + 2 * p.numHid + 2 * libW + 17 := by
  have hw := wiring_maxLibWires_le p hlibW
  dsimp only [symWorkCells]
  omega

lemma wiring_termEmitProgArgs_le (p : SymbolicTermProg) {maxArgs : ℕ}
    (hargs : ∀ op ∈ p.ops, op.argsLen ≤ maxArgs) :
    termEmitProgArgs p ≤ p.ops.length * maxArgs := by
  dsimp only [termEmitProgArgs]
  calc ∑ j : Fin p.ops.length, (symOpArgsList p.ops[j]).length
      ≤ ∑ _j : Fin p.ops.length, maxArgs := Finset.sum_le_sum fun j _ => by
        have h := hargs p.ops[j] (List.getElem_mem j.isLt)
        cases hop : p.ops[j] <;> simpa [symOpArgsList, SymOp.argsLen, hop] using h
    _ = p.ops.length * maxArgs := by simp

lemma wiring_termEmitLibGates_eq (lib : List TermCircuit) :
    termEmitLibGates lib = (lib.map fun c => c.gates.length).sum := by
  dsimp only [termEmitLibGates]
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem <;> simp

lemma wiring_sum_numIn_eq (cf : CanonCfg) (b : cf.G.Arc → ℕ)
    {F : (laneShape cf.G b).Factors} {lib : List TermCircuit}
    (C : CanonSymFactors (laneCanonSlots cf.G b) F lib) :
    ∑ i : Fin (cf.nX * 2 ^ cf.G.L), (C.p (canonPosEquiv cf i)).numIn =
      2 * ∑ f : cf.G.Arc, b f := by
  rw [Fintype.sum_equiv (canonPosEquiv cf) _ (fun pos => (C.p pos).numIn) (fun _ => rfl)]
  have h1 : ∀ pos : cf.G.Pos, (C.p pos).numIn =
      (∑ h : Fin cf.G.d, b (cf.G.outSlotEquiv pos h).1) +
      (∑ h : Fin cf.G.d, b (cf.G.inSlotEquiv pos h).1) := fun pos => by
    rw [C.numIn pos]; rfl
  simp_rw [h1, Finset.sum_add_distrib]
  have hout : (∑ pos : cf.G.Pos, ∑ h : Fin cf.G.d, b (cf.G.outSlotEquiv pos h).1) =
      ∑ f : cf.G.Arc, b f :=
    (Fintype.sum_sigma (fun p : Σ _ : cf.G.Pos, Fin cf.G.d =>
      b (cf.G.outSlotEquiv p.1 p.2).1)).symm.trans
      (Fintype.sum_equiv
        ((Equiv.sigmaCongrRight fun pos => cf.G.outSlotEquiv pos).trans
          (Equiv.sigmaFiberEquiv cf.G.arcSrc)) _ _ (fun _ => rfl))
  have hin : (∑ pos : cf.G.Pos, ∑ h : Fin cf.G.d, b (cf.G.inSlotEquiv pos h).1) =
      ∑ f : cf.G.Arc, b f :=
    (Fintype.sum_sigma (fun p : Σ _ : cf.G.Pos, Fin cf.G.d =>
      b (cf.G.inSlotEquiv p.1 p.2).1)).symm.trans
      (Fintype.sum_equiv
        ((Equiv.sigmaCongrRight fun pos => cf.G.inSlotEquiv pos).trans
          (Equiv.sigmaFiberEquiv cf.G.arcDst)) _ _ (fun _ => rfl))
  rw [hout, hin, two_mul]

lemma wiring_sum_symTotalLen_le (cf : CanonCfg) (b : cf.G.Arc → ℕ)
    {F : (laneShape cf.G b).Factors} {lib : List TermCircuit}
    (C : CanonSymFactors (laneCanonSlots cf.G b) F lib) (k maxArgs : ℕ)
    (hargs : ∀ pos, ∀ op ∈ (C.p pos).ops, op.argsLen ≤ maxArgs) :
    let l := Nat.clog 2 (k + 2)
    let libG := (lib.map fun c => c.gates.length).sum
    let hdrK := 48 * vSymTM * 8 + 2 * lib.length + 5 * libG + 10
    ∑ i : Fin (cf.nX * 2 ^ cf.G.L), symTotalLen (C.p (canonPosEquiv cf i)) k ≤
      (cf.nX * 2 ^ cf.G.L) * (hdrK * (l + 1)) +
        4 * (∑ f : cf.G.Arc, b f) +
        (∑ pos : cf.G.Pos, (C.p pos).ops.length) * ((4 + 2 * maxArgs) * (l + 1)) := by
  intro l libG hdrK
  calc ∑ i : Fin (cf.nX * 2 ^ cf.G.L), symTotalLen (C.p (canonPosEquiv cf i)) k
      ≤ ∑ i : Fin (cf.nX * 2 ^ cf.G.L),
          (hdrK * (l + 1) + 2 * (C.p (canonPosEquiv cf i)).numIn +
            (C.p (canonPosEquiv cf i)).ops.length * ((4 + 2 * maxArgs) * (l + 1))) :=
        Finset.sum_le_sum fun i _ =>
          wiring_symTotalLen_le _ k (C.lib_eq _) (C.trie_eq _) (hargs _)
    _ = (cf.nX * 2 ^ cf.G.L) * (hdrK * (l + 1)) +
          2 * (∑ i : Fin (cf.nX * 2 ^ cf.G.L), (C.p (canonPosEquiv cf i)).numIn) +
          (∑ i : Fin (cf.nX * 2 ^ cf.G.L), (C.p (canonPosEquiv cf i)).ops.length) *
            ((4 + 2 * maxArgs) * (l + 1)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = _ := by
        rw [wiring_sum_numIn_eq cf b C,
          Fintype.sum_equiv (canonPosEquiv cf) _ (fun pos => (C.p pos).ops.length) (fun _ => rfl)]
        ring

end WiringAuxTermBounds

section WiringAuxChoiceBridge

/-! ### 7. `decodeLEBits` / `decodeSubstChoice` / `substIterGood` bridge to `substIdxGood` -/

/-- Predicate asserting `wm` holds the `N`-bit choice tape `x` in `[base, base + N)`. -/
def WiringTapeMem {N : ℕ} (base : ℕ) (x : Fin N → Bool) (wm : ℕ → ℕ) : Prop :=
  ∀ i : Fin N, wm (base + i.val) = if x i then 1 else 0

lemma wiringTapeMem_init {N : ℕ} (base : ℕ) (x : Fin N → Bool) :
    WiringTapeMem base x (fun a => if h : base ≤ a ∧ a < base + N then
      if x ⟨a - base, by omega⟩ then 1 else 0 else 0) := by
  intro i
  have h : base ≤ base + i.val ∧ base + i.val < base + N := ⟨by omega, by omega⟩
  simp only [dif_pos h, Nat.add_sub_cancel_left]

lemma wiringTapeMem_frame {N : ℕ} {base : ℕ} {x : Fin N → Bool} {wm wm' : ℕ → ℕ}
    (ht : WiringTapeMem base x wm)
    (heq : ∀ a, base ≤ a → a < base + N → wm' a = wm a) :
    WiringTapeMem base x wm' := fun i =>
  (heq _ (Nat.le_add_right _ _) (Nat.add_lt_add_left i.isLt _)).trans (ht i)

lemma wiringTapeMem_lt_two {N : ℕ} {base : ℕ} {x : Fin N → Bool} {wm : ℕ → ℕ}
    (ht : WiringTapeMem base x wm) {a : ℕ} (hlo : base ≤ a) (hhi : a < base + N) :
    wm a < 2 := by
  have h := ht ⟨a - base, by omega⟩
  rw [show base + (a - base) = a by omega] at h
  rw [h]; split_ifs <;> decide

lemma wiring_decodeLEBits_eq_leBitsVal {N : ℕ} {base : ℕ} {x : Fin N → Bool} {wm : ℕ → ℕ}
    (ht : WiringTapeMem base x wm) {ptr len : ℕ} (hfit : ptr + len ≤ N) :
    decodeLEBits wm (base + ptr) len = leBitsVal (leBitsExtend x) ptr len := by
  dsimp only [decodeLEBits, leBitsVal]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : ptr + j.val < N := by omega
  have hm := ht ⟨ptr + j.val, hj⟩
  rw [show base + ptr + j.val = base + (ptr + j.val) by omega, hm, leBitsExtend_of_lt x hj]

lemma wiring_decodeSubstChoice_eq_leBitsTuple {N : ℕ} {base : ℕ} {x : Fin N → Bool}
    {wm : ℕ → ℕ} (ht : WiringTapeMem base x wm) {ptr bS bE nE numΓ : ℕ}
    (hfit : ptr + numΓ * (bS + nE * bE) ≤ N) (γ : Fin numΓ) :
    decodeSubstChoice wm (base + ptr) bS bE nE γ.val =
      leBitsTuple (leBitsExtend (leBitsSlice (leBitsExtend x) ptr (numΓ * (bS + nE * bE))))
        0 bS bE nE γ.val := by
  rw [← leBitsTuple_eq_slice (leBitsExtend x) ptr bS bE nE numΓ γ]
  set stride := bS + nE * bE
  have hγ : (γ.val + 1) * stride ≤ numΓ * stride := Nat.mul_le_mul_right _ γ.isLt
  rw [Nat.add_mul, Nat.one_mul] at hγ
  dsimp only [decodeSubstChoice, leBitsTuple]
  refine Prod.ext ?_ (funext fun e => ?_)
  · dsimp only
    rw [show base + ptr + γ.val * (bS + nE * bE) =
      base + (ptr + γ.val * (bS + nE * bE)) by omega]
    exact wiring_decodeLEBits_eq_leBitsVal ht (by dsimp only [stride] at hfit hγ; omega)
  · dsimp only
    have he : (e.val + 1) * bE ≤ nE * bE := Nat.mul_le_mul_right _ e.isLt
    rw [Nat.add_mul, Nat.one_mul] at he
    rw [show base + ptr + γ.val * (bS + nE * bE) + bS + e.val * bE =
      base + (ptr + γ.val * (bS + nE * bE) + bS + e.val * bE) by omega]
    exact wiring_decodeLEBits_eq_leBitsVal ht (by dsimp only [stride] at hfit hγ; omega)

lemma wiring_substIterGood_all_iff_substIdxGood {Nw : WireNetworkSpec} {H' : ℝ}
    (S_rn : ExactRatNormSpec Nw H') (E : ExplicitS1Realization Nw H' S_rn)
    {Γ : Type} {numΓ : ℕ} (cΓ : Fin numΓ ≃ Γ) (a : Γ → Nw.I → ℕ)
    {N base ptr bS bE : ℕ} {x : Fin N → Bool} {wm : ℕ → ℕ}
    (ht : WiringTapeMem base x wm) (hptr : ptr ≤ N) :
    let len := numΓ * (bS + Fintype.card Nw.E * bE)
    (∀ γ : Fin numΓ, substIterGood S_rn E cΓ a wm (base + ptr) (base + N) bS bE γ) ↔
      ptr + len ≤ N ∧
      substIdxGood E cΓ (eIdx Nw) a bS bE (leBitsSlice (leBitsExtend x) ptr len) := by
  intro len
  rw [substIterGood_all_iff S_rn E cΓ a wm (base + ptr) (base + N) bS bE (by omega)]
  constructor
  · rintro ⟨hfit, _, hadm⟩
    have hfit' : ptr + len ≤ N := by dsimp only [len]; omega
    refine ⟨hfit', fun γ => ?_⟩
    have hγ := hadm γ
    rw [wiring_decodeSubstChoice_eq_leBitsTuple ht hfit' γ] at hγ
    exact hγ
  · rintro ⟨hfit', hgood⟩
    refine ⟨by dsimp only [len] at hfit'; omega,
      fun k => wiringTapeMem_lt_two ht (by omega)
        (by have := k.isLt; dsimp only [len] at hfit'; omega),
      fun γ => ?_⟩
    dsimp only
    rw [wiring_decodeSubstChoice_eq_leBitsTuple ht hfit' γ]
    exact hgood γ

end WiringAuxChoiceBridge

end Superlinear.CompressionBridge
