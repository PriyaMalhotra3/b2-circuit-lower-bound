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

public import Superlinear.CompressionBridge.CompressionDiagFlat
public import Superlinear.CompressionBridge.CircuitToRAMDiag

/-!
# Pure Compression-to-Diag Bridge (`proof.md §§Diag 3–5`)

Reduces `CompressionDiagBridgeProp computationLangs` to an abstract contract `CompMemStmtSpec`
for the compiled `§4B` compression program (a concrete `ms : MemStmt` with the hypotheses of
`closedVal_pairedCircuitBaseNet_eq_one_add_memStmt` and the job-sum identity
`∑ good b, ∏ jobs = ClosedVal`), and provides the pure tools to discharge the job-sum identity:
* `sum_good_jobs_eq_sum_closedValue` / `sum_good_jobs_eq_closedValue_of_history`: a bijection
  from good choice bits to `(history, terminal labels)` turns the job sum into the exact `(18)`
  history sum (`CanonHistory.closedValue_eq_sum`);
* `jobs_all_qLang_iff_prod` and `qLang_canonSymJob`: tight `Q_k` jobs of compiled
  `CanonSymFactors` evaluate the terminal factors.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

section DiagBridgePure

/-! #### `ZMod 2` helpers -/

lemma zmod2_ite_eq_one_self (x : ZMod 2) : (if x = 1 then (1 : ZMod 2) else 0) = x := by
  revert x
  decide

lemma zmod2_eq_zero_of_ne_one (x : ZMod 2) (hx : x ≠ 1) : x = 0 := by
  revert x
  decide

lemma zmod2_ne_one_add_self (z : ZMod 2) : z ≠ 1 + z := by
  revert z
  decide

lemma zmod2_prod_eq_one_iff {ι : Type*} [Fintype ι] (f : ι → ZMod 2) :
    ∏ i, f i = 1 ↔ ∀ i, f i = 1 := by
  constructor
  · intro h i
    by_contra hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (zmod2_eq_zero_of_ne_one _ hi)] at h
    exact absurd h (by decide)
  · intro h
    exact Finset.prod_eq_one fun i _ => h i

/-! #### Job sums over good choice bits -/

/-- A bijection from good choice bits to `(terminal index, terminal labels)` turns the job sum
into the sum of terminal closed values. -/
theorem sum_good_jobs_eq_sum_closedValue {N : ℕ} (good : (Fin N → Bool) → Prop)
    [DecidablePred good] (jobsOk : (Fin N → Bool) → Bool)
    {H : Type} [Fintype H] (G : H → LaneBaseGraph) (bt : (h : H) → (G h).Arc → ℕ)
    (Ft : (h : H) → LaneFactors (G h) (bt h))
    (decode : {x // good x} ≃ Σ h : H, ((f : (G h).Arc) → Fin (bt h f) → ZMod 2))
    (hjobs : ∀ x (hx : good x), jobsOk x = true ↔
      (∏ w : (G (decode ⟨x, hx⟩).1).Pos, Ft (decode ⟨x, hx⟩).1 w
        (fun e => (decode ⟨x, hx⟩).2 ((G (decode ⟨x, hx⟩).1).outArc w e))
        (fun e => (decode ⟨x, hx⟩).2 ((G (decode ⟨x, hx⟩).1).inArc w e))) = 1) :
    (∑ x : Fin N → Bool, if good x then (if jobsOk x then (1 : ZMod 2) else 0) else 0) =
      ∑ h : H, (⟨bt h, Ft h⟩ : LaneState (G h)).closedValue := by
  let val : (Σ h : H, ((f : (G h).Arc) → Fin (bt h f) → ZMod 2)) → ZMod 2 := fun y =>
    ∏ w : (G y.1).Pos, Ft y.1 w (fun e => y.2 ((G y.1).outArc w e))
      (fun e => y.2 ((G y.1).inArc w e))
  have h1 : (∑ x : Fin N → Bool,
      if good x then (if jobsOk x then (1 : ZMod 2) else 0) else 0) =
      ∑ x : {x // good x}, (if jobsOk x.1 then (1 : ZMod 2) else 0) := by
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (fun x => by simp) _
  have h2 : (∑ x : {x // good x}, (if jobsOk x.1 then (1 : ZMod 2) else 0)) =
      ∑ y : (Σ h : H, ((f : (G h).Arc) → Fin (bt h f) → ZMod 2)), val y := by
    refine Fintype.sum_equiv decode _ _ fun x => ?_
    have hx := hjobs x.1 x.2
    by_cases hj : jobsOk x.1 = true
    · rw [if_pos hj]
      exact (hx.mp hj).symm
    · rw [if_neg hj]
      have hne : val (decode x) ≠ 1 := fun h => hj (hx.mpr h)
      exact (zmod2_eq_zero_of_ne_one _ hne).symm
  rw [h1, h2, Fintype.sum_sigma]
  rfl

/-- Job sum over good choice bits equals the initial closed value, via a bijection onto
`(CanonHistory, terminal labels)` and exact `(18)` along `CanonHistory`. -/
theorem sum_good_jobs_eq_closedValue_of_history {Shp : ℕ → CanonCfg → Prop}
    (τ : (k : ℕ) → CanonWidthStep (Shp k) (Shp (k + 1))) {n k : ℕ} {cf : CanonCfg}
    {hcf : Shp k cf} {b : cf.G.Arc → ℕ} (F : LaneFactors cf.G b)
    {N : ℕ} (good : (Fin N → Bool) → Prop) [DecidablePred good]
    (jobsOk : (Fin N → Bool) → Bool)
    (decode : {x // good x} ≃ Σ h : CanonHistory τ n k cf hcf b,
      ((f : (h.terminal τ).1.G.Arc) → Fin ((h.terminal τ).2 f) → ZMod 2))
    (hjobs : ∀ x (hx : good x), jobsOk x = true ↔
      (∏ w : ((decode ⟨x, hx⟩).1.terminal τ).1.G.Pos,
        laneOfFG (((decode ⟨x, hx⟩).1.local τ).apply (laneToFG F)) w
          (fun e => (decode ⟨x, hx⟩).2 (((decode ⟨x, hx⟩).1.terminal τ).1.G.outArc w e))
          (fun e => (decode ⟨x, hx⟩).2 (((decode ⟨x, hx⟩).1.terminal τ).1.G.inArc w e))) =
        1) :
    (∑ x : Fin N → Bool, if good x then (if jobsOk x then (1 : ZMod 2) else 0) else 0) =
      (⟨b, F⟩ : LaneState cf.G).closedValue := by
  have h1 : (∑ x : Fin N → Bool,
      if good x then (if jobsOk x then (1 : ZMod 2) else 0) else 0) =
      ∑ h : CanonHistory τ n k cf hcf b,
        (⟨(h.terminal τ).2, laneOfFG ((h.local τ).apply (laneToFG F))⟩ :
          LaneState (h.terminal τ).1.G).closedValue :=
    sum_good_jobs_eq_sum_closedValue good jobsOk
      (fun h : CanonHistory τ n k cf hcf b => (h.terminal τ).1.G)
      (fun h : CanonHistory τ n k cf hcf b => (h.terminal τ).2)
      (fun h : CanonHistory τ n k cf hcf b => laneOfFG ((h.local τ).apply (laneToFG F)))
      decode hjobs
  exact h1.trans (CanonHistory.closedValue_eq_sum τ (n := n) (k := k) (hcf := hcf) F).symm

/-- A list of one job per terminal position passes `Q_k` iff the product of the terminal values
is `1`. -/
lemma jobs_all_qLang_iff_prod {k n : ℕ} {W : Type} [Fintype W] (eW : Fin n ≃ W)
    (job : W → List Bool) (val : W → ZMod 2)
    (hjob : ∀ w, qLang k (padJobToK k (job w)) = decide (val w = 1)) :
    ((List.finRange n).map (fun i => job (eW i))).all
        (fun jb => qLang k (padJobToK k jb)) = true ↔ ∏ w, val w = 1 := by
  rw [List.all_map, List.all_eq_true, zmod2_prod_eq_one_iff]
  constructor
  · intro h w
    have hw := h (eW.symm w) (List.mem_finRange _)
    simp only [Function.comp_apply, Equiv.apply_symm_apply, hjob, decide_eq_true_eq] at hw
    exact hw
  · intro h i _
    simp only [Function.comp_apply, hjob, decide_eq_true_eq]
    exact h (eW i)

/-- The tight `Q_k` job of a compiled `CanonSymFactors` program at labels `(x, y)` evaluates
the factor `F w x y`. -/
theorem qLang_canonSymJob {sh : FGShape} {S : CanonSlots sh} {F : sh.Factors}
    {lib : List TermCircuit} (C : CanonSymFactors S F lib) (k : ℕ) (w : sh.Pos)
    (x : sh.OutLab w) (y : sh.InLab w) (opsArg0 : Fin (C.p w).ops.length → ℕ)
    (hlen : symTotalLen (C.p w) k ≤ k) (hwork : symWorkCells (C.p w) k ≤ k)
    (hcount : (C.p w).maxCount ≤ k) :
    qLang k (padJobToK k (memSymProgBitsTight (Nat.clog 2 (k + 2)) vSymTM (C.p w).numHid
      (symTableBits k)
      (memSymData (Nat.clog 2 (k + 2)) (C.p w).numHid (C.p w).numIn
        (S.enc w (x, y) ∘ Fin.cast (C.numIn w)) (C.p w).trie.length (symNodesOf (C.p w))
        (C.p w).lib.length (symLibNG (C.p w)) (symLibGates (C.p w)) (C.p w).ops.length
        (symOpsOf (C.p w) opsArg0) (symOpArgsOf (C.p w) opsArg0)))) =
      decide (F w x y = 1) := by
  rw [← C.parity w x y]
  exact qLang_padJobToK_memSymProgBitsTight k (C.p w) _ opsArg0 (C.wf w) hlen hwork hcount

/-! #### Contract for the compiled `§4B` program and the final reduction -/

/-- Data and obligations of the compiled `§4B` compression program at input length `M` for a
circuit `C`: the hypotheses of `closedVal_pairedCircuitBaseNet_eq_one_add_memStmt` (except
`hCe`) together with the job-sum identity against the paired initial lane state. -/
structure CompMemStmtData (M : ℕ) (C : ModelTransfer.B2Circuit (M / 2)) where
  w : ℕ
  eBeta : ℕ
  eHigh : ℕ
  eu : ℕ
  A : ℕ
  L : ℕ
  N : ℕ
  base : ℕ
  rIdx : Fin 16
  rBound : Fin 16
  rAddr : Fin 16
  rVal : Fin 16
  rOne : Fin 16
  ms : MemStmt
  Dc : Fin (2 ^ (eBeta + eHigh) * A) → ℕ
  good : (Fin N → Bool) → Bool
  jobsOf : (Fin N → Bool) → List (List Bool)
  hn : 64 ≤ M / 2
  hw : w = 64 * Nat.clog 2 (M / 2 + 2)
  h4w : 4 * w ≤ M / 2
  hR_pow : isPow2Bool (2 ^ (eBeta + eHigh)) = true
  hA_pow : isPow2Bool A = true
  hu_pow : isPow2Bool (2 ^ eu) = true
  hRn : 2 ^ (eBeta + eHigh) ≤ M / 2
  hAn : A ≤ M / 2
  hun : 2 ^ eu ≤ M / 2
  hu16 : 16 ≤ 2 ^ eu
  hAu : A ≤ 2 ^ eu / 16
  hL_pos : 1 ≤ L
  hRu : 2 ^ (eBeta + eHigh) * 2 ^ eu = 2 ^ L
  hL_eq : L = Nat.clog 2 (2 ^ (eBeta + eHigh)) + Nat.clog 2 (2 ^ eu)
  hfit : (4 + A) * w +
    4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ M / 2
  hDc : ∀ a : Fin (2 ^ (eBeta + eHigh) * A), Dc a < 2 ^ w
  h1 : rIdx ≠ rZeroReg ∧ rIdx ≠ rTmpReg
  h2 : rBound ≠ rZeroReg ∧ rBound ≠ rTmpReg
  h3 : rOne ≠ rZeroReg ∧ rOne ≠ rTmpReg
  h4 : rAddr ≠ rZeroReg ∧ rAddr ≠ rTmpReg
  h5 : rVal ≠ rZeroReg ∧ rVal ≠ rTmpReg
  hrVal0 : rVal ≠ 0
  hd12 : rIdx ≠ rBound
  hd13 : rIdx ≠ rOne
  hd14 : rIdx ≠ rAddr
  hd15 : rIdx ≠ rVal
  hd23 : rBound ≠ rOne
  hd24 : rBound ≠ rAddr
  hd25 : rBound ≠ rVal
  hd34 : rOne ≠ rAddr
  hd35 : rOne ≠ rVal
  hd45 : rAddr ≠ rVal
  hms_lt : ms.AllSlotsLt (2 ^ w)
  hw2 : 2 ≤ w
  hN : N < 2 ^ w
  hBase : base + N < 2 ^ w
  hsteps : 48 + 42 * N ≤ ramSeqNumSteps (2 ^ (eBeta + eHigh)) A (2 ^ eu)
  hprog : ProgramLoaded (2 ^ (eBeta + eHigh)) A 0
    (fun a => if h : a < 2 ^ (eBeta + eHigh) * A then Dc ⟨a, h⟩ else 0)
    (compileRStmt 0 (diagProgWrapper (.seq (rCollectChoices N base rIdx rBound rAddr rVal rOne)
      (.seq (compileMemStmt w ms) rAccept))))
  hw_pc : 5 * (diagProgWrapper (.seq (rCollectChoices N base rIdx rBound rAddr rVal rOne)
    (.seq (compileMemStmt w ms) rAccept))).instrCount < 2 ^ w
  hGood : ∀ b, good b = true →
    ∃ wm' om' rem',
      evalMemStmt w (2 ^ (eBeta + eHigh)) A (2 ^ eu)
        (fun a => if h : a < 2 ^ (eBeta + eHigh) * A then Dc ⟨a, h⟩ else 0) ms
        (fun a => if h : base ≤ a ∧ a < base + N then
          if b ⟨a - base, by omega⟩ then 1 else 0 else 0)
        (fun _ => 0) (ramSeqNumSteps (2 ^ (eBeta + eHigh)) A (2 ^ eu) - (48 + 42 * N)) =
        some (wm', om', rem') ∧
      6 ≤ rem' ∧
      (∀ jb ∈ jobsOf b, jb.length ≤ natRoot200 M ∧ jb.length < 2 ^ w ∧
        1 + w + jb.length ≤ (2 ^ eu / 16) / 2) ∧
      ((jobsOf b |>.map (fun jb => 1 + w + jb.length)).sum + (2 ^ eu / 16) / 2 <
          2 ^ (eBeta + eHigh) * (2 ^ eu / 16 - (2 ^ eu / 16) / 2) ∨ jobsOf b = []) ∧
      (∀ i : Fin (2 ^ (eBeta + eHigh)), ∀ j < 2 ^ eu / 16,
        om' (i.val + 2 ^ (eBeta + eHigh) * j) =
          if (packJobs w (2 ^ eu / 16) (jobsOf b)).2.2 i.val j then 1 else 0)
  hBad : ∀ b, ¬ good b = true → ∀ (m : SeqMachine) (r : ℕ),
    m.padded = false → m.halted = none → m.regs rZeroReg = 0 →
    m.pc = 10 + 5 * (rCollectChoices N base rIdx rBound rAddr rVal rOne).instrCount →
    m.workMem = (fun a => if h : base ≤ a ∧ a < base + N then
      if b ⟨a - base, by omega⟩ then 1 else 0 else 0) →
    m.outMem = (fun _ => 0) →
    evalRStmt w (2 ^ (eBeta + eHigh)) A (2 ^ eu)
      (fun a => if h : a < 2 ^ (eBeta + eHigh) * A then Dc ⟨a, h⟩ else 0)
      (fun _ => false) (compileMemStmt w ms) m r
      (ramSeqNumSteps (2 ^ (eBeta + eHigh)) A (2 ^ eu) - (48 + 42 * N)) = none
  hJobs : (∑ b : Fin N → Bool, if good b = true then
      (if (jobsOf b).all (fun jb => qLang (natRoot200 M) (padJobToK (natRoot200 M) jb))
        then (1 : ZMod 2) else 0) else 0) =
    (⟨pairedInitWidths eBeta eHigh eu w A L hL_pos hfit C,
      pairedInitFactors M w eBeta eHigh eu A L hL_pos hRu hfit C Dc⟩ :
      LaneState (pairedLaneBaseGraph eBeta eHigh eu w A L hL_pos hfit C)).closedValue

/-- A compiled program for a circuit computing `diagH M` yields `Z = 1 + Z` in `F₂`. -/
theorem false_of_compMemStmtData {M : ℕ} {C : ModelTransfer.B2Circuit (M / 2)}
    (D : CompMemStmtData M C) (hCe : ∀ x : Fin (M / 2) → Bool, C.eval x = diagH M x) :
    False := by
  have hw0 : 0 < D.w := by have := D.hw2; omega
  have hram := closedVal_pairedCircuitBaseNet_eq_one_add_memStmt M D.w D.eBeta D.eHigh D.eu
    D.A D.L D.N D.base D.rIdx D.rBound D.rAddr D.rVal D.rOne D.ms C D.Dc D.hn D.hw D.h4w
    D.hR_pow D.hA_pow D.hu_pow D.hRn D.hAn D.hun D.hu16 D.hAu D.hL_pos D.hRu D.hL_eq D.hfit
    D.hDc D.h1 D.h2 D.h3 D.h4 D.h5 D.hrVal0 D.hd12 D.hd13 D.hd14 D.hd15 D.hd23 D.hd24 D.hd25
    D.hd34 D.hd35 D.hd45 D.hms_lt D.hw2 D.hN D.hBase D.hsteps (fun b => D.good b = true)
    D.jobsOf D.hprog D.hw_pc D.hGood D.hBad hCe
  have hbun := bundledCircuit_closedVal_eq_Zeval M D.w D.eBeta D.eHigh D.eu D.A D.L hw0 D.hL_pos
    D.hRu D.h4w D.hfit C D.Dc
  have hinit := pairedInitClosedVal_eq_Zeval M D.w D.eBeta D.eHigh D.eu D.A D.L hw0 D.hL_pos
    D.hRu D.h4w D.hfit C D.Dc
  dsimp only at hram hbun
  rw [hbun, D.hJobs, hinit] at hram
  exact zmod2_ne_one_add_self _ hram

/-- Asymptotic contract for the compiled `§4B` compression program: for every
`ComparisonFamily` some `ν > 0` and `M₀` yield `CompMemStmtData M C` for every small circuit
`C` computing `diagH M`. -/
def CompMemStmtSpec : Prop :=
  ComparisonFamily → ∃ ν : ℝ, 0 < ν ∧ ∃ M₀ : ℕ, ∀ M ≥ M₀,
    ∀ C : ModelTransfer.B2Circuit (M / 2),
      C.numGates ≤ Nat.floor (((M / 2 : ℕ) : ℝ) ^ ((1 : ℝ) + ν)) →
      (∀ x : Fin (M / 2) → Bool, C.eval x = diagH M x) → Nonempty (CompMemStmtData M C)

/-- Final pure reduction: the compiled-program contract implies the compression/diagonalization
bridge for the concrete languages. -/
theorem compressionDiagBridgeProp_of_memStmtSpec (hS : CompMemStmtSpec) :
    CompressionDiagBridgeProp computationLangs := by
  intro cf
  obtain ⟨ν, hν, M₀, hM⟩ := hS cf
  refine ⟨ν, hν, M₀, fun M hM₀ hle => ?_⟩
  obtain ⟨C, hCs, hCe⟩ := hle
  obtain ⟨D⟩ := hM M hM₀ C hCs hCe
  exact false_of_compMemStmtData D hCe

end DiagBridgePure

end Superlinear.CompressionBridge
