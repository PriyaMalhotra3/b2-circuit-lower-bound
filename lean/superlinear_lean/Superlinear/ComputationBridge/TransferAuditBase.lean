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

public import Superlinear.ComputationBridge.TransferSetup
public import Superlinear.ComputationBridge.TransferCert

/-!
# Shared interfaces for the `MiniVM` implementation of `tvAudit`

* Verbatim local copies of the `T5ScheduleSubroutines` callee contracts
  (`UnpackFieldQueryPre/Post`, `EvalT2PatAddrPre/Post`, `T5OpMemOk`, `T5OpsMemOk`,
  `T5StageQueriesPre/Post`, `EvalT5StageRulePre/Post` and their cost functions), so that the
  final assembly discharges them by `rfl` from `T5Specs`.
* The stored-tables layout `StoredTblsMemOk` and the callee bundle `TVAuditSpecs` (the stage
  certificate is `TransferCert.tvCertCode` with `TvCertPre`/`TvCertPost`).
* Semantic helpers `tvPatRes`, `tvEntryRes` and the contracts of the four audit subroutines
  (`TVPat*`, `TVEntry*`, `TVStage*`, `TVAudit*`).

Conventions: `p := tvParams cfg.M`, `x := tvDataX cfg dataBits`, `w := tvWitList cfg witBits`.
-/

@[expose] public section

namespace Superlinear.ComputationBridge.TransferAudit

open Superlinear Superlinear.ComputationBridge Superlinear.ComputationBridge.MiniCEK
open Superlinear.ComputationBridge.MiniLib CoreSubroutines FieldSubroutines
open CircuitAndRAMSubroutines CheckBStarSubroutines CheckT3Subroutines
open Superlinear.ComputationBridge.TransferSpec Superlinear.ComputationBridge.TransferSetup
open Superlinear.ComputationBridge.TransferCert

section Witness

theorem tvx_eq_tvDataX (cfg : MiniCfg) (dataBits : ℕ → Bool) :
    tvx cfg dataBits = tvDataX cfg dataBits := rfl

end Witness

/-! ## Verbatim callee contracts from `T5ScheduleSubroutines` -/

section T5Contracts

def qGateMask (t0 t1 t2 t3 : Bool) : ℕ :=
  (if t0 then 1 else 0) + (if t1 then 2 else 0) +
    (if t2 then 4 else 0) + (if t3 then 8 else 0)

def ufqInnerStepMem : ℕ := 120
def ufqInnerStepTime : ℕ := 54
def ufqOuterStepMem (m : ℕ) : ℕ := 140 + (m + 1) * ufqInnerStepMem
def ufqOuterStepTime (m : ℕ) : ℕ := 60 + (m + 1) * 65
def ufqBodyMem (m b : ℕ) : ℕ := b + 1 + 100 + (b + 2) * ufqOuterStepMem m
def ufqBodyTime (m b : ℕ) : ℕ := 40 + (b + 2) * (ufqOuterStepTime m + 20) + 20
def ufqMem (m b : ℕ) : ℕ := 7 + 4 + 14 * 3 + ufqBodyMem m b
def ufqTime (m b : ℕ) : ℕ := 2 + 6 * 3 + ufqBodyTime m b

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

def et2InnerStepMem : ℕ := 132
def et2InnerStepTime : ℕ := 61
def et2StepMem (logQ : ℕ) : ℕ := 4400 + evalDeg30Mem logQ
def et2StepTime (logQ : ℕ) : ℕ := 2500 + evalDeg30Time logQ
def et2BodyMem (a logQ : ℕ) : ℕ := a + 120 + (a + 1) * et2StepMem logQ
def et2BodyTime (a logQ : ℕ) : ℕ := 40 + (a + 1) * (et2StepTime logQ + 20) + 20
def et2Mem (a logQ : ℕ) : ℕ := 15 + 4 + 14 * 8 + et2BodyMem a logQ
def et2Time (a logQ : ℕ) : ℕ := 2 + 6 * 8 + et2BodyTime a logQ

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

def T5OpsMemOk (cfg : MiniCfg) (mem : List ℕ) (opsPtr : ℕ) (ops : List T5StageOp) : Prop :=
  4 * ops.length < 2 ^ cfg.W ∧ opsPtr + 4 * ops.length < 2 ^ cfg.W ∧
  ∀ j (hj : j < ops.length), T5OpMemOk cfg mem (opsPtr + 4 * j) ops[j]

def tsqStepMem : ℕ := 700
def tsqStepTime : ℕ := 350
def tsqBodyMem (b : ℕ) : ℕ := 2 + 2 * b + 350 + (b + 1) * tsqStepMem
def tsqBodyTime (b : ℕ) : ℕ := 260 + (b + 1) * (tsqStepTime + 20) + 30
def tsqMem (b : ℕ) : ℕ := 14 + 4 + 14 * 3 + tsqBodyMem b
def tsqTime (b : ℕ) : ℕ := 2 + 6 * 3 + tsqBodyTime b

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

def etsrBodyMem (m : ℕ) : ℕ := 2300 * m + 3600
def etsrBodyTime (m : ℕ) : ℕ := 1250 * m + 2400
def etsrMem (m : ℕ) : ℕ := 15 + 4 + 14 * 7 + etsrBodyMem m
def etsrTime (m : ℕ) : ℕ := 2 + 6 * 7 + etsrBodyTime m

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

end T5Contracts

/-! ## Stored tables and certificate stride -/

section Tables

/-- Cursor stride of one `tvCert` call (`(tvCert ..).2` for `p = tvParams M`). -/
def tvCertStride (p : TVParams) : ℕ :=
  p.T + p.T * ((2 * p.b + 1) * p.m + 2 ^ p.m * 2 ^ p.m * (1 + p.D))

theorem tvCert_snd (M : ℕ) (prm : StageAuditParam (tvParams M).D (tvParams M).a (tvParams M).wT
      (tvParams M).wH (tvParams M).Q (tvParams M).T (tvParams M).b)
    (tbl : Array (Array Bool)) (wf : ℕ → Bool) (off : ℕ) (xPt : Fin (tvParams M).b → ℕ)
    (rep : ℕ) : (tvCert M (tvParams M) prm tbl wf off xPt rep).2 = tvCertStride (tvParams M) := by
  have ha : (tvParams M).a = ((tvParams M).b + 1) * (tvParams M).m := rfl
  unfold tvCert
  rw [dif_pos ha]
  rfl

/-- Pointer freshness of a stage table: `offPtr`, `lenPtr`, and every nonempty entry's pattern
buffer lie at or above `lo`. -/
def TblFresh (lo : ℕ) (mem : List ℕ) (offPtr lenPtr entries : ℕ)
    (tbl : Array (Array Bool)) : Prop :=
  lo ≤ offPtr ∧ lo ≤ lenPtr ∧
  ∀ e, e < entries → 0 < (tbl.getD e #[]).size → lo ≤ mem.getD (offPtr + e) 0

/-- Stored stage tables: stage `j`'s `(offPtr, lenPtr)` at `mem[tblsPtr + 2j]`,
`mem[tblsPtr + 2j + 1]`, each a `TblMemOk` table. -/
def StoredTblsMemOk (cfg : MiniCfg) (mem : List ℕ) (tblsPtr nStages entries : ℕ)
    (tbls : Array (Array (Array Bool))) : Prop :=
  tblsPtr + 2 * nStages < 2 ^ cfg.W ∧
  ∀ j, j < nStages →
    tblsPtr + 2 * j + 1 < mem.length ∧ tblsPtr + 2 * j ≠ cfg.M ∧ tblsPtr + 2 * j + 1 ≠ cfg.M ∧
    TblMemOk cfg mem (mem.getD (tblsPtr + 2 * j) 0) (mem.getD (tblsPtr + 2 * j + 1) 0) entries
      (tbls.getD j #[])

theorem storedTblsMemOk_frameFalse {cfg : MiniCfg} {s1 s2 : MiniState}
    {tblsPtr nStages entries : ℕ} {tbls : Array (Array (Array Bool))}
    (hfr : MemFrame cfg.M (fun _ => False) s1 s2)
    (hm : StoredTblsMemOk cfg s1.mem tblsPtr nStages entries tbls) :
    StoredTblsMemOk cfg s2.mem tblsPtr nStages entries tbls := by
  refine ⟨hm.1, fun j hj => ?_⟩
  obtain ⟨hlt, hne0, hne1, htbl⟩ := hm.2 j hj
  have h0 : s2.mem.getD (tblsPtr + 2 * j) 0 = s1.mem.getD (tblsPtr + 2 * j) 0 := by
    rw [List.getD_eq_getElem?_getD, hfr.2 _ (by omega) (fun h => h) hne0,
      ← List.getD_eq_getElem?_getD]
  have h1 : s2.mem.getD (tblsPtr + 2 * j + 1) 0 = s1.mem.getD (tblsPtr + 2 * j + 1) 0 := by
    rw [List.getD_eq_getElem?_getD, hfr.2 _ hlt (fun h => h) hne1,
      ← List.getD_eq_getElem?_getD]
  refine ⟨lt_of_lt_of_le hlt hfr.1, hne0, hne1, ?_⟩
  rw [h0, h1]
  exact tblMemOk_frameFalse hfr htbl

/-- Shape of stored tables required by `tvCertCode` (`TvCertHyps.hShape`). -/
def TVStoredShape (cfg : MiniCfg) (dataBits : ℕ → Bool) (nStages : ℕ)
    (tbls : Array (Array (Array Bool))) : Prop :=
  ∀ j, j < nStages → ∀ e, e < (tvParams cfg.M).tblEntries →
    (findCommonRows (tvParams cfg.M).irredQ (tvParams cfg.M).logQ (tvParams cfg.M).a e
      (tvTargetPoly cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) j)).length ≤ 30 ∨
    ((tbls.getD j #[]).getD e #[]).size = 0

end Tables

/-! ## Callee bundle -/

section Callees

/-- Codes and entry offsets of the non-core callees of the audit subroutines. -/
structure TVAuditLib where
  ufqSub : List MiniInstr
  ufqOff : ℕ
  et2Sub : List MiniInstr
  et2Off : ℕ
  tsqSub : List MiniInstr
  tsqOff : ℕ
  etsrSub : List MiniInstr
  etsrOff : ℕ
  certSub : List MiniInstr
  certOff : ℕ

/-- All callee contracts used by the audit subroutines. -/
structure TVAuditSpecs (lib : List MiniInstr) (L : TVAuditLib) (cfg : MiniCfg)
    (dataBits witBits : ℕ → Bool) : Prop where
  core : CoreSpecs lib coreOffs cfg dataBits witBits
  field : FieldSpecs lib coreOffs fieldOffs cfg dataBits witBits
  cmn : CmnSpecs lib fieldOffs cmnOffs cfg dataBits witBits
  ufq : MiniSubSpec L.ufqSub lib L.ufqOff cfg dataBits witBits
    (UnpackFieldQueryPre cfg) (UnpackFieldQueryPost cfg)
    (fun a => ufqMem (a.getD 0 0) (a.getD 1 0)) (fun a => ufqTime (a.getD 0 0) (a.getD 1 0))
  et2 : MiniSubSpec L.et2Sub lib L.et2Off cfg dataBits witBits
    (EvalT2PatAddrPre cfg) (EvalT2PatAddrPost cfg dataBits)
    (fun a => et2Mem (a.getD 1 0) (a.getD 4 0)) (fun a => et2Time (a.getD 1 0) (a.getD 4 0))
  tsq : MiniSubSpec L.tsqSub lib L.tsqOff cfg dataBits witBits
    (T5StageQueriesPre cfg) (T5StageQueriesPost cfg)
    (fun a => tsqMem (a.getD 0 0)) (fun a => tsqTime (a.getD 0 0))
  etsr : MiniSubSpec L.etsrSub lib L.etsrOff cfg dataBits witBits
    (EvalT5StageRulePre cfg) (EvalT5StageRulePost cfg)
    (fun a => etsrMem (a.getD 1 0)) (fun a => etsrTime (a.getD 1 0))
  cert : MiniSubSpec L.certSub lib L.certOff cfg dataBits witBits
    (TvCertPre cfg dataBits) (TvCertPost cfg dataBits witBits)
    (fun _ => tvCertMem cfg.M) (fun _ => tvCertTime cfg.M)

/-- Word-width hypothesis of the audit subroutines. -/
def TVAuditWidth (cfg : MiniCfg) : Prop := TVWidthOk cfg ∧ (cfg.M + 2) ^ 128 < 2 ^ cfg.W

end Callees

/-! ## Semantic helpers -/

section Semantics

/-- Schedule operator of stage `jj`. -/
def tvOp (p : TVParams) (jj : ℕ) : T5StageOp := (t5Schedule p.k).getD jj (T5StageOp.constBool false)

/-- Common rows of table entry `e` at stage `jj`. -/
def tvCmn (M : ℕ) (x : Fin M → Bool) (p : TVParams) (jj e : ℕ) : List (Fin p.a) :=
  findCommonRows p.irredQ p.logQ p.a e (tvTargetPoly M x p jj)

/-- Result `(ok, cur', bit)` of one pattern step started with `ok = true`. -/
def tvPatRes (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams) (jj : ℕ)
    (stored : Array (Array (Array Bool))) (e : ℕ) (cmn : List (Fin p.a)) (cur pat : ℕ) :
    Bool × ℕ × Bool :=
  let r := tvPatStep M x w p jj stored e cmn (true, cur, #[]) pat
  (r.1, r.2.1, r.2.2.getD 0 false)

/-- Cursor budget of one pattern step (two certificate strides plus the `TvCertHyps.hwOff`
slack `(M + 2) ^ 100 = D ^ 50`). -/
def tvPatCost (p : TVParams) : ℕ := 2 * (p.m + tvCertStride p) + p.D ^ 50 + 1

/-- Result `(ok, cur', entry)` of one table-entry step started with `ok = true`
(`entry = none` iff the entry is skipped because `|cmn| > 30`). -/
def tvEntryRes (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams) (jj : ℕ)
    (stored : Array (Array (Array Bool))) (e cur : ℕ) : Bool × ℕ × Option (Array Bool) :=
  let cmn := tvCmn M x p jj e
  if cmn.length > 30 then (false, cur, none)
  else
    let r := (List.range (2 ^ cmn.length)).foldl (tvPatStep M x w p jj stored e cmn)
      (true, cur, Array.mkEmpty (2 ^ cmn.length))
    (r.1, r.2.1, some r.2.2)

/-- Stage fold `(stageOk, cur', table)` of stage `j` with stored tables `stored`. -/
def tvStageRes (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams) (j : ℕ)
    (stored : Array (Array (Array Bool))) (cur : ℕ) : Bool × ℕ × Array (Array Bool) :=
  (List.range p.tblEntries).foldl (tvEntryStep M x w p j stored)
    (true, cur, Array.mkEmpty p.tblEntries)

end Semantics

/-! ## Contracts of the audit subroutines -/

section Contracts

/-- Common-rows buffer at `cmnPtr` holds `cmn` (`mem[cmnPtr] = |cmn| ≤ 30`). -/
def TVCmnMemOk (cfg : MiniCfg) (mem : List ℕ) (cmnPtr : ℕ) {a : ℕ} (cmn : List (Fin a)) :
    Prop :=
  cmn.length ≤ 30 ∧ cmnPtr + 32 < 2 ^ cfg.W ∧ cmnPtr < mem.length ∧ cmnPtr ≠ cfg.M ∧
  mem.getD cmnPtr 0 = cmn.length ∧
  ∀ j (hj : j < cmn.length), cmnPtr + 1 + j < mem.length ∧ cmnPtr + 1 + j ≠ cfg.M ∧
    mem.getD (cmnPtr + 1 + j) 0 = (cmn[j]'hj).val

/-- Pre of `tvPatStepCode` (args `[P, jj, tblsPtr, e, cmnPtr, pat, cur, opPtr]`). -/
def TVPatPre (cfg : MiniCfg) (dataBits : ℕ → Bool) (m0 args : List ℕ) : Prop :=
  ∃ P jj tblsPtr e cmnPtr pat cur opPtr, args = [P, jj, tblsPtr, e, cmnPtr, pat, cur, opPtr] ∧
    TVParamsMemOk cfg m0 P (tvParams cfg.M) ∧ tvValid cfg.M (tvParams cfg.M) ∧
    jj < (tvParams cfg.M).J ∧ e < (tvParams cfg.M).tblEntries ∧
    tvParamsValid cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) = true ∧
    (∃ stored, StoredTblsMemOk cfg m0 tblsPtr jj (tvParams cfg.M).tblEntries stored ∧
      TVStoredShape cfg dataBits jj stored) ∧
    TVCmnMemOk cfg m0 cmnPtr (tvCmn cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) jj e) ∧
    pat < 2 ^ (tvCmn cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) jj e).length ∧
    T5OpMemOk cfg m0 opPtr (tvOp (tvParams cfg.M) jj) ∧
    cur + tvPatCost (tvParams cfg.M) < 2 ^ cfg.W

/-- Post of `tvPatStepCode`: `res = [ok, cur', bit]` of `tvPatRes`. -/
def TVPatPost (cfg : MiniCfg) (dataBits witBits : ℕ → Bool) (m0 args _m' res : List ℕ) :
    Prop :=
  ∃ P jj tblsPtr e cmnPtr pat cur opPtr, args = [P, jj, tblsPtr, e, cmnPtr, pat, cur, opPtr] ∧
    ∀ stored, StoredTblsMemOk cfg m0 tblsPtr jj (tvParams cfg.M).tblEntries stored →
      TVStoredShape cfg dataBits jj stored →
      let r := tvPatRes cfg.M (tvDataX cfg dataBits) (tvWitList cfg witBits) (tvParams cfg.M) jj
        stored e
        (tvCmn cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) jj e) cur pat
      res = [if r.1 then 1 else 0, r.2.1, if r.2.2 then 1 else 0] ∧
      r.2.1 ≤ cur + tvPatCost (tvParams cfg.M)

/-- Pre of `tvEntryCode` (args `[P, jj, tblsPtr, e, cur, opPtr]`). -/
def TVEntryPre (cfg : MiniCfg) (dataBits : ℕ → Bool) (m0 args : List ℕ) : Prop :=
  ∃ P jj tblsPtr e cur opPtr, args = [P, jj, tblsPtr, e, cur, opPtr] ∧
    TVParamsMemOk cfg m0 P (tvParams cfg.M) ∧ tvValid cfg.M (tvParams cfg.M) ∧
    jj < (tvParams cfg.M).J ∧ e < (tvParams cfg.M).tblEntries ∧
    tvParamsValid cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) = true ∧
    (∃ stored, StoredTblsMemOk cfg m0 tblsPtr jj (tvParams cfg.M).tblEntries stored ∧
      TVStoredShape cfg dataBits jj stored) ∧
    T5OpMemOk cfg m0 opPtr (tvOp (tvParams cfg.M) jj) ∧
    cur + 2 ^ 30 * tvPatCost (tvParams cfg.M) < 2 ^ cfg.W

/-- Post of `tvEntryCode`: `res = [ok, cur', patPtr, patLen]` of `tvEntryRes`. -/
def TVEntryPost (cfg : MiniCfg) (dataBits witBits : ℕ → Bool) (m0 args m' res : List ℕ) :
    Prop :=
  ∃ P jj tblsPtr e cur opPtr, args = [P, jj, tblsPtr, e, cur, opPtr] ∧
    ∀ stored, StoredTblsMemOk cfg m0 tblsPtr jj (tvParams cfg.M).tblEntries stored →
      TVStoredShape cfg dataBits jj stored →
      let r := tvEntryRes cfg.M (tvDataX cfg dataBits) (tvWitList cfg witBits) (tvParams cfg.M) jj
        stored
        e cur
      ∃ patPtr patLen, res = [if r.1 then 1 else 0, r.2.1, patPtr, patLen] ∧
        r.2.1 ≤ cur + 2 ^ 30 * tvPatCost (tvParams cfg.M) ∧
        patPtr + patLen < 2 ^ cfg.W ∧
        (r.2.2 = none → patLen = 0) ∧
        (∀ arr, r.2.2 = some arr → m0.length ≤ patPtr ∧ patLen = arr.size ∧
          ∀ i, i < arr.size → patPtr + i < m'.length ∧ patPtr + i ≠ cfg.M ∧
            m'.getD (patPtr + i) 0 = if arr.getD i false then 1 else 0)

/-- Pre of `tvStageCode` (args `[P, j, tblsPtr, cur, opsPtr]`). -/
def TVStagePre (cfg : MiniCfg) (dataBits : ℕ → Bool) (m0 args : List ℕ) : Prop :=
  ∃ P j tblsPtr cur opsPtr, args = [P, j, tblsPtr, cur, opsPtr] ∧
    TVParamsMemOk cfg m0 P (tvParams cfg.M) ∧ tvValid cfg.M (tvParams cfg.M) ∧
    j < (tvParams cfg.M).J ∧
    tvParamsValid cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) = true ∧
    (∃ stored, StoredTblsMemOk cfg m0 tblsPtr j (tvParams cfg.M).tblEntries stored ∧
      TVStoredShape cfg dataBits j stored) ∧
    T5OpsMemOk cfg m0 opsPtr (t5Schedule (tvParams cfg.M).k) ∧
    cur + (tvParams cfg.M).tblEntries * (2 ^ 30 * tvPatCost (tvParams cfg.M)) < 2 ^ cfg.W

/-- Post of `tvStageCode`: `res = [ok, cur', offArr, lenArr]` with the stage table. -/
def TVStagePost (cfg : MiniCfg) (dataBits witBits : ℕ → Bool) (m0 args m' res : List ℕ) :
    Prop :=
  ∃ P j tblsPtr cur opsPtr, args = [P, j, tblsPtr, cur, opsPtr] ∧
    ∀ stored, StoredTblsMemOk cfg m0 tblsPtr j (tvParams cfg.M).tblEntries stored →
      TVStoredShape cfg dataBits j stored →
      let r := tvStageRes cfg.M (tvDataX cfg dataBits) (tvWitList cfg witBits) (tvParams cfg.M) j
        stored
        cur
      ∃ offArr lenArr, res = [if r.1 then 1 else 0, r.2.1, offArr, lenArr] ∧
        r.2.1 ≤ cur + (tvParams cfg.M).tblEntries * (2 ^ 30 * tvPatCost (tvParams cfg.M)) ∧
        TblMemOk cfg m' offArr lenArr (tvParams cfg.M).tblEntries r.2.2 ∧
        TblFresh m0.length m' offArr lenArr (tvParams cfg.M).tblEntries r.2.2

/-- Pre of `tvAuditCode` (args `[P, stop, opsPtr]`). -/
def TVAuditPre (cfg : MiniCfg) (dataBits : ℕ → Bool) (m0 args : List ℕ) : Prop :=
  ∃ P stop opsPtr, args = [P, stop, opsPtr] ∧
    TVParamsMemOk cfg m0 P (tvParams cfg.M) ∧ tvValid cfg.M (tvParams cfg.M) ∧
    stop < (tvParams cfg.M).J ∧
    tvParamsValid cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) = true ∧
    T5OpsMemOk cfg m0 opsPtr (t5Schedule (tvParams cfg.M).k)

/-- Post of `tvAuditCode`: `res = [outPtr]` with `(auditOk, wCursor, tblsPtr)` at `outPtr`. -/
def TVAuditPost (cfg : MiniCfg) (dataBits witBits : ℕ → Bool) (_m0 args m' res : List ℕ) :
    Prop :=
  ∃ P stop opsPtr outPtr, args = [P, stop, opsPtr] ∧ res = [outPtr] ∧
    let r := tvAudit cfg.M (tvDataX cfg dataBits) (tvWitList cfg witBits) (tvParams cfg.M) stop
    outPtr + 3 < 2 ^ cfg.W ∧
    (∀ u, u < 3 → outPtr + u < m'.length ∧ outPtr + u ≠ cfg.M) ∧
    m'.getD outPtr 0 = (if r.1 then 1 else 0) ∧ m'.getD (outPtr + 1) 0 = r.2.1 ∧
    StoredTblsMemOk cfg m' (m'.getD (outPtr + 2) 0) (stop + 1) (tvParams cfg.M).tblEntries r.2.2

end Contracts

end Superlinear.ComputationBridge.TransferAudit
