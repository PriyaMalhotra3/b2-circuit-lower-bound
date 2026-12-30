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

public import Superlinear.ComputationBridge.TransferBounds
public import Superlinear.ComputationBridge.TransferMode

/-!
# Program 2 Transfer Verifier Linking Layer

Assembles the pre-`diagHWithOracle` `MiniVM` library (`tvPreLib`, `tvPreOffs`) from a base library
extending `t3Lib` plus the five `T5Schedule*` subroutine specs (`TVT5Input`), exposes
`tvOracle_spec_in_diagLib`, and builds `Prog2Glue.TransferSubImpl` via `transferSubImpl_of_diagH`.
-/

@[expose] public section

namespace Superlinear.ComputationBridge.TransferLink

open Superlinear Superlinear.ComputationBridge Superlinear.ComputationBridge.WordRAM
open Superlinear.ComputationBridge.MiniCEK Superlinear.ComputationBridge.MiniLib
open Superlinear.ComputationBridge.MiniEntry Superlinear.ComputationBridge.Prog2Reduction
open Superlinear.ComputationBridge.Prog2Glue
open CoreSubroutines FieldSubroutines CircuitAndRAMSubroutines
open CheckBStarSubroutines CheckT3Subroutines
open Superlinear.ComputationBridge.TransferSpec Superlinear.ComputationBridge.TransferSetup
open Superlinear.ComputationBridge.TransferCert Superlinear.ComputationBridge.TransferBounds

/-- The five `T5Schedule*` subroutines and specs already linked inside `baseLib`. -/
structure TVT5Input (baseLib : List MiniInstr) where
  ufqSub : List MiniInstr
  ufqOff : ℕ
  et2Sub : List MiniInstr
  et2Off : ℕ
  tsqSub : List MiniInstr
  tsqOff : ℕ
  etsrSub : List MiniInstr
  etsrOff : ℕ
  t5Sub : List MiniInstr
  t5Off : ℕ
  hRoot : CodeExtends t3Lib baseLib
  hUfq : ∀ (cfg : MiniCfg) (dataBits witBits : ℕ → Bool),
    MiniSubSpec ufqSub baseLib ufqOff cfg dataBits witBits
      (TransferAudit.UnpackFieldQueryPre cfg) (TransferAudit.UnpackFieldQueryPost cfg)
      (fun a => TransferAudit.ufqMem (a.getD 0 0) (a.getD 1 0))
      (fun a => TransferAudit.ufqTime (a.getD 0 0) (a.getD 1 0))
  hEt2 : ∀ (cfg : MiniCfg) (dataBits witBits : ℕ → Bool),
    MiniSubSpec et2Sub baseLib et2Off cfg dataBits witBits
      (TransferAudit.EvalT2PatAddrPre cfg) (TransferAudit.EvalT2PatAddrPost cfg dataBits)
      (fun a => TransferAudit.et2Mem (a.getD 1 0) (a.getD 4 0))
      (fun a => TransferAudit.et2Time (a.getD 1 0) (a.getD 4 0))
  hTsq : ∀ (cfg : MiniCfg) (dataBits witBits : ℕ → Bool),
    MiniSubSpec tsqSub baseLib tsqOff cfg dataBits witBits
      (TransferAudit.T5StageQueriesPre cfg) (TransferAudit.T5StageQueriesPost cfg)
      (fun a => TransferAudit.tsqMem (a.getD 0 0))
      (fun a => TransferAudit.tsqTime (a.getD 0 0))
  hEtsr : ∀ (cfg : MiniCfg) (dataBits witBits : ℕ → Bool),
    MiniSubSpec etsrSub baseLib etsrOff cfg dataBits witBits
      (TransferAudit.EvalT5StageRulePre cfg) (TransferAudit.EvalT5StageRulePost cfg)
      (fun a => TransferAudit.etsrMem (a.getD 1 0))
      (fun a => TransferAudit.etsrTime (a.getD 1 0))
  hT5 : ∀ (cfg : MiniCfg) (dataBits witBits : ℕ → Bool),
    MiniSubSpec t5Sub baseLib t5Off cfg dataBits witBits
      (fun _ => TransferMode.T5SchedulePre cfg) (TransferMode.T5SchedulePost cfg)
      (fun a => TransferMode.t5Mem (a.getD 0 0))
      (fun a => TransferMode.t5Time (a.getD 0 0))

/-- Entry offsets of all subroutines appended by `tvPreLib`. -/
structure TVPreOffsets where
  offParams : ℕ
  offValid : ℕ
  offPad : ℕ
  offPValid : ℕ
  offM0Pay : ℕ
  offCert : ℕ
  offAudit : ℕ
  offJobs : ℕ
  offOracle : ℕ

def tvPreLib1 (b : List MiniInstr) : List MiniInstr := appendSubLib b tvParamsCode
def tvPreLib2 (b : List MiniInstr) : List MiniInstr := appendSubLib (tvPreLib1 b) tvValidCode
def tvPreLib3 (b : List MiniInstr) : List MiniInstr := appendSubLib (tvPreLib2 b) tvPadOkCode
def tvPreLib4 (b : List MiniInstr) : List MiniInstr := appendSubLib (tvPreLib3 b) tvParamsValidCode
def tvPreLib5 (b : List MiniInstr) : List MiniInstr := appendSubLib (tvPreLib4 b) tvMode0PayOkCode
def tvPreLib6 (b : List MiniInstr) : List MiniInstr :=
  appendSubLib (tvPreLib5 b) (tvCertCode coreOffs.offReadBEData t3Offs.offCheckT3Majority)

/-- Audit callee bundle wired with `T` and `tvCertCode` in `tvPreLib6`. -/
def tvPreAuditLib (baseLib : List MiniInstr) (T : TVT5Input baseLib) :
    TransferAudit.TVAuditLib :=
  { ufqSub := T.ufqSub, ufqOff := T.ufqOff, et2Sub := T.et2Sub, et2Off := T.et2Off,
    tsqSub := T.tsqSub, tsqOff := T.tsqOff, etsrSub := T.etsrSub, etsrOff := T.etsrOff,
    certSub := tvCertCode coreOffs.offReadBEData t3Offs.offCheckT3Majority,
    certOff := (tvPreLib5 baseLib).length }

def tvPreLib7 (baseLib : List MiniInstr) (T : TVT5Input baseLib) : List MiniInstr :=
  TransferAudit.tvAuditLibOf (tvPreLib6 baseLib) (tvPreAuditLib baseLib T)

def tvPreLib8 (baseLib : List MiniInstr) (T : TVT5Input baseLib) : List MiniInstr :=
  appendSubLib (tvPreLib7 baseLib T)
    (TransferJobs.extractDiagJobsCode coreOffs.offNatRoot200 coreOffs.offReadBEData
      coreOffs.offIsPow2)

/-- Pre-`diagHWithOracle` linked library ending with `TransferMode.tvOracleCode`. -/
def tvPreLib (baseLib : List MiniInstr) (T : TVT5Input baseLib) : List MiniInstr :=
  appendSubLib (tvPreLib8 baseLib T) TransferMode.tvOracleCode

/-- Entry offsets of the subroutines in `tvPreLib baseLib T`. -/
def tvPreOffs (baseLib : List MiniInstr) (T : TVT5Input baseLib) : TVPreOffsets :=
  { offParams := baseLib.length, offValid := (tvPreLib1 baseLib).length,
    offPad := (tvPreLib2 baseLib).length, offPValid := (tvPreLib3 baseLib).length,
    offM0Pay := (tvPreLib4 baseLib).length, offCert := (tvPreLib5 baseLib).length,
    offAudit := (TransferAudit.tvAuditOffsOf (tvPreLib6 baseLib)
      (tvPreAuditLib baseLib T)).offAudit,
    offJobs := (tvPreLib7 baseLib T).length, offOracle := (tvPreLib8 baseLib T).length }

/-- Assemble `TransferMode.TVMainOffsets` from `tvPreOffs`, `T.t5Off`, and `offDiagH`. -/
def tvMainOffsOf (baseLib : List MiniInstr) (T : TVT5Input baseLib) (offDiagH : ℕ) :
    TransferMode.TVMainOffsets :=
  let o := tvPreOffs baseLib T
  { offT5 := T.t5Off, offParams := o.offParams, offValid := o.offValid, offPad := o.offPad,
    offPValid := o.offPValid, offM0Pay := o.offM0Pay, offCert := o.offCert, offAudit := o.offAudit,
    offJobs := o.offJobs, offDiagH := offDiagH }

private theorem base_to_pre6 (b : List MiniInstr) : CodeExtends b (tvPreLib6 b) :=
  codeExtends_trans (codeExtends_appendSubLib _ _)
    (codeExtends_trans (codeExtends_appendSubLib _ _)
      (codeExtends_trans (codeExtends_appendSubLib _ _)
        (codeExtends_trans (codeExtends_appendSubLib _ _)
          (codeExtends_trans (codeExtends_appendSubLib _ _) (codeExtends_appendSubLib _ _)))))

/-- `tvPreLib baseLib T` extends `baseLib`. -/
theorem codeExtends_base_tvPreLib (baseLib : List MiniInstr) (T : TVT5Input baseLib) :
    CodeExtends baseLib (tvPreLib baseLib T) :=
  codeExtends_trans (base_to_pre6 baseLib)
    (codeExtends_trans (TransferAudit.codeExtends_base_tvAuditLibOf _ _)
      (codeExtends_trans (codeExtends_appendSubLib _ _) (codeExtends_appendSubLib _ _)))

/-- `tvPreLib baseLib T` extends `MiniEntry.mainTrampoline`. -/
theorem codeExtends_mainTrampoline_tvPreLib (baseLib : List MiniInstr) (T : TVT5Input baseLib) :
    CodeExtends MiniEntry.mainTrampoline (tvPreLib baseLib T) :=
  codeExtends_trans codeExtends_mainTrampoline_coreLib
    (codeExtends_trans codeExtends_coreLib_fieldLib
      (codeExtends_trans codeExtends_fieldLib_cmnLib
        (codeExtends_trans codeExtends_cmnLib_bstarLib
          (codeExtends_trans codeExtends_bstarLib_t3Lib
            (codeExtends_trans T.hRoot (codeExtends_base_tvPreLib baseLib T))))))

/-- Lift `TransferMode.tvOracle_execOk` into any library extending `tvPreLib baseLib T`. -/
theorem tvOracle_spec_in_diagLib (baseLib : List MiniInstr) (T : TVT5Input baseLib)
    {lib : List MiniInstr} (hExt : CodeExtends (tvPreLib baseLib T) lib)
    (cfg : MiniCfg) (dataBits witBits : ℕ → Bool)
    (jobCerts : List ((Fin (natRoot200 cfg.M) → Bool) × Bool)) :
    MiniSubSpec TransferMode.tvOracleCode lib (tvPreOffs baseLib T).offOracle
      cfg dataBits witBits
      (TransferMode.TVOraclePre cfg jobCerts) (TransferMode.TVOraclePost cfg jobCerts)
      (fun _ => TransferMode.tvOracleMem cfg.M) (fun _ => TransferMode.tvOracleTime cfg.M) :=
  miniSubSpec_mono_lib hExt
    (miniSubSpec_appendSubLib (TransferMode.TVOraclePre cfg jobCerts)
      (TransferMode.TVOraclePost cfg jobCerts)
      (fun _ => TransferMode.tvOracleMem cfg.M) (fun _ => TransferMode.tvOracleTime cfg.M)
      (TransferMode.tvOracle_execOk jobCerts))

private theorem t5OpMemOk_eq : @TransferAudit.T5OpMemOk = @TransferMode.T5OpMemOk := by
  funext cfg mem opPtr op; cases op <;> rfl

private theorem t5OpsMemOk_eq : @TransferAudit.T5OpsMemOk = @TransferMode.T5OpsMemOk := by
  funext cfg mem opsPtr ops
  simp only [TransferAudit.T5OpsMemOk, TransferMode.T5OpsMemOk, t5OpMemOk_eq]

private theorem tvAuditPre_eq : @TransferAudit.TVAuditPre = @TransferMode.TVAuditPre := by
  funext cfg db m0 args
  simp only [TransferAudit.TVAuditPre, TransferMode.TVAuditPre, t5OpsMemOk_eq]

private theorem tvAuditPost_eq : @TransferAudit.TVAuditPost = @TransferMode.TVAuditPost := rfl

private theorem jobsMemOk_eq : @TransferJobs.JobsMemOk = @TransferMode.JobsMemOk := rfl

private theorem le_pow_cap {x B e k : ℕ} (hB : 6 ≤ B) (h1 : x ≤ B ^ e) (he : e ≤ k) :
    x ≤ B ^ k := Nat.le_trans h1 (TransferMode.tm_pow_le hB he)

private theorem ten_mul_pow_le {B n m : ℕ} (h : 10 ≤ B) (he : n + 1 = m) :
    10 * B ^ n ≤ B ^ m := by subst he; rw [pow_succ']; exact Nat.mul_le_mul_right _ h

private theorem miniSubSpec_mono_post {sub lib : List MiniInstr} {entryOff : ℕ} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} {PreMem : List ℕ → List ℕ → Prop}
    {Post1 Post2 : List ℕ → List ℕ → List ℕ → List ℕ → Prop} {M T : List ℕ → ℕ}
    (h : MiniSubSpec sub lib entryOff cfg dataBits witBits PreMem Post1 M T)
    (hP : ∀ m0 a m1 r, PreMem m0 a → Post1 m0 a m1 r → Post2 m0 a m1 r) :
    MiniSubSpec sub lib entryOff cfg dataBits witBits PreMem Post2 M T :=
  ⟨h.1, h.2.1, fun hc hext hpc hok hpre hmm hcont =>
    h.2.2 hc hext hpc hok hpre hmm fun ms' res hpc' hok' hfr hml hp =>
      hcont ms' res hpc' hok' hfr hml (hP _ _ _ _ hpre hp)⟩

private theorem core_to_t3 : CodeExtends coreLib t3Lib :=
  codeExtends_trans codeExtends_coreLib_fieldLib
    (codeExtends_trans codeExtends_fieldLib_cmnLib
      (codeExtends_trans codeExtends_cmnLib_bstarLib codeExtends_bstarLib_t3Lib))
private theorem field_to_t3 : CodeExtends fieldLib t3Lib :=
  codeExtends_trans codeExtends_fieldLib_cmnLib
    (codeExtends_trans codeExtends_cmnLib_bstarLib codeExtends_bstarLib_t3Lib)
private theorem cmn_to_t3 : CodeExtends cmnLib t3Lib :=
  codeExtends_trans codeExtends_cmnLib_bstarLib codeExtends_bstarLib_t3Lib

section Link

variable (baseLib : List MiniInstr) (T : TVT5Input baseLib)
  (diagLib : List MiniInstr) (hExt : CodeExtends (tvPreLib baseLib T) diagLib)
  (diagSub : List MiniInstr) (offDiagH : ℕ) (diagMem diagTime : MiniCfg → List ℕ → ℕ)
  (hDiag : ∀ (cfg : MiniCfg) (dataBits witBits : ℕ → Bool),
    tvM0 ≤ cfg.M → cfg.W = targetW cfg.M →
    MiniSubSpec diagSub diagLib offDiagH cfg dataBits witBits
      (fun m0 a => TransferMode.DiagHPre cfg
        (TransferMode.CertsCtxOk cfg (TransferMode.tvMainJobCerts cfg dataBits witBits)) m0 a)
      (fun _ a _ res => TransferMode.DiagHPost
        (tvQOracle (TransferMode.tvMainJobCerts cfg dataBits witBits)) dataBits a res)
      (diagMem cfg) (diagTime cfg))
  (hDM : ∀ cfg ctx, tvM0 ≤ cfg.M → diagMem cfg [cfg.M, 1, ctx] ≤ (cfg.M + 2) ^ 500)
  (hDT : ∀ cfg ctx, tvM0 ≤ cfg.M → diagTime cfg [cfg.M, 1, ctx] ≤ (cfg.M + 2) ^ 500)

include hExt hDiag hDM hDT

/-- `MiniSubSpec` for `TransferMode.tvMainCode` appended onto `diagLib`. -/
theorem transferSubImpl_spec (cfg : MiniCfg) (x : Fin cfg.M → Bool) (w : List Bool)
    (hM : tvM0 ≤ cfg.M) (hW : cfg.W = targetW cfg.M) (hwLen : cfg.wLen = w.length)
    (hwB : w.length ≤ witBound cfg.M) :
    let sub := TransferMode.tvMainCode (tvMainOffsOf baseLib T offDiagH)
    MiniSubSpec sub (appendSubLib diagLib sub) diagLib.length cfg (finDataBits x) (listWitBits w)
      (fun _ args => args = [])
      (fun _ _ _ res => res = [if transferVerifies cfg.M x w then 1 else 0])
      (fun _ => (cfg.M + 2) ^ 601) (fun _ => (cfg.M + 2) ^ 601) := by
  let offs := tvMainOffsOf baseLib T offDiagH
  let mainSub := TransferMode.tvMainCode offs
  let fullLib := appendSubLib diagLib mainSub
  let db := finDataBits x; let wb := listWitBits w
  let tr := @codeExtends_trans; let ap := codeExtends_appendSubLib
  have heDM : CodeExtends diagLib fullLib := ap _ _
  have heB1 := ap baseLib tvParamsCode; have he12 := ap (tvPreLib1 baseLib) tvValidCode
  have he23 := ap (tvPreLib2 baseLib) tvPadOkCode
  have he34 := ap (tvPreLib3 baseLib) tvParamsValidCode
  have he45 := ap (tvPreLib4 baseLib) tvMode0PayOkCode
  have he56 := ap (tvPreLib5 baseLib) (tvCertCode coreOffs.offReadBEData t3Offs.offCheckT3Majority)
  have he67 := TransferAudit.codeExtends_base_tvAuditLibOf (tvPreLib6 baseLib)
    (tvPreAuditLib baseLib T)
  have he78 := ap (tvPreLib7 baseLib T)
    (TransferJobs.extractDiagJobsCode coreOffs.offNatRoot200 coreOffs.offReadBEData
      coreOffs.offIsPow2)
  have he8M := tr (ap (tvPreLib8 baseLib T) TransferMode.tvOracleCode) (tr hExt heDM)
  have he7M := tr he78 he8M; have he6M := tr he67 he7M; have he5M := tr he56 he6M
  have he4M := tr he45 he5M; have he3M := tr he34 he4M; have he2M := tr he23 he3M
  have he1M := tr he12 he2M; have heBM := tr heB1 he1M
  have heT1 := tr T.hRoot heB1; have heT4 := tr heT1 (tr he12 (tr he23 he34))
  have heT5 := tr heT4 he45; have heT6 := tr heT5 he56; have heT8 := tr heT6 (tr he67 he78)
  have hWid : TVWidthOk cfg := tvWidthOk_of_targetW hW hM
  have hC {L} (he : CodeExtends t3Lib L) :=
    coreSpecs_mono_lib (tr core_to_t3 he) (coreSpecs_coreLib cfg db wb)
  have hF {L} (he : CodeExtends t3Lib L) :=
    fieldSpecs_mono_lib (tr field_to_t3 he) (fieldSpecs_fieldLib cfg db wb)
  have hAS6 : TransferAudit.TVAuditSpecs (tvPreLib6 baseLib) (tvPreAuditLib baseLib T)
      cfg db wb :=
    { core := hC heT6, field := hF heT6
      cmn := cmnSpecs_mono_lib (tr cmn_to_t3 heT6) (cmnSpecs_cmnLib cfg db wb)
      ufq := miniSubSpec_mono_lib (base_to_pre6 baseLib) (T.hUfq cfg db wb)
      et2 := miniSubSpec_mono_lib (base_to_pre6 baseLib) (T.hEt2 cfg db wb)
      tsq := miniSubSpec_mono_lib (base_to_pre6 baseLib) (T.hTsq cfg db wb)
      etsr := miniSubSpec_mono_lib (base_to_pre6 baseLib) (T.hEtsr cfg db wb)
      cert := miniSubSpec_appendSubLib (TvCertPre cfg db) (TvCertPost cfg db wb)
        (fun _ => tvCertMem cfg.M) (fun _ => tvCertTime cfg.M)
        (tvCert_execOk_specs (hC heT6) (t3Specs_mono_lib heT6 (t3Specs_t3Lib cfg db wb))) }
  have hAudit : MiniSubSpec
      (TransferAudit.tvAuditCode
        (TransferAudit.tvAuditOffsOf (tvPreLib6 baseLib) (tvPreAuditLib baseLib T)).offStage)
      fullLib offs.offAudit cfg db wb
      (TransferMode.TVAuditPre cfg db) (TransferMode.TVAuditPost cfg db wb)
      (fun _ => tvAuditCapMem cfg.M) (fun _ => tvAuditCapTime cfg.M) := by
    rw [← tvAuditPre_eq, ← tvAuditPost_eq]
    exact miniSubSpec_mono_lib he7M (tvAudit_specOf_cap hAS6 (tvAuditWidth_of_targetW hW hM))
  have hJobs : MiniSubSpec
      (TransferJobs.extractDiagJobsCode coreOffs.offNatRoot200 coreOffs.offReadBEData
        coreOffs.offIsPow2)
      fullLib offs.offJobs cfg db wb (fun _ args => args = [])
      (fun _ _ mem' res => ∃ ptr, res = [ptr] ∧
        TransferMode.JobsMemOk cfg mem' ptr (natRoot200 cfg.M)
          (extractDiagJobs cfg.M (fun j => db (1 + j.1))))
      (fun _ => TransferJobs.jobsMem cfg.M) (fun _ => TransferJobs.jobsTime cfg.M) := by
    rw [← jobsMemOk_eq]
    exact miniSubSpec_mono_lib he8M (miniSubSpec_appendSubLib (fun _ args => args = [])
      (fun _ _ mem' res => ∃ ptr, res = [ptr] ∧
        TransferJobs.JobsMemOk cfg mem' ptr (natRoot200 cfg.M)
          (extractDiagJobs cfg.M (fun j => db (1 + j.1))))
      (fun _ => TransferJobs.jobsMem cfg.M) (fun _ => TransferJobs.jobsTime cfg.M)
      (TransferJobs.extractDiagJobs_execOk (hC heT8) (jobsWidthOk_of_targetW hW hM)))
  let pV (m a : List ℕ) := ∃ P, a = [P] ∧ TVParamsMemOk cfg m P (tvParams cfg.M) ∧
    tvValid cfg.M (tvParams cfg.M)
  let pB (b : Bool) (_ a _ r : List ℕ) := ∃ P, a = [P] ∧ r = [if b then 1 else 0]
  have hN6 : 6 ≤ cfg.M + 2 := by have := cfg.hM4; omega
  have hMain := miniSubSpec_appendSubLib (lib := diagLib) (sub := mainSub)
    (fun _ args => args = [])
    (fun _ _ _ r => r = [if transferVerifies cfg.M (tvDataX cfg db) (tvWitList cfg wb)
      then 1 else 0])
    (fun _ => TransferMode.tvMainMem cfg.M) (fun _ => TransferMode.tvMainTime cfg.M)
    (TransferMode.tvMain_execOk (hw := hwLen ▸ hwB)
      (hW := hW.symm ▸ pow_targetW_lt (by decide : 250 ≤ 1299))
      (hC (tr T.hRoot heBM)) (miniSubSpec_mono_lib heBM (T.hT5 cfg db wb))
      (miniSubSpec_mono_lib he1M (miniSubSpec_appendSubLib (TVParamsPre cfg) (TVParamsPost cfg)
        (fun _ => tvParamsMem cfg.M) (fun _ => tvParamsTime cfg.M)
        (tvParams_execOk (hC heT1) (hF heT1) hWid)))
      (miniSubSpec_mono_lib he2M (miniSubSpec_appendSubLib
        (fun m a => ∃ P, a = [P] ∧ TVParamsMemOk cfg m P (tvParams cfg.M))
        (fun _ a _ r => ∃ P, a = [P] ∧ r = [if tvValid cfg.M (tvParams cfg.M) then 1 else 0])
        (fun _ => tvValidMem) (fun _ => tvValidTime) tvValid_execOk))
      (miniSubSpec_mono_lib he3M (miniSubSpec_appendSubLib pV
        (pB (tvPadOk cfg.M (tvx cfg db) (tvParams cfg.M)))
        (fun _ => tvPadOkMem cfg.M) (fun _ => tvPadOkTime cfg.M) tvPadOk_execOk))
      (miniSubSpec_mono_lib he4M (miniSubSpec_appendSubLib pV
        (pB (tvParamsValid cfg.M (tvx cfg db) (tvParams cfg.M)))
        (fun _ => tvParamsValidMem cfg.M) (fun _ => tvParamsValidTime cfg.M)
        (tvParamsValid_execOk (hC heT4) hWid)))
      (miniSubSpec_mono_lib he5M (miniSubSpec_appendSubLib pV
        (pB (tvMode0PayOk cfg.M (tvx cfg db) (tvParams cfg.M)))
        (fun _ => tvMode0PayOkMem cfg.M) (fun _ => tvMode0PayOkTime cfg.M)
        (tvMode0PayOk_execOk (hC heT5) hWid)))
      (miniSubSpec_mono_lib he6M hAS6.cert) hAudit hJobs
      (miniSubSpec_mono_lib heDM (hDiag cfg db wb hM hW))
      (le_pow_cap hN6 (tvAuditCapMem_le hM) (by decide))
      (le_pow_cap hN6 (tvAuditCapTime_le hM) (by decide))
      (le_pow_cap hN6 (jobsMem_le hM) (by decide)) (le_pow_cap hN6 (jobsTime_le hM) (by decide))
      (fun ctx => hDM cfg ctx hM) (fun ctx => hDT cfg ctx hM))
  have h10 : 10 ≤ cfg.M + 2 := by unfold tvM0 at hM; omega
  exact miniSubSpec_mono_post
    (miniSubSpec_mono_cost hMain (fun _ _ _ => ten_mul_pow_le h10 rfl)
      (fun _ _ _ => ten_mul_pow_le h10 rfl))
    (fun _ _ _ _ _ hr => by rwa [tvDataX_finDataBits, tvWitList_listWitBits cfg w hwLen] at hr)

/-- Construct `Prog2Glue.TransferSubImpl` (`M₀ = tvM0`, `cm = 601`, `ct = 601`) by appending
`TransferMode.tvMainCode` onto any `diagLib` extending `tvPreLib baseLib T` with `diagH`. -/
def transferSubImpl_of_diagH : TransferSubImpl :=
  { lib := appendSubLib diagLib (TransferMode.tvMainCode (tvMainOffsOf baseLib T offDiagH)),
    sub := TransferMode.tvMainCode (tvMainOffsOf baseLib T offDiagH),
    off := diagLib.length,
    root := codeExtends_trans (codeExtends_mainTrampoline_tvPreLib baseLib T)
      (codeExtends_trans hExt (codeExtends_appendSubLib _ _)),
    M₀ := tvM0, cm := 601, ct := 601, hcm := by decide, hct := by decide,
    spec := transferSubImpl_spec baseLib T diagLib hExt diagSub offDiagH diagMem diagTime
      hDiag hDM hDT }

end Link

end Superlinear.ComputationBridge.TransferLink
