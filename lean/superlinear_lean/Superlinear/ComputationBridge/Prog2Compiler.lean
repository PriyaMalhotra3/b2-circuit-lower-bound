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

public import Superlinear.ComputationBridge.T5ScheduleLib
public import Superlinear.ComputationBridge.TransferDiagLink

/-!
# Program 2 Compiler (`Prog2Compiler`)

Instantiates `TransferDiagLink.transferProg2SimHyp_of_t5` with the linked `t5Lib` (`T5ScheduleLib`)
to prove `TransferProg2SimHyp computationLangs` and `Superlinear.ProgramsFitInLProp
computationLangs` unconditionally.
-/

@[expose] public section

namespace Superlinear.ComputationBridge

open Superlinear Superlinear.ComputationBridge.MiniCEK Superlinear.ComputationBridge.MiniLib
open CoreSubroutines FieldSubroutines CheckT3Subroutines

private theorem prog2_t5Op_aud :
    @T5ScheduleSubroutines.T5OpMemOk = @TransferAudit.T5OpMemOk := by
  funext cfg mem opPtr op; cases op <;> rfl

private theorem prog2_t5Op_mode :
    @T5ScheduleSubroutines.T5OpMemOk = @TransferMode.T5OpMemOk := by
  funext cfg mem opPtr op; cases op <;> rfl

private theorem prog2_t5Ops_mode :
    @T5ScheduleSubroutines.T5OpsMemOk = @TransferMode.T5OpsMemOk := by
  funext cfg mem opsPtr ops
  simp only [T5ScheduleSubroutines.T5OpsMemOk, TransferMode.T5OpsMemOk, prog2_t5Op_mode]

private theorem prog2_et2Post :
    @T5ScheduleSubroutines.EvalT2PatAddrPost = @TransferAudit.EvalT2PatAddrPost := by
  funext cfg db m0 args m' res
  simp only [T5ScheduleSubroutines.EvalT2PatAddrPost, TransferAudit.EvalT2PatAddrPost]
  apply propext
  refine exists_congr fun a0 => exists_congr fun a => exists_congr fun Q =>
    exists_congr fun irredQ => exists_congr fun logQ => exists_congr fun eIdx =>
    exists_congr fun cmnPtr => exists_congr fun pat => exists_congr fun addrPtr =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    imp_congr_right fun _ => forall_congr' fun cmn => imp_congr_right fun _ =>
    imp_congr_right fun _ => ?_
  apply Eq.to_iff
  refine congrArg (fun f : Fin a → Fin Q → Bool => ∀ r : Fin a,
    m'.getD (addrPtr + r.val) 0 = if evalT2SampleAddr irredQ logQ eIdx f r then 1 else 0) ?_
  funext r col
  cases cmn.idxOf? r <;> rfl

private theorem prog2_tsqPre :
    @T5ScheduleSubroutines.T5StageQueriesPre = @TransferAudit.T5StageQueriesPre := by
  funext cfg m0 args
  simp only [T5ScheduleSubroutines.T5StageQueriesPre, TransferAudit.T5StageQueriesPre,
    prog2_t5Op_aud]

private theorem prog2_tsqPost :
    @T5ScheduleSubroutines.T5StageQueriesPost = @TransferAudit.T5StageQueriesPost := by
  funext cfg m0 args m' res
  simp only [T5ScheduleSubroutines.T5StageQueriesPost, TransferAudit.T5StageQueriesPost,
    prog2_t5Op_aud]

private theorem prog2_etsrPre :
    @T5ScheduleSubroutines.EvalT5StageRulePre = @TransferAudit.EvalT5StageRulePre := by
  funext cfg m0 args
  simp only [T5ScheduleSubroutines.EvalT5StageRulePre, TransferAudit.EvalT5StageRulePre,
    prog2_t5Op_aud]

private theorem prog2_etsrPost :
    @T5ScheduleSubroutines.EvalT5StageRulePost = @TransferAudit.EvalT5StageRulePost := by
  funext cfg m0 args m' res
  simp only [T5ScheduleSubroutines.EvalT5StageRulePost, TransferAudit.EvalT5StageRulePost,
    prog2_t5Op_aud]

private theorem prog2_arrOk :
    @T5ScheduleSubroutines.ArrOk = @TransferMode.ArrOk := rfl

private theorem prog2_t5Post :
    @T5ScheduleLib.T5SchedulePost = @TransferMode.T5SchedulePost := by
  funext cfg m0 args mem res
  simp only [T5ScheduleLib.T5SchedulePost, TransferMode.T5SchedulePost,
    prog2_t5Ops_mode, prog2_arrOk]

/-- `T5ScheduleLib.t5Lib` packaged as a `TransferLink.TVT5Input`. -/
def prog2T5Input : TransferLink.TVT5Input T5ScheduleLib.t5Lib where
  ufqSub := T5ScheduleSubroutines.unpackFieldQueryCode
  ufqOff := T5ScheduleLib.t5Offs.offUnpackFieldQuery
  et2Sub := T5ScheduleSubroutines.evalT2PatAddrCode fieldOffs.offEvalDeg30
  et2Off := T5ScheduleLib.t5Offs.offEvalT2PatAddr
  tsqSub := T5ScheduleSubroutines.t5StageQueriesCode
  tsqOff := T5ScheduleLib.t5Offs.offT5StageQueries
  etsrSub := T5ScheduleSubroutines.evalT5StageRuleCode fieldOffs.offGfMul
  etsrOff := T5ScheduleLib.t5Offs.offEvalT5StageRule
  t5Sub := T5ScheduleLib.t5ScheduleCode T5ScheduleLib.t5Offs.offBuildQStep
    T5ScheduleLib.t5Offs.offTsEmit
  t5Off := T5ScheduleLib.t5Offs.offT5Schedule
  hRoot := T5ScheduleLib.codeExtends_t3Lib_t5Lib
  hUfq cfg dataBits witBits :=
    (T5ScheduleLib.t5Specs_t5Lib cfg dataBits witBits).specUnpackFieldQuery
  hEt2 cfg dataBits witBits := by
    rw [← prog2_et2Post]
    exact (T5ScheduleLib.t5Specs_t5Lib cfg dataBits witBits).specEvalT2PatAddr
  hTsq cfg dataBits witBits := by
    rw [← prog2_tsqPre, ← prog2_tsqPost]
    exact (T5ScheduleLib.t5Specs_t5Lib cfg dataBits witBits).specT5StageQueries
  hEtsr cfg dataBits witBits := by
    rw [← prog2_etsrPre, ← prog2_etsrPost]
    exact (T5ScheduleLib.t5Specs_t5Lib cfg dataBits witBits).specEvalT5StageRule
  hT5 cfg dataBits witBits := by
    rw [← prog2_t5Post]
    exact (T5ScheduleLib.t5Specs_t5Lib cfg dataBits witBits).specT5Schedule

/-- The full linked Program 2 `TransferSubImpl` witnessing `transferVerifies`. -/
def prog2TransferSubImpl : Prog2Glue.TransferSubImpl :=
  TransferDiagLink.transferSubImpl_of_t5 T5ScheduleLib.t5Lib prog2T5Input

/-- Unconditional Program 2 `runVM` simulation hypothesis for `computationLangs`. -/
theorem transferProg2SimHyp_proved : TransferProg2SimHyp computationLangs :=
  TransferDiagLink.transferProg2SimHyp_of_t5 T5ScheduleLib.t5Lib prog2T5Input

/-- Unconditional proof of `Superlinear.ProgramsFitInLProp computationLangs`. -/
theorem programsFitInL_proved : Superlinear.ProgramsFitInLProp computationLangs :=
  ⟨fun k t b _ _ _ _ => programsFitInL_part1 k t b,
    programsFitInL_part2_of_prog2_sim transferProg2SimHyp_proved⟩

end Superlinear.ComputationBridge
