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

public import Superlinear.ComputationBridge.TransferAuditBase
public import Superlinear.ComputationBridge.TransferAuditPat
public import Superlinear.ComputationBridge.TransferAuditEntry
public import Superlinear.ComputationBridge.TransferAuditStage

/-!
# Bundled library assembly for `tvAudit`

Appends the four verified audit subroutines (`tvPatStepCode`, `tvEntryCode`, `tvStageCode`,
`tvAuditCode`) onto any base library `baseLib` satisfying `TVAuditSpecs baseLib L cfg dataBits
witBits`, exposing `tvAuditLibOf`, `tvAuditOffsOf`, `tvAuditTotalMem`, `tvAuditTotalTime`, and the
end-to-end `MiniSubSpec` theorem `tvAudit_specOf`.
-/

@[expose] public section

namespace Superlinear.ComputationBridge.TransferAudit

open Superlinear Superlinear.ComputationBridge Superlinear.ComputationBridge.MiniCEK
open Superlinear.ComputationBridge.MiniLib CoreSubroutines FieldSubroutines
open CircuitAndRAMSubroutines CheckBStarSubroutines CheckT3Subroutines
open Superlinear.ComputationBridge.TransferSpec Superlinear.ComputationBridge.TransferSetup
open Superlinear.ComputationBridge.TransferCert

/-- Lift `TVAuditSpecs` along `CodeExtends`. -/
theorem tvAuditSpecs_mono_lib {lib1 lib2 : List MiniInstr} {L : TVAuditLib} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} (hext : CodeExtends lib1 lib2)
    (h : TVAuditSpecs lib1 L cfg dataBits witBits) :
    TVAuditSpecs lib2 L cfg dataBits witBits where
  core := coreSpecs_mono_lib hext h.core
  field := fieldSpecs_mono_lib hext h.field
  cmn := cmnSpecs_mono_lib hext h.cmn
  ufq := miniSubSpec_mono_lib hext h.ufq
  et2 := miniSubSpec_mono_lib hext h.et2
  tsq := miniSubSpec_mono_lib hext h.tsq
  etsr := miniSubSpec_mono_lib hext h.etsr
  cert := miniSubSpec_mono_lib hext h.cert

/-- Total `MemExtra` of `tvAuditCode` chained over `tvStageCode`/`tvEntryCode`/`tvPatStepCode`. -/
def tvAuditTotalMem (M : ℕ) : ℕ :=
  tvAuditMem M (tvStageMem M (tvEntryMem M (tvPatMem M)))

/-- Total `TimeCost` of `tvAuditCode` chained over `tvStageCode`/`tvEntryCode`/`tvPatStepCode`. -/
def tvAuditTotalTime (M : ℕ) : ℕ :=
  tvAuditTime M (tvStageTime M (tvEntryTime M (tvPatTime M)))

/-- Entry offsets of the four appended audit subroutines. -/
structure TVAuditOffsets where
  offPat : ℕ
  offEntry : ℕ
  offStage : ℕ
  offAudit : ℕ

/-- Library after appending `tvPatStepCode L`. -/
def tvAuditLib1Of (baseLib : List MiniInstr) (L : TVAuditLib) : List MiniInstr :=
  appendSubLib baseLib (tvPatStepCode L)

/-- Library after appending `tvPatStepCode` and `tvEntryCode`. -/
def tvAuditLib2Of (baseLib : List MiniInstr) (L : TVAuditLib) : List MiniInstr :=
  appendSubLib (tvAuditLib1Of baseLib L) (tvEntryCode baseLib.length)

/-- Library after appending `tvPatStepCode`, `tvEntryCode`, and `tvStageCode`. -/
def tvAuditLib3Of (baseLib : List MiniInstr) (L : TVAuditLib) : List MiniInstr :=
  appendSubLib (tvAuditLib2Of baseLib L) (tvStageCode (tvAuditLib1Of baseLib L).length)

/-- Library after appending all four audit subroutines onto `baseLib`. -/
def tvAuditLibOf (baseLib : List MiniInstr) (L : TVAuditLib) : List MiniInstr :=
  appendSubLib (tvAuditLib3Of baseLib L) (tvAuditCode (tvAuditLib2Of baseLib L).length)

/-- Entry offsets of the four audit subroutines in `tvAuditLibOf baseLib L`. -/
def tvAuditOffsOf (baseLib : List MiniInstr) (L : TVAuditLib) : TVAuditOffsets where
  offPat := baseLib.length
  offEntry := (tvAuditLib1Of baseLib L).length
  offStage := (tvAuditLib2Of baseLib L).length
  offAudit := (tvAuditLib3Of baseLib L).length

/-- `tvAuditLibOf baseLib L` extends `baseLib`. -/
theorem codeExtends_base_tvAuditLibOf (baseLib : List MiniInstr) (L : TVAuditLib) :
    CodeExtends baseLib (tvAuditLibOf baseLib L) :=
  codeExtends_trans (codeExtends_appendSubLib _ _)
    (codeExtends_trans (codeExtends_appendSubLib _ _)
      (codeExtends_trans (codeExtends_appendSubLib _ _) (codeExtends_appendSubLib _ _)))

/-- End-to-end `MiniSubSpec` for `tvAuditCode` inside `tvAuditLibOf baseLib L`. -/
theorem tvAudit_specOf {baseLib : List MiniInstr} {L : TVAuditLib} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} (hS : TVAuditSpecs baseLib L cfg dataBits witBits)
    (hW : TVAuditWidth cfg) :
    MiniSubSpec (tvAuditCode (tvAuditOffsOf baseLib L).offStage)
      (tvAuditLibOf baseLib L) (tvAuditOffsOf baseLib L).offAudit
      cfg dataBits witBits (TVAuditPre cfg dataBits) (TVAuditPost cfg dataBits witBits)
      (fun _ => tvAuditTotalMem cfg.M) (fun _ => tvAuditTotalTime cfg.M) := by
  have he01 : CodeExtends baseLib (tvAuditLib1Of baseLib L) := codeExtends_appendSubLib _ _
  have he12 : CodeExtends (tvAuditLib1Of baseLib L) (tvAuditLib2Of baseLib L) :=
    codeExtends_appendSubLib _ _
  have he23 : CodeExtends (tvAuditLib2Of baseLib L) (tvAuditLib3Of baseLib L) :=
    codeExtends_appendSubLib _ _
  have he34 : CodeExtends (tvAuditLib3Of baseLib L) (tvAuditLibOf baseLib L) :=
    codeExtends_appendSubLib _ _
  have hPat : MiniSubSpec (tvPatStepCode L) (tvAuditLib1Of baseLib L) baseLib.length
      cfg dataBits witBits (TVPatPre cfg dataBits) (TVPatPost cfg dataBits witBits)
      (fun _ => tvPatMem cfg.M) (fun _ => tvPatTime cfg.M) :=
    miniSubSpec_appendSubLib (TVPatPre cfg dataBits) (TVPatPost cfg dataBits witBits)
      (fun _ => tvPatMem cfg.M) (fun _ => tvPatTime cfg.M)
      (tvPatStep_execOk (tvAuditSpecs_mono_lib he01 hS) hW)
  have hEnt : MiniSubSpec (tvEntryCode baseLib.length) (tvAuditLib2Of baseLib L)
      (tvAuditLib1Of baseLib L).length cfg dataBits witBits
      (TVEntryPre cfg dataBits) (TVEntryPost cfg dataBits witBits)
      (fun _ => tvEntryMem cfg.M (tvPatMem cfg.M))
      (fun _ => tvEntryTime cfg.M (tvPatTime cfg.M)) :=
    miniSubSpec_appendSubLib (TVEntryPre cfg dataBits) (TVEntryPost cfg dataBits witBits)
      (fun _ => tvEntryMem cfg.M (tvPatMem cfg.M))
      (fun _ => tvEntryTime cfg.M (tvPatTime cfg.M))
      (tvEntry_execOk (tvAuditSpecs_mono_lib (codeExtends_trans he01 he12) hS)
        (miniSubSpec_mono_lib he12 hPat) hW)
  have hSt : MiniSubSpec (tvStageCode (tvAuditLib1Of baseLib L).length)
      (tvAuditLib3Of baseLib L) (tvAuditLib2Of baseLib L).length cfg dataBits witBits
      (TVStagePre cfg dataBits) (TVStagePost cfg dataBits witBits)
      (fun _ => tvStageMem cfg.M (tvEntryMem cfg.M (tvPatMem cfg.M)))
      (fun _ => tvStageTime cfg.M (tvEntryTime cfg.M (tvPatTime cfg.M))) :=
    miniSubSpec_appendSubLib (TVStagePre cfg dataBits) (TVStagePost cfg dataBits witBits)
      (fun _ => tvStageMem cfg.M (tvEntryMem cfg.M (tvPatMem cfg.M)))
      (fun _ => tvStageTime cfg.M (tvEntryTime cfg.M (tvPatTime cfg.M)))
      (tvStage_execOk (miniSubSpec_mono_lib he23 hEnt) hW)
  exact miniSubSpec_appendSubLib (TVAuditPre cfg dataBits) (TVAuditPost cfg dataBits witBits)
    (fun _ => tvAuditTotalMem cfg.M) (fun _ => tvAuditTotalTime cfg.M)
    (tvAudit_execOk (miniSubSpec_mono_lib he34 hSt) hW)

end Superlinear.ComputationBridge.TransferAudit
