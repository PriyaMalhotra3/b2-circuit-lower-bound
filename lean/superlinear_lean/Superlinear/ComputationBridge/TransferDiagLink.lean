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

public import Superlinear.ComputationBridge.DiagRAMSubroutines
public import Superlinear.ComputationBridge.TransferLink

/-!
# Transfer-Verifier to `diagHWithOracle` Linking Layer

Proves polynomial upper bounds `(M + 2) ^ 500` on `DiagRAMSubroutines.diagHMem` and
`DiagRAMSubroutines.diagHTime` instantiated with `TransferMode.tvOracleMem` / `tvOracleTime`
above `TransferBounds.tvM0`, and appends `diagLibOf`, `diagCheckJobStreamWithCode`, and
`diagHWithOracleCode` onto `TransferLink.tvPreLib` to produce `Prog2Glue.TransferSubImpl`,
`TransferProg2SimHyp computationLangs`, and `programsFitInL_part2_of_prog2_sim`.
-/

@[expose] public section

namespace Superlinear.ComputationBridge.TransferDiagLink

open Superlinear Superlinear.ComputationBridge.MiniCEK
open Superlinear.ComputationBridge.MiniLib
open CoreSubroutines FieldSubroutines CircuitAndRAMSubroutines
open CheckBStarSubroutines CheckT3Subroutines
open Superlinear.ComputationBridge.TransferBounds
open Superlinear.ComputationBridge.TransferLink

section CostBounds

open Superlinear.ComputationBridge.DiagRAMSubroutines hiding ArrOk BoolArrOk DiagHPre DiagHPost

private def bp (B k : ℕ) : ℕ := B ^ k
private theorem bp_def (B k : ℕ) : bp B k = B ^ k := rfl
private theorem bp_1 (B : ℕ) : bp B 1 = B := Nat.pow_one B
private theorem bp_add (B i j : ℕ) : bp B (i + j) = bp B i * bp B j := Nat.pow_add B i j
private theorem bp_pos {B i : ℕ} (hB : 1 ≤ B) : 1 ≤ bp B i := Nat.one_le_pow _ _ hB
private theorem bp_le {B x i j : ℕ} (hB : 1 ≤ B) (hx : x ≤ bp B i) (h : i ≤ j) : x ≤ bp B j :=
  le_trans hx (Nat.pow_le_pow_right hB h)
private theorem bp_mul {B x y i j k : ℕ} (hx : x ≤ bp B i) (hy : y ≤ bp B j) (hk : i + j = k) :
    x * y ≤ bp B k := by subst hk; rw [bp_add]; exact Nat.mul_le_mul hx hy
private theorem bp_lin {B c x d i : ℕ} (hB : 33554432 ≤ B) (hc : c ≤ 10000000) (hd : d ≤ 10000000)
    (hx : x ≤ bp B i) : c * x + d ≤ bp B (i + 1) := by
  have h1 : 1 ≤ bp B i := bp_pos (by omega)
  have h2 : c * x ≤ c * bp B i := Nat.mul_le_mul_left c hx
  have h3 : d ≤ d * bp B i := Nat.le_mul_of_pos_right d h1
  have h4 : c * bp B i + d * bp B i = (c + d) * bp B i := (Nat.add_mul c d _).symm
  rw [bp_add, bp_1]
  exact le_trans (by omega : c * x + d ≤ (c + d) * bp B i)
    (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega))
private theorem bp_aff {B x c d i : ℕ} (hB : 33554432 ≤ B) (hc : c ≤ 10000000) (hd : d ≤ 10000000)
    (hx : x ≤ c * bp B i + d) : x ≤ bp B (i + 1) := le_trans hx (bp_lin hB hc hd le_rfl)
private theorem bp_addc {B x d i : ℕ} (hB : 33554432 ≤ B) (hd : d ≤ 10000000) (hx : x ≤ bp B i) :
    x + d ≤ bp B (i + 1) := bp_aff hB (c := 1) (by decide) hd (by omega)
private theorem bp_add2 {B x y i : ℕ} (hB : 33554432 ≤ B) (hx : x ≤ bp B i) (hy : y ≤ bp B i) :
    x + y ≤ bp B (i + 1) := bp_aff hB (c := 2) (by decide) (d := 0) (by decide) (by omega)

private theorem diagH_param_bounds {M : ℕ} (hM : tvM0 ≤ M) :
    let B := M + 2
    33554432 ≤ B ∧ diagMaxW M ≤ bp B 2 ∧ diagMaxL M ≤ bp B 2 ∧
    Compression.bitonicLayerCount (diagMaxL M) ≤ bp B 5 ∧ diagMaxRW M ≤ bp B 6 ∧
    natRoot200 M ≤ bp B 1 ∧ 500 * B ^ 2 ≤ bp B 3 := by
  intro B
  have hB : 33554432 ≤ B := by dsimp only [B, tvM0] at hM ⊢; omega
  have hc : Nat.clog 2 (M / 2 + 2) ≤ bp B 1 := by
    rw [bp_1]
    exact le_trans (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := M / 2 + 2)).le) (by omega)
  have hw : diagMaxW M ≤ bp B 2 :=
    bp_aff hB (c := 64) (by decide) (d := 0) (by decide) (by dsimp only [diagMaxW]; omega)
  have hL : diagMaxL M ≤ bp B 2 :=
    bp_aff hB (c := 2) (by decide) (d := 0) (by decide) (by dsimp only [diagMaxL]; omega)
  have hnl : Compression.bitonicLayerCount (diagMaxL M) ≤ bp B 5 := by
    rw [bitonicLayerCount_eq]
    exact le_trans (Nat.div_le_self _ _) (bp_mul hL (bp_addc hB (by decide) hL) rfl)
  have hrw : diagMaxRW M ≤ bp B 6 :=
    bp_aff hB (c := 5) (by decide) (d := 31) (by decide) (by dsimp only [diagMaxRW]; omega)
  have hk : natRoot200 M ≤ bp B 1 := le_trans (natRoot200_le M) (by rw [bp_1]; omega)
  have ho : 500 * B ^ 2 ≤ bp B 3 :=
    bp_aff hB (c := 500) (by decide) (d := 0) (by decide) (i := 2) (by rw [bp_def]; omega)
  exact ⟨hB, hw, hL, hnl, hrw, hk, ho⟩

attribute [local irreducible] bp natRoot200 Nat.clog Compression.bitonicLayerCount

/-- Polynomial memory bound on `DiagRAMSubroutines.diagHMem` with `TransferMode.tvOracleMem`. -/
theorem diagHMem_tvOracle_le {M : ℕ} (hM : tvM0 ≤ M) :
    DiagRAMSubroutines.diagHMem M (TransferMode.tvOracleMem M) ≤ (M + 2) ^ 500 := by
  obtain ⟨hB, hw, hL, hnl, hrw, hk, ho⟩ := diagH_param_bounds hM
  set B := M + 2; set w := diagMaxW M; set L := diagMaxL M; set rw := diagMaxRW M
  have hB0 : B = M + 2 := rfl; have hB1 : 1 ≤ B := (by omega); have hBp1 := (bp_1 B).ge
  have hd2 := Nat.div_le_self M 2; have hd32 := Nat.div_le_self M 32
  have hMask : diagMaskMem L ≤ bp B 3 :=
    bp_aff hB (c := 420) (by decide) (d := 400) (by decide)
      (by dsimp only [diagMaskMem, diagMaskBodyMem]; linarith only [hL])
  have hAl : ∀ {cnt e : ℕ}, cnt ≤ bp B e → diagAllocSlotMem w cnt ≤ bp B (e + 4) := fun hc => by
    have h1 : w * 140 + 460 ≤ bp B 3 :=
      bp_aff hB (c := 140) (by decide) (d := 460) (by decide) (by linarith only [hw])
    have h2 := bp_mul hc h1 rfl
    exact bp_aff hB (c := 1) (by decide) (d := 400) (by decide)
      (by dsimp only [diagAllocSlotMem, diagAllocSlotBodyMem]; linarith only [h2])
  have hAlC : ∀ {c : ℕ}, c ≤ 30 → diagAllocSlotMem w c ≤ bp B 5 := fun hc =>
    hAl (e := 1) (by rw [bp_1]; omega)
  have hXc : diagXorCommMem w (M / 2) L rw ≤ bp B 16 := by
    have h1 := hAl hrw
    have h2 : rw * 120 + 220 ≤ bp B 7 :=
      bp_aff hB (c := 120) (by decide) (d := 220) (by decide) (by omega)
    have h3 : diagAllocSlotMem w rw + rw * 120 + 220 ≤ bp B 11 := by
      have := bp_add2 hB h1 (bp_le hB1 h2 (by decide)); omega
    have h4 : 2 * L + 1 ≤ bp B 3 := bp_aff hB (c := 2) (by decide) (d := 1) (by decide) (by omega)
    have h5 := bp_mul (le_trans (by omega : M / 2 ≤ B) hBp1) (bp_mul h4 h3 (k := 14) rfl)
      (k := 15) rfl
    exact bp_aff hB (c := 1) (by decide) (d := 400) (by decide)
      (by dsimp only [diagXorCommMem, diagXorCommBodyMem]; omega)
  have hM5 := bp_le hB1 hMask (j := 5) (by decide); have hW5 := bp_le hB1 hw (j := 5) (by decide)
  have hRam : diagCheckRamRowMem w L ≤ bp B 6 := by
    have ha1 := hAlC (c := 30) (by decide); have ha2 := hAlC (c := 25) (by decide)
    exact bp_aff hB (c := 150) (by decide) (d := 30000) (by decide)
      (by dsimp only [diagCheckRamRowMem, diagCheckRamRowBodyMem, diagStepRAMMicroMem,
            diagStepRAMMicroBodyMem, diagDecodeRAMStateMem, diagDecodeRAMStateBodyMem,
            diagDecodeProbeMem, diagDecodeProbeBodyMem]; linarith only [ha1, ha2, hM5, hW5])
  have hLay : diagCheckLayersSortedMem w L ≤ bp B 13 := by
    have hSt : diagLayerStepMem w L ≤ bp B 6 := by
      have ha := hAlC (c := 5) (by decide)
      exact bp_aff hB (c := 4) (by decide) (d := 4000) (by decide)
        (by dsimp only [diagLayerStepMem, diagDecodeProbeMem, diagDecodeProbeBodyMem,
              diagProbeCompareExchangeMem, diagProbeCompareExchangeBodyMem]
            linarith only [ha, hM5])
    have hCnt : 2 * Compression.bitonicLayerCount L + L + 1 ≤ bp B 6 := by
      have hL5 := bp_le hB1 hL (j := 5) (by decide)
      exact bp_aff hB (c := 3) (by decide) (d := 1) (by decide) (by linarith only [hnl, hL5])
    have hP := bp_mul hCnt hSt (k := 12) rfl
    have ha := bp_le hB1 (hAlC (c := 6) (by decide)) (j := 12) (by decide)
    have hm := bp_le hB1 hMask (j := 12) (by decide)
    exact bp_aff hB (c := 10) (by decide) (d := 5000) (by decide)
      (by dsimp only [diagCheckLayersSortedMem, diagCheckLayersSortedBodyMem, diagDecodeProbeMem,
            diagDecodeProbeBodyMem, diagSortedMemStepMem, diagSortedMemStepBodyMem]
          linarith only [hP, ha, hm])
  have hRow : diagHRowMem M ≤ bp B 14 := by
    have hr := bp_le hB1 hRam (j := 13) (by decide); have hw1 := bp_le hB1 hw (j := 13) (by decide)
    exact bp_aff hB (c := 200) (by decide) (d := 1000) (by decide)
      (by dsimp only [diagHRowMem]; dsimp only [w, L] at hr hLay; linarith only [hr, hLay, hw1])
  have hJS : diagCheckJobStreamMem w (natRoot200 M) (M / 32)
      (TransferMode.tvOracleMem M) ≤ bp B 6 := by
    have hIt : diagJobIterMem w (natRoot200 M) (TransferMode.tvOracleMem M) ≤ bp B 4 := by
      have hk3 := bp_le hB1 hk (j := 3) (by decide); have hw3 := bp_le hB1 hw (j := 3) (by decide)
      exact bp_aff hB (c := 250) (by decide) (d := 500) (by decide)
        (by dsimp only [diagJobIterMem, TransferMode.tvOracleMem]; rw [← hB0]
            linarith only [hk3, hw3, ho])
    have hP := bp_mul (le_trans (by omega : M / 32 + 1 ≤ B) hBp1) hIt (k := 5) rfl
    have hb5 := bp_le hB1 hBp1 (j := 5) (by decide); have hk5 := bp_le hB1 hk (j := 5) (by decide)
    exact bp_aff hB (c := 200) (by decide) (d := 1000) (by decide)
      (by dsimp only [diagCheckJobStreamMem, diagCheckJobStreamBodyMem]
          linarith only [hP, hb5, hk5, hd32, hB0])
  have hRM := bp_mul (le_trans (by omega : M / 2 ≤ B) hBp1) hRow (k := 15) rfl
  have hb := bp_le hB1 hBp1 (j := 16) (by decide); have hw6 := bp_le hB1 hw (j := 16) (by decide)
  have hrm := bp_le hB1 hRM (j := 16) (by decide); have hjs := bp_le hB1 hJS (j := 16) (by decide)
  have hTot : diagHMem M (TransferMode.tvOracleMem M) ≤ bp B 17 :=
    bp_aff hB (c := 20000) (by decide) (d := 10000) (by decide)
      (by dsimp only [diagHMem, diagHBodyMem]; dsimp only [w, L, rw] at hXc hjs hw6
          linarith only [hb, hw6, hXc, hrm, hjs, hd2, hd32, hB0])
  exact (bp_def B 500) ▸ bp_le hB1 hTot (by decide)

/-- Polynomial time bound on `DiagRAMSubroutines.diagHTime` with `TransferMode.tvOracleTime`. -/
theorem diagHTime_tvOracle_le {M : ℕ} (hM : tvM0 ≤ M) :
    DiagRAMSubroutines.diagHTime M (TransferMode.tvOracleTime M) ≤ (M + 2) ^ 500 := by
  obtain ⟨hB, hw, hL, hnl, hrw, hk, ho⟩ := diagH_param_bounds hM
  set B := M + 2; set w := diagMaxW M; set L := diagMaxL M; set rw := diagMaxRW M
  have hB0 : B = M + 2 := rfl; have hB1 : 1 ≤ B := (by omega); have hBp1 := (bp_1 B).ge
  have hMask : diagMaskTime L ≤ bp B 3 :=
    bp_aff hB (c := 280) (by decide) (d := 300) (by decide)
      (by dsimp only [diagMaskTime, diagMaskBodyTime]; linarith only [hL])
  have hd2 := Nat.div_le_self M 2; have hd32 := Nat.div_le_self M 32
  have hAl : ∀ {cnt e : ℕ}, cnt ≤ bp B e → diagAllocSlotTime w cnt ≤ bp B (e + 5) :=
    fun {cnt e} hc => by
      have h1 : w * 80 + 240 ≤ bp B 3 :=
        bp_aff hB (c := 80) (by decide) (d := 240) (by decide) (by linarith only [hw])
      have h2 := bp_mul (bp_addc hB (d := 1) (by decide) hc) h1 (k := e + 4) (by omega)
      exact bp_aff hB (c := 1) (by decide) (d := 200) (by decide)
        (by dsimp only [diagAllocSlotTime, diagAllocSlotBodyTime]; linarith only [h2])
  have hAlC : ∀ {c : ℕ}, c ≤ 30 → diagAllocSlotTime w c ≤ bp B 6 := fun hc =>
    hAl (e := 1) (by rw [bp_1]; omega)
  have hXc : diagXorCommTime w (M / 2) L rw ≤ bp B 18 := by
    have h1 := hAl hrw
    have h2 : (rw + 1) * 70 + 180 ≤ bp B 7 :=
      bp_aff hB (c := 70) (by decide) (d := 250) (by decide) (by omega)
    have h3 : diagAllocSlotTime w rw + (rw + 1) * 70 + 180 ≤ bp B 12 := by
      have := bp_add2 hB h1 (bp_le hB1 h2 (by decide)); omega
    have h4 : 2 * L + 2 ≤ bp B 3 := bp_aff hB (c := 2) (by decide) (d := 2) (by decide) (by omega)
    have h5 := bp_addc hB (d := 60) (by decide) (bp_mul h4 h3 (k := 15) rfl)
    have h6 := bp_mul (le_trans (by omega : M / 2 + 1 ≤ B) hBp1) h5 (k := 17) rfl
    exact bp_aff hB (c := 1) (by decide) (d := 200) (by decide)
      (by dsimp only [diagXorCommTime, diagXorCommBodyTime]; omega)
  have hM6 := bp_le hB1 hMask (j := 6) (by decide); have hW6 := bp_le hB1 hw (j := 6) (by decide)
  have hRam : diagCheckRamRowTime w L ≤ bp B 7 := by
    have ha1 := hAlC (c := 30) (by decide); have ha2 := hAlC (c := 25) (by decide)
    exact bp_aff hB (c := 100) (by decide) (d := 20000) (by decide)
      (by dsimp only [diagCheckRamRowTime, diagCheckRamRowBodyTime, diagStepRAMMicroTime,
            diagStepRAMMicroBodyTime, diagDecodeRAMStateTime, diagDecodeRAMStateBodyTime,
            diagDecodeProbeTime, diagDecodeProbeBodyTime]; linarith only [ha1, ha2, hM6, hW6])
  have hLay : diagCheckLayersSortedTime w L ≤ bp B 14 := by
    have hSt : diagLayerStepTime w L ≤ bp B 7 := by
      have ha := hAlC (c := 5) (by decide)
      exact bp_aff hB (c := 4) (by decide) (d := 2000) (by decide)
        (by dsimp only [diagLayerStepTime, diagDecodeProbeTime, diagDecodeProbeBodyTime,
              diagProbeCompareExchangeTime, diagProbeCompareExchangeBodyTime]
            linarith only [ha, hM6])
    have hCnt : 2 * Compression.bitonicLayerCount L + L + 2 ≤ bp B 6 := by
      have hL5 := bp_le hB1 hL (j := 5) (by decide)
      exact bp_aff hB (c := 3) (by decide) (d := 2) (by decide) (by linarith only [hnl, hL5])
    have hP := bp_mul hCnt hSt (k := 13) rfl
    have ha := bp_le hB1 (hAlC (c := 6) (by decide)) (j := 13) (by decide)
    have hm := bp_le hB1 hMask (j := 13) (by decide)
    exact bp_aff hB (c := 10) (by decide) (d := 3000) (by decide)
      (by dsimp only [diagCheckLayersSortedTime, diagCheckLayersSortedBodyTime,
            diagDecodeProbeTime, diagDecodeProbeBodyTime, diagSortedMemStepTime,
            diagSortedMemStepBodyTime]; linarith only [hP, ha, hm])
  have hRow : diagHRowTime M + 16 ≤ bp B 15 := by
    have hr := bp_le hB1 hRam (j := 14) (by decide); have hw1 := bp_le hB1 hw (j := 14) (by decide)
    exact bp_aff hB (c := 200) (by decide) (d := 1000) (by decide)
      (by dsimp only [diagHRowTime]; dsimp only [w, L] at hr hLay; linarith only [hr, hLay, hw1])
  have hJS : diagCheckJobStreamTime w (natRoot200 M) (M / 32)
      (TransferMode.tvOracleTime M) ≤ bp B 6 := by
    have hIt : diagJobIterTime w (natRoot200 M) (M / 32)
        (TransferMode.tvOracleTime M) ≤ bp B 4 := by
      have hk3 := bp_le hB1 hk (j := 3) (by decide); have hw3 := bp_le hB1 hw (j := 3) (by decide)
      have hb3 := bp_le hB1 hBp1 (j := 3) (by decide)
      exact bp_aff hB (c := 200) (by decide) (d := 500) (by decide)
        (by dsimp only [diagJobIterTime, TransferMode.tvOracleTime]; rw [← hB0]
            linarith only [hk3, hw3, hb3, ho, hd32, hB0])
    have hP := bp_mul (le_trans (by omega : M / 32 + 2 ≤ B) hBp1) hIt (k := 5) rfl
    exact bp_aff hB (c := 1) (by decide) (d := 300) (by decide)
      (by dsimp only [diagCheckJobStreamTime, diagCheckJobStreamBodyTime]; linarith only [hP])
  have hRT := bp_mul (le_trans (by omega : M / 2 + 1 ≤ B) hBp1) hRow (k := 16) rfl
  have hb := bp_le hB1 hBp1 (j := 18) (by decide); have hw8 := bp_le hB1 hw (j := 18) (by decide)
  have hrt := bp_le hB1 hRT (j := 18) (by decide); have hjs := bp_le hB1 hJS (j := 18) (by decide)
  have hTot : diagHTime M (TransferMode.tvOracleTime M) ≤ bp B 19 :=
    bp_aff hB (c := 20000) (by decide) (d := 10000) (by decide)
      (by dsimp only [diagHTime, diagHBodyTime]; dsimp only [w, L, rw] at hXc hjs hw8
          linarith only [hb, hw8, hXc, hrt, hjs, hd2, hB0])
  exact (bp_def B 500) ▸ bp_le hB1 hTot (by decide)

end CostBounds

section Linking

/-- Assemble `Prog2Glue.TransferSubImpl` from any `baseLib` providing `TVT5Input baseLib`
by appending `diagLibOf`, `diagCheckJobStreamWithCode`, and `diagHWithOracleCode`. -/
def transferSubImpl_of_t5 (baseLib : List MiniInstr) (T : TransferLink.TVT5Input baseLib) :
    Prog2Glue.TransferSubImpl :=
  let pre := tvPreLib baseLib T; let offs := tvPreOffs baseLib T
  let dLib0 := DiagRAMSubroutines.diagLibOf pre; let dOffs := DiagRAMSubroutines.diagOffsOf pre
  let jsCode := DiagRAMSubroutines.diagCheckJobStreamWithCode offs.offOracle
  let dLib1 := appendSubLib dLib0 jsCode
  let dhCode := DiagRAMSubroutines.diagHWithOracleCode coreOffs dOffs dLib0.length
  let dLib2 := appendSubLib dLib1 dhCode
  have heCorePre : CodeExtends coreLib pre :=
    codeExtends_trans codeExtends_coreLib_fieldLib
      (codeExtends_trans codeExtends_fieldLib_cmnLib
        (codeExtends_trans codeExtends_cmnLib_bstarLib
          (codeExtends_trans codeExtends_bstarLib_t3Lib
            (codeExtends_trans T.hRoot (codeExtends_base_tvPreLib baseLib T)))))
  have hePre0 := DiagRAMSubroutines.codeExtends_base_diagLibOf pre
  have he01 := codeExtends_appendSubLib dLib0 jsCode
  have he12 := codeExtends_appendSubLib dLib1 dhCode
  have he02 := codeExtends_trans he01 he12; have hePre1 := codeExtends_trans hePre0 he01
  have hePre2 := codeExtends_trans hePre0 he02
  transferSubImpl_of_diagH baseLib T dLib2 hePre2 dhCode dLib1.length
    (fun cfg a => DiagRAMSubroutines.diagHMem (a.getD 0 0) (TransferMode.tvOracleMem cfg.M))
    (fun cfg a => DiagRAMSubroutines.diagHTime (a.getD 0 0) (TransferMode.tvOracleTime cfg.M))
    (fun cfg dataBits witBits _ _ =>
      let certs := TransferMode.tvMainJobCerts cfg dataBits witBits
      let hOracle1 := tvOracle_spec_in_diagLib baseLib T hePre1 cfg dataBits witBits certs
      let hJS1 := DiagRAMSubroutines.diagCheckJobStreamWith_spec
        (appendSubLib_len_le dLib0 jsCode) miniRelocatesTo_append_right
        TransferMode.certsCtxOk_mono (fun _ _ _ _ _ => le_rfl) (fun _ _ _ _ _ => le_rfl) hOracle1
      DiagRAMSubroutines.diagHWithOracle_spec
        (appendSubLib_len_le dLib1 dhCode) miniRelocatesTo_append_right
        (coreSpecs_mono_lib (codeExtends_trans heCorePre hePre2)
          (coreSpecs_coreLib cfg dataBits witBits))
        (DiagRAMSubroutines.diagSpecs_mono_lib he02
          (DiagRAMSubroutines.diagSpecs_diagLibOf heCorePre cfg dataBits witBits))
        TransferMode.certsCtxOk_mono (miniSubSpec_mono_lib he12 hJS1))
    (fun cfg _ hM => diagHMem_tvOracle_le (M := cfg.M) hM)
    (fun cfg _ hM => diagHTime_tvOracle_le (M := cfg.M) hM)

/-- End-to-end `TransferProg2SimHyp computationLangs` from any `TVT5Input baseLib`. -/
theorem transferProg2SimHyp_of_t5 (baseLib : List MiniInstr) (T : TransferLink.TVT5Input baseLib) :
    TransferProg2SimHyp computationLangs :=
  Prog2Glue.transferProg2SimHyp_of_subImpl (transferSubImpl_of_t5 baseLib T)

/-- End-to-end `programsFitInL` Part 2 from any `TVT5Input baseLib`. -/
theorem programsFitInL_of_t5 (baseLib : List MiniInstr) (T : TransferLink.TVT5Input baseLib) :
    ∃ N₂ : ℕ, ∀ N ≥ N₂, ∀ s : ℕ,
      ModelTransfer.B2SizeLe (L_NP N) s →
      ModelTransfer.B2SizeLe (computationLangs.transferB (dataLen N)) (s + 1) :=
  programsFitInL_part2_of_prog2_sim (transferProg2SimHyp_of_t5 baseLib T)

end Linking

end Superlinear.ComputationBridge.TransferDiagLink
