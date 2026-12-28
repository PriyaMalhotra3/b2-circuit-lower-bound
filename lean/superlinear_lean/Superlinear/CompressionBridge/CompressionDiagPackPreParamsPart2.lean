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

public import Superlinear.CompressionBridge.CompressionDiagPackPreParamsPart1

/-!
# Compression-to-Diag Parameter Builders for `canonPack` Moves 1–4 (Part 2)

Re-exports `CompressionDiagPackPreParamsPart1` and defines `hBuildPackSt3Params` (Move 3,
`canonPackSt3` / `hBuildRefine`) and its correctness and syntactic lemmas.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

section MemStmtDiag

/-! ### §7: `hBuildPackSt3Params` (`canonPackSt3` / `hBuildRefine`) -/

/-- Prologue of `hBuildPackSt3Params`: computes sizes and allocates `fineHdr`, `arcIn`, `idPool`. -/
def packPreSt3Prologue (m : ℕ) : MemStmt :=
  mSeqList
    [ packPre_hGeomSizes m,
      hAssign dvAux0 (eMul (eV dvWorkF) (eC (lanePackQ (2 ^ m)))),
      hAssign dvP2 (eLoad (eV dvCurFg)),
      hAssign dvAux1 (eLoad (eAdd (eV dvCurFg) (eC 1))),
      hAssign dvAux2 (eLoad (eAdd (eV dvCurFg) (eC 3))),
      hAssign dvAux3 (eSub (eV dvAux1) (eV dvWorkF)),
      hAssign dvTmpD (eAdd (eV dvAux0) (eV dvAux3)),
      hAssign dvWorkA (eV dvHeap),
      hAssign dvWorkC (eAdd (eV dvWorkA) (eMul (eV dvAux1) (eC 2))),
      hAssign dvP0 (eAdd (eV dvWorkC) (eMul (eV dvTmpD) (eC 3))),
      hAssign dvHeap (eAdd (eV dvP0) (eV dvTmpD)) ]

/-- Pass 1 of `hBuildPackSt3Params`: fills `idPool[e] := e` for `e < numA3`. -/
def packPreSt3Pass1 : MemStmt :=
  hForRange dvI dvIBnd (eC 0) (eV dvTmpD)
    (hStore (eAdd (eV dvP0) (eV dvI)) (eV dvI))

/-- Inner loop of Pass 2 of `hBuildPackSt3Params`: emits `Q` piece rows of one bundle. -/
def packPreSt3Pass2Inner (m : ℕ) : MemStmt :=
  hForRange dvJ dvJBnd (eC 0) (eC (lanePackQ (2 ^ m)))
    (mSeqList
      [ hAssign dvTmp2 (eAdd (eV dvTmp1) (eV dvJ)),
        hAssign dvTmp8 (eUlt (eV dvJ) (eV dvTmp7)),
        hAssign dvTmp8 (eAdd (eV dvTmp6) (eV dvTmp8)),
        hAssign dvTmp2 (eAdd (eV dvWorkC) (eMul (eV dvTmp2) (eC 3))),
        hStoreTriple (eV dvTmp2) (eV dvTmp3) (eV dvTmp4) (eV dvTmp8) ])

/-- Pass 2 of `hBuildPackSt3Params`: fills `fineHdr` and `arcIn` for all `numB` bundles. -/
def packPreSt3Pass2 (m : ℕ) : MemStmt :=
  hForRange dvI dvIBnd (eC 0) (eV dvWorkF)
    (mSeqList
      [ hAssign dvTmp1 (eMul (eV dvI) (eC (lanePackQ (2 ^ m)))),
        hAssign dvTmp2 (eAdd (eV dvWorkA) (eMul (eV dvI) (eC 2))),
        hAssign dvTmp3 (eAdd (eV dvP0) (eV dvTmp1)),
        hStorePair (eV dvTmp2) (eV dvTmp3) (eC (lanePackQ (2 ^ m))),
        hAssign dvTmp2 (eAdd (eV dvAux2) (eMul (eV dvI) (eC 3))),
        hAssign dvTmp3 (eLoad (eV dvTmp2)),
        hAssign dvTmp4 (eLoad (eAdd (eV dvTmp2) (eC 1))),
        hAssign dvTmp5 (eLoad (eAdd (eV dvTmp2) (eC 2))),
        packPre_hDivModC (lanePackQ (2 ^ m)),
        packPreSt3Pass2Inner m ])

/-- Pass 3 of `hBuildPackSt3Params`: fills `fineHdr` and `arcIn` for all `numNTT` non-TT arcs. -/
def packPreSt3Pass3 : MemStmt :=
  hForRange dvI dvIBnd (eC 0) (eV dvAux3)
    (mSeqList
      [ hAssign dvTmp1 (eAdd (eV dvWorkF) (eV dvI)),
        hAssign dvTmp2 (eAdd (eV dvAux0) (eV dvI)),
        hAssign dvTmp3 (eAdd (eV dvWorkA) (eMul (eV dvTmp1) (eC 2))),
        hAssign dvTmp4 (eAdd (eV dvP0) (eV dvTmp2)),
        hStorePair (eV dvTmp3) (eV dvTmp4) (eC 1),
        hAssign dvTmp3 (eAdd (eV dvAux2) (eMul (eV dvTmp1) (eC 3))),
        hAssign dvTmp4 (eLoad (eV dvTmp3)),
        hAssign dvTmp5 (eLoad (eAdd (eV dvTmp3) (eC 1))),
        hAssign dvTmp6 (eLoad (eAdd (eV dvTmp3) (eC 2))),
        hAssign dvTmp3 (eAdd (eV dvWorkC) (eMul (eV dvTmp2) (eC 3))),
        hStoreTriple (eV dvTmp3) (eV dvTmp4) (eV dvTmp5) (eV dvTmp6) ])

/-- Parameter builder for `canonPackSt3` (`hBuildRefine` along `P.pieceGroup S`, `P.pieceWidth S`).
Reads `dvCurNX`, `dvCurL`, `dvCurFg` (`FGMem` of `canonPackS2`), and `dvHeap`.
Sets `dvP2 := numV1`, `dvTmpD := numA3`, `dvWorkA := fineHdrPtr`, `dvWorkC := arcInPtr`,
`dvHeap := hp0 + 2 * numA2 + 4 * numA3`. -/
def hBuildPackSt3Params (m : ℕ) : MemStmt :=
  mSeqList
    [ packPreSt3Prologue m,
      packPreSt3Pass1,
      packPreSt3Pass2 m,
      packPreSt3Pass3 ]

private def ppr_st3PreClobs : List ℕ :=
  [dvWorkG, dvWorkE, dvWorkF, dvAux0, dvP2, dvAux1, dvAux2, dvAux3,
   dvTmpD, dvWorkA, dvWorkC, dvP0, dvHeap]

private def ppr_st3P2IClobs : List ℕ := [dvJ, dvJBnd, dvTmp2, dvTmp8]

private def ppr_st3P2Clobs : List ℕ :=
  [dvI, dvIBnd, dvJ, dvJBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8]

private def ppr_st3P3Clobs : List ℕ :=
  [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6]

/-- Scalar slots clobbered by `hBuildPackSt3Params`. -/
def packPreSt3Clobs : List ℕ :=
  [dvHeap, dvP0, dvP2, dvTmpD, dvWorkA, dvWorkC, dvWorkE, dvWorkF, dvWorkG,
   dvAux0, dvAux1, dvAux2, dvAux3, dvI, dvIBnd, dvJ, dvJBnd,
   dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8]

/-- Every slot in `packPreSt3Clobs` lies in `[32, 300)`. -/
lemma packPreSt3Clobs_bounds : ∀ x ∈ packPreSt3Clobs, 32 ≤ x ∧ x < 300 := by decide

/-- `packPreSt3Clobs` is disjoint from all persistent scalar slots. -/
lemma packPreSt3Clobs_disjoint :
    ∀ x ∈ packPreSt3Clobs, packPreIsPersistent x = false := by decide

/-- Heap-word upper bound for `hBuildPackSt3Params m`. -/
def packPreSt3HeapSz (m nX L'' : ℕ) : ℕ :=
  2 * packPreNumB m nX L'' + 4 * packPreNumP m nX L'' + 6 * packPreNumA0 m nX L''

/-- Microstep fuel bound for `hBuildPackSt3Params m`. -/
def packPreSt3Cost (m nX L'' w : ℕ) : ℕ :=
  (packPreNumB m nX L'' + packPreNumP m nX L'' + packPreNumA0 m nX L'') * (400 * w + 3000) +
    (200 * w + 2500)

/-- `AllSlotsLt` for `hBuildPackSt3Params`. -/
lemma hBuildPackSt3Params_allSlotsLt (w m : ℕ) (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w) :
    (hBuildPackSt3Params m).AllSlotsLt (2 ^ w) := by
  have hG := packPre_hGeomSizes_slt w m h32 h300
  have hD := packPre_hDivModC_slt w (lanePackQ (2 ^ m)) h32 h300
  dsimp only [hBuildPackSt3Params, packPreSt3Prologue, packPreSt3Pass1, packPreSt3Pass2,
    packPreSt3Pass2Inner, packPreSt3Pass3, mSeqList]
  repeat' first
    | with_reducible apply packPre_seq_slt
    | with_reducible exact hG
    | with_reducible exact hD
    | (with_reducible apply packPre_assign_slt h32 h300) <;> rfl
    | (with_reducible apply packPre_store_slt h32 h300) <;> rfl
    | (with_reducible apply packPre_pair_slt h32 h300) <;> rfl
    | (with_reducible apply packPre_triple_slt h32 h300) <;> rfl
    | (with_reducible apply packPre_for_slt h32 h300); rfl; rfl; rfl; rfl; rfl; rfl

/-- `maxConst` bound for `hBuildPackSt3Params`. -/
lemma hBuildPackSt3Params_maxConst {Bnd : ℕ} (m : ℕ) (hJ : lanePackJ (2 ^ m) < Bnd) :
    (hBuildPackSt3Params m).maxConst < Bnd := by
  have h12 : 12 < Bnd := lt_trans (packColor_twelve_lt_lanePackJ m) hJ
  have h0 : 0 < Bnd := by omega
  have h1 : 1 < Bnd := by omega
  have h2 : 2 < Bnd := by omega
  have hQ : lanePackQ (2 ^ m) < Bnd := lt_trans (packPre_Q_lt_J m) hJ
  have hG := packPre_hGeomSizes_mc m hJ
  have hD := packPre_hDivModC_mc (lanePackQ (2 ^ m)) h12 hQ
  dsimp only [hBuildPackSt3Params, packPreSt3Prologue, packPreSt3Pass1, packPreSt3Pass2,
    packPreSt3Pass2Inner, packPreSt3Pass3, mSeqList]
  repeat' first
    | with_reducible apply packPre_seq_mc
    | with_reducible exact hG
    | with_reducible exact hD
    | with_reducible apply packPre_assign_mc
    | with_reducible apply packPre_store_mc
    | with_reducible apply hStorePair_maxConst h1
    | with_reducible apply hStoreTriple_maxConst h2
    | with_reducible apply packPre_for_mc h1
    | with_reducible apply packPre_emc_bin
    | with_reducible apply packPre_emc_load
    | with_reducible exact packPre_emc_var h0
    | with_reducible exact packPre_emc_const hQ
    | (with_reducible apply packPre_emc_small h12); rfl

/-- `NoStoreOut` for `hBuildPackSt3Params`. -/
lemma hBuildPackSt3Params_noStoreOut (m : ℕ) :
    (hBuildPackSt3Params m).NoStoreOut = true := by
  have hG := packPre_hGeomSizes_nso m
  have hD := packPre_hDivModC_nso (lanePackQ (2 ^ m))
  dsimp only [hBuildPackSt3Params, packPreSt3Prologue, packPreSt3Pass1, packPreSt3Pass2,
    packPreSt3Pass2Inner, packPreSt3Pass3, mSeqList]
  repeat' first
    | with_reducible apply packPre_seq_nso
    | with_reducible exact hG
    | with_reducible exact hD
    | with_reducible apply hForRange_noStoreOut
    | with_reducible exact hAssign_noStoreOut _ _
    | with_reducible exact hStore_noStoreOut _ _
    | with_reducible exact hStorePair_noStoreOut _ _ _
    | with_reducible exact hStoreTriple_noStoreOut _ _ _ _

private lemma ppr_st3_prologue {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {m nX L L'' fgPtr aTbl numV1 numNTT hp0 : ℕ} {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hL : L = lanePackBits m + L'') (h2L : 2 ^ L < 2 ^ w)
    (hfg300 : 300 ≤ fgPtr) (hfg4 : fgPtr + 4 ≤ hp0)
    (hEnd : hp0 + 2 * (packPreNumB m nX L'' + numNTT) +
      4 * (packPreNumP m nX L'' + numNTT) < 2 ^ w)
    (hNX : wm dvCurNX = nX) (hLm : wm dvCurL = L)
    (hFg : wm dvCurFg = fgPtr) (hHp : wm dvHeap = hp0)
    (hf0 : wm fgPtr = numV1) (hf1 : wm (fgPtr + 1) = packPreNumB m nX L'' + numNTT)
    (hf3 : wm (fgPtr + 3) = aTbl) :
    let numB := packPreNumB m nX L''
    let numP := packPreNumP m nX L''
    let numA2 := numB + numNTT
    let numA3 := numP + numNTT
    let arcIn := hp0 + 2 * numA2
    let idP := arcIn + 3 * numA3
    packPre_Runs w R A u Dc (packPreSt3Prologue m) wm (198 * w + 1820)
      (fun wm' =>
        wm' dvWorkF = numB ∧ wm' dvAux0 = numP ∧ wm' dvP2 = numV1 ∧
        wm' dvAux2 = aTbl ∧ wm' dvAux3 = numNTT ∧ wm' dvTmpD = numA3 ∧
        wm' dvWorkA = hp0 ∧ wm' dvWorkC = arcIn ∧ wm' dvP0 = idP ∧
        wm' dvHeap = idP + numA3 ∧
        packPre_Fr ppr_st3PreClobs (fun _ => False) wm wm') := by
  intro numB numP numA2 numA3 arcIn idP
  obtain ⟨_, _, _, _, _, _, _, hJh, _⟩ := packPre_L_bounds hL h2L
  have hQh : lanePackQ (2 ^ m) < 2 ^ (w - 1) := lt_trans (packPre_Q_lt_J m) hJh
  have hB_w : numB < 2 ^ w := by dsimp only [numB]; omega
  have hP_w : numB * lanePackQ (2 ^ m) < 2 ^ w := by
    change numP < 2 ^ w; dsimp only [numP]; omega
  have hEnd' : idP + numA3 < 2 ^ w := by
    dsimp only [idP, arcIn, numA2, numA3, numB, numP]; omega
  dsimp only [packPreSt3Prologue, mSeqList]
  refine packPre_runs_le ?_ (le_of_eq (by ring) :
    480 + ((66 * w + 150) + (80 + (140 + (140 + (120 + (120 + (50 +
      ((66 * w + 210) + ((66 * w + 210) + 120))))))))) ≤ 198 * w + 1820)
  refine packPre_runs_seq hw hwm (packPre_eval_hGeomSizes hw hwm hL h2L hB_w hNX hLm)
    fun w1 hw1 ⟨_, _, h1F, fr1⟩ => ?_
  have g1 : packPre_Fr ppr_st3PreClobs (fun _ => False) wm w1 :=
    packPre_fr_mono fr1 rfl (fun _ h => h)
  refine packPre_runs_seq hw hw1
    (packPre_r_a_mul_c hw dvAux0 dvWorkF (lanePackQ (2 ^ m)) rfl hw1 h1F hQh hP_w)
    fun w2 hw2 ⟨v2, f2⟩ => ?_
  have g2 := packPre_fr_reg g1 f2 rfl
  refine packPre_runs_seq hw hw2
    (packPre_r_a_load_v hw dvP2 dvCurFg rfl hw2 (packPre_fr_getR0 g2 rfl hFg) (by omega)
      ((packPre_fr_getH g2 rfl hfg300 id).trans hf0))
    fun w3 hw3 ⟨v3, f3⟩ => ?_
  have g3 := packPre_fr_reg g2 f3 rfl
  refine packPre_runs_seq hw hw3
    (packPre_r_a_load_add_c hw dvAux1 dvCurFg 1 rfl hw3 (packPre_fr_getR0 g3 rfl hFg)
      (by omega) (by omega) ((packPre_fr_getH g3 rfl (by omega) id).trans hf1))
    fun w4 hw4 ⟨v4, f4⟩ => ?_
  have g4 := packPre_fr_reg g3 f4 rfl
  refine packPre_runs_seq hw hw4
    (packPre_r_a_load_add_c hw dvAux2 dvCurFg 3 rfl hw4 (packPre_fr_getR0 g4 rfl hFg)
      (by omega) (by omega) ((packPre_fr_getH g4 rfl (by omega) id).trans hf3))
    fun w5 hw5 ⟨v5, f5⟩ => ?_
  have g5 := packPre_fr_reg g4 f5 rfl
  have h5F : w5 dvWorkF = numB :=
    packPre_keep f5 rfl (packPre_keep f4 rfl (packPre_keep f3 rfl (packPre_keep f2 rfl h1F)))
  have h5A0 : w5 dvAux0 = numP :=
    packPre_keep f5 rfl (packPre_keep f4 rfl (packPre_keep f3 rfl v2))
  have h5P2 : w5 dvP2 = numV1 := packPre_keep f5 rfl (packPre_keep f4 rfl v3)
  have h5A1 : w5 dvAux1 = numA2 := packPre_keep f5 rfl v4
  refine packPre_runs_seq hw hw5
    (packPre_r_a_sub_v hw dvAux3 dvAux1 dvWorkF rfl rfl hw5 h5A1 h5F
      (Nat.le_add_right numB numNTT))
    fun w6 hw6 ⟨v6, f6⟩ => ?_
  have v6' : w6 dvAux3 = numNTT := by rw [v6]; exact Nat.add_sub_cancel_left numB numNTT
  have g6 := packPre_fr_reg g5 f6 rfl
  refine packPre_runs_seq hw hw6
    (packPre_r_a_add_v hw dvTmpD dvAux0 dvAux3 rfl rfl hw6 (packPre_keep f6 rfl h5A0) v6'
      (by dsimp only [idP, arcIn, numA3] at hEnd'; omega))
    fun w7 hw7 ⟨v7, f7⟩ => ?_
  have g7 := packPre_fr_reg g6 f7 rfl
  have h7Hp : w7 dvHeap = hp0 :=
    packPre_keep f7 rfl (packPre_keep f6 rfl (packPre_keep f5 rfl (packPre_keep f4 rfl
      (packPre_keep f3 rfl (packPre_keep f2 rfl (packPre_fr_getR0 fr1 rfl hHp))))))
  refine packPre_runs_seq hw hw7 (packPre_r_a_v hw dvWorkA dvHeap rfl hw7 h7Hp)
    fun w8 hw8 ⟨v8, f8⟩ => ?_
  have g8 := packPre_fr_reg g7 f8 rfl
  have h8A1 : w8 dvAux1 = numA2 :=
    packPre_keep f8 rfl (packPre_keep f7 rfl (packPre_keep f6 rfl h5A1))
  refine packPre_runs_seq hw hw8
    (packPre_r_a_add_mul_c hw dvWorkC dvWorkA dvAux1 2 rfl rfl (by decide) hw8 v8 h8A1
      (by dsimp only [idP, arcIn] at hEnd'; omega))
    fun w9 hw9 ⟨v9, f9⟩ => ?_
  have g9 := packPre_fr_reg g8 f9 rfl
  have h9TD : w9 dvTmpD = numA3 := packPre_keep f9 rfl (packPre_keep f8 rfl v7)
  refine packPre_runs_seq hw hw9
    (packPre_r_a_add_mul_c hw dvP0 dvWorkC dvTmpD 3 rfl rfl (by decide) hw9 v9 h9TD
      (by dsimp only [idP] at hEnd'; omega))
    fun w10 hw10 ⟨v10, f10⟩ => ?_
  have g10 := packPre_fr_reg g9 f10 rfl
  refine packPre_runs_post
    (packPre_r_a_add_v hw dvHeap dvP0 dvTmpD rfl rfl hw10 v10 (packPre_keep f10 rfl h9TD) hEnd')
    fun w11 ⟨v11, f11⟩ => ?_
  have t5 : packPre_Fr [dvAux3, dvTmpD, dvWorkA, dvWorkC, dvP0, dvHeap] (fun _ => False) w5 w11 :=
    packPre_fr_reg (packPre_fr_reg (packPre_fr_reg (packPre_fr_reg (packPre_fr_reg
      (packPre_fr_reg (packPre_fr_refl _ _ w5) f6 rfl) f7 rfl) f8 rfl) f9 rfl) f10 rfl) f11 rfl
  exact ⟨packPre_fr_getR0 t5 rfl h5F, packPre_fr_getR0 t5 rfl h5A0,
    packPre_fr_getR0 t5 rfl h5P2, packPre_fr_getR0 t5 rfl v5,
    packPre_keep f11 rfl (packPre_keep f10 rfl (packPre_keep f9 rfl
      (packPre_keep f8 rfl (packPre_keep f7 rfl v6')))),
    packPre_keep f11 rfl (packPre_keep f10 rfl h9TD),
    packPre_keep f11 rfl (packPre_keep f10 rfl (packPre_keep f9 rfl v8)),
    packPre_keep f11 rfl (packPre_keep f10 rfl v9),
    packPre_keep f11 rfl v10, v11, packPre_fr_reg g10 f11 rfl⟩

private lemma ppr_st3_pass1 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {idP numA3 : ℕ} {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hid300 : 300 ≤ idP) (hid_w : idP + numA3 < 2 ^ w)
    (hP0 : wm dvP0 = idP) (hTD : wm dvTmpD = numA3) :
    packPre_Runs w R A u Dc packPreSt3Pass1 wm (150 + numA3 * (150 + 174))
      (fun wm' =>
        (∀ e, e < numA3 → wm' (idP + e) = e) ∧
        packPre_Fr [dvI, dvIBnd] (fun x => idP ≤ x ∧ x < idP + numA3) wm wm') := by
  let mod : ℕ → Prop := fun x => idP ≤ x ∧ x < idP + numA3
  have hm300 : ∀ x, mod x → 300 ≤ x := fun _ h => le_trans hid300 h.1
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun k wk =>
    (∀ e, e < k → wk (idP + e) = e) ∧ packPre_Fr [dvI, dvIBnd] mod wm wk
  refine packPre_r_for0_v hw dvI dvIBnd dvTmpD _ numA3 150 hwm rfl rfl rfl rfl rfl hTD
    (hStore_noStoreOut _ _) Inv
    (fun k wa wb he ⟨h1, h2⟩ =>
      ⟨fun e he' => (packPre_he_heap he rfl rfl (by omega)).trans (h1 e he'),
        packPre_he_fr he rfl rfl h2⟩)
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), packPre_fr_refl _ _ wm⟩
    (fun k hk wk hwk hki hkb ⟨hprev, hfr⟩ => ?_)
  refine packPre_runs_post
    (packPre_r_s_add_v_v hw dvP0 dvI dvI rfl rfl rfl hwk
      (packPre_fr_getR hfr hm300 rfl hP0) hki (by omega) hki)
    fun w1 ⟨v1, f1⟩ => ?_
  refine ⟨packPre_keepM f1 (by omega) rfl hki, packPre_keepM f1 (by omega) rfl hkb,
    fun e he' => ?_, packPre_fr_mem hfr f1 ⟨by omega, by omega⟩⟩
  by_cases hlt : e < k
  · exact (f1 _ (by omega) (by omega)).trans (hprev e hlt)
  · have : e = k := by omega
    subst this; exact v1

private lemma ppr_st3_pass2_inner {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (m : ℕ) {arcIn base src dst bw : ℕ} {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hQ_w : lanePackQ (2 ^ m) < 2 ^ w) (hbw_w : bw < 2 ^ w)
    (hai300 : 300 ≤ arcIn) (hai_w : arcIn + 3 * (base + lanePackQ (2 ^ m)) < 2 ^ w)
    (hWC : wm dvWorkC = arcIn) (hT1 : wm dvTmp1 = base)
    (hT3 : wm dvTmp3 = src) (hT4 : wm dvTmp4 = dst)
    (hT6 : wm dvTmp6 = bw / lanePackQ (2 ^ m)) (hT7 : wm dvTmp7 = bw % lanePackQ (2 ^ m)) :
    let Q := lanePackQ (2 ^ m)
    packPre_Runs w R A u Dc (packPreSt3Pass2Inner m) wm (150 + Q * (66 * w + 930 + 174))
      (fun wm' =>
        (∀ q : Fin Q,
          wm' (arcIn + 3 * (base + q.val)) = src ∧
          wm' (arcIn + 3 * (base + q.val) + 1) = dst ∧
          wm' (arcIn + 3 * (base + q.val) + 2) = Compression.nearlyEqualSplit bw Q q) ∧
        packPre_Fr ppr_st3P2IClobs
          (fun x => arcIn + 3 * base ≤ x ∧ x < arcIn + 3 * (base + Q)) wm wm') := by
  intro Q
  let mod : ℕ → Prop := fun x => arcIn + 3 * base ≤ x ∧ x < arcIn + 3 * (base + Q)
  have hm300 : ∀ x, mod x → 300 ≤ x := fun _ h => by dsimp only [mod] at h; omega
  have hQ0 : 0 < Q := packPre_Q_pos m
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun k wk =>
    (∀ q : Fin Q, q.val < k →
      wk (arcIn + 3 * (base + q.val)) = src ∧
      wk (arcIn + 3 * (base + q.val) + 1) = dst ∧
      wk (arcIn + 3 * (base + q.val) + 2) = Compression.nearlyEqualSplit bw Q q) ∧
    packPre_Fr ppr_st3P2IClobs mod wm wk
  have hNS : (mSeqList
      [ hAssign dvTmp2 (eAdd (eV dvTmp1) (eV dvJ)),
        hAssign dvTmp8 (eUlt (eV dvJ) (eV dvTmp7)),
        hAssign dvTmp8 (eAdd (eV dvTmp6) (eV dvTmp8)),
        hAssign dvTmp2 (eAdd (eV dvWorkC) (eMul (eV dvTmp2) (eC 3))),
        hStoreTriple (eV dvTmp2) (eV dvTmp3) (eV dvTmp4) (eV dvTmp8) ]).NoStoreOut = true := by
    dsimp only [mSeqList]
    repeat' first
      | with_reducible apply packPre_seq_nso
      | with_reducible exact hAssign_noStoreOut _ _
      | with_reducible exact hStoreTriple_noStoreOut _ _ _ _
  refine packPre_runs_post
    (packPre_r_for0_c hw dvJ dvJBnd Q _ (66 * w + 930) hwm rfl rfl rfl hQ_w hNS Inv
      (fun k wa wb he ⟨h1, h2⟩ =>
        ⟨fun q hq => by
          obtain ⟨a0, a1, a2⟩ := h1 q hq
          exact ⟨(packPre_he_heap he rfl rfl (by omega)).trans a0,
            (packPre_he_heap he rfl rfl (by omega)).trans a1,
            (packPre_he_heap he rfl rfl (by omega)).trans a2⟩,
          packPre_he_fr he rfl rfl h2⟩)
      ⟨fun _ h => absurd h (Nat.not_lt_zero _), packPre_fr_refl _ _ wm⟩
      (fun k hk wk hwk hkj hkb ⟨hprev, hfr⟩ => ?_))
    (fun wm' ⟨h1, h2⟩ => ⟨fun q => h1 q q.isLt, h2⟩)
  have hpw_w : bw / Q + (if k < bw % Q then 1 else 0) < 2 ^ w := by
    have hdm : Q * (bw / Q) + bw % Q = bw := Nat.div_add_mod bw Q
    have hle : bw / Q ≤ Q * (bw / Q) := Nat.le_mul_of_pos_left _ hQ0
    split_ifs with h <;> omega
  dsimp only [mSeqList]
  refine packPre_runs_le ?_
    (le_of_eq (by ring) : 120 + (120 + (120 + ((66 * w + 210) + 360))) ≤ 66 * w + 930)
  refine packPre_runs_seq hw hwk
    (packPre_r_a_add_v hw dvTmp2 dvTmp1 dvJ rfl rfl hwk
      (packPre_fr_getR hfr hm300 rfl hT1) hkj (by omega))
    fun w1 hw1 ⟨v1, f1⟩ => ?_
  have g1 := packPre_fr_reg hfr f1 rfl
  refine packPre_runs_seq hw hw1
    (packPre_r_a_ult_v hw dvTmp8 dvJ dvTmp7 rfl rfl hw1
      (packPre_keep f1 rfl hkj) (packPre_fr_getR g1 hm300 rfl hT7))
    fun w2 hw2 ⟨v2, f2⟩ => ?_
  have g2 := packPre_fr_reg g1 f2 rfl
  refine packPre_runs_seq hw hw2
    (packPre_r_a_add_v hw dvTmp8 dvTmp6 dvTmp8 rfl rfl hw2
      (packPre_fr_getR g2 hm300 rfl hT6) v2 hpw_w)
    fun w3 hw3 ⟨v3, f3⟩ => ?_
  have g3 := packPre_fr_reg g2 f3 rfl
  refine packPre_runs_seq hw hw3
    (packPre_r_a_add_mul_c hw dvTmp2 dvWorkC dvTmp2 3 rfl rfl (by decide) hw3
      (packPre_fr_getR g3 hm300 rfl hWC) (packPre_keep f3 rfl (packPre_keep f2 rfl v1))
      (by omega))
    fun w4 hw4 ⟨v4, f4⟩ => ?_
  have g4 := packPre_fr_reg g3 f4 rfl
  let row := arcIn + 3 * (base + k)
  refine packPre_runs_post
    (packPre_r_triple_vvv hw dvTmp2 dvTmp3 dvTmp4 dvTmp8 rfl rfl rfl rfl hw4 v4
      (by omega) (by omega) (packPre_fr_getR g4 hm300 rfl hT3)
      (packPre_fr_getR g4 hm300 rfl hT4) (packPre_keep f4 rfl v3))
    fun w5 ⟨u0, u1, u2, fr5⟩ => ?_
  have hm5 : ∀ x, row ≤ x ∧ x < row + 3 → 300 ≤ x := fun _ h => by dsimp only [row] at h; omega
  have r14 : packPre_Fr [dvTmp2, dvTmp8] (fun _ => False) wk w4 :=
    packPre_fr_reg (packPre_fr_reg (packPre_fr_reg
      (packPre_fr_reg (packPre_fr_refl _ _ wk) f1 rfl) f2 rfl) f3 rfl) f4 rfl
  refine ⟨packPre_fr_getR fr5 hm5 rfl (packPre_fr_getR0 r14 rfl hkj),
    packPre_fr_getR fr5 hm5 rfl (packPre_fr_getR0 r14 rfl hkb),
    fun q hq => ?_,
    packPre_fr_trans g4 fr5 rfl (fun _ h => by dsimp only [mod]; omega)⟩
  by_cases hlt : q.val < k
  · obtain ⟨a0, a1, a2⟩ := hprev q hlt
    have hk' : ∀ d < 3, w5 (arcIn + 3 * (base + q.val) + d) =
        wk (arcIn + 3 * (base + q.val) + d) := fun d hd =>
      (packPre_fr_getH fr5 rfl (by omega) (by omega)).trans
        (packPre_fr_getH r14 rfl (by omega) id)
    exact ⟨(hk' 0 (by decide)).trans a0, (hk' 1 (by decide)).trans a1,
      (hk' 2 (by decide)).trans a2⟩
  · have hqk : q.val = k := by omega
    refine ⟨by rw [hqk]; exact u0, by rw [hqk]; exact u1, ?_⟩
    rw [hqk, u2]; dsimp only [Compression.nearlyEqualSplit]; rw [hqk]

private lemma ppr_st3_pass2 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (m : ℕ) {aTbl fineHdr arcIn idP numB : ℕ} {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hQh : lanePackQ (2 ^ m) < 2 ^ (w - 1)) (hQ2 : 2 * lanePackQ (2 ^ m) < 2 ^ w)
    (ha300 : 300 ≤ aTbl) (ha_le : aTbl + 3 * numB ≤ fineHdr)
    (hfh_le : fineHdr + 2 * numB ≤ arcIn)
    (hai_le : arcIn + 3 * (numB * lanePackQ (2 ^ m)) ≤ idP)
    (hid_w : idP + numB * lanePackQ (2 ^ m) < 2 ^ w)
    (hWF : wm dvWorkF = numB) (hWA : wm dvWorkA = fineHdr) (hWC : wm dvWorkC = arcIn)
    (hP0 : wm dvP0 = idP) (hA2 : wm dvAux2 = aTbl) :
    let Q := lanePackQ (2 ^ m)
    let stepC := 390 * w + 2680 + Q * (66 * w + 1104)
    packPre_Runs w R A u Dc (packPreSt3Pass2 m) wm (150 + numB * (stepC + 174))
      (fun wm' =>
        (∀ bi, bi < numB →
          wm' (fineHdr + 2 * bi) = idP + bi * Q ∧
          wm' (fineHdr + 2 * bi + 1) = Q ∧
          ∀ q : Fin Q,
            wm' (arcIn + 3 * (bi * Q + q.val)) = wm (aTbl + 3 * bi) ∧
            wm' (arcIn + 3 * (bi * Q + q.val) + 1) = wm (aTbl + 3 * bi + 1) ∧
            wm' (arcIn + 3 * (bi * Q + q.val) + 2) =
              Compression.nearlyEqualSplit (wm (aTbl + 3 * bi + 2)) Q q) ∧
        packPre_Fr ppr_st3P2Clobs
          (fun x => (fineHdr ≤ x ∧ x < fineHdr + 2 * numB) ∨
            (arcIn ≤ x ∧ x < arcIn + 3 * (numB * Q))) wm wm') := by
  intro Q stepC
  change arcIn + 3 * (numB * Q) ≤ idP at hai_le
  change idP + numB * Q < 2 ^ w at hid_w
  have hQ0 : 0 < Q := packPre_Q_pos m
  have hQ_w : Q < 2 ^ w := by omega
  let mod : ℕ → Prop := fun x =>
    (fineHdr ≤ x ∧ x < fineHdr + 2 * numB) ∨ (arcIn ≤ x ∧ x < arcIn + 3 * (numB * Q))
  have hm300 : ∀ x, mod x → 300 ≤ x := fun _ h => by
    dsimp only [mod] at h; rcases h with h | h <;> omega
  let RowOK : (ℕ → ℕ) → ℕ → Prop := fun wk bi =>
    wk (fineHdr + 2 * bi) = idP + bi * Q ∧
    wk (fineHdr + 2 * bi + 1) = Q ∧
    ∀ q : Fin Q,
      wk (arcIn + 3 * (bi * Q + q.val)) = wm (aTbl + 3 * bi) ∧
      wk (arcIn + 3 * (bi * Q + q.val) + 1) = wm (aTbl + 3 * bi + 1) ∧
      wk (arcIn + 3 * (bi * Q + q.val) + 2) =
        Compression.nearlyEqualSplit (wm (aTbl + 3 * bi + 2)) Q q
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun k wk =>
    (∀ bi, bi < k → RowOK wk bi) ∧ packPre_Fr ppr_st3P2Clobs mod wm wk
  have hNS : (mSeqList
      [ hAssign dvTmp1 (eMul (eV dvI) (eC Q)),
        hAssign dvTmp2 (eAdd (eV dvWorkA) (eMul (eV dvI) (eC 2))),
        hAssign dvTmp3 (eAdd (eV dvP0) (eV dvTmp1)),
        hStorePair (eV dvTmp2) (eV dvTmp3) (eC Q),
        hAssign dvTmp2 (eAdd (eV dvAux2) (eMul (eV dvI) (eC 3))),
        hAssign dvTmp3 (eLoad (eV dvTmp2)),
        hAssign dvTmp4 (eLoad (eAdd (eV dvTmp2) (eC 1))),
        hAssign dvTmp5 (eLoad (eAdd (eV dvTmp2) (eC 2))),
        packPre_hDivModC Q,
        packPreSt3Pass2Inner m ]).NoStoreOut = true := by
    have hD := packPre_hDivModC_nso Q
    dsimp only [packPreSt3Pass2Inner, mSeqList]
    repeat' first
      | with_reducible apply packPre_seq_nso
      | with_reducible exact hD
      | with_reducible apply hForRange_noStoreOut
      | with_reducible exact hAssign_noStoreOut _ _
      | with_reducible exact hStorePair_noStoreOut _ _ _
      | with_reducible exact hStoreTriple_noStoreOut _ _ _ _
  refine packPre_r_for0_v hw dvI dvIBnd dvWorkF _ numB stepC hwm rfl rfl rfl rfl rfl hWF hNS Inv
    (fun k wa wb he ⟨h1, h2⟩ =>
      ⟨fun bi hbi => by
        obtain ⟨r0, r1, rq⟩ := h1 bi hbi
        refine ⟨(packPre_he_heap he rfl rfl (by omega)).trans r0,
          (packPre_he_heap he rfl rfl (by omega)).trans r1, fun q => ?_⟩
        obtain ⟨a0, a1, a2⟩ := rq q
        exact ⟨(packPre_he_heap he rfl rfl (by omega)).trans a0,
          (packPre_he_heap he rfl rfl (by omega)).trans a1,
          (packPre_he_heap he rfl rfl (by omega)).trans a2⟩,
        packPre_he_fr he rfl rfl h2⟩)
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), packPre_fr_refl _ _ wm⟩
    (fun bi hbi wk hwk hki hkb ⟨hprev, hfr⟩ => ?_)
  have hbiQ : bi * Q + Q ≤ numB * Q := by
    calc bi * Q + Q = (bi + 1) * Q := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ numB * Q := Nat.mul_le_mul_right Q hbi
  let bodyC : List ℕ :=
    [dvJ, dvJBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8]
  let bmod : ℕ → Prop := fun x =>
    (x = fineHdr + 2 * bi ∨ x = fineHdr + 2 * bi + 1) ∨
      (arcIn + 3 * (bi * Q) ≤ x ∧ x < arcIn + 3 * (bi * Q + Q))
  have hbm300 : ∀ x, bmod x → 300 ≤ x := fun _ h => by
    dsimp only [bmod] at h; rcases h with (rfl | rfl) | h <;> omega
  dsimp only [mSeqList]
  refine packPre_runs_le ?_ (le_of_eq (by dsimp only [stepC]; ring) :
    (66 * w + 150) + ((66 * w + 210) + (120 + (220 + ((66 * w + 210) +
      (80 + (140 + (140 + ((192 * w + 1260) + (150 + Q * (66 * w + 930 + 174)))))))))) ≤ stepC)
  refine packPre_runs_seq hw hwk
    (packPre_r_a_mul_c hw dvTmp1 dvI Q rfl hwk hki hQh (by omega))
    fun w1 hw1 ⟨v1, f1⟩ => ?_
  have b1 := packPre_fr_reg (packPre_fr_refl bodyC bmod wk) f1 rfl
  refine packPre_runs_seq hw hw1
    (packPre_r_a_add_mul_c hw dvTmp2 dvWorkA dvI 2 rfl rfl (by decide) hw1
      (packPre_fr_getR b1 hbm300 rfl (packPre_fr_getR hfr hm300 rfl hWA))
      (packPre_fr_getR b1 hbm300 rfl hki) (by omega))
    fun w2 hw2 ⟨v2, f2⟩ => ?_
  have b2 := packPre_fr_reg b1 f2 rfl
  refine packPre_runs_seq hw hw2
    (packPre_r_a_add_v hw dvTmp3 dvP0 dvTmp1 rfl rfl hw2
      (packPre_fr_getR b2 hbm300 rfl (packPre_fr_getR hfr hm300 rfl hP0))
      (packPre_keep f2 rfl v1) (by omega))
    fun w3 hw3 ⟨v3, f3⟩ => ?_
  have b3 := packPre_fr_reg b2 f3 rfl
  refine packPre_runs_seq hw hw3
    (packPre_r_pair_vc hw dvTmp2 dvTmp3 Q rfl rfl hw3 (packPre_keep f3 rfl v2)
      (by omega) (by omega) v3 hQ_w)
    fun w4 hw4 ⟨u0, u1, fp4⟩ => ?_
  have b4 := packPre_fr_trans b3 fp4 rfl (fun _ h => Or.inl h)
  refine packPre_runs_seq hw hw4
    (packPre_r_a_add_mul_c hw dvTmp2 dvAux2 dvI 3 rfl rfl (by decide) hw4
      (packPre_fr_getR b4 hbm300 rfl (packPre_fr_getR hfr hm300 rfl hA2))
      (packPre_fr_getR b4 hbm300 rfl hki) (by omega))
    fun w5 hw5 ⟨v5, f5⟩ => ?_
  have b5 := packPre_fr_reg b4 f5 rfl
  have ha_rd : ∀ (wx : ℕ → ℕ), packPre_Fr bodyC bmod wk wx → ∀ d < 3,
      wx (aTbl + 3 * bi + d) = wm (aTbl + 3 * bi + d) := fun wx hbx d hd =>
    (packPre_fr_getH hbx rfl (by omega) (by dsimp only [bmod]; omega)).trans
      (packPre_fr_getH hfr rfl (by omega) (by dsimp only [mod]; omega))
  refine packPre_runs_seq hw hw5
    (packPre_r_a_load_v hw dvTmp3 dvTmp2 rfl hw5 v5 (by omega) (ha_rd w5 b5 0 (by decide)))
    fun w6 hw6 ⟨v6, f6⟩ => ?_
  have b6 := packPre_fr_reg b5 f6 rfl
  refine packPre_runs_seq hw hw6
    (packPre_r_a_load_add_c hw dvTmp4 dvTmp2 1 rfl hw6 (packPre_keep f6 rfl v5)
      (by omega) (by omega) (ha_rd w6 b6 1 (by decide)))
    fun w7 hw7 ⟨v7, f7⟩ => ?_
  have b7 := packPre_fr_reg b6 f7 rfl
  refine packPre_runs_seq hw hw7
    (packPre_r_a_load_add_c hw dvTmp5 dvTmp2 2 rfl hw7
      (packPre_keep f7 rfl (packPre_keep f6 rfl v5)) (by omega) (by omega)
      (ha_rd w7 b7 2 (by decide)))
    fun w8 hw8 ⟨v8, f8⟩ => ?_
  have b8 := packPre_fr_reg b7 f8 rfl
  refine packPre_runs_seq hw hw8
    (packPre_eval_hDivModC hw Q hw8 hQ0 hQ2 v8)
    fun w9 hw9 ⟨vq, vr, fd9⟩ => ?_
  have b9 := packPre_fr_trans b8 fd9 rfl (fun _ h => h.elim)
  have h49 : packPre_Fr [dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8]
      (fun _ => False) w4 w9 :=
    packPre_fr_trans (packPre_fr_reg (packPre_fr_reg (packPre_fr_reg
      (packPre_fr_reg (packPre_fr_refl _ _ w4) f5 rfl) f6 rfl) f7 rfl) f8 rfl)
      fd9 rfl (fun _ h => h)
  have h4T1 : w4 dvTmp1 = bi * Q :=
    packPre_fr_getR fp4 (fun _ h => by rcases h with rfl | rfl <;> omega) rfl
      (packPre_keep f3 rfl (packPre_keep f2 rfl v1))
  refine packPre_runs_post
    (ppr_st3_pass2_inner hw m hw9 hQ_w (hwm (aTbl + 3 * bi + 2)) (by omega) (by omega)
      (packPre_fr_getR b9 hbm300 rfl (packPre_fr_getR hfr hm300 rfl hWC))
      (packPre_fr_getR0 h49 rfl h4T1)
      (packPre_fr_getR0 fd9 rfl (packPre_keep f8 rfl (packPre_keep f7 rfl v6)))
      (packPre_fr_getR0 fd9 rfl (packPre_keep f8 rfl v7))
      vq vr)
    fun w10 ⟨hin, fi10⟩ => ?_
  have b10 := packPre_fr_trans b9 fi10 rfl (fun _ h => Or.inr h)
  refine ⟨packPre_fr_getR b10 hbm300 rfl hki, packPre_fr_getR b10 hbm300 rfl hkb,
    fun j hj => ?_,
    packPre_fr_trans hfr b10 rfl (fun _ h => by dsimp only [bmod, mod] at h ⊢; omega)⟩
  by_cases hlt : j < bi
  · obtain ⟨r0, r1, rq⟩ := hprev j hlt
    have hjQ : j * Q + Q ≤ bi * Q := by
      calc j * Q + Q = (j + 1) * Q := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ bi * Q := Nat.mul_le_mul_right Q hlt
    have hfh_k : ∀ d < 2, w10 (fineHdr + 2 * j + d) = wk (fineHdr + 2 * j + d) := fun d hd =>
      packPre_fr_getH b10 rfl (by omega) (by dsimp only [bmod]; omega)
    refine ⟨(hfh_k 0 (by decide)).trans r0, (hfh_k 1 (by decide)).trans r1, fun q => ?_⟩
    obtain ⟨a0, a1, a2⟩ := rq q
    have hq_lt := q.isLt
    have hai_k : ∀ d < 3, w10 (arcIn + 3 * (j * Q + q.val) + d) =
        wk (arcIn + 3 * (j * Q + q.val) + d) := fun d hd =>
      packPre_fr_getH b10 rfl (by omega) (by dsimp only [bmod]; omega)
    exact ⟨(hai_k 0 (by decide)).trans a0, (hai_k 1 (by decide)).trans a1,
      (hai_k 2 (by decide)).trans a2⟩
  · have : j = bi := by omega
    subst this
    have hfh0 : w10 (fineHdr + 2 * j) = idP + j * Q :=
      (packPre_fr_getH fi10 rfl (by omega) (by omega)).trans
        ((packPre_fr_getH h49 rfl (by omega) id).trans u0)
    have hfh1 : w10 (fineHdr + 2 * j + 1) = Q :=
      (packPre_fr_getH fi10 rfl (by omega) (by omega)).trans
        ((packPre_fr_getH h49 rfl (by omega) id).trans u1)
    exact ⟨hfh0, hfh1, hin⟩

private lemma ppr_st3_pass3 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {aTbl fineHdr arcIn idP numB numP numNTT : ℕ} {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (ha300 : 300 ≤ aTbl) (ha_le : aTbl + 3 * (numB + numNTT) ≤ fineHdr)
    (hfh_le : fineHdr + 2 * (numB + numNTT) ≤ arcIn)
    (hai_le : arcIn + 3 * (numP + numNTT) ≤ idP)
    (hid_w : idP + (numP + numNTT) < 2 ^ w)
    (hWF : wm dvWorkF = numB) (hA0 : wm dvAux0 = numP) (hA2 : wm dvAux2 = aTbl)
    (hA3 : wm dvAux3 = numNTT) (hWA : wm dvWorkA = fineHdr) (hWC : wm dvWorkC = arcIn)
    (hP0 : wm dvP0 = idP) :
    packPre_Runs w R A u Dc packPreSt3Pass3 wm (150 + numNTT * (198 * w + 1930 + 174))
      (fun wm' =>
        (∀ k, k < numNTT →
          wm' (fineHdr + 2 * (numB + k)) = idP + (numP + k) ∧
          wm' (fineHdr + 2 * (numB + k) + 1) = 1 ∧
          wm' (arcIn + 3 * (numP + k)) = wm (aTbl + 3 * (numB + k)) ∧
          wm' (arcIn + 3 * (numP + k) + 1) = wm (aTbl + 3 * (numB + k) + 1) ∧
          wm' (arcIn + 3 * (numP + k) + 2) = wm (aTbl + 3 * (numB + k) + 2)) ∧
        packPre_Fr ppr_st3P3Clobs
          (fun x => (fineHdr + 2 * numB ≤ x ∧ x < fineHdr + 2 * (numB + numNTT)) ∨
            (arcIn + 3 * numP ≤ x ∧ x < arcIn + 3 * (numP + numNTT))) wm wm') := by
  have h1w : 1 < 2 ^ w := by have := packPre_512 hw; omega
  let mod : ℕ → Prop := fun x =>
    (fineHdr + 2 * numB ≤ x ∧ x < fineHdr + 2 * (numB + numNTT)) ∨
      (arcIn + 3 * numP ≤ x ∧ x < arcIn + 3 * (numP + numNTT))
  have hm300 : ∀ x, mod x → 300 ≤ x := fun _ h => by
    dsimp only [mod] at h; rcases h with h | h <;> omega
  let RowOK : (ℕ → ℕ) → ℕ → Prop := fun wk k =>
    wk (fineHdr + 2 * (numB + k)) = idP + (numP + k) ∧
    wk (fineHdr + 2 * (numB + k) + 1) = 1 ∧
    wk (arcIn + 3 * (numP + k)) = wm (aTbl + 3 * (numB + k)) ∧
    wk (arcIn + 3 * (numP + k) + 1) = wm (aTbl + 3 * (numB + k) + 1) ∧
    wk (arcIn + 3 * (numP + k) + 2) = wm (aTbl + 3 * (numB + k) + 2)
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun j wj =>
    (∀ k, k < j → RowOK wj k) ∧ packPre_Fr ppr_st3P3Clobs mod wm wj
  have hNS : (mSeqList
      [ hAssign dvTmp1 (eAdd (eV dvWorkF) (eV dvI)),
        hAssign dvTmp2 (eAdd (eV dvAux0) (eV dvI)),
        hAssign dvTmp3 (eAdd (eV dvWorkA) (eMul (eV dvTmp1) (eC 2))),
        hAssign dvTmp4 (eAdd (eV dvP0) (eV dvTmp2)),
        hStorePair (eV dvTmp3) (eV dvTmp4) (eC 1),
        hAssign dvTmp3 (eAdd (eV dvAux2) (eMul (eV dvTmp1) (eC 3))),
        hAssign dvTmp4 (eLoad (eV dvTmp3)),
        hAssign dvTmp5 (eLoad (eAdd (eV dvTmp3) (eC 1))),
        hAssign dvTmp6 (eLoad (eAdd (eV dvTmp3) (eC 2))),
        hAssign dvTmp3 (eAdd (eV dvWorkC) (eMul (eV dvTmp2) (eC 3))),
        hStoreTriple (eV dvTmp3) (eV dvTmp4) (eV dvTmp5) (eV dvTmp6) ]).NoStoreOut = true := by
    dsimp only [mSeqList]
    repeat' first
      | with_reducible apply packPre_seq_nso
      | with_reducible exact hAssign_noStoreOut _ _
      | with_reducible exact hStorePair_noStoreOut _ _ _
      | with_reducible exact hStoreTriple_noStoreOut _ _ _ _
  refine packPre_r_for0_v hw dvI dvIBnd dvAux3 _ numNTT (198 * w + 1930) hwm
    rfl rfl rfl rfl rfl hA3 hNS Inv
    (fun j wa wb he ⟨h1, h2⟩ =>
      ⟨fun k hk => by
        obtain ⟨r0, r1, r2, r3, r4⟩ := h1 k hk
        exact ⟨(packPre_he_heap he rfl rfl (by omega)).trans r0,
          (packPre_he_heap he rfl rfl (by omega)).trans r1,
          (packPre_he_heap he rfl rfl (by omega)).trans r2,
          (packPre_he_heap he rfl rfl (by omega)).trans r3,
          (packPre_he_heap he rfl rfl (by omega)).trans r4⟩,
        packPre_he_fr he rfl rfl h2⟩)
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), packPre_fr_refl _ _ wm⟩
    (fun k hk wk hwk hki hkb ⟨hprev, hfr⟩ => ?_)
  let bodyC : List ℕ := [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6]
  let bmod : ℕ → Prop := fun x =>
    (x = fineHdr + 2 * (numB + k) ∨ x = fineHdr + 2 * (numB + k) + 1) ∨
      (arcIn + 3 * (numP + k) ≤ x ∧ x < arcIn + 3 * (numP + k) + 3)
  have hbm300 : ∀ x, bmod x → 300 ≤ x := fun _ h => by
    dsimp only [bmod] at h; rcases h with (rfl | rfl) | h <;> omega
  dsimp only [mSeqList]
  refine packPre_runs_le ?_ (le_of_eq (by ring) :
    120 + (120 + ((66 * w + 210) + (120 + (220 + ((66 * w + 210) +
      (80 + (140 + (140 + ((66 * w + 210) + 360))))))))) ≤ 198 * w + 1930)
  refine packPre_runs_seq hw hwk
    (packPre_r_a_add_v hw dvTmp1 dvWorkF dvI rfl rfl hwk
      (packPre_fr_getR hfr hm300 rfl hWF) hki (by omega))
    fun w1 hw1 ⟨v1, f1⟩ => ?_
  have b1 := packPre_fr_reg (packPre_fr_refl bodyC bmod wk) f1 rfl
  refine packPre_runs_seq hw hw1
    (packPre_r_a_add_v hw dvTmp2 dvAux0 dvI rfl rfl hw1
      (packPre_fr_getR b1 hbm300 rfl (packPre_fr_getR hfr hm300 rfl hA0))
      (packPre_fr_getR b1 hbm300 rfl hki) (by omega))
    fun w2 hw2 ⟨v2, f2⟩ => ?_
  have b2 := packPre_fr_reg b1 f2 rfl
  refine packPre_runs_seq hw hw2
    (packPre_r_a_add_mul_c hw dvTmp3 dvWorkA dvTmp1 2 rfl rfl (by decide) hw2
      (packPre_fr_getR b2 hbm300 rfl (packPre_fr_getR hfr hm300 rfl hWA))
      (packPre_keep f2 rfl v1) (by omega))
    fun w3 hw3 ⟨v3, f3⟩ => ?_
  have b3 := packPre_fr_reg b2 f3 rfl
  refine packPre_runs_seq hw hw3
    (packPre_r_a_add_v hw dvTmp4 dvP0 dvTmp2 rfl rfl hw3
      (packPre_fr_getR b3 hbm300 rfl (packPre_fr_getR hfr hm300 rfl hP0))
      (packPre_keep f3 rfl v2) (by omega))
    fun w4 hw4 ⟨v4, f4⟩ => ?_
  have b4 := packPre_fr_reg b3 f4 rfl
  refine packPre_runs_seq hw hw4
    (packPre_r_pair_vc hw dvTmp3 dvTmp4 1 rfl rfl hw4 (packPre_keep f4 rfl v3)
      (by omega) (by omega) v4 h1w)
    fun w5 hw5 ⟨u0, u1, fp5⟩ => ?_
  have b5 := packPre_fr_trans b4 fp5 rfl (fun _ h => Or.inl h)
  have hmp5 : ∀ x, x = fineHdr + 2 * (numB + k) ∨ x = fineHdr + 2 * (numB + k) + 1 → 300 ≤ x :=
    fun _ h => by rcases h with rfl | rfl <;> omega
  have h5T1 : w5 dvTmp1 = numB + k :=
    packPre_fr_getR fp5 hmp5 rfl
      (packPre_keep f4 rfl (packPre_keep f3 rfl (packPre_keep f2 rfl v1)))
  have h5T2 : w5 dvTmp2 = numP + k :=
    packPre_fr_getR fp5 hmp5 rfl (packPre_keep f4 rfl (packPre_keep f3 rfl v2))
  refine packPre_runs_seq hw hw5
    (packPre_r_a_add_mul_c hw dvTmp3 dvAux2 dvTmp1 3 rfl rfl (by decide) hw5
      (packPre_fr_getR b5 hbm300 rfl (packPre_fr_getR hfr hm300 rfl hA2)) h5T1 (by omega))
    fun w6 hw6 ⟨v6, f6⟩ => ?_
  have b6 := packPre_fr_reg b5 f6 rfl
  have ha_rd : ∀ (wx : ℕ → ℕ), packPre_Fr bodyC bmod wk wx → ∀ d < 3,
      wx (aTbl + 3 * (numB + k) + d) = wm (aTbl + 3 * (numB + k) + d) := fun wx hbx d hd =>
    (packPre_fr_getH hbx rfl (by omega) (by dsimp only [bmod]; omega)).trans
      (packPre_fr_getH hfr rfl (by omega) (by dsimp only [mod]; omega))
  refine packPre_runs_seq hw hw6
    (packPre_r_a_load_v hw dvTmp4 dvTmp3 rfl hw6 v6 (by omega) (ha_rd w6 b6 0 (by decide)))
    fun w7 hw7 ⟨v7, f7⟩ => ?_
  have b7 := packPre_fr_reg b6 f7 rfl
  refine packPre_runs_seq hw hw7
    (packPre_r_a_load_add_c hw dvTmp5 dvTmp3 1 rfl hw7 (packPre_keep f7 rfl v6)
      (by omega) (by omega) (ha_rd w7 b7 1 (by decide)))
    fun w8 hw8 ⟨v8, f8⟩ => ?_
  have b8 := packPre_fr_reg b7 f8 rfl
  refine packPre_runs_seq hw hw8
    (packPre_r_a_load_add_c hw dvTmp6 dvTmp3 2 rfl hw8
      (packPre_keep f8 rfl (packPre_keep f7 rfl v6)) (by omega) (by omega)
      (ha_rd w8 b8 2 (by decide)))
    fun w9 hw9 ⟨v9, f9⟩ => ?_
  have b9 := packPre_fr_reg b8 f9 rfl
  have h59 : packPre_Fr [dvTmp3, dvTmp4, dvTmp5, dvTmp6] (fun _ => False) w5 w9 :=
    packPre_fr_reg (packPre_fr_reg (packPre_fr_reg
      (packPre_fr_reg (packPre_fr_refl _ _ w5) f6 rfl) f7 rfl) f8 rfl) f9 rfl
  refine packPre_runs_seq hw hw9
    (packPre_r_a_add_mul_c hw dvTmp3 dvWorkC dvTmp2 3 rfl rfl (by decide) hw9
      (packPre_fr_getR b9 hbm300 rfl (packPre_fr_getR hfr hm300 rfl hWC))
      (packPre_fr_getR0 h59 rfl h5T2) (by omega))
    fun w10 hw10 ⟨v10, f10⟩ => ?_
  have b10 := packPre_fr_reg b9 f10 rfl
  have h510 := packPre_fr_reg h59 f10 rfl
  refine packPre_runs_post
    (packPre_r_triple_vvv hw dvTmp3 dvTmp4 dvTmp5 dvTmp6 rfl rfl rfl rfl hw10 v10
      (by omega) (by omega)
      (packPre_keep f10 rfl (packPre_keep f9 rfl (packPre_keep f8 rfl v7)))
      (packPre_keep f10 rfl (packPre_keep f9 rfl v8))
      (packPre_keep f10 rfl v9))
    fun w11 ⟨t0, t1, t2, ft11⟩ => ?_
  have b11 := packPre_fr_trans b10 ft11 rfl (fun _ h => Or.inr h)
  refine ⟨packPre_fr_getR b11 hbm300 rfl hki, packPre_fr_getR b11 hbm300 rfl hkb,
    fun j hj => ?_,
    packPre_fr_trans hfr b11 rfl (fun _ h => by dsimp only [bmod, mod] at h ⊢; omega)⟩
  by_cases hlt : j < k
  · obtain ⟨r0, r1, r2, r3, r4⟩ := hprev j hlt
    have hk1 : ∀ d < 2, w11 (fineHdr + 2 * (numB + j) + d) =
        wk (fineHdr + 2 * (numB + j) + d) := fun d hd =>
      packPre_fr_getH b11 rfl (by omega) (by dsimp only [bmod]; omega)
    have hk2 : ∀ d < 3, w11 (arcIn + 3 * (numP + j) + d) =
        wk (arcIn + 3 * (numP + j) + d) := fun d hd =>
      packPre_fr_getH b11 rfl (by omega) (by dsimp only [bmod]; omega)
    exact ⟨(hk1 0 (by decide)).trans r0, (hk1 1 (by decide)).trans r1,
      (hk2 0 (by decide)).trans r2, (hk2 1 (by decide)).trans r3, (hk2 2 (by decide)).trans r4⟩
  · have : j = k := by omega
    subst this
    exact ⟨(packPre_fr_getH ft11 rfl (by omega) (by omega)).trans
        ((packPre_fr_getH h510 rfl (by omega) id).trans u0),
      (packPre_fr_getH ft11 rfl (by omega) (by omega)).trans
        ((packPre_fr_getH h510 rfl (by omega) id).trans u1),
      t0, t1, t2⟩

private lemma ppr_st3_cost_le (m nX L'' numNTT w : ℕ)
    (hNTT : numNTT ≤ packPreNumA0 m nX L'') :
    let numB := packPreNumB m nX L''
    let numP := packPreNumP m nX L''
    let Q := lanePackQ (2 ^ m)
    (198 * w + 1820) + ((150 + (numP + numNTT) * (150 + 174)) +
      ((150 + numB * (390 * w + 2680 + Q * (66 * w + 1104) + 174)) +
        (150 + numNTT * (198 * w + 1930 + 174)))) ≤
      packPreSt3Cost m nX L'' w := by
  intro numB numP Q
  have hPeq : numB * Q = numP := rfl
  have hlhs : (198 * w + 1820) + ((150 + (numP + numNTT) * (150 + 174)) +
      ((150 + numB * (390 * w + 2680 + Q * (66 * w + 1104) + 174)) +
        (150 + numNTT * (198 * w + 1930 + 174)))) =
      numB * (390 * w + 2854) + numP * (66 * w + 1428) + numNTT * (198 * w + 2428) +
        (198 * w + 2270) := by
    rw [← hPeq]; ring
  rw [hlhs]
  have h1 : numB * (390 * w + 2854) ≤ numB * (400 * w + 3000) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right w (by decide)) (by decide))
  have h2 : numP * (66 * w + 1428) ≤ numP * (400 * w + 3000) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right w (by decide)) (by decide))
  have h3 : numNTT * (198 * w + 2428) ≤ packPreNumA0 m nX L'' * (400 * w + 3000) :=
    Nat.mul_le_mul hNTT (Nat.add_le_add (Nat.mul_le_mul_right w (by decide)) (by decide))
  have h4 : 198 * w + 2270 ≤ 200 * w + 2500 :=
    Nat.add_le_add (Nat.mul_le_mul_right w (by decide)) (by decide)
  have hrhs : packPreSt3Cost m nX L'' w =
      numB * (400 * w + 3000) + numP * (400 * w + 3000) +
        packPreNumA0 m nX L'' * (400 * w + 3000) + (200 * w + 2500) := by
    dsimp only [packPreSt3Cost, numB, numP]; ring
  rw [hrhs]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4

private lemma ppr_st3_run {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (m : ℕ) {nX L L'' fgPtr aTbl numV1 numNTT hp0 : ℕ} {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hL : L = lanePackBits m + L'') (h2L : 2 ^ L < 2 ^ w)
    (hNTT_le : numNTT ≤ packPreNumA0 m nX L'')
    (hfg300 : 300 ≤ fgPtr) (hfg4 : fgPtr + 4 ≤ hp0) (ha300 : 300 ≤ aTbl)
    (ha_le : aTbl + 3 * (packPreNumB m nX L'' + numNTT) ≤ hp0)
    (hEnd : hp0 + 2 * (packPreNumB m nX L'' + numNTT) +
      4 * (packPreNumP m nX L'' + numNTT) < 2 ^ w)
    (hNX : wm dvCurNX = nX) (hLm : wm dvCurL = L)
    (hFg : wm dvCurFg = fgPtr) (hHp : wm dvHeap = hp0)
    (hf0 : wm fgPtr = numV1) (hf1 : wm (fgPtr + 1) = packPreNumB m nX L'' + numNTT)
    (hf3 : wm (fgPtr + 3) = aTbl) :
    let numB := packPreNumB m nX L''
    let numP := packPreNumP m nX L''
    let Q := lanePackQ (2 ^ m)
    let arcIn := hp0 + 2 * (numB + numNTT)
    let idP := arcIn + 3 * (numP + numNTT)
    let hpEnd := idP + (numP + numNTT)
    packPre_Runs w R A u Dc (hBuildPackSt3Params m) wm (packPreSt3Cost m nX L'' w)
      (fun wm' =>
        wm' dvHeap = hpEnd ∧ wm' dvP2 = numV1 ∧ wm' dvTmpD = numP + numNTT ∧
        wm' dvWorkA = hp0 ∧ wm' dvWorkC = arcIn ∧
        (∀ e, e < numP + numNTT → wm' (idP + e) = e) ∧
        (∀ bi, bi < numB →
          wm' (hp0 + 2 * bi) = idP + bi * Q ∧ wm' (hp0 + 2 * bi + 1) = Q ∧
          ∀ q : Fin Q,
            wm' (arcIn + 3 * (bi * Q + q.val)) = wm (aTbl + 3 * bi) ∧
            wm' (arcIn + 3 * (bi * Q + q.val) + 1) = wm (aTbl + 3 * bi + 1) ∧
            wm' (arcIn + 3 * (bi * Q + q.val) + 2) =
              Compression.nearlyEqualSplit (wm (aTbl + 3 * bi + 2)) Q q) ∧
        (∀ k, k < numNTT →
          wm' (hp0 + 2 * (numB + k)) = idP + (numP + k) ∧
          wm' (hp0 + 2 * (numB + k) + 1) = 1 ∧
          wm' (arcIn + 3 * (numP + k)) = wm (aTbl + 3 * (numB + k)) ∧
          wm' (arcIn + 3 * (numP + k) + 1) = wm (aTbl + 3 * (numB + k) + 1) ∧
          wm' (arcIn + 3 * (numP + k) + 2) = wm (aTbl + 3 * (numB + k) + 2)) ∧
        packPre_Fr packPreSt3Clobs (fun x => hp0 ≤ x ∧ x < hpEnd) wm wm') := by
  intro numB numP Q arcIn idP hpEnd
  change aTbl + 3 * (numB + numNTT) ≤ hp0 at ha_le
  change hp0 + 2 * (numB + numNTT) + 4 * (numP + numNTT) < 2 ^ w at hEnd
  have h_arc : arcIn = hp0 + 2 * (numB + numNTT) := rfl
  have h_id : idP = arcIn + 3 * (numP + numNTT) := rfl
  have h_end : hpEnd = idP + (numP + numNTT) := rfl
  have hPQ : numB * Q = numP := rfl
  have hhp300 : 300 ≤ hp0 := by omega
  obtain ⟨_, _, _, _, _, _, _, hJh, hQ2⟩ := packPre_L_bounds hL h2L
  have hQh : Q < 2 ^ (w - 1) := lt_trans (packPre_Q_lt_J m) hJh
  dsimp only [hBuildPackSt3Params, mSeqList]
  refine packPre_runs_le ?_ (ppr_st3_cost_le m nX L'' numNTT w hNTT_le)
  refine packPre_runs_seq hw hwm
    (ppr_st3_prologue hw hwm hL h2L hfg300 hfg4 hEnd hNX hLm hFg hHp hf0 hf1 hf3)
    fun w1 hw1 ⟨r1F, r1A0, r1P2, r1A2, r1A3, r1TD, r1WA, r1WC, r1P0, r1Hp, fr1⟩ => ?_
  change w1 dvWorkF = numB at r1F
  change w1 dvAux0 = numP at r1A0
  change w1 dvTmpD = numP + numNTT at r1TD
  change w1 dvWorkC = arcIn at r1WC
  change w1 dvP0 = idP at r1P0
  change w1 dvHeap = hpEnd at r1Hp
  refine packPre_runs_seq hw hw1
    (ppr_st3_pass1 hw hw1 (by omega) (by omega) r1P0 r1TD)
    fun w2 hw2 ⟨hid, fr2⟩ => ?_
  have hm2 : ∀ x, idP ≤ x ∧ x < idP + (numP + numNTT) → 300 ≤ x := fun _ h => by omega
  refine packPre_runs_seq hw hw2
    (ppr_st3_pass2 hw m hw2 hQh hQ2 ha300 (by omega) (by omega)
      (by change arcIn + 3 * (numB * Q) ≤ idP; omega)
      (by change idP + numB * Q < 2 ^ w; omega)
      (packPre_fr_getR fr2 hm2 rfl r1F) (packPre_fr_getR fr2 hm2 rfl r1WA)
      (packPre_fr_getR fr2 hm2 rfl r1WC) (packPre_fr_getR fr2 hm2 rfl r1P0)
      (packPre_fr_getR fr2 hm2 rfl r1A2))
    fun w3 hw3 ⟨hp2, fr3⟩ => ?_
  have hm3 : ∀ x, (hp0 ≤ x ∧ x < hp0 + 2 * numB) ∨
      (arcIn ≤ x ∧ x < arcIn + 3 * (numB * Q)) → 300 ≤ x := fun _ h => by omega
  have g23 : ∀ {s v}, decide (32 ≤ s ∧ s < 300 ∧ s ∉ ppr_st3P2Clobs) = true →
      decide (32 ≤ s ∧ s < 300 ∧ s ∉ [dvI, dvIBnd]) = true → w1 s = v → w3 s = v :=
    fun h3 h2 hv => packPre_fr_getR fr3 hm3 h3 (packPre_fr_getR fr2 hm2 h2 hv)
  refine packPre_runs_post
    (ppr_st3_pass3 hw hw3 ha300 ha_le (by omega) (by omega) (by omega)
      (g23 rfl rfl r1F) (g23 rfl rfl r1A0) (g23 rfl rfl r1A2) (g23 rfl rfl r1A3)
      (g23 rfl rfl r1WA) (g23 rfl rfl r1WC) (g23 rfl rfl r1P0))
    fun w4 ⟨hp3, fr4⟩ => ?_
  have hm4 : ∀ x, (hp0 + 2 * numB ≤ x ∧ x < hp0 + 2 * (numB + numNTT)) ∨
      (arcIn + 3 * numP ≤ x ∧ x < arcIn + 3 * (numP + numNTT)) → 300 ≤ x := fun _ h => by omega
  have ha2 : ∀ x, 300 ≤ x → x < hp0 → w2 x = wm x := fun x hx hlt =>
    (packPre_fr_getH fr2 rfl hx (by omega)).trans (packPre_fr_getH fr1 rfl hx id)
  have ha3 : ∀ x, 300 ≤ x → x < hp0 → w3 x = wm x := fun x hx hlt =>
    (packPre_fr_getH fr3 rfl hx (by omega)).trans (ha2 x hx hlt)
  have fr_all : packPre_Fr packPreSt3Clobs (fun x => hp0 ≤ x ∧ x < hpEnd) wm w4 := by
    have t1 : packPre_Fr packPreSt3Clobs (fun x => hp0 ≤ x ∧ x < hpEnd) wm w1 :=
      packPre_fr_mono fr1 rfl (fun _ h => h.elim)
    have t2 := packPre_fr_trans t1 fr2 rfl (fun _ h => by omega)
    have t3 := packPre_fr_trans t2 fr3 rfl (fun _ h => by
      change (hp0 ≤ _ ∧ _ < hp0 + 2 * numB) ∨ (arcIn ≤ _ ∧ _ < arcIn + 3 * (numB * Q)) at h
      omega)
    exact packPre_fr_trans t3 fr4 rfl (fun _ h => by omega)
  refine ⟨packPre_fr_getR fr4 hm4 rfl (g23 rfl rfl r1Hp),
    packPre_fr_getR fr4 hm4 rfl (g23 rfl rfl r1P2),
    packPre_fr_getR fr4 hm4 rfl (g23 rfl rfl r1TD),
    packPre_fr_getR fr4 hm4 rfl (g23 rfl rfl r1WA),
    packPre_fr_getR fr4 hm4 rfl (g23 rfl rfl r1WC),
    fun e he => (packPre_fr_getH fr4 rfl (by omega) (by omega)).trans
      ((packPre_fr_getH fr3 rfl (by omega) (by
        change ¬ ((hp0 ≤ _ ∧ _ < hp0 + 2 * numB) ∨ (arcIn ≤ _ ∧ _ < arcIn + 3 * (numB * Q)))
        omega)).trans (hid e he)),
    fun bi hbi => ?_, fun k hk => ?_, fr_all⟩
  · obtain ⟨u0, u1, uq⟩ := hp2 bi hbi
    have hbiQ : bi * Q + Q ≤ numP := by
      rw [← hPQ]; calc bi * Q + Q = (bi + 1) * Q := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ numB * Q := Nat.mul_le_mul_right Q hbi
    refine ⟨(packPre_fr_getH fr4 rfl (by omega) (by omega)).trans u0,
      (packPre_fr_getH fr4 rfl (by omega) (by omega)).trans u1, fun q => ?_⟩
    obtain ⟨a0, a1, a2⟩ := uq q
    have hq := q.isLt
    have hk4 : ∀ d < 3, w4 (arcIn + 3 * (bi * Q + q.val) + d) =
        w3 (arcIn + 3 * (bi * Q + q.val) + d) := fun d hd =>
      packPre_fr_getH fr4 rfl (by omega) (by omega)
    refine ⟨(hk4 0 (by decide)).trans (a0.trans (ha2 _ (by omega) (by omega))),
      (hk4 1 (by decide)).trans (a1.trans (ha2 _ (by omega) (by omega))),
      (hk4 2 (by decide)).trans (a2.trans ?_)⟩
    rw [ha2 _ (by omega) (by omega)]
  · obtain ⟨u0, u1, a0, a1, a2⟩ := hp3 k hk
    exact ⟨u0, u1, a0.trans (ha3 _ (by omega) (by omega)),
      a1.trans (ha3 _ (by omega) (by omega)), a2.trans (ha3 _ (by omega) (by omega))⟩

/-- Correctness, cost, heap, and frame theorem for `hBuildPackSt3Params`. -/
lemma evalMemStmt_hBuildPackSt3Params {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (cf : CanonCfg) {m L'' : ℕ} (hd : cf.G.d = 2 ^ m)
    (hL : cf.G.L = lanePackBits m + L'') (b : cf.G.Arc → ℕ)
    {numA1 : ℕ}
    (cA1 : Fin numA1 ≃ ((canonPackSetup cf.G hd hL cf.eX).phase1 (packDummy b)).Arc)
    {fgPtr hpLo hp0 : ℕ} {wm om : ℕ → ℕ}
    (h2L_w : 2 ^ cf.G.L < 2 ^ w)
    (h300 : 300 ≤ hpLo) (hHp0 : hpLo ≤ hp0)
    (hEnd : hp0 + packPreSt3HeapSz m cf.nX L'' < 2 ^ w)
    (hFG : FGMem wm fgPtr
      (canonPackS2 (canonPackSetup cf.G hd hL cf.eX) (packDummy b))
      (packPhase1PosEquiv (canonPackSetup cf.G hd hL cf.eX) cf.eX)
      (packPhase2ArcEquiv (canonPackSetup cf.G hd hL cf.eX) (packDummy b) cf.eX cA1)
      hpLo hp0)
    (hNX : wm dvCurNX = cf.nX) (hLm : wm dvCurL = cf.G.L)
    (hFg : wm dvCurFg = fgPtr) (hHp : wm dvHeap = hp0)
    (hwm : ∀ a, wm a < 2 ^ w) {rem : ℕ}
    (hrem : packPreSt3Cost m cf.nX L'' w ≤ rem) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let S := packDummy b
    let cV1 := packPhase1PosEquiv P cf.eX
    let cA2 := packPhase2ArcEquiv P S cf.eX cA1
    let cA3 := packPhase3ArcEquiv P S cf.eX cA1
    let numV1 := cf.nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' +
      (cf.nX * 2 ^ cf.G.L +
        cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) * 2)
    let numA2 := cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' +
      (packNonTTList P S cA1).length
    let numA3 := cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) +
      (packNonTTList P S cA1).length
    let fineList := refineFineList (sh := (P.phase2 S).shape) (canonPhase3Fine P S) cA2 cA3
    let fineHdrPtr := hp0
    let arcInPtr := hp0 + 2 * numA2
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hBuildPackSt3Params m) wm om rem = some (wm', om, rem') ∧
      rem - packPreSt3Cost m cf.nX L'' w ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      hp0 ≤ wm' dvHeap ∧ wm' dvHeap ≤ hp0 + packPreSt3HeapSz m cf.nX L'' ∧
      wm' dvHeap = hp0 + 2 * numA2 + 4 * numA3 ∧
      wm' dvP2 = numV1 ∧ wm' dvTmpD = numA3 ∧
      wm' dvWorkA = fineHdrPtr ∧ wm' dvWorkC = arcInPtr ∧
      300 ≤ fineHdrPtr ∧ fineHdrPtr + 2 * numA2 ≤ wm' dvHeap ∧
      300 ≤ arcInPtr ∧ arcInPtr + 3 * numA3 ≤ wm' dvHeap ∧
      (∀ c : Fin numA2,
        let fP := wm' (fineHdrPtr + 2 * c.val)
        wm' (fineHdrPtr + 2 * c.val + 1) = (fineList c).length ∧
        (0 < (fineList c).length → 300 ≤ fP ∧ fP + (fineList c).length ≤ wm' dvHeap) ∧
        ∀ k : Fin (fineList c).length, wm' (fP + k.val) = ((fineList c)[k.val]'k.isLt).val) ∧
      (∀ e : Fin numA3,
        wm' (arcInPtr + 3 * e.val) = (cV1.symm (P.phase2Src S (P.pieceGroup S (cA3 e)))).val ∧
        wm' (arcInPtr + 3 * e.val + 1) =
          (cV1.symm (P.phase2Dst S (P.pieceGroup S (cA3 e)))).val ∧
        wm' (arcInPtr + 3 * e.val + 2) = P.pieceWidth S (cA3 e)) ∧
      (∀ x, 32 ≤ x → x ∉ packPreSt3Clobs → (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro P S cV1 cA2 cA3 numV1 numA2 numA3 fineList fineHdrPtr arcInPtr
  let numB := packPreNumB m cf.nX L''
  let numP := packPreNumP m cf.nX L''
  let Q := lanePackQ (2 ^ m)
  let numNTT := (packNonTTList P S cA1).length
  have hB_eq : cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' = numB := by
    dsimp only [numB, packPreNumB, P, canonPackSetup_m, canonPackSetup_L']; rw [hd]
  have hP_eq : cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) = numP := by
    dsimp only [numP, packPreNumP, packPreNumB, P, canonPackSetup_m, canonPackSetup_L']; rw [hd]
  have hA2_eq : numA2 = numB + numNTT := by dsimp only [numA2, numNTT]; rw [hB_eq]
  have hA3_eq : numA3 = numP + numNTT := by dsimp only [numA3, numNTT]; rw [hP_eq]
  have hNTT_le : numNTT ≤ packPreNumA0 m cf.nX L'' := by
    refine (packNonTTList_length_le P S cA1).trans
      ((packPre_phase1_numA1_le cf P S cA1).trans ?_)
    dsimp only [packPreNumA0, packPreNumV0]; rw [hd, hL]
  have hsz_le : 2 * (numB + numNTT) + 4 * (numP + numNTT) ≤ packPreSt3HeapSz m cf.nX L'' := by
    dsimp only [packPreSt3HeapSz, numB, numP]; omega
  rcases hFG with ⟨hf_nv, hf_na, hf_lo, hf_vt, hf_at, hf_hi, _, hf_a⟩
  let aTbl := wm (fgPtr + 3)
  let arcIn := hp0 + 2 * (numB + numNTT)
  let idP := arcIn + 3 * (numP + numNTT)
  let hpEnd := idP + (numP + numNTT)
  have hfg300 : 300 ≤ fgPtr := le_trans h300 hf_lo
  have hhp300 : 300 ≤ hp0 := le_trans h300 hHp0
  have ha300 : 300 ≤ aTbl := by dsimp only [aTbl]; omega
  have ha_le : aTbl + 3 * (numB + numNTT) ≤ hp0 := by
    have : aTbl + 3 * numA2 ≤ hp0 := hf_hi
    omega
  have hfg4 : fgPtr + 4 ≤ hp0 := by omega
  have hf1' : wm (fgPtr + 1) = numB + numNTT := hf_na.trans hA2_eq
  obtain ⟨wm', rem', hev, hrem', hwm', hhp', hp2', htd', hwa', hwc', hid, hp2, hp3, hfr⟩ :=
    ppr_st3_run hw m hwm hL h2L_w hNTT_le hfg300 hfg4 ha300 ha_le
      (lt_of_le_of_lt (by omega) hEnd) hNX hLm hFg hHp hf_nv hf1' rfl om rem hrem
  have hhp_eq : wm' dvHeap = hp0 + 2 * numA2 + 4 * numA3 := by
    rw [hhp']; omega
  have harc_eq : arcInPtr = arcIn := by dsimp only [arcInPtr, arcIn]; rw [hA2_eq]
  refine ⟨wm', rem', hev, hrem', hwm', by omega, by omega, hhp_eq, hp2', htd'.trans hA3_eq.symm,
    hwa', hwc'.trans harc_eq.symm, hhp300, by dsimp only [fineHdrPtr]; omega,
    by dsimp only [arcInPtr]; omega, by dsimp only [arcInPtr]; omega,
    fun c => ?_, fun e => ?_,
    fun x hx hn hrg => hfr x hx hn (by rw [hhp'] at hrg; omega)⟩
  · dsimp only [fineHdrPtr]
    by_cases hlt : c.val < numB
    · have hlt' : c.val < cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' := hB_eq.symm ▸ hlt
      let β := packBundleEquiv P cf.eX ⟨c.val, hlt'⟩
      have hc_eq : cA2 c = Sum.inl β :=
        padZeroArcEquiv_apply_lt (packBundleEquiv P cf.eX) (packNonTTEquiv P S cA1) ⟨c.val, hlt'⟩
      have hc_sym : c = cA2.symm (Sum.inl β) :=
        cA2.injective (by rw [hc_eq, Equiv.apply_symm_apply])
      have hlen : (fineList c).length = Q := by
        rw [hc_sym]; exact canonPackSt3_fineList_inl_length P S cA2 cA3 β
      obtain ⟨u0, u1, _⟩ := hp2 c.val hlt
      have hcQ : c.val * Q + Q ≤ numP := by
        change c.val * Q + Q ≤ numB * Q
        calc c.val * Q + Q = (c.val + 1) * Q := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ numB * Q := Nat.mul_le_mul_right Q hlt
      refine ⟨u1.trans hlen.symm, fun _ => ?_, fun k => ?_⟩
      · rw [u0, hlen, hhp']
        refine ⟨by omega, ?_⟩
        change idP + c.val * Q + Q ≤ idP + (numP + numNTT)
        rw [Nat.add_assoc]
        exact Nat.add_le_add_left (le_trans hcQ (Nat.le_add_right _ _)) idP
      · have hkQ : k.val < Q := hlen ▸ k.isLt
        rw [u0, Nat.add_assoc, hid (c.val * Q + k.val) (by omega)]
        have hget := canonPackSt3_fineList_inl_getElem P S cf.eX cA1 β ⟨k.val, hkQ⟩
        have hβs : ((packBundleEquiv P cf.eX).symm β).val = c.val :=
          congrArg Fin.val ((packBundleEquiv P cf.eX).symm_apply_apply ⟨c.val, hlt'⟩)
        have htr : ∀ (c' : Fin numA2) (hcc : c' = cA2.symm (Sum.inl β))
            (hk' : k.val < (fineList c').length),
            ((fineList c')[k.val]'hk').val = c.val * Q + k.val := by
          rintro _ rfl hk'
          exact hget.trans (by dsimp only [Q]; rw [hβs]; rfl)
        exact (htr c hc_sym k.isLt).symm
    · have hk : c.val - numB < numNTT := by have := c.isLt; omega
      let z : Fin numNTT := ⟨c.val - numB, hk⟩
      let ea := packNonTTEquiv P S cA1 z
      have hc_fin : c = ⟨cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' + z.val,
          Nat.add_lt_add_left z.isLt _⟩ := Fin.ext (by dsimp only [z]; omega)
      have hc_eq : cA2 c = Sum.inr ea := by
        rw [hc_fin]
        exact padZeroArcEquiv_apply_ge (packBundleEquiv P cf.eX) (packNonTTEquiv P S cA1) z
      have hc_sym : c = cA2.symm (Sum.inr ea) :=
        cA2.injective (by rw [hc_eq, Equiv.apply_symm_apply])
      have hfl : fineList c = [cA3.symm (Sum.inr ea)] := by
        rw [hc_sym]; exact canonPackSt3_fineList_inr P S cf.eX cA1 ea
      have hcv : c.val = numB + (c.val - numB) := by omega
      obtain ⟨u0, u1, _, _, _⟩ := hp3 (c.val - numB) hk
      rw [← hcv] at u0 u1
      have hlen : (fineList c).length = 1 := by rw [hfl]; rfl
      refine ⟨u1.trans hlen.symm, fun _ => ?_, fun k => ?_⟩
      · rw [u0, hlen, hhp']; exact ⟨by omega, by omega⟩
      · have hk0 : k.val = 0 := by have := k.isLt; omega
        have htr : ∀ (L : List (Fin numA3)) (hL' : L = [cA3.symm (Sum.inr ea)])
            (hk' : k.val < L.length), (L[k.val]'hk').val = numP + (c.val - numB) := by
          rintro _ rfl _
          simp only [hk0, List.getElem_cons_zero]
          have hs := padZeroArcEquiv_symm_inr (packPieceEquiv P cf.eX)
            (packNonTTEquiv P S cA1) ea
          have hzs : ((packNonTTEquiv P S cA1).symm ea).val = c.val - numB :=
            congrArg Fin.val ((packNonTTEquiv P S cA1).symm_apply_apply z)
          exact hs.trans (by rw [hP_eq, hzs])
        rw [htr _ hfl k.isLt, u0, hk0, Nat.add_zero, hid (numP + (c.val - numB)) (by omega)]
  · rw [harc_eq]
    by_cases hlt : e.val < numP
    · have hQ0 : 0 < Q := packPre_Q_pos m
      have hbi : e.val / Q < numB := Nat.div_lt_of_lt_mul (hlt.trans_eq (Nat.mul_comm numB Q))
      let q : Fin Q := ⟨e.val % Q, Nat.mod_lt _ hQ0⟩
      have hev_eq : e.val = e.val / Q * Q + q.val := (Nat.div_add_mod' e.val Q).symm
      have hbi' : e.val / Q < cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' :=
        hB_eq.symm ▸ hbi
      let β := packBundleEquiv P cf.eX ⟨e.val / Q, hbi'⟩
      let c : Fin numA2 := ⟨e.val / Q, by omega⟩
      have hc_eq : cA2 c = Sum.inl β :=
        padZeroArcEquiv_apply_lt (packBundleEquiv P cf.eX) (packNonTTEquiv P S cA1)
          ⟨e.val / Q, hbi'⟩
      have hlt' : e.val < cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' *
          lanePackQ (2 ^ P.m) := hP_eq.symm ▸ hlt
      have hp_eq : packPieceEquiv P cf.eX ⟨e.val, hlt'⟩ = (β, q) := by
        apply (packPieceEquiv P cf.eX).symm.injective
        rw [Equiv.symm_apply_apply]
        apply Fin.ext
        have hβs : ((packBundleEquiv P cf.eX).symm β).val = e.val / Q :=
          congrArg Fin.val ((packBundleEquiv P cf.eX).symm_apply_apply ⟨e.val / Q, hbi'⟩)
        change e.val = ((packBundleEquiv P cf.eX).symm β).val * Q + q.val
        rw [hβs, ← hev_eq]
      have he_eq : cA3 e = Sum.inl (β, q) := by
        have h0 := padZeroArcEquiv_apply_lt (packPieceEquiv P cf.eX)
          (packNonTTEquiv P S cA1) ⟨e.val, hlt'⟩
        exact h0.trans (congrArg Sum.inl hp_eq)
      obtain ⟨_, _, uq⟩ := hp2 (e.val / Q) hbi
      obtain ⟨a0, a1, a2⟩ := uq q
      obtain ⟨f0, f1, f2⟩ := hf_a c
      rw [hev_eq, a0, a1, a2, he_eq]
      refine ⟨f0.trans ?_, f1.trans ?_, ?_⟩
      · change (cV1.symm (P.phase2Src S (cA2 c))).val = _; rw [hc_eq]; rfl
      · change (cV1.symm (P.phase2Dst S (cA2 c))).val = _; rw [hc_eq]; rfl
      · have hf2' : wm (aTbl + 3 * (e.val / Q) + 2) = (P.phase2 S).b (Sum.inl β) := by
          refine f2.trans ?_; change (P.phase2 S).b (cA2 c) = _; rw [hc_eq]
        rw [hf2']; rfl
    · have hk : e.val - numP < numNTT := by have := e.isLt; omega
      let z : Fin numNTT := ⟨e.val - numP, hk⟩
      let ea := packNonTTEquiv P S cA1 z
      let c : Fin numA2 := ⟨numB + z.val, by dsimp only [z]; omega⟩
      have hc_fin : c = ⟨cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' + z.val,
          Nat.add_lt_add_left z.isLt _⟩ := Fin.ext (by dsimp only [c]; rw [hB_eq])
      have hc_eq : cA2 c = Sum.inr ea := by
        rw [hc_fin]
        exact padZeroArcEquiv_apply_ge (packBundleEquiv P cf.eX) (packNonTTEquiv P S cA1) z
      have he_fin : e = ⟨cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' *
          lanePackQ (2 ^ P.m) + z.val, Nat.add_lt_add_left z.isLt _⟩ :=
        Fin.ext (by dsimp only [z]; omega)
      have he_eq : cA3 e = Sum.inr ea := by
        rw [he_fin]
        exact padZeroArcEquiv_apply_ge (packPieceEquiv P cf.eX) (packNonTTEquiv P S cA1) z
      have hev_eq : e.val = numP + (e.val - numP) := by omega
      obtain ⟨_, _, a0, a1, a2⟩ := hp3 (e.val - numP) hk
      obtain ⟨f0, f1, f2⟩ := hf_a c
      rw [hev_eq, a0, a1, a2, he_eq]
      refine ⟨f0.trans ?_, f1.trans ?_, f2.trans ?_⟩
      · change (cV1.symm (P.phase2Src S (cA2 c))).val = _; rw [hc_eq]; rfl
      · change (cV1.symm (P.phase2Dst S (cA2 c))).val = _; rw [hc_eq]; rfl
      · change (P.phase2 S).b (cA2 c) = _; rw [hc_eq]; rfl

end MemStmtDiag

end Superlinear.CompressionBridge
