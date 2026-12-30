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

public import Superlinear.CompressionBridge.CompressionDiagTiePart1

/-!
# Compression-to-Diag RAM Compiler for `canonTieFlatStep` (`canonRest` Move 1)

Execution proofs for `hBuildTie` (defined in `CompressionDiagTiePart1`): Phase 0/1 FG-list and
`blockOff` table builder, Phase 3 `StepDescMem` builder, and full `evalMemStmt_hBuildTie`.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

/-! ### §4: Phase 0 and Pass 1 Execution Proofs (FG Lists + `blockOff` Table) -/

section TieExecP0P1

private def tieTrueBodyClobs : List ℕ := [dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8]
private def tieTrueClobs : List ℕ :=
  [dvTmp1, dvTmp2, dvTmp3, dvAcc2, dvTmpE, dvTmpF, dvI, dvIBnd] ++ tieTrueBodyClobs

private lemma tie_run_trueLoop {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (n L' L nX pIdx ig v ix oldPosV baseT widthsP outLP inLP arcInP : ℕ)
    (wdF : Fin (2 ^ n) → ℕ)
    (hL : L = n + L') (hLw : L < w) (hix : ix < nX) (hv : v < 2 ^ n) (hig : ig < 2 ^ L')
    (hnp_w : nX * 2 ^ L < 2 ^ w)
    (hwd300 : 300 ≤ widthsP) (hwd_le : widthsP + oldPosV * 2 ^ n + 2 ^ n ≤ outLP)
    (ho_le : outLP + 1 + 2 ^ n ≤ inLP) (hi_le : inLP + 1 + 2 ^ n ≤ arcInP)
    (hbT_w : baseT + 2 ^ n * 2 ^ n < 2 ^ w)
    (ha_w : arcInP + 3 * (baseT + v * 2 ^ n + 2 ^ n) < 2 ^ w)
    (hmWd : ∀ h : Fin (2 ^ n), wm (widthsP + oldPosV * 2 ^ n + h.val) = wdF h)
    (rBT : wm dvScore1 = baseT) (rV2 : wm dvAux2 = v) (rW : wm dvCurWidths = widthsP)
    (rOP : wm dvWorkG = oldPosV) (rP0 : wm dvP0 = outLP) (rP1 : wm dvP1 = inLP)
    (rXL : wm dvWorkE = ix * 2 ^ L) (rIg : wm dvAux0 = ig) (rLp : wm dvStageM = L')
    (rAI : wm dvWorkC = arcInP) (rV : wm dvV = pIdx) (rD : wm dvCurD = 2 ^ n) :
    let d := 2 ^ n
    let rowT := baseT + v * d
    tieRuns w R A u Dc (tieHTrueLoop n) (1100 + d * (70 * w + 1700)) wm
      (fun wm' =>
        (∀ h : Fin d,
          wm' (outLP + 1 + h.val) = rowT + h.val ∧
          wm' (inLP + 1 + h.val) = baseT + (h.val * d + v) ∧
          wm' (arcInP + 3 * (rowT + h.val)) = pIdx ∧
          wm' (arcInP + 3 * (rowT + h.val) + 1) = (ix * d + h.val) * 2 ^ L' + ig ∧
          wm' (arcInP + 3 * (rowT + h.val) + 2) = wdF h) ∧
        ∀ x, 32 ≤ x → x ∉ tieTrueClobs →
          tieDisjOut (outLP + 1) d x → tieDisjOut (inLP + 1) d x →
          tieDisjOut (arcInP + 3 * rowT) (3 * d) x → wm' x = wm x) := by
  intro d rowT
  change v < d at hv
  change widthsP + oldPosV * d + d ≤ outLP at hwd_le
  change outLP + 1 + d ≤ inLP at ho_le
  change inLP + 1 + d ≤ arcInP at hi_le
  change baseT + d * d < 2 ^ w at hbT_w
  change arcInP + 3 * (baseT + v * d + d) < 2 ^ w at ha_w
  have hvd : v * d + d ≤ d * d := tie_blk_le hv
  have h2L_eq : d * 2 ^ L' = 2 ^ L := by dsimp only [d]; rw [hL, pow_add]
  have hdst_eq : ∀ h : ℕ, ix * 2 ^ L + ig + h * 2 ^ L' = (ix * d + h) * 2 ^ L' + ig := fun h => by
    rw [Nat.add_mul, Nat.mul_assoc, h2L_eq]; omega
  have hdst_lt : ∀ h : ℕ, h < d → (ix * d + h) * 2 ^ L' + ig < nX * 2 ^ L := fun h hh => by
    have := tie_mul_add_lt (tie_mul_add_lt hix hh) hig
    rwa [Nat.mul_assoc, h2L_eq] at this
  have hxLig_w : ix * 2 ^ L + ig < 2 ^ w := by
    have h0 := hdst_lt 0 (Nat.two_pow_pos n)
    have he := hdst_eq 0; simp only [Nat.zero_mul, Nat.add_zero] at he h0; omega
  have hnw : n < w := by omega
  have hLpw : L' < w := by omega
  have hwb300 : 300 ≤ widthsP + oldPosV * d := tie_300_add hwd300 _
  have ho300 : 300 ≤ outLP := le_trans (tie_300_add hwb300 d) hwd_le
  have ho1_300 : 300 ≤ outLP + 1 := tie_300_add ho300 1
  have hi300 : 300 ≤ inLP := le_trans (tie_300_add ho1_300 d) ho_le
  have hi1_300 : 300 ≤ inLP + 1 := tie_300_add hi300 1
  have ha300 : 300 ≤ arcInP := le_trans (tie_300_add hi1_300 d) hi_le
  have har_300 : 300 ≤ arcInP + 3 * rowT := tie_300_add ha300 _
  have hrow_w : rowT < 2 ^ w := by dsimp only [rowT]; omega
  have hwb_w : widthsP + oldPosV * d < 2 ^ w := by omega
  have ho1_w : outLP + 1 < 2 ^ w := by omega
  have hi1_w : inLP + 1 < 2 ^ w := by omega
  have hbv_w : baseT + v < 2 ^ w := by omega
  let pcl := [dvTmp1, dvTmp2, dvTmp3, dvAcc2, dvTmpE, dvTmpF]
  let lcl := dvI :: dvIBnd :: tieTrueBodyClobs
  have hpcl300 : ∀ y ∈ pcl, y < 300 := by decide
  have hlcl300 : ∀ y ∈ lcl, y < 300 := by decide
  have hbcl300 : ∀ y ∈ tieTrueBodyClobs, y < 300 := by decide
  have h45_300 : ∀ y ∈ [dvTmp4, dvTmp5], y < 300 := by decide
  have h678_300 : ∀ y ∈ [dvTmp6, dvTmp7, dvTmp8], y < 300 := by decide
  have hcost : 180 + (180 + (120 + (120 + (120 + (120 + (200 + d * (70 * w + 1500 + 200))))))) ≤
      1100 + d * (70 * w + 1700) :=
    le_trans (le_of_eq (by ring : _ = 1040 + d * (70 * w + 1700)))
      (Nat.add_le_add_right (by decide) _)
  refine tieRuns_le ?_ hcost; clear hcost
  dsimp only [tieHTrueLoop, mSeqList]
  refine tieRuns_bind hw (tie_a_add_shl_c hw dvTmp1 dvScore1 dvAux2 n (by decide) (by decide)
    rBT rV2 hnw hrow_w) fun w1 ⟨v1, f1⟩ => ?_
  have k1 := tieKeep_step (tieKeep_refl pcl wm) (by decide) f1
  refine tieRuns_bind hw (tie_a_add_shl_c hw dvTmp2 dvCurWidths dvWorkG n (by decide) (by decide)
    (tieKeep_reg k1 (by decide) rW) (tieKeep_reg k1 (by decide) rOP) hnw hwb_w)
    fun w2 ⟨v2, f2⟩ => ?_
  have k2 := tieKeep_step k1 (by decide) f2
  refine tieRuns_bind hw (tie_a_add_c hw dvTmp3 dvP0 1 (by decide)
    (tieKeep_reg k2 (by decide) rP0) ho1_w) fun w3 ⟨v3, f3⟩ => ?_
  have k3 := tieKeep_step k2 (by decide) f3
  refine tieRuns_bind hw (tie_a_add_c hw dvAcc2 dvP1 1 (by decide)
    (tieKeep_reg k3 (by decide) rP1) hi1_w) fun w4 ⟨v4, f4⟩ => ?_
  have k4 := tieKeep_step k3 (by decide) f4
  refine tieRuns_bind hw (tie_a_add_v hw dvTmpE dvWorkE dvAux0 (by decide) (by decide)
    (tieKeep_reg k4 (by decide) rXL) (tieKeep_reg k4 (by decide) rIg) hxLig_w)
    fun w5 ⟨v5, f5⟩ => ?_
  have k5 := tieKeep_step k4 (by decide) f5
  refine tieRuns_bind hw (tie_a_add_v hw dvTmpF dvScore1 dvAux2 (by decide) (by decide)
    (tieKeep_reg k5 (by decide) rBT) (tieKeep_reg k5 (by decide) rV2) hbv_w)
    fun w6 ⟨v6, f6⟩ => ?_
  have k6 := tieKeep_step k5 (by decide) f6
  have h6_1 : w6 dvTmp1 = rowT := tie_fs f6 (by decide) (tie_fs f5 (by decide)
    (tie_fs f4 (by decide) (tie_fs f3 (by decide) (tie_fs f2 (by decide) v1))))
  have h6_2 : w6 dvTmp2 = widthsP + oldPosV * d := tie_fs f6 (by decide)
    (tie_fs f5 (by decide) (tie_fs f4 (by decide) (tie_fs f3 (by decide) v2)))
  have h6_3 : w6 dvTmp3 = outLP + 1 :=
    tie_fs f6 (by decide) (tie_fs f5 (by decide) (tie_fs f4 (by decide) v3))
  have h6_a2 : w6 dvAcc2 = inLP + 1 := tie_fs f6 (by decide) (tie_fs f5 (by decide) v4)
  have h6_e : w6 dvTmpE = ix * 2 ^ L + ig := tie_fs f6 (by decide) v5
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun q wk =>
    (∀ h : Fin d, h.val < q →
      wk (outLP + 1 + h.val) = rowT + h.val ∧
      wk (inLP + 1 + h.val) = baseT + (h.val * d + v) ∧
      wk (arcInP + 3 * (rowT + h.val)) = pIdx ∧
      wk (arcInP + 3 * (rowT + h.val) + 1) = (ix * d + h.val) * 2 ^ L' + ig ∧
      wk (arcInP + 3 * (rowT + h.val) + 2) = wdF h) ∧
    ∀ x, 32 ≤ x → x ∉ lcl → tieDisjOut (outLP + 1) d x → tieDisjOut (inLP + 1) d x →
      tieDisjOut (arcInP + 3 * rowT) (3 * d) x → wk x = w6 x
  refine tieRuns_post (tieRuns_for0 hw dvI dvIBnd dvCurD _ (70 * w + 1500) d
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    (tieKeep_reg k6 (by decide) rD) Inv
    (fun q wa wb hf ⟨hp, hk⟩ => ⟨fun h hh => by
        have hm : ∀ x, 300 ≤ x → wb x = wa x := fun x hx =>
          hf x (tie_32 hx) (tie_ne_reg (by decide) hx) (tie_ne_reg (by decide) hx)
        obtain ⟨a, b, c, e, f⟩ := hp h hh
        have haq := tie_300_add ha300 (3 * (rowT + h.val))
        exact ⟨(hm _ (tie_300_add ho1_300 _)).trans a, (hm _ (tie_300_add hi1_300 _)).trans b,
          (hm _ haq).trans c, (hm _ (tie_300_add haq 1)).trans e,
          (hm _ (tie_300_add haq 2)).trans f⟩,
      fun x hx hn h1 h2 h3 => (hf x hx (tie_ne_nm (by decide) hn)
        (tie_ne_nm (by decide) hn)).trans (hk x hx hn h1 h2 h3)⟩)
    ⟨fun _ hh => absurd hh (Nat.not_lt_zero _), fun _ _ _ _ _ _ => rfl⟩
    (fun q hq wk hki hkb ⟨hprev, hfr⟩ => ?_)) fun wf ⟨hprev, hfr⟩ => ?_
  · have hreg : ∀ s val, 32 ≤ s ∧ s < 300 ∧ s ∉ lcl → w6 s = val → wk s = val :=
      fun s _ ⟨h1, h2, hn⟩ hv0 => (hfr s h1 hn (Or.inl (tie_reg_lt h2 ho1_300))
        (Or.inl (tie_reg_lt h2 hi1_300)) (Or.inl (tie_reg_lt h2 har_300))).trans hv0
    have hqd : q * d + v < d * d := tie_mul_add_lt hq hv
    have hwq300 : 300 ≤ widthsP + oldPosV * d + q := tie_300_add hwb300 q
    have hoq300 : 300 ≤ outLP + 1 + q := tie_300_add ho1_300 q
    have hiq300 : 300 ≤ inLP + 1 + q := tie_300_add hi1_300 q
    have haq300 : 300 ≤ arcInP + 3 * (rowT + q) := tie_300_add ha300 _
    have hwq_o : widthsP + oldPosV * d + q < outLP + 1 :=
      lt_trans (tie_add_lt hq hwd_le) (Nat.lt_succ_self _)
    have hoq_i : outLP + 1 + q < inLP + 1 := lt_trans (tie_add_lt hq ho_le) (Nat.lt_succ_self _)
    have hiq_a : inLP + 1 + q < arcInP := tie_add_lt hq hi_le
    have hwq_i : widthsP + oldPosV * d + q < inLP + 1 :=
      lt_trans (lt_of_lt_of_le hwq_o (Nat.le_add_right _ q)) hoq_i
    have hwq_a : widthsP + oldPosV * d + q < arcInP :=
      lt_trans (lt_of_lt_of_le hwq_i (Nat.le_add_right _ q)) hiq_a
    have hoq_iq : outLP + 1 + q < inLP + 1 + q := lt_of_lt_of_le hoq_i (Nat.le_add_right _ q)
    have hiq_aq : inLP + 1 + q < arcInP + 3 * (rowT + q) :=
      lt_of_lt_of_le hiq_a (Nat.le_add_right _ _)
    have hoq_aq : outLP + 1 + q < arcInP + 3 * (rowT + q) := lt_trans hoq_iq hiq_aq
    have haq_end : arcInP + 3 * (rowT + q) + 3 ≤ arcInP + 3 * rowT + 3 * d := by omega
    have haq2_w : arcInP + 3 * (rowT + q) + 2 < 2 ^ w := by dsimp only [rowT]; omega
    have hrq_w : rowT + q < 2 ^ w := by dsimp only [rowT]; omega
    have hbvq_w : baseT + v + q * d < 2 ^ w := by omega
    have ha_w' : arcInP + 3 * (rowT + q) < 2 ^ w :=
      lt_trans (Nat.lt_add_of_pos_right (by decide)) haq2_w
    have hwd_k : wk (widthsP + oldPosV * d + q) = wdF ⟨q, hq⟩ :=
      (hfr _ (tie_32 hwq300) (tie_nm300 hlcl300 hwq300) (Or.inl hwq_o) (Or.inl hwq_i)
        (Or.inl (lt_of_lt_of_le hwq_a (Nat.le_add_right _ _)))).trans
        (tieKeep_mem k6 hpcl300 hwq300 (hmWd ⟨q, hq⟩))
    have hdst_w : ix * 2 ^ L + ig + q * 2 ^ L' < 2 ^ w := by
      rw [hdst_eq q]; exact lt_trans (hdst_lt q hq) hnp_w
    have hbcost : 120 + (180 + (150 + (150 + (180 + (150 +
        ((66 * w + 210) + 360)))))) ≤ 70 * w + 1500 :=
      tie_lin_le (a := 66) (b := 1500) (by ring) (by decide) (by decide)
    refine tieRuns_le ?_ hbcost; clear hbcost
    refine tieRuns_bind hw (tie_a_add_v hw dvTmp4 dvTmp1 dvI (by decide) (by decide)
      (hreg _ _ (by decide) h6_1) hki hrq_w) fun u1 ⟨t4, g1⟩ => ?_
    refine tieRuns_bind hw (tie_a_add_shl_c hw dvTmp5 dvTmpF dvI n (by decide) (by decide)
      (tie_fs g1 (by decide) (hreg _ _ (by decide) v6))
      (tie_fs g1 (by decide) hki) hnw hbvq_w) fun u2 ⟨t5, g2⟩ => ?_
    have h2_i := tie_fs g2 (by decide) (tie_fs g1 (by decide) hki)
    have h2_4 := tie_fs g2 (by decide) t4
    refine tieRuns_bind hw (tie_s_vv hw dvTmp3 dvI dvTmp4 (by decide) (by decide) (by decide)
      (tie_fs g2 (by decide) (tie_fs g1 (by decide) (hreg _ _ (by decide) h6_3)))
      h2_i h2_4 (lt_trans hoq_aq ha_w')) fun u3 ⟨so, g3⟩ => ?_
    refine tieRuns_bind hw (tie_s_vv hw dvAcc2 dvI dvTmp5 (by decide) (by decide) (by decide)
      (tie_fh g3 (by decide) hoq300 (tie_fs g2 (by decide) (tie_fs g1 (by decide)
        (hreg _ _ (by decide) h6_a2))))
      (tie_fh g3 (by decide) hoq300 h2_i) (tie_fh g3 (by decide) hoq300 t5)
      (lt_trans hiq_aq ha_w')) fun u4 ⟨si, g4⟩ => ?_
    have h4_fr : ∀ x, 32 ≤ x → x ∉ [dvTmp4, dvTmp5] → x ≠ outLP + 1 + q →
        x ≠ inLP + 1 + q → u4 x = wk x := fun x hx hn h1 h2 =>
      (g4 x hx h2).trans ((g3 x hx h1).trans ((g2 x hx (tie_ne_nm (by decide) hn)).trans
        (g1 x hx (tie_ne_nm (by decide) hn))))
    have h4_r : ∀ s val, 32 ≤ s ∧ s < 300 ∧ s ∉ [dvTmp4, dvTmp5] → wk s = val → u4 s = val :=
      fun s _ ⟨h1, h2, hn⟩ hv0 =>
        (h4_fr s h1 hn (tie_reg_ne h2 hoq300) (tie_reg_ne h2 hiq300)).trans hv0
    have h04_r : ∀ s val, 32 ≤ s ∧ s < 300 ∧ s ∉ tieTrueClobs → wm s = val → u4 s = val :=
      fun s _ ⟨h1, h2, hn⟩ hv0 => h4_r s _ ⟨h1, h2, tie_nmsub (by decide) hn⟩
        (hreg s _ ⟨h1, h2, tie_nmsub (by decide) hn⟩
          (tieKeep_reg k6 ⟨h1, tie_nmsub (by decide) hn⟩ hv0))
    have h4_4 := tie_fh g4 (by decide) hiq300 (tie_fh g3 (by decide) hoq300 h2_4)
    have h4_i := h4_r _ _ (by decide) hki
    refine tieRuns_bind hw (tie_a_add_shl_v hw dvTmp6 dvTmpE dvI dvStageM
      (by decide) (by decide) (by decide)
      (h4_r _ _ (by decide) (hreg _ _ (by decide) h6_e)) h4_i
      (h04_r _ _ (by decide) rLp) hLpw hdst_w) fun u5 ⟨t6, g5⟩ => ?_
    have j5 := tieKeep_step (tieKeep_refl [dvTmp6, dvTmp7, dvTmp8] u4) (by decide) g5
    refine tieRuns_bind hw (tie_a_ld_vv hw dvTmp7 dvTmp2 dvI (by decide) (by decide)
      (tieKeep_reg j5 (by decide) (h4_r _ _ (by decide) (hreg _ _ (by decide) h6_2)))
      (tieKeep_reg j5 (by decide) h4_i) (tie_32 hwb300)
      (lt_trans (lt_of_lt_of_le hwq_a (Nat.le_add_right _ _)) ha_w')
      (tieKeep_mem j5 h678_300 hwq300
        ((h4_fr _ (tie_32 hwq300) (tie_nm300 h45_300 hwq300)
          (ne_of_lt (lt_of_lt_of_le hwq_o (Nat.le_add_right _ q)))
          (ne_of_lt (lt_of_lt_of_le hwq_i (Nat.le_add_right _ q)))).trans hwd_k)))
      fun u6 ⟨t7, g6⟩ => ?_
    have j6 := tieKeep_step j5 (by decide) g6
    refine tieRuns_bind hw (tie_a_add_mul_c hw dvTmp8 dvWorkC dvTmp4 3 (by decide) (by decide)
      (by decide) (tieKeep_reg j6 (by decide) (h04_r _ _ (by decide) rAI))
      (tieKeep_reg j6 (by decide) h4_4) ha_w') fun u7 ⟨t8, g7⟩ => ?_
    have j7 := tieKeep_step j6 (by decide) g7
    refine tieRuns_post (tie_s3 hw dvTmp8 dvV dvTmp6 dvTmp7
      (by decide) (by decide) (by decide) (by decide) t8
      (tieKeep_reg j7 (by decide) (h04_r _ _ (by decide) rV))
      (tie_fs g7 (by decide) (tie_fs g6 (by decide) t6)) (tie_fs g7 (by decide) t7)
      haq300 haq2_w) fun u8 ⟨a0, a1, a2, g8⟩ => ?_
    have h8_fr : ∀ x, 32 ≤ x → x ∉ tieTrueBodyClobs → x ≠ outLP + 1 + q → x ≠ inLP + 1 + q →
        tieDisjOut (arcInP + 3 * (rowT + q)) 3 x → u8 x = wk x := fun x hx hn h1 h2 h3 =>
      (g8 x hx h3).trans ((j7 x hx (tie_nmsub (by decide) hn)).trans
        (h4_fr x hx (tie_nmsub (by decide) hn) h1 h2))
    refine ⟨(h8_fr _ (by decide) (by decide) (tie_reg_ne (by decide) hoq300)
        (tie_reg_ne (by decide) hiq300) (Or.inl (tie_reg_lt (by decide) haq300))).trans hki,
      (h8_fr _ (by decide) (by decide) (tie_reg_ne (by decide) hoq300)
        (tie_reg_ne (by decide) hiq300) (Or.inl (tie_reg_lt (by decide) haq300))).trans hkb,
      fun h hh => ?_, fun x hx hn h1 h2 h3 => ?_⟩
    · by_cases heq : h.val = q
      · have hhh : h = ⟨q, hq⟩ := Fin.ext heq
        subst hhh
        refine ⟨(g8 _ (tie_32 hoq300) (Or.inl hoq_aq)).trans
            (tieKeep_mem j7 h678_300 hoq300 ((g4 _ (tie_32 hoq300) (ne_of_lt hoq_iq)).trans so)),
          (g8 _ (tie_32 hiq300) (Or.inl hiq_aq)).trans
            (tieKeep_mem j7 h678_300 hiq300
              (si.trans (by change baseT + v + q * d = baseT + (q * d + v); ring))),
          a0, a1.trans (hdst_eq q), a2⟩
      · have hlt : h.val < q := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hh) heq
        obtain ⟨p0, p1, p2, p3, p4⟩ := hprev h hlt
        have hm : ∀ x, 300 ≤ x → x ≠ outLP + 1 + q → x ≠ inLP + 1 + q →
            tieDisjOut (arcInP + 3 * (rowT + q)) 3 x → u8 x = wk x := fun x hx =>
          h8_fr x (tie_32 hx) (tie_nm300 hbcl300 hx)
        have hma : ∀ t, t < 3 → u8 (arcInP + 3 * (rowT + h.val) + t) =
            wk (arcInP + 3 * (rowT + h.val) + t) := fun t ht =>
          have hge : arcInP ≤ arcInP + 3 * (rowT + h.val) + t :=
            le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
          hm _ (le_trans ha300 hge) (ne_of_gt (lt_of_lt_of_le (lt_trans hoq_iq hiq_a) hge))
            (ne_of_gt (lt_of_lt_of_le hiq_a hge))
            (Or.inl (tie_str_lt (Nat.add_lt_add_left hlt rowT) ht le_rfl))
        have hoh_lt : outLP + 1 + h.val < outLP + 1 + q := Nat.add_lt_add_left hlt _
        have hih_lt : inLP + 1 + h.val < inLP + 1 + q := Nat.add_lt_add_left hlt _
        exact ⟨(hm _ (tie_300_add ho1_300 _) (ne_of_lt hoh_lt) (ne_of_lt (lt_trans hoh_lt hoq_iq))
            (Or.inl (lt_trans hoh_lt hoq_aq))).trans p0,
          (hm _ (tie_300_add hi1_300 _) (ne_of_gt (lt_of_lt_of_le hoq_i (Nat.le_add_right _ _)))
            (ne_of_lt hih_lt) (Or.inl (lt_trans hih_lt hiq_aq))).trans p1,
          (hma 0 (by decide)).trans p2, (hma 1 (by decide)).trans p3,
          (hma 2 (by decide)).trans p4⟩
    · exact (h8_fr x hx (tie_nmsub (by decide) hn)
        (tie_out_ne (Nat.le_add_right _ q) (Nat.add_lt_add_left hq _) h1)
        (tie_out_ne (Nat.le_add_right _ q) (Nat.add_lt_add_left hq _) h2)
        (tie_out_sub (Nat.add_le_add_left (Nat.mul_le_mul_left 3 (Nat.le_add_right _ q)) _)
          haq_end h3)).trans (hfr x hx hn h1 h2 h3)
  · exact ⟨fun h => hprev h h.isLt, fun x hx hn h1 h2 h3 =>
      (hfr x hx (tie_nmsub (by decide) hn) h1 h2 h3).trans (k6 x hx (tie_nmsub (by decide) hn))⟩

private def tieLoadInWdClobs : List ℕ := [dvTmp6, dvTmp7, dvTmp8, dvTmpA, dvTmpB, dvTmpC]

private lemma tie_run_loadInWd {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (n L nX ix h oldLaneV graphP widthsP inX inH inDisp wd : ℕ)
    (hnw : n < w) (hLw : L < w)
    (hix : ix < nX) (hh : h < 2 ^ n) (hoL : oldLaneV < 2 ^ L)
    (hiX : inX < nX) (hiH : inH < 2 ^ n) (hiD : inDisp < 2 ^ L)
    (hg300 : 300 ≤ graphP) (hg_w : graphP + 6 * (nX * 2 ^ n) < 2 ^ w)
    (hw300 : 300 ≤ widthsP) (hw_w : widthsP + nX * 2 ^ L * 2 ^ n < 2 ^ w)
    (hm3 : wm (graphP + 6 * (ix * 2 ^ n + h) + 3) = inX)
    (hm4 : wm (graphP + 6 * (ix * 2 ^ n + h) + 4) = inH)
    (hm5 : wm (graphP + 6 * (ix * 2 ^ n + h) + 5) = inDisp)
    (hmW : wm (widthsP + (inX * 2 ^ L + (oldLaneV ^^^ inDisp)) * 2 ^ n + inH) = wd)
    (rXD : wm dvTmp2 = ix * 2 ^ n) (rI : wm dvI = h) (rG : wm dvCurGraph = graphP)
    (rOL : wm dvWorkF = oldLaneV) (rL : wm dvCurL = L) (rW : wm dvCurWidths = widthsP) :
    tieRuns w R A u Dc (tieHLoadInWd n) (70 * w + 1450) wm
      (fun wm' => wm' dvTmpC = wd ∧ tieKeep tieLoadInWdClobs wm wm') := by
  have hs : ix * 2 ^ n + h < nX * 2 ^ n := tie_mul_add_lt hix hh
  have hx : oldLaneV ^^^ inDisp < 2 ^ L := Nat.xor_lt_two_pow hoL hiD
  have hip : inX * 2 ^ L + (oldLaneV ^^^ inDisp) < nX * 2 ^ L := tie_mul_add_lt hiX hx
  have hwi : (inX * 2 ^ L + (oldLaneV ^^^ inDisp)) * 2 ^ n + inH < nX * 2 ^ L * 2 ^ n :=
    tie_mul_add_lt hip hiH
  have hnp_le : nX * 2 ^ L ≤ nX * 2 ^ L * 2 ^ n := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos n)
  have hcl300 : ∀ y ∈ tieLoadInWdClobs, y < 300 := by decide
  have hcost : 120 + ((66 * w + 210) + (150 + (150 + (150 +
      (120 + (180 + (180 + 150))))))) ≤ 70 * w + 1450 :=
    tie_lin_le (a := 66) (b := 1410) (by ring) (by decide) (by decide)
  refine tieRuns_le ?_ hcost; clear hcost
  dsimp only [tieHLoadInWd, mSeqList]
  refine tieRuns_bind hw (tie_a_add_v hw dvTmp6 dvTmp2 dvI (by decide) (by decide)
    rXD rI (by omega)) fun w1 ⟨v1, f1⟩ => ?_
  have k1 := tieKeep_step (tieKeep_refl tieLoadInWdClobs wm) (by decide) f1
  refine tieRuns_bind hw (tie_a_add_mul_c hw dvTmp6 dvCurGraph dvTmp6 6 (by decide) (by decide)
    (by decide) (tieKeep_reg k1 (by decide) rG) v1 (by omega)) fun w2 ⟨v2, f2⟩ => ?_
  have k2 := tieKeep_step k1 (by decide) f2
  refine tieRuns_bind hw (tie_a_ld_c hw dvTmp7 dvTmp6 3 (by decide) v2 (by omega) (by omega)
    (tieKeep_mem k2 hcl300 (by omega) hm3)) fun w3 ⟨v3, f3⟩ => ?_
  have k3 := tieKeep_step k2 (by decide) f3
  refine tieRuns_bind hw (tie_a_ld_c hw dvTmp8 dvTmp6 4 (by decide)
    (tie_fs f3 (by decide) v2) (by omega) (by omega)
    (tieKeep_mem k3 hcl300 (by omega) hm4)) fun w4 ⟨v4, f4⟩ => ?_
  have k4 := tieKeep_step k3 (by decide) f4
  refine tieRuns_bind hw (tie_a_ld_c hw dvTmpA dvTmp6 5 (by decide)
    (tie_fs f4 (by decide) (tie_fs f3 (by decide) v2)) (by omega) (by omega)
    (tieKeep_mem k4 hcl300 (by omega) hm5)) fun w5 ⟨v5, f5⟩ => ?_
  have k5 := tieKeep_step k4 (by decide) f5
  refine tieRuns_bind hw (tie_a_xor_v hw dvTmpB dvWorkF dvTmpA (by decide) (by decide)
    (tieKeep_reg k5 (by decide) rOL) v5) fun w6 ⟨v6, f6⟩ => ?_
  have k6 := tieKeep_step k5 (by decide) f6
  refine tieRuns_bind hw (tie_a_add_shl_v hw dvTmpB dvTmpB dvTmp7 dvCurL
    (by decide) (by decide) (by decide) v6
    (tie_fs f6 (by decide) (tie_fs f5 (by decide) (tie_fs f4 (by decide) v3)))
    (tieKeep_reg k6 (by decide) rL) hLw (by omega)) fun w7 ⟨v7, f7⟩ => ?_
  have v7' : w7 dvTmpB = inX * 2 ^ L + (oldLaneV ^^^ inDisp) := by rw [v7, Nat.add_comm]
  have k7 := tieKeep_step k6 (by decide) f7
  refine tieRuns_bind hw (tie_a_add_shl_c hw dvTmpB dvTmp8 dvTmpB n (by decide) (by decide)
    (tie_fs f7 (by decide) (tie_fs f6 (by decide) (tie_fs f5 (by decide) v4)))
    v7' hnw (by omega)) fun w8 ⟨v8, f8⟩ => ?_
  have k8 := tieKeep_step k7 (by decide) f8
  have hwa : widthsP + (inH + (inX * 2 ^ L + (oldLaneV ^^^ inDisp)) * 2 ^ n) =
      widthsP + (inX * 2 ^ L + (oldLaneV ^^^ inDisp)) * 2 ^ n + inH := by omega
  refine tieRuns_post (tie_a_ld_vv hw dvTmpC dvCurWidths dvTmpB (by decide) (by decide)
    (tieKeep_reg k8 (by decide) rW) v8 (by omega) (by omega)
    ((congrArg w8 hwa).trans (tieKeep_mem k8 hcl300 (by omega) hmW))) fun w9 ⟨v9, f9⟩ => ?_
  exact ⟨v9, tieKeep_step k8 (by decide) f9⟩

private def tieFalseBodyClobs : List ℕ := [dvTmp4, dvTmp5] ++ tieLoadInWdClobs
private def tieFalseClobs : List ℕ :=
  [dvTmp1, dvTmp2, dvTmp3, dvAcc2, dvTmpE, dvTmpF, dvI, dvIBnd] ++ tieFalseBodyClobs

private lemma tie_run_falseLoop {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (n L' L nX pIdx ig v ix oldLaneV baseF graphP widthsP outLP inLP arcInP : ℕ)
    (inXF inHF inDF wdF : Fin (2 ^ n) → ℕ)
    (hL : L = n + L') (hLw : L < w) (hix : ix < nX) (hv : v < 2 ^ n) (hig : ig < 2 ^ L')
    (hoL : oldLaneV < 2 ^ L) (hnp_w : nX * 2 ^ L < 2 ^ w)
    (hiB : ∀ h : Fin (2 ^ n), inXF h < nX ∧ inHF h < 2 ^ n ∧ inDF h < 2 ^ L)
    (hg300 : 300 ≤ graphP) (hg_le : graphP + 6 * (nX * 2 ^ n) ≤ widthsP)
    (hwd_le : widthsP + nX * 2 ^ L * 2 ^ n ≤ outLP)
    (ho_le : outLP + 1 + 2 * 2 ^ n ≤ inLP) (hi_le : inLP + 1 + 2 * 2 ^ n ≤ arcInP)
    (hbF_w : baseF + 2 ^ n * 2 ^ n < 2 ^ w)
    (ha_w : arcInP + 3 * (baseF + v * 2 ^ n + 2 ^ n) < 2 ^ w)
    (hmG : ∀ h : Fin (2 ^ n),
      wm (graphP + 6 * (ix * 2 ^ n + h.val) + 3) = inXF h ∧
      wm (graphP + 6 * (ix * 2 ^ n + h.val) + 4) = inHF h ∧
      wm (graphP + 6 * (ix * 2 ^ n + h.val) + 5) = inDF h)
    (hmW : ∀ h : Fin (2 ^ n),
      wm (widthsP + (inXF h * 2 ^ L + (oldLaneV ^^^ inDF h)) * 2 ^ n + inHF h) = wdF h)
    (rBF : wm dvScore0 = baseF) (rV2 : wm dvAux2 = v) (rIx : wm dvAux3 = ix)
    (rP0 : wm dvP0 = outLP) (rP1 : wm dvP1 = inLP) (rD : wm dvCurD = 2 ^ n)
    (rXL : wm dvWorkE = ix * 2 ^ L) (rIg : wm dvAux0 = ig) (rOL : wm dvWorkF = oldLaneV)
    (rG : wm dvCurGraph = graphP) (rW : wm dvCurWidths = widthsP) (rL : wm dvCurL = L)
    (rLp : wm dvStageM = L') (rAI : wm dvWorkC = arcInP) (rV : wm dvV = pIdx) :
    let d := 2 ^ n
    let rowF := baseF + v * d
    tieRuns w R A u Dc (tieHFalseLoop n) (1300 + d * (140 * w + 3000)) wm
      (fun wm' =>
        (∀ h : Fin d,
          wm' (outLP + 1 + d + h.val) = rowF + h.val ∧
          wm' (inLP + 1 + d + h.val) = baseF + (h.val * d + v) ∧
          wm' (arcInP + 3 * (rowF + h.val)) = pIdx ∧
          wm' (arcInP + 3 * (rowF + h.val) + 1) = (ix * d + h.val) * 2 ^ L' + ig ∧
          wm' (arcInP + 3 * (rowF + h.val) + 2) = wdF h) ∧
        ∀ x, 32 ≤ x → x ∉ tieFalseClobs →
          tieDisjOut (outLP + 1 + d) d x → tieDisjOut (inLP + 1 + d) d x →
          tieDisjOut (arcInP + 3 * rowF) (3 * d) x → wm' x = wm x) := by
  intro d rowF
  change v < d at hv
  change graphP + 6 * (nX * d) ≤ widthsP at hg_le
  change widthsP + nX * 2 ^ L * d ≤ outLP at hwd_le
  change outLP + 1 + 2 * d ≤ inLP at ho_le
  change inLP + 1 + 2 * d ≤ arcInP at hi_le
  change baseF + d * d < 2 ^ w at hbF_w
  change arcInP + 3 * (baseF + v * d + d) < 2 ^ w at ha_w
  have hvd : v * d + d ≤ d * d := tie_blk_le hv
  have hxd : ix * d < nX * d := Nat.mul_lt_mul_of_pos_right hix (Nat.two_pow_pos n)
  have h2L_eq : d * 2 ^ L' = 2 ^ L := by dsimp only [d]; rw [hL, pow_add]
  have hdst_eq : ∀ h : ℕ, ix * 2 ^ L + ig + h * 2 ^ L' = (ix * d + h) * 2 ^ L' + ig := fun h => by
    rw [Nat.add_mul, Nat.mul_assoc, h2L_eq]; omega
  have hdst_lt : ∀ h : ℕ, h < d → (ix * d + h) * 2 ^ L' + ig < nX * 2 ^ L := fun h hh => by
    have := tie_mul_add_lt (tie_mul_add_lt hix hh) hig
    rwa [Nat.mul_assoc, h2L_eq] at this
  have hxLig_w : ix * 2 ^ L + ig < 2 ^ w := by
    have h0 := hdst_lt 0 (Nat.two_pow_pos n)
    have he := hdst_eq 0; simp only [Nat.zero_mul, Nat.add_zero] at he h0; omega
  have hg_w' : graphP + 6 * (nX * d) < 2 ^ w := by omega
  have hw300 : 300 ≤ widthsP := by omega
  have hwd_w' : widthsP + nX * 2 ^ L * d < 2 ^ w := by omega
  have hnw : n < w := by omega
  have hLpw : L' < w := by omega
  have ho300 : 300 ≤ outLP := le_trans (tie_300_add hw300 _) hwd_le
  have ho1d_300 : 300 ≤ outLP + 1 + d := tie_300_add (tie_300_add ho300 1) d
  have hi300 : 300 ≤ inLP := le_trans (tie_300_add (tie_300_add ho300 1) _) ho_le
  have hi1d_300 : 300 ≤ inLP + 1 + d := tie_300_add (tie_300_add hi300 1) d
  have ha300 : 300 ≤ arcInP := le_trans (tie_300_add (tie_300_add hi300 1) _) hi_le
  have har_300 : 300 ≤ arcInP + 3 * rowF := tie_300_add ha300 _
  have ho_le' : outLP + 1 + d + d ≤ inLP := by omega
  have hi_le' : inLP + 1 + d + d ≤ arcInP := by omega
  have hrow_w : rowF < 2 ^ w := by dsimp only [rowF]; omega
  have hxd_w : ix * d < 2 ^ w := by omega
  have ho1d_w : outLP + 1 + d < 2 ^ w := by omega
  have hi1d_w : inLP + 1 + d < 2 ^ w := by omega
  have hbv_w : baseF + v < 2 ^ w := by omega
  let pcl := [dvTmp1, dvTmp2, dvTmp3, dvAcc2, dvTmpE, dvTmpF]
  let lcl := dvI :: dvIBnd :: tieFalseBodyClobs
  have hpcl300 : ∀ y ∈ pcl, y < 300 := by decide
  have hlcl300 : ∀ y ∈ lcl, y < 300 := by decide
  have hbcl300 : ∀ y ∈ tieFalseBodyClobs, y < 300 := by decide
  have h45_300 : ∀ y ∈ [dvTmp4, dvTmp5], y < 300 := by decide
  have hli_300 : ∀ y ∈ tieLoadInWdClobs, y < 300 := by decide
  have hcost : 180 + (120 + (120 + (120 + (120 + (120 + (120 + (120 +
      (200 + d * (140 * w + 2800 + 200))))))))) ≤ 1300 + d * (140 * w + 3000) :=
    le_trans (le_of_eq (by ring : _ = 1220 + d * (140 * w + 3000)))
      (Nat.add_le_add_right (by decide) _)
  refine tieRuns_le ?_ hcost; clear hcost
  dsimp only [tieHFalseLoop, mSeqList]
  refine tieRuns_bind hw (tie_a_add_shl_c hw dvTmp1 dvScore0 dvAux2 n (by decide) (by decide)
    rBF rV2 hnw hrow_w) fun w1 ⟨v1, f1⟩ => ?_
  have k1 := tieKeep_step (tieKeep_refl pcl wm) (by decide) f1
  refine tieRuns_bind hw (tie_a_shl_c hw dvTmp2 dvAux3 n (by decide)
    (tieKeep_reg k1 (by decide) rIx) hnw hxd_w) fun w2 ⟨v2, f2⟩ => ?_
  have k2 := tieKeep_step k1 (by decide) f2
  refine tieRuns_bind hw (tie_a_add_c hw dvTmp3 dvP0 1 (by decide)
    (tieKeep_reg k2 (by decide) rP0) (lt_of_le_of_lt (Nat.le_add_right _ d) ho1d_w))
    fun w3 ⟨v3, f3⟩ => ?_
  have k3 := tieKeep_step k2 (by decide) f3
  refine tieRuns_bind hw (tie_a_add_v hw dvTmp3 dvTmp3 dvCurD (by decide) (by decide)
    v3 (tieKeep_reg k3 (by decide) rD) ho1d_w) fun w4 ⟨v4, f4⟩ => ?_
  have k4 := tieKeep_step k3 (by decide) f4
  refine tieRuns_bind hw (tie_a_add_c hw dvAcc2 dvP1 1 (by decide)
    (tieKeep_reg k4 (by decide) rP1) (lt_of_le_of_lt (Nat.le_add_right _ d) hi1d_w))
    fun w5 ⟨v5, f5⟩ => ?_
  have k5 := tieKeep_step k4 (by decide) f5
  refine tieRuns_bind hw (tie_a_add_v hw dvAcc2 dvAcc2 dvCurD (by decide) (by decide)
    v5 (tieKeep_reg k5 (by decide) rD) hi1d_w) fun w6 ⟨v6, f6⟩ => ?_
  have k6 := tieKeep_step k5 (by decide) f6
  refine tieRuns_bind hw (tie_a_add_v hw dvTmpE dvWorkE dvAux0 (by decide) (by decide)
    (tieKeep_reg k6 (by decide) rXL) (tieKeep_reg k6 (by decide) rIg) hxLig_w)
    fun w7 ⟨v7, f7⟩ => ?_
  have k7 := tieKeep_step k6 (by decide) f7
  refine tieRuns_bind hw (tie_a_add_v hw dvTmpF dvScore0 dvAux2 (by decide) (by decide)
    (tieKeep_reg k7 (by decide) rBF) (tieKeep_reg k7 (by decide) rV2) hbv_w)
    fun w8 ⟨v8, f8⟩ => ?_
  have k8 := tieKeep_step k7 (by decide) f8
  have h8_1 : w8 dvTmp1 = rowF := tie_fs f8 (by decide) (tie_fs f7 (by decide)
    (tie_fs f6 (by decide) (tie_fs f5 (by decide) (tie_fs f4 (by decide)
      (tie_fs f3 (by decide) (tie_fs f2 (by decide) v1))))))
  have h8_2 : w8 dvTmp2 = ix * d := tie_fs f8 (by decide) (tie_fs f7 (by decide)
    (tie_fs f6 (by decide) (tie_fs f5 (by decide) (tie_fs f4 (by decide)
      (tie_fs f3 (by decide) v2)))))
  have h8_3 : w8 dvTmp3 = outLP + 1 + d := tie_fs f8 (by decide) (tie_fs f7 (by decide)
    (tie_fs f6 (by decide) (tie_fs f5 (by decide) v4)))
  have h8_a2 : w8 dvAcc2 = inLP + 1 + d := tie_fs f8 (by decide) (tie_fs f7 (by decide) v6)
  have h8_e : w8 dvTmpE = ix * 2 ^ L + ig := tie_fs f8 (by decide) v7
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun q wk =>
    (∀ h : Fin d, h.val < q →
      wk (outLP + 1 + d + h.val) = rowF + h.val ∧
      wk (inLP + 1 + d + h.val) = baseF + (h.val * d + v) ∧
      wk (arcInP + 3 * (rowF + h.val)) = pIdx ∧
      wk (arcInP + 3 * (rowF + h.val) + 1) = (ix * d + h.val) * 2 ^ L' + ig ∧
      wk (arcInP + 3 * (rowF + h.val) + 2) = wdF h) ∧
    ∀ x, 32 ≤ x → x ∉ lcl → tieDisjOut (outLP + 1 + d) d x → tieDisjOut (inLP + 1 + d) d x →
      tieDisjOut (arcInP + 3 * rowF) (3 * d) x → wk x = w8 x
  refine tieRuns_post (tieRuns_for0 hw dvI dvIBnd dvCurD _ (140 * w + 2800) d
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    (tieKeep_reg k8 (by decide) rD) Inv
    (fun q wa wb hf ⟨hp, hk⟩ => ⟨fun h hh => by
        have hm : ∀ x, 300 ≤ x → wb x = wa x := fun x hx =>
          hf x (tie_32 hx) (tie_ne_reg (by decide) hx) (tie_ne_reg (by decide) hx)
        obtain ⟨a, b, c, e, f⟩ := hp h hh
        have haq := tie_300_add ha300 (3 * (rowF + h.val))
        exact ⟨(hm _ (tie_300_add ho1d_300 _)).trans a, (hm _ (tie_300_add hi1d_300 _)).trans b,
          (hm _ haq).trans c, (hm _ (tie_300_add haq 1)).trans e,
          (hm _ (tie_300_add haq 2)).trans f⟩,
      fun x hx hn h1 h2 h3 => (hf x hx (tie_ne_nm (by decide) hn)
        (tie_ne_nm (by decide) hn)).trans (hk x hx hn h1 h2 h3)⟩)
    ⟨fun _ hh => absurd hh (Nat.not_lt_zero _), fun _ _ _ _ _ _ => rfl⟩
    (fun q hq wk hki hkb ⟨hprev, hfr⟩ => ?_)) fun wf ⟨hprev, hfr⟩ => ?_
  · let qf : Fin d := ⟨q, hq⟩
    obtain ⟨hqX, hqH, hqD⟩ := hiB qf
    obtain ⟨hg3, hg4, hg5⟩ := hmG qf
    have hreg : ∀ s val, 32 ≤ s ∧ s < 300 ∧ s ∉ lcl → w8 s = val → wk s = val :=
      fun s _ ⟨h1, h2, hn⟩ hv0 => (hfr s h1 hn (Or.inl (tie_reg_lt h2 ho1d_300))
        (Or.inl (tie_reg_lt h2 hi1d_300)) (Or.inl (tie_reg_lt h2 har_300))).trans hv0
    have hqd : q * d + v < d * d := tie_mul_add_lt hq hv
    have hsq : ix * d + q < nX * d := tie_mul_add_lt hix hq
    have hwi : (inXF qf * 2 ^ L + (oldLaneV ^^^ inDF qf)) * d + inHF qf < nX * 2 ^ L * d :=
      tie_mul_add_lt (tie_mul_add_lt hqX (Nat.xor_lt_two_pow hoL hqD)) hqH
    have hoq300 : 300 ≤ outLP + 1 + d + q := tie_300_add ho1d_300 q
    have hiq300 : 300 ≤ inLP + 1 + d + q := tie_300_add hi1d_300 q
    have haq300 : 300 ≤ arcInP + 3 * (rowF + q) := tie_300_add ha300 _
    have hoq_i : outLP + 1 + d + q < inLP + 1 + d :=
      lt_of_lt_of_le (tie_add_lt hq ho_le') (le_trans (Nat.le_add_right _ 1) (Nat.le_add_right _ d))
    have hoq_iq : outLP + 1 + d + q < inLP + 1 + d + q :=
      lt_of_lt_of_le hoq_i (Nat.le_add_right _ q)
    have hiq_a : inLP + 1 + d + q < arcInP := tie_add_lt hq hi_le'
    have hiq_aq : inLP + 1 + d + q < arcInP + 3 * (rowF + q) :=
      lt_of_lt_of_le hiq_a (Nat.le_add_right _ _)
    have hoq_aq : outLP + 1 + d + q < arcInP + 3 * (rowF + q) := lt_trans hoq_iq hiq_aq
    have haq_end : arcInP + 3 * (rowF + q) + 3 ≤ arcInP + 3 * rowF + 3 * d := by omega
    have haq2_w : arcInP + 3 * (rowF + q) + 2 < 2 ^ w := by dsimp only [rowF]; omega
    have ha_w' : arcInP + 3 * (rowF + q) < 2 ^ w :=
      lt_trans (Nat.lt_add_of_pos_right (by decide)) haq2_w
    have hrq_w : rowF + q < 2 ^ w := by dsimp only [rowF]; omega
    have hbvq_w : baseF + v + q * d < 2 ^ w := by omega
    have hdst_w : ix * 2 ^ L + ig + q * 2 ^ L' < 2 ^ w := by
      rw [hdst_eq q]; exact lt_trans (hdst_lt q hq) hnp_w
    have hbcost : 120 + (180 + (150 + (150 + ((70 * w + 1450) +
        (180 + ((66 * w + 210) + 360)))))) ≤ 140 * w + 2800 :=
      tie_lin_le (a := 136) (b := 2800) (by ring) (by decide) (by decide)
    refine tieRuns_le ?_ hbcost; clear hbcost
    refine tieRuns_bind hw (tie_a_add_v hw dvTmp4 dvTmp1 dvI (by decide) (by decide)
      (hreg _ _ (by decide) h8_1) hki hrq_w) fun u1 ⟨t4, g1⟩ => ?_
    refine tieRuns_bind hw (tie_a_add_shl_c hw dvTmp5 dvTmpF dvI n (by decide) (by decide)
      (tie_fs g1 (by decide) (hreg _ _ (by decide) v8))
      (tie_fs g1 (by decide) hki) hnw hbvq_w) fun u2 ⟨t5, g2⟩ => ?_
    have h2_i := tie_fs g2 (by decide) (tie_fs g1 (by decide) hki)
    have h2_4 := tie_fs g2 (by decide) t4
    refine tieRuns_bind hw (tie_s_vv hw dvTmp3 dvI dvTmp4 (by decide) (by decide) (by decide)
      (tie_fs g2 (by decide) (tie_fs g1 (by decide) (hreg _ _ (by decide) h8_3)))
      h2_i h2_4 (lt_trans hoq_aq ha_w')) fun u3 ⟨so, g3⟩ => ?_
    refine tieRuns_bind hw (tie_s_vv hw dvAcc2 dvI dvTmp5 (by decide) (by decide) (by decide)
      (tie_fh g3 (by decide) hoq300 (tie_fs g2 (by decide) (tie_fs g1 (by decide)
        (hreg _ _ (by decide) h8_a2))))
      (tie_fh g3 (by decide) hoq300 h2_i) (tie_fh g3 (by decide) hoq300 t5)
      (lt_trans hiq_aq ha_w')) fun u4 ⟨si, g4⟩ => ?_
    have h4_fr : ∀ x, 32 ≤ x → x ∉ [dvTmp4, dvTmp5] → x ≠ outLP + 1 + d + q →
        x ≠ inLP + 1 + d + q → u4 x = wk x := fun x hx hn h1 h2 =>
      (g4 x hx h2).trans ((g3 x hx h1).trans ((g2 x hx (tie_ne_nm (by decide) hn)).trans
        (g1 x hx (tie_ne_nm (by decide) hn))))
    have h4_r : ∀ s val, 32 ≤ s ∧ s < 300 ∧ s ∉ [dvTmp4, dvTmp5] → wk s = val → u4 s = val :=
      fun s _ ⟨h1, h2, hn⟩ hv0 =>
        (h4_fr s h1 hn (tie_reg_ne h2 hoq300) (tie_reg_ne h2 hiq300)).trans hv0
    have h04_r : ∀ s val, 32 ≤ s ∧ s < 300 ∧ s ∉ tieFalseClobs → wm s = val → u4 s = val :=
      fun s _ ⟨h1, h2, hn⟩ hv0 => h4_r s _ ⟨h1, h2, tie_nmsub (by decide) hn⟩
        (hreg s _ ⟨h1, h2, tie_nmsub (by decide) hn⟩
          (tieKeep_reg k8 ⟨h1, tie_nmsub (by decide) hn⟩ hv0))
    have h4_m : ∀ x val, 300 ≤ x → x < outLP → wm x = val → u4 x = val := fun x _ h1 h2 hv0 =>
      have hxo : x < outLP + 1 + d :=
        lt_of_lt_of_le h2 (le_trans (Nat.le_add_right _ 1) (Nat.le_add_right _ d))
      have hxoq : x < outLP + 1 + d + q := lt_of_lt_of_le hxo (Nat.le_add_right _ q)
      (h4_fr x (tie_32 h1) (tie_nm300 h45_300 h1) (ne_of_lt hxoq)
        (ne_of_lt (lt_trans hxoq hoq_iq))).trans
        ((hfr x (tie_32 h1) (tie_nm300 hlcl300 h1) (Or.inl hxo) (Or.inl (lt_trans hxoq hoq_i))
          (Or.inl (lt_of_lt_of_le (lt_trans (lt_trans hxoq hoq_iq) hiq_a)
            (Nat.le_add_right _ _)))).trans (tieKeep_mem k8 hpcl300 h1 hv0))
    have h4_4 := tie_fh g4 (by decide) hiq300 (tie_fh g3 (by decide) hoq300 h2_4)
    have h4_i := h4_r _ _ (by decide) hki
    have hg_o : graphP + 6 * (nX * d) ≤ outLP :=
      le_trans hg_le (le_trans (Nat.le_add_right _ _) hwd_le)
    have hgq_m : ∀ t val, t < 6 → wm (graphP + 6 * (ix * d + q) + t) = val →
        u4 (graphP + 6 * (ix * d + q) + t) = val := fun t _ ht hv0 =>
      h4_m _ _ (tie_300_add (tie_300_add hg300 _) t) (tie_str_lt hsq ht hg_o) hv0
    have hmwq : wm (widthsP + (inXF qf * 2 ^ L + (oldLaneV ^^^ inDF qf)) * d + inHF qf) = wdF qf :=
      hmW qf
    refine tieRuns_bind hw (tie_run_loadInWd hw n L nX ix q oldLaneV graphP widthsP
      (inXF qf) (inHF qf) (inDF qf) (wdF qf) hnw hLw hix hq hoL hqX hqH hqD
      hg300 hg_w' hw300 hwd_w'
      (hgq_m 3 _ (by decide) hg3) (hgq_m 4 _ (by decide) hg4) (hgq_m 5 _ (by decide) hg5)
      (h4_m (widthsP + (inXF qf * 2 ^ L + (oldLaneV ^^^ inDF qf)) * d + inHF qf) _
        (tie_300_add (tie_300_add hw300 _) _) (tie_add2_lt hwi hwd_le) hmwq)
      (h4_r _ _ (by decide) (hreg _ _ (by decide) h8_2)) h4_i
      (h04_r _ _ (by decide) rG) (h04_r _ _ (by decide) rOL)
      (h04_r _ _ (by decide) rL) (h04_r _ _ (by decide) rW))
      fun u5 ⟨tC, j5⟩ => ?_
    refine tieRuns_bind hw (tie_a_add_shl_v hw dvTmp6 dvTmpE dvI dvStageM
      (by decide) (by decide) (by decide)
      (tieKeep_reg j5 (by decide) (h4_r _ _ (by decide) (hreg _ _ (by decide) h8_e)))
      (tieKeep_reg j5 (by decide) h4_i)
      (tieKeep_reg j5 (by decide) (h04_r _ _ (by decide) rLp)) hLpw hdst_w) fun u6 ⟨t6, g6⟩ => ?_
    have j6 := tieKeep_step j5 (by decide) g6
    refine tieRuns_bind hw (tie_a_add_mul_c hw dvTmp7 dvWorkC dvTmp4 3 (by decide) (by decide)
      (by decide) (tieKeep_reg j6 (by decide) (h04_r _ _ (by decide) rAI))
      (tieKeep_reg j6 (by decide) h4_4) ha_w') fun u7 ⟨t7, g7⟩ => ?_
    have j7 := tieKeep_step j6 (by decide) g7
    refine tieRuns_post (tie_s3 hw dvTmp7 dvV dvTmp6 dvTmpC
      (by decide) (by decide) (by decide) (by decide) t7
      (tieKeep_reg j7 (by decide) (h04_r _ _ (by decide) rV))
      (tie_fs g7 (by decide) t6) (tie_fs g7 (by decide) (tie_fs g6 (by decide) tC))
      haq300 haq2_w) fun u8 ⟨a0, a1, a2, g8⟩ => ?_
    have h8_fr : ∀ x, 32 ≤ x → x ∉ tieFalseBodyClobs → x ≠ outLP + 1 + d + q →
        x ≠ inLP + 1 + d + q → tieDisjOut (arcInP + 3 * (rowF + q)) 3 x → u8 x = wk x :=
      fun x hx hn h1 h2 h3 =>
        (g8 x hx h3).trans ((j7 x hx (tie_nmsub (by decide) hn)).trans
          (h4_fr x hx (tie_nmsub (by decide) hn) h1 h2))
    refine ⟨(h8_fr _ (by decide) (by decide) (tie_reg_ne (by decide) hoq300)
        (tie_reg_ne (by decide) hiq300) (Or.inl (tie_reg_lt (by decide) haq300))).trans hki,
      (h8_fr _ (by decide) (by decide) (tie_reg_ne (by decide) hoq300)
        (tie_reg_ne (by decide) hiq300) (Or.inl (tie_reg_lt (by decide) haq300))).trans hkb,
      fun h hh => ?_, fun x hx hn h1 h2 h3 => ?_⟩
    · by_cases heq : h.val = q
      · have hhh : h = qf := Fin.ext heq
        subst hhh
        refine ⟨(g8 _ (tie_32 hoq300) (Or.inl hoq_aq)).trans
            (tieKeep_mem j7 hli_300 hoq300 ((g4 _ (tie_32 hoq300) (ne_of_lt hoq_iq)).trans so)),
          (g8 _ (tie_32 hiq300) (Or.inl hiq_aq)).trans
            (tieKeep_mem j7 hli_300 hiq300
              (si.trans (by change baseF + v + q * d = baseF + (q * d + v); ring))),
          a0, a1.trans (hdst_eq q), a2⟩
      · have hlt : h.val < q := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hh) heq
        obtain ⟨p0, p1, p2, p3, p4⟩ := hprev h hlt
        have hm : ∀ x, 300 ≤ x → x ≠ outLP + 1 + d + q → x ≠ inLP + 1 + d + q →
            tieDisjOut (arcInP + 3 * (rowF + q)) 3 x → u8 x = wk x := fun x hx =>
          h8_fr x (tie_32 hx) (tie_nm300 hbcl300 hx)
        have hma : ∀ t, t < 3 → u8 (arcInP + 3 * (rowF + h.val) + t) =
            wk (arcInP + 3 * (rowF + h.val) + t) := fun t ht =>
          have hge : arcInP ≤ arcInP + 3 * (rowF + h.val) + t :=
            le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
          hm _ (le_trans ha300 hge) (ne_of_gt (lt_of_lt_of_le (lt_trans hoq_iq hiq_a) hge))
            (ne_of_gt (lt_of_lt_of_le hiq_a hge))
            (Or.inl (tie_str_lt (Nat.add_lt_add_left hlt rowF) ht le_rfl))
        have hoh_lt : outLP + 1 + d + h.val < outLP + 1 + d + q := Nat.add_lt_add_left hlt _
        have hih_lt : inLP + 1 + d + h.val < inLP + 1 + d + q := Nat.add_lt_add_left hlt _
        exact ⟨(hm _ (tie_300_add ho1d_300 _) (ne_of_lt hoh_lt) (ne_of_lt (lt_trans hoh_lt hoq_iq))
            (Or.inl (lt_trans hoh_lt hoq_aq))).trans p0,
          (hm _ (tie_300_add hi1d_300 _) (ne_of_gt (lt_of_lt_of_le hoq_i (Nat.le_add_right _ _)))
            (ne_of_lt hih_lt) (Or.inl (lt_trans hih_lt hiq_aq))).trans p1,
          (hma 0 (by decide)).trans p2, (hma 1 (by decide)).trans p3,
          (hma 2 (by decide)).trans p4⟩
    · exact (h8_fr x hx (tie_nmsub (by decide) hn)
        (tie_out_ne (Nat.le_add_right _ q) (Nat.add_lt_add_left hq _) h1)
        (tie_out_ne (Nat.le_add_right _ q) (Nat.add_lt_add_left hq _) h2)
        (tie_out_sub (Nat.add_le_add_left (Nat.mul_le_mul_left 3 (Nat.le_add_right _ q)) _)
          haq_end h3)).trans (hfr x hx hn h1 h2 h3)
  · exact ⟨fun h => hprev h h.isLt, fun x hx hn h1 h2 h3 =>
      (hfr x hx (tie_nmsub (by decide) hn) h1 h2 h3).trans (k8 x hx (tie_nmsub (by decide) hn))⟩

private def tieP1BodyClobs : List ℕ :=
  [dvAux0, dvAux1, dvAux2, dvAux3, dvAux4, dvWorkD, dvWorkE, dvWorkF, dvWorkG, dvWorkH,
    dvScore0, dvScore1, dvP0, dvP1, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7,
    dvTmp8, dvAcc1, dvAcc2, dvTmpA, dvTmpB, dvTmpC, dvTmpE, dvTmpF, dvI, dvIBnd]

private def tieP1Clobs : List ℕ := dvV :: dvVBnd :: tieP1BodyClobs

private structure TieP1RowOK (cf : CanonCfg) (Rd : RestorationData)
    (b : Rd.G.Arc → ℕ) (eX : Fin cf.nX ≃ Rd.G.X) (ly : TieLayout)
    (wm : ℕ → ℕ) (k : Fin (cf.nX * Rd.G.d * 2 ^ Rd.L')) : Prop where
  blk : ∀ i : Fin Rd.G.d,
    wm (ly.blkP + k.val * Rd.G.d + i.val) =
      blockOff (Rd.extParts (Rd.zeroSt b) (restNPosEquiv Rd eX k).1 (restNPosEquiv Rd eX k).2) i
  oldV : wm (ly.oldP + k.val) =
    (eX.symm (restNPosEquiv Rd eX k).1.1).val * 2 ^ Rd.G.L +
      vecToNat (Rd.oldLane (restNPosEquiv Rd eX k).1.2 (restNPosEquiv Rd eX k).2)
  inLo : wm (ly.inLoP + k.val) =
    vecToNat (Rd.G.displ (Rd.inExt (restNPosEquiv Rd eX k)).1) % 2 ^ Rd.n
  outHdr : wm (ly.outHdrP + 2 * k.val) = ly.outBufP + k.val * ly.deg ∧
    wm (ly.outHdrP + 2 * k.val + 1) = ly.deg
  inHdr : wm (ly.inHdrP + 2 * k.val) = ly.inBufP + k.val * ly.deg ∧
    wm (ly.inHdrP + 2 * k.val + 1) = ly.deg
  outList : ∀ j : Fin ((canonTieSlots Rd b).outDeg (restNPosEquiv Rd eX k)),
    wm (ly.outBufP + k.val * ly.deg + j.val) =
      ((restTArcEquiv Rd eX).symm
        ((canonTieSlots Rd b).outSlots (restNPosEquiv Rd eX k) j).1).val
  inList : ∀ j : Fin ((canonTieSlots Rd b).inDeg (restNPosEquiv Rd eX k)),
    wm (ly.inBufP + k.val * ly.deg + j.val) =
      ((restTArcEquiv Rd eX).symm
        ((canonTieSlots Rd b).inSlots (restNPosEquiv Rd eX k) j).1).val
  arcExt :
    let p := restNPosEquiv Rd eX k
    wm (ly.arcInP + 3 * k.val) = k.val ∧
    wm (ly.arcInP + 3 * k.val + 1) = ((restNPosEquiv Rd eX).symm (Rd.tDst (.inl p))).val ∧
    wm (ly.arcInP + 3 * k.val + 2) = (Rd.tieShape b).b (.inl p)
  arcTie : ∀ (c : Bool) (h : Fin Rd.G.d),
    let p := restNPosEquiv Rd eX k
    let a := tieRowBase Rd eX c p + h.val
    wm (ly.arcInP + 3 * a) = k.val ∧
    wm (ly.arcInP + 3 * a + 1) =
      ((restNPosEquiv Rd eX).symm ((p.1.1, h), p.2)).val ∧
    wm (ly.arcInP + 3 * a + 2) = (Rd.tieShape b).b (.inr ((c, (p.1.1, p.2)), (p.1.2, h)))

private def tieP1Safe (ly : TieLayout) (pIdx rowT rowF x : ℕ) : Prop :=
  tieDisjOut (ly.blkP + pIdx * ly.d) ly.d x ∧
  x ≠ ly.oldP + pIdx ∧
  x ≠ ly.inLoP + pIdx ∧
  tieDisjOut (ly.outBufP + pIdx * ly.deg) ly.deg x ∧
  tieDisjOut (ly.inBufP + pIdx * ly.deg) ly.deg x ∧
  tieDisjOut (ly.outHdrP + 2 * pIdx) 2 x ∧
  tieDisjOut (ly.inHdrP + 2 * pIdx) 2 x ∧
  tieDisjOut (ly.arcInP + 3 * pIdx) 3 x ∧
  tieDisjOut (ly.arcInP + 3 * rowT) (3 * ly.d) x ∧
  tieDisjOut (ly.arcInP + 3 * rowF) (3 * ly.d) x

private lemma tieP1Safe_outside {ly : TieLayout} {pIdx rowT rowF x : ℕ}
    (hp : pIdx < ly.numPos) (hrT : rowT + ly.d ≤ ly.numA1) (hrF : rowF + ly.d ≤ ly.numA1)
    (hx : x < ly.blkP ∨ ly.hp1 ≤ x) : tieP1Safe ly pIdx rowT rowF x := by
  obtain ⟨_, o1, o2, o3, o4, o5, o6, o7, o8⟩ := tieLayout_ord ly
  have hbd : pIdx * ly.d + ly.d ≤ ly.numPos * ly.d := tie_blk_le hp
  have hbg : pIdx * ly.deg + ly.deg ≤ ly.numA1 := tie_blk_le hp
  have hnpA : ly.numPos ≤ ly.numA1 := by
    dsimp only [TieLayout.numA1, TieLayout.deg]; exact Nat.le_mul_of_pos_right _ (by omega)
  dsimp only [tieP1Safe, tieDisjOut]
  rcases hx with h | h <;>
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega⟩

private lemma tieP1RowOK_frame_all {cf : CanonCfg} {Rd : RestorationData}
    {b : Rd.G.Arc → ℕ} {eX : Fin cf.nX ≃ Rd.G.X} {ly : TieLayout}
    {w0 w1 : ℕ → ℕ} {k : Fin (cf.nX * Rd.G.d * 2 ^ Rd.L')}
    (h : TieP1RowOK cf Rd b eX ly w0 k) (h300 : 300 ≤ ly.hp0)
    (hf : ∀ x, 300 ≤ x → w1 x = w0 x) : TieP1RowOK cf Rd b eX ly w1 k := by
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, _⟩ := tieLayout_ord ly
  have hp0 : ly.permP = ly.hp0 := rfl
  refine ⟨fun i => (hf _ (by omega)).trans (h.blk i),
    (hf _ (by omega)).trans h.oldV, (hf _ (by omega)).trans h.inLo,
    ⟨(hf _ (by omega)).trans h.outHdr.1, (hf _ (by omega)).trans h.outHdr.2⟩,
    ⟨(hf _ (by omega)).trans h.inHdr.1, (hf _ (by omega)).trans h.inHdr.2⟩,
    fun j => (hf _ (by omega)).trans (h.outList j),
    fun j => (hf _ (by omega)).trans (h.inList j),
    ⟨(hf _ (by omega)).trans h.arcExt.1, (hf _ (by omega)).trans h.arcExt.2.1,
      (hf _ (by omega)).trans h.arcExt.2.2⟩,
    fun c i => ⟨(hf _ (by omega)).trans (h.arcTie c i).1,
      (hf _ (by omega)).trans (h.arcTie c i).2.1,
      (hf _ (by omega)).trans (h.arcTie c i).2.2⟩⟩

private lemma tieP1RowOK_frame_lt {cf : CanonCfg} {Rd : RestorationData}
    {b : Rd.G.Arc → ℕ} {eX : Fin cf.nX ≃ Rd.G.X} {ly : TieLayout}
    {w0 w1 : ℕ → ℕ} {k : Fin (cf.nX * Rd.G.d * 2 ^ Rd.L')}
    (h : TieP1RowOK cf Rd b eX ly w0 k)
    (hd : ly.d = Rd.G.d) (hnp : ly.numPos = cf.nX * Rd.G.d * 2 ^ Rd.L')
    (h300 : 300 ≤ ly.hp0) (hf : ∀ x, 300 ≤ x → x < ly.hp1 → w1 x = w0 x) :
    TieP1RowOK cf Rd b eX ly w1 k := by
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8⟩ := tieLayout_ord ly
  have hp0 : ly.permP = ly.hp0 := rfl
  have hkl : k.val < ly.numPos := lt_of_lt_of_eq k.isLt hnp.symm
  have hkd : k.val * ly.d + ly.d ≤ ly.numPos * ly.d := tie_blk_le hkl
  have hkg : k.val * ly.deg + ly.deg ≤ ly.numA1 := tie_blk_le hkl
  have hnpA : ly.numPos ≤ ly.numA1 := by
    dsimp only [TieLayout.numA1, TieLayout.deg]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hna : cf.nX * Rd.G.d * 2 ^ Rd.L' + cf.nX * 2 ^ Rd.L' * 2 * (Rd.G.d * Rd.G.d) = ly.numA1 := by
    rw [tie_numA1_eq, ← hnp, ← hd]; rfl
  have hde : ly.deg = 1 + 2 * Rd.G.d := by dsimp only [TieLayout.deg]; rw [hd]
  refine ⟨fun i => (hf _ (by omega) (by
        have := i.isLt; rw [← congrArg (k.val * ·) hd]; omega)).trans (h.blk i),
    (hf _ (by omega) (by omega)).trans h.oldV,
    (hf _ (by omega) (by omega)).trans h.inLo,
    ⟨(hf _ (by omega) (by omega)).trans h.outHdr.1,
      (hf _ (by omega) (by omega)).trans h.outHdr.2⟩,
    ⟨(hf _ (by omega) (by omega)).trans h.inHdr.1,
      (hf _ (by omega) (by omega)).trans h.inHdr.2⟩,
    fun t => (hf _ (by omega) (by
        have ht : t.val < 1 + 2 * Rd.G.d := t.isLt; omega)).trans (h.outList t),
    fun t => (hf _ (by omega) (by
        have ht : t.val < 1 + 2 * Rd.G.d := t.isLt; omega)).trans (h.inList t),
    ⟨(hf _ (by omega) (by omega)).trans h.arcExt.1,
      (hf _ (by omega) (by omega)).trans h.arcExt.2.1,
      (hf _ (by omega) (by omega)).trans h.arcExt.2.2⟩,
    fun c t => by
      have hrb := (tie_rowBase_bounds Rd eX c (restNPosEquiv Rd eX k)).2
      have ht := t.isLt
      exact ⟨(hf _ (by omega) (by omega)).trans (h.arcTie c t).1,
        (hf _ (by omega) (by omega)).trans (h.arcTie c t).2.1,
        (hf _ (by omega) (by omega)).trans (h.arcTie c t).2.2⟩⟩

private lemma tieP1RowOK_frame_ne {cf : CanonCfg} {Rd : RestorationData}
    {b : Rd.G.Arc → ℕ} {eX : Fin cf.nX ≃ Rd.G.X} {ly : TieLayout}
    {w0 w1 : ℕ → ℕ} {q k : Fin (cf.nX * Rd.G.d * 2 ^ Rd.L')}
    (hd : ly.d = Rd.G.d) (hnp : ly.numPos = cf.nX * Rd.G.d * 2 ^ Rd.L')
    (h300 : 300 ≤ ly.hp0) (hne : q.val ≠ k.val)
    (h : TieP1RowOK cf Rd b eX ly w0 q)
    (hf : ∀ x, 300 ≤ x →
      tieP1Safe ly k.val (tieRowBase Rd eX true (restNPosEquiv Rd eX k))
        (tieRowBase Rd eX false (restNPosEquiv Rd eX k)) x → w1 x = w0 x) :
    TieP1RowOK cf Rd b eX ly w1 q := by
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8⟩ := tieLayout_ord ly
  have hp0 : ly.permP = ly.hp0 := rfl
  have hqlt : q.val < ly.numPos := lt_of_lt_of_eq q.isLt hnp.symm
  have hklt : k.val < ly.numPos := lt_of_lt_of_eq k.isLt hnp.symm
  have hqd : q.val * ly.d + ly.d ≤ ly.numPos * ly.d := tie_blk_le hqlt
  have hkd : k.val * ly.d + ly.d ≤ ly.numPos * ly.d := tie_blk_le hklt
  have hqg : q.val * ly.deg + ly.deg ≤ ly.numA1 := tie_blk_le hqlt
  have hkg : k.val * ly.deg + ly.deg ≤ ly.numA1 := tie_blk_le hklt
  set pk := restNPosEquiv Rd eX k
  set pq := restNPosEquiv Rd eX q
  set rT := tieRowBase Rd eX true pk
  set rF := tieRowBase Rd eX false pk
  have hrTb := (tie_rowBase_bounds Rd eX true pk).1
  have hrFb := (tie_rowBase_bounds Rd eX false pk).1
  have hpne : pq ≠ pk := fun he => hne (congrArg Fin.val ((restNPosEquiv Rd eX).injective he))
  have hs_blk : ∀ x, ly.blkP + q.val * ly.d ≤ x → x < ly.blkP + q.val * ly.d + ly.d →
      w1 x = w0 x := fun x a1 a2 =>
    hf x (by omega) ⟨tieDisjOut_stride hne ⟨a1, a2⟩, by omega, by omega,
      Or.inl (by omega), Or.inl (by omega), Or.inl (by omega), Or.inl (by omega),
      Or.inl (by omega), Or.inl (by omega), Or.inl (by omega)⟩
  have hs_ob : ∀ x, ly.outBufP + q.val * ly.deg ≤ x → x < ly.outBufP + q.val * ly.deg + ly.deg →
      w1 x = w0 x := fun x a1 a2 =>
    hf x (by omega) ⟨Or.inr (by omega), by omega, by omega, tieDisjOut_stride hne ⟨a1, a2⟩,
      Or.inl (by omega), Or.inl (by omega), Or.inl (by omega),
      Or.inl (by omega), Or.inl (by omega), Or.inl (by omega)⟩
  have hs_ib : ∀ x, ly.inBufP + q.val * ly.deg ≤ x → x < ly.inBufP + q.val * ly.deg + ly.deg →
      w1 x = w0 x := fun x a1 a2 =>
    hf x (by omega) ⟨Or.inr (by omega), by omega, by omega, Or.inr (by omega),
      tieDisjOut_stride hne ⟨a1, a2⟩, Or.inl (by omega), Or.inl (by omega),
      Or.inl (by omega), Or.inl (by omega), Or.inl (by omega)⟩
  have hs_oh : ∀ t, t < 2 → w1 (ly.outHdrP + 2 * q.val + t) = w0 (ly.outHdrP + 2 * q.val + t) :=
    fun t ht => hf _ (by omega) ⟨Or.inr (by omega), by omega, by omega, Or.inr (by omega),
      Or.inr (by omega), by dsimp [tieDisjOut]; omega, Or.inl (by omega),
      Or.inl (by omega), Or.inl (by omega), Or.inl (by omega)⟩
  have hs_ih : ∀ t, t < 2 → w1 (ly.inHdrP + 2 * q.val + t) = w0 (ly.inHdrP + 2 * q.val + t) :=
    fun t ht => hf _ (by omega) ⟨Or.inr (by omega), by omega, by omega, Or.inr (by omega),
      Or.inr (by omega), Or.inr (by omega), by dsimp [tieDisjOut]; omega,
      Or.inl (by omega), Or.inl (by omega), Or.inl (by omega)⟩
  have hs_arc : ∀ a t, t < 3 → a ≠ k.val →
      (a < rT ∨ rT + ly.d ≤ a) → (a < rF ∨ rF + ly.d ≤ a) →
      w1 (ly.arcInP + 3 * a + t) = w0 (ly.arcInP + 3 * a + t) :=
    fun a t ht h1 h2 h3 => hf _ (by omega) ⟨Or.inr (by omega), by omega, by omega,
      Or.inr (by omega), Or.inr (by omega), Or.inr (by omega), Or.inr (by omega),
      by dsimp [tieDisjOut]; omega, by dsimp [tieDisjOut]; omega, by dsimp [tieDisjOut]; omega⟩
  refine ⟨fun i => by
      have := i.isLt
      exact (hs_blk _ (by rw [hd]; omega) (by rw [hd]; omega)).trans (h.blk i),
    (hf _ (by omega) ⟨Or.inr (by omega), by omega, by omega, Or.inl (by omega), Or.inl (by omega),
      Or.inl (by omega), Or.inl (by omega), Or.inl (by omega), Or.inl (by omega),
      Or.inl (by omega)⟩).trans h.oldV,
    (hf _ (by omega) ⟨Or.inr (by omega), by omega, by omega, Or.inl (by omega), Or.inl (by omega),
      Or.inl (by omega), Or.inl (by omega), Or.inl (by omega), Or.inl (by omega),
      Or.inl (by omega)⟩).trans h.inLo,
    ⟨(hs_oh 0 (by decide)).trans h.outHdr.1, (hs_oh 1 (by decide)).trans h.outHdr.2⟩,
    ⟨(hs_ih 0 (by decide)).trans h.inHdr.1, (hs_ih 1 (by decide)).trans h.inHdr.2⟩,
    fun j => by
      have hj : j.val < ly.deg := by
        have := j.isLt; dsimp only [canonTieSlots, TieLayout.deg] at this ⊢; omega
      exact (hs_ob _ (by omega) (by omega)).trans (h.outList j),
    fun j => by
      have hj : j.val < ly.deg := by
        have := j.isLt; dsimp only [canonTieSlots, TieLayout.deg] at this ⊢; omega
      exact (hs_ib _ (by omega) (by omega)).trans (h.inList j),
    ⟨(hs_arc q.val 0 (by decide) hne (Or.inl (by omega)) (Or.inl (by omega))).trans h.arcExt.1,
     (hs_arc q.val 1 (by decide) hne (Or.inl (by omega)) (Or.inl (by omega))).trans h.arcExt.2.1,
     (hs_arc q.val 2 (by decide) hne (Or.inl (by omega)) (Or.inl (by omega))).trans h.arcExt.2.2⟩,
    fun c i => by
      have hrb := (tie_rowBase_bounds Rd eX c pq).1
      have hdT := tie_rowBase_disj Rd eX (c1 := c) (c2 := true) (Or.inr hpne)
      have hdF := tie_rowBase_disj Rd eX (c1 := c) (c2 := false) (Or.inr hpne)
      have hi := i.isLt
      have h1 : tieRowBase Rd eX c pq + i.val ≠ k.val := by omega
      have h2 : tieRowBase Rd eX c pq + i.val < rT ∨ rT + ly.d ≤ tieRowBase Rd eX c pq + i.val := by
        rcases hdT with ha | ha <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
      have h3 : tieRowBase Rd eX c pq + i.val < rF ∨ rF + ly.d ≤ tieRowBase Rd eX c pq + i.val := by
        rcases hdF with ha | ha <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
      exact ⟨(hs_arc _ 0 (by decide) h1 h2 h3).trans (h.arcTie c i).1,
        (hs_arc _ 1 (by decide) h1 h2 h3).trans (h.arcTie c i).2.1,
        (hs_arc _ 2 (by decide) h1 h2 h3).trans (h.arcTie c i).2.2⟩⟩

private lemma tie_p1Body_lists {nX : ℕ} (Rd : RestorationData) (b : Rd.G.Arc → ℕ)
    (eX : Fin nX ≃ Rd.G.X) (k : Fin (nX * Rd.G.d * 2 ^ Rd.L'))
    (wm : ℕ → ℕ) (outLP inLP baseT baseF inExtIdx : ℕ)
    (hbt : baseT = nX * Rd.G.d * 2 ^ Rd.L' +
      (((eX.symm (restNPosEquiv Rd eX k).1.1).val * 2 ^ Rd.L' +
        vecToNat (restNPosEquiv Rd eX k).2) * 2 + 1) * (Rd.G.d * Rd.G.d))
    (hbf : baseF = nX * Rd.G.d * 2 ^ Rd.L' +
      ((eX.symm (restNPosEquiv Rd eX k).1.1).val * 2 ^ Rd.L' +
        vecToNat (restNPosEquiv Rd eX k).2) * 2 * (Rd.G.d * Rd.G.d))
    (hie : inExtIdx = ((restNPosEquiv Rd eX).symm (Rd.inExt (restNPosEquiv Rd eX k))).val)
    (ho0 : wm outLP = k.val) (hi0 : wm inLP = inExtIdx)
    (hoT : ∀ i : Fin Rd.G.d,
      wm (outLP + 1 + i.val) = tieRowBase Rd eX true (restNPosEquiv Rd eX k) + i.val)
    (hoF : ∀ i : Fin Rd.G.d,
      wm (outLP + 1 + Rd.G.d + i.val) = tieRowBase Rd eX false (restNPosEquiv Rd eX k) + i.val)
    (hiT : ∀ i : Fin Rd.G.d,
      wm (inLP + 1 + i.val) = baseT + (i.val * Rd.G.d + (restNPosEquiv Rd eX k).1.2.val))
    (hiF : ∀ i : Fin Rd.G.d,
      wm (inLP + 1 + Rd.G.d + i.val) =
        baseF + (i.val * Rd.G.d + (restNPosEquiv Rd eX k).1.2.val)) :
    (∀ j : Fin ((canonTieSlots Rd b).outDeg (restNPosEquiv Rd eX k)),
      wm (outLP + j.val) =
        ((restTArcEquiv Rd eX).symm
          ((canonTieSlots Rd b).outSlots (restNPosEquiv Rd eX k) j).1).val) ∧
    (∀ j : Fin ((canonTieSlots Rd b).inDeg (restNPosEquiv Rd eX k)),
      wm (inLP + j.val) =
        ((restTArcEquiv Rd eX).symm
          ((canonTieSlots Rd b).inSlots (restNPosEquiv Rd eX k) j).1).val) := by
  set p := restNPosEquiv Rd eX k
  have hInVal : ∀ (c : Bool) (h : Fin Rd.G.d),
      ((restTArcEquiv Rd eX).symm (.inr ((c, (p.1.1, p.2)), (h, p.1.2)))).val =
        (if c then baseT else baseF) + (h.val * Rd.G.d + p.1.2.val) := fun c h => by
    rw [canonRest_tieArc_val]
    cases c <;> dsimp only [finVecEquiv, Equiv.coe_fn_mk] <;>
      simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero, hbt, hbf, Nat.add_assoc]
  refine ⟨fun j => ?_, fun j => ?_⟩
  · have hj : j.val < 1 + 2 * Rd.G.d := j.isLt
    by_cases h0 : j.val = 0
    · have hje : j = ⟨0, tie_slot_0 Rd.G.d⟩ := Fin.ext h0
      rw [hje, canonTieSlots_outSlot_zero]; dsimp only [RestorationData.tieExtOutArc]
      rw [Nat.add_zero, tie_restTArc_symm_inl,
        show ((p.1.1, p.1.2), p.2) = p from rfl, Equiv.symm_apply_apply]
      exact ho0
    · by_cases h1 : j.val < 1 + Rd.G.d
      · let i : Fin Rd.G.d := ⟨j.val - 1, by omega⟩
        have hje : j = ⟨1 + i.val, tie_slot_t i.isLt⟩ := Fin.ext (by dsimp only [i]; omega)
        rw [hje, canonTieSlots_outSlot_true]; dsimp only
        rw [tie_arc_out_val, ← Nat.add_assoc]; exact hoT i
      · let i : Fin Rd.G.d := ⟨j.val - (1 + Rd.G.d), by omega⟩
        have hje : j = ⟨1 + Rd.G.d + i.val, tie_slot_f i.isLt⟩ :=
          Fin.ext (by dsimp only [i]; omega)
        rw [hje, canonTieSlots_outSlot_false]; dsimp only
        rw [tie_arc_out_val, show outLP + (1 + Rd.G.d + i.val) = outLP + 1 + Rd.G.d + i.val by
          omega]
        exact hoF i
  · have hj : j.val < 1 + 2 * Rd.G.d := j.isLt
    by_cases h0 : j.val = 0
    · have hje : j = ⟨0, tie_slot_0 Rd.G.d⟩ := Fin.ext h0
      rw [hje, canonTieSlots_inSlot_zero]; dsimp only [RestorationData.tieExtInArc]
      rw [Nat.add_zero, tie_restTArc_symm_inl, ← hie]; exact hi0
    · by_cases h1 : j.val < 1 + Rd.G.d
      · let i : Fin Rd.G.d := ⟨j.val - 1, by omega⟩
        have hje : j = ⟨1 + i.val, tie_slot_t i.isLt⟩ := Fin.ext (by dsimp only [i]; omega)
        rw [hje, canonTieSlots_inSlot_true]; dsimp only [RestorationData.tieInOutArc]
        rw [hInVal true i, if_pos rfl, ← Nat.add_assoc]; exact hiT i
      · let i : Fin Rd.G.d := ⟨j.val - (1 + Rd.G.d), by omega⟩
        have hje : j = ⟨1 + Rd.G.d + i.val, tie_slot_f i.isLt⟩ :=
          Fin.ext (by dsimp only [i]; omega)
        rw [hje, canonTieSlots_inSlot_false]; dsimp only [RestorationData.tieInInArc]
        rw [hInVal false i, if_neg (by decide),
          show inLP + (1 + Rd.G.d + i.val) = inLP + 1 + Rd.G.d + i.val by omega]
        exact hiF i

private lemma tie_run_p1Body {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (EB : ExplicitLaneSymBlockParams) (cf : CanonCfg) (L' : ℕ)
    (hd : cf.G.d = 2 ^ EB.kD) (hL : cf.G.L = EB.kD + L') (b : cf.G.Arc → ℕ)
    (hpLo hp0 eqPtr : ℕ) (ly : TieLayout)
    (hly0 : ly.hp0 = hp0) (hlyd : ly.d = 2 ^ EB.kD) (hlynp : ly.numPos = cf.nX * 2 ^ cf.G.L)
    (hLw : cf.G.L < w) (h300 : 300 ≤ hpLo) (hLo0 : hpLo ≤ hp0)
    (hEq300 : 300 ≤ eqPtr) (hEqEnd : eqPtr + canonEquivSize EB.kD EB.s₀ ≤ hp0)
    (hdeg_h : ly.deg < 2 ^ (w - 1)) (hHp1_w : ly.hp1 < 2 ^ w)
    (hG : SymGraphGeomMem wm cf b hpLo hp0)
    (hEq : CanonEquivMemOK EB eqPtr wm)
    (hPerm : ∀ r : Fin (2 ^ EB.kD), wm (ly.permP + r.val) = ((tieFinPerm EB.kD).symm r).val)
    (hR0 : TieP0Regs ly L' eqPtr wm)
    (k : Fin (cf.nX * cf.G.d * 2 ^ L'))
    (hBits_w : (canonTieSlots (restData EB.kD L' (le_trans (two_le_degExp EB.s₀) EB.hkD)
      EB.Dg cf.G ⟨hd, hL⟩) b).nBits
      (restNPosEquiv (restData EB.kD L' (le_trans (two_le_degExp EB.s₀) EB.hkD)
        EB.Dg cf.G ⟨hd, hL⟩) cf.eX k) < 2 ^ w)
    (rV : wm dvV = k.val) :
    let Rd := restData EB.kD L' (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg cf.G ⟨hd, hL⟩
    let p := restNPosEquiv Rd cf.eX k
    tieRuns w R A u Dc (tieHP1Body EB.kD) (tieP1BodyCost (2 ^ EB.kD) w) wm
      (fun wm' => TieP1RowOK cf Rd b cf.eX ly wm' k ∧
        ∀ x, 32 ≤ x → x ∉ tieP1BodyClobs →
          tieP1Safe ly k.val (tieRowBase Rd cf.eX true p) (tieRowBase Rd cf.eX false p) x →
          wm' x = wm x) := by
  intro Rd p
  set n := EB.kD
  set d := 2 ^ n
  have hnv : cf.nX * cf.G.d * 2 ^ L' = cf.nX * 2 ^ cf.G.L := tie_numV1_eq cf hd hL
  have hna_eq : cf.nX * cf.G.d * 2 ^ L' + cf.nX * 2 ^ L' * 2 * (cf.G.d * cf.G.d) = ly.numA1 := by
    rw [tie_numA1_eq, hnv, hd]; dsimp only [TieLayout.numA1, TieLayout.deg]; rw [hlynp, hlyd]
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8⟩ := tieLayout_ord ly
  have hperm_eq : ly.permP = hp0 := hly0
  have hblk300 : 300 ≤ ly.blkP := by omega
  have hkl : k.val < ly.numPos := by rw [hlynp, ← hnv]; exact k.isLt
  have hkd : k.val * ly.d + ly.d ≤ ly.numPos * ly.d := tie_blk_le hkl
  have hkg : k.val * ly.deg + ly.deg ≤ ly.numA1 := tie_blk_le hkl
  have hdeg_eq : ly.deg = 1 + 2 * d := by dsimp only [TieLayout.deg]; rw [hlyd]
  have hnp_w : cf.nX * 2 ^ cf.G.L < 2 ^ w := by omega
  have hA_w : ly.numPos * (1 + 2 * d) < 2 ^ w := by
    have : ly.numPos * (1 + 2 * d) = ly.numA1 := by
      dsimp only [TieLayout.numA1, TieLayout.deg]; rw [hlyd]
    omega
  set graphP := wm dvCurGraph
  set widthsP := wm dvCurWidths
  have hg_lo : hpLo ≤ graphP := hG.2.2.2.2.1
  have hg_le : graphP + 6 * (cf.nX * d) ≤ widthsP := by rw [← hd]; exact hG.2.2.2.2.2.1
  have hw_le : widthsP + cf.nX * 2 ^ cf.G.L * d ≤ hp0 := by rw [← hd]; exact hG.2.2.2.2.2.2.1
  have hcurD : wm dvCurD = d := hG.2.1.trans hd
  have hcurL : wm dvCurL = cf.G.L := hG.2.2.1
  have hcurNP : wm dvCurNumPos = ly.numPos := hG.2.2.2.1.trans hlynp.symm
  have heq_sz : 8 + 2 * d ≤ canonEquivSize n EB.s₀ := by dsimp only [canonEquivSize, d]; omega
  obtain ⟨hdec_ig, hdec_s, hdec_v, hdec_ix⟩ := tie_restNPos_decode Rd cf.eX k
  set ix := (cf.eX.symm p.1.1).val
  set v := p.1.2.val
  set ig := vecToNat p.2
  set site := ix * d + v
  have hix : ix < cf.nX := (cf.eX.symm p.1.1).isLt
  have hv : v < d := hd ▸ p.1.2.isLt
  have hig : ig < 2 ^ L' := vecToNat_lt p.2
  have hsite_lt : site < cf.nX * d := tie_mul_add_lt hix hv
  have hsite_eq : ix * cf.G.d + v = site := by dsimp only [site]; rw [hd]
  set uV := vecToNat ((canonIdxEquiv n).symm (Fin.cast hd p.1.2))
  have huV : uV < d := vecToNat_lt _
  have hoL_eq : ig * d + uV = vecToNat (Rd.oldLane p.1.2 p.2) :=
    (tie_vecToNat_oldLane Rd p.1.2 p.2).symm
  have hoL_lt : ig * d + uV < 2 ^ cf.G.L := hoL_eq ▸ vecToNat_lt _
  set oldLaneV := ig * d + uV
  set oldPosV := ix * 2 ^ cf.G.L + oldLaneV
  have hoP_lt : oldPosV < cf.nX * 2 ^ cf.G.L := tie_mul_add_lt hix hoL_lt
  have hoPd : oldPosV * d + d ≤ cf.nX * 2 ^ cf.G.L * d := tie_blk_le hoP_lt
  set grp := ix * 2 ^ L' + ig
  set baseF := ly.numPos + grp * 2 * (d * d)
  set baseT := ly.numPos + (grp * 2 + 1) * (d * d)
  have hgrp_lt : grp < cf.nX * 2 ^ L' := tie_mul_add_lt hix hig
  have hbT_le : baseT + d * d ≤ ly.numA1 := by
    have h1 : (grp * 2 + 1) * (d * d) + d * d = (grp * 2 + 2) * (d * d) := by ring
    have h2 : (grp * 2 + 2) * (d * d) ≤ cf.nX * 2 ^ L' * 2 * (d * d) :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : ly.numPos + cf.nX * 2 ^ L' * 2 * (d * d) = ly.numA1 := by
      rw [hlynp, ← hnv, ← hd]; exact hna_eq
    dsimp only [baseT]; omega
  have hbF_le : baseF + d * d = baseT := by dsimp only [baseF, baseT]; ring
  have hmuld : ∀ a : ℕ, a * cf.G.d = a * d := fun a => congrArg (a * ·) hd
  have hrT_eq : baseT + v * d = tieRowBase Rd cf.eX true p := by
    dsimp only [tieRowBase, baseT, grp, ix, v, ig, Rd, restData]
    simp only [↓reduceIte, hlynp, ← hnv, hd]
  have hrF_eq : baseF + v * d = tieRowBase Rd cf.eX false p := by
    dsimp only [tieRowBase, baseF, grp, ix, v, ig, Rd, restData]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hlynp, ← hnv, hd]
  have hvd : v * d + d ≤ d * d := tie_blk_le hv
  obtain ⟨hg0, hg1, hg2, hg3, hg4, hg5⟩ := tie_geom_graph_eq hG p.1.1 p.1.2
  have hsite_eq' : (cf.eX.symm p.1.1).val * cf.G.d + p.1.2.val = site := hsite_eq
  rw [hsite_eq'] at hg0 hg1 hg2 hg3 hg4 hg5
  set gRow := graphP + 6 * site
  set outLP := ly.outBufP + k.val * ly.deg
  set inLP := ly.inBufP + k.val * ly.deg
  let invF : Fin d → ℕ := fun i => vecToNat ((canonIdxEquiv n).symm i)
  let extWd : Fin d → ℕ := fun i => Rd.extParts (Rd.zeroSt b) p.1 p.2 (Fin.cast hd.symm i)
  have hext_sum : ∑ i : Fin d, extWd i = (Rd.tieShape b).b (.inl p) :=
    Fintype.sum_equiv (finCongr hd.symm) extWd _ fun _ => rfl
  change (canonTieSlots Rd b).nBits p < 2 ^ w at hBits_w
  have hext_w : ∑ i : Fin d, extWd i < 2 ^ w := by
    have hot := canonTieSlots_outTotal_eq Rd b p
    have hnb : (canonTieSlots Rd b).outTotal p ≤ (canonTieSlots Rd b).nBits p :=
      Nat.le_add_right _ _
    change ∑ i : Fin d, extWd i = ∑ i : Fin Rd.G.d, Rd.extParts (Rd.zeroSt b) p.1 p.2 i at hext_sum
    omega
  have hcost : (70 * w + 1000) + (1400 + ((600 + d * 1300) + ((70 * w + 1700) +
      (1400 + ((270 * w + 1500) + ((1100 + d * (70 * w + 1700)) +
        (1300 + d * (140 * w + 3000)))))))) ≤ tieP1BodyCost d w :=
    le_trans (le_of_eq (by ring : _ = 410 * w + 10000 + d * (210 * w + 6000)))
      (Nat.add_le_add (tie_lin_le rfl (by decide) (by decide))
        (Nat.mul_le_mul_left d (tie_lin_le rfl (by decide) (by decide))))
  change ix * cf.G.d + v = k.val / 2 ^ L' at hdec_s
  change v = k.val / 2 ^ L' % cf.G.d at hdec_v
  change ix = k.val / 2 ^ L' / cf.G.d at hdec_ix
  refine tieRuns_le ?_ hcost; clear hcost
  -- Precompute layout and 300-bounds once (before introducing w1..w8)
  have h300_g : 300 ≤ graphP := le_trans h300 hg_lo
  have h300_w : 300 ≤ widthsP := le_trans (tie_300_add h300_g _) hg_le
  have h300_gr : 300 ≤ gRow := tie_300_add h300_g _
  have h300_hp0 : 300 ≤ hp0 := le_trans h300 hLo0
  have h300_pm : 300 ≤ ly.permP := hperm_eq.symm ▸ h300_hp0
  have h300_iv : 300 ≤ eqPtr + 8 + d := tie_300_add (tie_300_add hEq300 8) d
  have h300_old : 300 ≤ ly.oldP := o1 ▸ tie_300_add hblk300 _
  have h300_ilo : 300 ≤ ly.inLoP := o2 ▸ tie_300_add h300_old _
  have h300_ob : 300 ≤ ly.outBufP := o3 ▸ tie_300_add h300_ilo _
  have h300_ib : 300 ≤ ly.inBufP := o4 ▸ tie_300_add h300_ob _
  have h300_oh : 300 ≤ ly.outHdrP := o5 ▸ tie_300_add h300_ib _
  have h300_ih : 300 ≤ ly.inHdrP := o6 ▸ tie_300_add h300_oh _
  have h300_ai : 300 ≤ ly.arcInP := o7 ▸ tie_300_add h300_ih _
  have h300_oL : 300 ≤ outLP := tie_300_add h300_ob _
  have h300_iL : 300 ≤ inLP := tie_300_add h300_ib _
  have hhp0_blk : hp0 ≤ ly.blkP := o0 ▸ hperm_eq ▸ Nat.le_add_right _ _
  have hblk_old : ly.blkP ≤ ly.oldP := o1 ▸ Nat.le_add_right _ _
  have hold_ilo : ly.oldP ≤ ly.inLoP := o2 ▸ Nat.le_add_right _ _
  have hilo_ob : ly.inLoP ≤ ly.outBufP := o3 ▸ Nat.le_add_right _ _
  have hob_ib : ly.outBufP ≤ ly.inBufP := o4 ▸ Nat.le_add_right _ _
  have hib_oh : ly.inBufP ≤ ly.outHdrP := o5 ▸ Nat.le_add_right _ _
  have hoh_ih : ly.outHdrP ≤ ly.inHdrP := o6 ▸ Nat.le_add_right _ _
  have hih_ai : ly.inHdrP ≤ ly.arcInP := o7 ▸ Nat.le_add_right _ _
  have hai_h1 : ly.arcInP ≤ ly.hp1 := o8 ▸ Nat.le_add_right _ _
  have hblk_ilo : ly.blkP ≤ ly.inLoP := le_trans hblk_old hold_ilo
  have hblk_ob : ly.blkP ≤ ly.outBufP := le_trans hblk_ilo hilo_ob
  have hob_oh : ly.outBufP ≤ ly.outHdrP := le_trans hob_ib hib_oh
  have hob_ai : ly.outBufP ≤ ly.arcInP := le_trans hob_oh (le_trans hoh_ih hih_ai)
  have hblk_ai : ly.blkP ≤ ly.arcInP := le_trans hblk_ob hob_ai
  have hblk_w : ly.blkP < 2 ^ w := lt_of_le_of_lt (le_trans hblk_ai hai_h1) hHp1_w
  have hpm_blk : ly.permP + d ≤ ly.blkP := le_of_eq (hlyd ▸ o0)
  have hiv_blk : eqPtr + 8 + d + d ≤ ly.blkP := by omega
  have hw_blk : widthsP + cf.nX * 2 ^ cf.G.L * d ≤ ly.blkP := le_trans hw_le hhp0_blk
  have hg_blk : graphP + 6 * (cf.nX * d) ≤ ly.blkP :=
    le_trans hg_le (le_trans (Nat.le_add_right _ _) hw_blk)
  have hgr6_blk : gRow + 6 ≤ ly.blkP := tie_str_le hsite_lt hg_blk
  have hgr_lt : ∀ t, t < 6 → gRow + t < ly.blkP := fun t ht => tie_add_lt ht hgr6_blk
  have hbk_old : ly.blkP + k.val * d + d ≤ ly.oldP := by rw [← hlyd]; omega
  have hok_ilo : ly.oldP + k.val < ly.inLoP := tie_add_lt hkl (le_of_eq o2)
  have hik_ob : ly.inLoP + k.val < ly.outBufP := tie_add_lt hkl (le_of_eq o3)
  have hohk_ih : ly.outHdrP + 2 * k.val + 2 ≤ ly.inHdrP := tie_str_le hkl (le_of_eq o6)
  have hihk_ai : ly.inHdrP + 2 * k.val + 2 ≤ ly.arcInP := tie_str_le hkl (le_of_eq o7)
  have hnpA : ly.numPos ≤ ly.numA1 := by
    dsimp only [TieLayout.numA1, TieLayout.deg]; exact Nat.le_mul_of_pos_right _ (tie_slot_0 _)
  have hoL_ib : outLP + 1 + 2 * d ≤ ly.inBufP := by
    rw [Nat.add_assoc, ← hdeg_eq]; dsimp only [outLP]
    rw [← o4, Nat.add_assoc]; exact Nat.add_le_add_left hkg _
  have hiL_oh : inLP + 1 + 2 * d ≤ ly.outHdrP := by
    rw [Nat.add_assoc, ← hdeg_eq]; dsimp only [inLP]
    rw [← o5, Nat.add_assoc]; exact Nat.add_le_add_left hkg _
  have ho_f : outLP + 1 + 2 * d ≤ inLP := le_trans hoL_ib (Nat.le_add_right _ _)
  have hi_f : inLP + 1 + 2 * d ≤ ly.arcInP := le_trans hiL_oh (le_trans hoh_ih hih_ai)
  have ho_t : outLP + 1 + d ≤ inLP :=
    le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left d (by decide)) _) ho_f
  have hi_t : inLP + 1 + d ≤ ly.arcInP :=
    le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left d (by decide)) _) hi_f
  have hwd_t_blk : widthsP + oldPosV * d + d ≤ ly.blkP := by omega
  have hwd_f : widthsP + cf.nX * 2 ^ cf.G.L * d ≤ outLP :=
    le_trans hw_blk (le_trans hblk_ob (Nat.le_add_right _ _))
  have hwd_t : widthsP + oldPosV * d + d ≤ outLP :=
    le_trans hwd_t_blk (le_trans hblk_ob (Nat.le_add_right _ _))
  have haT_w : ly.arcInP + 3 * (baseT + v * d + d) < 2 ^ w := by omega
  have haF_w : ly.arcInP + 3 * (baseF + v * d + d) < 2 ^ w := by omega
  have hbT_w : baseT + d * d < 2 ^ w := by omega
  have hbF_w : baseF + d * d < 2 ^ w := by omega
  have hrF_rT : ly.arcInP + 3 * (baseF + v * d) + 3 * d ≤ ly.arcInP + 3 * (baseT + v * d) := by
    omega
  have hk_bF : k.val < baseF + v * d :=
    lt_of_lt_of_le hkl (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have hk_bT : k.val < baseT + v * d :=
    lt_of_lt_of_le hkl (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have hak2_w : ly.arcInP + 3 * k.val + 2 < 2 ^ w :=
    lt_trans (tie_str_lt (lt_of_lt_of_le hkl hnpA) (by decide) (le_of_eq o8)) hHp1_w
  have hk_w : k.val < 2 ^ w := lt_trans (lt_of_lt_of_eq hkl hlynp) hnp_w
  have hda300 : ∀ y ∈ tieDecAClobs, y < 300 := by decide
  have hel300 : ∀ y ∈ tieExtLoopClobs, y < 300 := by decide
  have hem300 : ∀ y ∈ tieExtMetaClobs, y < 300 := by decide
  have hha300 : ∀ y ∈ tieExtHdrAClobs, y < 300 := by decide
  have hhb300 : ∀ y ∈ tieExtHdrBClobs, y < 300 := by decide
  have htr300 : ∀ y ∈ tieTrueClobs, y < 300 := by decide
  have hfl300 : ∀ y ∈ tieFalseClobs, y < 300 := by decide
  dsimp only [tieHP1Body, mSeqList]
  -- 1. decodeA
  refine tieRuns_bind hw (tie_run_decA hw n L' cf.G.L cf.nX k.val ig site v ix graphP
    hL hLw hix hv hig rfl hdec_ig.symm (by rw [← hdec_s, hsite_eq])
    (by change site % d = v; rw [← hsite_eq, hdec_s, ← hd]; exact hdec_v.symm)
    (by change site / d = ix; rw [← hsite_eq, hdec_s, ← hd]; exact hdec_ix.symm)
    hk_w hnp_w (lt_of_le_of_lt hg_blk hblk_w) rV hR0.rLp hR0.rMask rfl hcurL)
    fun w1 ⟨a_ig, _, a_v, a_ix, a_gr, a_gs, a_xl, k1⟩ => ?_
  -- 2. decodeB
  have h1_inv : w1 (eqPtr + 8 + d + v) = uV :=
    tieKeep_mem k1 hda300 (tie_300_add h300_iv v) (hEq.idxInv_eq (Fin.cast hd p.1.2))
  refine tieRuns_bind hw (tie_run_decB hw n L' cf.G.L cf.nX ig v ix uV (eqPtr + 8 + d) ly.numPos
    hL hLw hlynp hix hv hig huV h300_iv (lt_of_le_of_lt hiv_blk hblk_w) hA_w h1_inv
    (tieKeep_reg k1 (by decide) (hlyd ▸ hR0.rInv)) a_v a_ig a_ix a_gs a_xl
    (tieKeep_reg k1 (by decide) hR0.rLp) (tieKeep_reg k1 (by decide) hcurNP)
    (tieKeep_reg k1 (by decide) hcurD))
    fun w2 ⟨b_ol, b_op, _, b_bf, b_bt, k2⟩ => ?_
  let cl12 := tieDecAClobs ++ tieDecBClobs
  have h12_300 : ∀ y ∈ cl12, y < 300 := by decide
  have k12 : tieKeep cl12 wm w2 := fun x hx hn =>
    (k2 x hx (tie_nmsub (by decide) hn)).trans (k1 x hx (tie_nmsub (by decide) hn))
  have h2_ig := tieKeep_reg k2 (by decide) a_ig
  have h2_v := tieKeep_reg k2 (by decide) a_v
  have h2_ix := tieKeep_reg k2 (by decide) a_ix
  have h2_gr := tieKeep_reg k2 (by decide) a_gr
  have h2_gs := tieKeep_reg k2 (by decide) a_gs
  have h2_xl := tieKeep_reg k2 (by decide) a_xl
  -- 3. extLoop
  refine tieRuns_bind hw (tie_run_extLoop hw n L' cf.G.L cf.nX k.val ig v ix ly.permP ly.blkP
    (eqPtr + 8 + d) widthsP invF extWd hL hLw hix hv hig (fun _ => vecToNat_lt _)
    h300_pm hpm_blk h300_iv hiv_blk h300_w hw_blk
    (lt_of_le_of_lt (le_trans hbk_old
      (le_trans hold_ilo (le_trans hilo_ob (le_trans hob_ai hai_h1)))) hHp1_w)
    hext_w
    (fun r => tieKeep_mem k12 h12_300 (tie_300_add h300_pm _) (hPerm r))
    (fun i => tieKeep_mem k12 h12_300 (tie_300_add h300_iv _) (hEq.idxInv_eq i))
    (fun i => by
      have hw0 := tie_geom_width_eq hG p.1.1 (Rd.oldLane (Fin.cast hd.symm i) p.2) p.1.2
      have hv0 : vecToNat (Rd.oldLane (Fin.cast hd.symm i) p.2) = ig * d + invF i :=
        tie_vecToNat_oldLane Rd (Fin.cast hd.symm i) p.2
      have haddr : widthsP + (ix * 2 ^ cf.G.L + (ig * d + invF i)) * d + v =
          wm dvCurWidths + ((cf.eX.symm p.1.1).val * 2 ^ cf.G.L +
            vecToNat (Rd.oldLane (Fin.cast hd.symm i) p.2)) * cf.G.d + p.1.2.val :=
        congrArg (fun t => widthsP + t + v)
          ((hmuld _).symm.trans (congrArg (fun z => (ix * 2 ^ cf.G.L + z) * cf.G.d) hv0.symm))
      exact tieKeep_mem k12 h12_300 (tie_300_add (tie_300_add h300_w _) _)
        ((congrArg wm haddr).trans hw0))
    (tieKeep_reg k12 (by decide) hR0.perm) (tieKeep_reg k12 (by decide) hR0.blk)
    (tieKeep_reg k12 (by decide) (hlyd ▸ hR0.rInv))
    (tieKeep_reg k12 (by decide) rfl) (tieKeep_reg k12 (by decide) hcurD)
    (tieKeep_reg k12 (by decide) rV) h2_v h2_gs h2_xl)
    fun w3 ⟨c_acc, c_blk, f3⟩ => ?_
  have r3 : ∀ s val, 32 ≤ s ∧ s < 300 ∧ s ∉ tieExtLoopClobs → w2 s = val → w3 s = val :=
    fun s _ ⟨h1, h2, hn⟩ hv0 =>
      (f3 s h1 hn (Or.inl (tie_reg_lt h2 (tie_300_add hblk300 _)))).trans hv0
  have r03 : ∀ s val, 32 ≤ s ∧ s < 300 ∧ s ∉ tieP1BodyClobs → wm s = val → w3 s = val :=
    fun s _ ⟨h1, h2, hn⟩ hv0 => r3 s _ ⟨h1, h2, tie_nmsub (by decide) hn⟩
      (tieKeep_reg k12 ⟨h1, tie_nmsub (by decide) hn⟩ hv0)
  have m3 : ∀ x val, 300 ≤ x → x < ly.blkP → wm x = val → w3 x = val := fun x _ h1 h2 hv0 =>
    (f3 x (tie_32 h1) (tie_nm300 hel300 h1)
      (Or.inl (lt_of_lt_of_le h2 (Nat.le_add_right _ _)))).trans (tieKeep_mem k12 h12_300 h1 hv0)
  -- 4. extMeta
  refine tieRuns_bind hw (tie_run_extMeta hw n L' cf.G.L cf.nX k.val oldPosV gRow
    (cf.eX.symm (cf.G.dst (p.1.1, p.1.2))).val (cf.G.inSlot (p.1.1, p.1.2)).val
    (vecToNat (cf.G.displ (p.1.1, p.1.2))) ig (∑ i : Fin d, extWd i) ly.oldP ly.arcInP
    hL hLw (Fin.isLt _) (lt_of_lt_of_eq (Fin.isLt _) hd) (vecToNat_lt _) hig hnp_w
    h300_gr (le_trans (le_of_lt (hgr_lt 3 (by decide))) hblk_old) h300_old
    (lt_of_lt_of_le hok_ilo (le_trans hilo_ob hob_ai)) hak2_w
    (m3 _ _ h300_gr (hgr_lt 0 (by decide)) hg0)
    (m3 _ _ (tie_300_add h300_gr 1) (hgr_lt 1 (by decide)) hg1)
    (m3 _ _ (tie_300_add h300_gr 2) (hgr_lt 2 (by decide)) hg2)
    (r03 _ _ (by decide) hR0.old) (r03 _ _ (by decide) rV) (r3 _ _ (by decide) b_op)
    (r3 _ _ (by decide) h2_gr) (r3 _ _ (by decide) h2_ig)
    (r03 _ _ (by decide) hR0.rLp) (r03 _ _ (by decide) hR0.arcI) c_acc)
    fun w4 ⟨d_old, d_a0, d_a1, d_a2, f4⟩ => ?_
  have r34 : ∀ s val, 32 ≤ s ∧ s < 300 ∧ s ∉ tieExtMetaClobs → w3 s = val → w4 s = val :=
    fun s _ ⟨h1, h2, hn⟩ hv0 => (f4 s h1 hn (tie_reg_ne h2 (tie_300_add h300_old _))
      (Or.inl (tie_reg_lt h2 (tie_300_add h300_ai _)))).trans hv0
  have r04 : ∀ s val, 32 ≤ s ∧ s < 300 ∧ s ∉ tieP1BodyClobs → wm s = val → w4 s = val :=
    fun s _ ⟨h1, h2, hn⟩ hv0 => r34 s _ ⟨h1, h2, tie_nmsub (by decide) hn⟩
      (r03 s _ ⟨h1, h2, hn⟩ hv0)
  have m4 : ∀ x val, 300 ≤ x → x < ly.blkP → wm x = val → w4 x = val := fun x _ h1 h2 hv0 =>
    (f4 x (tie_32 h1) (tie_nm300 hem300 h1)
      (ne_of_lt (lt_of_lt_of_le h2 (le_trans hblk_old (Nat.le_add_right _ _))))
      (Or.inl (lt_of_lt_of_le h2 (le_trans hblk_ai (Nat.le_add_right _ _))))).trans
      (m3 x _ h1 h2 hv0)
  -- 5. extHdrA
  set inA := cf.G.inBase p.1.1 p.1.2
  refine tieRuns_bind hw (tie_run_extHdrA hw n L' cf.G.L cf.nX k.val gRow
    (cf.eX.symm inA.1).val inA.2.val (vecToNat (cf.G.displ inA)) ig ly.inLoP
    hL hLw (Fin.isLt _) (lt_of_lt_of_eq (Fin.isLt _) hd) (vecToNat_lt _) hig hnp_w
    h300_gr (lt_trans (hgr_lt 5 (by decide)) hblk_w) h300_ilo
    (lt_trans (lt_of_lt_of_le hik_ob (le_trans hob_ai hai_h1)) hHp1_w)
    (m4 _ _ (tie_300_add h300_gr 3) (hgr_lt 3 (by decide)) hg3)
    (m4 _ _ (tie_300_add h300_gr 4) (hgr_lt 4 (by decide)) hg4)
    (m4 _ _ (tie_300_add h300_gr 5) (hgr_lt 5 (by decide)) hg5)
    (r34 _ _ (by decide) (r3 _ _ (by decide) h2_gr)) (r04 _ _ (by decide) hR0.inLo)
    (r04 _ _ (by decide) rV) (r34 _ _ (by decide) (r3 _ _ (by decide) h2_ig))
    (r04 _ _ (by decide) hR0.rLp))
    fun w5 ⟨e_ilo, e_ie, f5⟩ => ?_
  let cl35 := tieExtLoopClobs ++ tieExtMetaClobs ++ tieExtHdrAClobs
  have r25 : ∀ s val, 32 ≤ s ∧ s < 300 ∧ s ∉ cl35 → w2 s = val → w5 s = val :=
    fun s _ ⟨h1, h2, hn⟩ hv0 =>
      (f5 s h1 (tie_nmsub (by decide) hn) (tie_reg_ne h2 (tie_300_add h300_ilo _))).trans
        (r34 s _ ⟨h1, h2, tie_nmsub (by decide) hn⟩
          (r3 s _ ⟨h1, h2, tie_nmsub (by decide) hn⟩ hv0))
  have r05 : ∀ s val, 32 ≤ s ∧ s < 300 ∧ s ∉ tieP1BodyClobs → wm s = val → w5 s = val :=
    fun s _ ⟨h1, h2, hn⟩ hv0 => r25 s _ ⟨h1, h2, tie_nmsub (by decide) hn⟩
      (tieKeep_reg k12 ⟨h1, tie_nmsub (by decide) hn⟩ hv0)
  -- 6. extHdrB
  set inExtIdx := ((cf.eX.symm inA.1).val * d + inA.2.val) * 2 ^ L' +
    (ig ^^^ (vecToNat (cf.G.displ inA) / d))
  refine tieRuns_bind hw (tie_run_extHdrB hw ly k.val inExtIdx (hly0.symm ▸ h300_hp0)
    hkl hdeg_h hHp1_w
    (r05 _ _ (by decide) hR0.outB) (r05 _ _ (by decide) hR0.inB)
    (r05 _ _ (by decide) hR0.outH) (r05 _ _ (by decide) hR0.inH)
    (r05 _ _ (by decide) rV) (r05 _ _ (by decide) hR0.rDeg) e_ie)
    fun w6 ⟨g_p0, g_p1, g_oh0, g_oh1, g_ih0, g_ih1, g_o0, g_i0, f6⟩ => ?_
  let cl36 := cl35 ++ tieExtHdrBClobs
  have r26 : ∀ s val, 32 ≤ s ∧ s < 300 ∧ s ∉ cl36 → w2 s = val → w6 s = val :=
    fun s _ ⟨h1, h2, hn⟩ hv0 =>
      (f6 s h1 (tie_nmsub (by decide) hn)
        (Or.inl (tie_reg_lt h2 (tie_300_add h300_oh _)))
        (Or.inl (tie_reg_lt h2 (tie_300_add h300_ih _)))
        (tie_reg_ne h2 h300_oL) (tie_reg_ne h2 h300_iL)).trans
        (r25 s _ ⟨h1, h2, tie_nmsub (by decide) hn⟩ hv0)
  have r06 : ∀ s val, 32 ≤ s ∧ s < 300 ∧ s ∉ tieP1BodyClobs → wm s = val → w6 s = val :=
    fun s _ ⟨h1, h2, hn⟩ hv0 => r26 s _ ⟨h1, h2, tie_nmsub (by decide) hn⟩
      (tieKeep_reg k12 ⟨h1, tie_nmsub (by decide) hn⟩ hv0)
  have f6_lt : ∀ x, 300 ≤ x → x < ly.outBufP → w6 x = w5 x := fun x h1 h2 =>
    f6 x (tie_32 h1) (tie_nm300 hhb300 h1)
      (Or.inl (lt_of_lt_of_le h2 (le_trans hob_oh (Nat.le_add_right _ _))))
      (Or.inl (lt_of_lt_of_le h2 (le_trans hob_oh (le_trans hoh_ih (Nat.le_add_right _ _)))))
      (ne_of_lt (lt_of_lt_of_le h2 (Nat.le_add_right _ _)))
      (ne_of_lt (lt_of_lt_of_le h2 (le_trans hob_ib (Nat.le_add_right _ _))))
  have m6 : ∀ x val, 300 ≤ x → x < ly.blkP → wm x = val → w6 x = val := fun x _ h1 h2 hv0 =>
    (f6_lt x h1 (lt_of_lt_of_le h2 hblk_ob)).trans
      ((f5 x (tie_32 h1) (tie_nm300 hha300 h1)
        (ne_of_lt (lt_of_lt_of_le h2 (le_trans hblk_ilo (Nat.le_add_right _ _))))).trans
        (m4 x _ h1 h2 hv0))
  -- 7. trueLoop
  let tWd : Fin d → ℕ := fun h => b (cf.G.outArc (p.1.1, Rd.oldLane p.1.2 p.2) (Fin.cast hd.symm h))
  refine tieRuns_bind hw (tie_run_trueLoop hw n L' cf.G.L cf.nX k.val ig v ix oldPosV baseT
    widthsP outLP inLP ly.arcInP tWd hL hLw hix hv hig hnp_w
    h300_w hwd_t ho_t hi_t hbT_w haT_w
    (fun h => by
      have hw0 := tie_geom_width_eq hG p.1.1 (Rd.oldLane p.1.2 p.2) (Fin.cast hd.symm h)
      have haddr : widthsP + oldPosV * d + h.val =
          wm dvCurWidths + ((cf.eX.symm p.1.1).val * 2 ^ cf.G.L +
            vecToNat (Rd.oldLane p.1.2 p.2)) * cf.G.d + (Fin.cast hd.symm h).val :=
        congrArg (fun t => widthsP + t + h.val)
          ((hmuld oldPosV).symm.trans (congrArg (fun z => (ix * 2 ^ cf.G.L + z) * cf.G.d) hoL_eq))
      exact m6 (widthsP + oldPosV * d + h.val) _
        (tie_300_add (tie_300_add h300_w _) _) (tie_add_lt h.isLt hwd_t_blk)
        ((congrArg wm haddr).trans hw0))
    (r26 _ _ (by decide) b_bt) (r26 _ _ (by decide) h2_v) (r06 _ _ (by decide) rfl)
    (r26 _ _ (by decide) b_op) g_p0 g_p1 (r26 _ _ (by decide) h2_xl)
    (r26 _ _ (by decide) h2_ig) (r06 _ _ (by decide) hR0.rLp)
    (r06 _ _ (by decide) hR0.arcI) (r06 _ _ (by decide) rV) (r06 _ _ (by decide) hcurD))
    fun w7 ⟨hT, f7⟩ => ?_
  have r67 : ∀ s val, 32 ≤ s ∧ s < 300 ∧ s ∉ tieTrueClobs → w6 s = val → w7 s = val :=
    fun s _ ⟨h1, h2, hn⟩ hv0 =>
      (f7 s h1 hn (Or.inl (tie_reg_lt h2 (tie_300_add h300_oL 1)))
        (Or.inl (tie_reg_lt h2 (tie_300_add h300_iL 1)))
        (Or.inl (tie_reg_lt h2 (tie_300_add h300_ai _)))).trans hv0
  have m7 : ∀ x val, 300 ≤ x → x < ly.blkP → wm x = val → w7 x = val := fun x _ h1 h2 hv0 =>
    have hxo := lt_of_lt_of_le h2 hblk_ob
    (f7 x (tie_32 h1) (tie_nm300 htr300 h1)
      (Or.inl (lt_of_lt_of_le hxo (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ 1))))
      (Or.inl (lt_of_lt_of_le hxo
        (le_trans hob_ib (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ 1)))))
      (Or.inl (lt_of_lt_of_le h2 (le_trans hblk_ai (Nat.le_add_right _ _))))).trans
      (m6 x _ h1 h2 hv0)
  -- 8. falseLoop
  let inXF : Fin d → ℕ := fun h => (cf.eX.symm (cf.G.inBase p.1.1 (Fin.cast hd.symm h)).1).val
  let inHF : Fin d → ℕ := fun h => (cf.G.inBase p.1.1 (Fin.cast hd.symm h)).2.val
  let inDF : Fin d → ℕ := fun h => vecToNat (cf.G.displ (cf.G.inBase p.1.1 (Fin.cast hd.symm h)))
  let fWd : Fin d → ℕ := fun h => b (cf.G.inArc (p.1.1, Rd.oldLane p.1.2 p.2) (Fin.cast hd.symm h))
  let cl37 := cl36 ++ tieTrueClobs
  have r27 : ∀ s val, 32 ≤ s ∧ s < 300 ∧ s ∉ cl37 → w2 s = val → w7 s = val :=
    fun s _ ⟨h1, h2, hn⟩ hv0 => r67 s _ ⟨h1, h2, tie_nmsub (by decide) hn⟩
      (r26 s _ ⟨h1, h2, tie_nmsub (by decide) hn⟩ hv0)
  have r07 : ∀ s val, 32 ≤ s ∧ s < 300 ∧ s ∉ tieP1BodyClobs → wm s = val → w7 s = val :=
    fun s _ ⟨h1, h2, hn⟩ hv0 => r67 s _ ⟨h1, h2, tie_nmsub (by decide) hn⟩
      (r06 s _ ⟨h1, h2, hn⟩ hv0)
  refine tieRuns_post (tie_run_falseLoop hw n L' cf.G.L cf.nX k.val ig v ix oldLaneV baseF
    graphP widthsP outLP inLP ly.arcInP inXF inHF inDF fWd hL hLw hix hv hig hoL_lt hnp_w
    (fun h => ⟨Fin.isLt _, lt_of_lt_of_eq (Fin.isLt _) hd, vecToNat_lt _⟩)
    h300_g hg_le hwd_f ho_f hi_f hbF_w haF_w
    (fun h => by
      obtain ⟨_, _, _, q3, q4, q5⟩ := tie_geom_graph_eq hG p.1.1 (Fin.cast hd.symm h)
      rw [hmuld] at q3 q4 q5
      have hs : ix * d + h.val < cf.nX * d := tie_mul_add_lt hix h.isLt
      have hg3 := tie_300_add h300_g (6 * (ix * d + h.val))
      exact ⟨m7 _ _ (tie_300_add hg3 3) (tie_str_lt hs (by decide) hg_blk) q3,
        m7 _ _ (tie_300_add hg3 4) (tie_str_lt hs (by decide) hg_blk) q4,
        m7 _ _ (tie_300_add hg3 5) (tie_str_lt hs (by decide) hg_blk) q5⟩)
    (fun h => by
      let ia := cf.G.inBase p.1.1 (Fin.cast hd.symm h)
      let ol : cf.G.Lane := Rd.oldLane p.1.2 p.2
      have hw0 := tie_geom_width_eq hG ia.1 (ol + cf.G.displ ia) ia.2
      have hx : vecToNat (ol + cf.G.displ ia) = vecToNat ol ^^^ vecToNat (cf.G.displ ia) :=
        finVecEquiv_add ol (cf.G.displ ia)
      have hol : oldLaneV = vecToNat ol := hoL_eq
      rw [hx, ← hol, hmuld] at hw0
      have hwi : (inXF h * 2 ^ cf.G.L + (oldLaneV ^^^ inDF h)) * d + inHF h <
          cf.nX * 2 ^ cf.G.L * d :=
        tie_mul_add_lt (tie_mul_add_lt (Fin.isLt _)
          (Nat.xor_lt_two_pow hoL_lt (vecToNat_lt _))) (lt_of_lt_of_eq (Fin.isLt _) hd)
      exact m7 (widthsP + (inXF h * 2 ^ cf.G.L + (oldLaneV ^^^ inDF h)) * d + inHF h) _
        (tie_300_add (tie_300_add h300_w _) _) (tie_add2_lt hwi hw_blk) hw0)
    (r27 _ _ (by decide) b_bf) (r27 _ _ (by decide) h2_v) (r27 _ _ (by decide) h2_ix)
    (r67 _ _ (by decide) g_p0) (r67 _ _ (by decide) g_p1) (r07 _ _ (by decide) hcurD)
    (r27 _ _ (by decide) h2_xl) (r27 _ _ (by decide) h2_ig) (r27 _ _ (by decide) b_ol)
    (r07 _ _ (by decide) rfl) (r07 _ _ (by decide) rfl) (r07 _ _ (by decide) hcurL)
    (r07 _ _ (by decide) hR0.rLp) (r07 _ _ (by decide) hR0.arcI) (r07 _ _ (by decide) rV))
    fun w8 ⟨hF, f8⟩ => ?_
  -- Assemble TieP1RowOK and frame
  have ho_dd : outLP + 1 + d + d = outLP + 1 + 2 * d := by ring
  have hi_dd : inLP + 1 + d + d = inLP + 1 + 2 * d := by ring
  have m78 : ∀ x, 300 ≤ x → tieDisjOut (outLP + 1 + d) d x → tieDisjOut (inLP + 1 + d) d x →
      tieDisjOut (ly.arcInP + 3 * (baseF + v * d)) (3 * d) x → w8 x = w7 x :=
    fun x hx => f8 x (tie_32 hx) (tie_nm300 hfl300 hx)
  have m68 : ∀ x, 300 ≤ x → tieDisjOut (outLP + 1) (2 * d) x → tieDisjOut (inLP + 1) (2 * d) x →
      tieDisjOut (ly.arcInP + 3 * (baseT + v * d)) (3 * d) x →
      tieDisjOut (ly.arcInP + 3 * (baseF + v * d)) (3 * d) x → w8 x = w6 x :=
    fun x hx ho hi ht hf' =>
      (m78 x hx (tie_out_r ho) (tie_out_r hi) hf').trans
        (f7 x (tie_32 hx) (tie_nm300 htr300 hx) (tie_out_l ho) (tie_out_l hi) ht)
  have m58_lt : ∀ x, 300 ≤ x → x < ly.outBufP → w8 x = w5 x := fun x hx hlt =>
    (m68 x hx
      (Or.inl (lt_of_lt_of_le hlt (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ 1))))
      (Or.inl (lt_of_lt_of_le hlt
        (le_trans hob_ib (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ 1)))))
      (Or.inl (lt_of_lt_of_le hlt (le_trans hob_ai (Nat.le_add_right _ _))))
      (Or.inl (lt_of_lt_of_le hlt (le_trans hob_ai (Nat.le_add_right _ _))))).trans
      (f6_lt x hx hlt)
  have hoL_lt_iL : outLP < inLP :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (Nat.le_add_right _ _) ho_f)
  have hiL_lt_ai : inLP < ly.arcInP :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (Nat.le_add_right _ _) hi_f)
  have hoL_le_ai : outLP + 1 + 2 * d ≤ ly.arcInP := le_trans ho_f (le_of_lt hiL_lt_ai)
  have m48_arc : ∀ t, t < 3 → w8 (ly.arcInP + 3 * k.val + t) = w4 (ly.arcInP + 3 * k.val + t) :=
    fun t ht =>
      have hge : ly.arcInP ≤ ly.arcInP + 3 * k.val + t :=
        le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
      have hx3 := le_trans h300_ai hge
      (m68 _ hx3 (Or.inr (le_trans hoL_le_ai hge)) (Or.inr (le_trans hi_f hge))
        (Or.inl (tie_str_lt hk_bT ht le_rfl)) (Or.inl (tie_str_lt hk_bF ht le_rfl))).trans
        ((f6 _ (tie_32 hx3) (tie_nm300 hhb300 hx3)
          (Or.inr (le_trans hohk_ih (le_trans hih_ai hge)))
          (Or.inr (le_trans hihk_ai hge))
          (ne_of_gt (lt_of_lt_of_le (lt_trans hoL_lt_iL hiL_lt_ai) hge))
          (ne_of_gt (lt_of_lt_of_le hiL_lt_ai hge))).trans
          (f5 _ (tie_32 hx3) (tie_nm300 hha300 hx3)
            (ne_of_gt (lt_of_lt_of_le hik_ob (le_trans hob_ai hge)))))
  have hdst_ext : ((cf.eX.symm (cf.G.dst (p.1.1, p.1.2))).val * d +
        (cf.G.inSlot (p.1.1, p.1.2)).val) * 2 ^ L' +
        (ig ^^^ (vecToNat (cf.G.displ (p.1.1, p.1.2)) / d)) =
      ((restNPosEquiv Rd cf.eX).symm (Rd.tDst (.inl p))).val := by
    refine Eq.trans ?_ (tie_restNPos_symm_val Rd cf.eX (Rd.tDst (.inl p))).symm
    have hx : vecToNat (p.2 + Rd.displ' p.1) = ig ^^^ vecToNat (Rd.displ' p.1) :=
      finVecEquiv_add p.2 (Rd.displ' p.1)
    have hd' : vecToNat (Rd.displ' p.1) = vecToNat (cf.G.displ p.1) / d :=
      tie_vecToNat_laneSplit_snd Rd (cf.G.displ p.1)
    change ((cf.eX.symm (cf.G.dst p.1)).val * d + (cf.G.inSlot p.1).val) * 2 ^ L' +
        (ig ^^^ vecToNat (cf.G.displ p.1) / d) =
      ((cf.eX.symm (cf.G.dst p.1)).val * cf.G.d + (cf.G.inSlot p.1).val) * 2 ^ L' +
        vecToNat (p.2 + Rd.displ' p.1)
    rw [hx, hd', hmuld]
  have hinExt_eq : inExtIdx = ((restNPosEquiv Rd cf.eX).symm (Rd.inExt p)).val := by
    refine Eq.trans ?_ (tie_restNPos_symm_val Rd cf.eX (Rd.inExt p)).symm
    have hx : vecToNat (p.2 + Rd.displ' inA) = ig ^^^ vecToNat (Rd.displ' inA) :=
      finVecEquiv_add p.2 (Rd.displ' inA)
    have hd' : vecToNat (Rd.displ' inA) = vecToNat (cf.G.displ inA) / d :=
      tie_vecToNat_laneSplit_snd Rd (cf.G.displ inA)
    change ((cf.eX.symm inA.1).val * d + inA.2.val) * 2 ^ L' +
        (ig ^^^ vecToNat (cf.G.displ inA) / d) =
      ((cf.eX.symm inA.1).val * cf.G.d + inA.2.val) * 2 ^ L' +
        vecToNat (p.2 + Rd.displ' inA)
    rw [hx, hd', hmuld]
  have m68_hdr : ∀ x, ly.outHdrP ≤ x → x < ly.arcInP → w8 x = w6 x := fun x h1 h2 =>
    m68 x (le_trans h300_oh h1)
      (Or.inr (le_trans hoL_ib (le_trans hib_oh h1)))
      (Or.inr (le_trans hiL_oh h1))
      (Or.inl (lt_of_lt_of_le h2 (Nat.le_add_right _ _)))
      (Or.inl (lt_of_lt_of_le h2 (Nat.le_add_right _ _)))
  have hdd_eq : d * d = cf.G.d * cf.G.d := by rw [hd]
  obtain ⟨houtL, hinL⟩ := tie_p1Body_lists Rd b cf.eX k w8 outLP inLP baseT baseF inExtIdx
    (by
      change ly.numPos + (grp * 2 + 1) * (d * d) =
        cf.nX * cf.G.d * 2 ^ L' + (grp * 2 + 1) * (cf.G.d * cf.G.d)
      rw [hlynp, ← hnv, hdd_eq])
    (by
      change ly.numPos + grp * 2 * (d * d) =
        cf.nX * cf.G.d * 2 ^ L' + grp * 2 * (cf.G.d * cf.G.d)
      rw [hlynp, ← hnv, hdd_eq])
    hinExt_eq
    ((m68 _ h300_oL (Or.inl (Nat.lt_succ_self _))
      (Or.inl (lt_trans hoL_lt_iL (Nat.lt_succ_self _)))
      (Or.inl (lt_of_lt_of_le (lt_trans hoL_lt_iL hiL_lt_ai) (Nat.le_add_right _ _)))
      (Or.inl (lt_of_lt_of_le (lt_trans hoL_lt_iL hiL_lt_ai) (Nat.le_add_right _ _)))).trans g_o0)
    ((m68 _ h300_iL (Or.inr ho_f) (Or.inl (Nat.lt_succ_self _))
      (Or.inl (lt_of_lt_of_le hiL_lt_ai (Nat.le_add_right _ _)))
      (Or.inl (lt_of_lt_of_le hiL_lt_ai (Nat.le_add_right _ _)))).trans g_i0)
    (fun i => by
      have hi : i.val < d := lt_of_lt_of_eq i.isLt hd
      have hlt : outLP + 1 + i.val < outLP + 1 + d := Nat.add_lt_add_left hi _
      exact (m78 _ (tie_300_add (tie_300_add h300_oL 1) _) (Or.inl hlt)
        (Or.inl (lt_of_lt_of_le hlt
          (le_trans ho_t (le_trans (Nat.le_add_right _ 1) (Nat.le_add_right _ d)))))
        (Or.inl (lt_of_lt_of_le hlt
          (le_trans ho_t (le_trans (le_of_lt hiL_lt_ai) (Nat.le_add_right _ _)))))).trans
        ((hT (Fin.cast hd i)).1.trans (congrArg (· + i.val) hrT_eq)))
    (fun i => by
      change w8 (outLP + 1 + cf.G.d + i.val) = _
      rw [congrArg (outLP + 1 + ·) hd]
      exact (hF (Fin.cast hd i)).1.trans (congrArg (· + i.val) hrF_eq))
    (fun i => by
      have hi : i.val < d := lt_of_lt_of_eq i.isLt hd
      have hlt : inLP + 1 + i.val < inLP + 1 + d := Nat.add_lt_add_left hi _
      exact (m78 _ (tie_300_add (tie_300_add h300_iL 1) _)
        (Or.inr (le_trans (ho_dd.symm ▸ ho_f)
          (le_trans (Nat.le_add_right _ 1) (Nat.le_add_right _ _))))
        (Or.inl hlt)
        (Or.inl (lt_of_lt_of_le hlt (le_trans hi_t (Nat.le_add_right _ _))))).trans
        ((hT (Fin.cast hd i)).2.1.trans (by
          change baseT + (i.val * d + v) = baseT + (i.val * cf.G.d + v); rw [hmuld])))
    (fun i => by
      change w8 (inLP + 1 + cf.G.d + i.val) = _
      rw [congrArg (inLP + 1 + ·) hd]
      exact (hF (Fin.cast hd i)).2.1.trans (by
        change baseF + (i.val * d + v) = baseF + (i.val * cf.G.d + v); rw [hmuld]))
  have hrow : TieP1RowOK cf Rd b cf.eX ly w8 k := by
    refine ⟨fun i => ?_, ?_, ?_, ?_, ?_, houtL, hinL, ?_, fun c h => ?_⟩
    · have hi : i.val < d := lt_of_lt_of_eq i.isLt hd
      have hx3 : 300 ≤ ly.blkP + k.val * d + i.val := tie_300_add (tie_300_add hblk300 _) _
      have hxo : ly.blkP + k.val * d + i.val < ly.oldP := tie_add_lt hi hbk_old
      change w8 (ly.blkP + k.val * cf.G.d + i.val) = _
      rw [hmuld, m58_lt _ hx3 (lt_of_lt_of_le hxo (le_trans hold_ilo hilo_ob)),
        f5 _ (tie_32 hx3) (tie_nm300 hha300 hx3)
          (ne_of_lt (lt_of_lt_of_le hxo (le_trans hold_ilo (Nat.le_add_right _ _)))),
        f4 _ (tie_32 hx3) (tie_nm300 hem300 hx3)
          (ne_of_lt (lt_of_lt_of_le hxo (Nat.le_add_right _ _)))
          (Or.inl (lt_of_lt_of_le hxo
            (le_trans hold_ilo (le_trans hilo_ob (le_trans hob_ai (Nat.le_add_right _ _))))))]
      exact (c_blk (Fin.cast hd i)).trans (tie_blockOff_cast hd _ i).symm
    · have hx3 := tie_300_add h300_old k.val
      rw [m58_lt _ hx3 (lt_of_lt_of_le hok_ilo hilo_ob),
        f5 _ (tie_32 hx3) (tie_nm300 hha300 hx3)
          (ne_of_lt (lt_of_lt_of_le hok_ilo (Nat.le_add_right _ _))), d_old]
      exact congrArg (ix * 2 ^ cf.G.L + ·) hoL_eq
    · rw [m58_lt _ (tie_300_add h300_ilo _) hik_ob, e_ilo]; rfl
    · have h1 : ly.outHdrP + 2 * k.val + 1 < ly.arcInP :=
        lt_of_lt_of_le (lt_of_lt_of_le (Nat.lt_succ_self _) hohk_ih) hih_ai
      exact ⟨(m68_hdr _ (Nat.le_add_right _ _) (lt_trans (Nat.lt_succ_self _) h1)).trans g_oh0,
        (m68_hdr _ (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ 1)) h1).trans g_oh1⟩
    · have h1 : ly.inHdrP + 2 * k.val + 1 < ly.arcInP :=
        lt_of_lt_of_le (Nat.lt_succ_self _) hihk_ai
      exact ⟨(m68_hdr _ (le_trans hoh_ih (Nat.le_add_right _ _))
          (lt_trans (Nat.lt_succ_self _) h1)).trans g_ih0,
        (m68_hdr _ (le_trans hoh_ih (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ 1)))
          h1).trans g_ih1⟩
    · exact ⟨(m48_arc 0 (by decide)).trans d_a0,
        (m48_arc 1 (by decide)).trans (d_a1.trans hdst_ext),
        (m48_arc 2 (by decide)).trans (d_a2.trans hext_sum)⟩
    · have hdst_h : (ix * d + h.val) * 2 ^ L' + ig =
          ((restNPosEquiv Rd cf.eX).symm ((p.1.1, h), p.2)).val := by
        refine Eq.trans ?_ (tie_restNPos_symm_val Rd cf.eX ((p.1.1, h), p.2)).symm
        change (ix * d + h.val) * 2 ^ L' + ig = (ix * cf.G.d + h.val) * 2 ^ L' + ig
        rw [hmuld]
      cases c
      · dsimp only; rw [← hrF_eq]
        obtain ⟨_, _, q0, q1, q2⟩ := hF (Fin.cast hd h)
        exact ⟨q0, q1.trans hdst_h, q2⟩
      · dsimp only; rw [← hrT_eq]
        obtain ⟨_, _, q0, q1, q2⟩ := hT (Fin.cast hd h)
        have hma : ∀ t, w8 (ly.arcInP + 3 * (baseT + v * d + h.val) + t) =
            w7 (ly.arcInP + 3 * (baseT + v * d + h.val) + t) := fun t =>
          have hge : ly.arcInP ≤ ly.arcInP + 3 * (baseT + v * d + h.val) + t :=
            le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
          have hgeT : ly.arcInP + 3 * (baseT + v * d) ≤
              ly.arcInP + 3 * (baseT + v * d + h.val) + t :=
            le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 3 (Nat.le_add_right _ _)) _)
              (Nat.le_add_right _ t)
          m78 _ (le_trans h300_ai hge) (Or.inr (le_trans (ho_dd.symm ▸ hoL_le_ai) hge))
            (Or.inr (le_trans (hi_dd.symm ▸ hi_f) hge)) (Or.inr (le_trans hrF_rT hgeT))
        exact ⟨(hma 0).trans q0, (hma 1).trans (q1.trans hdst_h), (hma 2).trans q2⟩
  refine ⟨hrow, fun x hx hn ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ => ?_⟩
  rw [← hrT_eq, hlyd] at s8; rw [← hrF_eq, hlyd] at s9; rw [hlyd] at s0
  change tieDisjOut outLP ly.deg x at s3
  change tieDisjOut inLP ly.deg x at s4
  rw [hdeg_eq] at s3 s4
  exact (f8 x hx (tie_nmsub (by decide) hn) (tie_out_1r s3) (tie_out_1r s4) s9).trans
    ((f7 x hx (tie_nmsub (by decide) hn) (tie_out_1l s3) (tie_out_1l s4) s8).trans
    ((f6 x hx (tie_nmsub (by decide) hn) s5 s6 (tie_out_10 s3) (tie_out_10 s4)).trans
    ((f5 x hx (tie_nmsub (by decide) hn) s2).trans
    ((f4 x hx (tie_nmsub (by decide) hn) s1 s7).trans
    ((f3 x hx (tie_nmsub (by decide) hn) s0).trans
      (k12 x hx (tie_nmsub (by decide) hn)))))))

private lemma tie_run_pass1 {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (EB : ExplicitLaneSymBlockParams) (cf : CanonCfg) (L' : ℕ)
    (hd : cf.G.d = 2 ^ EB.kD) (hL : cf.G.L = EB.kD + L') (b : cf.G.Arc → ℕ)
    (hpLo hp0 eqPtr : ℕ) (ly : TieLayout)
    (hly0 : ly.hp0 = hp0) (hlyd : ly.d = 2 ^ EB.kD) (hlynp : ly.numPos = cf.nX * 2 ^ cf.G.L)
    (hLw : cf.G.L < w) (h300 : 300 ≤ hpLo) (hLo0 : hpLo ≤ hp0)
    (hEq300 : 300 ≤ eqPtr) (hEqEnd : eqPtr + canonEquivSize EB.kD EB.s₀ ≤ hp0)
    (hdeg_h : ly.deg < 2 ^ (w - 1)) (hHp1_w : ly.hp1 < 2 ^ w)
    (hG : SymGraphGeomMem wm cf b hpLo hp0)
    (hEq : CanonEquivMemOK EB eqPtr wm)
    (hPerm : ∀ r : Fin (2 ^ EB.kD), wm (ly.permP + r.val) = ((tieFinPerm EB.kD).symm r).val)
    (hR0 : TieP0Regs ly L' eqPtr wm)
    (hBits_w : ∀ p, (canonTieSlots (restData EB.kD L' (le_trans (two_le_degExp EB.s₀) EB.hkD)
      EB.Dg cf.G ⟨hd, hL⟩) b).nBits p < 2 ^ w) :
    let Rd := restData EB.kD L' (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg cf.G ⟨hd, hL⟩
    tieRuns w R A u Dc (tieHPass1 EB.kD)
      (200 + ly.numPos * (tieP1BodyCost (2 ^ EB.kD) w + 200)) wm
      (fun wm' =>
        (∀ k : Fin (cf.nX * cf.G.d * 2 ^ L'), TieP1RowOK cf Rd b cf.eX ly wm' k) ∧
        ∀ x, 32 ≤ x → x ∉ tieP1Clobs → (x < ly.blkP ∨ ly.hp1 ≤ x) → wm' x = wm x) := by
  intro Rd
  have hnv : cf.nX * cf.G.d * 2 ^ L' = ly.numPos := (tie_numV1_eq cf hd hL).trans hlynp.symm
  have hna_eq : cf.nX * cf.G.d * 2 ^ L' + cf.nX * 2 ^ L' * 2 * (cf.G.d * cf.G.d) = ly.numA1 := by
    rw [tie_numA1_eq, hnv, hd]; dsimp only [TieLayout.numA1, TieLayout.deg]; rw [hlyd]
  have hblk_eq : ly.blkP = hp0 + ly.d := by dsimp only [TieLayout.blkP]; rw [hly0]
  have hcl300 : ∀ y ∈ tieP1Clobs, y < 300 := by decide
  have hbcl300 : ∀ y ∈ tieP1BodyClobs, y < 300 := by decide
  have h54 : ∀ s, 54 ≤ s → s ≤ 59 → s ∉ tieP1Clobs := by decide
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun q wk =>
    (∀ k : Fin (cf.nX * cf.G.d * 2 ^ L'), k.val < q → TieP1RowOK cf Rd b cf.eX ly wk k) ∧
    ∀ x, 32 ≤ x → x ∉ tieP1Clobs → (x < ly.blkP ∨ ly.hp1 ≤ x) → wk x = wm x
  refine tieRuns_post (tieRuns_for0 hw dvV dvVBnd dvCurNumPos (tieHP1Body EB.kD)
    (tieP1BodyCost (2 ^ EB.kD) w) ly.numPos
    (by decide) (by decide) (by decide) (by decide) (by decide) (tieHP1Body_noStoreOut EB.kD)
    (hG.2.2.2.1.trans hlynp.symm) Inv
    (fun q wa wb hf ⟨hp, hk⟩ =>
      ⟨fun k hkq => tieP1RowOK_frame_all (hp k hkq) (by omega)
          (fun x hx => hf x (by omega) (by dsimp [dvV]; omega) (by dsimp [dvVBnd]; omega)),
       fun x hx hn hr => (hf x hx (tie_ne_nm (by decide) hn) (tie_ne_nm (by decide) hn)).trans
         (hk x hx hn hr)⟩)
    ⟨fun _ hk => by omega, fun _ _ _ _ => rfl⟩
    (fun q hq wk hkv hkb ⟨hprev, hfr⟩ => ?_)) fun wf ⟨hprev, hfr⟩ =>
      ⟨fun k => hprev k (hnv ▸ k.isLt), hfr⟩
  let kf : Fin (cf.nX * cf.G.d * 2 ^ L') := ⟨q, hnv.symm ▸ hq⟩
  have hGk : SymGraphGeomMem wk cf b hpLo hp0 :=
    tie_geom_frame hG le_rfl (fun s h1 h2 => hfr s (by omega) (h54 s h1 h2) (Or.inl (by omega)))
      (fun x h1 h2 => hfr x (by omega) (tie_nm300 hcl300 (by omega)) (Or.inl (by omega)))
  have hEqk : CanonEquivMemOK EB eqPtr wk :=
    canonEquivMemOK_frame hEq fun x h1 h2 =>
      hfr x (by omega) (tie_nm300 hcl300 (by omega)) (Or.inl (by omega))
  have hPermk : ∀ r : Fin (2 ^ EB.kD), wk (ly.permP + r.val) = ((tieFinPerm EB.kD).symm r).val :=
    fun r => (hfr _ (by dsimp [TieLayout.permP]; omega)
      (tie_nm300 hcl300 (by dsimp [TieLayout.permP]; omega))
      (Or.inl (by dsimp [TieLayout.permP]; have := r.isLt; omega))).trans (hPerm r)
  have hR0k : TieP0Regs ly L' eqPtr wk :=
    tieP0Regs_frame hR0 (by decide) fun x h1 h2 hn => hfr x h1 hn (Or.inl (by omega))
  refine tieRuns_post (tie_run_p1Body hw EB cf L' hd hL b hpLo hp0 eqPtr ly hly0 hlyd hlynp
    hLw h300 hLo0 hEq300 hEqEnd hdeg_h hHp1_w hGk hEqk hPermk hR0k kf (hBits_w _) hkv)
    fun wk' ⟨hrow, hfb⟩ => ?_
  have hrT := (tie_rowBase_bounds Rd cf.eX true (restNPosEquiv Rd cf.eX kf)).2
  have hrF := (tie_rowBase_bounds Rd cf.eX false (restNPosEquiv Rd cf.eX kf)).2
  have hrT' : tieRowBase Rd cf.eX true (restNPosEquiv Rd cf.eX kf) + ly.d ≤ ly.numA1 := by
    rw [hlyd, ← hd, ← hna_eq]; exact hrT
  have hrF' : tieRowBase Rd cf.eX false (restNPosEquiv Rd cf.eX kf) + ly.d ≤ ly.numA1 := by
    rw [hlyd, ← hd, ← hna_eq]; exact hrF
  refine ⟨(hfb _ (by decide) (by decide)
      (tieP1Safe_outside hq hrT' hrF' (Or.inl (by dsimp [dvV]; omega)))).trans hkv,
    (hfb _ (by decide) (by decide)
      (tieP1Safe_outside hq hrT' hrF' (Or.inl (by dsimp [dvVBnd]; omega)))).trans hkb,
    fun k hkq => ?_, fun x hx hn hr =>
      (hfb x hx (tie_nmsub (by decide) hn) (tieP1Safe_outside hq hrT' hrF' hr)).trans
        (hfr x hx hn hr)⟩
  by_cases heq : k.val = q
  · have : k = kf := Fin.ext heq; rwa [this]
  · exact tieP1RowOK_frame_ne (hlyd.trans hd.symm) hnv.symm (by omega) heq (hprev k (by omega))
      fun x hx hs => hfb x (by omega) (tie_nm300 hbcl300 hx) hs

end TieExecP0P1

/-! ### §5: Phase 3 Execution Proofs (`StepDescMem` Builder) -/

section TieExecP3

private def tieDescInitClobs : List ℕ := [dvDescPtr, dvHeap, dvWorkA, dvWorkB]
private def tieDescPreAClobs : List ℕ :=
  [dvTmp1, dvWorkC, dvWorkD, dvWorkE, dvWorkF, dvWorkG, dvWorkH]
private def tieDescPreBClobs : List ℕ :=
  [dvAux0, dvAux1, dvAux2, dvAux3, dvOpsDst, dvNewOpPtr, dvHeap]
private def tieEmitBodyClobs : List ℕ :=
  [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvHeap, dvNewOpPtr]
private def tieEmitClobs : List ℕ := dvI :: dvIBnd :: tieEmitBodyClobs
private def tieCopBodyClobs : List ℕ :=
  [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7]
private def tieCopClobs : List ℕ :=
  [dvCopPtr, dvChArrPtr, dvHeap, dvI, dvIBnd, dvTmp8] ++ tieCopBodyClobs
private def tieP3BodyClobs : List ℕ :=
  [dvWorkC, dvWorkD, dvWorkE, dvWorkF, dvWorkG, dvWorkH, dvAux0, dvAux1, dvAux2, dvAux3,
    dvOpsDst, dvNewOpPtr, dvCopPtr, dvChArrPtr, dvHeap, dvI, dvIBnd,
    dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8]
private def tieP3Clobs : List ℕ :=
  [dvDescPtr, dvWorkA, dvWorkB, dvV, dvVBnd] ++ tieP3BodyClobs

private lemma tie_run_descInit {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (fgP vTblP aTblP hp2 numPos : ℕ)
    (hfg300 : 300 ≤ fgP) (hfg_w : fgP + 3 < 2 ^ w) (hhp_w : hp2 + 7 * numPos < 2 ^ w)
    (hmV : wm (fgP + 2) = vTblP) (hmA : wm (fgP + 3) = aTblP)
    (rHp : wm dvHeap = hp2) (rNP : wm dvCurNumPos = numPos) (rFg : wm dvTmpFg = fgP) :
    tieRuns w R A u Dc tieHDescInit (70 * w + 600) wm
      (fun wm' => wm' dvDescPtr = hp2 ∧ wm' dvHeap = hp2 + 7 * numPos ∧
        wm' dvWorkA = vTblP ∧ wm' dvWorkB = aTblP ∧ tieKeep tieDescInitClobs wm wm') := by
  have hcl300 : ∀ y ∈ tieDescInitClobs, y < 300 := by decide
  have hcost : 50 + ((66 * w + 210) + (150 + 150)) ≤ 70 * w + 600 :=
    tie_lin_le (a := 66) (b := 560) (by ring) (by decide) (by decide)
  refine tieRuns_le ?_ hcost; clear hcost
  dsimp only [tieHDescInit, mSeqList]
  refine tieRuns_bind hw (tie_a_v hw dvDescPtr dvHeap (by decide) rHp) fun w1 ⟨v1, f1⟩ => ?_
  have k1 := tieKeep_step (tieKeep_refl tieDescInitClobs wm) (by decide) f1
  refine tieRuns_bind hw (tie_a_add_mul_c hw dvHeap dvHeap dvCurNumPos 7 (by decide) (by decide)
    (by decide) (tie_fs f1 (by decide) rHp) (tieKeep_reg k1 (by decide) rNP) hhp_w)
    fun w2 ⟨v2, f2⟩ => ?_
  have k2 := tieKeep_step k1 (by decide) f2
  refine tieRuns_bind hw (tie_a_ld_c hw dvWorkA dvTmpFg 2 (by decide)
    (tieKeep_reg k2 (by decide) rFg) (by omega) (by omega)
    (tieKeep_mem k2 hcl300 (by omega) hmV)) fun w3 ⟨v3, f3⟩ => ?_
  have k3 := tieKeep_step k2 (by decide) f3
  refine tieRuns_post (tie_a_ld_c hw dvWorkB dvTmpFg 3 (by decide)
    (tieKeep_reg k3 (by decide) rFg) (by omega) hfg_w
    (tieKeep_mem k3 hcl300 (by omega) hmA)) fun w4 ⟨v4, f4⟩ => ?_
  exact ⟨tie_fs f4 (by decide) (tie_fs f3 (by decide) (tie_fs f2 (by decide) v1)),
    tie_fs f4 (by decide) (tie_fs f3 (by decide) v2), tie_fs f4 (by decide) v3, v4,
    tieKeep_step k3 (by decide) f4⟩

private lemma tie_run_descPreA {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (pIdx vTblP aTblP nBits outP inP inExtIdx inOff0 extW : ℕ)
    (hv300 : 300 ≤ vTblP) (hv_w : vTblP + 5 * pIdx + 4 < 2 ^ w)
    (hi300 : 300 ≤ inP) (hi_w : inP + 1 < 2 ^ w)
    (ha300 : 300 ≤ aTblP) (ha_w : aTblP + 3 * pIdx + 2 < 2 ^ w)
    (hm2 : wm (vTblP + 5 * pIdx + 2) = nBits) (hm3 : wm (vTblP + 5 * pIdx + 3) = outP)
    (hm4 : wm (vTblP + 5 * pIdx + 4) = inP) (hmi0 : wm inP = inExtIdx)
    (hmi1 : wm (inP + 1) = inOff0) (hma : wm (aTblP + 3 * pIdx + 2) = extW)
    (rVT : wm dvWorkA = vTblP) (rAT : wm dvWorkB = aTblP) (rV : wm dvV = pIdx) :
    tieRuns w R A u Dc tieHDescPreA (140 * w + 1300) wm
      (fun wm' => wm' dvWorkC = nBits ∧ wm' dvWorkD = outP ∧ wm' dvWorkE = inP ∧
        wm' dvWorkF = inExtIdx ∧ wm' dvWorkG = inOff0 ∧ wm' dvWorkH = extW ∧
        tieKeep tieDescPreAClobs wm wm') := by
  have hcl300 : ∀ y ∈ tieDescPreAClobs, y < 300 := by decide
  have hcost : (66 * w + 210) + (150 + (150 + (150 + (80 + (150 +
      ((66 * w + 210) + 150)))))) ≤ 140 * w + 1300 :=
    tie_lin_le (a := 132) (b := 1250) (by ring) (by decide) (by decide)
  refine tieRuns_le ?_ hcost; clear hcost
  dsimp only [tieHDescPreA, mSeqList]
  refine tieRuns_bind hw (tie_a_add_mul_c hw dvTmp1 dvWorkA dvV 5 (by decide) (by decide)
    (by decide) rVT rV (by omega)) fun w1 ⟨v1, f1⟩ => ?_
  have k1 := tieKeep_step (tieKeep_refl tieDescPreAClobs wm) (by decide) f1
  refine tieRuns_bind hw (tie_a_ld_c hw dvWorkC dvTmp1 2 (by decide) v1 (by omega) (by omega)
    (tieKeep_mem k1 hcl300 (by omega) hm2)) fun w2 ⟨v2, f2⟩ => ?_
  have k2 := tieKeep_step k1 (by decide) f2
  refine tieRuns_bind hw (tie_a_ld_c hw dvWorkD dvTmp1 3 (by decide)
    (tie_fs f2 (by decide) v1) (by omega) (by omega)
    (tieKeep_mem k2 hcl300 (by omega) hm3)) fun w3 ⟨v3, f3⟩ => ?_
  have k3 := tieKeep_step k2 (by decide) f3
  refine tieRuns_bind hw (tie_a_ld_c hw dvWorkE dvTmp1 4 (by decide)
    (tie_fs f3 (by decide) (tie_fs f2 (by decide) v1)) (by omega) hv_w
    (tieKeep_mem k3 hcl300 (by omega) hm4)) fun w4 ⟨v4, f4⟩ => ?_
  have k4 := tieKeep_step k3 (by decide) f4
  refine tieRuns_bind hw (tie_a_ld_v hw dvWorkF dvWorkE (by decide) v4 (by omega)
    (tieKeep_mem k4 hcl300 hi300 hmi0)) fun w5 ⟨v5, f5⟩ => ?_
  have k5 := tieKeep_step k4 (by decide) f5
  refine tieRuns_bind hw (tie_a_ld_c hw dvWorkG dvWorkE 1 (by decide)
    (tie_fs f5 (by decide) v4) (by omega) hi_w
    (tieKeep_mem k5 hcl300 (by omega) hmi1)) fun w6 ⟨v6, f6⟩ => ?_
  have k6 := tieKeep_step k5 (by decide) f6
  refine tieRuns_bind hw (tie_a_add_mul_c hw dvTmp1 dvWorkB dvV 3 (by decide) (by decide)
    (by decide) (tieKeep_reg k6 (by decide) rAT) (tieKeep_reg k6 (by decide) rV) (by omega))
    fun w7 ⟨v7, f7⟩ => ?_
  have k7 := tieKeep_step k6 (by decide) f7
  refine tieRuns_post (tie_a_ld_c hw dvWorkH dvTmp1 2 (by decide) v7 (by omega) ha_w
    (tieKeep_mem k7 hcl300 (by omega) hma)) fun w8 ⟨v8, f8⟩ => ?_
  exact ⟨tie_fs f8 (by decide) (tie_fs f7 (by decide) (tie_fs f6 (by decide) (tie_fs f5 (by decide)
      (tie_fs f4 (by decide) (tie_fs f3 (by decide) v2))))),
    tie_fs f8 (by decide) (tie_fs f7 (by decide) (tie_fs f6 (by decide)
      (tie_fs f5 (by decide) (tie_fs f4 (by decide) v3)))),
    tie_fs f8 (by decide) (tie_fs f7 (by decide) (tie_fs f6 (by decide)
      (tie_fs f5 (by decide) v4))),
    tie_fs f8 (by decide) (tie_fs f7 (by decide) (tie_fs f6 (by decide) v5)),
    tie_fs f8 (by decide) (tie_fs f7 (by decide) v6), v8, tieKeep_step k7 (by decide) f8⟩

private lemma tie_run_descPreB {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (n pIdx inExtIdx blkP oldP inLoP inDispLo oldV opsP : ℕ)
    (hnw : n < w) (hbs_w : blkP + pIdx * 2 ^ n < 2 ^ w)
    (hbi_w : blkP + inExtIdx * 2 ^ n < 2 ^ w)
    (hil300 : 300 ≤ inLoP) (hil_w : inLoP + pIdx < 2 ^ w)
    (ho300 : 300 ≤ oldP) (ho_w : oldP + pIdx < 2 ^ w)
    (hop_w : opsP + 7 * (2 * 2 ^ n) < 2 ^ w)
    (hmIL : wm (inLoP + pIdx) = inDispLo) (hmO : wm (oldP + pIdx) = oldV)
    (rS1 : wm dvS1Ptr = blkP) (rS2 : wm dvS2Ptr = oldP) (rS3 : wm dvS3Ptr = inLoP)
    (rV : wm dvV = pIdx) (rIE : wm dvWorkF = inExtIdx)
    (rHp : wm dvHeap = opsP) (r2D : wm dvRoundK = 2 * 2 ^ n) :
    tieRuns w R A u Dc (tieHDescPreB n) (70 * w + 1000) wm
      (fun wm' => wm' dvAux0 = blkP + pIdx * 2 ^ n ∧ wm' dvAux1 = blkP + inExtIdx * 2 ^ n ∧
        wm' dvAux2 = inDispLo ∧ wm' dvAux3 = oldV ∧
        wm' dvOpsDst = opsP ∧ wm' dvNewOpPtr = opsP ∧ wm' dvHeap = opsP + 14 * 2 ^ n ∧
        tieKeep tieDescPreBClobs wm wm') := by
  have hcl300 : ∀ y ∈ tieDescPreBClobs, y < 300 := by decide
  have hcost : 180 + (180 + (150 + (150 + (50 + (50 + (66 * w + 210)))))) ≤ 70 * w + 1000 :=
    tie_lin_le (a := 66) (b := 970) (by ring) (by decide) (by decide)
  refine tieRuns_le ?_ hcost; clear hcost
  dsimp only [tieHDescPreB, mSeqList]
  refine tieRuns_bind hw (tie_a_add_shl_c hw dvAux0 dvS1Ptr dvV n (by decide) (by decide)
    rS1 rV hnw hbs_w) fun w1 ⟨v1, f1⟩ => ?_
  have k1 := tieKeep_step (tieKeep_refl tieDescPreBClobs wm) (by decide) f1
  refine tieRuns_bind hw (tie_a_add_shl_c hw dvAux1 dvS1Ptr dvWorkF n (by decide) (by decide)
    (tieKeep_reg k1 (by decide) rS1) (tieKeep_reg k1 (by decide) rIE) hnw hbi_w)
    fun w2 ⟨v2, f2⟩ => ?_
  have k2 := tieKeep_step k1 (by decide) f2
  refine tieRuns_bind hw (tie_a_ld_vv hw dvAux2 dvS3Ptr dvV (by decide) (by decide)
    (tieKeep_reg k2 (by decide) rS3) (tieKeep_reg k2 (by decide) rV) (by omega) hil_w
    (tieKeep_mem k2 hcl300 (by omega) hmIL)) fun w3 ⟨v3, f3⟩ => ?_
  have k3 := tieKeep_step k2 (by decide) f3
  refine tieRuns_bind hw (tie_a_ld_vv hw dvAux3 dvS2Ptr dvV (by decide) (by decide)
    (tieKeep_reg k3 (by decide) rS2) (tieKeep_reg k3 (by decide) rV) (by omega) ho_w
    (tieKeep_mem k3 hcl300 (by omega) hmO)) fun w4 ⟨v4, f4⟩ => ?_
  have k4 := tieKeep_step k3 (by decide) f4
  have h4_hp := tie_fs f4 (by decide) (tie_fs f3 (by decide)
    (tie_fs f2 (by decide) (tie_fs f1 (by decide) rHp)))
  refine tieRuns_bind hw (tie_a_v hw dvOpsDst dvHeap (by decide) h4_hp) fun w5 ⟨v5, f5⟩ => ?_
  have k5 := tieKeep_step k4 (by decide) f5
  have h5_hp := tie_fs f5 (by decide) h4_hp
  refine tieRuns_bind hw (tie_a_v hw dvNewOpPtr dvHeap (by decide) h5_hp) fun w6 ⟨v6, f6⟩ => ?_
  have k6 := tieKeep_step k5 (by decide) f6
  refine tieRuns_post (tie_a_add_mul_c hw dvHeap dvHeap dvRoundK 7 (by decide) (by decide)
    (by decide) (tie_fs f6 (by decide) h5_hp) (tieKeep_reg k6 (by decide) r2D) hop_w)
    fun w7 ⟨v7, f7⟩ => ?_
  exact ⟨tie_fs f7 (by decide) (tie_fs f6 (by decide) (tie_fs f5 (by decide) (tie_fs f4 (by decide)
      (tie_fs f3 (by decide) (tie_fs f2 (by decide) v1))))),
    tie_fs f7 (by decide) (tie_fs f6 (by decide) (tie_fs f5 (by decide)
      (tie_fs f4 (by decide) (tie_fs f3 (by decide) v2)))),
    tie_fs f7 (by decide) (tie_fs f6 (by decide) (tie_fs f5 (by decide)
      (tie_fs f4 (by decide) v3))),
    tie_fs f7 (by decide) (tie_fs f6 (by decide) (tie_fs f5 (by decide) v4)),
    tie_fs f7 (by decide) (tie_fs f6 (by decide) v5),
    tie_fs f7 (by decide) v6, by omega, tieKeep_step k6 (by decide) f7⟩

private lemma tie_run_emitTrueOps {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (libOffB d numA1 inP blkSelf aTblP hp2 op0 args0 : ℕ)
    (aIdxF dstF srcF lenF : Fin d → ℕ)
    (hLib_w : libOffB + 2 < 2 ^ w)
    (hi300 : 300 ≤ inP) (hi_le : inP + 2 * (1 + d) ≤ hp2)
    (hb300 : 300 ≤ blkSelf) (hb_le : blkSelf + d ≤ hp2)
    (ha300 : 300 ≤ aTblP) (ha_le : aTblP + 3 * numA1 ≤ hp2)
    (hhp2 : hp2 ≤ op0) (hop_le : op0 + 7 * d ≤ args0) (hargs_w : args0 + 4 * d < 2 ^ w)
    (haLt : ∀ i : Fin d, aIdxF i < numA1)
    (hmIn : ∀ i : Fin d, wm (inP + 2 * (1 + i.val)) = aIdxF i ∧
      wm (inP + 2 * (1 + i.val) + 1) = dstF i)
    (hmB : ∀ i : Fin d, wm (blkSelf + i.val) = srcF i)
    (hmA : ∀ i : Fin d, wm (aTblP + 3 * aIdxF i + 2) = lenF i)
    (rD : wm dvCurD = d) (rIn : wm dvWorkE = inP) (rBS : wm dvAux0 = blkSelf)
    (rAT : wm dvWorkB = aTblP) (rOp : wm dvNewOpPtr = op0) (rHp : wm dvHeap = args0) :
    tieRuns w R A u Dc (tieHEmitTrueOps libOffB) (200 + d * (140 * w + 3300)) wm
      (fun wm' => wm' dvNewOpPtr = op0 + 7 * d ∧ wm' dvHeap = args0 + 4 * d ∧
        (∀ i : Fin d, SymOpMem wm' (op0 + 7 * i.val)
          (eqBlockOp (libOffB + 2) (dstF i) (srcF i) (lenF i)) args0 (args0 + 4 * d)) ∧
        ∀ x, 32 ≤ x → x ∉ tieEmitClobs →
          tieDisjOut op0 (7 * d) x → tieDisjOut args0 (4 * d) x → wm' x = wm x) := by
  have hlcl300 : ∀ y ∈ tieEmitClobs, y < 300 := by decide
  have hbcl300 : ∀ y ∈ tieEmitBodyClobs, y < 300 := by decide
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun q wk =>
    wk dvNewOpPtr = op0 + 7 * q ∧ wk dvHeap = args0 + 4 * q ∧
    (∀ i : Fin d, i.val < q → SymOpMem wk (op0 + 7 * i.val)
      (eqBlockOp (libOffB + 2) (dstF i) (srcF i) (lenF i)) args0 (args0 + 4 * q)) ∧
    ∀ x, 32 ≤ x → x ∉ tieEmitClobs →
      tieDisjOut op0 (7 * d) x → tieDisjOut args0 (4 * d) x → wk x = wm x
  have hcost : 200 + d * (140 * w + 3100 + 200) = 200 + d * (140 * w + 3300) := by ring
  rw [← hcost]; clear hcost
  dsimp only [tieHEmitTrueOps, mSeqList]
  refine tieRuns_post (tieRuns_for0 hw dvI dvIBnd dvCurD _ (140 * w + 3100) d
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl rD Inv
    (fun q wa wb hf ⟨ho, hh, hops, hk⟩ => by
      have hm : ∀ x, 300 ≤ x → wb x = wa x := fun x hx =>
        hf x (by omega) (by dsimp [dvI]; omega) (by dsimp [dvIBnd]; omega)
      exact ⟨(hf _ (by decide) (by decide) (by decide)).trans ho,
        (hf _ (by decide) (by decide) (by decide)).trans hh,
        fun i hi => symOpMem_frame (hops i hi) (fun x h1 _ => hm x (by omega))
          (fun x h1 _ => hm x (by omega)),
        fun x hx hn h1 h2 => (hf x hx (tie_ne_nm (by decide) hn)
          (tie_ne_nm (by decide) hn)).trans (hk x hx hn h1 h2)⟩)
    ⟨by simpa using rOp, by simpa using rHp, fun _ hi => by omega, fun _ _ _ _ _ => rfl⟩
    (fun q hq wk hki hkb ⟨hko, hkh, hprev, hfr⟩ => ?_)) fun wf ⟨ho, hh, hops, hfr⟩ =>
      ⟨ho, hh, fun i => hops i i.isLt, hfr⟩
  let qf : Fin d := ⟨q, hq⟩
  have hreg : ∀ s val, 32 ≤ s → s < 300 → s ∉ tieEmitClobs → wm s = val → wk s = val :=
    fun s _ h1 h2 hn hv0 => (hfr s h1 hn (Or.inl (by omega)) (Or.inl (by omega))).trans hv0
  have hmem : ∀ x val, 300 ≤ x → x < hp2 → wm x = val → wk x = val := fun x _ h1 h2 hv0 =>
    (hfr x (by omega) (tie_nm300 hlcl300 h1) (Or.inl (by omega)) (Or.inl (by omega))).trans hv0
  have haq := haLt qf
  obtain ⟨hmi0, hmi1⟩ := hmIn qf
  have h1q : 1 + q = q + 1 := Nat.add_comm 1 q
  let pcl := [dvTmp1, dvTmp2, dvTmp3, dvTmp5, dvTmp6, dvTmp7]
  have hpcl300 : ∀ y ∈ pcl, y < 300 := by decide
  have hbcost : 120 + ((66 * w + 210) + (80 + (150 + (150 +
      ((66 * w + 210) + (150 + 1950)))))) ≤ 140 * w + 3100 :=
    tie_lin_le (a := 132) (b := 3020) (by ring) (by decide) (by decide)
  refine tieRuns_le ?_ hbcost; clear hbcost
  refine tieRuns_bind hw (tie_a_add_c hw dvTmp1 dvI 1 (by decide) hki (by omega))
    fun u1 ⟨v1, g1⟩ => ?_
  have j1 := tieKeep_step (tieKeep_refl pcl wk) (by decide) g1
  refine tieRuns_bind hw (tie_a_add_mul_c hw dvTmp1 dvWorkE dvTmp1 2 (by decide) (by decide)
    (by decide) (tieKeep_reg j1 (by decide) (hreg _ _ (by decide) (by decide) (by decide) rIn))
    v1 (by omega)) fun u2 ⟨v2, g2⟩ => ?_
  have v2' : u2 dvTmp1 = inP + 2 * (1 + q) := by rw [v2, h1q]
  have j2 := tieKeep_step j1 (by decide) g2
  refine tieRuns_bind hw (tie_a_ld_v hw dvTmp2 dvTmp1 (by decide) v2' (by omega)
    (tieKeep_mem j2 hpcl300 (by omega) (hmem _ _ (by omega) (by omega) hmi0)))
    fun u3 ⟨v3, g3⟩ => ?_
  have j3 := tieKeep_step j2 (by decide) g3
  refine tieRuns_bind hw (tie_a_ld_c hw dvTmp5 dvTmp1 1 (by decide)
    (tie_fs g3 (by decide) v2') (by omega) (by omega)
    (tieKeep_mem j3 hpcl300 (by omega) (hmem _ _ (by omega) (by omega) hmi1)))
    fun u4 ⟨v4, g4⟩ => ?_
  have j4 := tieKeep_step j3 (by decide) g4
  refine tieRuns_bind hw (tie_a_ld_vv hw dvTmp6 dvAux0 dvI (by decide) (by decide)
    (tieKeep_reg j4 (by decide) (hreg _ _ (by decide) (by decide) (by decide) rBS))
    (tieKeep_reg j4 (by decide) hki) (by omega) (by omega)
    (tieKeep_mem j4 hpcl300 (by omega) (hmem _ _ (by omega) (by omega) (hmB qf))))
    fun u5 ⟨v5, g5⟩ => ?_
  have j5 := tieKeep_step j4 (by decide) g5
  refine tieRuns_bind hw (tie_a_add_mul_c hw dvTmp3 dvWorkB dvTmp2 3 (by decide) (by decide)
    (by decide) (tieKeep_reg j5 (by decide) (hreg _ _ (by decide) (by decide) (by decide) rAT))
    (tie_fs g5 (by decide) (tie_fs g4 (by decide) v3)) (by omega)) fun u6 ⟨v6, g6⟩ => ?_
  have j6 := tieKeep_step j5 (by decide) g6
  refine tieRuns_bind hw (tie_a_ld_c hw dvTmp7 dvTmp3 2 (by decide) v6 (by omega) (by omega)
    (tieKeep_mem j6 hpcl300 (by omega) (hmem _ _ (by omega) (by omega) (hmA qf))))
    fun u7 ⟨v7, g7⟩ => ?_
  have j7 := tieKeep_step j6 (by decide) g7
  refine tieRuns_post (tie_emit_eq hw (libOffB + 2) (dstF qf) (srcF qf) (lenF qf)
    (op0 + 7 * q) args0 (args0 + 4 * q) hLib_w (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
    (tie_fs g7 (by decide) (tie_fs g6 (by decide) (tie_fs g5 (by decide) v4)))
    (tie_fs g7 (by decide) (tie_fs g6 (by decide) v5)) v7
    (tieKeep_reg j7 (by decide) hko) (tieKeep_reg j7 (by decide) hkh))
    fun u8 ⟨eo, eh, esym, g8⟩ => ?_
  have h8_fr : ∀ x, 32 ≤ x → x ∉ tieEmitBodyClobs →
      (x < op0 + 7 * q ∨ op0 + 7 * q + 7 ≤ x) →
      (x < args0 + 4 * q ∨ args0 + 4 * q + 4 ≤ x) → u8 x = wk x := fun x hx hn h1 h2 =>
    (g8 x hx (tie_nmsub (by decide) hn) h1 h2).trans (j7 x hx (tie_nmsub (by decide) hn))
  refine ⟨(h8_fr _ (by decide) (by decide) (Or.inl (by dsimp [dvI]; omega))
      (Or.inl (by dsimp [dvI]; omega))).trans hki,
    (h8_fr _ (by decide) (by decide) (Or.inl (by dsimp [dvIBnd]; omega))
      (Or.inl (by dsimp [dvIBnd]; omega))).trans hkb,
    by omega, by omega, fun i hi => ?_, fun x hx hn h1 h2 => ?_⟩
  · by_cases heq : i.val = q
    · have : i = qf := Fin.ext heq; subst this
      exact symOpMem_mono le_rfl (by omega) esym
    · refine symOpMem_mono le_rfl (by omega) (symOpMem_frame (hprev i (by omega)) ?_ ?_)
      · intro x hx1 hx2
        exact h8_fr x (by omega) (tie_nm300 hbcl300 (by omega)) (Or.inl (by omega))
          (Or.inl (by omega))
      · intro x hx1 hx2
        exact h8_fr x (by omega) (tie_nm300 hbcl300 (by omega)) (Or.inr (by omega))
          (Or.inl (by omega))
  · exact (h8_fr x hx (tie_nmsub (by decide) hn)
      (by dsimp [tieDisjOut] at h1; omega) (by dsimp [tieDisjOut] at h2; omega)).trans
      (hfr x hx hn h1 h2)

private lemma tie_run_emitFalseOps {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (n libOffB numA1 inP blkIn aTblP idxFwdP idxInvP inDispLo inOff0 hp2 op0 args0 : ℕ)
    (aIdxF dstF invF jF boF lenF : Fin (2 ^ n) → ℕ)
    (hLib_w : libOffB + 2 < 2 ^ w) (hlo_lt : inDispLo < 2 ^ n)
    (hi300 : 300 ≤ inP) (hi_le : inP + 2 * (1 + 2 * 2 ^ n) ≤ hp2)
    (hb300 : 300 ≤ blkIn) (hb_le : blkIn + 2 ^ n ≤ hp2)
    (ha300 : 300 ≤ aTblP) (ha_le : aTblP + 3 * numA1 ≤ hp2)
    (hf300 : 300 ≤ idxFwdP) (hf_le : idxFwdP + 2 ^ n ≤ hp2)
    (hv300 : 300 ≤ idxInvP) (hv_le : idxInvP + 2 ^ n ≤ hp2)
    (hhp2 : hp2 ≤ op0) (hop_le : op0 + 7 * 2 ^ n ≤ args0) (hargs_w : args0 + 4 * 2 ^ n < 2 ^ w)
    (hBnd : ∀ i : Fin (2 ^ n), aIdxF i < numA1 ∧ invF i < 2 ^ n ∧ jF i < 2 ^ n ∧
      inOff0 + boF i < 2 ^ w)
    (hmIn : ∀ i : Fin (2 ^ n), wm (inP + 2 * (1 + 2 ^ n + i.val)) = aIdxF i ∧
      wm (inP + 2 * (1 + 2 ^ n + i.val) + 1) = dstF i)
    (hmInv : ∀ i : Fin (2 ^ n), wm (idxInvP + i.val) = invF i)
    (hmFwd : ∀ i : Fin (2 ^ n), wm (idxFwdP + (invF i ^^^ inDispLo)) = jF i)
    (hmB : ∀ i : Fin (2 ^ n), wm (blkIn + jF i) = boF i)
    (hmA : ∀ i : Fin (2 ^ n), wm (aTblP + 3 * aIdxF i + 2) = lenF i)
    (rD : wm dvCurD = 2 ^ n) (rIn : wm dvWorkE = inP) (rBI : wm dvAux1 = blkIn)
    (rAT : wm dvWorkB = aTblP) (rFwd : wm dvStepLibEq = idxFwdP) (rInv : wm dvTermRet = idxInvP)
    (rLo : wm dvAux2 = inDispLo) (rIO : wm dvWorkG = inOff0)
    (rOp : wm dvNewOpPtr = op0) (rHp : wm dvHeap = args0) :
    let d := 2 ^ n
    tieRuns w R A u Dc (tieHEmitFalseOps libOffB) (200 + d * (140 * w + 3900)) wm
      (fun wm' => wm' dvNewOpPtr = op0 + 7 * d ∧ wm' dvHeap = args0 + 4 * d ∧
        (∀ i : Fin d, SymOpMem wm' (op0 + 7 * i.val)
          (eqBlockOp (libOffB + 2) (dstF i) (inOff0 + boF i) (lenF i)) args0 (args0 + 4 * d)) ∧
        ∀ x, 32 ≤ x → x ∉ tieEmitClobs →
          tieDisjOut op0 (7 * d) x → tieDisjOut args0 (4 * d) x → wm' x = wm x) := by
  intro d
  have hd_eq : 2 ^ n = d := rfl
  have hlcl300 : ∀ y ∈ tieEmitClobs, y < 300 := by decide
  have hbcl300 : ∀ y ∈ tieEmitBodyClobs, y < 300 := by decide
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun q wk =>
    wk dvNewOpPtr = op0 + 7 * q ∧ wk dvHeap = args0 + 4 * q ∧
    (∀ i : Fin d, i.val < q → SymOpMem wk (op0 + 7 * i.val)
      (eqBlockOp (libOffB + 2) (dstF i) (inOff0 + boF i) (lenF i)) args0 (args0 + 4 * q)) ∧
    ∀ x, 32 ≤ x → x ∉ tieEmitClobs →
      tieDisjOut op0 (7 * d) x → tieDisjOut args0 (4 * d) x → wk x = wm x
  have hcost : 200 + d * (140 * w + 3700 + 200) = 200 + d * (140 * w + 3900) := by ring
  rw [← hcost]; clear hcost
  dsimp only [tieHEmitFalseOps, mSeqList]
  refine tieRuns_post (tieRuns_for0 hw dvI dvIBnd dvCurD _ (140 * w + 3700) d
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl rD Inv
    (fun q wa wb hf ⟨ho, hh, hops, hk⟩ => by
      have hm : ∀ x, 300 ≤ x → wb x = wa x := fun x hx =>
        hf x (by omega) (by dsimp [dvI]; omega) (by dsimp [dvIBnd]; omega)
      exact ⟨(hf _ (by decide) (by decide) (by decide)).trans ho,
        (hf _ (by decide) (by decide) (by decide)).trans hh,
        fun i hi => symOpMem_frame (hops i hi) (fun x h1 _ => hm x (by omega))
          (fun x h1 _ => hm x (by omega)),
        fun x hx hn h1 h2 => (hf x hx (tie_ne_nm (by decide) hn)
          (tie_ne_nm (by decide) hn)).trans (hk x hx hn h1 h2)⟩)
    ⟨by simpa using rOp, by simpa using rHp, fun _ hi => by omega, fun _ _ _ _ _ => rfl⟩
    (fun q hq wk hki hkb ⟨hko, hkh, hprev, hfr⟩ => ?_)) fun wf ⟨ho, hh, hops, hfr⟩ =>
      ⟨ho, hh, fun i => hops i i.isLt, hfr⟩
  let qf : Fin d := ⟨q, hq⟩
  obtain ⟨haq, hinvq, hjq, hboq⟩ := hBnd qf
  obtain ⟨hmi0, hmi1⟩ := hmIn qf
  have hxor : invF qf ^^^ inDispLo < d := Nat.xor_lt_two_pow hinvq hlo_lt
  have hreg : ∀ s val, 32 ≤ s → s < 300 → s ∉ tieEmitClobs → wm s = val → wk s = val :=
    fun s _ h1 h2 hn hv0 => (hfr s h1 hn (Or.inl (by omega)) (Or.inl (by omega))).trans hv0
  have hmem : ∀ x val, 300 ≤ x → x < hp2 → wm x = val → wk x = val := fun x _ h1 h2 hv0 =>
    (hfr x (by omega) (tie_nm300 hlcl300 h1) (Or.inl (by omega)) (Or.inl (by omega))).trans hv0
  let pcl := [dvTmp1, dvTmp2, dvTmp3, dvTmp5, dvTmp6, dvTmp7]
  have hpcl300 : ∀ y ∈ pcl, y < 300 := by decide
  have hbcost : 120 + (120 + ((66 * w + 210) + (80 + (150 + (150 + (120 +
      (150 + (150 + (120 + ((66 * w + 210) + (150 + 1950))))))))))) ≤ 140 * w + 3700 :=
    tie_lin_le (a := 132) (b := 3680) (by ring) (by decide) (by decide)
  refine tieRuns_le ?_ hbcost; clear hbcost
  refine tieRuns_bind hw (tie_a_add_v hw dvTmp1 dvCurD dvI (by decide) (by decide)
    (hreg _ _ (by decide) (by decide) (by decide) rD) hki (by omega)) fun u1 ⟨v1, g1⟩ => ?_
  have j1 := tieKeep_step (tieKeep_refl pcl wk) (by decide) g1
  refine tieRuns_bind hw (tie_a_add_c hw dvTmp1 dvTmp1 1 (by decide) v1 (by omega))
    fun u2 ⟨v2, g2⟩ => ?_
  have v2' : u2 dvTmp1 = 1 + d + q := by omega
  have j2 := tieKeep_step j1 (by decide) g2
  refine tieRuns_bind hw (tie_a_add_mul_c hw dvTmp1 dvWorkE dvTmp1 2 (by decide) (by decide)
    (by decide) (tieKeep_reg j2 (by decide) (hreg _ _ (by decide) (by decide) (by decide) rIn))
    v2' (by omega)) fun u3 ⟨v3, g3⟩ => ?_
  have j3 := tieKeep_step j2 (by decide) g3
  refine tieRuns_bind hw (tie_a_ld_v hw dvTmp2 dvTmp1 (by decide) v3 (by omega)
    (tieKeep_mem j3 hpcl300 (by omega) (hmem _ _ (by omega) (by omega) hmi0)))
    fun u4 ⟨v4, g4⟩ => ?_
  have j4 := tieKeep_step j3 (by decide) g4
  refine tieRuns_bind hw (tie_a_ld_c hw dvTmp5 dvTmp1 1 (by decide)
    (tie_fs g4 (by decide) v3) (by omega) (by omega)
    (tieKeep_mem j4 hpcl300 (by omega) (hmem _ _ (by omega) (by omega) hmi1)))
    fun u5 ⟨v5, g5⟩ => ?_
  have j5 := tieKeep_step j4 (by decide) g5
  refine tieRuns_bind hw (tie_a_ld_vv hw dvTmp3 dvTermRet dvI (by decide) (by decide)
    (tieKeep_reg j5 (by decide) (hreg _ _ (by decide) (by decide) (by decide) rInv))
    (tieKeep_reg j5 (by decide) hki) (by omega) (by omega)
    (tieKeep_mem j5 hpcl300 (by omega) (hmem _ _ (by omega) (by omega) (hmInv qf))))
    fun u6 ⟨v6, g6⟩ => ?_
  have j6 := tieKeep_step j5 (by decide) g6
  refine tieRuns_bind hw (tie_a_xor_v hw dvTmp3 dvTmp3 dvAux2 (by decide) (by decide)
    v6 (tieKeep_reg j6 (by decide) (hreg _ _ (by decide) (by decide) (by decide) rLo)))
    fun u7 ⟨v7, g7⟩ => ?_
  have j7 := tieKeep_step j6 (by decide) g7
  refine tieRuns_bind hw (tie_a_ld_vv hw dvTmp3 dvStepLibEq dvTmp3 (by decide) (by decide)
    (tieKeep_reg j7 (by decide) (hreg _ _ (by decide) (by decide) (by decide) rFwd))
    v7 (by omega) (by omega)
    (tieKeep_mem j7 hpcl300 (by omega) (hmem _ _ (by omega) (by omega) (hmFwd qf))))
    fun u8 ⟨v8, g8⟩ => ?_
  have j8 := tieKeep_step j7 (by decide) g8
  refine tieRuns_bind hw (tie_a_ld_vv hw dvTmp6 dvAux1 dvTmp3 (by decide) (by decide)
    (tieKeep_reg j8 (by decide) (hreg _ _ (by decide) (by decide) (by decide) rBI))
    v8 (by omega) (by omega)
    (tieKeep_mem j8 hpcl300 (by omega) (hmem _ _ (by omega) (by omega) (hmB qf))))
    fun u9 ⟨v9, g9⟩ => ?_
  have j9 := tieKeep_step j8 (by decide) g9
  refine tieRuns_bind hw (tie_a_add_v hw dvTmp6 dvWorkG dvTmp6 (by decide) (by decide)
    (tieKeep_reg j9 (by decide) (hreg _ _ (by decide) (by decide) (by decide) rIO))
    v9 hboq) fun u10 ⟨v10, g10⟩ => ?_
  have j10 := tieKeep_step j9 (by decide) g10
  have h10_2 : u10 dvTmp2 = aIdxF qf := tie_fs g10 (by decide) (tie_fs g9 (by decide)
    (tie_fs g8 (by decide) (tie_fs g7 (by decide) (tie_fs g6 (by decide)
      (tie_fs g5 (by decide) v4)))))
  refine tieRuns_bind hw (tie_a_add_mul_c hw dvTmp3 dvWorkB dvTmp2 3 (by decide) (by decide)
    (by decide) (tieKeep_reg j10 (by decide) (hreg _ _ (by decide) (by decide) (by decide) rAT))
    h10_2 (by omega)) fun u11 ⟨v11, g11⟩ => ?_
  have j11 := tieKeep_step j10 (by decide) g11
  refine tieRuns_bind hw (tie_a_ld_c hw dvTmp7 dvTmp3 2 (by decide) v11 (by omega) (by omega)
    (tieKeep_mem j11 hpcl300 (by omega) (hmem _ _ (by omega) (by omega) (hmA qf))))
    fun u12 ⟨v12, g12⟩ => ?_
  have j12 := tieKeep_step j11 (by decide) g12
  have h12_5 : u12 dvTmp5 = dstF qf := tie_fs g12 (by decide) (tie_fs g11 (by decide)
    (tie_fs g10 (by decide) (tie_fs g9 (by decide) (tie_fs g8 (by decide)
      (tie_fs g7 (by decide) (tie_fs g6 (by decide) v5))))))
  refine tieRuns_post (tie_emit_eq hw (libOffB + 2) (dstF qf) (inOff0 + boF qf) (lenF qf)
    (op0 + 7 * q) args0 (args0 + 4 * q) hLib_w (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) h12_5 (tie_fs g12 (by decide) (tie_fs g11 (by decide) v10)) v12
    (tieKeep_reg j12 (by decide) hko) (tieKeep_reg j12 (by decide) hkh))
    fun u13 ⟨eo, eh, esym, g13⟩ => ?_
  have h13_fr : ∀ x, 32 ≤ x → x ∉ tieEmitBodyClobs →
      (x < op0 + 7 * q ∨ op0 + 7 * q + 7 ≤ x) →
      (x < args0 + 4 * q ∨ args0 + 4 * q + 4 ≤ x) → u13 x = wk x := fun x hx hn h1 h2 =>
    (g13 x hx (tie_nmsub (by decide) hn) h1 h2).trans (j12 x hx (tie_nmsub (by decide) hn))
  refine ⟨(h13_fr _ (by decide) (by decide) (Or.inl (by dsimp [dvI]; omega))
      (Or.inl (by dsimp [dvI]; omega))).trans hki,
    (h13_fr _ (by decide) (by decide) (Or.inl (by dsimp [dvIBnd]; omega))
      (Or.inl (by dsimp [dvIBnd]; omega))).trans hkb,
    by omega, by omega, fun i hi => ?_, fun x hx hn h1 h2 => ?_⟩
  · by_cases heq : i.val = q
    · have : i = qf := Fin.ext heq; subst this
      exact symOpMem_mono le_rfl (by omega) esym
    · refine symOpMem_mono le_rfl (by omega) (symOpMem_frame (hprev i (by omega)) ?_ ?_)
      · intro x hx1 hx2
        exact h13_fr x (by omega) (tie_nm300 hbcl300 (by omega)) (Or.inl (by omega))
          (Or.inl (by omega))
      · intro x hx1 hx2
        exact h13_fr x (by omega) (tie_nm300 hbcl300 (by omega)) (Or.inr (by omega))
          (Or.inl (by omega))
  · exact (h13_fr x hx (tie_nmsub (by decide) hn)
      (by dsimp [tieDisjOut] at h1; omega) (by dsimp [tieDisjOut] at h2; omega)).trans
      (hfr x hx hn h1 h2)

private lemma tie_run_emitCopies {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (d numA1 pIdx outP aTblP descP cpP nBits extW oldV opsP : ℕ)
    (aIdxF dstF lenF : Fin (2 * d) → ℕ)
    (ho300 : 300 ≤ outP) (ho_le : outP + 2 * (1 + 2 * d) ≤ descP)
    (ha300 : 300 ≤ aTblP) (ha_le : aTblP + 3 * numA1 ≤ descP)
    (hd_le : descP + 7 * pIdx + 7 ≤ cpP) (hcp_w : cpP + 6 * d + 3 < 2 ^ w)
    (hBnd : ∀ k : Fin (2 * d), aIdxF k < numA1 ∧ extW ≤ dstF k ∧ dstF k < 2 ^ w)
    (hmOut : ∀ k : Fin (2 * d), wm (outP + 2 * (1 + k.val)) = aIdxF k ∧
      wm (outP + 2 * (1 + k.val) + 1) = dstF k)
    (hmA : ∀ k : Fin (2 * d), wm (aTblP + 3 * aIdxF k + 2) = lenF k)
    (rHp : wm dvHeap = cpP) (r2D : wm dvRoundK = 2 * d) (rOut : wm dvWorkD = outP)
    (rEW : wm dvWorkH = extW) (rAT : wm dvWorkB = aTblP) (rOV : wm dvAux3 = oldV)
    (rDP : wm dvDescPtr = descP) (rV : wm dvV = pIdx) (rNB : wm dvWorkC = nBits)
    (rOD : wm dvOpsDst = opsP) :
    let chP := cpP + 6 * d
    let dr := descP + 7 * pIdx
    tieRuns w R A u Dc tieHEmitCopies (140 * w + 2100 + d * (400 * w + 3700)) wm
      (fun wm' => wm' dvHeap = cpP + 6 * d + 3 ∧
        (∀ k : Fin (2 * d), wm' (cpP + 3 * k.val) = dstF k - extW ∧
          wm' (cpP + 3 * k.val + 1) = dstF k ∧ wm' (cpP + 3 * k.val + 2) = lenF k) ∧
        wm' chP = oldV ∧ wm' (chP + 1) = cpP ∧ wm' (chP + 2) = 2 * d ∧
        wm' dr = nBits ∧ wm' (dr + 1) = 0 ∧ wm' (dr + 2) = 0 ∧ wm' (dr + 3) = opsP ∧
        wm' (dr + 4) = 2 * d ∧ wm' (dr + 5) = 1 ∧ wm' (dr + 6) = chP ∧
        ∀ x, 32 ≤ x → x ∉ tieCopClobs →
          tieDisjOut dr 7 x → tieDisjOut cpP (6 * d + 3) x → wm' x = wm x) := by
  intro chP dr
  have hd300 : 300 ≤ descP := le_trans (tie_300_add ho300 _) ho_le
  have hdr300 : 300 ≤ dr := tie_300_add hd300 _
  have hcp300 : 300 ≤ cpP := le_trans (tie_300_add hdr300 7) hd_le
  have hch300 : 300 ≤ chP := tie_300_add hcp300 _
  have hd_cp : descP ≤ cpP :=
    le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ 7)) hd_le
  have hcp_lt : cpP < 2 ^ w :=
    lt_of_le_of_lt (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ 3)) hcp_w
  have hd_w : descP < 2 ^ w := lt_of_le_of_lt hd_cp hcp_lt
  have h3_2d : cpP + 3 * (2 * d) = chP := by dsimp only [chP]; ring
  have hch_w : chP < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ 3) hcp_w
  let pcl := [dvCopPtr, dvChArrPtr, dvHeap]
  let lcl := dvI :: dvIBnd :: tieCopBodyClobs
  have hpcl300 : ∀ y ∈ pcl, y < 300 := by decide
  have hlcl300 : ∀ y ∈ lcl, y < 300 := by decide
  have hbcl300 : ∀ y ∈ tieCopBodyClobs, y < 300 := by decide
  have hcost : 50 + ((66 * w + 210) + (120 + ((200 + 2 * d * (200 * w + 1650 + 200)) +
      (360 + ((66 * w + 210) + 950))))) ≤ 140 * w + 2100 + d * (400 * w + 3700) :=
    le_trans (le_of_eq (by ring : _ = 132 * w + 2100 + d * (400 * w + 3700)))
      (Nat.add_le_add_right (tie_lin_le rfl (by decide) le_rfl) _)
  refine tieRuns_le ?_ hcost; clear hcost
  dsimp only [tieHEmitCopies, mSeqList]
  refine tieRuns_bind hw (tie_a_v hw dvCopPtr dvHeap (by decide) rHp) fun w1 ⟨v1, f1⟩ => ?_
  have k1 := tieKeep_step (tieKeep_refl pcl wm) (by decide) f1
  refine tieRuns_bind hw (tie_a_add_mul_c hw dvChArrPtr dvCopPtr dvRoundK 3 (by decide) (by decide)
    (by decide) v1 (tieKeep_reg k1 (by decide) r2D) (h3_2d.symm ▸ hch_w)) fun w2 ⟨v2, f2⟩ => ?_
  have v2' : w2 dvChArrPtr = chP := v2.trans h3_2d
  have k2 := tieKeep_step k1 (by decide) f2
  refine tieRuns_bind hw (tie_a_add_c hw dvHeap dvChArrPtr 3 (by decide) v2' hcp_w)
    fun w3 ⟨v3, f3⟩ => ?_
  have k3 := tieKeep_step k2 (by decide) f3
  have h3_cp : w3 dvCopPtr = cpP := tie_fs f3 (by decide) (tie_fs f2 (by decide) v1)
  have h3_ch : w3 dvChArrPtr = chP := tie_fs f3 (by decide) v2'
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun q wk =>
    (∀ k : Fin (2 * d), k.val < q → wk (cpP + 3 * k.val) = dstF k - extW ∧
      wk (cpP + 3 * k.val + 1) = dstF k ∧ wk (cpP + 3 * k.val + 2) = lenF k) ∧
    ∀ x, 32 ≤ x → x ∉ lcl → tieDisjOut cpP (6 * d) x → wk x = w3 x
  refine tieRuns_bind hw (tieRuns_for0 hw dvI dvIBnd dvRoundK _ (200 * w + 1650) (2 * d)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    (tieKeep_reg k3 (by decide) r2D) Inv
    (fun q wa wb hf ⟨hp, hk⟩ => ⟨fun k hkq => by
        have hm : ∀ x, 300 ≤ x → wb x = wa x := fun x hx =>
          hf x (tie_32 hx) (tie_ne_reg (by decide) hx) (tie_ne_reg (by decide) hx)
        obtain ⟨a, b, c⟩ := hp k hkq
        have hc := tie_300_add hcp300 (3 * k.val)
        exact ⟨(hm _ hc).trans a, (hm _ (tie_300_add hc 1)).trans b,
          (hm _ (tie_300_add hc 2)).trans c⟩,
      fun x hx hn ho => (hf x hx (tie_ne_nm (by decide) hn)
        (tie_ne_nm (by decide) hn)).trans (hk x hx hn ho)⟩)
    ⟨fun _ hk => absurd hk (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
    (fun q hq wk hki hkb ⟨hprev, hfr⟩ => ?_)) fun w4 ⟨hcp_ok, f4⟩ => ?_
  · let qf : Fin (2 * d) := ⟨q, hq⟩
    obtain ⟨haq, hewq, hdwq⟩ := hBnd qf
    obtain ⟨hmo0, hmo1⟩ := hmOut qf
    have hreg : ∀ s val, 32 ≤ s ∧ s < 300 ∧ s ∉ lcl → w3 s = val → wk s = val :=
      fun s _ ⟨h1, h2, hn⟩ hv0 => (hfr s h1 hn (Or.inl (tie_reg_lt h2 hcp300))).trans hv0
    have h0k : ∀ s val, 32 ≤ s ∧ s < 300 ∧ s ∉ tieCopClobs → wm s = val → wk s = val :=
      fun s _ ⟨h1, h2, hn⟩ hv0 => hreg s _ ⟨h1, h2, tie_nmsub (by decide) hn⟩
        (tieKeep_reg k3 ⟨h1, tie_nmsub (by decide) hn⟩ hv0)
    have hmem : ∀ x val, 300 ≤ x → x < descP → wm x = val → wk x = val := fun x _ h1 h2 hv0 =>
      (hfr x (tie_32 h1) (tie_nm300 hlcl300 h1) (Or.inl (lt_of_lt_of_le h2 hd_cp))).trans
        (tieKeep_mem k3 hpcl300 h1 hv0)
    have hoq300 : 300 ≤ outP + 2 * (1 + q) := tie_300_add ho300 _
    have hoq1_d : outP + 2 * (1 + q) + 1 < descP :=
      tie_str_lt (tie_slot_2 hq) (by decide) ho_le
    have hoq0_d : outP + 2 * (1 + q) < descP := lt_trans (Nat.lt_succ_self _) hoq1_d
    have haq300 : 300 ≤ aTblP + 3 * aIdxF qf := tie_300_add ha300 _
    have haq2_d : aTblP + 3 * aIdxF qf + 2 < descP := tie_str_lt haq (by decide) ha_le
    have hcq300 : 300 ≤ cpP + 3 * q := tie_300_add hcp300 _
    have hcq_le : cpP + 3 * q + 3 ≤ cpP + 6 * d := tie_str_le hq (le_of_eq h3_2d)
    have hcq2_w : cpP + 3 * q + 2 < 2 ^ w :=
      lt_trans (lt_of_lt_of_le (Nat.lt_succ_self _) hcq_le) hch_w
    have hbcost : 120 + ((66 * w + 210) + (80 + (150 + (120 +
        ((66 * w + 210) + (150 + ((66 * w + 210) + 360))))))) ≤ 200 * w + 1650 :=
      tie_lin_le (a := 198) (b := 1610) (by ring) (by decide) (by decide)
    refine tieRuns_le ?_ hbcost; clear hbcost
    refine tieRuns_bind hw (tie_a_add_c hw dvTmp1 dvI 1 (by decide) hki (by omega))
      fun u1 ⟨t1, g1⟩ => ?_
    have j1 := tieKeep_step (tieKeep_refl tieCopBodyClobs wk) (by decide) g1
    refine tieRuns_bind hw (tie_a_add_mul_c hw dvTmp1 dvWorkD dvTmp1 2 (by decide) (by decide)
      (by decide) (tieKeep_reg j1 (by decide) (h0k _ _ (by decide) rOut)) t1
      (by rw [Nat.add_comm q 1]; exact lt_trans hoq0_d hd_w)) fun u2 ⟨t2, g2⟩ => ?_
    have t2' : u2 dvTmp1 = outP + 2 * (1 + q) := by rw [t2, Nat.add_comm q 1]
    have j2 := tieKeep_step j1 (by decide) g2
    refine tieRuns_bind hw (tie_a_ld_v hw dvTmp2 dvTmp1 (by decide) t2' (tie_32 hoq300)
      (tieKeep_mem j2 hbcl300 hoq300 (hmem _ _ hoq300 hoq0_d hmo0))) fun u3 ⟨t3, g3⟩ => ?_
    have j3 := tieKeep_step j2 (by decide) g3
    refine tieRuns_bind hw (tie_a_ld_c hw dvTmp3 dvTmp1 1 (by decide)
      (tie_fs g3 (by decide) t2') (tie_32 hoq300) (lt_trans hoq1_d hd_w)
      (tieKeep_mem j3 hbcl300 (tie_300_add hoq300 1)
        (hmem _ _ (tie_300_add hoq300 1) hoq1_d hmo1))) fun u4 ⟨t4, g4⟩ => ?_
    have j4 := tieKeep_step j3 (by decide) g4
    refine tieRuns_bind hw (tie_a_sub_v hw dvTmp4 dvTmp3 dvWorkH (by decide) (by decide)
      t4 (tieKeep_reg j4 (by decide) (h0k _ _ (by decide) rEW)) hewq hdwq) fun u5 ⟨t5, g5⟩ => ?_
    have j5 := tieKeep_step j4 (by decide) g5
    refine tieRuns_bind hw (tie_a_add_mul_c hw dvTmp5 dvWorkB dvTmp2 3 (by decide) (by decide)
      (by decide) (tieKeep_reg j5 (by decide) (h0k _ _ (by decide) rAT))
      (tie_fs g5 (by decide) (tie_fs g4 (by decide) t3))
      (lt_trans (lt_of_le_of_lt (Nat.le_add_right _ 2) haq2_d) hd_w)) fun u6 ⟨t6, g6⟩ => ?_
    have j6 := tieKeep_step j5 (by decide) g6
    refine tieRuns_bind hw (tie_a_ld_c hw dvTmp6 dvTmp5 2 (by decide) t6 (tie_32 haq300)
      (lt_trans haq2_d hd_w) (tieKeep_mem j6 hbcl300 (tie_300_add haq300 2)
        (hmem _ _ (tie_300_add haq300 2) haq2_d (hmA qf)))) fun u7 ⟨t7, g7⟩ => ?_
    have j7 := tieKeep_step j6 (by decide) g7
    refine tieRuns_bind hw (tie_a_add_mul_c hw dvTmp7 dvCopPtr dvI 3 (by decide) (by decide)
      (by decide) (tieKeep_reg j7 (by decide) (hreg _ _ (by decide) h3_cp))
      (tieKeep_reg j7 (by decide) hki)
      (lt_of_le_of_lt (Nat.le_add_right _ 2) hcq2_w)) fun u8 ⟨t8, g8⟩ => ?_
    have j8 := tieKeep_step j7 (by decide) g8
    refine tieRuns_post (tie_s3 hw dvTmp7 dvTmp4 dvTmp3 dvTmp6
      (by decide) (by decide) (by decide) (by decide) t8
      (tie_fs g8 (by decide) (tie_fs g7 (by decide) (tie_fs g6 (by decide) t5)))
      (tie_fs g8 (by decide) (tie_fs g7 (by decide) (tie_fs g6 (by decide)
        (tie_fs g5 (by decide) t4))))
      (tie_fs g8 (by decide) t7) hcq300 hcq2_w) fun u9 ⟨s0, s1, s2, g9⟩ => ?_
    have h9_fr : ∀ x, 32 ≤ x → x ∉ tieCopBodyClobs →
        (x < cpP + 3 * q ∨ cpP + 3 * q + 3 ≤ x) → u9 x = wk x :=
      fun x hx hn ho => (g9 x hx ho).trans (j8 x hx hn)
    refine ⟨(h9_fr _ (by decide) (by decide) (Or.inl (tie_reg_lt (by decide) hcq300))).trans hki,
      (h9_fr _ (by decide) (by decide) (Or.inl (tie_reg_lt (by decide) hcq300))).trans hkb,
      fun k hkq => ?_, fun x hx hn ho => ?_⟩
    · by_cases heq : k.val = q
      · have : k = qf := Fin.ext heq; subst this; exact ⟨s0, s1, s2⟩
      · have hlt : k.val < q := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hkq) heq
        obtain ⟨p0, p1, p2⟩ := hprev k hlt
        have hm : ∀ t, t < 3 → u9 (cpP + 3 * k.val + t) = wk (cpP + 3 * k.val + t) :=
          fun t ht =>
            have hx := tie_300_add (tie_300_add hcp300 (3 * k.val)) t
            h9_fr _ (tie_32 hx) (tie_nm300 hbcl300 hx) (Or.inl (tie_str_lt hlt ht le_rfl))
        exact ⟨(hm 0 (by decide)).trans p0, (hm 1 (by decide)).trans p1,
          (hm 2 (by decide)).trans p2⟩
    · exact (h9_fr x hx (tie_nmsub (by decide) hn)
        (tie_out_sub (Nat.le_add_right _ _) hcq_le ho)).trans (hfr x hx hn ho)
  · have r4 : ∀ s val, 32 ≤ s ∧ s < 300 ∧ s ∉ lcl → w3 s = val → w4 s = val :=
      fun s _ ⟨h1, h2, hn⟩ hv0 => (f4 s h1 hn (Or.inl (tie_reg_lt h2 hcp300))).trans hv0
    have r04 : ∀ s val, 32 ≤ s ∧ s < 300 ∧ s ∉ tieCopClobs → wm s = val → w4 s = val :=
      fun s _ ⟨h1, h2, hn⟩ hv0 => r4 s _ ⟨h1, h2, tie_nmsub (by decide) hn⟩
        (tieKeep_reg k3 ⟨h1, tie_nmsub (by decide) hn⟩ hv0)
    have h4_ch := r4 _ _ (by decide) h3_ch
    have h4_2d := r04 _ _ (by decide) r2D
    refine tieRuns_bind hw (tie_s3 hw dvChArrPtr dvAux3 dvCopPtr dvRoundK
      (by decide) (by decide) (by decide) (by decide) h4_ch
      (r04 _ _ (by decide) rOV) (r4 _ _ (by decide) h3_cp) h4_2d hch300
      (lt_trans (Nat.lt_succ_self _) hcp_w)) fun w5 ⟨c0, c1, c2, f5⟩ => ?_
    have hdr6_w : dr + 6 < 2 ^ w :=
      lt_trans (lt_of_lt_of_le (Nat.lt_succ_self _) hd_le) hcp_lt
    refine tieRuns_bind hw (tie_a_add_mul_c hw dvTmp1 dvDescPtr dvV 7 (by decide) (by decide)
      (by decide) (tie_frg f5 (by decide) hch300 (r04 _ _ (by decide) rDP))
      (tie_frg f5 (by decide) hch300 (r04 _ _ (by decide) rV))
      (lt_of_le_of_lt (Nat.le_add_right _ 6) hdr6_w)) fun w6 ⟨v6, f6⟩ => ?_
    have r6 : ∀ s val, 32 ≤ s ∧ s < 300 ∧ s ≠ dvTmp1 → w4 s = val → w6 s = val :=
      fun s _ ⟨h1, h2, hn⟩ hv0 =>
        (f6 s h1 hn).trans ((f5 s h1 (Or.inl (tie_reg_lt h2 hch300))).trans hv0)
    refine tieRuns_post (tie_w7_desc hw v6
      (r6 _ _ (by decide) (r04 _ _ (by decide) rNB))
      (r6 _ _ (by decide) (r04 _ _ (by decide) rOD))
      (r6 _ _ (by decide) h4_2d) (r6 _ _ (by decide) h4_ch) hdr300 hdr6_w)
      fun w7 ⟨d0, d1, d2, d3, d4, d5, d6, f7⟩ => ?_
    have m57 : ∀ x, cpP ≤ x → w7 x = w5 x := fun x hx =>
      have hx3 := le_trans hcp300 hx
      (f7 x (tie_32 hx3) (tie_ne_reg (by decide) hx3) (Or.inr (le_trans hd_le hx))).trans
        (f6 x (tie_32 hx3) (tie_ne_reg (by decide) hx3))
    have m47 : ∀ x, cpP ≤ x → x < chP → w7 x = w4 x := fun x h1 h2 =>
      (m57 x h1).trans (f5 x (tie_32 (le_trans hcp300 h1)) (Or.inl h2))
    refine ⟨(f7 _ (by decide) (by decide) (Or.inl (tie_reg_lt (by decide) hdr300))).trans
        (r6 _ _ (by decide) (r4 _ _ (by decide) v3)),
      fun k => by
        obtain ⟨p0, p1, p2⟩ := hcp_ok k k.isLt
        have hm : ∀ t, t < 3 → w7 (cpP + 3 * k.val + t) = w4 (cpP + 3 * k.val + t) :=
          fun t ht => m47 _ (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
            (tie_str_lt k.isLt ht (le_of_eq h3_2d))
        exact ⟨(hm 0 (by decide)).trans p0, (hm 1 (by decide)).trans p1,
          (hm 2 (by decide)).trans p2⟩,
      (m57 _ (Nat.le_add_right _ _)).trans c0,
      (m57 _ (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ 1))).trans c1,
      (m57 _ (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ 2))).trans c2,
      d0, d1, d2, d3, d4, d5, d6, fun x hx hn hdr hcp => ?_⟩
    exact (f7 x hx (tie_ne_nm (by decide) hn) hdr).trans
      ((f6 x hx (tie_ne_nm (by decide) hn)).trans
        ((f5 x hx (tie_out_sub (Nat.le_add_right _ _) (le_of_eq (Nat.add_assoc _ _ _)) hcp)).trans
          ((f4 x hx (tie_nmsub (by decide) hn)
            (tie_out_sub le_rfl (Nat.add_le_add_left (Nat.le_add_right _ 3) _) hcp)).trans
            (k3 x hx (tie_nmsub (by decide) hn)))))

private def tieDescRowOK (cf : CanonCfg) (Rd : RestorationData) (b : Rd.G.Arc → ℕ)
    (eX : Fin cf.nX ≃ Rd.G.X) {lib : List TermCircuit} (libOffB : ℕ)
    (hLibOK : LibTrieOK lib [])
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib[libOffB + i]? = some (compileLib basicLib)[i])
    (oldCV : Fin (cf.nX * 2 ^ cf.G.L) ≃ (laneShape Rd.G b).Pos)
    (descP lo hi : ℕ) (wm : ℕ → ℕ) (k : Fin (cf.nX * Rd.G.d * 2 ^ Rd.L')) : Prop :=
  let St := canonTieFlatStep Rd b lib 2 libOffB hLibOK hLibB
  let S1 := canonTieSlots Rd b
  let p := restNPosEquiv Rd eX k
  let dr := descP + 7 * k.val
  let pK := St.pK p
  let ch := St.children p
  wm dr = S1.nBits p ∧
  wm (dr + 1) = St.τ p ∧
  wm (dr + 2) = pK.numHid ∧
  (0 < pK.ops.length →
    lo ≤ wm (dr + 3) ∧ wm (dr + 3) + 7 * pK.ops.length ≤ hi ∧
    SymOpsMem wm (wm (dr + 3)) lo hi pK.ops) ∧
  wm (dr + 4) = pK.ops.length ∧
  wm (dr + 5) = ch.length ∧
  (0 < ch.length →
    lo ≤ wm (dr + 6) ∧ wm (dr + 6) + 3 * ch.length ≤ hi ∧
    ∀ i : Fin ch.length,
      let c := wm (dr + 6) + 3 * i.val
      let cp := St.copies p i
      wm c = (oldCV.symm (ch[i.val]'i.isLt).1).val ∧
      (0 < cp.length → lo ≤ wm (c + 1) ∧ wm (c + 1) + 3 * cp.length ≤ hi ∧
        ∀ j : Fin cp.length,
          let r := cp[j.val]'j.isLt
          let rp := wm (c + 1) + 3 * j.val
          wm rp = r.1 ∧ wm (rp + 1) = r.2.1 ∧ wm (rp + 2) = r.2.2) ∧
      wm (c + 2) = cp.length)

private lemma tieDescRowOK_frame {cf : CanonCfg} {Rd : RestorationData} {b : Rd.G.Arc → ℕ}
    {eX : Fin cf.nX ≃ Rd.G.X} {lib : List TermCircuit} {libOffB : ℕ}
    {hLibOK : LibTrieOK lib []}
    {hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib[libOffB + i]? = some (compileLib basicLib)[i]}
    {oldCV : Fin (cf.nX * 2 ^ cf.G.L) ≃ (laneShape Rd.G b).Pos}
    {descP lo1 hi1 lo2 hi2 : ℕ} {w0 w1 : ℕ → ℕ} {k : Fin (cf.nX * Rd.G.d * 2 ^ Rd.L')}
    (h : tieDescRowOK cf Rd b eX libOffB hLibOK hLibB oldCV descP lo1 hi1 w0 k)
    (hlo : lo2 ≤ lo1) (hhi : hi1 ≤ hi2)
    (hRow : ∀ t, t < 7 → w1 (descP + 7 * k.val + t) = w0 (descP + 7 * k.val + t))
    (hHp : ∀ x, lo1 ≤ x → x < hi1 → w1 x = w0 x) :
    tieDescRowOK cf Rd b eX libOffB hLibOK hLibB oldCV descP lo2 hi2 w1 k := by
  rcases h with ⟨d0, d1, d2, d3, d4, d5, d6⟩
  refine ⟨(hRow 0 (by decide)).trans d0, (hRow 1 (by decide)).trans d1,
    (hRow 2 (by decide)).trans d2, fun hp => ?_, (hRow 4 (by decide)).trans d4,
    (hRow 5 (by decide)).trans d5, fun hc => ?_⟩
  · obtain ⟨a, b', c⟩ := d3 hp
    rw [hRow 3 (by decide)]
    exact ⟨le_trans hlo a, le_trans b' hhi, symOpsMem_mono hlo hhi
      (symOpsMem_frame c (fun x h1 h2 => hHp x (by omega) (by omega)) hHp)⟩
  · obtain ⟨a, b', ci⟩ := d6 hc
    rw [hRow 6 (by decide)]
    refine ⟨le_trans hlo a, le_trans b' hhi, fun i => ?_⟩
    obtain ⟨c0, c1, c2⟩ := ci i
    have hi' := i.isLt
    have hce : ∀ t, t < 3 → w1 (w0 (descP + 7 * k.val + 6) + 3 * i.val + t) =
        w0 (w0 (descP + 7 * k.val + 6) + 3 * i.val + t) :=
      fun t ht => hHp _ (by omega) (by omega)
    refine ⟨(hce 0 (by decide)).trans c0, fun hcp => ?_, (hce 2 (by decide)).trans c2⟩
    obtain ⟨p0, p1, p2⟩ := c1 hcp
    rw [hce 1 (by decide)]
    refine ⟨le_trans hlo p0, le_trans p1 hhi, fun j => ?_⟩
    obtain ⟨j0, j1, j2⟩ := p2 j
    have hj' := j.isLt
    have hpe : ∀ t, t < 3 →
        w1 (w0 (w0 (descP + 7 * k.val + 6) + 3 * i.val + 1) + 3 * j.val + t) =
        w0 (w0 (w0 (descP + 7 * k.val + 6) + 3 * i.val + 1) + 3 * j.val + t) :=
      fun t ht => hHp _ (by omega) (by omega)
    exact ⟨(hpe 0 (by decide)).trans j0, (hpe 1 (by decide)).trans j1,
      (hpe 2 (by decide)).trans j2⟩

private lemma tie_run_descBody {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (EB : ExplicitLaneSymBlockParams) (cf : CanonCfg) (L' : ℕ)
    (hd : cf.G.d = 2 ^ EB.kD) (hL : cf.G.L = EB.kD + L') (b : cf.G.Arc → ℕ)
    {lib : List TermCircuit} (libOffB : ℕ) (hLibOK : LibTrieOK lib [])
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib[libOffB + i]? = some (compileLib basicLib)[i])
    (hpLo hp0 eqPtr hp2 opsP vTblP aTblP : ℕ) (ly : TieLayout)
    (hly0 : ly.hp0 = hp0) (hlyd : ly.d = 2 ^ EB.kD) (hlynp : ly.numPos = cf.nX * 2 ^ cf.G.L)
    (hnw : EB.kD < w) (hLib_w : libOffB + 2 < 2 ^ w)
    (h300 : 300 ≤ hpLo) (hLo0 : hpLo ≤ hp0)
    (hEq300 : 300 ≤ eqPtr) (hEqEnd : eqPtr + canonEquivSize EB.kD EB.s₀ ≤ hp0)
    (hHp12 : ly.hp1 ≤ hp2)
    (hFG : FGMem wm ly.hp1
      (canonTieSlots (restData EB.kD L' (le_trans (two_le_degExp EB.s₀) EB.hkD)
        EB.Dg cf.G ⟨hd, hL⟩) b)
      (restNPosEquiv (restData EB.kD L' (le_trans (two_le_degExp EB.s₀) EB.hkD)
        EB.Dg cf.G ⟨hd, hL⟩) cf.eX)
      (restTArcEquiv (restData EB.kD L' (le_trans (two_le_degExp EB.s₀) EB.hkD)
        EB.Dg cf.G ⟨hd, hL⟩) cf.eX) hpLo hp2)
    (hvT : wm (ly.hp1 + 2) = vTblP) (haT : wm (ly.hp1 + 3) = aTblP)
    (hEq : CanonEquivMemOK EB eqPtr wm)
    (hRows : ∀ q : Fin (cf.nX * cf.G.d * 2 ^ L'),
      TieP1RowOK cf (restData EB.kD L' (le_trans (two_le_degExp EB.s₀) EB.hkD)
        EB.Dg cf.G ⟨hd, hL⟩) b cf.eX ly wm q)
    (k : Fin (cf.nX * cf.G.d * 2 ^ L'))
    (hBits_w : (canonTieSlots (restData EB.kD L' (le_trans (two_le_degExp EB.s₀) EB.hkD)
      EB.Dg cf.G ⟨hd, hL⟩) b).nBits
      (restNPosEquiv (restData EB.kD L' (le_trans (two_le_degExp EB.s₀) EB.hkD)
        EB.Dg cf.G ⟨hd, hL⟩) cf.eX k) < 2 ^ w)
    (hOpsLo : hp2 + 7 * ly.numPos ≤ opsP)
    (hOps_w : opsP + (28 * 2 ^ EB.kD + 3) < 2 ^ w)
    (rD : wm dvCurD = 2 ^ EB.kD) (r2D : wm dvRoundK = 2 * 2 ^ EB.kD)
    (rS1 : wm dvS1Ptr = ly.blkP) (rS2 : wm dvS2Ptr = ly.oldP) (rS3 : wm dvS3Ptr = ly.inLoP)
    (rFwd : wm dvStepLibEq = eqPtr + 8) (rInv : wm dvTermRet = eqPtr + 8 + 2 ^ EB.kD)
    (rDP : wm dvDescPtr = hp2) (rVT : wm dvWorkA = vTblP) (rAT : wm dvWorkB = aTblP)
    (rV : wm dvV = k.val) (rHp : wm dvHeap = opsP) :
    let Rd := restData EB.kD L' (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg cf.G ⟨hd, hL⟩
    let d := 2 ^ EB.kD
    tieRuns w R A u Dc (tieHDescBody EB.kD libOffB) (tieP3BodyCost d w) wm
      (fun wm' => wm' dvHeap = opsP + (28 * d + 3) ∧
        tieDescRowOK cf Rd b cf.eX libOffB hLibOK hLibB (canonPosEquiv cf)
          hp2 opsP (opsP + (28 * d + 3)) wm' k ∧
        ∀ x, 32 ≤ x → x ∉ tieP3BodyClobs →
          tieDisjOut (hp2 + 7 * k.val) 7 x → tieDisjOut opsP (28 * d + 3) x → wm' x = wm x) := by
  intro Rd d
  set n := EB.kD
  let S1 := canonTieSlots Rd b
  let cV1 := restNPosEquiv Rd cf.eX
  let cA1 := restTArcEquiv Rd cf.eX
  let p := cV1 k
  have hnv : cf.nX * cf.G.d * 2 ^ L' = ly.numPos := (tie_numV1_eq cf hd hL).trans hlynp.symm
  have hna : cf.nX * cf.G.d * 2 ^ L' + cf.nX * 2 ^ L' * 2 * (cf.G.d * cf.G.d) = ly.numA1 := by
    rw [tie_numA1_eq, hnv, hd]; dsimp only [TieLayout.numA1, TieLayout.deg]; rw [hlyd]
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8⟩ := tieLayout_ord ly
  have hperm : ly.permP = hp0 := hly0
  have heq_sz : 8 + 2 * d ≤ canonEquivSize n EB.s₀ := by dsimp only [canonEquivSize, d]; omega
  have hd_eq : 2 ^ n = d := rfl
  have hkl : k.val < ly.numPos := lt_of_lt_of_eq k.isLt hnv
  have hnpA : ly.numPos ≤ ly.numA1 := by
    dsimp only [TieLayout.numA1, TieLayout.deg]; exact Nat.le_mul_of_pos_right _ (by omega)
  rcases hFG with ⟨_, _, hfg_lo, hfg_vt, hvt_at, hat_hi, hfV, hfA⟩
  dsimp only at hfg_vt hvt_at hat_hi hfV hfA
  rw [hvT] at hfg_vt hvt_at hfV
  rw [haT] at hvt_at hat_hi hfA
  have hvt_at' : vTblP + 5 * ly.numPos ≤ aTblP := by rwa [← hnv]
  have hat_hi' : aTblP + 3 * ly.numA1 ≤ hp2 := by rwa [← hna]
  change S1.nBits p < 2 ^ w at hBits_w
  obtain ⟨_, _, hv_nb, hv_out, hv_in⟩ := hfV k
  set outP := wm (vTblP + 5 * k.val + 3)
  set inP := wm (vTblP + 5 * k.val + 4)
  have hdeg_pos : 0 < S1.outDeg p := by dsimp [S1, canonTieSlots]; omega
  have hideg_pos : 0 < S1.inDeg p := by dsimp [S1, canonTieSlots]; omega
  obtain ⟨ho_lo, ho_hi, ho_s⟩ := hv_out hdeg_pos
  obtain ⟨hi_lo, hi_hi, hi_s⟩ := hv_in hideg_pos
  have ho_hi' : outP + 2 * (1 + 2 * d) ≤ hp2 := by
    change outP + 2 * (1 + 2 * cf.G.d) ≤ hp2 at ho_hi; rwa [hd] at ho_hi
  have hi_hi' : inP + 2 * (1 + 2 * d) ≤ hp2 := by
    change inP + 2 * (1 + 2 * cf.G.d) ≤ hp2 at hi_hi; rwa [hd] at hi_hi
  let j0 : Fin (S1.inDeg p) := ⟨0, hideg_pos⟩
  obtain ⟨hi0_a, hi0_o⟩ := hi_s j0
  simp only [j0, Nat.mul_zero, Nat.add_zero] at hi0_a hi0_o
  let kIn : Fin (cf.nX * cf.G.d * 2 ^ L') := cV1.symm (Rd.inExt p)
  have hi0_eq : wm inP = kIn.val :=
    hi0_a.trans ((congrArg (fun z => (cA1.symm z.1).val)
      (canonTieSlots_inSlot_zero Rd b p)).trans (tie_restTArc_symm_inl Rd cf.eX (Rd.inExt p)))
  have hkIn_lt : kIn.val < ly.numPos := lt_of_lt_of_eq kIn.isLt hnv
  have hkd : k.val * d + d ≤ ly.numPos * d := tie_blk_le hkl
  have hkId : kIn.val * d + d ≤ ly.numPos * d := tie_blk_le hkIn_lt
  have hkd_ly : ly.numPos * d = ly.numPos * ly.d := by rw [hlyd]
  let extW := (Rd.tieShape b).b (.inl p)
  have hext_m : wm (aTblP + 3 * k.val + 2) = extW := by
    have ha := (hfA ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩).2.2
    exact ha.trans (congrArg (Rd.tieShape b).b (tie_restTArc_apply_inl Rd cf.eX k))
  have hrk := hRows k
  have hrIn := hRows kIn
  set inDispLo := vecToNat (Rd.G.displ (Rd.inExt p).1) % d
  have hlo_lt : inDispLo < d := Nat.mod_lt _ (Nat.two_pow_pos n)
  set oldV := ((canonPosEquiv cf).symm (Rd.oldPosEquiv p)).val
  have hold_m : wm (ly.oldP + k.val) = oldV := by
    rw [hrk.oldV]; exact (tie_canonPos_symm_val cf (Rd.oldPosEquiv p)).symm
  have hRd : Rd.G.d = d := hd
  have h300_hp0 : 300 ≤ hp0 := le_trans h300 hLo0
  have h300_blk : 300 ≤ ly.blkP := o0 ▸ tie_300_add (hperm.symm ▸ h300_hp0) _
  have h300_old : 300 ≤ ly.oldP := o1 ▸ tie_300_add h300_blk _
  have h300_ilo : 300 ≤ ly.inLoP := o2 ▸ tie_300_add h300_old _
  have h300_vt : 300 ≤ vTblP := le_trans (tie_300_add (le_trans h300 hfg_lo) 4) hfg_vt
  have h300_at : 300 ≤ aTblP := le_trans (tie_300_add h300_vt _) hvt_at'
  have h300_o : 300 ≤ outP := le_trans h300 ho_lo
  have h300_i : 300 ≤ inP := le_trans h300 hi_lo
  have h300_fw : 300 ≤ eqPtr + 8 := tie_300_add hEq300 8
  have h300_iv : 300 ≤ eqPtr + 8 + d := tie_300_add h300_fw d
  have h300_bs : 300 ≤ ly.blkP + k.val * d := tie_300_add h300_blk _
  have h300_bi : 300 ≤ ly.blkP + kIn.val * d := tie_300_add h300_blk _
  have h300_hp2 : 300 ≤ hp2 := le_trans (tie_300_add h300_at _) hat_hi'
  have hhp2_ops : hp2 ≤ opsP := le_trans (Nat.le_add_right _ _) hOpsLo
  have hdr_ops : hp2 + 7 * k.val + 7 ≤ opsP := tie_str_le hkl hOpsLo
  have h300_ops : 300 ≤ opsP := le_trans h300_hp2 hhp2_ops
  have hhp2_w : hp2 < 2 ^ w := lt_of_le_of_lt (le_trans hhp2_ops (Nat.le_add_right _ _)) hOps_w
  have hhp0_hp2 : hp0 ≤ hp2 := by omega
  have hold_hp2 : ly.oldP + ly.numPos ≤ hp2 := by omega
  have hilo_hp2 : ly.inLoP + ly.numPos ≤ hp2 := by omega
  have hiv_hp2 : eqPtr + 8 + d + d ≤ hp2 := by omega
  have hfw_hp2 : eqPtr + 8 + d ≤ hp2 := le_trans (Nat.le_add_right _ d) hiv_hp2
  have hbs_hp2 : ly.blkP + k.val * d + d ≤ hp2 := by omega
  have hbi_hp2 : ly.blkP + kIn.val * d + d ≤ hp2 := by omega
  have hvt_hp2 : vTblP + 5 * ly.numPos ≤ hp2 :=
    le_trans hvt_at' (le_trans (Nat.le_add_right _ _) hat_hi')
  have hi_t_le : inP + 2 * (1 + d) ≤ hp2 :=
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2
      (Nat.add_le_add_left (Nat.le_mul_of_pos_left d (by decide)) 1)) _) hi_hi'
  have h77_14 : opsP + 7 * d + 7 * d = opsP + 14 * d := by ring
  have h18_eq : opsP + 14 * d + 4 * d = opsP + 18 * d := by ring
  have h22_eq : opsP + 18 * d + 4 * d = opsP + 22 * d := by ring
  have h28_eq : opsP + 22 * d + 6 * d + 3 = opsP + (28 * d + 3) := by ring
  have h28_eq' : opsP + 22 * d + (6 * d + 3) = opsP + (28 * d + 3) := by ring
  have h7_14 : opsP + 7 * d ≤ opsP + 14 * d :=
    Nat.add_le_add_left (Nat.mul_le_mul_right d (by decide)) _
  have h14_18 : opsP + 14 * d ≤ opsP + 18 * d :=
    Nat.add_le_add_left (Nat.mul_le_mul_right d (by decide)) _
  have h18_22 : opsP + 18 * d ≤ opsP + 22 * d :=
    Nat.add_le_add_left (Nat.mul_le_mul_right d (by decide)) _
  have h22_28 : opsP + 22 * d ≤ opsP + (28 * d + 3) := h28_eq' ▸ Nat.le_add_right _ _
  have h14_28 : opsP + 14 * d ≤ opsP + (28 * d + 3) := le_trans h14_18 (le_trans h18_22 h22_28)
  have h14_eq : opsP + 7 * (2 * d) = opsP + 14 * d := by ring
  have hpa300 : ∀ y ∈ tieDescPreAClobs, y < 300 := by decide
  have hem300 : ∀ y ∈ tieEmitClobs, y < 300 := by decide
  have hcp300 : ∀ y ∈ tieCopClobs, y < 300 := by decide
  have hcost : (140 * w + 1300) + ((70 * w + 1000) + ((200 + d * (140 * w + 3300)) +
      ((200 + d * (140 * w + 3900)) + (140 * w + 2100 + d * (400 * w + 3700))))) ≤
      tieP3BodyCost d w :=
    le_trans (le_of_eq (by ring : _ = 350 * w + 4800 + d * (680 * w + 10900)))
      (Nat.add_le_add (tie_lin_le rfl le_rfl (by decide))
        (Nat.mul_le_mul_left d (tie_lin_le rfl (by decide) (by decide))))
  refine tieRuns_le ?_ hcost; clear hcost
  dsimp only [tieHDescBody, mSeqList]
  -- 1. preA
  refine tieRuns_bind hw (tie_run_descPreA hw k.val vTblP aTblP (S1.nBits p) outP inP
    kIn.val (S1.inOff p j0) extW h300_vt
    (lt_trans (tie_str_lt hkl (by decide) hvt_hp2) hhp2_w) h300_i
    (lt_trans (tie_str_lt (i := 0) (tie_slot_0 d) (by decide) hi_hi') hhp2_w) h300_at
    (lt_trans (tie_str_lt (lt_of_lt_of_le hkl hnpA) (by decide) hat_hi') hhp2_w)
    hv_nb rfl rfl hi0_eq hi0_o hext_m rVT rAT rV)
    fun w1 ⟨a_nb, a_out, a_in, a_ie, a_io, a_ew, k1⟩ => ?_
  -- 2. preB
  refine tieRuns_bind hw (tie_run_descPreB hw n k.val kIn.val ly.blkP ly.oldP ly.inLoP
    inDispLo oldV opsP hnw
    (lt_of_le_of_lt (le_trans (Nat.le_add_right _ d) hbs_hp2) hhp2_w)
    (lt_of_le_of_lt (le_trans (Nat.le_add_right _ d) hbi_hp2) hhp2_w)
    h300_ilo (lt_trans (tie_add_lt hkl hilo_hp2) hhp2_w)
    h300_old (lt_trans (tie_add_lt hkl hold_hp2) hhp2_w)
    (h14_eq.symm ▸ lt_of_le_of_lt h14_28 hOps_w)
    (tieKeep_mem k1 hpa300 (tie_300_add h300_ilo _) hrk.inLo)
    (tieKeep_mem k1 hpa300 (tie_300_add h300_old _) hold_m)
    (tieKeep_reg k1 (by decide) rS1) (tieKeep_reg k1 (by decide) rS2)
    (tieKeep_reg k1 (by decide) rS3) (tieKeep_reg k1 (by decide) rV) a_ie
    (tieKeep_reg k1 (by decide) rHp) (tieKeep_reg k1 (by decide) r2D))
    fun w2 ⟨b_bs, b_bi, b_lo, b_ov, b_od, b_no, b_hp, k2⟩ => ?_
  let cl12 := tieDescPreAClobs ++ tieDescPreBClobs
  have h12_300 : ∀ y ∈ cl12, y < 300 := by decide
  have k12 : tieKeep cl12 wm w2 := fun x hx hn =>
    (k2 x hx (tie_nmsub (by decide) hn)).trans (k1 x hx (tie_nmsub (by decide) hn))
  have h2_nb := tieKeep_reg k2 (by decide) a_nb
  have h2_out := tieKeep_reg k2 (by decide) a_out
  have h2_in := tieKeep_reg k2 (by decide) a_in
  have h2_io := tieKeep_reg k2 (by decide) a_io
  have h2_ew := tieKeep_reg k2 (by decide) a_ew
  have ha_wd : ∀ e : (Rd.tieShape b).Arc,
      wm (aTblP + 3 * (cA1.symm e).val + 2) = (Rd.tieShape b).b e := fun e =>
    (hfA (cA1.symm e)).2.2.trans (congrArg (Rd.tieShape b).b (Equiv.apply_symm_apply cA1 e))
  have hdeg_eq : 1 + 2 * d = 1 + 2 * Rd.G.d := by rw [hRd]
  -- 3. emitTrueOps
  let tSlot : Fin d → Fin (S1.inDeg p) := fun i =>
    ⟨1 + i.val, lt_of_lt_of_eq (tie_slot_t i.isLt) hdeg_eq⟩
  let tA : Fin d → ℕ := fun i => (cA1.symm (S1.inSlots p (tSlot i)).1).val
  let tDst : Fin d → ℕ := fun i => S1.inOff p (tSlot i)
  let tSrc : Fin d → ℕ := fun i => blockOff (Rd.extParts (Rd.zeroSt b) p.1 p.2) (Fin.cast hd.symm i)
  let tLen : Fin d → ℕ := fun i =>
    (Rd.tieShape b).b (RestorationData.tieInOutArc Rd b p (Fin.cast hd.symm i)).1
  refine tieRuns_bind hw (tie_run_emitTrueOps hw libOffB d ly.numA1 inP (ly.blkP + k.val * d)
    aTblP hp2 opsP (opsP + 14 * d) tA tDst tSrc tLen hLib_w
    h300_i hi_t_le h300_bs hbs_hp2 h300_at hat_hi' hhp2_ops h7_14
    (h18_eq.symm ▸ lt_of_le_of_lt (le_trans h18_22 h22_28) hOps_w)
    (fun i => lt_of_lt_of_eq (cA1.symm _).isLt hna)
    (fun i => ⟨tieKeep_mem k12 h12_300 (tie_300_add h300_i _) (hi_s (tSlot i)).1,
      tieKeep_mem k12 h12_300 (tie_300_add (tie_300_add h300_i _) 1) (hi_s (tSlot i)).2⟩)
    (fun i => by
      have hb := hrk.blk (Fin.cast hd.symm i)
      change wm (ly.blkP + k.val * cf.G.d + i.val) = _ at hb
      rw [congrArg (k.val * ·) hd] at hb
      exact tieKeep_mem k12 h12_300 (tie_300_add h300_bs _) hb)
    (fun i => by
      have h := ha_wd (S1.inSlots p (tSlot i)).1
      have hs : S1.inSlots p (tSlot i) = RestorationData.tieInOutArc Rd b p (Fin.cast hd.symm i) :=
        canonTieSlots_inSlot_true Rd b p (Fin.cast hd.symm i)
      exact tieKeep_mem k12 h12_300 (tie_300_add (tie_300_add h300_at _) 2)
        (h.trans (congrArg (fun z => (Rd.tieShape b).b z.1) hs)))
    (tieKeep_reg k12 (by decide) rD) h2_in b_bs (tieKeep_reg k12 (by decide) rAT) b_no b_hp)
    fun w3 ⟨c_no, c_hp, c_ops, f3⟩ => ?_
  have r3 : ∀ s val, 32 ≤ s ∧ s < 300 ∧ s ∉ tieEmitClobs → w2 s = val → w3 s = val :=
    fun s _ ⟨h1, h2, hn⟩ hv0 => (f3 s h1 hn (Or.inl (tie_reg_lt h2 h300_ops))
      (Or.inl (tie_reg_lt h2 (tie_300_add h300_ops _)))).trans hv0
  have r03 : ∀ s val, 32 ≤ s ∧ s < 300 ∧ s ∉ tieP3BodyClobs → wm s = val → w3 s = val :=
    fun s _ ⟨h1, h2, hn⟩ hv0 => r3 s _ ⟨h1, h2, tie_nmsub (by decide) hn⟩
      (tieKeep_reg k12 ⟨h1, tie_nmsub (by decide) hn⟩ hv0)
  have m3 : ∀ x val, 300 ≤ x → x < hp2 → wm x = val → w3 x = val := fun x _ h1 h2 hv0 =>
    have hxo := lt_of_lt_of_le h2 hhp2_ops
    (f3 x (tie_32 h1) (tie_nm300 hem300 h1) (Or.inl hxo)
      (Or.inl (lt_of_lt_of_le hxo (Nat.le_add_right _ _)))).trans
      (tieKeep_mem k12 h12_300 h1 hv0)
  have c_hp' : w3 dvHeap = opsP + 18 * d := c_hp.trans h18_eq
  -- 4. emitFalseOps
  let fSlot : Fin d → Fin (S1.inDeg p) := fun i =>
    ⟨1 + d + i.val, lt_of_lt_of_eq (tie_slot_f i.isLt) hdeg_eq⟩
  let fA : Fin d → ℕ := fun i => (cA1.symm (S1.inSlots p (fSlot i)).1).val
  let fDst : Fin d → ℕ := fun i => S1.inOff p (fSlot i)
  let fInv : Fin d → ℕ := fun i => vecToNat ((canonIdxEquiv n).symm i)
  let fJ : Fin d → ℕ := fun i => (Rd.idxShift (Rd.inExt p).1 (Fin.cast hd.symm i)).val
  let fBo : Fin d → ℕ := fun i =>
    blockOff (Rd.extParts (Rd.zeroSt b) (Rd.inExt p).1 (Rd.inExt p).2)
      (Rd.idxShift (Rd.inExt p).1 (Fin.cast hd.symm i))
  let fLen : Fin d → ℕ := fun i =>
    (Rd.tieShape b).b (RestorationData.tieInInArc Rd b p (Fin.cast hd.symm i)).1
  have hfSlot_eq : ∀ i : Fin d,
      S1.inSlots p (fSlot i) = RestorationData.tieInInArc Rd b p (Fin.cast hd.symm i) := fun i => by
    have hfe : fSlot i = ⟨1 + Rd.G.d + (Fin.cast hd.symm i).val,
        tie_slot_f (Fin.cast hd.symm i).isLt⟩ :=
      Fin.ext (by dsimp only [fSlot]; rw [hRd]; rfl)
    rw [hfe]; exact canonTieSlots_inSlot_false Rd b p (Fin.cast hd.symm i)
  have h0_in : S1.inOff p j0 + (Rd.tieShape b).b (RestorationData.tieExtInArc Rd b p).1 ≤
      S1.nBits p := by
    have h0 := S1.inOff_add_le p j0
    rwa [show S1.inSlots p j0 = RestorationData.tieExtInArc Rd b p from
      canonTieSlots_inSlot_zero Rd b p] at h0
  refine tieRuns_bind hw (tie_run_emitFalseOps hw n libOffB ly.numA1 inP (ly.blkP + kIn.val * d)
    aTblP (eqPtr + 8) (eqPtr + 8 + d) inDispLo (S1.inOff p j0) hp2 (opsP + 7 * d) (opsP + 18 * d)
    fA fDst fInv fJ fBo fLen hLib_w hlo_lt
    h300_i hi_hi' h300_bi hbi_hp2 h300_at hat_hi' h300_fw hfw_hp2 h300_iv hiv_hp2
    (le_trans hhp2_ops (Nat.le_add_right _ _)) (h77_14.symm ▸ h14_18)
    (h22_eq.symm ▸ lt_of_le_of_lt h22_28 hOps_w)
    (fun i => ⟨lt_of_lt_of_eq (cA1.symm _).isLt hna, vecToNat_lt _,
      lt_of_lt_of_eq (Fin.isLt _) hd, by
      have hbo := blockOff_add_le (Rd.extParts (Rd.zeroSt b) (Rd.inExt p).1 (Rd.inExt p).2)
        (Rd.idxShift (Rd.inExt p).1 (Fin.cast hd.symm i))
      change fBo i + _ ≤ (Rd.tieShape b).b (RestorationData.tieExtInArc Rd b p).1 at hbo
      exact lt_of_le_of_lt (le_trans (Nat.add_le_add_left
        (le_trans (Nat.le_add_right _ _) hbo) _) h0_in) hBits_w⟩)
    (fun i =>
      have hi1 : inP + 2 * (1 + d + i.val) + 1 < hp2 :=
        tie_str_lt (tie_slot_f i.isLt) (by decide) hi_hi'
      have hi3 := tie_300_add h300_i (2 * (1 + d + i.val))
      ⟨m3 _ _ hi3 (lt_trans (Nat.lt_succ_self _) hi1) (hi_s (fSlot i)).1,
        m3 _ _ (tie_300_add hi3 1) hi1 (hi_s (fSlot i)).2⟩)
    (fun i => m3 _ _ (tie_300_add h300_iv _) (tie_add_lt i.isLt hiv_hp2) (hEq.idxInv_eq i))
    (fun i => by
      have hx : fInv i ^^^ inDispLo < d := Nat.xor_lt_two_pow (vecToNat_lt _) hlo_lt
      have hf := hEq.idxFwd_eq ⟨fInv i ^^^ inDispLo, hx⟩
      have hs := tie_idxShift_val Rd (Rd.inExt p).1 (Fin.cast hd.symm i)
      exact m3 _ _ (tie_300_add h300_fw _) (tie_add_lt hx hfw_hp2) (hf.trans hs.symm))
    (fun i => by
      have hb := hrIn.blk (Rd.idxShift (Rd.inExt p).1 (Fin.cast hd.symm i))
      have hki : cV1 kIn = Rd.inExt p := Equiv.apply_symm_apply _ _
      change wm (ly.blkP + kIn.val * cf.G.d + fJ i) =
        blockOff (Rd.extParts (Rd.zeroSt b) (cV1 kIn).1 (cV1 kIn).2) _ at hb
      rw [congrArg (kIn.val * ·) hd, hki] at hb
      have hj : fJ i < d := lt_of_lt_of_eq (Fin.isLt _) hd
      exact m3 _ _ (tie_300_add h300_bi _) (tie_add_lt hj hbi_hp2) hb)
    (fun i => by
      have h := ha_wd (S1.inSlots p (fSlot i)).1
      have halt : fA i < ly.numA1 := lt_of_lt_of_eq (cA1.symm _).isLt hna
      exact m3 _ _ (tie_300_add (tie_300_add h300_at _) 2)
        (tie_str_lt halt (by decide) hat_hi')
        (h.trans (congrArg (fun z => (Rd.tieShape b).b z.1) (hfSlot_eq i))))
    (r03 _ _ (by decide) rD) (r3 _ _ (by decide) h2_in) (r3 _ _ (by decide) b_bi)
    (r03 _ _ (by decide) rAT) (r03 _ _ (by decide) rFwd) (r03 _ _ (by decide) rInv)
    (r3 _ _ (by decide) b_lo) (r3 _ _ (by decide) h2_io) c_no c_hp')
    fun w4 ⟨_, d_hp, d_ops, f4⟩ => ?_
  have r24 : ∀ s val, 32 ≤ s ∧ s < 300 ∧ s ∉ tieEmitClobs → w2 s = val → w4 s = val :=
    fun s _ ⟨h1, h2, hn⟩ hv0 =>
      (f4 s h1 hn (Or.inl (tie_reg_lt h2 (tie_300_add h300_ops _)))
        (Or.inl (tie_reg_lt h2 (tie_300_add h300_ops _)))).trans (r3 s _ ⟨h1, h2, hn⟩ hv0)
  have r04 : ∀ s val, 32 ≤ s ∧ s < 300 ∧ s ∉ tieP3BodyClobs → wm s = val → w4 s = val :=
    fun s _ ⟨h1, h2, hn⟩ hv0 => r24 s _ ⟨h1, h2, tie_nmsub (by decide) hn⟩
      (tieKeep_reg k12 ⟨h1, tie_nmsub (by decide) hn⟩ hv0)
  have m4 : ∀ x val, 300 ≤ x → x < hp2 → wm x = val → w4 x = val := fun x _ h1 h2 hv0 =>
    have hxo := lt_of_lt_of_le h2 hhp2_ops
    (f4 x (tie_32 h1) (tie_nm300 hem300 h1)
      (Or.inl (lt_of_lt_of_le hxo (Nat.le_add_right _ _)))
      (Or.inl (lt_of_lt_of_le hxo (Nat.le_add_right _ _)))).trans (m3 x _ h1 h2 hv0)
  have d_hp' : w4 dvHeap = opsP + 22 * d := d_hp.trans h22_eq
  -- 5. emitCopies
  let St := canonTieFlatStep Rd b lib 2 libOffB hLibOK hLibB
  let i0 : Fin (St.children p).length :=
    ⟨0, lt_of_lt_of_eq Nat.zero_lt_one
      (congrArg List.length (canonTieFlatStep_children Rd b lib 2 libOffB hLibOK hLibB p)).symm⟩
  let oSlot : Fin (2 * d) → Fin (S1.outDeg p) := fun t =>
    ⟨1 + t.val, lt_of_lt_of_eq (tie_slot_2 t.isLt) hdeg_eq⟩
  let oA : Fin (2 * d) → ℕ := fun t => (cA1.symm (S1.outSlots p (oSlot t)).1).val
  let oDst : Fin (2 * d) → ℕ := fun t => S1.outOff p (oSlot t)
  let oLen : Fin (2 * d) → ℕ := fun t => (Rd.tieShape b).b (S1.outSlots p (oSlot t)).1
  refine tieRuns_post (tie_run_emitCopies hw d ly.numA1 k.val outP aTblP hp2 (opsP + 22 * d)
    (S1.nBits p) extW oldV opsP oA oDst oLen
    h300_o ho_hi' h300_at hat_hi' (le_trans hdr_ops (Nat.le_add_right _ _))
    (h28_eq.symm ▸ hOps_w)
    (fun t => by
      have ht : t.val < 2 * Rd.G.d := lt_of_lt_of_eq t.isLt (congrArg (2 * ·) hRd.symm)
      have hcg := (tie_copies_get Rd b lib 2 libOffB hLibOK hLibB p i0 t.val ht).1
      have hle := S1.outOff_add_le p (oSlot t)
      have hnb : S1.outTotal p ≤ S1.nBits p := Nat.le_add_right _ _
      exact ⟨lt_of_lt_of_eq (cA1.symm _).isLt hna, hcg,
        lt_of_le_of_lt (le_trans (le_trans (Nat.le_add_right _ _) hle) hnb) hBits_w⟩)
    (fun t =>
      have ho1 : outP + 2 * (1 + t.val) + 1 < hp2 :=
        tie_str_lt (tie_slot_2 t.isLt) (by decide) ho_hi'
      have ho3 := tie_300_add h300_o (2 * (1 + t.val))
      ⟨m4 _ _ ho3 (lt_trans (Nat.lt_succ_self _) ho1) (ho_s (oSlot t)).1,
        m4 _ _ (tie_300_add ho3 1) ho1 (ho_s (oSlot t)).2⟩)
    (fun t =>
      m4 _ _ (tie_300_add (tie_300_add h300_at _) 2)
        (tie_str_lt (lt_of_lt_of_eq (cA1.symm _).isLt hna) (by decide) hat_hi')
        (ha_wd (S1.outSlots p (oSlot t)).1))
    d_hp' (r04 _ _ (by decide) r2D) (r24 _ _ (by decide) h2_out) (r24 _ _ (by decide) h2_ew)
    (r04 _ _ (by decide) rAT) (r24 _ _ (by decide) b_ov) (r04 _ _ (by decide) rDP)
    (r04 _ _ (by decide) rV) (r24 _ _ (by decide) h2_nb) (r24 _ _ (by decide) b_od))
    fun w5 ⟨e_hp, e_cp, ec0, ec1, ec2, ed0, ed1, ed2, ed3, ed4, ed5, ed6, f5⟩ => ?_
  have m45_ops : ∀ x, opsP ≤ x → x < opsP + 22 * d → w5 x = w4 x := fun x h1 h2 =>
    have hx3 := le_trans h300_ops h1
    f5 x (tie_32 hx3) (tie_nm300 hcp300 hx3) (Or.inr (le_trans hdr_ops h1)) (Or.inl h2)
  have hpk_len : (St.pK p).ops.length = 2 * d :=
    (canonTieFlatStep_pK_ops_length Rd b lib 2 libOffB hLibOK hLibB p).trans (congrArg (2 * ·) hd)
  have hsym : SymOpsMem w5 opsP opsP (opsP + (28 * d + 3)) (St.pK p).ops := by
    intro idx
    have hilt : idx.val < 2 * d := lt_of_lt_of_eq idx.isLt hpk_len
    by_cases hlt : idx.val < d
    · let ii : Fin d := ⟨idx.val, hlt⟩
      let ic : Fin Rd.G.d := Fin.cast hd.symm ii
      have hrow_le : opsP + 7 * ii.val + 7 ≤ opsP + 7 * d := tie_str_le hlt le_rfl
      have hop4 := symOpMem_frame (c_ops ii)
        (fun x h1 h2 =>
          have hx3 := le_trans h300_ops (le_trans (Nat.le_add_right _ _) h1)
          have hx7 := lt_of_lt_of_le h2 hrow_le
          f4 x (tie_32 hx3) (tie_nm300 hem300 hx3) (Or.inl hx7)
            (Or.inl (lt_of_lt_of_le hx7 (le_trans h7_14 h14_18))))
        (fun x h1 h2 =>
          have hx3 := le_trans h300_ops (le_trans (Nat.le_add_right _ _) h1)
          f4 x (tie_32 hx3) (tie_nm300 hem300 hx3)
            (Or.inr (h77_14.symm ▸ h1)) (Or.inl (h18_eq ▸ h2)))
      have hop5 := symOpMem_mono (Nat.le_add_right opsP (14 * d))
        (h18_eq.symm ▸ le_trans h18_22 h22_28)
        (symOpMem_frame hop4
          (fun x h1 h2 => m45_ops x (le_trans (Nat.le_add_right _ _) h1)
            (lt_of_lt_of_le h2 (le_trans hrow_le (le_trans h7_14 (le_trans h14_18 h18_22)))))
          (fun x h1 h2 => m45_ops x (le_trans (Nat.le_add_right _ _) h1)
            (lt_of_lt_of_le (h18_eq ▸ h2) h18_22)))
      have hget := tie_pK_ops_get_true Rd b lib 2 libOffB hLibOK hLibB p ic
      change SymOpMem w5 (opsP + 7 * idx.val) ((St.pK p).ops[idx.val]'idx.isLt) _ _
      rw [show (St.pK p).ops[idx.val]'idx.isLt = _ from hget]
      exact hop5
    · have hge : d ≤ idx.val := Nat.le_of_not_lt hlt
      let ii : Fin d := ⟨idx.val - d, Nat.sub_lt_left_of_lt_add hge (by rw [← two_mul]; exact hilt)⟩
      let ic : Fin Rd.G.d := Fin.cast hd.symm ii
      have hrow_le : opsP + 7 * d + 7 * ii.val + 7 ≤ opsP + 14 * d :=
        tie_str_le ii.isLt (le_of_eq h77_14)
      have hop5 := symOpMem_mono (Nat.le_add_right opsP (18 * d)) (h22_eq.symm ▸ h22_28)
        (symOpMem_frame (d_ops ii)
          (fun x h1 h2 => m45_ops x
            (le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) h1)
            (lt_of_lt_of_le h2 (le_trans hrow_le (le_trans h14_18 h18_22))))
          (fun x h1 h2 => m45_ops x (le_trans (Nat.le_add_right _ _) h1) (h22_eq ▸ h2)))
      have haddr : opsP + 7 * d + 7 * ii.val = opsP + 7 * idx.val := by
        dsimp only [ii]; rw [Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_cancel' hge]
      rw [haddr] at hop5
      have hget := tie_pK_ops_get_false Rd b lib 2 libOffB hLibOK hLibB p ic
      have hidx_eq : idx.val = Rd.G.d + ic.val := by
        change idx.val = Rd.G.d + (idx.val - d); rw [hRd, Nat.add_sub_cancel' hge]
      have hfe : (⟨1 + Rd.G.d + ic.val, tie_slot_f ic.isLt⟩ : Fin (S1.inDeg p)) = fSlot ii :=
        Fin.ext (by change 1 + Rd.G.d + (idx.val - d) = 1 + d + (idx.val - d); rw [hRd])
      have hop_eq : (St.pK p).ops[idx.val]'idx.isLt =
          eqBlockOp (libOffB + 2) (fDst ii) (S1.inOff p j0 + fBo ii) (fLen ii) := by
        calc (St.pK p).ops[idx.val]'idx.isLt
            = (St.pK p).ops[Rd.G.d + ic.val]'(hidx_eq ▸ idx.isLt) := by congr 1
          _ = _ := hget.trans (by dsimp only [fDst, fBo, fLen, ic]; rw [← hfe])
      rw [hop_eq]
      exact hop5
  have hrow : tieDescRowOK cf Rd b cf.eX libOffB hLibOK hLibB (canonPosEquiv cf)
      hp2 opsP (opsP + (28 * d + 3)) w5 k := by
    refine ⟨ed0, ed1, ed2, fun _ => ?_, ed4.trans hpk_len.symm, ed5, fun _ => ?_⟩
    · rw [ed3, hpk_len]; exact ⟨le_rfl, h14_eq.symm ▸ h14_28, hsym⟩
    · rw [ed6]
      refine ⟨le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _),
        le_of_eq (by change opsP + 22 * d + 6 * d + 3 * 1 = _; rw [Nat.mul_one]; exact h28_eq),
        fun i => ?_⟩
      have hi0 : i = i0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      subst hi0
      have hcp_len : (St.copies p i0).length = 2 * d :=
        (tie_copies_length Rd b lib 2 libOffB hLibOK hLibB p i0).trans (congrArg (2 * ·) hd)
      dsimp only
      simp only [i0, Nat.mul_zero, Nat.add_zero]
      refine ⟨ec0, fun _ => ?_, ec2.trans hcp_len.symm⟩
      rw [ec1]
      have hcp_end : opsP + 22 * d + 3 * (2 * d) ≤ opsP + (28 * d + 3) := by
        rw [show 3 * (2 * d) = 6 * d by ring, ← h28_eq]; exact Nat.le_add_right _ 3
      refine ⟨Nat.le_add_right _ _,
        le_of_eq_of_le (congrArg (fun t => opsP + 22 * d + 3 * t) hcp_len) hcp_end,
        fun j => ?_⟩
      have hj : j.val < 2 * d := lt_of_lt_of_eq j.isLt hcp_len
      have hj' : j.val < 2 * Rd.G.d := lt_of_lt_of_eq hj (congrArg (2 * ·) hRd.symm)
      have hcg := (tie_copies_get Rd b lib 2 libOffB hLibOK hLibB p i0 j.val hj').2
      obtain ⟨q0, q1, q2⟩ := e_cp ⟨j.val, hj⟩
      exact ⟨q0.trans (congrArg Prod.fst hcg).symm,
        q1.trans (congrArg (fun r => r.2.1) hcg).symm,
        q2.trans (congrArg (fun r => r.2.2) hcg).symm⟩
  refine ⟨e_hp.trans h28_eq, hrow, fun x hx hn hdr hop => ?_⟩
  exact (f5 x hx (tie_nmsub (by decide) hn) hdr
      (tie_out_sub (Nat.le_add_right _ _) (le_of_eq h28_eq') hop)).trans
    ((f4 x hx (tie_nmsub (by decide) hn)
      (tie_out_ops (c1 := 7) (c2 := 7) (by decide) hop)
      (tie_out_ops (c1 := 18) (c2 := 4) (by decide) hop)).trans
    ((f3 x hx (tie_nmsub (by decide) hn)
      (tie_out_sub le_rfl (le_trans h7_14 h14_28) hop)
      (tie_out_ops (c1 := 14) (c2 := 4) (by decide) hop)).trans
      (k12 x hx (tie_nmsub (by decide) hn))))

private lemma tie_run_pass3 {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (EB : ExplicitLaneSymBlockParams) (cf : CanonCfg) (L' : ℕ)
    (hd : cf.G.d = 2 ^ EB.kD) (hL : cf.G.L = EB.kD + L') (b : cf.G.Arc → ℕ)
    {lib : List TermCircuit} (libOffB : ℕ) (hLibOK : LibTrieOK lib [])
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib[libOffB + i]? = some (compileLib basicLib)[i])
    (hpLo hp0 eqPtr hp2 : ℕ) (ly : TieLayout)
    (hly0 : ly.hp0 = hp0) (hlyd : ly.d = 2 ^ EB.kD) (hlynp : ly.numPos = cf.nX * 2 ^ cf.G.L)
    (hnw : EB.kD < w) (hLib_w : libOffB + 2 < 2 ^ w)
    (h300 : 300 ≤ hpLo) (hLo0 : hpLo ≤ hp0)
    (hEq300 : 300 ≤ eqPtr) (hEqEnd : eqPtr + canonEquivSize EB.kD EB.s₀ ≤ hp0)
    (hHp12 : ly.hp1 ≤ hp2)
    (hHp3_w : hp2 + ly.numPos * (10 + 28 * 2 ^ EB.kD) < 2 ^ w)
    (hFG : FGMem wm ly.hp1
      (canonTieSlots (restData EB.kD L' (le_trans (two_le_degExp EB.s₀) EB.hkD)
        EB.Dg cf.G ⟨hd, hL⟩) b)
      (restNPosEquiv (restData EB.kD L' (le_trans (two_le_degExp EB.s₀) EB.hkD)
        EB.Dg cf.G ⟨hd, hL⟩) cf.eX)
      (restTArcEquiv (restData EB.kD L' (le_trans (two_le_degExp EB.s₀) EB.hkD)
        EB.Dg cf.G ⟨hd, hL⟩) cf.eX) hpLo hp2)
    (hEq : CanonEquivMemOK EB eqPtr wm)
    (hRows : ∀ q : Fin (cf.nX * cf.G.d * 2 ^ L'),
      TieP1RowOK cf (restData EB.kD L' (le_trans (two_le_degExp EB.s₀) EB.hkD)
        EB.Dg cf.G ⟨hd, hL⟩) b cf.eX ly wm q)
    (hBits_w : ∀ p, (canonTieSlots (restData EB.kD L' (le_trans (two_le_degExp EB.s₀) EB.hkD)
      EB.Dg cf.G ⟨hd, hL⟩) b).nBits p < 2 ^ w)
    (rNP : wm dvCurNumPos = ly.numPos) (rD : wm dvCurD = 2 ^ EB.kD)
    (r2D : wm dvRoundK = 2 * 2 ^ EB.kD)
    (rS1 : wm dvS1Ptr = ly.blkP) (rS2 : wm dvS2Ptr = ly.oldP) (rS3 : wm dvS3Ptr = ly.inLoP)
    (rFwd : wm dvStepLibEq = eqPtr + 8) (rInv : wm dvTermRet = eqPtr + 8 + 2 ^ EB.kD)
    (rFg : wm dvTmpFg = ly.hp1) (rHp : wm dvHeap = hp2) :
    let Rd := restData EB.kD L' (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg cf.G ⟨hd, hL⟩
    let d := 2 ^ EB.kD
    let hp3 := hp2 + ly.numPos * (10 + 28 * d)
    tieRuns w R A u Dc (tieHPass3 EB.kD libOffB)
      ((70 * w + 600) + (200 + ly.numPos * (tieP3BodyCost d w + 200))) wm
      (fun wm' => wm' dvDescPtr = hp2 ∧ wm' dvHeap = hp3 ∧
        StepDescMem wm' hp2 (cf.nX * Rd.G.d * 2 ^ L')
          (canonTieFlatStep Rd b lib 2 libOffB hLibOK hLibB)
          (canonPosEquiv cf) (restNPosEquiv Rd cf.eX) hpLo hp3 ∧
        ∀ x, 32 ≤ x → x ∉ tieP3Clobs → (x < hp2 ∨ hp3 ≤ x) → wm' x = wm x) := by
  intro Rd d hp3
  change hp3 < 2 ^ w at hHp3_w
  have hd_eq : 2 ^ EB.kD = d := rfl
  have hnv : cf.nX * cf.G.d * 2 ^ L' = ly.numPos := (tie_numV1_eq cf hd hL).trans hlynp.symm
  have hhp3_eq : hp2 + 7 * ly.numPos + ly.numPos * (28 * d + 3) = hp3 := by
    dsimp only [hp3]; ring
  have hfg4 : ly.hp1 + 4 ≤ hp2 := by
    have h1 := hFG.2.2.2.1; have h2 := hFG.2.2.2.2.1; have h3 := hFG.2.2.2.2.2.1; omega
  have hhp1_300 : 300 ≤ ly.hp1 := by have := tieLayout_hp1_eq ly; omega
  set vTblP := wm (ly.hp1 + 2)
  set aTblP := wm (ly.hp1 + 3)
  let lcl := dvV :: dvVBnd :: tieP3BodyClobs
  have hlcl300 : ∀ y ∈ lcl, y < 300 := by decide
  have hbcl300 : ∀ y ∈ tieP3BodyClobs, y < 300 := by decide
  dsimp only [tieHPass3, mSeqList]
  refine tieRuns_bind hw (tie_run_descInit hw ly.hp1 vTblP aTblP hp2 ly.numPos
    hhp1_300 (by omega) (by omega) rfl rfl rHp rNP rFg)
    fun w1 ⟨i_dp, i_hp, i_vt, i_at, k1⟩ => ?_
  let bodyLo := hp2 + 7 * ly.numPos
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun q wk =>
    wk dvHeap = bodyLo + q * (28 * d + 3) ∧
    (∀ k : Fin (cf.nX * cf.G.d * 2 ^ L'), k.val < q →
      tieDescRowOK cf Rd b cf.eX libOffB hLibOK hLibB (canonPosEquiv cf)
        hp2 bodyLo (bodyLo + q * (28 * d + 3)) wk k) ∧
    ∀ x, 32 ≤ x → x ∉ lcl → (x < hp2 ∨ hp3 ≤ x) → wk x = w1 x
  refine tieRuns_post (tieRuns_for0 hw dvV dvVBnd dvCurNumPos (tieHDescBody EB.kD libOffB)
    (tieP3BodyCost d w) ly.numPos (by decide) (by decide) (by decide) (by decide) (by decide)
    (tieHDescBody_noStoreOut EB.kD libOffB) (tieKeep_reg k1 (by decide) rNP) Inv
    (fun q wa wb hf ⟨hh, hr, hk⟩ => by
      have hm : ∀ x, 300 ≤ x → wb x = wa x := fun x hx =>
        hf x (by omega) (by dsimp [dvV]; omega) (by dsimp [dvVBnd]; omega)
      exact ⟨(hf _ (by decide) (by decide) (by decide)).trans hh,
        fun k hkq => tieDescRowOK_frame (hr k hkq) le_rfl le_rfl
          (fun t _ => hm _ (by omega)) (fun x h1 _ => hm x (by omega)),
        fun x hx hn hrg => (hf x hx (tie_ne_nm (by decide) hn)
          (tie_ne_nm (by decide) hn)).trans (hk x hx hn hrg)⟩)
    ⟨by simpa [bodyLo] using i_hp, fun _ hk => by omega, fun _ _ _ _ => rfl⟩
    (fun q hq wk hkv hkb ⟨hkh, hprev, hfr⟩ => ?_)) fun wf ⟨hh, hr, hfr⟩ => ?_
  · let kf : Fin (cf.nX * cf.G.d * 2 ^ L') := ⟨q, hnv.symm ▸ hq⟩
    have hqb : q * (28 * d + 3) + (28 * d + 3) ≤ ly.numPos * (28 * d + 3) := tie_blk_le hq
    have hreg : ∀ s val, 32 ≤ s → s < 300 → s ∉ lcl → w1 s = val → wk s = val :=
      fun s _ h1 h2 hn hv0 => (hfr s h1 hn (Or.inl (by omega))).trans hv0
    have hmem : ∀ x, 300 ≤ x → x < hp2 → wk x = wm x := fun x h1 h2 =>
      (hfr x (by omega) (tie_nm300 hlcl300 h1) (Or.inl h2)).trans
        (k1 x (by omega) (tie_nm300 (by decide) h1))
    have hFGk := fgMem_frame hFG fun x h1 h2 => hmem x (by omega) h2
    have hEqk := canonEquivMemOK_frame hEq fun x h1 h2 => hmem x (by omega) (by
      have := tieLayout_hp1_eq ly; omega)
    have hRowsk : ∀ j : Fin (cf.nX * cf.G.d * 2 ^ L'), TieP1RowOK cf Rd b cf.eX ly wk j :=
      fun j => tieP1RowOK_frame_lt (hRows j) (hlyd.trans hd.symm) hnv.symm (by omega)
        fun x h1 h2 => hmem x h1 (lt_of_lt_of_le h2 hHp12)
    refine tieRuns_post (tie_run_descBody hw EB cf L' hd hL b libOffB hLibOK hLibB
      hpLo hp0 eqPtr hp2 (bodyLo + q * (28 * d + 3)) vTblP aTblP ly hly0 hlyd hlynp
      hnw hLib_w h300 hLo0 hEq300 hEqEnd hHp12 hFGk
      (hmem _ (by omega) (by omega)) (hmem _ (by omega) (by omega))
      hEqk hRowsk kf (hBits_w _) (by dsimp [bodyLo]; omega) (by dsimp [bodyLo]; omega)
      (hreg _ _ (by decide) (by decide) (by decide) (tieKeep_reg k1 (by decide) rD))
      (hreg _ _ (by decide) (by decide) (by decide) (tieKeep_reg k1 (by decide) r2D))
      (hreg _ _ (by decide) (by decide) (by decide) (tieKeep_reg k1 (by decide) rS1))
      (hreg _ _ (by decide) (by decide) (by decide) (tieKeep_reg k1 (by decide) rS2))
      (hreg _ _ (by decide) (by decide) (by decide) (tieKeep_reg k1 (by decide) rS3))
      (hreg _ _ (by decide) (by decide) (by decide) (tieKeep_reg k1 (by decide) rFwd))
      (hreg _ _ (by decide) (by decide) (by decide) (tieKeep_reg k1 (by decide) rInv))
      (hreg _ _ (by decide) (by decide) (by decide) i_dp)
      (hreg _ _ (by decide) (by decide) (by decide) i_vt)
      (hreg _ _ (by decide) (by decide) (by decide) i_at) hkv hkh)
      fun wk' ⟨hh', hrow, hfb⟩ => ?_
    dsimp only [kf] at hfb
    have hsucc : bodyLo + q * (28 * d + 3) + (28 * d + 3) = bodyLo + (q + 1) * (28 * d + 3) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    refine ⟨(hfb _ (by decide) (by decide) (Or.inl (by dsimp [dvV]; omega))
        (Or.inl (by dsimp [dvV, bodyLo]; omega))).trans hkv,
      (hfb _ (by decide) (by decide) (Or.inl (by dsimp [dvVBnd]; omega))
        (Or.inl (by dsimp [dvVBnd, bodyLo]; omega))).trans hkb,
      hh'.trans hsucc, fun k hkq => ?_, fun x hx hn hrg => ?_⟩
    · by_cases heq : k.val = q
      · have : k = kf := Fin.ext heq; subst this
        exact tieDescRowOK_frame hrow (Nat.le_add_right _ _) (le_of_eq hsucc)
          (fun _ _ => rfl) (fun _ _ _ => rfl)
      · exact tieDescRowOK_frame (hprev k (by omega)) le_rfl (by omega)
          (fun t ht => hfb _ (by omega) (tie_nm300 hbcl300 (by omega))
            (Or.inl (by omega)) (Or.inl (by dsimp [bodyLo]; omega)))
          (fun x h1 h2 => hfb x (by dsimp [bodyLo] at h1; omega)
            (tie_nm300 hbcl300 (by dsimp [bodyLo] at h1; omega))
            (Or.inr (by dsimp [bodyLo] at h1; omega)) (Or.inl h2))
    · exact (hfb x hx (tie_nmsub (by decide) hn)
        (by rcases hrg with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
        (by rcases hrg with h | h <;>
          [exact Or.inl (by dsimp [bodyLo]; omega); exact Or.inr (by dsimp [bodyLo]; omega)])).trans
        (hfr x hx hn hrg)
  · have hlo_b : hpLo ≤ bodyLo := by have := tieLayout_hp1_eq ly; dsimp [bodyLo]; omega
    refine ⟨(hfr _ (by decide) (by decide) (Or.inl (by dsimp [dvDescPtr]; omega))).trans i_dp,
      hh.trans hhp3_eq, fun k => ?_, fun x hx hn hrg =>
        (hfr x hx (tie_nmsub (by decide) hn) hrg).trans (k1 x hx (tie_nmsub (by decide) hn))⟩
    exact tieDescRowOK_frame (hr k (lt_of_lt_of_eq k.isLt hnv)) hlo_b (le_of_eq hhp3_eq)
      (fun _ _ => rfl) (fun _ _ _ => rfl)

end TieExecP3

/-! ### §6: Full Composition `evalMemStmt_hBuildTie` -/

section TieMain

private def tieP2Clobs : List ℕ := dvTmpD :: dvCurFg :: buildFGFromListsClobs
private def tieP4Clobs : List ℕ := [dvP0, dvP1, dvP2] ++ allocAndExecFlatStepClobs

private lemma tie_clobs_sub_p0a : ∀ y ∈ tieP0aClobs, y ∈ buildTieClobs := by decide
private lemma tie_clobs_sub_p0b : ∀ y ∈ tieP0bClobs, y ∈ buildTieClobs := by decide
private lemma tie_clobs_sub_p1 : ∀ y ∈ tieP1Clobs, y ∈ buildTieClobs := by decide
private lemma tie_clobs_sub_p2 : ∀ y ∈ tieP2Clobs, y ∈ buildTieClobs := by decide
private lemma tie_clobs_sub_p3 : ∀ y ∈ tieP3Clobs, y ∈ buildTieClobs := by decide
private lemma tie_clobs_sub_p4 : ∀ y ∈ tieP4Clobs, y ∈ buildTieClobs := by decide

private lemma tie_p1_arcIn_all {cf : CanonCfg} {Rd : RestorationData} {b : Rd.G.Arc → ℕ}
    {eX : Fin cf.nX ≃ Rd.G.X} {ly : TieLayout} {wm : ℕ → ℕ}
    (hRows : ∀ k : Fin (cf.nX * Rd.G.d * 2 ^ Rd.L'), TieP1RowOK cf Rd b eX ly wm k)
    (e : Fin (cf.nX * Rd.G.d * 2 ^ Rd.L' + cf.nX * 2 ^ Rd.L' * 2 * (Rd.G.d * Rd.G.d))) :
    let cV1 := restNPosEquiv Rd eX
    let cA1 := restTArcEquiv Rd eX
    wm (ly.arcInP + 3 * e.val) = (cV1.symm ((Rd.tieShape b).src (cA1 e))).val ∧
    wm (ly.arcInP + 3 * e.val + 1) = (cV1.symm ((Rd.tieShape b).dst (cA1 e))).val ∧
    wm (ly.arcInP + 3 * e.val + 2) = (Rd.tieShape b).b (cA1 e) := by
  intro cV1 cA1
  cases he : cA1 e with
  | inl p =>
    let k := cV1.symm p
    have hev : e.val = k.val := by
      have := congrArg (fun z => (cA1.symm z).val) he
      rw [Equiv.symm_apply_apply, tie_restTArc_symm_inl] at this
      exact this
    have hk := (hRows k).arcExt
    have hpk : cV1 k = p := Equiv.apply_symm_apply _ _
    change wm (ly.arcInP + 3 * k.val) = k.val ∧
      wm (ly.arcInP + 3 * k.val + 1) = (cV1.symm (Rd.tDst (.inl (cV1 k)))).val ∧
      wm (ly.arcInP + 3 * k.val + 2) = (Rd.tieShape b).b (.inl (cV1 k)) at hk
    rw [hpk] at hk
    rw [hev]
    exact hk
  | inr t =>
    rcases t with ⟨⟨c, ⟨x, g'⟩⟩, ⟨v, h⟩⟩
    let p : Rd.NPos := ((x, v), g')
    let k := cV1.symm p
    have hpk : cV1 k = p := Equiv.apply_symm_apply _ _
    have hev : e.val = tieRowBase Rd eX c p + h.val := by
      have := congrArg (fun z => (cA1.symm z).val) he
      rw [Equiv.symm_apply_apply] at this
      exact this.trans (tie_arc_out_val Rd eX c p h)
    have hk := (hRows k).arcTie c h
    dsimp only at hk
    change wm (ly.arcInP + 3 * (tieRowBase Rd eX c (cV1 k) + h.val)) = k.val ∧
      wm (ly.arcInP + 3 * (tieRowBase Rd eX c (cV1 k) + h.val) + 1) =
        (cV1.symm (((cV1 k).1.1, h), (cV1 k).2)).val ∧
      wm (ly.arcInP + 3 * (tieRowBase Rd eX c (cV1 k) + h.val) + 2) =
        (Rd.tieShape b).b (.inr ((c, ((cV1 k).1.1, (cV1 k).2)), ((cV1 k).1.2, h))) at hk
    rw [hpk] at hk
    rw [hev]
    exact hk

private lemma tie_run_phase2 {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (cf : CanonCfg) (Rd : RestorationData) (b : Rd.G.Arc → ℕ) (eX : Fin cf.nX ≃ Rd.G.X)
    (hpLo : ℕ) (ly : TieLayout)
    (hd : ly.d = Rd.G.d) (hnp : ly.numPos = cf.nX * Rd.G.d * 2 ^ Rd.L')
    (h300 : 300 ≤ hpLo) (hLo0 : hpLo ≤ ly.hp0)
    (hdeg_h : ly.deg < 2 ^ (w - 1)) (hnp_h : ly.numPos < 2 ^ (w - 1))
    (h3A_h : 3 * ly.numA1 < 2 ^ (w - 1))
    (hHp2_w : ly.hp1 + (4 + 6 * ly.numPos + 9 * ly.numA1) < 2 ^ w)
    (hBits_w : ∀ p, (canonTieSlots Rd b).nBits p < 2 ^ w)
    (hRows : ∀ k : Fin (cf.nX * Rd.G.d * 2 ^ Rd.L'), TieP1RowOK cf Rd b eX ly wm k)
    (rP2 : wm dvP2 = ly.numPos) (rNA : wm dvCurOps2 = ly.numA1)
    (rWA : wm dvWorkA = ly.outHdrP) (rWB : wm dvWorkB = ly.inHdrP)
    (rWC : wm dvWorkC = ly.arcInP) (rHp : wm dvHeap = ly.hp1) :
    tieRuns w R A u Dc tieHPhase2
      (100 + buildFGFromListsCost ly.numPos ly.numA1 ly.deg w) wm
      (fun wm' => wm' dvTmpFg = ly.hp1 ∧ wm' dvCurFg = ly.hp1 ∧
        ly.hp1 + 4 ≤ wm' dvHeap ∧
        wm' dvHeap ≤ ly.hp1 + (4 + 6 * ly.numPos + 9 * ly.numA1) ∧
        FGMem wm' ly.hp1 (canonTieSlots Rd b) (restNPosEquiv Rd eX) (restTArcEquiv Rd eX)
          hpLo (wm' dvHeap) ∧
        ∀ x, 32 ≤ x → x ∉ tieP2Clobs → (x < ly.hp1 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8⟩ := tieLayout_ord ly
  have hperm : ly.permP = ly.hp0 := rfl
  have hna : cf.nX * Rd.G.d * 2 ^ Rd.L' + cf.nX * 2 ^ Rd.L' * 2 * (Rd.G.d * Rd.G.d) = ly.numA1 := by
    rw [tie_numA1_eq, ← hnp, ← hd]; rfl
  have hdeg_eq : 1 + 2 * Rd.G.d = ly.deg := by dsimp [TieLayout.deg]; rw [hd]
  let cV1 : Fin (cf.nX * Rd.G.d * 2 ^ Rd.L') ≃ (Rd.tieShape b).Pos := restNPosEquiv Rd eX
  have hsum_deg : ∑ k : Fin (cf.nX * Rd.G.d * 2 ^ Rd.L'),
      2 * ((canonTieSlots Rd b).outDeg (cV1 k) +
        (canonTieSlots Rd b).inDeg (cV1 k)) = 4 * ly.numA1 := by
    change ∑ _k : Fin (cf.nX * Rd.G.d * 2 ^ Rd.L'),
      2 * ((1 + 2 * Rd.G.d) + (1 + 2 * Rd.G.d)) = 4 * ly.numA1
    simp only [hdeg_eq, Finset.sum_const, Finset.card_fin, smul_eq_mul, ← hnp, TieLayout.numA1]
    ring
  have htot_eq : ly.hp1 + 4 + 5 * (cf.nX * Rd.G.d * 2 ^ Rd.L') +
      3 * (cf.nX * Rd.G.d * 2 ^ Rd.L' + cf.nX * 2 ^ Rd.L' * 2 * (Rd.G.d * Rd.G.d)) +
      cf.nX * Rd.G.d * 2 ^ Rd.L' +
      2 * (cf.nX * Rd.G.d * 2 ^ Rd.L' + cf.nX * 2 ^ Rd.L' * 2 * (Rd.G.d * Rd.G.d)) +
      ∑ k : Fin (cf.nX * Rd.G.d * 2 ^ Rd.L'),
        2 * ((canonTieSlots Rd b).outDeg (cV1 k) + (canonTieSlots Rd b).inDeg (cV1 k)) =
      ly.hp1 + (4 + 6 * ly.numPos + 9 * ly.numA1) := by
    rw [hsum_deg, hna, ← hnp]; ring
  refine tieRuns_le ?_ (le_of_eq (by ring :
    50 + (buildFGFromListsCost ly.numPos ly.numA1 ly.deg w + 50) =
      100 + buildFGFromListsCost ly.numPos ly.numA1 ly.deg w))
  dsimp only [tieHPhase2, mSeqList]
  refine tieRuns_bind hw (tie_a_v hw dvTmpD dvCurOps2 (by decide) rNA) fun w1 ⟨v1, f1⟩ => ?_
  have hRows1 : ∀ k, TieP1RowOK cf Rd b eX ly w1 k := fun k =>
    tieP1RowOK_frame_all (hRows k) (by omega) fun x hx =>
      f1 x (by omega) (by dsimp [dvTmpD]; omega)
  have hbfg : tieRuns w R A u Dc hBuildFGFromLists
      (buildFGFromListsCost ly.numPos ly.numA1 ly.deg w) w1
      (fun w2 => w2 dvTmpFg = ly.hp1 ∧ ly.hp1 + 4 ≤ w2 dvHeap ∧
        w2 dvHeap ≤ ly.hp1 + (4 + 6 * ly.numPos + 9 * ly.numA1) ∧
        FGMem w2 ly.hp1 (canonTieSlots Rd b) (restNPosEquiv Rd eX) (restTArcEquiv Rd eX)
          hpLo (w2 dvHeap) ∧
        ∀ x, 32 ≤ x → x ∉ buildFGFromListsClobs → (x < ly.hp1 ∨ w2 dvHeap ≤ x) → w2 x = w1 x) := by
    intro om rem hw1 hrem
    obtain ⟨w2, r2, he, hr, htf, _, _, hlo, hhi, hFG, _, _, hfr⟩ :=
      evalMemStmt_hBuildFGFromLists (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem)
        hw (canonTieSlots Rd b) cV1 (restTArcEquiv Rd eX) hw1
        ly.outHdrP ly.inHdrP ly.arcInP hpLo ly.hp1 ly.deg
        (fun k => ly.outBufP + k.val * ly.deg) (fun k => ly.inBufP + k.val * ly.deg)
        h300 (by omega) (by omega) (by rw [← hnp]; omega) (by omega) (by rw [← hnp]; omega)
        (by omega) (by rw [hna]; omega)
        (fun k => ⟨(hRows1 k).outHdr.1, (hRows1 k).outHdr.2.trans hdeg_eq.symm⟩)
        (fun k _ => by
          have hkg : k.val * ly.deg + ly.deg ≤ ly.numA1 :=
            tie_blk_le (lt_of_lt_of_eq k.isLt hnp.symm)
          exact ⟨by omega,
            by change ly.outBufP + k.val * ly.deg + (1 + 2 * Rd.G.d) ≤ ly.hp1; omega,
            (hRows1 k).outList⟩)
        (fun k => ⟨(hRows1 k).inHdr.1, (hRows1 k).inHdr.2.trans hdeg_eq.symm⟩)
        (fun k _ => by
          have hkg : k.val * ly.deg + ly.deg ≤ ly.numA1 :=
            tie_blk_le (lt_of_lt_of_eq k.isLt hnp.symm)
          exact ⟨by omega,
            by change ly.inBufP + k.val * ly.deg + (1 + 2 * Rd.G.d) ≤ ly.hp1; omega,
            (hRows1 k).inList⟩)
        (tie_p1_arcIn_all hRows1)
        (fun _ => ⟨le_of_eq hdeg_eq, le_of_eq hdeg_eq⟩)
        hdeg_h (hnp ▸ hnp_h) (by rwa [hna])
        (lt_of_eq_of_lt htot_eq hHp2_w) (fun k => hBits_w _)
        ((tie_fs f1 (by decide) rP2).trans hnp) (v1.trans hna.symm)
        (tie_fs f1 (by decide) rWA) (tie_fs f1 (by decide) rWB) (tie_fs f1 (by decide) rWC)
        (tie_fs f1 (by decide) rHp) (by rwa [hna, ← hnp])
    have hw2 := (evalMemStmt_props w R A u Dc (by clear he hr; omega)
      rem _ w1 om w2 om r2 he hw1).2
    have hhi' : w2 dvHeap ≤ ly.hp1 + (4 + 6 * ly.numPos + 9 * ly.numA1) :=
      le_of_le_of_eq hhi htot_eq
    rw [hna, ← hnp] at hr hlo
    have hlo' : ly.hp1 + 4 ≤ w2 dvHeap := by clear he hr; omega
    exact ⟨w2, r2, he, hr, hw2, htf, hlo', hhi', hFG, hfr⟩
  refine tieRuns_bind hw hbfg fun w2 ⟨htf, hlo, hhi, hFG, f2⟩ => ?_
  refine tieRuns_post (tie_a_v hw dvCurFg dvTmpFg (by decide) htf) fun w3 ⟨v3, f3⟩ => ?_
  have hhp3 : w3 dvHeap = w2 dvHeap := f3 _ (by decide) (by decide)
  refine ⟨tie_fs f3 (by decide) htf, v3, hhp3 ▸ hlo, hhp3 ▸ hhi, ?_, fun x hx hn hrg => ?_⟩
  · rw [hhp3]
    exact fgMem_frame hFG fun x h1 _ => f3 x (by omega) (by dsimp [dvCurFg]; omega)
  · rw [hhp3] at hrg
    exact (f3 x hx (tie_ne_nm (by decide) hn)).trans
      ((f2 x hx (tie_nmsub (by decide) hn) hrg).trans (f1 x hx (tie_ne_nm (by decide) hn)))

private lemma tie_run_phase4 {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (cf : CanonCfg) (Rd : RestorationData) (b : Rd.G.Arc → ℕ) (eX : Fin cf.nX ≃ Rd.G.X)
    (oldCV : Fin (cf.nX * 2 ^ cf.G.L) ≃ (laneShape Rd.G b).Pos)
    {lib : List TermCircuit} (libOffB : ℕ)
    (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib[libOffB + i]? = some (compileLib basicLib)[i])
    {F : (laneShape Rd.G b).Factors} (C : CanonSymFactors (laneCanonSlots Rd.G b) F lib)
    (srcOpsPtr descPtr hpLo hp3 maxArgs sumOldOps : ℕ)
    (hArgs2 : 2 ≤ maxArgs) (hArgsC : ∀ v, ∀ op ∈ (C.p v).ops, op.argsLen ≤ maxArgs)
    (hArgs_h : maxArgs < 2 ^ (w - 1))
    (hSumOps : ∑ v : Rd.G.Pos, (C.p v).ops.length ≤ sumOldOps)
    (h300 : 300 ≤ hpLo) (hLo3 : hpLo ≤ hp3)
    (hSrc300 : 300 ≤ srcOpsPtr) (hSrcEnd : srcOpsPtr + 4 * (cf.nX * 2 ^ cf.G.L) ≤ hp3)
    (hDesc300 : 300 ≤ descPtr) (hDescEnd : descPtr + 7 * (cf.nX * Rd.G.d * 2 ^ Rd.L') ≤ hp3)
    (hNumW_h : cf.nX * Rd.G.d * 2 ^ Rd.L' < 2 ^ (w - 1))
    (hOps : OpsArrMem wm srcOpsPtr (cf.nX * 2 ^ cf.G.L) oldCV C hpLo hp3)
    (hDesc : StepDescMem wm descPtr (cf.nX * Rd.G.d * 2 ^ Rd.L')
      (canonTieFlatStep Rd b lib 2 libOffB hLibOK hLibB) oldCV (restNPosEquiv Rd eX) hpLo hp3)
    (hWires : ∀ p,
      ((applyFlatStep (canonTieFlatStep Rd b lib 2 libOffB hLibOK hLibB)
        heqLib hLibOK C).p p).numIn +
      ((applyFlatStep (canonTieFlatStep Rd b lib 2 libOffB hLibOK hLibB)
        heqLib hLibOK C).p p).numHid < 2 ^ w)
    (hHp4_w : hp3 + 4 * (cf.nX * Rd.G.d * 2 ^ Rd.L') +
      (44 * Rd.G.d * (cf.nX * Rd.G.d * 2 ^ Rd.L') + (7 + 2 * maxArgs) * sumOldOps) < 2 ^ w)
    (rOps : wm dvCurOpsPtr = srcOpsPtr) (rDP : wm dvDescPtr = descPtr)
    (rNP : wm dvCurNumPos = cf.nX * Rd.G.d * 2 ^ Rd.L') (rHp : wm dvHeap = hp3) :
    let numV1 := cf.nX * Rd.G.d * 2 ^ Rd.L'
    let St1 := canonTieFlatStep Rd b lib 2 libOffB hLibOK hLibB
    let Cnext := applyFlatStep St1 heqLib hLibOK C
    tieRuns w R A u Dc tieHPhase4
      (150 + allocAndExecFlatStepCost numV1 numV1 (4 * Rd.G.d * numV1 + sumOldOps)
        maxArgs w (eC 2)) wm
      (fun wm' => wm' dvCurOpsPtr = hp3 ∧ hp3 + 4 * numV1 ≤ wm' dvHeap ∧
        wm' dvHeap ≤ hp3 + 4 * numV1 + (44 * Rd.G.d * numV1 + (7 + 2 * maxArgs) * sumOldOps) ∧
        OpsArrMem wm' (wm' dvCurOpsPtr) numV1 (restNPosEquiv Rd eX) Cnext hpLo (wm' dvHeap) ∧
        ∀ x, 32 ≤ x → x ∉ tieP4Clobs → (x < hp3 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro numV1 St1 Cnext
  obtain ⟨hsch, hsops, hsargs⟩ :=
    tie_apply_sums_le Rd b eX libOffB heqLib hLibOK hLibB C maxArgs sumOldOps hArgsC hSumOps
  let ac := allocAndExecFlatStepCost numV1 numV1 (4 * Rd.G.d * numV1 + sumOldOps) maxArgs w (eC 2)
  refine tieRuns_le ?_ (le_of_eq (by ring : 50 + (50 + (50 + ac)) = 150 + ac))
  dsimp only [tieHPhase4, mSeqList]
  refine tieRuns_bind hw (tie_a_v hw dvP0 dvCurOpsPtr (by decide) rOps) fun w1 ⟨v1, f1⟩ => ?_
  have k1 := tieKeep_step (tieKeep_refl [dvP0, dvP1, dvP2] wm) (by decide) f1
  refine tieRuns_bind hw (tie_a_v hw dvP1 dvDescPtr (by decide)
    (tieKeep_reg k1 (by decide) rDP)) fun w2 ⟨v2, f2⟩ => ?_
  have k2 := tieKeep_step k1 (by decide) f2
  refine tieRuns_bind hw (tie_a_v hw dvP2 dvCurNumPos (by decide)
    (tieKeep_reg k2 (by decide) rNP)) fun w3 ⟨v3, f3⟩ => ?_
  have k3 := tieKeep_step k2 (by decide) f3
  have hhi3 : ∀ x, 300 ≤ x → w3 x = wm x := fun x hx =>
    k3 x (by omega) (tie_nm300 (by decide) hx)
  have hOps3 := opsArrMem_frame oldCV hOps
    (fun x h1 _ => hhi3 x (by omega)) (fun x h1 _ => hhi3 x (by omega))
  have hDesc3 := stepDescMem_frame (sh' := Rd.tieShape b) (descPtr := descPtr) (hpLo := hpLo)
    oldCV (restNPosEquiv Rd eX) hDesc
    (fun x h1 _ => hhi3 x (by omega)) (fun x h1 _ => hhi3 x (by omega))
  have hArgsK : ∀ p, ∀ op ∈ (St1.pK p).ops, op.argsLen ≤ maxArgs := fun p op hop => by
    rw [tie_pK_ops_argsLen Rd b lib 2 libOffB hLibOK hLibB p op hop]; exact hArgs2
  have hac_le : allocAndExecFlatStepCost numV1
      (∑ k : Fin numV1, (St1.children (restNPosEquiv Rd eX k)).length)
      (∑ k : Fin numV1, (Cnext.p (restNPosEquiv Rd eX k)).ops.length) maxArgs w (eC 2) ≤ ac :=
    tie_allocExecCost_mono le_rfl (le_of_eq hsch) hsops le_rfl le_rfl
  intro om rem hw3 hrem
  have h512 := tie_512 hw
  obtain ⟨w4, r4, he, hr, hco, hlo, hhi, hOps4, f4⟩ :=
    evalMemStmt_hAllocAndRunExecFlatStep (R := R) (A := A) (u := u) (Dc := Dc)
      (om := om) (rem := rem) hw (eC 2) 2 heqLib hLibOK C St1 oldCV (restNPosEquiv Rd eX)
      srcOpsPtr descPtr hpLo hp3 hp3 maxArgs (by decide) trivial hArgsC hArgsK hArgs_h
      h300 hLo3 le_rfl hSrc300 hSrcEnd hDesc300 hDescEnd (by omega) hOps3 hDesc3 hNumW_h hWires
      (lt_of_le_of_lt (Nat.add_le_add_left hsargs _) hHp4_w) hw3
      (tie_fs f3 (by decide) (tie_fs f2 (by decide) v1)) (tie_fs f3 (by decide) v2) v3
      (tieKeep_reg k3 (by decide) rHp)
      (fun _ _ => ⟨trivial, evalHExpr_const (by omega)⟩) (le_trans hac_le hrem)
  have hw4 := (evalMemStmt_props w R A u Dc (by clear he; omega) rem _ w3 om w4 om r4 he hw3).2
  refine ⟨w4, r4, he, le_trans (Nat.sub_le_sub_left hac_le rem) hr, hw4, hco, hlo,
    le_trans hhi (Nat.add_le_add_left hsargs _),
    opsArrMem_mono (sh := Rd.tieShape b) (restNPosEquiv Rd eX)
      (le_trans hLo3 (Nat.le_add_right _ _)) le_rfl hOps4,
    fun x hx hn hrg => (f4 x hx (tie_nmsub (by decide) hn) hrg).trans
      (k3 x hx (tie_nmsub (by decide) hn))⟩

/-- Correctness, cost, heap, and frame theorem for `hBuildTie` (`canonTieFlatStep`,
`canonRest` Move 1). -/
lemma evalMemStmt_hBuildTie {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (EB : ExplicitLaneSymBlockParams) (cf : CanonCfg) (L' : ℕ)
    (hd : cf.G.d = 2 ^ EB.kD) (hL : cf.G.L = EB.kD + L') (b : cf.G.Arc → ℕ)
    {lib : List TermCircuit} (libOffB : ℕ)
    (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib[libOffB + i]? = some (compileLib basicLib)[i])
    {F : LaneFactors cf.G b}
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
    (hpLo hp0 eqPtr sumOldOps maxArgs : ℕ)
    {wm om : ℕ → ℕ}
    (hL_w : cf.G.L < w) (hLibOff_w : libOffB + 2 < 2 ^ w)
    (hArgs2 : 2 ≤ maxArgs) (hArgsC : ∀ v, ∀ op ∈ (C.p v).ops, op.argsLen ≤ maxArgs)
    (hArgs_half : maxArgs < 2 ^ (w - 1))
    (hSumOps : ∑ v : cf.G.Pos, (C.p v).ops.length ≤ sumOldOps)
    (h300 : 300 ≤ hpLo)
    (hEq300 : 300 ≤ eqPtr) (hEqEnd : eqPtr + canonEquivSize EB.kD EB.s₀ ≤ hp0)
    (hS : SymGraphMem wm cf b C hpLo) (hEq : CanonEquivMemOK EB eqPtr wm)
    (hEqPtr : wm dvEqTblPtr = eqPtr) (hHp : wm dvHeap = hp0)
    (hWires :
      let Rd := restData EB.kD L' (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg cf.G ⟨hd, hL⟩
      let St1 := canonTieFlatStep Rd b lib 2 libOffB hLibOK hLibB
      ∀ p, ((applyFlatStep St1 heqLib hLibOK C).p p).numIn +
        ((applyFlatStep St1 heqLib hLibOK C).p p).numHid < 2 ^ w)
    (hHpEnd : hp0 + buildTieHeapSz EB.kD (cf.nX * 2 ^ cf.G.L) sumOldOps maxArgs < 2 ^ w)
    (hwm : ∀ a, wm a < 2 ^ w)
    {rem : ℕ}
    (hrem : buildTieCost EB.kD (cf.nX * 2 ^ cf.G.L) sumOldOps maxArgs w ≤ rem) :
    let Rd := restData EB.kD L' (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg cf.G ⟨hd, hL⟩
    let St1 := canonTieFlatStep Rd b lib 2 libOffB hLibOK hLibB
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hBuildTie EB.kD libOffB) wm om rem = some (wm', om, rem') ∧
      rem - buildTieCost EB.kD (cf.nX * 2 ^ cf.G.L) sumOldOps maxArgs w ≤ rem' ∧
      FGMem wm' (wm' dvCurFg) (canonTieSlots Rd b)
        (restNPosEquiv Rd cf.eX) (restTArcEquiv Rd cf.eX) hpLo (wm' dvHeap) ∧
      (300 ≤ wm' dvCurOpsPtr ∧
        wm' dvCurOpsPtr + 4 * (cf.nX * Rd.G.d * 2 ^ L') ≤ wm' dvHeap) ∧
      OpsArrMem (sh := Rd.tieShape b) wm' (wm' dvCurOpsPtr) (cf.nX * Rd.G.d * 2 ^ L')
        (restNPosEquiv Rd cf.eX) (applyFlatStep St1 heqLib hLibOK C) hpLo (wm' dvHeap) ∧
      SymGraphGeomMem wm' cf b hpLo (wm' dvHeap) ∧
      (hp0 ≤ wm' dvHeap ∧
        wm' dvHeap ≤ hp0 + buildTieHeapSz EB.kD (cf.nX * 2 ^ cf.G.L) sumOldOps maxArgs) ∧
      (∀ x, 32 ≤ x → x ∉ buildTieClobs → (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) ∧
      (∀ a, wm' a < 2 ^ w) := by
  intro Rd St1
  set n := EB.kD
  set d := 2 ^ n
  set numPos := cf.nX * 2 ^ cf.G.L
  let ly : TieLayout := ⟨hp0, d, numPos⟩
  have hly0 : ly.hp0 = hp0 := rfl
  have hlynp : ly.numPos = numPos := rfl
  have hcsz : canonEquivSize EB.kD EB.s₀ = canonEquivSize n EB.s₀ := rfl
  have hnv : cf.nX * cf.G.d * 2 ^ L' = numPos := tie_numV1_eq cf hd hL
  have hG0 : SymGraphGeomMem wm cf b hpLo hp0 := tie_geom_of_symGraph hS hHp
  set srcOpsP := wm dvCurOpsPtr
  have hSrc_lo : hpLo ≤ srcOpsP :=
    le_trans hS.2.2.2.2.1 (le_trans (Nat.le_add_right _ _)
      (le_trans hS.2.2.2.2.2.1 (le_trans (Nat.le_add_right _ _) hS.2.2.2.2.2.2.1)))
  have hSrc_end : srcOpsP + 4 * numPos ≤ hp0 := hHp ▸ hS.2.2.2.2.2.2.2.1
  have hLo0 : hpLo ≤ hp0 := le_trans hSrc_lo (le_trans (Nat.le_add_right _ _) hSrc_end)
  have hOps0 : OpsArrMem (sh := laneShape cf.G b) wm srcOpsP numPos (canonPosEquiv cf)
      C hpLo hp0 :=
    opsArrMem_mono (sh := laneShape cf.G b) (canonPosEquiv cf)
      (le_trans hSrc_lo (Nat.le_add_right srcOpsP (4 * numPos)))
      (le_of_eq hHp) (symGraphMem_to_opsArrMem hS)
  have hsz_split :
      (d + numPos * (11 + 11 * d)) +
      (4 + 6 * numPos + 9 * ly.numA1) +
      numPos * (10 + 28 * d) +
      (4 * numPos + (44 * d * numPos + (7 + 2 * maxArgs) * sumOldOps)) + 3 * d =
      buildTieHeapSz n numPos sumOldOps maxArgs := by
    dsimp only [buildTieHeapSz, ly, TieLayout.numA1, TieLayout.deg, d]; ring
  have hhp1_eq : ly.hp1 = hp0 + d + numPos * (11 + 11 * d) := tieLayout_hp1_eq ly
  have hhalf := tie_pow_half hw
  have hdeg_h : ly.deg < 2 ^ (w - 1) := by dsimp only [ly, TieLayout.deg]; omega
  have hnp_h : numPos < 2 ^ (w - 1) := by omega
  have h3A_h : 3 * ly.numA1 < 2 ^ (w - 1) := by omega
  have heq_sz : 8 + 2 * d ≤ canonEquivSize n EB.s₀ := by dsimp only [canonEquivSize, d]; omega
  have hBits_w : ∀ p, (canonTieSlots Rd b).nBits p < 2 ^ w := fun p =>
    lt_of_le_of_lt (Nat.le_add_right _ _) (hWires p)
  have h54 : ∀ s, 54 ≤ s → s ≤ 59 → s ∉ buildTieClobs := fun s h1 h2 hm => by
    have := buildTieClobs_allowed s hm; omega
  have hrun : tieRuns w R A u Dc (hBuildTie n libOffB)
      (buildTieCost n numPos sumOldOps maxArgs w) wm
      (fun wm' =>
        FGMem wm' (wm' dvCurFg) (canonTieSlots Rd b)
          (restNPosEquiv Rd cf.eX) (restTArcEquiv Rd cf.eX) hpLo (wm' dvHeap) ∧
        (300 ≤ wm' dvCurOpsPtr ∧
          wm' dvCurOpsPtr + 4 * (cf.nX * Rd.G.d * 2 ^ L') ≤ wm' dvHeap) ∧
        OpsArrMem (sh := Rd.tieShape b) wm' (wm' dvCurOpsPtr) (cf.nX * Rd.G.d * 2 ^ L')
          (restNPosEquiv Rd cf.eX) (applyFlatStep St1 heqLib hLibOK C) hpLo (wm' dvHeap) ∧
        SymGraphGeomMem wm' cf b hpLo (wm' dvHeap) ∧
        (hp0 ≤ wm' dvHeap ∧
          wm' dvHeap ≤ hp0 + buildTieHeapSz n numPos sumOldOps maxArgs) ∧
        ∀ x, 32 ≤ x → x ∉ buildTieClobs → (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
    have hcost : (180 * d + 1000) + ((200 * w + 1700) +
        ((200 + numPos * (tieP1BodyCost d w + 200)) +
        ((100 + buildFGFromListsCost numPos ly.numA1 ly.deg w) +
        (((70 * w + 600) + (200 + numPos * (tieP3BodyCost d w + 200))) +
        (150 + allocAndExecFlatStepCost numPos numPos (4 * d * numPos + sumOldOps)
          maxArgs w (eC 2)))))) ≤ buildTieCost n numPos sumOldOps maxArgs w := by
      dsimp only [buildTieCost, ly, TieLayout.numA1, TieLayout.deg, d]
      let c1 := numPos * (tieP1BodyCost (2 ^ n) w + 200)
      let c2 := buildFGFromListsCost numPos (numPos * (1 + 2 * 2 ^ n)) (1 + 2 * 2 ^ n) w
      let c3 := numPos * (tieP3BodyCost (2 ^ n) w + 200)
      let c4 := allocAndExecFlatStepCost numPos numPos (4 * 2 ^ n * numPos + sumOldOps)
        maxArgs w (eC 2)
      have hc0 : 180 * 2 ^ n + 270 * w + 3950 ≤ 180 * 2 ^ n + 300 * w + 4200 :=
        Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right w (by decide)) _) (by decide)
      calc (180 * 2 ^ n + 1000) + ((200 * w + 1700) + ((200 + c1) + ((100 + c2) +
            (((70 * w + 600) + (200 + c3)) + (150 + c4)))))
          = (180 * 2 ^ n + 270 * w + 3950) + c1 + c2 + c3 + c4 := by ring
        _ ≤ (180 * 2 ^ n + 300 * w + 4200) + c1 + c2 + c3 + c4 :=
            Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
              (Nat.add_le_add_right hc0 _) _) _) _
    refine tieRuns_le ?_ hcost; clear hcost
    dsimp only [hBuildTie, mSeqList]
    -- Phase 0a
    refine tieRuns_bind hw (tie_run_p0a hw n L' cf.G.L hp0 eqPtr numPos hL hL_w
      (by omega) (by omega) (by dsimp [ly, TieLayout.deg] at hdeg_h; omega) (by omega)
      hHp hG0.2.2.1 (hG0.2.1.trans hd) hG0.2.2.2.1 hEqPtr)
      fun w1 ⟨a_s0, a_hp, a_lp, a_mk, a_2d, a_dg, a_fw, a_iv, a_p2, a_perm, f1⟩ => ?_
    have h1_np : w1 dvCurNumPos = numPos :=
      (f1 _ (by decide) (by decide) (Or.inl (by dsimp [dvCurNumPos]; omega))).trans hG0.2.2.2.1
    -- Phase 0b
    refine tieRuns_bind hw (tie_run_p0b hw n ly rfl (by omega) (by omega) h1_np a_hp)
      fun w2 ⟨b_na, b_s1, b_s2, b_s3, b_s4, b_s5, b_wa, b_wb, b_wc, b_hp, k2⟩ => ?_
    have f02 : ∀ x, 32 ≤ x → x ∉ tieP0aClobs → x ∉ tieP0bClobs →
        (x < hp0 ∨ hp0 + d ≤ x) → w2 x = wm x := fun x hx h1 h2 hr =>
      (k2 x hx h2).trans (f1 x hx h1 hr)
    have hR0 : TieP0Regs ly L' eqPtr w2 :=
      ⟨tieKeep_reg k2 (by decide) a_s0, b_s1, b_s2, b_s3, b_s4, b_s5, b_wa, b_wb, b_wc, b_hp,
        tieKeep_reg k2 (by decide) a_lp, tieKeep_reg k2 (by decide) a_mk,
        tieKeep_reg k2 (by decide) a_2d, tieKeep_reg k2 (by decide) a_dg,
        tieKeep_reg k2 (by decide) a_fw, tieKeep_reg k2 (by decide) a_iv,
        tieKeep_reg k2 (by decide) a_p2, b_na⟩
    have hG2 : SymGraphGeomMem w2 cf b hpLo hp0 :=
      tie_geom_frame hG0 le_rfl
        (fun s h1 h2 => f02 s (by omega) (tie_nmsub tie_clobs_sub_p0a (h54 s h1 h2))
          (tie_nmsub tie_clobs_sub_p0b (h54 s h1 h2)) (Or.inl (by omega)))
        (fun x h1 h2 => f02 x (by omega) (tie_nm300 (by decide) (by omega))
          (tie_nm300 (by decide) (by omega)) (Or.inl h2))
    have hEq2 : CanonEquivMemOK EB eqPtr w2 :=
      canonEquivMemOK_frame hEq fun x h1 h2 =>
        f02 x (by omega) (tie_nm300 (by decide) (by omega))
          (tie_nm300 (by decide) (by omega)) (Or.inl (by omega))
    have hPerm2 : ∀ r : Fin d, w2 (ly.permP + r.val) = ((tieFinPerm n).symm r).val :=
      fun r => tieKeep_mem k2 (by decide) (by dsimp [ly, TieLayout.permP]; omega) (a_perm r)
    -- Pass 1
    refine tieRuns_bind hw (tie_run_pass1 hw EB cf L' hd hL b hpLo hp0 eqPtr ly rfl rfl rfl
      hL_w h300 hLo0 hEq300 hEqEnd hdeg_h (by omega) hG2 hEq2 hPerm2 hR0 hBits_w)
      fun w3 ⟨hRows3, f3⟩ => ?_
    have hR0_3 : TieP0Regs ly L' eqPtr w3 :=
      tieP0Regs_frame hR0 (by decide) fun x h1 h2 hn =>
        f3 x h1 hn (Or.inl (by dsimp [ly, TieLayout.blkP]; omega))
    -- Phase 2
    refine tieRuns_bind hw (tie_run_phase2 hw cf Rd b cf.eX hpLo ly hd.symm hnv.symm
      h300 hLo0 hdeg_h hnp_h h3A_h (by omega) hBits_w hRows3
      hR0_3.rP2 hR0_3.rNA hR0_3.outH hR0_3.inH hR0_3.arcI hR0_3.hp)
      fun w4 ⟨d_tf, d_cf, d_lo, d_hi, hFG4, f4⟩ => ?_
    set hp2 := w4 dvHeap
    have r34 : ∀ s val, 32 ≤ s → s < 300 → s ∉ tieP2Clobs → w3 s = val → w4 s = val :=
      fun s _ h1 h2 hn hv0 => (f4 s h1 hn (Or.inl (by omega))).trans hv0
    have m34 : ∀ x, 300 ≤ x → x < ly.hp1 → w4 x = w3 x := fun x h1 h2 =>
      f4 x (by omega) (tie_nm300 (by decide) h1) (Or.inl h2)
    have hEq4 : CanonEquivMemOK EB eqPtr w4 :=
      canonEquivMemOK_frame hEq2 fun x h1 h2 =>
        (m34 x (by omega) (by omega)).trans
          (f3 x (by omega) (tie_nm300 (by decide) (by omega))
            (Or.inl (by dsimp [ly, TieLayout.blkP]; omega)))
    have hRows4 : ∀ q : Fin (cf.nX * cf.G.d * 2 ^ L'), TieP1RowOK cf Rd b cf.eX ly w4 q :=
      fun q => tieP1RowOK_frame_lt (hRows3 q) hd.symm hnv.symm (by omega) m34
    have h4_np : w4 dvCurNumPos = numPos :=
      r34 _ _ (by decide) (by decide) (by decide)
        ((f3 _ (by decide) (by decide)
          (Or.inl (by dsimp [dvCurNumPos, ly, TieLayout.blkP]; omega))).trans hG2.2.2.2.1)
    have h4_d : w4 dvCurD = d :=
      r34 _ _ (by decide) (by decide) (by decide)
        ((f3 _ (by decide) (by decide)
          (Or.inl (by dsimp [dvCurD, ly, TieLayout.blkP]; omega))).trans (hG2.2.1.trans hd))
    -- Phase 3
    refine tieRuns_bind hw (tie_run_pass3 hw EB cf L' hd hL b libOffB hLibOK hLibB
      hpLo hp0 eqPtr hp2 ly rfl rfl rfl (by omega) hLibOff_w h300 hLo0 hEq300 hEqEnd
      (by omega) (by change hp2 + numPos * (10 + 28 * d) < 2 ^ w; omega)
      hFG4 hEq4 hRows4 hBits_w h4_np h4_d
      (r34 _ _ (by decide) (by decide) (by decide) hR0_3.rTwoD)
      (r34 _ _ (by decide) (by decide) (by decide) hR0_3.blk)
      (r34 _ _ (by decide) (by decide) (by decide) hR0_3.old)
      (r34 _ _ (by decide) (by decide) (by decide) hR0_3.inLo)
      (r34 _ _ (by decide) (by decide) (by decide) hR0_3.rFwd)
      (r34 _ _ (by decide) (by decide) (by decide) hR0_3.rInv) d_tf rfl)
      fun w5 ⟨e_dp, e_hp, hDesc5, f5⟩ => ?_
    set hp3 := hp2 + numPos * (10 + 28 * d)
    have f05_lt : ∀ x, 300 ≤ x → x < hp0 → w5 x = wm x := fun x h1 h2 =>
      (f5 x (by omega) (tie_nm300 (by decide) h1) (Or.inl (by omega))).trans
        ((m34 x h1 (by omega)).trans
          ((f3 x (by omega) (tie_nm300 (by decide) h1)
            (Or.inl (by dsimp [ly, TieLayout.blkP]; omega))).trans
            (f02 x (by omega) (tie_nm300 (by decide) h1) (tie_nm300 (by decide) h1) (Or.inl h2))))
    have hOps5 : OpsArrMem (sh := laneShape cf.G b) w5 srcOpsP numPos (canonPosEquiv cf)
        C hpLo hp3 :=
      opsArrMem_mono (sh := laneShape cf.G b) (canonPosEquiv cf) le_rfl (by omega)
        (opsArrMem_frame (sh := laneShape cf.G b) (canonPosEquiv cf) hOps0
          (fun x h1 h2 => f05_lt x (by omega) (by omega))
          (fun x h1 h2 => f05_lt x (by omega) h2))
    have h5_ops : w5 dvCurOpsPtr = srcOpsP :=
      (f5 _ (by decide) (by decide) (Or.inl (by dsimp [dvCurOpsPtr]; omega))).trans
        ((f4 _ (by decide) (by decide) (Or.inl (by dsimp [dvCurOpsPtr]; omega))).trans
          ((f3 _ (by decide) (by decide)
            (Or.inl (by dsimp [dvCurOpsPtr, ly, TieLayout.blkP]; omega))).trans
            (f02 _ (by decide) (by decide) (by decide)
              (Or.inl (by dsimp [dvCurOpsPtr]; omega)))))
    have h5_np : w5 dvCurNumPos = cf.nX * Rd.G.d * 2 ^ L' :=
      ((f5 _ (by decide) (by decide) (Or.inl (by dsimp [dvCurNumPos]; omega))).trans h4_np).trans
        hnv.symm
    have h7_le : 7 * numPos ≤ numPos * (10 + 28 * d) := by
      rw [Nat.mul_comm 7]; exact Nat.mul_le_mul_left numPos (by omega)
    -- Phase 4
    have hp4 := tie_run_phase4 (R := R) (A := A) (u := u) (Dc := Dc) hw cf Rd b cf.eX
      (canonPosEquiv cf) libOffB heqLib hLibOK hLibB C srcOpsP hp2 hpLo hp3 maxArgs sumOldOps
      hArgs2 hArgsC hArgs_half hSumOps h300 (by omega) (by omega) (by omega) (by omega)
      (by change hp2 + 7 * (cf.nX * cf.G.d * 2 ^ L') ≤ hp3; rw [hnv]; omega)
      (by change cf.nX * cf.G.d * 2 ^ L' < _; rwa [hnv]) hOps5 hDesc5 hWires
      (by change hp3 + 4 * (cf.nX * cf.G.d * 2 ^ L') +
            (44 * cf.G.d * (cf.nX * cf.G.d * 2 ^ L') + _) < 2 ^ w
          rw [hnv, hd]; omega)
      h5_ops e_dp h5_np e_hp
    dsimp only at hp4
    have hp4_cost : 150 + allocAndExecFlatStepCost (cf.nX * Rd.G.d * 2 ^ Rd.L')
        (cf.nX * Rd.G.d * 2 ^ Rd.L')
        (4 * Rd.G.d * (cf.nX * Rd.G.d * 2 ^ Rd.L') + sumOldOps) maxArgs w (eC 2) =
        150 + allocAndExecFlatStepCost numPos numPos (4 * d * numPos + sumOldOps)
          maxArgs w (eC 2) := by
      change 150 + allocAndExecFlatStepCost (cf.nX * cf.G.d * 2 ^ L')
        (cf.nX * cf.G.d * 2 ^ L')
        (4 * cf.G.d * (cf.nX * cf.G.d * 2 ^ L') + sumOldOps) maxArgs w (eC 2) = _
      rw [hnv, hd]
    rw [hp4_cost] at hp4
    refine tieRuns_post hp4 fun w6 ⟨g_co, g_lo, g_hi, hOps6, f6⟩ => ?_
    have g_hi' : w6 dvHeap ≤ hp3 + 4 * numPos +
        (44 * d * numPos + (7 + 2 * maxArgs) * sumOldOps) := by
      change w6 dvHeap ≤ hp3 + 4 * (cf.nX * cf.G.d * 2 ^ L') +
        (44 * cf.G.d * (cf.nX * cf.G.d * 2 ^ L') + _) at g_hi
      rwa [hnv, hd] at g_hi
    have h6_cf : w6 dvCurFg = ly.hp1 :=
      (f6 _ (by decide) (by decide) (Or.inl (by dsimp [dvCurFg]; omega))).trans
        ((f5 _ (by decide) (by decide) (Or.inl (by dsimp [dvCurFg]; omega))).trans d_cf)
    have hFG6 : FGMem w6 (w6 dvCurFg) (canonTieSlots Rd b)
        (restNPosEquiv Rd cf.eX) (restTArcEquiv Rd cf.eX) hpLo (w6 dvHeap) := by
      rw [h6_cf]
      refine fgMem_mono le_rfl (by omega) (fgMem_frame hFG4 fun x h1 h2 => ?_)
      exact (f6 x (by omega) (tie_nm300 (by decide) (by omega)) (Or.inl (by omega))).trans
        (f5 x (by omega) (tie_nm300 (by decide) (by omega)) (Or.inl h2))
    have f06 : ∀ x, 32 ≤ x → x ∉ buildTieClobs → (x < hp0 ∨ w6 dvHeap ≤ x) → w6 x = wm x := by
      intro x hx hn hrg
      exact (f6 x hx (tie_nmsub tie_clobs_sub_p4 hn)
          (by rcases hrg with h | h <;> [exact Or.inl (by omega); exact Or.inr h])).trans
        ((f5 x hx (tie_nmsub tie_clobs_sub_p3 hn)
          (by rcases hrg with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])).trans
        ((f4 x hx (tie_nmsub tie_clobs_sub_p2 hn)
          (by rcases hrg with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])).trans
        ((f3 x hx (tie_nmsub tie_clobs_sub_p1 hn)
          (by rcases hrg with h | h <;>
            [exact Or.inl (by dsimp [ly, TieLayout.blkP]; omega); exact Or.inr (by omega)])).trans
          (f02 x hx (tie_nmsub tie_clobs_sub_p0a hn) (tie_nmsub tie_clobs_sub_p0b hn)
            (by rcases hrg with h | h <;> [exact Or.inl h; exact Or.inr (by omega)])))))
    have hcl300 : ∀ y ∈ buildTieClobs, y < 300 := fun y hy => by
      have := (buildTieClobs_bounds y hy).2; omega
    have hG6 : SymGraphGeomMem w6 cf b hpLo (w6 dvHeap) :=
      tie_geom_frame hG0 (by omega)
        (fun s h1 h2 => f06 s (by omega) (h54 s h1 h2) (Or.inl (by omega)))
        (fun x h1 h2 => f06 x (by omega) (tie_nm300 hcl300 (by omega)) (Or.inl h2))
    exact ⟨hFG6, ⟨by omega, by rw [g_co]; exact g_lo⟩, hOps6, hG6, ⟨by omega, by omega⟩, f06⟩
  obtain ⟨wm', rem', he, hr, hw', h1, h2, h3, h4, h5, h6⟩ := hrun om rem hwm hrem
  exact ⟨wm', rem', he, hr, h1, h2, h3, h4, h5, h6, hw'⟩

end TieMain

end Superlinear.CompressionBridge
