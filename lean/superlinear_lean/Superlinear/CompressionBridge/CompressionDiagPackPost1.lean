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

public import Superlinear.CompressionBridge.CompressionDiagPackPost1b

/-!
# Compression-to-Diag `canonPack` Post-Substitution Builders (Part 1: `hBuildPackSt6Params`)

Re-exports `CompressionDiagPackPost1b` (and transitively `CompressionDiagPackPost1a`:
`hBuildPackLayout`, `hBuildPackSt7Params`, and `hBuildPackSt6Params` definitions and static
checks) and proves `evalMemStmt_hBuildPackSt6Params` matching `evalMemStmt_hBuildMerge` for
`canonPackSt6`. Callers only need to import this module.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge
open PackPost1Aux

section MemStmtDiag

/-! #### §6b: `packSt6FillRoleTbl` -/

private noncomputable def pp1_roleEntry {w : ℕ} (C : pp1_St6Ctx w) (k : C.P.Key) : List ℕ :=
  let cB := canonPackedNewBaseEquiv C.P C.cf.eX
  [(cB.symm (canonRoleBase C.P C.ℓ k 4)).val, vecToNat (canonRoleOff C.P C.ℓ k 4),
    (cB.symm (canonRoleBase C.P C.ℓ k 5)).val, vecToNat (canonRoleOff C.P C.ℓ k 5)]

private noncomputable def pp1_roleQList {w : ℕ} (C : pp1_St6Ctx w)
    (ix : Fin C.nX) (h₀ : Fin C.cf.G.d) (j₀ : Fin C.J) (q : ℕ) : List ℕ :=
  if hq : q < C.Q then
    pp1_roleEntry C (C.cf.eX ix, h₀, canonTagEquiv C.m j₀, ⟨q, hq⟩)
  else []

private noncomputable def pp1_roleJList {w : ℕ} (C : pp1_St6Ctx w)
    (ix : Fin C.nX) (h₀ : Fin C.cf.G.d) (j : ℕ) : List ℕ :=
  if hj : j < C.J then (List.range C.Q).flatMap (pp1_roleQList C ix h₀ ⟨j, hj⟩) else []

private noncomputable def pp1_roleHList {w : ℕ} (C : pp1_St6Ctx w)
    (ix : Fin C.nX) (h : ℕ) : List ℕ :=
  if hh : h < C.cf.G.d then (List.range C.J).flatMap (pp1_roleJList C ix ⟨h, hh⟩) else []

private noncomputable def pp1_roleXList {w : ℕ} (C : pp1_St6Ctx w) (i : ℕ) : List ℕ :=
  if hi : i < C.nX then (List.range C.d).flatMap (pp1_roleHList C ⟨i, hi⟩) else []

private noncomputable def pp1_roleAllList {w : ℕ} (C : pp1_St6Ctx w) : List ℕ :=
  (List.range C.nX).flatMap (pp1_roleXList C)

private lemma pp1_roleJList_len {w : ℕ} (C : pp1_St6Ctx w)
    (ix : Fin C.nX) (h₀ : Fin C.cf.G.d) {j : ℕ} (hj : j < C.J) :
    (pp1_roleJList C ix h₀ j).length = C.Q * 4 := by
  dsimp only [pp1_roleJList]; rw [dif_pos hj]
  exact pp1_flatMap_const_len 4 _ C.Q fun q hq => by
    dsimp only [pp1_roleQList]; rw [dif_pos hq]; rfl

private lemma pp1_roleHList_len {w : ℕ} (C : pp1_St6Ctx w)
    (ix : Fin C.nX) {h : ℕ} (hh : h < C.d) :
    (pp1_roleHList C ix h).length = C.J * (C.Q * 4) := by
  have hhd : h < C.cf.G.d := hh.trans_eq C.hd.symm
  dsimp only [pp1_roleHList]; rw [dif_pos hhd]
  exact pp1_flatMap_const_len _ _ C.J fun j hj => pp1_roleJList_len C ix ⟨h, hhd⟩ hj

private lemma pp1_roleXList_len {w : ℕ} (C : pp1_St6Ctx w) {i : ℕ} (hi : i < C.nX) :
    (pp1_roleXList C i).length = C.d * (C.J * (C.Q * 4)) := by
  dsimp only [pp1_roleXList]; rw [dif_pos hi]
  exact pp1_flatMap_const_len _ _ C.d fun h hh => pp1_roleHList_len C ⟨i, hi⟩ hh

private lemma pp1_roleAllList_len {w : ℕ} (C : pp1_St6Ctx w) :
    (pp1_roleAllList C).length = 4 * (C.nX * C.d * C.J * C.Q) := by
  dsimp only [pp1_roleAllList]
  rw [pp1_flatMap_const_len _ _ C.nX fun i hi => pp1_roleXList_len C hi]; ring

private def pp1_RTblOK {w : ℕ} (C : pp1_St6Ctx w) (wm : ℕ → ℕ) : Prop :=
  ∀ (ix : Fin C.nX) (h₀ : Fin C.cf.G.d) (j₀ : Fin C.J) (q : Fin C.Q),
    let cB := canonPackedNewBaseEquiv C.P C.cf.eX
    let k : C.P.Key := (C.cf.eX ix, h₀, canonTagEquiv C.m j₀, q)
    let base := C.rP + 4 * (((ix.val * C.d + h₀.val) * C.J + j₀.val) * C.Q + q.val)
    wm (base + 0) = (cB.symm (canonRoleBase C.P C.ℓ k 4)).val ∧
    wm (base + 1) = vecToNat (canonRoleOff C.P C.ℓ k 4) ∧
    wm (base + 2) = (cB.symm (canonRoleBase C.P C.ℓ k 5)).val ∧
    wm (base + 3) = vecToNat (canonRoleOff C.P C.ℓ k 5)

private lemma pp1_RTblOK.frame {w : ℕ} {C : pp1_St6Ctx w} {wm wm' : ℕ → ℕ}
    (h : pp1_RTblOK C wm) (hf : ∀ x, C.rP ≤ x → x < C.rawP → wm' x = wm x) :
    pp1_RTblOK C wm' := fun ix h₀ j₀ q => by
  have hlt : ((ix.val * C.d + h₀.val) * C.J + j₀.val) * C.Q + q.val <
      C.nX * C.d * C.J * C.Q := packPost1_mul_add_lt (packPost1_mul_add_lt
    (packPost1_mul_add_lt ix.isLt (h₀.isLt.trans_eq C.hd)) j₀.isLt) q.isLt
  have hr : C.rP + 4 * (C.nX * C.d * C.J * C.Q) = C.rawP := rfl
  obtain ⟨r0, r1, r2, r3⟩ := h ix h₀ j₀ q
  exact ⟨(hf _ (by omega) (by omega)).trans r0, (hf _ (by omega) (by omega)).trans r1,
    (hf _ (by omega) (by omega)).trans r2, (hf _ (by omega) (by omega)).trans r3⟩

private lemma pp1_RTblOK.of_writes {w : ℕ} {C : pp1_St6Ctx w} {wm : ℕ → ℕ}
    (hwr : pp1_writesList wm C.rP (pp1_roleAllList C)) : pp1_RTblOK C wm := fun ix h₀ j₀ q => by
  have hhd : h₀.val < C.d := h₀.isLt.trans_eq C.hd
  let k : C.P.Key := (C.cf.eX ix, h₀, canonTagEquiv C.m j₀, q)
  have hget : ∀ r (hr : r < 4),
      wm (C.rP + 4 * (((ix.val * C.d + h₀.val) * C.J + j₀.val) * C.Q + q.val) + r) =
        (pp1_roleEntry C k)[r] := by
    intro r hr
    have l1 := packPost1_mul_add_lt q.isLt hr
    have l2 := packPost1_mul_add_lt j₀.isLt l1
    have l3 := packPost1_mul_add_lt hhd l2
    have l4 := packPost1_mul_add_lt ix.isLt l3
    have hidx : C.rP + (ix.val * (C.d * (C.J * (C.Q * 4))) +
        (h₀.val * (C.J * (C.Q * 4)) + (j₀.val * (C.Q * 4) + (q.val * 4 + r)))) =
        C.rP + 4 * (((ix.val * C.d + h₀.val) * C.J + j₀.val) * C.Q + q.val) + r := by ring
    rw [← hidx, hwr _ (by
      rw [pp1_roleAllList_len, show 4 * (C.nX * C.d * C.J * C.Q) =
        C.nX * (C.d * (C.J * (C.Q * 4))) by ring]; exact l4)]
    dsimp only [pp1_roleAllList]
    refine (pp1_flatMap_const_get _ (pp1_roleXList C) C.nX
      (fun _ hi => pp1_roleXList_len C hi) ix.val ix.isLt _ l3).trans ?_
    simp only [pp1_roleXList, dif_pos ix.isLt]
    refine (pp1_flatMap_const_get _ (pp1_roleHList C ix) C.d
      (fun _ hh => pp1_roleHList_len C ix hh) h₀.val hhd _ l2).trans ?_
    simp only [pp1_roleHList, dif_pos h₀.isLt]
    refine (pp1_flatMap_const_get _ (pp1_roleJList C ix h₀) C.J
      (fun _ hj => pp1_roleJList_len C ix h₀ hj) j₀.val j₀.isLt _ l1).trans ?_
    simp only [pp1_roleJList, dif_pos j₀.isLt]
    refine (pp1_flatMap_const_get 4 (pp1_roleQList C ix h₀ j₀) C.Q
      (fun _ hq => by dsimp only [pp1_roleQList]; rw [dif_pos hq]; rfl)
      q.val q.isLt r hr).trans ?_
    simp only [pp1_roleQList, dif_pos q.isLt, k]; rfl
  exact ⟨hget 0 (by decide), hget 1 (by decide), hget 2 (by decide), hget 3 (by decide)⟩

private def pp1_roleQClobs : List ℕ := [dvTmp1, dvTmp2, dvScore0] ++ pp1_phClobs
private def pp1_roleJClobs : List ℕ :=
  [dvNewOpPtr, dvTmpA, dvTmpB, dvE, dvEBnd] ++ pp1_roleQClobs
private def pp1_roleHClobs : List ℕ :=
  [dvOpNArgs, dvOpArgs, dvNewArgs, dvQ, dvQBnd] ++ pp1_roleJClobs
private def pp1_roleXClobs : List ℕ := [dvOpCkt, dvJ, dvJBnd] ++ pp1_roleHClobs
private def pp1_roleClobs : List ℕ := dvOpX :: dvI :: dvIBnd :: pp1_roleXClobs

private def pp1_roleQCost (m w : ℕ) : ℕ := 66 * w + 1630 + pp1_posHostCost m w
private def pp1_roleJCost (m w : ℕ) : ℕ := 1230 + lanePackQ (2 ^ m) * (pp1_roleQCost m w + 174)
private def pp1_roleHCost (m w : ℕ) : ℕ :=
  66 * w + 1240 + lanePackJ (2 ^ m) * (pp1_roleJCost m w + 174)
private def pp1_roleXCost (m w : ℕ) : ℕ := 300 + 2 ^ m * (pp1_roleHCost m w + 174)
private def pp1_roleCost (m nX w : ℕ) : ℕ := 200 + nX * (pp1_roleXCost m w + 174)

private lemma pp1_emits_roleQ {w R A u : ℕ} {Dc : ℕ → ℕ} (C : pp1_St6Ctx w)
    {wm : ℕ → ℕ} {p0 : ℕ} (ix : Fin C.nX) (h₀ : Fin C.cf.G.d) (j₀ : Fin C.J) (q : Fin C.Q)
    (hwm : ∀ a, wm a < 2 ^ w) (hS : pp1_St6State C wm) (hCD : pp1_CDTblOK C wm)
    (hI : wm dvI = ix.val) (hE : wm dvE = q.val)
    (hNP : wm dvNewOpPtr = (h₀.val * 2 ^ (C.m + 2)) ^^^
      ((j₀.val ^^^ vecToNat (C.P.phi (C.cf.eX ix))) * 2 ^ (2 * C.m + 2)))
    (hTA : wm dvTmpA = ((canonPackedNewBaseEquiv C.P C.cf.eX).symm
      (C.P.bundleA (C.cf.eX ix, h₀, canonTagEquiv C.m j₀, 0)).1).val)
    (hTB : wm dvTmpB = ((canonPackedNewBaseEquiv C.P C.cf.eX).symm
      (C.P.bundleB (C.cf.eX ix, h₀, canonTagEquiv C.m j₀, 0)).1).val)
    (hNA : wm dvNewArgs = vecToNat (C.P.bundleB (C.cf.eX ix, h₀, canonTagEquiv C.m j₀, 0)).2)
    (hp : wm dvOpX = p0) (hp300 : 300 ≤ p0) (hp_hi : p0 + 4 < 2 ^ w) :
    pp1_Emits w R A u Dc (packSt6RoleQ C.m) dvOpX pp1_roleQClobs (pp1_roleQCost C.m w)
      wm p0 (pp1_roleEntry C (C.cf.eX ix, h₀, canonTagEquiv C.m j₀, q)) := by
  let x := C.cf.eX ix
  let jt := canonTagEquiv C.m j₀
  let β : C.P.Bundle := (x, h₀, jt, 0)
  let γ : C.P.Piece := (β, q)
  let cB := canonPackedNewBaseEquiv C.P C.cf.eX
  let iy := C.cf.eX.symm (canonDOld C.P γ).1
  let lw := (canonDOld C.P γ).2
  have hdo := pp1_canonDOld_zero C.P C.cf.eX x h₀ jt q
  have hjt : vecToNat jt = j₀.val := pp1_tag_val C.m j₀
  have hch := C.chain
  have hlt := packPost1_mul_add_lt ix.isLt q.isLt
  have hcd_end : C.cdP + 2 * (C.nX * C.Q) = C.rP := rfl
  have hcd_300 : 300 ≤ C.cdP := by omega
  have haddr_300 : 300 ≤ C.cdP + 2 * (ix.val * C.Q + q.val) := by omega
  dsimp only [packSt6RoleQ, mSeqList]
  apply pp1_eb_start
  refine pp1_ea C.hw hwm (by decide)
    (fun _ r => packPost1_a_mul_c C.hw dvTmp1 dvI C.Q r (by decide) hwm hI C.Q_half (by omega))
    fun w1 m1 v1 f1 => ?_
  refine pp1_ea C.hw m1 (by decide)
    (fun _ r => packPost1_a_add_v C.hw dvTmp1 dvTmp1 dvE r (by decide) (by decide) m1 v1
      (by (rw [f1, hE]) <;> decide) (by omega)) fun w2 m2 v2 f2 => ?_
  refine pp1_ea C.hw m2 (by decide)
    (fun _ r => packPost1_a_add_v C.hw dvTmp1 dvTmp1 dvTmp1 r (by decide) (by decide) m2
      v2 v2 (by omega)) fun w3 m3 v3 f3 => ?_
  have v3' : w3 dvTmp1 = 2 * (ix.val * C.Q + q.val) := by rw [v3]; omega
  refine pp1_ea C.hw m3 (by decide)
    (fun _ r => packPost1_a_add_v C.hw dvTmp1 dvCopPtr dvTmp1 r (by decide) (by decide) m3
      (by (rw [f3, f2, f1, hS.cdp]) <;> decide) v3' (by omega)) fun w4 m4 v4 f4 => ?_
  have hCD4 : pp1_CDTblOK C w4 := hCD.frame fun a ha _ =>
    (pp1_fr1_hp f4 (by decide) (le_trans hcd_300 ha)).trans
      ((pp1_fr1_hp f3 (by decide) (le_trans hcd_300 ha)).trans
        ((pp1_fr1_hp f2 (by decide) (le_trans hcd_300 ha)).trans
          (pp1_fr1_hp f1 (by decide) (le_trans hcd_300 ha))))
  refine pp1_ea C.hw m4 (by decide)
    (fun _ r => packPost1_a_load_add_c C.hw dvTmp2 dvTmp1 1 r (by decide) m4 v4
      (packPost1_ge32 haddr_300) (by omega) (hCD4 ix q).2) fun w5 m5 v5 f5 => ?_
  have hcd0 : w5 (C.cdP + 2 * (ix.val * C.Q + q.val)) = iy.val :=
    (pp1_fr1_hp f5 (by decide) haddr_300).trans ((hCD4 ix q).1.trans hdo.1.symm)
  refine pp1_ea C.hw m5 (by decide)
    (fun _ r => packPost1_a_load_v C.hw dvTmp1 dvTmp1 r (by decide) m5
      (by (rw [f5, v4]) <;> decide) (packPost1_ge32 haddr_300) hcd0) fun w6 m6 v6 f6 => ?_
  refine pp1_ea C.hw m6 (by decide)
    (fun _ r => packPost1_a_xor_v C.hw dvTmp2 dvTmp2 dvNewOpPtr r (by decide) (by decide) m6
      (by (rw [f6, v5]) <;> decide)
      (by (rw [f6, f5, f4, f3, f2, f1, hNP]) <;> decide)) fun w7 m7 v7 f7 => ?_
  have v7' : w7 dvTmp2 = vecToNat lw := by
    have h2 : vecToNat lw =
        (pp1_cdPair C.P C.cf.eX x (canonCD C.P (x, canonZeroSlot C.P, 0, 0) q)).2 ^^^
          ((h₀.val * 2 ^ (C.m + 2)) ^^^
            ((vecToNat jt ^^^ vecToNat (C.P.phi x)) * 2 ^ (2 * C.m + 2))) := hdo.2
    rw [v7, h2, hjt]
  have hS7 := ((((((hS.fr1 (by decide) f1).fr1 (by decide) f2).fr1 (by decide) f3).fr1
    (by decide) f4).fr1 (by decide) f5).fr1 (by decide) f6).fr1 (by decide) f7
  refine pp1_eb_run C.hw m7 (by decide)
    (pp1_runs_posHost C iy lw m7 hS7.inp (by (rw [f7, v6]) <;> decide) v7')
    fun w8 m8 ⟨v8a, v8g⟩ f8 => ?_
  have hdh : C.P.baseHost C.ℓ (Sum.inr (Sum.inl (C.cf.eX iy, lw))) = canonDHost C.P C.ℓ γ := by
    dsimp only [iy, lw]; rw [Equiv.apply_symm_apply, ← pp1_canonDHost_eq_baseHost]
  rw [hdh] at v8a v8g
  refine pp1_ea C.hw m8 (by decide)
    (fun _ r => packPost1_a_c C.hw dvScore0 0 r m8 (Nat.two_pow_pos w)) fun w9 m9 v9 f9 => ?_
  have hlay9 : w9 dvLayoutL = if C.ℓ then 1 else 0 :=
    ((hS7.fr_cl (by decide) f8).fr1 (by decide) f9).inp.lay
  have hp9 : w9 dvOpX = p0 := by
    (rw [f9, f8, f7, f6, f5, f4, f3, f2, f1, hp]) <;> decide
  have hTA9 : w9 dvTmpA = (cB.symm (C.P.bundleA β).1).val := by
    (rw [f9, f8, f7, f6, f5, f4, f3, f2, f1, hTA]) <;> decide
  have hTB9 : w9 dvTmpB = (cB.symm (C.P.bundleB β).1).val := by
    (rw [f9, f8, f7, f6, f5, f4, f3, f2, f1, hTB]) <;> decide
  have hNA9 : w9 dvNewArgs = vecToNat (C.P.bundleB β).2 := by
    (rw [f9, f8, f7, f6, f5, f4, f3, f2, f1, hNA]) <;> decide
  have hA2_9 : w9 dvAcc2 = (cB.symm (canonDHost C.P C.ℓ γ).1).val := by
    (rw [f9, v8a]) <;> decide
  have hT4_9 : w9 dvTmp4 = vecToNat (canonDHost C.P C.ℓ γ).2 := by
    (rw [f9, v8g]) <;> decide
  have hlist : (if (if C.ℓ then 1 else 0) = 0 then
      [(cB.symm (C.P.bundleA β).1).val, 0] ++
        [(cB.symm (canonDHost C.P C.ℓ γ).1).val, vecToNat (canonDHost C.P C.ℓ γ).2]
    else
      [(cB.symm (canonDHost C.P C.ℓ γ).1).val, vecToNat (canonDHost C.P C.ℓ γ).2] ++
        [(cB.symm (C.P.bundleB β).1).val, vecToNat (C.P.bundleB β).2]) =
      pp1_roleEntry C (x, h₀, jt, q) := by
    dsimp only [pp1_roleEntry, canonRoleBase, canonRoleOff, canonRoleHost, LanePackSetup.pieceOf]
    cases hℓ : C.ℓ
    · simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
      change [_, 0, _, _] = [_, vecToNat (0 : Fin C.L'' → ZMod 2), _, _]
      rw [pp1_vecToNat_zero]; rfl
    · simp only [↓reduceIte, one_ne_zero, List.cons_append, List.nil_append]; rfl
  refine pp1_eb_eq hlist (pp1_eb_if C.hw (by decide) m9 hlay9 ?_ ?_)
  · intro _ w10 m10 f10
    refine pp1_eb_end (cl1 := []) (pp1_emits_seq C.hw (by decide) (by decide) hp300 m10
      (pp1_emits_2 C.hw (by decide) (by decide) (by decide) m10
        ((f10 _ (by decide)).trans hp9) ((f10 _ (by decide)).trans hTA9)
        ((f10 _ (by decide)).trans v9) hp300 (by omega))
      (fun w11 m11 hc11 f11 => pp1_emits_2 C.hw (by decide) (by decide) (by decide) m11 hc11
        (pp1_em_slot f11 hp300 (by decide) ((f10 _ (by decide)).trans hA2_9))
        (pp1_em_slot f11 hp300 (by decide) ((f10 _ (by decide)).trans hT4_9))
        (by omega) hp_hi)) (by decide)
      (by dsimp only [pp1_roleQCost]; exact le_of_eq (by ring)) rfl
  · intro _ w10 m10 f10
    refine pp1_eb_end (cl1 := []) (pp1_emits_seq C.hw (by decide) (by decide) hp300 m10
      (pp1_emits_2 C.hw (by decide) (by decide) (by decide) m10
        ((f10 _ (by decide)).trans hp9) ((f10 _ (by decide)).trans hA2_9)
        ((f10 _ (by decide)).trans hT4_9) hp300 (by omega))
      (fun w11 m11 hc11 f11 => pp1_emits_2 C.hw (by decide) (by decide) (by decide) m11 hc11
        (pp1_em_slot f11 hp300 (by decide) ((f10 _ (by decide)).trans hTB9))
        (pp1_em_slot f11 hp300 (by decide) ((f10 _ (by decide)).trans hNA9))
        (by omega) hp_hi)) (by decide)
      (by dsimp only [pp1_roleQCost]; exact le_of_eq (by ring)) rfl

private lemma pp1_emits_roleJ {w R A u : ℕ} {Dc : ℕ → ℕ} (C : pp1_St6Ctx w)
    {wm : ℕ → ℕ} {p0 : ℕ} (ix : Fin C.nX) (h₀ : Fin C.cf.G.d) (j₀ : Fin C.J)
    (hwm : ∀ a, wm a < 2 ^ w) (hS : pp1_St6State C wm) (hCD : pp1_CDTblOK C wm)
    (hI : wm dvI = ix.val) (hJ : wm dvJ = h₀.val) (hQ : wm dvQ = j₀.val)
    (hPhi : wm dvOpCkt = vecToNat (C.P.phi (C.cf.eX ix)))
    (hDst : wm dvOpNArgs = (C.cf.eX.symm (C.cf.G.dst (C.cf.eX ix, h₀))).val)
    (hDJ : wm dvOpArgs = vecToNat (C.P.displParts (C.cf.eX ix, h₀)).2.2.1)
    (hDG : wm dvNewArgs = vecToNat (C.P.displParts (C.cf.eX ix, h₀)).2.2.2)
    (hp : wm dvOpX = p0) (hp_lo : C.rP ≤ p0)
    (hp_hi : p0 + (pp1_roleJList C ix h₀ j₀.val).length < 2 ^ w) :
    pp1_Emits w R A u Dc (packSt6RoleJ C.m) dvOpX pp1_roleJClobs (pp1_roleJCost C.m w)
      wm p0 (pp1_roleJList C ix h₀ j₀.val) := by
  have hch := C.chain
  have hcd_300 : 300 ≤ C.cdP := by omega
  have hp_hp0 : C.hp0 ≤ p0 := by omega
  have hp300 : 300 ≤ p0 := by omega
  have hhd : h₀.val < C.d := h₀.isLt.trans_eq C.hd
  have hphi_lt : vecToNat (C.P.phi (C.cf.eX ix)) < C.J := pp1_tag_vec_lt _
  have hdJ_lt : vecToNat (C.P.displParts (C.cf.eX ix, h₀)).2.2.1 < C.J := pp1_tag_vec_lt _
  have hs_w : h₀.val * 2 ^ (C.m + 2) < 2 ^ w := lt_trans (C.s_shl_lt hhd) C.two_pow_L_w
  have hj_w : (j₀.val ^^^ vecToNat (C.P.phi (C.cf.eX ix))) * 2 ^ (2 * C.m + 2) < 2 ^ w :=
    lt_trans (C.j_shl_lt (pp1_xor_lt_J j₀.isLt hphi_lt)) C.two_pow_L_w
  dsimp only [pp1_roleJList] at hp_hi ⊢; rw [dif_pos j₀.isLt] at hp_hi ⊢
  dsimp only [packSt6RoleJ, mSeqList]
  apply pp1_eb_start
  refine pp1_ea C.hw hwm (by decide)
    (fun _ r => packPost1_a_shl_c C.hw dvTmp1 dvJ (C.m + 2) r (by decide) hwm hJ
      C.bits_w.2.2.2.1 hs_w) fun w1 m1 v1 f1 => ?_
  refine pp1_ea C.hw m1 (by decide)
    (fun _ r => packPost1_a_xor_v C.hw dvTmp2 dvQ dvOpCkt r (by decide) (by decide) m1
      (by (rw [f1, hQ]) <;> decide) (by (rw [f1, hPhi]) <;> decide)) fun w2 m2 v2 f2 => ?_
  refine pp1_ea C.hw m2 (by decide)
    (fun _ r => packPost1_a_shl_c C.hw dvTmp2 dvTmp2 (2 * C.m + 2) r (by decide) m2 v2
      C.bits_w.2.2.1 hj_w) fun w3 m3 v3 f3 => ?_
  refine pp1_ea C.hw m3 (by decide)
    (fun _ r => packPost1_a_xor_v C.hw dvNewOpPtr dvTmp1 dvTmp2 r (by decide) (by decide) m3
      (by (rw [f3, f2, v1]) <;> decide) v3) fun w4 m4 v4 f4 => ?_
  refine pp1_eb_run C.hw m4 (by decide)
    (pp1_runs_mkBase C (by decide) (by decide) (by decide) (by decide) m4
      (by (rw [f4, f3, f2, f1, hI]) <;> decide)
      (by (rw [f4, f3, f2, f1, hQ]) <;> decide) ix.isLt j₀.isLt) fun w5 m5 v5 f5 => ?_
  refine pp1_ea C.hw m5 (by decide)
    (fun _ r => packPost1_a_xor_v C.hw dvTmp1 dvQ dvOpArgs r (by decide) (by decide) m5
      (by (rw [f5, f4, f3, f2, f1, hQ]) <;> decide)
      (by (rw [f5, f4, f3, f2, f1, hDJ]) <;> decide)) fun w6 m6 v6 f6 => ?_
  refine pp1_eb_run C.hw m6 (by decide)
    (pp1_runs_mkBase C (by decide) (by decide) (by decide) (by decide) m6
      (by (rw [f6, f5, f4, f3, f2, f1, hDst]) <;> decide) v6
      (C.cf.eX.symm _).isLt (pp1_xor_lt_J j₀.isLt hdJ_lt)) fun w7 m7 v7 f7 => ?_
  have hS7 := ((((((hS.fr1 (by decide) f1).fr1 (by decide) f2).fr1 (by decide) f3).fr1
    (by decide) f4).fr_cl (by decide) f5).fr1 (by decide) f6).fr_cl (by decide) f7
  have hCD7 : pp1_CDTblOK C w7 := hCD.frame fun a ha _ =>
    have h3 := le_trans hcd_300 ha
    (pp1_fr_cl_hp f7 (by decide) h3).trans ((pp1_fr1_hp f6 (by decide) h3).trans
      ((pp1_fr_cl_hp f5 (by decide) h3).trans ((pp1_fr1_hp f4 (by decide) h3).trans
        ((pp1_fr1_hp f3 (by decide) h3).trans ((pp1_fr1_hp f2 (by decide) h3).trans
          (pp1_fr1_hp f1 (by decide) h3))))))
  have hI7 : w7 dvI = ix.val := by (rw [f7, f6, f5, f4, f3, f2, f1, hI]) <;> decide
  have hNP7 : w7 dvNewOpPtr = _ := (by (rw [f7, f6, f5, v4]) <;> decide : w7 dvNewOpPtr =
    (h₀.val * 2 ^ (C.m + 2)) ^^^
      ((j₀.val ^^^ vecToNat (C.P.phi (C.cf.eX ix))) * 2 ^ (2 * C.m + 2)))
  have hTA7 : w7 dvTmpA = ((canonPackedNewBaseEquiv C.P C.cf.eX).symm
      (C.P.bundleA (C.cf.eX ix, h₀, canonTagEquiv C.m j₀, 0)).1).val := by
    have : w7 dvTmpA = ix.val * C.J + j₀.val := by (rw [f7, f6, v5]) <;> decide
    rw [this, canonPackedNewBaseEquiv_symm_val]
    dsimp only [LanePackSetup.bundleA]
    rw [Equiv.symm_apply_apply]
    change ix.val * C.J + j₀.val =
      ix.val * C.J + ((canonTagEquiv C.m).symm (canonTagEquiv C.m j₀)).val
    rw [Equiv.symm_apply_apply]
  have hTB7 : w7 dvTmpB = ((canonPackedNewBaseEquiv C.P C.cf.eX).symm
      (C.P.bundleB (C.cf.eX ix, h₀, canonTagEquiv C.m j₀, 0)).1).val := by
    let dJ0 : LaneTag (2 ^ C.m) := (C.P.displParts (C.cf.eX ix, h₀)).2.2.1
    rw [v7, canonPackedNewBaseEquiv_symm_val, canonTagEquiv_symm_val]
    change (C.cf.eX.symm (C.cf.G.dst (C.cf.eX ix, h₀))).val * C.J + (j₀.val ^^^ vecToNat dJ0) =
      (C.cf.eX.symm (C.cf.G.dst (C.cf.eX ix, h₀))).val * C.J +
        vecToNat (canonTagEquiv C.m j₀ + dJ0)
    rw [pp1_vecToNat_add, pp1_tag_val]
  have hNA7 : w7 dvNewArgs =
      vecToNat (C.P.bundleB (C.cf.eX ix, h₀, canonTagEquiv C.m j₀, 0)).2 := by
    have : w7 dvNewArgs = vecToNat (C.P.displParts (C.cf.eX ix, h₀)).2.2.2 := by
      (rw [f7, f6, f5, f4, f3, f2, f1, hDG]) <;> decide
    rw [this]; dsimp only [LanePackSetup.bundleB]; rw [zero_add]
  exact pp1_eb_end (pp1_emits_for0_c C.hw dvE dvEBnd dvOpX C.Q (packSt6RoleQ C.m)
    pp1_roleQClobs (pp1_roleQCost C.m w) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (pp1_st6_nso_roleQ C.m) (pp1_roleQList C ix h₀ j₀) m7
    (by (rw [f7, f6, f5, f4, f3, f2, f1, hp]) <;> decide) hp300 C.Q_w
    (fun k hk wk mwk hkv hkp hkle hkf => by
      dsimp only [pp1_roleQList] at hkle ⊢; rw [dif_pos hk] at hkle ⊢
      exact pp1_emits_roleQ C ix h₀ j₀ ⟨k, hk⟩ mwk
        (hS7.fr_em hp_hp0 (by decide) (by decide) hkf)
        (hCD7.frame fun a ha1 ha2 => pp1_em_hp hkf (by decide) (by decide)
          (le_trans hcd_300 ha1) (Or.inl (lt_of_lt_of_le ha2 hp_lo)))
        (pp1_em_slot hkf hp300 (by decide) hI7) hkv
        (pp1_em_slot hkf hp300 (by decide) hNP7) (pp1_em_slot hkf hp300 (by decide) hTA7)
        (pp1_em_slot hkf hp300 (by decide) hTB7) (pp1_em_slot hkf hp300 (by decide) hNA7)
        hkp (le_trans hp300 (Nat.le_add_right _ _)) (lt_of_le_of_lt hkle hp_hi)))
    (by decide) (by dsimp only [pp1_roleJCost]; exact le_of_eq (by ring)) rfl

private lemma pp1_emits_roleH {w R A u : ℕ} {Dc : ℕ → ℕ} (C : pp1_St6Ctx w)
    {wm : ℕ → ℕ} {p0 h : ℕ} (ix : Fin C.nX) (hh : h < C.d)
    (hwm : ∀ a, wm a < 2 ^ w) (hS : pp1_St6State C wm) (hCD : pp1_CDTblOK C wm)
    (hI : wm dvI = ix.val) (hJ : wm dvJ = h)
    (hPhi : wm dvOpCkt = vecToNat (C.P.phi (C.cf.eX ix)))
    (hp : wm dvOpX = p0) (hp_lo : C.rP ≤ p0)
    (hp_hi : p0 + (pp1_roleHList C ix h).length < 2 ^ w) :
    pp1_Emits w R A u Dc (packSt6RoleH C.m) dvOpX pp1_roleHClobs (pp1_roleHCost C.m w)
      wm p0 (pp1_roleHList C ix h) := by
  have hhd : h < C.cf.G.d := hh.trans_eq C.hd.symm
  let h₀ : Fin C.cf.G.d := ⟨h, hhd⟩
  have hch := C.chain
  have hcd_300 : 300 ≤ C.cdP := by omega
  have hp_hp0 : C.hp0 ≤ p0 := by omega
  have hp300 : 300 ≤ p0 := by omega
  have heb := C.entry_bounds ix.isLt hh
  dsimp only [pp1_roleHList] at hp_hi ⊢; rw [dif_pos hhd] at hp_hi ⊢
  dsimp only [packSt6RoleH, mSeqList]
  apply pp1_eb_start
  refine pp1_eb_run C.hw hwm (by decide)
    (pp1_runs_setEntry C (by decide) (by decide) (by decide) (by decide) (by decide)
      hwm hS.inp.gp hI hJ ix.isLt hh) fun w1 m1 v1 f1 => ?_
  have hS1 := hS.fr_cl (by decide) f1
  refine pp1_ea C.hw m1 (by decide)
    (fun _ r => packPost1_a_load_v C.hw dvOpNArgs dvTmp1 r (by decide) m1 v1
      (packPost1_ge32 heb.1) (hS1.inp.gt_d ix h₀).1) fun w2 m2 v2 f2 => ?_
  have hS2 := hS1.fr1 (by decide) f2
  refine pp1_ea C.hw m2 (by decide)
    (fun _ r => packPost1_a_load_add_c C.hw dvTmp1 dvTmp1 2 r (by decide) m2
      (by (rw [f2, v1]) <;> decide) (packPost1_ge32 heb.1) (by omega)
      (hS2.inp.gt_d ix h₀).2.1) fun w3 m3 v3 f3 => ?_
  refine pp1_eb_run C.hw m3 (by decide)
    (pp1_runs_extTag C (by decide) (by decide) m3 v3) fun w4 m4 v4 f4 => ?_
  refine pp1_ea C.hw m4 (by decide)
    (fun _ r => packPost1_a_shr_c C.hw dvNewArgs dvTmp1 (lanePackBits C.m) r (by decide) m4
      (by (rw [f4, v3]) <;> decide) C.bits_w.2.1) fun w5 m5 v5 f5 => ?_
  have hS5 := ((hS2.fr1 (by decide) f3).fr_cl (by decide) f4).fr1 (by decide) f5
  have hCD5 : pp1_CDTblOK C w5 := hCD.frame fun a ha _ =>
    have h3 := le_trans hcd_300 ha
    (pp1_fr1_hp f5 (by decide) h3).trans ((pp1_fr_cl_hp f4 (by decide) h3).trans
      ((pp1_fr1_hp f3 (by decide) h3).trans ((pp1_fr1_hp f2 (by decide) h3).trans
        (pp1_fr_cl_hp f1 (by decide) h3))))
  have hI5 : w5 dvI = ix.val := by (rw [f5, f4, f3, f2, f1, hI]) <;> decide
  have hJ5 : w5 dvJ = h₀.val := by (rw [f5, f4, f3, f2, f1, hJ]) <;> decide
  have hP5 : w5 dvOpCkt = vecToNat (C.P.phi (C.cf.eX ix)) := by
    (rw [f5, f4, f3, f2, f1, hPhi]) <;> decide
  have hD5 : w5 dvOpNArgs = (C.cf.eX.symm (C.cf.G.dst (C.cf.eX ix, h₀))).val := by
    (rw [f5, f4, f3, v2]) <;> decide
  have hDJ5 : w5 dvOpArgs = vecToNat (C.P.displParts (C.cf.eX ix, h₀)).2.2.1 :=
    (f5 _ (by decide) (by decide)).trans (v4.trans (pp1_laneEquiv_j C.P _).symm)
  have hDG5 : w5 dvNewArgs = vecToNat (C.P.displParts (C.cf.eX ix, h₀)).2.2.2 :=
    v5.trans (pp1_laneEquiv_g C.P _).symm
  exact pp1_eb_end (pp1_emits_for0_c C.hw dvQ dvQBnd dvOpX C.J (packSt6RoleJ C.m)
    pp1_roleJClobs (pp1_roleJCost C.m w) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (pp1_st6_nso_roleJ C.m) (pp1_roleJList C ix h₀) m5
    (by (rw [f5, f4, f3, f2, f1, hp]) <;> decide) hp300 C.J_w
    (fun k hk wk mwk hkv hkp hkle hkf =>
      pp1_emits_roleJ C ix h₀ ⟨k, hk⟩ mwk (hS5.fr_em hp_hp0 (by decide) (by decide) hkf)
        (hCD5.frame fun a ha1 ha2 => pp1_em_hp hkf (by decide) (by decide)
          (le_trans hcd_300 ha1) (Or.inl (lt_of_lt_of_le ha2 hp_lo)))
        (pp1_em_slot hkf hp300 (by decide) hI5) (pp1_em_slot hkf hp300 (by decide) hJ5)
        hkv (pp1_em_slot hkf hp300 (by decide) hP5) (pp1_em_slot hkf hp300 (by decide) hD5)
        (pp1_em_slot hkf hp300 (by decide) hDJ5) (pp1_em_slot hkf hp300 (by decide) hDG5)
        hkp (le_trans hp_lo (Nat.le_add_right _ _)) (lt_of_le_of_lt hkle hp_hi)))
    (by decide) (by dsimp only [pp1_roleHCost]; exact le_of_eq (by ring)) rfl

private lemma pp1_emits_roleX {w R A u : ℕ} {Dc : ℕ → ℕ} (C : pp1_St6Ctx w)
    {wm : ℕ → ℕ} {p0 : ℕ} (ix : Fin C.nX)
    (hwm : ∀ a, wm a < 2 ^ w) (hS : pp1_St6State C wm) (hCD : pp1_CDTblOK C wm)
    (hI : wm dvI = ix.val) (hp : wm dvOpX = p0) (hp_lo : C.rP ≤ p0)
    (hp_hi : p0 + (pp1_roleXList C ix.val).length < 2 ^ w) :
    pp1_Emits w R A u Dc (packSt6RoleX C.m) dvOpX pp1_roleXClobs (pp1_roleXCost C.m w)
      wm p0 (pp1_roleXList C ix.val) := by
  have hch := C.chain
  have hcd_300 : 300 ≤ C.cdP := by omega
  have hp_hp0 : C.hp0 ≤ p0 := by omega
  have hp300 : 300 ≤ p0 := by omega
  dsimp only [pp1_roleXList] at hp_hi ⊢; rw [dif_pos ix.isLt] at hp_hi ⊢
  dsimp only [packSt6RoleX, mSeqList]
  apply pp1_eb_start
  refine pp1_ea C.hw hwm (by decide)
    (fun _ r => packPost1_a_load_add_v C.hw dvOpCkt dvPhiArrPtr dvI r (by decide) (by decide)
      hwm hS.inp.pp hI (packPost1_ge32 C.h300_p) (C.phi_lt ix.isLt) (hS.inp.phi_val ix))
    fun w1 m1 v1 f1 => ?_
  have hS1 := hS.fr1 (by decide) f1
  have hCD1 := hCD.frame fun a ha _ => pp1_fr1_hp f1 (by decide) (le_trans hcd_300 ha)
  have hI1 : w1 dvI = ix.val := by (rw [f1, hI]) <;> decide
  exact pp1_eb_end (pp1_emits_for0_c C.hw dvJ dvJBnd dvOpX C.d (packSt6RoleH C.m)
    pp1_roleHClobs (pp1_roleHCost C.m w) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (pp1_st6_nso_roleH C.m) (pp1_roleHList C ix) m1
    (by (rw [f1, hp]) <;> decide) hp300 C.d_w
    (fun k hk wk mwk hkv hkp hkle hkf =>
      pp1_emits_roleH C ix hk mwk (hS1.fr_em hp_hp0 (by decide) (by decide) hkf)
        (hCD1.frame fun a ha1 ha2 => pp1_em_hp hkf (by decide) (by decide)
          (le_trans hcd_300 ha1) (Or.inl (lt_of_lt_of_le ha2 hp_lo)))
        (pp1_em_slot hkf hp300 (by decide) hI1) hkv (pp1_em_slot hkf hp300 (by decide) v1)
        hkp (le_trans hp_lo (Nat.le_add_right _ _)) (lt_of_le_of_lt hkle hp_hi)))
    (by decide) (by dsimp only [pp1_roleXCost]; exact le_of_eq (by ring)) rfl

private lemma pp1_emits_fillRoleTbl {w R A u : ℕ} {Dc : ℕ → ℕ} (C : pp1_St6Ctx w)
    {wm : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w) (hS : pp1_St6State C wm) (hCD : pp1_CDTblOK C wm) :
    pp1_Emits w R A u Dc (packSt6FillRoleTbl C.m) dvOpX (dvI :: dvIBnd :: pp1_roleXClobs)
      (pp1_roleCost C.m C.nX w) wm C.rP (pp1_roleAllList C) := by
  have hch := C.chain
  have hcd_300 : 300 ≤ C.cdP := by omega
  have hr_hp0 : C.hp0 ≤ C.rP := by omega
  have hr_300 : 300 ≤ C.rP := by omega
  have hr_hi : C.rP + (pp1_roleAllList C).length < 2 ^ w := by
    rw [pp1_roleAllList_len]; have : C.rP + 4 * (C.nX * C.d * C.J * C.Q) = C.rawP := rfl; omega
  dsimp only [packSt6FillRoleTbl, mSeqList]
  refine pp1_emits_le (pp1_emits_setCur (c := 150 + C.nX * (pp1_roleXCost C.m w + 174))
    C.hw (by decide) hwm hS.rp fun w1 m1 v1 f1 => ?_)
    (by dsimp only [pp1_roleCost]; exact le_of_eq (by ring))
  have hS1 := hS.fr1 (by decide) f1
  have hCD1 := hCD.frame fun a ha _ => pp1_fr1_hp f1 (by decide) (le_trans hcd_300 ha)
  exact pp1_emits_for0_v C.hw dvI dvIBnd dvOpX dvCurNX (packSt6RoleX C.m) pp1_roleXClobs
    (pp1_roleXCost C.m w) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (pp1_st6_nso_roleX C.m)
    (pp1_roleXList C) m1 hS1.inp.nx v1 hr_300
    (fun k hk wk mwk hkv hkp hkle hkf =>
      pp1_emits_roleX C ⟨k, hk⟩ mwk (hS1.fr_em hr_hp0 (by decide) (by decide) hkf)
        (hCD1.frame fun a ha1 ha2 => pp1_em_hp hkf (by decide) (by decide)
          (le_trans hcd_300 ha1) (Or.inl ha2))
        hkv hkp (Nat.le_add_right _ _) (lt_of_le_of_lt hkle hr_hi))

/-! ### §7: `packSt6BuildCand` and `packSt6BuildRK` Soundness -/

/-! #### §7a: `packSt6BuildCand` -/

private noncomputable def pp1_nbrList {w : ℕ} (C : pp1_St6Ctx w) (ix : Fin C.nX)
    (off : ℕ) : List ℕ :=
  (List.range C.d).flatMap fun h =>
    if hh : h < C.cf.G.d then
      [if off = 0 then (C.cf.eX.symm (C.cf.G.dst (C.cf.eX ix, ⟨h, hh⟩))).val
       else (C.cf.eX.symm (C.cf.G.inBase (C.cf.eX ix) ⟨h, hh⟩).1).val]
    else []

private noncomputable def pp1_in2List {w : ℕ} (C : pp1_St6Ctx w) (iw : Fin C.nX)
    (h1 : ℕ) : List ℕ :=
  if hh : h1 < C.cf.G.d then
    pp1_nbrList C (C.cf.eX.symm (C.cf.G.inBase (C.cf.eX iw) ⟨h1, hh⟩).1) 3
  else []

private noncomputable def pp1_rawCandList {w : ℕ} (C : pp1_St6Ctx w) (iw : Fin C.nX) : List ℕ :=
  [iw.val] ++ (pp1_nbrList C iw 3 ++ (pp1_nbrList C iw 0 ++
    (List.range C.d).flatMap (pp1_in2List C iw)))

private noncomputable def pp1_candList {w : ℕ} (C : pp1_St6Ctx w) (iw : Fin C.nX) : List ℕ :=
  (canonRoleCandX (C.cf.eX iw)).map fun x => (C.cf.eX.symm x).val

private lemma pp1_nbrList_len {w : ℕ} (C : pp1_St6Ctx w) (ix : Fin C.nX) (off : ℕ) :
    (pp1_nbrList C ix off).length = C.d := by
  dsimp only [pp1_nbrList]
  rw [pp1_flatMap_const_len 1 _ C.d fun h hh => by rw [dif_pos (hh.trans_eq C.hd.symm)]; rfl,
    Nat.mul_one]

private lemma pp1_rawCandList_len {w : ℕ} (C : pp1_St6Ctx w) (iw : Fin C.nX) :
    (pp1_rawCandList C iw).length = C.NC := by
  have hi2 : ((List.range C.d).flatMap (pp1_in2List C iw)).length = C.d * C.d :=
    pp1_flatMap_const_len C.d _ C.d fun h hh => by
      dsimp only [pp1_in2List]; rw [dif_pos (hh.trans_eq C.hd.symm), pp1_nbrList_len]
  simp only [pp1_rawCandList, List.length_append, List.length_singleton, pp1_nbrList_len, hi2,
    pp1_St6Ctx.NC, packSt6NCand]
  ring

private lemma pp1_candList_eq_dedup {w : ℕ} (C : pp1_St6Ctx w) (iw : Fin C.nX) :
    pp1_candList C iw = (pp1_rawCandList C iw).dedup := by
  let f : C.cf.G.X → ℕ := fun x => (C.cf.eX.symm x).val
  have hfinj : Function.Injective f := fun a b h => C.cf.eX.symm.injective (Fin.ext h)
  dsimp only [pp1_candList, canonRoleCandX]
  rw [← pp1_dedup_map_inj f hfinj]
  congr 1
  simp only [List.map_append, List.map_singleton, List.map_map, List.map_flatMap,
    List.append_assoc, pp1_rawCandList]
  have h0 : f (C.cf.eX iw) = iw.val := by dsimp only [f]; rw [Equiv.symm_apply_apply]
  have h1 : (List.finRange C.cf.G.d).map (f ∘ fun h => (C.cf.G.inBase (C.cf.eX iw) h).1) =
      pp1_nbrList C iw 3 := by
    rw [pp1_finRange_map_eq C.hd]; rfl
  have h2 : (List.finRange C.cf.G.d).map (f ∘ fun h => C.cf.G.dst (C.cf.eX iw, h)) =
      pp1_nbrList C iw 0 := by
    rw [pp1_finRange_map_eq C.hd]; rfl
  have h3 : (List.finRange C.cf.G.d).flatMap (fun h1 =>
      (List.finRange C.cf.G.d).map (f ∘ fun h2 =>
        (C.cf.G.inBase (C.cf.G.inBase (C.cf.eX iw) h1).1 h2).1)) =
      (List.range C.d).flatMap (pp1_in2List C iw) := by
    rw [pp1_finRange_flatMap_eq C.hd]
    refine List.flatMap_congr fun h1 _ => ?_
    dsimp only [pp1_in2List]
    split_ifs with hh
    · rw [pp1_finRange_map_eq C.hd]; dsimp only [pp1_nbrList]
      refine List.flatMap_congr fun h2 _ => ?_
      by_cases hh2 : h2 < C.cf.G.d <;> simp [hh2, f, Equiv.apply_symm_apply]
    · rfl
  rw [h0, h1, h2, h3]

private lemma pp1_candList_len_le {w : ℕ} (C : pp1_St6Ctx w) (iw : Fin C.nX) :
    (pp1_candList C iw).length ≤ C.NC := by
  rw [pp1_candList_eq_dedup, ← pp1_rawCandList_len C iw]
  exact (List.dedup_sublist _).length_le

private def pp1_CandOK {w : ℕ} (C : pp1_St6Ctx w) (iw : Fin C.nX) (wm : ℕ → ℕ) : Prop :=
  wm dvOpCkt = (pp1_candList C iw).length ∧ pp1_writesList wm C.dedP (pp1_candList C iw)

private def pp1_rawCandClobs : List ℕ := [dvQ, dvQBnd, dvE, dvEBnd, dvNewOpPtr, dvTmp1]
private def pp1_dedupIClobs : List ℕ := [dvNewOpPtr, dvTmpA, dvTmpB, dvE, dvEBnd, dvTmp1]
private def pp1_candClobs : List ℕ :=
  [dvOpX, dvOpCkt, dvQ, dvQBnd, dvE, dvEBnd, dvNewOpPtr, dvTmpA, dvTmpB, dvTmp1]

private def pp1_candIn2Cost (m w : ℕ) : ℕ := 66 * w + 800 + 2 ^ m * (66 * w + 1024)
private def pp1_rawCandCost (m w : ℕ) : ℕ :=
  700 + 2 * 2 ^ m * (66 * w + 1024) + 2 ^ m * (pp1_candIn2Cost m w + 174)
private def pp1_dedupICost (m : ℕ) : ℕ := 720 + packSt6NCand m * 544
private def pp1_candCost (m w : ℕ) : ℕ :=
  pp1_rawCandCost m w + 320 + packSt6NCand m * (pp1_dedupICost m + 174)

private lemma pp1_emits_candNbrLoop {w R A u : ℕ} {Dc : ℕ → ℕ} (C : pp1_St6Ctx w)
    {wm : ℕ → ℕ} {srcS off p0 : ℕ} (ix : Fin C.nX)
    (hsrcS : 32 ≤ srcS ∧ srcS < 300 ∧ srcS ≠ dvOpX ∧ srcS ∉ ([dvE, dvEBnd, dvTmp1] : List ℕ))
    (hoff : off = 0 ∨ off = 3)
    (hwm : ∀ a, wm a < 2 ^ w) (hS : pp1_St6State C wm)
    (hsrc : wm srcS = ix.val) (hp : wm dvOpX = p0) (hp_lo : C.hp0 ≤ p0)
    (hp_hi : p0 + (pp1_nbrList C ix off).length < 2 ^ w) :
    pp1_Emits w R A u Dc (hForRange dvE dvEBnd (eC 0) (eC C.d) (packSt6CandNbr C.m srcS off))
      dvOpX [dvE, dvEBnd, dvTmp1] (150 + C.d * (66 * w + 850 + 174))
      wm p0 (pp1_nbrList C ix off) := by
  have hp300 : 300 ≤ p0 := le_trans C.h300_hp hp_lo
  have hhp := C.hp0_w
  refine pp1_emits_for0_c C.hw dvE dvEBnd dvOpX C.d (packSt6CandNbr C.m srcS off) [dvTmp1]
    (66 * w + 850) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (pp1_st6_nso_candNbr C.m srcS off) _ hwm hp hp300 C.d_w
    fun k hk wk mwk hkv hkp hkle hkf => ?_
  have hkd : k < C.cf.G.d := hk.trans_eq C.hd.symm
  rw [dif_pos hkd] at hkle ⊢
  have hSk := hS.fr_em hp_lo (by decide) (by decide) hkf
  have heb := C.entry_bounds ix.isLt hk
  dsimp only [packSt6CandNbr, mSeqList]
  apply pp1_eb_start
  refine pp1_eb_run C.hw mwk (by decide)
    (pp1_runs_setEntry C (by decide) ⟨hsrcS.1, hsrcS.2.1⟩ (by decide) (by decide) (by decide)
      mwk hSk.inp.gp (pp1_em_slot hkf hp300 hsrcS hsrc) hkv ix.isLt hk) fun w1 m1 v1 f1 => ?_
  have hS1 := hSk.fr_cl (by decide) f1
  have hval : w1 (C.graphP + 6 * (ix.val * C.d + k) + off) =
      if off = 0 then (C.cf.eX.symm (C.cf.G.dst (C.cf.eX ix, ⟨k, hkd⟩))).val
      else (C.cf.eX.symm (C.cf.G.inBase (C.cf.eX ix) ⟨k, hkd⟩).1).val := by
    rcases hoff with rfl | rfl
    · simpa using (hS1.inp.gt_d ix ⟨k, hkd⟩).1
    · simpa using (hS1.inp.gt_d ix ⟨k, hkd⟩).2.2.1
  refine pp1_ea C.hw m1 (by decide)
    (fun _ r => packPost1_a_load_add_c C.hw dvTmp1 dvTmp1 off r (by decide) m1 v1
      (packPost1_ge32 heb.1) (by rcases hoff with rfl | rfl <;> omega) hval)
    fun w2 m2 v2 f2 => ?_
  exact pp1_eb_done (pp1_emits_1 C.hw (by decide) (by decide) m2
    (by (rw [f2, f1, hkp]) <;> decide) v2 (le_trans hp300 (Nat.le_add_right _ _))
    (lt_of_le_of_lt hkle hp_hi)) (le_of_eq (by ring))

private lemma pp1_emits_candIn2 {w R A u : ℕ} {Dc : ℕ → ℕ} (C : pp1_St6Ctx w)
    {wm : ℕ → ℕ} {p0 h1 : ℕ} (iw : Fin C.nX) (hh : h1 < C.d)
    (hwm : ∀ a, wm a < 2 ^ w) (hS : pp1_St6State C wm)
    (hI : wm dvI = iw.val) (hQ : wm dvQ = h1) (hp : wm dvOpX = p0)
    (hp_lo : C.hp0 ≤ p0) (hp_hi : p0 + (pp1_in2List C iw h1).length < 2 ^ w) :
    pp1_Emits w R A u Dc (packSt6CandIn2 C.m) dvOpX [dvTmp1, dvNewOpPtr, dvE, dvEBnd]
      (pp1_candIn2Cost C.m w) wm p0 (pp1_in2List C iw h1) := by
  have hhd : h1 < C.cf.G.d := hh.trans_eq C.hd.symm
  dsimp only [pp1_in2List] at hp_hi ⊢; rw [dif_pos hhd] at hp_hi ⊢
  have heb := C.entry_bounds iw.isLt hh
  have hhp := C.hp0_w
  dsimp only [packSt6CandIn2, mSeqList]
  apply pp1_eb_start
  refine pp1_eb_run C.hw hwm (by decide)
    (pp1_runs_setEntry C (by decide) (by decide) (by decide) (by decide) (by decide)
      hwm hS.inp.gp hI hQ iw.isLt hh) fun w1 m1 v1 f1 => ?_
  have hS1 := hS.fr_cl (by decide) f1
  refine pp1_ea C.hw m1 (by decide)
    (fun _ r => packPost1_a_load_add_c C.hw dvNewOpPtr dvTmp1 3 r (by decide) m1 v1
      (packPost1_ge32 heb.1) (by omega) (hS1.inp.gt_d iw ⟨h1, hhd⟩).2.2.1)
    fun w2 m2 v2 f2 => ?_
  exact pp1_eb_end (pp1_emits_candNbrLoop C (C.cf.eX.symm (C.cf.G.inBase (C.cf.eX iw) ⟨h1, hhd⟩).1)
    (by decide) (Or.inr rfl) m2 (hS1.fr1 (by decide) f2) v2
    (by (rw [f2, f1, hp]) <;> decide) hp_lo hp_hi)
    (by decide) (by dsimp only [pp1_candIn2Cost]; exact le_of_eq (by ring)) rfl

private lemma pp1_emits_buildRawCand {w R A u : ℕ} {Dc : ℕ → ℕ} (C : pp1_St6Ctx w)
    {wm : ℕ → ℕ} (iw : Fin C.nX)
    (hwm : ∀ a, wm a < 2 ^ w) (hS : pp1_St6State C wm) (hI : wm dvI = iw.val) :
    pp1_Emits w R A u Dc (packSt6BuildRawCand C.m) dvOpX pp1_rawCandClobs
      (pp1_rawCandCost C.m w) wm C.rawP (pp1_rawCandList C iw) := by
  have hch := C.chain
  have hlo : C.hp0 ≤ C.rawP := by omega
  have h300 : 300 ≤ C.rawP := by omega
  have hhi : C.rawP + (pp1_rawCandList C iw).length < 2 ^ w := by
    rw [pp1_rawCandList_len]; have : C.rawP + C.NC = C.dedP := rfl; omega
  have hlen : (pp1_rawCandList C iw).length =
      1 + ((pp1_nbrList C iw 3).length + ((pp1_nbrList C iw 0).length +
        ((List.range C.d).flatMap (pp1_in2List C iw)).length)) := by
    simp only [pp1_rawCandList, List.length_append, List.length_singleton]
  dsimp only [packSt6BuildRawCand, mSeqList]
  refine pp1_emits_le (pp1_emits_setCur C.hw (by decide) hwm hS.rawp fun w1 m1 v1 f1 => ?_)
    (by dsimp only [pp1_rawCandCost]; exact le_of_eq (by ring) :
      50 + (650 + 2 * C.d * (66 * w + 1024) + C.d * (pp1_candIn2Cost C.m w + 174)) ≤ _)
  have hS1 := hS.fr1 (by decide) f1
  have hI1 : w1 dvI = iw.val := by (rw [f1, hI]) <;> decide
  dsimp only [pp1_rawCandList]
  apply pp1_eb_start
  refine pp1_eb_seq C.hw (by decide) (by decide) (cl1 := []) (by decide) h300 m1
    (pp1_emits_1 C.hw (by decide) (by decide) m1 v1 hI1 h300 (by omega)) fun w2 m2 hc2 f2 => ?_
  have hS2 := hS1.fr_em hlo (by decide) (by decide) f2
  have hI2 : w2 dvI = iw.val := pp1_em_slot f2 h300 (by decide) hI1
  refine pp1_eb_seq C.hw (by decide) (by decide) (by decide) (by omega) m2
    (pp1_emits_candNbrLoop C iw (by decide) (Or.inr rfl) m2 hS2 hI2 hc2
      (by omega) (by simp only [List.length_singleton]; omega)) fun w3 m3 hc3 f3 => ?_
  have hS3 := hS2.fr_em (by omega) (by decide) (by decide) f3
  have hI3 : w3 dvI = iw.val := pp1_em_slot f3 (by omega) (by decide) hI2
  refine pp1_eb_seq C.hw (by decide) (by decide) (by decide) (by omega) m3
    (pp1_emits_candNbrLoop C iw (by decide) (Or.inl rfl) m3 hS3 hI3 hc3
      (by omega) (by simp only [List.length_singleton]; omega)) fun w4 m4 hc4 f4 => ?_
  have hS4 := hS3.fr_em (by omega) (by decide) (by decide) f4
  have hI4 : w4 dvI = iw.val := pp1_em_slot f4 (by omega) (by decide) hI3
  exact pp1_eb_end (pp1_emits_for0_c C.hw dvQ dvQBnd dvOpX C.d (packSt6CandIn2 C.m)
    [dvTmp1, dvNewOpPtr, dvE, dvEBnd] (pp1_candIn2Cost C.m w) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (pp1_st6_nso_candIn2 C.m) (pp1_in2List C iw) m4 hc4 (by omega) C.d_w
    (fun k hk wk mwk hkv hkp hkle hkf =>
      pp1_emits_candIn2 C iw hk mwk (hS4.fr_em (by omega) (by decide) (by decide) hkf)
        (pp1_em_slot hkf (by omega) (by decide) hI4) hkv hkp (by omega)
        (by simp only [List.length_singleton] at hkle ⊢; omega)))
    (by decide) (le_of_eq (by ring)) rfl

private lemma pp1_runs_dedupJ {w R A u : ℕ} {Dc : ℕ → ℕ} (C : pp1_St6Ctx w)
    {wm : ℕ → ℕ} {raw : List ℕ} {lo j xi : ℕ}
    (hlen : raw.length = C.NC) (hj : j < C.NC)
    (hwm : ∀ a, wm a < 2 ^ w) (hrawp : wm dvChCnt = C.rawP)
    (hwr : pp1_writesList wm C.rawP raw)
    (hE : wm dvE = j) (hNP : wm dvNewOpPtr = xi)
    (hA : wm dvTmpA = 0 ↔ ∀ t, lo ≤ t → t < j → raw.getD t 0 ≠ xi) (hlo : lo ≤ j) :
    pp1_Runs w R A u Dc packSt6DedupJ [dvTmp1, dvTmpA] 370 wm
      (fun w' => w' dvTmpA = 0 ↔ ∀ t, lo ≤ t → t < j + 1 → raw.getD t 0 ≠ xi) := by
  have hch := C.chain
  have hre : C.rawP + C.NC = C.dedP := rfl
  have hjl : j < raw.length := hj.trans_eq hlen.symm
  dsimp only [packSt6DedupJ, mSeqList]
  apply pp1_rb_start
  refine pp1_ra C.hw hwm (by decide)
    (fun _ r => packPost1_a_load_add_v C.hw dvTmp1 dvChCnt dvE r (by decide) (by decide)
      hwm hrawp hE (by omega) (by omega) (pp1_writesList_getD hwr hjl)) fun w1 m1 v1 f1 => ?_
  refine pp1_ra C.hw m1 (by decide)
    (fun _ r => packPost1_a_xor_v C.hw dvTmp1 dvNewOpPtr dvTmp1 r (by decide) (by decide) m1
      (by (rw [f1, hNP]) <;> decide) v1) fun w2 m2 v2 f2 => ?_
  refine pp1_rb_if C.hw (by decide) m2 v2 ?_ ?_
  · intro hz w3 m3 _
    have heq : raw.getD j 0 = xi := (pp1_xor_eq_zero_iff.mp hz).symm
    exact pp1_rl (by decide)
      (fun _ r => packPost1_a_c C.hw dvTmpA 1 r m3
        (lt_of_lt_of_le (by decide) (packPost1_512 C.hw))) (by decide)
      fun _ v4 _ => ⟨fun h0 => by omega, fun hall => absurd heq (hall j hlo (Nat.lt_succ_self j))⟩
  · intro hnz w3 m3 f3
    have hne : raw.getD j 0 ≠ xi := fun he => hnz (pp1_xor_eq_zero_iff.mpr he.symm)
    have hA3 : w3 dvTmpA = wm dvTmpA := by (rw [f3, f2, f1]) <;> decide
    refine pp1_rb_end (cl1 := []) (pp1_runs_nop (Q := fun _ => True) m3 trivial)
      (by decide) (by decide)
      fun w4 _ f4 => ?_
    rw [f4 _ (by decide) (by decide), hA3, hA]
    exact ⟨fun hall t ht1 ht2 =>
      (Nat.lt_succ_iff_lt_or_eq.mp ht2).elim (hall t ht1) (fun e => e ▸ hne),
      fun hall t ht1 ht2 => hall t ht1 (Nat.lt_succ_of_lt ht2)⟩

private lemma pp1_emits_dedupI {w R A u : ℕ} {Dc : ℕ → ℕ} (C : pp1_St6Ctx w)
    {wm : ℕ → ℕ} {raw : List ℕ} {i p0 : ℕ}
    (hlen : raw.length = C.NC) (hi : i < C.NC)
    (hwm : ∀ a, wm a < 2 ^ w) (hrawp : wm dvChCnt = C.rawP)
    (hwr : pp1_writesList wm C.rawP raw)
    (hQ : wm dvQ = i) (hp : wm dvOpX = p0) (hp300 : 300 ≤ p0)
    (hp_hi : p0 + (if raw.getD i 0 ∈ raw.drop (i + 1) then [] else [raw.getD i 0]).length <
      2 ^ w) :
    pp1_Emits w R A u Dc (packSt6DedupI C.m) dvOpX pp1_dedupIClobs (pp1_dedupICost C.m)
      wm p0 (if raw.getD i 0 ∈ raw.drop (i + 1) then [] else [raw.getD i 0]) := by
  have hch := C.chain
  have hre : C.rawP + C.NC = C.dedP := rfl
  have hraw300 : 300 ≤ C.rawP := by omega
  have hil : i < raw.length := hi.trans_eq hlen.symm
  let xi := raw.getD i 0
  dsimp only [packSt6DedupI, mSeqList]
  apply pp1_eb_start
  refine pp1_ea C.hw hwm (by decide)
    (fun _ r => packPost1_a_load_add_v C.hw dvNewOpPtr dvChCnt dvQ r (by decide) (by decide)
      hwm hrawp hQ (by omega) (by omega) (pp1_writesList_getD hwr hil)) fun w1 m1 v1 f1 => ?_
  refine pp1_ea C.hw m1 (by decide)
    (fun _ r => packPost1_a_c C.hw dvTmpA 0 r m1 (Nat.two_pow_pos w)) fun w2 m2 v2 f2 => ?_
  refine pp1_ea C.hw m2 (by decide)
    (fun _ r => packPost1_a_add_c C.hw dvTmpB dvQ 1 r (by decide) m2
      (by (rw [f2, f1, hQ]) <;> decide) (by have := C.NC_w; omega)) fun w3 m3 v3 f3 => ?_
  have hrawp3 : w3 dvChCnt = C.rawP := by (rw [f3, f2, f1, hrawp]) <;> decide
  have hNP3 : w3 dvNewOpPtr = xi := by (rw [f3, f2, v1]) <;> decide
  have hwr3 : pp1_writesList w3 C.rawP raw := pp1_writesList_frame hwr fun a ha _ =>
    have h3 := le_trans hraw300 ha
    (pp1_fr1_hp f3 (by decide) h3).trans ((pp1_fr1_hp f2 (by decide) h3).trans
      (pp1_fr1_hp f1 (by decide) h3))
  let clL : List ℕ := [dvE, dvEBnd, dvTmp1, dvTmpA]
  have hLoop : pp1_Runs w R A u Dc
      (hForRange dvE dvEBnd (eV dvTmpB) (eC C.NC) packSt6DedupJ)
      clL (150 + (C.NC - (i + 1)) * (370 + 174)) w3
      (fun w' => w' dvTmpA = 0 ↔ ∀ t, i + 1 ≤ t → t < C.NC → raw.getD t 0 ≠ xi) := by
    intro om rem hrem
    let Inv : ℕ → (ℕ → ℕ) → Prop := fun k wk =>
      (wk dvTmpA = 0 ↔ ∀ t, i + 1 ≤ t → t < k → raw.getD t 0 ≠ xi) ∧
      ∀ x, 32 ≤ x → x ∉ clL → wk x = w3 x
    obtain ⟨w4, r4, e4, hr4, m4, hI⟩ := packPost1_for_vc (R := R) (A := A) (u := u) (Dc := Dc)
      (om := om) C.hw dvE dvEBnd dvTmpB C.NC (by decide) (by decide) (by decide) (by decide)
      packSt6DedupJ 370 rem pp1_st6_nso_dedupJ m3 v3 hi C.NC_w Inv
      (fun k wa wb hf ⟨i1, i2⟩ =>
        ⟨by rw [← hf _ (by decide) (by decide) (by decide)]; exact i1,
         fun x hx hn => (hf x hx (packPost1_ne_of_not_mem (by decide) hn)
           (packPost1_ne_of_not_mem (by decide) hn)).symm.trans (i2 x hx hn)⟩)
      ⟨⟨fun _ _ h1 h2 => by omega, fun _ => by (rw [f3, v2]) <;> decide⟩, fun _ _ _ => rfl⟩
      (fun k hlo hk wk ok rk hki ⟨i1, i2⟩ hwk hrk => by
        obtain ⟨wn, rn, en, hrn, _, hnA, fn⟩ := pp1_runs_dedupJ (R := R) (A := A) (u := u)
          (Dc := Dc) C hlen hk hwk
          ((i2 _ (by decide) (by decide)).trans hrawp3)
          (pp1_writesList_frame hwr3 fun a ha _ =>
            pp1_fr_cl_hp i2 (by decide) (le_trans hraw300 ha))
          hki ((i2 _ (by decide) (by decide)).trans hNP3) i1 hlo ok rk hrk
        exact ⟨wn, rn, en, hrn, (fn _ (by decide) (by decide)).trans hki,
          fn _ (by decide) (by decide), hnA,
          fun x hx hn => (fn x hx (packPost1_not_mem_sub (by decide) hn)).trans (i2 x hx hn)⟩)
      hrem
    exact ⟨w4, r4, e4, hr4, m4, hI.1, hI.2⟩
  refine pp1_eb_run C.hw m3 (by decide) hLoop fun w4 m4 hA4 f4 => ?_
  have hmem_iff : w4 dvTmpA = 0 ↔ xi ∉ raw.drop (i + 1) := by
    rw [hA4, pp1_mem_drop_iff, hlen]
    exact ⟨fun h ⟨j, h1, h2, h3⟩ => h j h1 h2 h3, fun h j h1 h2 h3 => h ⟨j, h1, h2, h3⟩⟩
  have hlist : (if w4 dvTmpA = 0 then [xi] else []) =
      if xi ∈ raw.drop (i + 1) then [] else [xi] := by
    by_cases hm : xi ∈ raw.drop (i + 1)
    · rw [if_pos hm, if_neg (fun h0 => hmem_iff.mp h0 hm)]
    · rw [if_neg hm, if_pos (hmem_iff.mpr hm)]
  have hcost_le : (C.NC - (i + 1)) * 544 ≤ packSt6NCand C.m * 544 :=
    Nat.mul_le_mul_right 544 (Nat.sub_le _ _)
  refine pp1_eb_eq hlist (pp1_eb_if C.hw (by decide) m4 rfl ?_ ?_)
  · intro hz w5 m5 f5
    rw [if_neg (hmem_iff.mp hz)] at hp_hi
    exact pp1_eb_done (pp1_emits_1 C.hw (by decide) (by decide) m5
      (by (rw [f5, f4, f3, f2, f1, hp]) <;> decide)
      (by (rw [f5, f4, hNP3]) <;> decide) hp300 hp_hi)
      (by dsimp only [pp1_dedupICost]; omega)
  · intro _ w5 m5 f5
    exact pp1_eb_done (pp1_emits_nop m5 (by (rw [f5, f4, f3, f2, f1, hp]) <;> decide))
      (by dsimp only [pp1_dedupICost]; omega)

private lemma pp1_eval_buildCand {w R A u : ℕ} {Dc : ℕ → ℕ} (C : pp1_St6Ctx w)
    {wm om : ℕ → ℕ} (iw : Fin C.nX) (rem : ℕ)
    (hwm : ∀ a, wm a < 2 ^ w) (hS : pp1_St6State C wm) (hI : wm dvI = iw.val)
    (hrem : pp1_candCost C.m w ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (packSt6BuildCand C.m) wm om rem = some (wm', om, rem') ∧
      rem - pp1_candCost C.m w ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧
      pp1_CandOK C iw wm' ∧
      (∀ x, 32 ≤ x → x ∉ pp1_candClobs → (x < C.rawP ∨ C.rk4P ≤ x) → wm' x = wm x) := by
  have hw1 : 1 ≤ w := le_trans (by decide) C.hw
  have hch := C.chain
  have hraw_len := pp1_rawCandList_len C iw
  have hcand_le := pp1_candList_len_le C iw
  have hre : C.rawP + C.NC = C.dedP := rfl
  have hde : C.dedP + C.NC = C.rk4P := rfl
  let c1 := pp1_rawCandCost C.m w
  let c3 := 150 + C.NC * (pp1_dedupICost C.m + 174)
  have hcsum : c1 + (50 + (c3 + 120)) = pp1_candCost C.m w := by
    dsimp only [c1, c3, pp1_candCost]; ring
  have hr0 : c1 + (50 + (c3 + 120)) ≤ rem := hcsum ▸ hrem
  obtain ⟨w1, r1, e1, hr1, m1, _, hwr1, f1⟩ :=
    pp1_emits_buildRawCand (R := R) (A := A) (u := u) (Dc := Dc) C iw hwm hS hI om rem
      (le_trans (Nat.le_add_right _ _) hr0)
  have hS1 := hS.fr_em (by omega) (by decide) (by decide) f1
  have hr1' := packPost1_rem_step hr0 hr1
  obtain ⟨w2, r2, e2, hr2, m2, v2, f2⟩ := packPost1_a_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) C.hw dvOpX dvChArrPtr r1 (by decide) m1 hS1.dedp
    (le_trans (Nat.le_add_right _ _) hr1')
  have hwr2 : pp1_writesList w2 C.rawP (pp1_rawCandList C iw) :=
    pp1_writesList_frame hwr1 fun a ha _ => pp1_fr1_hp f2 (by decide) (by omega)
  have hrawp2 : w2 dvChCnt = C.rawP := (f2 _ (by decide) (by decide)).trans hS1.rawp
  let g : ℕ → List ℕ := fun i =>
    if (pp1_rawCandList C iw).getD i 0 ∈ (pp1_rawCandList C iw).drop (i + 1) then []
    else [(pp1_rawCandList C iw).getD i 0]
  have hgeq : (List.range C.NC).flatMap g = pp1_candList C iw := by
    rw [pp1_candList_eq_dedup, pp1_dedup_eq_range, hraw_len]
  have hded_hi : C.dedP + ((List.range C.NC).flatMap g).length < 2 ^ w := by rw [hgeq]; omega
  have hr2' := packPost1_rem_step hr1' hr2
  obtain ⟨w3, r3, e3, hr3, m3, hc3, hwr3, f3⟩ :=
    pp1_emits_for0_c (R := R) (A := A) (u := u) (Dc := Dc) C.hw dvQ dvQBnd dvOpX C.NC
      (packSt6DedupI C.m) pp1_dedupIClobs (pp1_dedupICost C.m)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (pp1_st6_nso_dedupI C.m) g m2 v2 (by omega) C.NC_w
      (fun k hk wk mwk hkv hkp hkle hkf =>
        pp1_emits_dedupI C hraw_len hk mwk (pp1_em_slot hkf (by omega) (by decide) hrawp2)
          (pp1_writesList_frame hwr2 fun a ha1 ha2 =>
            pp1_em_hp hkf (by decide) (by decide) (by omega) (Or.inl (by omega)))
          hkv hkp (by omega) (lt_of_le_of_lt hkle hded_hi)) om r2
      (le_trans (Nat.le_add_right _ _) hr2')
  rw [hgeq] at hc3 hwr3 f3
  have hdedp3 : w3 dvChArrPtr = C.dedP :=
    pp1_em_slot f3 (by omega) (by decide) ((f2 _ (by decide) (by decide)).trans hS1.dedp)
  obtain ⟨w4, r4, e4, hr4, m4, v4, f4⟩ := packPost1_a_sub_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) C.hw dvOpCkt dvOpX dvChArrPtr r3 (by decide) (by decide) m3 hc3 hdedp3
    (Nat.le_add_right _ _) (packPost1_rem_step hr2' hr3)
  have hrt := packPost1_rem_trans hr1 (packPost1_rem_trans hr2 (packPost1_rem_trans hr3 hr4))
  rw [hcsum] at hrt
  refine ⟨w4, r4, hMemStmt_seq_eq hw1 hwm e1 (hMemStmt_seq_eq hw1 m1 e2
    (hMemStmt_seq_eq hw1 m2 e3 e4)), hrt, m4,
    ⟨by rw [v4]; omega, pp1_writesList_frame hwr3 fun a ha _ =>
      pp1_fr1_hp f4 (by decide) (by omega)⟩,
    fun x hx hn hrg => ?_⟩
  rw [hraw_len] at f1
  exact (f4 x hx (packPost1_ne_of_not_mem (by decide) hn)).trans
    ((f3 x hx (packPost1_ne_of_not_mem (by decide) hn)
      (packPost1_not_mem_sub (by decide) hn) (by omega)).trans
      ((f2 x hx (packPost1_ne_of_not_mem (by decide) hn)).trans
        (f1 x hx (packPost1_ne_of_not_mem (by decide) hn)
          (packPost1_not_mem_sub (by decide) hn) (by omega))))

/-! #### §7b: `packSt6BuildRK` -/

private noncomputable def pp1_rkTriple {w : ℕ} (C : pp1_St6Ctx w) (s : Fin 6)
    (k : C.P.Key) : List ℕ :=
  [((C.cf.eX.symm k.1).val * C.d + k.2.1.val) * C.J +
      ((canonTagEquiv C.m).symm k.2.2.1).val,
    k.2.2.2.val, vecToNat (canonRoleOff C.P C.ℓ k s)]

private noncomputable def pp1_rkList {w : ℕ} (C : pp1_St6Ctx w) (s : Fin 6)
    (v : C.P.NewBase) : List ℕ :=
  (canonRoleKeys C.P C.ℓ s v).flatMap fun k => pp1_rkTriple C s k.1

private lemma pp1_rk_len {w : ℕ} (C : pp1_St6Ctx w) (s : Fin 6) (v : C.P.NewBase) :
    (canonRoleKeys C.P C.ℓ s v).length = C.dQ := by
  rw [canonRoleKeys_length C.P C.P.roleCounts, C.hd]; rfl

private lemma pp1_rkList_len {w : ℕ} (C : pp1_St6Ctx w) (s : Fin 6) (v : C.P.NewBase) :
    (pp1_rkList C s v).length = 3 * C.dQ := by
  dsimp only [pp1_rkList]
  rw [pp1_list_flatMap_const_len 3 _ _ (fun _ _ => rfl), pp1_rk_len, Nat.mul_comm]

private lemma pp1_hj_div_lt {w : ℕ} (C : pp1_St6Ctx w) {hj : ℕ} (hhj : hj < C.dJ) :
    hj / C.J < C.cf.G.d :=
  (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])).trans_eq C.hd.symm

private noncomputable def pp1_rkQList {w : ℕ} (C : pp1_St6Ctx w) (s : Fin 6)
    (v : C.P.NewBase) (ix : Fin C.nX) (hj q : ℕ) : List ℕ :=
  if hhj : hj < C.dJ then
    if hq : q < C.Q then
      let k : C.P.Key := (C.cf.eX ix, ⟨hj / C.J, pp1_hj_div_lt C hhj⟩,
        canonTagEquiv C.m ⟨hj % C.J, Nat.mod_lt _ (packJ_pos C.P)⟩, ⟨q, hq⟩)
      if canonRoleBase C.P C.ℓ k s = v then pp1_rkTriple C s k else []
    else []
  else []

private noncomputable def pp1_rkHJList {w : ℕ} (C : pp1_St6Ctx w) (s : Fin 6)
    (v : C.P.NewBase) (ix : Fin C.nX) (hj : ℕ) : List ℕ :=
  (List.range C.Q).flatMap (pp1_rkQList C s v ix hj)

private noncomputable def pp1_rkCIList {w : ℕ} (C : pp1_St6Ctx w) (s : Fin 6)
    (iw : Fin C.nX) (v : C.P.NewBase) (ci : ℕ) : List ℕ :=
  let cs := canonRoleCandX (C.cf.eX iw)
  if hci : ci < cs.length then
    (List.range C.dJ).flatMap (pp1_rkHJList C s v (C.cf.eX.symm cs[ci]))
  else []

private lemma pp1_rkList_eq {w : ℕ} (C : pp1_St6Ctx w) (s : Fin 6)
    (iw : Fin C.nX) (ij : Fin C.J) :
    let v : C.P.NewBase := (C.cf.eX iw, canonTagEquiv C.m ij)
    pp1_rkList C s v =
      (List.range (pp1_candList C iw).length).flatMap (pp1_rkCIList C s iw v) := by
  intro v
  have hclen : (pp1_candList C iw).length = (canonRoleCandX (C.cf.eX iw)).length :=
    List.length_map _
  rw [hclen]
  dsimp only [pp1_rkList, canonRoleKeys, canonKeyCand]
  rw [pp1_filterSubList_flatMap, List.flatMap_assoc, pp1_list_flatMap_eq_range]
  refine List.flatMap_congr fun ci _ => ?_
  dsimp only [pp1_rkCIList]
  split_ifs with hci
  · let x := (canonRoleCandX (C.cf.eX iw))[ci]
    let ix := C.cf.eX.symm x
    have hx : C.cf.eX ix = x := Equiv.apply_symm_apply _ _
    rw [pp1_filterSubList_flatMap, List.flatMap_assoc, pp1_finRange_flatMap_eq C.hd]
    have hmul : (List.range C.dJ).flatMap (pp1_rkHJList C s v ix) =
        (List.range C.d).flatMap fun h => (List.range C.J).flatMap fun j =>
          pp1_rkHJList C s v ix (h * C.J + j) :=
      (pp1_range_mul_flatMap C.d C.J _).symm
    rw [hmul]
    refine List.flatMap_congr fun h hh => ?_
    have hh' : h < C.d := List.mem_range.mp hh
    have hhd : h < C.cf.G.d := hh'.trans_eq C.hd.symm
    rw [dif_pos hhd, pp1_filterSubList_flatMap, List.flatMap_assoc, pp1_allBool_flatMap,
      ← packColor_lanePackJ_eq_pow]
    change (List.range C.J).flatMap _ = _
    refine List.flatMap_congr fun j hj => ?_
    have hj' : j < C.J := List.mem_range.mp hj
    have hhj : h * C.J + j < C.dJ := packPost1_mul_add_lt hh' hj'
    have hdiv : (h * C.J + j) / C.J = h := by
      rw [Nat.mul_comm h C.J, Nat.mul_add_div (show 0 < C.J from packJ_pos C.P),
        Nat.div_eq_of_lt hj', Nat.add_zero]
    have hmod : (h * C.J + j) % C.J = j := by
      rw [Nat.mul_comm h C.J, Nat.mul_add_mod, Nat.mod_eq_of_lt hj']
    dsimp only [Function.comp_apply, pp1_rkHJList, filterSubList]
    rw [pp1_filterMap_flatMap, List.flatMap_map,
      pp1_finRange_flatMap_eq (n := lanePackQ (2 ^ C.P.m)) (k := C.Q) rfl]
    refine List.flatMap_congr fun q hq => ?_
    have hq' : q < C.Q := List.mem_range.mp hq
    have hqP : q < lanePackQ (2 ^ C.P.m) := hq'
    dsimp only [pp1_rkQList, Function.comp_apply]
    rw [dif_pos hqP, dif_pos hhj, dif_pos hq']
    have hkeq : ((C.cf.eX ix, ⟨(h * C.J + j) / C.J, pp1_hj_div_lt C hhj⟩,
        canonTagEquiv C.m ⟨(h * C.J + j) % C.J, Nat.mod_lt _ (packJ_pos C.P)⟩,
        ⟨q, hq'⟩) : C.P.Key) =
        (x, ⟨h, hhd⟩, natToVec (Nat.log 2 (lanePackJ (2 ^ C.P.m))) j, ⟨q, hqP⟩) := by
      refine Prod.ext hx (Prod.ext (Fin.ext hdiv) (Prod.ext ?_ rfl))
      change natToVec (Nat.log 2 C.J) ((h * C.J + j) % C.J) = natToVec (Nat.log 2 C.J) j
      rw [hmod]
    have hbe := congrArg (fun k => canonRoleBase C.P C.ℓ k s) hkeq
    by_cases hrb : canonRoleBase C.P C.ℓ
        (x, ⟨h, hhd⟩, natToVec (Nat.log 2 (lanePackJ (2 ^ C.P.m))) j, ⟨q, hqP⟩) s = v
    · rw [dif_pos hrb, Option.elim_some, if_pos (hbe.trans hrb)]
      exact (congrArg (pp1_rkTriple C s) hkeq).symm
    · rw [dif_neg hrb, Option.elim_none, if_neg (fun hc => hrb (hbe.symm.trans hc))]
  · rfl

private def pp1_RKOK {w : ℕ} (C : pp1_St6Ctx w) (s : Fin 6) (v : C.P.NewBase)
    (dstP : ℕ) (wm : ℕ → ℕ) : Prop :=
  ∀ (t : Fin C.dQ),
    let k := ((canonRoleKeys C.P C.ℓ s v)[t.val]'(t.isLt.trans_eq (pp1_rk_len C s v).symm)).1
    wm (dstP + 3 * t.val) = ((C.cf.eX.symm k.1).val * C.d + k.2.1.val) * C.J +
      ((canonTagEquiv C.m).symm k.2.2.1).val ∧
    wm (dstP + 3 * t.val + 1) = k.2.2.2.val ∧
    wm (dstP + 3 * t.val + 2) = vecToNat (canonRoleOff C.P C.ℓ k s)

private lemma pp1_RKOK.frame {w : ℕ} {C : pp1_St6Ctx w} {s : Fin 6} {v : C.P.NewBase}
    {dstP : ℕ} {wm wm' : ℕ → ℕ} (h : pp1_RKOK C s v dstP wm)
    (hf : ∀ x, dstP ≤ x → x < dstP + 3 * C.dQ → wm' x = wm x) :
    pp1_RKOK C s v dstP wm' := fun t => by
  have ht := t.isLt
  obtain ⟨r0, r1, r2⟩ := h t
  exact ⟨(hf _ (by omega) (by omega)).trans r0, (hf _ (by omega) (by omega)).trans r1,
    (hf _ (by omega) (by omega)).trans r2⟩

private lemma pp1_RKOK.of_writes {w : ℕ} {C : pp1_St6Ctx w} {s : Fin 6} {v : C.P.NewBase}
    {dstP : ℕ} {wm : ℕ → ℕ} (hwr : pp1_writesList wm dstP (pp1_rkList C s v)) :
    pp1_RKOK C s v dstP wm := fun t => by
  have ht : t.val < (canonRoleKeys C.P C.ℓ s v).length := t.isLt.trans_eq (pp1_rk_len C s v).symm
  have hget : ∀ r (hr : r < 3),
      wm (dstP + (t.val * 3 + r)) =
        (pp1_rkTriple C s ((canonRoleKeys C.P C.ℓ s v)[t.val]'ht).1)[r] := fun r hr => by
    rw [hwr _ (by rw [pp1_rkList_len]; have := t.isLt; omega)]
    exact pp1_list_flatMap_const_get 3 _ _ (fun _ _ => rfl) t.val ht r hr
  refine ⟨?_, ?_, ?_⟩
  · have h := hget 0 (by decide); rwa [show dstP + (t.val * 3 + 0) = dstP + 3 * t.val by ring] at h
  · have h := hget 1 (by decide)
    rwa [show dstP + (t.val * 3 + 1) = dstP + 3 * t.val + 1 by ring] at h
  · have h := hget 2 (by decide)
    rwa [show dstP + (t.val * 3 + 2) = dstP + 3 * t.val + 2 by ring] at h

private def pp1_rkHJClobs : List ℕ := [dvTmpC, dvV, dvVBnd, dvTmp1, dvTmp2, dvTmp3]
private def pp1_rkCIClobs : List ℕ := [dvNewOpPtr, dvE, dvEBnd] ++ pp1_rkHJClobs
private def pp1_rkClobs : List ℕ := dvOpX :: dvQ :: dvQBnd :: pp1_rkCIClobs

private def pp1_rkHJCost (m w : ℕ) : ℕ := 66 * w + 420 + lanePackQ (2 ^ m) * (66 * w + 1614)
private def pp1_rkCICost (m w : ℕ) : ℕ :=
  300 + (2 ^ m * lanePackJ (2 ^ m)) * (pp1_rkHJCost m w + 174)
private def pp1_rkCost (m w : ℕ) : ℕ := 200 + packSt6NCand m * (pp1_rkCICost m w + 174)

private lemma pp1_emits_rkQ {w R A u : ℕ} {Dc : ℕ → ℕ} (C : pp1_St6Ctx w)
    {wm : ℕ → ℕ} {s : Fin 6} {sideOff hj q p0 : ℕ} (v : C.P.NewBase) (ix : Fin C.nX)
    (hs : (s = 4 ∧ sideOff = 0) ∨ (s = 5 ∧ sideOff = 2))
    (hhj : hj < C.dJ) (hq : q < C.Q)
    (hwm : ∀ a, wm a < 2 ^ w) (hS : pp1_St6State C wm) (hR : pp1_RTblOK C wm)
    (hTC : wm dvTmpC = ix.val * C.dJ + hj) (hV : wm dvV = q)
    (hTgt : wm dvOpNArgs = ((canonPackedNewBaseEquiv C.P C.cf.eX).symm v).val)
    (hp : wm dvOpX = p0) (hp300 : 300 ≤ p0)
    (hp_hi : p0 + (pp1_rkQList C s v ix hj q).length < 2 ^ w) :
    pp1_Emits w R A u Dc (packSt6RKQ C.m sideOff) dvOpX [dvTmp1, dvTmp2, dvTmp3]
      (66 * w + 1440) wm p0 (pp1_rkQList C s v ix hj q) := by
  let cB := canonPackedNewBaseEquiv C.P C.cf.eX
  let h₀ : Fin C.cf.G.d := ⟨hj / C.J, pp1_hj_div_lt C hhj⟩
  let j₀ : Fin C.J := ⟨hj % C.J, Nat.mod_lt _ (packJ_pos C.P)⟩
  let k : C.P.Key := (C.cf.eX ix, h₀, canonTagEquiv C.m j₀, ⟨q, hq⟩)
  let bIdx := ix.val * C.dJ + hj
  change wm dvTmpC = bIdx at hTC
  have hb_eq : bIdx = (ix.val * C.d + h₀.val) * C.J + j₀.val := by
    have hdm : C.J * (hj / C.J) + hj % C.J = hj := Nat.div_add_mod hj C.J
    dsimp only [bIdx, h₀, j₀, pp1_St6Ctx.dJ]
    calc ix.val * (C.d * C.J) + hj
        = ix.val * (C.d * C.J) + (C.J * (hj / C.J) + hj % C.J) := by rw [hdm]
      _ = (ix.val * C.d + hj / C.J) * C.J + hj % C.J := by ring
  have hb_lt : bIdx < C.nX * C.d * C.J :=
    (packPost1_mul_add_lt ix.isLt hhj).trans_eq (Nat.mul_assoc C.nX C.d C.J).symm
  have hk_lt : bIdx * C.Q + q < C.nX * C.d * C.J * C.Q := packPost1_mul_add_lt hb_lt hq
  have hch := C.chain
  have hre : C.rP + 4 * (C.nX * C.d * C.J * C.Q) = C.rawP := rfl
  have hr300 : 300 ≤ C.rP := by omega
  have hso_le : sideOff ≤ 2 := by rcases hs with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  have h2w : 2 < w := lt_of_lt_of_le (by decide) C.hw
  have hbase_300 : 300 ≤ C.rP + 4 * (bIdx * C.Q + q) := by omega
  have hR_pair : wm (C.rP + 4 * (bIdx * C.Q + q) + sideOff) =
        (cB.symm (canonRoleBase C.P C.ℓ k s)).val ∧
      wm (C.rP + 4 * (bIdx * C.Q + q) + (sideOff + 1)) =
        vecToNat (canonRoleOff C.P C.ℓ k s) := by
    obtain ⟨r0, r1, r2, r3⟩ := hR ix h₀ j₀ ⟨q, hq⟩
    rw [← hb_eq] at r0 r1 r2 r3
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨r0, r1⟩
    · exact ⟨r2, r3⟩
  dsimp only [pp1_rkQList] at hp_hi ⊢
  rw [dif_pos hhj, dif_pos hq] at hp_hi ⊢
  dsimp only [packSt6RKQ, mSeqList]
  apply pp1_eb_start
  refine pp1_ea C.hw hwm (by decide)
    (fun _ r => packPost1_a_mul_c C.hw dvTmp1 dvTmpC C.Q r (by decide) hwm hTC C.Q_half (by omega))
    fun w1 m1 v1 f1 => ?_
  refine pp1_ea C.hw m1 (by decide)
    (fun _ r => packPost1_a_add_v C.hw dvTmp1 dvTmp1 dvV r (by decide) (by decide) m1 v1
      (by (rw [f1, hV]) <;> decide) (by omega)) fun w2 m2 v2 f2 => ?_
  refine pp1_ea C.hw m2 (by decide)
    (fun _ r => packPost1_a_shl_c C.hw dvTmp1 dvTmp1 2 r (by decide) m2 v2 h2w
      (by change _ * 4 < _; omega)) fun w3 m3 v3 f3 => ?_
  have v3' : w3 dvTmp1 = 4 * (bIdx * C.Q + q) := by rw [v3]; change _ * 4 = _; ring
  refine pp1_ea C.hw m3 (by decide)
    (fun _ r => packPost1_a_add_v C.hw dvTmp1 dvCopLen dvTmp1 r (by decide) (by decide) m3
      (by (rw [f3, f2, f1, hS.rp]) <;> decide) v3' (by omega)) fun w4 m4 v4 f4 => ?_
  have hfr4 : ∀ a, 300 ≤ a → w4 a = wm a := fun a ha =>
    (pp1_fr1_hp f4 (by decide) ha).trans ((pp1_fr1_hp f3 (by decide) ha).trans
      ((pp1_fr1_hp f2 (by decide) ha).trans (pp1_fr1_hp f1 (by decide) ha)))
  refine pp1_ea C.hw m4 (by decide)
    (fun _ r => packPost1_a_load_add_c C.hw dvTmp2 dvTmp1 sideOff r (by decide) m4 v4
      (packPost1_ge32 hbase_300) (by omega)
      ((hfr4 _ (by omega)).trans hR_pair.1)) fun w5 m5 v5 f5 => ?_
  refine pp1_ea C.hw m5 (by decide)
    (fun _ r => packPost1_a_xor_v C.hw dvTmp3 dvTmp2 dvOpNArgs r (by decide) (by decide) m5 v5
      (by (rw [f5, f4, f3, f2, f1, hTgt]) <;> decide)) fun w6 m6 v6 f6 => ?_
  have hiff : (cB.symm (canonRoleBase C.P C.ℓ k s)).val ^^^ (cB.symm v).val = 0 ↔
      canonRoleBase C.P C.ℓ k s = v :=
    pp1_xor_eq_zero_iff.trans ⟨fun h => cB.symm.injective (Fin.ext h), fun h => by rw [h]⟩
  have htr : [bIdx, q, vecToNat (canonRoleOff C.P C.ℓ k s)] = pp1_rkTriple C s k := by
    dsimp only [pp1_rkTriple, k]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, ← hb_eq]
  have hlist : (if (cB.symm (canonRoleBase C.P C.ℓ k s)).val ^^^ (cB.symm v).val = 0 then
      [bIdx, q, vecToNat (canonRoleOff C.P C.ℓ k s)] else []) =
      if canonRoleBase C.P C.ℓ k s = v then pp1_rkTriple C s k else [] := by
    by_cases h : canonRoleBase C.P C.ℓ k s = v
    · rw [if_pos (hiff.mpr h), if_pos h, htr]
    · rw [if_neg (mt hiff.mp h), if_neg h]
  refine pp1_eb_eq hlist (pp1_eb_if C.hw (by decide) m6 v6 ?_ ?_)
  · intro hz w7 m7 f7
    rw [if_pos (hiff.mp hz)] at hp_hi
    have hoff7 : w7 (C.rP + 4 * (bIdx * C.Q + q) + (sideOff + 1)) =
        vecToNat (canonRoleOff C.P C.ℓ k s) :=
      (f7 _ (by omega)).trans ((pp1_fr1_hp f6 (by decide) (by omega)).trans
        ((pp1_fr1_hp f5 (by decide) (by omega)).trans ((hfr4 _ (by omega)).trans hR_pair.2)))
    refine pp1_ea C.hw m7 (by decide)
      (fun _ r => packPost1_a_load_add_c C.hw dvTmp2 dvTmp1 (sideOff + 1) r (by decide) m7
        (by (rw [f7, f6, f5, v4]) <;> decide) (packPost1_ge32 hbase_300) (by omega) hoff7)
      fun w8 m8 v8 f8 => ?_
    exact pp1_eb_done (pp1_emits_3 C.hw (by decide) (by decide) (by decide) (by decide) m8
      (by (rw [f8, f7, f6, f5, f4, f3, f2, f1, hp]) <;> decide)
      (by (rw [f8, f7, f6, f5, f4, f3, f2, f1, hTC]) <;> decide)
      (by (rw [f8, f7, f6, f5, f4, f3, f2, f1, hV]) <;> decide) v8 hp300 hp_hi)
      (le_of_eq (by ring))
  · intro _ w7 m7 f7
    exact pp1_eb_done (pp1_emits_nop m7
      (by (rw [f7, f6, f5, f4, f3, f2, f1, hp]) <;> decide)) (by omega)

private lemma pp1_emits_rkHJ {w R A u : ℕ} {Dc : ℕ → ℕ} (C : pp1_St6Ctx w)
    {wm : ℕ → ℕ} {s : Fin 6} {sideOff hj p0 : ℕ} (v : C.P.NewBase) (ix : Fin C.nX)
    (hs : (s = 4 ∧ sideOff = 0) ∨ (s = 5 ∧ sideOff = 2)) (hhj : hj < C.dJ)
    (hwm : ∀ a, wm a < 2 ^ w) (hS : pp1_St6State C wm) (hR : pp1_RTblOK C wm)
    (hNP : wm dvNewOpPtr = ix.val) (hE : wm dvE = hj)
    (hTgt : wm dvOpNArgs = ((canonPackedNewBaseEquiv C.P C.cf.eX).symm v).val)
    (hp : wm dvOpX = p0) (hp_lo : C.rk4P ≤ p0)
    (hp_hi : p0 + (pp1_rkHJList C s v ix hj).length < 2 ^ w) :
    pp1_Emits w R A u Dc (packSt6RKHJ C.m sideOff) dvOpX pp1_rkHJClobs
      (pp1_rkHJCost C.m w) wm p0 (pp1_rkHJList C s v ix hj) := by
  have hch := C.chain
  have hb_lt : ix.val * C.dJ + hj < C.nX * C.d * C.J :=
    (packPost1_mul_add_lt ix.isLt hhj).trans_eq (Nat.mul_assoc C.nX C.d C.J).symm
  have hq_le : C.nX * C.d * C.J ≤ C.nX * C.d * C.J * C.Q := Nat.le_mul_of_pos_right _ C.Q_pos
  have hre : C.rP + 4 * (C.nX * C.d * C.J * C.Q) = C.rawP := rfl
  have hp300 : 300 ≤ p0 := by omega
  dsimp only [packSt6RKHJ, mSeqList]
  apply pp1_eb_start
  refine pp1_ea C.hw hwm (by decide)
    (fun _ r => packPost1_a_mul_v C.hw dvTmpC dvNewOpPtr dvOpCnt r (by decide) (by decide)
      hwm hNP hS.dj C.dJ_half (by omega)) fun w1 m1 v1 f1 => ?_
  refine pp1_ea C.hw m1 (by decide)
    (fun _ r => packPost1_a_add_v C.hw dvTmpC dvTmpC dvE r (by decide) (by decide) m1 v1
      (by (rw [f1, hE]) <;> decide) (by omega)) fun w2 m2 v2 f2 => ?_
  have hS2 := (hS.fr1 (by decide) f1).fr1 (by decide) f2
  have hR2 := hR.frame fun a ha _ =>
    (pp1_fr1_hp f2 (by decide) (by omega)).trans (pp1_fr1_hp f1 (by decide) (by omega))
  have hTgt2 : w2 dvOpNArgs = ((canonPackedNewBaseEquiv C.P C.cf.eX).symm v).val := by
    (rw [f2, f1, hTgt]) <;> decide
  exact pp1_eb_end (pp1_emits_for0_c C.hw dvV dvVBnd dvOpX C.Q (packSt6RKQ C.m sideOff)
    [dvTmp1, dvTmp2, dvTmp3] (66 * w + 1440) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (pp1_st6_nso_rkQ C.m sideOff) (pp1_rkQList C s v ix hj) m2
    (by (rw [f2, f1, hp]) <;> decide) hp300 C.Q_w
    (fun k hk wk mwk hkv hkp hkle hkf =>
      pp1_emits_rkQ C v ix hs hhj hk mwk (hS2.fr_em (by omega) (by decide) (by decide) hkf)
        (hR2.frame fun a ha1 ha2 => pp1_em_hp hkf (by decide) (by decide)
          (by omega) (Or.inl (by omega)))
        (pp1_em_slot hkf hp300 (by decide) v2) hkv (pp1_em_slot hkf hp300 (by decide) hTgt2)
        hkp (by omega) (lt_of_le_of_lt hkle hp_hi)))
    (by decide) (by dsimp only [pp1_rkHJCost]; exact le_of_eq (by ring)) rfl

private lemma pp1_emits_rkCI {w R A u : ℕ} {Dc : ℕ → ℕ} (C : pp1_St6Ctx w)
    {wm : ℕ → ℕ} {s : Fin 6} {sideOff ci p0 : ℕ} (iw : Fin C.nX) (v : C.P.NewBase)
    (hs : (s = 4 ∧ sideOff = 0) ∨ (s = 5 ∧ sideOff = 2))
    (hci : ci < (pp1_candList C iw).length)
    (hwm : ∀ a, wm a < 2 ^ w) (hS : pp1_St6State C wm) (hR : pp1_RTblOK C wm)
    (hCw : pp1_writesList wm C.dedP (pp1_candList C iw))
    (hQ : wm dvQ = ci)
    (hTgt : wm dvOpNArgs = ((canonPackedNewBaseEquiv C.P C.cf.eX).symm v).val)
    (hp : wm dvOpX = p0) (hp_lo : C.rk4P ≤ p0)
    (hp_hi : p0 + (pp1_rkCIList C s iw v ci).length < 2 ^ w) :
    pp1_Emits w R A u Dc (packSt6RKCI C.m sideOff) dvOpX pp1_rkCIClobs
      (pp1_rkCICost C.m w) wm p0 (pp1_rkCIList C s iw v ci) := by
  have hch := C.chain
  have hde : C.dedP + C.NC = C.rk4P := rfl
  have hcle := pp1_candList_len_le C iw
  have hci' : ci < (canonRoleCandX (C.cf.eX iw)).length := by
    rwa [pp1_candList, List.length_map] at hci
  let ix := C.cf.eX.symm (canonRoleCandX (C.cf.eX iw))[ci]
  have hld : wm (C.dedP + ci) = ix.val := by
    rw [hCw ci hci]; simp [pp1_candList, ix]
  have hp300 : 300 ≤ p0 := by omega
  dsimp only [pp1_rkCIList] at hp_hi ⊢; rw [dif_pos hci'] at hp_hi ⊢
  dsimp only [packSt6RKCI, mSeqList]
  apply pp1_eb_start
  refine pp1_ea C.hw hwm (by decide)
    (fun _ r => packPost1_a_load_add_v C.hw dvNewOpPtr dvChArrPtr dvQ r (by decide) (by decide)
      hwm hS.dedp hQ (by omega) (by omega) hld) fun w1 m1 v1 f1 => ?_
  have hS1 := hS.fr1 (by decide) f1
  have hR1 := hR.frame fun a ha _ => pp1_fr1_hp f1 (by decide) (by omega)
  have hTgt1 : w1 dvOpNArgs = ((canonPackedNewBaseEquiv C.P C.cf.eX).symm v).val := by
    (rw [f1, hTgt]) <;> decide
  exact pp1_eb_end (pp1_emits_for0_v C.hw dvE dvEBnd dvOpX dvOpCnt (packSt6RKHJ C.m sideOff)
    pp1_rkHJClobs (pp1_rkHJCost C.m w) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (pp1_st6_nso_rkHJ C.m sideOff) (pp1_rkHJList C s v ix) m1 hS1.dj
    (by (rw [f1, hp]) <;> decide) hp300
    (fun k hk wk mwk hkv hkp hkle hkf =>
      pp1_emits_rkHJ C v ix hs hk mwk (hS1.fr_em (by omega) (by decide) (by decide) hkf)
        (hR1.frame fun a ha1 ha2 => pp1_em_hp hkf (by decide) (by decide)
          (by omega) (Or.inl (by omega)))
        (pp1_em_slot hkf hp300 (by decide) v1) hkv (pp1_em_slot hkf hp300 (by decide) hTgt1)
        hkp (by omega) (lt_of_le_of_lt hkle hp_hi)))
    (by decide) (by dsimp only [pp1_rkCICost, pp1_St6Ctx.dJ]; exact le_of_eq (by ring)) rfl

private lemma pp1_emits_buildRK {w R A u : ℕ} {Dc : ℕ → ℕ} (C : pp1_St6Ctx w)
    {wm : ℕ → ℕ} {s : Fin 6} {sideOff dstS dstP : ℕ} (iw : Fin C.nX) (ij : Fin C.J)
    (hs : (s = 4 ∧ sideOff = 0) ∨ (s = 5 ∧ sideOff = 2))
    (hdstS : 32 ≤ dstS ∧ dstS < 300) (hdst : wm dstS = dstP)
    (hd_lo : C.rk4P ≤ dstP) (hd_hi : dstP + 3 * C.dQ ≤ C.ch0P)
    (hwm : ∀ a, wm a < 2 ^ w) (hS : pp1_St6State C wm) (hR : pp1_RTblOK C wm)
    (hC : pp1_CandOK C iw wm)
    (hTgt : wm dvOpNArgs = ((canonPackedNewBaseEquiv C.P C.cf.eX).symm
      (C.cf.eX iw, canonTagEquiv C.m ij)).val) :
    pp1_Emits w R A u Dc (packSt6BuildRK C.m sideOff dstS) dvOpX
      (dvQ :: dvQBnd :: pp1_rkCIClobs) (pp1_rkCost C.m w) wm dstP
      (pp1_rkList C s (C.cf.eX iw, canonTagEquiv C.m ij)) := by
  let v : C.P.NewBase := (C.cf.eX iw, canonTagEquiv C.m ij)
  have hch := C.chain
  have hde : C.dedP + C.NC = C.rk4P := rfl
  have hcle := pp1_candList_len_le C iw
  have hrk_hi : dstP + (pp1_rkList C s v).length < 2 ^ w := by rw [pp1_rkList_len]; omega
  have heq := pp1_rkList_eq C s iw ij
  dsimp only [packSt6BuildRK, mSeqList]
  refine pp1_emits_mono (pp1_emits_setCur
    (c := 150 + (pp1_candList C iw).length * (pp1_rkCICost C.m w + 174))
    C.hw hdstS hwm hdst fun w1 m1 v1 f1 => ?_)
    (fun _ h => h) ?_ heq.symm
  · have hS1 := hS.fr1 (by decide) f1
    have hR1 := hR.frame fun a ha _ => pp1_fr1_hp f1 (by decide) (by omega)
    have hCw1 := pp1_writesList_frame hC.2 fun a ha _ => pp1_fr1_hp f1 (by decide) (by omega)
    have hTgt1 : w1 dvOpNArgs = ((canonPackedNewBaseEquiv C.P C.cf.eX).symm v).val := by
      (rw [f1, hTgt]) <;> decide
    exact pp1_emits_for0_v C.hw dvQ dvQBnd dvOpX dvOpCkt (packSt6RKCI C.m sideOff)
      pp1_rkCIClobs (pp1_rkCICost C.m w) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (pp1_st6_nso_rkCI C.m sideOff) (pp1_rkCIList C s iw v) m1
      ((f1 _ (by decide) (by decide)).trans hC.1) v1 (by omega)
      (fun k hk wk mwk hkv hkp hkle hkf =>
        pp1_emits_rkCI C iw v hs hk mwk (hS1.fr_em (by omega) (by decide) (by decide) hkf)
          (hR1.frame fun a ha1 ha2 => pp1_em_hp hkf (by decide) (by decide)
            (by omega) (Or.inl (by omega)))
          (pp1_writesList_frame hCw1 fun a ha1 ha2 => pp1_em_hp hkf (by decide) (by decide)
            (by omega) (Or.inl (by omega)))
          hkv (pp1_em_slot hkf (by omega) (by decide) hTgt1) hkp (by omega)
          (lt_of_le_of_lt (hkle.trans_eq (congrArg (dstP + List.length ·) heq.symm)) hrk_hi))
  · have hm : (pp1_candList C iw).length * (pp1_rkCICost C.m w + 174) ≤
        packSt6NCand C.m * (pp1_rkCICost C.m w + 174) :=
      Nat.mul_le_mul_right (pp1_rkCICost C.m w + 174) hcle
    dsimp only [pp1_rkCost]; omega

/-! ### §8: Child-List Emission, `GBody`/`JBody`/`WBody`, `FillPi`, and Top-Level Soundness -/

/-! #### §8a: `packSt6EmitThick`, `packSt6EmitThin`, `packSt6EmitRole`, `packSt6EmitCh` -/

private noncomputable def pp1_v1Idx {w : ℕ} (C : pp1_St6Ctx w) (v : C.P.Phase1Pos) : ℕ :=
  ((packPhase1PosEquiv C.P C.cf.eX).symm v).val

private noncomputable def pp1_newPosOf {w : ℕ} (C : pp1_St6Ctx w)
    (iw : Fin C.nX) (ij : Fin C.J) (ig : Fin C.G2) : C.P.NewPos :=
  ((C.cf.eX iw, canonTagEquiv C.m ij), natToVec C.P.L' ig.val)

private lemma pp1_newBase_symm_val {w : ℕ} (C : pp1_St6Ctx w) (iw : Fin C.nX) (ij : Fin C.J) :
    ((canonPackedNewBaseEquiv C.P C.cf.eX).symm (C.cf.eX iw, canonTagEquiv C.m ij)).val =
      iw.val * C.J + ij.val := by
  rw [canonPackedNewBaseEquiv_symm_val, Equiv.symm_apply_apply]
  change iw.val * C.J + ((canonTagEquiv C.m).symm (canonTagEquiv C.m ij)).val = _
  rw [Equiv.symm_apply_apply]

private lemma pp1_newPos_symm_val {w : ℕ} (C : pp1_St6Ctx w)
    (iw : Fin C.nX) (ij : Fin C.J) (ig : Fin C.G2) :
    ((packNewPosEquiv C.P C.cf.eX).symm (pp1_newPosOf C iw ij ig)).val =
      (iw.val * C.J + ij.val) * C.G2 + ig.val := by
  let nb : C.P.NewBase := (C.cf.eX iw, canonTagEquiv C.m ij)
  let gv : Fin C.P.L' → ZMod 2 := natToVec C.P.L' ig.val
  change ((pureFinProdEquiv (Nat.two_pow_pos C.P.L') (canonPackedNewBaseEquiv C.P C.cf.eX)
    (finVecEquiv C.P.L').symm).symm (nb, gv)).val = _
  rw [pureFinProdEquiv_symm_val]
  dsimp only [nb, gv]
  rw [pp1_newBase_symm_val]
  change (iw.val * C.J + ij.val) * C.G2 + vecToNat (natToVec C.P.L' ig.val) = _
  rw [vecToNat_natToVec_of_lt (show ig.val < 2 ^ C.P.L' from ig.isLt)]

private lemma pp1_pos_lt {w : ℕ} (C : pp1_St6Ctx w) {iy lw : ℕ}
    (hiy : iy < C.nX) (hlw : lw < 2 ^ C.cf.G.L) :
    C.numW + iy * 2 ^ C.cf.G.L + lw < 2 ^ w := by
  have h1 : iy * 2 ^ C.cf.G.L + lw < C.numPos := packPost1_mul_add_lt hiy hlw
  have h2 : C.numW + C.numPos ≤ C.chHdrP := by
    dsimp only [pp1_St6Ctx.chHdrP, pp1_St6Ctx.numV1]; omega
  have := C.chain; omega

private lemma pp1_v1Idx_inr_inl {w : ℕ} (C : pp1_St6Ctx w) (y : C.cf.G.X) (lw : C.cf.G.Lane) :
    pp1_v1Idx C (.inr (.inl (y, lw))) =
      C.numW + (C.cf.eX.symm y).val * 2 ^ C.cf.G.L + vecToNat lw := by
  dsimp only [pp1_v1Idx]
  rw [packPhase1PosEquiv_symm_inr_inl]
  change C.numW + ((C.cf.eX.symm y).val * 2 ^ C.cf.G.L + vecToNat lw) = _
  omega

private lemma pp1_v1Idx_inr_inr {w : ℕ} (C : pp1_St6Ctx w) (k : C.P.Key)
    (r : Fin C.P.L' → ZMod 2) (kb : Fin 2) :
    pp1_v1Idx C (.inr (.inr (C.P.pieceOf k r, kb))) =
      C.off2 + ((((((C.cf.eX.symm k.1).val * C.d + k.2.1.val) * C.J +
        ((canonTagEquiv C.m).symm k.2.2.1).val) * C.G2 + vecToNat r) * C.Q +
          k.2.2.2.val) * 2 + kb.val) := by
  dsimp only [pp1_v1Idx]
  rw [packPhase1PosEquiv_symm_inr_inr, LanePackSetup.pieceOf, packPieceEquiv_symm_val,
    packBundleEquiv_symm_val]
  have hd1 : (C.cf.eX.symm k.1).val * C.cf.G.d = (C.cf.eX.symm k.1).val * C.d :=
    congrArg ((C.cf.eX.symm k.1).val * ·) C.hd
  rw [hd1]
  change C.numW + (C.numPos + ((((((C.cf.eX.symm k.1).val * C.d + k.2.1.val) * C.J +
    ((canonTagEquiv C.m).symm k.2.2.1).val) * C.G2 + vecToNat r) * C.Q +
      k.2.2.2.val) * 2 + kb.val)) = _
  dsimp only [pp1_St6Ctx.off2]; omega

private noncomputable def pp1_thickUList {w : ℕ} (C : pp1_St6Ctx w)
    (iw : Fin C.nX) (ij : Fin C.J) (ig : Fin C.G2) (uv : ℕ) : List ℕ :=
  if pp1_parity (C.m + 2) (vecToNat (C.P.col (C.cf.eX iw)) &&& uv) = 0 then []
  else (List.range C.d).flatMap fun sv =>
    [C.numW + iw.val * 2 ^ C.cf.G.L + pp1_packLane C.m uv sv ij.val ig.val]

private noncomputable def pp1_thickList {w : ℕ} (C : pp1_St6Ctx w)
    (iw : Fin C.nX) (ij : Fin C.J) (ig : Fin C.G2) : List ℕ :=
  (List.range (2 ^ (C.m + 2))).flatMap (pp1_thickUList C iw ij ig)

private noncomputable def pp1_thinPrepList {w : ℕ} (C : pp1_St6Ctx w)
    (iy : Fin C.nX) (hv j1 g1 : ℕ) : List ℕ :=
  (List.range (2 ^ (C.m + 2))).flatMap fun uv =>
    if pp1_parity (C.m + 2) (vecToNat (C.P.col (C.cf.eX iy)) &&& uv) = 0 then
      [C.numW + iy.val * 2 ^ C.cf.G.L + pp1_packLane C.m uv hv j1 g1]
    else []

private noncomputable def pp1_thinHList {w : ℕ} (C : pp1_St6Ctx w)
    (iw : Fin C.nX) (ij : Fin C.J) (ig : Fin C.G2) (h : ℕ) : List ℕ :=
  if hh : h < C.cf.G.d then
    if C.ℓ then
      let bh := C.cf.G.inBase (C.cf.eX iw) ⟨h, hh⟩
      pp1_thinPrepList C (C.cf.eX.symm bh.1) bh.2.val
        ((ij.val ^^^ vecToNat (C.P.displParts bh).2.2.1) ^^^ vecToNat (C.P.phi bh.1))
        (ig.val ^^^ vecToNat (C.P.displParts bh).2.2.2)
    else
      pp1_thinPrepList C iw h (ij.val ^^^ vecToNat (C.P.phi (C.cf.eX iw))) ig.val
  else []

private noncomputable def pp1_thinList {w : ℕ} (C : pp1_St6Ctx w)
    (iw : Fin C.nX) (ij : Fin C.J) (ig : Fin C.G2) : List ℕ :=
  (List.range C.d).flatMap (pp1_thinHList C iw ij ig)

private noncomputable def pp1_roleSegList {w : ℕ} (C : pp1_St6Ctx w)
    (s : Fin 6) (kb : Fin 2) (iw : Fin C.nX) (ij : Fin C.J) (ig : Fin C.G2) : List ℕ :=
  let v : C.P.NewBase := (C.cf.eX iw, canonTagEquiv C.m ij)
  (List.range C.dQ).flatMap fun t =>
    if ht : t < C.dQ then
      let k := ((canonRoleKeys C.P C.ℓ s v)[t]'(ht.trans_eq (pp1_rk_len C s v).symm)).1
      [pp1_v1Idx C (.inr (.inr (C.P.pieceOf k
        (natToVec C.P.L' ig.val - canonRoleOff C.P C.ℓ k s), kb)))]
    else []

private noncomputable def pp1_chList {w : ℕ} (C : pp1_St6Ctx w) (S : LaneState C.cf.G)
    (iw : Fin C.nX) (ij : Fin C.J) (ig : Fin C.G2) : List ℕ :=
  (canonPack6Children C.P S C.ℓ (pp1_newPosOf C iw ij ig)).map fun v => pp1_v1Idx C v.1

private lemma pp1_thinU_map_eq {w : ℕ} (C : pp1_St6Ctx w) (β : C.P.Bundle) :
    (canonThinUList C.P β.1).map (fun U => pp1_v1Idx C (.inr (.inl (C.P.cPos β U.1)))) =
      pp1_thinPrepList C (C.cf.eX.symm β.1) β.2.1.val
        (vecToNat β.2.2.1 ^^^ vecToNat (C.P.phi β.1)) (vecToNat β.2.2.2) := by
  have hm : ∀ (l : List (C.P.ThinU β.1)) (g : C.P.ThinU β.1 → ℕ),
      l.map g = l.flatMap fun u => [g u] := fun l g => by
    induction l with | nil => rfl | cons _ _ ih => simp [ih]
  rw [hm, canonThinUList, pp1_filterMap_flatMap, pp1_allBool_flatMap]
  change (List.range (2 ^ (C.m + 2))).flatMap _ = _
  dsimp only [pp1_thinPrepList]
  refine List.flatMap_congr fun uv huv => ?_
  have hult : uv < 2 ^ (C.m + 2) := List.mem_range.mp huv
  have hiff : LanePackSetup.dot (C.P.col β.1) (natToVec (C.P.m + 2) uv) = 0 ↔
      pp1_parity (C.m + 2) (vecToNat (C.P.col (C.cf.eX (C.cf.eX.symm β.1))) &&& uv) = 0 := by
    rw [Equiv.apply_symm_apply]; exact pp1_dot_col_nat_zero (C.P.col β.1) uv
  by_cases h0 : LanePackSetup.dot (C.P.col β.1) (natToVec (C.P.m + 2) uv) = 0
  · rw [dif_pos h0, Option.elim_some, if_pos (hiff.mp h0)]
    dsimp only [LanePackSetup.cPos]
    rw [pp1_v1Idx_inr_inl, pp1_cLane_val,
      show @vecToNat (C.P.m + 2) (natToVec (C.P.m + 2) uv) = uv from
        vecToNat_natToVec_of_lt hult]
    rfl
  · rw [dif_neg h0, Option.elim_none, if_neg (mt hiff.mpr h0)]

private lemma pp1_roleSeg_eq {w : ℕ} (C : pp1_St6Ctx w) (s : Fin 6) (kb : Fin 2)
    (iw : Fin C.nX) (ij : Fin C.J) (ig : Fin C.G2) :
    let p := pp1_newPosOf C iw ij ig
    ((canonRoleKeys C.P C.ℓ s p.1).map fun k =>
      pp1_v1Idx C (.inr (.inr (C.P.pieceOf k.1 (p.2 - canonRoleOff C.P C.ℓ k.1 s), kb)))) =
      pp1_roleSegList C s kb iw ij ig := by
  intro p
  let ks := canonRoleKeys C.P C.ℓ s p.1
  have hlen : ks.length = C.dQ := pp1_rk_len C s p.1
  have hm : ∀ (g : {k : C.P.Key // canonRoleBase C.P C.ℓ k s = p.1} → ℕ),
      ks.map g = ks.flatMap fun k => [g k] := fun g => by
    induction ks with | nil => rfl | cons _ _ ih => simp [ih]
  rw [hm, pp1_list_flatMap_eq_range]
  have hrg : List.range ks.length = List.range C.dQ := congrArg List.range hlen
  rw [hrg]; dsimp only [pp1_roleSegList]
  refine List.flatMap_congr fun t _ => ?_
  by_cases ht : t < C.dQ
  · rw [dif_pos (ht.trans_eq hlen.symm), dif_pos ht]; rfl
  · rw [dif_neg (fun h => ht (h.trans_eq hlen)), dif_neg ht]

private lemma pp1_chList_eq {w : ℕ} (C : pp1_St6Ctx w) (S : LaneState C.cf.G)
    (iw : Fin C.nX) (ij : Fin C.J) (ig : Fin C.G2) :
    pp1_chList C S iw ij ig =
      [(iw.val * C.J + ij.val) * C.G2 + ig.val] ++
        (pp1_thickList C iw ij ig ++ (pp1_thinList C iw ij ig ++
          (pp1_roleSegList C 4 0 iw ij ig ++ pp1_roleSegList C 5 1 iw ij ig))) := by
  let p := pp1_newPosOf C iw ij ig
  have h0 : pp1_chList C S iw ij ig =
      ((canonPack6Children C.P S C.ℓ p).map Subtype.val).map (pp1_v1Idx C) := by
    rw [List.map_map]; rfl
  rw [h0, pp1_pack6Children_map_val]
  simp only [List.map_append, List.map_singleton, List.append_assoc]
  have hs0 : pp1_v1Idx C (Sum.inl p) = (iw.val * C.J + ij.val) * C.G2 + ig.val := by
    dsimp only [pp1_v1Idx]; rw [packPhase1PosEquiv_symm_inl, pp1_newPos_symm_val]
  have hjt : vecToNat p.1.2 = ij.val := pp1_tag_val C.m ij
  have hgt : vecToNat p.2 = ig.val :=
    vecToNat_natToVec_of_lt (show ig.val < 2 ^ C.P.L' from ig.isLt)
  have hs1 : ((((allBoolZModVecs (C.P.m + 2)).filter fun U =>
        decide (LanePackSetup.dot (C.P.col p.1.1) U = 1)).flatMap fun U =>
      (allBoolZModVecs C.P.m).map fun s =>
        (Sum.inr (Sum.inl (p.1.1, C.P.laneEquiv.symm (U, s, p.1.2, p.2))) :
          C.P.Phase1Pos))).map (pp1_v1Idx C) = pp1_thickList C iw ij ig := by
    rw [List.map_flatMap, pp1_filter_flatMap, pp1_allBool_flatMap]
    change (List.range (2 ^ (C.m + 2))).flatMap _ = _
    dsimp only [pp1_thickList]
    refine List.flatMap_congr fun uv huv => ?_
    dsimp only [pp1_thickUList]
    have hult : uv < 2 ^ (C.m + 2) := List.mem_range.mp huv
    have hiff : LanePackSetup.dot (C.P.col p.1.1) (natToVec (C.P.m + 2) uv) = 1 ↔
        pp1_parity (C.m + 2) (vecToNat (C.P.col (C.cf.eX iw)) &&& uv) ≠ 0 :=
      pp1_dot_col_nat_one (C.P.col p.1.1) uv
    by_cases h1 : LanePackSetup.dot (C.P.col p.1.1) (natToVec (C.P.m + 2) uv) = 1
    · rw [if_pos (decide_eq_true h1), if_neg (hiff.mp h1), List.map_map]
      have hm : ∀ (l : List (Fin C.P.m → ZMod 2)) (g : (Fin C.P.m → ZMod 2) → ℕ),
          l.map g = l.flatMap fun s => [g s] := fun l g => by
        induction l with | nil => rfl | cons _ _ ih => simp [ih]
      rw [hm, pp1_allBool_flatMap]
      change (List.range C.d).flatMap _ = _
      refine List.flatMap_congr fun sv hsv => ?_
      have hslt : sv < C.d := List.mem_range.mp hsv
      dsimp only [Function.comp_apply]
      rw [pp1_v1Idx_inr_inl, pp1_laneEquiv_symm_val,
        show (C.cf.eX.symm p.1.1).val = iw.val by
          dsimp only [p, pp1_newPosOf]; rw [Equiv.symm_apply_apply],
        show vecToNat (natToVec (C.P.m + 2) uv) = uv from vecToNat_natToVec_of_lt hult,
        show vecToNat (natToVec C.P.m sv) = sv from vecToNat_natToVec_of_lt hslt,
        hjt, hgt]
      rfl
    · rw [if_neg (by simp [h1]), if_pos (by by_contra hn; exact h1 (hiff.mpr hn))]
  have hs2 : (if C.ℓ then
        (List.finRange C.cf.G.d).flatMap fun h' =>
          let bh := C.cf.G.inBase p.1.1 h'
          (canonThinUList C.P bh.1).map fun U =>
            (Sum.inr (Sum.inl (C.P.cPos (bh.1, bh.2, p.1.2 - (C.P.displParts bh).2.2.1,
              p.2 - (C.P.displParts bh).2.2.2) U.1)) : C.P.Phase1Pos)
      else
        (List.finRange C.cf.G.d).flatMap fun h₀ =>
          (canonThinUList C.P p.1.1).map fun U =>
            (Sum.inr (Sum.inl (C.P.cPos (p.1.1, h₀, p.1.2, p.2) U.1)) :
              C.P.Phase1Pos)).map (pp1_v1Idx C) = pp1_thinList C iw ij ig := by
    dsimp only [pp1_thinList]
    cases hℓ : C.ℓ
    · simp only [Bool.false_eq_true, ↓reduceIte, List.map_flatMap, List.map_map]
      rw [pp1_finRange_flatMap_eq C.hd]
      refine List.flatMap_congr fun h _ => ?_
      dsimp only [pp1_thinHList]
      simp only [hℓ, Bool.false_eq_true, ↓reduceIte]
      split_ifs with hh
      · have ht := pp1_thinU_map_eq C (p.1.1, ⟨h, hh⟩, p.1.2, p.2)
        refine ht.trans ?_
        dsimp only
        rw [hjt, hgt]
        have he : C.cf.eX.symm p.1.1 = iw := Equiv.symm_apply_apply _ _
        rw [he]; rfl
      · rfl
    · simp only [↓reduceIte, List.map_flatMap, List.map_map]
      rw [pp1_finRange_flatMap_eq C.hd]
      refine List.flatMap_congr fun h _ => ?_
      dsimp only [pp1_thinHList]
      simp only [hℓ, ↓reduceIte]
      split_ifs with hh
      · let bh := C.cf.G.inBase p.1.1 ⟨h, hh⟩
        have ht := pp1_thinU_map_eq C
          (bh.1, bh.2, p.1.2 - (C.P.displParts bh).2.2.1, p.2 - (C.P.displParts bh).2.2.2)
        refine ht.trans ?_
        dsimp only
        rw [pp1_vecToNat_sub, pp1_vecToNat_sub, hjt, hgt]; rfl
      · rfl
  rw [hs0, hs1, hs2, List.map_map, List.map_map]
  exact congrArg (fun z => _ ++ (_ ++ (_ ++ z)))
    (congrArg₂ (· ++ ·) (pp1_roleSeg_eq C 4 0 iw ij ig) (pp1_roleSeg_eq C 5 1 iw ij ig))

private lemma pp1_chList_len_le {w : ℕ} (C : pp1_St6Ctx w) (S : LaneState C.cf.G)
    (iw : Fin C.nX) (ij : Fin C.J) (ig : Fin C.G2) :
    (pp1_chList C S iw ij ig).length ≤ C.maxCh := by
  dsimp only [pp1_chList]; rw [List.length_map]
  exact canonPack6Children_length_le C.P C.P.roleCounts S C.ℓ _

private def pp1_thickUClobs : List ℕ := [dvV, dvVBnd, dvTmp1] ++ pp1_dotClobs
private def pp1_thickClobs : List ℕ :=
  [dvTmpC, dvTmpD, dvTmpE, dvTmp1, dvTmp2, dvE, dvEBnd, dvV, dvVBnd] ++ pp1_dotClobs
private def pp1_thinPrepClobs : List ℕ :=
  [dvTmpC, dvTmpD, dvTmpE, dvTmp1, dvTmp2, dvV, dvVBnd] ++ pp1_dotClobs
private def pp1_thinHClobs : List ℕ :=
  [dvAux0, dvAux1, dvAux2, dvAux3] ++ pp1_thinPrepClobs
private def pp1_emitRoleClobs : List ℕ := [dvE, dvEBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4]
private def pp1_emitChClobs : List ℕ :=
  [dvE, dvEBnd, dvV, dvVBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4,
    dvTmpC, dvTmpD, dvTmpE, dvAux0, dvAux1, dvAux2, dvAux3] ++ pp1_dotClobs

private def pp1_thickUCost (m : ℕ) : ℕ := pp1_dotCost m + 200 + 2 ^ m * 854
private def pp1_thickCost (m : ℕ) : ℕ := 900 + 2 ^ (m + 2) * (pp1_thickUCost m + 174)
private def pp1_thinUCost (m : ℕ) : ℕ := pp1_dotCost m + 490
private def pp1_thinPrepCost (m : ℕ) : ℕ := 1140 + 2 ^ (m + 2) * (pp1_thinUCost m + 174)
private def pp1_thinHCost (m w : ℕ) : ℕ := 66 * w + 1850 + pp1_thinPrepCost m
private def pp1_thinCost (m w : ℕ) : ℕ := 150 + 2 ^ m * (pp1_thinHCost m w + 174)
private def pp1_emitRoleCost (m w : ℕ) : ℕ :=
  150 + (2 ^ m * lanePackQ (2 ^ m)) * (132 * w + 1994)
private def pp1_emitChCost (m w : ℕ) : ℕ :=
  200 + pp1_thickCost m + pp1_thinCost m w + 2 * pp1_emitRoleCost m w

private lemma pp1_emits_thickU {w R A u : ℕ} {Dc : ℕ → ℕ} (C : pp1_St6Ctx w)
    {wm : ℕ → ℕ} {p0 uv : ℕ} (iw : Fin C.nX) (ij : Fin C.J) (ig : Fin C.G2)
    (huv : uv < 2 ^ (C.m + 2)) (hwm : ∀ a, wm a < 2 ^ w)
    (hE : wm dvE = uv)
    (hTE : wm dvTmpE = vecToNat (C.P.col (C.cf.eX iw)))
    (hTC : wm dvTmpC = C.numW + iw.val * 2 ^ C.cf.G.L)
    (hTD : wm dvTmpD = (ij.val * 2 ^ (2 * C.m + 2)) ^^^ (ig.val * 2 ^ lanePackBits C.m))
    (hp : wm dvHeap = p0) (hp300 : 300 ≤ p0)
    (hp_hi : p0 + (pp1_thickUList C iw ij ig uv).length < 2 ^ w) :
    pp1_Emits w R A u Dc (packSt6EmitThickU C.m) dvHeap pp1_thickUClobs
      (pp1_thickUCost C.m) wm p0 (pp1_thickUList C iw ij ig uv) := by
  dsimp only [packSt6EmitThickU, mSeqList, pp1_thickUList] at hp_hi ⊢
  apply pp1_eb_start
  refine pp1_eb_run C.hw hwm (by decide)
    (pp1_runs_dot C (by decide) (by decide) hwm hTE hE) fun w1 m1 v1 f1 => ?_
  refine pp1_eb_if C.hw (by decide) m1 v1 ?_ ?_
  · intro _ w2 m2 f2
    exact pp1_eb_done (pp1_emits_nop m2 (by (rw [f2, f1, hp]) <;> decide))
      (by dsimp only [pp1_thickUCost]; omega)
  · intro hnz w2 m2 f2
    rw [if_neg hnz] at hp_hi
    have hE2 : w2 dvE = uv := by (rw [f2, f1, hE]) <;> decide
    have hTC2 : w2 dvTmpC = C.numW + iw.val * 2 ^ C.cf.G.L := by (rw [f2, f1, hTC]) <;> decide
    have hTD2 : w2 dvTmpD = (ij.val * 2 ^ (2 * C.m + 2)) ^^^ (ig.val * 2 ^ lanePackBits C.m) := by
      (rw [f2, f1, hTD]) <;> decide
    refine pp1_eb_end (pp1_emits_for0_c C.hw dvV dvVBnd dvHeap C.d (packSt6EmitThickS C.m)
      [dvTmp1] 680 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (pp1_st6_nso_thickS C.m) _ m2
      (by (rw [f2, f1, hp]) <;> decide) hp300 C.d_w
      (fun sv hsv wk mwk hkv hkp hkle hkf => ?_))
      (by decide) (by dsimp only [pp1_thickUCost]; exact le_of_eq (by ring)) rfl
    have hpl : pp1_packLane C.m uv sv ij.val ig.val < 2 ^ C.cf.G.L :=
      (pp1_packLane_lt huv hsv ij.isLt ig.isLt).trans_eq (congrArg (2 ^ ·) C.hL.symm)
    dsimp only [packSt6EmitThickS, mSeqList]
    apply pp1_eb_start
    refine pp1_ea C.hw mwk (by decide)
      (fun _ r => packPost1_a_shl_c C.hw dvTmp1 dvV (C.m + 2) r (by decide) mwk hkv
        C.bits_w.2.2.2.1 (lt_trans (C.s_shl_lt hsv) C.two_pow_L_w)) fun a1 ma1 va1 fa1 => ?_
    refine pp1_ea C.hw ma1 (by decide)
      (fun _ r => packPost1_a_xor_v C.hw dvTmp1 dvE dvTmp1 r (by decide) (by decide) ma1
        ((fa1 _ (by decide) (by decide)).trans (pp1_em_slot hkf hp300 (by decide) hE2)) va1)
      fun a2 ma2 va2 fa2 => ?_
    refine pp1_ea C.hw ma2 (by decide)
      (fun _ r => packPost1_a_xor_v C.hw dvTmp1 dvTmp1 dvTmpD r (by decide) (by decide) ma2 va2
        ((fa2 _ (by decide) (by decide)).trans ((fa1 _ (by decide) (by decide)).trans
          (pp1_em_slot hkf hp300 (by decide) hTD2)))) fun a3 ma3 va3 fa3 => ?_
    have va3' : a3 dvTmp1 = pp1_packLane C.m uv sv ij.val ig.val := by
      rw [va3]; dsimp only [pp1_packLane]; simp only [Nat.xor_assoc]
    refine pp1_ea C.hw ma3 (by decide)
      (fun _ r => packPost1_a_add_v C.hw dvTmp1 dvTmpC dvTmp1 r (by decide) (by decide) ma3
        ((fa3 _ (by decide) (by decide)).trans ((fa2 _ (by decide) (by decide)).trans
          ((fa1 _ (by decide) (by decide)).trans (pp1_em_slot hkf hp300 (by decide) hTC2))))
        va3' (pp1_pos_lt C iw.isLt hpl)) fun a4 ma4 va4 fa4 => ?_
    exact pp1_eb_done (pp1_emits_1 C.hw (by decide) (by decide) ma4
      (by (rw [fa4, fa3, fa2, fa1, hkp]) <;> decide) va4
      (le_trans hp300 (Nat.le_add_right _ _)) (lt_of_le_of_lt hkle hp_hi)) (by decide)

private lemma pp1_emits_thick {w R A u : ℕ} {Dc : ℕ → ℕ} (C : pp1_St6Ctx w)
    {wm : ℕ → ℕ} {p0 : ℕ} (iw : Fin C.nX) (ij : Fin C.J) (ig : Fin C.G2)
    (hwm : ∀ a, wm a < 2 ^ w) (hS : pp1_St6State C wm)
    (hI : wm dvI = iw.val) (hJ : wm dvJ = ij.val) (hQ : wm dvQ = ig.val)
    (hp : wm dvHeap = p0) (hp300 : 300 ≤ p0)
    (hp_hi : p0 + (pp1_thickList C iw ij ig).length < 2 ^ w) :
    pp1_Emits w R A u Dc (packSt6EmitThick C.m) dvHeap pp1_thickClobs
      (pp1_thickCost C.m) wm p0 (pp1_thickList C iw ij ig) := by
  have hpos0 := pp1_pos_lt C iw.isLt (Nat.two_pow_pos C.cf.G.L)
  dsimp only [packSt6EmitThick, mSeqList]
  apply pp1_eb_start
  refine pp1_ea C.hw hwm (by decide)
    (fun _ r => packPost1_a_load_add_v C.hw dvTmpE dvColArrPtr dvI r (by decide) (by decide)
      hwm hS.inp.cp hI (packPost1_ge32 C.h300_c) (C.col_lt iw.isLt) (hS.inp.col_val iw))
    fun w1 m1 v1 f1 => ?_
  refine pp1_ea C.hw m1 (by decide)
    (fun _ r => packPost1_a_shl_v C.hw dvTmpC dvI dvCurL r (by decide) (by decide) m1
      (by (rw [f1, hI]) <;> decide) (by (rw [f1, hS.inp.l]) <;> decide)
      C.L_lt_w (by omega)) fun w2 m2 v2 f2 => ?_
  refine pp1_ea C.hw m2 (by decide)
    (fun _ r => packPost1_a_add_v C.hw dvTmpC dvP2 dvTmpC r (by decide) (by decide) m2
      (by (rw [f2, f1, hS.p2]) <;> decide) v2 (by omega)) fun w3 m3 v3 f3 => ?_
  refine pp1_ea C.hw m3 (by decide)
    (fun _ r => packPost1_a_shl_c C.hw dvTmp1 dvJ (2 * C.m + 2) r (by decide) m3
      (by (rw [f3, f2, f1, hJ]) <;> decide) C.bits_w.2.2.1
      (lt_trans (C.j_shl_lt ij.isLt) C.two_pow_L_w)) fun w4 m4 v4 f4 => ?_
  refine pp1_ea C.hw m4 (by decide)
    (fun _ r => packPost1_a_shl_c C.hw dvTmp2 dvQ (lanePackBits C.m) r (by decide) m4
      (by (rw [f4, f3, f2, f1, hQ]) <;> decide) C.bits_w.2.1
      (lt_trans (C.g_shl_lt ig.isLt) C.two_pow_L_w)) fun w5 m5 v5 f5 => ?_
  refine pp1_ea C.hw m5 (by decide)
    (fun _ r => packPost1_a_xor_v C.hw dvTmpD dvTmp1 dvTmp2 r (by decide) (by decide) m5
      (by (rw [f5, v4]) <;> decide) v5) fun w6 m6 v6 f6 => ?_
  have hTE6 : w6 dvTmpE = vecToNat (C.P.col (C.cf.eX iw)) := by
    (rw [f6, f5, f4, f3, f2, v1]) <;> decide
  have hTC6 : w6 dvTmpC = C.numW + iw.val * 2 ^ C.cf.G.L := by
    (rw [f6, f5, f4, v3]) <;> decide
  exact pp1_eb_end (pp1_emits_for0_c C.hw dvE dvEBnd dvHeap (2 ^ (C.m + 2))
    (packSt6EmitThickU C.m) pp1_thickUClobs (pp1_thickUCost C.m)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (pp1_st6_nso_thickU C.m) (pp1_thickUList C iw ij ig) m6
    (by (rw [f6, f5, f4, f3, f2, f1, hp]) <;> decide) hp300 C.d4_w
    (fun k hk wk mwk hkv hkp hkle hkf =>
      pp1_emits_thickU C iw ij ig hk mwk hkv
        (pp1_em_slot hkf hp300 (by decide) hTE6) (pp1_em_slot hkf hp300 (by decide) hTC6)
        (pp1_em_slot hkf hp300 (by decide) v6) hkp
        (le_trans hp300 (Nat.le_add_right _ _)) (lt_of_le_of_lt hkle hp_hi)))
    (by decide) (by dsimp only [pp1_thickCost]; exact le_of_eq (by ring)) rfl

private lemma pp1_emits_thinPrep {w R A u : ℕ} {Dc : ℕ → ℕ} (C : pp1_St6Ctx w)
    {wm : ℕ → ℕ} {p0 hv j1 g1 : ℕ} (iy : Fin C.nX)
    (hhv : hv < C.d) (hj1 : j1 < C.J) (hg1 : g1 < C.G2)
    (hwm : ∀ a, wm a < 2 ^ w) (hS : pp1_St6State C wm)
    (hA0 : wm dvAux0 = iy.val) (hA1 : wm dvAux1 = hv)
    (hA2 : wm dvAux2 = j1) (hA3 : wm dvAux3 = g1)
    (hp : wm dvHeap = p0) (hp300 : 300 ≤ p0)
    (hp_hi : p0 + (pp1_thinPrepList C iy hv j1 g1).length < 2 ^ w) :
    pp1_Emits w R A u Dc (packSt6EmitThinPrep C.m) dvHeap pp1_thinPrepClobs
      (pp1_thinPrepCost C.m) wm p0 (pp1_thinPrepList C iy hv j1 g1) := by
  have hpos0 := pp1_pos_lt C iy.isLt (Nat.two_pow_pos C.cf.G.L)
  dsimp only [packSt6EmitThinPrep, mSeqList]
  apply pp1_eb_start
  refine pp1_ea C.hw hwm (by decide)
    (fun _ r => packPost1_a_load_add_v C.hw dvTmpE dvColArrPtr dvAux0 r (by decide) (by decide)
      hwm hS.inp.cp hA0 (packPost1_ge32 C.h300_c) (C.col_lt iy.isLt) (hS.inp.col_val iy))
    fun w1 m1 v1 f1 => ?_
  refine pp1_ea C.hw m1 (by decide)
    (fun _ r => packPost1_a_shl_v C.hw dvTmpC dvAux0 dvCurL r (by decide) (by decide) m1
      (by (rw [f1, hA0]) <;> decide) (by (rw [f1, hS.inp.l]) <;> decide)
      C.L_lt_w (by omega)) fun w2 m2 v2 f2 => ?_
  refine pp1_ea C.hw m2 (by decide)
    (fun _ r => packPost1_a_add_v C.hw dvTmpC dvP2 dvTmpC r (by decide) (by decide) m2
      (by (rw [f2, f1, hS.p2]) <;> decide) v2 (by omega)) fun w3 m3 v3 f3 => ?_
  refine pp1_ea C.hw m3 (by decide)
    (fun _ r => packPost1_a_shl_c C.hw dvTmp1 dvAux1 (C.m + 2) r (by decide) m3
      (by (rw [f3, f2, f1, hA1]) <;> decide) C.bits_w.2.2.2.1
      (lt_trans (C.s_shl_lt hhv) C.two_pow_L_w)) fun w4 m4 v4 f4 => ?_
  refine pp1_ea C.hw m4 (by decide)
    (fun _ r => packPost1_a_shl_c C.hw dvTmp2 dvAux2 (2 * C.m + 2) r (by decide) m4
      (by (rw [f4, f3, f2, f1, hA2]) <;> decide) C.bits_w.2.2.1
      (lt_trans (C.j_shl_lt hj1) C.two_pow_L_w)) fun w5 m5 v5 f5 => ?_
  refine pp1_ea C.hw m5 (by decide)
    (fun _ r => packPost1_a_xor_v C.hw dvTmpD dvTmp1 dvTmp2 r (by decide) (by decide) m5
      (by (rw [f5, v4]) <;> decide) v5) fun w6 m6 v6 f6 => ?_
  refine pp1_ea C.hw m6 (by decide)
    (fun _ r => packPost1_a_shl_c C.hw dvTmp1 dvAux3 (lanePackBits C.m) r (by decide) m6
      (by (rw [f6, f5, f4, f3, f2, f1, hA3]) <;> decide) C.bits_w.2.1
      (lt_trans (C.g_shl_lt hg1) C.two_pow_L_w)) fun w7 m7 v7 f7 => ?_
  refine pp1_ea C.hw m7 (by decide)
    (fun _ r => packPost1_a_xor_v C.hw dvTmpD dvTmpD dvTmp1 r (by decide) (by decide) m7
      (by (rw [f7, v6]) <;> decide) v7) fun w8 m8 v8 f8 => ?_
  have hTE8 : w8 dvTmpE = vecToNat (C.P.col (C.cf.eX iy)) := by
    (rw [f8, f7, f6, f5, f4, f3, f2, v1]) <;> decide
  have hTC8 : w8 dvTmpC = C.numW + iy.val * 2 ^ C.cf.G.L := by
    (rw [f8, f7, f6, f5, f4, v3]) <;> decide
  refine pp1_eb_end (pp1_emits_for0_c C.hw dvV dvVBnd dvHeap (2 ^ (C.m + 2))
    (packSt6EmitThinU C.m) (dvTmp1 :: pp1_dotClobs) (pp1_thinUCost C.m)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (pp1_st6_nso_thinU C.m) _ m8
    (by (rw [f8, f7, f6, f5, f4, f3, f2, f1, hp]) <;> decide) hp300 C.d4_w
    (fun uv huv wk mwk hkv hkp hkle hkf => ?_))
    (by decide) (by dsimp only [pp1_thinPrepCost]; exact le_of_eq (by ring)) rfl
  dsimp only [packSt6EmitThinU, mSeqList]
  apply pp1_eb_start
  refine pp1_eb_run C.hw mwk (by decide)
    (pp1_runs_dot C (by decide) (by decide) mwk (pp1_em_slot hkf hp300 (by decide) hTE8) hkv)
    fun a1 ma1 va1 fa1 => ?_
  refine pp1_eb_if C.hw (by decide) ma1 va1 ?_ ?_
  · intro hz a2 ma2 fa2
    rw [if_pos hz] at hkle
    have hpl : pp1_packLane C.m uv hv j1 g1 < 2 ^ C.cf.G.L :=
      (pp1_packLane_lt huv hhv hj1 hg1).trans_eq (congrArg (2 ^ ·) C.hL.symm)
    refine pp1_ea C.hw ma2 (by decide)
      (fun _ r => packPost1_a_xor_v C.hw dvTmp1 dvV dvTmpD r (by decide) (by decide) ma2
        (by (rw [fa2, fa1, hkv]) <;> decide)
        ((fa2 _ (by decide)).trans ((fa1 _ (by decide) (by decide)).trans
          (pp1_em_slot hkf hp300 (by decide) v8)))) fun a3 ma3 va3 fa3 => ?_
    have va3' : a3 dvTmp1 = pp1_packLane C.m uv hv j1 g1 := by
      rw [va3]; simp only [pp1_packLane, Nat.xor_assoc]
    refine pp1_ea C.hw ma3 (by decide)
      (fun _ r => packPost1_a_add_v C.hw dvTmp1 dvTmpC dvTmp1 r (by decide) (by decide) ma3
        ((fa3 _ (by decide) (by decide)).trans ((fa2 _ (by decide)).trans
          ((fa1 _ (by decide) (by decide)).trans (pp1_em_slot hkf hp300 (by decide) hTC8))))
        va3' (pp1_pos_lt C iy.isLt hpl)) fun a4 ma4 va4 fa4 => ?_
    exact pp1_eb_done (pp1_emits_1 C.hw (by decide) (by decide) ma4
      (by (rw [fa4, fa3, fa2, fa1, hkp]) <;> decide) va4
      (le_trans hp300 (Nat.le_add_right _ _)) (lt_of_le_of_lt hkle hp_hi))
      (by dsimp only [pp1_thinUCost]; exact le_of_eq (by ring))
  · intro _ a2 ma2 fa2
    exact pp1_eb_done (pp1_emits_nop ma2 (by (rw [fa2, fa1, hkp]) <;> decide))
      (by dsimp only [pp1_thinUCost]; omega)

private lemma pp1_emits_thinH {w R A u : ℕ} {Dc : ℕ → ℕ} (C : pp1_St6Ctx w)
    {wm : ℕ → ℕ} {p0 h : ℕ} (iw : Fin C.nX) (ij : Fin C.J) (ig : Fin C.G2) (hh : h < C.d)
    (hwm : ∀ a, wm a < 2 ^ w) (hS : pp1_St6State C wm)
    (hI : wm dvI = iw.val) (hJ : wm dvJ = ij.val) (hQ : wm dvQ = ig.val) (hE : wm dvE = h)
    (hp : wm dvHeap = p0) (hp300 : 300 ≤ p0)
    (hp_hi : p0 + (pp1_thinHList C iw ij ig h).length < 2 ^ w) :
    pp1_Emits w R A u Dc (packSt6EmitThinH C.m) dvHeap pp1_thinHClobs
      (pp1_thinHCost C.m w) wm p0 (pp1_thinHList C iw ij ig h) := by
  have hhd : h < C.cf.G.d := hh.trans_eq C.hd.symm
  let hs : Fin C.cf.G.d := ⟨h, hhd⟩
  let bh := C.cf.G.inBase (C.cf.eX iw) hs
  let iy : Fin C.nX := if C.ℓ then C.cf.eX.symm bh.1 else iw
  let hv : ℕ := if C.ℓ then bh.2.val else h
  let j1 : ℕ := if C.ℓ then
      (ij.val ^^^ vecToNat (C.P.displParts bh).2.2.1) ^^^ vecToNat (C.P.phi bh.1)
    else ij.val ^^^ vecToNat (C.P.phi (C.cf.eX iw))
  let g1 : ℕ := if C.ℓ then ig.val ^^^ vecToNat (C.P.displParts bh).2.2.2 else ig.val
  have hleq : pp1_thinHList C iw ij ig h = pp1_thinPrepList C iy hv j1 g1 := by
    dsimp only [pp1_thinHList, iy, hv, j1, g1, bh, hs]; rw [dif_pos hhd]; cases C.ℓ <;> rfl
  rw [hleq] at hp_hi ⊢
  have hhv : hv < C.d := by
    dsimp only [hv]; cases C.ℓ <;> [exact hh; exact bh.2.isLt.trans_eq C.hd]
  have hj1 : j1 < C.J := by
    dsimp only [j1]; cases C.ℓ
    · exact pp1_xor_lt_J ij.isLt (pp1_tag_vec_lt _)
    · exact pp1_xor_lt_J (pp1_xor_lt_J ij.isLt (pp1_tag_vec_lt _)) (pp1_tag_vec_lt _)
  have hg1 : g1 < C.G2 := by
    dsimp only [g1]; cases C.ℓ
    · exact ig.isLt
    · exact Nat.xor_lt_two_pow ig.isLt (vecToNat_lt (C.P.displParts bh).2.2.2)
  let clP : List ℕ := [dvAux0, dvAux1, dvAux2, dvAux3, dvTmp1, dvTmp2]
  have hPrep : pp1_Runs w R A u Dc
      (hIfZero (eV dvLayoutL)
        (mSeqList [hAssign dvAux0 (eV dvI), hAssign dvAux1 (eV dvE),
          hAssign dvTmp1 (eLoad (eAdd (eV dvPhiArrPtr) (eV dvI))),
          hAssign dvAux2 (eXor (eV dvJ) (eV dvTmp1)), hAssign dvAux3 (eV dvQ)])
        (mSeqList [packSt6SetEntry C.m dvTmp1 dvI dvE,
          hAssign dvAux0 (eLoad (eAdd (eV dvTmp1) (eC 3))),
          hAssign dvAux1 (eLoad (eAdd (eV dvTmp1) (eC 4))),
          hAssign dvTmp2 (eLoad (eAdd (eV dvTmp1) (eC 5))),
          packSt6ExtractTag C.m dvTmp1 dvTmp2,
          hAssign dvAux2 (eXor (eV dvJ) (eV dvTmp1)),
          hAssign dvTmp1 (eLoad (eAdd (eV dvPhiArrPtr) (eV dvAux0))),
          hAssign dvAux2 (eXor (eV dvAux2) (eV dvTmp1)),
          hAssign dvTmp1 (eShr (eV dvTmp2) (eC (lanePackBits C.m))),
          hAssign dvAux3 (eXor (eV dvQ) (eV dvTmp1))]))
      clP (66 * w + 1850) wm
      (fun w' => w' dvAux0 = iy.val ∧ w' dvAux1 = hv ∧ w' dvAux2 = j1 ∧ w' dvAux3 = g1) := by
    dsimp only [mSeqList]
    apply pp1_rb_start
    refine pp1_rb_if C.hw (by decide) hwm hS.inp.lay ?_ ?_
    · intro hℓ0 w0 m0 f0
      have hℓ : C.ℓ = false := by cases hc : C.ℓ <;> simp [hc] at hℓ0 ⊢
      have hS0 := hS.fr_all f0
      refine pp1_ra C.hw m0 (by decide)
        (fun _ r => packPost1_a_v C.hw dvAux0 dvI r (by decide) m0 ((f0 _ (by decide)).trans hI))
        fun w1 m1 v1 f1 => ?_
      refine pp1_ra C.hw m1 (by decide)
        (fun _ r => packPost1_a_v C.hw dvAux1 dvE r (by decide) m1
          (by (rw [f1, f0, hE]) <;> decide)) fun w2 m2 v2 f2 => ?_
      have hS2 := (hS0.fr1 (by decide) f1).fr1 (by decide) f2
      refine pp1_ra C.hw m2 (by decide)
        (fun _ r => packPost1_a_load_add_v C.hw dvTmp1 dvPhiArrPtr dvI r (by decide) (by decide)
          m2 hS2.inp.pp (by (rw [f2, f1, f0, hI]) <;> decide) (packPost1_ge32 C.h300_p)
          (C.phi_lt iw.isLt) (hS2.inp.phi_val iw)) fun w3 m3 v3 f3 => ?_
      refine pp1_ra C.hw m3 (by decide)
        (fun _ r => packPost1_a_xor_v C.hw dvAux2 dvJ dvTmp1 r (by decide) (by decide) m3
          (by (rw [f3, f2, f1, f0, hJ]) <;> decide) v3) fun w4 m4 v4 f4 => ?_
      refine pp1_rl (by decide)
        (fun _ r => packPost1_a_v C.hw dvAux3 dvQ r (by decide) m4
          (by (rw [f4, f3, f2, f1, f0, hQ]) <;> decide)) (by omega) fun _ v5 f5 => ?_
      simp only [iy, hv, j1, g1, hℓ, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by (rw [f5, f4, f3, f2, v1]) <;> decide,
        by (rw [f5, f4, f3, v2]) <;> decide, by (rw [f5, v4]) <;> decide, v5⟩
    · intro hℓ1 w0 m0 f0
      have hℓ : C.ℓ = true := by cases hc : C.ℓ <;> simp [hc] at hℓ1 ⊢
      have hS0 := hS.fr_all f0
      have heb := C.entry_bounds iw.isLt hh
      have hhp := C.hp0_w
      refine pp1_rb_seq C.hw m0 (by decide)
        (pp1_runs_setEntry C (by decide) (by decide) (by decide) (by decide) (by decide) m0
          hS0.inp.gp ((f0 _ (by decide)).trans hI) ((f0 _ (by decide)).trans hE) iw.isLt hh)
        fun w1 m1 v1 f1 => ?_
      have hS1 := hS0.fr_cl (by decide) f1
      refine pp1_ra C.hw m1 (by decide)
        (fun _ r => packPost1_a_load_add_c C.hw dvAux0 dvTmp1 3 r (by decide) m1 v1
          (packPost1_ge32 heb.1) (by omega) (hS1.inp.gt_d iw hs).2.2.1) fun w2 m2 v2 f2 => ?_
      have hS2 := hS1.fr1 (by decide) f2
      refine pp1_ra C.hw m2 (by decide)
        (fun _ r => packPost1_a_load_add_c C.hw dvAux1 dvTmp1 4 r (by decide) m2
          (by (rw [f2, v1]) <;> decide) (packPost1_ge32 heb.1) (by omega)
          (hS2.inp.gt_d iw hs).2.2.2.1) fun w3 m3 v3 f3 => ?_
      have hS3 := hS2.fr1 (by decide) f3
      refine pp1_ra C.hw m3 (by decide)
        (fun _ r => packPost1_a_load_add_c C.hw dvTmp2 dvTmp1 5 r (by decide) m3
          (by (rw [f3, f2, v1]) <;> decide) (packPost1_ge32 heb.1) (by omega)
          (hS3.inp.gt_d iw hs).2.2.2.2) fun w4 m4 v4 f4 => ?_
      refine pp1_rb_seq C.hw m4 (by decide)
        (pp1_runs_extTag C (by decide) (by decide) m4 v4) fun w5 m5 v5 f5 => ?_
      have v5' : w5 dvTmp1 = vecToNat (C.P.displParts bh).2.2.1 :=
        v5.trans (pp1_laneEquiv_j C.P _).symm
      refine pp1_ra C.hw m5 (by decide)
        (fun _ r => packPost1_a_xor_v C.hw dvAux2 dvJ dvTmp1 r (by decide) (by decide) m5
          (by (rw [f5, f4, f3, f2, f1, f0, hJ]) <;> decide) v5') fun w6 m6 v6 f6 => ?_
      have hS6 := ((hS3.fr1 (by decide) f4).fr_cl (by decide) f5).fr1 (by decide) f6
      have hphiB : w6 (C.phiP + (C.cf.eX.symm bh.1).val) = vecToNat (C.P.phi bh.1) := by
        have hp' := hS6.inp.phi_val (C.cf.eX.symm bh.1); rwa [Equiv.apply_symm_apply] at hp'
      refine pp1_ra C.hw m6 (by decide)
        (fun _ r => packPost1_a_load_add_v C.hw dvTmp1 dvPhiArrPtr dvAux0 r (by decide) (by decide)
          m6 hS6.inp.pp (by (rw [f6, f5, f4, f3, v2]) <;> decide) (packPost1_ge32 C.h300_p)
          (C.phi_lt (C.cf.eX.symm bh.1).isLt) hphiB) fun w7 m7 v7 f7 => ?_
      refine pp1_ra C.hw m7 (by decide)
        (fun _ r => packPost1_a_xor_v C.hw dvAux2 dvAux2 dvTmp1 r (by decide) (by decide) m7
          (by (rw [f7, v6]) <;> decide) v7) fun w8 m8 v8 f8 => ?_
      refine pp1_ra C.hw m8 (by decide)
        (fun _ r => packPost1_a_shr_c C.hw dvTmp1 dvTmp2 (lanePackBits C.m) r (by decide) m8
          (by (rw [f8, f7, f6, f5, v4]) <;> decide) C.bits_w.2.1) fun w9 m9 v9 f9 => ?_
      have v9' : w9 dvTmp1 = vecToNat (C.P.displParts bh).2.2.2 :=
        v9.trans (pp1_laneEquiv_g C.P _).symm
      refine pp1_rl (by decide)
        (fun _ r => packPost1_a_xor_v C.hw dvAux3 dvQ dvTmp1 r (by decide) (by decide) m9
          (by (rw [f9, f8, f7, f6, f5, f4, f3, f2, f1, f0, hQ]) <;> decide) v9')
        (le_of_eq (by ring)) fun _ v10 f10 => ?_
      simp only [iy, hv, j1, g1, hℓ, ↓reduceIte]
      exact ⟨by (rw [f10, f9, f8, f7, f6, f5, f4, f3, v2]) <;> decide,
        by (rw [f10, f9, f8, f7, f6, f5, f4, v3]) <;> decide,
        by (rw [f10, f9, v8]) <;> decide, v10⟩
  dsimp only [packSt6EmitThinH, mSeqList]
  apply pp1_eb_start
  refine pp1_eb_run C.hw hwm (by decide) hPrep fun w1 m1 ⟨a0, a1, a2, a3⟩ f1 => ?_
  exact pp1_eb_end (pp1_emits_thinPrep C iy hhv hj1 hg1 m1 (hS.fr_cl (by decide) f1)
    a0 a1 a2 a3 (by (rw [f1, hp]) <;> decide) hp300 hp_hi)
    (by decide) (by dsimp only [pp1_thinHCost]; exact le_of_eq (by ring)) rfl

private lemma pp1_emits_thin {w R A u : ℕ} {Dc : ℕ → ℕ} (C : pp1_St6Ctx w)
    {wm : ℕ → ℕ} {p0 : ℕ} (iw : Fin C.nX) (ij : Fin C.J) (ig : Fin C.G2)
    (hwm : ∀ a, wm a < 2 ^ w) (hS : pp1_St6State C wm)
    (hI : wm dvI = iw.val) (hJ : wm dvJ = ij.val) (hQ : wm dvQ = ig.val)
    (hp : wm dvHeap = p0) (hp_lo : C.hp0 ≤ p0)
    (hp_hi : p0 + (pp1_thinList C iw ij ig).length < 2 ^ w) :
    pp1_Emits w R A u Dc (packSt6EmitThin C.m) dvHeap (dvE :: dvEBnd :: pp1_thinHClobs)
      (pp1_thinCost C.m w) wm p0 (pp1_thinList C iw ij ig) := by
  have hp300 : 300 ≤ p0 := le_trans C.h300_hp hp_lo
  exact pp1_emits_for0_c C.hw dvE dvEBnd dvHeap C.d (packSt6EmitThinH C.m)
    pp1_thinHClobs (pp1_thinHCost C.m w) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (pp1_st6_nso_thinH C.m) (pp1_thinHList C iw ij ig) hwm hp hp300 C.d_w
    (fun k hk wk mwk hkv hkp hkle hkf =>
      pp1_emits_thinH C iw ij ig hk mwk (hS.fr_em hp_lo (by decide) (by decide) hkf)
        (pp1_em_slot hkf hp300 (by decide) hI) (pp1_em_slot hkf hp300 (by decide) hJ)
        (pp1_em_slot hkf hp300 (by decide) hQ) hkv hkp
        (le_trans hp300 (Nat.le_add_right _ _)) (lt_of_le_of_lt hkle hp_hi))

private lemma pp1_emits_roleT {w R A u : ℕ} {Dc : ℕ → ℕ} (C : pp1_St6Ctx w)
    {wm : ℕ → ℕ} {rkS rkP p0 : ℕ} (s : Fin 6) (kb : Fin 2)
    (iw : Fin C.nX) (ij : Fin C.J) (ig : Fin C.G2) (t : Fin C.dQ)
    (hrkS : 32 ≤ rkS ∧ rkS < 300 ∧ rkS ≠ dvTmp1)
    (hrk_lo : C.rk4P ≤ rkP) (hrk_hi : rkP + 3 * C.dQ ≤ C.ch0P)
    (hwm : ∀ a, wm a < 2 ^ w) (hS : pp1_St6State C wm)
    (hRK : pp1_RKOK C s (C.cf.eX iw, canonTagEquiv C.m ij) rkP wm)
    (hrkv : wm rkS = rkP) (hE : wm dvE = t.val) (hQ : wm dvQ = ig.val)
    (hp : wm dvHeap = p0) (hp300 : 300 ≤ p0) (hp_hi : p0 + 1 < 2 ^ w) :
    let v : C.P.NewBase := (C.cf.eX iw, canonTagEquiv C.m ij)
    let k := ((canonRoleKeys C.P C.ℓ s v)[t.val]'(t.isLt.trans_eq (pp1_rk_len C s v).symm)).1
    pp1_Emits w R A u Dc (packSt6EmitRoleT C.m rkS kb.val) dvHeap
      [dvTmp1, dvTmp2, dvTmp3, dvTmp4] (132 * w + 1820) wm p0
      [pp1_v1Idx C (.inr (.inr (C.P.pieceOf k
        (natToVec C.P.L' ig.val - canonRoleOff C.P C.ℓ k s), kb)))] := by
  intro v k
  have hch := C.chain
  have h3h : 3 < 2 ^ (w - 1) := lt_of_lt_of_le (by decide) (packPost1_256_half C.hw)
  have ht := t.isLt
  have hkb := kb.isLt
  have hrow300 : 300 ≤ rkP + 3 * t.val := by omega
  obtain ⟨rk0, rk1, rk2⟩ := hRK t
  let bIdx := ((C.cf.eX.symm k.1).val * C.d + k.2.1.val) * C.J +
    ((canonTagEquiv C.m).symm k.2.2.1).val
  let rv := ig.val ^^^ vecToNat (canonRoleOff C.P C.ℓ k s)
  change wm (rkP + 3 * t.val) = bIdx at rk0
  change wm (rkP + 3 * t.val + 1) = k.2.2.2.val at rk1
  change wm (rkP + 3 * t.val + 2) = vecToNat (canonRoleOff C.P C.ℓ k s) at rk2
  have hb_lt : bIdx < C.nX * C.d * C.J :=
    packPost1_mul_add_lt (packPost1_mul_add_lt (C.cf.eX.symm k.1).isLt
      (k.2.1.isLt.trans_eq C.hd)) ((canonTagEquiv C.m).symm k.2.2.1).isLt
  have hrv_lt : rv < C.G2 := Nat.xor_lt_two_pow ig.isLt (vecToNat_lt _)
  have hbg_lt : bIdx * C.G2 + rv < C.nX * C.d * C.J * C.G2 := packPost1_mul_add_lt hb_lt hrv_lt
  have hq_lt : k.2.2.2.val < C.Q := k.2.2.2.isLt
  have hpc_lt : (bIdx * C.G2 + rv) * C.Q + k.2.2.2.val < C.numG := by
    have h := packPost1_mul_add_lt hbg_lt hq_lt
    refine h.trans_eq ?_
    dsimp only [pp1_St6Ctx.numG, pp1_St6Ctx.numW, pp1_St6Ctx.dQ]; ring
  have hbg_le : bIdx * C.G2 + rv ≤ (bIdx * C.G2 + rv) * C.Q :=
    Nat.le_mul_of_pos_right _ C.Q_pos
  have hv1_le : C.off2 + C.numG * 2 ≤ C.chHdrP := by
    dsimp only [pp1_St6Ctx.chHdrP, pp1_St6Ctx.numV1, pp1_St6Ctx.off2]; omega
  have h3t_w : t.val * 3 < 2 ^ w := by omega
  have hrow_w : rkP + 3 * t.val < 2 ^ w := by omega
  have hrow1_300 : 300 ≤ rkP + 3 * t.val + 1 := by omega
  have hrow1_w : rkP + 3 * t.val + 1 < 2 ^ w := by omega
  have hrow2_300 : 300 ≤ rkP + 3 * t.val + 2 := by omega
  have hrow2_w : rkP + 3 * t.val + 2 < 2 ^ w := by omega
  have hbG_w : bIdx * C.G2 < 2 ^ w := by omega
  have hbg_w : bIdx * C.G2 + rv < 2 ^ w := by omega
  have hbgQ_w : (bIdx * C.G2 + rv) * C.Q < 2 ^ w := by omega
  have hpc_w : (bIdx * C.G2 + rv) * C.Q + k.2.2.2.val < 2 ^ w := by omega
  have hpc2_w : ((bIdx * C.G2 + rv) * C.Q + k.2.2.2.val) +
      ((bIdx * C.G2 + rv) * C.Q + k.2.2.2.val) < 2 ^ w := by omega
  have hpc2k_w : ((bIdx * C.G2 + rv) * C.Q + k.2.2.2.val) +
      ((bIdx * C.G2 + rv) * C.Q + k.2.2.2.val) + kb.val < 2 ^ w := by omega
  have hfin_w : C.off2 + (((bIdx * C.G2 + rv) * C.Q + k.2.2.2.val) +
      ((bIdx * C.G2 + rv) * C.Q + k.2.2.2.val) + kb.val) < 2 ^ w := by omega
  dsimp only [packSt6EmitRoleT, mSeqList]
  apply pp1_eb_start
  refine pp1_ea C.hw hwm (by decide)
    (fun _ r => packPost1_a_mul_c C.hw dvTmp1 dvE 3 r (by decide) hwm hE h3h h3t_w)
    fun w1 m1 v1 f1 => ?_
  rw [Nat.mul_comm _ 3] at v1
  refine pp1_ea C.hw m1 (by decide)
    (fun _ r => packPost1_a_add_v C.hw dvTmp1 rkS dvTmp1 r ⟨hrkS.1, hrkS.2.1⟩ (by decide) m1
      ((f1 _ hrkS.1 hrkS.2.2).trans hrkv) v1 hrow_w) fun w2 m2 v2 f2 => ?_
  have hfr2 : ∀ a, 300 ≤ a → w2 a = wm a := fun a ha =>
    (pp1_fr1_hp f2 (by decide) ha).trans (pp1_fr1_hp f1 (by decide) ha)
  refine pp1_ea C.hw m2 (by decide)
    (fun _ r => packPost1_a_load_v C.hw dvTmp2 dvTmp1 r (by decide) m2 v2
      (packPost1_ge32 hrow300) ((hfr2 _ hrow300).trans rk0)) fun w3 m3 v3 f3 => ?_
  refine pp1_ea C.hw m3 (by decide)
    (fun _ r => packPost1_a_load_add_c C.hw dvTmp3 dvTmp1 1 r (by decide) m3
      (by (rw [f3, v2]) <;> decide) (packPost1_ge32 hrow300) hrow1_w
      ((pp1_fr1_hp f3 (by decide) hrow1_300).trans ((hfr2 _ hrow1_300).trans rk1)))
    fun w4 m4 v4 f4 => ?_
  refine pp1_ea C.hw m4 (by decide)
    (fun _ r => packPost1_a_load_add_c C.hw dvTmp4 dvTmp1 2 r (by decide) m4
      (by (rw [f4, f3, v2]) <;> decide) (packPost1_ge32 hrow300) hrow2_w
      ((pp1_fr1_hp f4 (by decide) hrow2_300).trans
        ((pp1_fr1_hp f3 (by decide) hrow2_300).trans ((hfr2 _ hrow2_300).trans rk2))))
    fun w5 m5 v5 f5 => ?_
  refine pp1_ea C.hw m5 (by decide)
    (fun _ r => packPost1_a_xor_v C.hw dvTmp4 dvQ dvTmp4 r (by decide) (by decide) m5
      (by (rw [f5, f4, f3, f2, f1, hQ]) <;> decide) v5) fun w6 m6 v6 f6 => ?_
  change w6 dvTmp4 = rv at v6
  refine pp1_ea C.hw m6 (by decide)
    (fun _ r => packPost1_a_shl_v C.hw dvTmp2 dvTmp2 dvChildV r (by decide) (by decide) m6
      (by (rw [f6, f5, f4, v3]) <;> decide)
      (by (rw [f6, f5, f4, f3, f2, f1, hS.cv]) <;> decide) C.bits_w.1 hbG_w)
    fun w7 m7 v7 f7 => ?_
  change w7 dvTmp2 = bIdx * C.G2 at v7
  refine pp1_ea C.hw m7 (by decide)
    (fun _ r => packPost1_a_add_v C.hw dvTmp2 dvTmp2 dvTmp4 r (by decide) (by decide) m7 v7
      (by (rw [f7, v6]) <;> decide) hbg_w) fun w8 m8 v8 f8 => ?_
  refine pp1_ea C.hw m8 (by decide)
    (fun _ r => packPost1_a_mul_c C.hw dvTmp2 dvTmp2 C.Q r (by decide) m8 v8 C.Q_half hbgQ_w)
    fun w9 m9 v9 f9 => ?_
  refine pp1_ea C.hw m9 (by decide)
    (fun _ r => packPost1_a_add_v C.hw dvTmp2 dvTmp2 dvTmp3 r (by decide) (by decide) m9 v9
      (by (rw [f9, f8, f7, f6, f5, v4]) <;> decide) hpc_w) fun w10 m10 v10 f10 => ?_
  refine pp1_ea C.hw m10 (by decide)
    (fun _ r => packPost1_a_add_v C.hw dvTmp2 dvTmp2 dvTmp2 r (by decide) (by decide) m10
      v10 v10 hpc2_w) fun w11 m11 v11 f11 => ?_
  refine pp1_ea C.hw m11 (by decide)
    (fun _ r => packPost1_a_add_c C.hw dvTmp2 dvTmp2 kb.val r (by decide) m11 v11 hpc2k_w)
    fun w12 m12 v12 f12 => ?_
  refine pp1_ea C.hw m12 (by decide)
    (fun _ r => packPost1_a_add_v C.hw dvTmp2 dvOpsDst dvTmp2 r (by decide) (by decide) m12
      (by (rw [f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, hS.od]) <;> decide)
      v12 hfin_w) fun w13 m13 v13 f13 => ?_
  have v13' : w13 dvTmp2 = pp1_v1Idx C (.inr (.inr (C.P.pieceOf k
      (natToVec C.P.L' ig.val - canonRoleOff C.P C.ℓ k s), kb))) := by
    have hrv : vecToNat (natToVec C.P.L' ig.val - canonRoleOff C.P C.ℓ k s) = rv := by
      rw [pp1_vecToNat_sub, vecToNat_natToVec_of_lt (show ig.val < 2 ^ C.P.L' from ig.isLt)]
    rw [v13, pp1_v1Idx_inr_inr, hrv]
    dsimp only [bIdx]
    rw [← Nat.mul_two]
  exact pp1_eb_done (pp1_emits_1 C.hw (by decide) (by decide) m13
    (by (rw [f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, hp]) <;> decide)
    v13' hp300 hp_hi) (le_of_eq (by ring))

private lemma pp1_emits_role {w R A u : ℕ} {Dc : ℕ → ℕ} (C : pp1_St6Ctx w)
    {wm : ℕ → ℕ} {rkS rkP p0 : ℕ} (s : Fin 6) (kb : Fin 2)
    (iw : Fin C.nX) (ij : Fin C.J) (ig : Fin C.G2)
    (hrkS : 32 ≤ rkS ∧ rkS < 300 ∧ rkS ≠ dvHeap ∧ rkS ∉ pp1_emitRoleClobs)
    (hrk_lo : C.rk4P ≤ rkP) (hrk_hi : rkP + 3 * C.dQ ≤ C.ch0P)
    (hwm : ∀ a, wm a < 2 ^ w) (hS : pp1_St6State C wm)
    (hRK : pp1_RKOK C s (C.cf.eX iw, canonTagEquiv C.m ij) rkP wm)
    (hrkv : wm rkS = rkP) (hQ : wm dvQ = ig.val)
    (hp : wm dvHeap = p0) (hp_lo : C.ch0P ≤ p0)
    (hp_hi : p0 + (pp1_roleSegList C s kb iw ij ig).length < 2 ^ w) :
    pp1_Emits w R A u Dc (packSt6EmitRole C.m rkS kb.val) dvHeap pp1_emitRoleClobs
      (pp1_emitRoleCost C.m w) wm p0 (pp1_roleSegList C s kb iw ij ig) := by
  have hch := C.chain
  have hp300 : 300 ≤ p0 := by omega
  have hrk_ne : rkS ≠ dvTmp1 := packPost1_ne_of_not_mem (by decide) hrkS.2.2.2
  refine pp1_emits_le (pp1_emits_for0_v C.hw dvE dvEBnd dvHeap dvOpPtr
    (packSt6EmitRoleT C.m rkS kb.val) [dvTmp1, dvTmp2, dvTmp3, dvTmp4] (132 * w + 1820)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pp1_st6_nso_roleT C.m rkS kb.val) _ hwm hS.dq hp hp300
    (fun k hk wk mwk hkv hkp hkle hkf => by
      rw [dif_pos hk] at hkle ⊢
      exact pp1_emits_roleT C s kb iw ij ig ⟨k, hk⟩ ⟨hrkS.1, hrkS.2.1, hrk_ne⟩
        hrk_lo hrk_hi mwk (hS.fr_em (by omega) (by decide) (by decide) hkf)
        (hRK.frame fun a ha1 ha2 => pp1_em_hp hkf (by decide) (by decide)
          (by omega) (Or.inl (by omega)))
        (pp1_em_slot hkf hp300 hrkS hrkv) hkv (pp1_em_slot hkf hp300 (by decide) hQ)
        hkp (by omega) (lt_of_le_of_lt hkle hp_hi)))
    (by dsimp only [pp1_emitRoleCost, pp1_St6Ctx.dQ]; exact le_of_eq (by ring))

private lemma pp1_emits_ch {w R A u : ℕ} {Dc : ℕ → ℕ} (C : pp1_St6Ctx w)
    (S : LaneState C.cf.G) {wm : ℕ → ℕ} {p0 : ℕ}
    (iw : Fin C.nX) (ij : Fin C.J) (ig : Fin C.G2)
    (hwm : ∀ a, wm a < 2 ^ w) (hS : pp1_St6State C wm)
    (hRK4 : pp1_RKOK C 4 (C.cf.eX iw, canonTagEquiv C.m ij) C.rk4P wm)
    (hRK5 : pp1_RKOK C 5 (C.cf.eX iw, canonTagEquiv C.m ij) C.rk5P wm)
    (hI : wm dvI = iw.val) (hJ : wm dvJ = ij.val) (hQ : wm dvQ = ig.val)
    (hNP : wm dvNewOpPtr = (iw.val * C.J + ij.val) * C.G2 + ig.val)
    (hp : wm dvHeap = p0) (hp_lo : C.ch0P ≤ p0)
    (hp_hi : p0 + (pp1_chList C S iw ij ig).length < 2 ^ w) :
    pp1_Emits w R A u Dc (packSt6EmitCh C.m) dvHeap pp1_emitChClobs
      (pp1_emitChCost C.m w) wm p0 (pp1_chList C S iw ij ig) := by
  have hch := C.chain
  have hr4e : C.rk4P + 3 * C.dQ = C.rk5P := rfl
  have hr5e : C.rk5P + 3 * C.dQ = C.ch0P := rfl
  rw [pp1_chList_eq] at hp_hi ⊢
  simp only [List.length_append, List.length_singleton] at hp_hi
  dsimp only [packSt6EmitCh, mSeqList]
  apply pp1_eb_start
  refine pp1_eb_seq C.hw (by decide) (by decide) (cl1 := []) (by decide) (by omega) hwm
    (pp1_emits_1 C.hw (by decide) (by decide) hwm hp hNP (by omega) (by omega))
    fun w1 m1 hc1 f1 => ?_
  have hS1 := hS.fr_em (by omega) (by decide) (by decide) f1
  have hI1 := pp1_em_slot f1 (by omega) (by decide) hI
  have hJ1 := pp1_em_slot f1 (by omega) (by decide) hJ
  have hQ1 := pp1_em_slot f1 (by omega) (by decide) hQ
  have hfr1 : ∀ a, C.rk4P ≤ a → a < C.ch0P → w1 a = wm a := fun a h1 h2 =>
    pp1_em_hp f1 (by decide) (by decide) (by omega) (Or.inl (by omega))
  refine pp1_eb_seq C.hw (by decide) (by decide) (by decide) (by omega) m1
    (pp1_emits_thick C iw ij ig m1 hS1 hI1 hJ1 hQ1 hc1 (by omega)
      (by simp only [List.length_singleton]; omega)) fun w2 m2 hc2 f2 => ?_
  have hS2 := hS1.fr_em (by omega) (by decide) (by decide) f2
  have hI2 := pp1_em_slot f2 (by omega) (by decide) hI1
  have hJ2 := pp1_em_slot f2 (by omega) (by decide) hJ1
  have hQ2 := pp1_em_slot f2 (by omega) (by decide) hQ1
  have hfr2 : ∀ a, C.rk4P ≤ a → a < C.ch0P → w2 a = wm a := fun a h1 h2 =>
    (pp1_em_hp f2 (by decide) (by decide) (by omega) (Or.inl (by omega))).trans (hfr1 a h1 h2)
  refine pp1_eb_seq C.hw (by decide) (by decide) (by decide) (by omega) m2
    (pp1_emits_thin C iw ij ig m2 hS2 hI2 hJ2 hQ2 hc2 (by omega)
      (by simp only [List.length_singleton]; omega)) fun w3 m3 hc3 f3 => ?_
  have hS3 := hS2.fr_em (by omega) (by decide) (by decide) f3
  have hQ3 := pp1_em_slot f3 (by omega) (by decide) hQ2
  have hfr3 : ∀ a, C.rk4P ≤ a → a < C.ch0P → w3 a = wm a := fun a h1 h2 =>
    (pp1_em_hp f3 (by decide) (by decide) (by omega) (Or.inl (by omega))).trans (hfr2 a h1 h2)
  refine pp1_eb_seq C.hw (by decide) (by decide) (by decide) (by omega) m3
    (pp1_emits_role C 4 0 iw ij ig (by decide) le_rfl (by omega) m3 hS3
      (hRK4.frame fun a h1 h2 => hfr3 a h1 (by omega)) hS3.rk4p hQ3 hc3 (by omega)
      (by simp only [List.length_singleton]; omega)) fun w4 m4 hc4 f4 => ?_
  have hS4 := hS3.fr_em (by omega) (by decide) (by decide) f4
  have hQ4 := pp1_em_slot f4 (by omega) (by decide) hQ3
  exact pp1_eb_end (pp1_emits_role C 5 1 iw ij ig (by decide) (by omega) (by omega) m4 hS4
    (hRK5.frame fun a h1 h2 =>
      (pp1_em_hp f4 (by decide) (by decide) (by omega) (Or.inl (by omega))).trans
        (hfr3 a (by omega) (by omega)))
    hS4.rk5p hQ4 hc4 (by omega) (by simp only [List.length_singleton]; omega))
    (by decide) (by dsimp only [pp1_emitChCost]; exact le_of_eq (by ring)) rfl

/-! #### §8b: `GBody`, `JBody`, `WBody`, `FillPi`, Cost Bound, and Top-Level Soundness -/

private def pp1_ChHdrOK {w : ℕ} (C : pp1_St6Ctx w) (S : LaneState C.cf.G)
    (done hp : ℕ) (wm : ℕ → ℕ) : Prop :=
  ∀ (wIdx : Fin C.numW), wIdx.val < done →
    let ch := canonPack6Children C.P S C.ℓ (packNewPosEquiv C.P C.cf.eX wIdx)
    let chP := wm (C.chHdrP + 2 * wIdx.val)
    wm (C.chHdrP + 2 * wIdx.val + 1) = ch.length ∧
    C.ch0P ≤ chP ∧ chP + ch.length ≤ hp ∧
    ∀ i : Fin ch.length, wm (chP + i.val) = pp1_v1Idx C (ch[i.val]'i.isLt).1

private lemma pp1_ChHdrOK.frame {w : ℕ} {C : pp1_St6Ctx w} {S : LaneState C.cf.G}
    {done hp hp' : ℕ} {wm wm' : ℕ → ℕ} (h : pp1_ChHdrOK C S done hp wm) (hhp : hp ≤ hp')
    (hhdr : ∀ x, C.chHdrP ≤ x → x < C.chHdrP + 2 * done → wm' x = wm x)
    (hdat : ∀ x, C.ch0P ≤ x → x < hp → wm' x = wm x) :
    pp1_ChHdrOK C S done hp' wm' := fun wIdx hw => by
  obtain ⟨hl, hlo, hhi, hel⟩ := h wIdx hw
  have hp_eq : wm' (C.chHdrP + 2 * wIdx.val) = wm (C.chHdrP + 2 * wIdx.val) :=
    hhdr _ (by omega) (by omega)
  refine ⟨(hhdr _ (by omega) (by omega)).trans hl, ?_, ?_, fun i => ?_⟩
  · rw [hp_eq]; exact hlo
  · rw [hp_eq]; exact le_trans hhi hhp
  · exact (congrArg (fun p => wm' (p + i.val)) hp_eq).trans
      ((hdat _ (by omega) (by have := i.isLt; omega)).trans (hel i))

/-- Three-region heap frame for the nested `W`/`J`/`G` loops: only `cl`, header slice
`[chHdrP + 2*d0, chHdrP + 2*d1)`, scratch `[scrLo, ch0P)`, and fresh heap `[hp0, hp1)` change. -/
private def pp1_LoopFr {w : ℕ} (C : pp1_St6Ctx w) (cl : List ℕ)
    (d0 d1 scrLo hp0 hp1 : ℕ) (w0 w1 : ℕ → ℕ) : Prop :=
  ∀ x, 32 ≤ x → x ∉ cl →
    ¬ (C.chHdrP + 2 * d0 ≤ x ∧ x < C.chHdrP + 2 * d1) →
    ¬ (scrLo ≤ x ∧ x < C.ch0P) →
    ¬ (hp0 ≤ x ∧ x < hp1) →
    w1 x = w0 x

private lemma pp1_LoopFr.refl {w : ℕ} (C : pp1_St6Ctx w) (cl : List ℕ) (d0 scrLo hp0 : ℕ)
    (wm : ℕ → ℕ) : pp1_LoopFr C cl d0 d0 scrLo hp0 hp0 wm wm :=
  fun _ _ _ _ _ _ => rfl

private lemma pp1_LoopFr.trans {w : ℕ} {C : pp1_St6Ctx w} {cl1 cl2 cl : List ℕ}
    {d0 d1 d2 s1 s2 s p0 p1 p2 : ℕ} {w0 w1 w2 : ℕ → ℕ}
    (h1 : pp1_LoopFr C cl1 d0 d1 s1 p0 p1 w0 w1)
    (h2 : pp1_LoopFr C cl2 d1 d2 s2 p1 p2 w1 w2)
    (hc1 : ∀ x ∈ cl1, x ∈ cl) (hc2 : ∀ x ∈ cl2, x ∈ cl)
    (hd01 : d0 ≤ d1) (hd12 : d1 ≤ d2) (hs1 : s ≤ s1) (hs2 : s ≤ s2)
    (hp01 : p0 ≤ p1) (hp12 : p1 ≤ p2) :
    pp1_LoopFr C cl d0 d2 s p0 p2 w0 w2 := fun x hx hn nh ns np =>
  (h2 x hx (fun m => hn (hc2 x m)) (by omega) (by omega) (by omega)).trans
    (h1 x hx (fun m => hn (hc1 x m)) (by omega) (by omega) (by omega))

private lemma pp1_LoopFr.fr_ib {w : ℕ} {C : pp1_St6Ctx w} {cl : List ℕ}
    {idx bnd d0 d1 s p0 p1 : ℕ} {w0 wa wb : ℕ → ℕ}
    (h : pp1_LoopFr C cl d0 d1 s p0 p1 w0 wa)
    (hi : idx ∈ cl) (hb : bnd ∈ cl)
    (hf : ∀ a, 32 ≤ a → a ≠ idx → a ≠ bnd → wa a = wb a) :
    pp1_LoopFr C cl d0 d1 s p0 p1 w0 wb := fun x hx hn nh ns np =>
  (hf x hx (packPost1_ne_of_not_mem hi hn) (packPost1_ne_of_not_mem hb hn)).symm.trans
    (h x hx hn nh ns np)

private lemma pp1_LoopFr.of_scr {w : ℕ} (C : pp1_St6Ctx w) {cl : List ℕ}
    {d0 s lo hi p0 : ℕ} {w0 w1 : ℕ → ℕ} (hlo : s ≤ lo) (hhi : hi ≤ C.ch0P)
    (hf : ∀ x, 32 ≤ x → x ∉ cl → (x < lo ∨ hi ≤ x) → w1 x = w0 x) :
    pp1_LoopFr C cl d0 d0 s p0 p0 w0 w1 := fun x hx hn _ ns _ =>
  hf x hx hn (by omega)

private lemma pp1_LoopFr.slot {w : ℕ} {C : pp1_St6Ctx w} {cl : List ℕ}
    {d0 d1 s p0 p1 r v : ℕ} {w0 w1 : ℕ → ℕ}
    (h : pp1_LoopFr C cl d0 d1 s p0 p1 w0 w1)
    (hs : C.rawP ≤ s) (hp : C.ch0P ≤ p0)
    (hr : 32 ≤ r ∧ r < 300 ∧ r ∉ cl) (hv : w0 r = v) : w1 r = v := by
  have hch := C.chain
  exact (h r hr.1 hr.2.2 (by omega) (by omega) (by omega)).trans hv

private lemma pp1_LoopFr.hp_eq {w : ℕ} {C : pp1_St6Ctx w} {cl : List ℕ}
    {d0 d1 s p0 p1 : ℕ} {w0 w1 : ℕ → ℕ}
    (h : pp1_LoopFr C cl d0 d1 s p0 p1 w0 w1) (hcl : ∀ x ∈ cl, x < 300)
    {x : ℕ} (hx : 300 ≤ x)
    (nh : ¬ (C.chHdrP + 2 * d0 ≤ x ∧ x < C.chHdrP + 2 * d1))
    (ns : ¬ (s ≤ x ∧ x < C.ch0P)) (np : ¬ (p0 ≤ x ∧ x < p1)) : w1 x = w0 x :=
  h x (packPost1_ge32 hx) (packPost1_not_mem_300 hcl hx) nh ns np

private lemma pp1_LoopFr.state {w : ℕ} {C : pp1_St6Ctx w} {cl : List ℕ}
    {d0 d1 s p0 p1 : ℕ} {w0 w1 : ℕ → ℕ}
    (h : pp1_LoopFr C cl d0 d1 s p0 p1 w0 w1) (hS : pp1_St6State C w0)
    (hs : C.rawP ≤ s) (hp : C.ch0P ≤ p0)
    (hcl : ∀ x ∈ cl, x < 300 ∧ x ∉ pp1_st6GlobSlots) : pp1_St6State C w1 := by
  have hch := C.chain
  exact hS.frame
    (fun x hx =>
      have hb := (by decide : ∀ y ∈ pp1_st6GlobSlots, 32 ≤ y ∧ y < 300) x hx
      h x hb.1 (fun m => (hcl x m).2 hx) (by omega) (by omega) (by omega))
    (fun x h1 h2 => h.hp_eq (fun y hy => (hcl y hy).1) h1 (by omega) (by omega) (by omega))

private lemma pp1_LoopFr.rTbl {w : ℕ} {C : pp1_St6Ctx w} {cl : List ℕ}
    {d0 d1 s p0 p1 : ℕ} {w0 w1 : ℕ → ℕ}
    (h : pp1_LoopFr C cl d0 d1 s p0 p1 w0 w1) (hR : pp1_RTblOK C w0)
    (hd1 : d1 ≤ C.numW) (hs : C.rawP ≤ s) (hp : C.ch0P ≤ p0)
    (hcl : ∀ x ∈ cl, x < 300) : pp1_RTblOK C w1 := by
  have hch := C.chain
  have hce : C.chHdrP + 2 * C.numW = C.cdP := rfl
  exact hR.frame fun x h1 h2 => h.hp_eq hcl (by omega) (by omega) (by omega) (by omega)

private lemma pp1_LoopFr.chHdr {w : ℕ} {C : pp1_St6Ctx w} {S : LaneState C.cf.G} {cl : List ℕ}
    {d0 d1 s p0 p1 : ℕ} {w0 w1 : ℕ → ℕ}
    (h : pp1_LoopFr C cl d0 d1 s p0 p1 w0 w1) (hCh : pp1_ChHdrOK C S d0 p0 w0)
    (hd0 : d0 ≤ C.numW) (hd1 : d1 ≤ C.numW) (hs : C.rawP ≤ s) (hp : C.ch0P ≤ p0)
    (hp01 : p0 ≤ p1) (hcl : ∀ x ∈ cl, x < 300) : pp1_ChHdrOK C S d0 p1 w1 := by
  have hch := C.chain
  have hce : C.chHdrP + 2 * C.numW = C.cdP := rfl
  exact hCh.frame hp01
    (fun x h1 h2 => h.hp_eq hcl (by omega) (by omega) (by omega) (by omega))
    (fun x h1 h2 => h.hp_eq hcl (by omega) (by omega) (by omega) (by omega))

private def pp1_gBodyClobs : List ℕ := [dvHeap, dvNewOpPtr, dvTmpA] ++ pp1_emitChClobs
private def pp1_jBodyClobs : List ℕ := [dvOpNArgs, dvOpX, dvQ, dvQBnd] ++ pp1_gBodyClobs
private def pp1_wBodyClobs : List ℕ := [dvOpCkt, dvTmpB, dvJ, dvJBnd] ++ pp1_jBodyClobs
private def pp1_fillPiClobs : List ℕ :=
  [dvI, dvIBnd, dvJ, dvJBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4]

private def pp1_gBodyCost (m w : ℕ) : ℕ := 870 + pp1_emitChCost m w
private def pp1_jBodyCost (m L'' w : ℕ) : ℕ :=
  390 + 2 * pp1_rkCost m w + 2 ^ L'' * (pp1_gBodyCost m w + 174)
private def pp1_wBodyCost (m L'' w : ℕ) : ℕ :=
  pp1_candCost m w + 150 + lanePackJ (2 ^ m) * (pp1_jBodyCost m L'' w + 174)
private def pp1_fillPiWCost (m : ℕ) : ℕ := 610 + packSt6MaxCh m * 474
private def pp1_fillPiCost (m nX L'' : ℕ) : ℕ :=
  150 + nX * lanePackJ (2 ^ m) * 2 ^ L'' * (pp1_fillPiWCost m + 174)

private lemma pp1_eval_gBody {w R A u : ℕ} {Dc : ℕ → ℕ} (C : pp1_St6Ctx w)
    (S : LaneState C.cf.G) {wm om : ℕ → ℕ} (iw : Fin C.nX) (ij : Fin C.J) (ig : Fin C.G2)
    {p0 : ℕ} (rem : ℕ)
    (hwm : ∀ a, wm a < 2 ^ w) (hS : pp1_St6State C wm)
    (hRK4 : pp1_RKOK C 4 (C.cf.eX iw, canonTagEquiv C.m ij) C.rk4P wm)
    (hRK5 : pp1_RKOK C 5 (C.cf.eX iw, canonTagEquiv C.m ij) C.rk5P wm)
    (hI : wm dvI = iw.val) (hJ : wm dvJ = ij.val) (hQ : wm dvQ = ig.val)
    (hNA : wm dvOpNArgs = iw.val * C.J + ij.val)
    (hp : wm dvHeap = p0) (hp_lo : C.ch0P ≤ p0)
    (hp_hi : p0 ≤ C.ch0P + ((iw.val * C.J + ij.val) * C.G2 + ig.val) * C.maxCh)
    (hCh : pp1_ChHdrOK C S ((iw.val * C.J + ij.val) * C.G2 + ig.val) p0 wm)
    (hrem : pp1_gBodyCost C.m w ≤ rem) :
    let wv := (iw.val * C.J + ij.val) * C.G2 + ig.val
    ∃ wm' rem',
      evalMemStmt w R A u Dc (packSt6GBody C.m) wm om rem = some (wm', om, rem') ∧
      rem - pp1_gBodyCost C.m w ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧
      p0 ≤ wm' dvHeap ∧ wm' dvHeap ≤ C.ch0P + (wv + 1) * C.maxCh ∧
      pp1_ChHdrOK C S (wv + 1) (wm' dvHeap) wm' ∧
      pp1_LoopFr C pp1_gBodyClobs wv (wv + 1) C.ch0P p0 (wm' dvHeap) wm wm' := by
  intro wv
  have hw1 : 1 ≤ w := le_trans (by decide) C.hw
  have hch := C.chain
  have hce : C.chHdrP + 2 * C.numW = C.cdP := rfl
  have hche : C.ch0P + C.numW * C.maxCh = C.chEnd := rfl
  have hwv_lt : wv < C.numW :=
    packPost1_mul_add_lt (packPost1_mul_add_lt iw.isLt ij.isLt) ig.isLt
  have hsucc : wv * C.maxCh + C.maxCh ≤ C.numW * C.maxCh := packPost1_succ_mul_le hwv_lt
  let xs := pp1_chList C S iw ij ig
  have hxs_le : xs.length ≤ C.maxCh := pp1_chList_len_le C S iw ij ig
  change p0 ≤ C.ch0P + wv * C.maxCh at hp_hi
  have hp_end_le : p0 + xs.length ≤ C.ch0P + (wv + 1) * C.maxCh := by
    rw [Nat.succ_mul]; omega
  have hp_end_w : p0 + xs.length < 2 ^ w := by omega
  have hhdr_w : C.chHdrP + 2 * wv + 1 < 2 ^ w := by omega
  have hhdr0_w : C.chHdrP + 2 * wv < 2 ^ w := Nat.lt_of_succ_lt hhdr_w
  have hhdr_300 : 300 ≤ C.chHdrP + 2 * wv := by omega
  have hhdr1_300 : 300 ≤ C.chHdrP + 2 * wv + 1 := le_trans hhdr_300 (Nat.le_succ _)
  have hhdr_lt_p0 : C.chHdrP + 2 * wv + 1 < p0 := by omega
  have h2wv_w : wv + wv < 2 ^ w := by omega
  have hwv_w : wv < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) h2wv_w
  have hshl_w : (iw.val * C.J + ij.val) * C.G2 < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_add_right _ ig.val) hwv_w
  have hp300 : 300 ≤ p0 := le_trans hhdr1_300 (le_of_lt hhdr_lt_p0)
  have hrk4_300 : 300 ≤ C.rk4P := by omega
  have hrk5_300 : 300 ≤ C.rk5P := by omega
  have hraw_ch0 : C.rawP ≤ C.ch0P := by omega
  have hhdr_ne : ∀ x, ¬ (C.chHdrP + 2 * wv ≤ x ∧ x < C.chHdrP + 2 * (wv + 1)) →
      x ≠ C.chHdrP + 2 * wv ∧ x ≠ C.chHdrP + 2 * wv + 1 := fun x hx => by
    have h2 : C.chHdrP + 2 * (wv + 1) = C.chHdrP + 2 * wv + 1 + 1 := by ring
    rw [h2] at hx
    exact ⟨fun h => hx ⟨le_of_eq h.symm, by rw [h]; exact Nat.lt_succ_of_lt (Nat.lt_succ_self _)⟩,
      fun h => hx ⟨by rw [h]; exact Nat.le_succ _, by rw [h]; exact Nat.lt_succ_self _⟩⟩
  have hnp_or : ∀ x, ¬ (p0 ≤ x ∧ x < p0 + xs.length) → x < p0 ∨ p0 + xs.length ≤ x :=
    fun x hx => by
      rcases lt_or_ge x p0 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Nat.le_of_not_lt fun h2 => hx ⟨h1, h2⟩)
  have hcsum : 120 + (120 + (50 + (pp1_emitChCost C.m w +
      (120 + (120 + (120 + (80 + 140))))))) = pp1_gBodyCost C.m w := by
    dsimp only [pp1_gBodyCost]; ring
  have hr0 := le_trans (le_of_eq hcsum) hrem
  obtain ⟨w1, r1, e1, hr1, m1, v1, f1⟩ := packPost1_a_shl_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) C.hw dvNewOpPtr dvOpNArgs dvChildV rem (by decide) (by decide) hwm hNA hS.cv
    C.bits_w.1 hshl_w (le_trans (Nat.le_add_right _ _) hr0)
  have s1 := packPost1_rem_step hr0 hr1
  obtain ⟨w2, r2, e2, hr2, m2, v2, f2⟩ := packPost1_a_add_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) C.hw dvNewOpPtr dvNewOpPtr dvQ r1 (by decide) (by decide) m1 v1
    ((f1 _ (by decide) (by decide)).trans hQ) hwv_w
    (le_trans (Nat.le_add_right _ _) s1)
  change w2 dvNewOpPtr = wv at v2
  have s2 := packPost1_rem_step s1 hr2
  obtain ⟨w3, r3, e3, hr3, m3, v3, f3⟩ := packPost1_a_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) C.hw dvTmpA dvHeap r2 (by decide) m2
    (by (rw [f2, f1, hp]) <;> decide) (le_trans (Nat.le_add_right _ _) s2)
  have hS3 := ((hS.fr1 (by decide) f1).fr1 (by decide) f2).fr1 (by decide) f3
  have hfr3 : ∀ a, 300 ≤ a → w3 a = wm a := fun a ha =>
    (pp1_fr1_hp f3 (by decide) ha).trans ((pp1_fr1_hp f2 (by decide) ha).trans
      (pp1_fr1_hp f1 (by decide) ha))
  have s3 := packPost1_rem_step s2 hr3
  obtain ⟨w4, r4, e4, hr4, m4, hc4, hwr4, f4⟩ :=
    pp1_emits_ch (R := R) (A := A) (u := u) (Dc := Dc) C S iw ij ig m3 hS3
      (hRK4.frame fun a ha _ => hfr3 a (le_trans hrk4_300 ha))
      (hRK5.frame fun a ha _ => hfr3 a (le_trans hrk5_300 ha))
      (by (rw [f3, f2, f1, hI]) <;> decide) (by (rw [f3, f2, f1, hJ]) <;> decide)
      (by (rw [f3, f2, f1, hQ]) <;> decide) (by (rw [f3, v2]) <;> decide)
      (by (rw [f3, f2, f1, hp]) <;> decide) hp_lo hp_end_w om r3
      (le_trans (Nat.le_add_right _ _) s3)
  have hTA4 : w4 dvTmpA = p0 := pp1_em_slot f4 hp300 (by decide) v3
  have hNP4 : w4 dvNewOpPtr = wv :=
    pp1_em_slot f4 hp300 (by decide) ((f3 _ (by decide) (by decide)).trans v2)
  have hWB4 : w4 dvWorkB = C.chHdrP := pp1_em_slot f4 hp300 (by decide) hS3.wb
  have s4 := packPost1_rem_step s3 hr4
  obtain ⟨w5, r5, e5, hr5, m5, v5, f5⟩ := packPost1_a_sub_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) C.hw dvTmp1 dvHeap dvTmpA r4 (by decide) (by decide) m4 hc4 hTA4
    (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) s4)
  have v5' : w5 dvTmp1 = xs.length := by rw [v5]; exact Nat.add_sub_cancel_left p0 xs.length
  have s5 := packPost1_rem_step s4 hr5
  obtain ⟨w6, r6, e6, hr6, m6, v6, f6⟩ := packPost1_a_add_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) C.hw dvTmp2 dvNewOpPtr dvNewOpPtr r5 (by decide) (by decide) m5
    ((f5 _ (by decide) (by decide)).trans hNP4) ((f5 _ (by decide) (by decide)).trans hNP4)
    h2wv_w (le_trans (Nat.le_add_right _ _) s5)
  have v6' : w6 dvTmp2 = 2 * wv := v6.trans (Nat.two_mul wv).symm
  have s6 := packPost1_rem_step s5 hr6
  obtain ⟨w7, r7, e7, hr7, m7, v7, f7⟩ := packPost1_a_add_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) C.hw dvTmp2 dvWorkB dvTmp2 r6 (by decide) (by decide) m6
    (by (rw [f6, f5, hWB4]) <;> decide) v6' hhdr0_w (le_trans (Nat.le_add_right _ _) s6)
  have s7 := packPost1_rem_step s6 hr7
  obtain ⟨w8, r8, e8, hr8, m8, v8, f8⟩ := packPost1_s_v_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) C.hw dvTmp2 dvTmpA r7 (by decide) (by decide) m7 v7
    (by (rw [f7, f6, f5, hTA4]) <;> decide) (le_trans (Nat.le_add_right _ _) s7)
  obtain ⟨w9, r9, e9, hr9, m9, v9, f9⟩ := packPost1_s_add_c_v (R := R) (A := A) (u := u)
    (Dc := Dc) (om := om) C.hw dvTmp2 1 dvTmp1 r8 (by decide) (by decide) m8
    ((f8 _ (by decide) (packPost1_ne_300 (by decide) hhdr_300)).trans v7) hhdr_w
    ((f8 _ (by decide) (packPost1_ne_300 (by decide) hhdr_300)).trans
      (by (rw [f7, f6, v5']) <;> decide)) (packPost1_rem_step s7 hr8)
  have hhp9 : w9 dvHeap = p0 + xs.length :=
    (f9 _ (by decide) (packPost1_ne_300 (by decide) hhdr1_300)).trans
      ((f8 _ (by decide) (packPost1_ne_300 (by decide) hhdr_300)).trans
        (by (rw [f7, f6, f5, hc4]) <;> decide))
  have hfr9 : pp1_LoopFr C pp1_gBodyClobs wv (wv + 1) C.ch0P p0 (w9 dvHeap) wm w9 := by
    intro x hx hn nh _ np
    rw [hhp9] at np
    obtain ⟨hne0, hne1⟩ := hhdr_ne x nh
    exact (f9 x hx hne1).trans ((f8 x hx hne0).trans
      ((f7 x hx (packPost1_ne_of_not_mem (by decide) hn)).trans
        ((f6 x hx (packPost1_ne_of_not_mem (by decide) hn)).trans
          ((f5 x hx (packPost1_ne_of_not_mem (by decide) hn)).trans
            ((f4 x hx (packPost1_ne_of_not_mem (by decide) hn)
              (packPost1_not_mem_sub (by decide) hn) (hnp_or x np)).trans
              ((f3 x hx (packPost1_ne_of_not_mem (by decide) hn)).trans
                ((f2 x hx (packPost1_ne_of_not_mem (by decide) hn)).trans
                  (f1 x hx (packPost1_ne_of_not_mem (by decide) hn)))))))))
  have hCh_prev := hfr9.chHdr hCh (le_of_lt hwv_lt) hwv_lt hraw_ch0 hp_lo
    (by rw [hhp9]; exact Nat.le_add_right _ _) (by decide)
  have hwr9 : pp1_writesList w9 p0 xs := pp1_writesList_frame hwr4 fun a ha _ =>
    have ha300 : 300 ≤ a := le_trans hp300 ha
    have ha1 : a ≠ C.chHdrP + 2 * wv + 1 := Nat.ne_of_gt (lt_of_lt_of_le hhdr_lt_p0 ha)
    have ha0 : a ≠ C.chHdrP + 2 * wv :=
      Nat.ne_of_gt (lt_of_lt_of_le (Nat.lt_of_succ_lt hhdr_lt_p0) ha)
    (f9 a (packPost1_ge32 ha300) ha1).trans ((f8 a (packPost1_ge32 ha300) ha0).trans
      ((pp1_fr1_hp f7 (by decide) ha300).trans
        ((pp1_fr1_hp f6 (by decide) ha300).trans (pp1_fr1_hp f5 (by decide) ha300))))
  have hCh9 : pp1_ChHdrOK C S (wv + 1) (w9 dvHeap) w9 := fun wIdx hwi => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hwi with hlt | heq
    · exact hCh_prev wIdx hlt
    · let wIdx' : Fin (C.cf.nX * lanePackJ (2 ^ C.P.m) * 2 ^ C.P.L') := wIdx
      have hpos : packNewPosEquiv C.P C.cf.eX wIdx' = pp1_newPosOf C iw ij ig := by
        apply (packNewPosEquiv C.P C.cf.eX).symm.injective
        exact ((packNewPosEquiv C.P C.cf.eX).symm_apply_apply wIdx').trans
          (Fin.ext (heq.trans (pp1_newPos_symm_val C iw ij ig).symm))
      have hv8' : w9 (C.chHdrP + 2 * wIdx.val) = p0 := by
        rw [heq]
        exact (f9 _ (packPost1_ge32 hhdr_300) (Nat.ne_of_lt (Nat.lt_succ_self _))).trans v8
      have hv9' : w9 (C.chHdrP + 2 * wIdx.val + 1) = xs.length := by rw [heq]; exact v9
      have hlen_eq : xs.length =
          (canonPack6Children C.P S C.ℓ (pp1_newPosOf C iw ij ig)).length := List.length_map _
      have haux : ∀ q : C.P.NewPos, q = pp1_newPosOf C iw ij ig →
          let ch := canonPack6Children C.P S C.ℓ q
          w9 (C.chHdrP + 2 * wIdx.val + 1) = ch.length ∧
          C.ch0P ≤ w9 (C.chHdrP + 2 * wIdx.val) ∧
          w9 (C.chHdrP + 2 * wIdx.val) + ch.length ≤ w9 dvHeap ∧
          ∀ i : Fin ch.length,
            w9 (w9 (C.chHdrP + 2 * wIdx.val) + i.val) = pp1_v1Idx C (ch[i.val]'i.isLt).1 := by
        rintro _ rfl
        dsimp only; rw [hv8', hv9', hhp9]
        refine ⟨hlen_eq, hp_lo, by rw [hlen_eq], fun i => ?_⟩
        have hi' : i.val < xs.length := i.isLt.trans_eq hlen_eq.symm
        rw [hwr9 i.val hi']; exact List.getElem_map _
      exact haux _ hpos
  have hrt := packPost1_rem_trans hr1 (packPost1_rem_trans hr2 (packPost1_rem_trans hr3
    (packPost1_rem_trans hr4 (packPost1_rem_trans hr5 (packPost1_rem_trans hr6
      (packPost1_rem_trans hr7 (packPost1_rem_trans hr8 hr9)))))))
  rw [hcsum] at hrt
  refine ⟨w9, r9, hMemStmt_seq_eq hw1 hwm e1 (hMemStmt_seq_eq hw1 m1 e2
    (hMemStmt_seq_eq hw1 m2 e3 (hMemStmt_seq_eq hw1 m3 e4 (hMemStmt_seq_eq hw1 m4 e5
      (hMemStmt_seq_eq hw1 m5 e6 (hMemStmt_seq_eq hw1 m6 e7 (hMemStmt_seq_eq hw1 m7 e8 e9))))))),
    hrt, m9, by rw [hhp9]; exact Nat.le_add_right _ _,
    by rw [hhp9]; exact hp_end_le, hCh9, hfr9⟩

private lemma pp1_eval_jBody {w R A u : ℕ} {Dc : ℕ → ℕ} (C : pp1_St6Ctx w)
    (S : LaneState C.cf.G) {wm om : ℕ → ℕ} (iw : Fin C.nX) (ij : Fin C.J)
    {p0 : ℕ} (rem : ℕ)
    (hwm : ∀ a, wm a < 2 ^ w) (hS : pp1_St6State C wm) (hR : pp1_RTblOK C wm)
    (hC : pp1_CandOK C iw wm)
    (hI : wm dvI = iw.val) (hJ : wm dvJ = ij.val)
    (hp : wm dvHeap = p0) (hp_lo : C.ch0P ≤ p0)
    (hp_hi : p0 ≤ C.ch0P + (iw.val * C.J + ij.val) * C.G2 * C.maxCh)
    (hCh : pp1_ChHdrOK C S ((iw.val * C.J + ij.val) * C.G2) p0 wm)
    (hrem : pp1_jBodyCost C.m C.L'' w ≤ rem) :
    let d0 := (iw.val * C.J + ij.val) * C.G2
    let d1 := (iw.val * C.J + ij.val + 1) * C.G2
    ∃ wm' rem',
      evalMemStmt w R A u Dc (packSt6JBody C.m) wm om rem = some (wm', om, rem') ∧
      rem - pp1_jBodyCost C.m C.L'' w ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧
      p0 ≤ wm' dvHeap ∧ wm' dvHeap ≤ C.ch0P + d1 * C.maxCh ∧
      pp1_ChHdrOK C S d1 (wm' dvHeap) wm' ∧
      pp1_LoopFr C pp1_jBodyClobs d0 d1 C.rk4P p0 (wm' dvHeap) wm wm' := by
  intro d0 d1
  have hw1 : 1 ≤ w := le_trans (by decide) C.hw
  have hch := C.chain
  have hr4e : C.rk4P + 3 * C.dQ = C.rk5P := rfl
  have hr5e : C.rk5P + 3 * C.dQ = C.ch0P := rfl
  have hde : C.dedP + C.NC = C.rk4P := rfl
  have hce : C.chHdrP + 2 * C.numW = C.cdP := rfl
  have hcle := pp1_candList_len_le C iw
  have hb_lt : iw.val * C.J + ij.val < C.nX * C.J := packPost1_mul_add_lt iw.isLt ij.isLt
  have hd1_eq : d1 = d0 + C.G2 := Nat.succ_mul _ _
  have hd1_le : d1 ≤ C.numW := Nat.mul_le_mul_right C.G2 hb_lt
  let v : C.P.NewBase := (C.cf.eX iw, canonTagEquiv C.m ij)
  let cG := 150 + C.G2 * (pp1_gBodyCost C.m w + 174)
  have hcsum : 240 + (pp1_rkCost C.m w + (pp1_rkCost C.m w + cG)) =
      pp1_jBodyCost C.m C.L'' w := by dsimp only [cG, pp1_jBodyCost]; ring
  have hr0 := le_trans (le_of_eq hcsum) hrem
  obtain ⟨w1, r1, e1, hr1, m1, v1, f1⟩ :=
    pp1_runs_mkBase (R := R) (A := A) (u := u) (Dc := Dc) (dst := dvOpNArgs) C
      (by decide) (by decide) (by decide)
      (by decide) hwm hI hJ iw.isLt ij.isLt om rem (le_trans (Nat.le_add_right _ _) hr0)
  have hS1 := hS.fr_cl (by decide) f1
  have hR1 := hR.frame fun a ha _ => pp1_fr_cl_hp f1 (by decide) (by omega)
  have hC1 : pp1_CandOK C iw w1 := ⟨(f1 _ (by decide) (by decide)).trans hC.1,
    pp1_writesList_frame hC.2 fun a ha _ => pp1_fr_cl_hp f1 (by decide) (by omega)⟩
  have hTgt1 : w1 dvOpNArgs = ((canonPackedNewBaseEquiv C.P C.cf.eX).symm v).val :=
    v1.trans (pp1_newBase_symm_val C iw ij).symm
  have s1 := packPost1_rem_step hr0 hr1
  obtain ⟨w2, r2, e2, hr2, m2, _, hwr2, f2⟩ :=
    pp1_emits_buildRK (R := R) (A := A) (u := u) (Dc := Dc) C iw ij (Or.inl ⟨rfl, rfl⟩)
      (by decide) hS1.rk4p le_rfl (by omega) m1 hS1 hR1 hC1 hTgt1 om r1
      (le_trans (Nat.le_add_right _ _) s1)
  rw [pp1_rkList_len] at f2
  have hS2 := hS1.fr_em (by omega) (by decide) (by decide) f2
  have hR2 := hR1.frame fun a h1 h2 =>
    pp1_em_hp f2 (by decide) (by decide) (by omega) (Or.inl (by omega))
  have hC2 : pp1_CandOK C iw w2 := ⟨pp1_em_slot f2 (by omega) (by decide) hC1.1,
    pp1_writesList_frame hC1.2 fun a h1 h2 =>
      pp1_em_hp f2 (by decide) (by decide) (by omega) (Or.inl (by omega))⟩
  have hTgt2 := pp1_em_slot f2 (by omega) (by decide) hTgt1
  have s2 := packPost1_rem_step s1 hr2
  obtain ⟨w3, r3, e3, hr3, m3, _, hwr3, f3⟩ :=
    pp1_emits_buildRK (R := R) (A := A) (u := u) (Dc := Dc) C iw ij (Or.inr ⟨rfl, rfl⟩)
      (by decide) hS2.rk5p (by omega) (by omega) m2 hS2 hR2 hC2 hTgt2 om r2
      (le_trans (Nat.le_add_right _ _) s2)
  rw [pp1_rkList_len] at f3
  have lf1 : pp1_LoopFr C [dvOpNArgs] d0 d0 C.rk4P p0 p0 wm w1 :=
    fun x hx hn _ _ _ => f1 x hx hn
  have lf2 : pp1_LoopFr C pp1_rkClobs d0 d0 C.rk4P p0 p0 w1 w2 :=
    pp1_LoopFr.of_scr C le_rfl (by omega) fun x hx hn hrg =>
      f2 x hx (packPost1_ne_of_not_mem (by decide) hn) (packPost1_not_mem_sub (by decide) hn) hrg
  have lf3 : pp1_LoopFr C pp1_rkClobs d0 d0 C.rk4P p0 p0 w2 w3 :=
    pp1_LoopFr.of_scr C (by omega) (by omega) fun x hx hn hrg =>
      f3 x hx (packPost1_ne_of_not_mem (by decide) hn) (packPost1_not_mem_sub (by decide) hn) hrg
  have lf03 : pp1_LoopFr C pp1_jBodyClobs d0 d0 C.rk4P p0 p0 wm w3 :=
    (lf1.trans lf2 (cl := pp1_jBodyClobs) (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl).trans lf3
      (fun _ h => h) (by decide) le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
  have hS3 := lf03.state hS (by omega) hp_lo (by decide)
  have hRK4_3 : pp1_RKOK C 4 v C.rk4P w3 := (pp1_RKOK.of_writes hwr2).frame fun a h1 h2 =>
    pp1_em_hp f3 (by decide) (by decide) (by omega) (Or.inl (by omega))
  have hRK5_3 : pp1_RKOK C 5 v C.rk5P w3 := pp1_RKOK.of_writes hwr3
  have hI3 : w3 dvI = iw.val := lf03.slot (by omega) hp_lo (by decide) hI
  have hJ3 : w3 dvJ = ij.val := lf03.slot (by omega) hp_lo (by decide) hJ
  have hNA3 : w3 dvOpNArgs = iw.val * C.J + ij.val :=
    (pp1_em_slot f3 (by omega) (by decide) hTgt2).trans (pp1_newBase_symm_val C iw ij)
  have hhp3 : w3 dvHeap = p0 :=
    pp1_em_slot f3 (by omega) (by decide) (pp1_em_slot f2 (by omega) (by decide)
      ((f1 _ (by decide) (by decide)).trans hp))
  have hCh3 : pp1_ChHdrOK C S d0 p0 w3 :=
    lf03.chHdr hCh (by omega) (by omega) (by omega) hp_lo le_rfl (by decide)
  let clG := dvQ :: dvQBnd :: pp1_gBodyClobs
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun k wk =>
    p0 ≤ wk dvHeap ∧ wk dvHeap ≤ C.ch0P + (d0 + k) * C.maxCh ∧
    pp1_ChHdrOK C S (d0 + k) (wk dvHeap) wk ∧
    pp1_LoopFr C clG d0 (d0 + k) C.ch0P p0 (wk dvHeap) w3 wk
  obtain ⟨w4, r4, e4, hr4, m4, hI4⟩ := packPost1_for0_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) C.hw dvQ dvQBnd dvChildBase (by decide) (by decide) (by decide) (by decide)
    (by decide) (packSt6GBody C.m) (pp1_gBodyCost C.m w) r3 (pp1_st6_nso_gBody C.m) m3 hS3.cb Inv
    (fun k wa wb hf ⟨i1, i2, i3, i4⟩ => by
      have hh : wb dvHeap = wa dvHeap := (hf _ (by decide) (by decide) (by decide)).symm
      have hhp_eq : ∀ x, 300 ≤ x → wb x = wa x := fun x hx =>
        (hf x (packPost1_ge32 hx) (packPost1_ne_300' (by decide) hx)
          (packPost1_ne_300' (by decide) hx)).symm
      exact ⟨hh ▸ i1, hh ▸ i2,
        hh ▸ i3.frame le_rfl (fun x h1 _ => hhp_eq x (by omega))
          (fun x h1 _ => hhp_eq x (by omega)),
        hh ▸ i4.fr_ib (by decide) (by decide) hf⟩)
    ⟨by rw [hhp3], by simpa [hhp3] using hp_hi, by simpa [hhp3] using hCh3,
      by simpa [hhp3] using pp1_LoopFr.refl C clG d0 C.ch0P p0 w3⟩
    (fun k hk wk ok rk hki ⟨i1, i2, i3, i4⟩ hwk hrk => by
      have hSk := i4.state hS3 (by omega) hp_lo (by decide)
      have hfr_rk : ∀ x, C.rk4P ≤ x → x < C.ch0P → wk x = w3 x := fun x h1 h2 =>
        i4.hp_eq (by decide) (by omega) (by omega) (by omega) (by omega)
      obtain ⟨wn, rn, en, hrn, _, hn1, hn2, hnCh, hnFr⟩ :=
        pp1_eval_gBody (R := R) (A := A) (u := u) (Dc := Dc) (om := ok) C S iw ij ⟨k, hk⟩ rk hwk hSk
          (hRK4_3.frame fun x h1 h2 => hfr_rk x h1 (by omega))
          (hRK5_3.frame fun x h1 h2 => hfr_rk x (by omega) (by omega))
          (i4.slot (by omega) hp_lo (by decide) hI3) (i4.slot (by omega) hp_lo (by decide) hJ3)
          hki (i4.slot (by omega) hp_lo (by decide) hNA3) rfl (le_trans hp_lo i1) i2 i3 hrk
      refine ⟨wn, rn, en, hrn, hnFr.slot (by omega) (le_trans hp_lo i1) (by decide) hki,
        hnFr.slot (by omega) (le_trans hp_lo i1) (by decide) rfl,
        le_trans i1 hn1, by rwa [← Nat.add_assoc], by rwa [← Nat.add_assoc], ?_⟩
      rw [← Nat.add_assoc]
      exact i4.trans hnFr (fun _ h => h) (by decide)
        (Nat.le_add_right _ _) (Nat.le_succ _) le_rfl le_rfl i1 hn1)
    (packPost1_rem_step s2 hr3)
  have hrt := packPost1_rem_trans hr1 (packPost1_rem_trans hr2 (packPost1_rem_trans hr3 hr4))
  rw [hcsum] at hrt
  dsimp only [Inv] at hI4; rw [← hd1_eq] at hI4
  exact ⟨w4, r4, hMemStmt_seq_eq hw1 hwm e1 (hMemStmt_seq_eq hw1 m1 e2
    (hMemStmt_seq_eq hw1 m2 e3 e4)), hrt, m4, hI4.1, hI4.2.1, hI4.2.2.1,
    lf03.trans hI4.2.2.2 (fun _ h => h) (by decide) le_rfl (by omega) le_rfl (by omega)
      le_rfl hI4.1⟩

private lemma pp1_eval_wBody {w R A u : ℕ} {Dc : ℕ → ℕ} (C : pp1_St6Ctx w)
    (S : LaneState C.cf.G) {wm om : ℕ → ℕ} (iw : Fin C.nX) {p0 : ℕ} (rem : ℕ)
    (hwm : ∀ a, wm a < 2 ^ w) (hS : pp1_St6State C wm) (hR : pp1_RTblOK C wm)
    (hI : wm dvI = iw.val) (hp : wm dvHeap = p0) (hp_lo : C.ch0P ≤ p0)
    (hp_hi : p0 ≤ C.ch0P + iw.val * C.J * C.G2 * C.maxCh)
    (hCh : pp1_ChHdrOK C S (iw.val * C.J * C.G2) p0 wm)
    (hrem : pp1_wBodyCost C.m C.L'' w ≤ rem) :
    let d0 := iw.val * C.J * C.G2
    let d1 := (iw.val + 1) * C.J * C.G2
    ∃ wm' rem',
      evalMemStmt w R A u Dc (packSt6WBody C.m) wm om rem = some (wm', om, rem') ∧
      rem - pp1_wBodyCost C.m C.L'' w ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧
      p0 ≤ wm' dvHeap ∧ wm' dvHeap ≤ C.ch0P + d1 * C.maxCh ∧
      pp1_ChHdrOK C S d1 (wm' dvHeap) wm' ∧
      pp1_LoopFr C pp1_wBodyClobs d0 d1 C.rawP p0 (wm' dvHeap) wm wm' := by
  intro d0 d1
  have hw1 : 1 ≤ w := le_trans (by decide) C.hw
  have hch := C.chain
  have hde : C.dedP + C.NC = C.rk4P := rfl
  have hce : C.chHdrP + 2 * C.numW = C.cdP := rfl
  have hcle := pp1_candList_len_le C iw
  have hd1_le : d1 ≤ C.numW :=
    Nat.mul_le_mul_right C.G2 (Nat.mul_le_mul_right C.J iw.isLt)
  have hd0_le : d0 ≤ d1 :=
    Nat.mul_le_mul_right C.G2 (Nat.mul_le_mul_right C.J (Nat.le_succ _))
  have hcsum : pp1_candCost C.m w + (150 + C.J * (pp1_jBodyCost C.m C.L'' w + 174)) =
      pp1_wBodyCost C.m C.L'' w := by dsimp only [pp1_wBodyCost]; ring
  have hr0 := le_trans (le_of_eq hcsum) hrem
  obtain ⟨w1, r1, e1, hr1, m1, hC1, f1⟩ :=
    pp1_eval_buildCand (R := R) (A := A) (u := u) (Dc := Dc) (om := om) C iw rem hwm hS hI
      (le_trans (Nat.le_add_right _ _) hr0)
  have lf1 : pp1_LoopFr C pp1_candClobs d0 d0 C.rawP p0 p0 wm w1 :=
    pp1_LoopFr.of_scr C le_rfl (by omega) f1
  have hS1 := lf1.state hS le_rfl hp_lo (by decide)
  have hR1 := lf1.rTbl hR (le_trans hd0_le hd1_le) le_rfl hp_lo (by decide)
  have hI1 : w1 dvI = iw.val := lf1.slot le_rfl hp_lo (by decide) hI
  have hhp1 : w1 dvHeap = p0 := lf1.slot le_rfl hp_lo (by decide) hp
  have hCh1 := lf1.chHdr hCh (le_trans hd0_le hd1_le) (le_trans hd0_le hd1_le)
    le_rfl hp_lo le_rfl (by decide)
  let clJ := dvJ :: dvJBnd :: pp1_jBodyClobs
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun k wk =>
    let dk := (iw.val * C.J + k) * C.G2
    p0 ≤ wk dvHeap ∧ wk dvHeap ≤ C.ch0P + dk * C.maxCh ∧
    pp1_ChHdrOK C S dk (wk dvHeap) wk ∧
    pp1_LoopFr C clJ d0 dk C.rk4P p0 (wk dvHeap) w1 wk
  obtain ⟨w2, r2, e2, hr2, m2, hI2⟩ := packPost1_for0_c (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) C.hw dvJ dvJBnd C.J (by decide) (by decide) (by decide)
    (packSt6JBody C.m) (pp1_jBodyCost C.m C.L'' w) r1 (pp1_st6_nso_jBody C.m) m1 C.J_w Inv
    (fun k wa wb hf ⟨i1, i2, i3, i4⟩ => by
      have hh : wb dvHeap = wa dvHeap := (hf _ (by decide) (by decide) (by decide)).symm
      have hhp_eq : ∀ x, 300 ≤ x → wb x = wa x := fun x hx =>
        (hf x (packPost1_ge32 hx) (packPost1_ne_300' (by decide) hx)
          (packPost1_ne_300' (by decide) hx)).symm
      exact ⟨hh ▸ i1, hh ▸ i2,
        hh ▸ i3.frame le_rfl (fun x h1 _ => hhp_eq x (by omega))
          (fun x h1 _ => hhp_eq x (by omega)),
        hh ▸ i4.fr_ib (by decide) (by decide) hf⟩)
    ⟨by rw [hhp1], by simpa [hhp1] using hp_hi, by simpa [hhp1] using hCh1,
      by simpa [hhp1] using pp1_LoopFr.refl C clJ d0 C.rk4P p0 w1⟩
    (fun k hk wk ok rk hki ⟨i1, i2, i3, i4⟩ hwk hrk => by
      have hdk_le : (iw.val * C.J + k) * C.G2 ≤ C.numW :=
        le_of_lt (lt_of_lt_of_le
          (Nat.mul_lt_mul_of_pos_right (packPost1_mul_add_lt iw.isLt hk) (Nat.two_pow_pos _))
          le_rfl)
      have hSk := i4.state hS1 (by omega) hp_lo (by decide)
      have hRk := i4.rTbl hR1 hdk_le (by omega) hp_lo (by decide)
      have hCk : pp1_CandOK C iw wk := ⟨i4.slot (by omega) hp_lo (by decide) hC1.1,
        pp1_writesList_frame hC1.2 fun x h1 h2 =>
          i4.hp_eq (by decide) (by omega) (by omega) (by omega) (by omega)⟩
      obtain ⟨wn, rn, en, hrn, _, hn1, hn2, hnCh, hnFr⟩ :=
        pp1_eval_jBody (R := R) (A := A) (u := u) (Dc := Dc) (om := ok) C S iw ⟨k, hk⟩ rk hwk hSk
          hRk hCk
          (i4.slot (by omega) hp_lo (by decide) hI1) hki rfl (le_trans hp_lo i1) i2 i3 hrk
      refine ⟨wn, rn, en, hrn, hnFr.slot (by omega) (le_trans hp_lo i1) (by decide) hki,
        hnFr.slot (by omega) (le_trans hp_lo i1) (by decide) rfl,
        le_trans i1 hn1, by rwa [← Nat.add_assoc], by rwa [← Nat.add_assoc], ?_⟩
      rw [← Nat.add_assoc]
      exact i4.trans hnFr (fun _ h => h) (by decide)
        (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
        (Nat.mul_le_mul_right _ (Nat.le_succ _)) le_rfl le_rfl i1 hn1)
    (packPost1_rem_step hr0 hr1)
  have hrt := packPost1_rem_trans hr1 hr2
  rw [hcsum] at hrt
  have hdj : (iw.val * C.J + C.J) * C.G2 = d1 := by dsimp only [d1]; rw [Nat.succ_mul]
  dsimp only [Inv] at hI2; rw [hdj] at hI2
  exact ⟨w2, r2, hMemStmt_seq_eq hw1 hwm e1 e2, hrt, m2, hI2.1, hI2.2.1, hI2.2.2.1,
    lf1.trans hI2.2.2.2 (by decide) (by decide) le_rfl hd0_le le_rfl (by omega) le_rfl hI2.1⟩

private lemma pp1_eval_wLoop {w R A u : ℕ} {Dc : ℕ → ℕ} (C : pp1_St6Ctx w)
    (S : LaneState C.cf.G) {wm om : ℕ → ℕ} (rem : ℕ)
    (hwm : ∀ a, wm a < 2 ^ w) (hS : pp1_St6State C wm) (hR : pp1_RTblOK C wm)
    (hp : wm dvHeap = C.ch0P)
    (hrem : 150 + C.nX * (pp1_wBodyCost C.m C.L'' w + 174) ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hForRange dvI dvIBnd (eC 0) (eV dvCurNX) (packSt6WBody C.m))
        wm om rem = some (wm', om, rem') ∧
      rem - (150 + C.nX * (pp1_wBodyCost C.m C.L'' w + 174)) ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      C.ch0P ≤ wm' dvHeap ∧ wm' dvHeap ≤ C.chEnd ∧
      pp1_ChHdrOK C S C.numW (wm' dvHeap) wm' ∧
      pp1_LoopFr C (dvI :: dvIBnd :: pp1_wBodyClobs) 0 C.numW C.rawP C.ch0P
        (wm' dvHeap) wm wm' := by
  have hch := C.chain
  let clW := dvI :: dvIBnd :: pp1_wBodyClobs
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun k wk =>
    let dk := k * C.J * C.G2
    C.ch0P ≤ wk dvHeap ∧ wk dvHeap ≤ C.ch0P + dk * C.maxCh ∧
    pp1_ChHdrOK C S dk (wk dvHeap) wk ∧
    pp1_LoopFr C clW 0 dk C.rawP C.ch0P (wk dvHeap) wm wk
  obtain ⟨w', r', e', hr', m', hI'⟩ := packPost1_for0_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) C.hw dvI dvIBnd dvCurNX (by decide) (by decide) (by decide) (by decide)
    (by decide) (packSt6WBody C.m) (pp1_wBodyCost C.m C.L'' w) rem (pp1_st6_nso_wBody C.m)
    hwm hS.inp.nx Inv
    (fun k wa wb hf ⟨i1, i2, i3, i4⟩ => by
      have hh : wb dvHeap = wa dvHeap := (hf _ (by decide) (by decide) (by decide)).symm
      have hhp_eq : ∀ x, 300 ≤ x → wb x = wa x := fun x hx =>
        (hf x (packPost1_ge32 hx) (packPost1_ne_300' (by decide) hx)
          (packPost1_ne_300' (by decide) hx)).symm
      exact ⟨hh ▸ i1, hh ▸ i2,
        hh ▸ i3.frame le_rfl (fun x h1 _ => hhp_eq x (by omega))
          (fun x h1 _ => hhp_eq x (by omega)),
        hh ▸ i4.fr_ib (by decide) (by decide) hf⟩)
    ⟨by rw [hp], by simp [hp], fun _ h => by simp at h,
      by simpa [hp] using pp1_LoopFr.refl C clW 0 C.rawP C.ch0P wm⟩
    (fun k hk wk ok rk hki ⟨i1, i2, i3, i4⟩ hwk hrk => by
      have hdk_le : k * C.J * C.G2 ≤ C.numW :=
        Nat.mul_le_mul_right C.G2 (Nat.mul_le_mul_right C.J (le_of_lt hk))
      obtain ⟨wn, rn, en, hrn, _, hn1, hn2, hnCh, hnFr⟩ :=
        pp1_eval_wBody (R := R) (A := A) (u := u) (Dc := Dc) (om := ok) C S ⟨k, hk⟩ rk hwk
          (i4.state hS le_rfl le_rfl (by decide)) (i4.rTbl hR hdk_le le_rfl le_rfl (by decide))
          hki rfl i1 i2 i3 hrk
      exact ⟨wn, rn, en, hrn, hnFr.slot le_rfl i1 (by decide) hki,
        hnFr.slot le_rfl i1 (by decide) rfl, le_trans i1 hn1, hn2, hnCh,
        i4.trans hnFr (fun _ h => h) (by decide) (Nat.zero_le _)
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _)))
          le_rfl le_rfl i1 hn1⟩)
    hrem
  exact ⟨w', r', e', hr', m', hI'.1, hI'.2.1, hI'.2.2.1, hI'.2.2.2⟩

private lemma pp1_v1Idx_lt {w : ℕ} (C : pp1_St6Ctx w) (v : C.P.Phase1Pos) :
    pp1_v1Idx C v < C.numV1 := by
  have h := ((packPhase1PosEquiv C.P C.cf.eX).symm v).isLt
  refine h.trans_eq ?_
  change C.numW + (C.numPos + C.nX * C.cf.G.d * C.J * C.G2 * C.Q * 2) = C.numV1
  rw [C.numG_eq]; rfl

private lemma pp1_v1Idx_inj {w : ℕ} (C : pp1_St6Ctx w) {a b : C.P.Phase1Pos}
    (h : pp1_v1Idx C a = pp1_v1Idx C b) : a = b :=
  (packPhase1PosEquiv C.P C.cf.eX).symm.injective (Fin.ext h)

private def pp1_PiOK {w : ℕ} (C : pp1_St6Ctx w) (S : LaneState C.cf.G)
    (done : ℕ) (wm : ℕ → ℕ) : Prop :=
  ∀ (wIdx : Fin C.numW), wIdx.val < done →
    ∀ (i : Fin (canonPack6Children C.P S C.ℓ (packNewPosEquiv C.P C.cf.eX wIdx)).length),
      wm (C.hp0 + pp1_v1Idx C
        ((canonPack6Children C.P S C.ℓ (packNewPosEquiv C.P C.cf.eX wIdx))[i.val]'i.isLt).1) =
        wIdx.val

private lemma pp1_eval_fillPiW {w R A u : ℕ} {Dc : ℕ → ℕ} (C : pp1_St6Ctx w)
    (S : LaneState C.cf.G) {wm om : ℕ → ℕ} {hpEnd : ℕ} (wIdx : Fin C.numW) (rem : ℕ)
    (hwm : ∀ a, wm a < 2 ^ w) (hS : pp1_St6State C wm)
    (hhp_le : hpEnd ≤ C.chEnd) (hCh : pp1_ChHdrOK C S C.numW hpEnd wm)
    (hPi : pp1_PiOK C S wIdx.val wm) (hI : wm dvI = wIdx.val)
    (hrem : pp1_fillPiWCost C.m ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc packSt6FillPiW wm om rem = some (wm', om, rem') ∧
      rem - pp1_fillPiWCost C.m ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧
      pp1_PiOK C S (wIdx.val + 1) wm' ∧
      (∀ x, 32 ≤ x → x ∉ ([dvJ, dvJBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4] : List ℕ) →
        (x < C.hp0 ∨ C.chHdrP ≤ x) → wm' x = wm x) := by
  have hw1 : 1 ≤ w := le_trans (by decide) C.hw
  have hch := C.chain
  have hce : C.chHdrP + 2 * C.numW = C.cdP := rfl
  have hpe : C.hp0 + C.numV1 = C.chHdrP := rfl
  have hwi := wIdx.isLt
  let cV6 := packNewPosEquiv C.P C.cf.eX
  let ch := canonPack6Children C.P S C.ℓ (cV6 wIdx)
  let chP := wm (C.chHdrP + 2 * wIdx.val)
  obtain ⟨hl, hlo, hhi, hel⟩ := hCh wIdx hwi
  have hlen_le : ch.length ≤ C.maxCh :=
    canonPack6Children_length_le C.P C.P.roleCounts S C.ℓ (cV6 wIdx)
  have hcost_le : 120 + (120 + (80 + (140 + (150 + ch.length * (300 + 174))))) ≤
      pp1_fillPiWCost C.m := by
    have hm : ch.length * 474 ≤ packSt6MaxCh C.m * 474 := Nat.mul_le_mul_right 474 hlen_le
    dsimp only [pp1_fillPiWCost]; omega
  have hr0 := le_trans hcost_le hrem
  obtain ⟨w1, r1, e1, hr1, m1, v1, f1⟩ := packPost1_a_add_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) C.hw dvTmp3 dvI dvI rem (by decide) (by decide) hwm hI hI (by omega)
    (le_trans (Nat.le_add_right _ _) hr0)
  have v1' : w1 dvTmp3 = 2 * wIdx.val := by rw [v1]; omega
  have s1 := packPost1_rem_step hr0 hr1
  obtain ⟨w2, r2, e2, hr2, m2, v2, f2⟩ := packPost1_a_add_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) C.hw dvTmp3 dvWorkB dvTmp3 r1 (by decide) (by decide) m1
    ((f1 _ (by decide) (by decide)).trans hS.wb) v1' (by omega)
    (le_trans (Nat.le_add_right _ _) s1)
  have hfr2 : ∀ a, 300 ≤ a → w2 a = wm a := fun a ha =>
    (pp1_fr1_hp f2 (by decide) ha).trans (pp1_fr1_hp f1 (by decide) ha)
  have s2 := packPost1_rem_step s1 hr2
  obtain ⟨w3, r3, e3, hr3, m3, v3, f3⟩ := packPost1_a_load_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) C.hw dvTmp1 dvTmp3 r2 (by decide) m2 v2 (by omega) (hfr2 _ (by omega))
    (le_trans (Nat.le_add_right _ _) s2)
  have s3 := packPost1_rem_step s2 hr3
  obtain ⟨w4, r4, e4, hr4, m4, v4, f4⟩ := packPost1_a_load_add_c (R := R) (A := A) (u := u)
    (Dc := Dc) (om := om) C.hw dvTmp4 dvTmp3 1 r3 (by decide) m3
    ((f3 _ (by decide) (by decide)).trans v2) (by omega) (by omega)
    ((pp1_fr1_hp f3 (by decide) (by omega)).trans ((hfr2 _ (by omega)).trans hl))
    (le_trans (Nat.le_add_right _ _) s3)
  have hfr4 : ∀ a, 300 ≤ a → w4 a = wm a := fun a ha =>
    (pp1_fr1_hp f4 (by decide) ha).trans ((pp1_fr1_hp f3 (by decide) ha).trans (hfr2 a ha))
  have hI4 : w4 dvI = wIdx.val := by (rw [f4, f3, f2, f1, hI]) <;> decide
  have hWA4 : w4 dvWorkA = C.hp0 := by (rw [f4, f3, f2, f1, hS.wa]) <;> decide
  have hT1_4 : w4 dvTmp1 = chP := by (rw [f4, v3]) <;> decide
  let clI : List ℕ := [dvJ, dvJBnd, dvTmp2]
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun j wj =>
    pp1_PiOK C S wIdx.val wj ∧
    (∀ i : Fin ch.length, i.val < j →
      wj (C.hp0 + pp1_v1Idx C (ch[i.val]'i.isLt).1) = wIdx.val) ∧
    (∀ x, 32 ≤ x → x ∉ clI → (x < C.hp0 ∨ C.chHdrP ≤ x) → wj x = w4 x)
  obtain ⟨w5, r5, e5, hr5, m5, hI5⟩ := packPost1_for0_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) C.hw dvJ dvJBnd dvTmp4 (by decide) (by decide) (by decide) (by decide)
    (by decide) packSt6FillPiI 300 r4 pp1_st6_nso_fillPiI m4 v4 Inv
    (fun j wa wb hf ⟨i1, i2, i3⟩ => by
      have hhp_eq : ∀ x, 300 ≤ x → wb x = wa x := fun x hx =>
        (hf x (packPost1_ge32 hx) (packPost1_ne_300' (by decide) hx)
          (packPost1_ne_300' (by decide) hx)).symm
      exact ⟨fun u hu i => (hhp_eq _ (by omega)).trans (i1 u hu i),
        fun i hi => (hhp_eq _ (by omega)).trans (i2 i hi),
        fun x hx hn hrg => (hf x hx (packPost1_ne_of_not_mem (by decide) hn)
          (packPost1_ne_of_not_mem (by decide) hn)).symm.trans (i3 x hx hn hrg)⟩)
    ⟨fun u hu i => (hfr4 _ (by omega)).trans (hPi u hu i),
      fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
    (fun j hj wj oj rj hji ⟨i1, i2, i3⟩ hwj hrj => by
      let vj := ch[j]'hj
      have hv_lt : pp1_v1Idx C vj.1 < C.numV1 := pp1_v1Idx_lt C vj.1
      have hld : wj (chP + j) = pp1_v1Idx C vj.1 :=
        (i3 _ (by omega) (packPost1_not_mem_300 (by decide) (by omega))
          (Or.inr (by omega))).trans ((hfr4 _ (by omega)).trans (hel ⟨j, hj⟩))
      obtain ⟨a1, ra1, ea1, hra1, ma1, va1, fa1⟩ := packPost1_a_load_add_v (R := R) (A := A)
        (u := u) (Dc := Dc) (om := oj) C.hw dvTmp2 dvTmp1 dvJ rj (by decide) (by decide) hwj
        ((i3 _ (by decide) (by decide)
          (Or.inl (lt_of_lt_of_le (by decide) C.h300_hp))).trans hT1_4) hji
        (by omega) (by omega) hld (by omega)
      obtain ⟨a2, ra2, ea2, hra2, _, va2, fa2⟩ := packPost1_s_add_v_v (R := R) (A := A)
        (u := u) (Dc := Dc) (om := oj) C.hw dvWorkA dvTmp2 dvI ra1 (by decide) (by decide)
        (by decide) ma1
        ((fa1 _ (by decide) (by decide)).trans
          ((i3 _ (by decide) (by decide)
            (Or.inl (lt_of_lt_of_le (by decide) C.h300_hp))).trans hWA4)) va1 (by omega)
        ((fa1 _ (by decide) (by decide)).trans
          ((i3 _ (by decide) (by decide)
            (Or.inl (lt_of_lt_of_le (by decide) C.h300_hp))).trans hI4)) (by omega)
      have haddr300 : 300 ≤ C.hp0 + pp1_v1Idx C vj.1 := by omega
      have hkeep : ∀ (u : Fin C.numW) (z : C.P.Phase1Pos),
          canonLayoutHost C.P S C.ℓ z = cV6 u →
          wj (C.hp0 + pp1_v1Idx C z) = u.val →
          a2 (C.hp0 + pp1_v1Idx C z) = u.val := fun u z hz hold => by
        by_cases he : C.hp0 + pp1_v1Idx C z = C.hp0 + pp1_v1Idx C vj.1
        · have hzv : z = vj.1 := pp1_v1Idx_inj C (by omega)
          have huw : u = wIdx := cV6.injective (hz.symm.trans (hzv ▸ vj.2))
          rw [he, va2, huw]
        · exact (fa2 _ (by omega) he).trans ((pp1_fr1_hp fa1 (by decide) (by omega)).trans hold)
      refine ⟨a2, ra2, hMemStmt_seq_eq hw1 hwj ea1 ea2, by omega,
        (fa2 _ (by decide) (packPost1_ne_300 (by decide) haddr300)).trans
          ((fa1 _ (by decide) (by decide)).trans hji),
        (fa2 _ (by decide) (packPost1_ne_300 (by decide) haddr300)).trans
          (fa1 _ (by decide) (by decide)),
        fun u hu i => hkeep u _
          ((canonPack6Children C.P S C.ℓ (cV6 u))[i.val]'i.isLt).2 (i1 u hu i),
        fun i hi => ?_, fun x hx hn hrg => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · exact hkeep wIdx _ (ch[i.val]'i.isLt).2 (i2 i hlt)
        · simp only [heq]; exact va2
      · exact (fa2 x hx (by omega)).trans
          ((fa1 x hx (packPost1_ne_of_not_mem (by decide) hn)).trans (i3 x hx hn hrg)))
    (packPost1_rem_step s3 hr4)
  have hrt := packPost1_rem_mono
    (packPost1_rem_trans hr1 (packPost1_rem_trans hr2 (packPost1_rem_trans hr3
      (packPost1_rem_trans hr4 hr5)))) hcost_le
  refine ⟨w5, r5, hMemStmt_seq_eq hw1 hwm e1 (hMemStmt_seq_eq hw1 m1 e2
    (hMemStmt_seq_eq hw1 m2 e3 (hMemStmt_seq_eq hw1 m3 e4 e5))), hrt, m5,
    fun u hu i => ?_, fun x hx hn hrg => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | heq
    · exact hI5.1 u hlt i
    · have huw : u = wIdx := Fin.ext heq; subst huw; exact hI5.2.1 i i.isLt
  · exact (hI5.2.2 x hx (packPost1_not_mem_sub (by decide) hn) hrg).trans
      ((f4 x hx (packPost1_ne_of_not_mem (by decide) hn)).trans
        ((f3 x hx (packPost1_ne_of_not_mem (by decide) hn)).trans
          ((f2 x hx (packPost1_ne_of_not_mem (by decide) hn)).trans
            (f1 x hx (packPost1_ne_of_not_mem (by decide) hn)))))

private lemma pp1_eval_fillPi {w R A u : ℕ} {Dc : ℕ → ℕ} (C : pp1_St6Ctx w)
    (S : LaneState C.cf.G) {wm om : ℕ → ℕ} {hpEnd : ℕ} (rem : ℕ)
    (hwm : ∀ a, wm a < 2 ^ w) (hS : pp1_St6State C wm)
    (hhp_le : hpEnd ≤ C.chEnd) (hCh : pp1_ChHdrOK C S C.numW hpEnd wm)
    (hrem : pp1_fillPiCost C.m C.nX C.L'' ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc packSt6FillPi wm om rem = some (wm', om, rem') ∧
      rem - pp1_fillPiCost C.m C.nX C.L'' ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧
      (∀ v : C.P.Phase1Pos, wm' (C.hp0 + pp1_v1Idx C v) =
        ((packNewPosEquiv C.P C.cf.eX).symm (canonLayoutHost C.P S C.ℓ v)).val) ∧
      (∀ x, 32 ≤ x → x ∉ pp1_fillPiClobs → (x < C.hp0 ∨ C.chHdrP ≤ x) → wm' x = wm x) := by
  have hch := C.chain
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun k wk =>
    pp1_PiOK C S k wk ∧
    (∀ x, 32 ≤ x → x ∉ pp1_fillPiClobs → (x < C.hp0 ∨ C.chHdrP ≤ x) → wk x = wm x)
  obtain ⟨w', r', e', hr', m', hI'⟩ := packPost1_for0_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) C.hw dvI dvIBnd dvP2 (by decide) (by decide) (by decide) (by decide)
    (by decide) packSt6FillPiW (pp1_fillPiWCost C.m) rem pp1_st6_nso_fillPiW hwm hS.p2 Inv
    (fun k wa wb hf ⟨i1, i2⟩ =>
      ⟨fun u hu i => (hf _ (by omega) (packPost1_ne_300' (by decide) (by omega))
          (packPost1_ne_300' (by decide) (by omega))).symm.trans (i1 u hu i),
       fun x hx hn hrg => (hf x hx (packPost1_ne_of_not_mem (by decide) hn)
         (packPost1_ne_of_not_mem (by decide) hn)).symm.trans (i2 x hx hn hrg)⟩)
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
    (fun k hk wk ok rk hki ⟨i1, i2⟩ hwk hrk => by
      have hSk := hS.fr_rg le_rfl (by decide) i2
      have hChk := hCh.frame le_rfl
        (fun x h1 _ => i2 x (by omega) (packPost1_not_mem_300 (by decide) (by omega)) (Or.inr h1))
        (fun x h1 _ => i2 x (by omega) (packPost1_not_mem_300 (by decide) (by omega))
          (Or.inr (by omega)))
      obtain ⟨wn, rn, en, hrn, _, hnPi, fn⟩ :=
        pp1_eval_fillPiW (R := R) (A := A) (u := u) (Dc := Dc) (om := ok) C S ⟨k, hk⟩ rk hwk hSk
          hhp_le hChk i1 hki hrk
      exact ⟨wn, rn, en, hrn,
        (fn _ (by decide) (by decide) (Or.inl (lt_of_lt_of_le (by decide) C.h300_hp))).trans hki,
        fn _ (by decide) (by decide) (Or.inl (lt_of_lt_of_le (by decide) C.h300_hp)), hnPi,
        fun x hx hn hrg => (fn x hx (packPost1_not_mem_sub (by decide) hn) hrg).trans
          (i2 x hx hn hrg)⟩)
    hrem
  refine ⟨w', r', e', hr', m', fun v => ?_, hI'.2⟩
  let cV6 := packNewPosEquiv C.P C.cf.eX
  let p := canonLayoutHost C.P S C.ℓ v
  let wIdx : Fin C.numW := cV6.symm p
  have hmem : (⟨v, (cV6.apply_symm_apply p).symm⟩ :
      {z : C.P.Phase1Pos // canonLayoutHost C.P S C.ℓ z = cV6 wIdx}) ∈
      canonPack6Children C.P S C.ℓ (cV6 wIdx) :=
    canonPack6Children_mem C.P S C.ℓ (cV6 wIdx) _
  obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hmem
  have hres := hI'.1 wIdx wIdx.isLt ⟨i, hi⟩
  have hval : ((canonPack6Children C.P S C.ℓ (cV6 wIdx))[i]'hi).1 = v :=
    congrArg Subtype.val hie
  rw [hval] at hres; exact hres

private lemma pp1_jp {J k1 k2 a b : ℕ} (hJ : 1 ≤ J) (hk : k1 ≤ k2) (hab : a ≤ b) :
    J ^ k1 * a ≤ J ^ k2 * b :=
  Nat.mul_le_mul (Nat.pow_le_pow_right hJ hk) hab

private lemma pp1_jmul {J n r k x a : ℕ} (hn : n ≤ J ^ r) (hx : x ≤ J ^ k * a) :
    n * x ≤ J ^ (r + k) * a := by
  calc n * x ≤ J ^ r * (J ^ k * a) := Nat.mul_le_mul hn hx
    _ = J ^ (r + k) * a := by rw [← Nat.mul_assoc, ← pow_add]

private lemma pp1_jadd {J k1 k2 k x y a b : ℕ} (hJ : 1 ≤ J)
    (hx : x ≤ J ^ k1 * a) (hy : y ≤ J ^ k2 * b) (h1 : k1 ≤ k) (h2 : k2 ≤ k) :
    x + y ≤ J ^ k * (a + b) := by
  rw [Nat.mul_add]
  exact Nat.add_le_add (le_trans hx (pp1_jp hJ h1 le_rfl)) (le_trans hy (pp1_jp hJ h2 le_rfl))

private lemma pp1_j0 {J a : ℕ} : a ≤ J ^ 0 * a := by simp

private lemma pp1_lin_le {w x a b : ℕ} (a0 b0 : ℕ) (he : x = a0 * w + b0)
    (ha : a0 ≤ a) (hb : b0 ≤ b) : x ≤ a * w + b := by
  rw [he]; exact packPost1_lin_le w ha hb

private lemma pp1_lin_add {w a1 b1 a2 b2 a b : ℕ} (ha : a1 + a2 ≤ a) (hb : b1 + b2 ≤ b) :
    (a1 * w + b1) + (a2 * w + b2) ≤ a * w + b :=
  pp1_lin_le (a1 + a2) (b1 + b2) (by ring) ha hb

private lemma pp1_lin_cl {w c a1 b1 a b : ℕ} (ha : a1 ≤ a) (hb : c + b1 ≤ b) :
    c + (a1 * w + b1) ≤ a * w + b :=
  pp1_lin_le a1 (c + b1) (by ring) ha hb

private lemma pp1_lin_cr {w c a1 b1 a b : ℕ} (ha : a1 ≤ a) (hb : b1 + c ≤ b) :
    (a1 * w + b1) + c ≤ a * w + b :=
  pp1_lin_le a1 (b1 + c) (by ring) ha hb

private lemma pp1_st6_cost_le (m nX L'' w : ℕ) :
    50 + (990 + ((132 * w + 1190) + ((198 * w + 1170) + (pp1_cdCost m nX w +
      (pp1_roleCost m nX w + ((150 + nX * (pp1_wBodyCost m L'' w + 174)) +
        pp1_fillPiCost m nX L'')))))) ≤ packSt6Cost m nX L'' w := by
  obtain ⟨h12, hd', h4d', hQ', hNC', hPB', _, _⟩ := pp1_st6_J_bounds m
  set J := lanePackJ (2 ^ m)
  set G2 := 2 ^ L''
  have hJ : 1 ≤ J := by omega
  have hG : 1 ≤ G2 := Nat.one_le_two_pow
  have hd : 2 ^ m ≤ J ^ 1 := by simpa using le_of_lt hd'
  have h4d : 2 ^ (m + 2) ≤ J ^ 1 := by simpa using le_of_lt h4d'
  have hQ : lanePackQ (2 ^ m) ≤ J ^ 1 := by simpa using le_of_lt hQ'
  have hNC : packSt6NCand m ≤ J ^ 1 := by simpa [packSt6NCand] using le_of_lt hNC'
  have hm2 : m + 2 ≤ J ^ 1 := by
    have : m + 2 ≤ lanePackBits m := by unfold lanePackBits; omega
    simpa using le_trans this (le_of_lt hPB')
  have hJ1 : J ≤ J ^ 1 := by simp
  have hdJ : 2 ^ m * J ≤ J ^ 2 := by
    calc 2 ^ m * J ≤ J ^ 1 * J ^ 1 := Nat.mul_le_mul hd hJ1
      _ = J ^ 2 := by ring
  have hdQ : 2 ^ m * lanePackQ (2 ^ m) ≤ J ^ 2 := by
    calc 2 ^ m * lanePackQ (2 ^ m) ≤ J ^ 1 * J ^ 1 := Nat.mul_le_mul hd hQ
      _ = J ^ 2 := by ring
  have hK : lanePackBigK (2 ^ m) ≤ J ^ 2 := by
    have hk : lanePackBigK (2 ^ m) = 2 ^ (m + 2) * 2 ^ m := by
      rw [lanePackBigK, lanePackK_eq]
    rw [hk]
    calc 2 ^ (m + 2) * 2 ^ m ≤ J ^ 1 * J ^ 1 := Nat.mul_le_mul h4d hd
      _ = J ^ 2 := by ring
  have hdot : pp1_dotCost m ≤ J ^ 1 * 900 :=
    le_trans (pp1_jadd hJ pp1_j0 (pp1_jmul hm2 pp1_j0) (by decide) (by decide))
      (pp1_jp hJ le_rfl (by decide))
  have hph : pp1_posHostCost m w ≤ J ^ 1 * (66 * w + 3800) :=
    le_trans (pp1_jadd hJ (pp1_j0 (a := 66 * w + 2810)) hdot (by decide) (by decide))
      (pp1_jp hJ le_rfl (by omega))
  have hcdOU : pp1_cdOutUCost m w + 174 ≤ J ^ 1 * (66 * w + 2700) := by
    have he : pp1_cdOutUCost m w + 174 =
        (pp1_dotCost m + 374) + 2 ^ m * (66 * w + 1364) := by
      dsimp only [pp1_cdOutUCost]; ring
    rw [he]
    exact le_trans (pp1_jadd hJ (pp1_jadd (k := 1) hJ hdot pp1_j0 (by decide) (by decide))
      (pp1_jmul hd pp1_j0) (by decide) (by decide)) (pp1_jp hJ le_rfl (by omega))
  have hcdIU : pp1_cdInUCost m + 174 ≤ J ^ 1 * 2700 := by
    have he : pp1_cdInUCost m + 174 = (pp1_dotCost m + pp1_dotCost m) + 854 := by
      dsimp only [pp1_cdInUCost]; ring
    rw [he]
    exact le_trans (pp1_jadd hJ (pp1_jadd hJ hdot hdot le_rfl le_rfl) pp1_j0
      (by decide) (by decide)) (pp1_jp hJ le_rfl (by decide))
  have hcdIH : pp1_cdInHCost m w + 174 ≤ J ^ 2 * (66 * w + 4100) := by
    have he : pp1_cdInHCost m w + 174 =
        (66 * w + 1384) + 2 ^ (m + 2) * (pp1_cdInUCost m + 174) := by
      dsimp only [pp1_cdInHCost]; ring
    rw [he]
    exact le_trans (pp1_jadd hJ pp1_j0 (pp1_jmul h4d hcdIU) (by decide) (by decide))
      (pp1_jp hJ le_rfl (by omega))
  have hcdX : pp1_cdXCost m w + 174 ≤ J ^ 3 * (132 * w + 7500) := by
    have he : pp1_cdXCost m w + 174 =
        (624 + 2 ^ (m + 2) * (pp1_cdOutUCost m w + 174)) +
          2 ^ m * (pp1_cdInHCost m w + 174) := by dsimp only [pp1_cdXCost]; ring
    rw [he]
    exact le_trans (pp1_jadd hJ
      (pp1_jadd (k := 2) hJ pp1_j0 (pp1_jmul h4d hcdOU) (by decide) (by decide))
      (pp1_jmul hd hcdIH) (by decide) (by decide)) (pp1_jp hJ le_rfl (by omega))
  have hrQ : pp1_roleQCost m w + 174 ≤ J ^ 1 * (132 * w + 5700) := by
    have he : pp1_roleQCost m w + 174 = (66 * w + 1804) + pp1_posHostCost m w := by
      dsimp only [pp1_roleQCost]; ring
    rw [he]
    exact le_trans (pp1_jadd hJ pp1_j0 hph (by decide) (by decide)) (pp1_jp hJ le_rfl (by omega))
  have hrJ : pp1_roleJCost m w + 174 ≤ J ^ 2 * (132 * w + 7200) := by
    have he : pp1_roleJCost m w + 174 = 1404 + lanePackQ (2 ^ m) * (pp1_roleQCost m w + 174) := by
      dsimp only [pp1_roleJCost]; ring
    rw [he]
    exact le_trans (pp1_jadd hJ pp1_j0 (pp1_jmul hQ hrQ) (by decide) (by decide))
      (pp1_jp hJ le_rfl (by omega))
  have hrH : pp1_roleHCost m w + 174 ≤ J ^ 3 * (198 * w + 8700) := by
    have he : pp1_roleHCost m w + 174 = (66 * w + 1414) + J * (pp1_roleJCost m w + 174) := by
      dsimp only [pp1_roleHCost, J]; ring
    rw [he]
    exact le_trans (pp1_jadd hJ pp1_j0 (pp1_jmul hJ1 hrJ) (by decide) (by decide))
      (pp1_jp hJ le_rfl (by omega))
  have hrX : pp1_roleXCost m w + 174 ≤ J ^ 4 * (198 * w + 9200) := by
    have he : pp1_roleXCost m w + 174 = 474 + 2 ^ m * (pp1_roleHCost m w + 174) := by
      dsimp only [pp1_roleXCost]; ring
    rw [he]
    exact le_trans (pp1_jadd hJ pp1_j0 (pp1_jmul hd hrH) (by decide) (by decide))
      (pp1_jp hJ le_rfl (by omega))
  have hci2 : pp1_candIn2Cost m w + 174 ≤ J ^ 1 * (132 * w + 2000) := by
    have he : pp1_candIn2Cost m w + 174 = (66 * w + 974) + 2 ^ m * (66 * w + 1024) := by
      dsimp only [pp1_candIn2Cost]; ring
    rw [he]
    exact le_trans (pp1_jadd hJ pp1_j0 (pp1_jmul hd pp1_j0) (by decide) (by decide))
      (pp1_jp hJ le_rfl (by omega))
  have hrc : pp1_rawCandCost m w ≤ J ^ 2 * (264 * w + 4800) := by
    have he : pp1_rawCandCost m w =
        (700 + 2 ^ m * (132 * w + 2048)) + 2 ^ m * (pp1_candIn2Cost m w + 174) := by
      dsimp only [pp1_rawCandCost]; ring
    rw [he]
    exact le_trans (pp1_jadd hJ
      (pp1_jadd (k := 1) hJ pp1_j0 (pp1_jmul hd pp1_j0) (by decide) (by decide))
      (pp1_jmul hd hci2) (by decide) (by decide)) (pp1_jp hJ le_rfl (by omega))
  have hdi : pp1_dedupICost m + 174 ≤ J ^ 1 * 1500 := by
    have he : pp1_dedupICost m + 174 = 894 + packSt6NCand m * 544 := by
      dsimp only [pp1_dedupICost]; ring
    rw [he]
    exact le_trans (pp1_jadd hJ pp1_j0 (pp1_jmul hNC pp1_j0) (by decide) (by decide))
      (pp1_jp hJ le_rfl (by decide))
  have hcand : pp1_candCost m w + 324 ≤ J ^ 2 * (264 * w + 7000) := by
    have he : pp1_candCost m w + 324 =
        (pp1_rawCandCost m w + 644) + packSt6NCand m * (pp1_dedupICost m + 174) := by
      dsimp only [pp1_candCost]; ring
    rw [he]
    exact le_trans (pp1_jadd hJ (pp1_jadd (k := 2) hJ hrc pp1_j0 (by decide) (by decide))
      (pp1_jmul hNC hdi) (by decide) (by decide))
      (pp1_jp hJ le_rfl (pp1_lin_le 264 6944 (by ring) (by decide) (by decide)))
  have hrkHJ : pp1_rkHJCost m w + 174 ≤ J ^ 1 * (132 * w + 2300) := by
    have he : pp1_rkHJCost m w + 174 = (66 * w + 594) + lanePackQ (2 ^ m) * (66 * w + 1614) := by
      dsimp only [pp1_rkHJCost]; ring
    rw [he]
    exact le_trans (pp1_jadd hJ pp1_j0 (pp1_jmul hQ pp1_j0) (by decide) (by decide))
      (pp1_jp hJ le_rfl (pp1_lin_add (by decide) (by decide)))
  have hrkCI : pp1_rkCICost m w + 174 ≤ J ^ 3 * (132 * w + 2800) := by
    have he : pp1_rkCICost m w + 174 = 474 + (2 ^ m * J) * (pp1_rkHJCost m w + 174) := by
      dsimp only [pp1_rkCICost, J]; ring
    rw [he]
    exact le_trans (pp1_jadd hJ pp1_j0 (pp1_jmul hdJ hrkHJ) (by decide) (by decide))
      (pp1_jp hJ le_rfl (pp1_lin_cl (by decide) (by decide)))
  have hrk : pp1_rkCost m w ≤ J ^ 4 * (132 * w + 3000) :=
    le_trans (pp1_jadd hJ pp1_j0 (pp1_jmul hNC hrkCI) (by decide) (by decide))
      (pp1_jp hJ le_rfl (pp1_lin_cl (by decide) (by decide)))
  have htkU : pp1_thickUCost m + 174 ≤ J ^ 1 * 2200 := by
    have he : pp1_thickUCost m + 174 = (pp1_dotCost m + 374) + 2 ^ m * 854 := by
      dsimp only [pp1_thickUCost]; ring
    rw [he]
    exact le_trans (pp1_jadd hJ (pp1_jadd (k := 1) hJ hdot pp1_j0 (by decide) (by decide))
      (pp1_jmul hd pp1_j0) (by decide) (by decide)) (pp1_jp hJ le_rfl (by decide))
  have htk : pp1_thickCost m ≤ J ^ 2 * 3100 :=
    le_trans (pp1_jadd hJ pp1_j0 (pp1_jmul h4d htkU) (by decide) (by decide))
      (pp1_jp hJ le_rfl (by decide))
  have htnU : pp1_thinUCost m + 174 ≤ J ^ 1 * 1600 := by
    have he : pp1_thinUCost m + 174 = pp1_dotCost m + 664 := rfl
    rw [he]
    exact le_trans (pp1_jadd hJ hdot pp1_j0 (by decide) (by decide)) (pp1_jp hJ le_rfl (by decide))
  have htnP : pp1_thinPrepCost m ≤ J ^ 2 * 2800 :=
    le_trans (pp1_jadd hJ pp1_j0 (pp1_jmul h4d htnU) (by decide) (by decide))
      (pp1_jp hJ le_rfl (by decide))
  have htnH : pp1_thinHCost m w + 174 ≤ J ^ 2 * (66 * w + 4900) := by
    have he : pp1_thinHCost m w + 174 = (66 * w + 2024) + pp1_thinPrepCost m := by
      dsimp only [pp1_thinHCost]; ring
    rw [he]
    exact le_trans (pp1_jadd hJ pp1_j0 htnP (by decide) (by decide))
      (pp1_jp hJ le_rfl (pp1_lin_cr (by decide) (by decide)))
  have htn : pp1_thinCost m w ≤ J ^ 3 * (66 * w + 5100) :=
    le_trans (pp1_jadd hJ pp1_j0 (pp1_jmul hd htnH) (by decide) (by decide))
      (pp1_jp hJ le_rfl (pp1_lin_cl (by decide) (by decide)))
  have her : pp1_emitRoleCost m w ≤ J ^ 2 * (132 * w + 2200) :=
    le_trans (pp1_jadd hJ pp1_j0 (pp1_jmul hdQ pp1_j0) (by decide) (by decide))
      (pp1_jp hJ le_rfl (pp1_lin_cl (by decide) (by decide)))
  have hgB : pp1_gBodyCost m w + 174 ≤ J ^ 3 * (330 * w + 13900) := by
    have he : pp1_gBodyCost m w + 174 =
        ((1244 + pp1_thickCost m) + pp1_thinCost m w) +
          (pp1_emitRoleCost m w + pp1_emitRoleCost m w) := by
      dsimp only [pp1_gBodyCost, pp1_emitChCost]; ring
    rw [he]
    exact le_trans (pp1_jadd hJ
      (pp1_jadd (k := 3) hJ (pp1_jadd (k := 2) hJ pp1_j0 htk (by decide) (by decide))
        htn (by decide) (by decide))
      (pp1_jadd hJ her her le_rfl le_rfl) (by decide) (by decide))
      (pp1_jp hJ le_rfl (pp1_lin_le 330 13844 (by ring) (by decide) (by decide)))
  have hjB : pp1_jBodyCost m L'' w + 174 ≤ G2 * (J ^ 4 * (594 * w + 20500)) := by
    have hpre : 564 + (pp1_rkCost m w + pp1_rkCost m w) ≤ J ^ 4 * (264 * w + 6600) :=
      le_trans (pp1_jadd hJ pp1_j0 (pp1_jadd hJ hrk hrk le_rfl le_rfl) (by decide) (by decide))
        (pp1_jp hJ le_rfl (pp1_lin_le 264 6564 (by ring) (by decide) (by decide)))
    have he : pp1_jBodyCost m L'' w + 174 =
        (564 + (pp1_rkCost m w + pp1_rkCost m w)) + G2 * (pp1_gBodyCost m w + 174) := by
      dsimp only [pp1_jBodyCost, G2]; ring
    rw [he]
    calc _ ≤ G2 * (J ^ 4 * (264 * w + 6600)) + G2 * (J ^ 3 * (330 * w + 13900)) :=
          Nat.add_le_add (le_trans hpre (Nat.le_mul_of_pos_left _ hG)) (Nat.mul_le_mul_left _ hgB)
      _ = G2 * (J ^ 4 * (264 * w + 6600) + J ^ 3 * (330 * w + 13900)) := (Nat.mul_add _ _ _).symm
      _ ≤ G2 * (J ^ 4 * (594 * w + 20500)) := Nat.mul_le_mul_left _
          (le_trans (pp1_jadd hJ le_rfl le_rfl (by decide) (by decide))
            (pp1_jp hJ le_rfl (pp1_lin_add (by decide) (by decide))))
  have hwB : pp1_wBodyCost m L'' w + 174 ≤ G2 * (J ^ 5 * (858 * w + 27500)) := by
    have he : pp1_wBodyCost m L'' w + 174 =
        (pp1_candCost m w + 324) + J * (pp1_jBodyCost m L'' w + 174) := by
      dsimp only [pp1_wBodyCost, J]; ring
    rw [he]
    calc _ ≤ G2 * (J ^ 2 * (264 * w + 7000)) + J * (G2 * (J ^ 4 * (594 * w + 20500))) :=
          Nat.add_le_add (le_trans hcand (Nat.le_mul_of_pos_left _ hG)) (Nat.mul_le_mul_left _ hjB)
      _ = G2 * (J ^ 2 * (264 * w + 7000) + J ^ 5 * (594 * w + 20500)) := by ring
      _ ≤ G2 * (J ^ 5 * (858 * w + 27500)) := Nat.mul_le_mul_left _
          (le_trans (pp1_jadd hJ le_rfl le_rfl (by decide) (by decide))
            (pp1_jp hJ le_rfl (pp1_lin_add (by decide) (by decide))))
  have hmc : packSt6MaxCh m ≤ J ^ 2 * 5 := by
    have he : packSt6MaxCh m =
        (1 + (lanePackBigK (2 ^ m) + lanePackBigK (2 ^ m))) +
          (2 ^ m * lanePackQ (2 ^ m) + 2 ^ m * lanePackQ (2 ^ m)) := by
      dsimp only [packSt6MaxCh]; ring
    rw [he]
    have hK' : lanePackBigK (2 ^ m) ≤ J ^ 2 * 1 := by simpa using hK
    have hdQ' : 2 ^ m * lanePackQ (2 ^ m) ≤ J ^ 2 * 1 := by simpa using hdQ
    exact le_trans (pp1_jadd hJ
      (pp1_jadd (k := 2) hJ pp1_j0 (pp1_jadd hJ hK' hK' le_rfl le_rfl) (by decide) (by decide))
      (pp1_jadd hJ hdQ' hdQ' le_rfl le_rfl) (by decide) (by decide))
      (pp1_jp hJ le_rfl (by decide))
  have hfp : J * (pp1_fillPiWCost m + 174) ≤ J ^ 3 * 3200 := by
    have h1 : pp1_fillPiWCost m + 174 ≤ J ^ 2 * 3200 := by
      have he : pp1_fillPiWCost m + 174 = 784 + 474 * packSt6MaxCh m := by
        dsimp only [pp1_fillPiWCost]; ring
      rw [he]
      have h4 : 474 * packSt6MaxCh m ≤ J ^ 2 * 2370 := by
        calc 474 * packSt6MaxCh m ≤ 474 * (J ^ 2 * 5) := Nat.mul_le_mul_left _ hmc
          _ = J ^ 2 * 2370 := by ring
      exact le_trans (pp1_jadd hJ pp1_j0 h4 (by decide) (by decide))
        (pp1_jp hJ le_rfl (by decide))
    exact pp1_jmul hJ1 h1
  have hper : (pp1_cdXCost m w + 174) + (pp1_roleXCost m w + 174) +
      (pp1_wBodyCost m L'' w + 174) + G2 * (J * (pp1_fillPiWCost m + 174)) ≤
      G2 * (J ^ 5 * (10000 * w + 100000)) := by
    have h1 := le_trans (le_trans hcdX (pp1_jp hJ (by decide : 3 ≤ 5) le_rfl))
      (Nat.le_mul_of_pos_left _ hG)
    have h2 := le_trans (le_trans hrX (pp1_jp hJ (by decide : 4 ≤ 5) le_rfl))
      (Nat.le_mul_of_pos_left _ hG)
    have h4 := Nat.mul_le_mul_left G2 (le_trans hfp (pp1_jp hJ (by decide : 3 ≤ 5) le_rfl))
    calc _ ≤ G2 * (J ^ 5 * (132 * w + 7500)) + G2 * (J ^ 5 * (198 * w + 9200)) +
            G2 * (J ^ 5 * (858 * w + 27500)) + G2 * (J ^ 5 * 3200) :=
          Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) hwB) h4
      _ = G2 * (J ^ 5 * (1188 * w + 47400)) := by ring
      _ ≤ G2 * (J ^ 5 * (10000 * w + 100000)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
            (packPost1_lin_le w (by decide) (by decide)))
  have hlhs : 50 + (990 + ((132 * w + 1190) + ((198 * w + 1170) + (pp1_cdCost m nX w +
      (pp1_roleCost m nX w + ((150 + nX * (pp1_wBodyCost m L'' w + 174)) +
        pp1_fillPiCost m nX L'')))))) =
      nX * ((pp1_cdXCost m w + 174) + (pp1_roleXCost m w + 174) +
        (pp1_wBodyCost m L'' w + 174) + G2 * (J * (pp1_fillPiWCost m + 174))) +
      (330 * w + 4100) := by
    dsimp only [pp1_cdCost, pp1_roleCost, pp1_fillPiCost, J, G2]; ring
  rw [hlhs]
  calc _ ≤ nX * (G2 * (J ^ 5 * (10000 * w + 100000))) + (1000 * w + 10000) :=
        Nat.add_le_add (Nat.mul_le_mul_left nX hper)
          (packPost1_lin_le w (by decide) (by decide))
    _ = packSt6Cost m nX L'' w := by dsimp only [packSt6Cost, J, G2]; ring

/-- Soundness of `hBuildPackSt6Params`: builds `piPtr` (`dvWorkA`), `chHdrPtr` (`dvWorkB`),
`numW` (`dvP2`), and child lists in `[hp0, wm' dvHeap)` matching `evalMemStmt_hBuildMerge` for
`canonPackSt6` under `packPhase1PosEquiv` and `packNewPosEquiv`. -/
lemma evalMemStmt_hBuildPackSt6Params {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (cf : CanonCfg) {m L'' : ℕ} (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'')
    (b : cf.G.Arc → ℕ) (S : LaneState cf.G) (ℓ : Bool)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (colP phiP hpLo hp0 : ℕ) (h300 : 300 ≤ hpLo)
    (hCol : hpLo ≤ colP ∧ colP + cf.nX ≤ hp0)
    (hPhi : hpLo ≤ phiP ∧ phiP + cf.nX ≤ hp0)
    (hEnd_w : hp0 + packSt6HeapSz m cf.nX L'' < 2 ^ w)
    (hGeom : SymGraphGeomMem wm cf b hpLo hp0)
    (hColS : wm dvColArrPtr = colP) (hPhiS : wm dvPhiArrPtr = phiP)
    (hPC : PackColorMem wm colP phiP cf hd hL)
    (hLay : wm dvLayoutL = if ℓ then 1 else 0) (hHp : wm dvHeap = hp0)
    {rem : ℕ} (hrem : packSt6Cost m cf.nX L'' w ≤ rem) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let numW := cf.nX * lanePackJ (2 ^ P.m) * 2 ^ P.L'
    let numV1 := numW + (cf.nX * 2 ^ cf.G.L +
      cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) * 2)
    let cV1 := packPhase1PosEquiv P cf.eX
    let cV6 := packNewPosEquiv P cf.eX
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hBuildPackSt6Params m) wm om rem = some (wm', om, rem') ∧
      rem - packSt6Cost m cf.nX L'' w ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      hp0 ≤ wm' dvHeap ∧ wm' dvHeap ≤ hp0 + packSt6HeapSz m cf.nX L'' ∧
      wm' dvP2 = numW ∧
      300 ≤ wm' dvWorkA ∧ wm' dvWorkA + numV1 ≤ wm' dvHeap ∧
      300 ≤ wm' dvWorkB ∧ wm' dvWorkB + 2 * numW ≤ wm' dvHeap ∧
      (∀ vIdx : Fin numV1,
        wm' (wm' dvWorkA + vIdx.val) = (cV6.symm (canonLayoutHost P S ℓ (cV1 vIdx))).val) ∧
      (∀ wIdx : Fin numW,
        let ch := canonPack6Children P S ℓ (cV6 wIdx)
        let chP := wm' (wm' dvWorkB + 2 * wIdx.val)
        wm' (wm' dvWorkB + 2 * wIdx.val + 1) = ch.length ∧
        (0 < ch.length → 300 ≤ chP ∧ chP + ch.length ≤ wm' dvHeap) ∧
        ∀ i : Fin ch.length, wm' (chP + i.val) = (cV1.symm (ch[i.val]'i.isLt).1).val) ∧
      (∀ x, 32 ≤ x → x ∉ packSt6Clobs → (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro P numW numV1 cV1 cV6
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have h300_hp : 300 ≤ hp0 := le_trans h300 (le_trans hCol.1
    (le_trans (Nat.le_add_right _ _) hCol.2))
  have hcle := pp1_st6_cost_le m cf.nX L'' w
  have hr_all := le_trans hcle hrem
  obtain ⟨hNX, _, hLS, hNP, hg_lo, hg_w, hw_hp, hGT, _⟩ := hGeom
  obtain ⟨w0, r0, e0, hr0, m0, f0⟩ := packPost1_if_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvCurNX packSt6Zero
    (mSeqList [
      packSt6InitA m,
      packSt6InitB m,
      packSt6InitC m,
      packSt6BuildCD m,
      packSt6FillRoleTbl m,
      hForRange dvI dvIBnd (eC 0) (eV dvCurNX) (packSt6WBody m),
      packSt6FillPi
    ]) rem (by decide) hwm hNX
    (le_trans (Nat.le_add_right _ _) hr_all)
  by_cases hnX0 : cf.nX = 0
  · rw [if_pos hnX0] at e0
    have hW0 : numW = 0 := by dsimp only [numW]; simp [hnX0]
    have hV0 : numV1 = 0 := by dsimp only [numV1, numW]; simp [hnX0]
    have h200 : 50 + 150 ≤ packSt6Cost m cf.nX L'' w := by dsimp only [packSt6Cost]; omega
    obtain ⟨w1, r1, e1, hr1, m1, ⟨vp2, vwa, vwb⟩, f1⟩ :=
      pp1_runs_st6Zero (R := R) (A := A) (u := u) (Dc := Dc) hw m0
        ((f0 _ (by decide)).trans hHp) om r0 (packPost1_rem_step (le_trans h200 hrem) hr0)
    have hhp1 : w1 dvHeap = hp0 :=
      (f1 _ (by decide) (by decide)).trans ((f0 _ (by decide)).trans hHp)
    refine ⟨w1, r1, e0.trans e1,
      packPost1_rem_mono (packPost1_rem_trans hr0 hr1) h200, m1,
      by rw [hhp1], by rw [hhp1]; exact Nat.le_add_right _ _,
      vp2.trans hW0.symm, by rw [vwa]; exact h300_hp, by rw [vwa, hV0, hhp1]; omega,
      by rw [vwb]; exact h300_hp, by rw [vwb, hW0, hhp1]; omega,
      fun vIdx => absurd (vIdx.isLt.trans_eq hV0) (Nat.not_lt_zero _),
      fun wIdx => absurd (wIdx.isLt.trans_eq hW0) (Nat.not_lt_zero _),
      fun x hx hn _ => (f1 x hx (packPost1_not_mem_sub (by decide) hn)).trans (f0 x hx)⟩
  · rw [if_neg hnX0] at e0
    let C : pp1_St6Ctx w :=
      { cf := cf, m := m, L'' := L'', hd := hd, hL := hL, ℓ := ℓ,
        graphP := wm dvCurGraph, colP := colP, phiP := phiP, hp0 := hp0,
        hw := hw, hnX := Nat.pos_of_ne_zero hnX0,
        h300_g := le_trans h300 hg_lo,
        hg_end := le_trans hg_w (le_trans (Nat.le_add_right _ _) hw_hp),
        h300_c := le_trans h300 hCol.1, hc_end := hCol.2,
        h300_p := le_trans h300 hPhi.1, hp_end := hPhi.2, hEnd_w := hEnd_w }
    have hIn_init : pp1_St6In C wm :=
      { nx := hNX, l := hLS, np := hNP, gp := rfl, cp := hColS, pp := hPhiS,
        lay := hLay, gt := hGT, pc := hPC }
    have hIn0 : pp1_St6In C w0 := hIn_init.fr_all f0
    have s0 := packPost1_rem_step hr_all hr0
    obtain ⟨w1, r1, e1, hr1, m1, ⟨vcv, vcb, vp2, vod, vdq, vdj⟩, f1⟩ :=
      pp1_runs_initA (R := R) (A := A) (u := u) (Dc := Dc) C m0 hIn0 om r0
        (le_trans (Nat.le_add_right _ _) s0)
    have hIn1 := hIn0.fr_cl (by decide) f1
    have s1 := packPost1_rem_step s0 hr1
    obtain ⟨w2, r2, e2, hr2, m2, ⟨vwa, vwb, vcd, vrp⟩, f2⟩ :=
      pp1_runs_initB (R := R) (A := A) (u := u) (Dc := Dc) C m1 hIn1
        ((f1 _ (by decide) (by decide)).trans ((f0 _ (by decide)).trans hHp))
        vp2 vod vdq om r1 (le_trans (Nat.le_add_right _ _) s1)
    have hIn2 := hIn1.fr_cl (by decide) f2
    have s2 := packPost1_rem_step s1 hr2
    obtain ⟨w3, r3, e3, hr3, m3, ⟨vraw, vded, vrk4, vrk5, vhp3⟩, f3⟩ :=
      pp1_runs_initC (R := R) (A := A) (u := u) (Dc := Dc) C m2 hIn2 vrp
        ((f2 _ (by decide) (by decide)).trans vdq)
        ((f2 _ (by decide) (by decide)).trans vdj) om r2
        (le_trans (Nat.le_add_right _ _) s2)
    have hS3 : pp1_St6State C w3 :=
      { inp := hIn2.fr_cl (by decide) f3,
        p2 := by (rw [f3, f2, vp2]) <;> decide,
        wa := by (rw [f3, vwa]) <;> decide,
        wb := by (rw [f3, vwb]) <;> decide,
        cv := by (rw [f3, f2, vcv]) <;> decide,
        cb := by (rw [f3, f2, vcb]) <;> decide,
        od := by (rw [f3, f2, vod]) <;> decide,
        cdp := by (rw [f3, vcd]) <;> decide,
        rp := by (rw [f3, vrp]) <;> decide,
        rawp := vraw, dedp := vded, rk4p := vrk4, rk5p := vrk5,
        dq := by (rw [f3, f2, vdq]) <;> decide,
        dj := by (rw [f3, f2, vdj]) <;> decide }
    have hch := C.chain
    have s3 := packPost1_rem_step s2 hr3
    obtain ⟨w4, r4, e4, hr4, m4, _, hwr4, f4⟩ :=
      pp1_emits_buildCD (R := R) (A := A) (u := u) (Dc := Dc) C m3 hS3 om r3
        (le_trans (Nat.le_add_right _ _) s3)
    rw [pp1_cdAllList_len] at f4
    have hS4 := hS3.fr_em (by omega) (by decide) (by decide) f4
    have hCD4 := pp1_CDTblOK.of_writes hwr4
    have vhp4 := pp1_em_slot f4 (by omega) (by decide) vhp3
    have s4 := packPost1_rem_step s3 hr4
    obtain ⟨w5, r5, e5, hr5, m5, _, hwr5, f5⟩ :=
      pp1_emits_fillRoleTbl (R := R) (A := A) (u := u) (Dc := Dc) C m4 hS4 hCD4 om r4
        (le_trans (Nat.le_add_right _ _) s4)
    rw [pp1_roleAllList_len] at f5
    have hS5 := hS4.fr_em (by omega) (by decide) (by decide) f5
    have hR5 := pp1_RTblOK.of_writes hwr5
    have vhp5 := pp1_em_slot f5 (by omega) (by decide) vhp4
    have s5 := packPost1_rem_step s4 hr5
    obtain ⟨w6, r6, e6, hr6, m6, hhp6_lo, hhp6_hi, hCh6, f6⟩ :=
      pp1_eval_wLoop (R := R) (A := A) (u := u) (Dc := Dc) (om := om) C S r5 m5 hS5 hR5 vhp5
        (le_trans (Nat.le_add_right _ _) s5)
    have hS6 := f6.state hS5 le_rfl le_rfl (by decide)
    obtain ⟨w7, r7, e7, hr7, m7, hPi7, f7⟩ :=
      pp1_eval_fillPi (R := R) (A := A) (u := u) (Dc := Dc) (om := om) C S r6 m6 hS6 hhp6_hi hCh6
        (packPost1_rem_step s5 hr6)
    have hS7 := hS6.fr_rg le_rfl (by decide) f7
    have hhp7 : w7 dvHeap = w6 dvHeap :=
      f7 _ (by decide) (by decide) (Or.inl (lt_of_lt_of_le (by decide) C.h300_hp))
    have hCh7 : pp1_ChHdrOK C S C.numW (w7 dvHeap) w7 := by
      rw [hhp7]
      exact hCh6.frame le_rfl
        (fun x h1 _ => f7 x (by omega) (packPost1_not_mem_300 (by decide) (by omega)) (Or.inr h1))
        (fun x h1 _ => f7 x (by omega) (packPost1_not_mem_300 (by decide) (by omega))
          (Or.inr (by omega)))
    have hV1_eq : numV1 = C.numV1 := by
      change C.numW + (C.numPos + C.nX * C.cf.G.d * C.J * C.G2 * C.Q * 2) = C.numV1
      rw [C.numG_eq]; rfl
    have hpe : C.hp0 + C.numV1 = C.chHdrP := rfl
    have hce : C.chHdrP + 2 * C.numW = C.cdP := rfl
    have hcde : C.cdP + 2 * (C.nX * C.Q) = C.rP := rfl
    have hre : C.rP + 4 * (C.nX * C.d * C.J * C.Q) = C.rawP := rfl
    have hrt := packPost1_rem_mono (packPost1_rem_trans hr0 (packPost1_rem_trans hr1
      (packPost1_rem_trans hr2 (packPost1_rem_trans hr3 (packPost1_rem_trans hr4
        (packPost1_rem_trans hr5 (packPost1_rem_trans hr6 hr7))))))) hcle
    have hev : evalMemStmt w R A u Dc (hBuildPackSt6Params m) wm om rem = some (w7, om, r7) :=
      e0.trans (hMemStmt_seq_eq hw1 m0 e1 (hMemStmt_seq_eq hw1 m1 e2 (hMemStmt_seq_eq hw1 m2 e3
        (hMemStmt_seq_eq hw1 m3 e4 (hMemStmt_seq_eq hw1 m4 e5 (hMemStmt_seq_eq hw1 m5 e6 e7))))))
    refine ⟨w7, r7, hev, hrt, m7,
      by change C.hp0 ≤ _; rw [hhp7]; omega,
      by rw [hhp7]; exact le_trans hhp6_hi C.chEnd_le,
      hS7.p2,
      by rw [hS7.wa]; exact C.h300_hp,
      by rw [hS7.wa, hV1_eq, hhp7]; omega,
      by rw [hS7.wb]; omega,
      by rw [hS7.wb, hhp7]; change C.chHdrP + 2 * C.numW ≤ _; omega,
      fun vIdx => ?_, fun wIdx => ?_, fun x hx hn hrg => ?_⟩
    · rw [hS7.wa]
      have hp' := hPi7 (cV1 vIdx)
      have hvi : pp1_v1Idx C (cV1 vIdx) = vIdx.val := by
        change (cV1.symm (cV1 vIdx)).val = vIdx.val; rw [Equiv.symm_apply_apply]
      rw [hvi] at hp'; exact hp'
    · obtain ⟨hl, hlo, hhi, hel⟩ := hCh7 wIdx wIdx.isLt
      dsimp only; rw [hS7.wb]
      exact ⟨hl, fun _ => ⟨by omega, hhi⟩, hel⟩
    · change x < C.hp0 ∨ w7 dvHeap ≤ x at hrg
      rw [hhp7] at hrg
      exact (f7 x hx (packPost1_not_mem_sub (by decide) hn) (by omega)).trans
        ((f6 x hx (packPost1_not_mem_sub (by decide) hn) (by omega) (by omega) (by omega)).trans
          ((f5 x hx (packPost1_ne_of_not_mem (by decide) hn)
            (packPost1_not_mem_sub (by decide) hn) (by omega)).trans
            ((f4 x hx (packPost1_ne_of_not_mem (by decide) hn)
              (packPost1_not_mem_sub (by decide) hn) (by omega)).trans
              ((f3 x hx (packPost1_not_mem_sub (by decide) hn)).trans
                ((f2 x hx (packPost1_not_mem_sub (by decide) hn)).trans
                  ((f1 x hx (packPost1_not_mem_sub (by decide) hn)).trans (f0 x hx)))))))

end MemStmtDiag

end Superlinear.CompressionBridge
