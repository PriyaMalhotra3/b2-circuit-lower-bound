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

public import Superlinear.CompressionBridge.CompressionDiagPackPost2b

/-!
# Compression-to-Diag RAM Builders for `canonPack` Moves 8 and 9

Compiles the parameter-table builders `hBuildPackSt8Params` (feeding `hBuildRefine` for
`canonPackSt8`) and `hBuildPackSt9Params` (feeding `hBuildToLane` for `canonPackSt9`) as
`MemStmt` programs parameterized solely by the degree exponent `m : ℕ`, building on
`packPost2HBuildRoleRank` from `CompressionDiagPackPost2b`.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

/-! ### §1: Move 8 Parameter Builder (`hBuildPackSt8Params`) -/

section PackPost2St8

private lemma pp2_aAddUlt {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (dst s0 s1 s2 : ℕ)
    (h0 : 32 ≤ s0 ∧ s0 < 300) (h1 : 32 ≤ s1 ∧ s1 < 300) (h2 : 32 ≤ s2 ∧ s2 < 300)
    {wm : ℕ → ℕ} {q j r : ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hq : wm s0 = q) (hj : wm s1 = j) (hr : wm s2 = r)
    (hlt : q + (if j < r then 1 else 0) < 2 ^ w) :
    packPost2Spec w R A u Dc (hAssign dst (eAdd (eV s0) (eUlt (eV s1) (eV s2)))) 200 wm
      (fun w' => packPost2Upd wm w' dst (q + if j < r then 1 else 0)) := by
  have h512 := packPost2_512 hw
  exact packPost2_spec_assign hw dst _ 200 hwm (by simp [HExpr.depth])
    ⟨⟨h0.1, by omega⟩, ⟨⟨h1.1, by omega⟩, ⟨h2.1, by omega⟩⟩⟩ ⟨trivial, ⟨trivial, trivial⟩⟩
    (evalHExpr_add (packPost2_evV hq) (evalHExpr_ult (packPost2_evV hj) (packPost2_evV hr)) hlt)
    (by dsimp only [hExprCost]; omega)

private lemma pp2_nearlyEqualSplit_le {bw l j : ℕ} (hl : 0 < l) :
    bw / l + (if j < bw % l then 1 else 0) ≤ bw := by
  have hdm := Nat.div_add_mod bw l
  have hq : bw / l ≤ l * (bw / l) := Nat.le_mul_of_pos_left _ hl
  split_ifs with h <;> omega

private lemma pp2_fg_aTbl {wm : ℕ → ℕ} {fgPtr hpLo hpHi numV numA : ℕ}
    {sh : FGShape} {S : CanonSlots sh} {cV : Fin numV ≃ sh.Pos} {cA : Fin numA ≃ sh.Arc}
    (hFG : FGMem wm fgPtr S cV cA hpLo hpHi) :
    let aTbl := wm (fgPtr + 3)
    hpLo ≤ fgPtr ∧ fgPtr + 3 < hpHi ∧ hpLo ≤ aTbl ∧ aTbl + 3 * numA ≤ hpHi ∧
    ∀ a : Fin numA,
      wm (aTbl + 3 * a.val) = (cV.symm (sh.src (cA a))).val ∧
      wm (aTbl + 3 * a.val + 1) = (cV.symm (sh.dst (cA a))).val ∧
      wm (aTbl + 3 * a.val + 2) = sh.b (cA a) := by
  rcases hFG with ⟨_, _, h1, h2, h3, h4, _, hA⟩
  exact ⟨h1, by omega, by omega, h4, hA⟩

private lemma pp2_st8_fine_surv_len {G : LaneBaseGraph} (P : LanePackSetup G)
    (hφ : P.PhiGood) (hc : P.RoleCounts) {C₀ : ℝ}
    (Rz : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)
    (S : LaneState G) (ι : CanonPackIdx P Rz S) (ℓ : Bool) (γ : P.Piece) (t : Fin 8)
    (he : canonLayoutHost P S ℓ ((canonPhase3 P Rz S ι).src (canonSupArc P Rz S ι γ t)) ≠
      canonLayoutHost P S ℓ ((canonPhase3 P Rz S ι).dst (canonSupArc P Rz S ι γ t))) :
    (canonPhase5Fine P Rz hφ hc S ι ℓ (canonSupPadArc P Rz S ι ℓ γ t he)).length =
      lPar P.m t := by
  simp only [canonPhase5Fine, canonSupPadArc, canonSupArc, canonExtractSup,
    List.length_map, List.length_finRange]
  rfl

private def pp2_st8Safe {numA7 numA8 : ℕ} (fhP fdLo fdHi aiP : ℕ)
    (owner : Fin numA8 → Fin numA7) (T : Fin numA7 → Prop) (x : ℕ) : Prop :=
  (∀ c : Fin numA7, T c → x < fhP + 2 * c.val ∨ fhP + 2 * c.val + 2 ≤ x) ∧
  (x < fdLo ∨ fdHi ≤ x) ∧
  (∀ e : Fin numA8, T (owner e) → x < aiP + 3 * e.val ∨ aiP + 3 * e.val + 3 ≤ x)

private lemma pp2_st8Safe_mono {numA7 numA8 fhP lo1 hi1 lo2 hi2 aiP x : ℕ}
    {owner : Fin numA8 → Fin numA7} {T1 T2 : Fin numA7 → Prop}
    (hT : ∀ c, T1 c → T2 c) (hlo : lo2 ≤ lo1) (hhi : hi1 ≤ hi2)
    (h : pp2_st8Safe fhP lo2 hi2 aiP owner T2 x) :
    pp2_st8Safe fhP lo1 hi1 aiP owner T1 x :=
  ⟨fun c hc => h.1 c (hT c hc), packPost2_rg_sub hlo hhi h.2.1,
   fun e he => h.2.2 e (hT _ he)⟩

private lemma pp2_st8Safe_out {numA7 numA8 fhP fdLo fdHi aiP x : ℕ}
    {owner : Fin numA8 → Fin numA7} {T : Fin numA7 → Prop}
    (h1 : fhP + 2 * numA7 ≤ fdLo) (h12 : fdLo ≤ fdHi) (h2 : fdHi ≤ aiP)
    (h : x < fhP ∨ aiP + 3 * numA8 ≤ x) :
    pp2_st8Safe fhP fdLo fdHi aiP owner T x := by
  have hfa : fhP ≤ aiP := le_trans (packPost2_le_of_add_le h1) (le_trans h12 h2)
  rcases h with hl | hr
  · exact ⟨fun _ _ => Or.inl (lt_of_lt_of_le hl (Nat.le_add_right _ _)),
      Or.inl (lt_of_lt_of_le hl (packPost2_le_of_add_le h1)),
      fun _ _ => Or.inl (lt_of_lt_of_le hl (le_trans hfa (Nat.le_add_right _ _)))⟩
  · exact ⟨fun c _ => Or.inr (le_trans (packPost2_stride_le c.isLt h1)
        (le_trans h12 (le_trans h2 (le_trans (Nat.le_add_right _ _) hr)))),
      Or.inr (le_trans h2 (le_trans (Nat.le_add_right _ _) hr)),
      fun e _ => Or.inr (le_trans (packPost2_stride_le e.isLt le_rfl) hr)⟩

private lemma pp2_refineFineList_owner {sh : FGShape} {A : Type} {g : A → sh.Arc}
    (fine : ∀ c : sh.Arc, List {e : A // g e = c})
    {numA numA' : ℕ} (cA : Fin numA ≃ sh.Arc) (cA' : Fin numA' ≃ A)
    (c : Fin numA) (e : Fin numA') (he : e ∈ refineFineList fine cA cA' c) :
    cA.symm (g (cA' e)) = c := by
  rcases List.mem_map.mp he with ⟨⟨f, hf⟩, _, rfl⟩
  rw [Equiv.apply_symm_apply, hf, Equiv.symm_apply_apply]

private def pp2_st8CoarseOK {numV numA7 numA8 : ℕ} {sh8 : FGShape}
    (wm : ℕ → ℕ) (fhP fdLo fdHi aiP : ℕ)
    (cV : Fin numV ≃ sh8.Pos) (cA8 : Fin numA8 ≃ sh8.Arc)
    (fineList : Fin numA7 → List (Fin numA8)) (c : Fin numA7) : Prop :=
  let fP := wm (fhP + 2 * c.val)
  wm (fhP + 2 * c.val + 1) = (fineList c).length ∧
  fdLo ≤ fP ∧ fP + (fineList c).length ≤ fdHi ∧
  ∀ k : Fin (fineList c).length,
    let e := (fineList c)[k.val]'k.isLt
    wm (fP + k.val) = e.val ∧
    wm (aiP + 3 * e.val) = (cV.symm (sh8.src (cA8 e))).val ∧
    wm (aiP + 3 * e.val + 1) = (cV.symm (sh8.dst (cA8 e))).val ∧
    wm (aiP + 3 * e.val + 2) = sh8.b (cA8 e)

private lemma pp2_st8CoarseOK_frame_heap {numV numA7 numA8 fhP fdLo fdHi aiP : ℕ}
    {sh8 : FGShape} {w1 w2 : ℕ → ℕ} {cV : Fin numV ≃ sh8.Pos} {cA8 : Fin numA8 ≃ sh8.Arc}
    {fineList : Fin numA7 → List (Fin numA8)} {c : Fin numA7}
    (hfh : 300 ≤ fhP) (hfd : 300 ≤ fdLo) (hai : 300 ≤ aiP)
    (h : pp2_st8CoarseOK w1 fhP fdLo fdHi aiP cV cA8 fineList c)
    (hfr : ∀ x, 300 ≤ x → w2 x = w1 x) :
    pp2_st8CoarseOK w2 fhP fdLo fdHi aiP cV cA8 fineList c := by
  rcases h with ⟨hl, hlo, hhi, hk⟩
  have hfP : w2 (fhP + 2 * c.val) = w1 (fhP + 2 * c.val) := hfr _ (packPost2_ge_add hfh _)
  refine ⟨(hfr _ (packPost2_ge_add (packPost2_ge_add hfh _) 1)).trans hl,
    hfP.symm ▸ hlo, hfP.symm ▸ hhi, fun k => ?_⟩
  obtain ⟨a0, a1, a2, a3⟩ := hk k
  dsimp only; rw [hfP]
  have he300 : 300 ≤ aiP + 3 * ((fineList c)[k.val]'k.isLt).val := packPost2_ge_add hai _
  exact ⟨(hfr _ (packPost2_ge_add (le_trans hfd hlo) _)).trans a0,
    (hfr _ he300).trans a1, (hfr _ (packPost2_ge_add he300 1)).trans a2,
    (hfr _ (packPost2_ge_add he300 2)).trans a3⟩

private lemma pp2_st8CoarseOK_frame_safe {numV numA7 numA8 fhP lo1 hi1 lo2 hi2 aiP : ℕ}
    {sh8 : FGShape} {w1 w2 : ℕ → ℕ} {cV : Fin numV ≃ sh8.Pos} {cA8 : Fin numA8 ≃ sh8.Arc}
    {fineList : Fin numA7 → List (Fin numA8)} {owner : Fin numA8 → Fin numA7}
    {T : Fin numA7 → Prop} {c : Fin numA7}
    (hfh300 : 300 ≤ fhP) (hfh1 : fhP + 2 * numA7 ≤ lo1) (hfh2 : fhP + 2 * numA7 ≤ lo2)
    (hai1 : hi1 ≤ aiP) (hai2 : hi2 ≤ aiP) (hdisj : hi1 ≤ lo2 ∨ hi2 ≤ lo1)
    (hnT : ¬ T c) (hown : ∀ e ∈ fineList c, owner e = c)
    (h : pp2_st8CoarseOK w1 fhP lo1 hi1 aiP cV cA8 fineList c)
    (hfr : ∀ x, 300 ≤ x → pp2_st8Safe fhP lo2 hi2 aiP owner T x → w2 x = w1 x) :
    pp2_st8CoarseOK w2 fhP lo1 hi1 aiP cV cA8 fineList c := by
  rcases h with ⟨hl, hlo, hhi, hk⟩
  have hlo1_300 : 300 ≤ lo1 := le_trans hfh300 (packPost2_le_of_add_le hfh1)
  have hfh_ai : fhP + 2 * numA7 ≤ aiP :=
    le_trans hfh1 (le_trans hlo (le_trans (Nat.le_add_right _ _) (le_trans hhi hai1)))
  have hhs : ∀ r, r < 2 → w2 (fhP + 2 * c.val + r) = w1 (fhP + 2 * c.val + r) := fun r hr => by
    have hlt : fhP + 2 * c.val + r < fhP + 2 * numA7 :=
      packPost2_off_lt hr (packPost2_stride_le c.isLt le_rfl)
    refine hfr _ (packPost2_ge_add (packPost2_ge_add hfh300 _) r)
      ⟨fun c' hc' => packPost2_stride_disj
          (fun he => hnT (Eq.mpr (congrArg T (Fin.ext he)) hc'))
          (Nat.le_add_right _ _) (Nat.add_lt_add_left hr _),
       Or.inl (lt_of_lt_of_le hlt hfh2),
       fun e _ => Or.inl (lt_of_lt_of_le hlt (le_trans hfh_ai (Nat.le_add_right _ _)))⟩
  have hfP : w2 (fhP + 2 * c.val) = w1 (fhP + 2 * c.val) := Nat.add_zero _ ▸ hhs 0 (by decide)
  refine ⟨(hhs 1 (by decide)).trans hl, hfP.symm ▸ hlo, hfP.symm ▸ hhi, fun k => ?_⟩
  obtain ⟨a0, a1, a2, a3⟩ := hk k
  set e := (fineList c)[k.val]'k.isLt
  have hoe : owner e = c := hown e (List.getElem_mem k.isLt)
  have hfk : w2 (w1 (fhP + 2 * c.val) + k.val) = w1 (w1 (fhP + 2 * c.val) + k.val) := by
    have hge : lo1 ≤ w1 (fhP + 2 * c.val) + k.val := le_trans hlo (Nat.le_add_right _ _)
    have hlt : w1 (fhP + 2 * c.val) + k.val < hi1 := packPost2_off_lt k.isLt hhi
    refine hfr _ (le_trans hlo1_300 hge)
      ⟨fun c' _ => Or.inr (le_trans (packPost2_stride_le c'.isLt hfh1) hge),
       hdisj.elim (fun hd => Or.inl (lt_of_lt_of_le hlt hd))
         (fun hd => Or.inr (le_trans hd hge)),
       fun e' _ => Or.inl (lt_of_lt_of_le hlt (le_trans hai1 (Nat.le_add_right _ _)))⟩
  have has : ∀ r, r < 3 → w2 (aiP + 3 * e.val + r) = w1 (aiP + 3 * e.val + r) := fun r hr => by
    have hge : aiP ≤ aiP + 3 * e.val + r :=
      le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    refine hfr _ (le_trans (le_trans hfh300 (packPost2_le_of_add_le hfh_ai)) hge)
      ⟨fun c' _ => Or.inr (le_trans (packPost2_stride_le c'.isLt hfh_ai) hge),
       Or.inr (le_trans hai2 hge),
       fun e' he' => packPost2_stride_disj
         (fun he => hnT (hoe ▸ (Fin.ext he : e = e') ▸ he'))
         (Nat.le_add_right _ _) (Nat.add_lt_add_left hr _)⟩
  dsimp only; rw [hfP]
  exact ⟨hfk.trans a0, (Nat.add_zero _ ▸ has 0 (by decide)).trans a1,
    (has 1 (by decide)).trans a2, (has 2 (by decide)).trans a3⟩

private lemma pp2_st8CoarseOK_widen {numV numA7 numA8 fhP lo1 hi1 lo2 hi2 aiP : ℕ}
    {sh8 : FGShape} {wm : ℕ → ℕ} {cV : Fin numV ≃ sh8.Pos} {cA8 : Fin numA8 ≃ sh8.Arc}
    {fineList : Fin numA7 → List (Fin numA8)} {c : Fin numA7}
    (hlo : lo2 ≤ lo1) (hhi : hi1 ≤ hi2)
    (h : pp2_st8CoarseOK wm fhP lo1 hi1 aiP cV cA8 fineList c) :
    pp2_st8CoarseOK wm fhP lo2 hi2 aiP cV cA8 fineList c :=
  ⟨h.1, le_trans hlo h.2.1, le_trans h.2.2.1 hhi, h.2.2.2⟩

/-- Loads `(rOut, c, srcPos, dstPos, bw / l, bw % l)` for surviving arc `(dvI, u)`. -/
noncomputable def packSt8HLoadSurv (m : ℕ) (ℓ : Bool) (u : Fin 4) : MemStmt :=
  let t := packPost2SurvAt ℓ u
  let rkS := packPost2RoleKind ℓ (LanePackSetup.sSrc t)
  mSeqList
    [ hAssign dvTmp1 (eMod (eV dvI) (eC (lanePackQ (2 ^ m)))),
      hAssign dvTmp2 (eDiv (eV dvI) (eC (lanePackQ (2 ^ m)))),
      hAssign dvTmp2 (eShr (eV dvTmp2) (eV dvOpPtr)),
      hAssign dvTmp1 (eAdd (eV dvTmp1) (eMul (eV dvTmp2) (eC (lanePackQ (2 ^ m))))),
      hAssign dvTmp1 (eAdd (eV dvChildBase) (eMul (eV dvTmp1) (eC 3))),
      hAssign dvTmp1 (eLoad (eAdd (eV dvTmp1) (eC rkS.val))),
      hAssign dvTmp2 (eShl (eV dvI) (eC 2)),
      hAssign dvTmp2 (eAdd (eV dvTmp2) (eC u.val)),
      hAssign dvTmp3 (eAdd (eV dvNewOpPtr) (eMul (eV dvTmp2) (eC 3))),
      hAssign dvTmp5 (eLoad (eV dvTmp3)),
      hAssign dvTmp6 (eLoad (eAdd (eV dvTmp3) (eC 1))),
      hAssign dvTmp7 (eLoad (eAdd (eV dvTmp3) (eC 2))),
      packPost2HDivMod (lPar m t) dvTmp7 dvTmp7 dvTmp8 ]

/-- Fills `fineHdr`, `fineData`, and `arcIn` for all surviving arcs of `eIdx`-slot `u : Fin 4`. -/
noncomputable def packSt8HFillSurv (m : ℕ) (ℓ : Bool) (u : Fin 4) : MemStmt :=
  let t := packPost2SurvAt ℓ u
  let l := lPar m t
  let tOff := packPost2TypeOff m ℓ (packPost2CanonSurvIdx ℓ t)
  mSeqList
    [ hAssign dvS1VertIdx
        (eAdd (eV dvOpNArgs) (eMul (eV dvNewArgs) (eC (packPost2SurvEOff m ℓ u.val)))),
      hForRange dvI dvIBnd (eC 0) (eV dvNewArgs)
        (mSeqList
          [ packSt8HLoadSurv m ℓ u,
            hAssign dvTmp1 (eMul (eV dvTmp1) (eC l)),
            hAssign dvTmp1 (eAdd (eV dvTmp1) (eC tOff)),
            hAssign dvAux0 (eAdd (eShl (eV dvTmp5) (eC (packPost2DpLog m))) (eV dvTmp1)),
            hAssign dvAux1 (eAdd (eV dvS1VertIdx) (eMul (eV dvI) (eC l))),
            hAssign dvTmp3 (eAdd (eShl (eV dvTmp2) (eC 1)) (eV dvOpCkt)),
            hStore (eV dvTmp3) (eV dvAux1),
            hStore (eAdd (eV dvTmp3) (eC 1)) (eC l),
            hForRange dvJ dvJBnd (eC 0) (eC l)
              (mSeqList
                [ hAssign dvTmp1 (eAdd (eV dvAux0) (eV dvJ)),
                  hAssign dvTmp2 (eAdd (eV dvTmp7) (eUlt (eV dvJ) (eV dvTmp8))),
                  hStore (eAdd (eV dvAux1) (eV dvJ)) (eV dvTmp1),
                  hAssign dvTmp3 (eAdd (eV dvOpArgs) (eMul (eV dvTmp1) (eC 3))),
                  packPost2HStore3Off dvTmp3 0 dvTmp5 dvTmp6 dvTmp2 ]) ]) ]

/-- Fills `fineHdr`, `fineData`, and `arcIn` for all zero-width padding arcs of Move 8. -/
noncomputable def packSt8HFillPad (m : ℕ) (ℓ : Bool) : MemStmt :=
  mSeqList
    [ hAssign dvS1VertIdx
        (eAdd (eV dvOpNArgs) (eMul (eV dvNewArgs) (eC (packPost2SurvEOff m ℓ 4)))),
      hForRange dvI dvIBnd (eC 0) (eV dvValS)
        (mSeqList
          [ hAssign dvTmp1 (eShr (eV dvI) (eV dvOpPtr)),
            hAssign dvTmp1 (eMod (eV dvTmp1) (eC (packPost2PadCount m ℓ))),
            hAssign dvTmp1 (eAdd (eV dvTmp1) (eC (packPost2PadOff m ℓ))),
            hAssign dvTmp2 (eAdd (eV dvWireOff) (eV dvI)),
            hAssign dvTmp3 (eAdd (eV dvNewOpPtr) (eMul (eV dvTmp2) (eC 3))),
            hAssign dvTmp5 (eLoad (eV dvTmp3)),
            hAssign dvTmp6 (eLoad (eAdd (eV dvTmp3) (eC 1))),
            hAssign dvAux0 (eAdd (eShl (eV dvTmp5) (eC (packPost2DpLog m))) (eV dvTmp1)),
            hAssign dvAux1 (eAdd (eV dvS1VertIdx) (eV dvI)),
            hAssign dvTmp3 (eAdd (eShl (eV dvTmp2) (eC 1)) (eV dvOpCkt)),
            hStore (eV dvTmp3) (eV dvAux1),
            hStore (eAdd (eV dvTmp3) (eC 1)) (eC 1),
            hStore (eV dvAux1) (eV dvAux0),
            hAssign dvTmp3 (eAdd (eV dvOpArgs) (eMul (eV dvAux0) (eC 3))),
            hAssign dvTmp4 (eC 0),
            packPost2HStore3Off dvTmp3 0 dvTmp5 dvTmp6 dvTmp4 ]) ]

/-- Computes Move 8 sizes and output-buffer pointers after `packPost2HBuildRoleRank`. -/
noncomputable def packSt8HSetup (m : ℕ) (ℓ : Bool) : MemStmt :=
  mSeqList
    [ hAssign dvOpPtr (eSub (eV dvCurL) (eC (lanePackBits m))),
      hAssign dvOpCnt (eShl (eV dvHidSum) (eV dvOpPtr)),
      hAssign dvOpX (eShl (eV dvOpCnt) (eC (packPost2DpLog m))),
      hAssign dvNewArgs (eMul (eV dvOpCnt) (eC (2 ^ m * lanePackQ (2 ^ m)))),
      hAssign dvWireOff (eShl (eV dvNewArgs) (eC 2)),
      hAssign dvValS (eMul (eV dvOpCnt) (eC (packPost2PadCount m ℓ))),
      hAssign dvNewOpPtr (eLoad (eAdd (eV dvCurFg) (eC 3))),
      hAssign dvOpCkt (eV dvTermBase),
      hAssign dvTmp1 (eAdd (eV dvWireOff) (eV dvValS)),
      hAssign dvOpNArgs (eAdd (eShl (eV dvTmp1) (eC 1)) (eV dvOpCkt)),
      hAssign dvOpArgs (eAdd (eV dvOpNArgs) (eV dvOpX)) ]

/-- Nonempty-graph body of `hBuildPackSt8Params` for a fixed layout bit `ℓ`. -/
noncomputable def packSt8HBody (m : ℕ) (ℓ : Bool) : MemStmt :=
  mSeqList
    [ packPost2HBuildRoleRank m ℓ,
      packSt8HSetup m ℓ,
      packSt8HFillSurv m ℓ 0,
      packSt8HFillSurv m ℓ 1,
      packSt8HFillSurv m ℓ 2,
      packSt8HFillSurv m ℓ 3,
      packSt8HFillPad m ℓ,
      hAssign dvP2 (eV dvOpCnt),
      hAssign dvTmpD (eV dvOpX),
      hAssign dvWorkA (eV dvOpCkt),
      hAssign dvWorkC (eV dvOpArgs),
      hAssign dvHeap (eAdd (eV dvOpArgs) (eMul (eV dvOpX) (eC 3))) ]

/-- Builds `fineHdrPtr` (`dvWorkA`) and `arcInPtr` (`dvWorkC`) for `canonPackSt8`
(`hBuildRefine`), setting `dvP2 := numV`, `dvTmpD := numA8`, and advancing `dvHeap`. -/
noncomputable def hBuildPackSt8Params (m : ℕ) : MemStmt :=
  hIfZero (eV dvCurNX)
    (mSeqList
      [ hAssign dvP2 (eC 0),
        hAssign dvTmpD (eC 0),
        hAssign dvWorkA (eV dvHeap),
        hAssign dvWorkC (eV dvHeap) ])
    (hIfZero (eV dvLayoutL) (packSt8HBody m false) (packSt8HBody m true))

/-- Heap-word upper bound for `hBuildPackSt8Params` (independent of `ℓ`, `ι`, and widths). -/
def packSt8HeapSz (m nX L'' : ℕ) : ℕ :=
  7 * (nX * lanePackJ (2 ^ m) * 2 ^ L'' * lanePackDPrime m)

/-- Fuel upper bound for `hBuildPackSt8Params` (independent of `ℓ`, `ι`, and widths). -/
def packSt8Cost (m nX L'' w : ℕ) : ℕ :=
  80000 * (nX * lanePackJ (2 ^ m) * 2 ^ L'' * lanePackDPrime m * lanePackDPrime m) * (w + 1) +
    2000

private def pp2_st8LoadClobs : List ℕ :=
  [dvTmp1, dvTmp2, dvTmp3, dvTmp5, dvTmp6, dvTmp7, dvTmp8, dvScore0, dvScore1]
private def pp2_st8StepClobs : List ℕ :=
  [dvJ, dvJBnd, dvTmp4, dvAux0, dvAux1] ++ pp2_st8LoadClobs
private def pp2_st8FillClobs : List ℕ :=
  [dvI, dvIBnd, dvS1VertIdx] ++ pp2_st8StepClobs
private def pp2_st8SetupClobs : List ℕ :=
  [dvOpPtr, dvOpCnt, dvOpX, dvOpCkt, dvOpNArgs, dvOpArgs, dvNewArgs, dvNewOpPtr,
   dvWireOff, dvValS, dvTmp1]

/-- Register slots clobbered by `hBuildPackSt8Params`. -/
def packSt8Clobs : List ℕ :=
  [dvHeap, dvOpPtr, dvOpCnt, dvOpX, dvOpCkt, dvOpNArgs, dvOpArgs, dvNewArgs, dvNewOpPtr,
   dvWireOff, dvValS, dvS1VertIdx, dvTmpD, dvP2, dvWorkA, dvWorkC] ++ packPost2RoleRankClobs

lemma packSt8Clobs_bounds : ∀ x ∈ packSt8Clobs, 32 ≤ x ∧ x < 300 := by decide

lemma packSt8Clobs_disjoint :
    ∀ x ∈ packSt8Clobs,
      ¬ (32 ≤ x ∧ x ≤ 48) ∧ ¬ (50 ≤ x ∧ x ≤ 62) ∧ ¬ (63 ≤ x ∧ x ≤ 75) ∧
      x ≠ 164 ∧ ¬ (200 ≤ x ∧ x ≤ 211) ∧ x ≠ 218 ∧ x ≠ 219 ∧ x ≠ 265 ∧
      ¬ (270 ≤ x ∧ x ≤ 276) ∧ x ≠ 281 := by decide

private lemma pp2_st8FillSurv_wf {Bnd m : ℕ} (ℓ : Bool) (u : Fin 4)
    (hDp : lanePackDPrime m < Bnd) : packPost2WF Bnd (packSt8HFillSurv m ℓ u) := by
  have h3968 := (packPost2_param_bounds m).1
  have hQ := (packPost2_param_bounds m).2.2.2.2.1
  have hdl := (packPost2_param_bounds m).2.2.2.2.2.2.2.2.1
  have hl := packPost2_lPar_two_mul_lt_dp m (packPost2SurvAt ℓ u)
  have hto := packPost2_typeOff_le_dp m ℓ (packPost2CanonSurvIdx ℓ (packPost2SurvAt ℓ u))
  have hso := packPost2_survEOff_le_dp m ℓ u.val (le_of_lt u.isLt)
  have hu := u.isLt
  have hrk := (packPost2RoleKind ℓ (LanePackSetup.sSrc (packPost2SurvAt ℓ u))).isLt
  have h1 : 1 < Bnd := by omega
  have hLd : packPost2WF Bnd (packSt8HLoadSurv m ℓ u) := by
    dsimp only [packSt8HLoadSurv, mSeqList]
    repeat' with_reducible apply packPost2WF_seq
    all_goals first
      | exact packPost2WF_assign (by decide) rfl rfl (by simp only [HExpr.maxConst]; omega)
      | exact packPost2HDivMod_wf (by decide) (by decide) (by decide) h1 (by omega)
  have hIn : packPost2WF Bnd (hForRange dvJ dvJBnd (eC 0) (eC (lPar m (packPost2SurvAt ℓ u)))
      (mSeqList
        [ hAssign dvTmp1 (eAdd (eV dvAux0) (eV dvJ)),
          hAssign dvTmp2 (eAdd (eV dvTmp7) (eUlt (eV dvJ) (eV dvTmp8))),
          hStore (eAdd (eV dvAux1) (eV dvJ)) (eV dvTmp1),
          hAssign dvTmp3 (eAdd (eV dvOpArgs) (eMul (eV dvTmp1) (eC 3))),
          packPost2HStore3Off dvTmp3 0 dvTmp5 dvTmp6 dvTmp2 ])) := by
    refine packPost2WF_for (by decide) (by decide) rfl rfl rfl rfl h1
      (by simp only [HExpr.maxConst]; omega) (by simp only [HExpr.maxConst]; omega) ?_
    dsimp only [mSeqList]
    repeat' with_reducible apply packPost2WF_seq
    all_goals first
      | exact packPost2WF_assign (by decide) rfl rfl (by simp only [HExpr.maxConst]; omega)
      | exact packPost2WF_store rfl rfl rfl rfl (by simp only [HExpr.maxConst]; omega)
          (by simp only [HExpr.maxConst]; omega)
      | exact packPost2HStore3Off_wf (by decide) (by decide) (by decide) (by decide) (by omega)
  refine packPost2WF_seq
    (packPost2WF_assign (by decide) rfl rfl (by simp only [HExpr.maxConst]; omega))
    (packPost2WF_for (by decide) (by decide) rfl rfl rfl rfl h1
      (by simp only [HExpr.maxConst]; omega) (by simp only [HExpr.maxConst]; omega) ?_)
  dsimp only [mSeqList]
  repeat' with_reducible apply packPost2WF_seq
  all_goals first
    | exact hLd
    | exact hIn
    | exact packPost2WF_assign (by decide) rfl rfl (by simp only [HExpr.maxConst]; omega)
    | exact packPost2WF_store rfl rfl rfl rfl (by simp only [HExpr.maxConst]; omega)
        (by simp only [HExpr.maxConst]; omega)

private lemma pp2_st8Body_wf {Bnd m : ℕ} (ℓ : Bool) (hDp : lanePackDPrime m < Bnd) :
    packPost2WF Bnd (packSt8HBody m ℓ) := by
  have h3968 := (packPost2_param_bounds m).1
  have hdQ := (packPost2_param_bounds m).2.2.2.2.2.1
  have hbits := (packPost2_param_bounds m).2.2.2.2.2.2.2.1
  have hdl := (packPost2_param_bounds m).2.2.2.2.2.2.2.2.1
  have hso := packPost2_survEOff_le_dp m ℓ 4 le_rfl
  have hpo := packPost2_padOff_le m ℓ
  have hpc : packPost2PadCount m ℓ ≤ lanePackDPrime m := Nat.sub_le _ _
  have h1 : 1 < Bnd := by omega
  have hSet : packPost2WF Bnd (packSt8HSetup m ℓ) := by
    dsimp only [packSt8HSetup, mSeqList]
    repeat' with_reducible apply packPost2WF_seq
    all_goals exact packPost2WF_assign (by decide) rfl rfl (by simp only [HExpr.maxConst]; omega)
  have hPad : packPost2WF Bnd (packSt8HFillPad m ℓ) := by
    refine packPost2WF_seq
      (packPost2WF_assign (by decide) rfl rfl (by simp only [HExpr.maxConst]; omega))
      (packPost2WF_for (by decide) (by decide) rfl rfl rfl rfl h1
        (by simp only [HExpr.maxConst]; omega) (by simp only [HExpr.maxConst]; omega) ?_)
    dsimp only [mSeqList]
    repeat' with_reducible apply packPost2WF_seq
    all_goals first
      | exact packPost2WF_assign (by decide) rfl rfl (by simp only [HExpr.maxConst]; omega)
      | exact packPost2WF_store rfl rfl rfl rfl (by simp only [HExpr.maxConst]; omega)
          (by simp only [HExpr.maxConst]; omega)
      | exact packPost2HStore3Off_wf (by decide) (by decide) (by decide) (by decide) (by omega)
  dsimp only [packSt8HBody, mSeqList]
  refine packPost2WF_seq (packPost2HBuildRoleRank_wf ℓ hDp)
    (packPost2WF_seq hSet
      (packPost2WF_seq (pp2_st8FillSurv_wf ℓ 0 hDp)
        (packPost2WF_seq (pp2_st8FillSurv_wf ℓ 1 hDp)
          (packPost2WF_seq (pp2_st8FillSurv_wf ℓ 2 hDp)
            (packPost2WF_seq (pp2_st8FillSurv_wf ℓ 3 hDp)
              (packPost2WF_seq hPad ?_))))))
  repeat' with_reducible apply packPost2WF_seq
  all_goals exact packPost2WF_assign (by decide) rfl rfl (by simp only [HExpr.maxConst]; omega)

private lemma pp2_hBuildPackSt8Params_wf {Bnd m : ℕ} (hDp : lanePackDPrime m < Bnd) :
    packPost2WF Bnd (hBuildPackSt8Params m) := by
  have h0 : 0 < Bnd := lt_of_le_of_lt (Nat.zero_le _) hDp
  refine packPost2WF_if0 rfl rfl (by simp only [HExpr.maxConst]; omega) ?_
    (packPost2WF_if0 rfl rfl (by simp only [HExpr.maxConst]; omega)
      (pp2_st8Body_wf false hDp) (pp2_st8Body_wf true hDp))
  dsimp only [mSeqList]
  repeat' with_reducible apply packPost2WF_seq
  all_goals exact packPost2WF_assign (by decide) rfl rfl (by simp only [HExpr.maxConst]; omega)

lemma hBuildPackSt8Params_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w) (m : ℕ) :
    (hBuildPackSt8Params m).AllSlotsLt (2 ^ w) :=
  (pp2_hBuildPackSt8Params_wf (Nat.lt_succ_self _)).1 w h32 h300

lemma hBuildPackSt8Params_maxConst {Bnd : ℕ} (m : ℕ) (hDp : lanePackDPrime m < Bnd) :
    (hBuildPackSt8Params m).maxConst < Bnd :=
  (pp2_hBuildPackSt8Params_wf hDp).2.1

lemma hBuildPackSt8Params_noStoreOut (m : ℕ) :
    (hBuildPackSt8Params m).NoStoreOut = true :=
  (pp2_hBuildPackSt8Params_wf (Nat.lt_succ_self _)).2.2

private def pp2_st8SurvCost (numΓ l w : ℕ) : ℕ :=
  (100 * w + 300) + (150 + numΓ * (900 * w + 5200 + (150 + l * (100 * w + 1450)) + 200))

private def pp2_st8PadCost (numZ w : ℕ) : ℕ :=
  (100 * w + 300) + (150 + numZ * (300 * w + 2910 + 200))

private lemma pp2_st8_cost_le (m nX L'' w : ℕ) (ℓ : Bool) (hnX : 0 < nX) :
    let J := lanePackJ (2 ^ m)
    let numV := nX * J * 2 ^ L''
    let numΓ := numV * (2 ^ m * lanePackQ (2 ^ m))
    let numZ := numV * packPost2PadCount m ℓ
    60 + (60 + (packPost2RoleRankCost m nX w + ((200 * w + 1710) +
      (pp2_st8SurvCost numΓ (lPar m (packPost2SurvAt ℓ 0)) w +
      (pp2_st8SurvCost numΓ (lPar m (packPost2SurvAt ℓ 1)) w +
      (pp2_st8SurvCost numΓ (lPar m (packPost2SurvAt ℓ 2)) w +
      (pp2_st8SurvCost numΓ (lPar m (packPost2SurvAt ℓ 3)) w +
      (pp2_st8PadCost numZ w + (100 * w + 540))))))))) ≤ packSt8Cost m nX L'' w := by
  intro J numV numΓ numZ
  set dp := lanePackDPrime m
  set numA8 := numV * dp
  set T := nX * J * 2 ^ L'' * dp * dp
  have hdp1 : 1 ≤ dp := packDPrime_pos m
  have hJ1 : 1 ≤ J := le_of_lt (lt_trans (by decide : 1 < 12) (packColor_twelve_lt_lanePackJ m))
  have h2L : 1 ≤ 2 ^ L'' := Nat.one_le_two_pow
  have hA8_1 : 1 ≤ numA8 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hnX hJ1) h2L) hdp1
  have hA8_T : numA8 ≤ T := Nat.le_mul_of_pos_right numA8 hdp1
  have hrr : packPost2RoleRankCost m nX w ≤ 25000 * T * (w + 1) := by
    dsimp only [packPost2RoleRankCost]
    have h1 : nX * J * dp * dp ≤ T := by
      have := Nat.mul_le_mul_right (dp * dp) (Nat.le_mul_of_pos_right (nX * J) h2L)
      nlinarith [show nX * J * (dp * dp) = nX * J * dp * dp by ring,
        show nX * J * 2 ^ L'' * (dp * dp) = T by ring]
    exact Nat.mul_le_mul_right (w + 1) (Nat.mul_le_mul_left 25000 h1)
  have hΓ_A8 : numΓ ≤ numA8 := by
    have := le_of_lt (packPost2_param_bounds m).2.2.2.2.2.1
    exact Nat.mul_le_mul_left numV this
  have hZ_A8 : numZ ≤ numA8 := Nat.mul_le_mul_left numV (Nat.sub_le _ _)
  have hsurv : ∀ u : Fin 4,
      pp2_st8SurvCost numΓ (lPar m (packPost2SurvAt ℓ u)) w ≤ 8000 * numA8 * (w + 1) := by
    intro u
    set l := lPar m (packPost2SurvAt ℓ u)
    have hl_le : l ≤ packPost2LParPref m ℓ 4 := by
      rw [← packPost2_survEOff_four]
      have h1 : l ≤ packPost2SurvEOff m ℓ (u.val + 1) := by
        rw [packPost2_survEOff_succ]; exact Nat.le_add_left _ _
      exact h1.trans (packPost2_survEOff_mono m ℓ u.isLt)
    have hΓl : numΓ * l ≤ numA8 := by
      have h1 : 2 ^ m * lanePackQ (2 ^ m) * l ≤ dp :=
        (Nat.mul_le_mul_left _ hl_le).trans (packPost2_padOff_le m ℓ)
      exact (le_of_eq (Nat.mul_assoc _ _ _)).trans (Nat.mul_le_mul_left numV h1)
    dsimp only [pp2_st8SurvCost]
    have h1 : numΓ * (900 * w + 5200 + (150 + l * (100 * w + 1450)) + 200) =
        numΓ * (900 * w + 5550) + (numΓ * l) * (100 * w + 1450) := by ring
    rw [h1]
    have ha : numΓ * (900 * w + 5550) ≤ 5550 * numA8 * (w + 1) := by nlinarith
    have hb : (numΓ * l) * (100 * w + 1450) ≤ 1450 * numA8 * (w + 1) := by nlinarith
    nlinarith
  have hpad : pp2_st8PadCost numZ w ≤ 4000 * numA8 * (w + 1) := by
    dsimp only [pp2_st8PadCost]; nlinarith
  have hs0 := hsurv 0; have hs1 := hsurv 1; have hs2 := hsurv 2; have hs3 := hsurv 3
  have hrest : 40000 * numA8 * (w + 1) ≤ 40000 * T * (w + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 40000 hA8_T)
  have hfix : 60 + 60 + (200 * w + 1710) + (100 * w + 540) ≤ 4000 * numA8 * (w + 1) := by
    nlinarith
  dsimp only [packSt8Cost]
  change 60 + (60 + (packPost2RoleRankCost m nX w + ((200 * w + 1710) +
    (pp2_st8SurvCost numΓ _ w + (pp2_st8SurvCost numΓ _ w + (pp2_st8SurvCost numΓ _ w +
    (pp2_st8SurvCost numΓ _ w + (pp2_st8PadCost numZ w + (100 * w + 540))))))))) ≤
    80000 * T * (w + 1) + 2000
  nlinarith

private lemma pp2_st8_loadSurv_spec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ} (eX : Fin nX ≃ G.X)
    (ℓ : Bool) (uf : Fin 4) {rankP aTbl numA7 : ℕ}
    (hRk300 : 300 ≤ rankP)
    (hRk_w : rankP + 3 * (nX * (G.d * lanePackJ (2 ^ P.m) * lanePackQ (2 ^ P.m))) < 2 ^ w)
    (hAt300 : 300 ≤ aTbl) (hAt_w : aTbl + 3 * numA7 < 2 ^ w)
    (hDp_w : lanePackDPrime P.m < 2 ^ w) (hL'_w : P.L' < w)
    (iγ : Fin (nX * G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m)))
    (hiγ_h : iγ.val < 2 ^ (w - 1)) (hc_lt : iγ.val * 4 + uf.val < numA7)
    {srcV dstV bw : ℕ} {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hRank : packPost2RankTblMem wm rankP P eX ℓ)
    (hA0 : wm (aTbl + 3 * (iγ.val * 4 + uf.val)) = srcV)
    (hA1 : wm (aTbl + 3 * (iγ.val * 4 + uf.val) + 1) = dstV)
    (hA2 : wm (aTbl + 3 * (iγ.val * 4 + uf.val) + 2) = bw)
    (hrI : wm dvI = iγ.val) (hrL : wm dvOpPtr = P.L')
    (hrRk : wm dvChildBase = rankP) (hrAt : wm dvNewOpPtr = aTbl) :
    let t := packPost2SurvAt ℓ uf
    let rkS := packPost2RoleKind ℓ (LanePackSetup.sSrc t)
    let l := lPar P.m t
    packPost2Spec w R A u Dc (packSt8HLoadSurv P.m ℓ uf) (700 * w + 3900) wm
      (fun w' =>
        w' dvTmp1 = packPost2KindRank P ℓ rkS (P.keyOf (packPieceEquiv P eX iγ)) ∧
        w' dvTmp2 = iγ.val * 4 + uf.val ∧
        w' dvTmp5 = srcV ∧ w' dvTmp6 = dstV ∧
        w' dvTmp7 = bw / l ∧ w' dvTmp8 = bw % l ∧
        ∀ x, 32 ≤ x → x ∉ pp2_st8LoadClobs → w' x = wm x) := by
  intro t rkS l
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have h512 := packPost2_512 hw
  have h3h : 3 < 2 ^ (w - 1) := packPost2_half_of_two_mul hw1 (lt_of_lt_of_le (by decide) h512)
  let Q := lanePackQ (2 ^ P.m)
  have hQp : 0 < Q := P.lanePackQ_pos
  have h2Q_w : 2 * Q < 2 ^ w :=
    lt_trans (packPost2_param_bounds P.m).2.2.2.2.2.2.2.2.2.2.1 hDp_w
  have hQh : Q < 2 ^ (w - 1) := packPost2_half_of_two_mul hw1 h2Q_w
  have hl0 : 0 < l := lPar_pos P.m t
  have hl2 : 2 * l ≤ 2 ^ w := le_of_lt (lt_trans (packPost2_lPar_two_mul_lt_dp P.m t) hDp_w)
  let γ := packPieceEquiv P eX iγ
  set kIdx := packPost2KeyIdx P eX (P.keyOf γ)
  have hki_eq : iγ.val % Q + Q * ((iγ.val / Q) >>> P.L') = kIdx := by
    have h := packPost2_keyIdx_of_piece P eX γ
    dsimp only [γ] at h; rw [Equiv.symm_apply_apply] at h
    rw [Nat.add_comm, Nat.mul_comm]; exact h
  have hki_lt : kIdx < nX * (G.d * lanePackJ (2 ^ P.m) * Q) :=
    (packPost2_keyIdx_lt P eX (P.keyOf γ)).trans_eq (by ring)
  have hra_w : rankP + 3 * kIdx + rkS.val < 2 ^ w :=
    packPost2_stride_off_lt hki_lt rkS.isLt hRk_w
  have hra0_w : rankP + 3 * kIdx < 2 ^ w := packPost2_lt_of_add_lt hra_w
  have hki_w : kIdx < 2 ^ w :=
    lt_of_le_of_lt (le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 3))
      (Nat.le_add_left _ rankP)) hra0_w
  have hra0_300 : 300 ≤ rankP + 3 * kIdx := packPost2_ge_add hRk300 _
  set cv := iγ.val * 4 + uf.val
  set ar := aTbl + 3 * cv
  have har_le : ar + 3 ≤ aTbl + 3 * numA7 := packPost2_stride_le hc_lt le_rfl
  have har300 : 300 ≤ ar := packPost2_ge_add hAt300 _
  have har2_w : ar + 2 < 2 ^ w := packPost2_off_lt_w (by decide) har_le hAt_w
  have har1_w : ar + 1 < 2 ^ w := packPost2_off_lt_w (by decide) har_le hAt_w
  have har0_w : ar < 2 ^ w := packPost2_lt_of_add_lt har1_w
  have hcv_w : cv < 2 ^ w :=
    lt_of_le_of_lt (le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 3))
      (Nat.le_add_left _ aTbl)) har0_w
  have hcost : (100 * w + 200) + ((100 * w + 200) + (150 + ((100 * w + 300) +
      ((100 * w + 300) + (150 + (150 + (150 + ((100 * w + 300) +
        (100 + (150 + (150 + (200 * w + 1600)))))))))))) ≤ 700 * w + 3900 :=
    le_of_eq (by ring)
  refine packPost2_spec_seq_le hw1 hcost hwm
    (packPost2_aModC hw dvTmp1 dvI Q (by decide) hwm hrI hiγ_h hQp (le_of_lt h2Q_w)) ?_
  intro w1 hw1' ⟨v1, f1⟩
  refine packPost2_spec_seq hw1 hw1'
    (packPost2_aDivC hw dvTmp2 dvI Q (by decide) hw1'
      ((f1 dvI (by decide) (by decide)).trans hrI) hiγ_h hQp (le_of_lt h2Q_w)) ?_
  intro w2 hw2' ⟨v2, f2⟩
  have h2 : ∀ x, 32 ≤ x → x ∉ pp2_st8LoadClobs → w2 x = wm x := fun x hx hn =>
    (f2 x hx (packPost2_ne_of_notMem (by decide) hn)).trans
      (f1 x hx (packPost2_ne_of_notMem (by decide) hn))
  refine packPost2_spec_seq hw1 hw2'
    (packPost2_aShrV hw dvTmp2 dvTmp2 dvOpPtr (by decide) (by decide) hw2' v2
      ((h2 dvOpPtr (by decide) (by decide)).trans hrL) hL'_w) ?_
  intro w3 hw3' ⟨v3, f3⟩; have h3 := packPost2_fr_step h2 f3 (by decide)
  refine packPost2_spec_seq hw1 hw3'
    (packPost2_aAddMulC hw dvTmp1 dvTmp1 dvTmp2 Q (by decide) (by decide) hw3'
      ((f3 dvTmp1 (by decide) (by decide)).trans ((f2 dvTmp1 (by decide) (by decide)).trans v1))
      v3 hQh (hki_eq.symm ▸ hki_w)) ?_
  intro w4 hw4' ⟨v4, f4⟩; rw [hki_eq] at v4; have h4 := packPost2_fr_step h3 f4 (by decide)
  refine packPost2_spec_seq hw1 hw4'
    (packPost2_aAddMulC hw dvTmp1 dvChildBase dvTmp1 3 (by decide) (by decide) hw4'
      ((h4 dvChildBase (by decide) (by decide)).trans hrRk) v4 h3h hra0_w) ?_
  intro w5 hw5' ⟨v5, f5⟩; have h5 := packPost2_fr_step h4 f5 (by decide)
  refine packPost2_spec_seq hw1 hw5'
    (packPost2_aLoadAddC hw dvTmp1 dvTmp1 rkS.val (by decide) hw5' v5
      (packPost2_ge32 hra0_300) hra_w
      ((packPost2_fr_cl_heap h5 (by decide) (packPost2_ge_add hra0_300 _)).trans
        (hRank (P.keyOf γ) rkS))) ?_
  intro w6 hw6' ⟨v6, f6⟩; have h6 := packPost2_fr_step h5 f6 (by decide)
  refine packPost2_spec_seq hw1 hw6'
    (packPost2_aShlC hw dvTmp2 dvI 2 (by decide) hw6'
      ((h6 dvI (by decide) (by decide)).trans hrI) (lt_of_lt_of_le (by decide) hw)
      (packPost2_lt_of_add_lt hcv_w)) ?_
  intro w7 hw7' ⟨v7, f7⟩; have h7 := packPost2_fr_step h6 f7 (by decide)
  refine packPost2_spec_seq hw1 hw7'
    (packPost2_aAddC hw dvTmp2 dvTmp2 uf.val (by decide) hw7' v7 hcv_w) ?_
  intro w8 hw8' ⟨v8, f8⟩; have h8 := packPost2_fr_step h7 f8 (by decide)
  refine packPost2_spec_seq hw1 hw8'
    (packPost2_aAddMulC hw dvTmp3 dvNewOpPtr dvTmp2 3 (by decide) (by decide) hw8'
      ((h8 dvNewOpPtr (by decide) (by decide)).trans hrAt) v8 h3h har0_w) ?_
  intro w9 hw9' ⟨v9, f9⟩; have h9 := packPost2_fr_step h8 f9 (by decide)
  refine packPost2_spec_seq hw1 hw9'
    (packPost2_aLoadV hw dvTmp5 dvTmp3 (by decide) hw9' v9 (packPost2_ge32 har300)
      ((packPost2_fr_cl_heap h9 (by decide) har300).trans hA0)) ?_
  intro w10 hw10' ⟨v10, f10⟩; have h10 := packPost2_fr_step h9 f10 (by decide)
  refine packPost2_spec_seq hw1 hw10'
    (packPost2_aLoadAddC hw dvTmp6 dvTmp3 1 (by decide) hw10'
      ((f10 dvTmp3 (by decide) (by decide)).trans v9) (packPost2_ge32 har300) har1_w
      ((packPost2_fr_cl_heap h10 (by decide) (packPost2_ge_add har300 1)).trans hA1)) ?_
  intro w11 hw11' ⟨v11, f11⟩; have h11 := packPost2_fr_step h10 f11 (by decide)
  refine packPost2_spec_seq hw1 hw11'
    (packPost2_aLoadAddC hw dvTmp7 dvTmp3 2 (by decide) hw11'
      ((f11 dvTmp3 (by decide) (by decide)).trans ((f10 dvTmp3 (by decide) (by decide)).trans v9))
      (packPost2_ge32 har300) har2_w
      ((packPost2_fr_cl_heap h11 (by decide) (packPost2_ge_add har300 2)).trans hA2)) ?_
  intro w12 hw12' ⟨v12, f12⟩; have h12 := packPost2_fr_step h11 f12 (by decide)
  refine packPost2_spec_mono le_rfl
    (packPost2HDivMod_spec hw l dvTmp7 dvTmp7 dvTmp8 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      hw12' v12 hl0 hl2) ?_
  intro w13 ⟨vq, vr, f13⟩
  have h13_8 : ∀ s, 32 ≤ s →
      s ∉ ([dvTmp3, dvTmp5, dvTmp6, dvTmp7, dvTmp8, dvScore0, dvScore1] : List ℕ) →
      w13 s = w8 s := fun s hs hn =>
    (f13 s hs (packPost2_notMem_sub (by decide) hn)).trans
      ((f12 s hs (packPost2_ne_of_notMem (by decide) hn)).trans
        ((f11 s hs (packPost2_ne_of_notMem (by decide) hn)).trans
          ((f10 s hs (packPost2_ne_of_notMem (by decide) hn)).trans
            (f9 s hs (packPost2_ne_of_notMem (by decide) hn)))))
  exact ⟨(h13_8 dvTmp1 (by decide) (by decide)).trans
      ((f8 dvTmp1 (by decide) (by decide)).trans ((f7 dvTmp1 (by decide) (by decide)).trans v6)),
    (h13_8 dvTmp2 (by decide) (by decide)).trans v8,
    (f13 dvTmp5 (by decide) (by decide)).trans ((f12 dvTmp5 (by decide) (by decide)).trans
      ((f11 dvTmp5 (by decide) (by decide)).trans v10)),
    (f13 dvTmp6 (by decide) (by decide)).trans ((f12 dvTmp6 (by decide) (by decide)).trans v11),
    vq, vr,
    fun x hx hn => (f13 x hx (packPost2_notMem_sub (by decide) hn)).trans (h12 x hx hn)⟩

private lemma pp2_st8_survInner_spec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {l fP e0 aiP numA8 srcV dstV bw : ℕ} (hl0 : 0 < l) (hl_w : l < 2 ^ w)
    (hfP300 : 300 ≤ fP) (hfP_ai : fP + l ≤ aiP) (he0_le : e0 + l ≤ numA8)
    (hAi_w : aiP + 3 * numA8 < 2 ^ w) (hbw_w : bw < 2 ^ w)
    {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hrE0 : wm dvAux0 = e0) (hrFP : wm dvAux1 = fP) (hrAi : wm dvOpArgs = aiP)
    (hrS : wm dvTmp5 = srcV) (hrD : wm dvTmp6 = dstV)
    (hrQ : wm dvTmp7 = bw / l) (hrR : wm dvTmp8 = bw % l) :
    let inCl : List ℕ := [dvJ, dvJBnd, dvTmp1, dvTmp2, dvTmp3]
    packPost2Spec w R A u Dc
      (hForRange dvJ dvJBnd (eC 0) (eC l)
        (mSeqList
          [ hAssign dvTmp1 (eAdd (eV dvAux0) (eV dvJ)),
            hAssign dvTmp2 (eAdd (eV dvTmp7) (eUlt (eV dvJ) (eV dvTmp8))),
            hStore (eAdd (eV dvAux1) (eV dvJ)) (eV dvTmp1),
            hAssign dvTmp3 (eAdd (eV dvOpArgs) (eMul (eV dvTmp1) (eC 3))),
            packPost2HStore3Off dvTmp3 0 dvTmp5 dvTmp6 dvTmp2 ]))
      (150 + l * (100 * w + 1450)) wm
      (fun w' =>
        (∀ j : Fin l,
          w' (fP + j.val) = e0 + j.val ∧
          w' (aiP + 3 * (e0 + j.val)) = srcV ∧
          w' (aiP + 3 * (e0 + j.val) + 1) = dstV ∧
          w' (aiP + 3 * (e0 + j.val) + 2) = Compression.nearlyEqualSplit bw l j) ∧
        ∀ x, 32 ≤ x → x ∉ inCl →
          (x < fP ∨ fP + l ≤ x) →
          (∀ j : Fin l, x < aiP + 3 * (e0 + j.val) ∨ aiP + 3 * (e0 + j.val) + 3 ≤ x) →
          w' x = wm x) := by
  intro inCl
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have h512 := packPost2_512 hw
  have h3h : 3 < 2 ^ (w - 1) := packPost2_half_of_two_mul hw1 (lt_of_lt_of_le (by decide) h512)
  have hai300 : 300 ≤ aiP := le_trans hfP300 (packPost2_le_of_add_le hfP_ai)
  have hai_lt_w : aiP < 2 ^ w := packPost2_lt_of_add_lt hAi_w
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun ji wj =>
    (∀ j : Fin l, j.val < ji →
      wj (fP + j.val) = e0 + j.val ∧
      wj (aiP + 3 * (e0 + j.val)) = srcV ∧
      wj (aiP + 3 * (e0 + j.val) + 1) = dstV ∧
      wj (aiP + 3 * (e0 + j.val) + 2) = Compression.nearlyEqualSplit bw l j) ∧
    ∀ x, 32 ≤ x → x ∉ inCl → (x < fP ∨ fP + l ≤ x) →
      (∀ j : Fin l, x < aiP + 3 * (e0 + j.val) ∨ aiP + 3 * (e0 + j.val) + 3 ≤ x) →
      wj x = wm x
  refine packPost2_spec_mono (le_of_eq (by ring))
    (packPost2_spec_for0_c hw dvJ dvJBnd l (by decide) (by decide) (by decide)
      (stepC := 100 * w + 1250) hwm hl_w Inv ?_ ?_ ?_) ?_
  · intro ji a b hf ⟨a1, a2⟩
    refine ⟨fun j hj => ?_, fun x hx hn h1 h2 =>
      (hf x hx (packPost2_ne_of_notMem (by decide) hn)
        (packPost2_ne_of_notMem (by decide) hn)).trans (a2 x hx hn h1 h2)⟩
    obtain ⟨r0, r1, r2, r3⟩ := a1 j hj
    have hh : ∀ x, 300 ≤ x → b x = a x :=
      fun _ hx => packPost2_fr2_heap hf (by decide) (by decide) hx
    have he300 : 300 ≤ aiP + 3 * (e0 + j.val) := packPost2_ge_add hai300 _
    exact ⟨(hh _ (packPost2_ge_add hfP300 _)).trans r0, (hh _ he300).trans r1,
      (hh _ (packPost2_ge_add he300 1)).trans r2, (hh _ (packPost2_ge_add he300 2)).trans r3⟩
  · exact ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ _ _ _ _ => rfl⟩
  · intro ji hji wj hwj hxj hbj ⟨jok, jfr⟩
    have hjr : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ inCl → wj s = wm s := fun s hs hn =>
      jfr s hs.1 hn (Or.inl (packPost2_lt300 hs.2 hfP300))
        (fun _ => Or.inl (packPost2_lt300 hs.2 (packPost2_ge_add hai300 _)))
    have he_lt : e0 + ji < numA8 := packPost2_off_lt hji he0_le
    set ap := aiP + 3 * (e0 + ji)
    have hap300 : 300 ≤ ap := packPost2_ge_add hai300 _
    have hap2_w : ap + 2 < 2 ^ w := packPost2_stride_off_lt he_lt (by decide) hAi_w
    have hap0_w : ap < 2 ^ w := packPost2_lt_of_add_lt hap2_w
    have he_w : e0 + ji < 2 ^ w :=
      lt_of_le_of_lt (le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 3))
        (Nat.le_add_left _ aiP)) hap0_w
    have hfj_ai : fP + ji < aiP := packPost2_off_lt hji hfP_ai
    have hfj300 : 300 ≤ fP + ji := packPost2_ge_add hfP300 ji
    have hwj_w : bw / l + (if ji < bw % l then 1 else 0) < 2 ^ w :=
      lt_of_le_of_lt (pp2_nearlyEqualSplit_le hl0) hbw_w
    have hcost : 150 + (200 + (150 + ((100 * w + 300) + 450))) ≤ 100 * w + 1250 :=
      le_of_eq (by ring)
    refine packPost2_spec_seq_le hw1 hcost hwj
      (packPost2_aAddV hw dvTmp1 dvAux0 dvJ (by decide) (by decide) hwj
        ((hjr dvAux0 (by decide) (by decide)).trans hrE0) hxj he_w) ?_
    intro w1 hw1' ⟨v1, f1⟩
    refine packPost2_spec_seq hw1 hw1'
      (pp2_aAddUlt hw dvTmp2 dvTmp7 dvJ dvTmp8 (by decide) (by decide) (by decide) hw1'
        ((f1 dvTmp7 (by decide) (by decide)).trans ((hjr dvTmp7 (by decide) (by decide)).trans hrQ))
        ((f1 dvJ (by decide) (by decide)).trans hxj)
        ((f1 dvTmp8 (by decide) (by decide)).trans ((hjr dvTmp8 (by decide) (by decide)).trans hrR))
        hwj_w) ?_
    intro w2 hw2' ⟨v2, f2⟩
    have h2 : ∀ s, 32 ≤ s → s ≠ dvTmp1 → s ≠ dvTmp2 → w2 s = wj s :=
      fun s hs h1 h2 => (f2 s hs h2).trans (f1 s hs h1)
    have he2 : w2 dvTmp1 = e0 + ji := (f2 dvTmp1 (by decide) (by decide)).trans v1
    refine packPost2_spec_seq hw1 hw2'
      (packPost2_sAddVV hw dvAux1 dvJ dvTmp1 (by decide) (by decide) (by decide) hw2'
        ((h2 dvAux1 (by decide) (by decide) (by decide)).trans
          ((hjr dvAux1 (by decide) (by decide)).trans hrFP))
        ((h2 dvJ (by decide) (by decide) (by decide)).trans hxj)
        (lt_trans hfj_ai hai_lt_w) he2) ?_
    intro w3 hw3' ⟨sf, f3⟩
    refine packPost2_spec_seq hw1 hw3'
      (packPost2_aAddMulC hw dvTmp3 dvOpArgs dvTmp1 3 (by decide) (by decide) hw3'
        ((packPost2_fr_reg f3 hfj300 (by decide)).trans
          ((h2 dvOpArgs (by decide) (by decide) (by decide)).trans
            ((hjr dvOpArgs (by decide) (by decide)).trans hrAi)))
        ((packPost2_fr_reg f3 hfj300 (by decide)).trans he2) h3h hap0_w) ?_
    intro w4 hw4' ⟨v4, f4⟩
    have h4r : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ ([dvTmp1, dvTmp2, dvTmp3] : List ℕ) → w4 s = wj s :=
      fun s hs hn => (f4 s hs.1 (packPost2_ne_of_notMem (by decide) hn)).trans
        ((packPost2_fr_reg f3 hfj300 hs).trans
          (h2 s hs.1 (packPost2_ne_of_notMem (by decide) hn)
            (packPost2_ne_of_notMem (by decide) hn)))
    refine packPost2_spec_mono le_rfl
      (packPost2HStore3Off_spec hw dvTmp3 0 dvTmp5 dvTmp6 dvTmp2 (by decide) (by decide)
        (by decide) (by decide) hw4' v4
        ((h4r dvTmp5 (by decide) (by decide)).trans
          ((hjr dvTmp5 (by decide) (by decide)).trans hrS))
        ((h4r dvTmp6 (by decide) (by decide)).trans
          ((hjr dvTmp6 (by decide) (by decide)).trans hrD))
        ((f4 dvTmp2 (by decide) (by decide)).trans
          ((packPost2_fr_reg f3 hfj300 (by decide)).trans v2))
        hap300 (by rw [Nat.add_zero]; exact hap2_w)) ?_
    intro w5 ⟨s0, s1, s2, f5⟩
    simp only [Nat.add_zero] at s0 s1 s2 f5
    have hkeep : ∀ x, 300 ≤ x → x ≠ fP + ji → (x < ap ∨ ap + 3 ≤ x) → w5 x = wj x :=
      fun x hx hn hrg => (f5 x (packPost2_ge32 hx) hrg).trans
        ((packPost2_fr_heap f4 (by decide) hx).trans
          ((f3 x (packPost2_ge32 hx) hn).trans
            (packPost2_fr2_heap h2 (by decide) (by decide) hx)))
    refine ⟨(packPost2_fr_rg_reg f5 hap300 (by decide)).trans
        ((h4r dvJ (by decide) (by decide)).trans hxj),
      (packPost2_fr_rg_reg f5 hap300 (by decide)).trans
        ((h4r dvJBnd (by decide) (by decide)).trans hbj),
      fun j hj => ?_, fun x hx hn h1 h2' => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · obtain ⟨r0, r1, r2, r3⟩ := jok j hlt
        have hfj' : fP + j.val < ap :=
          lt_of_lt_of_le (packPost2_off_lt j.isLt hfP_ai) (Nat.le_add_right _ _)
        have hne_e : e0 + j.val ≠ e0 + ji := fun h => Nat.ne_of_lt hlt (Nat.add_left_cancel h)
        have ha_k : ∀ r, r < 3 → w5 (aiP + 3 * (e0 + j.val) + r) =
            wj (aiP + 3 * (e0 + j.val) + r) := fun r hr =>
          hkeep _ (packPost2_ge_add (packPost2_ge_add hai300 _) r)
            (Nat.ne_of_gt (lt_of_lt_of_le hfj_ai
              (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
            (packPost2_stride_disj hne_e (Nat.le_add_right _ _) (Nat.add_lt_add_left hr _))
        exact ⟨(hkeep _ (packPost2_ge_add hfP300 _)
            (Nat.ne_of_lt (Nat.add_lt_add_left hlt fP)) (Or.inl hfj')).trans r0,
          (Nat.add_zero _ ▸ ha_k 0 (by decide)).trans r1,
          (ha_k 1 (by decide)).trans r2, (ha_k 2 (by decide)).trans r3⟩
      · have : j = ⟨ji, hji⟩ := Fin.ext heq; subst this
        have hsf' : w5 (fP + ji) = e0 + ji :=
          (f5 _ (packPost2_ge32 hfj300)
            (Or.inl (lt_of_lt_of_le hfj_ai (Nat.le_add_right _ _)))).trans
            ((packPost2_fr_heap f4 (by decide) hfj300).trans sf)
        exact ⟨hsf', s0, s1, s2⟩
    · exact (f5 x hx (h2' ⟨ji, hji⟩)).trans
        ((f4 x hx (packPost2_ne_of_notMem (by decide) hn)).trans
          ((f3 x hx (packPost2_ne_of_rg (Nat.le_add_right _ _)
            (Nat.add_lt_add_left hji fP) h1)).trans
            ((h2 x hx (packPost2_ne_of_notMem (by decide) hn)
              (packPost2_ne_of_notMem (by decide) hn)).trans (jfr x hx hn h1 h2'))))
  · intro w' ⟨hok, hfr⟩; exact ⟨fun j => hok j j.isLt, hfr⟩

private lemma pp2_st8_survStep_spec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ} (eX : Fin nX ≃ G.X)
    (hφ : P.PhiGood) (hc : P.RoleCounts) {C₀ : ℝ}
    (Rz : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)
    (S : LaneState G) (ι : CanonPackIdx P Rz S) (ℓ : Bool) (uf : Fin 4)
    {numA6 : ℕ}
    (cA6 : Fin numA6 ≃ ((canonPhase3 P Rz S ι).shape.mergeShape (canonLayoutHost P S ℓ)).Arc)
    (hA6_eq : numA6 =
      nX * G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) * 4)
    (iγ : Fin (nX * G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m)))
    (hcA6 : (cA6 ⟨iγ.val * 4 + uf.val,
        (packPost2_mul_add_lt iγ.isLt uf.isLt).trans_eq hA6_eq.symm⟩).1 =
      canonSupArc P Rz S ι (packPieceEquiv P eX iγ) (packPost2SurvAt ℓ uf))
    {rankP aTbl fhP fdBase aiP : ℕ}
    (hRk300 : 300 ≤ rankP)
    (hRk_w : rankP + 3 * (nX * (G.d * lanePackJ (2 ^ P.m) * lanePackQ (2 ^ P.m))) < 2 ^ w)
    (hAt300 : 300 ≤ aTbl)
    (hAt_w : aTbl + 3 * (numA6 + nX * lanePackJ (2 ^ P.m) * P.padCount ℓ * 2 ^ P.L') < 2 ^ w)
    (hFh300 : 300 ≤ fhP)
    (hFhFd : fhP + 2 * (numA6 + nX * lanePackJ (2 ^ P.m) * P.padCount ℓ * 2 ^ P.L') ≤ fdBase)
    (hFdAi : fdBase + lPar P.m (packPost2SurvAt ℓ uf) *
      (nX * G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m)) ≤ aiP)
    (hAi_w : aiP + 3 * (nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackDPrime P.m) < 2 ^ w)
    (hDp_w : lanePackDPrime P.m < 2 ^ w) (hL'_w : P.L' < w) (hdl_w : packPost2DpLog P.m < w)
    (hiγ_h : iγ.val < 2 ^ (w - 1))
    {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hRank : packPost2RankTblMem wm rankP P eX ℓ)
    (hAT : let cV6 := packNewPosEquiv P eX
      let cA7 := padZeroArcEquiv cA6 (packPadZEquiv P eX ℓ)
      let sh7 := (canonPhase4Pad P Rz S ι ℓ).shape
      ∀ c, wm (aTbl + 3 * c.val) = (cV6.symm (sh7.src (cA7 c))).val ∧
        wm (aTbl + 3 * c.val + 1) = (cV6.symm (sh7.dst (cA7 c))).val ∧
        wm (aTbl + 3 * c.val + 2) = sh7.b (cA7 c))
    (hrI : wm dvI = iγ.val) (hrL : wm dvOpPtr = P.L')
    (hrRk : wm dvChildBase = rankP) (hrAt : wm dvNewOpPtr = aTbl)
    (hrFh : wm dvOpCkt = fhP) (hrFb : wm dvS1VertIdx = fdBase) (hrAi : wm dvOpArgs = aiP) :
    let t := packPost2SurvAt ℓ uf; let l := lPar P.m t
    let tOff := packPost2TypeOff P.m ℓ (packPost2CanonSurvIdx ℓ t)
    let cV6 := packNewPosEquiv P eX
    let cA7 := padZeroArcEquiv cA6 (packPadZEquiv P eX ℓ)
    let cA8 := packPackedArcEquiv P eX hφ hc ℓ
    let sh7 := (canonPhase4Pad P Rz S ι ℓ).shape
    let sh8 := sh7.refineShape (canonPackArc P Rz hφ hc S ι ℓ) (canonPackWidth P Rz hφ hc S ι ℓ)
    let fineList := refineFineList (sh := sh7) (canonPhase5Fine P Rz hφ hc S ι ℓ) cA7 cA8
    let owner := fun e => cA7.symm (canonPackArc P Rz hφ hc S ι ℓ (cA8 e))
    let c : Fin (numA6 + nX * lanePackJ (2 ^ P.m) * P.padCount ℓ * 2 ^ P.L') :=
      ⟨iγ.val * 4 + uf.val, lt_of_lt_of_le
        ((packPost2_mul_add_lt iγ.isLt uf.isLt).trans_eq hA6_eq.symm) (Nat.le_add_right _ _)⟩
    let fP := fdBase + l * iγ.val
    packPost2Spec w R A u Dc
      (mSeqList
        [ packSt8HLoadSurv P.m ℓ uf,
          hAssign dvTmp1 (eMul (eV dvTmp1) (eC l)),
          hAssign dvTmp1 (eAdd (eV dvTmp1) (eC tOff)),
          hAssign dvAux0 (eAdd (eShl (eV dvTmp5) (eC (packPost2DpLog P.m))) (eV dvTmp1)),
          hAssign dvAux1 (eAdd (eV dvS1VertIdx) (eMul (eV dvI) (eC l))),
          hAssign dvTmp3 (eAdd (eShl (eV dvTmp2) (eC 1)) (eV dvOpCkt)),
          hStore (eV dvTmp3) (eV dvAux1),
          hStore (eAdd (eV dvTmp3) (eC 1)) (eC l),
          hForRange dvJ dvJBnd (eC 0) (eC l)
            (mSeqList
              [ hAssign dvTmp1 (eAdd (eV dvAux0) (eV dvJ)),
                hAssign dvTmp2 (eAdd (eV dvTmp7) (eUlt (eV dvJ) (eV dvTmp8))),
                hStore (eAdd (eV dvAux1) (eV dvJ)) (eV dvTmp1),
                hAssign dvTmp3 (eAdd (eV dvOpArgs) (eMul (eV dvTmp1) (eC 3))),
                packPost2HStore3Off dvTmp3 0 dvTmp5 dvTmp6 dvTmp2 ]) ])
      (900 * w + 5200 + (150 + l * (100 * w + 1450))) wm
      (fun w' => pp2_st8CoarseOK (sh8 := sh8) w' fhP fP (fP + l) aiP cV6 cA8 fineList c ∧
        ∀ x, 32 ≤ x → x ∉ pp2_st8StepClobs →
          pp2_st8Safe fhP fP (fP + l) aiP owner (· = c) x → w' x = wm x) := by
  intro t l tOff cV6 cA7 cA8 sh7 sh8 fineList owner c fP
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have hl0 : 0 < l := lPar_pos P.m t
  have h2l_w : 2 * l < 2 ^ w := lt_trans (packPost2_lPar_two_mul_lt_dp P.m t) hDp_w
  have hlh : l < 2 ^ (w - 1) := packPost2_half_of_two_mul hw1 h2l_w
  have hlw : l < 2 ^ w := lt_of_le_of_lt (Nat.le_mul_of_pos_left l (by decide : 0 < 2)) h2l_w
  let γ := packPieceEquiv P eX iγ
  let p := packPost2CanonSurvIdx ℓ t
  let rkS := packPost2RoleKind ℓ (LanePackSetup.sSrc t)
  have ht_mem : t ∈ survSet ℓ := packPost2_survAt_mem ℓ uf
  have he_ext : canonLayoutHost P S ℓ ((canonPhase3 P Rz S ι).src (canonSupArc P Rz S ι γ t)) ≠
      canonLayoutHost P S ℓ ((canonPhase3 P Rz S ι).dst (canonSupArc P Rz S ι γ t)) :=
    (canonPhase3_ext_iff P Rz hφ S ι ℓ γ t).mpr ht_mem
  have hcA7_eq : cA7 c = canonSupPadArc P Rz S ι ℓ γ t he_ext := by
    have h1 := padZeroArcEquiv_apply_lt cA6 (packPadZEquiv P eX ℓ)
      ⟨iγ.val * 4 + uf.val, (packPost2_mul_add_lt iγ.isLt uf.isLt).trans_eq hA6_eq.symm⟩
    exact h1.trans (congrArg Sum.inl (Subtype.ext hcA6))
  have hfl_len : (fineList c).length = l :=
    (refineFineList_length (sh := sh7) _ cA7 cA8 c).trans
      ((congrArg (fun x => (canonPhase5Fine P Rz hφ hc S ι ℓ x).length) hcA7_eq).trans
        (pp2_st8_fine_surv_len P hφ hc Rz S ι ℓ γ t he_ext))
  obtain ⟨hA0, hA1, hA2⟩ := hAT c
  let srcV := (cV6.symm (sh7.src (cA7 c))).val
  let dstV := (cV6.symm (sh7.dst (cA7 c))).val
  let bw := sh7.b (cA7 c)
  have hbw_w : bw < 2 ^ w := lt_of_eq_of_lt hA2.symm (hwm _)
  let rOut := packPost2KindRank P ℓ rkS (P.keyOf γ)
  let e0 := srcV * lanePackDPrime P.m + (tOff + rOut * l)
  let numA8 := nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackDPrime P.m
  have hfine_j : ∀ j : Fin l,
      let e := (fineList c)[j.val]'(j.isLt.trans_eq hfl_len.symm)
      e.val = e0 + j.val ∧
      canonPackWidth P Rz hφ hc S ι ℓ (cA8 e) = Compression.nearlyEqualSplit bw l j := by
    intro j
    have hjf : j.val < (fineList c).length := j.isLt.trans_eq hfl_len.symm
    obtain ⟨hj', hev, hwd⟩ := packPost2_st8_fine_surv_entry P eX hφ hc Rz S ι ℓ γ t he_ext j
    have hg := refineFineList_getElem (sh := sh7) (canonPhase5Fine P Rz hφ hc S ι ℓ) cA7 cA8
      c j.val hjf
    have hfe : cA8 ((fineList c)[j.val]'hjf) =
        ((canonPhase5Fine P Rz hφ hc S ι ℓ (canonSupPadArc P Rz S ι ℓ γ t he_ext))[j.val]'hj').1 :=
      hg.trans (by
        have aux : ∀ (x : sh7.Arc) (_ : x = canonSupPadArc P Rz S ι ℓ γ t he_ext)
            (hx : j.val < (canonPhase5Fine P Rz hφ hc S ι ℓ x).length),
            ((canonPhase5Fine P Rz hφ hc S ι ℓ x)[j.val]'hx).1 =
            ((canonPhase5Fine P Rz hφ hc S ι ℓ
              (canonSupPadArc P Rz S ι ℓ γ t he_ext))[j.val]'hj').1 := by
          intro x heq _; subst heq; rfl
        exact aux (cA7 c) hcA7_eq _)
    refine ⟨?_, ?_⟩
    · have h1 : ((fineList c)[j.val]'hjf).val =
          (cA8.symm (cA8 ((fineList c)[j.val]'hjf))).val := by
        rw [Equiv.symm_apply_apply]
      rw [h1, hfe]
      refine hev.trans ?_
      rw [show (canonPhase4Pad P Rz S ι ℓ).src (canonSupPadArc P Rz S ι ℓ γ t he_ext) =
          sh7.src (cA7 c) from congrArg sh7.src hcA7_eq.symm]
      exact (Nat.add_assoc (srcV * lanePackDPrime P.m) (tOff + rOut * l) j.val).symm
    · rw [hfe]
      exact hwd.trans (congrArg (fun x =>
        Compression.nearlyEqualSplit ((canonPhase4Pad P Rz S ι ℓ).b x) l j) hcA7_eq.symm)
  have he0_le : e0 + l ≤ numA8 := by
    have hlast := (hfine_j ⟨l - 1, Nat.sub_lt hl0 Nat.one_pos⟩).1
    have hlt : e0 + (l - 1) < numA8 := hlast ▸ Fin.isLt _
    have : e0 + (l - 1) + 1 = e0 + l := by rw [Nat.add_assoc, Nat.sub_add_cancel hl0]
    exact this ▸ hlt
  have hA8_w : numA8 < 2 ^ w :=
    lt_of_le_of_lt (le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 3))
      (Nat.le_add_left _ aiP)) hAi_w
  have he0_w : e0 < 2 ^ w := lt_of_le_of_lt (packPost2_le_of_add_le he0_le) hA8_w
  have hsl_w : tOff + rOut * l < 2 ^ w := lt_of_le_of_lt (Nat.le_add_left _ _) he0_w
  have hrl_w : rOut * l < 2 ^ w := lt_of_le_of_lt (Nat.le_add_left _ _) hsl_w
  have hfP_ai : fP + l ≤ aiP := packPost2_stride_le iγ.isLt hFdAi
  have hFd300 : 300 ≤ fdBase := le_trans hFh300 (packPost2_le_of_add_le hFhFd)
  have hfP300 : 300 ≤ fP := packPost2_ge_add hFd300 _
  have hai_lt_w : aiP < 2 ^ w := packPost2_lt_of_add_lt hAi_w
  have hfP_w : fP < 2 ^ w := lt_of_le_of_lt (packPost2_le_of_add_le hfP_ai) hai_lt_w
  set hp := fhP + 2 * c.val
  have hhp_le : hp + 2 ≤ fdBase := packPost2_stride_le c.isLt hFhFd
  have hhp300 : 300 ≤ hp := packPost2_ge_add hFh300 _
  have hhp1_fd : hp + 1 < fdBase := packPost2_off_lt (by decide) hhp_le
  have hhp1_w : hp + 1 < 2 ^ w :=
    lt_of_lt_of_le hhp1_fd (le_trans (Nat.le_add_right _ _) (le_of_lt hfP_w))
  have hhp_eq : c.val * 2 ^ 1 + fhP = hp := by rw [pow_one]; dsimp only [hp]; ring
  have hcost : (700 * w + 3900) + ((100 * w + 200) + (150 + (200 + ((100 * w + 300) +
      (200 + (100 + (150 + (150 + l * (100 * w + 1450))))))))) ≤
      900 * w + 5200 + (150 + l * (100 * w + 1450)) := le_of_eq (by ring)
  refine packPost2_spec_seq_le hw1 hcost hwm
    (pp2_st8_loadSurv_spec hw P eX ℓ uf hRk300 hRk_w hAt300 hAt_w hDp_w hL'_w iγ hiγ_h c.isLt
      hwm hRank hA0 hA1 hA2 hrI hrL hrRk hrAt) ?_
  intro w1 hw1' ⟨vr, vc, vs, vd, vq, vrm, f1⟩
  refine packPost2_spec_seq hw1 hw1'
    (packPost2_aMulC hw dvTmp1 dvTmp1 l (by decide) hw1' vr hlh hrl_w) ?_
  intro w2 hw2' ⟨v2, f2⟩
  refine packPost2_spec_seq hw1 hw2'
    (packPost2_aAddC hw dvTmp1 dvTmp1 tOff (by decide) hw2' v2
      (Nat.add_comm tOff (rOut * l) ▸ hsl_w)) ?_
  intro w3 hw3' ⟨v3, f3⟩; rw [Nat.add_comm] at v3
  have h3_1 : ∀ s, 32 ≤ s → s ≠ dvTmp1 → w3 s = w1 s :=
    fun s hs h => (f3 s hs h).trans (f2 s hs h)
  refine packPost2_spec_seq hw1 hw3'
    (packPost2_aShlAdd hw dvAux0 dvTmp5 (packPost2DpLog P.m) dvTmp1 (by decide) (by decide) hw3'
      ((h3_1 dvTmp5 (by decide) (by decide)).trans vs) v3 hdl_w
      (by rw [packPost2_two_pow_dplog]; exact he0_w)) ?_
  intro w4 hw4' ⟨v4, f4⟩; rw [packPost2_two_pow_dplog] at v4
  have h4_1 : ∀ s, 32 ≤ s → s ∉ ([dvTmp1, dvAux0] : List ℕ) → w4 s = w1 s := fun s hs hn =>
    (f4 s hs (packPost2_ne_of_notMem (by decide) hn)).trans
      (h3_1 s hs (packPost2_ne_of_notMem (by decide) hn))
  refine packPost2_spec_seq hw1 hw4'
    (packPost2_aAddMulC hw dvAux1 dvS1VertIdx dvI l (by decide) (by decide) hw4'
      ((h4_1 dvS1VertIdx (by decide) (by decide)).trans
        ((f1 dvS1VertIdx (by decide) (by decide)).trans hrFb))
      ((h4_1 dvI (by decide) (by decide)).trans
        ((f1 dvI (by decide) (by decide)).trans hrI)) hlh hfP_w) ?_
  intro w5 hw5' ⟨v5, f5⟩
  have h5_1 : ∀ s, 32 ≤ s → s ∉ ([dvTmp1, dvAux0, dvAux1] : List ℕ) → w5 s = w1 s :=
    fun s hs hn => (f5 s hs (packPost2_ne_of_notMem (by decide) hn)).trans
      (h4_1 s hs (packPost2_notMem_sub (by decide) hn))
  refine packPost2_spec_seq hw1 hw5'
    (packPost2_aShlAdd hw dvTmp3 dvTmp2 1 dvOpCkt (by decide) (by decide) hw5'
      ((h5_1 dvTmp2 (by decide) (by decide)).trans vc)
      ((h5_1 dvOpCkt (by decide) (by decide)).trans
        ((f1 dvOpCkt (by decide) (by decide)).trans hrFh))
      (lt_of_lt_of_le (by decide) hw) (hhp_eq.symm ▸ packPost2_lt_of_add_lt hhp1_w)) ?_
  intro w6 hw6' ⟨v6, f6⟩; rw [hhp_eq] at v6
  have hfP6 : w6 dvAux1 = fP := (f6 dvAux1 (by decide) (by decide)).trans v5
  refine packPost2_spec_seq hw1 hw6'
    (packPost2_sVV hw dvTmp3 dvAux1 (by decide) (by decide) hw6' v6 hfP6) ?_
  intro w7 hw7' ⟨sh0, f7⟩
  refine packPost2_spec_seq hw1 hw7'
    (packPost2_sAddCC hw dvTmp3 1 l (by decide) hw7'
      ((packPost2_fr_reg f7 hhp300 (by decide)).trans v6) hhp1_w hlw) ?_
  intro w8 hw8' ⟨sh1, f8⟩
  have h8_6r : ∀ s, 32 ≤ s ∧ s < 300 → w8 s = w6 s := fun _ hs =>
    (packPost2_fr_reg f8 (packPost2_ge_add hhp300 1) hs).trans (packPost2_fr_reg f7 hhp300 hs)
  have h6_1 : ∀ s, 32 ≤ s → s ∉ ([dvTmp1, dvTmp3, dvAux0, dvAux1] : List ℕ) → w6 s = w1 s :=
    fun s hs hn => (f6 s hs (packPost2_ne_of_notMem (by decide) hn)).trans
      (h5_1 s hs (packPost2_notMem_sub (by decide) hn))
  refine packPost2_spec_mono le_rfl
    (pp2_st8_survInner_spec hw hl0 hlw hfP300 hfP_ai he0_le hAi_w hbw_w hw8'
      ((h8_6r dvAux0 (by decide)).trans ((f6 dvAux0 (by decide) (by decide)).trans
        ((f5 dvAux0 (by decide) (by decide)).trans v4)))
      ((h8_6r dvAux1 (by decide)).trans hfP6)
      ((h8_6r dvOpArgs (by decide)).trans ((h6_1 dvOpArgs (by decide) (by decide)).trans
        ((f1 dvOpArgs (by decide) (by decide)).trans hrAi)))
      ((h8_6r dvTmp5 (by decide)).trans ((h6_1 dvTmp5 (by decide) (by decide)).trans vs))
      ((h8_6r dvTmp6 (by decide)).trans ((h6_1 dvTmp6 (by decide) (by decide)).trans vd))
      ((h8_6r dvTmp7 (by decide)).trans ((h6_1 dvTmp7 (by decide) (by decide)).trans vq))
      ((h8_6r dvTmp8 (by decide)).trans ((h6_1 dvTmp8 (by decide) (by decide)).trans vrm))) ?_
  intro w9 ⟨hin, f9⟩
  have hhp_fP : hp + 1 < fP := lt_of_lt_of_le hhp1_fd (Nat.le_add_right _ _)
  have h9_hp : ∀ x, 300 ≤ x → x < fP → w9 x = w8 x := fun x hx hlt =>
    f9 x (packPost2_ge32 hx) (packPost2_notMem_300 (by decide) hx) (Or.inl hlt)
      (fun _ => Or.inl (lt_of_lt_of_le hlt
        (le_trans (packPost2_le_of_add_le hfP_ai) (Nat.le_add_right _ _))))
  have hw9_h0 : w9 hp = fP :=
    (h9_hp hp hhp300 (packPost2_lt_of_add_lt hhp_fP)).trans
      ((f8 hp (packPost2_ge32 hhp300) (Nat.ne_of_lt (Nat.lt_succ_self hp))).trans sh0)
  have hw9_h1 : w9 (hp + 1) = (fineList c).length :=
    (h9_hp (hp + 1) (packPost2_ge_add hhp300 1) hhp_fP).trans (sh1.trans hfl_len.symm)
  refine ⟨⟨hw9_h1, le_of_eq hw9_h0.symm, by rw [hw9_h0, hfl_len], fun k => ?_⟩,
    fun x hx hn ⟨hs1, hs2, hs3⟩ => ?_⟩
  · let j : Fin l := ⟨k.val, k.isLt.trans_eq hfl_len⟩
    obtain ⟨hev, hwd⟩ := hfine_j j
    obtain ⟨r0, r1, r2, r3⟩ := hin j
    have hown := pp2_refineFineList_owner (sh := sh7) (canonPhase5Fine P Rz hφ hc S ι ℓ)
      cA7 cA8 c ((fineList c)[k.val]'k.isLt) (List.getElem_mem k.isLt)
    have hpa : canonPackArc P Rz hφ hc S ι ℓ (cA8 ((fineList c)[k.val]'k.isLt)) = cA7 c :=
      (cA7.apply_symm_apply _).symm.trans (congrArg cA7 hown)
    dsimp only; rw [hw9_h0, hev]
    refine ⟨r0, ?_, ?_, r3.trans hwd.symm⟩
    · change w9 (aiP + 3 * (e0 + k.val)) = (cV6.symm (sh7.src (canonPackArc _ _ _ _ _ _ _ _))).val
      rw [hpa]; exact r1
    · change w9 (aiP + 3 * (e0 + k.val) + 1) =
        (cV6.symm (sh7.dst (canonPackArc _ _ _ _ _ _ _ _))).val
      rw [hpa]; exact r2
  · have hsc := hs1 c rfl
    have hne0 : x ≠ hp := packPost2_ne_of_rg le_rfl (Nat.lt_add_of_pos_right (by decide)) hsc
    have hne1 : x ≠ hp + 1 :=
      packPost2_ne_of_rg (Nat.le_add_right _ 1) (Nat.add_lt_add_left (by decide) hp) hsc
    have h9x : w9 x = w8 x := f9 x hx (packPost2_notMem_sub (by decide) hn) hs2 fun j => by
      have hev := (hfine_j j).1
      have hown : owner ((fineList c)[j.val]'(j.isLt.trans_eq hfl_len.symm)) = c :=
        pp2_refineFineList_owner (sh := sh7) (canonPhase5Fine P Rz hφ hc S ι ℓ) cA7 cA8 c _
          (List.getElem_mem _)
      have h := hs3 _ hown; rwa [hev] at h
    exact h9x.trans ((f8 x hx hne1).trans ((f7 x hx hne0).trans
      ((h6_1 x hx (packPost2_notMem_sub (by decide) hn)).trans
        (f1 x hx (packPost2_notMem_sub (by decide) hn)))))

private lemma pp2_st8_fillSurv_spec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ} (eX : Fin nX ≃ G.X)
    (hφ : P.PhiGood) (hc : P.RoleCounts) {C₀ : ℝ}
    (Rz : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)
    (S : LaneState G) (ι : CanonPackIdx P Rz S) (ℓ : Bool) (uf : Fin 4)
    {numA6 : ℕ}
    (cA6 : Fin numA6 ≃ ((canonPhase3 P Rz S ι).shape.mergeShape (canonLayoutHost P S ℓ)).Arc)
    (hA6_eq : numA6 =
      nX * G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) * 4)
    (hcA6 : ∀ iγ : Fin (nX * G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m)),
      (cA6 ⟨iγ.val * 4 + uf.val,
          (packPost2_mul_add_lt iγ.isLt uf.isLt).trans_eq hA6_eq.symm⟩).1 =
        canonSupArc P Rz S ι (packPieceEquiv P eX iγ) (packPost2SurvAt ℓ uf))
    {rankP aTbl fhP fdP aiP : ℕ}
    (hRk300 : 300 ≤ rankP)
    (hRkFh : rankP + 3 * (nX * (G.d * lanePackJ (2 ^ P.m) * lanePackQ (2 ^ P.m))) ≤ fhP)
    (hAt300 : 300 ≤ aTbl)
    (hAtFh : aTbl + 3 * (numA6 + nX * lanePackJ (2 ^ P.m) * P.padCount ℓ * 2 ^ P.L') ≤ fhP)
    (hFhFd : fhP + 2 * (numA6 + nX * lanePackJ (2 ^ P.m) * P.padCount ℓ * 2 ^ P.L') ≤ fdP)
    (hFdAi : fdP + (nX * G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m)) *
      packPost2SurvEOff P.m ℓ 4 ≤ aiP)
    (hAi_w : aiP + 3 * (nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackDPrime P.m) < 2 ^ w)
    (hDp_w : lanePackDPrime P.m < 2 ^ w) (hL'_w : P.L' < w) (hdl_w : packPost2DpLog P.m < w)
    (hΓ_h : nX * G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) < 2 ^ (w - 1))
    {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hRank : packPost2RankTblMem wm rankP P eX ℓ)
    (hAT : let cV6 := packNewPosEquiv P eX
      let cA7 := padZeroArcEquiv cA6 (packPadZEquiv P eX ℓ)
      let sh7 := (canonPhase4Pad P Rz S ι ℓ).shape
      ∀ c, wm (aTbl + 3 * c.val) = (cV6.symm (sh7.src (cA7 c))).val ∧
        wm (aTbl + 3 * c.val + 1) = (cV6.symm (sh7.dst (cA7 c))).val ∧
        wm (aTbl + 3 * c.val + 2) = sh7.b (cA7 c))
    (hrL : wm dvOpPtr = P.L') (hrRk : wm dvChildBase = rankP) (hrAt : wm dvNewOpPtr = aTbl)
    (hrΓ : wm dvNewArgs = nX * G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m))
    (hrFh : wm dvOpCkt = fhP) (hrFd : wm dvOpNArgs = fdP) (hrAi : wm dvOpArgs = aiP) :
    let numΓ := nX * G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m)
    let l := lPar P.m (packPost2SurvAt ℓ uf)
    let fdLo := fdP + numΓ * packPost2SurvEOff P.m ℓ uf.val
    let fdHi := fdP + numΓ * packPost2SurvEOff P.m ℓ (uf.val + 1)
    let cV6 := packNewPosEquiv P eX
    let cA7 := padZeroArcEquiv cA6 (packPadZEquiv P eX ℓ)
    let cA8 := packPackedArcEquiv P eX hφ hc ℓ
    let sh7 := (canonPhase4Pad P Rz S ι ℓ).shape
    let sh8 := sh7.refineShape (canonPackArc P Rz hφ hc S ι ℓ) (canonPackWidth P Rz hφ hc S ι ℓ)
    let fineList := refineFineList (sh := sh7) (canonPhase5Fine P Rz hφ hc S ι ℓ) cA7 cA8
    let owner := fun e => cA7.symm (canonPackArc P Rz hφ hc S ι ℓ (cA8 e))
    packPost2Spec w R A u Dc (packSt8HFillSurv P.m ℓ uf) (pp2_st8SurvCost numΓ l w) wm
      (fun w' =>
        (∀ c, c.val < numA6 → c.val % 4 = uf.val →
          pp2_st8CoarseOK (sh8 := sh8) w' fhP fdLo fdHi aiP cV6 cA8 fineList c) ∧
        ∀ x, 32 ≤ x → x ∉ pp2_st8FillClobs →
          pp2_st8Safe fhP fdLo fdHi aiP owner
            (fun c => c.val < numA6 ∧ c.val % 4 = uf.val) x → w' x = wm x) := by
  intro numΓ l fdLo fdHi cV6 cA7 cA8 sh7 sh8 fineList owner
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have hso_h : packPost2SurvEOff P.m ℓ uf.val < 2 ^ (w - 1) :=
    packPost2_half_of_two_mul hw1
      (lt_trans (packPost2_survEOff_le_dp P.m ℓ uf.val (le_of_lt uf.isLt)) hDp_w)
  have hFh300 : 300 ≤ fhP := le_trans hRk300 (packPost2_le_of_add_le hRkFh)
  have hFhLo : fhP + 2 * (numA6 + nX * lanePackJ (2 ^ P.m) * P.padCount ℓ * 2 ^ P.L') ≤ fdLo :=
    le_trans hFhFd (Nat.le_add_right _ _)
  have hLoHi_eq : fdLo + l * numΓ = fdHi := by
    dsimp only [fdLo, fdHi, l]; rw [packPost2_survEOff_succ]; ring
  have hLoHi : fdLo ≤ fdHi := hLoHi_eq ▸ Nat.le_add_right _ _
  have hHiAi : fdHi ≤ aiP :=
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left numΓ
      (packPost2_survEOff_mono P.m ℓ uf.isLt)) fdP) hFdAi
  have hLo300 : 300 ≤ fdLo := le_trans hFh300 (packPost2_le_of_add_le hFhLo)
  have hAi300 : 300 ≤ aiP := le_trans hLo300 (le_trans hLoHi hHiAi)
  have hAi_lt_w : aiP < 2 ^ w := packPost2_lt_of_add_lt hAi_w
  have hLo_w : fdLo < 2 ^ w := lt_of_le_of_lt (le_trans hLoHi hHiAi) hAi_lt_w
  have hFh_w : fhP < 2 ^ w := lt_of_le_of_lt (packPost2_le_of_add_le hFhLo) hLo_w
  have hmul_eq : fdP + packPost2SurvEOff P.m ℓ uf.val * numΓ = fdLo :=
    congrArg (fdP + ·) (Nat.mul_comm _ _)
  refine packPost2_spec_seq hw1 hwm
    (packPost2_aAddMulC hw dvS1VertIdx dvOpNArgs dvNewArgs (packPost2SurvEOff P.m ℓ uf.val)
      (by decide) (by decide) hwm hrFd hrΓ hso_h (hmul_eq.symm ▸ hLo_w)) ?_
  intro w0 hw0 ⟨v0, f0⟩; rw [hmul_eq] at v0
  let T : Fin (numA6 + nX * lanePackJ (2 ^ P.m) * P.padCount ℓ * 2 ^ P.L') → Prop :=
    fun c => c.val < numA6 ∧ c.val % 4 = uf.val
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun i wi =>
    (∀ c, c.val < numA6 → c.val % 4 = uf.val → c.val / 4 < i →
      pp2_st8CoarseOK (sh8 := sh8) wi fhP fdLo (fdLo + l * i) aiP cV6 cA8 fineList c) ∧
    ∀ x, 32 ≤ x → x ∉ pp2_st8FillClobs →
      pp2_st8Safe fhP fdLo fdHi aiP owner T x → wi x = wm x
  let Inv' : ℕ → (ℕ → ℕ) → Prop := fun i wi =>
    wi dvS1VertIdx = fdLo ∧ Inv i wi
  refine packPost2_spec_mono le_rfl
    (packPost2_spec_for0_v hw dvI dvIBnd dvNewArgs (by decide) (by decide) (by decide)
      (by decide) (by decide)
      (stepC := 900 * w + 5200 + (150 + l * (100 * w + 1450))) hw0
      ((f0 dvNewArgs (by decide) (by decide)).trans hrΓ) Inv' ?_ ?_ ?_) ?_
  · intro i a b hf ⟨a0, a1, a2⟩
    exact ⟨(hf dvS1VertIdx (by decide) (by decide) (by decide)).trans a0,
      fun c h1 h2 h3 => pp2_st8CoarseOK_frame_heap hFh300 hLo300 hAi300 (a1 c h1 h2 h3)
        (fun _ hx => packPost2_fr2_heap hf (by decide) (by decide) hx),
      fun x hx hn hs => (hf x hx (packPost2_ne_of_notMem (by decide) hn)
        (packPost2_ne_of_notMem (by decide) hn)).trans (a2 x hx hn hs)⟩
  · exact ⟨v0, fun _ _ _ h => absurd h (Nat.not_lt_zero _),
      fun x hx hn _ => f0 x hx (packPost2_ne_of_notMem (by decide) hn)⟩
  · intro i hi wi hwi hxi hbi ⟨hfb, iok, ifr⟩
    have hlt_fh : ∀ x, 300 ≤ x → x < fhP → wi x = wm x := fun x hx hlt =>
      packPost2_fr_cl_rg_heap ifr (by decide) hx
        (pp2_st8Safe_out hFhLo hLoHi hHiAi (Or.inl hlt))
    have hRank_i : packPost2RankTblMem wi rankP P eX ℓ :=
      packPost2RankTblMem_frame hRank fun x hx1 hx2 =>
        hlt_fh x (le_trans hRk300 hx1) (lt_of_lt_of_le hx2 hRkFh)
    have hAT_i : ∀ c, wi (aTbl + 3 * c.val) = (cV6.symm (sh7.src (cA7 c))).val ∧
        wi (aTbl + 3 * c.val + 1) = (cV6.symm (sh7.dst (cA7 c))).val ∧
        wi (aTbl + 3 * c.val + 2) = sh7.b (cA7 c) := fun c => by
      obtain ⟨a0, a1, a2⟩ := hAT c
      have hle := packPost2_stride_le c.isLt hAtFh
      have h300 := packPost2_ge_add hAt300 (3 * c.val)
      exact ⟨(hlt_fh _ h300
          (lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) hle)).trans a0,
        (hlt_fh _ (packPost2_ge_add h300 1) (packPost2_off_lt (by decide) hle)).trans a1,
        (hlt_fh _ (packPost2_ge_add h300 2) (packPost2_off_lt (by decide) hle)).trans a2⟩
    have hir : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ pp2_st8FillClobs → wi s = wm s := fun s hs hn =>
      ifr s hs.1 hn (pp2_st8Safe_out hFhLo hLoHi hHiAi (Or.inl (packPost2_lt300 hs.2 hFh300)))
    refine packPost2_spec_mono le_rfl
      (pp2_st8_survStep_spec hw P eX hφ hc Rz S ι ℓ uf cA6 hA6_eq ⟨i, hi⟩ (hcA6 ⟨i, hi⟩)
        hRk300 (lt_of_le_of_lt hRkFh hFh_w) hAt300 (lt_of_le_of_lt hAtFh hFh_w)
        hFh300 hFhLo (hLoHi_eq.symm ▸ hHiAi) hAi_w hDp_w hL'_w hdl_w (lt_trans hi hΓ_h)
        hwi hRank_i hAT_i hxi
        ((hir dvOpPtr (by decide) (by decide)).trans hrL)
        ((hir dvChildBase (by decide) (by decide)).trans hrRk)
        ((hir dvNewOpPtr (by decide) (by decide)).trans hrAt)
        ((hir dvOpCkt (by decide) (by decide)).trans hrFh) hfb
        ((hir dvOpArgs (by decide) (by decide)).trans hrAi)) ?_
    intro wi' ⟨hcok, fi'⟩
    have hli_le : fdLo + l * i + l ≤ fdHi :=
      hLoHi_eq ▸ packPost2_stride_le hi le_rfl
    have hli_eq : fdLo + l * i + l = fdLo + l * (i + 1) := by rw [Nat.mul_add, Nat.mul_one,
      Nat.add_assoc]
    have hreg : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ pp2_st8StepClobs → wi' s = wi s := fun s hs hn =>
      fi' s hs.1 hn (pp2_st8Safe_out (le_trans hFhLo (Nat.le_add_right _ _))
        (Nat.le_add_right _ _) (le_trans hli_le hHiAi) (Or.inl (packPost2_lt300 hs.2 hFh300)))
    refine ⟨(hreg dvI (by decide) (by decide)).trans hxi,
      (hreg dvIBnd (by decide) (by decide)).trans hbi,
      (hreg dvS1VertIdx (by decide) (by decide)).trans hfb,
      fun c hc1 hc2 hc3 => ?_, fun x hx hn hs => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hc3 with hlt | heq
      · have hne : c.val ≠ i * 4 + uf.val := fun h => by
          have hd4 : (i * 4 + uf.val) / 4 = i := by
            rw [Nat.mul_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt uf.isLt, Nat.add_zero]
          rw [h, hd4] at hlt; exact Nat.lt_irrefl i hlt
        refine pp2_st8CoarseOK_widen le_rfl (hli_eq ▸ Nat.le_add_right _ _) ?_
        exact pp2_st8CoarseOK_frame_safe
          (T := fun x => x = ⟨i * 4 + uf.val, lt_of_lt_of_le
            ((packPost2_mul_add_lt hi uf.isLt).trans_eq hA6_eq.symm) (Nat.le_add_right _ _)⟩)
          hFh300 hFhLo
          (le_trans hFhLo (Nat.le_add_right _ _))
          (le_trans (packPost2_le_of_add_le hli_le) hHiAi) (le_trans hli_le hHiAi)
          (Or.inl le_rfl) (fun h => hne (congrArg Fin.val h))
          (pp2_refineFineList_owner (sh := sh7) _ cA7 cA8 c) (iok c hc1 hc2 hlt)
          (fun _ hx hsf => packPost2_fr_cl_rg_heap fi' (by decide) hx hsf)
      · have hceq : c = ⟨i * 4 + uf.val, lt_of_lt_of_le
            ((packPost2_mul_add_lt hi uf.isLt).trans_eq hA6_eq.symm) (Nat.le_add_right _ _)⟩ := by
          apply Fin.ext; dsimp only
          have := (Nat.div_add_mod' c.val 4).symm; rwa [heq, hc2] at this
        rw [hceq]
        exact pp2_st8CoarseOK_widen (Nat.le_add_right _ _) (le_of_eq hli_eq) hcok
    · have hTc : T ⟨i * 4 + uf.val, lt_of_lt_of_le
          ((packPost2_mul_add_lt hi uf.isLt).trans_eq hA6_eq.symm) (Nat.le_add_right _ _)⟩ :=
        ⟨(packPost2_mul_add_lt hi uf.isLt).trans_eq hA6_eq.symm,
         by dsimp only; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt uf.isLt]⟩
      exact (fi' x hx (packPost2_notMem_sub (by decide) hn)
        (pp2_st8Safe_mono (fun _ h => h ▸ hTc) (Nat.le_add_right _ _) hli_le hs)).trans
        (ifr x hx hn hs)
  · intro w' ⟨_, hok, hfr⟩
    refine ⟨fun c hc1 hc2 => ?_, hfr⟩
    have hd4 : c.val / 4 < numΓ :=
      Nat.div_lt_of_lt_mul ((hc1.trans_eq hA6_eq).trans_eq (Nat.mul_comm _ _))
    exact hLoHi_eq ▸ hok c hc1 hc2 hd4

private lemma pp2_st8_padStep_raw {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (m L'' pc po : ℕ) {iz numA6 aTbl fhP fdBase aiP nv srcV dstV ev : ℕ}
    (hpc0 : 0 < pc) (h2pc : 2 * pc ≤ 2 ^ w) (hL'_w : L'' < w) (hdl_w : packPost2DpLog m < w)
    (hiz_h : iz < 2 ^ (w - 1)) (hn_eq : (iz >>> L'') % pc = nv)
    (he_val : srcV * lanePackDPrime m + (po + nv) = ev)
    (hAt300 : 300 ≤ aTbl) (har1_w : aTbl + 3 * (numA6 + iz) + 1 < 2 ^ w)
    (hFh300 : 300 ≤ fhP) (hhp1_fP : fhP + 2 * (numA6 + iz) + 1 < fdBase + iz)
    (hfP_ai : fdBase + iz < aiP) (hap2_w : aiP + 3 * ev + 2 < 2 ^ w)
    {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hA0 : wm (aTbl + 3 * (numA6 + iz)) = srcV)
    (hA1 : wm (aTbl + 3 * (numA6 + iz) + 1) = dstV)
    (hrI : wm dvI = iz) (hrL : wm dvOpPtr = L'') (hrA6 : wm dvWireOff = numA6)
    (hrAt : wm dvNewOpPtr = aTbl) (hrFh : wm dvOpCkt = fhP)
    (hrFb : wm dvS1VertIdx = fdBase) (hrAi : wm dvOpArgs = aiP) :
    let hp := fhP + 2 * (numA6 + iz); let fP := fdBase + iz; let ap := aiP + 3 * ev
    packPost2Spec w R A u Dc
      (mSeqList
        [ hAssign dvTmp1 (eShr (eV dvI) (eV dvOpPtr)),
          hAssign dvTmp1 (eMod (eV dvTmp1) (eC pc)),
          hAssign dvTmp1 (eAdd (eV dvTmp1) (eC po)),
          hAssign dvTmp2 (eAdd (eV dvWireOff) (eV dvI)),
          hAssign dvTmp3 (eAdd (eV dvNewOpPtr) (eMul (eV dvTmp2) (eC 3))),
          hAssign dvTmp5 (eLoad (eV dvTmp3)),
          hAssign dvTmp6 (eLoad (eAdd (eV dvTmp3) (eC 1))),
          hAssign dvAux0 (eAdd (eShl (eV dvTmp5) (eC (packPost2DpLog m))) (eV dvTmp1)),
          hAssign dvAux1 (eAdd (eV dvS1VertIdx) (eV dvI)),
          hAssign dvTmp3 (eAdd (eShl (eV dvTmp2) (eC 1)) (eV dvOpCkt)),
          hStore (eV dvTmp3) (eV dvAux1),
          hStore (eAdd (eV dvTmp3) (eC 1)) (eC 1),
          hStore (eV dvAux1) (eV dvAux0),
          hAssign dvTmp3 (eAdd (eV dvOpArgs) (eMul (eV dvAux0) (eC 3))),
          hAssign dvTmp4 (eC 0),
          packPost2HStore3Off dvTmp3 0 dvTmp5 dvTmp6 dvTmp4 ])
      (300 * w + 2910) wm
      (fun w' =>
        w' hp = fP ∧ w' (hp + 1) = 1 ∧ w' fP = ev ∧
        w' ap = srcV ∧ w' (ap + 1) = dstV ∧ w' (ap + 2) = 0 ∧
        ∀ x, 32 ≤ x → x ∉ pp2_st8StepClobs →
          (x < hp ∨ hp + 2 ≤ x) → (x < fP ∨ fP + 1 ≤ x) →
          (x < ap ∨ ap + 3 ≤ x) → w' x = wm x) := by
  intro hp fP ap
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have h512 := packPost2_512 hw
  have h3h : 3 < 2 ^ (w - 1) := packPost2_half_of_two_mul hw1 (lt_of_lt_of_le (by decide) h512)
  have hsh_h : iz >>> L'' < 2 ^ (w - 1) := by
    rw [Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hiz_h
  let cv := numA6 + iz; let ar := aTbl + 3 * cv
  have har300 : 300 ≤ ar := packPost2_ge_add hAt300 _
  have har0_w : ar < 2 ^ w := packPost2_lt_of_add_lt har1_w
  have hc_w : cv < 2 ^ w :=
    lt_of_le_of_lt (le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 3))
      (Nat.le_add_left _ aTbl)) har0_w
  have hhp300 : 300 ≤ hp := packPost2_ge_add hFh300 _
  have hfP300 : 300 ≤ fP := le_trans (packPost2_ge_add hhp300 1) (le_of_lt hhp1_fP)
  have hfP_ap : fP < ap := lt_of_lt_of_le hfP_ai (Nat.le_add_right _ _)
  have hap300 : 300 ≤ ap := le_trans hfP300 (le_of_lt hfP_ap)
  have hap0_w : ap < 2 ^ w := packPost2_lt_of_add_lt hap2_w
  have he_w : ev < 2 ^ w :=
    lt_of_le_of_lt (le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 3))
      (Nat.le_add_left _ aiP)) hap0_w
  have hsl_w : po + nv < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_add_left _ _) (lt_of_eq_of_lt he_val he_w)
  have hfP_w : fP < 2 ^ w := lt_trans hfP_ap hap0_w
  have hhp1_w : hp + 1 < 2 ^ w := lt_trans hhp1_fP hfP_w
  have hhp_eq : cv * 2 ^ 1 + fhP = hp := by rw [pow_one]; dsimp only [hp, cv]; ring
  have hcost : 150 + ((100 * w + 200) + (150 + (150 + ((100 * w + 300) + (100 + (150 +
      (200 + (150 + (200 + (100 + (150 + (100 + ((100 * w + 300) + (60 + 450)))))))))))))) ≤
      300 * w + 2910 := le_of_eq (by ring)
  refine packPost2_spec_seq_le hw1 hcost hwm
    (packPost2_aShrV hw dvTmp1 dvI dvOpPtr (by decide) (by decide) hwm hrI hrL hL'_w) ?_
  intro w1 hw1' ⟨v1, f1⟩
  refine packPost2_spec_seq hw1 hw1'
    (packPost2_aModC hw dvTmp1 dvTmp1 pc (by decide) hw1' v1 hsh_h hpc0 h2pc) ?_
  intro w2 hw2' ⟨v2, f2⟩; rw [hn_eq] at v2
  refine packPost2_spec_seq hw1 hw2'
    (packPost2_aAddC hw dvTmp1 dvTmp1 po (by decide) hw2' v2
      (lt_of_eq_of_lt (Nat.add_comm _ _) hsl_w)) ?_
  intro w3 hw3' ⟨v3, f3⟩; rw [Nat.add_comm] at v3
  have h3 : ∀ x, 32 ≤ x → x ∉ pp2_st8StepClobs → w3 x = wm x := fun x hx hn =>
    (f3 x hx (packPost2_ne_of_notMem (by decide) hn)).trans
      ((f2 x hx (packPost2_ne_of_notMem (by decide) hn)).trans
        (f1 x hx (packPost2_ne_of_notMem (by decide) hn)))
  refine packPost2_spec_seq hw1 hw3'
    (packPost2_aAddV hw dvTmp2 dvWireOff dvI (by decide) (by decide) hw3'
      ((h3 dvWireOff (by decide) (by decide)).trans hrA6)
      ((h3 dvI (by decide) (by decide)).trans hrI) hc_w) ?_
  intro w4 hw4' ⟨v4, f4⟩; have h4 := packPost2_fr_step h3 f4 (by decide)
  refine packPost2_spec_seq hw1 hw4'
    (packPost2_aAddMulC hw dvTmp3 dvNewOpPtr dvTmp2 3 (by decide) (by decide) hw4'
      ((h4 dvNewOpPtr (by decide) (by decide)).trans hrAt) v4 h3h har0_w) ?_
  intro w5 hw5' ⟨v5, f5⟩; have h5 := packPost2_fr_step h4 f5 (by decide)
  refine packPost2_spec_seq hw1 hw5'
    (packPost2_aLoadV hw dvTmp5 dvTmp3 (by decide) hw5' v5 (packPost2_ge32 har300)
      ((packPost2_fr_cl_heap h5 (by decide) har300).trans hA0)) ?_
  intro w6 hw6' ⟨v6, f6⟩; have h6 := packPost2_fr_step h5 f6 (by decide)
  refine packPost2_spec_seq hw1 hw6'
    (packPost2_aLoadAddC hw dvTmp6 dvTmp3 1 (by decide) hw6'
      ((f6 dvTmp3 (by decide) (by decide)).trans v5) (packPost2_ge32 har300) har1_w
      ((packPost2_fr_cl_heap h6 (by decide) (packPost2_ge_add har300 1)).trans hA1)) ?_
  intro w7 hw7' ⟨v7, f7⟩; have h7 := packPost2_fr_step h6 f7 (by decide)
  have ht1_7 : w7 dvTmp1 = po + nv :=
    (f7 dvTmp1 (by decide) (by decide)).trans ((f6 dvTmp1 (by decide) (by decide)).trans
      ((f5 dvTmp1 (by decide) (by decide)).trans ((f4 dvTmp1 (by decide) (by decide)).trans v3)))
  refine packPost2_spec_seq hw1 hw7'
    (packPost2_aShlAdd hw dvAux0 dvTmp5 (packPost2DpLog m) dvTmp1 (by decide) (by decide) hw7'
      ((f7 dvTmp5 (by decide) (by decide)).trans v6) ht1_7 hdl_w
      (by rw [packPost2_two_pow_dplog, he_val]; exact he_w)) ?_
  intro w8 hw8' ⟨v8, f8⟩; rw [packPost2_two_pow_dplog, he_val] at v8
  have h8 := packPost2_fr_step h7 f8 (by decide)
  refine packPost2_spec_seq hw1 hw8'
    (packPost2_aAddV hw dvAux1 dvS1VertIdx dvI (by decide) (by decide) hw8'
      ((h8 dvS1VertIdx (by decide) (by decide)).trans hrFb)
      ((h8 dvI (by decide) (by decide)).trans hrI) hfP_w) ?_
  intro w9 hw9' ⟨v9, f9⟩; have h9 := packPost2_fr_step h8 f9 (by decide)
  have ht2_9 : w9 dvTmp2 = cv :=
    (f9 dvTmp2 (by decide) (by decide)).trans ((f8 dvTmp2 (by decide) (by decide)).trans
      ((f7 dvTmp2 (by decide) (by decide)).trans ((f6 dvTmp2 (by decide) (by decide)).trans
        ((f5 dvTmp2 (by decide) (by decide)).trans v4))))
  refine packPost2_spec_seq hw1 hw9'
    (packPost2_aShlAdd hw dvTmp3 dvTmp2 1 dvOpCkt (by decide) (by decide) hw9'
      ht2_9 ((h9 dvOpCkt (by decide) (by decide)).trans hrFh)
      (lt_of_lt_of_le (by decide) hw) (lt_of_eq_of_lt hhp_eq (packPost2_lt_of_add_lt hhp1_w))) ?_
  intro w10 hw10' ⟨v10, f10⟩; rw [hhp_eq] at v10
  have h10 := packPost2_fr_step h9 f10 (by decide)
  have hfP10 : w10 dvAux1 = fP := (f10 dvAux1 (by decide) (by decide)).trans v9
  have he10 : w10 dvAux0 = ev :=
    (f10 dvAux0 (by decide) (by decide)).trans ((f9 dvAux0 (by decide) (by decide)).trans v8)
  refine packPost2_spec_seq hw1 hw10'
    (packPost2_sVV hw dvTmp3 dvAux1 (by decide) (by decide) hw10' v10 hfP10) ?_
  intro w11 hw11' ⟨sh0, f11⟩
  refine packPost2_spec_seq hw1 hw11'
    (packPost2_sAddCC hw dvTmp3 1 1 (by decide) hw11'
      ((packPost2_fr_reg f11 hhp300 (by decide)).trans v10) hhp1_w
      (lt_of_lt_of_le (by decide) h512)) ?_
  intro w12 hw12' ⟨sh1, f12⟩
  have h12_10 : ∀ s, 32 ≤ s ∧ s < 300 → w12 s = w10 s := fun _ hs =>
    (packPost2_fr_reg f12 (packPost2_ge_add hhp300 1) hs).trans (packPost2_fr_reg f11 hhp300 hs)
  refine packPost2_spec_seq hw1 hw12'
    (packPost2_sVV hw dvAux1 dvAux0 (by decide) (by decide) hw12'
      ((h12_10 dvAux1 (by decide)).trans hfP10) ((h12_10 dvAux0 (by decide)).trans he10)) ?_
  intro w13 hw13' ⟨sf, f13⟩
  have h13_10 : ∀ s, 32 ≤ s ∧ s < 300 → w13 s = w10 s := fun s hs =>
    (packPost2_fr_reg f13 hfP300 hs).trans (h12_10 s hs)
  refine packPost2_spec_seq hw1 hw13'
    (packPost2_aAddMulC hw dvTmp3 dvOpArgs dvAux0 3 (by decide) (by decide) hw13'
      ((h13_10 dvOpArgs (by decide)).trans ((h10 dvOpArgs (by decide) (by decide)).trans hrAi))
      ((h13_10 dvAux0 (by decide)).trans he10) h3h hap0_w) ?_
  intro w14 hw14' ⟨v14, f14⟩
  refine packPost2_spec_seq hw1 hw14' (packPost2_aC hw dvTmp4 0 hw14' (Nat.two_pow_pos w)) ?_
  intro w15 hw15' ⟨v15, f15⟩
  have h15_7 : ∀ s, 32 ≤ s ∧ s < 300 →
      s ∉ ([dvTmp3, dvTmp4, dvAux0, dvAux1] : List ℕ) → w15 s = w7 s := fun s hs hn =>
    (f15 s hs.1 (packPost2_ne_of_notMem (by decide) hn)).trans
      ((f14 s hs.1 (packPost2_ne_of_notMem (by decide) hn)).trans
        ((h13_10 s hs).trans ((f10 s hs.1 (packPost2_ne_of_notMem (by decide) hn)).trans
          ((f9 s hs.1 (packPost2_ne_of_notMem (by decide) hn)).trans
            (f8 s hs.1 (packPost2_ne_of_notMem (by decide) hn))))))
  refine packPost2_spec_mono le_rfl
    (packPost2HStore3Off_spec hw dvTmp3 0 dvTmp5 dvTmp6 dvTmp4 (by decide) (by decide)
      (by decide) (by decide) hw15' ((f15 dvTmp3 (by decide) (by decide)).trans v14)
      ((h15_7 dvTmp5 (by decide) (by decide)).trans ((f7 dvTmp5 (by decide) (by decide)).trans v6))
      ((h15_7 dvTmp6 (by decide) (by decide)).trans v7) v15 hap300
      (by rw [Nat.add_zero]; exact hap2_w)) ?_
  intro w16 ⟨sa0, sa1, sa2, f16⟩
  simp only [Nat.add_zero] at sa0 sa1 sa2 f16
  have h16_13 : ∀ x, 300 ≤ x → x < ap → w16 x = w13 x := fun x hx hlt =>
    (f16 x (packPost2_ge32 hx) (Or.inl hlt)).trans
      ((packPost2_fr_heap f15 (by decide) hx).trans (packPost2_fr_heap f14 (by decide) hx))
  have hw_h0 : w16 hp = fP :=
    (h16_13 hp hhp300 (lt_trans (packPost2_lt_of_add_lt hhp1_fP) hfP_ap)).trans
      ((f13 hp (packPost2_ge32 hhp300) (Nat.ne_of_lt (packPost2_lt_of_add_lt hhp1_fP))).trans
        ((f12 hp (packPost2_ge32 hhp300) (Nat.ne_of_lt (Nat.lt_succ_self hp))).trans sh0))
  have hw_h1 : w16 (hp + 1) = 1 :=
    (h16_13 (hp + 1) (packPost2_ge_add hhp300 1) (lt_trans hhp1_fP hfP_ap)).trans
      ((f13 (hp + 1) (packPost2_ge_add hhp300 1 |> packPost2_ge32)
        (Nat.ne_of_lt hhp1_fP)).trans sh1)
  exact ⟨hw_h0, hw_h1, (h16_13 fP hfP300 hfP_ap).trans sf, sa0, sa1, sa2,
    fun x hx hn hsc hs2 hsa =>
      (f16 x hx hsa).trans
        ((f15 x hx (packPost2_ne_of_notMem (by decide) hn)).trans
          ((f14 x hx (packPost2_ne_of_notMem (by decide) hn)).trans
            ((f13 x hx (packPost2_ne_of_rg le_rfl (Nat.lt_succ_self fP) hs2)).trans
              ((f12 x hx (packPost2_ne_of_rg (Nat.le_add_right _ 1)
                (Nat.add_lt_add_left (by decide) hp) hsc)).trans
                ((f11 x hx (packPost2_ne_of_rg le_rfl
                  (Nat.lt_add_of_pos_right (by decide)) hsc)).trans (h10 x hx hn))))))⟩

private lemma pp2_getElem_singleton {α : Type} {l : List α} {e : α} (hl : l = [e])
    (k : Fin l.length) : l[k.val]'k.isLt = e := by
  subst hl
  simp

private lemma pp2_st8_pad_src {G : LaneBaseGraph} (P : LanePackSetup G) {C₀ : ℝ}
    (Rz : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)
    (S : LaneState G) (ι : CanonPackIdx P Rz S) (ℓ : Bool) (z : P.PadZ ℓ) :
    (canonPhase4Pad P Rz S ι ℓ).shape.src (Sum.inr z) = (z.1.1, z.2) :=
  rfl

private lemma pp2_st8_pad_fine {G : LaneBaseGraph} (P : LanePackSetup G)
    (hφ : P.PhiGood) (hc : P.RoleCounts) {C₀ : ℝ}
    (Rz : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)
    (S : LaneState G) (ι : CanonPackIdx P Rz S) (ℓ : Bool) (z : P.PadZ ℓ) :
    (canonPhase5Fine P Rz hφ hc S ι ℓ (Sum.inr z)).map Subtype.val =
      [canonPackedArcEquiv P hφ hc ℓ (Sum.inr z.1, z.2)] := by
  simp only [canonPhase5Fine, List.map_cons, List.map_nil]

private lemma pp2_st8_pad_width {G : LaneBaseGraph} (P : LanePackSetup G)
    (hφ : P.PhiGood) (hc : P.RoleCounts) {C₀ : ℝ}
    (Rz : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)
    (S : LaneState G) (ι : CanonPackIdx P Rz S) (ℓ : Bool) (z : P.PadZ ℓ) :
    canonPackWidth P Rz hφ hc S ι ℓ
      (canonPackedArcEquiv P hφ hc ℓ (Sum.inr z.1, z.2)) = 0 :=
  congrArg (canonPackWidthAux P Rz S ι ℓ)
    ((canonPackedArcEquiv P hφ hc ℓ).symm_apply_apply (Sum.inr z.1, z.2))

private lemma pp2_st8_pad_fineList {G : LaneBaseGraph} (P : LanePackSetup G)
    (hφ : P.PhiGood) (hc : P.RoleCounts) {C₀ : ℝ}
    (Rz : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)
    (S : LaneState G) (ι : CanonPackIdx P Rz S) (ℓ : Bool) {numA7 numA8 : ℕ}
    (cA7 : Fin numA7 ≃ (canonPhase4Pad P Rz S ι ℓ).shape.Arc)
    (cA8 : Fin numA8 ≃ (canonPackedGraph P hφ hc ℓ).Arc)
    (c : Fin numA7) (z : P.PadZ ℓ) (hc_eq : cA7 c = Sum.inr z) :
    refineFineList (sh := (canonPhase4Pad P Rz S ι ℓ).shape)
      (canonPhase5Fine P Rz hφ hc S ι ℓ) cA7 cA8 c =
      [cA8.symm (canonPackedArcEquiv P hφ hc ℓ (Sum.inr z.1, z.2))] := by
  dsimp only [refineFineList]
  rw [hc_eq]
  change (canonPhase5Fine P Rz hφ hc S ι ℓ (Sum.inr z)).map (cA8.symm ∘ Subtype.val) = _
  rw [← List.map_map, pp2_st8_pad_fine]
  rfl

private lemma pp2_st8_padStep_spec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ} (eX : Fin nX ≃ G.X)
    (hφ : P.PhiGood) (hc : P.RoleCounts) {C₀ : ℝ}
    (Rz : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)
    (S : LaneState G) (ι : CanonPackIdx P Rz S) (ℓ : Bool)
    {numA6 : ℕ}
    (cA6 : Fin numA6 ≃ ((canonPhase3 P Rz S ι).shape.mergeShape (canonLayoutHost P S ℓ)).Arc)
    (iz : Fin (nX * lanePackJ (2 ^ P.m) * P.padCount ℓ * 2 ^ P.L'))
    {aTbl fhP fdBase aiP : ℕ}
    (hAt300 : 300 ≤ aTbl)
    (hAt_w : aTbl + 3 * (numA6 + nX * lanePackJ (2 ^ P.m) * P.padCount ℓ * 2 ^ P.L') < 2 ^ w)
    (hFh300 : 300 ≤ fhP)
    (hFhFd : fhP + 2 * (numA6 + nX * lanePackJ (2 ^ P.m) * P.padCount ℓ * 2 ^ P.L') ≤ fdBase)
    (hFdAi : fdBase + nX * lanePackJ (2 ^ P.m) * P.padCount ℓ * 2 ^ P.L' ≤ aiP)
    (hAi_w : aiP + 3 * (nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackDPrime P.m) < 2 ^ w)
    (h2Dp_w : 2 * lanePackDPrime P.m ≤ 2 ^ w) (hL'_w : P.L' < w) (hdl_w : packPost2DpLog P.m < w)
    (hiz_h : iz.val < 2 ^ (w - 1))
    {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hAT : let cV6 := packNewPosEquiv P eX
      let cA7 := padZeroArcEquiv cA6 (packPadZEquiv P eX ℓ)
      let sh7 := (canonPhase4Pad P Rz S ι ℓ).shape
      ∀ c, wm (aTbl + 3 * c.val) = (cV6.symm (sh7.src (cA7 c))).val ∧
        wm (aTbl + 3 * c.val + 1) = (cV6.symm (sh7.dst (cA7 c))).val)
    (hrI : wm dvI = iz.val) (hrL : wm dvOpPtr = P.L') (hrA6 : wm dvWireOff = numA6)
    (hrAt : wm dvNewOpPtr = aTbl) (hrFh : wm dvOpCkt = fhP)
    (hrFb : wm dvS1VertIdx = fdBase) (hrAi : wm dvOpArgs = aiP) :
    let cV6 := packNewPosEquiv P eX
    let cA7 := padZeroArcEquiv cA6 (packPadZEquiv P eX ℓ)
    let cA8 := packPackedArcEquiv P eX hφ hc ℓ
    let sh7 := (canonPhase4Pad P Rz S ι ℓ).shape
    let sh8 := sh7.refineShape (canonPackArc P Rz hφ hc S ι ℓ) (canonPackWidth P Rz hφ hc S ι ℓ)
    let fineList := refineFineList (sh := sh7) (canonPhase5Fine P Rz hφ hc S ι ℓ) cA7 cA8
    let owner := fun e => cA7.symm (canonPackArc P Rz hφ hc S ι ℓ (cA8 e))
    let c : Fin (numA6 + nX * lanePackJ (2 ^ P.m) * P.padCount ℓ * 2 ^ P.L') :=
      ⟨numA6 + iz.val, Nat.add_lt_add_left iz.isLt numA6⟩
    let fP := fdBase + iz.val
    packPost2Spec w R A u Dc
      (mSeqList
        [ hAssign dvTmp1 (eShr (eV dvI) (eV dvOpPtr)),
          hAssign dvTmp1 (eMod (eV dvTmp1) (eC (packPost2PadCount P.m ℓ))),
          hAssign dvTmp1 (eAdd (eV dvTmp1) (eC (packPost2PadOff P.m ℓ))),
          hAssign dvTmp2 (eAdd (eV dvWireOff) (eV dvI)),
          hAssign dvTmp3 (eAdd (eV dvNewOpPtr) (eMul (eV dvTmp2) (eC 3))),
          hAssign dvTmp5 (eLoad (eV dvTmp3)),
          hAssign dvTmp6 (eLoad (eAdd (eV dvTmp3) (eC 1))),
          hAssign dvAux0 (eAdd (eShl (eV dvTmp5) (eC (packPost2DpLog P.m))) (eV dvTmp1)),
          hAssign dvAux1 (eAdd (eV dvS1VertIdx) (eV dvI)),
          hAssign dvTmp3 (eAdd (eShl (eV dvTmp2) (eC 1)) (eV dvOpCkt)),
          hStore (eV dvTmp3) (eV dvAux1),
          hStore (eAdd (eV dvTmp3) (eC 1)) (eC 1),
          hStore (eV dvAux1) (eV dvAux0),
          hAssign dvTmp3 (eAdd (eV dvOpArgs) (eMul (eV dvAux0) (eC 3))),
          hAssign dvTmp4 (eC 0),
          packPost2HStore3Off dvTmp3 0 dvTmp5 dvTmp6 dvTmp4 ])
      (300 * w + 2910) wm
      (fun w' => pp2_st8CoarseOK (sh8 := sh8) w' fhP fP (fP + 1) aiP cV6 cA8 fineList c ∧
        ∀ x, 32 ≤ x → x ∉ pp2_st8StepClobs →
          pp2_st8Safe fhP fP (fP + 1) aiP owner (· = c) x → w' x = wm x) := by
  intro cV6 cA7 cA8 sh7 sh8 fineList owner c fP
  let z := packPadZEquiv P eX ℓ iz
  have hpc_eq : P.padCount ℓ = packPost2PadCount P.m ℓ := packPost2_padCount_eq P ℓ
  have hpc0 : 0 < packPost2PadCount P.m ℓ :=
    (Nat.lt_of_le_of_lt (Nat.zero_le _) z.1.2.isLt).trans_eq hpc_eq
  have h2pc : 2 * packPost2PadCount P.m ℓ ≤ 2 ^ w :=
    le_trans (Nat.mul_le_mul_left 2 (Nat.sub_le _ _)) h2Dp_w
  have hn_eq : (iz.val >>> P.L') % packPost2PadCount P.m ℓ = z.1.2.val :=
    (congrArg ((iz.val >>> P.L') % ·) hpc_eq.symm).trans
      ((congrArg (fun t : Fin _ => (t.val >>> P.L') % P.padCount ℓ)
        ((packPadZEquiv P eX ℓ).symm_apply_apply iz).symm).trans
        (packPost2_padZ_n_eq P eX ℓ z))
  have hcA7_eq : cA7 c = Sum.inr z := padZeroArcEquiv_apply_ge cA6 (packPadZEquiv P eX ℓ) iz
  let ef : (canonPackedGraph P hφ hc ℓ).Arc := canonPackedArcEquiv P hφ hc ℓ (Sum.inr z.1, z.2)
  let e := cA8.symm ef
  have hfl_eq : fineList c = [e] :=
    pp2_st8_pad_fineList P hφ hc Rz S ι ℓ cA7 cA8 c z hcA7_eq
  obtain ⟨hA0, hA1⟩ := hAT c
  let srcV := (cV6.symm (sh7.src (cA7 c))).val
  have hs : sh7.src (cA7 c) = (z.1.1, z.2) :=
    (congrArg sh7.src hcA7_eq).trans (pp2_st8_pad_src P Rz S ι ℓ z)
  have he_val : srcV * lanePackDPrime P.m + (packPost2PadOff P.m ℓ + z.1.2.val) = e.val :=
    (congrArg (fun p => (cV6.symm p).val * lanePackDPrime P.m +
      (packPost2PadOff P.m ℓ + z.1.2.val)) hs).trans
      (packPost2_st8_fine_pad_val P eX hφ hc ℓ z).symm
  have hown : owner e = c :=
    pp2_refineFineList_owner (sh := sh7) (canonPhase5Fine P Rz hφ hc S ι ℓ) cA7 cA8 c e
      (Eq.mpr (congrArg (e ∈ ·) hfl_eq) (List.mem_singleton_self e))
  have hpa : canonPackArc P Rz hφ hc S ι ℓ (cA8 e) = cA7 c :=
    (cA7.apply_symm_apply _).symm.trans (congrArg cA7 hown)
  have hwd : sh8.b (cA8 e) = 0 :=
    (congrArg (canonPackWidth P Rz hφ hc S ι ℓ) (cA8.apply_symm_apply ef)).trans
      (pp2_st8_pad_width P hφ hc Rz S ι ℓ z)
  have hhp1_fP : fhP + 2 * (numA6 + iz.val) + 1 < fP :=
    lt_of_lt_of_le (packPost2_off_lt (by decide) (packPost2_stride_le c.isLt hFhFd))
      (Nat.le_add_right _ _)
  refine packPost2_spec_mono le_rfl
    (pp2_st8_padStep_raw hw P.m P.L' (packPost2PadCount P.m ℓ) (packPost2PadOff P.m ℓ)
      hpc0 h2pc hL'_w hdl_w hiz_h hn_eq he_val hAt300
      (packPost2_stride_off_lt c.isLt (by decide) hAt_w) hFh300 hhp1_fP
      (packPost2_off_lt iz.isLt hFdAi) (packPost2_stride_off_lt e.isLt (by decide) hAi_w)
      hwm hA0 hA1 hrI hrL hrA6 hrAt hrFh hrFb hrAi) ?_
  rintro w' ⟨hw_h0, hw_h1, hw_f, sa0, sa1, sa2, hf⟩
  have hlen : (fineList c).length = 1 := congrArg List.length hfl_eq
  refine ⟨⟨hw_h1.trans hlen.symm, le_of_eq hw_h0.symm,
      le_of_eq (congrArg₂ (· + ·) hw_h0 hlen), fun k => ?_⟩,
    fun x hx hn ⟨hs1, hs2, hs3⟩ => hf x hx hn (hs1 c rfl) hs2 (hs3 e hown)⟩
  have hk0 : k.val = 0 := Nat.lt_one_iff.mp (k.isLt.trans_eq hlen)
  have hke : (fineList c)[k.val]'k.isLt = e := pp2_getElem_singleton hfl_eq k
  have hf_addr : w' (fhP + 2 * c.val) + k.val = fP :=
    (congrArg₂ (· + ·) hw_h0 hk0).trans (Nat.add_zero fP)
  have hpak : cA7 c = canonPackArc P Rz hφ hc S ι ℓ (cA8 ((fineList c)[k.val]'k.isLt)) :=
    hpa.symm.trans (congrArg (fun x => canonPackArc P Rz hφ hc S ι ℓ (cA8 x)) hke.symm)
  exact ⟨(congrArg w' hf_addr).trans (hw_f.trans (congrArg Fin.val hke.symm)),
    (congrArg (fun x : Fin _ => w' (aiP + 3 * x.val)) hke).trans
      (sa0.trans (congrArg (fun x => (cV6.symm (sh7.src x)).val) hpak)),
    (congrArg (fun x : Fin _ => w' (aiP + 3 * x.val + 1)) hke).trans
      (sa1.trans (congrArg (fun x => (cV6.symm (sh7.dst x)).val) hpak)),
    (congrArg (fun x : Fin _ => w' (aiP + 3 * x.val + 2)) hke).trans
      (sa2.trans (hwd.symm.trans (congrArg (fun x => sh8.b (cA8 x)) hke.symm)))⟩

private lemma pp2_st8_fillPad_spec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ} (eX : Fin nX ≃ G.X)
    (hφ : P.PhiGood) (hc : P.RoleCounts) {C₀ : ℝ}
    (Rz : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)
    (S : LaneState G) (ι : CanonPackIdx P Rz S) (ℓ : Bool)
    {numA6 : ℕ}
    (cA6 : Fin numA6 ≃ ((canonPhase3 P Rz S ι).shape.mergeShape (canonLayoutHost P S ℓ)).Arc)
    {aTbl fhP fdP aiP : ℕ}
    (hAt300 : 300 ≤ aTbl)
    (hAtFh : aTbl + 3 * (numA6 + nX * lanePackJ (2 ^ P.m) * P.padCount ℓ * 2 ^ P.L') ≤ fhP)
    (hFhFd : fhP + 2 * (numA6 + nX * lanePackJ (2 ^ P.m) * P.padCount ℓ * 2 ^ P.L') ≤ fdP)
    (hFdAi : fdP + (nX * G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m)) *
        packPost2SurvEOff P.m ℓ 4 +
      nX * lanePackJ (2 ^ P.m) * P.padCount ℓ * 2 ^ P.L' ≤ aiP)
    (hAi_w : aiP + 3 * (nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackDPrime P.m) < 2 ^ w)
    (h2Dp_w : 2 * lanePackDPrime P.m ≤ 2 ^ w) (hDp_w : lanePackDPrime P.m < 2 ^ w)
    (hL'_w : P.L' < w) (hdl_w : packPost2DpLog P.m < w)
    (hZ_h : nX * lanePackJ (2 ^ P.m) * P.padCount ℓ * 2 ^ P.L' < 2 ^ (w - 1))
    {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hAT : let cV6 := packNewPosEquiv P eX
      let cA7 := padZeroArcEquiv cA6 (packPadZEquiv P eX ℓ)
      let sh7 := (canonPhase4Pad P Rz S ι ℓ).shape
      ∀ c, wm (aTbl + 3 * c.val) = (cV6.symm (sh7.src (cA7 c))).val ∧
        wm (aTbl + 3 * c.val + 1) = (cV6.symm (sh7.dst (cA7 c))).val)
    (hrL : wm dvOpPtr = P.L') (hrA6 : wm dvWireOff = numA6)
    (hrZ : wm dvValS = nX * lanePackJ (2 ^ P.m) * P.padCount ℓ * 2 ^ P.L')
    (hrΓ : wm dvNewArgs = nX * G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m))
    (hrAt : wm dvNewOpPtr = aTbl) (hrFh : wm dvOpCkt = fhP)
    (hrFd : wm dvOpNArgs = fdP) (hrAi : wm dvOpArgs = aiP) :
    let numΓ := nX * G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m)
    let numZ := nX * lanePackJ (2 ^ P.m) * P.padCount ℓ * 2 ^ P.L'
    let fdLo := fdP + numΓ * packPost2SurvEOff P.m ℓ 4
    let fdHi := fdLo + numZ
    let cV6 := packNewPosEquiv P eX
    let cA7 := padZeroArcEquiv cA6 (packPadZEquiv P eX ℓ)
    let cA8 := packPackedArcEquiv P eX hφ hc ℓ
    let sh7 := (canonPhase4Pad P Rz S ι ℓ).shape
    let sh8 := sh7.refineShape (canonPackArc P Rz hφ hc S ι ℓ) (canonPackWidth P Rz hφ hc S ι ℓ)
    let fineList := refineFineList (sh := sh7) (canonPhase5Fine P Rz hφ hc S ι ℓ) cA7 cA8
    let owner := fun e => cA7.symm (canonPackArc P Rz hφ hc S ι ℓ (cA8 e))
    packPost2Spec w R A u Dc (packSt8HFillPad P.m ℓ) (pp2_st8PadCost numZ w) wm
      (fun w' =>
        (∀ c, numA6 ≤ c.val →
          pp2_st8CoarseOK (sh8 := sh8) w' fhP fdLo fdHi aiP cV6 cA8 fineList c) ∧
        ∀ x, 32 ≤ x → x ∉ pp2_st8FillClobs →
          pp2_st8Safe fhP fdLo fdHi aiP owner (fun c => numA6 ≤ c.val) x → w' x = wm x) := by
  intro numΓ numZ fdLo fdHi cV6 cA7 cA8 sh7 sh8 fineList owner
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have hso_h : packPost2SurvEOff P.m ℓ 4 < 2 ^ (w - 1) :=
    packPost2_half_of_two_mul hw1 (lt_trans (packPost2_survEOff_le_dp P.m ℓ 4 le_rfl) hDp_w)
  have hFh300 : 300 ≤ fhP := le_trans hAt300 (packPost2_le_of_add_le hAtFh)
  have hFhLo : fhP + 2 * (numA6 + numZ) ≤ fdLo := le_trans hFhFd (Nat.le_add_right _ _)
  have hLoHi : fdLo ≤ fdHi := Nat.le_add_right _ _
  have hLo300 : 300 ≤ fdLo := le_trans hFh300 (packPost2_le_of_add_le hFhLo)
  have hAi300 : 300 ≤ aiP := le_trans hLo300 (le_trans hLoHi hFdAi)
  have hLo_w : fdLo < 2 ^ w :=
    lt_of_le_of_lt (le_trans hLoHi hFdAi) (packPost2_lt_of_add_lt hAi_w)
  have hFh_w : fhP < 2 ^ w := lt_of_le_of_lt (packPost2_le_of_add_le hFhLo) hLo_w
  have hmul_eq : fdP + packPost2SurvEOff P.m ℓ 4 * numΓ = fdLo :=
    congrArg (fdP + ·) (Nat.mul_comm _ _)
  refine packPost2_spec_seq hw1 hwm
    (packPost2_aAddMulC hw dvS1VertIdx dvOpNArgs dvNewArgs (packPost2SurvEOff P.m ℓ 4)
      (by decide) (by decide) hwm hrFd hrΓ hso_h (hmul_eq.symm ▸ hLo_w)) ?_
  intro w0 hw0 ⟨v0, f0⟩; rw [hmul_eq] at v0
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun i wi =>
    wi dvS1VertIdx = fdLo ∧
    (∀ c, numA6 ≤ c.val → c.val - numA6 < i →
      pp2_st8CoarseOK (sh8 := sh8) wi fhP fdLo (fdLo + i) aiP cV6 cA8 fineList c) ∧
    ∀ x, 32 ≤ x → x ∉ pp2_st8FillClobs →
      pp2_st8Safe fhP fdLo fdHi aiP owner (fun c => numA6 ≤ c.val) x → wi x = wm x
  refine packPost2_spec_mono le_rfl
    (packPost2_spec_for0_v hw dvI dvIBnd dvValS (by decide) (by decide) (by decide)
      (by decide) (by decide) (stepC := 300 * w + 2910) hw0
      ((f0 dvValS (by decide) (by decide)).trans hrZ) Inv ?_ ?_ ?_) ?_
  · intro i a b hf ⟨a0, a1, a2⟩
    exact ⟨(hf dvS1VertIdx (by decide) (by decide) (by decide)).trans a0,
      fun c h1 h2 => pp2_st8CoarseOK_frame_heap hFh300 hLo300 hAi300 (a1 c h1 h2)
        (fun _ hx => packPost2_fr2_heap hf (by decide) (by decide) hx),
      fun x hx hn hs => (hf x hx (packPost2_ne_of_notMem (by decide) hn)
        (packPost2_ne_of_notMem (by decide) hn)).trans (a2 x hx hn hs)⟩
  · exact ⟨v0, fun _ _ h => absurd h (Nat.not_lt_zero _),
      fun x hx hn _ => f0 x hx (packPost2_ne_of_notMem (by decide) hn)⟩
  · intro i hi wi hwi hxi hbi ⟨hfb, iok, ifr⟩
    have hlt_fh : ∀ x, 300 ≤ x → x < fhP → wi x = wm x := fun x hx hlt =>
      packPost2_fr_cl_rg_heap ifr (by decide) hx
        (pp2_st8Safe_out hFhLo hLoHi hFdAi (Or.inl hlt))
    have hAT_i : ∀ c, wi (aTbl + 3 * c.val) = (cV6.symm (sh7.src (cA7 c))).val ∧
        wi (aTbl + 3 * c.val + 1) = (cV6.symm (sh7.dst (cA7 c))).val := fun c => by
      obtain ⟨a0, a1⟩ := hAT c
      have hle := packPost2_stride_le c.isLt hAtFh
      have h300 := packPost2_ge_add hAt300 (3 * c.val)
      exact ⟨(hlt_fh _ h300
          (lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) hle)).trans a0,
        (hlt_fh _ (packPost2_ge_add h300 1) (packPost2_off_lt (by decide) hle)).trans a1⟩
    have hir : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ pp2_st8FillClobs → wi s = wm s := fun s hs hn =>
      ifr s hs.1 hn (pp2_st8Safe_out hFhLo hLoHi hFdAi (Or.inl (packPost2_lt300 hs.2 hFh300)))
    refine packPost2_spec_mono le_rfl
      (pp2_st8_padStep_spec hw P eX hφ hc Rz S ι ℓ cA6 ⟨i, hi⟩
        hAt300 (lt_of_le_of_lt hAtFh hFh_w) hFh300 hFhLo hFdAi hAi_w h2Dp_w hL'_w hdl_w
        (lt_trans hi hZ_h) hwi hAT_i hxi
        ((hir dvOpPtr (by decide) (by decide)).trans hrL)
        ((hir dvWireOff (by decide) (by decide)).trans hrA6)
        ((hir dvNewOpPtr (by decide) (by decide)).trans hrAt)
        ((hir dvOpCkt (by decide) (by decide)).trans hrFh) hfb
        ((hir dvOpArgs (by decide) (by decide)).trans hrAi)) ?_
    intro wi' ⟨hcok, fi'⟩
    have hi1_le : fdLo + i + 1 ≤ fdHi := by
      rw [Nat.add_assoc]; exact Nat.add_le_add_left hi fdLo
    have hreg : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ pp2_st8StepClobs → wi' s = wi s := fun s hs hn =>
      fi' s hs.1 hn (pp2_st8Safe_out (le_trans hFhLo (Nat.le_add_right _ _))
        (Nat.le_add_right _ _) (le_trans hi1_le hFdAi) (Or.inl (packPost2_lt300 hs.2 hFh300)))
    refine ⟨(hreg dvI (by decide) (by decide)).trans hxi,
      (hreg dvIBnd (by decide) (by decide)).trans hbi,
      (hreg dvS1VertIdx (by decide) (by decide)).trans hfb,
      fun c hc1 hc2 => ?_, fun x hx hn hs => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hc2 with hlt | heq
      · refine pp2_st8CoarseOK_widen le_rfl (Nat.add_le_add_left (Nat.le_succ i) fdLo) ?_
        exact pp2_st8CoarseOK_frame_safe hFh300 hFhLo
          (le_trans hFhLo (Nat.le_add_right _ _))
          (le_trans (packPost2_le_of_add_le hi1_le) hFdAi) (le_trans hi1_le hFdAi)
          (Or.inl le_rfl) (fun h => by
            have hv : c.val = numA6 + i := congrArg Fin.val h
            rw [hv, Nat.add_sub_cancel_left] at hlt; exact Nat.lt_irrefl i hlt)
          (pp2_refineFineList_owner (sh := sh7) _ cA7 cA8 c) (iok c hc1 hlt)
          (fun _ hx hsf => packPost2_fr_cl_rg_heap fi' (by decide) hx hsf)
      · have hceq : c = ⟨numA6 + i, Nat.add_lt_add_left hi numA6⟩ :=
          Fin.ext (by dsimp only; rw [← heq, Nat.add_sub_of_le hc1])
        rw [hceq]
        exact pp2_st8CoarseOK_widen (Nat.le_add_right _ _) (le_of_eq (Nat.add_assoc _ _ _)) hcok
    · exact (fi' x hx (packPost2_notMem_sub (by decide) hn)
        (pp2_st8Safe_mono (fun _ h => h ▸ Nat.le_add_right numA6 i)
          (Nat.le_add_right _ _) hi1_le hs)).trans (ifr x hx hn hs)
  · intro w' ⟨_, hok, hfr⟩
    exact ⟨fun c hc1 => hok c hc1 (Nat.sub_lt_left_of_lt_add hc1 c.isLt), hfr⟩

private lemma pp2_geom_frame32 {w1 w2 : ℕ → ℕ} {cf : CanonCfg} {b : cf.G.Arc → ℕ}
    {hpLo hp0 : ℕ} (h300 : 300 ≤ hpLo) (hS : SymGraphGeomMem w1 cf b hpLo hp0)
    (hfr : ∀ a, 32 ≤ a → w2 a = w1 a) : SymGraphGeomMem w2 cf b hpLo hp0 := by
  rcases hS with ⟨s0, s1, s2, s3, s4, s5, s6, sG, sW⟩
  have hg : w2 dvCurGraph = w1 dvCurGraph := hfr _ (by decide)
  have hw : w2 dvCurWidths = w1 dvCurWidths := hfr _ (by decide)
  have hG300 : 300 ≤ w1 dvCurGraph := le_trans h300 s4
  have hW300 : 300 ≤ w1 dvCurWidths := le_trans hG300 (packPost2_le_of_add_le s5)
  refine ⟨(hfr _ (by decide)).trans s0, (hfr _ (by decide)).trans s1,
    (hfr _ (by decide)).trans s2, (hfr _ (by decide)).trans s3,
    hg.symm ▸ s4, by rw [hg, hw]; exact s5, hw.symm ▸ s6, ?_, ?_⟩
  · dsimp only; rw [hg]
    exact packGraphTblMem_frame sG fun _ hx _ => hfr _ (packPost2_ge32 (le_trans hG300 hx))
  · intro ix ig h; dsimp only; rw [hw]
    exact (hfr _ (packPost2_ge32 (packPost2_ge_add (packPost2_ge_add hW300 _) _))).trans
      (sW ix ig h)

private lemma pp2_st8_sizes {w m nX L'' hp0 : ℕ} (hw : 9 ≤ w) (ℓ : Bool) (hnX : 0 < nX)
    (hEnd : hp0 + packSt8HeapSz m nX L'' < 2 ^ w) :
    let d := 2 ^ m; let J := lanePackJ d; let Q := lanePackQ d; let dp := lanePackDPrime m
    let numV := nX * J * 2 ^ L''; let numA8 := numV * dp
    let numΓ := numV * (d * Q); let numZ := numV * packPost2PadCount m ℓ
    numΓ * packPost2SurvEOff m ℓ 4 + numZ = numA8 ∧
    numΓ * 4 + numZ ≤ numA8 ∧
    hp0 + packPost2BaseSz m nX + 2 * (numΓ * 4 + numZ) + numA8 + 3 * numA8 ≤
      hp0 + packSt8HeapSz m nX L'' ∧
    numA8 < 2 ^ (w - 1) ∧ 2 * dp < 2 ^ w ∧ hp0 + nX * J * dp < 2 ^ w := by
  intro d J Q dp numV numA8 numΓ numZ
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have hJ1 : 1 ≤ J := le_of_lt (lt_trans (by decide : 1 < 12) (packColor_twelve_lt_lanePackJ m))
  have h2L : 1 ≤ 2 ^ L'' := Nat.one_le_two_pow
  have hV1 : 1 ≤ numV := Nat.mul_pos (Nat.mul_pos hnX hJ1) h2L
  have hfd : numΓ * packPost2SurvEOff m ℓ 4 + numZ = numA8 := by
    dsimp only [numΓ, numZ, numA8, d, Q, dp]
    rw [packPost2_survEOff_four, Nat.mul_assoc, ← packPost2PadOff, ← Nat.mul_add,
      packPost2_padOff_add_padCount]
  have h4 : numΓ * 4 ≤ numΓ * packPost2SurvEOff m ℓ 4 :=
    Nat.mul_le_mul_left numΓ
      ((packPost2_four_le_lParPref m ℓ).trans_eq (packPost2_survEOff_four m ℓ).symm)
  have hA7 : numΓ * 4 + numZ ≤ numA8 := hfd ▸ Nat.add_le_add_right h4 numZ
  have hnJd : nX * J * dp ≤ numA8 :=
    Nat.mul_le_mul_right dp (Nat.le_mul_of_pos_right (nX * J) h2L)
  have hbsz : packPost2BaseSz m nX ≤ numA8 :=
    (packPost2_base_sz_le m nX hnX).trans hnJd
  have hEnd' : hp0 + 7 * numA8 < 2 ^ w := hEnd
  have hdp_le : dp ≤ numA8 := Nat.le_mul_of_pos_left dp hV1
  refine ⟨hfd, hA7, ?_, packPost2_half_of_two_mul hw1 (by omega), by omega, by omega⟩
  change hp0 + packPost2BaseSz m nX + 2 * (numΓ * 4 + numZ) + numA8 + 3 * numA8 ≤
    hp0 + 7 * numA8
  omega

private lemma pp2_st8_setup_spec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (m L'' nX : ℕ) (ℓ : Bool) {oldFg aTbl baseEnd : ℕ}
    (hFg300 : 300 ≤ oldFg) (hFg3_w : oldFg + 3 < 2 ^ w)
    (hL'_w : L'' < w) (hdl_w : packPost2DpLog m < w)
    (hDp_w : lanePackDPrime m < 2 ^ w) (h2Dp_w : 2 * lanePackDPrime m < 2 ^ w)
    (hA7_le : nX * lanePackJ (2 ^ m) * 2 ^ L'' * (2 ^ m * lanePackQ (2 ^ m)) * 4 +
      nX * lanePackJ (2 ^ m) * 2 ^ L'' * packPost2PadCount m ℓ ≤
      nX * lanePackJ (2 ^ m) * 2 ^ L'' * lanePackDPrime m)
    (hAi_w : baseEnd + 2 * (nX * lanePackJ (2 ^ m) * 2 ^ L'' * (2 ^ m * lanePackQ (2 ^ m)) * 4 +
      nX * lanePackJ (2 ^ m) * 2 ^ L'' * packPost2PadCount m ℓ) +
      nX * lanePackJ (2 ^ m) * 2 ^ L'' * lanePackDPrime m < 2 ^ w)
    {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hrL : wm dvCurL = lanePackBits m + L'') (hrNX' : wm dvHidSum = nX * lanePackJ (2 ^ m))
    (hrFg : wm dvCurFg = oldFg) (hmAt : wm (oldFg + 3) = aTbl) (hrBe : wm dvTermBase = baseEnd) :
    let numV := nX * lanePackJ (2 ^ m) * 2 ^ L''
    let numA8 := numV * lanePackDPrime m
    let numΓ := numV * (2 ^ m * lanePackQ (2 ^ m))
    let numZ := numV * packPost2PadCount m ℓ
    let fdP := baseEnd + 2 * (numΓ * 4 + numZ)
    packPost2Spec w R A u Dc (packSt8HSetup m ℓ) (200 * w + 1710) wm
      (fun w' => w' dvOpPtr = L'' ∧ w' dvOpCnt = numV ∧ w' dvOpX = numA8 ∧
        w' dvNewArgs = numΓ ∧ w' dvWireOff = numΓ * 4 ∧ w' dvValS = numZ ∧
        w' dvNewOpPtr = aTbl ∧ w' dvOpCkt = baseEnd ∧ w' dvOpNArgs = fdP ∧
        w' dvOpArgs = fdP + numA8 ∧
        ∀ x, 32 ≤ x → x ∉ pp2_st8SetupClobs → w' x = wm x) := by
  intro numV numA8 numΓ numZ fdP
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have hdQ_h : 2 ^ m * lanePackQ (2 ^ m) < 2 ^ (w - 1) :=
    packPost2_half_of_two_mul hw1
      (lt_trans (packPost2_param_bounds m).2.2.2.2.2.2.2.2.2.2.2.1 hDp_w)
  have hpc_h : packPost2PadCount m ℓ < 2 ^ (w - 1) :=
    packPost2_half_of_two_mul hw1
      (lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.sub_le _ _)) h2Dp_w)
  have hA8_w : numA8 < 2 ^ w := lt_of_le_of_lt (Nat.le_add_left _ fdP) hAi_w
  have hV_w : numV < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (packDPrime_pos m)) hA8_w
  have hA7_w : numΓ * 4 + numZ < 2 ^ w := lt_of_le_of_lt hA7_le hA8_w
  have hA6_w : numΓ * 4 < 2 ^ w := packPost2_lt_of_add_lt hA7_w
  have hΓ_w : numΓ < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by decide : 0 < 4)) hA6_w
  have hZ_w : numZ < 2 ^ w := lt_of_le_of_lt (Nat.le_add_left _ _) hA7_w
  have hfd_w : fdP < 2 ^ w := packPost2_lt_of_add_lt hAi_w
  have hfd_eq : (numΓ * 4 + numZ) * 2 ^ 1 + baseEnd = fdP := by
    rw [pow_one]; dsimp only [fdP]; ring
  have hcost : 150 + (150 + (150 + ((100 * w + 200) + (150 + ((100 * w + 200) +
      (150 + (60 + (150 + (200 + 150))))))))) ≤ 200 * w + 1710 := le_of_eq (by ring)
  refine packPost2_spec_seq_le hw1 hcost hwm
    (packPost2_aSubC hw dvOpPtr dvCurL (lanePackBits m) (by decide) hwm hrL
      (Nat.le_add_right _ _)) ?_
  intro w1 hw1' ⟨v1, f1⟩; rw [Nat.add_sub_cancel_left] at v1
  have h1 : ∀ x, 32 ≤ x → x ∉ pp2_st8SetupClobs → w1 x = wm x :=
    fun x hx hn => f1 x hx (packPost2_ne_of_notMem (by decide) hn)
  refine packPost2_spec_seq hw1 hw1'
    (packPost2_aShlV hw dvOpCnt dvHidSum dvOpPtr (by decide) (by decide) hw1'
      ((h1 dvHidSum (by decide) (by decide)).trans hrNX') v1 hL'_w hV_w) ?_
  intro w2 hw2' ⟨v2, f2⟩; have h2 := packPost2_fr_step h1 f2 (by decide)
  refine packPost2_spec_seq hw1 hw2'
    (packPost2_aShlC hw dvOpX dvOpCnt (packPost2DpLog m) (by decide) hw2' v2 hdl_w
      (by rw [packPost2_two_pow_dplog]; exact hA8_w)) ?_
  intro w3 hw3' ⟨v3, f3⟩; rw [packPost2_two_pow_dplog] at v3
  have h3 := packPost2_fr_step h2 f3 (by decide)
  refine packPost2_spec_seq hw1 hw3'
    (packPost2_aMulC hw dvNewArgs dvOpCnt (2 ^ m * lanePackQ (2 ^ m)) (by decide) hw3'
      ((f3 dvOpCnt (by decide) (by decide)).trans v2) hdQ_h hΓ_w) ?_
  intro w4 hw4' ⟨v4, f4⟩; have h4 := packPost2_fr_step h3 f4 (by decide)
  refine packPost2_spec_seq hw1 hw4'
    (packPost2_aShlC hw dvWireOff dvNewArgs 2 (by decide) hw4' v4
      (lt_of_lt_of_le (by decide) hw) hA6_w) ?_
  intro w5 hw5' ⟨v5, f5⟩; have h5 := packPost2_fr_step h4 f5 (by decide)
  refine packPost2_spec_seq hw1 hw5'
    (packPost2_aMulC hw dvValS dvOpCnt (packPost2PadCount m ℓ) (by decide) hw5'
      ((f5 dvOpCnt (by decide) (by decide)).trans ((f4 dvOpCnt (by decide) (by decide)).trans
        ((f3 dvOpCnt (by decide) (by decide)).trans v2))) hpc_h hZ_w) ?_
  intro w6 hw6' ⟨v6, f6⟩; have h6 := packPost2_fr_step h5 f6 (by decide)
  refine packPost2_spec_seq hw1 hw6'
    (packPost2_aLoadAddC hw dvNewOpPtr dvCurFg 3 (by decide) hw6'
      ((h6 dvCurFg (by decide) (by decide)).trans hrFg) (packPost2_ge32 hFg300) hFg3_w
      ((packPost2_fr_cl_heap h6 (by decide) (packPost2_ge_add hFg300 3)).trans hmAt)) ?_
  intro w7 hw7' ⟨v7, f7⟩; have h7 := packPost2_fr_step h6 f7 (by decide)
  refine packPost2_spec_seq hw1 hw7'
    (packPost2_aV hw dvOpCkt dvTermBase (by decide) hw7'
      ((h7 dvTermBase (by decide) (by decide)).trans hrBe)) ?_
  intro w8 hw8' ⟨v8, f8⟩; have h8 := packPost2_fr_step h7 f8 (by decide)
  have hA6_8 : w8 dvWireOff = numΓ * 4 :=
    (f8 dvWireOff (by decide) (by decide)).trans ((f7 dvWireOff (by decide) (by decide)).trans
      ((f6 dvWireOff (by decide) (by decide)).trans v5))
  have hZ_8 : w8 dvValS = numZ :=
    (f8 dvValS (by decide) (by decide)).trans ((f7 dvValS (by decide) (by decide)).trans v6)
  refine packPost2_spec_seq hw1 hw8'
    (packPost2_aAddV hw dvTmp1 dvWireOff dvValS (by decide) (by decide) hw8' hA6_8 hZ_8 hA7_w) ?_
  intro w9 hw9' ⟨v9, f9⟩; have h9 := packPost2_fr_step h8 f9 (by decide)
  refine packPost2_spec_seq hw1 hw9'
    (packPost2_aShlAdd hw dvOpNArgs dvTmp1 1 dvOpCkt (by decide) (by decide) hw9' v9
      ((f9 dvOpCkt (by decide) (by decide)).trans v8) (lt_of_lt_of_le (by decide) hw)
      (hfd_eq.symm ▸ hfd_w)) ?_
  intro w10 hw10' ⟨v10, f10⟩; rw [hfd_eq] at v10; have h10 := packPost2_fr_step h9 f10 (by decide)
  have h10_6 : ∀ s, 32 ≤ s → s ∉ ([dvNewOpPtr, dvOpCkt, dvTmp1, dvOpNArgs] : List ℕ) →
      w10 s = w6 s := fun s hs hn =>
    (f10 s hs (packPost2_ne_of_notMem (by decide) hn)).trans
      ((f9 s hs (packPost2_ne_of_notMem (by decide) hn)).trans
        ((f8 s hs (packPost2_ne_of_notMem (by decide) hn)).trans
          (f7 s hs (packPost2_ne_of_notMem (by decide) hn))))
  have h6_3 : ∀ s, 32 ≤ s → s ∉ ([dvNewArgs, dvWireOff, dvValS] : List ℕ) → w6 s = w3 s :=
    fun s hs hn => (f6 s hs (packPost2_ne_of_notMem (by decide) hn)).trans
      ((f5 s hs (packPost2_ne_of_notMem (by decide) hn)).trans
        (f4 s hs (packPost2_ne_of_notMem (by decide) hn)))
  have hA8_10 : w10 dvOpX = numA8 :=
    (h10_6 dvOpX (by decide) (by decide)).trans ((h6_3 dvOpX (by decide) (by decide)).trans v3)
  refine packPost2_spec_mono le_rfl
    (packPost2_aAddV hw dvOpArgs dvOpNArgs dvOpX (by decide) (by decide) hw10' v10 hA8_10 hAi_w) ?_
  intro w11 ⟨v11, f11⟩
  have h11_6 : ∀ s, 32 ≤ s → s ∉ ([dvNewOpPtr, dvOpCkt, dvTmp1, dvOpNArgs, dvOpArgs] : List ℕ) →
      w11 s = w6 s := fun s hs hn =>
    (f11 s hs (packPost2_ne_of_notMem (by decide) hn)).trans
      (h10_6 s hs (packPost2_notMem_sub (by decide) hn))
  have h11_3 : ∀ s, 32 ≤ s →
      s ∉ ([dvNewArgs, dvWireOff, dvValS, dvNewOpPtr, dvOpCkt, dvTmp1, dvOpNArgs, dvOpArgs] :
        List ℕ) → w11 s = w3 s := fun s hs hn =>
    (h11_6 s hs (packPost2_notMem_sub (by decide) hn)).trans
      (h6_3 s hs (packPost2_notMem_sub (by decide) hn))
  exact ⟨(h11_3 dvOpPtr (by decide) (by decide)).trans
      ((f3 dvOpPtr (by decide) (by decide)).trans ((f2 dvOpPtr (by decide) (by decide)).trans v1)),
    (h11_3 dvOpCnt (by decide) (by decide)).trans ((f3 dvOpCnt (by decide) (by decide)).trans v2),
    (f11 dvOpX (by decide) (by decide)).trans hA8_10,
    (h11_6 dvNewArgs (by decide) (by decide)).trans ((f6 dvNewArgs (by decide) (by decide)).trans
      ((f5 dvNewArgs (by decide) (by decide)).trans v4)),
    (h11_6 dvWireOff (by decide) (by decide)).trans ((f6 dvWireOff (by decide) (by decide)).trans
      v5),
    (h11_6 dvValS (by decide) (by decide)).trans v6,
    (f11 dvNewOpPtr (by decide) (by decide)).trans ((f10 dvNewOpPtr (by decide) (by decide)).trans
      ((f9 dvNewOpPtr (by decide) (by decide)).trans
        ((f8 dvNewOpPtr (by decide) (by decide)).trans v7))),
    (f11 dvOpCkt (by decide) (by decide)).trans ((f10 dvOpCkt (by decide) (by decide)).trans
      ((f9 dvOpCkt (by decide) (by decide)).trans v8)),
    (f11 dvOpNArgs (by decide) (by decide)).trans v10, v11,
    packPost2_fr_step h10 f11 (by decide)⟩

private lemma pp2_st8_body_spec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (cf : CanonCfg) (m L'' : ℕ) (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'')
    (b : cf.G.Arc → ℕ) {C₀ : ℝ}
    (Rz : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)
    (ι : CanonPackIdx (canonPackSetup cf.G hd hL cf.eX) Rz (packDummy b)) (ℓ : Bool)
    {hpLo hp0 colP phiP oldFg aTbl : ℕ}
    (hnX : 0 < cf.nX) (h300 : 300 ≤ hpLo)
    (hCpLo : hpLo ≤ colP) (hCpHi : colP + cf.nX ≤ hp0)
    (hPpLo : hpLo ≤ phiP) (hPpHi : phiP + cf.nX ≤ hp0)
    (hFgLo : hpLo ≤ oldFg) (hFg3 : oldFg + 3 < hp0) (hAtLo : hpLo ≤ aTbl)
    (hEnd : hp0 + packSt8HeapSz m cf.nX L'' < 2 ^ w) (hDp_w : lanePackDPrime m < 2 ^ w)
    {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hS : SymGraphGeomMem wm cf b hpLo hp0) (hPC : PackColorMem wm colP phiP cf hd hL)
    (hAtHi :
      let P := canonPackSetup cf.G hd hL cf.eX; let S := packDummy b
      let numΓ := cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m)
      let cA5 : Fin (0 + numΓ * Fintype.card six_site_net.E) ≃ (canonPhase3 P Rz S ι).shape.Arc :=
        substArcEquiv (N := six_site_net) (packNonDemEquiv P Rz S) (packPieceEquiv P cf.eX)
      let cV6 := packNewPosEquiv P cf.eX
      let numA6 := (mergeExtArcList
        (fun e => (cV6.symm (canonLayoutHost P S ℓ ((canonPhase3 P Rz S ι).shape.src (cA5 e)))).val)
        (fun e => (cV6.symm (canonLayoutHost P S ℓ ((canonPhase3 P Rz S ι).shape.dst (cA5 e)))).val)
        (0 + numΓ * Fintype.card six_site_net.E)).length
      aTbl + 3 * (numA6 + cf.nX * lanePackJ (2 ^ P.m) * P.padCount ℓ * 2 ^ P.L') ≤ hp0)
    (hAT :
      let P := canonPackSetup cf.G hd hL cf.eX; let S := packDummy b
      let numΓ := cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m)
      let cA5 : Fin (0 + numΓ * Fintype.card six_site_net.E) ≃ (canonPhase3 P Rz S ι).shape.Arc :=
        substArcEquiv (N := six_site_net) (packNonDemEquiv P Rz S) (packPieceEquiv P cf.eX)
      let cV6 := packNewPosEquiv P cf.eX
      let cA6 := mergeExtArcEquiv (sh := (canonPhase3 P Rz S ι).shape) cA5 cV6
        (canonLayoutHost P S ℓ)
      let cA7 := padZeroArcEquiv cA6 (packPadZEquiv P cf.eX ℓ)
      let sh7 := (canonPhase4Pad P Rz S ι ℓ).shape
      ∀ c, wm (aTbl + 3 * c.val) = (cV6.symm (sh7.src (cA7 c))).val ∧
        wm (aTbl + 3 * c.val + 1) = (cV6.symm (sh7.dst (cA7 c))).val ∧
        wm (aTbl + 3 * c.val + 2) = sh7.b (cA7 c))
    (hmAt : wm (oldFg + 3) = aTbl)
    (hrC : wm dvColArrPtr = colP) (hrP : wm dvPhiArrPtr = phiP)
    (hrFg : wm dvCurFg = oldFg) (hrHp : wm dvHeap = hp0) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let hφ := canonPackSetup_phiGood cf.G hd hL cf.eX
    let hc := P.roleCounts
    let S := packDummy b
    let numV := cf.nX * lanePackJ (2 ^ P.m) * 2 ^ P.L'
    let numA8 := numV * lanePackDPrime P.m
    let numΓ := cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m)
    let cA5 : Fin (0 + numΓ * Fintype.card six_site_net.E) ≃ (canonPhase3 P Rz S ι).shape.Arc :=
      substArcEquiv (N := six_site_net) (packNonDemEquiv P Rz S) (packPieceEquiv P cf.eX)
    let cV6 := packNewPosEquiv P cf.eX
    let cA6 := mergeExtArcEquiv (sh := (canonPhase3 P Rz S ι).shape) cA5 cV6
      (canonLayoutHost P S ℓ)
    let cA7 := padZeroArcEquiv cA6 (packPadZEquiv P cf.eX ℓ)
    let cA8 := packPackedArcEquiv P cf.eX hφ hc ℓ
    let numA6 := (mergeExtArcList
      (fun e => (cV6.symm (canonLayoutHost P S ℓ ((canonPhase3 P Rz S ι).shape.src (cA5 e)))).val)
      (fun e => (cV6.symm (canonLayoutHost P S ℓ ((canonPhase3 P Rz S ι).shape.dst (cA5 e)))).val)
      (0 + numΓ * Fintype.card six_site_net.E)).length
    let numA7 := numA6 + cf.nX * lanePackJ (2 ^ P.m) * P.padCount ℓ * 2 ^ P.L'
    let sh7 := (canonPhase4Pad P Rz S ι ℓ).shape
    let sh8 := sh7.refineShape (canonPackArc P Rz hφ hc S ι ℓ) (canonPackWidth P Rz hφ hc S ι ℓ)
    let fineList := refineFineList (sh := sh7) (canonPhase5Fine P Rz hφ hc S ι ℓ) cA7 cA8
    let bodyC := 80000 * (cf.nX * lanePackJ (2 ^ m) * 2 ^ L'' *
      lanePackDPrime m * lanePackDPrime m) * (w + 1) + 1880
    packPost2Spec w R A u Dc (packSt8HBody m ℓ) bodyC wm
      (fun wm' =>
        hp0 ≤ wm' dvHeap ∧ wm' dvHeap ≤ hp0 + packSt8HeapSz m cf.nX L'' ∧
        wm' dvP2 = numV ∧ wm' dvTmpD = numA8 ∧
        300 ≤ wm' dvWorkA ∧ wm' dvWorkA + 2 * numA7 ≤ wm' dvHeap ∧
        300 ≤ wm' dvWorkC ∧ wm' dvWorkC + 3 * numA8 ≤ wm' dvHeap ∧
        (∀ c : Fin numA7, let fP := wm' (wm' dvWorkA + 2 * c.val)
          wm' (wm' dvWorkA + 2 * c.val + 1) = (fineList c).length ∧
          (0 < (fineList c).length → 300 ≤ fP ∧ fP + (fineList c).length ≤ wm' dvHeap) ∧
          ∀ k : Fin (fineList c).length, wm' (fP + k.val) = ((fineList c)[k.val]'k.isLt).val) ∧
        (∀ e : Fin numA8,
          wm' (wm' dvWorkC + 3 * e.val) = (cV6.symm (sh8.src (cA8 e))).val ∧
          wm' (wm' dvWorkC + 3 * e.val + 1) = (cV6.symm (sh8.dst (cA8 e))).val ∧
          wm' (wm' dvWorkC + 3 * e.val + 2) = sh8.b (cA8 e)) ∧
        ∀ x, 32 ≤ x → x ∉ packSt8Clobs → (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro P hφ hc S numV numA8 numΓ cA5 cV6 cA6 cA7 cA8 numA6 numA7 sh7 sh8 fineList bodyC
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have h512 := packPost2_512 hw
  have h3h : 3 < 2 ^ (w - 1) := packPost2_half_of_two_mul hw1 (lt_of_lt_of_le (by decide) h512)
  set d := 2 ^ m; set J := lanePackJ d; set Q := lanePackQ d; set dp := lanePackDPrime m
  set nV := cf.nX * J * 2 ^ L''; set nA8 := nV * dp
  set nΓ := nV * (d * Q); set nZ := nV * packPost2PadCount m ℓ
  obtain ⟨hfd_eq, hA7_le, hhp_le, hA8_h, h2Dp_w, hBase_w⟩ := pp2_st8_sizes hw ℓ hnX hEnd
  have hhp_w : hp0 < 2 ^ w := packPost2_lt_of_add_lt hEnd
  obtain ⟨_, _, hL'_w, hdl_w⟩ := packPost2_geom_shift_bounds hd hL hnX hS hhp_w hDp_w
  have hΓ_eq : numΓ = nΓ := by
    change cf.nX * cf.G.d * J * 2 ^ L'' * Q = cf.nX * J * 2 ^ L'' * (d * Q); rw [hd]; ring
  have hZ_eq : cf.nX * J * P.padCount ℓ * 2 ^ L'' = nZ := by
    rw [packPost2_padCount_eq P ℓ]
    change cf.nX * J * packPost2PadCount m ℓ * 2 ^ L'' =
      cf.nX * J * 2 ^ L'' * packPost2PadCount m ℓ; ring
  have hA6_eq : numA6 = numΓ * 4 := packPost2_cA6_length P hφ cf.eX Rz S ι ℓ
  have hA7_eq : numA7 = nΓ * 4 + nZ := by
    change numA6 + cf.nX * J * P.padCount ℓ * 2 ^ L'' = nΓ * 4 + nZ
    rw [hA6_eq, hΓ_eq, hZ_eq]
  set rankP := hp0 + 9 * (cf.nX * (d * Q))
  set fhP := hp0 + packPost2BaseSz m cf.nX
  set fdP := fhP + 2 * (nΓ * 4 + nZ)
  set aiP := fdP + nA8
  set hpEnd := aiP + 3 * nA8
  have hhpEnd_w : hpEnd < 2 ^ w := lt_of_le_of_lt hhp_le hEnd
  have hAi_lt_w : aiP < 2 ^ w := packPost2_lt_of_add_lt hhpEnd_w
  have hhp300 : 300 ≤ hp0 := le_trans (le_trans h300 hFgLo)
    (le_of_lt (packPost2_lt_of_add_lt hFg3))
  have hRk300 : 300 ≤ rankP := packPost2_ge_add hhp300 _
  have hAt300 : 300 ≤ aTbl := le_trans h300 hAtLo
  have hRkFh : rankP + 3 * (cf.nX * (cf.G.d * J * Q)) ≤ fhP := by
    rw [hd]; dsimp only [rankP, fhP, packPost2BaseSz, d, J, Q]
    rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.le_add_right _ _) hp0
  have hFh300 : 300 ≤ fhP := packPost2_ge_add hhp300 _
  have hAtFh : aTbl + 3 * numA7 ≤ fhP := le_trans hAtHi (Nat.le_add_right _ _)
  have hFhFd : fhP + 2 * numA7 ≤ fdP := le_of_eq (congrArg (fun x => fhP + 2 * x) hA7_eq)
  have hFdZ_ai : fdP + numΓ * packPost2SurvEOff m ℓ 4 + cf.nX * J * P.padCount ℓ * 2 ^ L'' ≤
      aiP := by
    rw [hΓ_eq, hZ_eq, Nat.add_assoc, hfd_eq]
  have hFd_ai : fdP + numΓ * packPost2SurvEOff m ℓ 4 ≤ aiP := packPost2_le_of_add_le hFdZ_ai
  have hΓ_h : numΓ < 2 ^ (w - 1) := by
    rw [hΓ_eq]
    exact lt_of_le_of_lt (le_trans (Nat.le_mul_of_pos_right nΓ (by decide : 0 < 4))
      (le_trans (Nat.le_add_right _ nZ) hA7_le)) hA8_h
  have hZ_h : cf.nX * J * P.padCount ℓ * 2 ^ L'' < 2 ^ (w - 1) := by
    rw [hZ_eq]; exact lt_of_le_of_lt (le_trans (Nat.le_add_left _ _) hA7_le) hA8_h
  have hcost : packPost2RoleRankCost m cf.nX w + ((200 * w + 1710) +
      (pp2_st8SurvCost numΓ (lPar m (packPost2SurvAt ℓ 0)) w +
      (pp2_st8SurvCost numΓ (lPar m (packPost2SurvAt ℓ 1)) w +
      (pp2_st8SurvCost numΓ (lPar m (packPost2SurvAt ℓ 2)) w +
      (pp2_st8SurvCost numΓ (lPar m (packPost2SurvAt ℓ 3)) w +
      (pp2_st8PadCost (cf.nX * J * P.padCount ℓ * 2 ^ L'') w + (100 * w + 540))))))) ≤ bodyC := by
    rw [hΓ_eq, hZ_eq]
    have hc0 := pp2_st8_cost_le m cf.nX L'' w ℓ hnX
    dsimp only [packSt8Cost, bodyC] at hc0 ⊢
    refine Nat.le_of_add_le_add_left (show 120 + _ ≤ 120 + _ from ?_)
    exact (le_of_eq (Nat.add_assoc 60 60 _)).trans
      (hc0.trans_eq (by rw [show (2000 : ℕ) = 1880 + 120 by rfl, ← Nat.add_assoc, Nat.add_comm]))
  have hrL_wm : wm dvCurL = lanePackBits m + L'' := hS.2.2.1.trans hL
  refine packPost2_spec_seq_le hw1 hcost hwm
    (packPost2HBuildRoleRank_spec hw hd hL b ℓ hnX h300 hCpLo hCpHi hPpLo hPpHi hBase_w hDp_w
      hwm hS hPC hrC hrP hrHp) ?_
  intro w1 hw1' ⟨_, rRk1, _, rNX'1, rBe1, _, hRank1, f1⟩
  have h1r : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ packPost2RoleRankClobs → w1 s = wm s :=
    fun _ hs hn => packPost2_fr_cl_reg f1 hhp300 hs hn
  refine packPost2_spec_seq hw1 hw1'
    (pp2_st8_setup_spec hw m L'' cf.nX ℓ (le_trans h300 hFgLo) (lt_trans hFg3 hhp_w)
      hL'_w hdl_w hDp_w h2Dp_w hA7_le hAi_lt_w hw1'
      ((h1r dvCurL (by decide) (by decide)).trans hrL_wm) rNX'1
      ((h1r dvCurFg (by decide) (by decide)).trans hrFg)
      ((packPost2_fr_cl_rg_heap f1 (by decide) (packPost2_ge_add (le_trans h300 hFgLo) 3)
        (Or.inl hFg3)).trans hmAt) rBe1) ?_
  intro w2 hw2' ⟨rL2, rV2, rA82, rΓ2, rA62, rZ2, rAt2, rFh2, rFd2, rAi2, f2⟩
  have hRank2 : packPost2RankTblMem w2 rankP P cf.eX ℓ :=
    packPost2RankTblMem_frame hRank1 fun _ hx _ =>
      packPost2_fr_cl_heap f2 (by decide) (le_trans hRk300 hx)
  have rRk2 : w2 dvChildBase = rankP := (f2 dvChildBase (by decide) (by decide)).trans rRk1
  have hAT2 : ∀ c : Fin numA7,
      w2 (aTbl + 3 * c.val) = (cV6.symm (sh7.src (cA7 c))).val ∧
      w2 (aTbl + 3 * c.val + 1) = (cV6.symm (sh7.dst (cA7 c))).val ∧
      w2 (aTbl + 3 * c.val + 2) = sh7.b (cA7 c) := fun c => by
    obtain ⟨a0, a1, a2⟩ := hAT c
    have hle := packPost2_stride_le c.isLt hAtHi
    have h3 := packPost2_ge_add hAt300 (3 * c.val)
    have hk : ∀ r, r < 3 → w2 (aTbl + 3 * c.val + r) = wm (aTbl + 3 * c.val + r) := fun r hr =>
      (packPost2_fr_cl_heap f2 (by decide) (packPost2_ge_add h3 r)).trans
        (packPost2_fr_cl_rg_heap f1 (by decide) (packPost2_ge_add h3 r)
          (Or.inl (packPost2_off_lt hr hle)))
    exact ⟨(Nat.add_zero _ ▸ hk 0 (by decide)).trans a0,
      (hk 1 (by decide)).trans a1, (hk 2 (by decide)).trans a2⟩
  let owner : Fin numA8 → Fin numA7 := fun e => cA7.symm (canonPackArc P Rz hφ hc S ι ℓ (cA8 e))
  let fdB : ℕ → ℕ := fun k => fdP + numΓ * packPost2SurvEOff m ℓ k
  have hfdB_mono : ∀ {a b}, a ≤ b → fdB a ≤ fdB b := fun h =>
    Nat.add_le_add_left (Nat.mul_le_mul_left numΓ (packPost2_survEOff_mono m ℓ h)) fdP
  have hfdB_lo : ∀ k, fhP + 2 * numA7 ≤ fdB k := fun _ => le_trans hFhFd (Nat.le_add_right _ _)
  have hfdB_hi : ∀ k, k ≤ 4 → fdB k ≤ aiP := fun _ hk => le_trans (hfdB_mono hk) hFd_ai
  have hrunS : ∀ (uf : Fin 4) (wa : ℕ → ℕ), (∀ x, wa x < 2 ^ w) →
      (∀ x, 32 ≤ x → x ∉ pp2_st8FillClobs → x < fhP → wa x = w2 x) →
      packPost2Spec w R A u Dc (packSt8HFillSurv m ℓ uf)
        (pp2_st8SurvCost numΓ (lPar m (packPost2SurvAt ℓ uf)) w) wa
        (fun wb =>
          (∀ c : Fin numA7, c.val < numA6 → c.val % 4 = uf.val →
            pp2_st8CoarseOK (sh8 := sh8) wb fhP (fdB uf.val) (fdB (uf.val + 1)) aiP
              cV6 cA8 fineList c) ∧
          ∀ x, 32 ≤ x → x ∉ pp2_st8FillClobs →
            pp2_st8Safe fhP (fdB uf.val) (fdB (uf.val + 1)) aiP owner
              (fun c => c.val < numA6 ∧ c.val % 4 = uf.val) x → wb x = wa x) := by
    intro uf wa hwa hfa
    have hRk_a : packPost2RankTblMem wa rankP P cf.eX ℓ :=
      packPost2RankTblMem_frame hRank2 fun _ hx1 hx2 =>
        packPost2_fr_cl_rg_heap hfa (by decide) (le_trans hRk300 hx1) (lt_of_lt_of_le hx2 hRkFh)
    have hAT_a : ∀ c : Fin numA7,
        wa (aTbl + 3 * c.val) = (cV6.symm (sh7.src (cA7 c))).val ∧
        wa (aTbl + 3 * c.val + 1) = (cV6.symm (sh7.dst (cA7 c))).val ∧
        wa (aTbl + 3 * c.val + 2) = sh7.b (cA7 c) := fun c => by
      obtain ⟨a0, a1, a2⟩ := hAT2 c
      have hle := packPost2_stride_le c.isLt hAtFh
      have h3 := packPost2_ge_add hAt300 (3 * c.val)
      have hk : ∀ r, r < 3 → wa (aTbl + 3 * c.val + r) = w2 (aTbl + 3 * c.val + r) := fun r hr =>
        packPost2_fr_cl_rg_heap hfa (by decide) (packPost2_ge_add h3 r) (packPost2_off_lt hr hle)
      exact ⟨(Nat.add_zero _ ▸ hk 0 (by decide)).trans a0,
        (hk 1 (by decide)).trans a1, (hk 2 (by decide)).trans a2⟩
    have har : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ pp2_st8FillClobs → wa s = w2 s :=
      fun s hs hn => hfa s hs.1 hn (packPost2_lt300 hs.2 hFh300)
    exact pp2_st8_fillSurv_spec hw P cf.eX hφ hc Rz S ι ℓ uf cA6 hA6_eq
      (fun iγ => packPost2_cA6_apply P hφ cf.eX Rz S ι ℓ iγ uf)
      hRk300 hRkFh hAt300 hAtFh hFhFd hFd_ai hhpEnd_w hDp_w hL'_w hdl_w hΓ_h hwa hRk_a hAT_a
      ((har dvOpPtr (by decide) (by decide)).trans rL2)
      ((har dvChildBase (by decide) (by decide)).trans rRk2)
      ((har dvNewOpPtr (by decide) (by decide)).trans rAt2)
      ((har dvNewArgs (by decide) (by decide)).trans (rΓ2.trans hΓ_eq.symm))
      ((har dvOpCkt (by decide) (by decide)).trans rFh2)
      ((har dvOpNArgs (by decide) (by decide)).trans rFd2)
      ((har dvOpArgs (by decide) (by decide)).trans rAi2)
  have hso : ∀ (k : ℕ), k < 4 → ∀ {T x}, (x < fhP ∨ hpEnd ≤ x) →
      pp2_st8Safe fhP (fdB k) (fdB (k + 1)) aiP owner T x := fun k hk _ _ h =>
    pp2_st8Safe_out (hfdB_lo k) (hfdB_mono (Nat.le_succ k)) (hfdB_hi (k + 1) hk) h
  refine packPost2_spec_seq hw1 hw2' (hrunS 0 w2 hw2' fun _ _ _ _ => rfl) ?_
  intro w3 hw3' ⟨ok0, f3⟩
  have h3_2 : ∀ x, 32 ≤ x → x ∉ pp2_st8FillClobs → (x < fhP ∨ hpEnd ≤ x) → w3 x = w2 x :=
    fun x hx hn h => f3 x hx hn (hso 0 (by decide) h)
  refine packPost2_spec_seq hw1 hw3' (hrunS 1 w3 hw3' fun x hx hn h => h3_2 x hx hn (Or.inl h)) ?_
  intro w4 hw4' ⟨ok1, f4⟩
  have h4_2 : ∀ x, 32 ≤ x → x ∉ pp2_st8FillClobs → (x < fhP ∨ hpEnd ≤ x) → w4 x = w2 x :=
    fun x hx hn h => (f4 x hx hn (hso 1 (by decide) h)).trans (h3_2 x hx hn h)
  refine packPost2_spec_seq hw1 hw4' (hrunS 2 w4 hw4' fun x hx hn h => h4_2 x hx hn (Or.inl h)) ?_
  intro w5 hw5' ⟨ok2, f5⟩
  have h5_2 : ∀ x, 32 ≤ x → x ∉ pp2_st8FillClobs → (x < fhP ∨ hpEnd ≤ x) → w5 x = w2 x :=
    fun x hx hn h => (f5 x hx hn (hso 2 (by decide) h)).trans (h4_2 x hx hn h)
  refine packPost2_spec_seq hw1 hw5' (hrunS 3 w5 hw5' fun x hx hn h => h5_2 x hx hn (Or.inl h)) ?_
  intro w6 hw6' ⟨ok3, f6⟩
  have h6_2 : ∀ x, 32 ≤ x → x ∉ pp2_st8FillClobs → (x < fhP ∨ hpEnd ≤ x) → w6 x = w2 x :=
    fun x hx hn h => (f6 x hx hn (hso 3 (by decide) h)).trans (h5_2 x hx hn h)
  have h6r : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ pp2_st8FillClobs → w6 s = w2 s :=
    fun _ hs hn => packPost2_fr_cl_reg h6_2 hFh300 hs hn
  have hAT6 : ∀ c : Fin numA7,
      w6 (aTbl + 3 * c.val) = (cV6.symm (sh7.src (cA7 c))).val ∧
      w6 (aTbl + 3 * c.val + 1) = (cV6.symm (sh7.dst (cA7 c))).val := fun c => by
    obtain ⟨a0, a1, _⟩ := hAT2 c
    have hle := packPost2_stride_le c.isLt hAtFh
    have h3 := packPost2_ge_add hAt300 (3 * c.val)
    exact ⟨(packPost2_fr_cl_rg_heap h6_2 (by decide) h3
        (Or.inl (lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) hle))).trans a0,
      (packPost2_fr_cl_rg_heap h6_2 (by decide) (packPost2_ge_add h3 1)
        (Or.inl (packPost2_off_lt (by decide) hle))).trans a1⟩
  refine packPost2_spec_seq hw1 hw6'
    (pp2_st8_fillPad_spec hw P cf.eX hφ hc Rz S ι ℓ cA6 hAt300 hAtFh hFhFd hFdZ_ai hhpEnd_w
      (le_of_lt h2Dp_w) hDp_w hL'_w hdl_w hZ_h hw6' hAT6
      ((h6r dvOpPtr (by decide) (by decide)).trans rL2)
      ((h6r dvWireOff (by decide) (by decide)).trans
        (rA62.trans ((congrArg (· * 4) hΓ_eq.symm).trans hA6_eq.symm)))
      ((h6r dvValS (by decide) (by decide)).trans (rZ2.trans hZ_eq.symm))
      ((h6r dvNewArgs (by decide) (by decide)).trans (rΓ2.trans hΓ_eq.symm))
      ((h6r dvNewOpPtr (by decide) (by decide)).trans rAt2)
      ((h6r dvOpCkt (by decide) (by decide)).trans rFh2)
      ((h6r dvOpNArgs (by decide) (by decide)).trans rFd2)
      ((h6r dvOpArgs (by decide) (by decide)).trans rAi2)) ?_
  intro w7 hw7' ⟨okP, f7⟩
  have h7_2 : ∀ x, 32 ≤ x → x ∉ pp2_st8FillClobs → (x < fhP ∨ hpEnd ≤ x) → w7 x = w2 x :=
    fun x hx hn h => (f7 x hx hn (pp2_st8Safe_out (hfdB_lo 4) (Nat.le_add_right _ _)
      hFdZ_ai h)).trans (h6_2 x hx hn h)
  have h7r : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ pp2_st8FillClobs → w7 s = w2 s :=
    fun _ hs hn => packPost2_fr_cl_reg h7_2 hFh300 hs hn
  have hepiC : 60 + (60 + (60 + (60 + (100 * w + 300)))) ≤ 100 * w + 540 := le_of_eq (by ring)
  refine packPost2_spec_seq_le hw1 hepiC hw7'
    (packPost2_aV hw dvP2 dvOpCnt (by decide) hw7'
      ((h7r dvOpCnt (by decide) (by decide)).trans rV2)) ?_
  intro w8 hw8' ⟨v8, f8⟩
  refine packPost2_spec_seq hw1 hw8'
    (packPost2_aV hw dvTmpD dvOpX (by decide) hw8'
      ((f8 dvOpX (by decide) (by decide)).trans
        ((h7r dvOpX (by decide) (by decide)).trans rA82))) ?_
  intro w9 hw9' ⟨v9, f9⟩
  refine packPost2_spec_seq hw1 hw9'
    (packPost2_aV hw dvWorkA dvOpCkt (by decide) hw9'
      ((f9 dvOpCkt (by decide) (by decide)).trans ((f8 dvOpCkt (by decide) (by decide)).trans
        ((h7r dvOpCkt (by decide) (by decide)).trans rFh2)))) ?_
  intro w10 hw10' ⟨v10, f10⟩
  have h10_7 : ∀ s, 32 ≤ s → s ∉ ([dvP2, dvTmpD, dvWorkA] : List ℕ) → w10 s = w7 s :=
    fun s hs hn => (f10 s hs (packPost2_ne_of_notMem (by decide) hn)).trans
      ((f9 s hs (packPost2_ne_of_notMem (by decide) hn)).trans
        (f8 s hs (packPost2_ne_of_notMem (by decide) hn)))
  refine packPost2_spec_seq hw1 hw10'
    (packPost2_aV hw dvWorkC dvOpArgs (by decide) hw10'
      ((h10_7 dvOpArgs (by decide) (by decide)).trans
        ((h7r dvOpArgs (by decide) (by decide)).trans rAi2))) ?_
  intro w11 hw11' ⟨v11, f11⟩
  refine packPost2_spec_mono le_rfl
    (packPost2_aAddMulC hw dvHeap dvOpArgs dvOpX 3 (by decide) (by decide) hw11'
      ((f11 dvOpArgs (by decide) (by decide)).trans ((h10_7 dvOpArgs (by decide) (by decide)).trans
        ((h7r dvOpArgs (by decide) (by decide)).trans rAi2)))
      ((f11 dvOpX (by decide) (by decide)).trans ((h10_7 dvOpX (by decide) (by decide)).trans
        ((h7r dvOpX (by decide) (by decide)).trans rA82))) h3h hhpEnd_w) ?_
  intro w12 ⟨v12, f12⟩
  have h12_7 : ∀ x, 32 ≤ x → x ∉ ([dvP2, dvTmpD, dvWorkA, dvWorkC, dvHeap] : List ℕ) →
      w12 x = w7 x := fun x hx hn =>
    (f12 x hx (packPost2_ne_of_notMem (by decide) hn)).trans
      ((f11 x hx (packPost2_ne_of_notMem (by decide) hn)).trans
        (h10_7 x hx (packPost2_notMem_sub (by decide) hn)))
  have hpresS : ∀ {wa wb : ℕ → ℕ} {k1 k2 : ℕ} {c : Fin numA7},
      k1 < k2 → k2 < 4 → c.val % 4 ≠ k2 →
      (∀ x, 32 ≤ x → x ∉ pp2_st8FillClobs →
        pp2_st8Safe fhP (fdB k2) (fdB (k2 + 1)) aiP owner
          (fun c' => c'.val < numA6 ∧ c'.val % 4 = k2) x → wb x = wa x) →
      pp2_st8CoarseOK (sh8 := sh8) wa fhP (fdB k1) (fdB (k1 + 1)) aiP cV6 cA8 fineList c →
      pp2_st8CoarseOK (sh8 := sh8) wb fhP (fdB k1) (fdB (k1 + 1)) aiP cV6 cA8 fineList c :=
    fun h12 h24 hne hf hok =>
      pp2_st8CoarseOK_frame_safe hFh300 (hfdB_lo _) (hfdB_lo _)
        (hfdB_hi _ (le_of_lt (lt_of_le_of_lt h12 h24))) (hfdB_hi _ h24)
        (Or.inl (hfdB_mono h12)) (fun h => hne h.2)
        (pp2_refineFineList_owner (sh := sh7) _ cA7 cA8 _) hok
        (fun _ hx hs => packPost2_fr_cl_rg_heap hf (by decide) hx hs)
  have hpresP : ∀ {k : ℕ} {c : Fin numA7}, k < 4 → c.val < numA6 →
      pp2_st8CoarseOK (sh8 := sh8) w6 fhP (fdB k) (fdB (k + 1)) aiP cV6 cA8 fineList c →
      pp2_st8CoarseOK (sh8 := sh8) w7 fhP fdP aiP aiP cV6 cA8 fineList c := fun hk hlt hok =>
    pp2_st8CoarseOK_widen (Nat.le_add_right _ _) (hfdB_hi _ hk)
      (pp2_st8CoarseOK_frame_safe hFh300 (hfdB_lo _) (hfdB_lo 4) (hfdB_hi _ hk) hFdZ_ai
        (Or.inl (hfdB_mono hk)) (Nat.not_le_of_lt hlt)
        (pp2_refineFineList_owner (sh := sh7) _ cA7 cA8 _) hok
        (fun _ hx hs => packPost2_fr_cl_rg_heap f7 (by decide) hx hs))
  have hFd300 : 300 ≤ fdP := le_trans hFh300 (packPost2_le_of_add_le hFhFd)
  have hAi300 : 300 ≤ aiP := packPost2_ge_add hFd300 _
  have hall : ∀ c : Fin numA7,
      pp2_st8CoarseOK (sh8 := sh8) w12 fhP fdP aiP aiP cV6 cA8 fineList c := fun c => by
    refine pp2_st8CoarseOK_frame_heap hFh300 hFd300 hAi300 ?_
      (fun _ hx => packPost2_fr_cl_heap h12_7 (by decide) hx)
    by_cases hlt : c.val < numA6
    · have hm4 : c.val % 4 < 4 := Nat.mod_lt _ (by decide)
      match hm : c.val % 4 with
      | 0 =>
        exact hpresP (by decide) hlt
          (hpresS (by decide) (by decide) (by rw [hm]; decide) f6
            (hpresS (by decide) (by decide) (by rw [hm]; decide) f5
              (hpresS (by decide) (by decide) (by rw [hm]; decide) f4 (ok0 c hlt hm))))
      | 1 =>
        exact hpresP (by decide) hlt
          (hpresS (by decide) (by decide) (by rw [hm]; decide) f6
            (hpresS (by decide) (by decide) (by rw [hm]; decide) f5 (ok1 c hlt hm)))
      | 2 =>
        exact hpresP (by decide) hlt
          (hpresS (by decide) (by decide) (by rw [hm]; decide) f6 (ok2 c hlt hm))
      | 3 => exact hpresP (by decide) hlt (ok3 c hlt hm)
      | n + 4 => exact absurd (lt_of_eq_of_lt hm.symm hm4) (Nat.not_lt_of_ge (Nat.le_add_left 4 n))
    · exact pp2_st8CoarseOK_widen (Nat.le_add_right _ _) hFdZ_ai (okP c (Nat.le_of_not_lt hlt))
  have hwA : w12 dvWorkA = fhP :=
    (f12 dvWorkA (by decide) (by decide)).trans ((f11 dvWorkA (by decide) (by decide)).trans v10)
  have hwC : w12 dvWorkC = aiP := (f12 dvWorkC (by decide) (by decide)).trans v11
  have hwP2 : w12 dvP2 = numV :=
    (f12 dvP2 (by decide) (by decide)).trans ((f11 dvP2 (by decide) (by decide)).trans
      ((f10 dvP2 (by decide) (by decide)).trans ((f9 dvP2 (by decide) (by decide)).trans v8)))
  have hwTD : w12 dvTmpD = numA8 :=
    (f12 dvTmpD (by decide) (by decide)).trans ((f11 dvTmpD (by decide) (by decide)).trans
      ((f10 dvTmpD (by decide) (by decide)).trans v9))
  have hhp0_end : hp0 ≤ hpEnd :=
    le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _)
      (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
  rw [v12, hwA, hwC]
  refine ⟨hhp0_end, hhp_le, hwP2, hwTD, hFh300,
    le_trans hFhFd (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)),
    hAi300, le_rfl, fun c => ?_, fun e => ?_, fun x hx hn hrg => ?_⟩
  · obtain ⟨hl, hlo, hhi, hk⟩ := hall c
    exact ⟨hl, fun _ => ⟨le_trans hFd300 hlo, le_trans hhi (Nat.le_add_right _ _)⟩,
      fun k => (hk k).1⟩
  · let c := owner e
    have hmem : (⟨cA8 e, (cA7.apply_symm_apply _).symm⟩ :
        {f // canonPackArc P Rz hφ hc S ι ℓ f = cA7 c}) ∈
        canonPhase5Fine P Rz hφ hc S ι ℓ (cA7 c) :=
      canonPhase5Fine_mem P Rz hφ hc S ι ℓ (cA7 c) _
    have hme : e ∈ fineList c :=
      List.mem_map.mpr ⟨⟨cA8 e, (cA7.apply_symm_apply _).symm⟩, hmem, cA8.symm_apply_apply e⟩
    obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp hme
    have hrow := (hall c).2.2.2 ⟨k, hk⟩
    dsimp only at hrow; rw [hke] at hrow
    exact hrow.2
  · exact (h12_7 x hx (packPost2_notMem_sub (by decide) hn)).trans
      ((h7_2 x hx (packPost2_notMem_sub (by decide) hn)
        (packPost2_rg_sub (Nat.le_add_right _ _) le_rfl hrg)).trans
        ((f2 x hx (packPost2_notMem_sub (by decide) hn)).trans
          (f1 x hx (packPost2_notMem_sub (by decide) hn)
            (packPost2_rg_sub le_rfl (le_trans (Nat.le_add_right _ _)
              (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) hrg))))

/-- Correctness, heap, fuel, and frame specification of `hBuildPackSt8Params`. -/
lemma evalMemStmt_hBuildPackSt8Params {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (cf : CanonCfg) (m L'' : ℕ) (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'')
    (b : cf.G.Arc → ℕ) {C₀ : ℝ} {Csym : ℕ} {lib₆ : List TermCircuit}
    (Rs : (a : Fin 2 → ℕ) → SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib₆ [])
    (ι : CanonPackIdx (canonPackSetup cf.G hd hL cf.eX)
      (fun a => (Rs a).toOuterWireRealization) (packDummy b)) (ℓ : Bool)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (hpLo hp0 colP phiP oldFg : ℕ)
    (h300 : 300 ≤ hpLo) (hLo0 : hpLo ≤ hp0)
    (hCpLo : hpLo ≤ colP) (hCpHi : colP + cf.nX ≤ hp0)
    (hPpLo : hpLo ≤ phiP) (hPpHi : phiP + cf.nX ≤ hp0)
    (hEnd : hp0 + packSt8HeapSz m cf.nX L'' < 2 ^ w) (hDp_w : lanePackDPrime m < 2 ^ w)
    (hS : SymGraphGeomMem wm cf b hpLo hp0) (hPC : PackColorMem wm colP phiP cf hd hL)
    (hFG :
      let P := canonPackSetup cf.G hd hL cf.eX; let S := packDummy b
      let Rz := fun a => (Rs a).toOuterWireRealization
      let numΓ := cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m)
      let cA5 : Fin (0 + numΓ * Fintype.card six_site_net.E) ≃ (canonPhase3 P Rz S ι).shape.Arc :=
        substArcEquiv (N := six_site_net) (packNonDemEquiv P Rz S) (packPieceEquiv P cf.eX)
      let cV6 := packNewPosEquiv P cf.eX
      let cA6 := mergeExtArcEquiv (sh := (canonPhase3 P Rz S ι).shape) cA5 cV6
        (canonLayoutHost P S ℓ)
      FGMem wm oldFg (canonPackS7 P Rs S ι ℓ) cV6
        (padZeroArcEquiv cA6 (packPadZEquiv P cf.eX ℓ)) hpLo hp0)
    (hCol : wm dvColArrPtr = colP) (hPhi : wm dvPhiArrPtr = phiP)
    (hLayout : wm dvLayoutL = if ℓ then 1 else 0)
    (hFg : wm dvCurFg = oldFg) (hHp : wm dvHeap = hp0)
    {rem : ℕ} (hrem : packSt8Cost m cf.nX L'' w ≤ rem) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let hφ := canonPackSetup_phiGood cf.G hd hL cf.eX
    let hc := P.roleCounts
    let S := packDummy b
    let Rz := fun a => (Rs a).toOuterWireRealization
    let numV := cf.nX * lanePackJ (2 ^ P.m) * 2 ^ P.L'
    let numA8 := numV * lanePackDPrime P.m
    let numΓ := cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m)
    let cA5 : Fin (0 + numΓ * Fintype.card six_site_net.E) ≃ (canonPhase3 P Rz S ι).shape.Arc :=
      substArcEquiv (N := six_site_net) (packNonDemEquiv P Rz S) (packPieceEquiv P cf.eX)
    let cV6 := packNewPosEquiv P cf.eX
    let cA6 := mergeExtArcEquiv (sh := (canonPhase3 P Rz S ι).shape) cA5 cV6
      (canonLayoutHost P S ℓ)
    let cA7 := padZeroArcEquiv cA6 (packPadZEquiv P cf.eX ℓ)
    let cA8 := packPackedArcEquiv P cf.eX hφ hc ℓ
    let numA6 := (mergeExtArcList
      (fun e => (cV6.symm (canonLayoutHost P S ℓ ((canonPhase3 P Rz S ι).shape.src (cA5 e)))).val)
      (fun e => (cV6.symm (canonLayoutHost P S ℓ ((canonPhase3 P Rz S ι).shape.dst (cA5 e)))).val)
      (0 + numΓ * Fintype.card six_site_net.E)).length
    let numA7 := numA6 + cf.nX * lanePackJ (2 ^ P.m) * P.padCount ℓ * 2 ^ P.L'
    let sh7 := (canonPhase4Pad P Rz S ι ℓ).shape
    let sh8 := sh7.refineShape (canonPackArc P Rz hφ hc S ι ℓ) (canonPackWidth P Rz hφ hc S ι ℓ)
    let fineList := refineFineList (sh := sh7) (canonPhase5Fine P Rz hφ hc S ι ℓ) cA7 cA8
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hBuildPackSt8Params m) wm om rem = some (wm', om, rem') ∧
      rem - packSt8Cost m cf.nX L'' w ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧
      hp0 ≤ wm' dvHeap ∧ wm' dvHeap ≤ hp0 + packSt8HeapSz m cf.nX L'' ∧
      wm' dvP2 = numV ∧ wm' dvTmpD = numA8 ∧
      300 ≤ wm' dvWorkA ∧ wm' dvWorkA + 2 * numA7 ≤ wm' dvHeap ∧
      300 ≤ wm' dvWorkC ∧ wm' dvWorkC + 3 * numA8 ≤ wm' dvHeap ∧
      (∀ c : Fin numA7, let fP := wm' (wm' dvWorkA + 2 * c.val)
        wm' (wm' dvWorkA + 2 * c.val + 1) = (fineList c).length ∧
        (0 < (fineList c).length → 300 ≤ fP ∧ fP + (fineList c).length ≤ wm' dvHeap) ∧
        ∀ k : Fin (fineList c).length, wm' (fP + k.val) = ((fineList c)[k.val]'k.isLt).val) ∧
      (∀ e : Fin numA8,
        wm' (wm' dvWorkC + 3 * e.val) = (cV6.symm (sh8.src (cA8 e))).val ∧
        wm' (wm' dvWorkC + 3 * e.val + 1) = (cV6.symm (sh8.dst (cA8 e))).val ∧
        wm' (wm' dvWorkC + 3 * e.val + 2) = sh8.b (cA8 e)) ∧
      ∀ x, 32 ≤ x → x ∉ packSt8Clobs → (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x := by
  intro P hφ hc S Rz numV numA8 numΓ cA5 cV6 cA6 cA7 cA8 numA6 numA7 sh7 sh8 fineList
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  set K := 80000 * (cf.nX * lanePackJ (2 ^ m) * 2 ^ L'' *
    lanePackDPrime m * lanePackDPrime m) * (w + 1)
  have hspec : packPost2Spec w R A u Dc (hBuildPackSt8Params m) (packSt8Cost m cf.nX L'' w) wm
      (fun wm' =>
        hp0 ≤ wm' dvHeap ∧ wm' dvHeap ≤ hp0 + packSt8HeapSz m cf.nX L'' ∧
        wm' dvP2 = numV ∧ wm' dvTmpD = numA8 ∧
        300 ≤ wm' dvWorkA ∧ wm' dvWorkA + 2 * numA7 ≤ wm' dvHeap ∧
        300 ≤ wm' dvWorkC ∧ wm' dvWorkC + 3 * numA8 ≤ wm' dvHeap ∧
        (∀ c : Fin numA7, let fP := wm' (wm' dvWorkA + 2 * c.val)
          wm' (wm' dvWorkA + 2 * c.val + 1) = (fineList c).length ∧
          (0 < (fineList c).length → 300 ≤ fP ∧ fP + (fineList c).length ≤ wm' dvHeap) ∧
          ∀ k : Fin (fineList c).length, wm' (fP + k.val) = ((fineList c)[k.val]'k.isLt).val) ∧
        (∀ e : Fin numA8,
          wm' (wm' dvWorkC + 3 * e.val) = (cV6.symm (sh8.src (cA8 e))).val ∧
          wm' (wm' dvWorkC + 3 * e.val + 1) = (cV6.symm (sh8.dst (cA8 e))).val ∧
          wm' (wm' dvWorkC + 3 * e.val + 2) = sh8.b (cA8 e)) ∧
        ∀ x, 32 ≤ x → x ∉ packSt8Clobs → (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
    have hc_eq : 60 + (60 + (K + 1880)) ≤ packSt8Cost m cf.nX L'' w := by
      dsimp only [packSt8Cost, K]; exact le_of_eq (by ring)
    refine packPost2_spec_cost hc_eq
      (packPost2_spec_if0_v hw dvCurNX (by decide) hwm hS.1 ?_ ?_)
    · intro hz wa hwa hfa
      have hV0 : numV = 0 := by simp [numV, hz]
      have hA80 : numA8 = 0 := by simp [numA8, hV0]
      have hA60 : numA6 = 0 := by
        dsimp only [numA6]; rw [packPost2_cA6_length P hφ cf.eX Rz S ι ℓ]; simp [hz]
      have hA70 : numA7 = 0 := by simp [numA7, hA60, hz]
      have hcz : 60 + (60 + (60 + 60)) ≤ 60 + (K + 1880) := by
        exact Nat.add_le_add_left (le_trans (by decide : 180 ≤ 1880) (Nat.le_add_left _ K)) 60
      refine packPost2_spec_seq_le hw1 hcz hwa
        (packPost2_aC hw dvP2 0 hwa (Nat.two_pow_pos w)) ?_
      intro w1 hw1' ⟨v1, f1⟩
      refine packPost2_spec_seq hw1 hw1' (packPost2_aC hw dvTmpD 0 hw1' (Nat.two_pow_pos w)) ?_
      intro w2 hw2' ⟨v2, f2⟩
      have hhp2 : w2 dvHeap = hp0 :=
        (f2 dvHeap (by decide) (by decide)).trans ((f1 dvHeap (by decide) (by decide)).trans
          ((hfa dvHeap (by decide)).trans hHp))
      refine packPost2_spec_seq hw1 hw2' (packPost2_aV hw dvWorkA dvHeap (by decide) hw2' hhp2) ?_
      intro w3 hw3' ⟨v3, f3⟩
      refine packPost2_spec_mono le_rfl
        (packPost2_aV hw dvWorkC dvHeap (by decide) hw3'
          ((f3 dvHeap (by decide) (by decide)).trans hhp2)) ?_
      intro w4 ⟨v4, f4⟩
      have hhp4 : w4 dvHeap = hp0 :=
        (f4 dvHeap (by decide) (by decide)).trans ((f3 dvHeap (by decide) (by decide)).trans hhp2)
      have hwA : w4 dvWorkA = hp0 := (f4 dvWorkA (by decide) (by decide)).trans v3
      rw [hhp4, hwA, v4]
      refine ⟨le_rfl, Nat.le_add_right _ _,
        ((f4 dvP2 (by decide) (by decide)).trans ((f3 dvP2 (by decide) (by decide)).trans
          ((f2 dvP2 (by decide) (by decide)).trans v1))).trans hV0.symm,
        ((f4 dvTmpD (by decide) (by decide)).trans
          ((f3 dvTmpD (by decide) (by decide)).trans v2)).trans hA80.symm,
        le_trans h300 hLo0, by rw [hA70]; exact le_rfl,
        le_trans h300 hLo0, by rw [hA80]; exact le_rfl,
        fun c => absurd (c.isLt.trans_eq hA70) (Nat.not_lt_zero _),
        fun e => absurd (e.isLt.trans_eq hA80) (Nat.not_lt_zero _),
        fun x hx hn _ => (f4 x hx (packPost2_ne_of_notMem (by decide) hn)).trans
          ((f3 x hx (packPost2_ne_of_notMem (by decide) hn)).trans
            ((f2 x hx (packPost2_ne_of_notMem (by decide) hn)).trans
              ((f1 x hx (packPost2_ne_of_notMem (by decide) hn)).trans (hfa x hx))))⟩
    · intro hnz wa hwa hfa
      have hnX : 0 < cf.nX := Nat.pos_of_ne_zero hnz
      obtain ⟨hFgLo, hFg3, hAtLo, hAtHi, hAT⟩ := pp2_fg_aTbl hFG
      set aTbl := wm (oldFg + 3)
      have hrunB : ∀ (wb : ℕ → ℕ), (∀ x, wb x < 2 ^ w) → (∀ x, 32 ≤ x → wb x = wm x) →
          packPost2Spec w R A u Dc (packSt8HBody m ℓ) (K + 1880) wb
            (fun wm' =>
              hp0 ≤ wm' dvHeap ∧ wm' dvHeap ≤ hp0 + packSt8HeapSz m cf.nX L'' ∧
              wm' dvP2 = numV ∧ wm' dvTmpD = numA8 ∧
              300 ≤ wm' dvWorkA ∧ wm' dvWorkA + 2 * numA7 ≤ wm' dvHeap ∧
              300 ≤ wm' dvWorkC ∧ wm' dvWorkC + 3 * numA8 ≤ wm' dvHeap ∧
              (∀ c : Fin numA7, let fP := wm' (wm' dvWorkA + 2 * c.val)
                wm' (wm' dvWorkA + 2 * c.val + 1) = (fineList c).length ∧
                (0 < (fineList c).length → 300 ≤ fP ∧ fP + (fineList c).length ≤ wm' dvHeap) ∧
                ∀ k : Fin (fineList c).length,
                  wm' (fP + k.val) = ((fineList c)[k.val]'k.isLt).val) ∧
              (∀ e : Fin numA8,
                wm' (wm' dvWorkC + 3 * e.val) = (cV6.symm (sh8.src (cA8 e))).val ∧
                wm' (wm' dvWorkC + 3 * e.val + 1) = (cV6.symm (sh8.dst (cA8 e))).val ∧
                wm' (wm' dvWorkC + 3 * e.val + 2) = sh8.b (cA8 e)) ∧
              ∀ x, 32 ≤ x → x ∉ packSt8Clobs → (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
        intro wb hwb hfb
        have hSb := pp2_geom_frame32 h300 hS hfb
        have hPCb := packColorMem_frame hPC
          (fun _ hx _ => hfb _ (packPost2_ge32 (le_trans (le_trans h300 hCpLo) hx)))
          (fun _ hx _ => hfb _ (packPost2_ge32 (le_trans (le_trans h300 hPpLo) hx)))
        have hATb : ∀ c : Fin numA7,
            wb (aTbl + 3 * c.val) = (cV6.symm (sh7.src (cA7 c))).val ∧
            wb (aTbl + 3 * c.val + 1) = (cV6.symm (sh7.dst (cA7 c))).val ∧
            wb (aTbl + 3 * c.val + 2) = sh7.b (cA7 c) := fun c => by
          obtain ⟨a0, a1, a2⟩ := hAT c
          have h3 := packPost2_ge_add (le_trans h300 hAtLo) (3 * c.val)
          exact ⟨(hfb _ (packPost2_ge32 h3)).trans a0,
            (hfb _ (packPost2_ge32 (packPost2_ge_add h3 1))).trans a1,
            (hfb _ (packPost2_ge32 (packPost2_ge_add h3 2))).trans a2⟩
        refine packPost2_spec_mono le_rfl
          (pp2_st8_body_spec hw cf m L'' hd hL b Rz ι ℓ hnX h300 hCpLo hCpHi hPpLo hPpHi
            hFgLo hFg3 hAtLo hEnd hDp_w hwb hSb hPCb hAtHi hATb
            (hfb _ (packPost2_ge32 (packPost2_ge_add (le_trans h300 hFgLo) 3)))
            ((hfb _ (by decide)).trans hCol) ((hfb _ (by decide)).trans hPhi)
            ((hfb _ (by decide)).trans hFg) ((hfb _ (by decide)).trans hHp)) ?_
        rintro wm' ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, qf⟩
        exact ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9,
          fun x hx hn hrg => (qf x hx hn hrg).trans (hfb x hx)⟩
      refine packPost2_spec_if0_v hw dvLayoutL (by decide) hwa
        ((hfa dvLayoutL (by decide)).trans hLayout) ?_ ?_
      · intro hlz wb hwb hfb
        have hℓ : ℓ = false := by
          cases h : ℓ with
          | false => rfl
          | true => rw [h] at hlz; exact absurd hlz Nat.one_ne_zero
        have hb := hrunB wb hwb (fun x hx => (hfb x hx).trans (hfa x hx))
        exact (congrArg (fun z => packPost2Spec w R A u Dc (packSt8HBody m z) _ wb _) hℓ).mp hb
      · intro hlnz wb hwb hfb
        have hℓ : ℓ = true := by
          cases h : ℓ with
          | false => rw [h] at hlnz; exact absurd rfl hlnz
          | true => rfl
        have hb := hrunB wb hwb (fun x hx => (hfb x hx).trans (hfa x hx))
        exact (congrArg (fun z => packPost2Spec w R A u Dc (packSt8HBody m z) _ wb _) hℓ).mp hb
  exact hspec om rem hrem

end PackPost2St8

/-! ### §2: Move 9 Parameter Builder (`hBuildPackSt9Params`) -/

section PackPost2St9

private lemma pp2_canonSurv_inj (ℓ : Bool) : Function.Injective (packPost2CanonSurv ℓ) := by
  cases ℓ <;> decide

private lemma pp2_mul_add_inj {d a1 b1 a2 b2 : ℕ} (hb1 : b1 < d) (hb2 : b2 < d)
    (h : a1 * d + b1 = a2 * d + b2) : a1 = a2 ∧ b1 = b2 := by
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) hb1
  have h1 : (a1 * d + b1) / d = a1 := by
    rw [Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt hb1, Nat.add_zero]
  have h2 : (a2 * d + b2) / d = a2 := by
    rw [Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt hb2, Nat.add_zero]
  have ha : a1 = a2 := h1.symm.trans ((congrArg (· / d) h).trans h2)
  exact ⟨ha, by subst ha; omega⟩

private lemma pp2_half6_disj_oi {p i j x : ℕ} (h1 : p + 6 * i ≤ x) (h2 : x < p + 6 * i + 3) :
    x < p + 6 * j + 3 ∨ p + 6 * j + 6 ≤ x := by omega

private lemma pp2_half6_disj_io {p i j x : ℕ} (h1 : p + 6 * i + 3 ≤ x)
    (h2 : x < p + 6 * i + 6) : x < p + 6 * j ∨ p + 6 * j + 3 ≤ x := by omega

private lemma pp2_half6_disj_oo {p i j x : ℕ} (hne : i ≠ j) (h1 : p + 6 * i ≤ x)
    (h2 : x < p + 6 * i + 3) : x < p + 6 * j ∨ p + 6 * j + 3 ≤ x := by omega

private lemma pp2_half6_disj_ii {p i j x : ℕ} (hne : i ≠ j) (h1 : p + 6 * i + 3 ≤ x)
    (h2 : x < p + 6 * i + 6) : x < p + 6 * j + 3 ∨ p + 6 * j + 6 ≤ x := by omega

private lemma pp2_and_dp_sub_one (m x : ℕ) :
    x &&& (lanePackDPrime m - 1) = x % lanePackDPrime m := by
  rw [← packPost2_two_pow_dplog m, Nat.and_two_pow_sub_one_eq_mod]

private lemma pp2_shr_dplog (m x : ℕ) :
    x >>> packPost2DpLog m = x / lanePackDPrime m := by
  rw [Nat.shiftRight_eq_div_pow, packPost2_two_pow_dplog]

private noncomputable def pp2_outIdx {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (hc : P.RoleCounts) (ℓ : Bool) (a : P.PackBaseArc ℓ) : ℕ :=
  ((canonPackedNewBaseEquiv P eX).symm (canonPackSrc P ℓ a)).val * lanePackDPrime P.m +
    (canonPackOutNum P hc ℓ (canonPackSrc P ℓ a) ⟨a, rfl⟩).val

private noncomputable def pp2_inIdx {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (hc : P.RoleCounts) (ℓ : Bool) (a : P.PackBaseArc ℓ) : ℕ :=
  ((canonPackedNewBaseEquiv P eX).symm (canonPackDst P ℓ a)).val * lanePackDPrime P.m +
    (canonPackInNum P hc ℓ (canonPackDst P ℓ a) ⟨a, rfl⟩).val

private lemma pp2_outIdx_lt {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (hc : P.RoleCounts) (ℓ : Bool) (a : P.PackBaseArc ℓ) :
    pp2_outIdx P eX hc ℓ a < nX * lanePackJ (2 ^ P.m) * lanePackDPrime P.m :=
  packPost2_mul_add_lt (Fin.isLt _) (Fin.isLt _)

private lemma pp2_inIdx_lt {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (hc : P.RoleCounts) (ℓ : Bool) (a : P.PackBaseArc ℓ) :
    pp2_inIdx P eX hc ℓ a < nX * lanePackJ (2 ^ P.m) * lanePackDPrime P.m :=
  packPost2_mul_add_lt (Fin.isLt _) (Fin.isLt _)

private lemma pp2_outIdx_inj {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (hc : P.RoleCounts) (ℓ : Bool) :
    Function.Injective (pp2_outIdx P eX hc ℓ) := by
  intro a1 a2 h
  obtain ⟨hu, hs⟩ := pp2_mul_add_inj (Fin.isLt _) (Fin.isLt _) h
  have h1 : canonPackSrc P ℓ a1 = canonPackSrc P ℓ a2 :=
    (canonPackedNewBaseEquiv P eX).symm.injective (Fin.ext hu)
  exact (arcSlotEquiv (canonPackSrc P ℓ) (canonPackOutNum P hc ℓ)).injective
    (Prod.ext h1 (Fin.ext hs))

private lemma pp2_inIdx_inj {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (hc : P.RoleCounts) (ℓ : Bool) :
    Function.Injective (pp2_inIdx P eX hc ℓ) := by
  intro a1 a2 h
  obtain ⟨hv, hs⟩ := pp2_mul_add_inj (Fin.isLt _) (Fin.isLt _) h
  have h1 : canonPackDst P ℓ a1 = canonPackDst P ℓ a2 :=
    (canonPackedNewBaseEquiv P eX).symm.injective (Fin.ext hv)
  exact (arcSlotEquiv (canonPackDst P ℓ) (canonPackInNum P hc ℓ)).injective
    (Prod.ext h1 (Fin.ext hs))

private def pp2_graphArcOK (wm : ℕ → ℕ) (gP : ℕ) {G : LaneBaseGraph} (P : LanePackSetup G)
    {nX : ℕ} (eX : Fin nX ≃ G.X) (hc : P.RoleCounts) (ℓ : Bool) (a : P.PackBaseArc ℓ) : Prop :=
  let eB := canonPackedNewBaseEquiv P eX
  let u := canonPackSrc P ℓ a; let v := canonPackDst P ℓ a
  let disp := vecToNat (canonPackDispl P ℓ a)
  let oe := gP + 6 * pp2_outIdx P eX hc ℓ a
  let ie := gP + 6 * pp2_inIdx P eX hc ℓ a
  wm oe = (eB.symm v).val ∧
  wm (oe + 1) = (canonPackInNum P hc ℓ v ⟨a, rfl⟩).val ∧
  wm (oe + 2) = disp ∧
  wm (ie + 3) = (eB.symm u).val ∧
  wm (ie + 4) = (canonPackOutNum P hc ℓ u ⟨a, rfl⟩).val ∧
  wm (ie + 5) = disp

private def pp2_graphSafe (gP : ℕ) {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (hc : P.RoleCounts) (ℓ : Bool)
    (T : P.PackBaseArc ℓ → Prop) (x : ℕ) : Prop :=
  ∀ a, T a →
    (x < gP + 6 * pp2_outIdx P eX hc ℓ a ∨ gP + 6 * pp2_outIdx P eX hc ℓ a + 3 ≤ x) ∧
    (x < gP + 6 * pp2_inIdx P eX hc ℓ a + 3 ∨ gP + 6 * pp2_inIdx P eX hc ℓ a + 6 ≤ x)

private lemma pp2_graphSafe_mono {gP x : ℕ} {G : LaneBaseGraph} {P : LanePackSetup G} {nX : ℕ}
    {eX : Fin nX ≃ G.X} {hc : P.RoleCounts} {ℓ : Bool} {T1 T2 : P.PackBaseArc ℓ → Prop}
    (hT : ∀ a, T1 a → T2 a) (h : pp2_graphSafe gP P eX hc ℓ T2 x) :
    pp2_graphSafe gP P eX hc ℓ T1 x :=
  fun a ha => h a (hT a ha)

private lemma pp2_graphSafe_out {gP x : ℕ} {G : LaneBaseGraph} {P : LanePackSetup G} {nX : ℕ}
    {eX : Fin nX ≃ G.X} {hc : P.RoleCounts} {ℓ : Bool} {T : P.PackBaseArc ℓ → Prop}
    (h : x < gP ∨ gP + 6 * (nX * lanePackJ (2 ^ P.m) * lanePackDPrime P.m) ≤ x) :
    pp2_graphSafe gP P eX hc ℓ T x := by
  intro a _
  rcases h with hl | hr
  · exact ⟨Or.inl (lt_of_lt_of_le hl (Nat.le_add_right _ _)),
      Or.inl (lt_of_lt_of_le hl (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))⟩
  · have ho := packPost2_stride_le (s := 6) (pp2_outIdx_lt P eX hc ℓ a) hr
    have hi := packPost2_stride_le (s := 6) (pp2_inIdx_lt P eX hc ℓ a) hr
    exact ⟨Or.inr (le_trans (Nat.add_le_add_left (by decide : 3 ≤ 6) _) ho), Or.inr hi⟩

private lemma pp2_graphArcOK_frame_heap {w1 w2 : ℕ → ℕ} {gP : ℕ} {G : LaneBaseGraph}
    {P : LanePackSetup G} {nX : ℕ} {eX : Fin nX ≃ G.X} {hc : P.RoleCounts} {ℓ : Bool}
    {a : P.PackBaseArc ℓ} (hg : 300 ≤ gP)
    (h : pp2_graphArcOK w1 gP P eX hc ℓ a) (hfr : ∀ x, 300 ≤ x → w2 x = w1 x) :
    pp2_graphArcOK w2 gP P eX hc ℓ a := by
  rcases h with ⟨o0, o1, o2, i3, i4, i5⟩
  have ho := packPost2_ge_add hg (6 * pp2_outIdx P eX hc ℓ a)
  have hi := packPost2_ge_add hg (6 * pp2_inIdx P eX hc ℓ a)
  exact ⟨(hfr _ ho).trans o0, (hfr _ (packPost2_ge_add ho 1)).trans o1,
    (hfr _ (packPost2_ge_add ho 2)).trans o2, (hfr _ (packPost2_ge_add hi 3)).trans i3,
    (hfr _ (packPost2_ge_add hi 4)).trans i4, (hfr _ (packPost2_ge_add hi 5)).trans i5⟩

private lemma pp2_graphArcOK_frame_safe {w1 w2 : ℕ → ℕ} {gP : ℕ} {G : LaneBaseGraph}
    {P : LanePackSetup G} {nX : ℕ} {eX : Fin nX ≃ G.X} {hc : P.RoleCounts} {ℓ : Bool}
    (T : P.PackBaseArc ℓ → Prop) {a : P.PackBaseArc ℓ} (hg : 300 ≤ gP) (hnT : ¬ T a)
    (h : pp2_graphArcOK w1 gP P eX hc ℓ a)
    (hfr : ∀ x, 300 ≤ x → pp2_graphSafe gP P eX hc ℓ T x → w2 x = w1 x) :
    pp2_graphArcOK w2 gP P eX hc ℓ a := by
  rcases h with ⟨o0, o1, o2, i3, i4, i5⟩
  let oi := pp2_outIdx P eX hc ℓ a; let ii := pp2_inIdx P eX hc ℓ a
  have ho300 : 300 ≤ gP + 6 * oi := packPost2_ge_add hg _
  have hi300 : 300 ≤ gP + 6 * ii := packPost2_ge_add hg _
  have hfo : ∀ r, r < 3 → w2 (gP + 6 * oi + r) = w1 (gP + 6 * oi + r) := fun r hr =>
    hfr _ (packPost2_ge_add ho300 r) fun b hb =>
      have h1 : gP + 6 * oi ≤ gP + 6 * oi + r := Nat.le_add_right _ _
      have h2 : gP + 6 * oi + r < gP + 6 * oi + 3 := Nat.add_lt_add_left hr _
      ⟨pp2_half6_disj_oo (fun he => hnT (Eq.mpr (congrArg T (pp2_outIdx_inj P eX hc ℓ he)) hb))
          h1 h2,
       pp2_half6_disj_oi h1 h2⟩
  have hfi : ∀ r, 3 ≤ r → r < 6 → w2 (gP + 6 * ii + r) = w1 (gP + 6 * ii + r) := fun r hlo hhi =>
    hfr _ (packPost2_ge_add hi300 r) fun b hb =>
      have h1 : gP + 6 * ii + 3 ≤ gP + 6 * ii + r := Nat.add_le_add_left hlo _
      have h2 : gP + 6 * ii + r < gP + 6 * ii + 6 := Nat.add_lt_add_left hhi _
      ⟨pp2_half6_disj_io h1 h2,
       pp2_half6_disj_ii (fun he => hnT (Eq.mpr (congrArg T (pp2_inIdx_inj P eX hc ℓ he)) hb))
          h1 h2⟩
  exact ⟨(hfo 0 (by decide)).trans o0, (hfo 1 (by decide)).trans o1, (hfo 2 (by decide)).trans o2,
    (hfi 3 le_rfl (by decide)).trans i3, (hfi 4 (by decide) (by decide)).trans i4,
    (hfi 5 (by decide) (by decide)).trans i5⟩

private lemma pp2_graphTbl_out {wm : ℕ → ℕ} {gP : ℕ} {G : LaneBaseGraph} (P : LanePackSetup G)
    {nX : ℕ} (eX : Fin nX ≃ G.X) (hφ : P.PhiGood) (hc : P.RoleCounts) (ℓ : Bool)
    (ix : Fin (nX * lanePackJ (2 ^ P.m))) (h : Fin (lanePackDPrime P.m))
    (a : P.PackBaseArc ℓ)
    (hO : (canonPackSrc P ℓ a, canonPackOutNum P hc ℓ (canonPackSrc P ℓ a) ⟨a, rfl⟩) =
      (canonPackedNewBaseEquiv P eX ix, h))
    (hok : pp2_graphArcOK wm gP P eX hc ℓ a) :
    let G' := canonPackedGraph P hφ hc ℓ
    let eB := canonPackedNewBaseEquiv P eX
    let ent := gP + 6 * (ix.val * lanePackDPrime P.m + h.val)
    wm ent = (eB.symm (G'.dst (eB ix, h))).val ∧
    wm (ent + 1) = (G'.inSlot (eB ix, h)).val ∧
    wm (ent + 2) = (finVecEquiv P.L' (G'.displ (eB ix, h))).val := by
  intro G' eB ent
  have hO1 : canonPackSrc P ℓ a = eB ix := congrArg Prod.fst hO
  have hO2 : canonPackOutNum P hc ℓ (canonPackSrc P ℓ a) ⟨a, rfl⟩ = h := congrArg Prod.snd hO
  have hu : (eB.symm (canonPackSrc P ℓ a)).val = ix.val :=
    (congrArg (fun z : P.NewBase => (eB.symm z).val) hO1).trans
      (congrArg Fin.val (eB.symm_apply_apply ix))
  have hOi : pp2_outIdx P eX hc ℓ a = ix.val * lanePackDPrime P.m + h.val :=
    congrArg₂ (fun x y => x * lanePackDPrime P.m + y) hu (congrArg Fin.val hO2)
  obtain ⟨gd, gis, gdisp, _⟩ := packPost2_packedGraph_of_arc P hφ hc ℓ a
  let dstF : P.NewBase × Fin (lanePackDPrime P.m) → P.NewBase := G'.dst
  let isF : P.NewBase × Fin (lanePackDPrime P.m) → Fin (lanePackDPrime P.m) := G'.inSlot
  let dispF : P.NewBase × Fin (lanePackDPrime P.m) → (Fin P.L' → ZMod 2) := G'.displ
  have gd' : canonPackDst P ℓ a = dstF (eB ix, h) := gd.symm.trans (congrArg dstF hO)
  have gis' : canonPackInNum P hc ℓ (canonPackDst P ℓ a) ⟨a, rfl⟩ = isF (eB ix, h) :=
    gis.symm.trans (congrArg isF hO)
  have gdisp' : canonPackDispl P ℓ a = dispF (eB ix, h) := gdisp.symm.trans (congrArg dispF hO)
  obtain ⟨o0, o1, o2, _, _, _⟩ := hok
  exact ⟨(congrArg (fun k => wm (gP + 6 * k)) hOi.symm).trans
      (o0.trans (congrArg (fun z : P.NewBase => (eB.symm z).val) gd')),
    (congrArg (fun k => wm (gP + 6 * k + 1)) hOi.symm).trans
      (o1.trans (congrArg Fin.val gis')),
    (congrArg (fun k => wm (gP + 6 * k + 2)) hOi.symm).trans
      (o2.trans (congrArg vecToNat gdisp'))⟩

private lemma pp2_graphTbl_in {wm : ℕ → ℕ} {gP : ℕ} {G : LaneBaseGraph} (P : LanePackSetup G)
    {nX : ℕ} (eX : Fin nX ≃ G.X) (hφ : P.PhiGood) (hc : P.RoleCounts) (ℓ : Bool)
    (ix : Fin (nX * lanePackJ (2 ^ P.m))) (h : Fin (lanePackDPrime P.m))
    (a : P.PackBaseArc ℓ)
    (hI : (canonPackDst P ℓ a, canonPackInNum P hc ℓ (canonPackDst P ℓ a) ⟨a, rfl⟩) =
      (canonPackedNewBaseEquiv P eX ix, h))
    (hok : pp2_graphArcOK wm gP P eX hc ℓ a) :
    let G' := canonPackedGraph P hφ hc ℓ
    let eB := canonPackedNewBaseEquiv P eX
    let ent := gP + 6 * (ix.val * lanePackDPrime P.m + h.val)
    let inA := G'.inBase (eB ix) h
    wm (ent + 3) = (eB.symm inA.1).val ∧
    wm (ent + 4) = inA.2.val ∧
    wm (ent + 5) = (finVecEquiv P.L' (G'.displ inA)).val := by
  intro G' eB ent inA
  have hI1 : canonPackDst P ℓ a = eB ix := congrArg Prod.fst hI
  have hI2 : canonPackInNum P hc ℓ (canonPackDst P ℓ a) ⟨a, rfl⟩ = h := congrArg Prod.snd hI
  have hv : (eB.symm (canonPackDst P ℓ a)).val = ix.val :=
    (congrArg (fun z : P.NewBase => (eB.symm z).val) hI1).trans
      (congrArg Fin.val (eB.symm_apply_apply ix))
  have hIi : pp2_inIdx P eX hc ℓ a = ix.val * lanePackDPrime P.m + h.val :=
    congrArg₂ (fun x y => x * lanePackDPrime P.m + y) hv (congrArg Fin.val hI2)
  obtain ⟨_, _, gdisp, ginB⟩ := packPost2_packedGraph_of_arc P hφ hc ℓ a
  let inB : P.NewBase → Fin (lanePackDPrime P.m) → P.NewBase × Fin (lanePackDPrime P.m) :=
    G'.inBase
  let dispF : P.NewBase × Fin (lanePackDPrime P.m) → (Fin P.L' → ZMod 2) := G'.displ
  have ginB' : (canonPackSrc P ℓ a, canonPackOutNum P hc ℓ (canonPackSrc P ℓ a) ⟨a, rfl⟩) =
      inB (eB ix) h := ginB.symm.trans (congrArg₂ inB hI1 hI2)
  have gdisp' : canonPackDispl P ℓ a = dispF (inB (eB ix) h) :=
    gdisp.symm.trans (congrArg dispF ginB')
  obtain ⟨_, _, _, i3, i4, i5⟩ := hok
  exact ⟨(congrArg (fun k => wm (gP + 6 * k + 3)) hIi.symm).trans
      (i3.trans (congrArg (fun z : P.NewBase × Fin (lanePackDPrime P.m) =>
        (eB.symm z.1).val) ginB')),
    (congrArg (fun k => wm (gP + 6 * k + 4)) hIi.symm).trans
      (i4.trans (congrArg (fun z : P.NewBase × Fin (lanePackDPrime P.m) => z.2.val) ginB')),
    (congrArg (fun k => wm (gP + 6 * k + 5)) hIi.symm).trans
      (i5.trans (congrArg vecToNat gdisp'))⟩

private lemma pp2_graphTbl_of_all {wm : ℕ → ℕ} {gP : ℕ} {G : LaneBaseGraph} (P : LanePackSetup G)
    {nX : ℕ} (eX : Fin nX ≃ G.X) (hφ : P.PhiGood) (hc : P.RoleCounts) (ℓ : Bool)
    (hall : ∀ a : P.PackBaseArc ℓ, pp2_graphArcOK wm gP P eX hc ℓ a) :
    PackGraphTblMem wm gP (canonPackCfg P eX hφ hc ℓ) := by
  intro ix h
  obtain ⟨aO, hO⟩ := (arcSlotEquiv (canonPackSrc P ℓ) (canonPackOutNum P hc ℓ)).surjective
    (canonPackedNewBaseEquiv P eX ix, h)
  obtain ⟨aI, hI⟩ := (arcSlotEquiv (canonPackDst P ℓ) (canonPackInNum P hc ℓ)).surjective
    (canonPackedNewBaseEquiv P eX ix, h)
  obtain ⟨r0, r1, r2⟩ := pp2_graphTbl_out P eX hφ hc ℓ ix h aO hO (hall aO)
  obtain ⟨r3, r4, r5⟩ := pp2_graphTbl_in P eX hφ hc ℓ ix h aI hI (hall aI)
  exact ⟨r0, r1, r2, r3, r4, r5⟩

private lemma pp2_st9_role_coords {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (ℓ : Bool) (k : P.Key) (s : Fin 6) :
    let tr := packPost2RoleTriple P eX ℓ (packPost2RoleKind ℓ s) k.1 k.2.1 k.2.2.2
    ((canonPackedNewBaseEquiv P eX).symm (canonRoleBase P ℓ k s)).val =
      tr.1 * lanePackJ (2 ^ P.m) + (((canonTagEquiv P.m).symm k.2.2.1).val ^^^ tr.2.1) ∧
    vecToNat (canonRoleOff P ℓ k s) = tr.2.2 := by
  have hk := packPost2_canonRoleHost_eq_kind P ℓ k s
  obtain ⟨c1, c2, c3⟩ := packPost2_kindHost_coords P eX ℓ (packPost2RoleKind ℓ s) k
  refine ⟨?_, ?_⟩
  · rw [canonPackedNewBaseEquiv_symm_val]
    change (eX.symm (canonRoleHost P ℓ (P.pieceOf k 0) s).1.1).val * lanePackJ (2 ^ P.m) +
      ((canonTagEquiv P.m).symm (canonRoleHost P ℓ (P.pieceOf k 0) s).1.2).val = _
    rw [hk, c1, c2]
  · change vecToNat (canonRoleHost P ℓ (P.pieceOf k 0) s).2 = _
    rw [hk, c3]

private lemma pp2_st9_keyOfIdx_decode {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (ki : ℕ)
    (hki : ki < nX * G.d * lanePackJ (2 ^ P.m) * lanePackQ (2 ^ P.m)) :
    let k := packPost2KeyOfIdx P eX ki hki
    let J := lanePackJ (2 ^ P.m); let Q := lanePackQ (2 ^ P.m)
    ((eX.symm k.1).val * G.d + k.2.1.val) * Q + k.2.2.2.val = ki % Q + Q * ((ki / Q) / J) ∧
    ((canonTagEquiv P.m).symm k.2.2.1).val = (ki / Q) % J := by
  dsimp only [packPost2KeyOfIdx]
  simp only [Equiv.symm_apply_apply]
  rw [Nat.div_add_mod', Nat.add_comm, Nat.mul_comm]
  exact ⟨rfl, trivial⟩

private lemma pp2_st9_arc_coords {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (hφ : P.PhiGood) (hc : P.RoleCounts) (ℓ : Bool)
    (e : Fin (nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackDPrime P.m)) :
    let cf' := canonPackCfg P eX hφ hc ℓ
    let cA8 := packPackedArcEquiv P eX hφ hc ℓ
    ((canonPosEquiv cf').symm (cf'.G.arcSrc (cA8 e))).val = e.val / lanePackDPrime P.m ∧
    (cA8 e).1.2.val = e.val % lanePackDPrime P.m ∧
    (cf'.eX.symm (cA8 e).1.1).val = (e.val / lanePackDPrime P.m) / 2 ^ P.L' := by
  intro cf' cA8
  obtain ⟨hs, hh⟩ := canonPackSt9_arcSrc_val P eX hφ hc ℓ e
  have hs' : ((canonPosEquiv cf').symm (cf'.G.arcSrc (cA8 e))).val = e.val / lanePackDPrime P.m :=
    hs
  refine ⟨hs', hh, ?_⟩
  let ix := cf'.eX.symm (cA8 e).1.1
  let ig := finVecEquiv cf'.G.L (cA8 e).2
  have hp := canonPosEquiv_symm cf' ix ig
  have hpair : (cf'.eX ix, (finVecEquiv cf'.G.L).symm ig) = cf'.G.arcSrc (cA8 e) :=
    Prod.ext (cf'.eX.apply_symm_apply _) ((finVecEquiv cf'.G.L).symm_apply_apply _)
  have hpe : e.val / lanePackDPrime P.m = ix.val * 2 ^ P.L' + ig.val :=
    hs'.symm.trans ((congrArg (fun p => ((canonPosEquiv cf').symm p).val) hpair.symm).trans hp)
  have hig : ig.val < 2 ^ P.L' := ig.isLt
  have hdiv : (ix.val * 2 ^ P.L' + ig.val) / 2 ^ P.L' = ix.val := by
    rw [Nat.mul_comm ix.val (2 ^ P.L'), Nat.mul_add_div (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hig, Nat.add_zero]
  exact ((congrArg (· / 2 ^ P.L') hpe).trans hdiv).symm

private def pp2_st9FillClobs : List ℕ :=
  [dvI, dvIBnd, dvJ, dvJBnd] ++ packSt9LoadClobs
private def pp2_st9ArcStepClobs : List ℕ :=
  [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6]

private def pp2_st9TypeCost (numKeys l w : ℕ) : ℕ :=
  150 + numKeys * ((700 * w + 4350) + (150 + l * 2500) + 200)

private def pp2_st9PadCost (nX' pc : ℕ) : ℕ :=
  150 + nX' * (150 + (60 + (150 + pc * 2350)) + 200)

private def pp2_st9ArcsCost (numA8 w : ℕ) : ℕ :=
  150 + numA8 * (100 * w + 2700 + 200)

private lemma pp2_st9_cost_le (m nX L'' w : ℕ) (ℓ : Bool) (hnX : 0 < nX) :
    let J := lanePackJ (2 ^ m); let dp := lanePackDPrime m
    let nX' := nX * J; let numV := nX' * 2 ^ L''; let numA8 := numV * dp
    let numKeys := nX * (2 ^ m * J * lanePackQ (2 ^ m))
    packPost2RoleRankCost m nX w + ((100 * w + 1410) +
      (pp2_st9TypeCost numKeys (lPar m (packPost2CanonSurv ℓ 0)) w +
      (pp2_st9TypeCost numKeys (lPar m (packPost2CanonSurv ℓ 1)) w +
      (pp2_st9TypeCost numKeys (lPar m (packPost2CanonSurv ℓ 2)) w +
      (pp2_st9TypeCost numKeys (lPar m (packPost2CanonSurv ℓ 3)) w +
      (pp2_st9PadCost nX' (packPost2PadCount m ℓ) +
      (pp2_st9ArcsCost numA8 w + ((150 + numV * (150 + 200)) + 680)))))))) ≤
      80000 * (nX * J * 2 ^ L'' * dp * dp) * (w + 1) + 1880 := by
  intro J dp nX' numV numA8 numKeys
  let T := nX * J * 2 ^ L'' * dp * dp
  have hdp1 : 1 ≤ dp := packDPrime_pos m
  have hJ1 : 1 ≤ J := le_of_lt (lt_trans (by decide : 1 < 12) (packColor_twelve_lt_lanePackJ m))
  have h2L : 1 ≤ 2 ^ L'' := Nat.one_le_two_pow
  have hnX'_V : nX' ≤ numV := Nat.le_mul_of_pos_right nX' h2L
  have hV_A8 : numV ≤ numA8 := Nat.le_mul_of_pos_right numV hdp1
  have hnX'_A8 : nX' ≤ numA8 := le_trans hnX'_V hV_A8
  have hnX'dp_A8 : nX' * dp ≤ numA8 := Nat.mul_le_mul_right dp hnX'_V
  have hA8_1 : 1 ≤ numA8 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hnX hJ1) h2L) hdp1
  have hA8_T : numA8 ≤ T := Nat.le_mul_of_pos_right numA8 hdp1
  have hrr : packPost2RoleRankCost m nX w ≤ 25000 * T * (w + 1) := by
    dsimp only [packPost2RoleRankCost]
    have h1 : nX * J * dp * dp ≤ T := by
      have := Nat.mul_le_mul_right (dp * dp) hnX'_V
      nlinarith [show nX' * (dp * dp) = nX * J * dp * dp by dsimp only [nX']; ring,
        show numV * (dp * dp) = T by dsimp only [numV, nX', T]; ring]
    exact Nat.mul_le_mul_right (w + 1) (Nat.mul_le_mul_left 25000 h1)
  have hnk_eq : numKeys = nX' * (2 ^ m * lanePackQ (2 ^ m)) := by
    dsimp only [numKeys, nX']; ring
  have hnk_A8 : numKeys ≤ numA8 := by
    rw [hnk_eq]
    exact (Nat.mul_le_mul_left nX' (le_of_lt (packPost2_param_bounds m).2.2.2.2.2.1)).trans
      hnX'dp_A8
  have hty : ∀ p : Fin 4,
      pp2_st9TypeCost numKeys (lPar m (packPost2CanonSurv ℓ p)) w ≤ 8000 * numA8 * (w + 1) := by
    intro p
    let l := lPar m (packPost2CanonSurv ℓ p)
    have hl_le : l ≤ packPost2LParPref m ℓ 4 := by
      have h1 : l ≤ packPost2LParPref m ℓ (p.val + 1) := by
        simp [packPost2LParPref, p.isLt, l]
      exact h1.trans (packPost2_lParPref_mono m ℓ p.isLt)
    have hnkl : numKeys * l ≤ numA8 := by
      have h1 : 2 ^ m * lanePackQ (2 ^ m) * l ≤ dp :=
        (Nat.mul_le_mul_left _ hl_le).trans (packPost2_padOff_le m ℓ)
      rw [hnk_eq, Nat.mul_assoc]
      exact (Nat.mul_le_mul_left nX' h1).trans hnX'dp_A8
    dsimp only [pp2_st9TypeCost]
    have h1 : numKeys * ((700 * w + 4350) + (150 + l * 2500) + 200) =
        numKeys * (700 * w + 4700) + (numKeys * l) * 2500 := by ring
    change 150 + numKeys * ((700 * w + 4350) + (150 + l * 2500) + 200) ≤ _
    rw [h1]
    have ha : numKeys * (700 * w + 4700) ≤ 4700 * numA8 * (w + 1) := by nlinarith
    have hb : (numKeys * l) * 2500 ≤ 2500 * numA8 * (w + 1) := by nlinarith
    nlinarith
  have hpad : pp2_st9PadCost nX' (packPost2PadCount m ℓ) ≤ 4000 * numA8 * (w + 1) := by
    have hpc : nX' * packPost2PadCount m ℓ ≤ numA8 :=
      (Nat.mul_le_mul_left nX' (Nat.sub_le _ _)).trans hnX'dp_A8
    dsimp only [pp2_st9PadCost]
    have h1 : nX' * (150 + (60 + (150 + packPost2PadCount m ℓ * 2350)) + 200) =
        nX' * 560 + (nX' * packPost2PadCount m ℓ) * 2350 := by ring
    rw [h1]; nlinarith
  have harc : pp2_st9ArcsCost numA8 w ≤ 4000 * numA8 * (w + 1) := by
    dsimp only [pp2_st9ArcsCost]; nlinarith
  have hov : 150 + numV * (150 + 200) ≤ 1000 * numA8 * (w + 1) := by nlinarith
  have hfix : (100 * w + 1410) + 680 ≤ 3000 * numA8 * (w + 1) := by nlinarith
  have ht0 := hty 0; have ht1 := hty 1; have ht2 := hty 2; have ht3 := hty 3
  have hrest : 44000 * numA8 * (w + 1) ≤ 44000 * T * (w + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 44000 hA8_T)
  change _ ≤ 80000 * T * (w + 1) + 1880
  nlinarith

private lemma pp2_st9_sizes {m nX L'' hp0 w : ℕ} (hnX : 0 < nX)
    (hEnd : hp0 + packSt9HeapSz m nX L'' < 2 ^ w) :
    let J := lanePackJ (2 ^ m); let dp := lanePackDPrime m
    let nX' := nX * J; let numV := nX' * 2 ^ L''; let numA8 := numV * dp
    hp0 + packPost2BaseSz m nX + 6 * (nX' * dp) + numA8 + numV + 4 * numA8 ≤
      hp0 + packSt9HeapSz m nX L'' ∧
    hp0 + nX' * dp < 2 ^ w := by
  intro J dp nX' numV numA8
  have h2L : 1 ≤ 2 ^ L'' := Nat.one_le_two_pow
  have hdp1 : 1 ≤ dp := packDPrime_pos m
  have hnJd : nX' * dp ≤ numA8 :=
    Nat.mul_le_mul_right dp (Nat.le_mul_of_pos_right nX' h2L)
  have hV : numV ≤ numA8 := Nat.le_mul_of_pos_right numV hdp1
  have hbsz : packPost2BaseSz m nX ≤ numA8 :=
    (packPost2_base_sz_le m nX hnX).trans hnJd
  have hEnd' : hp0 + 13 * numA8 < 2 ^ w := hEnd
  refine ⟨?_, by omega⟩
  change hp0 + packPost2BaseSz m nX + 6 * (nX' * dp) + numA8 + numV + 4 * numA8 ≤
    hp0 + 13 * numA8
  omega

private lemma pp2_st9_writeArc_spec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (m uS osS vS isS dS : ℕ)
    (hu : 32 ≤ uS ∧ uS < 300) (hos : 32 ≤ osS ∧ osS < 300)
    (hv : 32 ≤ vS ∧ vS < 300) (his : 32 ≤ isS ∧ isS < 300) (hd : 32 ≤ dS ∧ dS < 300)
    (hu1 : uS ≠ dvTmp1) (hos1 : osS ≠ dvTmp1) (hv1 : vS ≠ dvTmp1)
    (his1 : isS ≠ dvTmp1) (hd1 : dS ≠ dvTmp1)
    {gP nX' iu os iv isl disp : ℕ}
    (hg300 : 300 ≤ gP) (hg_w : gP + 6 * (nX' * lanePackDPrime m) < 2 ^ w)
    (hdl_w : packPost2DpLog m < w)
    (hiu : iu < nX') (hos_lt : os < lanePackDPrime m)
    (hiv : iv < nX') (his_lt : isl < lanePackDPrime m)
    {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hrG : wm dvOpCkt = gP) (hru : wm uS = iu) (hros : wm osS = os)
    (hrv : wm vS = iv) (hris : wm isS = isl) (hrd : wm dS = disp) :
    let oe := gP + 6 * (iu * lanePackDPrime m + os)
    let ie := gP + 6 * (iv * lanePackDPrime m + isl)
    packPost2Spec w R A u Dc (packSt9HWriteArc m uS osS vS isS dS) 2000 wm
      (fun w' =>
        w' oe = iv ∧ w' (oe + 1) = isl ∧ w' (oe + 2) = disp ∧
        w' (ie + 3) = iu ∧ w' (ie + 4) = os ∧ w' (ie + 5) = disp ∧
        ∀ x, 32 ≤ x → x ≠ dvTmp1 → (x < oe ∨ oe + 3 ≤ x) →
          (x < ie + 3 ∨ ie + 6 ≤ x) → w' x = wm x) := by
  intro oe ie
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have ho_lt := packPost2_mul_add_lt hiu hos_lt
  have hi_lt := packPost2_mul_add_lt hiv his_lt
  have hoe300 : 300 ≤ oe := packPost2_ge_add hg300 _
  have hie300 : 300 ≤ ie := packPost2_ge_add hg300 _
  have hoe2_w : oe + 2 < 2 ^ w := packPost2_stride_off_lt ho_lt (by decide) hg_w
  have hie5_w : ie + 5 < 2 ^ w := packPost2_stride_off_lt hi_lt (by decide) hg_w
  have hdp := packPost2_two_pow_dplog m
  have hoe_sh : gP + 6 * (iu * 2 ^ packPost2DpLog m + os) = oe := by rw [hdp]
  have hie_sh : gP + 6 * (iv * 2 ^ packPost2DpLog m + isl) = ie := by rw [hdp]
  refine packPost2_spec_seq_le hw1 (show 550 + (450 + (550 + 450)) ≤ 2000 by decide) hwm
    (packPost2HSetEntry_spec hw dvOpCkt (packPost2DpLog m) dvTmp1 uS osS
      (by decide) (by decide) hu hos (by decide) hwm hrG hru hros hdl_w
      (lt_of_eq_of_lt hoe_sh (packPost2_lt_of_add_lt hoe2_w))) ?_
  intro w1 hw1' ⟨v1, f1⟩; rw [hoe_sh] at v1
  refine packPost2_spec_seq hw1 hw1'
    (packPost2HStore3Off_spec hw dvTmp1 0 vS isS dS (by decide) hv his hd hw1' v1
      ((f1 vS hv.1 hv1).trans hrv) ((f1 isS his.1 his1).trans hris)
      ((f1 dS hd.1 hd1).trans hrd) hoe300 (by rw [Nat.add_zero]; exact hoe2_w)) ?_
  intro w2 hw2' ⟨o0, o1, o2, f2⟩
  simp only [Nat.add_zero] at o0 o1 o2 f2
  have h2r : ∀ s, 32 ≤ s ∧ s < 300 → s ≠ dvTmp1 → w2 s = wm s := fun s hs hn =>
    (packPost2_fr_rg_reg f2 hoe300 hs).trans (f1 s hs.1 hn)
  refine packPost2_spec_seq hw1 hw2'
    (packPost2HSetEntry_spec hw dvOpCkt (packPost2DpLog m) dvTmp1 vS isS
      (by decide) (by decide) hv his (by decide) hw2'
      ((h2r dvOpCkt (by decide) (by decide)).trans hrG)
      ((h2r vS hv hv1).trans hrv) ((h2r isS his his1).trans hris) hdl_w
      (lt_of_eq_of_lt hie_sh (packPost2_lt_of_add_lt hie5_w))) ?_
  intro w3 hw3' ⟨v3, f3⟩; rw [hie_sh] at v3
  have h3r : ∀ s, 32 ≤ s ∧ s < 300 → s ≠ dvTmp1 → w3 s = wm s := fun s hs hn =>
    (f3 s hs.1 hn).trans (h2r s hs hn)
  refine packPost2_spec_mono le_rfl
    (packPost2HStore3Off_spec hw dvTmp1 3 uS osS dS (by decide) hu hos hd hw3' v3
      ((h3r uS hu hu1).trans hru) ((h3r osS hos hos1).trans hros)
      ((h3r dS hd hd1).trans hrd) hie300 hie5_w) ?_
  intro w4 ⟨i3, i4, i5, f4⟩
  have hpo : ∀ r, r < 3 → w4 (oe + r) = w2 (oe + r) := fun r hr =>
    have h300 := packPost2_ge_add hoe300 r
    (f4 _ (packPost2_ge32 h300)
      (pp2_half6_disj_oi (Nat.le_add_right _ _) (Nat.add_lt_add_left hr _))).trans
      (packPost2_fr_heap f3 (by decide) h300)
  exact ⟨(hpo 0 (by decide)).trans o0, (hpo 1 (by decide)).trans o1,
    (hpo 2 (by decide)).trans o2, i3, i4, i5,
    fun x hx hn hro hri =>
      (f4 x hx hri).trans ((f3 x hx hn).trans ((f2 x hx hro).trans (f1 x hx hn)))⟩

private lemma pp2_st9_writeArc_ok {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ} (eX : Fin nX ≃ G.X)
    (hc : P.RoleCounts) (ℓ : Bool) (a : P.PackBaseArc ℓ)
    (uS osS vS isS dS : ℕ)
    (hu : 32 ≤ uS ∧ uS < 300) (hos : 32 ≤ osS ∧ osS < 300)
    (hv : 32 ≤ vS ∧ vS < 300) (his : 32 ≤ isS ∧ isS < 300) (hd : 32 ≤ dS ∧ dS < 300)
    (hu1 : uS ≠ dvTmp1) (hos1 : osS ≠ dvTmp1) (hv1 : vS ≠ dvTmp1)
    (his1 : isS ≠ dvTmp1) (hd1 : dS ≠ dvTmp1)
    {gP : ℕ} (hg300 : 300 ≤ gP)
    (hg_w : gP + 6 * (nX * lanePackJ (2 ^ P.m) * lanePackDPrime P.m) < 2 ^ w)
    (hdl_w : packPost2DpLog P.m < w)
    {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w) (hrG : wm dvOpCkt = gP)
    (hru : wm uS = ((canonPackedNewBaseEquiv P eX).symm (canonPackSrc P ℓ a)).val)
    (hros : wm osS = (canonPackOutNum P hc ℓ (canonPackSrc P ℓ a) ⟨a, rfl⟩).val)
    (hrv : wm vS = ((canonPackedNewBaseEquiv P eX).symm (canonPackDst P ℓ a)).val)
    (hris : wm isS = (canonPackInNum P hc ℓ (canonPackDst P ℓ a) ⟨a, rfl⟩).val)
    (hrd : wm dS = vecToNat (canonPackDispl P ℓ a)) :
    packPost2Spec w R A u Dc (packSt9HWriteArc P.m uS osS vS isS dS) 2000 wm
      (fun w' => pp2_graphArcOK w' gP P eX hc ℓ a ∧
        ∀ x, 32 ≤ x → x ≠ dvTmp1 →
          pp2_graphSafe gP P eX hc ℓ (fun b => b = a) x → w' x = wm x) := by
  refine packPost2_spec_mono le_rfl
    (pp2_st9_writeArc_spec hw P.m uS osS vS isS dS hu hos hv his hd hu1 hos1 hv1 his1 hd1
      hg300 hg_w hdl_w (Fin.isLt _) (Fin.isLt _) (Fin.isLt _) (Fin.isLt _)
      hwm hrG hru hros hrv hris hrd) ?_
  rintro w' ⟨o0, o1, o2, i3, i4, i5, hf⟩
  exact ⟨⟨o0, o1, o2, i3, i4, i5⟩,
    fun x hx hn hs => let ⟨h1, h2⟩ := hs a rfl; hf x hx hn h1 h2⟩

private lemma pp2_st9_loadKey_spec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ} (eX : Fin nX ≃ G.X)
    (hc : P.RoleCounts) (ℓ : Bool) (p : Fin 4) {roleP rankP ki : ℕ}
    (hki : ki < nX * G.d * lanePackJ (2 ^ P.m) * lanePackQ (2 ^ P.m))
    (hRp300 : 300 ≤ roleP) (hRp_w : roleP + 9 * (nX * (G.d * lanePackQ (2 ^ P.m))) < 2 ^ w)
    (hRk300 : 300 ≤ rankP)
    (hRk_w : rankP + 3 * (nX * (G.d * lanePackJ (2 ^ P.m) * lanePackQ (2 ^ P.m))) < 2 ^ w)
    (hnX'_w : nX * lanePackJ (2 ^ P.m) < 2 ^ w)
    (hDp_w : lanePackDPrime P.m < 2 ^ w) (hjl_w : packPost2JLog P.m < w)
    {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hRole : packPost2RoleTblMem wm roleP P eX ℓ)
    (hRank : packPost2RankTblMem wm rankP P eX ℓ)
    (hrI : wm dvI = ki) (hrRp : wm dvChildV = roleP) (hrRk : wm dvChildBase = rankP) :
    let k := packPost2KeyOfIdx P eX ki hki
    let t := packPost2CanonSurv ℓ p; let l := lPar P.m t; let tOff := packPost2TypeOff P.m ℓ p
    let eB := canonPackedNewBaseEquiv P eX
    let rkS := packPost2RoleKind ℓ (LanePackSetup.sSrc t)
    let rkD := packPost2RoleKind ℓ (LanePackSetup.sDst t)
    packPost2Spec w R A u Dc (packSt9HLoadKey P.m ℓ p) (700 * w + 4350) wm
      (fun w' =>
        w' dvTmp5 = (eB.symm (canonRoleBase P ℓ k (LanePackSetup.sSrc t))).val ∧
        w' dvTmp6 = (eB.symm (canonRoleBase P ℓ k (LanePackSetup.sDst t))).val ∧
        w' dvTmp7 = vecToNat (canonRoleOff P ℓ k (LanePackSetup.sDst t) -
          canonRoleOff P ℓ k (LanePackSetup.sSrc t)) ∧
        w' dvAux0 = tOff + packPost2KindRank P ℓ rkS k * l ∧
        w' dvAux1 = tOff + packPost2KindRank P ℓ rkD k * l ∧
        ∀ x, 32 ≤ x → x ∉ packSt9LoadClobs → w' x = wm x) := by
  intro k t l tOff eB rkS rkD
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  let Q := lanePackQ (2 ^ P.m); let J := lanePackJ (2 ^ P.m)
  have hki' : ki < nX * (G.d * J * Q) := hki.trans_eq (by ring)
  have hki_h : ki < 2 ^ (w - 1) := by
    refine packPost2_half_of_two_mul hw1 (lt_of_le_of_lt ?_ hRk_w)
    exact le_trans (Nat.mul_le_mul_left 2 (le_of_lt hki'))
      (le_trans (Nat.mul_le_mul_right _ (by decide : 2 ≤ 3)) (Nat.le_add_left _ rankP))
  obtain ⟨hrIdx_eq, hij0_eq⟩ := pp2_st9_keyOfIdx_decode P eX ki hki
  let ix := eX.symm k.1
  let rIdx := (ix.val * G.d + k.2.1.val) * Q + k.2.2.2.val
  have hrIdx_lt : rIdx < nX * (G.d * Q) :=
    (packPost2_mul_add_lt (packPost2_mul_add_lt ix.isLt k.2.1.isLt) k.2.2.2.isLt).trans_eq
      (Nat.mul_assoc _ _ _)
  have hrRow_w : roleP + 9 * rIdx + 9 < 2 ^ w :=
    lt_of_le_of_lt (packPost2_stride_le hrIdx_lt le_rfl) hRp_w
  have hrkRow_w : rankP + 3 * ki + 3 < 2 ^ w :=
    lt_of_le_of_lt (packPost2_stride_le hki' le_rfl) hRk_w
  obtain ⟨hu_eq, hgS_eq⟩ := pp2_st9_role_coords P eX ℓ k (LanePackSetup.sSrc t)
  obtain ⟨hv_eq, hgD_eq⟩ := pp2_st9_role_coords P eX ℓ k (LanePackSetup.sDst t)
  rw [hij0_eq] at hu_eq hv_eq
  have hmS := hRole ix k.2.1 k.2.2.2 rkS
  have hmD := hRole ix k.2.1 k.2.2.2 rkD
  dsimp only [ix] at hmS hmD; rw [eX.apply_symm_apply] at hmS hmD
  have hkk : packPost2KeyIdx P eX k = ki := packPost2_keyIdx_keyOfIdx P eX ki hki
  have hmrS := hRank k rkS; have hmrD := hRank k rkD
  rw [hkk] at hmrS hmrD
  have hl0 : 0 < l := lPar_pos P.m t
  have hrS_lt : packPost2KindRank P ℓ rkS k < 2 ^ P.m * Q :=
    (packPost2_kindRank_lt P hc ℓ rkS k).trans_eq (congrArg (· * Q) P.hd)
  have hrD_lt : packPost2KindRank P ℓ rkD k < 2 ^ P.m * Q :=
    (packPost2_kindRank_lt P hc ℓ rkD k).trans_eq (congrArg (· * Q) P.hd)
  have hos_w : tOff + packPost2KindRank P ℓ rkS k * l < 2 ^ w :=
    lt_trans (lt_of_lt_of_le
      (by simpa using packPost2_typeOff_add_lt P.m ℓ p hrS_lt hl0)
      (packPost2_padOff_le P.m ℓ)) hDp_w
  have his_w : tOff + packPost2KindRank P ℓ rkD k * l < 2 ^ w :=
    lt_trans (lt_of_lt_of_le
      (by simpa using packPost2_typeOff_add_lt P.m ℓ p hrD_lt hl0)
      (packPost2_padOff_le P.m ℓ)) hDp_w
  refine packPost2_spec_mono le_rfl
    (packSt9_loadKey_raw hw P.m ℓ p hRp300 hRk300 hDp_w hjl_w P.lanePackQ_pos hki_h
      hrIdx_eq.symm hrRow_w hrkRow_w
      (lt_of_eq_of_lt hu_eq.symm (lt_trans (Fin.isLt _) hnX'_w))
      (lt_of_eq_of_lt hv_eq.symm (lt_trans (Fin.isLt _) hnX'_w))
      hos_w his_w hwm hrI hrRp hrRk hmS hmD hmrS hmrD) ?_
  rintro w' ⟨vu, vv, vd, vos, vis, hf⟩
  exact ⟨vu.trans hu_eq.symm, vv.trans hv_eq.symm,
    vd.trans (by rw [← hgD_eq, ← hgS_eq, ← packPost2_vecToNat_sub]), vos, vis, hf⟩

private lemma pp2_st9_typeInner_spec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ} (eX : Fin nX ≃ G.X)
    (hc : P.RoleCounts) (ℓ : Bool) (p : Fin 4) (k : P.Key) {gP : ℕ}
    (hg300 : 300 ≤ gP)
    (hg_w : gP + 6 * (nX * lanePackJ (2 ^ P.m) * lanePackDPrime P.m) < 2 ^ w)
    (hDp_w : lanePackDPrime P.m < 2 ^ w) (hdl_w : packPost2DpLog P.m < w)
    {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w) (hrG : wm dvOpCkt = gP)
    (hru : wm dvTmp5 = ((canonPackedNewBaseEquiv P eX).symm
      (canonRoleBase P ℓ k (LanePackSetup.sSrc (packPost2CanonSurv ℓ p)))).val)
    (hrv : wm dvTmp6 = ((canonPackedNewBaseEquiv P eX).symm
      (canonRoleBase P ℓ k (LanePackSetup.sDst (packPost2CanonSurv ℓ p)))).val)
    (hrd : wm dvTmp7 = vecToNat
      (canonRoleOff P ℓ k (LanePackSetup.sDst (packPost2CanonSurv ℓ p)) -
        canonRoleOff P ℓ k (LanePackSetup.sSrc (packPost2CanonSurv ℓ p))))
    (hros : wm dvAux0 = packPost2TypeOff P.m ℓ p +
      packPost2KindRank P ℓ (packPost2RoleKind ℓ (LanePackSetup.sSrc (packPost2CanonSurv ℓ p))) k *
        lPar P.m (packPost2CanonSurv ℓ p))
    (hris : wm dvAux1 = packPost2TypeOff P.m ℓ p +
      packPost2KindRank P ℓ (packPost2RoleKind ℓ (LanePackSetup.sDst (packPost2CanonSurv ℓ p))) k *
        lPar P.m (packPost2CanonSurv ℓ p)) :
    let ts : LanePackSetup.SurvType ℓ := ⟨packPost2CanonSurv ℓ p, packPost2_canonSurv_mem ℓ p⟩
    let l := lPar P.m ts.1
    packPost2Spec w R A u Dc
      (hForRange dvJ dvJBnd (eC 0) (eC l)
        (mSeqList
          [ hAssign dvTmp2 (eAdd (eV dvAux0) (eV dvJ)),
            hAssign dvTmp3 (eAdd (eV dvAux1) (eV dvJ)),
            packSt9HWriteArc P.m dvTmp5 dvTmp2 dvTmp6 dvTmp3 dvTmp7 ]))
      (150 + l * 2500) wm
      (fun w' =>
        (∀ j : Fin l, pp2_graphArcOK w' gP P eX hc ℓ (Sum.inl (k, ⟨ts, j⟩))) ∧
        ∀ x, 32 ≤ x → x ∉ ([dvJ, dvJBnd, dvTmp1, dvTmp2, dvTmp3] : List ℕ) →
          pp2_graphSafe gP P eX hc ℓ (fun a => ∃ j : Fin l, a = Sum.inl (k, ⟨ts, j⟩)) x →
          w' x = wm x) := by
  intro ts l
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have hl_w : l < 2 ^ w :=
    lt_trans (lt_of_le_of_lt (Nat.le_mul_of_pos_left l (by decide : 0 < 2))
      (packPost2_lPar_two_mul_lt_dp P.m ts.1)) hDp_w
  let cl : List ℕ := [dvJ, dvJBnd, dvTmp1, dvTmp2, dvTmp3]
  let T : P.PackBaseArc ℓ → Prop := fun a => ∃ j : Fin l, a = Sum.inl (k, ⟨ts, j⟩)
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun n wn =>
    (∀ j : Fin l, j.val < n → pp2_graphArcOK wn gP P eX hc ℓ (Sum.inl (k, ⟨ts, j⟩))) ∧
    ∀ x, 32 ≤ x → x ∉ cl → pp2_graphSafe gP P eX hc ℓ T x → wn x = wm x
  refine packPost2_spec_mono le_rfl
    (packPost2_spec_for0_c hw dvJ dvJBnd l (by decide) (by decide) (by decide)
      (stepC := 2300) hwm hl_w Inv ?_ ?_ ?_) ?_
  · intro n a b hf ⟨hok, hfr⟩
    exact ⟨fun j hj => pp2_graphArcOK_frame_heap hg300 (hok j hj)
        (fun _ hx => packPost2_fr2_heap hf (by decide) (by decide) hx),
      fun x hx hn hs => (hf x hx (packPost2_ne_of_notMem (by decide) hn)
        (packPost2_ne_of_notMem (by decide) hn)).trans (hfr x hx hn hs)⟩
  · exact ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
  · intro j hj wj hwj hxj hbj ⟨iok, ifr⟩
    let jf : Fin l := ⟨j, hj⟩
    let a : P.PackBaseArc ℓ := Sum.inl (k, ⟨ts, jf⟩)
    have hout := packPost2_outNum_inl P hc ℓ k p jf
    have hin := packPost2_inNum_inl P hc ℓ k p jf
    have hjr : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ cl → wj s = wm s := fun s hs hn =>
      ifr s hs.1 hn (pp2_graphSafe_out (Or.inl (packPost2_lt300 hs.2 hg300)))
    refine packPost2_spec_seq_le hw1 (show 150 + (150 + 2000) ≤ 2300 by decide) hwj
      (packPost2_aAddV hw dvTmp2 dvAux0 dvJ (by decide) (by decide) hwj
        ((hjr dvAux0 (by decide) (by decide)).trans hros) hxj
        (lt_of_eq_of_lt hout.symm (lt_trans (Fin.isLt _) hDp_w))) ?_
    intro w1 hw1' ⟨v1, f1⟩
    refine packPost2_spec_seq hw1 hw1'
      (packPost2_aAddV hw dvTmp3 dvAux1 dvJ (by decide) (by decide) hw1'
        ((f1 dvAux1 (by decide) (by decide)).trans
          ((hjr dvAux1 (by decide) (by decide)).trans hris))
        ((f1 dvJ (by decide) (by decide)).trans hxj)
        (lt_of_eq_of_lt hin.symm (lt_trans (Fin.isLt _) hDp_w))) ?_
    intro w2 hw2' ⟨v2, f2⟩
    have h2m : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ cl → w2 s = wm s := fun s hs hn =>
      (f2 s hs.1 (packPost2_ne_of_notMem (by decide) hn)).trans
        ((f1 s hs.1 (packPost2_ne_of_notMem (by decide) hn)).trans (hjr s hs hn))
    refine packPost2_spec_mono le_rfl
      (pp2_st9_writeArc_ok hw P eX hc ℓ a dvTmp5 dvTmp2 dvTmp6 dvTmp3 dvTmp7
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        hg300 hg_w hdl_w hw2'
        ((h2m dvOpCkt (by decide) (by decide)).trans hrG)
        ((h2m dvTmp5 (by decide) (by decide)).trans hru)
        (((f2 dvTmp2 (by decide) (by decide)).trans v1).trans hout.symm)
        ((h2m dvTmp6 (by decide) (by decide)).trans hrv)
        (v2.trans hin.symm)
        ((h2m dvTmp7 (by decide) (by decide)).trans hrd)) ?_
    intro w3 ⟨aok, f3⟩
    have h3j : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ ([dvTmp1, dvTmp2, dvTmp3] : List ℕ) → w3 s = wj s :=
      fun s hs hn =>
        (f3 s hs.1 (packPost2_ne_of_notMem (by decide) hn)
          (pp2_graphSafe_out (Or.inl (packPost2_lt300 hs.2 hg300)))).trans
          ((f2 s hs.1 (packPost2_ne_of_notMem (by decide) hn)).trans
            (f1 s hs.1 (packPost2_ne_of_notMem (by decide) hn)))
    refine ⟨(h3j dvJ (by decide) (by decide)).trans hxj,
      (h3j dvJBnd (by decide) (by decide)).trans hbj,
      fun j' hj' => ?_, fun x hx hn hs => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt | heq
      · refine pp2_graphArcOK_frame_safe (fun b => b = a) hg300 ?_ (iok j' hlt)
          (fun _ hx hsf => (f3 _ (packPost2_ge32 hx) (packPost2_ne300 (by decide) hx) hsf).trans
            ((packPost2_fr_heap f2 (by decide) hx).trans (packPost2_fr_heap f1 (by decide) hx)))
        intro he
        have hje : j' = jf := eq_of_heq (Sigma.mk.inj (Prod.mk.inj (Sum.inl.inj he)).2).2
        rw [hje] at hlt; exact Nat.lt_irrefl j hlt
      · have hje : j' = jf := Fin.ext heq; rw [hje]; exact aok
    · exact (f3 x hx (packPost2_ne_of_notMem (by decide) hn)
        (pp2_graphSafe_mono (fun _ h => ⟨jf, h⟩) hs)).trans
        ((f2 x hx (packPost2_ne_of_notMem (by decide) hn)).trans
          ((f1 x hx (packPost2_ne_of_notMem (by decide) hn)).trans (ifr x hx hn hs)))
  · intro w' ⟨hok, hfr⟩; exact ⟨fun j => hok j j.isLt, hfr⟩

private lemma pp2_st9_fillGraphType_spec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ} (eX : Fin nX ≃ G.X)
    (hc : P.RoleCounts) (ℓ : Bool) (p : Fin 4) {roleP rankP gP : ℕ}
    (hRp300 : 300 ≤ roleP) (hRpG : roleP + 9 * (nX * (G.d * lanePackQ (2 ^ P.m))) ≤ gP)
    (hRk300 : 300 ≤ rankP)
    (hRkG : rankP + 3 * (nX * (G.d * lanePackJ (2 ^ P.m) * lanePackQ (2 ^ P.m))) ≤ gP)
    (hg_w : gP + 6 * (nX * lanePackJ (2 ^ P.m) * lanePackDPrime P.m) < 2 ^ w)
    (hDp_w : lanePackDPrime P.m < 2 ^ w) (hjl_w : packPost2JLog P.m < w)
    (hdl_w : packPost2DpLog P.m < w)
    {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hRole : packPost2RoleTblMem wm roleP P eX ℓ)
    (hRank : packPost2RankTblMem wm rankP P eX ℓ)
    (hrNk : wm dvRunPref = nX * (G.d * lanePackJ (2 ^ P.m) * lanePackQ (2 ^ P.m)))
    (hrRp : wm dvChildV = roleP) (hrRk : wm dvChildBase = rankP) (hrG : wm dvOpCkt = gP) :
    let ts : LanePackSetup.SurvType ℓ := ⟨packPost2CanonSurv ℓ p, packPost2_canonSurv_mem ℓ p⟩
    let l := lPar P.m ts.1
    let numKeys := nX * (G.d * lanePackJ (2 ^ P.m) * lanePackQ (2 ^ P.m))
    packPost2Spec w R A u Dc (packSt9HFillGraphType P.m ℓ p) (pp2_st9TypeCost numKeys l w) wm
      (fun w' =>
        (∀ (k : P.Key) (j : Fin l), pp2_graphArcOK w' gP P eX hc ℓ (Sum.inl (k, ⟨ts, j⟩))) ∧
        ∀ x, 32 ≤ x → x ∉ pp2_st9FillClobs →
          pp2_graphSafe gP P eX hc ℓ
            (fun a => ∃ (k : P.Key) (j : Fin l), a = Sum.inl (k, ⟨ts, j⟩)) x →
          w' x = wm x) := by
  intro ts l numKeys
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have hg300 : 300 ≤ gP := le_trans hRp300 (packPost2_le_of_add_le hRpG)
  have hg0_w : gP < 2 ^ w := packPost2_lt_of_add_lt hg_w
  have hnX'_w : nX * lanePackJ (2 ^ P.m) < 2 ^ w :=
    lt_of_le_of_lt (le_trans (Nat.le_mul_of_pos_right _ (packDPrime_pos P.m))
      (le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 6)) (Nat.le_add_left _ gP))) hg_w
  have hnk_eq : numKeys = nX * G.d * lanePackJ (2 ^ P.m) * lanePackQ (2 ^ P.m) := by
    dsimp only [numKeys]; ring
  let T : P.PackBaseArc ℓ → Prop := fun a => ∃ (k : P.Key) (j : Fin l), a = Sum.inl (k, ⟨ts, j⟩)
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun n wn =>
    (∀ (k : P.Key) (j : Fin l), packPost2KeyIdx P eX k < n →
      pp2_graphArcOK wn gP P eX hc ℓ (Sum.inl (k, ⟨ts, j⟩))) ∧
    ∀ x, 32 ≤ x → x ∉ pp2_st9FillClobs → pp2_graphSafe gP P eX hc ℓ T x → wn x = wm x
  refine packPost2_spec_mono le_rfl
    (packPost2_spec_for0_v hw dvI dvIBnd dvRunPref (by decide) (by decide) (by decide)
      (by decide) (by decide) (stepC := (700 * w + 4350) + (150 + l * 2500))
      hwm hrNk Inv ?_ ?_ ?_) ?_
  · intro n a b hf ⟨hok, hfr⟩
    exact ⟨fun k j hk => pp2_graphArcOK_frame_heap hg300 (hok k j hk)
        (fun _ hx => packPost2_fr2_heap hf (by decide) (by decide) hx),
      fun x hx hn hs => (hf x hx (packPost2_ne_of_notMem (by decide) hn)
        (packPost2_ne_of_notMem (by decide) hn)).trans (hfr x hx hn hs)⟩
  · exact ⟨fun _ _ hk => absurd hk (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
  · intro i hi wi hwi hxi hbi ⟨iok, ifr⟩
    have hi' := hi.trans_eq hnk_eq
    let ki := packPost2KeyOfIdx P eX i hi'
    have hlt_g : ∀ x, 300 ≤ x → x < gP → wi x = wm x := fun _ hx hlt =>
      packPost2_fr_cl_rg_heap ifr (by decide) hx (pp2_graphSafe_out (Or.inl hlt))
    have hRole_i := packPost2RoleTblMem_frame hRole fun x hx1 hx2 =>
      hlt_g x (le_trans hRp300 hx1) (lt_of_lt_of_le hx2 hRpG)
    have hRank_i := packPost2RankTblMem_frame hRank fun x hx1 hx2 =>
      hlt_g x (le_trans hRk300 hx1) (lt_of_lt_of_le hx2 hRkG)
    have hir : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ pp2_st9FillClobs → wi s = wm s := fun s hs hn =>
      ifr s hs.1 hn (pp2_graphSafe_out (Or.inl (packPost2_lt300 hs.2 hg300)))
    refine packPost2_spec_seq hw1 hwi
      (pp2_st9_loadKey_spec hw P eX hc ℓ p hi' hRp300 (lt_of_le_of_lt hRpG hg0_w)
        hRk300 (lt_of_le_of_lt hRkG hg0_w) hnX'_w hDp_w hjl_w hwi hRole_i hRank_i hxi
        ((hir dvChildV (by decide) (by decide)).trans hrRp)
        ((hir dvChildBase (by decide) (by decide)).trans hrRk)) ?_
    intro w1 hw1' ⟨vu, vv, vd, vos, vis, f1⟩
    refine packPost2_spec_mono le_rfl
      (pp2_st9_typeInner_spec hw P eX hc ℓ p ki hg300 hg_w hDp_w hdl_w hw1'
        ((f1 dvOpCkt (by decide) (by decide)).trans
          ((hir dvOpCkt (by decide) (by decide)).trans hrG))
        vu vv vd vos vis) ?_
    intro w2 ⟨kok, f2⟩
    have h2i : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ ([dvJ, dvJBnd] ++ packSt9LoadClobs) → w2 s = wi s :=
      fun s hs hn =>
        (f2 s hs.1 (packPost2_notMem_sub (by decide) hn)
          (pp2_graphSafe_out (Or.inl (packPost2_lt300 hs.2 hg300)))).trans
          (f1 s hs.1 (packPost2_notMem_sub (by decide) hn))
    refine ⟨(h2i dvI (by decide) (by decide)).trans hxi,
      (h2i dvIBnd (by decide) (by decide)).trans hbi,
      fun k j hk => ?_, fun x hx hn hs => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
      · refine pp2_graphArcOK_frame_safe (fun a => ∃ j' : Fin l, a = Sum.inl (ki, ⟨ts, j'⟩))
          hg300 ?_ (iok k j hlt) (fun _ hx hsf =>
            (packPost2_fr_cl_rg_heap f2 (by decide) hx hsf).trans
              (packPost2_fr_cl_heap f1 (by decide) hx))
        rintro ⟨_, he⟩
        have hke : k = ki := (Prod.mk.inj (Sum.inl.inj he)).1
        rw [hke, packPost2_keyIdx_keyOfIdx] at hlt; exact Nat.lt_irrefl i hlt
      · have hke : k = ki :=
          packPost2_keyIdx_inj P eX (heq.trans (packPost2_keyIdx_keyOfIdx P eX i hi').symm)
        rw [hke]; exact kok j
    · exact (f2 x hx (packPost2_notMem_sub (by decide) hn)
        (pp2_graphSafe_mono (fun _ ⟨j, hj⟩ => ⟨ki, j, hj⟩) hs)).trans
        ((f1 x hx (packPost2_notMem_sub (by decide) hn)).trans (ifr x hx hn hs))
  · intro w' ⟨hok, hfr⟩
    exact ⟨fun k j => hok k j ((packPost2_keyIdx_lt P eX k).trans_eq hnk_eq.symm), hfr⟩

private lemma pp2_st9_padInner_spec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ} (eX : Fin nX ≃ G.X)
    (hc : P.RoleCounts) (ℓ : Bool) (iv : Fin (nX * lanePackJ (2 ^ P.m))) {gP : ℕ}
    (hg300 : 300 ≤ gP)
    (hg_w : gP + 6 * (nX * lanePackJ (2 ^ P.m) * lanePackDPrime P.m) < 2 ^ w)
    (hDp_w : lanePackDPrime P.m < 2 ^ w) (hdl_w : packPost2DpLog P.m < w)
    {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w) (hrG : wm dvOpCkt = gP)
    (hrI : wm dvI = iv.val) (hr6 : wm dvTmp6 = iv.val ^^^ 1) (hr7 : wm dvTmp7 = 0) :
    let v := canonPackedNewBaseEquiv P eX iv
    let pc := packPost2PadCount P.m ℓ
    packPost2Spec w R A u Dc
      (hForRange dvJ dvJBnd (eC 0) (eC pc)
        (mSeqList
          [ hAssign dvTmp2 (eAdd (eV dvJ) (eC (packPost2PadOff P.m ℓ))),
            packSt9HWriteArc P.m dvI dvTmp2 dvTmp6 dvTmp2 dvTmp7 ]))
      (150 + pc * 2350) wm
      (fun w' =>
        (∀ n : Fin (P.padCount ℓ), pp2_graphArcOK w' gP P eX hc ℓ (Sum.inr (v, n))) ∧
        ∀ x, 32 ≤ x → x ∉ ([dvJ, dvJBnd, dvTmp1, dvTmp2] : List ℕ) →
          pp2_graphSafe gP P eX hc ℓ
            (fun a => ∃ n : Fin (P.padCount ℓ), a = Sum.inr (v, n)) x →
          w' x = wm x) := by
  intro v pc
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have hpc_eq : P.padCount ℓ = pc := packPost2_padCount_eq P ℓ
  have hpc_w : pc < 2 ^ w := lt_of_le_of_lt (Nat.sub_le _ _) hDp_w
  let eB := canonPackedNewBaseEquiv P eX
  have huv : (eB.symm v).val = iv.val := congrArg Fin.val (eB.symm_apply_apply iv)
  have hvv : (eB.symm (canonTagShift P v)).val = iv.val ^^^ 1 :=
    (packPost2_tagShift_idx_xor P eX v).trans (congrArg (· ^^^ 1) huv)
  let cl : List ℕ := [dvJ, dvJBnd, dvTmp1, dvTmp2]
  let T : P.PackBaseArc ℓ → Prop := fun a => ∃ n : Fin (P.padCount ℓ), a = Sum.inr (v, n)
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun k wk =>
    (∀ n : Fin (P.padCount ℓ), n.val < k → pp2_graphArcOK wk gP P eX hc ℓ (Sum.inr (v, n))) ∧
    ∀ x, 32 ≤ x → x ∉ cl → pp2_graphSafe gP P eX hc ℓ T x → wk x = wm x
  refine packPost2_spec_mono le_rfl
    (packPost2_spec_for0_c hw dvJ dvJBnd pc (by decide) (by decide) (by decide)
      (stepC := 2150) hwm hpc_w Inv ?_ ?_ ?_) ?_
  · intro k a b hf ⟨hok, hfr⟩
    exact ⟨fun n hn => pp2_graphArcOK_frame_heap hg300 (hok n hn)
        (fun _ hx => packPost2_fr2_heap hf (by decide) (by decide) hx),
      fun x hx hn hs => (hf x hx (packPost2_ne_of_notMem (by decide) hn)
        (packPost2_ne_of_notMem (by decide) hn)).trans (hfr x hx hn hs)⟩
  · exact ⟨fun _ hn => absurd hn (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
  · intro j hj wj hwj hxj hbj ⟨iok, ifr⟩
    let nf : Fin (P.padCount ℓ) := ⟨j, hj.trans_eq hpc_eq.symm⟩
    let a : P.PackBaseArc ℓ := Sum.inr (v, nf)
    have hout := packPost2_outNum_inr P hc ℓ v nf
    have hin := packPost2_inNum_inr P hc ℓ v nf
    have hsl_w : j + packPost2PadOff P.m ℓ < 2 ^ w :=
      lt_of_eq_of_lt ((Nat.add_comm _ _).trans hout.symm) (lt_trans (Fin.isLt _) hDp_w)
    have hjr : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ cl → wj s = wm s := fun s hs hn =>
      ifr s hs.1 hn (pp2_graphSafe_out (Or.inl (packPost2_lt300 hs.2 hg300)))
    refine packPost2_spec_seq_le hw1 (show 150 + 2000 ≤ 2150 by decide) hwj
      (packPost2_aAddC hw dvTmp2 dvJ (packPost2PadOff P.m ℓ) (by decide) hwj hxj hsl_w) ?_
    intro w1 hw1' ⟨v1, f1⟩; rw [Nat.add_comm] at v1
    have h1m : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ cl → w1 s = wm s := fun s hs hn =>
      (f1 s hs.1 (packPost2_ne_of_notMem (by decide) hn)).trans (hjr s hs hn)
    refine packPost2_spec_mono le_rfl
      (pp2_st9_writeArc_ok hw P eX hc ℓ a dvI dvTmp2 dvTmp6 dvTmp2 dvTmp7
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        hg300 hg_w hdl_w hw1'
        ((h1m dvOpCkt (by decide) (by decide)).trans hrG)
        (((h1m dvI (by decide) (by decide)).trans hrI).trans huv.symm)
        (v1.trans hout.symm)
        (((h1m dvTmp6 (by decide) (by decide)).trans hr6).trans hvv.symm)
        (v1.trans hin.symm)
        (((h1m dvTmp7 (by decide) (by decide)).trans hr7).trans
          (packPost2_vecToNat_zero P.L').symm)) ?_
    intro w2 ⟨aok, f2⟩
    have h2j : ∀ s, 32 ≤ s ∧ s < 300 → s ≠ dvTmp1 → s ≠ dvTmp2 → w2 s = wj s :=
      fun s hs h1 h2 =>
        (f2 s hs.1 h1 (pp2_graphSafe_out (Or.inl (packPost2_lt300 hs.2 hg300)))).trans
          (f1 s hs.1 h2)
    refine ⟨(h2j dvJ (by decide) (by decide) (by decide)).trans hxj,
      (h2j dvJBnd (by decide) (by decide) (by decide)).trans hbj,
      fun n hn => ?_, fun x hx hn hs => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | heq
      · refine pp2_graphArcOK_frame_safe (fun b => b = a) hg300 ?_ (iok n hlt)
          (fun _ hx hsf => (f2 _ (packPost2_ge32 hx) (packPost2_ne300 (by decide) hx) hsf).trans
            (packPost2_fr_heap f1 (by decide) hx))
        intro he
        have hne : n = nf := (Prod.mk.inj (Sum.inr.inj he)).2
        rw [hne] at hlt; exact Nat.lt_irrefl j hlt
      · have hne : n = nf := Fin.ext heq; rw [hne]; exact aok
    · exact (f2 x hx (packPost2_ne_of_notMem (by decide) hn)
        (pp2_graphSafe_mono (fun _ h => ⟨nf, h⟩) hs)).trans
        ((f1 x hx (packPost2_ne_of_notMem (by decide) hn)).trans (ifr x hx hn hs))
  · intro w' ⟨hok, hfr⟩; exact ⟨fun n => hok n (n.isLt.trans_eq hpc_eq), hfr⟩

private lemma pp2_st9_fillGraphPad_spec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ} (eX : Fin nX ≃ G.X)
    (hc : P.RoleCounts) (ℓ : Bool) {gP : ℕ}
    (hg300 : 300 ≤ gP)
    (hg_w : gP + 6 * (nX * lanePackJ (2 ^ P.m) * lanePackDPrime P.m) < 2 ^ w)
    (hDp_w : lanePackDPrime P.m < 2 ^ w) (hdl_w : packPost2DpLog P.m < w)
    {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hrNX' : wm dvHidSum = nX * lanePackJ (2 ^ P.m)) (hrG : wm dvOpCkt = gP) :
    let nX' := nX * lanePackJ (2 ^ P.m)
    packPost2Spec w R A u Dc (packSt9HFillGraphPad P.m ℓ)
      (pp2_st9PadCost nX' (packPost2PadCount P.m ℓ)) wm
      (fun w' =>
        (∀ z : P.NewBase × Fin (P.padCount ℓ), pp2_graphArcOK w' gP P eX hc ℓ (Sum.inr z)) ∧
        ∀ x, 32 ≤ x → x ∉ pp2_st9FillClobs →
          pp2_graphSafe gP P eX hc ℓ (fun a => ∃ z, a = Sum.inr z) x → w' x = wm x) := by
  intro nX'
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have h1_w : 1 < 2 ^ w := lt_of_lt_of_le (by decide) (packPost2_512 hw)
  let eB := canonPackedNewBaseEquiv P eX
  let pc := packPost2PadCount P.m ℓ
  let T : P.PackBaseArc ℓ → Prop := fun a => ∃ z, a = Sum.inr z
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun k wk =>
    (∀ (v : P.NewBase) (n : Fin (P.padCount ℓ)), (eB.symm v).val < k →
      pp2_graphArcOK wk gP P eX hc ℓ (Sum.inr (v, n))) ∧
    ∀ x, 32 ≤ x → x ∉ pp2_st9FillClobs → pp2_graphSafe gP P eX hc ℓ T x → wk x = wm x
  refine packPost2_spec_mono le_rfl
    (packPost2_spec_for0_v hw dvI dvIBnd dvHidSum (by decide) (by decide) (by decide)
      (by decide) (by decide) (stepC := 150 + (60 + (150 + pc * 2350)))
      hwm hrNX' Inv ?_ ?_ ?_) ?_
  · intro k a b hf ⟨hok, hfr⟩
    exact ⟨fun v n hv => pp2_graphArcOK_frame_heap hg300 (hok v n hv)
        (fun _ hx => packPost2_fr2_heap hf (by decide) (by decide) hx),
      fun x hx hn hs => (hf x hx (packPost2_ne_of_notMem (by decide) hn)
        (packPost2_ne_of_notMem (by decide) hn)).trans (hfr x hx hn hs)⟩
  · exact ⟨fun _ _ hv => absurd hv (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
  · intro i hi wi hwi hxi hbi ⟨iok, ifr⟩
    let iv : Fin nX' := ⟨i, hi⟩
    have hrGi : wi dvOpCkt = gP :=
      (ifr dvOpCkt (by decide) (by decide)
        (pp2_graphSafe_out (Or.inl (packPost2_lt300 (by decide) hg300)))).trans hrG
    refine packPost2_spec_seq hw1 hwi
      (packPost2_aXorC hw dvTmp6 dvI 1 (by decide) hwi hxi h1_w) ?_
    intro w1 hw1' ⟨v1, f1⟩
    refine packPost2_spec_seq hw1 hw1'
      (packPost2_aC hw dvTmp7 0 hw1' (Nat.two_pow_pos w)) ?_
    intro w2 hw2' ⟨v2, f2⟩
    refine packPost2_spec_mono le_rfl
      (pp2_st9_padInner_spec hw P eX hc ℓ iv hg300 hg_w hDp_w hdl_w hw2'
        ((f2 dvOpCkt (by decide) (by decide)).trans
          ((f1 dvOpCkt (by decide) (by decide)).trans hrGi))
        ((f2 dvI (by decide) (by decide)).trans ((f1 dvI (by decide) (by decide)).trans hxi))
        ((f2 dvTmp6 (by decide) (by decide)).trans v1) v2) ?_
    intro w3 ⟨vok, f3⟩
    have h3i : ∀ s, 32 ≤ s ∧ s < 300 →
        s ∉ ([dvJ, dvJBnd, dvTmp1, dvTmp2, dvTmp6, dvTmp7] : List ℕ) → w3 s = wi s :=
      fun s hs hn =>
        (f3 s hs.1 (packPost2_notMem_sub (by decide) hn)
          (pp2_graphSafe_out (Or.inl (packPost2_lt300 hs.2 hg300)))).trans
          ((f2 s hs.1 (packPost2_ne_of_notMem (by decide) hn)).trans
            (f1 s hs.1 (packPost2_ne_of_notMem (by decide) hn)))
    refine ⟨(h3i dvI (by decide) (by decide)).trans hxi,
      (h3i dvIBnd (by decide) (by decide)).trans hbi,
      fun v n hv => ?_, fun x hx hn hs => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | heq
      · refine pp2_graphArcOK_frame_safe (fun a => ∃ n', a = Sum.inr (eB iv, n'))
          hg300 ?_ (iok v n hlt) (fun _ hx hsf =>
            (packPost2_fr_cl_rg_heap f3 (by decide) hx hsf).trans
              ((packPost2_fr_heap f2 (by decide) hx).trans (packPost2_fr_heap f1 (by decide) hx)))
        rintro ⟨_, he⟩
        have hve : v = eB iv := (Prod.mk.inj (Sum.inr.inj he)).1
        rw [hve, eB.symm_apply_apply] at hlt; exact Nat.lt_irrefl i hlt
      · have hve : v = eB iv := eB.symm.injective
          (Fin.ext (heq.trans (congrArg Fin.val (eB.symm_apply_apply iv)).symm))
        rw [hve]; exact vok n
    · exact (f3 x hx (packPost2_notMem_sub (by decide) hn)
        (pp2_graphSafe_mono (fun _ ⟨n, hn'⟩ => ⟨(eB iv, n), hn'⟩) hs)).trans
        ((f2 x hx (packPost2_ne_of_notMem (by decide) hn)).trans
          ((f1 x hx (packPost2_ne_of_notMem (by decide) hn)).trans (ifr x hx hn hs)))
  · intro w' ⟨hok, hfr⟩; exact ⟨fun ⟨v, n⟩ => hok v n (Fin.isLt _), hfr⟩

private lemma pp2_st9_arcStep_raw {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (m L'' : ℕ) {aTbl gP wP atlP e dstPos bw inSl : ℕ}
    (hAt300 : 300 ≤ aTbl) (hg300 : 300 ≤ gP) (hw300 : 300 ≤ wP) (hatl300 : 300 ≤ atlP)
    (hAt_w : aTbl + 3 * e + 3 < 2 ^ w)
    (hg_w : gP + 6 * ((e / lanePackDPrime m) / 2 ^ L'' * lanePackDPrime m +
      e % lanePackDPrime m) + 2 < 2 ^ w)
    (hw_atl : wP + e < atlP) (hatl_w : atlP + 4 * e + 4 < 2 ^ w)
    (hDp_w : lanePackDPrime m < 2 ^ w) (hL'_w : L'' < w) (hdl_w : packPost2DpLog m < w)
    {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hrI : wm dvI = e) (hrL : wm dvOpPtr = L'') (hrAt : wm dvNewOpPtr = aTbl)
    (hrG : wm dvOpCkt = gP) (hrW : wm dvOpNArgs = wP) (hrAtl : wm dvNewArgs = atlP)
    (hmD : wm (aTbl + 3 * e + 1) = dstPos) (hmB : wm (aTbl + 3 * e + 2) = bw)
    (hmI : wm (gP + 6 * ((e / lanePackDPrime m) / 2 ^ L'' * lanePackDPrime m +
      e % lanePackDPrime m) + 1) = inSl) :
    let dp := lanePackDPrime m
    packPost2Spec w R A u Dc
      (mSeqList
        [ hAssign dvTmp2 (eShr (eV dvI) (eC (packPost2DpLog m))),
          hAssign dvTmp3 (eAnd (eV dvI) (eC (dp - 1))),
          hAssign dvTmp4 (eShr (eV dvTmp2) (eV dvOpPtr)),
          hAssign dvTmp1 (eAdd (eV dvNewOpPtr) (eMul (eV dvI) (eC 3))),
          hAssign dvTmp5 (eLoad (eAdd (eV dvTmp1) (eC 1))),
          hAssign dvTmp6 (eLoad (eAdd (eV dvTmp1) (eC 2))),
          packPost2HSetEntry dvOpCkt (packPost2DpLog m) dvTmp1 dvTmp4 dvTmp3,
          hAssign dvTmp4 (eLoad (eAdd (eV dvTmp1) (eC 1))),
          hStore (eAdd (eV dvOpNArgs) (eV dvI)) (eV dvTmp6),
          hAssign dvTmp1 (eAdd (eShl (eV dvI) (eC 2)) (eV dvNewArgs)),
          packPost2HStore3Off dvTmp1 0 dvTmp2 dvTmp3 dvTmp5,
          hStore (eAdd (eV dvTmp1) (eC 3)) (eV dvTmp4) ])
      (100 * w + 2700) wm
      (fun w' =>
        w' (wP + e) = bw ∧ w' (atlP + 4 * e) = e / dp ∧ w' (atlP + 4 * e + 1) = e % dp ∧
        w' (atlP + 4 * e + 2) = dstPos ∧ w' (atlP + 4 * e + 3) = inSl ∧
        ∀ x, 32 ≤ x → x ∉ pp2_st9ArcStepClobs → x ≠ wP + e →
          (x < atlP + 4 * e ∨ atlP + 4 * e + 4 ≤ x) → w' x = wm x) := by
  intro dp
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have h3h : 3 < 2 ^ (w - 1) :=
    packPost2_half_of_two_mul hw1 (lt_of_lt_of_le (by decide) (packPost2_512 hw))
  let posIdx := e / dp; let hv := e % dp; let ix' := posIdx / 2 ^ L''
  let ar := aTbl + 3 * e; let ge := gP + 6 * (ix' * dp + hv); let ap := atlP + 4 * e
  have har300 : 300 ≤ ar := packPost2_ge_add hAt300 _
  have hge300 : 300 ≤ ge := packPost2_ge_add hg300 _
  have hwe300 : 300 ≤ wP + e := packPost2_ge_add hw300 _
  have hap300 : 300 ≤ ap := packPost2_ge_add hatl300 _
  have hge_sh : gP + 6 * (ix' * 2 ^ packPost2DpLog m + hv) = ge := by
    rw [packPost2_two_pow_dplog]
  have hap_sh : e * 2 ^ 2 + atlP = ap := by
    rw [show (2 : ℕ) ^ 2 = 4 by rfl]; dsimp only [ap]; ring
  have hap3_w : ap + 3 < 2 ^ w := packPost2_off_lt_w (by decide) le_rfl hatl_w
  have hap2_w : ap + 2 < 2 ^ w := packPost2_off_lt_w (by decide) le_rfl hatl_w
  have hap0_w : ap < 2 ^ w := packPost2_lt_of_add_lt hap3_w
  have hwe_ap : wP + e < ap := lt_of_lt_of_le hw_atl (Nat.le_add_right _ _)
  have hcost : 150 + (150 + (150 + ((100 * w + 300) + (150 + (150 + (550 + (150 +
      (150 + (200 + (450 + 150)))))))))) ≤ 100 * w + 2700 := le_of_eq (by ring)
  refine packPost2_spec_seq_le hw1 hcost hwm
    (packPost2_aShrC hw dvTmp2 dvI (packPost2DpLog m) (by decide) hwm hrI hdl_w) ?_
  intro w1 hw1' ⟨v1, f1⟩; rw [pp2_shr_dplog] at v1
  have h1 : ∀ x, 32 ≤ x → x ∉ pp2_st9ArcStepClobs → w1 x = wm x :=
    fun x hx hn => f1 x hx (packPost2_ne_of_notMem (by decide) hn)
  refine packPost2_spec_seq hw1 hw1'
    (packPost2_aAndC hw dvTmp3 dvI (dp - 1) (by decide) hw1'
      ((h1 dvI (by decide) (by decide)).trans hrI)
      (lt_of_le_of_lt (Nat.sub_le _ _) hDp_w)) ?_
  intro w2 hw2' ⟨v2, f2⟩; rw [pp2_and_dp_sub_one] at v2
  have h2 := packPost2_fr_step h1 f2 (by decide)
  refine packPost2_spec_seq hw1 hw2'
    (packPost2_aShrV hw dvTmp4 dvTmp2 dvOpPtr (by decide) (by decide) hw2'
      ((f2 dvTmp2 (by decide) (by decide)).trans v1)
      ((h2 dvOpPtr (by decide) (by decide)).trans hrL) hL'_w) ?_
  intro w3 hw3' ⟨v3, f3⟩; rw [Nat.shiftRight_eq_div_pow] at v3
  have h3 := packPost2_fr_step h2 f3 (by decide)
  refine packPost2_spec_seq hw1 hw3'
    (packPost2_aAddMulC hw dvTmp1 dvNewOpPtr dvI 3 (by decide) (by decide) hw3'
      ((h3 dvNewOpPtr (by decide) (by decide)).trans hrAt)
      ((h3 dvI (by decide) (by decide)).trans hrI) h3h (packPost2_lt_of_add_lt hAt_w)) ?_
  intro w4 hw4' ⟨v4, f4⟩; have h4 := packPost2_fr_step h3 f4 (by decide)
  refine packPost2_spec_seq hw1 hw4'
    (packPost2_aLoadAddC hw dvTmp5 dvTmp1 1 (by decide) hw4' v4 (packPost2_ge32 har300)
      (packPost2_off_lt_w (by decide) le_rfl hAt_w)
      ((packPost2_fr_cl_heap h4 (by decide) (packPost2_ge_add har300 1)).trans hmD)) ?_
  intro w5 hw5' ⟨v5, f5⟩; have h5 := packPost2_fr_step h4 f5 (by decide)
  refine packPost2_spec_seq hw1 hw5'
    (packPost2_aLoadAddC hw dvTmp6 dvTmp1 2 (by decide) hw5'
      ((f5 dvTmp1 (by decide) (by decide)).trans v4) (packPost2_ge32 har300)
      (packPost2_off_lt_w (by decide) le_rfl hAt_w)
      ((packPost2_fr_cl_heap h5 (by decide) (packPost2_ge_add har300 2)).trans hmB)) ?_
  intro w6 hw6' ⟨v6, f6⟩; have h6 := packPost2_fr_step h5 f6 (by decide)
  have h6_3 : ∀ s, 32 ≤ s → s ∉ ([dvTmp1, dvTmp5, dvTmp6] : List ℕ) → w6 s = w3 s :=
    fun s hs hn => (f6 s hs (packPost2_ne_of_notMem (by decide) hn)).trans
      ((f5 s hs (packPost2_ne_of_notMem (by decide) hn)).trans
        (f4 s hs (packPost2_ne_of_notMem (by decide) hn)))
  have ht3_6 : w6 dvTmp3 = hv :=
    (h6_3 dvTmp3 (by decide) (by decide)).trans ((f3 dvTmp3 (by decide) (by decide)).trans v2)
  refine packPost2_spec_seq hw1 hw6'
    (packPost2HSetEntry_spec hw dvOpCkt (packPost2DpLog m) dvTmp1 dvTmp4 dvTmp3
      (by decide) (by decide) (by decide) (by decide) (by decide) hw6'
      ((h6 dvOpCkt (by decide) (by decide)).trans hrG)
      ((h6_3 dvTmp4 (by decide) (by decide)).trans v3) ht3_6 hdl_w
      (lt_of_eq_of_lt hge_sh (packPost2_lt_of_add_lt hg_w))) ?_
  intro w7 hw7' ⟨v7, f7⟩; rw [hge_sh] at v7
  have h7 := packPost2_fr_step h6 f7 (by decide)
  refine packPost2_spec_seq hw1 hw7'
    (packPost2_aLoadAddC hw dvTmp4 dvTmp1 1 (by decide) hw7' v7 (packPost2_ge32 hge300)
      (packPost2_off_lt_w (by decide) le_rfl hg_w)
      ((packPost2_fr_cl_heap h7 (by decide) (packPost2_ge_add hge300 1)).trans hmI)) ?_
  intro w8 hw8' ⟨v8, f8⟩; have h8 := packPost2_fr_step h7 f8 (by decide)
  refine packPost2_spec_seq hw1 hw8'
    (packPost2_sAddVV hw dvOpNArgs dvI dvTmp6 (by decide) (by decide) (by decide) hw8'
      ((h8 dvOpNArgs (by decide) (by decide)).trans hrW)
      ((h8 dvI (by decide) (by decide)).trans hrI) (lt_trans hwe_ap hap0_w)
      ((f8 dvTmp6 (by decide) (by decide)).trans
        ((f7 dvTmp6 (by decide) (by decide)).trans v6))) ?_
  intro w9 hw9' ⟨sw, f9⟩
  have h9r : ∀ s, 32 ≤ s ∧ s < 300 → w9 s = w8 s := fun _ hs => packPost2_fr_reg f9 hwe300 hs
  refine packPost2_spec_seq hw1 hw9'
    (packPost2_aShlAdd hw dvTmp1 dvI 2 dvNewArgs (by decide) (by decide) hw9'
      ((h9r dvI (by decide)).trans ((h8 dvI (by decide) (by decide)).trans hrI))
      ((h9r dvNewArgs (by decide)).trans ((h8 dvNewArgs (by decide) (by decide)).trans hrAtl))
      (lt_of_lt_of_le (by decide) hw) (lt_of_eq_of_lt hap_sh hap0_w)) ?_
  intro w10 hw10' ⟨v10, f10⟩; rw [hap_sh] at v10
  have h10_6 : ∀ s, 32 ≤ s ∧ s < 300 → s ≠ dvTmp1 → s ≠ dvTmp4 → w10 s = w6 s :=
    fun s hs hn1 hn4 => (f10 s hs.1 hn1).trans ((h9r s hs).trans
      ((f8 s hs.1 hn4).trans (f7 s hs.1 hn1)))
  have ht2_10 : w10 dvTmp2 = posIdx :=
    (h10_6 dvTmp2 (by decide) (by decide) (by decide)).trans
      ((h6_3 dvTmp2 (by decide) (by decide)).trans ((f3 dvTmp2 (by decide) (by decide)).trans
        ((f2 dvTmp2 (by decide) (by decide)).trans v1)))
  have ht3_10 : w10 dvTmp3 = hv :=
    (h10_6 dvTmp3 (by decide) (by decide) (by decide)).trans ht3_6
  have ht5_10 : w10 dvTmp5 = dstPos :=
    (h10_6 dvTmp5 (by decide) (by decide) (by decide)).trans
      ((f6 dvTmp5 (by decide) (by decide)).trans v5)
  refine packPost2_spec_seq hw1 hw10'
    (packPost2HStore3Off_spec hw dvTmp1 0 dvTmp2 dvTmp3 dvTmp5 (by decide) (by decide)
      (by decide) (by decide) hw10' v10 ht2_10 ht3_10 ht5_10 hap300
      (by rw [Nat.add_zero]; exact hap2_w)) ?_
  intro w11 hw11' ⟨a0, a1, a2, f11⟩
  simp only [Nat.add_zero] at a0 a1 a2 f11
  refine packPost2_spec_mono le_rfl
    (packPost2_sAddCV hw dvTmp1 3 dvTmp4 (by decide) (by decide) hw11'
      ((packPost2_fr_rg_reg f11 hap300 (by decide)).trans v10) hap3_w
      ((packPost2_fr_rg_reg f11 hap300 (by decide)).trans
        ((f10 dvTmp4 (by decide) (by decide)).trans ((h9r dvTmp4 (by decide)).trans v8)))) ?_
  intro w12 ⟨a3, f12⟩
  have h12_ap : ∀ r, r < 3 → w12 (ap + r) = w11 (ap + r) := fun r hr =>
    f12 _ (packPost2_ge32 (packPost2_ge_add hap300 r))
      (Nat.ne_of_lt (Nat.add_lt_add_left hr ap))
  have hwe12 : w12 (wP + e) = bw :=
    (f12 _ (packPost2_ge32 hwe300)
      (Nat.ne_of_lt (lt_of_lt_of_le hwe_ap (Nat.le_add_right _ 3)))).trans
      ((f11 _ (packPost2_ge32 hwe300) (Or.inl hwe_ap)).trans
        ((packPost2_fr_heap f10 (by decide) hwe300).trans sw))
  exact ⟨hwe12, (h12_ap 0 (by decide)).trans a0, (h12_ap 1 (by decide)).trans a1,
    (h12_ap 2 (by decide)).trans a2, a3,
    fun x hx hn hnw hrg =>
      (f12 x hx (packPost2_ne_of_rg (Nat.le_add_right _ 3)
        (Nat.add_lt_add_left (by decide) ap) hrg)).trans
        ((f11 x hx (packPost2_rg_sub le_rfl (Nat.add_le_add_left (by decide) ap) hrg)).trans
          ((f10 x hx (packPost2_ne_of_notMem (by decide) hn)).trans
            ((f9 x hx hnw).trans (h8 x hx hn))))⟩

private lemma pp2_st9_fillArcs_spec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ} (eX : Fin nX ≃ G.X)
    (hφ : P.PhiGood) (hc : P.RoleCounts) (ℓ : Bool)
    (b' : (canonPackedGraph P hφ hc ℓ).Arc → ℕ)
    {aTbl gP wP atlP : ℕ}
    (hAt300 : 300 ≤ aTbl)
    (hAtW : aTbl + 3 * (nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackDPrime P.m) ≤ wP)
    (hg300 : 300 ≤ gP) (hgW : gP + 6 * (nX * lanePackJ (2 ^ P.m) * lanePackDPrime P.m) ≤ wP)
    (hwAtl : wP + nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackDPrime P.m ≤ atlP)
    (hatl_w : atlP + 4 * (nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackDPrime P.m) < 2 ^ w)
    (hDp_w : lanePackDPrime P.m < 2 ^ w) (hL'_w : P.L' < w) (hdl_w : packPost2DpLog P.m < w)
    {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hG : PackGraphTblMem wm gP (canonPackCfg P eX hφ hc ℓ))
    (hAT : let cf' := canonPackCfg P eX hφ hc ℓ
      let cA8 := packPackedArcEquiv P eX hφ hc ℓ
      ∀ e, wm (aTbl + 3 * e.val + 1) = ((canonPosEquiv cf').symm (cf'.G.arcDst (cA8 e))).val ∧
        wm (aTbl + 3 * e.val + 2) = b' (cA8 e))
    (hrL : wm dvOpPtr = P.L')
    (hrA8 : wm dvOpX = nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackDPrime P.m)
    (hrAt : wm dvNewOpPtr = aTbl) (hrG : wm dvOpCkt = gP)
    (hrW : wm dvOpNArgs = wP) (hrAtl : wm dvNewArgs = atlP) :
    let cf' := canonPackCfg P eX hφ hc ℓ
    let cA8 := packPackedArcEquiv P eX hφ hc ℓ
    let numA8 := nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackDPrime P.m
    packPost2Spec w R A u Dc (packSt9HFillArcs P.m) (pp2_st9ArcsCost numA8 w) wm
      (fun w' =>
        (∀ e : Fin numA8,
          w' (wP + e.val) = b' (cA8 e) ∧
          w' (atlP + 4 * e.val) = ((canonPosEquiv cf').symm (cf'.G.arcSrc (cA8 e))).val ∧
          w' (atlP + 4 * e.val + 1) = (cA8 e).1.2.val ∧
          w' (atlP + 4 * e.val + 2) = ((canonPosEquiv cf').symm (cf'.G.arcDst (cA8 e))).val ∧
          w' (atlP + 4 * e.val + 3) = (cf'.G.inSlot (cA8 e).1).val) ∧
        ∀ x, 32 ≤ x → x ∉ pp2_st9FillClobs →
          (x < wP ∨ wP + numA8 ≤ x) → (x < atlP ∨ atlP + 4 * numA8 ≤ x) → w' x = wm x) := by
  intro cf' cA8 numA8
  have hw300 : 300 ≤ wP := le_trans hg300 (packPost2_le_of_add_le hgW)
  have hatl300 : 300 ≤ atlP := le_trans hw300 (packPost2_le_of_add_le hwAtl)
  have hwP_w : wP < 2 ^ w :=
    lt_of_le_of_lt (packPost2_le_of_add_le hwAtl) (packPost2_lt_of_add_lt hatl_w)
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun n wn =>
    (∀ e : Fin numA8, e.val < n →
      wn (wP + e.val) = b' (cA8 e) ∧
      wn (atlP + 4 * e.val) = ((canonPosEquiv cf').symm (cf'.G.arcSrc (cA8 e))).val ∧
      wn (atlP + 4 * e.val + 1) = (cA8 e).1.2.val ∧
      wn (atlP + 4 * e.val + 2) = ((canonPosEquiv cf').symm (cf'.G.arcDst (cA8 e))).val ∧
      wn (atlP + 4 * e.val + 3) = (cf'.G.inSlot (cA8 e).1).val) ∧
    ∀ x, 32 ≤ x → x ∉ pp2_st9FillClobs →
      (x < wP ∨ wP + numA8 ≤ x) → (x < atlP ∨ atlP + 4 * numA8 ≤ x) → wn x = wm x
  refine packPost2_spec_mono le_rfl
    (packPost2_spec_for0_v hw dvI dvIBnd dvOpX (by decide) (by decide) (by decide)
      (by decide) (by decide) (stepC := 100 * w + 2700) hwm hrA8 Inv ?_ ?_ ?_) ?_
  · intro n a b hf ⟨hok, hfr⟩
    refine ⟨fun e he => ?_, fun x hx hn h1 h2 =>
      (hf x hx (packPost2_ne_of_notMem (by decide) hn)
        (packPost2_ne_of_notMem (by decide) hn)).trans (hfr x hx hn h1 h2)⟩
    obtain ⟨q0, q1, q2, q3, q4⟩ := hok e he
    have hh : ∀ x, 300 ≤ x → b x = a x := fun _ hx =>
      packPost2_fr2_heap hf (by decide) (by decide) hx
    have ha := packPost2_ge_add hatl300 (4 * e.val)
    exact ⟨(hh _ (packPost2_ge_add hw300 _)).trans q0, (hh _ ha).trans q1,
      (hh _ (packPost2_ge_add ha 1)).trans q2, (hh _ (packPost2_ge_add ha 2)).trans q3,
      (hh _ (packPost2_ge_add ha 3)).trans q4⟩
  · exact ⟨fun _ he => absurd he (Nat.not_lt_zero _), fun _ _ _ _ _ => rfl⟩
  · intro i hi wi hwi hxi hbi ⟨iok, ifr⟩
    let ef : Fin numA8 := ⟨i, hi⟩
    have hlt_w : ∀ x, 300 ≤ x → x < wP → wi x = wm x := fun x hx hlt =>
      ifr x (packPost2_ge32 hx) (packPost2_notMem_300 (by decide) hx) (Or.inl hlt)
        (Or.inl (lt_of_lt_of_le hlt (packPost2_le_of_add_le hwAtl)))
    have hir : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ pp2_st9FillClobs → wi s = wm s := fun s hs hn =>
      ifr s hs.1 hn (Or.inl (packPost2_lt300 hs.2 hw300))
        (Or.inl (packPost2_lt300 hs.2 hatl300))
    obtain ⟨hsrc, hhv, hix⟩ := pp2_st9_arc_coords P eX hφ hc ℓ ef
    let ix := cf'.eX.symm (cA8 ef).1.1; let hf := (cA8 ef).1.2
    have hgi : wm (gP + 6 * (ix.val * lanePackDPrime P.m + hf.val) + 1) =
        (cf'.G.inSlot (cA8 ef).1).val :=
      (hG ix hf).2.1.trans (congrArg (fun x => (cf'.G.inSlot (x, hf)).val)
        (cf'.eX.apply_symm_apply (cA8 ef).1.1))
    have hge_le : gP + 6 * (ix.val * lanePackDPrime P.m + hf.val) + 6 ≤ wP :=
      packPost2_stride_le (packPost2_mul_add_lt ix.isLt hf.isLt) hgW
    have hge_eq : ix.val * lanePackDPrime P.m + hf.val =
        (i / lanePackDPrime P.m) / 2 ^ P.L' * lanePackDPrime P.m + i % lanePackDPrime P.m :=
      congrArg₂ (fun a b => a * lanePackDPrime P.m + b) hix hhv
    have hge2_w : gP + 6 * ((i / lanePackDPrime P.m) / 2 ^ P.L' * lanePackDPrime P.m +
        i % lanePackDPrime P.m) + 2 < 2 ^ w := by
      rw [← hge_eq]; exact packPost2_off_lt_w (by decide) hge_le hwP_w
    have hmI : wi (gP + 6 * ((i / lanePackDPrime P.m) / 2 ^ P.L' * lanePackDPrime P.m +
        i % lanePackDPrime P.m) + 1) = (cf'.G.inSlot (cA8 ef).1).val := by
      rw [← hge_eq]
      exact (hlt_w _ (packPost2_ge_add (packPost2_ge_add hg300 _) 1)
        (packPost2_off_lt (by decide) hge_le)).trans hgi
    obtain ⟨hA1, hA2⟩ := hAT ef
    have har_le : aTbl + 3 * i + 3 ≤ wP := packPost2_stride_le hi hAtW
    have har300 : 300 ≤ aTbl + 3 * i := packPost2_ge_add hAt300 _
    refine packPost2_spec_mono le_rfl
      (pp2_st9_arcStep_raw hw P.m P.L' hAt300 hg300 hw300 hatl300
        (lt_of_le_of_lt har_le hwP_w) hge2_w (packPost2_off_lt hi hwAtl)
        (lt_of_le_of_lt (packPost2_stride_le hi le_rfl) hatl_w)
        hDp_w hL'_w hdl_w hwi hxi
        ((hir dvOpPtr (by decide) (by decide)).trans hrL)
        ((hir dvNewOpPtr (by decide) (by decide)).trans hrAt)
        ((hir dvOpCkt (by decide) (by decide)).trans hrG)
        ((hir dvOpNArgs (by decide) (by decide)).trans hrW)
        ((hir dvNewArgs (by decide) (by decide)).trans hrAtl)
        ((hlt_w _ (packPost2_ge_add har300 1) (packPost2_off_lt (by decide) har_le)).trans hA1)
        ((hlt_w _ (packPost2_ge_add har300 2) (packPost2_off_lt (by decide) har_le)).trans hA2)
        hmI) ?_
    rintro wi' ⟨q0, q1, q2, q3, q4, fi'⟩
    have hreg : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ pp2_st9ArcStepClobs → wi' s = wi s := fun s hs hn =>
      fi' s hs.1 hn (Nat.ne_of_lt (packPost2_lt300 hs.2 (packPost2_ge_add hw300 i)))
        (Or.inl (packPost2_lt300 hs.2 (packPost2_ge_add hatl300 _)))
    refine ⟨(hreg dvI (by decide) (by decide)).trans hxi,
      (hreg dvIBnd (by decide) (by decide)).trans hbi,
      fun e he => ?_, fun x hx hn h1 h2 => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp he with hlt | heq
      · obtain ⟨p0, p1, p2, p3, p4⟩ := iok e hlt
        have hwe_300 : 300 ≤ wP + e.val := packPost2_ge_add hw300 _
        have hfw : wi' (wP + e.val) = wi (wP + e.val) :=
          fi' _ (packPost2_ge32 hwe_300) (packPost2_notMem_300 (by decide) hwe_300)
            (Nat.ne_of_lt (Nat.add_lt_add_left hlt wP))
            (Or.inl (lt_of_lt_of_le (packPost2_off_lt e.isLt hwAtl) (Nat.le_add_right _ _)))
        have hfa : ∀ r, r < 4 → wi' (atlP + 4 * e.val + r) = wi (atlP + 4 * e.val + r) :=
          fun r hr =>
            have h3 := packPost2_ge_add (packPost2_ge_add hatl300 _) r
            have hgt : wP + i < atlP + 4 * e.val + r :=
              lt_of_lt_of_le (packPost2_off_lt hi hwAtl)
                (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
            fi' _ (packPost2_ge32 h3) (packPost2_notMem_300 (by decide) h3) (Nat.ne_of_gt hgt)
              (packPost2_stride_disj (Nat.ne_of_lt hlt)
                (Nat.le_add_right _ _) (Nat.add_lt_add_left hr _))
        exact ⟨hfw.trans p0, (hfa 0 (by decide)).trans p1, (hfa 1 (by decide)).trans p2,
          (hfa 2 (by decide)).trans p3, (hfa 3 (by decide)).trans p4⟩
      · have hee : e = ef := Fin.ext heq; rw [hee]
        exact ⟨q0, q1.trans hsrc.symm, q2.trans hhv.symm, q3, q4⟩
    · exact (fi' x hx (packPost2_notMem_sub (by decide) hn)
        (packPost2_ne_of_rg (Nat.le_add_right _ i) (Nat.add_lt_add_left hi wP) h1)
        (packPost2_rg_stride hi h2)).trans (ifr x hx hn h1 h2)
  · intro w' ⟨hok, hfr⟩; exact ⟨fun e => hok e e.isLt, hfr⟩

private def pp2_st9TypeTag {G : LaneBaseGraph} (P : LanePackSetup G) (ℓ : Bool) (p : Fin 4)
    (a : P.PackBaseArc ℓ) : Prop :=
  ∃ (k : P.Key) (j : Fin (lPar P.m (packPost2CanonSurv ℓ p))),
    a = Sum.inl (k, ⟨⟨packPost2CanonSurv ℓ p, packPost2_canonSurv_mem ℓ p⟩, j⟩)

private lemma pp2_st9_graphAll {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (hφ : P.PhiGood) (hc : P.RoleCounts) (ℓ : Bool) {gP : ℕ}
    (hg300 : 300 ≤ gP) {w3 w4 w5 w6 w7 : ℕ → ℕ}
    (ok0 : ∀ k j, pp2_graphArcOK w3 gP P eX hc ℓ
      (Sum.inl (k, ⟨⟨packPost2CanonSurv ℓ 0, packPost2_canonSurv_mem ℓ 0⟩, j⟩)))
    (ok1 : ∀ k j, pp2_graphArcOK w4 gP P eX hc ℓ
      (Sum.inl (k, ⟨⟨packPost2CanonSurv ℓ 1, packPost2_canonSurv_mem ℓ 1⟩, j⟩)))
    (ok2 : ∀ k j, pp2_graphArcOK w5 gP P eX hc ℓ
      (Sum.inl (k, ⟨⟨packPost2CanonSurv ℓ 2, packPost2_canonSurv_mem ℓ 2⟩, j⟩)))
    (ok3 : ∀ k j, pp2_graphArcOK w6 gP P eX hc ℓ
      (Sum.inl (k, ⟨⟨packPost2CanonSurv ℓ 3, packPost2_canonSurv_mem ℓ 3⟩, j⟩)))
    (okP : ∀ z, pp2_graphArcOK w7 gP P eX hc ℓ (Sum.inr z))
    (f4 : ∀ x, 32 ≤ x → x ∉ pp2_st9FillClobs →
      pp2_graphSafe gP P eX hc ℓ (pp2_st9TypeTag P ℓ 1) x → w4 x = w3 x)
    (f5 : ∀ x, 32 ≤ x → x ∉ pp2_st9FillClobs →
      pp2_graphSafe gP P eX hc ℓ (pp2_st9TypeTag P ℓ 2) x → w5 x = w4 x)
    (f6 : ∀ x, 32 ≤ x → x ∉ pp2_st9FillClobs →
      pp2_graphSafe gP P eX hc ℓ (pp2_st9TypeTag P ℓ 3) x → w6 x = w5 x)
    (f7 : ∀ x, 32 ≤ x → x ∉ pp2_st9FillClobs →
      pp2_graphSafe gP P eX hc ℓ (fun a => ∃ z, a = Sum.inr z) x → w7 x = w6 x) :
    PackGraphTblMem w7 gP (canonPackCfg P eX hφ hc ℓ) := by
  have hT : ∀ {wa wb : ℕ → ℕ} (p1 p2 : Fin 4), p1 ≠ p2 →
      (∀ x, 32 ≤ x → x ∉ pp2_st9FillClobs →
        pp2_graphSafe gP P eX hc ℓ (pp2_st9TypeTag P ℓ p2) x → wb x = wa x) →
      ∀ k j, pp2_graphArcOK wa gP P eX hc ℓ
        (Sum.inl (k, ⟨⟨packPost2CanonSurv ℓ p1, packPost2_canonSurv_mem ℓ p1⟩, j⟩)) →
      pp2_graphArcOK wb gP P eX hc ℓ
        (Sum.inl (k, ⟨⟨packPost2CanonSurv ℓ p1, packPost2_canonSurv_mem ℓ p1⟩, j⟩)) := by
    intro wa wb p1 p2 hne hf k j hok
    refine pp2_graphArcOK_frame_safe (pp2_st9TypeTag P ℓ p2) hg300 ?_ hok
      (fun _ hx hs => packPost2_fr_cl_rg_heap hf (by decide) hx hs)
    rintro ⟨_, _, he⟩
    have ht := congrArg Subtype.val (Sigma.mk.inj (Prod.mk.inj (Sum.inl.inj he)).2).1
    exact hne (pp2_canonSurv_inj ℓ ht)
  have hP : ∀ (p : Fin 4) k j,
      pp2_graphArcOK w6 gP P eX hc ℓ
        (Sum.inl (k, ⟨⟨packPost2CanonSurv ℓ p, packPost2_canonSurv_mem ℓ p⟩, j⟩)) →
      pp2_graphArcOK w7 gP P eX hc ℓ
        (Sum.inl (k, ⟨⟨packPost2CanonSurv ℓ p, packPost2_canonSurv_mem ℓ p⟩, j⟩)) :=
    fun _ _ _ hok =>
      pp2_graphArcOK_frame_safe (fun a => ∃ z, a = Sum.inr z) hg300
        (by rintro ⟨_, he⟩; exact Sum.inl_ne_inr he) hok
        (fun _ hx hs => packPost2_fr_cl_rg_heap f7 (by decide) hx hs)
  have hok_p : ∀ (p : Fin 4) k j, pp2_graphArcOK w7 gP P eX hc ℓ
      (Sum.inl (k, ⟨⟨packPost2CanonSurv ℓ p, packPost2_canonSurv_mem ℓ p⟩, j⟩)) := by
    intro p k j
    fin_cases p
    · exact hP 0 k j (hT 0 3 (by decide) f6 k j
        (hT 0 2 (by decide) f5 k j (hT 0 1 (by decide) f4 k j (ok0 k j))))
    · exact hP 1 k j (hT 1 3 (by decide) f6 k j (hT 1 2 (by decide) f5 k j (ok1 k j)))
    · exact hP 2 k j (hT 2 3 (by decide) f6 k j (ok2 k j))
    · exact hP 3 k j (ok3 k j)
  refine pp2_graphTbl_of_all P eX hφ hc ℓ fun a => ?_
  rcases a with ⟨k, ⟨t, ht⟩, j⟩ | z
  · let p := packPost2CanonSurvIdx ℓ t
    have hpt : packPost2CanonSurv ℓ p = t := packPost2_canonSurv_idx ℓ t ht
    have aux : ∀ (t' : Fin 8) (ht' : t' ∈ survSet ℓ) (heq : packPost2CanonSurv ℓ p = t')
        (j' : Fin (lPar P.m t')),
        pp2_graphArcOK w7 gP P eX hc ℓ (Sum.inl (k, ⟨⟨t', ht'⟩, j'⟩)) := by
      intro t' ht' heq j'; subst heq; exact hok_p p k j'
    exact aux t ht hpt j
  · exact okP z

private lemma pp2_st9_body_spec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (cf : CanonCfg) (m L'' : ℕ) (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'')
    (b : cf.G.Arc → ℕ) (ℓ : Bool)
    (b' : (canonPackedGraph (canonPackSetup cf.G hd hL cf.eX)
      (canonPackSetup_phiGood cf.G hd hL cf.eX)
      (canonPackSetup cf.G hd hL cf.eX).roleCounts ℓ).Arc → ℕ)
    {hpLo hp0 colP phiP oldFg aTbl : ℕ}
    (hnX : 0 < cf.nX) (h300 : 300 ≤ hpLo) (hLo0 : hpLo ≤ hp0)
    (hCpLo : hpLo ≤ colP) (hCpHi : colP + cf.nX ≤ hp0)
    (hPpLo : hpLo ≤ phiP) (hPpHi : phiP + cf.nX ≤ hp0)
    (hFgLo : hpLo ≤ oldFg) (hFg3 : oldFg + 3 < hp0) (hAtLo : hpLo ≤ aTbl)
    (hAtHi : aTbl + 3 * (cf.nX * lanePackJ (2 ^ m) * 2 ^ L'' * lanePackDPrime m) ≤ hp0)
    (hEnd : hp0 + packSt9HeapSz m cf.nX L'' < 2 ^ w) (hDp_w : lanePackDPrime m < 2 ^ w)
    {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hS : SymGraphGeomMem wm cf b hpLo hp0) (hPC : PackColorMem wm colP phiP cf hd hL)
    (hAT :
      let P := canonPackSetup cf.G hd hL cf.eX
      let hφ := canonPackSetup_phiGood cf.G hd hL cf.eX
      let hc := P.roleCounts
      let cf' := canonPackCfg P cf.eX hφ hc ℓ
      let cA8 := packPackedArcEquiv P cf.eX hφ hc ℓ
      ∀ e, wm (aTbl + 3 * e.val + 1) = ((canonPosEquiv cf').symm (cf'.G.arcDst (cA8 e))).val ∧
        wm (aTbl + 3 * e.val + 2) = b' (cA8 e))
    (hmAt : wm (oldFg + 3) = aTbl)
    (hrC : wm dvColArrPtr = colP) (hrP : wm dvPhiArrPtr = phiP)
    (hrFg : wm dvCurFg = oldFg) (hrHp : wm dvHeap = hp0) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let hφ := canonPackSetup_phiGood cf.G hd hL cf.eX
    let hc := P.roleCounts
    let cf' := canonPackCfg P cf.eX hφ hc ℓ
    let cV6 := packNewPosEquiv P cf.eX
    let cA8 := packPackedArcEquiv P cf.eX hφ hc ℓ
    let numA8 := cf.nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackDPrime P.m
    let bodyC := 80000 * (cf.nX * lanePackJ (2 ^ m) * 2 ^ L'' *
      lanePackDPrime m * lanePackDPrime m) * (w + 1) + 1880
    packPost2Spec w R A u Dc (packSt9HBody m ℓ) bodyC wm
      (fun wm' =>
        hp0 ≤ wm' dvHeap ∧ wm' dvHeap ≤ hp0 + packSt9HeapSz m cf.nX L'' ∧
        hp0 ≤ wm' dvCurGraph ∧ SymGraphGeomMem wm' cf' b' hpLo (wm' dvHeap) ∧
        300 ≤ wm' dvWorkA ∧ wm' dvWorkA + cf'.G.numPos ≤ wm' dvHeap ∧
        300 ≤ wm' dvWorkB ∧ wm' dvWorkB + 4 * numA8 ≤ wm' dvHeap ∧
        (∀ k : Fin (cf'.nX * 2 ^ cf'.G.L),
          wm' (wm' dvWorkA + k.val) =
            (cV6.symm ((Equiv.refl cf'.G.Pos).symm (canonPosEquiv cf' k))).val) ∧
        (∀ e : Fin numA8, let f := (Equiv.refl cf'.G.Arc) (cA8 e)
          wm' (wm' dvWorkB + 4 * e.val) = ((canonPosEquiv cf').symm (cf'.G.arcSrc f)).val ∧
          wm' (wm' dvWorkB + 4 * e.val + 1) = f.1.2.val ∧
          wm' (wm' dvWorkB + 4 * e.val + 2) = ((canonPosEquiv cf').symm (cf'.G.arcDst f)).val ∧
          wm' (wm' dvWorkB + 4 * e.val + 3) = (cf'.G.inSlot f.1).val) ∧
        ∀ x, 32 ≤ x → x ∉ packSt9Clobs → (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro P hφ hc cf' cV6 cA8 numA8 bodyC
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  let d := 2 ^ m; let J := lanePackJ d; let Q := lanePackQ d; let dp := lanePackDPrime m
  let nX' := cf.nX * J; let nV := nX' * 2 ^ L''; let nA8 := nV * dp
  let rankP := hp0 + 9 * (cf.nX * (d * Q))
  let gP := hp0 + packPost2BaseSz m cf.nX
  let wP := gP + 6 * (nX' * dp); let ovP := wP + nA8; let atlP := ovP + nV
  let hpEnd := atlP + 4 * nA8
  obtain ⟨hhp_le, hBase_w⟩ := pp2_st9_sizes hnX hEnd
  have hhpEnd_w : hpEnd < 2 ^ w := lt_of_le_of_lt hhp_le hEnd
  have hatl_w : atlP < 2 ^ w := packPost2_lt_of_add_lt hhpEnd_w
  have hov_w : ovP < 2 ^ w := packPost2_lt_of_add_lt hatl_w
  have hwP_w : wP < 2 ^ w := packPost2_lt_of_add_lt hov_w
  have hhp_w : hp0 < 2 ^ w := packPost2_lt_of_add_lt hEnd
  obtain ⟨_, hbits_w, hL'_w, hdl_w⟩ := packPost2_geom_shift_bounds hd hL hnX hS hhp_w hDp_w
  have hjl_w : packPost2JLog m < w := (packPost2_bits_lt_w hbits_w).2.2.2
  have hhp300 : 300 ≤ hp0 := le_trans h300 hLo0
  have hRk300 : 300 ≤ rankP := packPost2_ge_add hhp300 _
  have hg300 : 300 ≤ gP := packPost2_ge_add hhp300 _
  have hw300 : 300 ≤ wP := packPost2_ge_add hg300 _
  have hov300 : 300 ≤ ovP := packPost2_ge_add hw300 _
  have hatl300 : 300 ≤ atlP := packPost2_ge_add hov300 _
  have hAt300 : 300 ≤ aTbl := le_trans h300 hAtLo
  have hRpRk : hp0 + 9 * (cf.nX * (cf.G.d * Q)) ≤ rankP :=
    le_of_eq (congrArg (fun x => hp0 + 9 * (cf.nX * (x * Q))) hd)
  have hRkG : rankP + 3 * (cf.nX * (cf.G.d * J * Q)) ≤ gP := by
    rw [hd]; dsimp only [rankP, gP, packPost2BaseSz, d, J, Q]
    rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.le_add_right _ _) hp0
  have hRpG : hp0 + 9 * (cf.nX * (cf.G.d * Q)) ≤ gP :=
    le_trans hRpRk (packPost2_le_of_add_le hRkG)
  have hnk_eq : cf.nX * (cf.G.d * J * Q) = cf.nX * (d * J * Q) :=
    congrArg (fun x => cf.nX * (x * J * Q)) hd
  have hcost := pp2_st9_cost_le m cf.nX L'' w ℓ hnX
  refine packPost2_spec_seq_le hw1 hcost hwm
    (packPost2HBuildRoleRank_spec hw hd hL b ℓ hnX h300 hCpLo hCpHi hPpLo hPpHi hBase_w hDp_w
      hwm hS hPC hrC hrP hrHp) ?_
  intro w1 hw1' ⟨rRp1, rRk1, rNk1, rNX'1, rBe1, hRole1, hRank1, f1⟩
  have h1r : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ packPost2RoleRankClobs → w1 s = wm s :=
    fun _ hs hn => packPost2_fr_cl_reg f1 hhp300 hs hn
  refine packPost2_spec_seq hw1 hw1'
    (packSt9_setup_spec hw m L'' nX' (le_trans h300 hFgLo) (lt_trans hFg3 hhp_w)
      hL'_w hdl_w hatl_w hw1'
      ((h1r dvCurL (by decide) (by decide)).trans (hS.2.2.1.trans hL)) rNX'1
      ((h1r dvCurFg (by decide) (by decide)).trans hrFg)
      ((packPost2_fr_cl_rg_heap f1 (by decide) (packPost2_ge_add (le_trans h300 hFgLo) 3)
        (Or.inl hFg3)).trans hmAt) rBe1) ?_
  intro w2 hw2' ⟨rL2, rV2, rA82, rAt2, rG2, rW2, rOv2, rAtl2, f2⟩
  have hRole2 := packPost2RoleTblMem_frame hRole1 fun _ hx _ =>
    packPost2_fr_cl_heap f2 (by decide) (le_trans hhp300 hx)
  have hRank2 := packPost2RankTblMem_frame hRank1 fun _ hx _ =>
    packPost2_fr_cl_heap f2 (by decide) (le_trans hRk300 hx)
  have rRp2 : w2 dvChildV = hp0 := (f2 dvChildV (by decide) (by decide)).trans rRp1
  have rRk2 : w2 dvChildBase = rankP := (f2 dvChildBase (by decide) (by decide)).trans rRk1
  have rNk2 : w2 dvRunPref = cf.nX * (d * J * Q) :=
    (f2 dvRunPref (by decide) (by decide)).trans rNk1
  have rNX'2 : w2 dvHidSum = nX' := (f2 dvHidSum (by decide) (by decide)).trans rNX'1
  have hrunT : ∀ (p : Fin 4) (wa : ℕ → ℕ), (∀ x, wa x < 2 ^ w) →
      (∀ x, 32 ≤ x → x ∉ pp2_st9FillClobs → x < gP → wa x = w2 x) →
      packPost2Spec w R A u Dc (packSt9HFillGraphType m ℓ p)
        (pp2_st9TypeCost (cf.nX * (d * J * Q)) (lPar m (packPost2CanonSurv ℓ p)) w) wa
        (fun wb =>
          (∀ k j, pp2_graphArcOK wb gP P cf.eX hc ℓ
            (Sum.inl (k, ⟨⟨packPost2CanonSurv ℓ p, packPost2_canonSurv_mem ℓ p⟩, j⟩))) ∧
          ∀ x, 32 ≤ x → x ∉ pp2_st9FillClobs →
            pp2_graphSafe gP P cf.eX hc ℓ (pp2_st9TypeTag P ℓ p) x → wb x = wa x) := by
    intro p wa hwa hfa
    have hRa := packPost2RoleTblMem_frame hRole2 fun _ hx1 hx2 =>
      packPost2_fr_cl_rg_heap hfa (by decide) (le_trans hhp300 hx1) (lt_of_lt_of_le hx2 hRpG)
    have hKa := packPost2RankTblMem_frame hRank2 fun _ hx1 hx2 =>
      packPost2_fr_cl_rg_heap hfa (by decide) (le_trans hRk300 hx1) (lt_of_lt_of_le hx2 hRkG)
    have har : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ pp2_st9FillClobs → wa s = w2 s :=
      fun s hs hn => hfa s hs.1 hn (packPost2_lt300 hs.2 hg300)
    refine packPost2_spec_cost
      (le_of_eq (congrArg (fun x => pp2_st9TypeCost x _ w) hnk_eq)) ?_
    exact pp2_st9_fillGraphType_spec hw P cf.eX hc ℓ p hhp300 hRpG hRk300 hRkG hwP_w
      hDp_w hjl_w hdl_w hwa hRa hKa
      ((har dvRunPref (by decide) (by decide)).trans (rNk2.trans hnk_eq.symm))
      ((har dvChildV (by decide) (by decide)).trans rRp2)
      ((har dvChildBase (by decide) (by decide)).trans rRk2)
      ((har dvOpCkt (by decide) (by decide)).trans rG2)
  refine packPost2_spec_seq hw1 hw2' (hrunT 0 w2 hw2' fun _ _ _ _ => rfl) ?_
  intro w3 hw3' ⟨ok0, f3⟩
  have h3_2 : ∀ x, 32 ≤ x → x ∉ pp2_st9FillClobs → (x < gP ∨ wP ≤ x) → w3 x = w2 x :=
    fun x hx hn h => f3 x hx hn (pp2_graphSafe_out h)
  refine packPost2_spec_seq hw1 hw3' (hrunT 1 w3 hw3' fun x hx hn h => h3_2 x hx hn (Or.inl h)) ?_
  intro w4 hw4' ⟨ok1, f4⟩
  have h4_2 : ∀ x, 32 ≤ x → x ∉ pp2_st9FillClobs → (x < gP ∨ wP ≤ x) → w4 x = w2 x :=
    fun x hx hn h => (f4 x hx hn (pp2_graphSafe_out h)).trans (h3_2 x hx hn h)
  refine packPost2_spec_seq hw1 hw4' (hrunT 2 w4 hw4' fun x hx hn h => h4_2 x hx hn (Or.inl h)) ?_
  intro w5 hw5' ⟨ok2, f5⟩
  have h5_2 : ∀ x, 32 ≤ x → x ∉ pp2_st9FillClobs → (x < gP ∨ wP ≤ x) → w5 x = w2 x :=
    fun x hx hn h => (f5 x hx hn (pp2_graphSafe_out h)).trans (h4_2 x hx hn h)
  refine packPost2_spec_seq hw1 hw5' (hrunT 3 w5 hw5' fun x hx hn h => h5_2 x hx hn (Or.inl h)) ?_
  intro w6 hw6' ⟨ok3, f6⟩
  have h6_2 : ∀ x, 32 ≤ x → x ∉ pp2_st9FillClobs → (x < gP ∨ wP ≤ x) → w6 x = w2 x :=
    fun x hx hn h => (f6 x hx hn (pp2_graphSafe_out h)).trans (h5_2 x hx hn h)
  refine packPost2_spec_seq hw1 hw6'
    (pp2_st9_fillGraphPad_spec hw P cf.eX hc ℓ hg300 hwP_w hDp_w hdl_w hw6'
      ((packPost2_fr_cl_reg h6_2 hg300 (by decide) (by decide)).trans rNX'2)
      ((packPost2_fr_cl_reg h6_2 hg300 (by decide) (by decide)).trans rG2)) ?_
  intro w7 hw7' ⟨okP, f7⟩
  have h7_2 : ∀ x, 32 ≤ x → x ∉ pp2_st9FillClobs → (x < gP ∨ wP ≤ x) → w7 x = w2 x :=
    fun x hx hn h => (f7 x hx hn (pp2_graphSafe_out h)).trans (h6_2 x hx hn h)
  have h7r : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ pp2_st9FillClobs → w7 s = w2 s :=
    fun _ hs hn => packPost2_fr_cl_reg h7_2 hg300 hs hn
  have hG7 : PackGraphTblMem w7 gP cf' :=
    pp2_st9_graphAll P cf.eX hφ hc ℓ hg300 ok0 ok1 ok2 ok3 okP f4 f5 f6 f7
  have hAT7 : ∀ e : Fin numA8,
      w7 (aTbl + 3 * e.val + 1) = ((canonPosEquiv cf').symm (cf'.G.arcDst (cA8 e))).val ∧
      w7 (aTbl + 3 * e.val + 2) = b' (cA8 e) := fun e => by
    obtain ⟨a1, a2⟩ := hAT e
    have hle := packPost2_stride_le e.isLt hAtHi
    have hk : ∀ r, r < 3 → w7 (aTbl + 3 * e.val + r) = wm (aTbl + 3 * e.val + r) := fun r hr =>
      have h3 := packPost2_ge_add (packPost2_ge_add hAt300 _) r
      have hlt := packPost2_off_lt hr hle
      (packPost2_fr_cl_rg_heap h7_2 (by decide) h3
        (Or.inl (lt_of_lt_of_le hlt (Nat.le_add_right _ _)))).trans
        ((packPost2_fr_cl_heap f2 (by decide) h3).trans
          (packPost2_fr_cl_rg_heap f1 (by decide) h3 (Or.inl hlt)))
    exact ⟨(hk 1 (by decide)).trans a1, (hk 2 (by decide)).trans a2⟩
  have hAtW : aTbl + 3 * nA8 ≤ wP :=
    le_trans hAtHi (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  refine packPost2_spec_seq hw1 hw7'
    (pp2_st9_fillArcs_spec hw P cf.eX hφ hc ℓ b' hAt300 hAtW hg300 le_rfl
      (Nat.le_add_right _ _) hhpEnd_w hDp_w hL'_w hdl_w hw7' hG7 hAT7
      ((h7r dvOpPtr (by decide) (by decide)).trans rL2)
      ((h7r dvOpX (by decide) (by decide)).trans rA82)
      ((h7r dvNewOpPtr (by decide) (by decide)).trans rAt2)
      ((h7r dvOpCkt (by decide) (by decide)).trans rG2)
      ((h7r dvOpNArgs (by decide) (by decide)).trans rW2)
      ((h7r dvNewArgs (by decide) (by decide)).trans rAtl2)) ?_
  intro w8 hw8' ⟨hArcs8, f8⟩
  have h8r : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ pp2_st9FillClobs → w8 s = w2 s := fun s hs hn =>
    (f8 s hs.1 hn (Or.inl (packPost2_lt300 hs.2 hw300))
      (Or.inl (packPost2_lt300 hs.2 hatl300))).trans (h7r s hs hn)
  refine packPost2_spec_seq hw1 hw8'
    (packSt9_oldV_spec hw hov300 hatl_w hw8'
      ((h8r dvOpCnt (by decide) (by decide)).trans rV2)
      ((h8r dvOpArgs (by decide) (by decide)).trans rOv2)) ?_
  intro w9 hw9' ⟨hOv9, f9⟩
  have h9r : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ pp2_st9FillClobs → w9 s = w2 s := fun s hs hn =>
    (packPost2_fr_cl_reg f9 hov300 hs (packPost2_notMem_sub (by decide) hn)).trans (h8r s hs hn)
  refine packPost2_spec_mono le_rfl
    (packSt9_epi_spec hw m hDp_w hhpEnd_w hw9'
      ((h9r dvHidSum (by decide) (by decide)).trans rNX'2)
      ((h9r dvOpPtr (by decide) (by decide)).trans rL2)
      ((h9r dvOpCnt (by decide) (by decide)).trans rV2)
      ((h9r dvOpX (by decide) (by decide)).trans rA82)
      ((h9r dvOpCkt (by decide) (by decide)).trans rG2)
      ((h9r dvOpNArgs (by decide) (by decide)).trans rW2)
      ((h9r dvOpArgs (by decide) (by decide)).trans rOv2)
      ((h9r dvNewArgs (by decide) (by decide)).trans rAtl2)) ?_
  rintro w10 ⟨eNX, eD, eL, eNP, eG, eW, eWA, eWB, eHp, f10⟩
  have h10_9h : ∀ x, 300 ≤ x → w10 x = w9 x := fun _ hx =>
    packPost2_fr_cl_heap f10 (by decide) hx
  have h10_8 : ∀ x, 300 ≤ x → (x < ovP ∨ atlP ≤ x) → w10 x = w8 x := fun x hx hrg =>
    (h10_9h x hx).trans (packPost2_fr_cl_rg_heap f9 (by decide) hx hrg)
  have hG10 : PackGraphTblMem w10 gP cf' :=
    packGraphTblMem_frame hG7 fun x hx1 hx2 =>
      have h3 := le_trans hg300 hx1
      (h10_8 x h3 (Or.inl (lt_of_lt_of_le hx2 (Nat.le_add_right _ _)))).trans
        (f8 x (packPost2_ge32 h3) (packPost2_notMem_300 (by decide) h3) (Or.inl hx2)
          (Or.inl (lt_of_lt_of_le hx2 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))))
  have hhp0_g : hp0 ≤ gP := Nat.le_add_right _ _
  have hg_end : gP ≤ hpEnd :=
    le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _)
      (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
  have hW10 : ∀ (ix : Fin cf'.nX) (ig : Fin (2 ^ cf'.G.L)) (h : Fin cf'.G.d),
      w10 (wP + (ix.val * 2 ^ cf'.G.L + ig.val) * cf'.G.d + h.val) =
        b' ((cf'.eX ix, h), (finVecEquiv cf'.G.L).symm ig) := fun ix ig h => by
    let e : Fin numA8 := ⟨(ix.val * 2 ^ cf'.G.L + ig.val) * cf'.G.d + h.val,
      packPost2_mul_add_lt (packPost2_mul_add_lt ix.isLt ig.isLt) h.isLt⟩
    have hca : cA8 e = ((cf'.eX ix, h), (finVecEquiv cf'.G.L).symm ig) :=
      canonArcEquiv_apply cf' (packDPrime_pos P.m) ix ig h
    exact (congrArg w10 (Nat.add_assoc _ _ _)).trans
      ((h10_8 (wP + e.val) (packPost2_ge_add hw300 _)
        (Or.inl (Nat.add_lt_add_left e.isLt wP))).trans
        ((hArcs8 e).1.trans (congrArg b' hca)))
  have hGeom : SymGraphGeomMem w10 cf' b' hpLo hpEnd := by
    refine ⟨eNX, eD, eL, eNP, ?_, ?_, ?_, ?_, ?_⟩
    · rw [eG]; exact le_trans hLo0 hhp0_g
    · rw [eG, eW]; exact le_rfl
    · rw [eW]; exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    · dsimp only; rw [eG]; exact hG10
    · intro ix ig h; dsimp only; rw [eW]; exact hW10 ix ig h
  rw [eHp, eG, eWA, eWB]
  refine ⟨le_trans hhp0_g hg_end, hhp_le, hhp0_g, hGeom, hov300,
    by rw [canonCfg_numPos cf']; exact Nat.le_add_right _ _,
    hatl300, le_rfl, fun k => ?_, fun e => ?_, fun x hx hn hrg => ?_⟩
  · exact (h10_9h _ (packPost2_ge_add hov300 _)).trans
      ((hOv9 k).trans (canonPackSt9_oldV_val P cf.eX hφ hc ℓ k).symm)
  · obtain ⟨_, q1, q2, q3, q4⟩ := hArcs8 e
    have ha : ∀ r, w10 (atlP + 4 * e.val + r) = w8 (atlP + 4 * e.val + r) := fun r =>
      h10_8 _ (packPost2_ge_add (packPost2_ge_add hatl300 _) r)
        (Or.inr (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
    exact ⟨(ha 0).trans q1, (ha 1).trans q2, (ha 2).trans q3, (ha 3).trans q4⟩
  · have hhp0_wP : hp0 ≤ wP := le_trans hhp0_g (Nat.le_add_right _ _)
    have hhp0_ov : hp0 ≤ ovP := le_trans hhp0_wP (Nat.le_add_right _ _)
    have hhp0_atl : hp0 ≤ atlP := le_trans hhp0_ov (Nat.le_add_right _ _)
    have hov_end : ovP ≤ hpEnd := le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    have hwP_end : wP ≤ hpEnd := le_trans (Nat.le_add_right _ _) hov_end
    exact (f10 x hx (packPost2_notMem_sub (by decide) hn)).trans
      ((f9 x hx (packPost2_notMem_sub (by decide) hn)
        (packPost2_rg_sub hhp0_ov (Nat.le_add_right _ _) hrg)).trans
        ((f8 x hx (packPost2_notMem_sub (by decide) hn)
          (packPost2_rg_sub hhp0_wP hov_end hrg)
          (packPost2_rg_sub hhp0_atl le_rfl hrg)).trans
          ((h7_2 x hx (packPost2_notMem_sub (by decide) hn)
            (packPost2_rg_sub hhp0_g hwP_end hrg)).trans
            ((f2 x hx (packPost2_notMem_sub (by decide) hn)).trans
              (f1 x hx (packPost2_notMem_sub (by decide) hn)
                (packPost2_rg_sub le_rfl hg_end hrg))))))

/-- Correctness, heap, fuel, and frame specification of `hBuildPackSt9Params`. -/
lemma evalMemStmt_hBuildPackSt9Params {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (cf : CanonCfg) (m L'' : ℕ) (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'')
    (b : cf.G.Arc → ℕ) {C₀ : ℝ} {Csym : ℕ} {lib₆ : List TermCircuit}
    (Rs : (a : Fin 2 → ℕ) → SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib₆ [])
    (ι : CanonPackIdx (canonPackSetup cf.G hd hL cf.eX)
      (fun a => (Rs a).toOuterWireRealization) (packDummy b)) (ℓ : Bool)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (hpLo hp0 colP phiP oldFg : ℕ)
    (h300 : 300 ≤ hpLo) (hLo0 : hpLo ≤ hp0)
    (hCpLo : hpLo ≤ colP) (hCpHi : colP + cf.nX ≤ hp0)
    (hPpLo : hpLo ≤ phiP) (hPpHi : phiP + cf.nX ≤ hp0)
    (hEnd : hp0 + packSt9HeapSz m cf.nX L'' < 2 ^ w) (hDp_w : lanePackDPrime m < 2 ^ w)
    (hS : SymGraphGeomMem wm cf b hpLo hp0) (hPC : PackColorMem wm colP phiP cf hd hL)
    (hFG :
      let P := canonPackSetup cf.G hd hL cf.eX
      let hφ := canonPackSetup_phiGood cf.G hd hL cf.eX
      let hc := P.roleCounts
      FGMem wm oldFg (canonPackS8 P hφ hc Rs (packDummy b) ι ℓ)
        (packNewPosEquiv P cf.eX) (packPackedArcEquiv P cf.eX hφ hc ℓ) hpLo hp0)
    (hCol : wm dvColArrPtr = colP) (hPhi : wm dvPhiArrPtr = phiP)
    (hLayout : wm dvLayoutL = if ℓ then 1 else 0)
    (hFg : wm dvCurFg = oldFg) (hHp : wm dvHeap = hp0)
    {rem : ℕ} (hrem : packSt9Cost m cf.nX L'' w ≤ rem) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let hφ := canonPackSetup_phiGood cf.G hd hL cf.eX
    let hc := P.roleCounts
    let S := packDummy b
    let Rz := fun a => (Rs a).toOuterWireRealization
    let cf' := canonPackCfg P cf.eX hφ hc ℓ
    let b' : cf'.G.Arc → ℕ := fun f => canonPackWidth P Rz hφ hc S ι ℓ f
    let cV6 := packNewPosEquiv P cf.eX
    let cA8 := packPackedArcEquiv P cf.eX hφ hc ℓ
    let numA8 := cf.nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackDPrime P.m
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hBuildPackSt9Params m) wm om rem = some (wm', om, rem') ∧
      rem - packSt9Cost m cf.nX L'' w ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧
      hp0 ≤ wm' dvHeap ∧ wm' dvHeap ≤ hp0 + packSt9HeapSz m cf.nX L'' ∧
      hp0 ≤ wm' dvCurGraph ∧ SymGraphGeomMem wm' cf' b' hpLo (wm' dvHeap) ∧
      300 ≤ wm' dvWorkA ∧ wm' dvWorkA + cf'.G.numPos ≤ wm' dvHeap ∧
      300 ≤ wm' dvWorkB ∧ wm' dvWorkB + 4 * numA8 ≤ wm' dvHeap ∧
      (∀ k : Fin (cf'.nX * 2 ^ cf'.G.L),
        wm' (wm' dvWorkA + k.val) =
          (cV6.symm ((Equiv.refl cf'.G.Pos).symm (canonPosEquiv cf' k))).val) ∧
      (∀ e : Fin numA8, let f := (Equiv.refl cf'.G.Arc) (cA8 e)
        wm' (wm' dvWorkB + 4 * e.val) = ((canonPosEquiv cf').symm (cf'.G.arcSrc f)).val ∧
        wm' (wm' dvWorkB + 4 * e.val + 1) = f.1.2.val ∧
        wm' (wm' dvWorkB + 4 * e.val + 2) = ((canonPosEquiv cf').symm (cf'.G.arcDst f)).val ∧
        wm' (wm' dvWorkB + 4 * e.val + 3) = (cf'.G.inSlot f.1).val) ∧
      ∀ x, 32 ≤ x → x ∉ packSt9Clobs → (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x := by
  intro P hφ hc S Rz cf' b' cV6 cA8 numA8
  let K := 80000 * (cf.nX * lanePackJ (2 ^ m) * 2 ^ L'' *
    lanePackDPrime m * lanePackDPrime m) * (w + 1)
  let Post : (ℕ → ℕ) → Prop := fun wm' =>
    hp0 ≤ wm' dvHeap ∧ wm' dvHeap ≤ hp0 + packSt9HeapSz m cf.nX L'' ∧
    hp0 ≤ wm' dvCurGraph ∧ SymGraphGeomMem wm' cf' b' hpLo (wm' dvHeap) ∧
    300 ≤ wm' dvWorkA ∧ wm' dvWorkA + cf'.G.numPos ≤ wm' dvHeap ∧
    300 ≤ wm' dvWorkB ∧ wm' dvWorkB + 4 * numA8 ≤ wm' dvHeap ∧
    (∀ k : Fin (cf'.nX * 2 ^ cf'.G.L),
      wm' (wm' dvWorkA + k.val) =
        (cV6.symm ((Equiv.refl cf'.G.Pos).symm (canonPosEquiv cf' k))).val) ∧
    (∀ e : Fin numA8, let f := (Equiv.refl cf'.G.Arc) (cA8 e)
      wm' (wm' dvWorkB + 4 * e.val) = ((canonPosEquiv cf').symm (cf'.G.arcSrc f)).val ∧
      wm' (wm' dvWorkB + 4 * e.val + 1) = f.1.2.val ∧
      wm' (wm' dvWorkB + 4 * e.val + 2) = ((canonPosEquiv cf').symm (cf'.G.arcDst f)).val ∧
      wm' (wm' dvWorkB + 4 * e.val + 3) = (cf'.G.inSlot f.1).val) ∧
    ∀ x, 32 ≤ x → x ∉ packSt9Clobs → (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x
  have hc_eq : 60 + (60 + (K + 1880)) ≤ packSt9Cost m cf.nX L'' w := by
    dsimp only [packSt9Cost, K]; exact le_of_eq (by ring)
  have hspec : packPost2Spec w R A u Dc (hBuildPackSt9Params m)
      (packSt9Cost m cf.nX L'' w) wm Post := by
    refine packPost2_spec_cost hc_eq
      (packPost2_spec_if0_v hw dvCurNX (by decide) hwm hS.1 ?_ ?_)
    · intro hz wa hwa hfa
      have hnX'0 : cf'.nX = 0 := by change cf.nX * _ = 0; simp [hz]
      have hV0 : cf'.nX * 2 ^ cf'.G.L = 0 := by simp [hnX'0]
      have hA80 : numA8 = 0 := by simp [numA8, hz]
      have hcz : 570 ≤ 60 + (K + 1880) :=
        le_trans (by decide : 570 ≤ 60 + 1880)
          (Nat.add_le_add_left (Nat.le_add_left _ K) 60)
      refine packPost2_spec_mono hcz
        (packSt9_zero_spec hw m L'' hp0 hDp_w hwa
          ((hfa dvCurL (by decide)).trans (hS.2.2.1.trans hL))
          ((hfa dvHeap (by decide)).trans hHp)) ?_
      rintro wm' ⟨eNX, eD, eL, eNP, eG, eW, eWA, eWB, eHp, fz⟩
      have hGeom : SymGraphGeomMem wm' cf' b' hpLo hp0 := by
        refine ⟨eNX.trans hnX'0.symm, eD, eL, eNP.trans hV0.symm, ?_, ?_, ?_,
          fun ix _ => absurd (ix.isLt.trans_eq hnX'0) (Nat.not_lt_zero _),
          fun ix _ _ => absurd (ix.isLt.trans_eq hnX'0) (Nat.not_lt_zero _)⟩
        · rw [eG]; exact hLo0
        · rw [eG, eW, hnX'0, Nat.zero_mul, Nat.mul_zero, Nat.add_zero]
        · rw [eW, hV0, Nat.zero_mul, Nat.add_zero]
      dsimp only [Post]; rw [eHp, eG, eWA, eWB]
      exact ⟨le_rfl, Nat.le_add_right _ _, le_rfl, hGeom,
        le_trans h300 hLo0,
        le_of_eq (by rw [canonCfg_numPos cf', hV0, Nat.add_zero]),
        le_trans h300 hLo0,
        le_of_eq (by rw [hA80, Nat.mul_zero, Nat.add_zero]),
        fun k => absurd (k.isLt.trans_eq hV0) (Nat.not_lt_zero _),
        fun e => absurd (e.isLt.trans_eq hA80) (Nat.not_lt_zero _),
        fun x hx hn _ => (fz x hx (packPost2_notMem_sub (by decide) hn)).trans (hfa x hx)⟩
    · intro hnz wa hwa hfa
      have hnX : 0 < cf.nX := Nat.pos_of_ne_zero hnz
      obtain ⟨hFgLo, hFg3, hAtLo, hAtHi, hAT⟩ := pp2_fg_aTbl hFG
      let aTbl := wm (oldFg + 3)
      have hrunB : ∀ (wb : ℕ → ℕ), (∀ x, wb x < 2 ^ w) → (∀ x, 32 ≤ x → wb x = wm x) →
          packPost2Spec w R A u Dc (packSt9HBody m ℓ) (K + 1880) wb Post := by
        intro wb hwb hfb
        have hSb := pp2_geom_frame32 h300 hS hfb
        have hPCb := packColorMem_frame hPC
          (fun _ hx _ => hfb _ (packPost2_ge32 (le_trans (le_trans h300 hCpLo) hx)))
          (fun _ hx _ => hfb _ (packPost2_ge32 (le_trans (le_trans h300 hPpLo) hx)))
        have hATb : ∀ e : Fin numA8,
            wb (aTbl + 3 * e.val + 1) =
              ((canonPosEquiv cf').symm (cf'.G.arcDst (cA8 e))).val ∧
            wb (aTbl + 3 * e.val + 2) = b' (cA8 e) := fun e => by
          obtain ⟨_, a1, a2⟩ := hAT e
          have h3 := packPost2_ge_add (le_trans h300 hAtLo) (3 * e.val)
          have hdst : (canonPhase5 P Rz hφ hc S ι ℓ).dst (cA8 e) = cf'.G.arcDst (cA8 e) :=
            (canonPhase5_dst P Rz hφ hc S ι ℓ (cA8 e)).symm
          exact ⟨((hfb _ (packPost2_ge32 (packPost2_ge_add h3 1))).trans a1).trans
              (congrArg (fun p => (cV6.symm p).val) hdst),
            (hfb _ (packPost2_ge32 (packPost2_ge_add h3 2))).trans a2⟩
        refine packPost2_spec_mono le_rfl
          (pp2_st9_body_spec hw cf m L'' hd hL b ℓ b' hnX h300 hLo0 hCpLo hCpHi hPpLo hPpHi
            hFgLo hFg3 hAtLo hAtHi hEnd hDp_w hwb hSb hPCb hATb
            (hfb _ (packPost2_ge32 (packPost2_ge_add (le_trans h300 hFgLo) 3)))
            ((hfb _ (by decide)).trans hCol) ((hfb _ (by decide)).trans hPhi)
            ((hfb _ (by decide)).trans hFg) ((hfb _ (by decide)).trans hHp)) ?_
        rintro wm' ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, qf⟩
        exact ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9,
          fun x hx hn hrg => (qf x hx hn hrg).trans (hfb x hx)⟩
      refine packPost2_spec_if0_v hw dvLayoutL (by decide) hwa
        ((hfa dvLayoutL (by decide)).trans hLayout) ?_ ?_
      · intro hlz wb hwb hfb
        have hℓ : ℓ = false := by
          cases h : ℓ with
          | false => rfl
          | true => rw [h] at hlz; exact absurd hlz Nat.one_ne_zero
        have hb := hrunB wb hwb (fun x hx => (hfb x hx).trans (hfa x hx))
        exact (congrArg (fun z => packPost2Spec w R A u Dc (packSt9HBody m z) _ wb _) hℓ).mp hb
      · intro hlnz wb hwb hfb
        have hℓ : ℓ = true := by
          cases h : ℓ with
          | false => rw [h] at hlnz; exact absurd rfl hlnz
          | true => rfl
        have hb := hrunB wb hwb (fun x hx => (hfb x hx).trans (hfa x hx))
        exact (congrArg (fun z => packPost2Spec w R A u Dc (packSt9HBody m z) _ wb _) hℓ).mp hb
  exact hspec om rem hrem

end PackPost2St9

end Superlinear.CompressionBridge
