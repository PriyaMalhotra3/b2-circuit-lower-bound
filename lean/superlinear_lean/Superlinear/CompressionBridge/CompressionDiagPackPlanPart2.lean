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

public import Superlinear.CompressionBridge.CompressionDiagPackPlanPart1

/-!
# Compression-to-Diag `hBuildPackPlan` Part 2 (Phases 2, 3, and 4a)

Middle stages of `hBuildPackPlan` for `canonPack` Move 5 (`canonPackSt5`), building on
`CompressionDiagPackPlanPart1`:
- Shared compact load/frame helpers (`packPlanHLoadIn`, `packPlanHLoad3`, `packPlanHLoad2`).
- Phase 2 (`packPlanHPhase2`): populates `oldToNtt` for all non-thick-to-thick old arcs.
- Phase 3 (`packPlanHPhase3`): populates `oldToGam`, `nttToGam`, `gamToCd`, `aArr`, and `supArcs`.
- Phase 4a (`packPlanHBuildSitePairs`): builds the per-vertex `(γIdx, v₀)` `sitePairs` list.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

/-! ### §1: Shared Compact Helpers -/

section PackPlanShared

private lemma ppl_fr_of_reg2 {d1 d2 : ℕ} {cl : List ℕ} {lo hi : ℕ} {w1 w2 : ℕ → ℕ}
    (h1 : cl.contains d1 = true) (h2 : cl.contains d2 = true)
    (hf : ∀ x, 32 ≤ x → x ≠ d1 → x ≠ d2 → w2 x = w1 x) :
    packPlanFr cl lo hi w1 w2 := fun x hx hnot _ =>
  hf x hx (fun e => hnot (e ▸ by simpa using h1)) (fun e => hnot (e ▸ by simpa using h2))

private lemma ppl_fr_cons_reg2 {d1 d2 : ℕ} {cl : List ℕ} {lo hi : ℕ} {w0 w1 w2 : ℕ → ℕ}
    (h0 : packPlanFr cl lo hi w0 w1) (h1 : cl.contains d1 = true) (h2 : cl.contains d2 = true)
    (hf : ∀ x, 32 ≤ x → x ≠ d1 → x ≠ d2 → w2 x = w1 x) :
    packPlanFr cl lo hi w0 w2 :=
  packPlanFr_trans h0 (ppl_fr_of_reg2 h1 h2 hf)

private lemma ppl_keep_empty {cl : List ℕ} {s v : ℕ} {w1 w2 : ℕ → ℕ}
    (hf : packPlanFr cl 0 0 w1 w2) (hs : 32 ≤ s ∧ s < 300)
    (hn : packPlanNotInB s cl = true) (hv : w1 s = v) : w2 s = v :=
  (packPlanFr_reg hf (Or.inl rfl) hs hn).trans hv

private lemma ppl_keepH_empty {cl : List ℕ} {x v : ℕ} {w1 w2 : ℕ → ℕ}
    (hf : packPlanFr cl 0 0 w1 w2) (hcl : packPlanAllLt300B cl = true)
    (hx : 300 ≤ x) (hv : w1 x = v) : w2 x = v :=
  (packPlanFr_heap hf hcl hx (Or.inr (Nat.zero_le _))).trans hv

private lemma ppl_keep_ge {cl : List ℕ} {lo hi s v : ℕ} {w1 w2 : ℕ → ℕ}
    (hf : packPlanFr cl lo hi w1 w2) (hlo : 300 ≤ lo) (hs : 32 ≤ s ∧ s < 300)
    (hn : packPlanNotInB s cl = true) (hv : w1 s = v) : w2 s = v :=
  (packPlanFr_reg hf (Or.inr hlo) hs hn).trans hv

private lemma ppl_keep_addr {w1 w2 : ℕ → ℕ} {addr s v : ℕ}
    (hf : ∀ x, 32 ≤ x → x ≠ addr → w2 x = w1 x) (ha : 300 ≤ addr)
    (hs : 32 ≤ s ∧ s < 300) (hv : w1 s = v) : w2 s = v :=
  (hf s hs.1 (packPlan_ne_reg ha hs.2).symm).trans hv

private lemma ppl_wf_a {K d : ℕ} {e : HExpr} (hd : d < 300) (hsp : e.depth ≤ 32)
    (hv : packPlanVarsInB e = true) (hc : e.maxConst ≤ K) : packPlanWF K (hAssign d e) :=
  packPlanWF_assign hd hsp hv hc

private lemma ppl_dot_thick_val {wm : ℕ → ℕ} {dotP : ℕ} {cf : CanonCfg}
    {P : LanePackSetup cf.G} (hDot : PackPlanDotMem wm dotP cf P)
    (x : cf.G.X) (v : cf.G.Lane) :
    let val := wm (dotP + ((cf.eX.symm x).val * 2 ^ (P.m + 2) +
      (vecToNat v &&& (2 ^ (P.m + 2) - 1))))
    (val = 0 ∨ val = 1) ∧ (val = 1 ↔ P.thick (x, v)) ∧ (val = 0 ↔ ¬ P.thick (x, v)) := by
  have hu : vecToNat v &&& (2 ^ (P.m + 2) - 1) < 2 ^ (P.m + 2) := by
    rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hd := hDot (cf.eX.symm x) _ hu
  rw [cf.eX.apply_symm_apply] at hd
  have hiff := packPlan_thick_iff_dot P x v
  dsimp only
  rw [hd]
  by_cases h1 : LanePackSetup.dot (P.col x)
      (natToVec (P.m + 2) (vecToNat v &&& (2 ^ (P.m + 2) - 1))) = 1
  · rw [if_pos h1]
    exact ⟨Or.inr rfl, ⟨fun _ => hiff.mpr h1, fun _ => rfl⟩,
      ⟨fun h => absurd h (by decide), fun hn => absurd (hiff.mpr h1) hn⟩⟩
  · rw [if_neg h1]
    exact ⟨Or.inl rfl, ⟨fun h => absurd h (by decide), fun ht => absurd (hiff.mp ht) h1⟩,
      ⟨fun _ ht => h1 (hiff.mp ht), fun _ => rfl⟩⟩

private lemma ppl_and_01_eq_zero {a b : ℕ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    a &&& b = 0 ↔ ¬ (a = 1 ∧ b = 1) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

private lemma ppl_vecToNat_add {k : ℕ} (a b : Fin k → ZMod 2) :
    vecToNat (a + b) = vecToNat a ^^^ vecToNat b :=
  finVecEquiv_add a b

private lemma ppl_vecToNat_sub {k : ℕ} (a b : Fin k → ZMod 2) :
    vecToNat (a - b) = vecToNat a ^^^ vecToNat b :=
  packPlan_finVecEquiv_sub a b

private lemma ppl_vecToNat_tag_lt {m : ℕ} (t : LaneTag (2 ^ m)) :
    vecToNat t < lanePackJ (2 ^ m) :=
  (vecToNat_lt t).trans_eq (packColor_lanePackJ_eq_pow (2 ^ m)).symm

private lemma ppl_vecToNat_canonTag {m : ℕ} (i : Fin (lanePackJ (2 ^ m))) :
    vecToNat (canonTagEquiv m i) = i.val := by
  have h := vecToNat_natToVec_of_lt
    (i.isLt.trans_eq (packColor_lanePackJ_eq_pow (2 ^ m)))
  exact h

private lemma ppl_arc_arith {x L1 L2 g d1 d2 h : ℕ} (hL : L1 = L2) (hd : d1 = d2) :
    (x * 2 ^ L1 + g) * d1 + h = (x * 2 ^ L2 + g) * d2 + h := by rw [hL, hd]

private lemma ppl_ent_arith {p x d1 d2 h : ℕ} (hd : d1 = d2) :
    p + 6 * (x * d1 + h) = p + 6 * (x * d2 + h) := by rw [hd]

private lemma ppl_bnd_arith {x d1 d2 h J1 J2 j Lp g : ℕ} (hd : d1 = d2) (hJ : J1 = J2) :
    ((x * d1 + h) * J1 + j) * 2 ^ Lp + g = ((x * d2 + h) * J2 + j) * 2 ^ Lp + g := by
  rw [hd, hJ]

private lemma ppl_np_arith {x J1 J2 j Lp g : ℕ} (hJ : J1 = J2) :
    (x * J1 + j) * 2 ^ Lp + g = (x * J2 + j) * 2 ^ Lp + g := by rw [hJ]

lemma packPlan_mul3_add2_lt {a b : ℕ} (h : a < b) : 3 * a + 2 < 3 * b := by omega

lemma packPlan_mul5_add4_lt {a b : ℕ} (h : a < b) : 5 * a + 4 < 5 * b := by omega

private lemma ppl_s4_arith {a1 a2 b1 b2 g : ℕ} (ha : a1 = a2) (hb : b1 = b2) :
    a2 + b2 + 2 * g = a1 + (b1 + (g * 2 + 0)) := by subst ha; subst hb; ring

private lemma ppl_pt_p3_ord (pt : PackPlanPtrs) :
    pt.hp0 ≤ pt.cdTbl ∧
    pt.cdTbl + 3 * (pt.nX * lanePackQ (2 ^ pt.m)) ≤ pt.oldToNtt ∧
    pt.oldToNtt + packPlanNumA0 pt.nX pt.Lp pt.m = pt.aArr ∧
    pt.aArr ≤ pt.oldToGam ∧ pt.oldToGam ≤ pt.vertHdr ∧
    pt.vertHdr ≤ pt.pool ∧ packPlanNumG pt.nX pt.Lp pt.m ≤ pt.pool := by
  have hc := pt.chain
  exact ⟨by omega, by omega, hc.2.2.2.1, by omega, by omega, by omega, by omega⟩

lemma packPlan_num_eqs (cf : CanonCfg) {m Lp : ℕ} (hd : cf.G.d = 2 ^ m)
    (hL : cf.G.L = lanePackBits m + Lp) :
    let P := canonPackSetup cf.G hd hL cf.eX
    cf.nX * 2 ^ cf.G.L = packPlanNumPos cf.nX Lp m ∧
    cf.nX * 2 ^ cf.G.L * cf.G.d = packPlanNumA0 cf.nX Lp m ∧
    cf.nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' = packPlanNumNP cf.nX Lp m ∧
    cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' = packPlanNumB cf.nX Lp m ∧
    cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) =
      packPlanNumG cf.nX Lp m ∧
    cf.nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' +
      (cf.nX * 2 ^ cf.G.L +
        cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) * 2) =
      packPlanNumV cf.nX Lp m := by
  dsimp only [packPlanNumPos, packPlanNumA0, packPlanNumNP, packPlanNumB,
    packPlanNumG, packPlanNumV]
  rw [hd, hL]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Loads `(inX, inH, inDisp)` of `G.inBase (eX ix) h` into `(rX, rH, rD)` using `entS`. -/
def packPlanHLoadIn (m entS ixS hS rX rH rD : ℕ) : MemStmt :=
  mSeqList
    [ packPlanHSetEntry m entS ixS hS,
      hAssign rX (eLoad (eAdd (eV entS) (eC 3))),
      hAssign rH (eLoad (eAdd (eV entS) (eC 4))),
      hAssign rD (eLoad (eAdd (eV entS) (eC 5))) ]

lemma packPlanHLoadIn_wf {K m entS ixS hS rX rH rD : ℕ} (h6 : 6 ≤ K) (hm : m ≤ K)
    (he : 32 ≤ entS ∧ entS < 300) (hi : 32 ≤ ixS ∧ ixS < 300) (hh : 32 ≤ hS ∧ hS < 300)
    (hx : rX < 300) (hrh : rH < 300) (hd : rD < 300) :
    packPlanWF K (packPlanHLoadIn m entS ixS hS rX rH rD) :=
  packPlanWF_seq (packPlanHSetEntry_wf h6 hm he hi hh)
    (packPlanWF_seq (ppl_wf_a hx (by simp [HExpr.depth]) (by simp [packPlanVarsInB, he])
        (by simp [HExpr.maxConst]; omega))
    (packPlanWF_seq (ppl_wf_a hrh (by simp [HExpr.depth]) (by simp [packPlanVarsInB, he])
        (by simp [HExpr.maxConst]; omega))
      (ppl_wf_a hd (by simp [HExpr.depth]) (by simp [packPlanVarsInB, he])
        (by simp [HExpr.maxConst]; omega))))

private lemma ppl_loadIn {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (m entS ixS hS rX rH rD : ℕ)
    {graphP nX ix h vX vH vD : ℕ}
    (he : 32 ≤ entS ∧ entS < 300) (hi : 32 ≤ ixS ∧ ixS < 300) (hh : 32 ≤ hS ∧ hS < 300)
    (hx : 32 ≤ rX ∧ rX < 300) (hrh : 32 ≤ rH ∧ rH < 300)
    (hneH : hS ≠ entS) (hneG : dvCurGraph ≠ entS)
    (hxe : entS ≠ rX) (hhe : entS ≠ rH) (hxh : rX ≠ rH) (hxd : rX ≠ rD) (hhd : rH ≠ rD)
    (hmw : m < w) (hix : ix < nX) (hhlt : h < 2 ^ m)
    (hg300 : 300 ≤ graphP) (hGw : graphP + 6 * (nX * 2 ^ m) < 2 ^ w)
    (hG : wm dvCurGraph = graphP) (hI : wm ixS = ix) (hH : wm hS = h)
    (hm3 : wm (graphP + 6 * (ix * 2 ^ m + h) + 3) = vX)
    (hm4 : wm (graphP + 6 * (ix * 2 ^ m + h) + 4) = vH)
    (hm5 : wm (graphP + 6 * (ix * 2 ^ m + h) + 5) = vD) :
    packPlanRuns w R A u Dc (packPlanHLoadIn m entS ixS hS rX rH rD) wm om (66 * w + 870)
      (fun w' => w' rX = vX ∧ w' rH = vH ∧ w' rD = vD ∧
        packPlanFr [entS, rX, rH, rD] 0 0 wm w') := by
  have hw1_le : 1 ≤ w := le_trans (by decide) hw
  have ht : ix * 2 ^ m + h < nX * 2 ^ m := packPlan_mulAdd_lt hix hhlt
  dsimp only [packPlanHLoadIn, mSeqList]
  refine packPlan_cost (c1 := (66 * w + 450) + (140 + (140 + 140))) (le_of_eq (by ring)) ?_
  refine packPlan_seq hw1_le hwm
    (packPlan_setEntry hw hwm m entS ixS hS he hi hh hneH hneG hmw hix hhlt hGw hG hI hH)
    fun w1 hw1 ⟨v1, f1⟩ => ?_
  refine packPlan_seq hw1_le hw1
    (packPlan_aLoadAddC hw hw1 rX entS 3 he v1 (by omega) (by omega)
      (packPlan_keepH f1 he.2 (by omega) hm3)) fun w2 hw2 ⟨v2, f2⟩ => ?_
  have v1_2 := packPlan_keep f2 he.1 hxe v1
  refine packPlan_seq hw1_le hw2
    (packPlan_aLoadAddC hw hw2 rH entS 4 he v1_2 (by omega) (by omega)
      (packPlan_keepH f2 hx.2 (by omega) (packPlan_keepH f1 he.2 (by omega) hm4)))
    fun w3 hw3 ⟨v3, f3⟩ => ?_
  have v1_3 := packPlan_keep f3 he.1 hhe v1_2
  refine packPlan_mono le_rfl
    (packPlan_aLoadAddC hw hw3 rD entS 5 he v1_3 (by omega) (by omega)
      (packPlan_keepH f3 hrh.2 (by omega)
        (packPlan_keepH f2 hx.2 (by omega) (packPlan_keepH f1 he.2 (by omega) hm5))))
    fun w4 _ ⟨v4, f4⟩ => ?_
  refine ⟨packPlan_keep f4 hx.1 hxd (packPlan_keep f3 hx.1 hxh v2),
    packPlan_keep f4 hrh.1 hhd v3, v4, ?_⟩
  exact packPlan_fr_cons_reg (packPlan_fr_cons_reg (packPlan_fr_cons_reg
    (packPlanFr_of_reg (by simp) f1) (by simp) f2) (by simp) f3) (by simp) f4

/-- Loads a 3-word record at `wm rBase + 3 * wm rIdx` into `(r0, r1, r2)` using `rPtr`. -/
def packPlanHLoad3 (rPtr rBase rIdx r0 r1 r2 : ℕ) : MemStmt :=
  mSeqList
    [ hAssign rPtr (eAdd (eV rBase) (eMul (eV rIdx) (eC 3))),
      hAssign r0 (eLoad (eV rPtr)),
      hAssign r1 (eLoad (eAdd (eV rPtr) (eC 1))),
      hAssign r2 (eLoad (eAdd (eV rPtr) (eC 2))) ]

lemma packPlanHLoad3_wf {K rPtr rBase rIdx r0 r1 r2 : ℕ} (h3 : 3 ≤ K)
    (hp : 32 ≤ rPtr ∧ rPtr < 300) (hb : 32 ≤ rBase ∧ rBase < 300)
    (hi : 32 ≤ rIdx ∧ rIdx < 300) (h0 : r0 < 300) (h1 : r1 < 300) (h2 : r2 < 300) :
    packPlanWF K (packPlanHLoad3 rPtr rBase rIdx r0 r1 r2) :=
  packPlanWF_seq (ppl_wf_a hp.2 (by simp [HExpr.depth]) (by simp [packPlanVarsInB, hb, hi])
      (by simp [HExpr.maxConst, h3]))
    (packPlanWF_seq (ppl_wf_a h0 (by simp [HExpr.depth]) (by simp [packPlanVarsInB, hp])
        (by simp [HExpr.maxConst]))
    (packPlanWF_seq (ppl_wf_a h1 (by simp [HExpr.depth]) (by simp [packPlanVarsInB, hp])
        (by simp [HExpr.maxConst]; omega))
      (ppl_wf_a h2 (by simp [HExpr.depth]) (by simp [packPlanVarsInB, hp])
        (by simp [HExpr.maxConst]; omega))))

private lemma ppl_load3 {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (rPtr rBase rIdx r0 r1 r2 : ℕ)
    {bv iv v0 v1 v2 : ℕ}
    (hp : 32 ≤ rPtr ∧ rPtr < 300) (hb : 32 ≤ rBase ∧ rBase < 300)
    (hi : 32 ≤ rIdx ∧ rIdx < 300) (h0 : 32 ≤ r0 ∧ r0 < 300) (h1 : 32 ≤ r1 ∧ r1 < 300)
    (hp0 : rPtr ≠ r0) (hp1 : rPtr ≠ r1) (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    (hb300 : 300 ≤ bv) (hend : bv + 3 * iv + 2 < 2 ^ w)
    (hB : wm rBase = bv) (hI : wm rIdx = iv)
    (hm0 : wm (bv + 3 * iv) = v0) (hm1 : wm (bv + 3 * iv + 1) = v1)
    (hm2 : wm (bv + 3 * iv + 2) = v2) :
    packPlanRuns w R A u Dc (packPlanHLoad3 rPtr rBase rIdx r0 r1 r2) wm om (66 * w + 570)
      (fun w' => w' r0 = v0 ∧ w' r1 = v1 ∧ w' r2 = v2 ∧
        packPlanFr [rPtr, r0, r1, r2] 0 0 wm w') := by
  have hw1_le : 1 ≤ w := le_trans (by decide) hw
  dsimp only [packPlanHLoad3, mSeqList]
  refine packPlan_cost (c1 := (66 * w + 210) + (80 + (140 + 140))) (le_of_eq (by ring)) ?_
  refine packPlan_seq hw1_le hwm
    (packPlan_aAddMulC hw hwm rPtr rBase rIdx 3 hb hi hB hI (by decide) (by omega))
    fun w1 hw1 ⟨vp, f1⟩ => ?_
  refine packPlan_seq hw1_le hw1
    (packPlan_aLoadV hw hw1 r0 rPtr hp vp (by omega) (packPlan_keepH f1 hp.2 (by omega) hm0))
    fun w2 hw2 ⟨a0, f2⟩ => ?_
  have vp2 := packPlan_keep f2 hp.1 hp0 vp
  refine packPlan_seq hw1_le hw2
    (packPlan_aLoadAddC hw hw2 r1 rPtr 1 hp vp2 (by omega) (by omega)
      (packPlan_keepH f2 h0.2 (by omega) (packPlan_keepH f1 hp.2 (by omega) hm1)))
    fun w3 hw3 ⟨a1, f3⟩ => ?_
  have vp3 := packPlan_keep f3 hp.1 hp1 vp2
  refine packPlan_mono le_rfl
    (packPlan_aLoadAddC hw hw3 r2 rPtr 2 hp vp3 (by omega) hend
      (packPlan_keepH f3 h1.2 (by omega)
        (packPlan_keepH f2 h0.2 (by omega) (packPlan_keepH f1 hp.2 (by omega) hm2))))
    fun w4 _ ⟨a2, f4⟩ => ?_
  refine ⟨packPlan_keep f4 h0.1 h02 (packPlan_keep f3 h0.1 h01 a0),
    packPlan_keep f4 h1.1 h12 a1, a2, ?_⟩
  exact packPlan_fr_cons_reg (packPlan_fr_cons_reg (packPlan_fr_cons_reg
    (packPlanFr_of_reg (by simp) f1) (by simp) f2) (by simp) f3) (by simp) f4

/-- Loads a 2-word pair at `wm rBase + 2 * wm rIdx` into `(r0, r1)` using `rPtr`. -/
def packPlanHLoad2 (rPtr rBase rIdx r0 r1 : ℕ) : MemStmt :=
  mSeqList
    [ hAssign rPtr (eAdd (eV rBase) (eMul (eV rIdx) (eC 2))),
      hAssign r0 (eLoad (eV rPtr)),
      hAssign r1 (eLoad (eAdd (eV rPtr) (eC 1))) ]

lemma packPlanHLoad2_wf {K rPtr rBase rIdx r0 r1 : ℕ} (h2 : 2 ≤ K)
    (hp : 32 ≤ rPtr ∧ rPtr < 300) (hb : 32 ≤ rBase ∧ rBase < 300)
    (hi : 32 ≤ rIdx ∧ rIdx < 300) (h0 : r0 < 300) (h1 : r1 < 300) :
    packPlanWF K (packPlanHLoad2 rPtr rBase rIdx r0 r1) :=
  packPlanWF_seq (ppl_wf_a hp.2 (by simp [HExpr.depth]) (by simp [packPlanVarsInB, hb, hi])
      (by simp [HExpr.maxConst, h2]))
    (packPlanWF_seq (ppl_wf_a h0 (by simp [HExpr.depth]) (by simp [packPlanVarsInB, hp])
        (by simp [HExpr.maxConst]))
      (ppl_wf_a h1 (by simp [HExpr.depth]) (by simp [packPlanVarsInB, hp])
        (by simp [HExpr.maxConst]; omega)))

lemma packPlan_load2 {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (rPtr rBase rIdx r0 r1 : ℕ)
    {bv iv v0 v1 : ℕ}
    (hp : 32 ≤ rPtr ∧ rPtr < 300) (hb : 32 ≤ rBase ∧ rBase < 300)
    (hi : 32 ≤ rIdx ∧ rIdx < 300) (h0 : 32 ≤ r0 ∧ r0 < 300)
    (hp0 : rPtr ≠ r0) (h01 : r0 ≠ r1)
    (hb300 : 300 ≤ bv) (hend : bv + 2 * iv + 1 < 2 ^ w)
    (hB : wm rBase = bv) (hI : wm rIdx = iv)
    (hm0 : wm (bv + 2 * iv) = v0) (hm1 : wm (bv + 2 * iv + 1) = v1) :
    packPlanRuns w R A u Dc (packPlanHLoad2 rPtr rBase rIdx r0 r1) wm om (66 * w + 430)
      (fun w' => w' r0 = v0 ∧ w' r1 = v1 ∧ packPlanFr [rPtr, r0, r1] 0 0 wm w') := by
  have hw1_le : 1 ≤ w := le_trans (by decide) hw
  dsimp only [packPlanHLoad2, mSeqList]
  refine packPlan_cost (c1 := (66 * w + 210) + (80 + 140)) (le_of_eq (by ring)) ?_
  refine packPlan_seq hw1_le hwm
    (packPlan_aAddMulC hw hwm rPtr rBase rIdx 2 hb hi hB hI (by decide) (by omega))
    fun w1 hw1 ⟨vp, f1⟩ => ?_
  refine packPlan_seq hw1_le hw1
    (packPlan_aLoadV hw hw1 r0 rPtr hp vp (by omega) (packPlan_keepH f1 hp.2 (by omega) hm0))
    fun w2 hw2 ⟨a0, f2⟩ => ?_
  refine packPlan_mono le_rfl
    (packPlan_aLoadAddC hw hw2 r1 rPtr 1 hp (packPlan_keep f2 hp.1 hp0 vp) (by omega) hend
      (packPlan_keepH f2 h0.2 (by omega) (packPlan_keepH f1 hp.2 (by omega) hm1)))
    fun w3 _ ⟨a1, f3⟩ =>
      ⟨packPlan_keep f3 h0.1 h01 a0, a1,
       packPlan_fr_cons_reg (packPlan_fr_cons_reg
         (packPlanFr_of_reg (by simp) f1) (by simp) f2) (by simp) f3⟩

end PackPlanShared

/-! ### §2: Phase 2 (`oldToNtt`) -/

section PackPlanPhase2

private lemma ppl_nonTTIdxList_mem_lt (cf : CanonCfg) (hd_pos : 0 < cf.G.d)
    (P : LanePackSetup cf.G) :
    ∀ k x, x ∈ packPlanNonTTIdxList cf hd_pos P k → x.val < k
  | 0, _, hx => absurd hx List.not_mem_nil
  | k + 1, x, hx => by
    dsimp only [packPlanNonTTIdxList] at hx
    split_ifs at hx
    · exact Nat.lt_succ_of_lt (ppl_nonTTIdxList_mem_lt cf hd_pos P k x hx)
    · rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with h | rfl
      · exact Nat.lt_succ_of_lt (ppl_nonTTIdxList_mem_lt cf hd_pos P k x h)
      · exact Nat.lt_succ_self k
    · exact Nat.lt_succ_of_lt (ppl_nonTTIdxList_mem_lt cf hd_pos P k x hx)

private lemma ppl_decode_arc0 (cf : CanonCfg) {m Lp : ℕ} (hd : cf.G.d = 2 ^ m)
    (hL : cf.G.L = lanePackBits m + Lp) (hd_pos : 0 < cf.G.d)
    (a : Fin (cf.nX * 2 ^ cf.G.L * cf.G.d)) :
    let f := canonArcEquiv cf hd_pos a
    let L := lanePackBits m + Lp
    a.val &&& (2 ^ m - 1) = f.1.2.val ∧
    (a.val >>> m) &&& (2 ^ L - 1) = vecToNat f.2 ∧
    (a.val >>> m) >>> L = (cf.eX.symm f.1.1).val := by
  intro f L
  have ha : a.val = ((cf.eX.symm f.1.1).val * 2 ^ L + vecToNat f.2) * 2 ^ m + f.1.2.val := by
    have h1 := packPlan_canonArcEquiv_symm cf hd_pos f.1.1 f.1.2 f.2
    have h2 : (canonArcEquiv cf hd_pos).symm ((f.1.1, f.1.2), f.2) = a :=
      (canonArcEquiv cf hd_pos).symm_apply_apply a
    exact (congrArg Fin.val h2).symm.trans (h1.trans (ppl_arc_arith hL hd))
  have hh : f.1.2.val < 2 ^ m := f.1.2.isLt.trans_eq hd
  have hg : vecToNat f.2 < 2 ^ L := (vecToNat_lt f.2).trans_eq (by rw [hL])
  rw [ha, packPlan_mulPow_and _ _ m hh, packPlan_mulPow_shr _ _ m hh,
    packPlan_mulPow_and _ _ L hg, packPlan_mulPow_shr _ _ L hg]
  exact ⟨rfl, rfl, rfl⟩

/-- Computes `thS` (slot 92) and `thD` (slot 93) for old arc `dvI`, given `rP1 = 2 ^ L - 1`. -/
def packPlanHPhase2Check (m : ℕ) : MemStmt :=
  mSeqList
    [ hAssign 88 (eAnd (eV dvI) (eC (2 ^ m - 1))),
      hAssign 89 (eShr (eV dvI) (eC m)),
      hAssign 90 (eAnd (eV 89) (eV packPlanRP1)),
      hAssign 91 (eShr (eV 89) (eV dvCurL)),
      packPlanHLoadDot m 92 94 91 90,
      packPlanHSetEntry m 89 91 88,
      hAssign 91 (eLoad (eV 89)),
      hAssign 88 (eLoad (eAdd (eV 89) (eC 2))),
      hAssign 90 (eXor (eV 90) (eV 88)),
      packPlanHLoadDot m 93 94 91 90 ]

/-- Loop body of Phase 2 (`oldToNtt`). -/
def packPlanHPhase2Body (m : ℕ) : MemStmt :=
  .seq (packPlanHPhase2Check m)
    (hIfZero (eAnd (eV 92) (eV 93))
      (.seq (hStore (eAdd (eV packPlanROldToNtt) (eV dvI)) (eV packPlanRP0))
        (hAssign packPlanRP0 (eAdd (eV packPlanRP0) (eC 1))))
      .nop)

/-- Phase 2: fills `oldToNtt` for every non-thick-to-thick old arc. -/
def packPlanHPhase2 (m : ℕ) : MemStmt :=
  mSeqList
    [ hAssign packPlanRP0 (eC 0),
      hAssign packPlanRP1 (eSub (eV packPlanRTwoL) (eC 1)),
      hForRange dvI dvIBnd (eC 0) (eV packPlanRNumA0) (packPlanHPhase2Body m) ]

def packPlanPhase2BodyCost (w : ℕ) : ℕ := 66 * w + 2680
def packPlanPhase2Cost (nX Lp m w : ℕ) : ℕ :=
  packPlanNumA0 nX Lp m * (66 * w + 2854) + 296

lemma packPlanHPhase2Body_wf {K m : ℕ} (hJ : lanePackJ (2 ^ m) ≤ K) :
    packPlanWF K (packPlanHPhase2Body m) := by
  obtain ⟨h16, h2m, h2m2, _, _, hsh, _⟩ := packPlan_param_lt_J m
  have hC : packPlanWF K (packPlanHPhase2Check m) :=
    packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst]))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst]))
    (packPlanWF_seq (packPlanHLoadDot_wf (by omega) (by omega)
        (by decide) (by decide) (by decide) (by decide))
    (packPlanWF_seq (packPlanHSetEntry_wf (by omega) (by omega)
        (by decide) (by decide) (by decide))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst]))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst]))
      (packPlanHLoadDot_wf (by omega) (by omega)
        (by decide) (by decide) (by decide) (by decide))))))))))
  exact packPlanWF_seq hC
    (packPlanWF_ifZero (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst])
      (packPlanWF_seq
        (packPlanWF_store (by simp [HExpr.depth]) (by simp [HExpr.depth]) rfl rfl
          (by simp [HExpr.maxConst]) (Nat.zero_le K))
        (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst]; omega)))
      (packPlanWF_nop K))

lemma packPlanHPhase2_wf {K m : ℕ} (hJ : lanePackJ (2 ^ m) ≤ K) :
    packPlanWF K (packPlanHPhase2 m) := by
  have h16 := (packPlan_param_lt_J m).1
  exact packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl (Nat.zero_le K))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
      (packPlanWF_for (by omega) (by decide) (by decide) (by simp [HExpr.depth])
        (by simp [HExpr.depth]) rfl rfl (Nat.zero_le K) (Nat.zero_le K)
        (packPlanHPhase2Body_wf hJ)))

private lemma ppl_phase2_check {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w)
    (cf : CanonCfg) {m Lp : ℕ} (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + Lp)
    (hd_pos : 0 < cf.G.d) (a0 : Fin (cf.nX * 2 ^ cf.G.L * cf.G.d))
    {graphP dotP : ℕ}
    (hLw : lanePackBits m + Lp < w) (hmw : m < w) (hm2w : m + 2 < w)
    (h2m2w : 2 ^ (m + 2) < 2 ^ w)
    (hg300 : 300 ≤ graphP) (hgEnd : graphP + 6 * (cf.nX * 2 ^ m) ≤ dotP)
    (hdotw : dotP + cf.nX * 2 ^ (m + 2) < 2 ^ w)
    (hI : wm dvI = a0.val) (hM : wm 244 = 2 ^ (lanePackBits m + Lp) - 1)
    (hLR : wm dvCurL = lanePackBits m + Lp) (hGr : wm dvCurGraph = graphP)
    (hDotR : wm packPlanRDotTbl = dotP)
    (hGT : PackGraphTblMem wm graphP cf)
    (hDot : PackPlanDotMem wm dotP cf (canonPackSetup cf.G hd hL cf.eX)) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let f := canonArcEquiv cf hd_pos a0
    packPlanRuns w R A u Dc (packPlanHPhase2Check m) wm om (66 * w + 2290)
      (fun w' => (w' 92 &&& w' 93 = 0 ↔ ¬ P.thickThick f) ∧
        packPlanFr [88, 89, 90, 91, 92, 93, 94] 0 0 wm w') := by
  intro P f
  have hw1_le : 1 ≤ w := le_trans (by decide) hw
  have h2mw : 2 ^ m - 1 < 2 ^ w :=
    lt_of_le_of_lt (le_trans (Nat.sub_le _ _)
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right m 2))) h2m2w
  have hdot300 : 300 ≤ dotP := le_trans hg300 (le_trans (Nat.le_add_right _ _) hgEnd)
  have hGw : graphP + 6 * (cf.nX * 2 ^ m) < 2 ^ w :=
    lt_of_le_of_lt (le_trans hgEnd (Nat.le_add_right _ _)) hdotw
  obtain ⟨dh, dg, dx⟩ := ppl_decode_arc0 cf hd hL hd_pos a0
  let ix := cf.eX.symm f.1.1
  let h := f.1.2
  have hhlt : h.val < 2 ^ m := h.isLt.trans_eq hd
  have hent_lt : ix.val * 2 ^ m + h.val < cf.nX * 2 ^ m := packPlan_mulAdd_lt ix.isLt hhlt
  obtain ⟨hg0, _, hg2, _, _, _⟩ := hGT ix h
  have hent_eq : graphP + 6 * (ix.val * cf.G.d + h.val) =
      graphP + 6 * (ix.val * 2 ^ m + h.val) := ppl_ent_arith hd
  rw [hent_eq, cf.eX.apply_symm_apply] at hg0 hg2
  let dstX := cf.eX.symm (cf.G.dst f.1)
  let disp := cf.G.displ f.1
  have hS := ppl_dot_thick_val hDot f.1.1 f.2
  have hD := ppl_dot_thick_val hDot (cf.G.dst f.1) (f.2 + disp)
  let cl : List ℕ := [88, 89, 90, 91, 92, 93, 94]
  dsimp only [packPlanHPhase2Check, mSeqList]
  refine packPlan_cost
    (c1 := 120 + (120 + (120 + (120 + (510 + ((66 * w + 450) + (80 + (140 + (120 + 510)))))))))
    (le_of_eq (by ring)) ?_
  refine packPlan_seq hw1_le hwm
    (packPlan_aAndC hw hwm 88 dvI (2 ^ m - 1) (by decide) hI h2mw) fun w1 hw1 ⟨v1, f1⟩ => ?_
  rw [dh] at v1
  refine packPlan_seq hw1_le hw1
    (packPlan_aShrC hw hw1 89 dvI m (by decide) (packPlan_keep f1 (by decide) (by decide) hI) hmw)
    fun w2 hw2 ⟨v2, f2⟩ => ?_
  have s2 : packPlanFr cl 0 0 wm w2 :=
    packPlan_fr_cons_reg (packPlanFr_of_reg rfl f1) rfl f2
  refine packPlan_seq hw1_le hw2
    (packPlan_aAndV hw hw2 90 89 244 (by decide) (by decide) v2
      (ppl_keep_empty s2 (by decide) rfl hM)) fun w3 hw3 ⟨v3, f3⟩ => ?_
  rw [dg] at v3
  have s3 := packPlan_fr_cons_reg s2 rfl f3
  refine packPlan_seq hw1_le hw3
    (packPlan_aShrV hw hw3 91 89 dvCurL (by decide) (by decide)
      (packPlan_keep f3 (by decide) (by decide) v2) (ppl_keep_empty s3 (by decide) rfl hLR) hLw)
    fun w4 hw4 ⟨v4, f4⟩ => ?_
  rw [dx] at v4
  have s4 := packPlan_fr_cons_reg s3 rfl f4
  have v3_4 := packPlan_keep f4 (by decide) (by decide) v3
  have hmS4 := ppl_keepH_empty s4 rfl (le_trans hdot300 (Nat.le_add_right _ _))
    (rfl : wm (dotP + (ix.val * 2 ^ (m + 2) + (vecToNat f.2 &&& (2 ^ (m + 2) - 1)))) = _)
  refine packPlan_seq hw1_le hw4
    (packPlan_loadDot hw hw4 m 92 94 91 90 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hm2w h2m2w ix.isLt hdot300 hdotw
      (ppl_keep_empty s4 (by decide) rfl hDotR) v4 v3_4 hmS4) fun w5 hw5 ⟨v5, f5⟩ => ?_
  have s5 := ppl_fr_cons_reg2 s4 rfl rfl f5
  have v1_5 : w5 88 = h.val :=
    (f5 88 (by decide) (by decide) (by decide)).trans
      (packPlan_keep f4 (by decide) (by decide)
        (packPlan_keep f3 (by decide) (by decide) (packPlan_keep f2 (by decide) (by decide) v1)))
  have v4_5 : w5 91 = ix.val := (f5 91 (by decide) (by decide) (by decide)).trans v4
  refine packPlan_seq hw1_le hw5
    (packPlan_setEntry hw hw5 m 89 91 88 (by decide) (by decide) (by decide)
      (by decide) (by decide) hmw ix.isLt hhlt hGw
      (ppl_keep_empty s5 (by decide) rfl hGr) v4_5 v1_5) fun w6 hw6 ⟨v6, f6⟩ => ?_
  have s6 := packPlan_fr_cons_reg s5 rfl f6
  have hent300 : 300 ≤ graphP + 6 * (ix.val * 2 ^ m + h.val) :=
    le_trans hg300 (Nat.le_add_right _ _)
  have hent2w : graphP + 6 * (ix.val * 2 ^ m + h.val) + 2 < 2 ^ w := by
    have : 6 * (ix.val * 2 ^ m + h.val) + 2 ≤ 6 * (cf.nX * 2 ^ m) := by omega
    exact lt_of_le_of_lt (by rw [Nat.add_assoc]; exact Nat.add_le_add_left this graphP) hGw
  refine packPlan_seq hw1_le hw6
    (packPlan_aLoadV hw hw6 91 89 (by decide) v6 (le_trans (by decide) hent300)
      (ppl_keepH_empty s6 rfl hent300 hg0)) fun w7 hw7 ⟨v7, f7⟩ => ?_
  have s7 := packPlan_fr_cons_reg s6 rfl f7
  have hg2' : wm (graphP + 6 * (ix.val * 2 ^ m + h.val) + 2) = vecToNat disp := hg2
  refine packPlan_seq hw1_le hw7
    (packPlan_aLoadAddC hw hw7 88 89 2 (by decide) (packPlan_keep f7 (by decide) (by decide) v6)
      (le_trans (by decide) (le_trans hent300 (Nat.le_add_right _ _))) hent2w
      (ppl_keepH_empty s7 rfl (le_trans hent300 (Nat.le_add_right _ _)) hg2'))
    fun w8 hw8 ⟨v8, f8⟩ => ?_
  have s8 := packPlan_fr_cons_reg s7 rfl f8
  have v3_8 : w8 90 = vecToNat f.2 :=
    packPlan_keep f8 (by decide) (by decide) (packPlan_keep f7 (by decide) (by decide)
      (packPlan_keep f6 (by decide) (by decide)
        ((f5 90 (by decide) (by decide) (by decide)).trans v3_4)))
  refine packPlan_seq hw1_le hw8
    (packPlan_aXorV hw hw8 90 90 88 (by decide) (by decide) v3_8 v8) fun w9 hw9 ⟨v9, f9⟩ => ?_
  rw [← ppl_vecToNat_add f.2 disp] at v9
  have s9 := packPlan_fr_cons_reg s8 rfl f9
  have v7_9 : w9 91 = dstX.val :=
    packPlan_keep f9 (by decide) (by decide) (packPlan_keep f8 (by decide) (by decide) v7)
  have hmD9 := ppl_keepH_empty s9 rfl (le_trans hdot300 (Nat.le_add_right _ _))
    (rfl : wm (dotP + (dstX.val * 2 ^ (m + 2) +
      (vecToNat (f.2 + disp) &&& (2 ^ (m + 2) - 1)))) = _)
  refine packPlan_mono le_rfl
    (packPlan_loadDot hw hw9 m 93 94 91 90 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hm2w h2m2w dstX.isLt hdot300 hdotw
      (ppl_keep_empty s9 (by decide) rfl hDotR) v7_9 v9 hmD9) fun w10 _ ⟨v10, f10⟩ => ?_
  have v5_10 : w10 92 = w5 92 :=
    (f10 92 (by decide) (by decide) (by decide)).trans
      (packPlan_keep f9 (by decide) (by decide) (packPlan_keep f8 (by decide) (by decide)
        (packPlan_keep f7 (by decide) (by decide)
          (packPlan_keep f6 (by decide) (by decide) rfl))))
  refine ⟨?_, ppl_fr_cons_reg2 s9 rfl rfl f10⟩
  rw [v5_10, v5, v10]
  exact (ppl_and_01_eq_zero hS.1 hD.1).trans (not_congr (and_congr hS.2.1 hD.2.1))

/-- Correctness of Phase 2 (`oldToNtt`). -/
lemma packPlan_phase2 {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w)
    (cf : CanonCfg) (b : cf.G.Arc → ℕ) {m Lp : ℕ}
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + Lp) (hd_pos : 0 < cf.G.d)
    {graphP dotP nttP : ℕ}
    (hLw : lanePackBits m + Lp < w) (hmw : m < w) (hm2w : m + 2 < w)
    (h2m2w : 2 ^ (m + 2) < 2 ^ w)
    (hg300 : 300 ≤ graphP) (hgEnd : graphP + 6 * (cf.nX * 2 ^ m) ≤ dotP)
    (hdotEnd : dotP + cf.nX * 2 ^ (m + 2) ≤ nttP)
    (hnttw : nttP + packPlanNumA0 cf.nX Lp m < 2 ^ w)
    (hLR : wm dvCurL = lanePackBits m + Lp)
    (hTwoL : wm packPlanRTwoL = 2 ^ (lanePackBits m + Lp))
    (hA0R : wm packPlanRNumA0 = packPlanNumA0 cf.nX Lp m)
    (hGr : wm dvCurGraph = graphP) (hDotR : wm packPlanRDotTbl = dotP)
    (hNttR : wm packPlanROldToNtt = nttP)
    (hGT : PackGraphTblMem wm graphP cf)
    (hDot : PackPlanDotMem wm dotP cf (canonPackSetup cf.G hd hL cf.eX)) :
    packPlanRuns w R A u Dc (packPlanHPhase2 m) wm om (packPlanPhase2Cost cf.nX Lp m w)
      (fun w' => PackPlanNttMem w' nttP cf b hd_pos (canonPackSetup cf.G hd hL cf.eX) ∧
        packPlanFr packPlanWorkClobs nttP (nttP + packPlanNumA0 cf.nX Lp m) wm w') := by
  let P := canonPackSetup cf.G hd hL cf.eX
  have hw1_le : 1 ≤ w := le_trans (by decide) hw
  have hA0eq : cf.nX * 2 ^ cf.G.L * cf.G.d = packPlanNumA0 cf.nX Lp m :=
    (packPlan_num_eqs cf hd hL).2.1
  have hdot300 : 300 ≤ dotP := le_trans hg300 (le_trans (Nat.le_add_right _ _) hgEnd)
  have hntt300 : 300 ≤ nttP := le_trans hdot300 (le_trans (Nat.le_add_right _ _) hdotEnd)
  have hdotw : dotP + cf.nX * 2 ^ (m + 2) < 2 ^ w :=
    lt_of_le_of_lt (le_trans hdotEnd (Nat.le_add_right _ _)) hnttw
  have hns := (packPlanHPhase2Body_wf (K := lanePackJ (2 ^ m)) le_rfl).2.2
  dsimp only [packPlanHPhase2, mSeqList, packPlanPhase2Cost]
  refine packPlan_cost
    (c1 := 50 + (120 + (packPlanNumA0 cf.nX Lp m * (packPlanPhase2BodyCost w + 174) + 126)))
    (by dsimp only [packPlanPhase2BodyCost]; exact le_of_eq (by ring)) ?_
  refine packPlan_seq hw1_le hwm
    (packPlan_aC hw hwm 243 0 (Nat.two_pow_pos w)) fun wa hwa ⟨va, fa⟩ => ?_
  refine packPlan_seq hw1_le hwa
    (packPlan_aSubC hw hwa 244 packPlanRTwoL 1 (by decide)
      (packPlan_keep fa (by decide) (by decide) hTwoL) Nat.one_le_two_pow)
    fun wb hwb ⟨vb, fb⟩ => ?_
  have sab : packPlanFr [243, 244] 0 0 wm wb :=
    packPlan_fr_cons_reg (packPlanFr_of_reg rfl fa) rfl fb
  refine packPlan_mono le_rfl
    (packPlan_for0V hw dvI dvIBnd packPlanRNumA0 (by decide) (by decide) (by decide)
      (by decide) (by decide) (packPlanNumA0 cf.nX Lp m)
      (packPlanHPhase2Body m) (packPlanPhase2BodyCost w) hns hwb
      (ppl_keep_empty sab (by decide) rfl hA0R)
      (fun k w' =>
        let L := packPlanNonTTIdxList cf hd_pos P k
        w' 243 = L.length ∧ w' 244 = 2 ^ (lanePackBits m + Lp) - 1 ∧
        (∀ (j : ℕ) (hj : j < L.length), w' (nttP + (L[j]'hj).val) = j) ∧
        packPlanFr packPlanWorkClobs nttP (nttP + k) wm w')
      (fun k w1 w2 heq ⟨h1, h2, h3, h4⟩ =>
        ⟨(heq 243 (by decide) (by decide) (by decide)).symm.trans h1,
         (heq 244 (by decide) (by decide) (by decide)).symm.trans h2,
         fun j hj => (heq _ (le_trans (by decide) (le_trans hntt300 (Nat.le_add_right _ _)))
           (packPlan_ne_reg (le_trans hntt300 (Nat.le_add_right _ _)) (by decide))
           (packPlan_ne_reg (le_trans hntt300 (Nat.le_add_right _ _)) (by decide))).symm.trans
           (h3 j hj),
         packPlan_fr_idx_bnd rfl rfl heq h4⟩)
      ⟨packPlan_keep fb (by decide) (by decide) va, vb,
       fun _ h => absurd h (Nat.not_lt_zero _),
       packPlanFr_widen_empty rfl sab⟩
      (fun k w1 om1 hk hw1 hi hib ⟨hc1, hm1, hprev, hfr⟩ => ?_))
    (fun w' _ ⟨_, _, hget, hfr⟩ => ⟨fun e => by
      obtain ⟨hke, heq⟩ := packPlan_nonTTEquiv_symm_of_getElem cf b hd_pos P e
      rw [← hA0eq] at hget
      have := hget _ hke
      rw [heq] at this
      exact this, hfr⟩)
  let a0 : Fin (cf.nX * 2 ^ cf.G.L * cf.G.d) := ⟨k, hk.trans_eq hA0eq.symm⟩
  have hGT1 : PackGraphTblMem w1 graphP cf :=
    packGraphTblMem_frame hGT fun x hx1 hx2 => by
      rw [hd] at hx2
      exact packPlanFr_heap hfr rfl (le_trans hg300 hx1)
        (Or.inl (lt_of_lt_of_le hx2 (le_trans hgEnd (le_trans (Nat.le_add_right _ _) hdotEnd))))
  have hDot1 : PackPlanDotMem w1 dotP cf P :=
    packPlanDotMem_frame hDot fun x hx1 hx2 =>
      packPlanFr_heap hfr rfl (le_trans hdot300 hx1) (Or.inl (lt_of_lt_of_le hx2 hdotEnd))
  dsimp only [packPlanHPhase2Body, packPlanPhase2BodyCost]
  refine packPlan_cost (c1 := (66 * w + 2290) + (120 + (150 + 120))) (le_of_eq (by ring)) ?_
  refine packPlan_seq hw1_le hw1
    (ppl_phase2_check hw hw1 cf hd hL hd_pos a0 hLw hmw hm2w h2m2w hg300 hgEnd hdotw
      hi hm1 (ppl_keep_ge hfr hntt300 (by decide) rfl hLR)
      (ppl_keep_ge hfr hntt300 (by decide) rfl hGr)
      (ppl_keep_ge hfr hntt300 (by decide) rfl hDotR) hGT1 hDot1)
    fun w2 hw2 ⟨hiff, f2⟩ => ?_
  refine packPlan_ifAndV hw hw2 (by decide) (by decide) rfl rfl
    (fun hZ w3 hw3 g3 => ?_) (fun hNZ w3 hw3 g3 => ?_)
  · have hntt : ¬ P.thickThick (canonArcEquiv cf hd_pos a0) := hiff.mp hZ
    have s13 : packPlanFr [88, 89, 90, 91, 92, 93, 94] 0 0 w1 w3 :=
      packPlanFr_trans f2 (packPlanFr_of_ge32 g3)
    have hnk_w : nttP + k < 2 ^ w := lt_trans (Nat.add_lt_add_left hk nttP) hnttw
    have hlen_le := packPlanNonTTIdxList_length_le cf hd_pos P k
    have hcnt_w : (packPlanNonTTIdxList cf hd_pos P k).length + 1 < 2 ^ w :=
      lt_of_le_of_lt (Nat.add_le_add_right hlen_le 1)
        (lt_of_le_of_lt hk (lt_of_le_of_lt (Nat.le_add_left _ nttP) hnttw))
    have hN3 := ppl_keep_empty s13 (by decide) rfl (ppl_keep_ge hfr hntt300 (by decide) rfl hNttR)
    have hi3 := ppl_keep_empty s13 (by decide) rfl hi
    have hc3 := ppl_keep_empty s13 (by decide) rfl hc1
    refine packPlan_seq hw1_le hw3
      (packPlan_sAddVV hw hw3 packPlanROldToNtt dvI 243 (by decide) (by decide) (by decide)
        hN3 hi3 hnk_w hc3) fun w4 hw4 ⟨v4, f4⟩ => ?_
    have hnk300 : 300 ≤ nttP + k := le_trans hntt300 (Nat.le_add_right _ _)
    refine packPlan_mono le_rfl
      (packPlan_aAddC hw hw4 243 243 1 (by decide)
        (ppl_keep_addr f4 hnk300 (by decide) hc3) hcnt_w) fun w5 _ ⟨v5, f5⟩ => ?_
    have hstep : packPlanNonTTIdxList cf hd_pos P (k + 1) =
        packPlanNonTTIdxList cf hd_pos P k ++ [a0] := by
      dsimp only [packPlanNonTTIdxList]; rw [dif_pos a0.isLt, if_pos hntt]
    refine ⟨packPlan_keep f5 (by decide) (by decide) (ppl_keep_addr f4 hnk300 (by decide) hi3),
      packPlan_keep f5 (by decide) (by decide)
        (ppl_keep_addr f4 hnk300 (by decide) (ppl_keep_empty s13 (by decide) rfl hib)),
      by rw [hstep, List.length_append, List.length_singleton]; exact v5,
      packPlan_keep f5 (by decide) (by decide)
        (ppl_keep_addr f4 hnk300 (by decide) (ppl_keep_empty s13 (by decide) rfl hm1)),
      ?_, ?_⟩
    · intro j hj
      set Lk := packPlanNonTTIdxList cf hd_pos P k
      have hj' : j < Lk.length + 1 := by
        simpa only [hstep, List.length_append, List.length_singleton] using hj
      by_cases hlt : j < Lk.length
      · simp only [hstep, List.getElem_append_left hlt]
        have hvlt : (Lk[j]'hlt).val < k :=
          ppl_nonTTIdxList_mem_lt cf hd_pos P k _ (List.getElem_mem hlt)
        have haddr300 : 300 ≤ nttP + (Lk[j]'hlt).val := le_trans hntt300 (Nat.le_add_right _ _)
        exact packPlan_keepH f5 (by decide) haddr300
          ((f4 _ (le_trans (by decide) haddr300) (by omega)).trans
            (ppl_keepH_empty s13 rfl haddr300 (hprev j hlt)))
      · have heq : j = Lk.length := by omega
        subst heq
        simp only [hstep, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
        exact packPlan_keepH f5 (by decide) hnk300 v4
    · exact packPlan_fr_cons_reg
        (packPlan_fr_cons_addr
          (packPlanFr_trans
            (packPlanFr_widen rfl le_rfl (Nat.add_le_add_left (Nat.le_succ k) nttP) hfr)
            (packPlanFr_widen_empty rfl s13))
          (Nat.le_add_right _ _) (Nat.add_lt_add_left (Nat.lt_succ_self k) nttP) f4) rfl f5
  · have htt : ¬ ¬ P.thickThick (canonArcEquiv cf hd_pos a0) := fun hn => hNZ (hiff.mpr hn)
    have s13 : packPlanFr [88, 89, 90, 91, 92, 93, 94] 0 0 w1 w3 :=
      packPlanFr_trans f2 (packPlanFr_of_ge32 g3)
    have hstep : packPlanNonTTIdxList cf hd_pos P (k + 1) =
        packPlanNonTTIdxList cf hd_pos P k := by
      dsimp only [packPlanNonTTIdxList]; rw [dif_pos a0.isLt, if_neg htt]
    refine packPlan_cost (Nat.zero_le _) (packPlan_nop hw3 ?_)
    refine ⟨ppl_keep_empty s13 (by decide) rfl hi,
      ppl_keep_empty s13 (by decide) rfl hib,
      by rw [hstep]; exact ppl_keep_empty s13 (by decide) rfl hc1,
      ppl_keep_empty s13 (by decide) rfl hm1,
      fun j hj => by
        simp only [hstep] at hj ⊢
        exact ppl_keepH_empty s13 rfl (le_trans hntt300 (Nat.le_add_right _ _)) (hprev j hj),
      packPlanFr_trans
        (packPlanFr_widen rfl le_rfl (Nat.add_le_add_left (Nat.le_succ k) nttP) hfr)
        (packPlanFr_widen_empty rfl s13)⟩

end PackPlanPhase2

/-! ### §3: Phase 3 (Piece Pass: `oldToGam`, `nttToGam`, `gamToCd`, `aArr`, `supArcs`) -/

section PackPlanPhase3

/-- Register holding site `v₀ : Fin 6` during `packPlanHPhase3WritePiece`. -/
def packPlanSiteReg : Fin 6 → ℕ := ![243, 244, 245, 246, 247, 248]

/-- Register holding demand width `i : Fin 2` during `packPlanHPhase3WritePiece`. -/
def packPlanDemReg : Fin 2 → ℕ := ![249, 250]

private lemma ppl_siteReg_ok (v : Fin 6) :
    32 ≤ packPlanSiteReg v ∧ packPlanSiteReg v < 300 ∧ packPlanSiteReg v ≠ 95 := by
  fin_cases v <;> decide

private lemma ppl_demReg_ok (i : Fin 2) :
    32 ≤ packPlanDemReg i ∧ packPlanDemReg i < 300 ∧ packPlanDemReg i ≠ 95 := by
  fin_cases i <;> decide

/-- Compile-time `aArr` item list in `iIdx six_site_net` order (length 2). -/
noncomputable def packPlanAArrItems : List (ℕ ⊕ ℕ) :=
  (List.finRange 2).map fun i =>
    Sum.inr (packPlanDemReg ((iIdx six_site_net).symm (Fin.cast packPlan_six_cardI.symm i)))

/-- Source/destination site-register item for `e : Fin 8` in `eIdx six_site_net` order. -/
noncomputable def packPlanSupSrcItem (e : Fin 8) : ℕ ⊕ ℕ :=
  Sum.inr (packPlanSiteReg
    (six_site_net.supSrc ((eIdx six_site_net).symm (Fin.cast packPlan_six_cardE.symm e))))

noncomputable def packPlanSupDstItem (e : Fin 8) : ℕ ⊕ ℕ :=
  Sum.inr (packPlanSiteReg
    (six_site_net.supDst ((eIdx six_site_net).symm (Fin.cast packPlan_six_cardE.symm e))))

/-- Compile-time `supArcs` item list in `eIdx six_site_net` order (length 16). -/
noncomputable def packPlanSupArcItems : List (ℕ ⊕ ℕ) :=
  (List.finRange 8).flatMap fun e => [packPlanSupSrcItem e, packPlanSupDstItem e]

private lemma ppl_flatMap_pair_len {α β : Type*} (f g : α → β) :
    ∀ l : List α, (l.flatMap fun a => [f a, g a]).length = 2 * l.length
  | [] => rfl
  | _ :: xs => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil,
      ppl_flatMap_pair_len f g xs]
    omega

private lemma ppl_flatMap_pair_get {α β : Type*} (f g : α → β) :
    ∀ (l : List α) (k : ℕ) (hk : k < l.length),
      let out := l.flatMap fun a => [f a, g a]
      have h0 : 2 * k < out.length := by rw [ppl_flatMap_pair_len]; omega
      have h1 : 2 * k + 1 < out.length := by rw [ppl_flatMap_pair_len]; omega
      out[2 * k]'h0 = f (l[k]'hk) ∧ out[2 * k + 1]'h1 = g (l[k]'hk)
  | [], _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, 0, _ => ⟨rfl, rfl⟩
  | _ :: xs, k + 1, hk => by
    have ih := ppl_flatMap_pair_get f g xs k (Nat.lt_of_succ_lt_succ hk)
    dsimp only at ih ⊢
    exact ⟨by simpa [show 2 * (k + 1) = 2 * k + 2 by omega] using ih.1,
      by simpa [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega] using ih.2⟩

private lemma ppl_aArrItems_len : packPlanAArrItems.length = 2 := by
  simp [packPlanAArrItems]

private lemma ppl_supArcItems_len : packPlanSupArcItems.length = 16 := by
  rw [packPlanSupArcItems, ppl_flatMap_pair_len, List.length_finRange]

private lemma ppl_aArrItems_ok {w : ℕ} :
    ∀ it ∈ packPlanAArrItems, Sum.elim (· < 2 ^ w) (fun r => 32 ≤ r ∧ r < 300 ∧ r ≠ 95) it := by
  intro it hit
  simp only [packPlanAArrItems, List.mem_map] at hit
  obtain ⟨i, _, rfl⟩ := hit
  exact ppl_demReg_ok _

private lemma ppl_supArcItems_ok {w : ℕ} :
    ∀ it ∈ packPlanSupArcItems,
      Sum.elim (· < 2 ^ w) (fun r => 32 ≤ r ∧ r < 300 ∧ r ≠ 95) it := by
  intro it hit
  simp only [packPlanSupArcItems, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false] at hit
  rcases hit with ⟨e, _, rfl | rfl⟩ <;> exact ppl_siteReg_ok _

private lemma ppl_aArrItems_wf (K : ℕ) :
    ∀ it ∈ packPlanAArrItems, Sum.elim (· ≤ K) (fun r => 32 ≤ r ∧ r < 300) it := by
  intro it hit
  simp only [packPlanAArrItems, List.mem_map] at hit
  obtain ⟨i, _, rfl⟩ := hit
  exact ⟨(ppl_demReg_ok _).1, (ppl_demReg_ok _).2.1⟩

private lemma ppl_supArcItems_wf (K : ℕ) :
    ∀ it ∈ packPlanSupArcItems, Sum.elim (· ≤ K) (fun r => 32 ≤ r ∧ r < 300) it := by
  intro it hit
  simp only [packPlanSupArcItems, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false] at hit
  rcases hit with ⟨e, _, rfl | rfl⟩ <;> exact ⟨(ppl_siteReg_ok _).1, (ppl_siteReg_ok _).2.1⟩

/-- Pure `cLane` base integer (excluding the low `U` slice). -/
noncomputable def packPlanCLaneBase {G : LaneBaseGraph} (P : LanePackSetup G)
    (β : P.Bundle) : ℕ :=
  vecToNat (P.slotEquiv.symm β.2.1) * 2 ^ (P.m + 2) +
    (vecToNat β.2.2.1 ^^^ vecToNat (P.phi β.1)) * 2 ^ (2 * P.m + 2) +
    vecToNat β.2.2.2 * 2 ^ lanePackBits P.m

private lemma ppl_cLane_nat {G : LaneBaseGraph} (P : LanePackSetup G)
    (β : P.Bundle) (U : Fin (P.m + 2) → ZMod 2) :
    vecToNat (P.cLane β U) = packPlanCLaneBase P β + vecToNat U := by
  unfold LanePackSetup.cLane packPlanCLaneBase
  rw [packPlan_laneEquiv_symm_nat, ppl_vecToNat_add]

private lemma ppl_cLaneBase_lt {G : LaneBaseGraph} (P : LanePackSetup G) (β : P.Bundle) :
    packPlanCLaneBase P β < 2 ^ G.L := by
  have h := ppl_cLane_nat P β 0
  have hlt := vecToNat_lt (P.cLane β 0)
  omega

private lemma ppl_decode_bundle (cf : CanonCfg) {m Lp : ℕ} (hd : cf.G.d = 2 ^ m)
    (hL : cf.G.L = lanePackBits m + Lp)
    (bIdx : Fin (cf.nX * cf.G.d * lanePackJ (2 ^ m) * 2 ^ Lp)) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let β := packBundleEquiv P cf.eX bIdx
    let jlog := Nat.log 2 (lanePackJ (2 ^ m))
    bIdx.val &&& (2 ^ Lp - 1) = vecToNat β.2.2.2 ∧
    (bIdx.val >>> Lp) &&& (lanePackJ (2 ^ m) - 1) = vecToNat β.2.2.1 ∧
    ((bIdx.val >>> Lp) >>> jlog) &&& (2 ^ m - 1) = β.2.1.val ∧
    ((bIdx.val >>> Lp) >>> jlog) >>> m = (cf.eX.symm β.1).val := by
  intro P β jlog
  have hJp : lanePackJ (2 ^ m) = 2 ^ jlog := packColor_lanePackJ_eq_pow (2 ^ m)
  have hb : bIdx.val = (((cf.eX.symm β.1).val * 2 ^ m + β.2.1.val) * 2 ^ jlog +
      vecToNat β.2.2.1) * 2 ^ Lp + vecToNat β.2.2.2 := by
    have h1 := packPlan_bundleEquiv_symm P cf.eX β
    rw [(packBundleEquiv P cf.eX).symm_apply_apply bIdx] at h1
    change bIdx.val = (((cf.eX.symm β.1).val * cf.G.d + β.2.1.val) * lanePackJ (2 ^ m) +
      vecToNat β.2.2.1) * 2 ^ Lp + vecToNat β.2.2.2 at h1
    exact h1.trans (ppl_bnd_arith hd hJp)
  have hg : vecToNat β.2.2.2 < 2 ^ Lp := vecToNat_lt β.2.2.2
  have hj : vecToNat β.2.2.1 < 2 ^ jlog := vecToNat_lt β.2.2.1
  have hh : β.2.1.val < 2 ^ m := β.2.1.isLt.trans_eq hd
  have hJm : lanePackJ (2 ^ m) - 1 = 2 ^ jlog - 1 := congrArg (· - 1) hJp
  rw [hb, hJm, packPlan_mulPow_and _ _ Lp hg, packPlan_mulPow_shr _ _ Lp hg,
    packPlan_mulPow_and _ _ jlog hj, packPlan_mulPow_shr _ _ jlog hj,
    packPlan_mulPow_and _ _ m hh, packPlan_mulPow_shr _ _ m hh]
  exact ⟨rfl, rfl, rfl, rfl⟩

private lemma ppl_piece_apply {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X)
    (bIdx : Fin (nX * G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L'))
    (q : Fin (lanePackQ (2 ^ P.m)))
    (γ : Fin (nX * G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m)))
    (hγ : γ.val = bIdx.val * lanePackQ (2 ^ P.m) + q.val) :
    packPieceEquiv P eX γ = (packBundleEquiv P eX bIdx, q) := by
  apply (packPieceEquiv P eX).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Fin.ext
  rw [packPieceEquiv_symm_val, Equiv.symm_apply_apply, hγ]

private lemma ppl_cdTriple_eq {G : LaneBaseGraph} (P : LanePackSetup G)
    (β : P.Bundle) {x : G.X} (hx : x = β.1) (q : Fin (lanePackQ (2 ^ P.m))) :
    packPlanCdTriple P ((canonCDList P x)[q.val]'(q.isLt.trans_eq (canonCDList_length P x).symm)) =
      packPlanCdTriple P (canonCD P β q) := by
  subst hx
  have hc : ∀ z : P.CDIdx (β.1, canonZeroSlot P, 0, 0),
      @packPlanCdTriple G P (β.1, canonZeroSlot P, 0, 0) z = @packPlanCdTriple G P β z := by
    rintro (⟨_, _⟩ | ⟨_, _⟩) <;> rfl
  exact hc _

private lemma ppl_cdOld_arcIdx (cf : CanonCfg) (hd_pos : 0 < cf.G.d)
    (P : LanePackSetup cf.G) (β : P.Bundle) (q : Fin (lanePackQ (2 ^ P.m))) :
    let t := packPlanCdTriple P (canonCD P β q)
    let cB := packPlanCLaneBase P β
    cB + t.2.1 < 2 ^ cf.G.L ∧
    ∃ hh : t.2.2 < cf.G.d,
      (t.1 = 0 →
        ((cf.eX.symm β.1).val * 2 ^ cf.G.L + (cB + t.2.1)) * cf.G.d + t.2.2 =
          ((canonArcEquiv cf hd_pos).symm (canonCdOld P (β, q))).val) ∧
      (t.1 ≠ 0 →
        let bh := cf.G.inBase β.1 ⟨t.2.2, hh⟩
        (cB + t.2.1) ^^^ vecToNat (cf.G.displ bh) < 2 ^ cf.G.L ∧
        ((cf.eX.symm bh.1).val * 2 ^ cf.G.L +
            ((cB + t.2.1) ^^^ vecToNat (cf.G.displ bh))) * cf.G.d + bh.2.val =
          ((canonArcEquiv cf hd_pos).symm (canonCdOld P (β, q))).val) := by
  intro t cB
  dsimp only [t, canonCdOld]
  cases hcd : canonCD P β q with
  | inl p =>
    rcases p with ⟨u, h'⟩
    have hcl : cB + vecToNat u.1 = vecToNat (P.cLane β u.1) := (ppl_cLane_nat P β u.1).symm
    refine ⟨hcl ▸ vecToNat_lt _, h'.isLt, fun _ => ?_, fun hn => absurd rfl hn⟩
    dsimp only [packPlanCdTriple, LanePackSetup.cdArc, LaneBaseGraph.outArc, LanePackSetup.cPos]
    rw [hcl, ← packPlan_canonArcEquiv_symm]
  | inr p =>
    rcases p with ⟨h', u⟩
    have hcl : cB + vecToNat u.1 = vecToNat (P.cLane β u.1) := (ppl_cLane_nat P β u.1).symm
    refine ⟨hcl ▸ vecToNat_lt _, h'.isLt, fun h0 => absurd h0 Nat.one_ne_zero, fun _ => ?_⟩
    dsimp only [packPlanCdTriple, LanePackSetup.cdArc, LaneBaseGraph.inArc, LanePackSetup.cPos]
    have hadd : (cB + vecToNat u.1) ^^^ vecToNat (cf.G.displ (cf.G.inBase β.1 h')) =
        vecToNat (P.cLane β u.1 + cf.G.displ (cf.G.inBase β.1 h')) := by
      rw [hcl, ppl_vecToNat_add]
    refine ⟨hadd ▸ vecToNat_lt _, ?_⟩
    rw [hadd]
    exact (packPlan_canonArcEquiv_symm cf hd_pos _ _ _).symm

/-- Phase 3, step 1 of bundle setup: decodes `dvI = bIdx` into `g=88, j0=89, h0=90, ix=254`. -/
def packPlanHPhase3Dec1 (m : ℕ) : MemStmt :=
  mSeqList
    [ hAssign 91 (eSub (eV packPlanRTwoLp) (eC 1)),
      hAssign 88 (eAnd (eV dvI) (eV 91)),
      hAssign 91 (eShr (eV dvI) (eV packPlanRLp)),
      hAssign 89 (eAnd (eV 91) (eC (lanePackJ (2 ^ m) - 1))),
      hAssign 91 (eShr (eV 91) (eC (Nat.log 2 (lanePackJ (2 ^ m))))),
      hAssign 90 (eAnd (eV 91) (eC (2 ^ m - 1))),
      hAssign 254 (eShr (eV 91) (eC m)) ]

/-- Phase 3, step 2 of bundle setup: sets `255=cLaneBase, 256=gamBase, 257=cdBase`. -/
def packPlanHPhase3Dec2 (m : ℕ) : MemStmt :=
  mSeqList
    [ hAssign 91 (eLoad (eAdd (eV packPlanRSlotInv) (eV 90))),
      hAssign 92 (eLoad (eAdd (eV dvPhiArrPtr) (eV 254))),
      hAssign 89 (eXor (eV 89) (eV 92)),
      hAssign 255 (eShl (eV 91) (eC (m + 2))),
      hAssign 92 (eShl (eV 89) (eC (2 * m + 2))),
      hAssign 255 (eAdd (eV 255) (eV 92)),
      hAssign 92 (eShl (eV 88) (eC (lanePackBits m))),
      hAssign 255 (eAdd (eV 255) (eV 92)),
      hAssign 256 (eMul (eV dvI) (eC (lanePackQ (2 ^ m)))),
      hAssign 92 (eMul (eV 254) (eC (lanePackQ (2 ^ m)))),
      hAssign 257 (eAdd (eV packPlanRCdTbl) (eMul (eV 92) (eC 3))) ]

/-- Phase 3, inner step 1: sets `251=gam` and `95=cA0.symm (canonCdOld γ)`. -/
def packPlanHPhase3FindF (m : ℕ) : MemStmt :=
  mSeqList
    [ hAssign 251 (eAdd (eV 256) (eV dvJ)),
      packPlanHLoad3 95 257 dvJ 88 89 90,
      hAssign 89 (eAdd (eV 255) (eV 89)),
      hIfZero (eV 88)
        (packPlanHArcIdx m 95 254 89 90)
        (mSeqList
          [ packPlanHLoadIn m 91 254 90 92 93 94,
            hAssign 94 (eXor (eV 89) (eV 94)),
            packPlanHArcIdx m 95 92 94 93 ]) ]

/-- Phase 3, inner step 2: writes `oldToGam`, `nttToGam`, `gamToCd`, and sets `252=cdA3`. -/
def packPlanHPhase3WriteMaps : MemStmt :=
  mSeqList
    [ hStore (eAdd (eV packPlanROldToGam) (eV 95)) (eV 251),
      hAssign 88 (eLoad (eAdd (eV packPlanROldToNtt) (eV 95))),
      hStore (eAdd (eV packPlanRNttToGam) (eV 88)) (eV 251),
      hAssign 252 (eAdd (eV packPlanRNumG) (eV 88)),
      hStore (eAdd (eV packPlanRGamToCd) (eV 251)) (eV 252) ]

/-- Phase 3, inner step 3: loads sites/widths from `aTbl` and writes `aArr` and `supArcs`. -/
noncomputable def packPlanHPhase3WritePiece : MemStmt :=
  mSeqList
    [ packPlanHLoad3 95 packPlanRATbl 251 243 244 249,
      packPlanHLoad3 95 packPlanRATbl 252 245 246 250,
      hAssign 247 (eAdd (eV packPlanRNpPos) (eMul (eV 251) (eC 2))),
      hAssign 248 (eAdd (eV 247) (eC 1)),
      hAssign 95 (eAdd (eV packPlanRAArr) (eMul (eV 251) (eC 2))),
      packPlanHWriteItems 95 packPlanAArrItems,
      hAssign 95 (eAdd (eV packPlanRSupArcs) (eMul (eV 251) (eC 16))),
      packPlanHWriteItems 95 packPlanSupArcItems ]

noncomputable def packPlanHPhase3QBody (m : ℕ) : MemStmt :=
  mSeqList [packPlanHPhase3FindF m, packPlanHPhase3WriteMaps, packPlanHPhase3WritePiece]

noncomputable def packPlanHPhase3BBody (m : ℕ) : MemStmt :=
  mSeqList
    [ packPlanHPhase3Dec1 m,
      packPlanHPhase3Dec2 m,
      hForRange dvJ dvJBnd (eC 0) (eC (lanePackQ (2 ^ m))) (packPlanHPhase3QBody m) ]

/-- Phase 3: fills `aArr`, `supArcs`, `oldToGam`, `nttToGam`, and `gamToCd`. -/
noncomputable def packPlanHPhase3 (m : ℕ) : MemStmt :=
  hForRange dvI dvIBnd (eC 0) (eV packPlanRNumB) (packPlanHPhase3BBody m)

def packPlanPhase3QCost (w : ℕ) : ℕ := 462 * w + 8540
def packPlanPhase3BCost (m w : ℕ) : ℕ :=
  198 * w + 2496 + lanePackQ (2 ^ m) * (462 * w + 8714)
def packPlanPhase3Cost (nX Lp m w : ℕ) : ℕ :=
  packPlanNumB nX Lp m * (packPlanPhase3BCost m w + 174) + 126

lemma packPlanHPhase3QBody_wf {K m : ℕ} (hJ : lanePackJ (2 ^ m) ≤ K) :
    packPlanWF K (packPlanHPhase3QBody m) := by
  obtain ⟨h16, _, _, _, _, hsh, _⟩ := packPlan_param_lt_J m
  have hF : packPlanWF K (packPlanHPhase3FindF m) :=
    packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst]))
    (packPlanWF_seq (packPlanHLoad3_wf (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst]))
      (packPlanWF_ifZero (by simp [HExpr.depth]) rfl (Nat.zero_le K)
        (packPlanHArcIdx_wf (by omega) (by decide) (by decide) (by decide) (by decide))
        (packPlanWF_seq (packPlanHLoadIn_wf (by omega) (by omega) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide))
          (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
              (by simp [HExpr.maxConst]))
            (packPlanHArcIdx_wf (by omega) (by decide) (by decide) (by decide) (by decide)))))))
  have hM : packPlanWF K packPlanHPhase3WriteMaps :=
    packPlanWF_seq (packPlanWF_store (by simp [HExpr.depth]) (by simp [HExpr.depth]) rfl rfl
        (by simp [HExpr.maxConst]) (Nat.zero_le K))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst]))
    (packPlanWF_seq (packPlanWF_store (by simp [HExpr.depth]) (by simp [HExpr.depth]) rfl rfl
        (by simp [HExpr.maxConst]) (Nat.zero_le K))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst]))
      (packPlanWF_store (by simp [HExpr.depth]) (by simp [HExpr.depth]) rfl rfl
        (by simp [HExpr.maxConst]) (Nat.zero_le K)))))
  have hP : packPlanWF K packPlanHPhase3WritePiece :=
    packPlanWF_seq (packPlanHLoad3_wf (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
    (packPlanWF_seq (packPlanHLoad3_wf (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
    (packPlanWF_seq (packPlanHWriteItems_wf (by omega) (by decide) _ (ppl_aArrItems_wf K))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
      (packPlanHWriteItems_wf (by omega) (by decide) _ (ppl_supArcItems_wf K))))))))
  exact packPlanWF_seq hF (packPlanWF_seq hM hP)

lemma packPlanHPhase3BBody_wf {K m : ℕ} (hJ : lanePackJ (2 ^ m) ≤ K) :
    packPlanWF K (packPlanHPhase3BBody m) := by
  obtain ⟨h16, h2m, _, hQ, hbits, hsh, hjl⟩ := packPlan_param_lt_J m
  have hD1 : packPlanWF K (packPlanHPhase3Dec1 m) :=
    packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst]))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst]))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
      (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst]; omega)))))))
  have hD2 : packPlanWF K (packPlanHPhase3Dec2 m) :=
    packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst]))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst]))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst]))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst]))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst]))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
      (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega)))))))))))
  exact packPlanWF_seq hD1 (packPlanWF_seq hD2
    (packPlanWF_for (by omega) (by decide) (by decide) (by simp [HExpr.depth])
      (by simp [HExpr.depth]) rfl rfl (Nat.zero_le K) (by simp [HExpr.maxConst]; omega)
      (packPlanHPhase3QBody_wf hJ)))

lemma packPlanHPhase3_wf {K m : ℕ} (hJ : lanePackJ (2 ^ m) ≤ K) :
    packPlanWF K (packPlanHPhase3 m) := by
  have h16 := (packPlan_param_lt_J m).1
  exact packPlanWF_for (by omega) (by decide) (by decide) (by simp [HExpr.depth])
    (by simp [HExpr.depth]) rfl rfl (Nat.zero_le K) (Nat.zero_le K) (packPlanHPhase3BBody_wf hJ)

private lemma ppl_phase3_dec1 {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) {m Lp bv : ℕ}
    (hLpw : Lp < w) (hjlw : Nat.log 2 (lanePackJ (2 ^ m)) < w) (hmw : m < w)
    (hJw : lanePackJ (2 ^ m) < 2 ^ w) (h2mw : 2 ^ m < 2 ^ w)
    (hI : wm dvI = bv) (hLpR : wm packPlanRLp = Lp) (h2LpR : wm packPlanRTwoLp = 2 ^ Lp) :
    let jlog := Nat.log 2 (lanePackJ (2 ^ m))
    packPlanRuns w R A u Dc (packPlanHPhase3Dec1 m) wm om 840
      (fun w' => w' 88 = bv &&& (2 ^ Lp - 1) ∧
        w' 89 = (bv >>> Lp) &&& (lanePackJ (2 ^ m) - 1) ∧
        w' 90 = ((bv >>> Lp) >>> jlog) &&& (2 ^ m - 1) ∧
        w' 254 = ((bv >>> Lp) >>> jlog) >>> m ∧
        packPlanFr [88, 89, 90, 91, 254] 0 0 wm w') := by
  intro jlog
  have hw1_le : 1 ≤ w := le_trans (by decide) hw
  let cl : List ℕ := [88, 89, 90, 91, 254]
  dsimp only [packPlanHPhase3Dec1, mSeqList]
  refine packPlan_cost (c1 := 120 + (120 + (120 + (120 + (120 + (120 + 120))))))
    (le_of_eq (by ring)) ?_
  refine packPlan_seq hw1_le hwm
    (packPlan_aSubC hw hwm 91 packPlanRTwoLp 1 (by decide) h2LpR Nat.one_le_two_pow)
    fun w1 hw1 ⟨v1, f1⟩ => ?_
  refine packPlan_seq hw1_le hw1
    (packPlan_aAndV hw hw1 88 dvI 91 (by decide) (by decide)
      (packPlan_keep f1 (by decide) (by decide) hI) v1) fun w2 hw2 ⟨v2, f2⟩ => ?_
  have s2 : packPlanFr cl 0 0 wm w2 :=
    packPlan_fr_cons_reg (packPlanFr_of_reg rfl f1) rfl f2
  refine packPlan_seq hw1_le hw2
    (packPlan_aShrV hw hw2 91 dvI packPlanRLp (by decide) (by decide)
      (ppl_keep_empty s2 (by decide) rfl hI) (ppl_keep_empty s2 (by decide) rfl hLpR) hLpw)
    fun w3 hw3 ⟨v3, f3⟩ => ?_
  refine packPlan_seq hw1_le hw3
    (packPlan_aAndC hw hw3 89 91 (lanePackJ (2 ^ m) - 1) (by decide) v3
      (lt_of_le_of_lt (Nat.sub_le _ _) hJw)) fun w4 hw4 ⟨v4, f4⟩ => ?_
  refine packPlan_seq hw1_le hw4
    (packPlan_aShrC hw hw4 91 91 jlog (by decide)
      (packPlan_keep f4 (by decide) (by decide) v3) hjlw) fun w5 hw5 ⟨v5, f5⟩ => ?_
  refine packPlan_seq hw1_le hw5
    (packPlan_aAndC hw hw5 90 91 (2 ^ m - 1) (by decide) v5
      (lt_of_le_of_lt (Nat.sub_le _ _) h2mw)) fun w6 hw6 ⟨v6, f6⟩ => ?_
  refine packPlan_mono le_rfl
    (packPlan_aShrC hw hw6 254 91 m (by decide)
      (packPlan_keep f6 (by decide) (by decide) v5) hmw) fun w7 _ ⟨v7, f7⟩ => ?_
  refine ⟨packPlan_keep f7 (by decide) (by decide) (packPlan_keep f6 (by decide) (by decide)
      (packPlan_keep f5 (by decide) (by decide) (packPlan_keep f4 (by decide) (by decide)
        (packPlan_keep f3 (by decide) (by decide) v2)))),
    packPlan_keep f7 (by decide) (by decide) (packPlan_keep f6 (by decide) (by decide)
      (packPlan_keep f5 (by decide) (by decide) v4)),
    packPlan_keep f7 (by decide) (by decide) v6, v7,
    packPlan_fr_cons_reg (packPlan_fr_cons_reg (packPlan_fr_cons_reg (packPlan_fr_cons_reg
      (packPlan_fr_cons_reg s2 rfl f3) rfl f4) rfl f5) rfl f6) rfl f7⟩

private lemma ppl_phase3_dec2 {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w)
    {m bv gv jv hv ixv sv pv slotInvP phiP cdP : ℕ}
    (hm2w : m + 2 < w) (h2m2w : 2 * m + 2 < w) (hbw : lanePackBits m < w)
    (hQh : lanePackQ (2 ^ m) < 2 ^ (w - 1))
    (hsi300 : 300 ≤ slotInvP) (hsiw : slotInvP + hv < 2 ^ w)
    (hph300 : 300 ≤ phiP) (hphw : phiP + ixv < 2 ^ w)
    (hcBw : sv * 2 ^ (m + 2) + (jv ^^^ pv) * 2 ^ (2 * m + 2) +
      gv * 2 ^ lanePackBits m < 2 ^ w)
    (hbQw : bv * lanePackQ (2 ^ m) < 2 ^ w)
    (hcdw : cdP + 3 * (ixv * lanePackQ (2 ^ m)) < 2 ^ w)
    (hI : wm dvI = bv) (hG : wm 88 = gv) (hJ : wm 89 = jv) (hH : wm 90 = hv)
    (hX : wm 254 = ixv) (hSIR : wm packPlanRSlotInv = slotInvP)
    (hPhiR : wm dvPhiArrPtr = phiP) (hCdR : wm packPlanRCdTbl = cdP)
    (hmS : wm (slotInvP + hv) = sv) (hmP : wm (phiP + ixv) = pv) :
    packPlanRuns w R A u Dc (packPlanHPhase3Dec2 m) wm om (198 * w + 1530)
      (fun w' =>
        w' 255 = sv * 2 ^ (m + 2) + (jv ^^^ pv) * 2 ^ (2 * m + 2) + gv * 2 ^ lanePackBits m ∧
        w' 256 = bv * lanePackQ (2 ^ m) ∧
        w' 257 = cdP + 3 * (ixv * lanePackQ (2 ^ m)) ∧
        packPlanFr [89, 91, 92, 255, 256, 257] 0 0 wm w') := by
  have hw1_le : 1 ≤ w := le_trans (by decide) hw
  have ht1 : sv * 2 ^ (m + 2) < 2 ^ w :=
    lt_of_le_of_lt (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hcBw
  have ht2 : (jv ^^^ pv) * 2 ^ (2 * m + 2) < 2 ^ w :=
    lt_of_le_of_lt (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) hcBw
  have ht12 : sv * 2 ^ (m + 2) + (jv ^^^ pv) * 2 ^ (2 * m + 2) < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_add_right _ _) hcBw
  have ht3 : gv * 2 ^ lanePackBits m < 2 ^ w := lt_of_le_of_lt (Nat.le_add_left _ _) hcBw
  have hxQw : ixv * lanePackQ (2 ^ m) < 2 ^ w := by
    have : ixv * lanePackQ (2 ^ m) ≤ 3 * (ixv * lanePackQ (2 ^ m)) :=
      Nat.le_mul_of_pos_left _ (by decide)
    exact lt_of_le_of_lt (le_trans this (Nat.le_add_left _ cdP)) hcdw
  let cl : List ℕ := [89, 91, 92, 255, 256, 257]
  dsimp only [packPlanHPhase3Dec2, mSeqList]
  refine packPlan_cost
    (c1 := 150 + (150 + (120 + (120 + (120 + (120 + (120 + (120 +
      ((66 * w + 150) + ((66 * w + 150) + (66 * w + 210))))))))))) (le_of_eq (by ring)) ?_
  refine packPlan_seq hw1_le hwm
    (packPlan_aLoadAddV hw hwm 91 packPlanRSlotInv 90 (by decide) (by decide) hSIR hH
      (le_trans (by decide) (le_trans hsi300 (Nat.le_add_right _ _))) hsiw hmS)
    fun w1 hw1 ⟨v1, f1⟩ => ?_
  have s1 : packPlanFr cl 0 0 wm w1 := packPlanFr_of_reg rfl f1
  refine packPlan_seq hw1_le hw1
    (packPlan_aLoadAddV hw hw1 92 dvPhiArrPtr 254 (by decide) (by decide)
      (ppl_keep_empty s1 (by decide) rfl hPhiR) (ppl_keep_empty s1 (by decide) rfl hX)
      (le_trans (by decide) (le_trans hph300 (Nat.le_add_right _ _))) hphw
      (ppl_keepH_empty s1 rfl (le_trans hph300 (Nat.le_add_right _ _)) hmP))
    fun w2 hw2 ⟨v2, f2⟩ => ?_
  have s2 := packPlan_fr_cons_reg s1 rfl f2
  refine packPlan_seq hw1_le hw2
    (packPlan_aXorV hw hw2 89 89 92 (by decide) (by decide)
      (packPlan_keep f2 (by decide) (by decide) (packPlan_keep f1 (by decide) (by decide) hJ)) v2)
    fun w3 hw3 ⟨v3, f3⟩ => ?_
  have s3 := packPlan_fr_cons_reg s2 rfl f3
  refine packPlan_seq hw1_le hw3
    (packPlan_aShlC hw hw3 255 91 (m + 2) (by decide)
      (packPlan_keep f3 (by decide) (by decide) (packPlan_keep f2 (by decide) (by decide) v1))
      hm2w ht1) fun w4 hw4 ⟨v4, f4⟩ => ?_
  have s4 := packPlan_fr_cons_reg s3 rfl f4
  refine packPlan_seq hw1_le hw4
    (packPlan_aShlC hw hw4 92 89 (2 * m + 2) (by decide)
      (packPlan_keep f4 (by decide) (by decide) v3) h2m2w ht2) fun w5 hw5 ⟨v5, f5⟩ => ?_
  have s5 := packPlan_fr_cons_reg s4 rfl f5
  refine packPlan_seq hw1_le hw5
    (packPlan_aAddV hw hw5 255 255 92 (by decide) (by decide)
      (packPlan_keep f5 (by decide) (by decide) v4) v5 ht12) fun w6 hw6 ⟨v6, f6⟩ => ?_
  have s6 := packPlan_fr_cons_reg s5 rfl f6
  refine packPlan_seq hw1_le hw6
    (packPlan_aShlC hw hw6 92 88 (lanePackBits m) (by decide)
      (ppl_keep_empty s6 (by decide) rfl hG) hbw ht3) fun w7 hw7 ⟨v7, f7⟩ => ?_
  have s7 := packPlan_fr_cons_reg s6 rfl f7
  refine packPlan_seq hw1_le hw7
    (packPlan_aAddV hw hw7 255 255 92 (by decide) (by decide)
      (packPlan_keep f7 (by decide) (by decide) v6) v7 hcBw) fun w8 hw8 ⟨v8, f8⟩ => ?_
  have s8 := packPlan_fr_cons_reg s7 rfl f8
  refine packPlan_seq hw1_le hw8
    (packPlan_aMulC hw hw8 256 dvI (lanePackQ (2 ^ m)) (by decide)
      (ppl_keep_empty s8 (by decide) rfl hI) hQh hbQw) fun w9 hw9 ⟨v9, f9⟩ => ?_
  have s9 := packPlan_fr_cons_reg s8 rfl f9
  refine packPlan_seq hw1_le hw9
    (packPlan_aMulC hw hw9 92 254 (lanePackQ (2 ^ m)) (by decide)
      (ppl_keep_empty s9 (by decide) rfl hX) hQh hxQw) fun w10 hw10 ⟨v10, f10⟩ => ?_
  have s10 := packPlan_fr_cons_reg s9 rfl f10
  refine packPlan_mono le_rfl
    (packPlan_aAddMulC hw hw10 257 packPlanRCdTbl 92 3 (by decide) (by decide)
      (ppl_keep_empty s10 (by decide) rfl hCdR) v10 (by decide) hcdw) fun w11 _ ⟨v11, f11⟩ => ?_
  exact ⟨packPlan_keep f11 (by decide) (by decide) (packPlan_keep f10 (by decide) (by decide)
      (packPlan_keep f9 (by decide) (by decide) v8)),
    packPlan_keep f11 (by decide) (by decide) (packPlan_keep f10 (by decide) (by decide) v9),
    v11, packPlan_fr_cons_reg s10 rfl f11⟩

private lemma ppl_phase3_findF {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w)
    (cf : CanonCfg) {m Lp : ℕ} (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + Lp)
    (hd_pos : 0 < cf.G.d)
    (β : (canonPackSetup cf.G hd hL cf.eX).Bundle) (q : Fin (lanePackQ (2 ^ m)))
    {graphP cdP gamBase : ℕ}
    (hLw : lanePackBits m + Lp < w) (hmw : m < w)
    (h2Lw : 2 ^ (lanePackBits m + Lp) < 2 ^ w)
    (hAw : cf.nX * 2 ^ (lanePackBits m + Lp) * 2 ^ m < 2 ^ w)
    (hgamw : gamBase + q.val < 2 ^ w)
    (hg300 : 300 ≤ graphP) (hGw : graphP + 6 * (cf.nX * 2 ^ m) < 2 ^ w)
    (hcd300 : 300 ≤ cdP) (hcdw : cdP + 3 * (cf.nX * lanePackQ (2 ^ m)) < 2 ^ w)
    (hLR : wm dvCurL = lanePackBits m + Lp) (hGr : wm dvCurGraph = graphP)
    (hJ : wm dvJ = q.val) (hX : wm 254 = (cf.eX.symm β.1).val)
    (hCB : wm 255 = packPlanCLaneBase (canonPackSetup cf.G hd hL cf.eX) β)
    (hGB : wm 256 = gamBase)
    (hCDB : wm 257 = cdP + 3 * ((cf.eX.symm β.1).val * lanePackQ (2 ^ m)))
    (hGT : PackGraphTblMem wm graphP cf)
    (hCd : PackPlanCdMem wm cdP cf (canonPackSetup cf.G hd hL cf.eX)) :
    let P := canonPackSetup cf.G hd hL cf.eX
    packPlanRuns w R A u Dc (packPlanHPhase3FindF m) wm om (132 * w + 2330)
      (fun w' => w' 251 = gamBase + q.val ∧
        w' 95 = ((canonArcEquiv cf hd_pos).symm (canonCdOld P (β, q))).val ∧
        packPlanFr [88, 89, 90, 91, 92, 93, 94, 95, 251] 0 0 wm w') := by
  intro P
  have hw1_le : 1 ≤ w := le_trans (by decide) hw
  let ix := cf.eX.symm β.1
  let t := packPlanCdTriple P (canonCD P β q)
  obtain ⟨hc0, hc1, hc2⟩ := hCd ix q
  have hteq : packPlanCdTriple P
      ((canonCDList P (cf.eX ix))[q.val]'(q.isLt.trans_eq (canonCDList_length P _).symm)) = t :=
    ppl_cdTriple_eq P β (cf.eX.apply_symm_apply β.1) q
  rw [hteq] at hc0 hc1 hc2
  have hixq : ix.val * lanePackQ (2 ^ m) + q.val < cf.nX * lanePackQ (2 ^ m) :=
    packPlan_mulAdd_lt ix.isLt q.isLt
  have hcd_end : cdP + 3 * (ix.val * lanePackQ (2 ^ m)) + 3 * q.val + 2 < 2 ^ w := by
    have : 3 * (ix.val * lanePackQ (2 ^ m)) + 3 * q.val + 2 ≤
        3 * (cf.nX * lanePackQ (2 ^ m)) := by omega
    exact lt_of_le_of_lt (by omega) hcdw
  obtain ⟨hcl_lt, hh_lt, hcase0, hcase1⟩ := ppl_cdOld_arcIdx cf hd_pos P β q
  have hcl_lt' : packPlanCLaneBase P β + t.2.1 < 2 ^ (lanePackBits m + Lp) :=
    hcl_lt.trans_eq (by rw [hL])
  have hh_lt' : t.2.2 < 2 ^ m := hh_lt.trans_eq hd
  let cl : List ℕ := [88, 89, 90, 91, 92, 93, 94, 95, 251]
  dsimp only [packPlanHPhase3FindF, mSeqList]
  refine packPlan_cost
    (c1 := 120 + ((66 * w + 570) + (120 + (50 + (66 * w + 1470))))) (le_of_eq (by ring)) ?_
  refine packPlan_seq hw1_le hwm
    (packPlan_aAddV hw hwm 251 256 dvJ (by decide) (by decide) hGB hJ hgamw)
    fun w1 hw1 ⟨v1, f1⟩ => ?_
  have s1 : packPlanFr cl 0 0 wm w1 := packPlanFr_of_reg rfl f1
  have hcb300 : 300 ≤ cdP + 3 * (ix.val * lanePackQ (2 ^ m)) :=
    le_trans hcd300 (Nat.le_add_right _ _)
  refine packPlan_seq hw1_le hw1
    (ppl_load3 hw hw1 95 257 dvJ 88 89 90 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hcb300 hcd_end (ppl_keep_empty s1 (by decide) rfl hCDB)
      (ppl_keep_empty s1 (by decide) rfl hJ)
      (ppl_keepH_empty s1 rfl (le_trans hcb300 (Nat.le_add_right _ _)) hc0)
      (ppl_keepH_empty s1 rfl (le_trans hcb300 (le_trans (Nat.le_add_right _ _)
        (Nat.le_add_right _ _))) hc1)
      (ppl_keepH_empty s1 rfl (le_trans hcb300 (le_trans (Nat.le_add_right _ _)
        (Nat.le_add_right _ _))) hc2)) fun w2 hw2 ⟨vt, vu, vh, f2⟩ => ?_
  have s2 : packPlanFr cl 0 0 wm w2 := packPlanFr_trans s1 (packPlanFr_widen_empty rfl f2)
  refine packPlan_seq hw1_le hw2
    (packPlan_aAddV hw hw2 89 255 89 (by decide) (by decide)
      (ppl_keep_empty s2 (by decide) rfl hCB) vu (lt_trans hcl_lt' h2Lw))
    fun w3 hw3 ⟨vcl, f3⟩ => ?_
  have s3 := packPlan_fr_cons_reg s2 rfl f3
  have v1_3 : w3 251 = gamBase + q.val :=
    packPlan_keep f3 (by decide) (by decide) (ppl_keep_empty f2 (by decide) rfl v1)
  have vh_3 : w3 90 = t.2.2 := packPlan_keep f3 (by decide) (by decide) vh
  refine packPlan_ifV hw hw3 (by decide) (packPlan_keep f3 (by decide) (by decide) vt)
    (fun h0 w4 hw4 g4 => ?_) (fun hn0 w4 hw4 g4 => ?_)
  · have s4 := packPlanFr_trans s3 (packPlanFr_of_ge32 g4)
    refine packPlan_mono (c1 := 480) (by omega)
      (packPlan_arcIdx hw hw4 m 95 254 89 90 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) hLw hmw ix.isLt hcl_lt' hh_lt' hAw
        (ppl_keep_empty s4 (by decide) rfl hLR) (ppl_keep_empty s4 (by decide) rfl hX)
        ((g4 89 (by decide)).trans vcl) ((g4 90 (by decide)).trans vh_3))
      fun w5 _ ⟨vf, f5⟩ => ?_
    have heq := hcase0 h0
    exact ⟨packPlan_keep f5 (by decide) (by decide) ((g4 251 (by decide)).trans v1_3),
      vf.trans ((ppl_arc_arith hL hd).symm.trans heq), packPlan_fr_cons_reg s4 rfl f5⟩
  · have s4 := packPlanFr_trans s3 (packPlanFr_of_ge32 g4)
    let h' : Fin cf.G.d := ⟨t.2.2, hh_lt⟩
    let bh := cf.G.inBase β.1 h'
    obtain ⟨hxor_lt, heq⟩ := hcase1 hn0
    have hxor_lt' : (packPlanCLaneBase P β + t.2.1) ^^^ vecToNat (cf.G.displ bh) <
        2 ^ (lanePackBits m + Lp) := hxor_lt.trans_eq (by rw [hL])
    obtain ⟨_, _, _, hg3, hg4, hg5⟩ := hGT ix h'
    have hent_eq : graphP + 6 * (ix.val * cf.G.d + h'.val) =
        graphP + 6 * (ix.val * 2 ^ m + t.2.2) := by dsimp only [h']; rw [hd]
    rw [hent_eq, cf.eX.apply_symm_apply] at hg3 hg4 hg5
    have hg5' : wm (graphP + 6 * (ix.val * 2 ^ m + t.2.2) + 5) = vecToNat (cf.G.displ bh) := hg5
    have he300 : 300 ≤ graphP + 6 * (ix.val * 2 ^ m + t.2.2) :=
      le_trans hg300 (Nat.le_add_right _ _)
    refine packPlan_cost (c1 := (66 * w + 870) + (120 + 480)) (le_of_eq (by ring)) ?_
    refine packPlan_seq hw1_le hw4
      (ppl_loadIn hw hw4 m 91 254 90 92 93 94 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hmw ix.isLt hh_lt' hg300 hGw
        (ppl_keep_empty s4 (by decide) rfl hGr) (ppl_keep_empty s4 (by decide) rfl hX)
        ((g4 90 (by decide)).trans vh_3)
        (ppl_keepH_empty s4 rfl (le_trans he300 (Nat.le_add_right _ _)) hg3)
        (ppl_keepH_empty s4 rfl (le_trans he300 (Nat.le_add_right _ _)) hg4)
        (ppl_keepH_empty s4 rfl (le_trans he300 (Nat.le_add_right _ _)) hg5'))
      fun w5 hw5 ⟨vx, vrh, vd, f5⟩ => ?_
    have s5 := packPlanFr_trans s4 (packPlanFr_widen_empty rfl f5)
    refine packPlan_seq hw1_le hw5
      (packPlan_aXorV hw hw5 94 89 94 (by decide) (by decide)
        (ppl_keep_empty f5 (by decide) rfl ((g4 89 (by decide)).trans vcl)) vd)
      fun w6 hw6 ⟨vfl, f6⟩ => ?_
    have s6 := packPlan_fr_cons_reg s5 rfl f6
    refine packPlan_mono le_rfl
      (packPlan_arcIdx hw hw6 m 95 92 94 93 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) hLw hmw (cf.eX.symm bh.1).isLt hxor_lt' (bh.2.isLt.trans_eq hd)
        hAw (ppl_keep_empty s6 (by decide) rfl hLR)
        (packPlan_keep f6 (by decide) (by decide) vx) vfl
        (packPlan_keep f6 (by decide) (by decide) vrh))
      fun w7 _ ⟨vf, f7⟩ => ?_
    exact ⟨packPlan_keep f7 (by decide) (by decide) (packPlan_keep f6 (by decide) (by decide)
        (ppl_keep_empty f5 (by decide) rfl ((g4 251 (by decide)).trans v1_3))),
      vf.trans ((ppl_arc_arith hL hd).symm.trans heq), packPlan_fr_cons_reg s6 rfl f7⟩

private lemma ppl_phase3_writeMaps {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (pt : PackPlanPtrs)
    {gam fIdx ntt : ℕ} (h300 : 300 ≤ pt.hp0) (hpoolw : pt.pool < 2 ^ w)
    (hgam : gam < packPlanNumG pt.nX pt.Lp pt.m)
    (hf : fIdx < packPlanNumA0 pt.nX pt.Lp pt.m)
    (hntt : ntt < packPlanNumG pt.nX pt.Lp pt.m)
    (hG : wm 251 = gam) (hF : wm 95 = fIdx)
    (hNG : wm packPlanRNumG = packPlanNumG pt.nX pt.Lp pt.m)
    (hON : wm packPlanROldToNtt = pt.oldToNtt)
    (hOG : wm packPlanROldToGam = pt.oldToGam)
    (hNT : wm packPlanRNttToGam = pt.nttToGam)
    (hGC : wm packPlanRGamToCd = pt.gamToCd)
    (hmN : wm (pt.oldToNtt + fIdx) = ntt) :
    let a1 := pt.oldToGam + fIdx
    let a2 := pt.nttToGam + ntt
    let a3 := pt.gamToCd + gam
    let cdA3 := packPlanNumG pt.nX pt.Lp pt.m + ntt
    packPlanRuns w R A u Dc packPlanHPhase3WriteMaps wm om 720
      (fun w' => w' 252 = cdA3 ∧ w' a1 = gam ∧ w' a2 = gam ∧ w' a3 = cdA3 ∧
        (∀ x, 300 ≤ x → x ≠ a1 → x ≠ a2 → x ≠ a3 → w' x = wm x) ∧
        packPlanFr [88, 252] pt.oldToGam pt.vertHdr wm w') := by
  intro a1 a2 a3 cdA3
  have hw1_le : 1 ≤ w := le_trans (by decide) hw
  have hc := pt.chain
  have ha1_300 : 300 ≤ a1 := by dsimp only [a1]; omega
  have ha2_300 : 300 ≤ a2 := by dsimp only [a2]; omega
  have ha3_300 : 300 ≤ a3 := by dsimp only [a3]; omega
  have h12 : a1 < a2 := by dsimp only [a1, a2]; omega
  have h23 : a2 < a3 := by dsimp only [a2, a3]; omega
  have h3v : a3 < pt.vertHdr := by dsimp only [a3]; omega
  have hvw : pt.vertHdr < 2 ^ w := by omega
  have hon_lt : pt.oldToNtt + fIdx < a1 := by dsimp only [a1]; omega
  have hon_32 : 32 ≤ pt.oldToNtt + fIdx := by omega
  have hcdw : cdA3 < 2 ^ w := by dsimp only [cdA3]; omega
  have ha1_lo : pt.oldToGam ≤ a1 := Nat.le_add_right _ _
  dsimp only [packPlanHPhase3WriteMaps, mSeqList]
  refine packPlan_cost (c1 := 150 + (150 + (150 + (120 + 150)))) (le_of_eq (by ring)) ?_
  refine packPlan_seq hw1_le hwm
    (packPlan_sAddVV hw hwm packPlanROldToGam 95 251 (by decide) (by decide) (by decide)
      hOG hF (lt_trans h12 (lt_trans h23 (lt_trans h3v hvw))) hG) fun w1 hw1 ⟨s1, f1⟩ => ?_
  refine packPlan_seq hw1_le hw1
    (packPlan_aLoadAddV hw hw1 88 packPlanROldToNtt 95 (by decide) (by decide)
      (ppl_keep_addr f1 ha1_300 (by decide) hON) (ppl_keep_addr f1 ha1_300 (by decide) hF)
      hon_32 (lt_trans hon_lt (lt_trans h12 (lt_trans h23 (lt_trans h3v hvw))))
      ((f1 _ hon_32 (Nat.ne_of_lt hon_lt)).trans hmN)) fun w2 hw2 ⟨v2, f2⟩ => ?_
  have hG2 := packPlan_keep f2 (by decide) (by decide) (ppl_keep_addr f1 ha1_300 (by decide) hG)
  refine packPlan_seq hw1_le hw2
    (packPlan_sAddVV hw hw2 packPlanRNttToGam 88 251 (by decide) (by decide) (by decide)
      (packPlan_keep f2 (by decide) (by decide) (ppl_keep_addr f1 ha1_300 (by decide) hNT))
      v2 (lt_trans h23 (lt_trans h3v hvw)) hG2) fun w3 hw3 ⟨s3, f3⟩ => ?_
  refine packPlan_seq hw1_le hw3
    (packPlan_aAddV hw hw3 252 packPlanRNumG 88 (by decide) (by decide)
      (ppl_keep_addr f3 ha2_300 (by decide)
        (packPlan_keep f2 (by decide) (by decide) (ppl_keep_addr f1 ha1_300 (by decide) hNG)))
      (ppl_keep_addr f3 ha2_300 (by decide) v2) hcdw) fun w4 hw4 ⟨v4, f4⟩ => ?_
  refine packPlan_mono le_rfl
    (packPlan_sAddVV hw hw4 packPlanRGamToCd 251 252 (by decide) (by decide) (by decide)
      (packPlan_keep f4 (by decide) (by decide) (ppl_keep_addr f3 ha2_300 (by decide)
        (packPlan_keep f2 (by decide) (by decide) (ppl_keep_addr f1 ha1_300 (by decide) hGC))))
      (packPlan_keep f4 (by decide) (by decide) (ppl_keep_addr f3 ha2_300 (by decide) hG2))
      (lt_trans h3v hvw) v4) fun w5 _ ⟨s5, f5⟩ => ?_
  have h13 : a1 ≠ a3 := Nat.ne_of_lt (lt_trans h12 h23)
  refine ⟨ppl_keep_addr f5 ha3_300 (by decide) v4,
    (f5 a1 (le_trans (by decide) ha1_300) h13).trans
      (packPlan_keepH f4 (by decide) ha1_300
        ((f3 a1 (le_trans (by decide) ha1_300) (Nat.ne_of_lt h12)).trans
          (packPlan_keepH f2 (by decide) ha1_300 s1))),
    (f5 a2 (le_trans (by decide) ha2_300) (Nat.ne_of_lt h23)).trans
      (packPlan_keepH f4 (by decide) ha2_300 s3),
    s5,
    fun x hx n1 n2 n3 =>
      (f5 x (le_trans (by decide) hx) n3).trans (packPlan_keepH f4 (by decide) hx
        ((f3 x (le_trans (by decide) hx) n2).trans (packPlan_keepH f2 (by decide) hx
          (f1 x (le_trans (by decide) hx) n1)))),
    packPlan_fr_cons_addr (packPlan_fr_cons_reg (packPlan_fr_cons_addr (packPlan_fr_cons_reg
      (packPlanFr_of_addr ha1_lo (lt_trans h12 (lt_trans h23 h3v)) f1) rfl f2)
      (le_trans ha1_lo (Nat.le_of_lt h12)) (lt_trans h23 h3v) f3) rfl f4)
      (le_trans ha1_lo (Nat.le_of_lt (lt_trans h12 h23))) h3v f5⟩

private lemma ppl_phase3_writePiece {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (pt : PackPlanPtrs)
    {aTblP gam cdA3 : ℕ} (sv : Fin 6 → ℕ) (dv : Fin 2 → ℕ)
    (h300 : 300 ≤ pt.hp0) (hpoolw : pt.pool < 2 ^ w)
    (ha300 : 300 ≤ aTblP)
    (ha0w : aTblP + 3 * gam + 2 < 2 ^ w) (ha1w : aTblP + 3 * cdA3 + 2 < 2 ^ w)
    (hgam : gam < packPlanNumG pt.nX pt.Lp pt.m)
    (hG : wm 251 = gam) (hC : wm 252 = cdA3)
    (hAT : wm packPlanRATbl = aTblP)
    (hNP : wm packPlanRNpPos =
      packPlanNumNP pt.nX pt.Lp pt.m + packPlanNumPos pt.nX pt.Lp pt.m)
    (hAA : wm packPlanRAArr = pt.aArr) (hSA : wm packPlanRSupArcs = pt.supArcs)
    (hm0 : wm (aTblP + 3 * gam) = sv 0 ∧ wm (aTblP + 3 * gam + 1) = sv 1 ∧
      wm (aTblP + 3 * gam + 2) = dv 0)
    (hm1 : wm (aTblP + 3 * cdA3) = sv 2 ∧ wm (aTblP + 3 * cdA3 + 1) = sv 3 ∧
      wm (aTblP + 3 * cdA3 + 2) = dv 1)
    (hs4 : packPlanNumNP pt.nX pt.Lp pt.m + packPlanNumPos pt.nX pt.Lp pt.m + 2 * gam = sv 4)
    (hs5 : sv 4 + 1 = sv 5) :
    packPlanRuns w R A u Dc packPlanHPhase3WritePiece wm om (330 * w + 5490)
      (fun w' =>
        (∀ i : Fin (Fintype.card six_site_net.I),
          w' (pt.aArr + gam * 2 + i.val) = dv ((iIdx six_site_net).symm i)) ∧
        (∀ e : Fin (Fintype.card six_site_net.E),
          let e₀ := (eIdx six_site_net).symm e
          w' (pt.supArcs + 2 * (gam * 8 + e.val)) = sv (six_site_net.supSrc e₀) ∧
          w' (pt.supArcs + 2 * (gam * 8 + e.val) + 1) = sv (six_site_net.supDst e₀)) ∧
        (∀ x, 300 ≤ x →
          (x < pt.aArr + 2 * gam ∨ pt.aArr + 2 * gam + 2 ≤ x) →
          (x < pt.supArcs + 16 * gam ∨ pt.supArcs + 16 * gam + 16 ≤ x) → w' x = wm x) ∧
        packPlanFr [95, 243, 244, 245, 246, 247, 248, 249, 250] pt.aArr pt.oldToGam wm w') := by
  have hw1_le : 1 ≤ w := le_trans (by decide) hw
  have hc := pt.chain
  have haA_300 : 300 ≤ pt.aArr + 2 * gam := by omega
  have haA_hi : pt.aArr + 2 * gam + 2 ≤ pt.supArcs := by omega
  have hsA_300 : 300 ≤ pt.supArcs + 16 * gam := by omega
  have hsA_hi : pt.supArcs + 16 * gam + 16 ≤ pt.oldToGam := by omega
  have hog_w : pt.oldToGam < 2 ^ w := by omega
  have hnp_w : packPlanNumNP pt.nX pt.Lp pt.m + packPlanNumPos pt.nX pt.Lp pt.m +
      2 * gam + 1 < 2 ^ w := by
    have hV : packPlanNumNP pt.nX pt.Lp pt.m + packPlanNumPos pt.nX pt.Lp pt.m +
        2 * gam + 1 ≤ packPlanNumV pt.nX pt.Lp pt.m := by unfold packPlanNumV; omega
    omega
  let cl : List ℕ := [95, 243, 244, 245, 246, 247, 248, 249, 250]
  dsimp only [packPlanHPhase3WritePiece, mSeqList]
  refine packPlan_cost
    (c1 := (66 * w + 570) + ((66 * w + 570) + ((66 * w + 210) + (120 +
      ((66 * w + 210) + (200 * packPlanAArrItems.length +
        ((66 * w + 210) + 200 * packPlanSupArcItems.length)))))))
    (by rw [ppl_aArrItems_len, ppl_supArcItems_len]; exact le_of_eq (by ring)) ?_
  refine packPlan_seq hw1_le hwm
    (ppl_load3 hw hwm 95 packPlanRATbl 251 243 244 249 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ha300 ha0w hAT hG hm0.1 hm0.2.1 hm0.2.2) fun w1 hw1 ⟨r0, r1, d0, f1⟩ => ?_
  have s1 : packPlanFr cl 0 0 wm w1 := packPlanFr_widen_empty rfl f1
  have h1_300 : 300 ≤ aTblP + 3 * cdA3 := le_trans ha300 (Nat.le_add_right _ _)
  refine packPlan_seq hw1_le hw1
    (ppl_load3 hw hw1 95 packPlanRATbl 252 245 246 250 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ha300 ha1w (ppl_keep_empty s1 (by decide) rfl hAT) (ppl_keep_empty s1 (by decide) rfl hC)
      (ppl_keepH_empty s1 rfl h1_300 hm1.1)
      (ppl_keepH_empty s1 rfl (le_trans h1_300 (Nat.le_add_right _ _)) hm1.2.1)
      (ppl_keepH_empty s1 rfl (le_trans h1_300 (Nat.le_add_right _ _)) hm1.2.2))
    fun w2 hw2 ⟨r2, r3, d1, f2⟩ => ?_
  have s2 := packPlanFr_trans s1 (packPlanFr_widen_empty rfl f2)
  refine packPlan_seq hw1_le hw2
    (packPlan_aAddMulC hw hw2 247 packPlanRNpPos 251 2 (by decide) (by decide)
      (ppl_keep_empty s2 (by decide) rfl hNP) (ppl_keep_empty s2 (by decide) rfl hG)
      (by decide) (lt_of_le_of_lt (Nat.le_add_right _ 1) hnp_w)) fun w3 hw3 ⟨r4, f3⟩ => ?_
  have s3 := packPlan_fr_cons_reg s2 rfl f3
  refine packPlan_seq hw1_le hw3
    (packPlan_aAddC hw hw3 248 247 1 (by decide) r4 hnp_w) fun w4 hw4 ⟨r5, f4⟩ => ?_
  have s4 := packPlan_fr_cons_reg s3 rfl f4
  have hsv4 : ∀ v : Fin 6, w4 (packPlanSiteReg v) = sv v := by
    intro v; fin_cases v
    · exact packPlan_keep f4 (by decide) (by decide) (packPlan_keep f3 (by decide) (by decide)
        (ppl_keep_empty f2 (by decide) rfl r0))
    · exact packPlan_keep f4 (by decide) (by decide) (packPlan_keep f3 (by decide) (by decide)
        (ppl_keep_empty f2 (by decide) rfl r1))
    · exact packPlan_keep f4 (by decide) (by decide) (packPlan_keep f3 (by decide) (by decide) r2)
    · exact packPlan_keep f4 (by decide) (by decide) (packPlan_keep f3 (by decide) (by decide) r3)
    · exact (packPlan_keep f4 (by decide) (by decide) r4).trans hs4
    · exact r5.trans ((congrArg (· + 1) hs4).trans hs5)
  have hdv4 : ∀ i : Fin 2, w4 (packPlanDemReg i) = dv i := by
    intro i; fin_cases i
    · exact packPlan_keep f4 (by decide) (by decide) (packPlan_keep f3 (by decide) (by decide)
        (ppl_keep_empty f2 (by decide) rfl d0))
    · exact packPlan_keep f4 (by decide) (by decide) (packPlan_keep f3 (by decide) (by decide) d1)
  have haA_w : pt.aArr + 2 * gam + packPlanAArrItems.length < 2 ^ w := by
    rw [ppl_aArrItems_len]
    exact lt_of_le_of_lt (le_trans haA_hi (le_trans (Nat.le_add_right _ _)
      (le_trans (Nat.le_add_right _ 16) hsA_hi))) hog_w
  refine packPlan_seq hw1_le hw4
    (packPlan_aAddMulC hw hw4 95 packPlanRAArr 251 2 (by decide) (by decide)
      (ppl_keep_empty s4 (by decide) rfl hAA) (ppl_keep_empty s4 (by decide) rfl hG)
      (by decide) (lt_of_le_of_lt (Nat.le_add_right _ _) haA_w)) fun w5 hw5 ⟨p5, f5⟩ => ?_
  refine packPlan_seq hw1_le hw5
    (packPlan_writeItems hw 95 (by decide) packPlanAArrItems hw5 ppl_aArrItems_ok p5
      haA_300 haA_w) fun w6 hw6 ⟨_, hgA, f6⟩ => ?_
  rw [ppl_aArrItems_len] at f6
  have s6 : packPlanFr cl pt.aArr pt.oldToGam wm w6 :=
    packPlanFr_trans (packPlanFr_widen_empty rfl (packPlan_fr_cons_reg s4 rfl f5))
      (packPlanFr_widen rfl (Nat.le_add_right _ _)
        (le_trans haA_hi (le_trans (Nat.le_add_right _ _)
          (le_trans (Nat.le_add_right _ 16) hsA_hi))) f6)
  have hsA_w : pt.supArcs + 16 * gam + packPlanSupArcItems.length < 2 ^ w := by
    rw [ppl_supArcItems_len]; exact lt_of_le_of_lt hsA_hi hog_w
  have haArr300 : 300 ≤ pt.aArr := by omega
  refine packPlan_seq hw1_le hw6
    (packPlan_aAddMulC hw hw6 95 packPlanRSupArcs 251 16 (by decide) (by decide)
      (ppl_keep_ge s6 haArr300 (by decide) rfl hSA) (ppl_keep_ge s6 haArr300 (by decide) rfl hG)
      (by decide) (lt_of_le_of_lt (Nat.le_add_right _ _) hsA_w)) fun w7 hw7 ⟨p7, f7⟩ => ?_
  refine packPlan_mono le_rfl
    (packPlan_writeItems hw 95 (by decide) packPlanSupArcItems hw7 ppl_supArcItems_ok p7
      hsA_300 hsA_w) fun w8 _ ⟨_, hgS, f8⟩ => ?_
  rw [ppl_supArcItems_len] at f8
  have hsv7 : ∀ v : Fin 6, w7 (packPlanSiteReg v) = sv v := fun v => by
    have hv := ppl_siteReg_ok v
    have h6 : w6 (packPlanSiteReg v) = w5 (packPlanSiteReg v) :=
      f6 _ hv.1 (by simpa using hv.2.2) (Or.inl (lt_of_lt_of_le hv.2.1 haA_300))
    exact (f7 _ hv.1 hv.2.2).trans (h6.trans ((f5 _ hv.1 hv.2.2).trans (hsv4 v)))
  refine ⟨fun i => ?_, fun e => ?_, fun x hx h1 h2 => ?_, ?_⟩
  · have hi2 : i.val < 2 := i.isLt.trans_eq packPlan_six_cardI
    have hiL : i.val < packPlanAArrItems.length := hi2.trans_eq ppl_aArrItems_len.symm
    have hget := hgA ⟨i.val, hiL⟩
    have haddr : pt.aArr + gam * 2 + i.val = pt.aArr + 2 * gam + i.val := by ring
    rw [haddr]
    have hlt_s : pt.aArr + 2 * gam + i.val < pt.supArcs + 16 * gam :=
      lt_of_lt_of_le (Nat.add_lt_add_left hi2 _) (le_trans haA_hi (Nat.le_add_right _ _))
    have h86 : w8 (pt.aArr + 2 * gam + i.val) = w6 (pt.aArr + 2 * gam + i.val) :=
      (packPlanFr_heap f8 rfl (le_trans haA_300 (Nat.le_add_right _ _)) (Or.inl hlt_s)).trans
        (packPlan_keepH f7 (by decide) (le_trans haA_300 (Nat.le_add_right _ _)) rfl)
    refine h86.trans (hget.trans ?_)
    have hitem : packPlanAArrItems[i.val]'hiL =
        Sum.inr (packPlanDemReg ((iIdx six_site_net).symm i)) := by
      simp only [packPlanAArrItems, List.getElem_map, List.getElem_finRange]
      rfl
    rw [hitem]
    have hd_ok := ppl_demReg_ok ((iIdx six_site_net).symm i)
    exact (f5 _ hd_ok.1 hd_ok.2.2).trans (hdv4 _)
  · have he8 : e.val < 8 := e.isLt.trans_eq packPlan_six_cardE
    have hp := ppl_flatMap_pair_get packPlanSupSrcItem packPlanSupDstItem
      (List.finRange 8) e.val (by rw [List.length_finRange]; exact he8)
    have h0L : 2 * e.val < packPlanSupArcItems.length := by
      rw [ppl_supArcItems_len]; omega
    have h1L : 2 * e.val + 1 < packPlanSupArcItems.length := by
      rw [ppl_supArcItems_len]; omega
    have ha0 : pt.supArcs + 2 * (gam * 8 + e.val) = pt.supArcs + 16 * gam + 2 * e.val := by ring
    have ha1 : pt.supArcs + 2 * (gam * 8 + e.val) + 1 =
        pt.supArcs + 16 * gam + (2 * e.val + 1) := by ring
    have hf_eq : Fin.cast packPlan_six_cardE.symm ((List.finRange 8)[e.val]'(by
        rw [List.length_finRange]; exact he8)) = e := by
      apply Fin.ext; simp [List.getElem_finRange]
    constructor
    · rw [ha0]; refine (hgS ⟨2 * e.val, h0L⟩).trans ?_
      change packPlanItemVal w7 (packPlanSupArcItems[2 * e.val]'h0L) = _
      rw [show packPlanSupArcItems[2 * e.val]'h0L = _ from hp.1]
      dsimp only [packPlanSupSrcItem, packPlanItemVal]
      rw [hf_eq]; exact hsv7 _
    · rw [ha1]; refine (hgS ⟨2 * e.val + 1, h1L⟩).trans ?_
      change packPlanItemVal w7 (packPlanSupArcItems[2 * e.val + 1]'h1L) = _
      rw [show packPlanSupArcItems[2 * e.val + 1]'h1L = _ from hp.2]
      dsimp only [packPlanSupDstItem, packPlanItemVal]
      rw [hf_eq]; exact hsv7 _
  · exact (packPlanFr_heap f8 rfl hx h2).trans (packPlan_keepH f7 (by decide) hx
      ((packPlanFr_heap f6 rfl hx h1).trans (packPlan_keepH f5 (by decide) hx
        (ppl_keepH_empty s4 rfl hx rfl))))
  · exact packPlanFr_trans (packPlan_fr_cons_reg s6 rfl f7)
      (packPlanFr_widen rfl (le_trans (Nat.le_add_right _ _)
        (le_trans (Nat.le_add_right _ 2) (le_trans haA_hi (Nat.le_add_right _ _)))) hsA_hi f8)

private lemma ppl_piece_frame_nat {w1 w2 w3 : ℕ → ℕ}
    {aA sA oG nG gC nA0 nGsz g f n : ℕ}
    (h300 : 300 ≤ aA) (h1 : aA + 2 * nGsz = sA) (h2 : sA + 16 * nGsz = oG)
    (h3 : oG + nA0 = nG) (h4 : nG + nGsz = gC)
    (hg : g < nGsz) (hf : f < nA0) (hn : n < nGsz)
    (fr12 : ∀ x, 300 ≤ x → x ≠ oG + f → x ≠ nG + n → x ≠ gC + g → w2 x = w1 x)
    (fr23 : ∀ x, 300 ≤ x → (x < aA + 2 * g ∨ aA + 2 * g + 2 ≤ x) →
      (x < sA + 16 * g ∨ sA + 16 * g + 16 ≤ x) → w3 x = w2 x) :
    (w3 (oG + f) = w2 (oG + f) ∧ w3 (nG + n) = w2 (nG + n) ∧ w3 (gC + g) = w2 (gC + g)) ∧
    (∀ g' f' n', g' < g → f' < nA0 → n' < nGsz → f' ≠ f → n' ≠ n →
      w3 (oG + f') = w1 (oG + f') ∧ w3 (nG + n') = w1 (nG + n') ∧
      w3 (gC + g') = w1 (gC + g') ∧
      (∀ i, i < 2 → w3 (aA + g' * 2 + i) = w1 (aA + g' * 2 + i)) ∧
      (∀ e, e < 8 → w3 (sA + 2 * (g' * 8 + e)) = w1 (sA + 2 * (g' * 8 + e)) ∧
        w3 (sA + 2 * (g' * 8 + e) + 1) = w1 (sA + 2 * (g' * 8 + e) + 1))) := by
  have hhi : ∀ x, oG ≤ x → w3 x = w2 x := fun x hx =>
    fr23 x (by omega) (Or.inr (by omega)) (Or.inr (by omega))
  refine ⟨⟨hhi _ (by omega), hhi _ (by omega), hhi _ (by omega)⟩,
    fun g' f' n' hg' hf' hn' hnf hnn => ?_⟩
  refine ⟨(hhi _ (by omega)).trans (fr12 _ (by omega) (by omega) (by omega) (by omega)),
    (hhi _ (by omega)).trans (fr12 _ (by omega) (by omega) (by omega) (by omega)),
    (hhi _ (by omega)).trans (fr12 _ (by omega) (by omega) (by omega) (by omega)),
    fun i hi => (fr23 _ (by omega) (Or.inl (by omega)) (Or.inl (by omega))).trans
      (fr12 _ (by omega) (by omega) (by omega) (by omega)),
    fun e he =>
      ⟨(fr23 _ (by omega) (Or.inr (by omega)) (Or.inl (by omega))).trans
          (fr12 _ (by omega) (by omega) (by omega) (by omega)),
       (fr23 _ (by omega) (Or.inr (by omega)) (Or.inl (by omega))).trans
          (fr12 _ (by omega) (by omega) (by omega) (by omega))⟩⟩

private lemma ppl_pieceMem_step {w1 w2 w3 : ℕ → ℕ} {pt : PackPlanPtrs}
    {cf : CanonCfg} {b : cf.G.Arc → ℕ} {hd_pos : 0 < cf.G.d} {P : LanePackSetup cf.G}
    (h300 : 300 ≤ pt.hp0)
    (hA0 : cf.nX * 2 ^ cf.G.L * cf.G.d = packPlanNumA0 pt.nX pt.Lp pt.m)
    (hG : cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) =
      packPlanNumG pt.nX pt.Lp pt.m)
    (γ : Fin (cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m)))
    (hprev : PackPlanPieceMem w1 pt cf b hd_pos P γ.val)
    (h12_eq :
      let S := packDummy b
      let cA0 := canonArcEquiv cf hd_pos
      let cV1 := packPhase1PosEquiv P cf.eX
      let cA1 := mergeExtArcEquiv (sh := laneShape cf.G b) cA0 cV1 P.phase1Map
      let cNTT := packNonTTEquiv P S cA1
      let γ₀ := packPieceEquiv P cf.eX γ
      let cd := canonCdSub P S γ₀
      let a1 := pt.oldToGam + (cA0.symm (canonCdOld P γ₀)).val
      let a2 := pt.nttToGam + (cNTT.symm cd).val
      let a3 := pt.gamToCd + γ.val
      w2 a1 = γ.val ∧ w2 a2 = γ.val ∧
      w2 a3 = packPlanNumG pt.nX pt.Lp pt.m + (cNTT.symm cd).val ∧
      (∀ x, 300 ≤ x → x ≠ a1 → x ≠ a2 → x ≠ a3 → w2 x = w1 x))
    (h23_eq :
      let S := packDummy b
      let cV1 := packPhase1PosEquiv P cf.eX
      let γ₀ := packPieceEquiv P cf.eX γ
      (∀ i : Fin (Fintype.card six_site_net.I),
        w3 (pt.aArr + γ.val * 2 + i.val) = canonPieceDem P S γ₀ ((iIdx six_site_net).symm i)) ∧
      (∀ e : Fin (Fintype.card six_site_net.E),
        let e₀ := (eIdx six_site_net).symm e
        w3 (pt.supArcs + 2 * (γ.val * 8 + e.val)) =
          (cV1.symm (canonPackSite P S γ₀ (six_site_net.supSrc e₀))).val ∧
        w3 (pt.supArcs + 2 * (γ.val * 8 + e.val) + 1) =
          (cV1.symm (canonPackSite P S γ₀ (six_site_net.supDst e₀))).val) ∧
      (∀ x, 300 ≤ x →
        (x < pt.aArr + 2 * γ.val ∨ pt.aArr + 2 * γ.val + 2 ≤ x) →
        (x < pt.supArcs + 16 * γ.val ∨ pt.supArcs + 16 * γ.val + 16 ≤ x) → w3 x = w2 x)) :
    PackPlanPieceMem w3 pt cf b hd_pos P (γ.val + 1) := by
  rcases pt.chain with ⟨c1, c2, c3, c4, c5, c6, c7, c8, _⟩
  have ha300 : 300 ≤ pt.aArr :=
    le_trans h300 (le_trans (c1 ▸ Nat.le_add_right _ _) (le_trans (c2 ▸ Nat.le_add_right _ _)
      (le_trans (c3 ▸ Nat.le_add_right _ _) (c4 ▸ Nat.le_add_right _ _))))
  have hnttLen := packPlan_nonTTList_length cf b hd_pos P
  rcases h12_eq with ⟨m1, m2, m3, fr12⟩
  rcases h23_eq with ⟨mA, mS, fr23⟩
  let S := packDummy b
  let cA0 := canonArcEquiv cf hd_pos
  let cV1 := packPhase1PosEquiv P cf.eX
  let cA1 := mergeExtArcEquiv (sh := laneShape cf.G b) cA0 cV1 P.phase1Map
  let cNTT := packNonTTEquiv P S cA1
  let cΓ := packPieceEquiv P cf.eX
  have hγG : γ.val < packPlanNumG pt.nX pt.Lp pt.m := γ.isLt.trans_eq hG
  have hfG : (cA0.symm (canonCdOld P (cΓ γ))).val < packPlanNumA0 pt.nX pt.Lp pt.m :=
    (Fin.isLt _).trans_eq hA0
  have hnG : (cNTT.symm (canonCdSub P S (cΓ γ))).val < packPlanNumG pt.nX pt.Lp pt.m :=
    (Fin.isLt _).trans_eq (hnttLen.trans hG)
  obtain ⟨⟨k1, k2, k3⟩, kprev⟩ :=
    ppl_piece_frame_nat ha300 c5 c6 c7 c8 hγG hfG hnG fr12 fr23
  intro γ' hγ'
  by_cases heq : γ'.val = γ.val
  · have hfe : γ' = γ := Fin.ext heq; subst hfe
    exact ⟨k1.trans m1, k2.trans m2, k3.trans (m3.trans (congrArg (· + _) hG.symm)), mA, mS⟩
  · have hlt : γ'.val < γ.val := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hγ') heq
    have hne : γ' ≠ γ := fun h => heq (congrArg Fin.val h)
    obtain ⟨p1, p2, p3, p4, p5⟩ := hprev γ' hlt
    have hf' : (cA0.symm (canonCdOld P (cΓ γ'))).val < packPlanNumA0 pt.nX pt.Lp pt.m :=
      (Fin.isLt _).trans_eq hA0
    have hn' : (cNTT.symm (canonCdSub P S (cΓ γ'))).val < packPlanNumG pt.nX pt.Lp pt.m :=
      (Fin.isLt _).trans_eq (hnttLen.trans hG)
    have hnf : (cA0.symm (canonCdOld P (cΓ γ'))).val ≠ (cA0.symm (canonCdOld P (cΓ γ))).val :=
      fun h => hne (cΓ.injective (canonCdOld_inj P (cA0.symm.injective (Fin.ext h))))
    have hnn : (cNTT.symm (canonCdSub P S (cΓ γ'))).val ≠
        (cNTT.symm (canonCdSub P S (cΓ γ))).val := fun h =>
      hne (cΓ.injective (canonCdOld_inj P
        (congrArg (fun e => e.1.1) (cNTT.symm.injective (Fin.ext h)))))
    obtain ⟨q1, q2, q3, q4, q5⟩ := kprev _ _ _ hlt hf' hn' hnf hnn
    exact ⟨q1.trans p1, q2.trans p2, q3.trans p3,
      fun i => (q4 i.val (i.isLt.trans_eq packPlan_six_cardI)).trans (p4 i),
      fun e =>
        let qe := q5 e.val (e.isLt.trans_eq packPlan_six_cardE)
        ⟨qe.1.trans (p5 e).1, qe.2.trans (p5 e).2⟩⟩

private lemma ppl_fg_piece_rows {wm : ℕ → ℕ} {cf : CanonCfg} {b : cf.G.Arc → ℕ}
    {hd_pos : 0 < cf.G.d} {P : LanePackSetup cf.G}
    {hpLo hp0 fgPtr aTblP nNP nPos nG : ℕ}
    (h300 : 300 ≤ hpLo)
    (hPosEq : cf.nX * 2 ^ cf.G.L = nPos)
    (hNPEq : cf.nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' = nNP)
    (hGEq : cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) = nG)
    (hFG :
      let S := packDummy b
      let cV1 := packPhase1PosEquiv P cf.eX
      let cA1 := mergeExtArcEquiv (sh := laneShape cf.G b) (canonArcEquiv cf hd_pos) cV1
        P.phase1Map
      FGMem wm fgPtr (canonPackS4 P S) cV1 (packPhase3ArcEquiv P S cf.eX cA1) hpLo hp0)
    (haEq : wm (fgPtr + 3) = aTblP)
    (γ : Fin (cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m))) :
    let S := packDummy b
    let cV1 := packPhase1PosEquiv P cf.eX
    let cA1 := mergeExtArcEquiv (sh := laneShape cf.G b) (canonArcEquiv cf hd_pos) cV1 P.phase1Map
    let cNTT := packNonTTEquiv P S cA1
    let γ₀ := packPieceEquiv P cf.eX γ
    let cd := canonCdSub P S γ₀
    let sv : Fin 6 → ℕ := fun v => (cV1.symm (canonPackSite P S γ₀ v)).val
    let dv : Fin 2 → ℕ := fun i => canonPieceDem P S γ₀ i
    300 ≤ aTblP ∧
    aTblP + 3 * γ.val + 2 < hp0 ∧
    aTblP + 3 * (nG + (cNTT.symm cd).val) + 2 < hp0 ∧
    (wm (aTblP + 3 * γ.val) = sv 0 ∧ wm (aTblP + 3 * γ.val + 1) = sv 1 ∧
      wm (aTblP + 3 * γ.val + 2) = dv 0) ∧
    (wm (aTblP + 3 * (nG + (cNTT.symm cd).val)) = sv 2 ∧
      wm (aTblP + 3 * (nG + (cNTT.symm cd).val) + 1) = sv 3 ∧
      wm (aTblP + 3 * (nG + (cNTT.symm cd).val) + 2) = dv 1) ∧
    nNP + nPos + 2 * γ.val = sv 4 ∧ sv 4 + 1 = sv 5 := by
  intro S cV1 cA1 cNTT γ₀ cd sv dv
  let cA3 := packPhase3ArcEquiv P S cf.eX cA1
  rcases hFG with ⟨_, _, hfgLo, hfg4, hvEnd, haEnd, _, hfA⟩
  have ha300 : 300 ≤ aTblP := by
    rw [← haEq]
    exact le_trans h300 (le_trans hfgLo (le_trans (Nat.le_add_right _ 4)
      (le_trans hfg4 (le_trans (Nat.le_add_right _ _) hvEnd))))
  let a0F := cA3.symm (Sum.inl γ₀)
  let a1F := cA3.symm (Sum.inr cd)
  have ha0v : a0F.val = γ.val :=
    (padZeroArcEquiv_symm_inl (packPieceEquiv P cf.eX) cNTT γ₀).trans
      (congrArg Fin.val (Equiv.symm_apply_apply (packPieceEquiv P cf.eX) γ))
  have ha1v : a1F.val = nG + (cNTT.symm cd).val :=
    (padZeroArcEquiv_symm_inr (packPieceEquiv P cf.eX) cNTT cd).trans (congrArg (· + _) hGEq)
  have har0 := hfA a0F
  have har1 := hfA a1F
  dsimp only at har0 har1
  have hca0 : cA3 a0F = Sum.inl γ₀ := cA3.apply_symm_apply _
  have hca1 : cA3 a1F = Sum.inr cd := cA3.apply_symm_apply _
  rw [haEq, hca0, ha0v] at har0
  rw [haEq, hca1, ha1v] at har1
  rw [haEq] at haEnd
  have ha0_hi : aTblP + 3 * γ.val + 2 < hp0 :=
    lt_of_lt_of_le (by
      rw [Nat.add_assoc]
      exact Nat.add_lt_add_left (packPlan_mul3_add2_lt (ha0v ▸ a0F.isLt)) aTblP) haEnd
  have ha1_hi : aTblP + 3 * (nG + (cNTT.symm cd).val) + 2 < hp0 :=
    lt_of_lt_of_le (by
      rw [Nat.add_assoc]
      exact Nat.add_lt_add_left (packPlan_mul3_add2_lt (ha1v ▸ a1F.isLt)) aTblP) haEnd
  have hs4_eq : nNP + nPos + 2 * γ.val = sv 4 := by
    have h := packPhase1PosEquiv_symm_inr_inr P cf.eX γ₀ 0
    rw [Equiv.symm_apply_apply] at h
    exact (ppl_s4_arith hNPEq hPosEq).trans h.symm
  have hs5_eq : sv 4 + 1 = sv 5 := by
    have h0 := packPhase1PosEquiv_symm_inr_inr P cf.eX γ₀ 0
    have h1 := packPhase1PosEquiv_symm_inr_inr P cf.eX γ₀ 1
    change (cV1.symm (Sum.inr (Sum.inr (γ₀, 0)))).val + 1 =
      (cV1.symm (Sum.inr (Sum.inr (γ₀, 1)))).val
    rw [h0, h1]; rfl
  exact ⟨ha300, ha0_hi, ha1_hi, har0, har1, hs4_eq, hs5_eq⟩

private lemma ppl_phase3_qTail {w R A u : ℕ} {Dc : ℕ → ℕ} {wm w2 om : ℕ → ℕ}
    (hw : 9 ≤ w) (hw2 : ∀ a, w2 a < 2 ^ w) (pt : PackPlanPtrs)
    {cf : CanonCfg} {b : cf.G.Arc → ℕ} {hd_pos : 0 < cf.G.d} {P : LanePackSetup cf.G}
    {hpLo graphP colP phiP fgPtr vTblP aTblP slotInvP : ℕ}
    (h300 : 300 ≤ hpLo) (hlo : hpLo ≤ pt.hp0) (hpoolw : pt.pool < 2 ^ w)
    (hPosEq : cf.nX * 2 ^ cf.G.L = packPlanNumPos pt.nX pt.Lp pt.m)
    (hA0Eq : cf.nX * 2 ^ cf.G.L * cf.G.d = packPlanNumA0 pt.nX pt.Lp pt.m)
    (hNPEq : cf.nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' = packPlanNumNP pt.nX pt.Lp pt.m)
    (hGEq : cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) =
      packPlanNumG pt.nX pt.Lp pt.m)
    (hNtt : PackPlanNttMem wm pt.oldToNtt cf b hd_pos P)
    (hFG :
      let S := packDummy b
      let cV1 := packPhase1PosEquiv P cf.eX
      let cA1 := mergeExtArcEquiv (sh := laneShape cf.G b) (canonArcEquiv cf hd_pos) cV1
        P.phase1Map
      FGMem wm fgPtr (canonPackS4 P S) cV1 (packPhase3ArcEquiv P S cf.eX cA1) hpLo pt.hp0)
    (haEq : wm (fgPtr + 3) = aTblP)
    (hpre2 : ∀ x, 300 ≤ x → x < pt.aArr → w2 x = wm x)
    (γ : Fin (cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m)))
    (hEnv2 : PackPlanEnv w2 pt graphP colP phiP fgPtr vTblP aTblP slotInvP)
    (hprev2 : PackPlanPieceMem w2 pt cf b hd_pos P γ.val)
    (vg2 : w2 251 = γ.val)
    (vf2 : w2 95 = ((canonArcEquiv cf hd_pos).symm
      (canonCdOld P (packPieceEquiv P cf.eX γ))).val) :
    packPlanRuns w R A u Dc (.seq packPlanHPhase3WriteMaps packPlanHPhase3WritePiece)
      w2 om (720 + (330 * w + 5490))
      (fun w4 => PackPlanPieceMem w4 pt cf b hd_pos P (γ.val + 1) ∧
        packPlanFr
          [88, 89, 90, 91, 92, 93, 94, 95, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252]
          pt.aArr pt.vertHdr w2 w4) := by
  have hw1_le : 1 ≤ w := le_trans (by decide) hw
  have hhp300 : 300 ≤ pt.hp0 := le_trans h300 hlo
  obtain ⟨ho_cd, ho_on, ho_aA, ho_og, ho_vh, ho_pl, _⟩ := ppl_pt_p3_ord pt
  have hhp_on : pt.hp0 ≤ pt.oldToNtt :=
    le_trans ho_cd (le_trans (Nat.le_add_right _ _) ho_on)
  have hhp_aA : pt.hp0 ≤ pt.aArr :=
    le_trans hhp_on (le_trans (Nat.le_add_right _ _) (le_of_eq ho_aA))
  have hon300 : 300 ≤ pt.oldToNtt := le_trans hhp300 hhp_on
  have hog300 : 300 ≤ pt.oldToGam := le_trans (le_trans hhp300 hhp_aA) ho_og
  have hhpw : pt.hp0 < 2 ^ w :=
    lt_of_le_of_lt (le_trans hhp_aA (le_trans ho_og (le_trans ho_vh ho_pl))) hpoolw
  let S := packDummy b
  let cA0 := canonArcEquiv cf hd_pos
  let cV1 := packPhase1PosEquiv P cf.eX
  let cA1 := mergeExtArcEquiv (sh := laneShape cf.G b) cA0 cV1 P.phase1Map
  let cNTT := packNonTTEquiv P S cA1
  let γ₀ := packPieceEquiv P cf.eX γ
  let cd := canonCdSub P S γ₀
  have hnttLen := packPlan_nonTTList_length cf b hd_pos P
  have hgam_lt : γ.val < packPlanNumG pt.nX pt.Lp pt.m := γ.isLt.trans_eq hGEq
  have hf_lt : (cA0.symm (canonCdOld P γ₀)).val < packPlanNumA0 pt.nX pt.Lp pt.m :=
    (Fin.isLt _).trans_eq hA0Eq
  have hn_lt : (cNTT.symm cd).val < packPlanNumG pt.nX pt.Lp pt.m :=
    (Fin.isLt _).trans_eq (hnttLen.trans hGEq)
  have hmN2 : w2 (pt.oldToNtt + (cA0.symm (canonCdOld P γ₀)).val) = (cNTT.symm cd).val :=
    (hpre2 _ (le_trans hon300 (Nat.le_add_right _ _))
      ((Nat.add_lt_add_left hf_lt _).trans_eq ho_aA)).trans (hNtt cd)
  obtain ⟨ha300, ha0_hi, ha1_hi, har0, har1, hs4_eq, hs5_eq⟩ :=
    ppl_fg_piece_rows h300 hPosEq hNPEq hGEq hFG haEq γ
  refine packPlan_seq hw1_le hw2
    (ppl_phase3_writeMaps hw hw2 pt hhp300 hpoolw hgam_lt hf_lt hn_lt vg2 vf2
      hEnv2.rNumG hEnv2.rOldToNtt hEnv2.rOldToGam hEnv2.rNttToGam hEnv2.rGamToCd hmN2)
    fun w3 hw3 ⟨vcd3, m1, m2, m3, fr23, f3⟩ => ?_
  have hEnv3 := hEnv2.frame (by rfl) (Or.inr hog300) f3
  have hkeep_fg : ∀ x, aTblP ≤ x → x < pt.hp0 → w3 x = wm x := fun x hx1 hx2 =>
    (packPlanFr_heap f3 rfl (le_trans ha300 hx1)
      (Or.inl (lt_of_lt_of_le hx2 (le_trans hhp_aA ho_og)))).trans
      (hpre2 x (le_trans ha300 hx1) (lt_of_lt_of_le hx2 hhp_aA))
  let sv : Fin 6 → ℕ := fun v => (cV1.symm (canonPackSite P S γ₀ v)).val
  let dv : Fin 2 → ℕ := fun i => canonPieceDem P S γ₀ i
  have hm0_3 : w3 (aTblP + 3 * γ.val) = sv 0 ∧ w3 (aTblP + 3 * γ.val + 1) = sv 1 ∧
      w3 (aTblP + 3 * γ.val + 2) = dv 0 :=
    ⟨(hkeep_fg _ (Nat.le_add_right _ _) (lt_of_le_of_lt (Nat.le_add_right _ 2) ha0_hi)).trans
        har0.1,
     (hkeep_fg _ (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
        (lt_of_le_of_lt (Nat.add_le_add_left (by decide : 1 ≤ 2) _) ha0_hi)).trans har0.2.1,
     (hkeep_fg _ (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) ha0_hi).trans har0.2.2⟩
  have hm1_3 : w3 (aTblP + 3 * (packPlanNumG pt.nX pt.Lp pt.m + (cNTT.symm cd).val)) = sv 2 ∧
      w3 (aTblP + 3 * (packPlanNumG pt.nX pt.Lp pt.m + (cNTT.symm cd).val) + 1) = sv 3 ∧
      w3 (aTblP + 3 * (packPlanNumG pt.nX pt.Lp pt.m + (cNTT.symm cd).val) + 2) = dv 1 :=
    ⟨(hkeep_fg _ (Nat.le_add_right _ _) (lt_of_le_of_lt (Nat.le_add_right _ 2) ha1_hi)).trans
        har1.1,
     (hkeep_fg _ (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
        (lt_of_le_of_lt (Nat.add_le_add_left (by decide : 1 ≤ 2) _) ha1_hi)).trans har1.2.1,
     (hkeep_fg _ (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) ha1_hi).trans har1.2.2⟩
  refine packPlan_mono le_rfl
    (ppl_phase3_writePiece hw hw3 pt sv dv hhp300 hpoolw ha300
      (lt_trans ha0_hi hhpw) (lt_trans ha1_hi hhpw) hgam_lt
      (ppl_keep_ge f3 hog300 (by decide) rfl vg2) vcd3
      hEnv3.rATbl hEnv3.rNpPos hEnv3.rAArr hEnv3.rSupArcs hm0_3 hm1_3 hs4_eq hs5_eq)
    fun w4 _ ⟨mA, mS, fr34, f4⟩ =>
      ⟨ppl_pieceMem_step hhp300 hA0Eq hGEq γ hprev2 ⟨m1, m2, m3, fr23⟩ ⟨mA, mS, fr34⟩,
       packPlanFr_trans (packPlanFr_widen rfl ho_og le_rfl f3)
         (packPlanFr_widen rfl le_rfl ho_vh f4)⟩

/-- Correctness of Phase 3's inner `q`-loop for one bundle `bIdx`. -/
private lemma ppl_phase3_qLoop {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w)
    (cf : CanonCfg) (b : cf.G.Arc → ℕ) {m Lp : ℕ}
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + Lp) (hd_pos : 0 < cf.G.d)
    {hpLo hp0 graphP colP phiP fgPtr vTblP aTblP slotInvP : ℕ}
    (bIdx : Fin (cf.nX * cf.G.d * lanePackJ (2 ^ m) * 2 ^ Lp))
    (h300 : 300 ≤ hpLo) (hlo : hpLo ≤ hp0)
    (hEnd : hp0 + packPlanHeapSz cf.nX Lp m < 2 ^ w)
    (hgLo : hpLo ≤ graphP) (hgHi : graphP + 6 * (cf.nX * 2 ^ m) ≤ hp0)
    (hEnv : PackPlanEnv wm ⟨hp0, cf.nX, Lp, m⟩ graphP colP phiP fgPtr vTblP aTblP slotInvP)
    (hGT : PackGraphTblMem wm graphP cf)
    (hCd : PackPlanCdMem wm (PackPlanPtrs.cdTbl ⟨hp0, cf.nX, Lp, m⟩) cf
      (canonPackSetup cf.G hd hL cf.eX))
    (hNtt : PackPlanNttMem wm (PackPlanPtrs.oldToNtt ⟨hp0, cf.nX, Lp, m⟩) cf b hd_pos
      (canonPackSetup cf.G hd hL cf.eX))
    (hFG :
      let S := packDummy b
      let P := canonPackSetup cf.G hd hL cf.eX
      let cV1 := packPhase1PosEquiv P cf.eX
      let cA1 := mergeExtArcEquiv (sh := laneShape cf.G b) (canonArcEquiv cf hd_pos) cV1
        P.phase1Map
      FGMem wm fgPtr (canonPackS4 P S) cV1 (packPhase3ArcEquiv P S cf.eX cA1) hpLo hp0 ∧
      wm (fgPtr + 3) = aTblP)
    (hX : wm 254 = (cf.eX.symm
      (packBundleEquiv (canonPackSetup cf.G hd hL cf.eX) cf.eX bIdx).1).val)
    (hCB : wm 255 = packPlanCLaneBase (canonPackSetup cf.G hd hL cf.eX)
      (packBundleEquiv (canonPackSetup cf.G hd hL cf.eX) cf.eX bIdx))
    (hGB : wm 256 = bIdx.val * lanePackQ (2 ^ m))
    (hCDB : wm 257 = PackPlanPtrs.cdTbl ⟨hp0, cf.nX, Lp, m⟩ +
      3 * ((cf.eX.symm (packBundleEquiv (canonPackSetup cf.G hd hL cf.eX) cf.eX bIdx).1).val *
        lanePackQ (2 ^ m)))
    (hPM : PackPlanPieceMem wm ⟨hp0, cf.nX, Lp, m⟩ cf b hd_pos
      (canonPackSetup cf.G hd hL cf.eX) (bIdx.val * lanePackQ (2 ^ m))) :
    let pt : PackPlanPtrs := ⟨hp0, cf.nX, Lp, m⟩
    let P := canonPackSetup cf.G hd hL cf.eX
    let clQ : List ℕ :=
      [80, 81, 88, 89, 90, 91, 92, 93, 94, 95, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252]
    packPlanRuns w R A u Dc
      (hForRange dvJ dvJBnd (eC 0) (eC (lanePackQ (2 ^ m))) (packPlanHPhase3QBody m)) wm om
      (lanePackQ (2 ^ m) * (packPlanPhase3QCost w + 174) + 126)
      (fun w' => PackPlanPieceMem w' pt cf b hd_pos P ((bIdx.val + 1) * lanePackQ (2 ^ m)) ∧
        packPlanFr clQ pt.aArr pt.vertHdr wm w') := by
  intro pt P clQ
  have hw1_le : 1 ≤ w := le_trans (by decide) hw
  have hnX : 1 ≤ cf.nX := by
    by_contra h
    have h0 : cf.nX = 0 := Nat.eq_zero_of_not_pos h
    have hlt0 : bIdx.val < 0 := bIdx.isLt.trans_eq (by rw [h0]; simp)
    exact Nat.not_lt_zero _ hlt0
  obtain ⟨hLw, _, _, _, _, _, hmw, hJw, _, h2Lw, _, _⟩ := packPlan_bounds_of_heap hw hnX hEnd
  have hQw : lanePackQ (2 ^ m) < 2 ^ w := lt_trans (packPlan_param_lt_J m).2.2.2.1 hJw
  obtain ⟨hPosEq, hA0Eq, hNPEq, hBEq, hGEq, _⟩ := packPlan_num_eqs cf hd hL
  have hpoolw : pt.pool < 2 ^ w := by
    rw [pt.pool_eq]; exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_add_right _ _) hp0) hEnd
  have hhp300 : 300 ≤ hp0 := le_trans h300 hlo
  obtain ⟨ho_cd, ho_on, ho_aA, ho_og, ho_vh, ho_pl, ho_G⟩ := ppl_pt_p3_ord pt
  have hcd_aA : pt.cdTbl + 3 * (cf.nX * lanePackQ (2 ^ m)) ≤ pt.aArr :=
    le_trans ho_on (le_trans (Nat.le_add_right _ _) (le_of_eq ho_aA))
  have hhp_aA : hp0 ≤ pt.aArr :=
    le_trans ho_cd (le_trans (Nat.le_add_right _ _) hcd_aA)
  have haA_pl : pt.aArr ≤ pt.pool := le_trans ho_og (le_trans ho_vh ho_pl)
  have haArr300 : 300 ≤ pt.aArr := le_trans hhp300 hhp_aA
  have hAw : cf.nX * 2 ^ (lanePackBits m + Lp) * 2 ^ m < 2 ^ w :=
    lt_of_le_of_lt (le_trans (Nat.le_add_left _ pt.oldToNtt)
      (le_trans (le_of_eq ho_aA) haA_pl)) hpoolw
  have hGw : graphP + 6 * (cf.nX * 2 ^ m) < 2 ^ w :=
    lt_of_le_of_lt (le_trans hgHi (le_trans hhp_aA haA_pl)) hpoolw
  have hcdw : pt.cdTbl + 3 * (cf.nX * lanePackQ (2 ^ m)) < 2 ^ w :=
    lt_of_le_of_lt (le_trans hcd_aA haA_pl) hpoolw
  have hns := (packPlanHPhase3QBody_wf (K := lanePackJ (2 ^ m)) le_rfl).2.2
  let β := packBundleEquiv P cf.eX bIdx
  refine packPlan_mono le_rfl
    (packPlan_for0C hw dvJ dvJBnd (by decide) (by decide) (by decide) (lanePackQ (2 ^ m))
      (packPlanHPhase3QBody m) (packPlanPhase3QCost w) hns hwm hQw
      (fun k w' => PackPlanPieceMem w' pt cf b hd_pos P (bIdx.val * lanePackQ (2 ^ m) + k) ∧
        packPlanFr clQ pt.aArr pt.vertHdr wm w')
      (fun k w1 w2 heq ⟨h1, h2⟩ =>
        ⟨packPlanPieceMem_frame hA0Eq hGEq h1 fun x hx _ =>
           (heq x (le_trans (by decide) (le_trans haArr300 hx))
             (packPlan_ne_reg (le_trans haArr300 hx) (by decide))
             (packPlan_ne_reg (le_trans haArr300 hx) (by decide))).symm,
         packPlan_fr_idx_bnd rfl rfl heq h2⟩)
      ⟨hPM, packPlanFr_refl _ _ _ _⟩
      (fun k w1 om1 hk hw1 hj hjb ⟨hprev, hfr⟩ => ?_))
    (fun w' _ ⟨h1, h2⟩ => ⟨by
      have he : (bIdx.val + 1) * lanePackQ (2 ^ m) =
          bIdx.val * lanePackQ (2 ^ m) + lanePackQ (2 ^ m) := by ring
      rw [he]; exact h1, h2⟩)
  let q : Fin (lanePackQ (2 ^ m)) := ⟨k, hk⟩
  have hgam_lt : bIdx.val * lanePackQ (2 ^ m) + k < packPlanNumG cf.nX Lp m :=
    packPlan_mulAdd_lt (bIdx.isLt.trans_eq hBEq) hk
  let γ : Fin (cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m)) :=
    ⟨bIdx.val * lanePackQ (2 ^ m) + k, hgam_lt.trans_eq hGEq.symm⟩
  have hγ_eq : packPieceEquiv P cf.eX γ = (β, q) := ppl_piece_apply P cf.eX bIdx q γ rfl
  have hEnv1 := hEnv.frame (by rfl) (Or.inr haArr300) hfr
  have hpre_eq : ∀ x, 300 ≤ x → x < pt.aArr → w1 x = wm x := fun x hx hlt =>
    packPlanFr_heap hfr rfl hx (Or.inl hlt)
  have hGT1 : PackGraphTblMem w1 graphP cf :=
    packGraphTblMem_frame hGT fun x hx1 hx2 => by
      rw [hd] at hx2
      exact hpre_eq x (le_trans h300 (le_trans hgLo hx1))
        (lt_of_lt_of_le hx2 (le_trans hgHi hhp_aA))
  have hCd1 : PackPlanCdMem w1 pt.cdTbl cf P :=
    packPlanCdMem_frame hCd fun x hx1 hx2 =>
      hpre_eq x (le_trans hhp300 (le_trans ho_cd hx1)) (lt_of_lt_of_le hx2 hcd_aA)
  have hgamw : bIdx.val * lanePackQ (2 ^ m) + k < 2 ^ w :=
    lt_trans hgam_lt (lt_of_le_of_lt ho_G hpoolw)
  dsimp only [packPlanHPhase3QBody, mSeqList, packPlanPhase3QCost]
  refine packPlan_cost (c1 := (132 * w + 2330) + (720 + (330 * w + 5490))) (le_of_eq (by ring)) ?_
  refine packPlan_seq hw1_le hw1
    (ppl_phase3_findF hw hw1 cf hd hL hd_pos β q hLw hmw h2Lw hAw hgamw
      (le_trans h300 hgLo) hGw (le_trans hhp300 ho_cd) hcdw
      hEnv1.curL hEnv1.curGraph hj
      (ppl_keep_ge hfr haArr300 (by decide) rfl hX)
      (ppl_keep_ge hfr haArr300 (by decide) rfl hCB)
      (ppl_keep_ge hfr haArr300 (by decide) rfl hGB)
      (ppl_keep_ge hfr haArr300 (by decide) rfl hCDB) hGT1 hCd1)
    fun w2 hw2 ⟨vg2, vf2, f2⟩ => ?_
  have vf2' : w2 95 = ((canonArcEquiv cf hd_pos).symm
      (canonCdOld P (packPieceEquiv P cf.eX γ))).val := by
    rw [hγ_eq]; exact vf2
  have hEnv2 := hEnv1.frame (by rfl) (Or.inl rfl) f2
  have hprev2 : PackPlanPieceMem w2 pt cf b hd_pos P γ.val :=
    packPlanPieceMem_frame hA0Eq hGEq hprev fun x hx _ =>
      ppl_keepH_empty f2 rfl (le_trans haArr300 hx) rfl
  have hpre2 : ∀ x, 300 ≤ x → x < pt.aArr → w2 x = wm x := fun x hx hlt =>
    ppl_keepH_empty f2 rfl hx (hpre_eq x hx hlt)
  refine packPlan_mono le_rfl
    (ppl_phase3_qTail hw hw2 pt h300 hlo hpoolw hPosEq hA0Eq hNPEq hGEq hNtt
      hFG.1 hFG.2 hpre2 γ hEnv2 hprev2 vg2 vf2')
    fun w4 _ ⟨hpm4, s24⟩ => ?_
  have s14 := packPlanFr_trans (packPlanFr_widen_empty rfl f2) s24
  exact ⟨ppl_keep_ge s14 haArr300 (by decide) rfl hj,
    ppl_keep_ge s14 haArr300 (by decide) rfl hjb,
    by rw [← Nat.add_assoc]; exact hpm4,
    packPlanFr_trans hfr (packPlanFr_widen rfl le_rfl le_rfl s14)⟩

/-- Correctness of Phase 3 (`aArr`, `supArcs`, `oldToGam`, `nttToGam`, `gamToCd`). -/
lemma packPlan_phase3 {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w)
    (cf : CanonCfg) (b : cf.G.Arc → ℕ) {m Lp : ℕ}
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + Lp) (hd_pos : 0 < cf.G.d)
    {hpLo hp0 graphP colP phiP fgPtr vTblP aTblP slotInvP : ℕ}
    (hnX : 1 ≤ cf.nX) (h300 : 300 ≤ hpLo) (hlo : hpLo ≤ hp0)
    (hEnd : hp0 + packPlanHeapSz cf.nX Lp m < 2 ^ w)
    (hgLo : hpLo ≤ graphP) (hgHi : graphP + 6 * (cf.nX * 2 ^ m) ≤ hp0)
    (hphLo : hpLo ≤ phiP) (hphHi : phiP + cf.nX ≤ hp0)
    (hsi300 : 300 ≤ slotInvP) (hsiHi : slotInvP + 2 ^ m ≤ hp0)
    (hEnv : PackPlanEnv wm ⟨hp0, cf.nX, Lp, m⟩ graphP colP phiP fgPtr vTblP aTblP slotInvP)
    (hGT : PackGraphTblMem wm graphP cf)
    (hPC : PackColorMem wm colP phiP cf hd hL)
    (hSI : ∀ i : Fin (2 ^ m), wm (slotInvP + i.val) = vecToNat ((canonSlotEquiv m).symm i))
    (hCd : PackPlanCdMem wm (PackPlanPtrs.cdTbl ⟨hp0, cf.nX, Lp, m⟩) cf
      (canonPackSetup cf.G hd hL cf.eX))
    (hNtt : PackPlanNttMem wm (PackPlanPtrs.oldToNtt ⟨hp0, cf.nX, Lp, m⟩) cf b hd_pos
      (canonPackSetup cf.G hd hL cf.eX))
    (hFG :
      let S := packDummy b
      let P := canonPackSetup cf.G hd hL cf.eX
      let cV1 := packPhase1PosEquiv P cf.eX
      let cA1 := mergeExtArcEquiv (sh := laneShape cf.G b) (canonArcEquiv cf hd_pos) cV1
        P.phase1Map
      FGMem wm fgPtr (canonPackS4 P S) cV1 (packPhase3ArcEquiv P S cf.eX cA1) hpLo hp0 ∧
      wm (fgPtr + 3) = aTblP) :
    let pt : PackPlanPtrs := ⟨hp0, cf.nX, Lp, m⟩
    packPlanRuns w R A u Dc (packPlanHPhase3 m) wm om (packPlanPhase3Cost cf.nX Lp m w)
      (fun w' => PackPlanPieceMem w' pt cf b hd_pos (canonPackSetup cf.G hd hL cf.eX)
          (packPlanNumG cf.nX Lp m) ∧
        packPlanFr packPlanWorkClobs pt.aArr pt.vertHdr wm w') := by
  intro pt
  let P := canonPackSetup cf.G hd hL cf.eX
  have hw1_le : 1 ≤ w := le_trans (by decide) hw
  obtain ⟨_, hLpw, hbw, hjlw, h2m2w, hm2w, hmw, hJw, hQh, h2Lw, _, _⟩ :=
    packPlan_bounds_of_heap hw hnX hEnd
  have h2mw : 2 ^ m < 2 ^ w := lt_trans (packPlan_param_lt_J m).2.1 hJw
  obtain ⟨_, hA0Eq, _, hBEq, hGEq, _⟩ := packPlan_num_eqs cf hd hL
  have hpoolw : pt.pool < 2 ^ w := by
    rw [pt.pool_eq]; exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_add_right _ _) hp0) hEnd
  have hhp300 : 300 ≤ hp0 := le_trans h300 hlo
  have hord : hp0 ≤ pt.cdTbl ∧ pt.cdTbl + 3 * (cf.nX * lanePackQ (2 ^ m)) ≤ pt.oldToNtt ∧
      pt.oldToNtt + packPlanNumA0 cf.nX Lp m = pt.aArr ∧ pt.aArr ≤ pt.pool ∧
      packPlanNumG cf.nX Lp m ≤ pt.pool := by
    have hc := pt.chain; dsimp only [pt] at hc ⊢; omega
  have hhp_a : hp0 ≤ pt.aArr :=
    le_trans hord.1 (le_trans (Nat.le_add_right _ _)
      (le_trans hord.2.1 (le_trans (Nat.le_add_right _ _) (le_of_eq hord.2.2.1))))
  have haArr300 : 300 ≤ pt.aArr := le_trans hhp300 hhp_a
  have hhpw : hp0 < 2 ^ w := lt_of_le_of_lt (le_trans hhp_a hord.2.2.2.1) hpoolw
  have hns := (packPlanHPhase3BBody_wf (K := lanePackJ (2 ^ m)) le_rfl).2.2
  refine packPlan_mono le_rfl
    (packPlan_for0V hw dvI dvIBnd packPlanRNumB (by decide) (by decide) (by decide)
      (by decide) (by decide) (packPlanNumB cf.nX Lp m)
      (packPlanHPhase3BBody m) (packPlanPhase3BCost m w) hns hwm hEnv.rNumB
      (fun k w' => PackPlanPieceMem w' pt cf b hd_pos P (k * lanePackQ (2 ^ m)) ∧
        packPlanFr packPlanWorkClobs pt.aArr pt.vertHdr wm w')
      (fun k w1 w2 heq ⟨h1, h2⟩ =>
        ⟨packPlanPieceMem_frame hA0Eq hGEq h1 fun x hx _ =>
           (heq x (le_trans (by decide) (le_trans haArr300 hx))
             (packPlan_ne_reg (le_trans haArr300 hx) (by decide))
             (packPlan_ne_reg (le_trans haArr300 hx) (by decide))).symm,
         packPlan_fr_idx_bnd rfl rfl heq h2⟩)
      ⟨fun _ h => by rw [Nat.zero_mul] at h; exact absurd h (Nat.not_lt_zero _),
       packPlanFr_refl _ _ _ _⟩
      (fun k w1 om1 hk hw1 hi hib ⟨hprev, hfr⟩ => ?_))
    (fun _ _ h => h)
  let bIdx : Fin (cf.nX * cf.G.d * lanePackJ (2 ^ m) * 2 ^ Lp) := ⟨k, hk.trans_eq hBEq.symm⟩
  let β := packBundleEquiv P cf.eX bIdx
  let ix := cf.eX.symm β.1
  obtain ⟨dg, dj, dh, dx⟩ := ppl_decode_bundle cf hd hL bIdx
  have hEnv1 := hEnv.frame (by rfl) (Or.inr haArr300) hfr
  dsimp only [packPlanHPhase3BBody, mSeqList, packPlanPhase3BCost]
  refine packPlan_cost
    (c1 := 840 + ((198 * w + 1530) + (lanePackQ (2 ^ m) * (packPlanPhase3QCost w + 174) + 126)))
    (by dsimp only [packPlanPhase3QCost]; exact le_of_eq (by ring)) ?_
  refine packPlan_seq hw1_le hw1
    (ppl_phase3_dec1 hw hw1 hLpw hjlw hmw hJw h2mw hi hEnv1.rLp hEnv1.rTwoLp)
    fun w2 hw2 ⟨vg, vj, vh, vx, f2⟩ => ?_
  rw [dg] at vg; rw [dj] at vj; rw [dh] at vh; rw [dx] at vx
  have hEnv2 := hEnv1.frame (by rfl) (Or.inl rfl) f2
  have hh_lt : β.2.1.val < 2 ^ m := β.2.1.isLt.trans_eq hd
  have hmS2 : w2 (slotInvP + β.2.1.val) = vecToNat (P.slotEquiv.symm β.2.1) :=
    ppl_keepH_empty f2 rfl (le_trans hsi300 (Nat.le_add_right _ _))
      ((packPlanFr_heap hfr rfl (le_trans hsi300 (Nat.le_add_right _ _))
        (Or.inl (lt_of_lt_of_le (Nat.add_lt_add_left hh_lt _)
          (le_trans hsiHi hhp_a)))).trans (hSI ⟨β.2.1.val, hh_lt⟩))
  have hphi_eq : wm (phiP + ix.val) = vecToNat (P.phi β.1) := by
    have hp : P.phi (cf.eX ix) =
        canonTagEquiv m ⟨wm (phiP + ix.val), packColorMem_phi_lt hPC ix⟩ :=
      packColorMem_phi_eq hPC ix
    rw [cf.eX.apply_symm_apply] at hp
    exact (ppl_vecToNat_canonTag _).symm.trans (congrArg vecToNat hp).symm
  have hmP2 : w2 (phiP + ix.val) = vecToNat (P.phi β.1) :=
    ppl_keepH_empty f2 rfl (le_trans h300 (le_trans hphLo (Nat.le_add_right _ _)))
      ((packPlanFr_heap hfr rfl (le_trans h300 (le_trans hphLo (Nat.le_add_right _ _)))
        (Or.inl (lt_of_lt_of_le (Nat.add_lt_add_left ix.isLt _)
          (le_trans hphHi hhp_a)))).trans hphi_eq)
  have hcBw : packPlanCLaneBase P β < 2 ^ w :=
    lt_trans ((ppl_cLaneBase_lt P β).trans_eq (by rw [hL])) h2Lw
  have hbQw : k * lanePackQ (2 ^ m) < 2 ^ w :=
    lt_of_le_of_lt (le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt hk)) hord.2.2.2.2) hpoolw
  have hcdw : pt.cdTbl + 3 * (ix.val * lanePackQ (2 ^ m)) < 2 ^ w :=
    lt_of_le_of_lt (le_trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 3
        (Nat.mul_le_mul_right _ (Nat.le_of_lt ix.isLt))) _)
      (le_trans hord.2.1 (le_trans (Nat.le_add_right _ _)
        (le_trans (le_of_eq hord.2.2.1) hord.2.2.2.1)))) hpoolw
  refine packPlan_seq hw1_le hw2
    (ppl_phase3_dec2 hw hw2 hm2w h2m2w hbw hQh
      hsi300 (lt_of_lt_of_le (Nat.add_lt_add_left hh_lt _) hsiHi |>.trans hhpw)
      (le_trans h300 hphLo)
      (lt_of_lt_of_le (Nat.add_lt_add_left ix.isLt _) hphHi |>.trans hhpw)
      hcBw hbQw hcdw (ppl_keep_empty f2 (by decide) rfl hi) vg vj vh vx
      hEnv2.rSlotInv hEnv2.phiArr hEnv2.rCdTbl hmS2 hmP2)
    fun w3 hw3 ⟨vcb, vgb, vcdb, f3⟩ => ?_
  have s13 : packPlanFr [88, 89, 90, 91, 92, 254, 255, 256, 257] 0 0 w1 w3 :=
    packPlanFr_trans (packPlanFr_widen_empty rfl f2) (packPlanFr_widen_empty rfl f3)
  have hpre3 : ∀ x, 300 ≤ x → x < pt.aArr → w3 x = wm x := fun x hx hlt =>
    ppl_keepH_empty s13 rfl hx (packPlanFr_heap hfr rfl hx (Or.inl hlt))
  have hGT3 : PackGraphTblMem w3 graphP cf := packGraphTblMem_frame hGT fun x hx1 hx2 => by
    rw [hd] at hx2
    exact hpre3 x (le_trans h300 (le_trans hgLo hx1)) (lt_of_lt_of_le hx2 (le_trans hgHi hhp_a))
  have hCd3 : PackPlanCdMem w3 pt.cdTbl cf P := packPlanCdMem_frame hCd fun x hx1 hx2 =>
    hpre3 x (le_trans hhp300 (le_trans hord.1 hx1))
      (lt_of_lt_of_le hx2 (le_trans hord.2.1
        (le_trans (Nat.le_add_right _ _) (le_of_eq hord.2.2.1))))
  have hNtt3 : PackPlanNttMem w3 pt.oldToNtt cf b hd_pos P :=
    packPlanNttMem_frame hNtt fun x hx1 hx2 => by
    rw [hA0Eq] at hx2
    exact hpre3 x (le_trans hhp300 (le_trans hord.1 (le_trans (Nat.le_add_right _ _)
      (le_trans hord.2.1 hx1)))) (hx2.trans_eq hord.2.2.1)
  have hFG3 := fgMem_frame hFG.1 fun x hx1 hx2 =>
    hpre3 x (le_trans h300 hx1) (lt_of_lt_of_le hx2 hhp_a)
  have hfg3_lt : fgPtr + 3 < hp0 := by
    have ⟨_, _, _, h4, hv, ha, _, _⟩ := hFG.1
    exact lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 3 < 4) fgPtr)
      (le_trans h4 (le_trans (Nat.le_add_right _ _) (le_trans hv
        (le_trans (Nat.le_add_right _ _) ha))))
  have haEq3 : w3 (fgPtr + 3) = aTblP :=
    (hpre3 _ (le_trans h300 (le_trans hFG.1.2.2.1 (Nat.le_add_right _ _)))
      (lt_of_lt_of_le hfg3_lt hhp_a)).trans hFG.2
  have hPM3 := packPlanPieceMem_frame hA0Eq hGEq hprev fun x hx _ =>
    ppl_keepH_empty s13 rfl (le_trans haArr300 hx) rfl
  refine packPlan_mono le_rfl
    (ppl_phase3_qLoop hw hw3 cf b hd hL hd_pos bIdx h300 hlo hEnd hgLo hgHi
      (hEnv2.frame (by rfl) (Or.inl rfl) f3) hGT3 hCd3 hNtt3 ⟨hFG3, haEq3⟩
      (ppl_keep_empty f3 (by decide) rfl vx) vcb vgb vcdb hPM3)
    fun w4 _ ⟨hPM4, f4⟩ => ?_
  have s14 : packPlanFr
      [80, 81, 88, 89, 90, 91, 92, 93, 94, 95,
       243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 254, 255, 256, 257]
      pt.aArr pt.vertHdr w1 w4 :=
    packPlanFr_trans (packPlanFr_widen_empty rfl s13) (packPlanFr_widen rfl le_rfl le_rfl f4)
  exact ⟨ppl_keep_ge s14 haArr300 (by decide) rfl hi,
    ppl_keep_ge s14 haArr300 (by decide) rfl hib,
    hPM4, packPlanFr_trans hfr (packPlanFr_widen rfl le_rfl le_rfl s14)⟩

/-- Lookup corollary: `oldToGam` inverts `canonCdOld` on every non-TT old arc. -/
private lemma ppl_oldToGam_lookup {wm : ℕ → ℕ} {pt : PackPlanPtrs} {cf : CanonCfg}
    {b : cf.G.Arc → ℕ} {hd_pos : 0 < cf.G.d} {P : LanePackSetup cf.G}
    (hG : cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) =
      packPlanNumG pt.nX pt.Lp pt.m)
    (hPM : PackPlanPieceMem wm pt cf b hd_pos P (packPlanNumG pt.nX pt.Lp pt.m))
    (f : cf.G.Arc) (hf : ¬ P.thickThick f) :
    wm (pt.oldToGam + ((canonArcEquiv cf hd_pos).symm f).val) =
      ((packPieceEquiv P cf.eX).symm (canonCdInv P f hf)).val := by
  let γ := (packPieceEquiv P cf.eX).symm (canonCdInv P f hf)
  have h := (hPM γ (γ.isLt.trans_eq hG)).1
  rw [Equiv.apply_symm_apply, canonCdOld_canonCdInv] at h
  exact h

/-- Lookup corollary: `nttToGam` inverts `canonCdSub` on every non-TT phase-1 arc. -/
private lemma ppl_nttToGam_lookup {wm : ℕ → ℕ} {pt : PackPlanPtrs} {cf : CanonCfg}
    {b : cf.G.Arc → ℕ} {hd_pos : 0 < cf.G.d} {P : LanePackSetup cf.G}
    (hG : cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) =
      packPlanNumG pt.nX pt.Lp pt.m)
    (hPM : PackPlanPieceMem wm pt cf b hd_pos P (packPlanNumG pt.nX pt.Lp pt.m))
    (e' : {e : (P.phase1 (packDummy b)).Arc // ¬ P.thickThick e.1}) :
    let S := packDummy b
    let cA1 := mergeExtArcEquiv (sh := laneShape cf.G b) (canonArcEquiv cf hd_pos)
      (packPhase1PosEquiv P cf.eX) P.phase1Map
    wm (pt.nttToGam + ((packNonTTEquiv P S cA1).symm e').val) =
      ((packPieceEquiv P cf.eX).symm (canonCdInv P e'.1.1 e'.2)).val := by
  let γ := (packPieceEquiv P cf.eX).symm (canonCdInv P e'.1.1 e'.2)
  have h := (hPM γ (γ.isLt.trans_eq hG)).2.1
  have hsub : canonCdSub P (packDummy b) (canonCdInv P e'.1.1 e'.2) = e' :=
    Subtype.ext (Subtype.ext (canonCdOld_canonCdInv P e'.1.1 e'.2))
  rw [Equiv.apply_symm_apply, hsub] at h
  exact h

end PackPlanPhase3

/-! ### §4: Phase 4a (Per-Vertex `sitePairs` Builder) -/

section PackPlanPhase4a

/-- Contiguous list of `(γIdx, v₀)` pairs stored at `base`. -/
def PackPlanPairsMem (wm : ℕ → ℕ) (base : ℕ) (ls : List (ℕ × ℕ)) : Prop :=
  ∀ (k : ℕ) (hk : k < ls.length),
    wm (base + 2 * k) = (ls[k]'hk).1 ∧ wm (base + 2 * k + 1) = (ls[k]'hk).2

lemma packPlan_pairs_frame {w1 w2 : ℕ → ℕ} {base : ℕ} {ls : List (ℕ × ℕ)}
    (h : PackPlanPairsMem w1 base ls)
    (hf : ∀ x, base ≤ x → x < base + 2 * ls.length → w2 x = w1 x) :
    PackPlanPairsMem w2 base ls := fun k hk =>
  ⟨(hf _ (by omega) (by omega)).trans (h k hk).1,
   (hf _ (by omega) (by omega)).trans (h k hk).2⟩

private lemma ppl_pairs_append {wm : ℕ → ℕ} {base : ℕ} {l1 l2 : List (ℕ × ℕ)}
    (h1 : PackPlanPairsMem wm base l1)
    (h2 : PackPlanPairsMem wm (base + 2 * l1.length) l2) :
    PackPlanPairsMem wm base (l1 ++ l2) := by
  intro k hk
  rw [List.length_append] at hk
  by_cases hlt : k < l1.length
  · simp only [List.getElem_append_left hlt]; exact h1 k hlt
  · simp only [List.getElem_append_right (Nat.le_of_not_lt hlt)]
    have heq : base + 2 * k = base + 2 * l1.length + 2 * (k - l1.length) := by omega
    rw [heq]; exact h2 (k - l1.length) (by omega)

/-- Postcondition: emits `ls` as pairs at `hp`, advancing `dvHeap` to `hp + 2 * ls.length`. -/
def PackPlanEmits (cl : List ℕ) (wm w' : ℕ → ℕ) (hp : ℕ) (ls : List (ℕ × ℕ)) : Prop :=
  w' dvHeap = hp + 2 * ls.length ∧ PackPlanPairsMem w' hp ls ∧
    packPlanFr cl hp (hp + 2 * ls.length) wm w'

private lemma ppl_emits_nil {cl1 cl2 : List ℕ} {w0 w1 : ℕ → ℕ} {hp : ℕ}
    (hs : packPlanSubB cl1 cl2 = true) (hnh : packPlanNotInB dvHeap cl1 = true)
    (hHp : w0 dvHeap = hp) (hf : packPlanFr cl1 0 0 w0 w1) :
    PackPlanEmits cl2 w0 w1 hp [] :=
  ⟨by simpa using ppl_keep_empty hf (by decide) hnh hHp,
   fun _ h => absurd h (Nat.not_lt_zero _),
   packPlanFr_widen_empty hs hf⟩

private lemma ppl_emits_pre {cl1 cl2 cl : List ℕ} {w0 w1 w2 : ℕ → ℕ} {hp : ℕ}
    {ls : List (ℕ × ℕ)} (hs1 : packPlanSubB cl1 cl = true) (hs2 : packPlanSubB cl2 cl = true)
    (f1 : packPlanFr cl1 0 0 w0 w1) (e2 : PackPlanEmits cl2 w1 w2 hp ls) :
    PackPlanEmits cl w0 w2 hp ls :=
  ⟨e2.1, e2.2.1, packPlanFr_trans (packPlanFr_widen_empty hs1 f1)
    (packPlanFr_widen hs2 le_rfl le_rfl e2.2.2)⟩

private lemma ppl_emits_app {cl1 cl2 cl : List ℕ} {w0 w1 w2 : ℕ → ℕ} {hp : ℕ}
    {l1 l2 : List (ℕ × ℕ)} (hhp : 300 ≤ hp) (hcl2 : packPlanAllLt300B cl2 = true)
    (hs1 : packPlanSubB cl1 cl = true) (hs2 : packPlanSubB cl2 cl = true)
    (e1 : PackPlanEmits cl1 w0 w1 hp l1) (e2 : PackPlanEmits cl2 w1 w2 (hp + 2 * l1.length) l2) :
    PackPlanEmits cl w0 w2 hp (l1 ++ l2) := by
  have hlen : hp + 2 * l1.length + 2 * l2.length = hp + 2 * (l1 ++ l2).length := by
    rw [List.length_append]; omega
  refine ⟨e2.1.trans hlen, ppl_pairs_append (packPlan_pairs_frame e1.2.1 fun x hx1 hx2 =>
      packPlanFr_heap e2.2.2 hcl2 (le_trans hhp hx1) (Or.inl hx2)) e2.2.1, ?_⟩
  rw [← hlen]
  exact packPlanFr_trans
    (packPlanFr_widen hs1 le_rfl (Nat.le_add_right _ _) e1.2.2)
    (packPlanFr_widen hs2 (Nat.le_add_right _ _) le_rfl e2.2.2)

private lemma ppl_emits_push {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (gS : ℕ) (vIt : ℕ ⊕ ℕ) {hp gv vv : ℕ}
    (hg : 32 ≤ gS ∧ gS < 300 ∧ gS ≠ dvHeap)
    (hv : Sum.elim (· < 2 ^ w) (fun r => 32 ≤ r ∧ r < 300 ∧ r ≠ dvHeap) vIt)
    (h300 : 300 ≤ hp) (hend : hp + 2 < 2 ^ w)
    (hHp : wm dvHeap = hp) (hG : wm gS = gv) (hV : packPlanItemVal wm vIt = vv) :
    packPlanRuns w R A u Dc (packPlanHWriteItems dvHeap [.inr gS, vIt]) wm om 400
      (fun w' => PackPlanEmits [dvHeap] wm w' hp [(gv, vv)]) := by
  have hok : ∀ it ∈ ([.inr gS, vIt] : List (ℕ ⊕ ℕ)),
      Sum.elim (· < 2 ^ w) (fun r => 32 ≤ r ∧ r < 300 ∧ r ≠ dvHeap) it := by
    intro it hit; simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl
    · exact hg
    · exact hv
  refine packPlan_mono (c1 := 200 * 2) (by decide)
    (packPlan_writeItems hw dvHeap (by decide) _ hwm hok hHp h300 hend)
    fun w' _ ⟨hp', hget, hf⟩ => ⟨hp', fun k hk => ?_, hf⟩
  have hgi : ∀ i (hi : i < 2), w' (hp + i) =
      packPlanItemVal wm (([.inr gS, vIt] : List (ℕ ⊕ ℕ))[i]'hi) := fun i hi => hget ⟨i, hi⟩
  have hk0 : k = 0 := by simp at hk; omega
  subst hk0
  exact ⟨(hgi 0 (by decide)).trans hG, (hgi 1 (by decide)).trans hV⟩

lemma packPlan_flatMap_take_succ {n : ℕ} {β : Type*} (seg : Fin n → List β)
    {k : ℕ} (hk : k < n) :
    ((List.finRange n).take (k + 1)).flatMap seg =
      ((List.finRange n).take k).flatMap seg ++ seg ⟨k, hk⟩ := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by rw [List.length_finRange]; exact hk),
    List.getElem_finRange, Option.toList_some, List.flatMap_append, List.flatMap_singleton]
  rfl

lemma packPlan_flatMap_take_len_le {n : ℕ} {β : Type*} (seg : Fin n → List β) (k : ℕ) :
    (((List.finRange n).take k).flatMap seg).length ≤ ((List.finRange n).flatMap seg).length := by
  conv_rhs => rw [← List.take_append_drop k (List.finRange n), List.flatMap_append,
    List.length_append]
  exact Nat.le_add_right _ _

/-- Generic `hForRange` rule emitting `(List.finRange hi).flatMap seg` sequentially at `hp`. -/
private lemma ppl_emits_for0 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (idx bnd : ℕ) (hidx : 32 ≤ idx ∧ idx < 300) (hbnd : 32 ≤ bnd ∧ bnd < 300)
    (hne : idx ≠ bnd) (hiE : HExpr) (body : MemStmt) (stepC hi hp : ℕ)
    (clB cl : List ℕ) (seg : Fin hi → List (ℕ × ℕ))
    (hns : body.NoStoreOut = true)
    (hhi_d : hiE.depth ≤ 32) (hhi_v : packPlanVarsInB hiE = true) (hhi_c : hExprCost w hiE ≤ 24)
    (hclB300 : packPlanAllLt300B clB = true) (hsB : packPlanSubB clB cl = true)
    (hci : cl.contains idx = true) (hcb : cl.contains bnd = true)
    (hni : packPlanNotInB idx clB = true) (hnb : packPlanNotInB bnd clB = true)
    (hhi_ne : dvHeap ≠ idx) (hhb_ne : dvHeap ≠ bnd)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w) (hhi_w : hi < 2 ^ w)
    (hhi_ev : ∀ wm1, (∀ a, 32 ≤ a → a ≠ idx → wm1 a = wm a) →
      hiE.LoadsGe 32 w R A Dc wm1 ∧ evalHExpr w R A Dc wm1 hiE = some hi)
    (hhp : 300 ≤ hp) (hend : hp + 2 * ((List.finRange hi).flatMap seg).length < 2 ^ w)
    (hHp : wm dvHeap = hp)
    (hStep : ∀ (k : Fin hi) (w1 om1 : ℕ → ℕ) (hp1 : ℕ),
      (∀ a, w1 a < 2 ^ w) → w1 idx = k.val → w1 dvHeap = hp1 →
      hp ≤ hp1 → hp1 + 2 * (seg k).length < 2 ^ w →
      packPlanFr cl hp hp1 wm w1 →
      packPlanRuns w R A u Dc body w1 om1 stepC (fun w2 => PackPlanEmits clB w1 w2 hp1 (seg k))) :
    packPlanRuns w R A u Dc (hForRange idx bnd (eC 0) hiE body) wm om
      (hi * (stepC + 174) + 126)
      (fun w' => PackPlanEmits cl wm w' hp ((List.finRange hi).flatMap seg)) := by
  have hcl_self : packPlanSubB cl cl = true := by
    simp [packPlanSubB]
  refine packPlan_mono le_rfl
    (packPlan_for0 hw idx bnd hidx hbnd hne hiE body stepC hi hns hhi_d hhi_v hhi_c
      hwm hhi_w hhi_ev
      (fun k w' => PackPlanEmits cl wm w' hp (((List.finRange hi).take k).flatMap seg))
      (fun k w1 w2 heq ⟨h1, h2, h3⟩ =>
        ⟨(heq dvHeap (by decide) hhi_ne hhb_ne).symm.trans h1,
         packPlan_pairs_frame h2 fun x hx _ =>
           (heq x (le_trans (by decide) (le_trans hhp hx))
             (packPlan_ne_reg (le_trans hhp hx) hidx.2)
             (packPlan_ne_reg (le_trans hhp hx) hbnd.2)).symm,
         packPlan_fr_idx_bnd hci hcb heq h3⟩)
      ⟨hHp, fun _ h => absurd h (Nat.not_lt_zero _), packPlanFr_refl _ _ _ _⟩
      (fun k w1 om1 hk hw1 hi1 hb1 e1 => ?_))
    (fun w' _ e => by
      have ht : (List.finRange hi).take hi = List.finRange hi :=
        List.take_of_length_le (by simp)
      rw [ht] at e; exact e)
  set pref := ((List.finRange hi).take k).flatMap seg
  have hsucc := packPlan_flatMap_take_succ seg hk
  have hle : pref.length + (seg ⟨k, hk⟩).length ≤ ((List.finRange hi).flatMap seg).length := by
    have := packPlan_flatMap_take_len_le seg (k + 1)
    rw [hsucc, List.length_append] at this; exact this
  have hhp1_w : hp + 2 * pref.length + 2 * (seg ⟨k, hk⟩).length < 2 ^ w := by omega
  refine packPlan_mono le_rfl
    (hStep ⟨k, hk⟩ w1 om1 (hp + 2 * pref.length) hw1 hi1 e1.1
      (Nat.le_add_right _ _) hhp1_w e1.2.2) fun w2 _ e2 => ?_
  have hhp1_300 : 300 ≤ hp + 2 * pref.length := le_trans hhp (Nat.le_add_right _ _)
  exact ⟨ppl_keep_ge e2.2.2 hhp1_300 hidx hni hi1,
    ppl_keep_ge e2.2.2 hhp1_300 hbnd hnb hb1,
    by rw [hsucc]; exact ppl_emits_app hhp hclB300 hcl_self hsB e1 e2⟩

private lemma ppl_emits_for0C {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (idx bnd : ℕ) (hidx : 32 ≤ idx ∧ idx < 300) (hbnd : 32 ≤ bnd ∧ bnd < 300)
    (hne : idx ≠ bnd) (hi : ℕ) (body : MemStmt) (stepC hp : ℕ)
    (clB cl : List ℕ) (seg : Fin hi → List (ℕ × ℕ))
    (hns : body.NoStoreOut = true)
    (hclB300 : packPlanAllLt300B clB = true) (hsB : packPlanSubB clB cl = true)
    (hci : cl.contains idx = true) (hcb : cl.contains bnd = true)
    (hni : packPlanNotInB idx clB = true) (hnb : packPlanNotInB bnd clB = true)
    (hhi_ne : dvHeap ≠ idx) (hhb_ne : dvHeap ≠ bnd)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w) (hhi_w : hi < 2 ^ w)
    (hhp : 300 ≤ hp) (hend : hp + 2 * ((List.finRange hi).flatMap seg).length < 2 ^ w)
    (hHp : wm dvHeap = hp)
    (hStep : ∀ (k : Fin hi) (w1 om1 : ℕ → ℕ) (hp1 : ℕ),
      (∀ a, w1 a < 2 ^ w) → w1 idx = k.val → w1 dvHeap = hp1 →
      hp ≤ hp1 → hp1 + 2 * (seg k).length < 2 ^ w →
      packPlanFr cl hp hp1 wm w1 →
      packPlanRuns w R A u Dc body w1 om1 stepC (fun w2 => PackPlanEmits clB w1 w2 hp1 (seg k))) :
    packPlanRuns w R A u Dc (hForRange idx bnd (eC 0) (eC hi) body) wm om
      (hi * (stepC + 174) + 126)
      (fun w' => PackPlanEmits cl wm w' hp ((List.finRange hi).flatMap seg)) :=
  ppl_emits_for0 hw idx bnd hidx hbnd hne (eC hi) body stepC hi hp clB cl seg hns
    (by simp [HExpr.depth]) rfl (by dsimp [hExprCost]; omega)
    hclB300 hsB hci hcb hni hnb hhi_ne hhb_ne hwm hhi_w
    (fun _ _ => ⟨trivial, evalHExpr_const hhi_w⟩) hhp hend hHp hStep

/-- Bundled read-only context for Phase 4 (everything below `pt.vertHdr` plus `PackPlanEnv`). -/
structure PackPlanP4Ctx (w : ℕ) (wm : ℕ → ℕ) (cf : CanonCfg) (b : cf.G.Arc → ℕ)
    {m Lp : ℕ} (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + Lp)
    (hd_pos : 0 < cf.G.d)
    (hpLo hp0 graphP colP phiP fgPtr vTblP aTblP slotInvP : ℕ) : Prop where
  hnX : 1 ≤ cf.nX
  h300 : 300 ≤ hpLo
  hlo : hpLo ≤ hp0
  hEnd : hp0 + packPlanHeapSz cf.nX Lp m < 2 ^ w
  hgLo : hpLo ≤ graphP
  hgHi : graphP + 6 * (cf.nX * 2 ^ m) ≤ hp0
  env : PackPlanEnv wm ⟨hp0, cf.nX, Lp, m⟩ graphP colP phiP fgPtr vTblP aTblP slotInvP
  gt : PackGraphTblMem wm graphP cf
  dot : PackPlanDotMem wm (PackPlanPtrs.dotTbl ⟨hp0, cf.nX, Lp, m⟩) cf
    (canonPackSetup cf.G hd hL cf.eX)
  pm : PackPlanPieceMem wm ⟨hp0, cf.nX, Lp, m⟩ cf b hd_pos
    (canonPackSetup cf.G hd hL cf.eX) (packPlanNumG cf.nX Lp m)
  fg :
    let S := packDummy b
    let P := canonPackSetup cf.G hd hL cf.eX
    let cV1 := packPhase1PosEquiv P cf.eX
    let cA1 := mergeExtArcEquiv (sh := laneShape cf.G b) (canonArcEquiv cf hd_pos) cV1 P.phase1Map
    FGMem wm fgPtr (canonPackS4 P S) cV1 (packPhase3ArcEquiv P S cf.eX cA1) hpLo hp0
  hvEq : wm (fgPtr + 2) = vTblP
  haEq : wm (fgPtr + 3) = aTblP

lemma packPlan_pt_p4_ord (pt : PackPlanPtrs) {w : ℕ} (h300 : 300 ≤ pt.hp0)
    (hEnd : pt.hp0 + packPlanHeapSz pt.nX pt.Lp pt.m < 2 ^ w) :
    pt.hp0 ≤ pt.dotTbl ∧ pt.dotTbl + pt.nX * 2 ^ (pt.m + 2) ≤ pt.aArr ∧
    pt.aArr ≤ pt.oldToGam ∧ pt.oldToGam + packPlanNumA0 pt.nX pt.Lp pt.m = pt.nttToGam ∧
    pt.nttToGam + packPlanNumG pt.nX pt.Lp pt.m = pt.gamToCd ∧
    pt.gamToCd + packPlanNumG pt.nX pt.Lp pt.m = pt.vertHdr ∧
    pt.vertHdr + 9 * packPlanNumV pt.nX pt.Lp pt.m = pt.uRel ∧
    pt.uRel + 2 * packPlanNumG pt.nX pt.Lp pt.m = pt.wRel ∧
    pt.wRel + 2 * packPlanNumG pt.nX pt.Lp pt.m = pt.pool ∧
    300 ≤ pt.vertHdr ∧ 300 ≤ pt.pool ∧
    pt.pool + packPlanNumV pt.nX pt.Lp pt.m * packPlanPerVertHeap pt.m < 2 ^ w ∧
    packPlanNumA0 pt.nX pt.Lp pt.m < 2 ^ w ∧
    8 * packPlanNumG pt.nX pt.Lp pt.m < 2 ^ w := by
  have hc := pt.chain
  have hpe := pt.pool_eq
  unfold packPlanHeapSz at hEnd
  refine ⟨by omega, by omega, by omega, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.2.2.2.2, by omega, by omega, by omega, by omega, by omega⟩

lemma PackPlanP4Ctx.frame {w : ℕ} {w1 w2 : ℕ → ℕ} {cf : CanonCfg} {b : cf.G.Arc → ℕ}
    {m Lp : ℕ} {hd : cf.G.d = 2 ^ m} {hL : cf.G.L = lanePackBits m + Lp} {hd_pos : 0 < cf.G.d}
    {hpLo hp0 graphP colP phiP fgPtr vTblP aTblP slotInvP lo hi : ℕ} {cl : List ℕ}
    (C : PackPlanP4Ctx w w1 cf b hd hL hd_pos hpLo hp0 graphP colP phiP fgPtr vTblP aTblP slotInvP)
    (hs : packPlanSubB cl (dvHeap :: packPlanWorkClobs) = true)
    (hlo : lo = hi ∨ PackPlanPtrs.vertHdr ⟨hp0, cf.nX, Lp, m⟩ ≤ lo)
    (hf : packPlanFr cl lo hi w1 w2) :
    PackPlanP4Ctx w w2 cf b hd hL hd_pos hpLo hp0 graphP colP phiP fgPtr vTblP aTblP slotInvP := by
  let pt : PackPlanPtrs := ⟨hp0, cf.nX, Lp, m⟩
  have ho := packPlan_pt_p4_ord pt (le_trans C.h300 C.hlo) C.hEnd
  have hcl300 : packPlanAllLt300B cl = true := by
    simp only [packPlanAllLt300B, List.all_eq_true, decide_eq_true_eq]
    intro x hx
    have hmem : x ∈ dvHeap :: packPlanWorkClobs := by
      simp only [packPlanSubB, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hs
      exact hs x hx
    have hall : packPlanAllLt300B (dvHeap :: packPlanWorkClobs) = true := rfl
    simp only [packPlanAllLt300B, List.all_eq_true, decide_eq_true_eq] at hall
    exact hall x hmem
  have hv300 : 300 ≤ pt.vertHdr := ho.2.2.2.2.2.2.2.2.2.1
  have hpre : ∀ x, 300 ≤ x → x < pt.vertHdr → w2 x = w1 x := fun x hx hlt =>
    packPlanFr_heap hf hcl300 hx (by
      rcases hlo with rfl | hge
      · exact lt_or_ge x lo
      · exact Or.inl (lt_of_lt_of_le hlt hge))
  have hhp_v : hp0 ≤ pt.vertHdr := by dsimp only [pt] at ho ⊢; omega
  have hdot_v : pt.dotTbl + cf.nX * 2 ^ (m + 2) ≤ pt.vertHdr := by dsimp only [pt] at ho ⊢; omega
  obtain ⟨_, hA0Eq, _, _, hGEq, _⟩ := packPlan_num_eqs cf hd hL
  have hfg4 : fgPtr + 4 ≤ hp0 := by
    have ⟨_, _, _, h4, hv, ha, _, _⟩ := C.fg; omega
  refine ⟨C.hnX, C.h300, C.hlo, C.hEnd, C.hgLo, C.hgHi,
    C.env.frame hs (hlo.imp_right (le_trans hv300)) hf,
    packGraphTblMem_frame C.gt fun x hx1 hx2 => by
      rw [hd] at hx2
      exact hpre x (le_trans C.h300 (le_trans C.hgLo hx1))
        (lt_of_lt_of_le hx2 (le_trans C.hgHi hhp_v)),
    packPlanDotMem_frame C.dot fun x hx1 hx2 =>
      hpre x (le_trans C.h300 (le_trans C.hlo (le_trans ho.1 hx1)))
        (lt_of_lt_of_le hx2 hdot_v),
    packPlanPieceMem_frame hA0Eq hGEq C.pm fun x hx1 hx2 =>
      hpre x (by dsimp only [pt] at ho ⊢; have := C.h300; have := C.hlo; omega) hx2,
    fgMem_frame C.fg fun x hx1 hx2 =>
      hpre x (le_trans C.h300 hx1) (lt_of_lt_of_le hx2 hhp_v),
    (hpre _ (le_trans C.h300 (le_trans C.fg.2.2.1 (Nat.le_add_right _ _)))
      (lt_of_lt_of_le (by omega) hhp_v)).trans C.hvEq,
    (hpre _ (le_trans C.h300 (le_trans C.fg.2.2.1 (Nat.le_add_right _ _)))
      (lt_of_lt_of_le (by omega) hhp_v)).trans C.haEq⟩

/-- Computes `257 := (((ix * 2^m + h) * J + j) * 2^Lp + g) * Q` (clobbers only `257`). -/
def packPlanHBundleQ (m ixS hS jS gS : ℕ) : MemStmt :=
  mSeqList
    [ hAssign 257 (eShl (eV ixS) (eC m)),
      hAssign 257 (eAdd (eV 257) (eV hS)),
      hAssign 257 (eShl (eV 257) (eC (Nat.log 2 (lanePackJ (2 ^ m))))),
      hAssign 257 (eAdd (eV 257) (eV jS)),
      hAssign 257 (eShl (eV 257) (eV packPlanRLp)),
      hAssign 257 (eAdd (eV 257) (eV gS)),
      hAssign 257 (eMul (eV 257) (eC (lanePackQ (2 ^ m)))) ]

/-- Emits `[(wm 257 + q, v0) | q < Q]` at `dvHeap`. -/
def packPlanHPushQRange (m v0 : ℕ) : MemStmt :=
  hForRange dvQ dvQBnd (eC 0) (eC (lanePackQ (2 ^ m)))
    (.seq (hAssign 88 (eAdd (eV 257) (eV dvQ)))
      (packPlanHWriteItems dvHeap [.inr 88, .inl v0]))

def packPlanHSites1Body (m : ℕ) : MemStmt :=
  mSeqList
    [ packPlanHLoadIn m 89 254 dvJ 90 91 92,
      hAssign 93 (eShr (eV 92) (eC (2 * m + 2))),
      hAssign 93 (eAnd (eV 93) (eC (lanePackJ (2 ^ m) - 1))),
      hAssign 93 (eXor (eV 255) (eV 93)),
      hAssign 94 (eShr (eV 92) (eC (lanePackBits m))),
      hAssign 94 (eXor (eV 256) (eV 94)),
      packPlanHBundleQ m 90 91 93 94,
      packPlanHPushQRange m 1 ]

def packPlanHSites01 (m : ℕ) : MemStmt :=
  mSeqList
    [ hAssign 88 (eSub (eV packPlanRTwoLp) (eC 1)),
      hAssign 256 (eAnd (eV dvI) (eV 88)),
      hAssign 88 (eShr (eV dvI) (eV packPlanRLp)),
      hAssign 255 (eAnd (eV 88) (eC (lanePackJ (2 ^ m) - 1))),
      hAssign 254 (eShr (eV 88) (eC (Nat.log 2 (lanePackJ (2 ^ m))))),
      hForRange dvJ dvJBnd (eC 0) (eC (2 ^ m))
        (.seq (packPlanHBundleQ m 254 dvJ 255 256) (packPlanHPushQRange m 0)),
      hForRange dvJ dvJBnd (eC 0) (eC (2 ^ m)) (packPlanHSites1Body m) ]

def packPlanHSites2OutBody : MemStmt :=
  mSeqList
    [ hAssign 88 (eAdd (eV 254) (eV dvJ)),
      hAssign 88 (eLoad (eAdd (eV packPlanROldToGam) (eV 88))),
      packPlanHWriteItems dvHeap [.inr 88, .inl 2] ]

def packPlanHSites2InBody (m : ℕ) : MemStmt :=
  mSeqList
    [ packPlanHLoadIn m 89 256 dvJ 90 91 92,
      hAssign 92 (eXor (eV 255) (eV 92)),
      packPlanHLoadDot m 93 94 90 92,
      hIfZero (eV 93) .nop
        (mSeqList
          [ packPlanHArcIdx m 88 90 92 91,
            hAssign 88 (eLoad (eAdd (eV packPlanROldToGam) (eV 88))),
            packPlanHWriteItems dvHeap [.inr 88, .inl 2] ]) ]

def packPlanHSites2 (m : ℕ) : MemStmt :=
  mSeqList
    [ hAssign 254 (eSub (eV dvI) (eV packPlanRNumNP)),
      hAssign 88 (eSub (eV packPlanRTwoL) (eC 1)),
      hAssign 255 (eAnd (eV 254) (eV 88)),
      hAssign 256 (eShr (eV 254) (eV dvCurL)),
      hAssign 254 (eShl (eV 254) (eC m)),
      packPlanHLoadDot m 88 89 256 255,
      hIfZero (eV 88)
        (.seq (hForRange dvJ dvJBnd (eC 0) (eC (2 ^ m)) packPlanHSites2OutBody)
          (hForRange dvJ dvJBnd (eC 0) (eC (2 ^ m)) (packPlanHSites2InBody m)))
        .nop ]

def packPlanHSites3Body : MemStmt :=
  mSeqList
    [ hAssign 88 (eAdd (eV 255) (eMul (eV dvJ) (eC 2))),
      hAssign 88 (eLoad (eV 88)),
      hIfZero (eUlt (eV 88) (eV packPlanRNumG))
        (mSeqList
          [ hAssign 88 (eSub (eV 88) (eV packPlanRNumG)),
            hAssign 88 (eLoad (eAdd (eV packPlanRNttToGam) (eV 88))),
            packPlanHWriteItems dvHeap [.inr 88, .inl 3] ])
        .nop ]

def packPlanHSites3 : MemStmt :=
  mSeqList
    [ hAssign 254 (eLoad (eAdd (eV 253) (eC 1))),
      hAssign 255 (eLoad (eAdd (eV 253) (eC 4))),
      hForRange dvJ dvJBnd (eC 0) (eV 254) packPlanHSites3Body ]

def packPlanHSites45 : MemStmt :=
  mSeqList
    [ hAssign 88 (eSub (eV dvI) (eV packPlanRNpPos)),
      hAssign 89 (eShr (eV 88) (eC 1)),
      hAssign 90 (eAnd (eV 88) (eC 1)),
      hAssign 90 (eAdd (eV 90) (eC 4)),
      packPlanHWriteItems dvHeap [.inr 89, .inr 90] ]

/-- Phase 4a: builds `sitePairs` for vertex `dvI` at `rP0 := dvHeap`, storing length in `rP1`. -/
def packPlanHBuildSitePairs (m : ℕ) : MemStmt :=
  mSeqList
    [ hAssign 243 (eV dvHeap),
      hIfZero (eUlt (eV dvI) (eV packPlanRNumNP))
        (hIfZero (eUlt (eV dvI) (eV packPlanRNpPos)) .nop (packPlanHSites2 m))
        (packPlanHSites01 m),
      packPlanHSites3,
      hIfZero (eUlt (eV dvI) (eV packPlanRNpPos)) packPlanHSites45 .nop,
      hAssign 244 (eSub (eV dvHeap) (eV 243)),
      hAssign 244 (eShr (eV 244) (eC 1)) ]

def packPlanPushQCost (m : ℕ) : ℕ := lanePackQ (2 ^ m) * 694 + 126
def packPlanSites01Cost (m w : ℕ) : ℕ :=
  852 + 2 ^ m * (66 * w + 1044 + packPlanPushQCost m) +
    2 ^ m * (132 * w + 2514 + packPlanPushQCost m)
def packPlanSites2Cost (m w : ℕ) : ℕ :=
  1412 + 2 ^ m * 844 + 2 ^ m * (66 * w + 2754)
def packPlanSites3Cost (m w : ℕ) : ℕ :=
  406 + canonPackDeg4 m * (66 * w + 1254)
def packPlanSitePairsCost (m w : ℕ) : ℕ :=
  1530 + packPlanSites01Cost m w + packPlanSites2Cost m w + packPlanSites3Cost m w

private lemma ppl_wf_pushPair {K gS : ℕ} {vIt : ℕ ⊕ ℕ} (h1 : 1 ≤ K)
    (hg : 32 ≤ gS ∧ gS < 300) (hv : Sum.elim (· ≤ K) (fun r => 32 ≤ r ∧ r < 300) vIt) :
    packPlanWF K (packPlanHWriteItems dvHeap [.inr gS, vIt]) :=
  packPlanHWriteItems_wf h1 (by decide) _ fun it hit => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl
    · exact hg
    · exact hv

private lemma ppl_bundleQ_wf {K m ixS hS jS gS : ℕ} (hJ : lanePackJ (2 ^ m) ≤ K)
    (hi : 32 ≤ ixS ∧ ixS < 300) (hh : 32 ≤ hS ∧ hS < 300)
    (hj : 32 ≤ jS ∧ jS < 300) (hg : 32 ≤ gS ∧ gS < 300) :
    packPlanWF K (packPlanHBundleQ m ixS hS jS gS) := by
  obtain ⟨_, _, _, hQ, _, hsh, hjl⟩ := packPlan_param_lt_J m
  dsimp only [packPlanHBundleQ, mSeqList]
  exact packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth])
      (by simp [packPlanVarsInB, hi]) (by simp [HExpr.maxConst]; omega))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth])
      (by simp [packPlanVarsInB, hh]) (by simp [HExpr.maxConst]))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
      (by simp [HExpr.maxConst]; omega))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth])
      (by simp [packPlanVarsInB, hj]) (by simp [HExpr.maxConst]))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst]))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth])
      (by simp [packPlanVarsInB, hg]) (by simp [HExpr.maxConst]))
      (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst]; omega)))))))

private lemma ppl_pushQ_wf {K m v0 : ℕ} (hJ : lanePackJ (2 ^ m) ≤ K) (hv : v0 ≤ K) :
    packPlanWF K (packPlanHPushQRange m v0) := by
  obtain ⟨h16, _, _, hQ, _, _, _⟩ := packPlan_param_lt_J m
  exact packPlanWF_for (by omega) (by decide) (by decide) (by simp [HExpr.depth])
    (by simp [HExpr.depth]) rfl rfl (Nat.zero_le K) (by simp [HExpr.maxConst]; omega)
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst]))
      (ppl_wf_pushPair (by omega) (by decide) hv))

private lemma ppl_sites1Body_wf {K m : ℕ} (hJ : lanePackJ (2 ^ m) ≤ K) :
    packPlanWF K (packPlanHSites1Body m) := by
  obtain ⟨h16, _, _, _, hbits, hsh, _⟩ := packPlan_param_lt_J m
  exact packPlanWF_seq (packPlanHLoadIn_wf (by omega) (by omega) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
      (by simp [HExpr.maxConst]; omega))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
      (by simp [HExpr.maxConst]; omega))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst]))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
      (by simp [HExpr.maxConst]; omega))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst]))
    (packPlanWF_seq (ppl_bundleQ_wf hJ (by decide) (by decide) (by decide) (by decide))
      (ppl_pushQ_wf hJ (by omega))))))))

private lemma ppl_sites2OutBody_wf {K : ℕ} (h2 : 2 ≤ K) : packPlanWF K packPlanHSites2OutBody :=
  packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst]))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst]))
      (ppl_wf_pushPair (by omega) (by decide) h2))

private lemma ppl_sites2InBody_wf {K m : ℕ} (hJ : lanePackJ (2 ^ m) ≤ K) :
    packPlanWF K (packPlanHSites2InBody m) := by
  obtain ⟨h16, _, h2m2, _, _, hsh, _⟩ := packPlan_param_lt_J m
  exact packPlanWF_seq (packPlanHLoadIn_wf (by omega) (by omega) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst]))
    (packPlanWF_seq (packPlanHLoadDot_wf (by omega) (by omega) (by decide) (by decide)
      (by decide) (by decide))
      (packPlanWF_ifZero (by simp [HExpr.depth]) rfl (Nat.zero_le K) (packPlanWF_nop K)
        (packPlanWF_seq (packPlanHArcIdx_wf (by omega) (by decide) (by decide) (by decide)
            (by decide))
          (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
              (by simp [HExpr.maxConst]))
            (ppl_wf_pushPair (by omega) (by decide) (by dsimp only [Sum.elim_inl]; omega)))))))

private lemma ppl_sites3Body_wf {K : ℕ} (h3 : 3 ≤ K) : packPlanWF K packPlanHSites3Body :=
  packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
      (by simp [HExpr.maxConst]; omega))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst]))
      (packPlanWF_ifZero (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst])
        (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
            (by simp [HExpr.maxConst]))
          (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
              (by simp [HExpr.maxConst]))
            (ppl_wf_pushPair (by omega) (by decide) h3)))
        (packPlanWF_nop K)))

lemma packPlanHBuildSitePairs_wf {K m : ℕ} (hJ : lanePackJ (2 ^ m) ≤ K) :
    packPlanWF K (packPlanHBuildSitePairs m) := by
  obtain ⟨h16, h2m, h2m2, _, _, hsh, hjl⟩ := packPlan_param_lt_J m
  have h01 : packPlanWF K (packPlanHSites01 m) :=
    packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst]))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst]))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
    (packPlanWF_seq (packPlanWF_for (by omega) (by decide) (by decide) (by simp [HExpr.depth])
        (by simp [HExpr.depth]) rfl rfl (Nat.zero_le K) (by simp [HExpr.maxConst]; omega)
        (packPlanWF_seq (ppl_bundleQ_wf hJ (by decide) (by decide) (by decide) (by decide))
          (ppl_pushQ_wf hJ (Nat.zero_le K))))
      (packPlanWF_for (by omega) (by decide) (by decide) (by simp [HExpr.depth])
        (by simp [HExpr.depth]) rfl rfl (Nat.zero_le K) (by simp [HExpr.maxConst]; omega)
        (ppl_sites1Body_wf hJ)))))))
  have h2 : packPlanWF K (packPlanHSites2 m) :=
    packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst]))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst]))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst]))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
    (packPlanWF_seq (packPlanHLoadDot_wf (by omega) (by omega) (by decide) (by decide)
        (by decide) (by decide))
      (packPlanWF_ifZero (by simp [HExpr.depth]) rfl (Nat.zero_le K)
        (packPlanWF_seq
          (packPlanWF_for (by omega) (by decide) (by decide) (by simp [HExpr.depth])
            (by simp [HExpr.depth]) rfl rfl (Nat.zero_le K) (by simp [HExpr.maxConst]; omega)
            (ppl_sites2OutBody_wf (by omega)))
          (packPlanWF_for (by omega) (by decide) (by decide) (by simp [HExpr.depth])
            (by simp [HExpr.depth]) rfl rfl (Nat.zero_le K) (by simp [HExpr.maxConst]; omega)
            (ppl_sites2InBody_wf hJ)))
        (packPlanWF_nop K)))))))
  have h3 : packPlanWF K packPlanHSites3 :=
    packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
      (packPlanWF_for (by omega) (by decide) (by decide) (by simp [HExpr.depth])
        (by simp [HExpr.depth]) rfl rfl (Nat.zero_le K) (Nat.zero_le K)
        (ppl_sites3Body_wf (by omega))))
  have h45 : packPlanWF K packPlanHSites45 :=
    packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst]))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
      (ppl_wf_pushPair (by omega) (by decide) (by dsimp only [Sum.elim_inr]; decide)))))
  exact packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl (Nat.zero_le K))
    (packPlanWF_seq (packPlanWF_ifZero (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst])
        (packPlanWF_ifZero (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst])
          (packPlanWF_nop K) h2) h01)
    (packPlanWF_seq h3
    (packPlanWF_seq (packPlanWF_ifZero (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst])
        h45 (packPlanWF_nop K))
    (packPlanWF_seq (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst]))
      (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst]; omega))))))

private lemma ppl_bundleQ {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (m ixS hS jS gS : ℕ)
    {nX Lp ix hv jv gv : ℕ}
    (hi : 32 ≤ ixS ∧ ixS < 300) (hh : 32 ≤ hS ∧ hS < 300)
    (hj : 32 ≤ jS ∧ jS < 300) (hg : 32 ≤ gS ∧ gS < 300)
    (hnh : hS ≠ 257) (hnj : jS ≠ 257) (hng : gS ≠ 257)
    (hmw : m < w) (hjlw : Nat.log 2 (lanePackJ (2 ^ m)) < w) (hLpw : Lp < w)
    (hQh : lanePackQ (2 ^ m) < 2 ^ (w - 1))
    (hix : ix < nX) (hhlt : hv < 2 ^ m) (hjlt : jv < lanePackJ (2 ^ m)) (hglt : gv < 2 ^ Lp)
    (hGw : packPlanNumG nX Lp m < 2 ^ w)
    (hLpR : wm packPlanRLp = Lp) (hI : wm ixS = ix) (hH : wm hS = hv)
    (hJ : wm jS = jv) (hG : wm gS = gv) :
    packPlanRuns w R A u Dc (packPlanHBundleQ m ixS hS jS gS) wm om (66 * w + 870)
      (fun w' =>
        w' 257 = (((ix * 2 ^ m + hv) * lanePackJ (2 ^ m) + jv) * 2 ^ Lp + gv) *
          lanePackQ (2 ^ m) ∧
        packPlanFr [257] 0 0 wm w') := by
  have hw1_le : 1 ≤ w := le_trans (by decide) hw
  have hJp := (packColor_lanePackJ_eq_pow (2 ^ m)).symm
  have h1 : ix * 2 ^ m + hv < nX * 2 ^ m := packPlan_mulAdd_lt hix hhlt
  have h2 : (ix * 2 ^ m + hv) * lanePackJ (2 ^ m) + jv < nX * 2 ^ m * lanePackJ (2 ^ m) :=
    packPlan_mulAdd_lt h1 hjlt
  have h3 : ((ix * 2 ^ m + hv) * lanePackJ (2 ^ m) + jv) * 2 ^ Lp + gv <
      packPlanNumB nX Lp m := packPlan_mulAdd_lt h2 hglt
  have hQpos : 0 < lanePackQ (2 ^ m) := by
    rw [lanePackQ_eq]; exact Nat.mul_pos (by decide) (Nat.pow_pos (Nat.two_pow_pos m))
  have hBw : packPlanNumB nX Lp m < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hQpos) hGw
  have h2w : nX * 2 ^ m * lanePackJ (2 ^ m) < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos Lp)) hBw
  have h1w : nX * 2 ^ m < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide)
      (packPlan_param_lt_J m).1)) h2w
  have h4w : (((ix * 2 ^ m + hv) * lanePackJ (2 ^ m) + jv) * 2 ^ Lp + gv) *
      lanePackQ (2 ^ m) < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt h3)) hGw
  dsimp only [packPlanHBundleQ, mSeqList]
  refine packPlan_cost (c1 := 120 + (120 + (120 + (120 + (120 + (120 + (66 * w + 150)))))))
    (le_of_eq (by ring)) ?_
  refine packPlan_seq hw1_le hwm
    (packPlan_aShlC hw hwm 257 ixS m hi hI hmw
      (lt_trans (lt_of_le_of_lt (Nat.le_add_right _ _) h1) h1w)) fun w1 hw1 ⟨v1, f1⟩ => ?_
  have s1 : packPlanFr [257] 0 0 wm w1 := packPlanFr_of_reg rfl f1
  refine packPlan_seq hw1_le hw1
    (packPlan_aAddV hw hw1 257 257 hS (by decide) hh v1 ((f1 hS hh.1 hnh).trans hH)
      (lt_trans h1 h1w)) fun w2 hw2 ⟨v2, f2⟩ => ?_
  have s2 := packPlan_fr_cons_reg s1 rfl f2
  refine packPlan_seq hw1_le hw2
    (packPlan_aShlC hw hw2 257 257 (Nat.log 2 (lanePackJ (2 ^ m))) (by decide) v2 hjlw
      (by rw [hJp]; exact lt_trans (lt_of_le_of_lt (Nat.le_add_right _ _) h2) h2w))
    fun w3 hw3 ⟨v3, f3⟩ => ?_
  rw [hJp] at v3
  have s3 := packPlan_fr_cons_reg s2 rfl f3
  refine packPlan_seq hw1_le hw3
    (packPlan_aAddV hw hw3 257 257 jS (by decide) hj v3
      ((s3 jS hj.1 (by simpa using hnj) (Or.inr (Nat.zero_le _))).trans hJ)
      (lt_trans h2 h2w)) fun w4 hw4 ⟨v4, f4⟩ => ?_
  have s4 := packPlan_fr_cons_reg s3 rfl f4
  refine packPlan_seq hw1_le hw4
    (packPlan_aShlV hw hw4 257 257 packPlanRLp (by decide) (by decide) v4
      (ppl_keep_empty s4 (by decide) rfl hLpR) hLpw
      (lt_trans (lt_of_le_of_lt (Nat.le_add_right _ _) h3) hBw)) fun w5 hw5 ⟨v5, f5⟩ => ?_
  have s5 := packPlan_fr_cons_reg s4 rfl f5
  refine packPlan_seq hw1_le hw5
    (packPlan_aAddV hw hw5 257 257 gS (by decide) hg v5
      ((s5 gS hg.1 (by simpa using hng) (Or.inr (Nat.zero_le _))).trans hG)
      (lt_trans h3 hBw)) fun w6 hw6 ⟨v6, f6⟩ => ?_
  have s6 := packPlan_fr_cons_reg s5 rfl f6
  refine packPlan_mono le_rfl
    (packPlan_aMulC hw hw6 257 257 (lanePackQ (2 ^ m)) (by decide) v6 hQh h4w)
    fun w7 _ ⟨v7, f7⟩ => ⟨v7, packPlan_fr_cons_reg s6 rfl f7⟩

private lemma ppl_pushQRange {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (m v0 : ℕ) {hp gBase : ℕ}
    (hv0 : v0 < 2 ^ w) (hgbw : gBase + lanePackQ (2 ^ m) < 2 ^ w)
    (hhp : 300 ≤ hp) (hend : hp + 2 * lanePackQ (2 ^ m) < 2 ^ w)
    (hHp : wm dvHeap = hp) (hGB : wm 257 = gBase) :
    packPlanRuns w R A u Dc (packPlanHPushQRange m v0) wm om (packPlanPushQCost m)
      (fun w' => PackPlanEmits [49, 82, 83, 88] wm w' hp
        ((List.finRange (lanePackQ (2 ^ m))).map fun q => (gBase + q.val, v0))) := by
  have hw1_le : 1 ≤ w := le_trans (by decide) hw
  have hns : ((hAssign 88 (eAdd (eV 257) (eV dvQ))).seq
      (packPlanHWriteItems dvHeap [.inr 88, .inl v0])).NoStoreOut = true :=
    (packPlanWF_seq (K := max 1 v0)
      (ppl_wf_a (by decide) (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst]))
      (ppl_wf_pushPair (le_max_left _ _) (by decide) (le_max_right _ _))).2.2
  have hfm' : ∀ l : List (Fin (lanePackQ (2 ^ m))),
      l.flatMap (fun q => [(gBase + q.val, v0)]) = l.map (fun q => (gBase + q.val, v0)) := by
    intro l; induction l with | nil => rfl | cons _ _ ih => simp [ih]
  refine packPlan_mono (c1 := lanePackQ (2 ^ m) * (520 + 174) + 126) le_rfl
    (ppl_emits_for0C hw dvQ dvQBnd (by decide) (by decide) (by decide) (lanePackQ (2 ^ m)) _
      520 hp [49, 88] [49, 82, 83, 88] (fun q => [(gBase + q.val, v0)]) hns
      rfl rfl rfl rfl rfl rfl (by decide) (by decide) hwm
      (lt_of_le_of_lt (Nat.le_add_left _ gBase) hgbw) hhp
      (by rw [hfm', List.length_map, List.length_finRange]; exact hend) hHp
      (fun q w1 om1 hp1 hw1 hq hHp1 hge h1w hfr => ?_))
    (fun _ _ e => by rw [hfm'] at e; exact e)
  refine packPlan_cost (c1 := 120 + 400) (by decide) ?_
  refine packPlan_seq hw1_le hw1
    (packPlan_aAddV hw hw1 88 257 dvQ (by decide) (by decide)
      (ppl_keep_ge hfr hhp (by decide) rfl hGB) hq
      (lt_trans (Nat.add_lt_add_left q.isLt _) hgbw)) fun w2 hw2 ⟨v2, f2⟩ => ?_
  refine packPlan_mono le_rfl
    (ppl_emits_push hw hw2 88 (.inl v0) (by decide) hv0 (le_trans hhp hge) h1w
      (packPlan_keep f2 (by decide) (by decide) hHp1) v2 rfl)
    fun _ _ e => ppl_emits_pre rfl rfl (packPlanFr_of_reg (cl := [88]) rfl f2) e

lemma packPlan_flatMap_singleton_eq_map {α β : Type*} (f : α → β) :
    ∀ l : List α, l.flatMap (fun a => [f a]) = l.map f
  | [] => rfl
  | _ :: xs => by simp [packPlan_flatMap_singleton_eq_map f xs]

private lemma ppl_flatMap_cast {n1 n2 : ℕ} {β : Type*} (h : n1 = n2) (f : Fin n1 → List β) :
    (List.finRange n2).flatMap (fun k => f (Fin.cast h.symm k)) = (List.finRange n1).flatMap f := by
  subst h; rfl

lemma packPlan_flatMap_opt_eq_filterMap {α β : Type*} (f : α → Option β) :
    ∀ l : List α, l.flatMap (fun a => (f a).toList) = l.filterMap f
  | [] => rfl
  | a :: xs => by cases h : f a <;> simp [h, packPlan_flatMap_opt_eq_filterMap f xs]

/-- Encoded `(γIdx, v₀)` pair list of a `canonPackSites*` list. -/
noncomputable def packPlanSitePairList {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) {S : LaneState G} {p : P.Phase1Pos}
    (ls : List {v : Σ _ : P.Piece, Fin 6 // canonPackSite P S v.1 v.2 = p}) : List (ℕ × ℕ) :=
  ls.map fun v => (((packPieceEquiv P eX).symm v.1.1).val, v.1.2.val)

private lemma ppl_sites01 {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w)
    {cf : CanonCfg} {b : cf.G.Arc → ℕ} {m Lp : ℕ}
    {hd : cf.G.d = 2 ^ m} {hL : cf.G.L = lanePackBits m + Lp} {hd_pos : 0 < cf.G.d}
    {hpLo hp0 graphP colP phiP fgPtr vTblP aTblP slotInvP hp : ℕ}
    (C : PackPlanP4Ctx w wm cf b hd hL hd_pos hpLo hp0 graphP colP phiP fgPtr vTblP aTblP slotInvP)
    (q : (canonPackSetup cf.G hd hL cf.eX).NewPos)
    (hhpV : PackPlanPtrs.vertHdr ⟨hp0, cf.nX, Lp, m⟩ ≤ hp)
    (hI : wm dvI = ((packNewPosEquiv (canonPackSetup cf.G hd hL cf.eX) cf.eX).symm q).val)
    (hHp : wm dvHeap = hp)
    (hend : hp + 2 * (canonPackSites0 (canonPackSetup cf.G hd hL cf.eX) (packDummy b)
        (Sum.inl q) ++ canonPackSites1 (canonPackSetup cf.G hd hL cf.eX) (packDummy b)
        (Sum.inl q)).length < 2 ^ w) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let S := packDummy b
    let cl01 : List ℕ := [49, 80, 81, 82, 83, 88, 89, 90, 91, 92, 93, 94, 254, 255, 256, 257]
    packPlanRuns w R A u Dc (packPlanHSites01 m) wm om (packPlanSites01Cost m w)
      (fun w' => PackPlanEmits cl01 wm w' hp
        (packPlanSitePairList P cf.eX (canonPackSites0 P S (.inl q)) ++
          packPlanSitePairList P cf.eX (canonPackSites1 P S (.inl q)))) := by
  intro P S cl01
  have hw1_le : 1 ≤ w := le_trans (by decide) hw
  obtain ⟨_, hLpw, hbw, hjlw, h2m2w, _, hmw, hJw, hQh, _, _, _⟩ :=
    packPlan_bounds_of_heap hw C.hnX C.hEnd
  have h2mw : 2 ^ m < 2 ^ w := lt_trans (packPlan_param_lt_J m).2.1 hJw
  have ho := packPlan_pt_p4_ord ⟨hp0, cf.nX, Lp, m⟩ (le_trans C.h300 C.hlo) C.hEnd
  have hhp : 300 ≤ hp := le_trans ho.2.2.2.2.2.2.2.2.2.1 hhpV
  have hGw : packPlanNumG cf.nX Lp m < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 8)) ho.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hgrw : graphP + 6 * (cf.nX * 2 ^ m) < 2 ^ w :=
    lt_of_le_of_lt (le_trans C.hgHi (Nat.le_add_right _ _)) C.hEnd
  have h1w : 1 < 2 ^ w := lt_of_lt_of_le (by decide) (packPlan_512 hw)
  have hJp : lanePackJ (2 ^ m) = 2 ^ Nat.log 2 (lanePackJ (2 ^ m)) :=
    packColor_lanePackJ_eq_pow (2 ^ m)
  let ix := cf.eX.symm q.1.1
  have hqv : ((packNewPosEquiv P cf.eX).symm q).val =
      (ix.val * 2 ^ Nat.log 2 (lanePackJ (2 ^ m)) + vecToNat q.1.2) * 2 ^ Lp + vecToNat q.2 := by
    have h := packPlan_newPosEquiv_symm P cf.eX q
    change _ = (ix.val * lanePackJ (2 ^ m) + vecToNat q.1.2) * 2 ^ Lp + vecToNat q.2 at h
    exact h.trans (ppl_np_arith hJp)
  have hglt : vecToNat q.2 < 2 ^ Lp := vecToNat_lt q.2
  have hjlt : vecToNat q.1.2 < 2 ^ Nat.log 2 (lanePackJ (2 ^ m)) := vecToNat_lt q.1.2
  have hjltJ : vecToNat q.1.2 < lanePackJ (2 ^ m) := hjlt.trans_eq hJp.symm
  have hBEq := (packPlan_num_eqs cf hd hL).2.2.2.1
  let seg0 : Fin (2 ^ m) → List (ℕ × ℕ) := fun k =>
    let β : P.Bundle := (q.1.1, Fin.cast hd.symm k, q.1.2, q.2)
    (List.finRange (lanePackQ (2 ^ m))).map fun qr =>
      (((packBundleEquiv P cf.eX).symm β).val * lanePackQ (2 ^ m) + qr.val, 0)
  let seg1 : Fin (2 ^ m) → List (ℕ × ℕ) := fun k =>
    let bh := cf.G.inBase q.1.1 (Fin.cast hd.symm k)
    let β : P.Bundle := (bh.1, bh.2, q.1.2 - (P.displParts bh).2.2.1,
      q.2 - (P.displParts bh).2.2.2)
    (List.finRange (lanePackQ (2 ^ m))).map fun qr =>
      (((packBundleEquiv P cf.eX).symm β).val * lanePackQ (2 ^ m) + qr.val, 1)
  have hl0 : (List.finRange (2 ^ m)).flatMap seg0 =
      packPlanSitePairList P cf.eX (canonPackSites0 P S (.inl q)) := by
    rw [ppl_flatMap_cast hd (fun h0 =>
      (List.finRange (lanePackQ (2 ^ m))).map fun qr =>
        (((packBundleEquiv P cf.eX).symm (q.1.1, h0, q.1.2, q.2)).val *
          lanePackQ (2 ^ m) + qr.val, 0))]
    unfold packPlanSitePairList canonPackSites0
    rw [List.map_flatMap]
    refine List.flatMap_congr fun h0 _ => ?_
    rw [List.map_map]; rfl
  have hl1 : (List.finRange (2 ^ m)).flatMap seg1 =
      packPlanSitePairList P cf.eX (canonPackSites1 P S (.inl q)) := by
    rw [ppl_flatMap_cast hd (fun h' =>
      let bh := cf.G.inBase q.1.1 h'
      let β : P.Bundle := (bh.1, bh.2, q.1.2 - (P.displParts bh).2.2.1,
        q.2 - (P.displParts bh).2.2.2)
      (List.finRange (lanePackQ (2 ^ m))).map fun qr =>
        (((packBundleEquiv P cf.eX).symm β).val * lanePackQ (2 ^ m) + qr.val, 1))]
    unfold packPlanSitePairList canonPackSites1
    rw [List.map_flatMap]
    refine List.flatMap_congr fun h' _ => ?_
    rw [List.map_map]; rfl
  have hlen01 : ((List.finRange (2 ^ m)).flatMap seg0).length +
      ((List.finRange (2 ^ m)).flatMap seg1).length =
      (canonPackSites0 P S (.inl q) ++ canonPackSites1 P S (.inl q)).length := by
    rw [hl0, hl1, List.length_append]; simp [packPlanSitePairList]
  have hend' : hp + 2 * ((List.finRange (2 ^ m)).flatMap seg0).length +
      2 * ((List.finRange (2 ^ m)).flatMap seg1).length < 2 ^ w := by
    have : hp + 2 * (((List.finRange (2 ^ m)).flatMap seg0).length +
        ((List.finRange (2 ^ m)).flatMap seg1).length) < 2 ^ w := by rw [hlen01]; exact hend
    omega
  dsimp only [packPlanHSites01, mSeqList, packPlanSites01Cost]
  refine packPlan_cost
    (c1 := 120 + (120 + (120 + (120 + (120 +
      ((2 ^ m * ((66 * w + 870 + packPlanPushQCost m) + 174) + 126) +
        (2 ^ m * ((132 * w + 2340 + packPlanPushQCost m) + 174) + 126)))))))
    (le_of_eq (by ring)) ?_
  refine packPlan_seq hw1_le hwm
    (packPlan_aSubC hw hwm 88 packPlanRTwoLp 1 (by decide) C.env.rTwoLp Nat.one_le_two_pow)
    fun w1 hw1 ⟨v1, f1⟩ => ?_
  refine packPlan_seq hw1_le hw1
    (packPlan_aAndV hw hw1 256 dvI 88 (by decide) (by decide)
      (packPlan_keep f1 (by decide) (by decide) hI) v1) fun w2 hw2 ⟨v2, f2⟩ => ?_
  have s2 : packPlanFr [88, 254, 255, 256] 0 0 wm w2 :=
    packPlan_fr_cons_reg (packPlanFr_of_reg rfl f1) rfl f2
  refine packPlan_seq hw1_le hw2
    (packPlan_aShrV hw hw2 88 dvI packPlanRLp (by decide) (by decide)
      (ppl_keep_empty s2 (by decide) rfl hI) (ppl_keep_empty s2 (by decide) rfl C.env.rLp) hLpw)
    fun w3 hw3 ⟨v3, f3⟩ => ?_
  refine packPlan_seq hw1_le hw3
    (packPlan_aAndC hw hw3 255 88 (lanePackJ (2 ^ m) - 1) (by decide) v3
      (lt_of_le_of_lt (Nat.sub_le _ _) hJw)) fun w4 hw4 ⟨v4, f4⟩ => ?_
  refine packPlan_seq hw1_le hw4
    (packPlan_aShrC hw hw4 254 88 (Nat.log 2 (lanePackJ (2 ^ m))) (by decide)
      (packPlan_keep f4 (by decide) (by decide) v3) hjlw) fun w5 hw5 ⟨v5, f5⟩ => ?_
  have s5 := packPlan_fr_cons_reg (packPlan_fr_cons_reg (packPlan_fr_cons_reg s2 rfl f3) rfl f4)
    rfl f5
  have vg5 : w5 256 = vecToNat q.2 := by
    have := packPlan_keep f5 (by decide) (by decide) (packPlan_keep f4 (by decide) (by decide)
      (packPlan_keep f3 (by decide) (by decide) v2))
    rwa [hqv, packPlan_mulPow_and _ _ Lp hglt] at this
  have vj5 : w5 255 = vecToNat q.1.2 := by
    have := packPlan_keep f5 (by decide) (by decide) v4
    have hJm : lanePackJ (2 ^ m) - 1 = 2 ^ Nat.log 2 (lanePackJ (2 ^ m)) - 1 :=
      congrArg (· - 1) hJp
    rw [hqv, hJm, packPlan_mulPow_shr _ _ Lp hglt, packPlan_mulPow_and _ _ _ hjlt] at this
    exact this
  have vx5 : w5 254 = ix.val := by
    rwa [hqv, packPlan_mulPow_shr _ _ Lp hglt, packPlan_mulPow_shr _ _ _ hjlt] at v5
  have hns0 := (packPlanWF_seq (K := lanePackJ (2 ^ m))
    (ppl_bundleQ_wf (ixS := 254) (hS := dvJ) (jS := 255) (gS := 256) le_rfl
      (by decide) (by decide) (by decide) (by decide))
    (ppl_pushQ_wf (v0 := 0) le_rfl (Nat.zero_le _))).2.2
  have hLp5 := ppl_keep_empty s5 (by decide) rfl C.env.rLp
  refine packPlan_seq hw1_le hw5
    (ppl_emits_for0C hw dvJ dvJBnd (by decide) (by decide) (by decide) (2 ^ m) _
      (66 * w + 870 + packPlanPushQCost m) hp
      [49, 82, 83, 88, 257] [49, 80, 81, 82, 83, 88, 257] seg0 hns0
      rfl rfl rfl rfl rfl rfl (by decide) (by decide) hw5 h2mw hhp
      (lt_of_le_of_lt (Nat.le_add_right _ _) hend') (ppl_keep_empty s5 (by decide) rfl hHp)
      (fun k wa oma hpa hwa hja hHpa hgea h1wa hfra => by
        let β : P.Bundle := (q.1.1, Fin.cast hd.symm k, q.1.2, q.2)
        have hβv : ((packBundleEquiv P cf.eX).symm β).val =
            ((ix.val * 2 ^ m + k.val) * lanePackJ (2 ^ m) + vecToNat q.1.2) * 2 ^ Lp +
              vecToNat q.2 := by
          have h := packPlan_bundleEquiv_symm P cf.eX β
          change _ = ((ix.val * cf.G.d + k.val) * lanePackJ (2 ^ m) + vecToNat q.1.2) *
            2 ^ Lp + vecToNat q.2 at h
          exact h.trans (ppl_bnd_arith hd rfl)
        have hβlt : ((packBundleEquiv P cf.eX).symm β).val < packPlanNumB cf.nX Lp m :=
          (Fin.isLt _).trans_eq hBEq
        have hgbw : ((packBundleEquiv P cf.eX).symm β).val * lanePackQ (2 ^ m) +
            lanePackQ (2 ^ m) < 2 ^ w := by
          have hle : (((packBundleEquiv P cf.eX).symm β).val + 1) * lanePackQ (2 ^ m) ≤
              packPlanNumG cf.nX Lp m := Nat.mul_le_mul_right _ hβlt
          have he : (((packBundleEquiv P cf.eX).symm β).val + 1) * lanePackQ (2 ^ m) =
              ((packBundleEquiv P cf.eX).symm β).val * lanePackQ (2 ^ m) +
                lanePackQ (2 ^ m) := by ring
          exact lt_of_le_of_lt (he ▸ hle) hGw
        refine packPlan_seq hw1_le hwa
          (ppl_bundleQ hw hwa m 254 dvJ 255 256 (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) hmw hjlw hLpw hQh ix.isLt k.isLt hjltJ hglt hGw
            (ppl_keep_ge hfra hhp (by decide) rfl hLp5)
            (ppl_keep_ge hfra hhp (by decide) rfl vx5) hja
            (ppl_keep_ge hfra hhp (by decide) rfl vj5)
            (ppl_keep_ge hfra hhp (by decide) rfl vg5)) fun wb hwb ⟨vb, fb⟩ => ?_
        rw [← hβv] at vb
        refine packPlan_mono le_rfl
          (ppl_pushQRange hw hwb m 0 (Nat.two_pow_pos w) hgbw (le_trans hhp hgea)
            (by simpa [seg0] using h1wa) (ppl_keep_empty fb (by decide) rfl hHpa) vb)
          fun _ _ e => ppl_emits_pre rfl rfl fb e))
    fun w6 hw6 e6 => ?_
  have C6 := (C.frame (by rfl) (Or.inl rfl) s5).frame (by rfl) (Or.inr hhpV) e6.2.2
  have vx6 := ppl_keep_ge e6.2.2 hhp (by decide) rfl vx5
  have vj6 := ppl_keep_ge e6.2.2 hhp (by decide) rfl vj5
  have vg6 := ppl_keep_ge e6.2.2 hhp (by decide) rfl vg5
  set hp6 := hp + 2 * ((List.finRange (2 ^ m)).flatMap seg0).length
  have hhp6 : 300 ≤ hp6 := le_trans hhp (Nat.le_add_right _ _)
  have hns1 := (ppl_sites1Body_wf (K := lanePackJ (2 ^ m)) le_rfl).2.2
  refine packPlan_mono le_rfl
    (ppl_emits_for0C hw dvJ dvJBnd (by decide) (by decide) (by decide) (2 ^ m) _
      (132 * w + 2340 + packPlanPushQCost m) hp6
      [49, 82, 83, 88, 89, 90, 91, 92, 93, 94, 257]
      [49, 80, 81, 82, 83, 88, 89, 90, 91, 92, 93, 94, 257] seg1 hns1
      rfl rfl rfl rfl rfl rfl (by decide) (by decide) hw6 h2mw hhp6 hend' e6.1
      (fun k wa oma hpa hwa hja hHpa hgea h1wa hfra => by
        let h' := Fin.cast hd.symm k
        let bh := cf.G.inBase q.1.1 h'
        let β : P.Bundle := (bh.1, bh.2, q.1.2 - (P.displParts bh).2.2.1,
          q.2 - (P.displParts bh).2.2.2)
        have Ca := C6.frame (by rfl) (Or.inr (le_trans hhpV (Nat.le_add_right _ _))) hfra
        obtain ⟨_, _, _, hg3, hg4, hg5⟩ := Ca.gt ix h'
        have he_eq : graphP + 6 * (ix.val * cf.G.d + h'.val) =
            graphP + 6 * (ix.val * 2 ^ m + k.val) := ppl_ent_arith hd
        rw [he_eq, cf.eX.apply_symm_apply] at hg3 hg4 hg5
        have hg5' : wa (graphP + 6 * (ix.val * 2 ^ m + k.val) + 5) =
            vecToNat (cf.G.displ bh) := hg5
        let cl1 : List ℕ := [89, 90, 91, 92, 93, 94, 257]
        dsimp only [packPlanHSites1Body, mSeqList]
        refine packPlan_cost
          (c1 := (66 * w + 870) + (120 + (120 + (120 + (120 + (120 +
            ((66 * w + 870) + packPlanPushQCost m))))))) (le_of_eq (by ring)) ?_
        refine packPlan_seq hw1_le hwa
          (ppl_loadIn hw hwa m 89 254 dvJ 90 91 92 (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) hmw ix.isLt k.isLt (le_trans C.h300 C.hgLo) hgrw
            Ca.env.curGraph (ppl_keep_ge hfra hhp6 (by decide) rfl vx6) hja hg3 hg4 hg5')
          fun u1 hu1 ⟨ux, uh, ud, g1⟩ => ?_
        have t1 : packPlanFr cl1 0 0 wa u1 := packPlanFr_widen_empty rfl g1
        refine packPlan_seq hw1_le hu1
          (packPlan_aShrC hw hu1 93 92 (2 * m + 2) (by decide) ud h2m2w) fun u2 hu2 ⟨a2, g2⟩ => ?_
        refine packPlan_seq hw1_le hu2
          (packPlan_aAndC hw hu2 93 93 (lanePackJ (2 ^ m) - 1) (by decide) a2
            (lt_of_le_of_lt (Nat.sub_le _ _) hJw)) fun u3 hu3 ⟨a3, g3⟩ => ?_
        have t3 := packPlan_fr_cons_reg (packPlan_fr_cons_reg t1 rfl g2) rfl g3
        refine packPlan_seq hw1_le hu3
          (packPlan_aXorV hw hu3 93 255 93 (by decide) (by decide)
            (ppl_keep_empty t3 (by decide) rfl (ppl_keep_ge hfra hhp6 (by decide) rfl vj6)) a3)
          fun u4 hu4 ⟨a4, g4⟩ => ?_
        have t4 := packPlan_fr_cons_reg t3 rfl g4
        refine packPlan_seq hw1_le hu4
          (packPlan_aShrC hw hu4 94 92 (lanePackBits m) (by decide)
            (packPlan_keep g4 (by decide) (by decide) (packPlan_keep g3 (by decide) (by decide)
              (packPlan_keep g2 (by decide) (by decide) ud))) hbw) fun u5 hu5 ⟨a5, g5⟩ => ?_
        have t5 := packPlan_fr_cons_reg t4 rfl g5
        refine packPlan_seq hw1_le hu5
          (packPlan_aXorV hw hu5 94 256 94 (by decide) (by decide)
            (ppl_keep_empty t5 (by decide) rfl (ppl_keep_ge hfra hhp6 (by decide) rfl vg6)) a5)
          fun u6 hu6 ⟨a6, g6⟩ => ?_
        have t6 := packPlan_fr_cons_reg t5 rfl g6
        have hj' : u6 93 = vecToNat β.2.2.1 := by
          have h := packPlan_keep g6 (by decide) (by decide)
            (packPlan_keep g5 (by decide) (by decide) a4)
          refine h.trans ?_
          have hdj : vecToNat (P.displParts bh).2.2.1 =
              (vecToNat (cf.G.displ bh) >>> (2 * m + 2)) &&& (lanePackJ (2 ^ m) - 1) :=
            packPlan_laneEquiv_j P (cf.G.displ bh)
          rw [← hdj]; exact (ppl_vecToNat_sub _ _).symm
        have hg' : u6 94 = vecToNat β.2.2.2 := by
          refine a6.trans ?_
          have hdg : vecToNat (P.displParts bh).2.2.2 =
              vecToNat (cf.G.displ bh) >>> lanePackBits m :=
            packPlan_laneEquiv_g P (cf.G.displ bh)
          rw [← hdg]; exact (ppl_vecToNat_sub _ _).symm
        have ux6 : u6 90 = (cf.eX.symm bh.1).val :=
          packPlan_keep g6 (by decide) (by decide) (packPlan_keep g5 (by decide) (by decide)
            (packPlan_keep g4 (by decide) (by decide) (packPlan_keep g3 (by decide) (by decide)
              (packPlan_keep g2 (by decide) (by decide) ux))))
        have uh6 : u6 91 = bh.2.val :=
          packPlan_keep g6 (by decide) (by decide) (packPlan_keep g5 (by decide) (by decide)
            (packPlan_keep g4 (by decide) (by decide) (packPlan_keep g3 (by decide) (by decide)
              (packPlan_keep g2 (by decide) (by decide) uh))))
        have hβv : ((packBundleEquiv P cf.eX).symm β).val =
            (((cf.eX.symm bh.1).val * 2 ^ m + bh.2.val) * lanePackJ (2 ^ m) +
              vecToNat β.2.2.1) * 2 ^ Lp + vecToNat β.2.2.2 := by
          have h := packPlan_bundleEquiv_symm P cf.eX β
          change _ = (((cf.eX.symm bh.1).val * cf.G.d + bh.2.val) * lanePackJ (2 ^ m) +
            vecToNat β.2.2.1) * 2 ^ Lp + vecToNat β.2.2.2 at h
          exact h.trans (ppl_bnd_arith hd rfl)
        have hgbw : ((packBundleEquiv P cf.eX).symm β).val * lanePackQ (2 ^ m) +
            lanePackQ (2 ^ m) < 2 ^ w := by
          have hle : (((packBundleEquiv P cf.eX).symm β).val + 1) * lanePackQ (2 ^ m) ≤
              packPlanNumG cf.nX Lp m := Nat.mul_le_mul_right _ ((Fin.isLt _).trans_eq hBEq)
          have he : (((packBundleEquiv P cf.eX).symm β).val + 1) * lanePackQ (2 ^ m) =
              ((packBundleEquiv P cf.eX).symm β).val * lanePackQ (2 ^ m) +
                lanePackQ (2 ^ m) := by ring
          exact lt_of_le_of_lt (he ▸ hle) hGw
        refine packPlan_seq hw1_le hu6
          (ppl_bundleQ hw hu6 m 90 91 93 94 (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) hmw hjlw hLpw hQh (Fin.isLt _)
            (bh.2.isLt.trans_eq hd) (ppl_vecToNat_tag_lt β.2.2.1) (vecToNat_lt β.2.2.2) hGw
            (ppl_keep_empty t6 (by decide) rfl Ca.env.rLp) ux6 uh6 hj' hg')
          fun u7 hu7 ⟨vb, g7⟩ => ?_
        rw [← hβv] at vb
        have t7 := packPlanFr_trans t6 (packPlanFr_widen_empty rfl g7)
        refine packPlan_mono le_rfl
          (ppl_pushQRange hw hu7 m 1 h1w hgbw (le_trans hhp6 hgea)
            (by simpa [seg1] using h1wa) (ppl_keep_empty t7 (by decide) rfl hHpa) vb)
          fun _ _ e => ppl_emits_pre rfl rfl t7 e))
    fun w7 _ e7 => by
      rw [← hl0, ← hl1]
      exact ppl_emits_pre rfl rfl s5 (ppl_emits_app (cl := cl01) hhp rfl rfl rfl e6 e7)

private lemma ppl_sites2 {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w)
    {cf : CanonCfg} {b : cf.G.Arc → ℕ} {m Lp : ℕ}
    {hd : cf.G.d = 2 ^ m} {hL : cf.G.L = lanePackBits m + Lp} {hd_pos : 0 < cf.G.d}
    {hpLo hp0 graphP colP phiP fgPtr vTblP aTblP slotInvP hp : ℕ}
    (C : PackPlanP4Ctx w wm cf b hd hL hd_pos hpLo hp0 graphP colP phiP fgPtr vTblP aTblP slotInvP)
    (pos : cf.G.Pos)
    (hhpV : PackPlanPtrs.vertHdr ⟨hp0, cf.nX, Lp, m⟩ ≤ hp)
    (hI : wm dvI = packPlanNumNP cf.nX Lp m +
      ((cf.eX.symm pos.1).val * 2 ^ (lanePackBits m + Lp) + vecToNat pos.2))
    (hHp : wm dvHeap = hp)
    (hend : hp + 2 * (canonPackSites2 (canonPackSetup cf.G hd hL cf.eX) (packDummy b)
      (Sum.inr (Sum.inl pos))).length < 2 ^ w) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let S := packDummy b
    let cl2 : List ℕ := [49, 80, 81, 88, 89, 90, 91, 92, 93, 94, 254, 255, 256]
    packPlanRuns w R A u Dc (packPlanHSites2 m) wm om (packPlanSites2Cost m w)
      (fun w' => PackPlanEmits cl2 wm w' hp
        (packPlanSitePairList P cf.eX (canonPackSites2 P S (.inr (.inl pos))))) := by
  intro P S cl2
  have hw1_le : 1 ≤ w := le_trans (by decide) hw
  let pt : PackPlanPtrs := ⟨hp0, cf.nX, Lp, m⟩
  obtain ⟨hLw, _, _, _, _, hm2w, hmw, hJw, _, _, _, h2m2w⟩ :=
    packPlan_bounds_of_heap hw C.hnX C.hEnd
  have h2mw : 2 ^ m < 2 ^ w := lt_trans (packPlan_param_lt_J m).2.1 hJw
  have h2w : 2 < 2 ^ w := lt_of_lt_of_le (by decide) (packPlan_512 hw)
  obtain ⟨_, hA0Eq, _, _, hGEq, _⟩ := packPlan_num_eqs cf hd hL
  have ho := packPlan_pt_p4_ord pt (le_trans C.h300 C.hlo) C.hEnd
  have hhp : 300 ≤ hp := le_trans ho.2.2.2.2.2.2.2.2.2.1 hhpV
  have hdot300 : 300 ≤ pt.dotTbl := le_trans C.h300 (le_trans C.hlo ho.1)
  have hpoolw : pt.pool < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_add_right _ _) ho.2.2.2.2.2.2.2.2.2.2.2.1
  have hdotw : pt.dotTbl + cf.nX * 2 ^ (m + 2) < 2 ^ w :=
    lt_of_le_of_lt (by dsimp only [pt] at ho ⊢; omega) hpoolw
  have hog300 : 300 ≤ pt.oldToGam := by
    dsimp only [pt] at ho ⊢; have := C.h300; have := C.hlo; omega
  have hogw : pt.oldToGam + packPlanNumA0 cf.nX Lp m < 2 ^ w :=
    lt_of_le_of_lt (by dsimp only [pt] at ho ⊢; omega) hpoolw
  have hAw : cf.nX * 2 ^ (lanePackBits m + Lp) * 2 ^ m < 2 ^ w :=
    ho.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hgrw : graphP + 6 * (cf.nX * 2 ^ m) < 2 ^ w :=
    lt_of_le_of_lt (le_trans C.hgHi (Nat.le_add_right _ _)) C.hEnd
  let ix := cf.eX.symm pos.1
  let L := lanePackBits m + Lp
  let posIdx := ix.val * 2 ^ L + vecToNat pos.2
  have hglt : vecToNat pos.2 < 2 ^ L := (vecToNat_lt pos.2).trans_eq (by rw [hL])
  have hpos_lt : posIdx < cf.nX * 2 ^ L := packPlan_mulAdd_lt ix.isLt hglt
  have hpos_shl_w : posIdx * 2 ^ m < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt hpos_lt)) hAw
  have hth := ppl_dot_thick_val C.dot pos.1 pos.2
  let clD : List ℕ := [88, 89, 254, 255, 256]
  dsimp only [packPlanHSites2, mSeqList, packPlanSites2Cost]
  refine packPlan_cost
    (c1 := 120 + (120 + (120 + (120 + (120 + (510 + (50 +
      ((2 ^ m * (670 + 174) + 126) + (2 ^ m * ((66 * w + 2580) + 174) + 126)))))))))
    (le_of_eq (by ring)) ?_
  refine packPlan_seq hw1_le hwm
    (packPlan_aSubV hw hwm 254 dvI packPlanRNumNP (by decide) (by decide) hI C.env.rNumNP
      (Nat.le_add_right _ _)) fun w1 hw1 ⟨v1, f1⟩ => ?_
  rw [Nat.add_sub_cancel_left] at v1
  have s1 : packPlanFr clD 0 0 wm w1 := packPlanFr_of_reg rfl f1
  refine packPlan_seq hw1_le hw1
    (packPlan_aSubC hw hw1 88 packPlanRTwoL 1 (by decide)
      (ppl_keep_empty s1 (by decide) rfl C.env.rTwoL) Nat.one_le_two_pow)
    fun w2 hw2 ⟨v2, f2⟩ => ?_
  have s2 := packPlan_fr_cons_reg s1 rfl f2
  have v1_2 := packPlan_keep f2 (by decide) (by decide) v1
  refine packPlan_seq hw1_le hw2
    (packPlan_aAndV hw hw2 255 254 88 (by decide) (by decide) v1_2 v2) fun w3 hw3 ⟨v3, f3⟩ => ?_
  rw [packPlan_mulPow_and _ _ L hglt] at v3
  have s3 := packPlan_fr_cons_reg s2 rfl f3
  have v1_3 := packPlan_keep f3 (by decide) (by decide) v1_2
  refine packPlan_seq hw1_le hw3
    (packPlan_aShrV hw hw3 256 254 dvCurL (by decide) (by decide) v1_3
      (ppl_keep_empty s3 (by decide) rfl C.env.curL) hLw) fun w4 hw4 ⟨v4, f4⟩ => ?_
  rw [packPlan_mulPow_shr _ _ L hglt] at v4
  have s4 := packPlan_fr_cons_reg s3 rfl f4
  refine packPlan_seq hw1_le hw4
    (packPlan_aShlC hw hw4 254 254 m (by decide)
      (packPlan_keep f4 (by decide) (by decide) v1_3) hmw hpos_shl_w) fun w5 hw5 ⟨v5, f5⟩ => ?_
  have s5 := packPlan_fr_cons_reg s4 rfl f5
  have vg5 := packPlan_keep f5 (by decide) (by decide) (packPlan_keep f4 (by decide) (by decide) v3)
  have vx5 := packPlan_keep f5 (by decide) (by decide) v4
  have hmd5 := ppl_keepH_empty s5 rfl (le_trans hdot300 (Nat.le_add_right _ _))
    (rfl : wm (pt.dotTbl + (ix.val * 2 ^ (m + 2) + (vecToNat pos.2 &&& (2 ^ (m + 2) - 1)))) = _)
  refine packPlan_seq hw1_le hw5
    (packPlan_loadDot hw hw5 m 88 89 256 255 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hm2w h2m2w ix.isLt hdot300 hdotw
      (ppl_keep_empty s5 (by decide) rfl C.env.rDotTbl) vx5 vg5 hmd5) fun w6 hw6 ⟨v6, f6⟩ => ?_
  have s6 := ppl_fr_cons_reg2 s5 rfl rfl f6
  have hs2 := packPlan_sites2_map P S pos
  have hmap_s2 : packPlanSitePairList P cf.eX (canonPackSites2 P S (.inr (.inl pos))) =
      ((canonPackSites2 P S (.inr (.inl pos))).map fun v => (v.1.1, v.1.2.val)).map
        (fun pr => (((packPieceEquiv P cf.eX).symm pr.1).val, pr.2)) := by
    unfold packPlanSitePairList; rw [List.map_map]; rfl
  refine packPlan_ifV hw hw6 (by decide) v6 (fun h0 w7 hw7 g7 => ?_) (fun hn0 w7 hw7 g7 => ?_)
  · have hthin : ¬ P.thick pos := hth.2.2.mp h0
    have s7 := packPlanFr_trans s6 (packPlanFr_of_ge32 g7)
    have C7 := C.frame (by rfl) (Or.inl rfl) s7
    have vp7 : w7 254 = posIdx * 2 ^ m :=
      (g7 254 (by decide)).trans ((f6 254 (by decide) (by decide) (by decide)).trans v5)
    have vg7 : w7 255 = vecToNat pos.2 :=
      (g7 255 (by decide)).trans ((f6 255 (by decide) (by decide) (by decide)).trans vg5)
    have vx7 : w7 256 = ix.val :=
      (g7 256 (by decide)).trans ((f6 256 (by decide) (by decide) (by decide)).trans vx5)
    let segO : Fin (2 ^ m) → List (ℕ × ℕ) := fun k =>
      [(((packPieceEquiv P cf.eX).symm
        (canonCdInv P (cf.G.outArc pos (Fin.cast hd.symm k)) (fun ht => hthin ht.1))).val, 2)]
    let segI : Fin (2 ^ m) → List (ℕ × ℕ) := fun k =>
      let h := Fin.cast hd.symm k
      if hs : P.thick (cf.G.arcSrc (cf.G.inArc pos h)) then
        [(((packPieceEquiv P cf.eX).symm (canonCdInv P (cf.G.inArc pos h)
          (fun ht => hthin (by have := ht.2; rwa [cf.G.arcDst_inArc] at this)))).val, 2)]
      else []
    have hOI : (List.finRange (2 ^ m)).flatMap segO ++ (List.finRange (2 ^ m)).flatMap segI =
        packPlanSitePairList P cf.eX (canonPackSites2 P S (.inr (.inl pos))) := by
      rw [hmap_s2, hs2, dif_neg hthin, List.map_append]
      congr 1
      · rw [ppl_flatMap_cast hd (fun h => [(((packPieceEquiv P cf.eX).symm
            (canonCdInv P (cf.G.outArc pos h) (fun ht => hthin ht.1))).val, 2)]),
          packPlan_flatMap_singleton_eq_map, List.map_map]; rfl
      · rw [ppl_flatMap_cast hd (fun h =>
            if hs : P.thick (cf.G.arcSrc (cf.G.inArc pos h)) then
              [(((packPieceEquiv P cf.eX).symm (canonCdInv P (cf.G.inArc pos h)
                (fun ht => hthin (by have := ht.2; rwa [cf.G.arcDst_inArc] at this)))).val, 2)]
            else []),
          List.map_filterMap, ← packPlan_flatMap_opt_eq_filterMap]
        refine List.flatMap_congr fun h _ => ?_
        by_cases hs : P.thick (cf.G.arcSrc (cf.G.inArc pos h))
        · simp [hs]
        · simp [hs]
    have hend' : hp + 2 * ((List.finRange (2 ^ m)).flatMap segO).length +
        2 * ((List.finRange (2 ^ m)).flatMap segI).length < 2 ^ w := by
      have hl : ((List.finRange (2 ^ m)).flatMap segO).length +
          ((List.finRange (2 ^ m)).flatMap segI).length =
          (canonPackSites2 P S (.inr (.inl pos))).length := by
        have := congrArg List.length hOI
        simpa [List.length_append, packPlanSitePairList] using this
      have h1 : hp + 2 * (((List.finRange (2 ^ m)).flatMap segO).length +
          ((List.finRange (2 ^ m)).flatMap segI).length) < 2 ^ w := by rw [hl]; exact hend
      omega
    have hnsO := (ppl_sites2OutBody_wf (K := 2) le_rfl).2.2
    refine packPlan_seq hw1_le hw7
      (ppl_emits_for0C hw dvJ dvJBnd (by decide) (by decide) (by decide) (2 ^ m) _
        670 hp [49, 88] [49, 80, 81, 88] segO hnsO
        rfl rfl rfl rfl rfl rfl (by decide) (by decide) hw7 h2mw hhp
        (lt_of_le_of_lt (Nat.le_add_right _ _) hend') (ppl_keep_empty s7 (by decide) rfl hHp)
        (fun k wa oma hpa hwa hja hHpa hgea h1wa hfra => by
          let h := Fin.cast hd.symm k
          have Ca := C7.frame (by rfl) (Or.inr hhpV) hfra
          have ha_lt : posIdx * 2 ^ m + k.val < packPlanNumA0 cf.nX Lp m :=
            packPlan_mulAdd_lt hpos_lt k.isLt
          have ha_eq : ((canonArcEquiv cf hd_pos).symm (cf.G.outArc pos h)).val =
              posIdx * 2 ^ m + k.val :=
            (packPlan_canonArcEquiv_symm cf hd_pos pos.1 h pos.2).trans (ppl_arc_arith hL hd)
          have hlk := ppl_oldToGam_lookup hGEq Ca.pm (cf.G.outArc pos h) (fun ht => hthin ht.1)
          rw [ha_eq] at hlk
          dsimp only [packPlanHSites2OutBody, mSeqList]
          refine packPlan_cost (c1 := 120 + (150 + 400)) (by decide) ?_
          refine packPlan_seq hw1_le hwa
            (packPlan_aAddV hw hwa 88 254 dvJ (by decide) (by decide)
              (ppl_keep_ge hfra hhp (by decide) rfl vp7) hja (lt_trans ha_lt hAw))
            fun u1 hu1 ⟨a1, f1⟩ => ?_
          refine packPlan_seq hw1_le hu1
            (packPlan_aLoadAddV hw hu1 88 packPlanROldToGam 88 (by decide) (by decide)
              (packPlan_keep f1 (by decide) (by decide) Ca.env.rOldToGam) a1
              (le_trans (by decide) (le_trans hog300 (Nat.le_add_right _ _)))
              (lt_trans (Nat.add_lt_add_left ha_lt _) hogw)
              (packPlan_keepH f1 (by decide) (le_trans hog300 (Nat.le_add_right _ _)) hlk))
            fun u2 hu2 ⟨a2, f2⟩ => ?_
          have t2 : packPlanFr [88] 0 0 wa u2 :=
            packPlan_fr_cons_reg (packPlanFr_of_reg rfl f1) rfl f2
          refine packPlan_mono le_rfl
            (ppl_emits_push hw hu2 88 (.inl 2) (by decide) h2w (le_trans hhp hgea) h1wa
              (ppl_keep_empty t2 (by decide) rfl hHpa) a2 rfl)
            fun _ _ e => ppl_emits_pre rfl rfl t2 e))
      fun w8 hw8 e8 => ?_
    have C8 := C7.frame (by rfl) (Or.inr hhpV) e8.2.2
    have vg8 := ppl_keep_ge e8.2.2 hhp (by decide) rfl vg7
    have vx8 := ppl_keep_ge e8.2.2 hhp (by decide) rfl vx7
    set hp8 := hp + 2 * ((List.finRange (2 ^ m)).flatMap segO).length
    have hhp8 : 300 ≤ hp8 := le_trans hhp (Nat.le_add_right _ _)
    have hnsI := (ppl_sites2InBody_wf (K := lanePackJ (2 ^ m)) le_rfl).2.2
    refine packPlan_mono le_rfl
      (ppl_emits_for0C hw dvJ dvJBnd (by decide) (by decide) (by decide) (2 ^ m) _
        (66 * w + 2580) hp8 [49, 88, 89, 90, 91, 92, 93, 94]
        [49, 80, 81, 88, 89, 90, 91, 92, 93, 94] segI hnsI
        rfl rfl rfl rfl rfl rfl (by decide) (by decide) hw8 h2mw hhp8 hend' e8.1
        (fun k wa oma hpa hwa hja hHpa hgea h1wa hfra => by
          let h := Fin.cast hd.symm k
          let bh := cf.G.inBase pos.1 h
          let inG := pos.2 + cf.G.displ bh
          have Ca := C8.frame (by rfl) (Or.inr (le_trans hhpV (Nat.le_add_right _ _))) hfra
          obtain ⟨_, _, _, hg3, hg4, hg5⟩ := Ca.gt ix h
          rw [ppl_ent_arith (p := graphP) (x := ix.val) (h := h.val) hd,
            cf.eX.apply_symm_apply] at hg3 hg4 hg5
          have hg5' : wa (graphP + 6 * (ix.val * 2 ^ m + k.val) + 5) =
              vecToNat (cf.G.displ bh) := hg5
          have hthI := ppl_dot_thick_val Ca.dot bh.1 inG
          let clI : List ℕ := [88, 89, 90, 91, 92, 93, 94]
          dsimp only [packPlanHSites2InBody, mSeqList]
          refine packPlan_cost
            (c1 := (66 * w + 870) + (120 + (510 + (50 + (480 + (150 + 400))))))
            (le_of_eq (by ring)) ?_
          refine packPlan_seq hw1_le hwa
            (ppl_loadIn hw hwa m 89 256 dvJ 90 91 92 (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) hmw ix.isLt k.isLt (le_trans C.h300 C.hgLo) hgrw
              Ca.env.curGraph (ppl_keep_ge hfra hhp8 (by decide) rfl vx8) hja hg3 hg4 hg5')
            fun u1 hu1 ⟨ux, uh, ud, q1⟩ => ?_
          have t1 : packPlanFr clI 0 0 wa u1 := packPlanFr_widen_empty rfl q1
          refine packPlan_seq hw1_le hu1
            (packPlan_aXorV hw hu1 92 255 92 (by decide) (by decide)
              (ppl_keep_empty t1 (by decide) rfl (ppl_keep_ge hfra hhp8 (by decide) rfl vg8)) ud)
            fun u2 hu2 ⟨ug, q2⟩ => ?_
          rw [← ppl_vecToNat_add pos.2 (cf.G.displ bh)] at ug
          have t2 := packPlan_fr_cons_reg t1 rfl q2
          have ux2 := packPlan_keep q2 (by decide) (by decide) ux
          have hmd2 := ppl_keepH_empty t2 rfl (le_trans hdot300 (Nat.le_add_right _ _))
            (rfl : wa (pt.dotTbl + ((cf.eX.symm bh.1).val * 2 ^ (m + 2) +
              (vecToNat inG &&& (2 ^ (m + 2) - 1)))) = _)
          refine packPlan_seq hw1_le hu2
            (packPlan_loadDot hw hu2 m 93 94 90 92 (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) hm2w h2m2w (Fin.isLt _)
              hdot300 hdotw (ppl_keep_empty t2 (by decide) rfl Ca.env.rDotTbl) ux2 ug hmd2)
            fun u3 hu3 ⟨ut, q3⟩ => ?_
          have t3 := ppl_fr_cons_reg2 t2 rfl rfl q3
          refine packPlan_ifV hw hu3 (by decide) ut
            (fun hz u4 hu4 q4 => by
              have hns : ¬ P.thick (cf.G.arcSrc (cf.G.inArc pos h)) := hthI.2.2.mp hz
              have hseg : segI k = [] := dif_neg hns
              rw [hseg]
              exact packPlan_cost (Nat.zero_le _) (packPlan_nop hu4
                (ppl_emits_nil rfl rfl hHpa (packPlanFr_trans t3 (packPlanFr_of_ge32 q4)))))
            (fun hnz u4 hu4 q4 => by
              have hs : P.thick (cf.G.arcSrc (cf.G.inArc pos h)) := by
                by_contra hn; exact hnz (hthI.2.2.mpr hn)
              have hntt : ¬ P.thickThick (cf.G.inArc pos h) :=
                fun ht => hthin (by have := ht.2; rwa [cf.G.arcDst_inArc] at this)
              have hseg : segI k = [(((packPieceEquiv P cf.eX).symm
                  (canonCdInv P (cf.G.inArc pos h) hntt)).val, 2)] := dif_pos hs
              rw [hseg] at h1wa ⊢
              have t4 := packPlanFr_trans t3 (packPlanFr_of_ge32 q4)
              have hinG_lt : vecToNat inG < 2 ^ L := (vecToNat_lt inG).trans_eq (by rw [hL])
              have ux4 := (q4 90 (by decide)).trans
                ((q3 90 (by decide) (by decide) (by decide)).trans ux2)
              have ug4 := (q4 92 (by decide)).trans
                ((q3 92 (by decide) (by decide) (by decide)).trans ug)
              have uh4 := (q4 91 (by decide)).trans
                ((q3 91 (by decide) (by decide) (by decide)).trans
                  (packPlan_keep q2 (by decide) (by decide) uh))
              have ha_eq : ((canonArcEquiv cf hd_pos).symm (cf.G.inArc pos h)).val =
                  ((cf.eX.symm bh.1).val * 2 ^ L + vecToNat inG) * 2 ^ m + bh.2.val :=
                (packPlan_canonArcEquiv_symm cf hd_pos bh.1 bh.2 inG).trans
                  (ppl_arc_arith hL hd)
              have ha_lt : ((cf.eX.symm bh.1).val * 2 ^ L + vecToNat inG) * 2 ^ m + bh.2.val <
                  packPlanNumA0 cf.nX Lp m := ha_eq ▸ (Fin.isLt _).trans_eq hA0Eq
              have hlk := ppl_oldToGam_lookup hGEq Ca.pm (cf.G.inArc pos h) hntt
              rw [ha_eq] at hlk
              refine packPlan_seq hw1_le hu4
                (packPlan_arcIdx hw hu4 m 88 90 92 91 (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) hLw hmw (Fin.isLt _) hinG_lt
                  (bh.2.isLt.trans_eq hd) hAw (ppl_keep_empty t4 (by decide) rfl Ca.env.curL)
                  ux4 ug4 uh4) fun u5 hu5 ⟨ua, q5⟩ => ?_
              have t5 := packPlan_fr_cons_reg t4 rfl q5
              refine packPlan_seq hw1_le hu5
                (packPlan_aLoadAddV hw hu5 88 packPlanROldToGam 88 (by decide) (by decide)
                  (ppl_keep_empty t5 (by decide) rfl Ca.env.rOldToGam) ua
                  (le_trans (by decide) (le_trans hog300 (Nat.le_add_right _ _)))
                  (lt_trans (Nat.add_lt_add_left ha_lt _) hogw)
                  (ppl_keepH_empty t5 rfl (le_trans hog300 (Nat.le_add_right _ _)) hlk))
                fun u6 hu6 ⟨ugm, q6⟩ => ?_
              have t6 := packPlan_fr_cons_reg t5 rfl q6
              refine packPlan_mono le_rfl
                (ppl_emits_push hw hu6 88 (.inl 2) (by decide) h2w (le_trans hhp8 hgea) h1wa
                  (ppl_keep_empty t6 (by decide) rfl hHpa) ugm rfl)
                fun _ _ e => ppl_emits_pre rfl rfl t6 e)))
      fun _ _ e9 => by
        rw [← hOI]
        exact ppl_emits_pre rfl rfl s7 (ppl_emits_app (cl := cl2) hhp rfl rfl rfl e8 e9)
  · have hthick : P.thick pos := by by_contra hn; exact hn0 (hth.2.2.mpr hn)
    rw [hmap_s2, hs2, dif_pos hthick, List.map_nil]
    exact packPlan_cost (Nat.zero_le _) (packPlan_nop hw7
      (ppl_emits_nil rfl rfl hHp (packPlanFr_trans s6 (packPlanFr_of_ge32 g7))))

private lemma ppl_sites3 {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w)
    {cf : CanonCfg} {b : cf.G.Arc → ℕ} {m Lp : ℕ}
    {hd : cf.G.d = 2 ^ m} {hL : cf.G.L = lanePackBits m + Lp} {hd_pos : 0 < cf.G.d}
    {hpLo hp0 graphP colP phiP fgPtr vTblP aTblP slotInvP hp : ℕ}
    (C : PackPlanP4Ctx w wm cf b hd hL hd_pos hpLo hp0 graphP colP phiP fgPtr vTblP aTblP slotInvP)
    (pIdx : Fin (cf.nX * lanePackJ (2 ^ m) * 2 ^ Lp +
      (cf.nX * 2 ^ cf.G.L +
        cf.nX * cf.G.d * lanePackJ (2 ^ m) * 2 ^ Lp * lanePackQ (2 ^ m) * 2)))
    (hhpV : PackPlanPtrs.vertHdr ⟨hp0, cf.nX, Lp, m⟩ ≤ hp)
    (hRow : wm 253 = vTblP + 5 * pIdx.val) (hHp : wm dvHeap = hp)
    (hend :
      let P := canonPackSetup cf.G hd hL cf.eX
      let S := packDummy b
      hp + 2 * (canonPackSites3 P S (canonPackS4 P S)
        (packPhase1PosEquiv P cf.eX pIdx)).length < 2 ^ w) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let S := packDummy b
    packPlanRuns w R A u Dc packPlanHSites3 wm om (packPlanSites3Cost m w)
      (fun w' => PackPlanEmits [49, 80, 81, 88, 254, 255] wm w' hp
        (packPlanSitePairList P cf.eX
          (canonPackSites3 P S (canonPackS4 P S) (packPhase1PosEquiv P cf.eX pIdx)))) := by
  intro P S
  have hw1_le : 1 ≤ w := le_trans (by decide) hw
  let pt : PackPlanPtrs := ⟨hp0, cf.nX, Lp, m⟩
  let S4 := canonPackS4 P S
  let p := packPhase1PosEquiv P cf.eX pIdx
  let cA1 := mergeExtArcEquiv (sh := laneShape cf.G b) (canonArcEquiv cf hd_pos)
    (packPhase1PosEquiv P cf.eX) P.phase1Map
  let cNTT := packNonTTEquiv P S cA1
  have hGEq := (packPlan_num_eqs cf hd hL).2.2.2.2.1
  have hnttLen := packPlan_nonTTList_length cf b hd_pos P
  have ho := packPlan_pt_p4_ord pt (le_trans C.h300 C.hlo) C.hEnd
  have hhp : 300 ≤ hp := le_trans ho.2.2.2.2.2.2.2.2.2.1 hhpV
  have hpoolw : pt.pool < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_add_right _ _) ho.2.2.2.2.2.2.2.2.2.2.2.1
  have hnt300 : 300 ≤ pt.nttToGam := by
    dsimp only [pt] at ho ⊢; have := C.h300; have := C.hlo; omega
  have hntw : pt.nttToGam + packPlanNumG cf.nX Lp m < 2 ^ w :=
    lt_of_le_of_lt (by dsimp only [pt] at ho ⊢; omega) hpoolw
  have hhp0w : hp0 < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) C.hEnd
  have h3w : 3 < 2 ^ w := lt_of_lt_of_le (by decide) (packPlan_512 hw)
  have ⟨_, _, hfgLo, hfg4, hvEnd, haEnd, hfV, _⟩ := C.fg
  rw [C.hvEq] at hfg4 hvEnd hfV
  have hv300 : 300 ≤ vTblP :=
    le_trans C.h300 (le_trans hfgLo (le_trans (Nat.le_add_right _ _) hfg4))
  have hr4w : vTblP + 5 * pIdx.val + 4 < 2 ^ w := by
    have h1 := packPlan_mul5_add4_lt pIdx.isLt
    exact lt_trans (lt_of_lt_of_le (by rw [Nat.add_assoc]; exact Nat.add_lt_add_left h1 vTblP)
      (le_trans hvEnd (le_trans (Nat.le_add_right _ _) haEnd))) hhp0w
  obtain ⟨_, hInDeg, _, _, hInSlots⟩ := hfV pIdx
  let inP := wm (vTblP + 5 * pIdx.val + 4)
  let seg3 : Fin (S4.inDeg p) → List (ℕ × ℕ) := fun j =>
    match (S4.inSlots p j).1 with
    | Sum.inl _ => []
    | Sum.inr e' => [(((packPieceEquiv P cf.eX).symm (canonCdInv P e'.1.1 e'.2)).val, 3)]
  have hl3 : (List.finRange (S4.inDeg p)).flatMap seg3 =
      packPlanSitePairList P cf.eX (canonPackSites3 P S S4 p) := by
    unfold packPlanSitePairList canonPackSites3
    rw [List.map_filterMap, ← packPlan_flatMap_opt_eq_filterMap]
    refine List.flatMap_congr fun j _ => ?_
    dsimp only [seg3]
    split
    · rename_i _ h1
      split
      · rfl
      · rename_i _ h2; exact absurd (h1.symm.trans h2) Sum.inl_ne_inr
    · rename_i _ h1
      split
      · rename_i _ h2; exact absurd (h2.symm.trans h1) Sum.inl_ne_inr
      · rename_i _ h2; cases h1.symm.trans h2; rfl
  have hdeg_le : S4.inDeg p ≤ canonPackDeg4 m := (packPlan_s4_deg_bounds P b).2.1 p
  have hcost : 140 + (140 + (S4.inDeg p * ((66 * w + 1080) + 174) + 126)) ≤
      packPlanSites3Cost m w := by
    dsimp only [packPlanSites3Cost]
    have hm := Nat.mul_le_mul_right (66 * w + 1254) hdeg_le
    have he : 140 + (140 + (S4.inDeg p * (66 * w + 1080 + 174) + 126)) =
        406 + S4.inDeg p * (66 * w + 1254) := by ring
    rw [he]; exact Nat.add_le_add_left hm 406
  have hr300 : 300 ≤ vTblP + 5 * pIdx.val := le_trans hv300 (Nat.le_add_right _ _)
  dsimp only [packPlanHSites3, mSeqList]
  refine packPlan_cost hcost ?_
  refine packPlan_seq hw1_le hwm
    (packPlan_aLoadAddC hw hwm 254 253 1 (by decide) hRow
      (le_trans (by decide) (le_trans hr300 (Nat.le_add_right _ _)))
      (lt_of_le_of_lt (Nat.add_le_add_left (by decide : 1 ≤ 4) _) hr4w) hInDeg)
    fun w1 hw1 ⟨vd, f1⟩ => ?_
  refine packPlan_seq hw1_le hw1
    (packPlan_aLoadAddC hw hw1 255 253 4 (by decide)
      (packPlan_keep f1 (by decide) (by decide) hRow)
      (le_trans (by decide) (le_trans hr300 (Nat.le_add_right _ _))) hr4w
      (packPlan_keepH f1 (by decide) (le_trans hr300 (Nat.le_add_right _ _)) rfl))
    fun w2 hw2 ⟨vp, f2⟩ => ?_
  have s2 : packPlanFr [254, 255] 0 0 wm w2 :=
    packPlan_fr_cons_reg (packPlanFr_of_reg rfl f1) rfl f2
  have vd2 := packPlan_keep f2 (by decide) (by decide) vd
  have hns := (ppl_sites3Body_wf (K := 3) le_rfl).2.2
  have hdeg_w : S4.inDeg p < 2 ^ w := vd2 ▸ hw2 254
  refine packPlan_mono le_rfl
    (ppl_emits_for0 hw dvJ dvJBnd (by decide) (by decide) (by decide) (eV 254)
      packPlanHSites3Body (66 * w + 1080) (S4.inDeg p) hp [49, 88] [49, 80, 81, 88] seg3 hns
      (by simp [HExpr.depth]) rfl (by dsimp [hExprCost]; omega)
      rfl rfl rfl rfl rfl rfl (by decide) (by decide) hw2 hdeg_w
      (fun wx fx => ⟨trivial, by rw [evalHExpr_var, fx 254 (by decide) (by decide), vd2]⟩)
      hhp (by rw [hl3]; simpa [packPlanSitePairList] using hend)
      (ppl_keep_empty s2 (by decide) rfl hHp)
      (fun j wa oma hpa hwa hja hHpa hgea h1wa hfra => by
        have hpos : 0 < S4.inDeg p := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
        obtain ⟨hinLo, hinHi, hinEq⟩ := hInSlots hpos
        have hin300 : 300 ≤ inP := le_trans C.h300 hinLo
        have hinj_lt : inP + 2 * j.val < hp0 := by
          have : 2 * j.val < 2 * S4.inDeg p := Nat.mul_lt_mul_of_pos_left j.isLt (by decide)
          exact lt_of_lt_of_le (Nat.add_lt_add_left this inP) hinHi
        have hhp_v : hp0 ≤ pt.vertHdr := by dsimp only [pt] at ho ⊢; omega
        have hm_a3 : wa (inP + 2 * j.val) =
            ((packPhase3ArcEquiv P S cf.eX cA1).symm (S4.inSlots p j).1).val :=
          (packPlanFr_heap hfra rfl (le_trans hin300 (Nat.le_add_right _ _))
            (Or.inl (lt_of_lt_of_le hinj_lt (le_trans hhp_v hhpV)))).trans
            (ppl_keepH_empty s2 rfl (le_trans hin300 (Nat.le_add_right _ _)) (hinEq j).1)
        have Ca := (C.frame (by rfl) (Or.inl rfl) s2).frame (by rfl) (Or.inr hhpV) hfra
        dsimp only [packPlanHSites3Body, mSeqList]
        refine packPlan_cost (c1 := (66 * w + 210) + (80 + (120 + (120 + (150 + 400)))))
          (le_of_eq (by ring)) ?_
        refine packPlan_seq hw1_le hwa
          (packPlan_aAddMulC hw hwa 88 255 dvJ 2 (by decide) (by decide)
            (ppl_keep_ge hfra hhp (by decide) rfl vp) hja (by decide) (lt_trans hinj_lt hhp0w))
          fun u1 hu1 ⟨a1, q1⟩ => ?_
        refine packPlan_seq hw1_le hu1
          (packPlan_aLoadV hw hu1 88 88 (by decide) a1
            (le_trans (by decide) (le_trans hin300 (Nat.le_add_right _ _)))
            (packPlan_keepH q1 (by decide) (le_trans hin300 (Nat.le_add_right _ _)) hm_a3))
          fun u2 hu2 ⟨a2, q2⟩ => ?_
        have t2 : packPlanFr [88] 0 0 wa u2 :=
          packPlan_fr_cons_reg (packPlanFr_of_reg rfl q1) rfl q2
        refine packPlan_ifLtV hw hu2 (by decide) (by decide) a2
          (ppl_keep_empty t2 (by decide) rfl Ca.env.rNumG)
          (fun hge u3 hu3 q3 => by
            cases he : (S4.inSlots p j).1 with
            | inl γ₀ =>
              have hv : ((packPhase3ArcEquiv P S cf.eX cA1).symm (Sum.inl γ₀)).val =
                  ((packPieceEquiv P cf.eX).symm γ₀).val :=
                padZeroArcEquiv_symm_inl _ _ γ₀
              rw [he, hv] at hge
              exact absurd ((Fin.isLt _).trans_eq hGEq) (Nat.not_lt_of_ge hge)
            | inr e' =>
              have hv : ((packPhase3ArcEquiv P S cf.eX cA1).symm (Sum.inr e')).val =
                  packPlanNumG cf.nX Lp m + (cNTT.symm e').val :=
                (padZeroArcEquiv_symm_inr (packPieceEquiv P cf.eX) cNTT e').trans
                  (congrArg (· + _) hGEq)
              have hseg : seg3 j =
                  [(((packPieceEquiv P cf.eX).symm (canonCdInv P e'.1.1 e'.2)).val, 3)] := by
                dsimp only [seg3]; rw [he]
              rw [hseg] at h1wa ⊢
              have t3 := packPlanFr_trans t2 (packPlanFr_of_ge32 q3)
              have a2_3 : u3 88 = packPlanNumG cf.nX Lp m + (cNTT.symm e').val :=
                (q3 88 (by decide)).trans (a2.trans (by rw [he, hv]))
              have hn_lt : (cNTT.symm e').val < packPlanNumG cf.nX Lp m :=
                (Fin.isLt _).trans_eq (hnttLen.trans hGEq)
              have hlk := ppl_nttToGam_lookup hGEq Ca.pm e'
              refine packPlan_seq hw1_le hu3
                (packPlan_aSubV hw hu3 88 88 packPlanRNumG (by decide) (by decide) a2_3
                  (ppl_keep_empty t3 (by decide) rfl Ca.env.rNumG) (Nat.le_add_right _ _))
                fun u4 hu4 ⟨a4, q4⟩ => ?_
              rw [Nat.add_sub_cancel_left] at a4
              have t4 := packPlan_fr_cons_reg t3 rfl q4
              refine packPlan_seq hw1_le hu4
                (packPlan_aLoadAddV hw hu4 88 packPlanRNttToGam 88 (by decide) (by decide)
                  (ppl_keep_empty t4 (by decide) rfl Ca.env.rNttToGam) a4
                  (le_trans (by decide) (le_trans hnt300 (Nat.le_add_right _ _)))
                  (lt_trans (Nat.add_lt_add_left hn_lt _) hntw)
                  (ppl_keepH_empty t4 rfl (le_trans hnt300 (Nat.le_add_right _ _)) hlk))
                fun u5 hu5 ⟨a5, q5⟩ => ?_
              have t5 := packPlan_fr_cons_reg t4 rfl q5
              refine packPlan_mono le_rfl
                (ppl_emits_push hw hu5 88 (.inl 3) (by decide) h3w (le_trans hhp hgea) h1wa
                  (ppl_keep_empty t5 (by decide) rfl hHpa) a5 rfl)
                fun _ _ e => ppl_emits_pre rfl rfl t5 e)
          (fun hlt u3 hu3 q3 => by
            cases he : (S4.inSlots p j).1 with
            | inl _ =>
              have hseg : seg3 j = [] := by dsimp only [seg3]; rw [he]
              rw [hseg]
              exact packPlan_cost (Nat.zero_le _) (packPlan_nop hu3
                (ppl_emits_nil rfl rfl hHpa (packPlanFr_trans t2 (packPlanFr_of_ge32 q3))))
            | inr e' =>
              have hv : ((packPhase3ArcEquiv P S cf.eX cA1).symm (Sum.inr e')).val =
                  packPlanNumG cf.nX Lp m + (cNTT.symm e').val :=
                (padZeroArcEquiv_symm_inr (packPieceEquiv P cf.eX) cNTT e').trans
                  (congrArg (· + _) hGEq)
              rw [he, hv] at hlt
              exact absurd hlt (Nat.not_lt_of_ge (Nat.le_add_right _ _)))))
    fun _ _ e => by rw [← hl3]; exact ppl_emits_pre rfl rfl s2 e

private lemma ppl_sites45 {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) {npPos gv hp : ℕ} (k : Fin 2)
    (hhp : 300 ≤ hp) (hend : hp + 2 < 2 ^ w)
    (hI : wm dvI = npPos + (gv * 2 + k.val)) (hNP : wm packPlanRNpPos = npPos)
    (hHp : wm dvHeap = hp) :
    packPlanRuns w R A u Dc packPlanHSites45 wm om 880
      (fun w' => PackPlanEmits [49, 88, 89, 90] wm w' hp [(gv, k.val + 4)]) := by
  have hw1_le : 1 ≤ w := le_trans (by decide) hw
  have h512 := packPlan_512 hw
  have hk2 : k.val < 2 ^ 1 := k.isLt
  dsimp only [packPlanHSites45, mSeqList]
  refine packPlan_cost (c1 := 120 + (120 + (120 + (120 + 400)))) (by decide) ?_
  refine packPlan_seq hw1_le hwm
    (packPlan_aSubV hw hwm 88 dvI packPlanRNpPos (by decide) (by decide) hI hNP
      (Nat.le_add_right _ _)) fun w1 hw1 ⟨v1, f1⟩ => ?_
  rw [Nat.add_sub_cancel_left] at v1
  refine packPlan_seq hw1_le hw1
    (packPlan_aShrC hw hw1 89 88 1 (by decide) v1 (by omega)) fun w2 hw2 ⟨v2, f2⟩ => ?_
  have hv2 : w2 89 = gv := v2.trans (packPlan_mulPow_shr gv k.val 1 hk2)
  refine packPlan_seq hw1_le hw2
    (packPlan_aAndC hw hw2 90 88 1 (by decide) (packPlan_keep f2 (by decide) (by decide) v1)
      (by omega)) fun w3 hw3 ⟨v3, f3⟩ => ?_
  have hv3 : w3 90 = k.val := v3.trans (packPlan_mulPow_and gv k.val 1 hk2)
  refine packPlan_seq hw1_le hw3
    (packPlan_aAddC hw hw3 90 90 4 (by decide) hv3 (by have := k.isLt; omega))
    fun w4 hw4 ⟨v4, f4⟩ => ?_
  have s4 : packPlanFr [88, 89, 90] 0 0 wm w4 :=
    packPlan_fr_cons_reg (packPlan_fr_cons_reg (packPlan_fr_cons_reg
      (packPlanFr_of_reg rfl f1) rfl f2) rfl f3) rfl f4
  refine packPlan_mono le_rfl
    (ppl_emits_push hw hw4 89 (.inr 90) (by decide) (by dsimp only [Sum.elim_inr]; decide) hhp hend
      (ppl_keep_empty s4 (by decide) rfl hHp)
      (packPlan_keep f4 (by decide) (by decide) (packPlan_keep f3 (by decide) (by decide) hv2))
      v4) fun _ _ e => ppl_emits_pre rfl rfl s4 e

private lemma ppl_sites_split {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (S : LaneState G) (S4 : CanonSlots (P.phase3b S).shape)
    (p : P.Phase1Pos) :
    let l012 := packPlanSitePairList P eX
      (canonPackSites0 P S p ++ canonPackSites1 P S p ++ canonPackSites2 P S p)
    let l3 := packPlanSitePairList P eX (canonPackSites3 P S S4 p)
    let l45 := packPlanSitePairList P eX (canonPackSites4 P S p ++ canonPackSites5 P S p)
    l012 ++ l3 ++ l45 = packPlanSitePairList P eX (canonPackSites P S S4 p) ∧
    l012.length + l3.length + l45.length = (canonPackSites P S S4 p).length := by
  intro l012 l3 l45
  have heq : l012 ++ l3 ++ l45 = packPlanSitePairList P eX (canonPackSites P S S4 p) := by
    dsimp only [l012, l3, l45, packPlanSitePairList, canonPackSites]
    simp only [List.map_append, List.append_assoc]
  refine ⟨heq, ?_⟩
  have hl := congrArg List.length heq
  simp only [List.length_append, packPlanSitePairList, List.length_map] at hl
  exact hl

private lemma ppl_end3_arith {hp a b c n B W : ℕ} (hs : a + b + c = n) (hn : n ≤ B)
    (h : hp + 2 * B < W) : hp + 2 * a + 2 * b + 2 * c < W := by omega

private lemma ppl_sites_p_vals {cf : CanonCfg} {m Lp : ℕ}
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + Lp)
    (pIdx : Fin (cf.nX * lanePackJ (2 ^ m) * 2 ^ Lp +
      (cf.nX * 2 ^ cf.G.L +
        cf.nX * cf.G.d * lanePackJ (2 ^ m) * 2 ^ Lp * lanePackQ (2 ^ m) * 2))) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let p := packPhase1PosEquiv P cf.eX pIdx
    (∀ q, p = Sum.inl q →
      pIdx.val = ((packNewPosEquiv P cf.eX).symm q).val ∧
      pIdx.val < packPlanNumNP cf.nX Lp m) ∧
    (∀ pos, p = Sum.inr (Sum.inl pos) →
      pIdx.val = packPlanNumNP cf.nX Lp m +
        ((cf.eX.symm pos.1).val * 2 ^ (lanePackBits m + Lp) + vecToNat pos.2) ∧
      packPlanNumNP cf.nX Lp m ≤ pIdx.val ∧
      pIdx.val < packPlanNumNP cf.nX Lp m + packPlanNumPos cf.nX Lp m) ∧
    (∀ γ k, p = Sum.inr (Sum.inr (γ, k)) →
      pIdx.val = (packPlanNumNP cf.nX Lp m + packPlanNumPos cf.nX Lp m) +
        (((packPieceEquiv P cf.eX).symm γ).val * 2 + k.val) ∧
      packPlanNumNP cf.nX Lp m + packPlanNumPos cf.nX Lp m ≤ pIdx.val) := by
  intro P p
  obtain ⟨hPosEq, _, hNPEq, _, _, _⟩ := packPlan_num_eqs cf hd hL
  let cV1 := packPhase1PosEquiv P cf.eX
  have hsym : (cV1.symm p).val = pIdx.val := congrArg Fin.val (cV1.symm_apply_apply pIdx)
  refine ⟨fun q hq => ?_, fun pos hp' => ?_, fun γ k hp' => ?_⟩
  · have h := hsym.symm.trans
      ((congrArg (fun z => (cV1.symm z).val) hq).trans (packPhase1PosEquiv_symm_inl P cf.eX q))
    exact ⟨h, h ▸ (Fin.isLt _).trans_eq hNPEq⟩
  · have h := hsym.symm.trans
      ((congrArg (fun z => (cV1.symm z).val) hp').trans
        (packPhase1PosEquiv_symm_inr_inl P cf.eX pos))
    have h2 : (cf.eX.symm pos.1).val * 2 ^ cf.G.L + (finVecEquiv cf.G.L pos.2).val =
        (cf.eX.symm pos.1).val * 2 ^ (lanePackBits m + Lp) + vecToNat pos.2 :=
      congrArg (· + vecToNat pos.2) (congrArg ((cf.eX.symm pos.1).val * 2 ^ ·) hL)
    have heq := h.trans (congrArg₂ (· + ·) hNPEq h2)
    have hlt : (cf.eX.symm pos.1).val * 2 ^ (lanePackBits m + Lp) + vecToNat pos.2 <
        packPlanNumPos cf.nX Lp m :=
      packPlan_mulAdd_lt (Fin.isLt _) ((vecToNat_lt pos.2).trans_eq (by rw [hL]))
    exact ⟨heq, heq ▸ Nat.le_add_right _ _, heq ▸ Nat.add_lt_add_left hlt _⟩
  · have h := hsym.symm.trans
      ((congrArg (fun z => (cV1.symm z).val) hp').trans
        (packPhase1PosEquiv_symm_inr_inr P cf.eX γ k))
    have heq : pIdx.val = (packPlanNumNP cf.nX Lp m + packPlanNumPos cf.nX Lp m) +
        (((packPieceEquiv P cf.eX).symm γ).val * 2 + k.val) :=
      h.trans ((congrArg₂ (· + ·) hNPEq (congrArg (· + _) hPosEq)).trans
        (Nat.add_assoc _ _ _).symm)
    exact ⟨heq, heq ▸ Nat.le_add_right _ _⟩

private lemma ppl_buildSitePairs_012 {w R A u : ℕ} {Dc : ℕ → ℕ} {w1 om : ℕ → ℕ}
    (hw : 9 ≤ w) (hw1 : ∀ a, w1 a < 2 ^ w)
    {cf : CanonCfg} {b : cf.G.Arc → ℕ} {m Lp : ℕ}
    {hd : cf.G.d = 2 ^ m} {hL : cf.G.L = lanePackBits m + Lp} {hd_pos : 0 < cf.G.d}
    {hpLo hp0 graphP colP phiP fgPtr vTblP aTblP slotInvP hp : ℕ}
    (C1 : PackPlanP4Ctx w w1 cf b hd hL hd_pos hpLo hp0 graphP colP phiP fgPtr vTblP aTblP slotInvP)
    (pIdx : Fin (cf.nX * lanePackJ (2 ^ m) * 2 ^ Lp +
      (cf.nX * 2 ^ cf.G.L +
        cf.nX * cf.G.d * lanePackJ (2 ^ m) * 2 ^ Lp * lanePackQ (2 ^ m) * 2)))
    (hhpV : PackPlanPtrs.vertHdr ⟨hp0, cf.nX, Lp, m⟩ ≤ hp)
    (hI1 : w1 dvI = pIdx.val) (hHp1 : w1 dvHeap = hp)
    (hend012 :
      let P := canonPackSetup cf.G hd hL cf.eX
      let S := packDummy b
      let p := packPhase1PosEquiv P cf.eX pIdx
      hp + 2 * (packPlanSitePairList P cf.eX
        (canonPackSites0 P S p ++ canonPackSites1 P S p ++ canonPackSites2 P S p)).length <
        2 ^ w) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let S := packDummy b
    let p := packPhase1PosEquiv P cf.eX pIdx
    let l012 := packPlanSitePairList P cf.eX
      (canonPackSites0 P S p ++ canonPackSites1 P S p ++ canonPackSites2 P S p)
    let clM : List ℕ := [49, 80, 81, 82, 83, 88, 89, 90, 91, 92, 93, 94, 254, 255, 256, 257]
    packPlanRuns w R A u Dc
      (hIfZero (eUlt (eV dvI) (eV packPlanRNumNP))
        (hIfZero (eUlt (eV dvI) (eV packPlanRNpPos)) .nop (packPlanHSites2 m))
        (packPlanHSites01 m)) w1 om
      (120 + (packPlanSites01Cost m w + (120 + packPlanSites2Cost m w)))
      (fun w2 => PackPlanEmits clM w1 w2 hp l012) := by
  intro P S p l012 clM
  obtain ⟨hval_inl, hval_mid, hval_hi⟩ := ppl_sites_p_vals hd hL pIdx
  refine packPlan_ifLtV hw hw1 (by decide) (by decide) hI1 C1.env.rNumNP
    (fun hge wa hwa ga => ?_) (fun hlt wa hwa ga => ?_)
  · refine packPlan_cost (c1 := 120 + packPlanSites2Cost m w) (Nat.le_add_left _ _) ?_
    refine packPlan_ifLtV hw hwa (by decide) (by decide)
      ((ga dvI (by decide)).trans hI1)
      ((ga packPlanRNpPos (by decide)).trans C1.env.rNpPos)
      (fun hge2 wb hwb gb => ?_) (fun hlt2 wb hwb gb => ?_)
    · cases hp' : p with
      | inl q => exact absurd (hval_inl q hp').2 (Nat.not_lt_of_ge hge)
      | inr r => cases r with
        | inl pos => exact absurd (hval_mid pos hp').2.2 (Nat.not_lt_of_ge hge2)
        | inr _ =>
          have hnil : l012 = [] := by
            dsimp only [l012, packPlanSitePairList]; rw [hp']; rfl
          rw [hnil]
          exact packPlan_cost (Nat.zero_le _) (packPlan_nop hwb
            (ppl_emits_nil (cl1 := []) rfl rfl hHp1
              (packPlanFr_of_ge32 fun a ha => (gb a ha).trans (ga a ha))))
    · cases hp' : p with
      | inl q => exact absurd (hval_inl q hp').2 (Nat.not_lt_of_ge hge)
      | inr r => cases r with
        | inr pr => exact absurd hlt2 (Nat.not_lt_of_ge (hval_hi pr.1 pr.2 hp').2)
        | inl pos =>
          have hle : l012 = packPlanSitePairList P cf.eX
              (canonPackSites2 P S (.inr (.inl pos))) := by
            dsimp only [l012]; rw [hp']; rfl
          have fg : packPlanFr [] 0 0 w1 wb :=
            packPlanFr_of_ge32 fun a ha => (gb a ha).trans (ga a ha)
          have hend2 : hp + 2 * (canonPackSites2 P S (.inr (.inl pos))).length < 2 ^ w := by
            have hl : (canonPackSites2 P S (.inr (.inl pos))).length = l012.length := by
              rw [hle]; simp only [packPlanSitePairList, List.length_map]
            rw [hl]; exact hend012
          refine packPlan_mono le_rfl
            (ppl_sites2 hw hwb (C1.frame (by rfl) (Or.inl rfl) fg) pos hhpV
              ((ppl_keep_empty fg (by decide) rfl hI1).trans (hval_mid pos hp').1)
              (ppl_keep_empty fg (by decide) rfl hHp1) hend2)
            fun _ _ e => by rw [hle]; exact ppl_emits_pre rfl rfl fg e
  · cases hp' : p with
    | inr r => cases r with
      | inl pos => exact absurd hlt (Nat.not_lt_of_ge (hval_mid pos hp').2.1)
      | inr pr =>
        exact absurd hlt (Nat.not_lt_of_ge
          (le_trans (Nat.le_add_right _ _) (hval_hi pr.1 pr.2 hp').2))
    | inl q =>
      have hle : l012 = packPlanSitePairList P cf.eX (canonPackSites0 P S (.inl q)) ++
          packPlanSitePairList P cf.eX (canonPackSites1 P S (.inl q)) := by
        dsimp only [l012, packPlanSitePairList]; rw [hp']
        simp only [canonPackSites2, List.append_nil, List.map_append]
      have fg : packPlanFr [] 0 0 w1 wa := packPlanFr_of_ge32 ga
      have hend01 : hp + 2 * (canonPackSites0 P S (.inl q) ++
          canonPackSites1 P S (.inl q)).length < 2 ^ w := by
        have hl : (canonPackSites0 P S (.inl q) ++ canonPackSites1 P S (.inl q)).length =
            l012.length := by
          rw [hle]; simp only [packPlanSitePairList, List.length_append, List.length_map]
        rw [hl]; exact hend012
      refine packPlan_mono (Nat.le_add_right _ _)
        (ppl_sites01 hw hwa (C1.frame (by rfl) (Or.inl rfl) fg) q hhpV
          (((ga dvI (by decide)).trans hI1).trans (hval_inl q hp').1)
          ((ga dvHeap (by decide)).trans hHp1) hend01)
        fun _ _ e => by rw [hle]; exact ppl_emits_pre rfl rfl fg e

/-- Correctness of Phase 4a (`packPlanHBuildSitePairs`). -/
lemma packPlan_buildSitePairs {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w)
    {cf : CanonCfg} {b : cf.G.Arc → ℕ} {m Lp : ℕ}
    {hd : cf.G.d = 2 ^ m} {hL : cf.G.L = lanePackBits m + Lp} {hd_pos : 0 < cf.G.d}
    {hpLo hp0 graphP colP phiP fgPtr vTblP aTblP slotInvP hp : ℕ}
    (C : PackPlanP4Ctx w wm cf b hd hL hd_pos hpLo hp0 graphP colP phiP fgPtr vTblP aTblP slotInvP)
    (pIdx : Fin (cf.nX * lanePackJ (2 ^ m) * 2 ^ Lp +
      (cf.nX * 2 ^ cf.G.L +
        cf.nX * cf.G.d * lanePackJ (2 ^ m) * 2 ^ Lp * lanePackQ (2 ^ m) * 2)))
    (hhpV : PackPlanPtrs.vertHdr ⟨hp0, cf.nX, Lp, m⟩ ≤ hp)
    (hI : wm dvI = pIdx.val) (hRow : wm 253 = vTblP + 5 * pIdx.val) (hHp : wm dvHeap = hp)
    (hend : hp + 2 * canonPackSitesBound m < 2 ^ w) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let S := packDummy b
    let ls := packPlanSitePairList P cf.eX
      (canonPackSites P S (canonPackS4 P S) (packPhase1PosEquiv P cf.eX pIdx))
    let cl4a : List ℕ :=
      [49, 80, 81, 82, 83, 88, 89, 90, 91, 92, 93, 94, 243, 244, 254, 255, 256, 257]
    packPlanRuns w R A u Dc (packPlanHBuildSitePairs m) wm om (packPlanSitePairsCost m w)
      (fun w' => w' 243 = hp ∧ w' 244 = ls.length ∧ PackPlanEmits cl4a wm w' hp ls) := by
  intro P S ls cl4a
  have hw1_le : 1 ≤ w := le_trans (by decide) hw
  let S4 := canonPackS4 P S
  let p := packPhase1PosEquiv P cf.eX pIdx
  have ho := packPlan_pt_p4_ord ⟨hp0, cf.nX, Lp, m⟩ (le_trans C.h300 C.hlo) C.hEnd
  have hhp : 300 ≤ hp := le_trans ho.2.2.2.2.2.2.2.2.2.1 hhpV
  have hlen_bd : (canonPackSites P S S4 p).length ≤ canonPackSitesBound m :=
    (packPlan_s4_deg_bounds P b).2.2 p
  let l012 := packPlanSitePairList P cf.eX
    (canonPackSites0 P S p ++ canonPackSites1 P S p ++ canonPackSites2 P S p)
  let l3 := packPlanSitePairList P cf.eX (canonPackSites3 P S S4 p)
  let l45 := packPlanSitePairList P cf.eX (canonPackSites4 P S p ++ canonPackSites5 P S p)
  obtain ⟨hls_eq, hsum_len⟩ := ppl_sites_split P cf.eX S S4 p
  have hend_all : hp + 2 * l012.length + 2 * l3.length + 2 * l45.length < 2 ^ w :=
    ppl_end3_arith hsum_len hlen_bd hend
  let clM : List ℕ := [49, 80, 81, 82, 83, 88, 89, 90, 91, 92, 93, 94, 254, 255, 256, 257]
  let c012 := packPlanSites01Cost m w + (120 + packPlanSites2Cost m w)
  obtain ⟨hval_inl, hval_mid, hval_hi⟩ := ppl_sites_p_vals hd hL pIdx
  dsimp only [packPlanHBuildSitePairs, mSeqList, packPlanSitePairsCost]
  refine packPlan_cost
    (c1 := 50 + ((120 + c012) + (packPlanSites3Cost m w + ((120 + 880) + (120 + 120)))))
    (by dsimp only [c012]; exact le_of_eq (by ring)) ?_
  refine packPlan_seq hw1_le hwm
    (packPlan_aV hw hwm 243 dvHeap (by decide) hHp) fun w1 hw1 ⟨vr0, f1⟩ => ?_
  have s1 : packPlanFr [243] 0 0 wm w1 := packPlanFr_of_reg rfl f1
  have C1 := C.frame (by rfl) (Or.inl rfl) s1
  have hI1 := packPlan_keep f1 (by decide) (by decide) hI
  have hHp1 := packPlan_keep f1 (by decide) (by decide) hHp
  have hend012 : hp + 2 * l012.length < 2 ^ w :=
    lt_of_le_of_lt (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hend_all
  refine packPlan_seq hw1_le hw1
    (ppl_buildSitePairs_012 hw hw1 C1 pIdx hhpV hI1 hHp1 hend012) fun w2 hw2 e2 => ?_
  have C2 := C1.frame (by rfl) (Or.inr hhpV) e2.2.2
  have hRow2 := ppl_keep_ge e2.2.2 hhp (by decide) rfl
    (packPlan_keep f1 (by decide) (by decide) hRow)
  have hend3 : hp + 2 * l012.length + 2 * (canonPackSites3 P S S4 p).length < 2 ^ w := by
    have : (canonPackSites3 P S S4 p).length = l3.length := by
      simp only [l3, packPlanSitePairList, List.length_map]
    rw [this]; exact lt_of_le_of_lt (Nat.le_add_right _ _) hend_all
  refine packPlan_seq hw1_le hw2
    (ppl_sites3 hw hw2 C2 pIdx (le_trans hhpV (Nat.le_add_right _ _)) hRow2 e2.1 hend3)
    fun w3 hw3 e3 => ?_
  have e23 : PackPlanEmits clM w1 w3 hp (l012 ++ l3) := ppl_emits_app hhp rfl rfl rfl e2 e3
  have C3 := C1.frame (by rfl) (Or.inr hhpV) e23.2.2
  have hI3 := ppl_keep_ge e23.2.2 hhp (by decide) rfl hI1
  let hp3 := hp + 2 * (l012 ++ l3).length
  have hhp3 : 300 ≤ hp3 := le_trans hhp (Nat.le_add_right _ _)
  have hend45_all : hp3 + 2 * l45.length < 2 ^ w := by
    have he : hp3 + 2 * l45.length = hp + 2 * l012.length + 2 * l3.length + 2 * l45.length := by
      dsimp only [hp3]; rw [List.length_append, Nat.mul_add, ← Nat.add_assoc hp]
    exact he.trans_lt hend_all
  have hstep45 : packPlanRuns w R A u Dc
      (hIfZero (eUlt (eV dvI) (eV packPlanRNpPos)) packPlanHSites45 .nop) w3 om (120 + 880)
      (fun w4 => PackPlanEmits [49, 88, 89, 90] w3 w4 hp3 l45) := by
    refine packPlan_ifLtV hw hw3 (by decide) (by decide) hI3 C3.env.rNpPos
      (fun hge wa hwa ga => ?_) (fun hlt wa hwa ga => ?_)
    · cases hp' : p with
      | inl q =>
        exact absurd (lt_of_lt_of_le (hval_inl q hp').2 (Nat.le_add_right _ _))
          (Nat.not_lt_of_ge hge)
      | inr r => cases r with
        | inl pos => exact absurd (hval_mid pos hp').2.2 (Nat.not_lt_of_ge hge)
        | inr pr =>
          rcases pr with ⟨γ, k⟩
          have hle : l45 = [(((packPieceEquiv P cf.eX).symm γ).val, k.val + 4)] := by
            dsimp only [l45, packPlanSitePairList]; rw [hp']
            cases k using Fin.cases with
            | zero => rfl
            | succ k' =>
              have hk0 : k' = 0 := Fin.ext (Nat.lt_one_iff.mp k'.isLt)
              subst hk0; rfl
          have hend45 : hp3 + 2 < 2 ^ w := by
            have hl : l45.length = 1 := by rw [hle]; rfl
            rw [hl] at hend45_all; exact hend45_all
          refine packPlan_mono le_rfl
            (ppl_sites45 hw hwa k hhp3 hend45
              (((ga dvI (by decide)).trans hI3).trans (hval_hi γ k hp').1)
              ((ga packPlanRNpPos (by decide)).trans C3.env.rNpPos)
              ((ga dvHeap (by decide)).trans e23.1))
            fun _ _ e => by
              rw [hle]
              exact ppl_emits_pre (cl1 := []) rfl rfl (packPlanFr_of_ge32 ga) e
    · have hnil : l45 = [] := by
        cases hp' : p with
        | inl _ => dsimp only [l45, packPlanSitePairList]; rw [hp']; rfl
        | inr r => cases r with
          | inl _ => dsimp only [l45, packPlanSitePairList]; rw [hp']; rfl
          | inr pr => exact absurd hlt (Nat.not_lt_of_ge (hval_hi pr.1 pr.2 hp').2)
      rw [hnil]
      exact packPlan_cost (Nat.zero_le _) (packPlan_nop hwa
        (ppl_emits_nil (cl1 := []) rfl rfl e23.1 (packPlanFr_of_ge32 ga)))
  refine packPlan_seq hw1_le hw3 hstep45 fun w4 hw4 e4 => ?_
  have e14 : PackPlanEmits clM w1 w4 hp ls := by
    change PackPlanEmits clM w1 w4 hp (packPlanSitePairList P cf.eX (canonPackSites P S S4 p))
    rw [← hls_eq]; exact ppl_emits_app hhp rfl rfl rfl e23 e4
  have vr0_4 := ppl_keep_ge e14.2.2 hhp (by decide) rfl vr0
  refine packPlan_seq hw1_le hw4
    (packPlan_aSubV hw hw4 244 dvHeap 243 (by decide) (by decide) e14.1 vr0_4
      (Nat.le_add_right _ _)) fun w5 hw5 ⟨v5, f5⟩ => ?_
  rw [Nat.add_sub_cancel_left] at v5
  refine packPlan_mono le_rfl
    (packPlan_aShrC hw hw5 244 244 1 (by decide) v5 (lt_of_lt_of_le (by decide) hw))
    fun w6 _ ⟨v6, f6⟩ => ?_
  have hv6 : w6 244 = ls.length := by
    rw [v6, Nat.mul_comm 2 ls.length]
    exact (by simpa using packPlan_mulPow_shr ls.length 0 1 (by decide : 0 < 2 ^ 1))
  have s46 : packPlanFr [244] 0 0 w4 w6 :=
    packPlan_fr_cons_reg (packPlanFr_of_reg rfl f5) rfl f6
  refine ⟨ppl_keep_empty s46 (by decide) rfl vr0_4, hv6,
    ppl_keep_empty s46 (by decide) rfl e14.1,
    packPlan_pairs_frame e14.2.1 fun x hx _ => ppl_keepH_empty s46 rfl (le_trans hhp hx) rfl,
    packPlanFr_trans (packPlanFr_widen_empty rfl s1)
      (packPlanFr_trans (packPlanFr_widen rfl le_rfl le_rfl e14.2.2)
        (packPlanFr_widen_empty rfl s46))⟩

end PackPlanPhase4a

end Superlinear.CompressionBridge
