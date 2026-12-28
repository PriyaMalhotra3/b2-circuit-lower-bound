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

public import Superlinear.CompressionBridge.CompressionDiagSubstDefs

/-!
# Compression-to-Diag `hBuildSubstPass1` Correctness and Rejection (`§4B.3b.3a`, Pass 1)
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

section MemStmtDiag

/-! ##### Private micro-lemmas for `hBuildSubstPass1` -/

private def sp1VarsInB : HExpr → Bool
  | .const _ => true
  | .var s => decide (32 ≤ s ∧ s < 300)
  | .bin _ e1 e2 => sp1VarsInB e1 && sp1VarsInB e2
  | .load e => sp1VarsInB e
  | .descr e => sp1VarsInB e

private lemma sp1_vi {w : ℕ} (h300 : 300 ≤ 2 ^ w) :
    ∀ {e : HExpr}, sp1VarsInB e = true → e.VarsIn 32 (2 ^ w)
  | .const _, _ => trivial
  | .var _, h => by
    simp only [sp1VarsInB, decide_eq_true_eq] at h
    exact ⟨h.1, lt_of_lt_of_le h.2 h300⟩
  | .bin _ _ _, h => by
    simp only [sp1VarsInB, Bool.and_eq_true] at h
    exact ⟨sp1_vi h300 h.1, sp1_vi h300 h.2⟩
  | .load e, h => sp1_vi (e := e) h300 h
  | .descr e, h => sp1_vi (e := e) h300 h

private lemma sp1_512 {w : ℕ} (hw : 9 ≤ w) : 512 ≤ 2 ^ w :=
  le_trans (by decide : 512 ≤ 2 ^ 9) (Nat.pow_le_pow_right (by decide) hw)

private lemma sp1_half_eq {w : ℕ} (hw : 9 ≤ w) : 2 ^ w = 2 * 2 ^ (w - 1) := by
  calc 2 ^ w = 2 ^ ((w - 1) + 1) := by congr 1; omega
    _ = 2 * 2 ^ (w - 1) := by rw [pow_succ']

private lemma sp1_dv300 {w s : ℕ} (h512 : 512 ≤ 2 ^ w)
    (h1 : 32 ≤ s := by decide) (h2 : s < 300 := by decide) :
    32 ≤ s ∧ s < 2 ^ w :=
  ⟨h1, by omega⟩

private lemma sp1_ne_300 {s x : ℕ} (hx : 300 ≤ x) (hs : s < 300 := by decide) : s ≠ x := by
  omega

private lemma sp1_300_ne {s x : ℕ} (hx : 300 ≤ x) (hs : s < 300 := by decide) : x ≠ s := by
  omega

private lemma sp1_lt_300 {s x : ℕ} (hx : 300 ≤ x) (hs : s < 300 := by decide) : s < x := by
  omega

private lemma sp1_not_mem_300 {l : List ℕ} (hl : ∀ y ∈ l, y < 300) {x : ℕ} (hx : 300 ≤ x) :
    x ∉ l := fun h => by have := hl x h; omega

private lemma sp1_not_mem_sub {l1 l2 : List ℕ} (hsub : ∀ y ∈ l1, y ∈ l2) {x : ℕ}
    (hx : x ∉ l2) : x ∉ l1 := fun h => hx (hsub x h)

private lemma sp1_ne_of_not_mem {l : List ℕ} {d x : ℕ} (hd : d ∈ l) (hx : x ∉ l) : x ≠ d :=
  fun h => hx (h ▸ hd)

private lemma sp1_all_lt300 {l : List ℕ}
    (h : l.all (fun a => decide (a < 300)) = true) : ∀ y ∈ l, y < 300 :=
  fun y hy => of_decide_eq_true (List.all_eq_true.mp h y hy)

private lemma sp1_all_sub {l1 l2 : List ℕ}
    (h : l1.all (fun a => decide (a ∈ l2)) = true) : ∀ y ∈ l1, y ∈ l2 :=
  fun y hy => of_decide_eq_true (List.all_eq_true.mp h y hy)

private lemma sp1_rem_step {r0 r1 a b : ℕ} (h0 : a + b ≤ r0) (h1 : r0 - a ≤ r1) : b ≤ r1 := by
  omega

private lemma sp1_rem_sub2 {r0 r1 r2 a b c : ℕ} (h1 : r0 - a ≤ r1) (h2 : r1 - b ≤ r2)
    (hle : a + b ≤ c) : r0 - c ≤ r2 := by omega

private lemma sp1_rem_sub3 {r0 r1 r2 r3 a b c d : ℕ}
    (h1 : r0 - a ≤ r1) (h2 : r1 - b ≤ r2) (h3 : r2 - c ≤ r3)
    (hle : a + b + c ≤ d) : r0 - d ≤ r3 := by omega

private lemma sp1_rem_need {r0 r1 a c need : ℕ} (h0 : c ≤ r0) (h1 : r0 - a ≤ r1)
    (hle : a + need ≤ c) : need ≤ r1 := by omega

private lemma sp1_eStep_cost_le (c w : ℕ) :
    c + 144 + (66 * w + 462) ≤ c + 100 * w + 900 := by
  have h : 66 * w ≤ 100 * w := Nat.mul_le_mul_right w (by decide)
  omega

private lemma sp1_vStep_cost_le (c w : ℕ) :
    48 + 48 + c + (132 * w + 1218) ≤ c + 200 * w + 1800 := by
  have h : 132 * w ≤ 200 * w := Nat.mul_le_mul_right w (by decide)
  omega

private lemma sp1_ge300_add {a b : ℕ} (h : 300 ≤ a) : 300 ≤ a + b :=
  le_trans h (Nat.le_add_right a b)

private lemma sp1_ge32 {a : ℕ} (h : 300 ≤ a) : 32 ≤ a :=
  le_trans (by decide) h

private lemma sp1_idx_lt {p k i n d m : ℕ} (hi : i < n) (hd : d < k) (h : p + k * n ≤ m) :
    p + k * i + d < m := by
  have h1 : k * (i + 1) ≤ k * n := Nat.mul_le_mul_left k hi
  rw [Nat.mul_add, Nat.mul_one] at h1
  omega

private lemma sp1_idx_mul_lt {i j m n : ℕ} (hi : i < m) (hj : j < n) :
    i * n + j < m * n := by
  calc i * n + j < i * n + n := Nat.add_lt_add_left hj _
    _ = (i + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ m * n := Nat.mul_le_mul_right n hi

private lemma sp1_succ_mul_le {i m n : ℕ} (hi : i < m) : (i + 1) * n ≤ m * n :=
  Nat.mul_le_mul_right n hi

private lemma sp1_s1Frame_eq {N : WireNetworkSpec} {H' : ℝ} {T : RatS1Template N H'}
    (P : SymS1Params T) (locPtr : ℕ) :
    locPtr + s1FrameSize N P =
      locPtr + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E +
        7 * s1MaxOps N P + s1MaxArgWords N P := by
  dsimp only [s1FrameSize]; omega

private lemma sp1_s1Hdr_le {N : WireNetworkSpec} {H' : ℝ}
    (S_rn : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S_rn)
    (libOff basePtr : ℕ) :
    s1HdrSize ≤ (s1StaticWords S_rn E libOff basePtr).length := by
  dsimp only [s1StaticWords]; rw [List.length_append, s1StaticHdr_length]; omega

private lemma sp1_dep_cap {N : WireNetworkSpec} {H' : ℝ}
    (S_rn : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S_rn)
    {maxA : ℕ} (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA) :
    detDepth E.T a ≤ E.C_d * (maxA + 1) * E.T.j₀ := by
  have hmd : maxDem N a ≤ maxA := Finset.sup_le fun i _ => haLe i
  exact ((E.hC_d a).trans (Nat.mul_le_mul_left _ (by omega))).trans
    (Nat.le_mul_of_pos_right _ E.T.hj₀)

/-! ##### Clobber lists and once-decided bounds -/

private abbrev sp1RcSClobs : List ℕ := [dvValS, dvChoicePtr, dvI, dvIBnd, dvTmpB]
private abbrev sp1RcAClobs : List ℕ := [dvTmpA, dvChoicePtr, dvI, dvIBnd, dvTmpB]
private abbrev sp1ELoopClobs : List ℕ :=
  [dvQ, dvQBnd, dvTmpA, dvChoicePtr, dvI, dvIBnd, dvTmpB]
private abbrev sp1Setup3Clobs : List ℕ := [dvS1ValS, dvS1SPtr, dvS1APtr]
private abbrev sp1ChkClobs : List ℕ :=
  [dvI, dvIBnd, dvE, dvEBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvAcc1, dvAcc2, dvS1Depth]
private abbrev sp1GIClobs : List ℕ :=
  [dvI, dvIBnd, dvJ, dvJBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvS1GI]
private abbrev sp1WcClobs : List ℕ :=
  [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvS1Wc]
private abbrev sp1MetaClobs : List ℕ :=
  [dvI, dvIBnd, dvE, dvEBnd, dvJ, dvJBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5,
    dvAcc1, dvAcc2, dvS1Depth, dvS1GI, dvS1Wc]
private abbrev sp1CoreClobs : List ℕ :=
  [dvScore0, dvHeap, dvS1NIn, dvAcc1, dvI, dvIBnd, dvE, dvEBnd,
    dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5]
private abbrev sp1EmitClobs : List ℕ :=
  [dvScore0, dvHeap, dvAcc1, dvAcc2, dvI, dvIBnd, dvE, dvEBnd,
    dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8, dvS1NIn, dvS1NHid,
    dvS1OpsPtr, dvS1OpsLen, dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS, dvGGOff, dvGShOff,
    dvGShStr, dvGSb, dvGSmax, dvGCs, dvGLoop, dvGLoopBnd, dvGJ, dvGJBnd, dvSrTagOff, dvSrCS,
    dvSrQ, dvSrR, dvSrW, dvSrGOff, dvSrInOff, dvSrInStr, dvSrCs, dvSrA0, dvSrA1, dvSrA2,
    dvSrA3, dvSrS0, dvSrS3, dvSrK, dvSrKBnd, dvSrNArgs, dvPayI, dvPayIBnd]
private abbrev sp1VLoopClobs : List ℕ :=
  [dvRoundK, dvS0Flag, dvS1Vert, dvP0, dvSubstLocPtr] ++ sp1EmitClobs

private lemma sp1RcS_lt300 : ∀ y ∈ sp1RcSClobs, y < 300 := sp1_all_lt300 (by decide)
private lemma sp1RcA_lt300 : ∀ y ∈ sp1RcAClobs, y < 300 := sp1_all_lt300 (by decide)
private lemma sp1ELoop_lt300 : ∀ y ∈ sp1ELoopClobs, y < 300 := sp1_all_lt300 (by decide)
private lemma sp1Setup3_lt300 : ∀ y ∈ sp1Setup3Clobs, y < 300 := sp1_all_lt300 (by decide)
private lemma sp1Meta_lt300 : ∀ y ∈ sp1MetaClobs, y < 300 := sp1_all_lt300 (by decide)
private lemma sp1Emit_lt300 : ∀ y ∈ sp1EmitClobs, y < 300 := sp1_all_lt300 (by decide)
private lemma sp1VLoop_lt300 : ∀ y ∈ sp1VLoopClobs, y < 300 := sp1_all_lt300 (by decide)
private lemma sp1Iter_lt300 : ∀ y ∈ buildSubstPass1IterClobs, y < 300 :=
  sp1_all_lt300 (by decide)
private lemma sp1All_lt300 : ∀ y ∈ buildSubstPass1Clobs, y < 300 := sp1_all_lt300 (by decide)

private lemma sp1Core_sub_emit : ∀ y ∈ sp1CoreClobs, y ∈ sp1EmitClobs :=
  sp1_all_sub (by decide)
private lemma sp1RcA_sub_eLoop : ∀ y ∈ sp1RcAClobs, y ∈ sp1ELoopClobs :=
  sp1_all_sub (by decide)
private lemma sp1Chk_sub_meta : ∀ y ∈ sp1ChkClobs, y ∈ sp1MetaClobs := sp1_all_sub (by decide)
private lemma sp1GI_sub_meta : ∀ y ∈ sp1GIClobs, y ∈ sp1MetaClobs := sp1_all_sub (by decide)
private lemma sp1Wc_sub_meta : ∀ y ∈ sp1WcClobs, y ∈ sp1MetaClobs := sp1_all_sub (by decide)
private lemma sp1Emit_sub_vLoop : ∀ y ∈ sp1EmitClobs, y ∈ sp1VLoopClobs :=
  fun _ hy => List.mem_append_right _ hy
private lemma sp1RcS_sub_iter : ∀ y ∈ sp1RcSClobs, y ∈ buildSubstPass1IterClobs :=
  sp1_all_sub (by decide)
private lemma sp1ELoop_sub_iter : ∀ y ∈ sp1ELoopClobs, y ∈ buildSubstPass1IterClobs :=
  sp1_all_sub (by decide)
private lemma sp1Setup3_sub_iter : ∀ y ∈ sp1Setup3Clobs, y ∈ buildSubstPass1IterClobs :=
  sp1_all_sub (by decide)
private lemma sp1Meta_sub_iter : ∀ y ∈ sp1MetaClobs, y ∈ buildSubstPass1IterClobs :=
  sp1_all_sub (by decide)
private lemma sp1VLoop_sub_iter : ∀ y ∈ sp1VLoopClobs, y ∈ buildSubstPass1IterClobs :=
  sp1_all_sub (by decide)
private lemma sp1Iter_sub_all : ∀ y ∈ buildSubstPass1IterClobs, y ∈ buildSubstPass1Clobs :=
  fun _ hy => List.mem_append_right _ hy

/-! ##### Expression evaluation and concrete-cost statement wrappers -/

lemma evalHExpr_add_mod {w R A : ℕ} {Dc : ℕ → ℕ} {wm : ℕ → ℕ} {e₁ e₂ : HExpr} {a b : ℕ}
    (h1 : evalHExpr w R A Dc wm e₁ = some a) (h2 : evalHExpr w R A Dc wm e₂ = some b) :
    evalHExpr w R A Dc wm (eAdd e₁ e₂) = some ((a + b) % 2 ^ w) := by
  simp [evalHExpr, h1, h2, evalMemBinOp, ramWordMask]

private lemma sp1_ev_var {w R A : ℕ} {Dc wm : ℕ → ℕ} {s v : ℕ} (h : wm s = v) :
    evalHExpr w R A Dc wm (eV s) = some v := by
  rw [← h]; exact evalHExpr_var s

private lemma sp1_ev_add_c {w R A : ℕ} {Dc wm : ℕ → ℕ} {s a c : ℕ}
    (hs : wm s = a) (hlt : a + c < 2 ^ w) :
    evalHExpr w R A Dc wm (eAdd (eV s) (eC c)) = some (a + c) :=
  evalHExpr_add (sp1_ev_var hs) (evalHExpr_const (by omega)) hlt

private lemma sp1_ld_add_c {w R A : ℕ} {Dc wm : ℕ → ℕ} {s a c v : ℕ}
    (hs : wm s = a) (ha32 : 32 ≤ a) (hlt : a + c < 2 ^ w) (hm : wm (a + c) = v) :
    (eLoad (eAdd (eV s) (eC c))).LoadsGe 32 w R A Dc wm ∧
      evalHExpr w R A Dc wm (eLoad (eAdd (eV s) (eC c))) = some v := by
  have hea := sp1_ev_add_c (w := w) (R := R) (A := A) (Dc := Dc) hs hlt
  exact ⟨⟨⟨trivial, trivial⟩, a + c, hea, by omega⟩, by rw [← hm]; exact evalHExpr_load hea⟩

private lemma sp1_ld_plan_ok {w R A : ℕ} {Dc wm : ℕ → ℕ} {planPtr c v dstSlot : ℕ}
    (hdst300 : dstSlot < 300) (hdst_ne : dstSlot ≠ dvPlanPtr)
    (hpl300 : 300 ≤ planPtr) (hlt : planPtr + c < 2 ^ w)
    (hpl : wm dvPlanPtr = planPtr) (hm : wm (planPtr + c) = v) :
    ∀ wm', (∀ x, 32 ≤ x → x ∉ [dstSlot, dvI] → wm' x = wm x) →
      (eLoad (eAdd (eV dvPlanPtr) (eC c))).LoadsGe 32 w R A Dc wm' ∧
        evalHExpr w R A Dc wm' (eLoad (eAdd (eV dvPlanPtr) (eC c))) = some v := by
  intro wm' hfr
  have h1 : wm' dvPlanPtr = planPtr :=
    (hfr dvPlanPtr (by decide) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨Ne.symm hdst_ne, by decide⟩)).trans hpl
  have h2 : wm' (planPtr + c) = v :=
    (hfr (planPtr + c) (by omega) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨by omega, sp1_300_ne (by omega)⟩)).trans hm
  exact sp1_ld_add_c h1 (by omega) hlt h2

private lemma sp1_a_const {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (dst c rem : ℕ) (hwm : ∀ x, wm x < 2 ^ w) (hc : c < 2 ^ w) (hrem : 42 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eC c)) wm om rem = some (wm', om, rem') ∧
      rem - 42 ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧ wm' dst = c ∧
      (∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ := hDoAssign (R := R) (A := A) (u := u) (Dc := Dc)
    (dst := dst) (e := eC c) (om := om) (rem := rem) (val := c) (by omega)
    (by simp [HExpr.depth]) trivial hwm trivial (evalHExpr_const hc)
    (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, hw', hv, hf⟩

private lemma sp1_a_var {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s rem : ℕ) {v : ℕ} (hs : 32 ≤ s ∧ s < 300) (hwm : ∀ x, wm x < 2 ^ w)
    (hv0 : wm s = v) (hrem : 48 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eV s)) wm om rem = some (wm', om, rem') ∧
      rem - 48 ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧ wm' dst = v ∧
      (∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have h512 := sp1_512 hw
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ := hDoAssign (R := R) (A := A) (u := u) (Dc := Dc)
    (dst := dst) (e := eV s) (om := om) (rem := rem) (val := v) (by omega)
    (by simp [HExpr.depth]) ⟨hs.1, by omega⟩ hwm trivial (sp1_ev_var hv0)
    (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, hw', hv, hf⟩

private lemma sp1_a_add_ld {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s1 s2 c rem : ℕ) {a p b : ℕ}
    (hs1 : 32 ≤ s1 ∧ s1 < 300) (hs2 : 32 ≤ s2 ∧ s2 < 300)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s1 = a) (hp : wm s2 = p)
    (hp32 : 32 ≤ p) (hpc : p + c < 2 ^ w) (hm : wm (p + c) = b)
    (hab : a + b < 2 ^ w) (hrem : 204 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eAdd (eV s1) (eLoad (eAdd (eV s2) (eC c)))))
        wm om rem = some (wm', om, rem') ∧
      rem - 204 ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧ wm' dst = a + b ∧
      (∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have h512 := sp1_512 hw
  obtain ⟨hll, hle⟩ := sp1_ld_add_c (w := w) (R := R) (A := A) (Dc := Dc) hp hp32 hpc hm
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ := hDoAssign (R := R) (A := A) (u := u) (Dc := Dc)
    (dst := dst) (e := eAdd (eV s1) (eLoad (eAdd (eV s2) (eC c)))) (om := om) (rem := rem)
    (val := a + b) (by omega) (by simp [HExpr.depth])
    ⟨⟨hs1.1, by omega⟩, ⟨⟨hs2.1, by omega⟩, trivial⟩⟩ hwm ⟨trivial, hll⟩
    (evalHExpr_add (sp1_ev_var ha) hle hab) (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, hw', hv, hf⟩

private lemma sp1_s_add_v_v {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (s1 s2 sv rem : ℕ) {a b v : ℕ}
    (hs1 : 32 ≤ s1 ∧ s1 < 300) (hs2 : 32 ≤ s2 ∧ s2 < 300) (hsv : 32 ≤ sv ∧ sv < 300)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s1 = a) (hb : wm s2 = b) (hv0 : wm sv = v)
    (hab : a + b < 2 ^ w) (hrem : 144 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hStore (eAdd (eV s1) (eV s2)) (eV sv)) wm om rem =
        some (wm', om, rem') ∧
      rem - 144 ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧ wm' (a + b) = v ∧
      (∀ x, 32 ≤ x → x ≠ a + b → wm' x = wm x) := by
  have h512 := sp1_512 hw
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ := hDoStore (R := R) (A := A) (u := u) (Dc := Dc)
    (addrE := eAdd (eV s1) (eV s2)) (valE := eV sv) (om := om) (rem := rem)
    (addr := a + b) (val := v) (by omega) (by simp [HExpr.depth]) (by simp [HExpr.depth])
    ⟨⟨hs1.1, by omega⟩, ⟨hs2.1, by omega⟩⟩ ⟨hsv.1, by omega⟩ hwm ⟨trivial, trivial⟩ trivial
    (evalHExpr_add (sp1_ev_var ha) (sp1_ev_var hb) hab) (sp1_ev_var hv0)
    (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, hw', hv, hf⟩

private lemma sp1_s_v_add_v {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (p s1 s2 rem : ℕ) {a v1 v2 : ℕ}
    (hp : 32 ≤ p ∧ p < 300) (hs1 : 32 ≤ s1 ∧ s1 < 300) (hs2 : 32 ≤ s2 ∧ s2 < 300)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm p = a) (h1 : wm s1 = v1) (h2 : wm s2 = v2)
    (hvlt : v1 + v2 < 2 ^ w) (hrem : 144 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hStore (eV p) (eAdd (eV s1) (eV s2))) wm om rem =
        some (wm', om, rem') ∧
      rem - 144 ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧ wm' a = v1 + v2 ∧
      (∀ x, 32 ≤ x → x ≠ a → wm' x = wm x) := by
  have h512 := sp1_512 hw
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ := hDoStore (R := R) (A := A) (u := u) (Dc := Dc)
    (addrE := eV p) (valE := eAdd (eV s1) (eV s2)) (om := om) (rem := rem)
    (addr := a) (val := v1 + v2) (by omega) (by simp [HExpr.depth]) (by simp [HExpr.depth])
    ⟨hp.1, by omega⟩ ⟨⟨hs1.1, by omega⟩, ⟨hs2.1, by omega⟩⟩ hwm trivial ⟨trivial, trivial⟩
    (sp1_ev_var ha) (evalHExpr_add (sp1_ev_var h1) (sp1_ev_var h2) hvlt)
    (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, hw', hv, hf⟩

private lemma sp1_s_add_c_v {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (p c sv rem : ℕ) {a v : ℕ}
    (hp : 32 ≤ p ∧ p < 300) (hsv : 32 ≤ sv ∧ sv < 300)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm p = a) (hlt : a + c < 2 ^ w) (hv0 : wm sv = v)
    (hrem : 138 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hStore (eAdd (eV p) (eC c)) (eV sv)) wm om rem =
        some (wm', om, rem') ∧
      rem - 138 ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧ wm' (a + c) = v ∧
      (∀ x, 32 ≤ x → x ≠ a + c → wm' x = wm x) := by
  have h512 := sp1_512 hw
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ := hDoStore (R := R) (A := A) (u := u) (Dc := Dc)
    (addrE := eAdd (eV p) (eC c)) (valE := eV sv) (om := om) (rem := rem)
    (addr := a + c) (val := v) (by omega) (by simp [HExpr.depth]) (by simp [HExpr.depth])
    ⟨⟨hp.1, by omega⟩, trivial⟩ ⟨hsv.1, by omega⟩ hwm ⟨trivial, trivial⟩ trivial
    (sp1_ev_add_c ha hlt) (sp1_ev_var hv0) (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, hw', hv, hf⟩

private lemma sp1_s_wd_mod {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    {wdArr basePtr gVal nE qVal valS tmpA rem : ℕ}
    (hwm : ∀ x, wm x < 2 ^ w)
    (hwa : wm dvSubstWdArr = wdArr) (hgm : wm dvStageM = gVal)
    (htbl : wm dvTblPtr = basePtr) (hq : wm dvQ = qVal)
    (hvs : wm dvValS = valS) (hta : wm dvTmpA = tmpA)
    (hb32 : 32 ≤ basePtr) (hbne : basePtr + s1OffNE < 2 ^ w)
    (hne : wm (basePtr + s1OffNE) = nE) (hne_half : nE < 2 ^ (w - 1))
    (haddr : wdArr + (gVal * nE + qVal) < 2 ^ w) (hrem : 66 * w + 462 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (hStore (eAdd (eV dvSubstWdArr) (eAdd (eMul (eV dvStageM)
            (eLoad (eAdd (eV dvTblPtr) (eC s1OffNE)))) (eV dvQ)))
          (eAdd (eV dvValS) (eV dvTmpA))) wm om rem = some (wm', om, rem') ∧
      rem - (66 * w + 462) ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧
      wm' (wdArr + (gVal * nE + qVal)) = (valS + tmpA) % 2 ^ w ∧
      (∀ x, 32 ≤ x → x ≠ wdArr + (gVal * nE + qVal) → wm' x = wm x) := by
  have h512 := sp1_512 hw
  obtain ⟨hll, hle⟩ := sp1_ld_add_c (w := w) (R := R) (A := A) (Dc := Dc) htbl hb32 hbne hne
  have hae : evalHExpr w R A Dc wm
      (eAdd (eV dvSubstWdArr) (eAdd (eMul (eV dvStageM)
        (eLoad (eAdd (eV dvTblPtr) (eC s1OffNE)))) (eV dvQ))) =
      some (wdArr + (gVal * nE + qVal)) :=
    evalHExpr_add (sp1_ev_var hwa)
      (evalHExpr_add (evalHExpr_mul (sp1_ev_var hgm) hle (by omega) hne_half)
        (sp1_ev_var hq) (by omega)) haddr
  have hve := evalHExpr_add_mod (sp1_ev_var (w := w) (R := R) (A := A) (Dc := Dc) hvs)
    (sp1_ev_var hta)
  have hceq :
      hExprCost w (eAdd (eV dvSubstWdArr) (eAdd (eMul (eV dvStageM)
        (eLoad (eAdd (eV dvTblPtr) (eC s1OffNE)))) (eV dvQ))) +
      hExprCost w (eAdd (eV dvValS) (eV dvTmpA)) + 30 = 66 * w + 462 := by
    dsimp only [hExprCost]; ring
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ := hDoStore (R := R) (A := A) (u := u) (Dc := Dc)
    (addrE := eAdd (eV dvSubstWdArr) (eAdd (eMul (eV dvStageM)
      (eLoad (eAdd (eV dvTblPtr) (eC s1OffNE)))) (eV dvQ)))
    (valE := eAdd (eV dvValS) (eV dvTmpA))
    (om := om) (rem := rem) (by omega) (by decide) (by decide)
    (sp1_vi (by omega) (by decide)) (sp1_vi (by omega) (by decide)) hwm
    ⟨trivial, ⟨⟨trivial, hll⟩, trivial⟩⟩ ⟨trivial, trivial⟩ hae hve
    (hceq.symm ▸ hrem)
  exact ⟨wm', rem', he, hceq ▸ hr, hw', hv, hf⟩

private lemma sp1_a_aPtr {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    {planPtr basePtr a0 gVal nI rem : ℕ}
    (hwm : ∀ x, wm x < 2 ^ w)
    (hpl : wm dvPlanPtr = planPtr) (hgm : wm dvStageM = gVal) (htbl : wm dvTblPtr = basePtr)
    (hp32 : 32 ≤ planPtr) (hp8w : planPtr + 8 < 2 ^ w) (ha0 : wm (planPtr + 8) = a0)
    (hb32 : 32 ≤ basePtr) (hbni : basePtr + s1OffNI < 2 ^ w)
    (hni : wm (basePtr + s1OffNI) = nI) (hni_half : nI < 2 ^ (w - 1))
    (hlt : a0 + gVal * nI < 2 ^ w) (hrem : 66 * w + 390 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (hAssign dvS1APtr (eAdd (eLoad (eAdd (eV dvPlanPtr) (eC 8)))
          (eMul (eV dvStageM) (eLoad (eAdd (eV dvTblPtr) (eC s1OffNI)))))) wm om rem =
        some (wm', om, rem') ∧
      rem - (66 * w + 390) ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧
      wm' dvS1APtr = a0 + gVal * nI ∧
      (∀ x, 32 ≤ x → x ≠ dvS1APtr → wm' x = wm x) := by
  have h512 := sp1_512 hw
  obtain ⟨hl1, he1⟩ := sp1_ld_add_c (w := w) (R := R) (A := A) (Dc := Dc) hpl hp32 hp8w ha0
  obtain ⟨hl2, he2⟩ := sp1_ld_add_c (w := w) (R := R) (A := A) (Dc := Dc) htbl hb32 hbni hni
  have hev := evalHExpr_add he1
    (evalHExpr_mul (sp1_ev_var hgm) he2 (by omega) hni_half) hlt
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ := hDoAssign (R := R) (A := A) (u := u) (Dc := Dc)
    (dst := dvS1APtr)
    (e := eAdd (eLoad (eAdd (eV dvPlanPtr) (eC 8)))
      (eMul (eV dvStageM) (eLoad (eAdd (eV dvTblPtr) (eC s1OffNI)))))
    (om := om) (rem := rem) (by omega) (by decide)
    (sp1_vi (by omega) (by decide)) hwm ⟨hl1, ⟨trivial, hl2⟩⟩ hev
    (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, hw', hv, hf⟩

private lemma sp1_a_pRow {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    {progArr basePtr gVal nV vIdx rem : ℕ}
    (hwm : ∀ x, wm x < 2 ^ w)
    (hpa : wm dvSubstProgArr = progArr) (hgm : wm dvStageM = gVal)
    (htbl : wm dvTblPtr = basePtr) (hk : wm dvRoundK = vIdx)
    (hb32 : 32 ≤ basePtr) (hbnv : basePtr + s1OffNV < 2 ^ w)
    (hnv : wm (basePtr + s1OffNV) = nV) (hnv_half : nV < 2 ^ (w - 1))
    (hgnv_half : gVal * nV + vIdx < 2 ^ (w - 1))
    (hlt : progArr + 4 * (gVal * nV + vIdx) < 2 ^ w) (hrem : 132 * w + 456 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (hAssign dvP0 (eAdd (eV dvSubstProgArr)
          (eMul (eC 4) (eAdd (eMul (eV dvStageM)
            (eLoad (eAdd (eV dvTblPtr) (eC s1OffNV)))) (eV dvRoundK))))) wm om rem =
        some (wm', om, rem') ∧
      rem - (132 * w + 456) ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧
      wm' dvP0 = progArr + 4 * (gVal * nV + vIdx) ∧
      (∀ x, 32 ≤ x → x ≠ dvP0 → wm' x = wm x) := by
  have h512 := sp1_512 hw
  obtain ⟨hl1, he1⟩ := sp1_ld_add_c (w := w) (R := R) (A := A) (Dc := Dc) htbl hb32 hbnv hnv
  have hev := evalHExpr_add (sp1_ev_var hpa)
    (evalHExpr_mul (evalHExpr_const (by omega : 4 < 2 ^ w))
      (evalHExpr_add (evalHExpr_mul (sp1_ev_var hgm) he1 (by omega) hnv_half)
        (sp1_ev_var hk) (by omega)) (by omega) hgnv_half) hlt
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ := hDoAssign (R := R) (A := A) (u := u) (Dc := Dc)
    (dst := dvP0)
    (e := eAdd (eV dvSubstProgArr)
      (eMul (eC 4) (eAdd (eMul (eV dvStageM)
        (eLoad (eAdd (eV dvTblPtr) (eC s1OffNV)))) (eV dvRoundK))))
    (om := om) (rem := rem) (by omega) (by decide)
    (sp1_vi (by omega) (by decide)) hwm ⟨trivial, ⟨trivial, ⟨⟨trivial, hl1⟩, trivial⟩⟩⟩ hev
    (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, hw', hv, hf⟩

private lemma sp1_emitProg_zero_if {w R A u : ℕ} {Dc w0 om : ℕ → ℕ} (hw : 9 ≤ w)
    (sElse : MemStmt) {arrEnd r0 : ℕ} (hw0 : ∀ x, w0 x < 2 ^ w)
    (hdep : w0 dvS1Depth = 0) (hhp : w0 dvHeap = arrEnd) (hrem : 300 ≤ r0) :
    ∃ wF rF,
      evalMemStmt w R A u Dc
        (hIfZero (eV dvS1Depth)
          (mSeqList [hAssign dvS1NHid (eC 0), hAssign dvS1OpsPtr (eV dvHeap),
            hAssign dvS1OpsLen (eC 0)]) sElse) w0 om r0 = some (wF, om, rF) ∧
      r0 - 300 ≤ rF ∧ wF dvS1NHid = 0 ∧ wF dvS1OpsPtr = arrEnd ∧ wF dvS1OpsLen = 0 ∧
      (∀ x, 32 ≤ x → x ∉ [dvS1NHid, dvS1OpsPtr, dvS1OpsLen] → wF x = w0 x) := by
  have h512 := sp1_512 hw
  refine evalMemStmt_hIfZero_ex (R := R) (A := A) (u := u) (Dc := Dc)
    (e := eV dvS1Depth) (om := om) (rem := r0) (val := 0)
    (by omega) (by decide) (sp1_dv300 h512) hw0 trivial (sp1_ev_var hdep)
    (by dsimp only [hExprCost]; omega)
    (fun _ w1 r1 hge1 hw1 hr1 => ?_) (fun hne => absurd rfl hne)
  dsimp only [hExprCost] at hr1
  obtain ⟨w2, r2, e2, hr2, hw2, hv2, fr2⟩ :=
    sp1_a_const (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvS1NHid 0 r1 hw1
      (by omega) (by omega)
  have h2_hp : w2 dvHeap = arrEnd :=
    (fr2 dvHeap (by decide) (by decide)).trans ((hge1 dvHeap (by decide)).trans hhp)
  obtain ⟨w3, r3, e3, hr3, hw3, hv3, fr3⟩ :=
    sp1_a_var (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvS1OpsPtr dvHeap r2
      (by decide) hw2 h2_hp (by omega)
  obtain ⟨w4, r4, e4, hr4, _, hv4, fr4⟩ :=
    sp1_a_const (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvS1OpsLen 0 r3 hw3
      (by omega) (by omega)
  refine ⟨w4, r4, hMemStmt_seq_eq (by omega) hw1 e2 (hMemStmt_seq_eq (by omega) hw2 e3 e4),
    by omega,
    (fr4 dvS1NHid (by decide) (by decide)).trans ((fr3 dvS1NHid (by decide) (by decide)).trans hv2),
    (fr4 dvS1OpsPtr (by decide) (by decide)).trans hv3, hv4, fun x hx hn => ?_⟩
  exact (fr4 x hx (sp1_ne_of_not_mem (by decide) hn)).trans
    ((fr3 x hx (sp1_ne_of_not_mem (by decide) hn)).trans
      ((fr2 x hx (sp1_ne_of_not_mem (by decide) hn)).trans (hge1 x hx)))

/-! ##### `hS1EmitProg` (including `a = 0`) and `SubstPlanMem` framing -/

lemma evalMemStmt_hS1EmitProg_any {N : WireNetworkSpec} {H' : ℝ}
    (S_rn : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S_rn)
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {libOff basePtr aPtr sPtr locPtr maxA maxWc : ℕ}
    (hBase200 : 200 ≤ basePtr) (ha200 : 200 ≤ aPtr) (hs200 : 200 ≤ sPtr)
    (hLoc200 : basePtr + (s1StaticWords S_rn E libOff basePtr).length ≤ locPtr)
    (haDisj : aPtr + Fintype.card N.I ≤ locPtr ∨
      locPtr + s1FrameSize N E.P ≤ aPtr)
    (hsDisj : sPtr + Fintype.card N.E ≤ locPtr ∨
      locPtr + s1FrameSize N E.P ≤ sPtr)
    (haW : aPtr + Fintype.card N.I < 2 ^ w) (hsW : sPtr + Fintype.card N.E < 2 ^ w)
    (hLocW : locPtr + s1FrameSize N E.P < 2 ^ w)
    (hEO : S1EmitOK S_rn E libOff w maxA maxWc)
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hS1 : S1MemOK S_rn E libOff basePtr wm) (hTbl : wm dvTblPtr = basePtr)
    (hHp : wm dvHeap = locPtr) (hAP : wm dvS1APtr = aPtr) (hSP : wm dvS1SPtr = sPtr)
    (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA)
    (ha : ∀ i : Fin (Fintype.card N.I), wm (aPtr + i.val) = a ((iIdx N).symm i))
    (valS : ℕ) (valSep : N.E → ℕ)
    (hs : ∀ e : Fin (Fintype.card N.E), wm (sPtr + e.val) = valSep ((eIdx N).symm e))
    (hAdm : valS ≤ detDepth E.T a * E.P.W.sm ∧ ∀ e, valSep e ≤ detDepth E.T a * E.P.W.Sm)
    (hwc : S1Inst.cntWidth E.P (detDepth E.T a) ≤ maxWc)
    (v : Fin (Fintype.card N.V)) (hVt : wm dvS1Vert = v.val)
    (hVS : wm dvS1ValS = valS) (hDep : wm dvS1Depth = detDepth E.T a)
    (hWc : wm dvS1Wc = S1Inst.cntWidth E.P (detDepth E.T a))
    (hGI : a ≠ 0 → ∃ gIdx : Fin (gIList N E.T.KI).length,
      (gIList N E.T.KI)[gIdx.val] = detGI E.T a ∧ wm dvS1GI = gIdx.val)
    {rem : ℕ}
    (hrem : s1EmitProgCost (Fintype.card N.I) (Fintype.card N.E)
      (E.P.W.arity (Fintype.card N.E) (Fintype.card N.I)) E.P.W.bs E.P.W.sm
      E.P.W.bS E.P.W.Sm (pickCS (pickConstsOf E.T E.P.W.ib))
      (Fintype.card N.E * E.P.W.ib) w ≤ rem) :
    let nI := Fintype.card N.I; let nE := Fintype.card N.E
    let arrEnd := locPtr + s1LocSize + 2 * nI + 2 * nE
    let hpStart := if detDepth E.T a = 0 then arrEnd else arrEnd + 7 * s1MaxOps N E.P
    let K := (E.R a).Kprog (valS, valSep) ((Fintype.equivFin N.V).symm v)
    let ops := K.ops.map fun op => match op with
      | .repeatBlock c x t args => .repeatBlock c x (t + libOff) args
      | .s1Repeat c r x t a => .s1Repeat c r x t a
    ∃ wm' rem',
      evalMemStmt w R A u Dc hS1EmitProg wm om rem = some (wm', om, rem') ∧
      rem - s1EmitProgCost nI nE (E.P.W.arity nE nI) E.P.W.bs E.P.W.sm E.P.W.bS E.P.W.Sm
        (pickCS (pickConstsOf E.T E.P.W.ib)) (nE * E.P.W.ib) w ≤ rem' ∧
      wm' dvS1NIn = K.numIn ∧ wm' dvS1NHid = K.numHid ∧
      wm' dvS1OpsPtr = arrEnd ∧ wm' dvS1OpsLen = ops.length ∧
      ops.length ≤ s1MaxOps N E.P ∧
      hpStart ≤ wm' dvHeap ∧ wm' dvHeap ≤ hpStart + s1MaxArgWords N E.P ∧
      SymOpsMem wm' arrEnd hpStart (wm' dvHeap) ops ∧
      (∀ x, 32 ≤ x → x ∉ [dvScore0, dvHeap, dvAcc1, dvAcc2, dvI, dvIBnd, dvE, dvEBnd,
          dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8, dvS1NIn, dvS1NHid,
          dvS1OpsPtr, dvS1OpsLen, dvGTagOff, dvGSrcOff, dvGSrcLen, dvGR, dvGS, dvGGOff, dvGShOff,
          dvGShStr, dvGSb, dvGSmax, dvGCs, dvGLoop, dvGLoopBnd, dvGJ, dvGJBnd, dvSrTagOff, dvSrCS,
          dvSrQ, dvSrR, dvSrW, dvSrGOff, dvSrInOff, dvSrInStr, dvSrCs, dvSrA0, dvSrA1, dvSrA2,
          dvSrA3, dvSrS0, dvSrS3, dvSrK, dvSrKBnd, dvSrNArgs, dvPayI, dvPayIBnd] →
        (x < locPtr ∨ locPtr + s1FrameSize N E.P ≤ x) →
        wm' x = wm x) := by
  have hfeq := sp1_s1Frame_eq E.P locPtr
  by_cases ha0 : a = 0
  · intro nI nE arrEnd hpStart K ops
    have hdep0 : detDepth E.T a = 0 := (detDepth_eq_zero_iff S_rn E.T a).mpr ha0
    have hKeq : K = progOfFCons (incNumIn N a (valS, valSep) ((Fintype.equivFin N.V).symm v)) 0
        (S1Inst.s1Lib E.P) [] := by
      simp [K, E.hR_Kprog, hdep0]
    have hops0 : ops = [] := by simp [ops, hKeq, progOfFCons]
    have hhp0 : hpStart = arrEnd := by simp [hpStart, hdep0]
    let c0 := s1CompOffsetsCoreCost nI nE w
    let cAll := s1EmitProgCost nI nE (E.P.W.arity nE nI) E.P.W.bs E.P.W.sm E.P.W.bS E.P.W.Sm
      (pickCS (pickConstsOf E.T E.P.W.ib)) (nE * E.P.W.ib) w
    have hcostC : c0 + 300 ≤ cAll := by dsimp only [c0, cAll, s1EmitProgCost]; omega
    change cAll ≤ rem at hrem
    have haDisjC : aPtr + nI ≤ locPtr ∨ arrEnd ≤ aPtr :=
      haDisj.imp id fun h => by dsimp only [arrEnd, nI, nE]; omega
    have hsDisjC : sPtr + nE ≤ locPtr ∨ arrEnd ≤ sPtr :=
      hsDisj.imp id fun h => by dsimp only [arrEnd, nI, nE]; omega
    have hLocWC : arrEnd < 2 ^ w := by dsimp only [arrEnd, nI, nE]; omega
    obtain ⟨w0, r0, e0, hr0, _, h0_hp, h0_nin, _, _, _, _, _, _, _, _, _, _, _, _, _, _, fr0⟩ :=
      evalMemStmt_hS1CompOffsetsCore S_rn E (R := R) (A := A) (u := u) (Dc := Dc)
        (by omega) hBase200 ha200 hs200 hLoc200 haDisjC hsDisjC haW hsW hLocWC hEO
        (om := om) (rem := rem) hwm hS1 hTbl hHp hAP hSP valS hVS v hVt a haLe ha valSep hs hAdm
        hwc (by change c0 ≤ rem; omega)
    change rem - c0 ≤ r0 at hr0
    have hw0_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om w0 om r0 e0 hwm).2
    have h0_dep : w0 dvS1Depth = 0 :=
      (fr0 dvS1Depth (by decide) (by decide) (Or.inl (by dsimp [dvS1Depth]; omega))).trans
        (hDep.trans hdep0)
    dsimp only [hS1EmitProg, mSeqList]
    obtain ⟨wF, rF, eF, hrF, hv_nh, hv_op, hv_ol, frF⟩ :=
      sp1_emitProg_zero_if (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw _
        hw0_lt h0_dep h0_hp (sp1_rem_need hrem hr0 hcostC)
    have hF_hp : wF dvHeap = arrEnd := (frF dvHeap (by decide) (by decide)).trans h0_hp
    refine ⟨wF, rF, hMemStmt_seq_eq (by omega) hwm e0 eF,
      sp1_rem_sub2 hr0 hrF hcostC,
      (frF dvS1NIn (by decide) (by decide)).trans
        (h0_nin.trans (by simp [S1Inst.nIn, hKeq, progOfFCons])),
      hv_nh.trans (by simp [hKeq, progOfFCons]), hv_op,
      by simp [hops0, hv_ol], by simp [hops0],
      by rw [hhp0, hF_hp], by rw [hhp0, hF_hp]; exact Nat.le_add_right _ _,
      by rw [hops0]; exact symOpsMem_nil _ _ _ _, fun x hx hnt hrg => ?_⟩
    have htail_sub : ∀ y ∈ [dvS1NHid, dvS1OpsPtr, dvS1OpsLen], y ∈ sp1EmitClobs :=
      sp1_all_sub (by decide)
    exact (frF x hx (sp1_not_mem_sub htail_sub hnt)).trans
      (fr0 x hx (sp1_not_mem_sub sp1Core_sub_emit hnt)
        (hrg.imp id fun h => by omega))
  · obtain ⟨gIdx, hgIdx, hgi⟩ := hGI ha0
    rw [hfeq] at haDisj hsDisj hLocW ⊢
    exact evalMemStmt_hS1EmitProg S_rn E (by omega) hBase200 ha200 hs200 hLoc200 haDisj hsDisj
      haW hsW hLocW hEO hwm hS1 hTbl hHp hAP hSP a haLe ha valS valSep hs hAdm hwc v hVt hVS
      hDep hWc gIdx hgIdx hgi hrem

lemma substPlanMem_frame {wm wm' : ℕ → ℕ} {planPtr planEnd : ℕ}
    {N : WireNetworkSpec} {H' : ℝ} {S_rn : ExactRatNormSpec N H'}
    {E : ExplicitS1Realization N H' S_rn}
    {Γ : Type} [Fintype Γ] [DecidableEq Γ] {numΓ : ℕ} {cΓ : Fin numΓ ≃ Γ}
    {a : (γ : Γ) → N.I → ℕ} {sh : FGShape} {S : CanonSlots sh}
    {P : FGState.DemandPlacement sh.dummy
      (familyLocal fun γ => (E.R (a γ)).toOuterWireRealization)}
    {supOut supOut_nd supOut_mem supIn supIn_nd supIn_mem demU demU_nd demU_mem demW demW_nd
      demW_mem sites}
    {numV numA numND : ℕ} {cV : Fin numV ≃ sh.Pos} {cA : Fin numA ≃ sh.Arc}
    {cND : Fin numND ≃ P.NonDem} {bBitsS bBitsE maxDeg maxArgs : ℕ}
    (hSP : SubstPlanMem wm planPtr planEnd S_rn E cΓ a S P supOut supOut_nd supOut_mem
      supIn supIn_nd supIn_mem demU demU_nd demU_mem demW demW_nd demW_mem sites cV cA cND
      bBitsS bBitsE maxDeg maxArgs)
    (hfr : ∀ x, 300 ≤ x → x < planEnd → wm' x = wm x) :
    SubstPlanMem wm' planPtr planEnd S_rn E cΓ a S P supOut supOut_nd supOut_mem
      supIn supIn_nd supIn_mem demU demU_nd demU_mem demW demW_nd demW_mem sites cV cA cND
      bBitsS bBitsE maxDeg maxArgs := by
  have rh := hSP.range_hdr
  have ra := hSP.range_aArr
  have rn := hSP.range_ndArcs
  have rs := hSP.range_supArcs
  have rv := hSP.range_vertHdr
  have heq : ∀ off < 12, wm' (planPtr + off) = wm (planPtr + off) :=
    fun off ho => hfr _ (by omega) (by omega)
  refine
    { hdr_numV := (heq 0 (by decide)).trans hSP.hdr_numV
      hdr_numG := (heq 1 (by decide)).trans hSP.hdr_numG
      hdr_numND := (heq 2 (by decide)).trans hSP.hdr_numND
      hdr_bS := (heq 3 (by decide)).trans hSP.hdr_bS
      hdr_bE := (heq 4 (by decide)).trans hSP.hdr_bE
      hdr_s1Sz := (heq 5 (by decide)).trans hSP.hdr_s1Sz
      hdr_maxDeg := (heq 6 (by decide)).trans hSP.hdr_maxDeg
      hdr_maxArgs := (heq 7 (by decide)).trans hSP.hdr_maxArgs
      range_hdr := rh
      range_aArr := by rw [heq 8 (by decide)]; exact ra
      range_ndArcs := by rw [heq 9 (by decide)]; exact rn
      range_supArcs := by rw [heq 10 (by decide)]; exact rs
      range_vertHdr := by rw [heq 11 (by decide)]; exact rv
      aArr_eq := fun γ i => by
        rw [heq 8 (by decide)]
        have hlt := sp1_idx_mul_lt γ.isLt i.isLt
        exact (hfr _ (by omega) (by omega)).trans (hSP.aArr_eq γ i)
      ndArcs_eq := fun k => by
        dsimp only
        rw [heq 9 (by decide)]
        have hk := k.isLt
        exact ⟨(hfr _ (by omega) (by omega)).trans (hSP.ndArcs_eq k).1,
          (hfr _ (by omega) (by omega)).trans (hSP.ndArcs_eq k).2.1,
          (hfr _ (by omega) (by omega)).trans (hSP.ndArcs_eq k).2.2⟩
      supArcs_eq := fun γ e => by
        dsimp only
        rw [heq 10 (by decide)]
        have hlt := sp1_idx_mul_lt γ.isLt e.isLt
        exact ⟨(hfr _ (by omega) (by omega)).trans (hSP.supArcs_eq γ e).1,
          (hfr _ (by omega) (by omega)).trans (hSP.supArcs_eq γ e).2⟩
      vert_ok := fun wIdx => ?_ }
  dsimp only
  rw [heq 11 (by decide)]
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, vs, vco1, vco2, vco3,
    vci1, vci2, vci3⟩ := hSP.vert_ok wIdx
  have hwIdx := wIdx.isLt
  have hrw : ∀ off < 9, wm' (wm (planPtr + 11) + 9 * wIdx.val + off) =
      wm (wm (planPtr + 11) + 9 * wIdx.val + off) :=
    fun off ho => hfr _ (by omega) (by omega)
  refine ⟨(hrw 0 (by decide)).trans v0, by rw [hrw 1 (by decide)]; exact v1,
    by rw [hrw 1 (by decide)]; exact v2,
    fun j => by
      have hj := j.isLt; rw [hrw 1 (by decide)]; exact (hfr _ (by omega) (by omega)).trans (v3 j),
    (hrw 2 (by decide)).trans v4, by rw [hrw 3 (by decide)]; exact v5,
    by rw [hrw 3 (by decide)]; exact v6,
    fun j => by
      have hj := j.isLt; rw [hrw 3 (by decide)]; exact (hfr _ (by omega) (by omega)).trans (v7 j),
    (hrw 4 (by decide)).trans v8, (hrw 5 (by decide)).trans v9,
    by rw [hrw 6 (by decide)]; exact v10, by rw [hrw 6 (by decide)]; exact v11, fun sIdx => ?_,
    by rw [hrw 7 (by decide)]; exact vco1, by rw [hrw 7 (by decide)]; exact vco2, fun j => ?_,
    by rw [hrw 8 (by decide)]; exact vci1, by rw [hrw 8 (by decide)]; exact vci2, fun j => ?_⟩
  · rw [hrw 6 (by decide)]
    obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := vs sIdx
    have hsIdx := sIdx.isLt
    have hsw : ∀ off < 7, wm' (wm (wm (planPtr + 11) + 9 * wIdx.val + 6) + 7 * sIdx.val + off) =
        wm (wm (wm (planPtr + 11) + 9 * wIdx.val + 6) + 7 * sIdx.val + off) :=
      fun off ho => hfr _ (by omega) (by omega)
    refine ⟨(hsw 0 (by decide)).trans s0, (hsw 1 (by decide)).trans s1,
      (hsw 2 (by decide)).trans s2, by rw [hsw 3 (by decide)]; exact s3,
      by rw [hsw 3 (by decide)]; exact s4, fun k => by
        rw [hsw 3 (by decide)]
        exact ⟨(hfr _ (sp1_ge300_add s3) (sp1_idx_lt k.isLt (by decide : 0 < 3) s4)).trans (s5 k).1,
          (hfr _ (sp1_ge300_add (sp1_ge300_add s3))
            (sp1_idx_lt k.isLt (by decide : 1 < 3) s4)).trans (s5 k).2.1,
          (hfr _ (sp1_ge300_add (sp1_ge300_add s3))
            (sp1_idx_lt k.isLt (by decide : 2 < 3) s4)).trans (s5 k).2.2⟩,
      (hsw 4 (by decide)).trans s6, by rw [hsw 5 (by decide)]; exact s7,
      by rw [hsw 5 (by decide)]; exact s8, fun k => by
        rw [hsw 5 (by decide)]
        exact ⟨(hfr _ (sp1_ge300_add s7) (sp1_idx_lt k.isLt (by decide : 0 < 3) s8)).trans (s9 k).1,
          (hfr _ (sp1_ge300_add (sp1_ge300_add s7))
            (sp1_idx_lt k.isLt (by decide : 1 < 3) s8)).trans (s9 k).2.1,
          (hfr _ (sp1_ge300_add (sp1_ge300_add s7))
            (sp1_idx_lt k.isLt (by decide : 2 < 3) s8)).trans (s9 k).2.2⟩,
      (hsw 6 (by decide)).trans s10⟩
  · have hj := j.isLt
    have hq := vco3 j
    dsimp only at hq ⊢
    rw [hrw 7 (by decide)]
    split_ifs at hq ⊢
    · exact ⟨(hfr _ (by omega) (by omega)).trans hq.1, (hfr _ (by omega) (by omega)).trans hq.2⟩
    · exact ⟨(hfr _ (by omega) (by omega)).trans hq.1, (hfr _ (by omega) (by omega)).trans hq.2⟩
  · have hj := j.isLt
    have hq := vci3 j
    dsimp only at hq ⊢
    rw [hrw 8 (by decide)]
    split_ifs at hq ⊢
    · exact ⟨(hfr _ (by omega) (by omega)).trans hq.1, (hfr _ (by omega) (by omega)).trans hq.2⟩
    · exact ⟨(hfr _ (by omega) (by omega)).trans hq.1, (hfr _ (by omega) (by omega)).trans hq.2⟩

/-! ##### Modular sub-steps of `hBuildSubstPass1Iter` -/

private noncomputable def sp1EBody : MemStmt :=
  mSeqList
    [ hReadChoiceBitsLE (eLoad (eAdd (eV dvPlanPtr) (eC 4))) dvTmpA,
      hStore (eAdd (eV dvSubstCurOff) (eV dvQ)) (eV dvTmpA),
      hStore (eAdd (eV dvSubstWdArr) (eAdd (eMul (eV dvStageM)
          (eLoad (eAdd (eV dvTblPtr) (eC s1OffNE)))) (eV dvQ)))
        (eAdd (eV dvValS) (eV dvTmpA)) ]

private noncomputable def sp1VBody : MemStmt :=
  mSeqList
    [ hAssign dvS1Vert (eV dvRoundK),
      hAssign dvHeap (eV dvSubstLocPtr),
      hS1EmitProg,
      hAssign dvP0 (eAdd (eV dvSubstProgArr)
        (eMul (eC 4) (eAdd (eMul (eV dvStageM)
          (eLoad (eAdd (eV dvTblPtr) (eC s1OffNV)))) (eV dvRoundK)))),
      hStore (eV dvP0) (eAdd (eV dvS1NIn) (eV dvS1NHid)),
      hStore (eAdd (eV dvP0) (eC 1)) (eV dvS1NHid),
      hStore (eAdd (eV dvP0) (eC 2)) (eV dvS1OpsPtr),
      hStore (eAdd (eV dvP0) (eC 3)) (eV dvS1OpsLen),
      hAssign dvSubstLocPtr (eAdd (eV dvSubstLocPtr) (eLoad (eAdd (eV dvPlanPtr) (eC 5)))) ]

private lemma sp1_eBody_step {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    {cpE ce bBitsE valS sPtr wdArr basePtr planPtr gVal nE eIdx0 rem : ℕ}
    (hwm : ∀ x, wm x < 2 ^ w)
    (hcp : wm dvChoicePtr = cpE) (hce : wm dvChoiceEnd = ce)
    (hq : wm dvQ = eIdx0) (hqb : wm dvQBnd = nE)
    (hcur : wm dvSubstCurOff = sPtr) (hwa : wm dvSubstWdArr = wdArr)
    (hgm : wm dvStageM = gVal) (htbl : wm dvTblPtr = basePtr)
    (hpl : wm dvPlanPtr = planPtr) (hvs : wm dvValS = valS)
    (hp4 : wm (planPtr + 4) = bBitsE) (hne : wm (basePtr + s1OffNE) = nE)
    (hcp300 : 300 ≤ cpE) (hce_w : ce + 1 < 2 ^ w) (hfit : cpE + bBitsE ≤ ce)
    (hbE_w : bBitsE ≤ w) (hbits : ∀ j : Fin bBitsE, wm (cpE + j.val) < 2)
    (hp300 : 300 ≤ planPtr) (hp4w : planPtr + 4 < 2 ^ w)
    (hb300 : 300 ≤ basePtr) (hbne_lt_wd : basePtr + s1OffNE < wdArr)
    (hwd_le_s : wdArr + (gVal * nE + eIdx0) < sPtr)
    (hs_w : sPtr + eIdx0 < 2 ^ w) (hne_half : nE < 2 ^ (w - 1))
    (hrem : readChoiceCost 114 bBitsE + 100 * w + 900 ≤ rem) :
    ∃ wc rc,
      evalMemStmt w R A u Dc sp1EBody wm om rem = some (wc, om, rc) ∧
      rem - (readChoiceCost 114 bBitsE + 100 * w + 900) ≤ rc ∧
      wc dvChoicePtr = cpE + bBitsE ∧ wc dvQ = eIdx0 ∧ wc dvQBnd = nE ∧
      wc (sPtr + eIdx0) = decodeLEBits wm cpE bBitsE ∧
      wc (wdArr + gVal * nE + eIdx0) = (valS + decodeLEBits wm cpE bBitsE) % 2 ^ w ∧
      (∀ x, 32 ≤ x → x ∉ sp1RcAClobs → x ≠ sPtr + eIdx0 →
        x ≠ wdArr + (gVal * nE + eIdx0) → wc x = wm x) := by
  have h512 := sp1_512 hw
  have hrcC : hExprCost w (eLoad (eAdd (eV dvPlanPtr) (eC 4))) = 114 := rfl
  obtain ⟨wa, ra, ea, hra, hwa_cp, hwa_v, fra⟩ :=
    evalMemStmt_hReadChoiceBitsLE (R := R) (A := A) (u := u) (Dc := Dc) hw
      (eLoad (eAdd (eV dvPlanPtr) (eC 4))) dvTmpA (by decide) (by decide) (by decide)
      (sp1_vi (by omega) (by decide)) wm om rem cpE ce bBitsE hwm hcp hce hcp300 hce_w
      (by omega) hbE_w hfit
      (sp1_ld_plan_ok (by decide) (by decide) hp300 hp4w hpl hp4) hbits
      (by rw [hrcC]; omega)
  rw [hrcC] at hra
  have hwa_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wa om ra ea hwm).2
  have hwa_val : wa dvTmpA = decodeLEBits wm cpE bBitsE := hwa_v
  obtain ⟨wb, rb, eb, hrb, hwb_lt, hwb_s, frb⟩ :=
    sp1_s_add_v_v (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw
      dvSubstCurOff dvQ dvTmpA ra (by decide) (by decide) (by decide) hwa_lt
      ((fra dvSubstCurOff (by decide) (by decide)).trans hcur)
      ((fra dvQ (by decide) (by decide)).trans hq) hwa_val hs_w (by omega)
  have hs300 : 300 ≤ sPtr + eIdx0 := by omega
  have hwd300 : 300 ≤ wdArr + (gVal * nE + eIdx0) := by omega
  have hwb_slot : ∀ s, 32 ≤ s → s < 300 → s ∉ sp1RcAClobs → wb s = wm s := fun s h1 h2 hn =>
    (frb s h1 (sp1_ne_300 hs300 h2)).trans (fra s h1 hn)
  have hwb_ne : wb (basePtr + s1OffNE) = nE :=
    (frb _ (by omega) (by omega)).trans
      ((fra _ (by omega) (sp1_not_mem_300 sp1RcA_lt300 (by omega))).trans hne)
  obtain ⟨wc, rc, ec, hrc, _, hwc_wd, frc⟩ :=
    sp1_s_wd_mod (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rb) hw hwb_lt
      ((hwb_slot dvSubstWdArr (by decide) (by decide) (by decide)).trans hwa)
      ((hwb_slot dvStageM (by decide) (by decide) (by decide)).trans hgm)
      ((hwb_slot dvTblPtr (by decide) (by decide) (by decide)).trans htbl)
      ((hwb_slot dvQ (by decide) (by decide) (by decide)).trans hq)
      ((hwb_slot dvValS (by decide) (by decide) (by decide)).trans hvs)
      ((frb dvTmpA (by decide) (sp1_ne_300 hs300)).trans hwa_val)
      (by omega) (by omega) hwb_ne hne_half (by omega) (by omega)
  refine ⟨wc, rc, hMemStmt_seq_eq (by omega) hwm ea (hMemStmt_seq_eq (by omega) hwa_lt eb ec),
    sp1_rem_sub3 hra hrb hrc (sp1_eStep_cost_le _ w),
    (frc dvChoicePtr (by decide) (sp1_ne_300 hwd300)).trans
      ((frb dvChoicePtr (by decide) (sp1_ne_300 hs300)).trans hwa_cp),
    (frc dvQ (by decide) (sp1_ne_300 hwd300)).trans
      ((hwb_slot dvQ (by decide) (by decide) (by decide)).trans hq),
    (frc dvQBnd (by decide) (sp1_ne_300 hwd300)).trans
      ((hwb_slot dvQBnd (by decide) (by decide) (by decide)).trans hqb),
    (frc _ (by omega) (by omega)).trans hwb_s,
    by rw [Nat.add_assoc]; exact hwc_wd,
    fun x hx hn h1 h2 => (frc x hx h2).trans ((frb x hx h1).trans (fra x hx hn))⟩

private def sp1EInv (w : ℕ) (w1 : ℕ → ℕ) (cp0 bBitsE valS sPtr wdArr gVal nE : ℕ)
    (n : ℕ) (wm' : ℕ → ℕ) : Prop :=
  n ≤ nE ∧ wm' dvQBnd = nE ∧ wm' dvQ = nE - n ∧ (0 < n → wm' dvQ < nE) ∧
  wm' dvChoicePtr = cp0 + (nE - n) * bBitsE ∧
  (∀ e : Fin (nE - n),
    wm' (sPtr + e.val) = decodeLEBits w1 (cp0 + e.val * bBitsE) bBitsE ∧
    wm' (wdArr + gVal * nE + e.val) =
      (valS + decodeLEBits w1 (cp0 + e.val * bBitsE) bBitsE) % 2 ^ w) ∧
  (∀ x, 32 ≤ x → x ∉ sp1ELoopClobs →
    (x < wdArr + gVal * nE ∨ wdArr + gVal * nE + nE ≤ x) →
    (x < sPtr ∨ sPtr + nE ≤ x) → wm' x = w1 x)

private lemma sp1_eInv_frame {w cp0 bBitsE valS sPtr wdArr gVal nE : ℕ} {w1 : ℕ → ℕ}
    (hwd300 : 300 ≤ wdArr) (hs300 : 300 ≤ sPtr) :
    ∀ n wm₁ wm₂, (∀ a, 32 ≤ a → wm₁ a = wm₂ a) →
      sp1EInv w w1 cp0 bBitsE valS sPtr wdArr gVal nE n wm₁ →
      sp1EInv w w1 cp0 bBitsE valS sPtr wdArr gVal nE n wm₂ := by
  intro n wm₁ wm₂ hfr ⟨hnle, hb, hq, hl, hcp, hes, hkp⟩
  refine ⟨hnle, (hfr _ (by decide)).symm.trans hb, (hfr _ (by decide)).symm.trans hq,
    fun hn => (hfr dvQ (by decide)).symm ▸ hl hn, (hfr _ (by decide)).symm.trans hcp,
    fun e => ?_, fun x hx hn r1 r2 => (hfr x hx).symm.trans (hkp x hx hn r1 r2)⟩
  rw [← hfr (sPtr + e.val) (by omega), ← hfr (wdArr + gVal * nE + e.val) (by omega)]
  exact hes e

private lemma sp1_eInv_init {w cp0 bBitsE valS sPtr wdArr gVal nE : ℕ} {w1 : ℕ → ℕ}
    (hcp1 : w1 dvChoicePtr = cp0) :
    ∀ wm2, (∀ a, 32 ≤ a → wm2 a = Function.update (Function.update w1 dvQ 0) dvQBnd nE a) →
      sp1EInv w w1 cp0 bBitsE valS sPtr wdArr gVal nE (nE - 0) wm2 := by
  intro wm2 hinit
  have hq : wm2 dvQ = 0 := by
    rw [hinit dvQ (by decide), Function.update_of_ne (by decide), Function.update_self]
  have hb : wm2 dvQBnd = nE := by
    rw [hinit dvQBnd (by decide), Function.update_self]
  have hcp : wm2 dvChoicePtr = cp0 := by
    rw [hinit dvChoicePtr (by decide), Function.update_of_ne (by decide),
      Function.update_of_ne (by decide), hcp1]
  refine ⟨Nat.sub_le _ _, hb, by simpa using hq, fun hn => by omega, by simpa using hcp,
    fun e => absurd e.isLt (by omega), fun x hx hn _ _ => ?_⟩
  rw [hinit x hx, Function.update_of_ne (sp1_ne_of_not_mem (by decide) hn),
    Function.update_of_ne (sp1_ne_of_not_mem (by decide) hn)]

private lemma sp1_eInv_step {w R A u : ℕ} {Dc w1 : ℕ → ℕ} (hw : 9 ≤ w)
    {cp0 ce bBitsE valS sPtr wdArr basePtr planPtr gVal nE kLim : ℕ}
    (hkLim : kLim ≤ nE)
    (hce1 : w1 dvChoiceEnd = ce) (hcur1 : w1 dvSubstCurOff = sPtr)
    (hwa1 : w1 dvSubstWdArr = wdArr) (hgm1 : w1 dvStageM = gVal)
    (htbl1 : w1 dvTblPtr = basePtr) (hpl1 : w1 dvPlanPtr = planPtr) (hvs1 : w1 dvValS = valS)
    (hp4 : w1 (planPtr + 4) = bBitsE) (hne : w1 (basePtr + s1OffNE) = nE)
    (hcp300 : 300 ≤ cp0) (hce_w : ce + 1 < 2 ^ w) (hce_wd : ce ≤ wdArr)
    (hbE_w : bBitsE ≤ w) (hp300 : 300 ≤ planPtr) (hp4_wd : planPtr + 4 < wdArr)
    (hb300 : 300 ≤ basePtr) (hbne_wd : basePtr + s1OffNE < wdArr)
    (hwd_s : wdArr + gVal * nE + nE ≤ sPtr) (hs_w : sPtr + nE < 2 ^ w)
    (hne_half : nE < 2 ^ (w - 1))
    (hGoodE : ∀ e : Fin kLim, cp0 + (e.val + 1) * bBitsE ≤ ce ∧
      ∀ j : Fin bBitsE, w1 (cp0 + e.val * bBitsE + j.val) < 2)
    (n : ℕ) (wm' om' : ℕ → ℕ) (rem' : ℕ)
    (hn_gt : nE - kLim < n)
    (hI : sp1EInv w w1 cp0 bBitsE valS sPtr wdArr gVal nE n wm')
    (hwm' : ∀ a, wm' a < 2 ^ w)
    (hrem' : readChoiceCost 114 bBitsE + 100 * w + 900 ≤ rem') :
    ∃ wc rc,
      evalMemStmt w R A u Dc sp1EBody wm' om' rem' = some (wc, om', rc) ∧
      rem' - (readChoiceCost 114 bBitsE + 100 * w + 900) ≤ rc ∧
      wc dvQ = wm' dvQ ∧ wc dvQBnd = wm' dvQBnd ∧
      sp1EInv w w1 cp0 bBitsE valS sPtr wdArr gVal nE (n - 1)
        (Function.update wc dvQ (wm' dvQ + 1)) := by
  rcases hI with ⟨hnle, hb, hq, _, hcp, hes, hkp⟩
  let e0 := nE - n
  have he0K : e0 < kLim := by dsimp only [e0]; omega
  have he0 : e0 < nE := lt_of_lt_of_le he0K hkLim
  have hGE := hGoodE ⟨e0, he0K⟩
  have hfit : cp0 + e0 * bBitsE + bBitsE ≤ ce := by
    have h1 : cp0 + (e0 + 1) * bBitsE ≤ ce := hGE.1
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hwd300 : 300 ≤ wdArr := by omega
  have hs300 : 300 ≤ sPtr := by omega
  have hslot : ∀ s, 32 ≤ s → s < 300 → s ∉ sp1ELoopClobs → wm' s = w1 s := fun s h1 h2 hn =>
    hkp s h1 hn (Or.inl (by omega)) (Or.inl (by omega))
  have hmem : ∀ x, 300 ≤ x → x < wdArr → wm' x = w1 x := fun x h1 h2 =>
    hkp x (by omega) (sp1_not_mem_300 sp1ELoop_lt300 h1) (Or.inl (by omega)) (Or.inl (by omega))
  have hbits : ∀ j : Fin bBitsE, wm' (cp0 + e0 * bBitsE + j.val) < 2 := fun j => by
    have hj := j.isLt; rw [hmem _ (by omega) (by omega)]; exact hGE.2 j
  have hdec_eq : decodeLEBits wm' (cp0 + e0 * bBitsE) bBitsE =
      decodeLEBits w1 (cp0 + e0 * bBitsE) bBitsE :=
    Finset.sum_congr rfl fun j _ => by
      have hj := j.isLt; rw [hmem _ (by omega) (by omega)]
  obtain ⟨wc, rc, ec, hrc, hwc_cp, hwc_q, hwc_qb, hwc_s, hwc_wd, frc⟩ :=
    sp1_eBody_step (R := R) (A := A) (u := u) (Dc := Dc) (om := om') hw hwm'
      hcp ((hslot _ (by decide) (by decide) (by decide)).trans hce1) hq hb
      ((hslot _ (by decide) (by decide) (by decide)).trans hcur1)
      ((hslot _ (by decide) (by decide) (by decide)).trans hwa1)
      ((hslot _ (by decide) (by decide) (by decide)).trans hgm1)
      ((hslot _ (by decide) (by decide) (by decide)).trans htbl1)
      ((hslot _ (by decide) (by decide) (by decide)).trans hpl1)
      ((hslot _ (by decide) (by decide) (by decide)).trans hvs1)
      ((hmem _ (by omega) hp4_wd).trans hp4) ((hmem _ (by omega) hbne_wd).trans hne)
      (by omega) hce_w hfit hbE_w hbits hp300 (by omega) hb300 hbne_wd (by omega) (by omega)
      hne_half hrem'
  rw [hdec_eq] at hwc_s hwc_wd
  have hsub : nE - (n - 1) = e0 + 1 := by dsimp only [e0]; omega
  refine ⟨wc, rc, ec, hrc, hwc_q.trans hq.symm, hwc_qb.trans hb.symm,
    by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Function.update_of_ne (by decide), hwc_qb]
  · rw [Function.update_self, hq, hsub]
  · intro _; rw [Function.update_self, hq]; dsimp only [e0] at *; omega
  · rw [Function.update_of_ne (by decide), hwc_cp, hsub, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  · intro e
    rw [Function.update_of_ne (sp1_300_ne (by omega)),
      Function.update_of_ne (sp1_300_ne (by omega))]
    by_cases heq : e.val = e0
    · rw [heq]; exact ⟨hwc_s, hwc_wd⟩
    · have hprev : e.val < nE - n := by have := e.isLt; dsimp only [e0] at *; omega
      rw [frc (sPtr + e.val) (by omega) (sp1_not_mem_300 sp1RcA_lt300 (by omega))
          (by omega) (by omega),
        frc (wdArr + gVal * nE + e.val) (by omega) (sp1_not_mem_300 sp1RcA_lt300 (by omega))
          (by omega) (by omega)]
      exact hes ⟨e.val, hprev⟩
  · intro x hx hn r1 r2
    rw [Function.update_of_ne (sp1_ne_of_not_mem (by decide) hn)]
    have h1 : x ≠ sPtr + e0 := by rcases r2 with h | h <;> omega
    have h2 : x ≠ wdArr + (gVal * nE + e0) := by rcases r1 with h | h <;> omega
    exact (frc x hx (sp1_not_mem_sub sp1RcA_sub_eLoop hn) h1 h2).trans (hkp x hx hn r1 r2)

private lemma sp1_eLoop_run {w R A u : ℕ} {Dc w1 om : ℕ → ℕ} (hw : 9 ≤ w)
    {cp0 ce bBitsE valS sPtr wdArr basePtr planPtr gVal nE r1 : ℕ}
    (hw1 : ∀ x, w1 x < 2 ^ w) (hcp1 : w1 dvChoicePtr = cp0)
    (hce1 : w1 dvChoiceEnd = ce) (hcur1 : w1 dvSubstCurOff = sPtr)
    (hwa1 : w1 dvSubstWdArr = wdArr) (hgm1 : w1 dvStageM = gVal)
    (htbl1 : w1 dvTblPtr = basePtr) (hpl1 : w1 dvPlanPtr = planPtr) (hvs1 : w1 dvValS = valS)
    (hp4 : w1 (planPtr + 4) = bBitsE) (hne : w1 (basePtr + s1OffNE) = nE)
    (hcp300 : 300 ≤ cp0) (hce_w : ce + 1 < 2 ^ w) (hce_wd : ce ≤ wdArr)
    (hbE_w : bBitsE ≤ w) (hp300 : 300 ≤ planPtr) (hp4_wd : planPtr + 4 < wdArr)
    (hb300 : 300 ≤ basePtr) (hbne_wd : basePtr + s1OffNE < wdArr)
    (hwd_s : wdArr + gVal * nE + nE ≤ sPtr) (hs_w : sPtr + nE < 2 ^ w)
    (hne_half : nE < 2 ^ (w - 1))
    (hGoodE : ∀ e : Fin nE, cp0 + (e.val + 1) * bBitsE ≤ ce ∧
      ∀ j : Fin bBitsE, w1 (cp0 + e.val * bBitsE + j.val) < 2)
    (hrem : 350 + nE * ((readChoiceCost 114 bBitsE + 100 * w + 900) + 174) ≤ r1) :
    ∃ w2 r2,
      evalMemStmt w R A u Dc
        (hForRange dvQ dvQBnd (eC 0) (eLoad (eAdd (eV dvTblPtr) (eC s1OffNE))) sp1EBody)
        w1 om r1 = some (w2, om, r2) ∧
      r1 - (350 + nE * ((readChoiceCost 114 bBitsE + 100 * w + 900) + 174)) ≤ r2 ∧
      (∀ x, w2 x < 2 ^ w) ∧
      w2 dvChoicePtr = cp0 + nE * bBitsE ∧
      (∀ e : Fin nE,
        w2 (sPtr + e.val) = decodeLEBits w1 (cp0 + e.val * bBitsE) bBitsE ∧
        w2 (wdArr + gVal * nE + e.val) =
          (valS + decodeLEBits w1 (cp0 + e.val * bBitsE) bBitsE) % 2 ^ w) ∧
      (∀ x, 32 ≤ x → x ∉ sp1ELoopClobs →
        (x < wdArr + gVal * nE ∨ wdArr + gVal * nE + nE ≤ x) →
        (x < sPtr ∨ sPtr + nE ≤ x) → w2 x = w1 x) := by
  have h512 := sp1_512 hw
  have hHalf := sp1_half_eq hw
  let eStepC := readChoiceCost 114 bBitsE + 100 * w + 900
  have hhi : ∀ wm1, (∀ a, 32 ≤ a → a ≠ dvQ → wm1 a = w1 a) →
      (eLoad (eAdd (eV dvTblPtr) (eC s1OffNE))).LoadsGe 32 w R A Dc wm1 ∧
        evalHExpr w R A Dc wm1 (eLoad (eAdd (eV dvTblPtr) (eC s1OffNE))) = some nE :=
    fun wm1 hfr => sp1_ld_add_c ((hfr dvTblPtr (by decide) (by decide)).trans htbl1)
      (by omega) (by omega) ((hfr _ (by omega) (sp1_300_ne (by omega))).trans hne)
  obtain ⟨w2, r2, e2, hr2, hI2⟩ :=
    evalMemStmt_hForRange_run_om (R := R) (A := A) (u := u) (Dc := Dc) (by omega)
      dvQ dvQBnd (sp1_dv300 h512) (sp1_dv300 h512) (by decide)
      (eC 0) (eLoad (eAdd (eV dvTblPtr) (eC s1OffNE))) sp1EBody eStepC
      (by decide) (by decide) trivial (sp1_vi (by omega) (by decide))
      w1 om r1 0 nE hw1 trivial (evalHExpr_const (by omega)) hhi (Nat.zero_le _) (by omega)
      (sp1EInv w w1 cp0 bBitsE valS sPtr wdArr gVal nE)
      (sp1_eInv_frame (by omega) (by omega)) (sp1_eInv_init hcp1)
      (fun _ _ hI => ⟨hI.2.1, hI.2.2.1, hI.2.2.2.1⟩)
      (fun n wm' om' rem' hn hI hwm' hrem' =>
        sp1_eInv_step hw le_rfl hce1 hcur1 hwa1 hgm1 htbl1 hpl1 hvs1 hp4 hne hcp300 hce_w hce_wd
          hbE_w hp300 hp4_wd hb300 hbne_wd hwd_s hs_w hne_half hGoodE n wm' om' rem'
          (by omega) hI hwm' hrem')
      (by dsimp only [hExprCost, eStepC]; rw [Nat.sub_zero]; omega)
  have hw2 := (evalMemStmt_props w R A u Dc (by omega) r1 _ w1 om w2 om r2 e2 hw1).2
  rcases hI2 with ⟨_, _, _, _, hcp2, hes2, hkp2⟩
  dsimp only [hExprCost] at hr2
  rw [Nat.sub_zero] at hr2 hcp2
  exact ⟨w2, r2, e2, by dsimp only [eStepC] at hr2; omega, hw2, hcp2,
    fun e => hes2 ⟨e.val, by rw [Nat.sub_zero]; exact e.isLt⟩, hkp2⟩

private lemma sp1_iter_setup3 {w R A u : ℕ} {Dc w2 om : ℕ → ℕ} (hw : 9 ≤ w)
    {valS sPtr planPtr basePtr a0 gVal nI r2 : ℕ}
    (hw2 : ∀ x, w2 x < 2 ^ w)
    (hvs : w2 dvValS = valS) (hcur : w2 dvSubstCurOff = sPtr)
    (hpl : w2 dvPlanPtr = planPtr) (hgm : w2 dvStageM = gVal) (htbl : w2 dvTblPtr = basePtr)
    (hp300 : 300 ≤ planPtr) (hp8w : planPtr + 8 < 2 ^ w) (ha0 : w2 (planPtr + 8) = a0)
    (hb300 : 300 ≤ basePtr) (hbni : basePtr + s1OffNI < 2 ^ w)
    (hni : w2 (basePtr + s1OffNI) = nI) (hni_half : nI < 2 ^ (w - 1))
    (ha_lt : a0 + gVal * nI < 2 ^ w) (hrem : 600 + 100 * w ≤ r2) :
    let s3 := hAssign dvS1ValS (eV dvValS)
    let s4 := hAssign dvS1SPtr (eV dvSubstCurOff)
    let s5 := hAssign dvS1APtr (eAdd (eLoad (eAdd (eV dvPlanPtr) (eC 8)))
      (eMul (eV dvStageM) (eLoad (eAdd (eV dvTblPtr) (eC s1OffNI)))))
    ∃ w5 r5,
      evalMemStmt w R A u Dc (.seq s3 (.seq s4 s5)) w2 om r2 = some (w5, om, r5) ∧
      (∀ t wF rF, evalMemStmt w R A u Dc t w5 om r5 = some (wF, om, rF) →
        evalMemStmt w R A u Dc (.seq s3 (.seq s4 (.seq s5 t))) w2 om r2 = some (wF, om, rF)) ∧
      r2 - (600 + 100 * w) ≤ r5 ∧ (∀ x, w5 x < 2 ^ w) ∧
      w5 dvS1ValS = valS ∧ w5 dvS1SPtr = sPtr ∧ w5 dvS1APtr = a0 + gVal * nI ∧
      (∀ x, 32 ≤ x → x ∉ sp1Setup3Clobs → w5 x = w2 x) := by
  intro s3 s4 s5
  obtain ⟨w3, r3, e3, hr3, hw3, hv3, fr3⟩ :=
    sp1_a_var (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvS1ValS dvValS r2
      (by decide) hw2 hvs (by omega)
  obtain ⟨w4, r4, e4, hr4, hw4, hv4, fr4⟩ :=
    sp1_a_var (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvS1SPtr dvSubstCurOff r3
      (by decide) hw3 ((fr3 _ (by decide) (by decide)).trans hcur) (by omega)
  obtain ⟨w5, r5, e5, hr5, hw5, hv5, fr5⟩ :=
    sp1_a_aPtr (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r4) hw hw4
      ((fr4 _ (by decide) (by decide)).trans ((fr3 _ (by decide) (by decide)).trans hpl))
      ((fr4 _ (by decide) (by decide)).trans ((fr3 _ (by decide) (by decide)).trans hgm))
      ((fr4 _ (by decide) (by decide)).trans ((fr3 _ (by decide) (by decide)).trans htbl))
      (by omega) hp8w
      ((fr4 _ (by omega) (sp1_300_ne (by omega))).trans
        ((fr3 _ (by omega) (sp1_300_ne (by omega))).trans ha0))
      (by omega) hbni
      ((fr4 _ (by omega) (sp1_300_ne (by omega))).trans
        ((fr3 _ (by omega) (sp1_300_ne (by omega))).trans hni))
      hni_half ha_lt (by omega)
  refine ⟨w5, r5,
    hMemStmt_seq_eq (by omega) hw2 e3 (hMemStmt_seq_eq (by omega) hw3 e4 e5),
    fun _ _ _ ht => hMemStmt_seq_eq (by omega) hw2 e3
      (hMemStmt_seq_eq (by omega) hw3 e4 (hMemStmt_seq_eq (by omega) hw4 e5 ht)),
    by omega, hw5,
    (fr5 _ (by decide) (by decide)).trans ((fr4 _ (by decide) (by decide)).trans hv3),
    (fr5 _ (by decide) (by decide)).trans hv4, hv5,
    fun x hx hn => (fr5 x hx (sp1_ne_of_not_mem (by decide) hn)).trans
      ((fr4 x hx (sp1_ne_of_not_mem (by decide) hn)).trans
        (fr3 x hx (sp1_ne_of_not_mem (by decide) hn)))⟩

private lemma sp1_iter_s1meta {N : WireNetworkSpec} {H' : ℝ}
    (S_rn : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S_rn)
    {w R A u : ℕ} {Dc w5 om : ℕ → ℕ} (hw : 9 ≤ w)
    {libOff basePtr aPtr sPtr maxA valS r5 : ℕ}
    (hBase300 : 300 ≤ basePtr) (ha300 : 300 ≤ aPtr) (hs300 : 300 ≤ sPtr)
    (hBaseW : basePtr + (s1StaticWords S_rn E libOff basePtr).length < 2 ^ w)
    (haW : aPtr + Fintype.card N.I < 2 ^ w) (hsW : sPtr + Fintype.card N.E < 2 ^ w)
    (hA : S1ArithOK S_rn E w maxA) (hw5 : ∀ x, w5 x < 2 ^ w)
    (hS1 : S1MemOK S_rn E libOff basePtr w5)
    (hTbl : w5 dvTblPtr = basePtr) (hAP : w5 dvS1APtr = aPtr) (hSP : w5 dvS1SPtr = sPtr)
    (hVS : w5 dvS1ValS = valS) (hW : w5 dvW = w)
    (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA)
    (ha : ∀ i : Fin (Fintype.card N.I), w5 (aPtr + i.val) = a ((iIdx N).symm i))
    (valSep : N.E → ℕ)
    (hs : ∀ e : Fin (Fintype.card N.E), w5 (sPtr + e.val) = valSep ((eIdx N).symm e))
    (hAdm : valS ≤ detDepth E.T a * E.P.W.sm ∧ (∀ e, valSep e ≤ detDepth E.T a * E.P.W.Sm) ∧
      S_rn.natEnergyOK E.C0_nat a (valS, valSep) = true)
    (hrem : s1CheckCost (Fintype.card N.I) (Fintype.card N.E) w +
      s1FindGICost (Fintype.card N.I) (gIList N E.T.KI).length w + s1CntWidthCost w ≤ r5) :
    ∃ w8 r8,
      (∀ t wF rF, evalMemStmt w R A u Dc t w8 om r8 = some (wF, om, rF) →
        evalMemStmt w R A u Dc
          (.seq hS1CheckBoxAdmitted (.seq hS1FindDetGI (.seq hS1ComputeCntWidth t)))
          w5 om r5 = some (wF, om, rF)) ∧
      r5 - (s1CheckCost (Fintype.card N.I) (Fintype.card N.E) w +
        s1FindGICost (Fintype.card N.I) (gIList N E.T.KI).length w + s1CntWidthCost w) ≤ r8 ∧
      (∀ x, w8 x < 2 ^ w) ∧
      w8 dvS1Depth = detDepth E.T a ∧
      w8 dvS1Wc = S1Inst.cntWidth E.P (detDepth E.T a) ∧
      (a ≠ 0 → ∃ gIdx : Fin (gIList N E.T.KI).length,
        (gIList N E.T.KI)[gIdx.val] = detGI E.T a ∧ w8 dvS1GI = gIdx.val) ∧
      (∀ x, 32 ≤ x → x ∉ sp1MetaClobs → w8 x = w5 x) := by
  have h512 := sp1_512 hw
  obtain ⟨w6, r6, e6, hr6, hv6_dep, fr6⟩ :=
    evalMemStmt_hS1CheckBoxAdmitted S_rn E (R := R) (A := A) (u := u) (Dc := Dc)
      (by omega) (by omega) (by omega) (by omega) (by omega) hBaseW haW hsW hA
      (om := om) (rem := r5) hw5 hS1 hTbl hAP hSP valS hVS hW a haLe ha valSep hs hAdm (by omega)
  have hw6 := (evalMemStmt_props w R A u Dc (by omega) r5 _ w5 om w6 om r6 e6 hw5).2
  have h6_300 : ∀ x, 300 ≤ x → w6 x = w5 x := fun x hx =>
    fr6 x (by omega) (sp1_not_mem_sub sp1Chk_sub_meta (sp1_not_mem_300 sp1Meta_lt300 hx))
  have h6_s1 := s1MemOK_of_frame hS1 fun x hx1 _ => h6_300 x (by omega)
  have h6_tbl : w6 dvTblPtr = basePtr := (fr6 _ (by decide) (by decide)).trans hTbl
  obtain ⟨w7, r7, e7, hr7, _, hv7_nz, fr7⟩ :=
    evalMemStmt_hS1FindDetGI S_rn E (R := R) (A := A) (u := u) (Dc := Dc)
      (by omega) (by omega) (by omega) (by omega) hBaseW haW hA (om := om) (rem := r6)
      hw6 h6_s1 h6_tbl ((fr6 _ (by decide) (by decide)).trans hAP) a haLe
      (fun i => (h6_300 _ (by omega)).trans (ha i)) hv6_dep (by omega)
  have hw7 := (evalMemStmt_props w R A u Dc (by omega) r6 _ w6 om w7 om r7 e7 hw6).2
  have h7_300 : ∀ x, 300 ≤ x → w7 x = w6 x := fun x hx =>
    fr7 x (by omega) (sp1_not_mem_sub sp1GI_sub_meta (sp1_not_mem_300 sp1Meta_lt300 hx))
  have h7_s1 := s1MemOK_of_frame h6_s1 fun x hx1 _ => h7_300 x (by omega)
  have h7_dep : w7 dvS1Depth = detDepth E.T a := (fr7 _ (by decide) (by decide)).trans hv6_dep
  obtain ⟨w8, r8, e8, hr8, hv8_wc, fr8⟩ :=
    evalMemStmt_hS1ComputeCntWidth S_rn E (R := R) (A := A) (u := u) (Dc := Dc)
      (by omega) (by omega) (by omega) hBaseW hA (om := om) (rem := r7) hw7 h7_s1
      ((fr7 _ (by decide) (by decide)).trans h6_tbl)
      ((fr7 _ (by decide) (by decide)).trans ((fr6 _ (by decide) (by decide)).trans hW))
      a haLe h7_dep (by omega)
  have hw8 := (evalMemStmt_props w R A u Dc (by omega) r7 _ w7 om w8 om r8 e8 hw7).2
  refine ⟨w8, r8,
    fun _ _ _ ht => hMemStmt_seq_eq (by omega) hw5 e6
      (hMemStmt_seq_eq (by omega) hw6 e7 (hMemStmt_seq_eq (by omega) hw7 e8 ht)),
    sp1_rem_sub3 hr6 hr7 hr8 le_rfl, hw8,
    (fr8 _ (by decide) (by decide)).trans h7_dep, hv8_wc,
    fun hnz => by
      obtain ⟨j, hj1, hj2⟩ := hv7_nz hnz
      exact ⟨j, hj2, (fr8 _ (by decide) (by decide)).trans hj1⟩,
    fun x hx hn => (fr8 x hx (sp1_not_mem_sub sp1Wc_sub_meta hn)).trans
      ((fr7 x hx (sp1_not_mem_sub sp1GI_sub_meta hn)).trans
        (fr6 x hx (sp1_not_mem_sub sp1Chk_sub_meta hn)))⟩

private lemma sp1_vBody_tail {w R A u : ℕ} {Dc wc om : ℕ → ℕ} (hw : 9 ≤ w)
    {progArr basePtr planPtr gVal nV vIdx fBase fSz nIn nHid opsPtr opsLen rc : ℕ}
    (hwc : ∀ x, wc x < 2 ^ w)
    (hpa : wc dvSubstProgArr = progArr) (hgm : wc dvStageM = gVal)
    (htbl : wc dvTblPtr = basePtr) (hk : wc dvRoundK = vIdx)
    (hloc : wc dvSubstLocPtr = fBase) (hpl : wc dvPlanPtr = planPtr)
    (hnin : wc dvS1NIn = nIn) (hnhid : wc dvS1NHid = nHid)
    (hop : wc dvS1OpsPtr = opsPtr) (hol : wc dvS1OpsLen = opsLen)
    (hnv : wc (basePtr + s1OffNV) = nV) (hsz : wc (planPtr + 5) = fSz)
    (hb300 : 300 ≤ basePtr) (hbnv : basePtr + s1OffNV < 2 ^ w)
    (hp300 : 300 ≤ planPtr) (hp5_pr : planPtr + 5 < progArr)
    (hnv_half : nV < 2 ^ (w - 1)) (hgnv_half : gVal * nV + vIdx < 2 ^ (w - 1))
    (hpRow_w : progArr + 4 * (gVal * nV + vIdx) + 3 < 2 ^ w)
    (htot_w : nIn + nHid < 2 ^ w) (hf_w : fBase + fSz < 2 ^ w)
    (hrem : 132 * w + 1218 ≤ rc) :
    let pRow := progArr + 4 * (gVal * nV + vIdx)
    ∃ we re,
      evalMemStmt w R A u Dc (mSeqList
        [ hAssign dvP0 (eAdd (eV dvSubstProgArr)
            (eMul (eC 4) (eAdd (eMul (eV dvStageM)
              (eLoad (eAdd (eV dvTblPtr) (eC s1OffNV)))) (eV dvRoundK)))),
          hStore (eV dvP0) (eAdd (eV dvS1NIn) (eV dvS1NHid)),
          hStore (eAdd (eV dvP0) (eC 1)) (eV dvS1NHid),
          hStore (eAdd (eV dvP0) (eC 2)) (eV dvS1OpsPtr),
          hStore (eAdd (eV dvP0) (eC 3)) (eV dvS1OpsLen),
          hAssign dvSubstLocPtr (eAdd (eV dvSubstLocPtr)
            (eLoad (eAdd (eV dvPlanPtr) (eC 5)))) ]) wc om rc = some (we, om, re) ∧
      rc - (132 * w + 1218) ≤ re ∧
      we dvSubstLocPtr = fBase + fSz ∧
      we pRow = nIn + nHid ∧ we (pRow + 1) = nHid ∧
      we (pRow + 2) = opsPtr ∧ we (pRow + 3) = opsLen ∧
      (∀ x, 32 ≤ x → x ≠ dvP0 → x ≠ dvSubstLocPtr →
        (x < pRow ∨ pRow + 4 ≤ x) → we x = wc x) := by
  intro pRow
  have hpR300 : 300 ≤ pRow := by dsimp only [pRow]; omega
  obtain ⟨wd, rd, ed, hrd, hwd, hvd, frd⟩ :=
    sp1_a_pRow (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rc) hw hwc
      hpa hgm htbl hk (by omega) hbnv hnv hnv_half hgnv_half (by omega) (by omega)
  obtain ⟨ws0, rs0, es0, hrs0, hws0, hvs0, frs0⟩ :=
    sp1_s_v_add_v (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw
      dvP0 dvS1NIn dvS1NHid rd (by decide) (by decide) (by decide) hwd hvd
      ((frd _ (by decide) (by decide)).trans hnin)
      ((frd _ (by decide) (by decide)).trans hnhid) htot_w (by omega)
  have hp0_0 : ws0 dvP0 = pRow := (frs0 _ (by decide) (sp1_ne_300 hpR300)).trans hvd
  obtain ⟨ws1, rs1, es1, hrs1, hws1, hvs1, frs1⟩ :=
    sp1_s_add_c_v (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw
      dvP0 1 dvS1NHid rs0 (by decide) (by decide) hws0 hp0_0 (by omega)
      ((frs0 _ (by decide) (sp1_ne_300 hpR300)).trans
        ((frd _ (by decide) (by decide)).trans hnhid)) (by omega)
  have hp0_1 : ws1 dvP0 = pRow := (frs1 _ (by decide) (sp1_ne_300 (by omega))).trans hp0_0
  obtain ⟨ws2, rs2, es2, hrs2, hws2, hvs2, frs2⟩ :=
    sp1_s_add_c_v (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw
      dvP0 2 dvS1OpsPtr rs1 (by decide) (by decide) hws1 hp0_1 (by omega)
      ((frs1 _ (by decide) (sp1_ne_300 (by omega))).trans
        ((frs0 _ (by decide) (sp1_ne_300 hpR300)).trans
          ((frd _ (by decide) (by decide)).trans hop))) (by omega)
  have hp0_2 : ws2 dvP0 = pRow := (frs2 _ (by decide) (sp1_ne_300 (by omega))).trans hp0_1
  obtain ⟨ws3, rs3, es3, hrs3, hws3, hvs3, frs3⟩ :=
    sp1_s_add_c_v (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw
      dvP0 3 dvS1OpsLen rs2 (by decide) (by decide) hws2 hp0_2 (by omega)
      ((frs2 _ (by decide) (sp1_ne_300 (by omega))).trans
        ((frs1 _ (by decide) (sp1_ne_300 (by omega))).trans
          ((frs0 _ (by decide) (sp1_ne_300 hpR300)).trans
            ((frd _ (by decide) (by decide)).trans hol)))) (by omega)
  have hfr_s : ∀ x, 32 ≤ x → x ≠ dvP0 → (x < pRow ∨ pRow + 4 ≤ x) → ws3 x = wc x :=
    fun x hx hnp hr => by
      have h0 : x ≠ pRow := by rcases hr with h | h <;> omega
      have h1 : x ≠ pRow + 1 := by rcases hr with h | h <;> omega
      have h2 : x ≠ pRow + 2 := by rcases hr with h | h <;> omega
      have h3 : x ≠ pRow + 3 := by rcases hr with h | h <;> omega
      exact (frs3 x hx h3).trans ((frs2 x hx h2).trans
        ((frs1 x hx h1).trans ((frs0 x hx h0).trans (frd x hx hnp))))
  obtain ⟨we, re, ee, hre, _, hve, fre⟩ :=
    sp1_a_add_ld (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw
      dvSubstLocPtr dvSubstLocPtr dvPlanPtr 5 rs3 (by decide) (by decide) hws3
      ((hfr_s _ (by decide) (by decide) (Or.inl (sp1_lt_300 hpR300))).trans hloc)
      ((hfr_s _ (by decide) (by decide) (Or.inl (sp1_lt_300 hpR300))).trans hpl)
      (by omega) (by omega)
      ((hfr_s _ (by omega) (sp1_300_ne (by omega))
        (Or.inl (by dsimp only [pRow]; omega))).trans hsz)
      hf_w (by omega)
  refine ⟨we, re,
    hMemStmt_seq_eq (by omega) hwc ed (hMemStmt_seq_eq (by omega) hwd es0
      (hMemStmt_seq_eq (by omega) hws0 es1 (hMemStmt_seq_eq (by omega) hws1 es2
        (hMemStmt_seq_eq (by omega) hws2 es3 ee)))),
    sp1_rem_sub2 (sp1_rem_sub3 hrd hrs0 hrs1 le_rfl)
      (sp1_rem_sub3 hrs2 hrs3 hre le_rfl) (by omega), hve,
    (fre _ (by omega) (sp1_300_ne hpR300)).trans ((frs3 _ (by omega) (by omega)).trans
      ((frs2 _ (by omega) (by omega)).trans ((frs1 _ (by omega) (by omega)).trans hvs0))),
    (fre _ (by omega) (sp1_300_ne (by omega))).trans ((frs3 _ (by omega) (by omega)).trans
      ((frs2 _ (by omega) (by omega)).trans hvs1)),
    (fre _ (by omega) (sp1_300_ne (by omega))).trans ((frs3 _ (by omega) (by omega)).trans hvs2),
    (fre _ (by omega) (sp1_300_ne (by omega))).trans hvs3,
    fun x hx hnp hnl hr => (fre x hx hnl).trans (hfr_s x hx hnp hr)⟩

private lemma sp1_kprog_tot_lt {N : WireNetworkSpec} {H' : ℝ}
    (S_rn : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S_rn)
    {w libOff maxA maxWc : ℕ} (hw : 9 ≤ w) (hEO : S1EmitOK S_rn E libOff w maxA maxWc)
    (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA) (valS : ℕ) (valSep : N.E → ℕ)
    (hAdm : valS ≤ detDepth E.T a * E.P.W.sm ∧ ∀ e, valSep e ≤ detDepth E.T a * E.P.W.Sm)
    (hwc : S1Inst.cntWidth E.P (detDepth E.T a) ≤ maxWc) (v : N.V) :
    ((E.R a).Kprog (valS, valSep) v).numIn + ((E.R a).Kprog (valS, valSep) v).numHid < 2 ^ w := by
  let I : S1Inst E.T :=
    { P := E.P, a := a, gI := detGI E.T a, depth := detDepth E.T a,
      ι := (valS, valSep), v := v, Wc := S1Inst.cntWidth E.P (detDepth E.T a) }
  have hcap : I.total + 64 ≤ s1MaxTotalCap S_rn E maxA maxWc :=
    s1Inst_total_le_cap S_rn E a haLe valS valSep hAdm v hwc
  have htot := hEO.tot_half
  have hHalf := sp1_half_eq hw
  have hle : I.nIn ≤ I.total := I.nIn_le_total
  by_cases hd0 : detDepth E.T a = 0
  · have hK : (E.R a).Kprog (valS, valSep) v =
        progOfFCons (incNumIn N a (valS, valSep) v) 0 (S1Inst.s1Lib E.P) [] := by
      rw [E.hR_Kprog, if_pos hd0]
    rw [hK]; change I.nIn + 0 < 2 ^ w; omega
  · have hK : (E.R a).Kprog (valS, valSep) v = I.prog := by
      rw [E.hR_Kprog, if_neg hd0]
    rw [hK, I.prog_numIn, I.prog_numHid]; dsimp only [S1Inst.numHid]; omega

private def sp1VRowOK {N : WireNetworkSpec} {H' : ℝ}
    (S_rn : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S_rn)
    (libOff progArr locBase gVal : ℕ) (a : N.I → ℕ) (valS : ℕ) (valSepN : N.E → ℕ)
    (wm' : ℕ → ℕ) (v₀ : Fin (Fintype.card N.V)) : Prop :=
  let nI := Fintype.card N.I; let nE := Fintype.card N.E; let nV := Fintype.card N.V
  let fBase := locBase + (gVal * nV + v₀.val) * s1FrameSize N E.P
  let arrEnd := fBase + s1LocSize + 2 * nI + 2 * nE
  let hpStart := if detDepth E.T a = 0 then arrEnd else arrEnd + 7 * s1MaxOps N E.P
  let K := (E.R a).Kprog (valS, valSepN) ((Fintype.equivFin N.V).symm v₀)
  let ops := K.ops.map fun op => match op with
    | .repeatBlock c x t args => .repeatBlock c x (t + libOff) args
    | .s1Repeat c r x t a => .s1Repeat c r x t a
  let pRow := progArr + 4 * (gVal * nV + v₀.val)
  wm' pRow = K.numIn + K.numHid ∧ wm' (pRow + 1) = K.numHid ∧
  wm' (pRow + 2) = arrEnd ∧ wm' (pRow + 3) = ops.length ∧ ops.length ≤ s1MaxOps N E.P ∧
  ∃ hpEnd, hpStart ≤ hpEnd ∧ hpEnd ≤ fBase + s1FrameSize N E.P ∧
    SymOpsMem wm' arrEnd hpStart hpEnd ops

private lemma sp1_vRowOK_frame {N : WireNetworkSpec} {H' : ℝ}
    {S_rn : ExactRatNormSpec N H'} {E : ExplicitS1Realization N H' S_rn}
    {libOff progArr locBase gVal valS : ℕ} {a : N.I → ℕ} {valSepN : N.E → ℕ}
    {wm1 wm2 : ℕ → ℕ} {v₀ : Fin (Fintype.card N.V)}
    (h : sp1VRowOK S_rn E libOff progArr locBase gVal a valS valSepN wm1 v₀)
    (hR : ∀ d < 4, wm2 (progArr + 4 * (gVal * Fintype.card N.V + v₀.val) + d) =
      wm1 (progArr + 4 * (gVal * Fintype.card N.V + v₀.val) + d))
    (hF : ∀ x, locBase + (gVal * Fintype.card N.V + v₀.val) * s1FrameSize N E.P ≤ x →
      x < locBase + (gVal * Fintype.card N.V + v₀.val) * s1FrameSize N E.P + s1FrameSize N E.P →
      wm2 x = wm1 x) :
    sp1VRowOK S_rn E libOff progArr locBase gVal a valS valSepN wm2 v₀ := by
  rcases h with ⟨r0, r1, r2, r3, r4, hpE, hps, hpe, hsym⟩
  let fB := locBase + (gVal * Fintype.card N.V + v₀.val) * s1FrameSize N E.P
  have hfeq := sp1_s1Frame_eq E.P fB
  refine ⟨(hR 0 (by decide)).trans r0, (hR 1 (by decide)).trans r1,
    (hR 2 (by decide)).trans r2, (hR 3 (by decide)).trans r3, r4, hpE, hps, hpe,
    symOpsMem_frame hsym (fun x hx1 hx2 => hF x (by omega) (by
      change x < fB + s1FrameSize N E.P; dsimp only [fB] at hfeq ⊢; omega))
      (fun x hx1 hx2 => hF x (by
        split_ifs at hx1 <;> omega) (lt_of_lt_of_le hx2 hpe))⟩

private lemma sp1_vBody_step {N : WireNetworkSpec} {H' : ℝ}
    (S_rn : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S_rn)
    {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    {libOff basePtr planPtr aPtr sPtr progArr locBase maxA maxWc gVal numG valS rem : ℕ}
    (v : Fin (Fintype.card N.V)) (hg : gVal < numG)
    (hBase300 : 300 ≤ basePtr) (hp300 : 300 ≤ planPtr) (ha300 : 300 ≤ aPtr) (hs300 : 300 ≤ sPtr)
    (hBaseLoc : basePtr + (s1StaticWords S_rn E libOff basePtr).length ≤ locBase)
    (hp5_pr : planPtr + 5 < progArr)
    (hPrLoc : progArr + 4 * (numG * Fintype.card N.V) ≤ locBase)
    (haLoc : aPtr + Fintype.card N.I ≤ locBase) (hsLoc : sPtr + Fintype.card N.E ≤ locBase)
    (hLocW : locBase + numG * Fintype.card N.V * s1FrameSize N E.P < 2 ^ w)
    (hEO : S1EmitOK S_rn E libOff w maxA maxWc) (hwm : ∀ x, wm x < 2 ^ w)
    (hS1 : S1MemOK S_rn E libOff basePtr wm)
    (hTbl : wm dvTblPtr = basePtr) (hPl : wm dvPlanPtr = planPtr)
    (hPl5 : wm (planPtr + 5) = s1FrameSize N E.P)
    (hPA : wm dvSubstProgArr = progArr) (hGm : wm dvStageM = gVal)
    (hK : wm dvRoundK = v.val) (hKB : wm dvS0Flag = Fintype.card N.V)
    (hLoc : wm dvSubstLocPtr = locBase + (gVal * Fintype.card N.V + v.val) * s1FrameSize N E.P)
    (hAP : wm dvS1APtr = aPtr) (hSP : wm dvS1SPtr = sPtr) (hVS : wm dvS1ValS = valS)
    (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA)
    (ha : ∀ i : Fin (Fintype.card N.I), wm (aPtr + i.val) = a ((iIdx N).symm i))
    (valSepN : N.E → ℕ)
    (hs : ∀ e : Fin (Fintype.card N.E), wm (sPtr + e.val) = valSepN ((eIdx N).symm e))
    (hAdm : valS ≤ detDepth E.T a * E.P.W.sm ∧ ∀ e, valSepN e ≤ detDepth E.T a * E.P.W.Sm)
    (hwc : S1Inst.cntWidth E.P (detDepth E.T a) ≤ maxWc)
    (hDep : wm dvS1Depth = detDepth E.T a)
    (hWc : wm dvS1Wc = S1Inst.cntWidth E.P (detDepth E.T a))
    (hGI : a ≠ 0 → ∃ gIdx : Fin (gIList N E.T.KI).length,
      (gIList N E.T.KI)[gIdx.val] = detGI E.T a ∧ wm dvS1GI = gIdx.val)
    (hrem : s1EmitProgCost (Fintype.card N.I) (Fintype.card N.E)
      (E.P.W.arity (Fintype.card N.E) (Fintype.card N.I)) E.P.W.bs E.P.W.sm
      E.P.W.bS E.P.W.Sm (pickCS (pickConstsOf E.T E.P.W.ib))
      (Fintype.card N.E * E.P.W.ib) w + 200 * w + 1800 ≤ rem) :
    let nV := Fintype.card N.V
    let fBase := locBase + (gVal * nV + v.val) * s1FrameSize N E.P
    let pRow := progArr + 4 * (gVal * nV + v.val)
    ∃ we re,
      evalMemStmt w R A u Dc sp1VBody wm om rem = some (we, om, re) ∧
      rem - (s1EmitProgCost (Fintype.card N.I) (Fintype.card N.E)
        (E.P.W.arity (Fintype.card N.E) (Fintype.card N.I)) E.P.W.bs E.P.W.sm
        E.P.W.bS E.P.W.Sm (pickCS (pickConstsOf E.T E.P.W.ib))
        (Fintype.card N.E * E.P.W.ib) w + 200 * w + 1800) ≤ re ∧
      we dvRoundK = v.val ∧ we dvS0Flag = nV ∧
      we dvSubstLocPtr = fBase + s1FrameSize N E.P ∧
      sp1VRowOK S_rn E libOff progArr locBase gVal a valS valSepN we v ∧
      (∀ x, 32 ≤ x → x ∉ sp1VLoopClobs →
        (x < pRow ∨ pRow + 4 ≤ x) → (x < fBase ∨ fBase + s1FrameSize N E.P ≤ x) →
        we x = wm x) := by
  intro nV fBase pRow
  let emitC := s1EmitProgCost (Fintype.card N.I) (Fintype.card N.E)
    (E.P.W.arity (Fintype.card N.E) (Fintype.card N.I)) E.P.W.bs E.P.W.sm
    E.P.W.bS E.P.W.Sm (pickCS (pickConstsOf E.T E.P.W.ib))
    (Fintype.card N.E * E.P.W.ib) w
  change emitC + 200 * w + 1800 ≤ rem at hrem
  have hHalf := sp1_half_eq hw
  have hgv : gVal * nV + v.val < numG * nV := sp1_idx_mul_lt hg v.isLt
  have hf_le : fBase + s1FrameSize N E.P ≤ locBase + numG * nV * s1FrameSize N E.P := by
    have h1 := sp1_succ_mul_le (n := s1FrameSize N E.P) hgv
    rw [Nat.add_mul, Nat.one_mul] at h1
    dsimp only [fBase]; omega
  have hf_w : fBase + s1FrameSize N E.P < 2 ^ w := lt_of_le_of_lt hf_le hLocW
  have hf_ge : locBase ≤ fBase := Nat.le_add_right _ _
  have hf300 : 300 ≤ fBase := by omega
  have hpR_le : pRow + 4 ≤ locBase := by dsimp only [pRow, nV] at hgv ⊢; omega
  have hpR300 : 300 ≤ pRow := by dsimp only [pRow]; omega
  have hHdr := sp1_s1Hdr_le S_rn E libOff basePtr
  have hbnv_lt : basePtr + s1OffNV < locBase := by dsimp only [s1OffNV, s1HdrSize] at hHdr ⊢; omega
  have hnv_half : nV < 2 ^ (w - 1) := by have := hEO.small_lt; dsimp only [nV]; omega
  obtain ⟨wa, ra, ea, hra, hwa, hva, fra⟩ :=
    sp1_a_var (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvS1Vert dvRoundK rem
      (by decide) hwm hK (by omega)
  obtain ⟨wb, rb, eb, hrb, hwb, hvb, frb⟩ :=
    sp1_a_var (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvHeap dvSubstLocPtr ra
      (by decide) hwa ((fra _ (by decide) (by decide)).trans hLoc) (by omega)
  have hfr_ab : ∀ x, 32 ≤ x → x ≠ dvS1Vert → x ≠ dvHeap → wb x = wm x :=
    fun x hx h1 h2 => (frb x hx h2).trans (fra x hx h1)
  have hab_300 : ∀ x, 300 ≤ x → wb x = wm x :=
    fun x hx => hfr_ab x (by omega) (sp1_300_ne hx) (sp1_300_ne hx)
  obtain ⟨wc, rc, ec, hrc, hwc_nin, hwc_nhid, hwc_op, hwc_ol, hwc_olen, hwc_hlo, hwc_hhi,
      hwc_sym, frc⟩ :=
    evalMemStmt_hS1EmitProg_any S_rn E (R := R) (A := A) (u := u) (Dc := Dc) hw
      (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega))
      (by omega) (by omega) hf_w hEO (om := om) (rem := rb) hwb
      (s1MemOK_of_frame hS1 fun x hx1 _ => hab_300 x (by omega))
      ((hfr_ab _ (by decide) (by decide) (by decide)).trans hTbl) hvb
      ((hfr_ab _ (by decide) (by decide) (by decide)).trans hAP)
      ((hfr_ab _ (by decide) (by decide) (by decide)).trans hSP)
      a haLe (fun i => (hab_300 _ (by omega)).trans (ha i))
      valS valSepN (fun e => (hab_300 _ (by omega)).trans (hs e)) hAdm hwc v
      ((frb _ (by decide) (by decide)).trans hva)
      ((hfr_ab _ (by decide) (by decide) (by decide)).trans hVS)
      ((hfr_ab _ (by decide) (by decide) (by decide)).trans hDep)
      ((hfr_ab _ (by decide) (by decide) (by decide)).trans hWc)
      (fun hnz => by
        obtain ⟨g, hg1, hg2⟩ := hGI hnz
        exact ⟨g, hg1, (hfr_ab _ (by decide) (by decide) (by decide)).trans hg2⟩)
      (by change emitC ≤ rb; omega)
  change rb - emitC ≤ rc at hrc
  have hwc_lt := (evalMemStmt_props w R A u Dc (by omega) rb _ wb om wc om rc ec hwb).2
  have hc_slot : ∀ s, 32 ≤ s → s < 300 → s ∉ sp1EmitClobs → s ≠ dvS1Vert → wc s = wm s :=
    fun s h1 h2 hn hv =>
      (frc s h1 hn (Or.inl (sp1_lt_300 hf300 h2))).trans
        (hfr_ab s h1 hv (sp1_ne_of_not_mem (by decide) hn))
  have hc_lt : ∀ x, 300 ≤ x → x < fBase → wc x = wm x := fun x h1 h2 =>
    (frc x (by omega) (sp1_not_mem_300 sp1Emit_lt300 h1) (Or.inl h2)).trans (hab_300 x h1)
  have htot_w := sp1_kprog_tot_lt S_rn E hw hEO a haLe valS valSepN hAdm hwc
    ((Fintype.equivFin N.V).symm v)
  obtain ⟨we, re, ee, hre, hwe_loc, hr0, hr1, hr2, hr3, fre⟩ :=
    sp1_vBody_tail (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rc := rc) hw hwc_lt
      ((hc_slot _ (by decide) (by decide) (by decide) (by decide)).trans hPA)
      ((hc_slot _ (by decide) (by decide) (by decide) (by decide)).trans hGm)
      ((hc_slot _ (by decide) (by decide) (by decide) (by decide)).trans hTbl)
      ((hc_slot _ (by decide) (by decide) (by decide) (by decide)).trans hK)
      ((hc_slot _ (by decide) (by decide) (by decide) (by decide)).trans hLoc)
      ((hc_slot _ (by decide) (by decide) (by decide) (by decide)).trans hPl)
      hwc_nin hwc_nhid hwc_op hwc_ol
      ((hc_lt _ (by omega) (by omega)).trans hS1.hdr_nV)
      ((hc_lt _ (by omega) (by omega)).trans hPl5)
      hBase300 (by omega) hp300 hp5_pr hnv_half
      (by dsimp only [nV] at hgv; omega) (by dsimp only [pRow, nV] at hpR_le; omega)
      htot_w hf_w (by omega)
  have hfeq := sp1_s1Frame_eq E.P fBase
  have hhp_hi : wc dvHeap ≤ fBase + s1FrameSize N E.P := by
    refine hwc_hhi.trans ?_
    split_ifs <;> omega
  have hfr_f : ∀ x, fBase ≤ x → we x = wc x := fun x hx =>
    fre x (sp1_ge32 (le_trans hf300 hx)) (sp1_300_ne (le_trans hf300 hx))
      (sp1_300_ne (le_trans hf300 hx)) (Or.inr (le_trans hpR_le (le_trans hf_ge hx)))
  have hf_arr : fBase ≤ fBase + s1LocSize + 2 * Fintype.card N.I + 2 * Fintype.card N.E :=
    le_trans (Nat.le_add_right _ _)
      (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  refine ⟨we, re,
    hMemStmt_seq_eq (by omega) hwm ea (hMemStmt_seq_eq (by omega) hwa eb
      (hMemStmt_seq_eq (by omega) hwb ec ee)),
    by
      change rem - (emitC + 200 * w + 1800) ≤ re
      exact sp1_rem_sub2 (sp1_rem_sub3 hra hrb hrc le_rfl) hre (sp1_vStep_cost_le emitC w),
    (fre _ (by decide) (by decide) (by decide) (Or.inl (sp1_lt_300 hpR300))).trans
      ((hc_slot _ (by decide) (by decide) (by decide) (by decide)).trans hK),
    (fre _ (by decide) (by decide) (by decide) (Or.inl (sp1_lt_300 hpR300))).trans
      ((hc_slot _ (by decide) (by decide) (by decide) (by decide)).trans hKB),
    hwe_loc,
    ⟨hr0, hr1, hr2, hr3, hwc_olen, wc dvHeap, hwc_hlo, hhp_hi,
      symOpsMem_frame hwc_sym (fun x hx1 _ => hfr_f x (le_trans hf_arr hx1))
        (fun x hx1 _ => hfr_f x (by
          split_ifs at hx1
          · exact le_trans hf_arr hx1
          · exact le_trans (le_trans hf_arr (Nat.le_add_right _ _)) hx1))⟩,
    fun x hx hn hrp hrf =>
      (fre x hx (sp1_ne_of_not_mem (by decide) hn) (sp1_ne_of_not_mem (by decide) hn) hrp).trans
        ((frc x hx (sp1_not_mem_sub sp1Emit_sub_vLoop hn) hrf).trans
          (hfr_ab x hx (sp1_ne_of_not_mem (by decide) hn) (sp1_ne_of_not_mem (by decide) hn)))⟩

private lemma sp1_vLoop_run {N : WireNetworkSpec} {H' : ℝ}
    (S_rn : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S_rn)
    {w R A u : ℕ} {Dc w8 om : ℕ → ℕ} (hw : 9 ≤ w)
    {libOff basePtr planPtr aPtr sPtr progArr locBase maxA maxWc gVal numG valS r8 : ℕ}
    (hg : gVal < numG)
    (hBase300 : 300 ≤ basePtr) (hp300 : 300 ≤ planPtr) (ha300 : 300 ≤ aPtr)
    (hBasePr : basePtr + (s1StaticWords S_rn E libOff basePtr).length ≤ progArr)
    (hp5_pr : planPtr + 5 < progArr) (haPr : aPtr + Fintype.card N.I ≤ progArr)
    (hPrS : progArr + 4 * (numG * Fintype.card N.V) ≤ sPtr)
    (hsLoc : sPtr + Fintype.card N.E ≤ locBase)
    (hLocW : locBase + numG * Fintype.card N.V * s1FrameSize N E.P < 2 ^ w)
    (hEO : S1EmitOK S_rn E libOff w maxA maxWc) (hw8 : ∀ x, w8 x < 2 ^ w)
    (hS1 : S1MemOK S_rn E libOff basePtr w8)
    (hTbl : w8 dvTblPtr = basePtr) (hPl : w8 dvPlanPtr = planPtr)
    (hPl5 : w8 (planPtr + 5) = s1FrameSize N E.P)
    (hPA : w8 dvSubstProgArr = progArr) (hGm : w8 dvStageM = gVal)
    (hLoc : w8 dvSubstLocPtr = locBase + gVal * Fintype.card N.V * s1FrameSize N E.P)
    (hAP : w8 dvS1APtr = aPtr) (hSP : w8 dvS1SPtr = sPtr) (hVS : w8 dvS1ValS = valS)
    (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA)
    (ha : ∀ i : Fin (Fintype.card N.I), w8 (aPtr + i.val) = a ((iIdx N).symm i))
    (valSepN : N.E → ℕ)
    (hs : ∀ e : Fin (Fintype.card N.E), w8 (sPtr + e.val) = valSepN ((eIdx N).symm e))
    (hAdm : valS ≤ detDepth E.T a * E.P.W.sm ∧ ∀ e, valSepN e ≤ detDepth E.T a * E.P.W.Sm)
    (hwc : S1Inst.cntWidth E.P (detDepth E.T a) ≤ maxWc)
    (hDep : w8 dvS1Depth = detDepth E.T a)
    (hWc : w8 dvS1Wc = S1Inst.cntWidth E.P (detDepth E.T a))
    (hGI : a ≠ 0 → ∃ gIdx : Fin (gIList N E.T.KI).length,
      (gIList N E.T.KI)[gIdx.val] = detGI E.T a ∧ w8 dvS1GI = gIdx.val)
    (hrem : 350 + Fintype.card N.V *
      ((s1EmitProgCost (Fintype.card N.I) (Fintype.card N.E)
        (E.P.W.arity (Fintype.card N.E) (Fintype.card N.I)) E.P.W.bs E.P.W.sm
        E.P.W.bS E.P.W.Sm (pickCS (pickConstsOf E.T E.P.W.ib))
        (Fintype.card N.E * E.P.W.ib) w + 200 * w + 1800) + 174) ≤ r8) :
    let nV := Fintype.card N.V
    let fSz := s1FrameSize N E.P
    let vStepC := s1EmitProgCost (Fintype.card N.I) (Fintype.card N.E)
      (E.P.W.arity (Fintype.card N.E) (Fintype.card N.I)) E.P.W.bs E.P.W.sm
      E.P.W.bS E.P.W.Sm (pickCS (pickConstsOf E.T E.P.W.ib))
      (Fintype.card N.E * E.P.W.ib) w + 200 * w + 1800
    ∃ w9 r9,
      evalMemStmt w R A u Dc
        (hForRange dvRoundK dvS0Flag (eC 0) (eLoad (eAdd (eV dvTblPtr) (eC s1OffNV))) sp1VBody)
        w8 om r8 = some (w9, om, r9) ∧
      r8 - (350 + nV * (vStepC + 174)) ≤ r9 ∧ (∀ x, w9 x < 2 ^ w) ∧
      w9 dvSubstLocPtr = locBase + (gVal + 1) * nV * fSz ∧
      (∀ v₀ : Fin nV, sp1VRowOK S_rn E libOff progArr locBase gVal a valS valSepN w9 v₀) ∧
      (∀ x, 32 ≤ x → x ∉ sp1VLoopClobs →
        (x < progArr + 4 * (gVal * nV) ∨ progArr + 4 * ((gVal + 1) * nV) ≤ x) →
        (x < locBase + gVal * nV * fSz ∨ locBase + (gVal + 1) * nV * fSz ≤ x) →
        w9 x = w8 x) := by
  intro nV fSz vStepC
  change 350 + nV * (vStepC + 174) ≤ r8 at hrem
  have h512 := sp1_512 hw
  have hHalf := sp1_half_eq hw
  have hHdr := sp1_s1Hdr_le S_rn E libOff basePtr
  have hbnv_pr : basePtr + s1OffNV < progArr := by dsimp only [s1OffNV, s1HdrSize] at hHdr ⊢; omega
  have hnv_w : nV < 2 ^ w := by have := hEO.small_lt; dsimp only [nV]; omega
  have hgnv_le : (gVal + 1) * nV ≤ numG * nV := sp1_succ_mul_le hg
  have hhi : ∀ wm1, (∀ x, 32 ≤ x → x ≠ dvRoundK → wm1 x = w8 x) →
      (eLoad (eAdd (eV dvTblPtr) (eC s1OffNV))).LoadsGe 32 w R A Dc wm1 ∧
        evalHExpr w R A Dc wm1 (eLoad (eAdd (eV dvTblPtr) (eC s1OffNV))) = some nV :=
    fun wm1 hfr => sp1_ld_add_c ((hfr _ (by decide) (by decide)).trans hTbl)
      (by omega) (by omega) ((hfr _ (by omega) (sp1_300_ne (by omega))).trans hS1.hdr_nV)
  let VInv : ℕ → (ℕ → ℕ) → Prop := fun n wm' =>
    n ≤ nV ∧ wm' dvS0Flag = nV ∧ wm' dvRoundK = nV - n ∧ (0 < n → wm' dvRoundK < nV) ∧
    wm' dvSubstLocPtr = locBase + (gVal * nV + (nV - n)) * fSz ∧
    (∀ v₀ : Fin (nV - n),
      sp1VRowOK S_rn E libOff progArr locBase gVal a valS valSepN wm'
        ⟨v₀.val, lt_of_lt_of_le v₀.isLt (Nat.sub_le _ _)⟩) ∧
    (∀ x, 32 ≤ x → x ∉ sp1VLoopClobs →
      (x < progArr + 4 * (gVal * nV) ∨ progArr + 4 * ((gVal + 1) * nV) ≤ x) →
      (x < locBase + gVal * nV * fSz ∨ locBase + (gVal + 1) * nV * fSz ≤ x) →
      wm' x = w8 x)
  obtain ⟨w9, r9, e9, hr9, hI9⟩ :=
    evalMemStmt_hForRange_run_om (R := R) (A := A) (u := u) (Dc := Dc) (by omega)
      dvRoundK dvS0Flag (sp1_dv300 h512) (sp1_dv300 h512) (by decide)
      (eC 0) (eLoad (eAdd (eV dvTblPtr) (eC s1OffNV))) sp1VBody vStepC
      (by decide) (by decide) trivial (sp1_vi (by omega) (by decide))
      w8 om r8 0 nV hw8 trivial (evalHExpr_const (by omega)) hhi (Nat.zero_le _) hnv_w VInv
      (fun _ wm₁ wm₂ hfr ⟨hnle, hb, hk, hl, hloc, hvs, hkp⟩ =>
        ⟨hnle, (hfr _ (by decide)).symm.trans hb, (hfr _ (by decide)).symm.trans hk,
          fun hn => (hfr dvRoundK (by decide)).symm ▸ hl hn, (hfr _ (by decide)).symm.trans hloc,
          fun v₀ => sp1_vRowOK_frame (hvs v₀)
            (fun _ _ => (hfr _ (by omega)).symm) (fun x hx1 _ => (hfr x (by omega)).symm),
          fun x hx hn r1 r2 => (hfr x hx).symm.trans (hkp x hx hn r1 r2)⟩)
      (fun wm2 hinit => by
        have hk : wm2 dvRoundK = 0 := by
          rw [hinit _ (by decide), Function.update_of_ne (by decide), Function.update_self]
        have hb : wm2 dvS0Flag = nV := by rw [hinit _ (by decide), Function.update_self]
        have hloc : wm2 dvSubstLocPtr = locBase + gVal * nV * fSz := by
          rw [hinit _ (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), hLoc]
        refine ⟨Nat.sub_le _ _, hb, by simpa using hk, fun hn => by omega, by simpa using hloc,
          fun v₀ => absurd v₀.isLt (by omega), fun x hx hn _ _ => ?_⟩
        rw [hinit x hx, Function.update_of_ne (sp1_ne_of_not_mem (by decide) hn),
          Function.update_of_ne (sp1_ne_of_not_mem (by decide) hn)])
      (fun _ _ hI => ⟨hI.2.1, hI.2.2.1, hI.2.2.2.1⟩)
      (fun n wm' om' rem' hn ⟨hnle, hb, hk, hlt, hloc, hvs, hkp⟩ hwm' hrem' => by
        have hv_lt : nV - n < nV := by have := hlt hn; omega
        let v : Fin nV := ⟨nV - n, hv_lt⟩
        have hslot : ∀ s, 32 ≤ s → s < 300 → s ∉ sp1VLoopClobs → wm' s = w8 s :=
          fun s h1 h2 hns => hkp s h1 hns (Or.inl (by omega)) (Or.inl (by omega))
        have hmem_pr : ∀ x, 300 ≤ x → x < progArr → wm' x = w8 x := fun x h1 h2 =>
          hkp x (by omega) (sp1_not_mem_300 sp1VLoop_lt300 h1)
            (Or.inl (by omega)) (Or.inl (by omega))
        have hmem_s : ∀ x, sPtr ≤ x → x < locBase → wm' x = w8 x := fun x h1 h2 =>
          hkp x (by omega) (sp1_not_mem_300 sp1VLoop_lt300 (by omega))
            (Or.inr (by dsimp only [nV] at hgnv_le ⊢; omega)) (Or.inl (by omega))
        obtain ⟨we, re, ee, hre, hwe_k, hwe_kb, hwe_loc, hwe_row, fre⟩ :=
          sp1_vBody_step S_rn E (R := R) (A := A) (u := u) (Dc := Dc) (om := om') hw v hg
            hBase300 hp300 ha300 (by omega) (by omega) hp5_pr (by omega) (by omega) hsLoc hLocW
            hEO hwm' (s1MemOK_of_frame hS1 fun x hx1 hx2 => hmem_pr x (by omega) (by omega))
            ((hslot _ (by decide) (by decide) (by decide)).trans hTbl)
            ((hslot _ (by decide) (by decide) (by decide)).trans hPl)
            ((hmem_pr _ (by omega) hp5_pr).trans hPl5)
            ((hslot _ (by decide) (by decide) (by decide)).trans hPA)
            ((hslot _ (by decide) (by decide) (by decide)).trans hGm)
            hk hb hloc
            ((hslot _ (by decide) (by decide) (by decide)).trans hAP)
            ((hslot _ (by decide) (by decide) (by decide)).trans hSP)
            ((hslot _ (by decide) (by decide) (by decide)).trans hVS)
            a haLe (fun i => by
              have := i.isLt; exact (hmem_pr _ (by omega) (by omega)).trans (ha i))
            valSepN (fun e => by
              have := e.isLt; exact (hmem_s _ (by omega) (by omega)).trans (hs e))
            hAdm hwc
            ((hslot _ (by decide) (by decide) (by decide)).trans hDep)
            ((hslot _ (by decide) (by decide) (by decide)).trans hWc)
            (fun hnz => by
              obtain ⟨g, hg1, hg2⟩ := hGI hnz
              exact ⟨g, hg1, (hslot _ (by decide) (by decide) (by decide)).trans hg2⟩)
            hrem'
        have hsub : nV - (n - 1) = v.val + 1 := by dsimp only [v]; omega
        refine ⟨we, re, ee, hre, hwe_k.trans hk.symm, hwe_kb.trans hb.symm,
          by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Function.update_of_ne (by decide), hwe_kb]
        · rw [Function.update_self, hk, hsub]
        · intro _; rw [Function.update_self, hk]; omega
        · rw [Function.update_of_ne (by decide), hwe_loc, hsub]
          dsimp only [fSz]; ring
        · intro v₀
          by_cases heq : v₀.val = v.val
          · have hveq : (⟨v₀.val, lt_of_lt_of_le v₀.isLt (Nat.sub_le _ _)⟩ : Fin nV) = v :=
              Fin.ext heq
            rw [hveq]
            exact sp1_vRowOK_frame hwe_row
              (fun _ _ => Function.update_of_ne (sp1_300_ne (by omega)) _ _)
              (fun x hx1 _ => Function.update_of_ne (sp1_300_ne (by omega)) _ _)
          · have hprev : v₀.val < nV - n := by have := v₀.isLt; dsimp only [v] at heq hsub; omega
            have hfl : (gVal * nV + v₀.val + 1) * fSz ≤ (gVal * nV + v.val) * fSz :=
              Nat.mul_le_mul_right fSz (by dsimp only [v]; omega)
            rw [Nat.add_mul, Nat.one_mul] at hfl
            have hpr_lt : progArr + 4 * (gVal * nV + v.val) + 4 ≤ locBase := by
              have := sp1_idx_mul_lt hg v.isLt; dsimp only [nV] at this ⊢; omega
            exact sp1_vRowOK_frame (hvs ⟨v₀.val, hprev⟩)
              (fun d hd => by
                rw [Function.update_of_ne (sp1_300_ne (by omega))]
                exact fre _ (by omega) (sp1_not_mem_300 sp1VLoop_lt300 (by omega))
                  (Or.inl (by dsimp only [v, nV] at hprev ⊢; omega))
                  (Or.inl (by dsimp only [v, nV] at hprev hpr_lt ⊢; omega)))
              (fun x hx1 hx2 => by
                rw [Function.update_of_ne (sp1_300_ne (by omega))]
                exact fre x (by omega) (sp1_not_mem_300 sp1VLoop_lt300 (by omega))
                  (Or.inr (by dsimp only [nV] at hpr_lt ⊢; omega))
                  (Or.inl (lt_of_lt_of_le hx2 (by
                    dsimp only; rw [Nat.add_assoc]; exact Nat.add_le_add_left hfl locBase))))
        · intro x hx hns r1 r2
          rw [Function.update_of_ne (sp1_ne_of_not_mem (by decide) hns)]
          have hgv1 : gVal * nV + v.val + 1 ≤ (gVal + 1) * nV := by
            rw [Nat.add_mul, Nat.one_mul]; dsimp only [v]; omega
          have hfl1 : gVal * nV * fSz ≤ (gVal * nV + v.val) * fSz :=
            Nat.mul_le_mul_right fSz (Nat.le_add_right _ _)
          have hfl2 : (gVal * nV + v.val + 1) * fSz ≤ (gVal + 1) * nV * fSz :=
            Nat.mul_le_mul_right fSz hgv1
          rw [Nat.add_mul, Nat.one_mul] at hfl2
          exact (fre x hx hns
            (r1.imp (fun h => by dsimp only [nV] at h ⊢; omega)
              (fun h => by dsimp only [nV] at h hgv1 ⊢; omega))
            (r2.imp (fun h => by dsimp only [fSz, nV] at h hfl1 ⊢; omega)
              (fun h => by dsimp only [fSz, nV] at h hfl2 ⊢; omega))).trans (hkp x hx hns r1 r2))
      (by dsimp only [hExprCost]; rw [Nat.sub_zero]; omega)
  have hw9 := (evalMemStmt_props w R A u Dc (by omega) r8 _ w8 om w9 om r9 e9 hw8).2
  rcases hI9 with ⟨_, _, _, _, hloc9, hvs9, hkp9⟩
  dsimp only [hExprCost] at hr9
  rw [Nat.sub_zero] at hr9 hloc9
  refine ⟨w9, r9, e9, by omega, hw9,
    by rw [hloc9]; ring,
    fun v₀ => hvs9 ⟨v₀.val, by rw [Nat.sub_zero]; exact v₀.isLt⟩, hkp9⟩

private lemma sp1_val_sum_lt {N : WireNetworkSpec} {H' : ℝ}
    (S_rn : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S_rn)
    {w libOff maxA maxWc valS valE : ℕ} (hw : 9 ≤ w)
    (hEO : S1EmitOK S_rn E libOff w maxA maxWc)
    (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA)
    (hne_pos : 0 < Fintype.card N.E)
    (h1 : valS ≤ detDepth E.T a * E.P.W.sm) (h2 : valE ≤ detDepth E.T a * E.P.W.Sm) :
    valS + valE < 2 ^ w := by
  have hHalf := sp1_half_eq hw
  have hdep := sp1_dep_cap S_rn E a haLe
  have hm1 := Nat.mul_le_mul_right E.P.W.sm hdep
  have hm2 := Nat.mul_le_mul_right E.P.W.Sm hdep
  have hs_le : valS + valE ≤ E.C_d * (maxA + 1) * E.T.j₀ * (E.P.W.sm + E.P.W.Sm) := by
    rw [Nat.mul_add]; omega
  have hterm : E.C_d * (maxA + 1) * E.T.j₀ * (E.P.W.sm + E.P.W.Sm) ≤
      2 * Fintype.card N.E * (E.C_d * (maxA + 1) * E.T.j₀ * (E.P.W.sm + E.P.W.Sm)) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have htot := hEO.tot_half; dsimp only [s1MaxTotalCap] at htot
  omega

/-! ##### `evalMemStmt_hBuildSubstPass1Iter` -/

lemma evalMemStmt_hBuildSubstPass1Iter {N : WireNetworkSpec} {H' : ℝ}
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (S_rn : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S_rn)
    {Γ : Type} {numΓ : ℕ} (cΓ : Fin numΓ ≃ Γ) (a : (γ : Γ) → N.I → ℕ)
    {maxA maxWc bBitsS bBitsE cp ce : ℕ} (haLe : ∀ γ i, a γ i ≤ maxA)
    {libOff basePtr planPtr planEnd wdArr progArr sBase locBase : ℕ}
    {wm om : ℕ → ℕ}
    (hBase300 : 300 ≤ basePtr)
    (hBaseWd : basePtr + (s1StaticWords S_rn E libOff basePtr).length ≤ wdArr)
    (h300_pl : 300 ≤ planPtr) (hPlEnd : planPtr + 12 ≤ planEnd)
    (hAArr : 300 ≤ wm (planPtr + 8) ∧ wm (planPtr + 8) + numΓ * Fintype.card N.I ≤ planEnd)
    (hPlDisj : planEnd ≤ wdArr)
    (hWdEnd : wdArr + numΓ * Fintype.card N.E ≤ progArr)
    (hPrEnd : progArr + 4 * (numΓ * Fintype.card N.V) ≤ sBase)
    (hSEnd : sBase + numΓ * Fintype.card N.E ≤ locBase)
    (hLocEnd : locBase + numΓ * Fintype.card N.V * s1FrameSize N E.P < 2 ^ w)
    (hPl3 : wm (planPtr + 3) = bBitsS)
    (hPl4 : wm (planPtr + 4) = bBitsE) (hPl5 : wm (planPtr + 5) = s1FrameSize N E.P)
    (hAArrEq : ∀ (γ' : Fin numΓ) (i : Fin (Fintype.card N.I)),
      wm (wm (planPtr + 8) + γ'.val * Fintype.card N.I + i.val) = a (cΓ γ') ((iIdx N).symm i))
    (hEO : S1EmitOK S_rn E libOff w maxA maxWc)
    (hS1 : S1MemOK S_rn E libOff basePtr wm)
    (hbS_w : bBitsS ≤ w) (hbE_w : bBitsE ≤ w)
    (hTbl : wm dvTblPtr = basePtr) (hW : wm dvW = w) (hPl : wm dvPlanPtr = planPtr)
    (hWA : wm dvSubstWdArr = wdArr) (hPA : wm dvSubstProgArr = progArr)
    (hCE : wm dvChoiceEnd = ce) (hce_w : ce + 1 < 2 ^ w)
    (γ : Fin numΓ) (hGam : wm dvStageM = γ.val)
    (hCP : wm dvChoicePtr = cp + γ.val * (bBitsS + Fintype.card N.E * bBitsE))
    (hcp300 : 300 ≤ cp) (hcp_le : cp + γ.val * (bBitsS + Fintype.card N.E * bBitsE) ≤ ce)
    (hce_wd : ce ≤ wdArr)
    (hCur : wm dvSubstCurOff = sBase + γ.val * Fintype.card N.E)
    (hLoc : wm dvSubstLocPtr = locBase + γ.val * Fintype.card N.V * s1FrameSize N E.P)
    (hwm : ∀ x, wm x < 2 ^ w)
    (hGood : substIterGood S_rn E cΓ a wm cp ce bBitsS bBitsE γ)
    {rem : ℕ} (hrem : buildSubstPass1IterCost S_rn E bBitsS bBitsE w ≤ rem) :
    let nI := Fintype.card N.I; let nE := Fintype.card N.E; let nV := Fintype.card N.V
    let stepBits := bBitsS + nE * bBitsE
    let (valS, valSep) := decodeSubstChoice wm cp bBitsS bBitsE nE γ.val
    let valSepN := fun e => valSep (eIdx N e)
    ∃ wm' rem',
      evalMemStmt w R A u Dc hBuildSubstPass1Iter wm om rem = some (wm', om, rem') ∧
      rem - buildSubstPass1IterCost S_rn E bBitsS bBitsE w ≤ rem' ∧
      wm' dvChoicePtr = cp + (γ.val + 1) * stepBits ∧
      wm' dvSubstCurOff = sBase + (γ.val + 1) * nE ∧
      wm' dvSubstLocPtr = locBase + (γ.val + 1) * nV * s1FrameSize N E.P ∧
      (∀ e : Fin nE, wm' (wdArr + γ.val * nE + e.val) = valS + valSep e) ∧
      (∀ v₀ : Fin nV,
        let fBase := locBase + (γ.val * nV + v₀.val) * s1FrameSize N E.P
        let arrEnd := fBase + s1LocSize + 2 * nI + 2 * nE
        let hpStart := if detDepth E.T (a (cΓ γ)) = 0 then arrEnd else arrEnd + 7 * s1MaxOps N E.P
        let K := (E.R (a (cΓ γ))).Kprog (valS, valSepN) ((Fintype.equivFin N.V).symm v₀)
        let ops := K.ops.map fun op => match op with
          | .repeatBlock c x t args => .repeatBlock c x (t + libOff) args
          | .s1Repeat c r x t a => .s1Repeat c r x t a
        let pRow := progArr + 4 * (γ.val * nV + v₀.val)
        wm' pRow = K.numIn + K.numHid ∧
        wm' (pRow + 1) = K.numHid ∧
        wm' (pRow + 2) = arrEnd ∧
        wm' (pRow + 3) = ops.length ∧
        ops.length ≤ s1MaxOps N E.P ∧
        ∃ hpEnd, hpStart ≤ hpEnd ∧ hpEnd ≤ fBase + s1FrameSize N E.P ∧
          SymOpsMem wm' arrEnd hpStart hpEnd ops) ∧
      (∀ x, 32 ≤ x → x ∉ buildSubstPass1IterClobs →
        (x < wdArr + γ.val * nE ∨ wdArr + (γ.val + 1) * nE ≤ x) →
        (x < progArr + 4 * (γ.val * nV) ∨ progArr + 4 * ((γ.val + 1) * nV) ≤ x) →
        (x < sBase + γ.val * nE ∨ sBase + (γ.val + 1) * nE ≤ x) →
        (x < locBase + γ.val * nV * s1FrameSize N E.P ∨
          locBase + (γ.val + 1) * nV * s1FrameSize N E.P ≤ x) →
        wm' x = wm x) := by
  intro nI nE nV stepBits
  let cpG := cp + γ.val * stepBits
  let valS := decodeLEBits wm cpG bBitsS
  let valSep : Fin nE → ℕ := fun e => decodeLEBits wm (cpG + bBitsS + e.val * bBitsE) bBitsE
  let valSepN : N.E → ℕ := fun e => valSep (eIdx N e)
  have hdec_eq : decodeSubstChoice wm cp bBitsS bBitsE nE γ.val = (valS, valSep) := rfl
  rw [hdec_eq]; dsimp only
  rcases hGood with ⟨hG_fit, hG_bits, hG_adm⟩
  change cp + (γ.val + 1) * stepBits ≤ ce at hG_fit
  change ∀ k : Fin stepBits, wm (cpG + k.val) < 2 at hG_bits
  change valS ≤ detDepth E.T (a (cΓ γ)) * E.P.W.sm ∧
    (∀ e, valSepN e ≤ detDepth E.T (a (cΓ γ)) * E.P.W.Sm) ∧
    S_rn.natEnergyOK E.C0_nat (a (cΓ γ)) (valS, valSepN) = true at hG_adm
  have hcpG_end : cpG + stepBits = cp + (γ.val + 1) * stepBits := by
    dsimp only [cpG]; rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  have hcpG_le : cpG + (bBitsS + nE * bBitsE) ≤ ce := by
    change cpG + stepBits ≤ ce; rwa [hcpG_end]
  have h512 := sp1_512 hw
  have h300_w : 300 ≤ 2 ^ w := le_trans (by decide) h512
  have hHdr := sp1_s1Hdr_le S_rn E libOff basePtr
  have hbni_wd : basePtr + s1OffNI < wdArr := by dsimp only [s1OffNI, s1HdrSize] at hHdr ⊢; omega
  have hbne_wd : basePtr + s1OffNE < wdArr := by dsimp only [s1OffNE, s1HdrSize] at hHdr ⊢; omega
  have hnI_half : nI < 2 ^ (w - 1) := by have := hEO.small_lt; dsimp only [nI]; omega
  have hnE_half : nE < 2 ^ (w - 1) := by have := hEO.small_lt; dsimp only [nE]; omega
  have hgnI : γ.val * nI + nI ≤ numΓ * nI := by
    have := sp1_succ_mul_le (n := nI) γ.isLt; rwa [Nat.add_mul, Nat.one_mul] at this
  have hgnE : γ.val * nE + nE ≤ numΓ * nE := by
    have := sp1_succ_mul_le (n := nE) γ.isLt; rwa [Nat.add_mul, Nat.one_mul] at this
  let sPtr := sBase + γ.val * nE
  let aPtr := wm (planPtr + 8) + γ.val * nI
  have ha_pl : aPtr + nI ≤ planEnd := by dsimp only [aPtr, nI] at hgnI ⊢; omega
  have hwd_s : wdArr + γ.val * nE + nE ≤ sPtr := by dsimp only [sPtr, nE] at hgnE ⊢; omega
  have hs_loc : sPtr + nE ≤ locBase := by dsimp only [sPtr, nE] at hgnE ⊢; omega
  have hwd_pr : wdArr ≤ progArr := le_trans (Nat.le_add_right _ _) hWdEnd
  have hpr_sb : progArr ≤ sBase := le_trans (Nat.le_add_right _ _) hPrEnd
  have hsb_s : sBase ≤ sPtr := Nat.le_add_right _ _
  have hsb_loc : sBase ≤ locBase := le_trans (Nat.le_add_right _ _) hSEnd
  have hloc_w : locBase < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hLocEnd
  have hwd_w : wdArr < 2 ^ w := lt_of_le_of_lt (le_trans hwd_pr (le_trans hpr_sb hsb_loc)) hloc_w
  have hcpG300 : 300 ≤ cpG := sp1_ge300_add hcp300
  have ha300 : 300 ≤ aPtr := sp1_ge300_add hAArr.1
  have hwd300 : 300 ≤ wdArr := le_trans hBase300 (le_trans (Nat.le_add_right _ _) hBaseWd)
  have hpr300 : 300 ≤ progArr := le_trans hwd300 hwd_pr
  have hs300 : 300 ≤ sPtr := le_trans hpr300 (le_trans hpr_sb hsb_s)
  have hloc300 : 300 ≤ locBase := le_trans hpr300 (le_trans hpr_sb hsb_loc)
  have hBaseW : basePtr + (s1StaticWords S_rn E libOff basePtr).length < 2 ^ w :=
    lt_of_le_of_lt hBaseWd hwd_w
  have ha_wd : aPtr + nI ≤ wdArr := le_trans ha_pl hPlDisj
  have ha_pr : aPtr + nI ≤ progArr := le_trans ha_wd hwd_pr
  have haW : aPtr + nI < 2 ^ w := lt_of_le_of_lt ha_wd hwd_w
  have hsW : sPtr + nE < 2 ^ w := lt_of_le_of_lt hs_loc hloc_w
  have hpl_lt : ∀ k, k < 12 → planPtr + k < wdArr := fun k hk =>
    lt_of_lt_of_le (Nat.add_lt_add_left hk planPtr) (le_trans hPlEnd hPlDisj)
  let c1 := readChoiceCost 114 bBitsS
  let c2 := 350 + nE * ((readChoiceCost 114 bBitsE + 100 * w + 900) + 174)
  let c3 := 600 + 100 * w
  let c4 := s1CheckCost nI nE w + s1FindGICost nI (gIList N E.T.KI).length w + s1CntWidthCost w
  let c5 := 350 + nV * ((s1EmitProgCost nI nE (E.P.W.arity nE nI) E.P.W.bs E.P.W.sm
    E.P.W.bS E.P.W.Sm (pickCS (pickConstsOf E.T E.P.W.ib)) (nE * E.P.W.ib) w +
    200 * w + 1800) + 174)
  let cAll := buildSubstPass1IterCost S_rn E bBitsS bBitsE w
  have hcAll : c1 + (c2 + (c3 + (c4 + (c5 + 500)))) = cAll := by
    dsimp only [c1, c2, c3, c4, c5, cAll, buildSubstPass1IterCost, nI, nE, nV]; omega
  have hrem0 : c1 + (c2 + (c3 + (c4 + (c5 + 500)))) ≤ rem := hcAll.symm ▸ hrem
  -- Step 1: read `valS`
  have hrc1C : hExprCost w (eLoad (eAdd (eV dvPlanPtr) (eC 3))) = 114 := rfl
  obtain ⟨w1, r1, e1, hr1, hv1_cp, hv1_vs, fr1⟩ :=
    evalMemStmt_hReadChoiceBitsLE (R := R) (A := A) (u := u) (Dc := Dc) hw
      (eLoad (eAdd (eV dvPlanPtr) (eC 3))) dvValS (by decide) (by decide) (by decide)
      (sp1_vi h300_w (by decide)) wm om rem cpG ce bBitsS hwm hCP hCE hcpG300 hce_w hcp_le
      hbS_w (le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) cpG) hcpG_le)
      (sp1_ld_plan_ok (by decide) (by decide) h300_pl (lt_trans (hpl_lt 3 (by decide)) hwd_w)
        hPl hPl3)
      (fun j => hG_bits ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩)
      (by rw [hrc1C]; exact le_trans (Nat.le_add_right _ _) hrem0)
  rw [hrc1C] at hr1
  have hv1_vs' : w1 dvValS = valS := hv1_vs
  have hw1 := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om w1 om r1 e1 hwm).2
  have h1_300 : ∀ x, 300 ≤ x → w1 x = wm x := fun x hx =>
    fr1 x (sp1_ge32 hx) (sp1_not_mem_300 sp1RcS_lt300 hx)
  have hrem1 := sp1_rem_step hrem0 hr1
  -- Step 2: `dvQ` loop reading `valSep` and storing `sPtr` and `wdArr`
  have hGoodE : ∀ e : Fin nE, cpG + bBitsS + (e.val + 1) * bBitsE ≤ ce ∧
      ∀ j : Fin bBitsE, w1 (cpG + bBitsS + e.val * bBitsE + j.val) < 2 := fun e => by
    have he1 := sp1_succ_mul_le (n := bBitsE) e.isLt
    refine ⟨by
      rw [Nat.add_assoc]
      exact le_trans (Nat.add_le_add_left (Nat.add_le_add_left he1 bBitsS) cpG) hcpG_le,
      fun j => ?_⟩
    have hj := sp1_idx_mul_lt e.isLt j.isLt
    rw [h1_300 _ (sp1_ge300_add (sp1_ge300_add (sp1_ge300_add hcpG300))),
      show cpG + bBitsS + e.val * bBitsE + j.val =
        cpG + (bBitsS + (e.val * bBitsE + j.val)) by rw [Nat.add_assoc, Nat.add_assoc]]
    exact hG_bits ⟨bBitsS + (e.val * bBitsE + j.val), Nat.add_lt_add_left hj bBitsS⟩
  obtain ⟨w2, r2, e2, hr2, hw2, h2_cp, h2_es, fr2⟩ :=
    sp1_eLoop_run (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (nE := nE) (r1 := r1) hw hw1
      hv1_cp
      ((fr1 _ (by decide) (by decide)).trans hCE)
      ((fr1 _ (by decide) (by decide)).trans hCur)
      ((fr1 _ (by decide) (by decide)).trans hWA)
      ((fr1 _ (by decide) (by decide)).trans hGam)
      ((fr1 _ (by decide) (by decide)).trans hTbl)
      ((fr1 _ (by decide) (by decide)).trans hPl)
      hv1_vs' ((h1_300 _ (sp1_ge300_add h300_pl)).trans hPl4)
      ((h1_300 _ (sp1_ge300_add hBase300)).trans hS1.hdr_nE)
      (sp1_ge300_add hcpG300) hce_w hce_wd hbE_w h300_pl (hpl_lt 4 (by decide))
      hBase300 hbne_wd hwd_s hsW hnE_half hGoodE (le_trans (Nat.le_add_right _ _) hrem1)
  have hrem2 := sp1_rem_step hrem1 hr2
  have h2_slot : ∀ s, 32 ≤ s → s < 300 → s ∉ sp1ELoopClobs → w2 s = w1 s := fun s h1 h2 hn =>
    fr2 s h1 hn (Or.inl (sp1_lt_300 (sp1_ge300_add hwd300) h2)) (Or.inl (sp1_lt_300 hs300 h2))
  have h2_lt_wd : ∀ x, 300 ≤ x → x < wdArr → w2 x = wm x := fun x h1 h2 =>
    (fr2 x (sp1_ge32 h1) (sp1_not_mem_300 sp1ELoop_lt300 h1)
      (Or.inl (lt_of_lt_of_le h2 (Nat.le_add_right _ _)))
      (Or.inl (lt_of_lt_of_le h2 (le_trans hwd_pr (le_trans hpr_sb hsb_s))))).trans (h1_300 x h1)
  have hdec1 : ∀ e : Fin nE,
      decodeLEBits w1 (cpG + bBitsS + e.val * bBitsE) bBitsE = valSep e := fun e =>
    Finset.sum_congr rfl fun j _ => by
      rw [h1_300 _ (sp1_ge300_add (sp1_ge300_add (sp1_ge300_add hcpG300)))]
  have h2_s : ∀ e : Fin nE, w2 (sPtr + e.val) = valSepN ((eIdx N).symm e) := fun e => by
    dsimp only [valSepN]; rw [Equiv.apply_symm_apply, (h2_es e).1, hdec1 e]
  have hdep_cap := sp1_dep_cap S_rn E (a (cΓ γ)) (haLe (cΓ γ))
  have h2_wd : ∀ e : Fin nE, w2 (wdArr + γ.val * nE + e.val) = valS + valSep e := fun e => by
    rw [(h2_es e).2, hdec1 e]
    have h2s := hG_adm.2.1 ((eIdx N).symm e)
    dsimp only [valSepN] at h2s; rw [Equiv.apply_symm_apply] at h2s
    exact Nat.mod_eq_of_lt (sp1_val_sum_lt S_rn E hw hEO (a (cΓ γ)) (haLe (cΓ γ))
      (lt_of_le_of_lt (Nat.zero_le _) e.isLt) hG_adm.1 h2s)
  -- Steps 3-5: assign `dvS1ValS`, `dvS1SPtr`, `dvS1APtr`
  have h2_cur : w2 dvSubstCurOff = sPtr :=
    (h2_slot _ (by decide) (by decide) (by decide)).trans
      ((fr1 _ (by decide) (by decide)).trans hCur)
  have h2_pl : w2 dvPlanPtr = planPtr :=
    (h2_slot _ (by decide) (by decide) (by decide)).trans
      ((fr1 _ (by decide) (by decide)).trans hPl)
  have h2_gm : w2 dvStageM = γ.val :=
    (h2_slot _ (by decide) (by decide) (by decide)).trans
      ((fr1 _ (by decide) (by decide)).trans hGam)
  have h2_tbl : w2 dvTblPtr = basePtr :=
    (h2_slot _ (by decide) (by decide) (by decide)).trans
      ((fr1 _ (by decide) (by decide)).trans hTbl)
  obtain ⟨w5, r5, _, e35, hr5, hw5, h5_vs, h5_sp, h5_ap, fr5⟩ :=
    sp1_iter_setup3 (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (nI := nI) (r2 := r2) hw hw2
      ((h2_slot _ (by decide) (by decide) (by decide)).trans hv1_vs') h2_cur h2_pl h2_gm h2_tbl
      h300_pl (lt_trans (hpl_lt 8 (by decide)) hwd_w)
      (h2_lt_wd _ (sp1_ge300_add h300_pl) (hpl_lt 8 (by decide)))
      hBase300 (lt_trans hbni_wd hwd_w)
      ((h2_lt_wd _ (sp1_ge300_add hBase300) hbni_wd).trans hS1.hdr_nI)
      hnI_half (lt_of_le_of_lt (Nat.le_add_right aPtr nI) haW)
      (le_trans (Nat.le_add_right _ _) hrem2)
  have hrem5 := sp1_rem_step hrem2 hr5
  have h5_300 : ∀ x, 300 ≤ x → w5 x = w2 x := fun x hx =>
    fr5 x (sp1_ge32 hx) (sp1_not_mem_300 sp1Setup3_lt300 hx)
  have h5_s1 := s1MemOK_of_frame hS1 fun x hx1 hx2 =>
    (h5_300 x (le_trans hBase300 hx1)).trans
      (h2_lt_wd x (le_trans hBase300 hx1) (lt_of_lt_of_le hx2 hBaseWd))
  have h5_a : ∀ i : Fin nI, w5 (aPtr + i.val) = a (cΓ γ) ((iIdx N).symm i) := fun i =>
    (h5_300 _ (sp1_ge300_add ha300)).trans
      ((h2_lt_wd _ (sp1_ge300_add ha300)
        (lt_of_lt_of_le (Nat.add_lt_add_left i.isLt aPtr) ha_wd)).trans (hAArrEq γ i))
  have h5_s : ∀ e : Fin nE, w5 (sPtr + e.val) = valSepN ((eIdx N).symm e) := fun e =>
    (h5_300 _ (sp1_ge300_add hs300)).trans (h2_s e)
  -- Steps 6-8: `hS1CheckBoxAdmitted`, `hS1FindDetGI`, `hS1ComputeCntWidth`
  obtain ⟨w8, r8, e68, hr8, hw8, h8_dep, h8_wc, h8_gi, fr8⟩ :=
    sp1_iter_s1meta S_rn E (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (r5 := r5) hw
      hBase300 ha300 hs300 hBaseW haW hsW hEO.arith hw5 h5_s1
      ((fr5 _ (by decide) (by decide)).trans h2_tbl) h5_ap h5_sp h5_vs
      ((fr5 _ (by decide) (by decide)).trans
        ((h2_slot _ (by decide) (by decide) (by decide)).trans
          ((fr1 _ (by decide) (by decide)).trans hW)))
      (a (cΓ γ)) (haLe (cΓ γ)) h5_a valSepN h5_s hG_adm (le_trans (Nat.le_add_right _ _) hrem5)
  have hrem8 := sp1_rem_step hrem5 hr8
  have h8_300 : ∀ x, 300 ≤ x → w8 x = w5 x := fun x hx =>
    fr8 x (sp1_ge32 hx) (sp1_not_mem_300 sp1Meta_lt300 hx)
  have h8_tbl : w8 dvTblPtr = basePtr :=
    (fr8 _ (by decide) (by decide)).trans ((fr5 _ (by decide) (by decide)).trans h2_tbl)
  -- Step 9: `dvRoundK` loop emitting `S1` programs
  have hwc_le : S1Inst.cntWidth E.P (detDepth E.T (a (cΓ γ))) ≤ maxWc := hEO.wc_le _ hdep_cap
  obtain ⟨w9, r9, e9, hr9, hw9, h9_loc, h9_vs, fr9⟩ :=
    sp1_vLoop_run S_rn E (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (r8 := r8) hw γ.isLt
      hBase300 h300_pl ha300 (le_trans hBaseWd hwd_pr)
      (lt_of_lt_of_le (hpl_lt 5 (by decide)) hwd_pr) ha_pr (le_trans hPrEnd hsb_s) hs_loc hLocEnd
      hEO hw8 (s1MemOK_of_frame h5_s1 fun x hx1 _ => h8_300 x (le_trans hBase300 hx1)) h8_tbl
      ((fr8 _ (by decide) (by decide)).trans ((fr5 _ (by decide) (by decide)).trans h2_pl))
      ((h8_300 _ (sp1_ge300_add h300_pl)).trans ((h5_300 _ (sp1_ge300_add h300_pl)).trans
        ((h2_lt_wd _ (sp1_ge300_add h300_pl) (hpl_lt 5 (by decide))).trans hPl5)))
      ((fr8 _ (by decide) (by decide)).trans ((fr5 _ (by decide) (by decide)).trans
        ((h2_slot _ (by decide) (by decide) (by decide)).trans
          ((fr1 _ (by decide) (by decide)).trans hPA))))
      ((fr8 _ (by decide) (by decide)).trans ((fr5 _ (by decide) (by decide)).trans h2_gm))
      ((fr8 _ (by decide) (by decide)).trans ((fr5 _ (by decide) (by decide)).trans
        ((h2_slot _ (by decide) (by decide) (by decide)).trans
          ((fr1 _ (by decide) (by decide)).trans hLoc))))
      ((fr8 _ (by decide) (by decide)).trans h5_ap)
      ((fr8 _ (by decide) (by decide)).trans h5_sp)
      ((fr8 _ (by decide) (by decide)).trans h5_vs)
      (a (cΓ γ)) (haLe (cΓ γ)) (fun i => (h8_300 _ (sp1_ge300_add ha300)).trans (h5_a i))
      valSepN (fun e => (h8_300 _ (sp1_ge300_add hs300)).trans (h5_s e))
      ⟨hG_adm.1, hG_adm.2.1⟩ hwc_le h8_dep h8_wc h8_gi (le_trans (Nat.le_add_right _ _) hrem8)
  have hrem9 := sp1_rem_step hrem8 hr9
  have h9_slot : ∀ s, 32 ≤ s → s < 300 → s ∉ sp1VLoopClobs → w9 s = w8 s := fun s h1 h2 hn =>
    fr9 s h1 hn (Or.inl (sp1_lt_300 (sp1_ge300_add hpr300) h2))
      (Or.inl (sp1_lt_300 (sp1_ge300_add hloc300) h2))
  have h9_lt_pr : ∀ x, 300 ≤ x → x < progArr → w9 x = w8 x := fun x h1 h2 =>
    fr9 x (sp1_ge32 h1) (sp1_not_mem_300 sp1VLoop_lt300 h1)
      (Or.inl (lt_of_lt_of_le h2 (Nat.le_add_right _ _)))
      (Or.inl (lt_of_lt_of_le h2 (le_trans (le_trans hpr_sb hsb_loc) (Nat.le_add_right _ _))))
  -- Step 10: advance `dvSubstCurOff`
  have h9_cur : w9 dvSubstCurOff = sPtr :=
    (h9_slot _ (by decide) (by decide) (by decide)).trans
      ((fr8 _ (by decide) (by decide)).trans ((fr5 _ (by decide) (by decide)).trans h2_cur))
  have h9_tbl : w9 dvTblPtr = basePtr :=
    (h9_slot _ (by decide) (by decide) (by decide)).trans h8_tbl
  have h9_ne : w9 (basePtr + s1OffNE) = nE :=
    (h9_lt_pr _ (sp1_ge300_add hBase300) (lt_of_lt_of_le hbne_wd hwd_pr)).trans
      ((h8_300 _ (sp1_ge300_add hBase300)).trans ((h5_300 _ (sp1_ge300_add hBase300)).trans
        ((h2_lt_wd _ (sp1_ge300_add hBase300) hbne_wd).trans hS1.hdr_nE)))
  obtain ⟨w10, r10, e10, hr10, _, hv10, fr10⟩ :=
    sp1_a_add_ld (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw
      dvSubstCurOff dvSubstCurOff dvTblPtr s1OffNE r9 (by decide) (by decide) hw9
      h9_cur h9_tbl (sp1_ge32 hBase300) (lt_trans hbne_wd hwd_w) h9_ne hsW
      (le_trans (by decide : 204 ≤ 500) hrem9)
  have h10_300 : ∀ x, 300 ≤ x → w10 x = w9 x := fun x hx =>
    fr10 x (sp1_ge32 hx) (sp1_300_ne hx)
  have hev_all : evalMemStmt w R A u Dc hBuildSubstPass1Iter wm om rem = some (w10, om, r10) :=
    hMemStmt_seq_eq (by omega) hwm e1 (hMemStmt_seq_eq (by omega) hw1 e2
      (e35 _ _ _ (e68 _ _ _ (hMemStmt_seq_eq (by omega) hw8 e9 e10))))
  have hrem_all : rem - cAll ≤ r10 :=
    sp1_rem_sub2 (sp1_rem_sub3 (a := c1) (b := c2) (c := c3) hr1 hr2 hr5 le_rfl)
      (sp1_rem_sub3 (a := c4) (b := c5) (c := 204) hr8 hr9 hr10 le_rfl)
      (by
        have hle : c1 + c2 + c3 + (c4 + c5 + 204) ≤ c1 + (c2 + (c3 + (c4 + (c5 + 500)))) := by
          omega
        exact hcAll ▸ hle)
  refine ⟨w10, r10, hev_all, hrem_all, ?_, ?_, ?_, fun e => ?_, fun v₀ => ?_,
    fun x hx hnt rg1 rg2 rg3 rg4 => ?_⟩
  · rw [fr10 _ (by decide) (by decide), h9_slot _ (by decide) (by decide) (by decide),
      fr8 _ (by decide) (by decide), fr5 _ (by decide) (by decide), h2_cp]
    dsimp only [cpG, stepBits]; ring
  · rw [hv10]; dsimp only [sPtr]; rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  · exact (fr10 _ (by decide) (by decide)).trans h9_loc
  · have hlt_pr : wdArr + γ.val * nE + e.val < progArr := by
      rw [Nat.add_assoc]
      exact lt_of_lt_of_le (Nat.add_lt_add_left (sp1_idx_mul_lt γ.isLt e.isLt) wdArr) hWdEnd
    have hx300 : 300 ≤ wdArr + γ.val * nE + e.val := sp1_ge300_add (sp1_ge300_add hwd300)
    exact (h10_300 _ hx300).trans ((h9_lt_pr _ hx300 hlt_pr).trans
      ((h8_300 _ hx300).trans ((h5_300 _ hx300).trans (h2_wd e))))
  · exact sp1_vRowOK_frame (h9_vs v₀)
      (fun _ _ => h10_300 _ (sp1_ge300_add (sp1_ge300_add hpr300)))
      (fun x hx1 _ => h10_300 x (le_trans (sp1_ge300_add hloc300) hx1))
  · have hrg1 : x < wdArr + γ.val * nE ∨ wdArr + γ.val * nE + nE ≤ x :=
      rg1.imp id fun h => by rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc] at h; exact h
    have hrg3 : x < sPtr ∨ sPtr + nE ≤ x :=
      rg3.imp id fun h => by
        dsimp only [sPtr]; rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc] at h; exact h
    exact (fr10 x hx (sp1_ne_of_not_mem (by decide) hnt)).trans
      ((fr9 x hx (sp1_not_mem_sub sp1VLoop_sub_iter hnt) rg2 rg4).trans
        ((fr8 x hx (sp1_not_mem_sub sp1Meta_sub_iter hnt)).trans
          ((fr5 x hx (sp1_not_mem_sub sp1Setup3_sub_iter hnt)).trans
            ((fr2 x hx (sp1_not_mem_sub sp1ELoop_sub_iter hnt) hrg1 hrg3).trans
              (fr1 x hx (sp1_not_mem_sub sp1RcS_sub_iter hnt))))))

/-! ##### Rejection helpers and `evalRStmt_hBuildSubstPass1Iter_reject` -/

private lemma sp1_instrCount_mSeqList_append (w : ℕ) :
    ∀ (xs ys : List MemStmt), xs ≠ [] → ys ≠ [] →
      (compileMemStmt w (mSeqList (xs ++ ys))).instrCount =
        (compileMemStmt w (mSeqList xs)).instrCount +
          (compileMemStmt w (mSeqList ys)).instrCount
  | [], _, h, _ => absurd rfl h
  | [_], ys, _, hys => by
    cases ys with
    | nil => exact absurd rfl hys
    | cons _ _ => rfl
  | x1 :: x2 :: xs', ys, _, hys => by
    have ih := sp1_instrCount_mSeqList_append w (x2 :: xs') ys (List.cons_ne_nil _ _) hys
    change (compileMemStmt w x1).instrCount +
        (compileMemStmt w (mSeqList ((x2 :: xs') ++ ys))).instrCount =
      ((compileMemStmt w x1).instrCount + (compileMemStmt w (mSeqList (x2 :: xs'))).instrCount) +
        (compileMemStmt w (mSeqList ys)).instrCount
    rw [ih, Nat.add_assoc]

private lemma sp1_instrCount_cons_le (w : ℕ) (x : MemStmt) (xs : List MemStmt) :
    (compileMemStmt w x).instrCount ≤ (compileMemStmt w (mSeqList (x :: xs))).instrCount := by
  cases xs with
  | nil => exact le_rfl
  | cons _ _ => exact Nat.le_add_right _ _

private lemma sp1_pc_head {w pc : ℕ} (x : MemStmt) (xs : List MemStmt)
    (hpc : pc + 5 * (compileMemStmt w (mSeqList (x :: xs))).instrCount < 2 ^ w) :
    pc + 5 * (compileMemStmt w x).instrCount < 2 ^ w :=
  lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 5
    (sp1_instrCount_cons_le w x xs)) pc) hpc

private lemma sp1_pc_after_append {w pc0 pc1 : ℕ} (xs : List MemStmt)
    (y : MemStmt) (ys : List MemStmt) (hxs : xs ≠ [])
    (hpc0 : pc0 + 5 * (compileMemStmt w (mSeqList (xs ++ y :: ys))).instrCount < 2 ^ w)
    (hpc1 : pc1 = pc0 + 5 * (compileMemStmt w (mSeqList xs)).instrCount) :
    pc1 + 5 * (compileMemStmt w y).instrCount < 2 ^ w := by
  have heq := sp1_instrCount_mSeqList_append w xs (y :: ys) hxs (List.cons_ne_nil _ _)
  have hle := sp1_instrCount_cons_le w y ys
  rw [heq] at hpc0
  rw [hpc1, Nat.add_assoc, ← Nat.mul_add]
  exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 5
    (Nat.add_le_add_left hle _)) pc0) hpc0

private lemma sp1_reject_mSeqList_head {w R A u : ℕ} {Dc : ℕ → ℕ}
    (x : MemStmt) (xs : List MemStmt) (m : SeqMachine) (r rem : ℕ)
    (h : evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w x) m r rem = none) :
    evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w (mSeqList (x :: xs))) m r rem =
      none := by
  cases xs with
  | nil => exact h
  | cons _ _ =>
    change evalRStmt w R A u Dc (fun _ => false)
      (compileMemStmt w (.seq x (mSeqList _))) m r rem = none
    rw [compileMemStmt, evalRStmt_seq, h]

private lemma sp1_forRange_rej_cost {k hi stepC : ℕ} (hk : k < hi) :
    (18 + 24) + (114 + 24) + (k * (stepC + 150) + (24 + 12 + stepC)) ≤
      350 + hi * (stepC + 174) := by
  have h1 : k * (stepC + 150) ≤ k * (stepC + 174) := Nat.mul_le_mul_left k (by omega)
  have h2 : (k + 1) * (stepC + 174) ≤ hi * (stepC + 174) := Nat.mul_le_mul_right _ hk
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

private lemma sp1_eBody_allSlotsLt (w : ℕ) (h512 : 512 ≤ 2 ^ w) :
    sp1EBody.AllSlotsLt (2 ^ w) := by
  have h32 : 32 ≤ 2 ^ w := le_trans (by decide) h512
  have h300 : 300 ≤ 2 ^ w := le_trans (by decide) h512
  dsimp only [sp1EBody, mSeqList]
  refine ⟨hReadChoiceBitsLE_allSlotsLt w _ dvTmpA h32 (le_trans (by decide) h512)
    (sp1_dv300 h512) (by decide) (sp1_vi h300 (by decide)), ?_, ?_⟩
  · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide)
      (sp1_vi h300 (by decide)) (sp1_vi h300 (by decide))
  · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide)
      (sp1_vi h300 (by decide)) (sp1_vi h300 (by decide))

private lemma sp1_eLoop_reject {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (m1 : SeqMachine) (r1 rem1 : ℕ)
    {cp0 ce bBitsE valS sPtr wdArr basePtr planPtr gVal nE : ℕ}
    (hw1 : ∀ x, m1.workMem x < 2 ^ w) (hp1 : m1.padded = false)
    (hh1 : m1.halted = none) (hz1 : m1.regs rZeroReg = 0)
    (hcp1 : m1.workMem dvChoicePtr = cp0) (hce1 : m1.workMem dvChoiceEnd = ce)
    (hcur1 : m1.workMem dvSubstCurOff = sPtr) (hwa1 : m1.workMem dvSubstWdArr = wdArr)
    (hgm1 : m1.workMem dvStageM = gVal) (htbl1 : m1.workMem dvTblPtr = basePtr)
    (hpl1 : m1.workMem dvPlanPtr = planPtr) (hvs1 : m1.workMem dvValS = valS)
    (hp4 : m1.workMem (planPtr + 4) = bBitsE) (hne : m1.workMem (basePtr + s1OffNE) = nE)
    (hcp300 : 300 ≤ cp0) (hcp0_le : cp0 ≤ ce) (hce_w : ce + 1 < 2 ^ w) (hce_wd : ce ≤ wdArr)
    (hbE_w : bBitsE ≤ w) (hp300 : 300 ≤ planPtr) (hp4_wd : planPtr + 4 < wdArr)
    (hb300 : 300 ≤ basePtr) (hbne_wd : basePtr + s1OffNE < wdArr)
    (hwd_s : wdArr + gVal * nE + nE ≤ sPtr) (hs_w : sPtr + nE < 2 ^ w)
    (hne_half : nE < 2 ^ (w - 1))
    (hEBad : ∃ e : Fin nE, ¬ (cp0 + (e.val + 1) * bBitsE ≤ ce ∧
      ∀ j : Fin bBitsE, m1.workMem (cp0 + e.val * bBitsE + j.val) < 2))
    (hrem : 350 + nE * ((readChoiceCost 114 bBitsE + 100 * w + 900) + 174) ≤ rem1)
    (hpc : m1.pc + 5 * (compileMemStmt w
      (hForRange dvQ dvQBnd (eC 0) (eLoad (eAdd (eV dvTblPtr) (eC s1OffNE)))
        sp1EBody)).instrCount < 2 ^ w) :
    evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w
      (hForRange dvQ dvQBnd (eC 0) (eLoad (eAdd (eV dvTblPtr) (eC s1OffNE)))
        sp1EBody)) m1 r1 rem1 = none := by
  have h512 := sp1_512 hw
  have h300_w : 300 ≤ 2 ^ w := le_trans (by decide) h512
  have hHalf := sp1_half_eq hw
  let eStepC := readChoiceCost 114 bBitsE + 100 * w + 900
  obtain ⟨eb, heb⟩ := hEBad
  obtain ⟨e₀, he₀_lt, he₀_bad, he_prev⟩ := exists_first_fin
    (fun k => ¬ (cp0 + (k + 1) * bBitsE ≤ ce ∧
      ∀ j : Fin bBitsE, m1.workMem (cp0 + k * bBitsE + j.val) < 2))
    ⟨eb.val, eb.isLt, heb⟩
  have hGoodPrev : ∀ e : Fin e₀, cp0 + (e.val + 1) * bBitsE ≤ ce ∧
      ∀ j : Fin bBitsE, m1.workMem (cp0 + e.val * bBitsE + j.val) < 2 :=
    fun e => Classical.not_not.mp (he_prev e.val e.isLt)
  have hhi : ∀ wm1, (∀ a, 32 ≤ a → a ≠ dvQ → wm1 a = m1.workMem a) →
      (eLoad (eAdd (eV dvTblPtr) (eC s1OffNE))).LoadsGe 32 w R A Dc wm1 ∧
        evalHExpr w R A Dc wm1 (eLoad (eAdd (eV dvTblPtr) (eC s1OffNE))) = some nE :=
    fun wm1 hfr => sp1_ld_add_c ((hfr _ (by decide) (by decide)).trans htbl1)
      (sp1_ge32 hb300) (by omega) ((hfr _ (sp1_ge32 (sp1_ge300_add hb300))
        (sp1_300_ne (sp1_ge300_add hb300))).trans hne)
  have hloC : hExprCost w (eC 0) = 18 := rfl
  have hhiC : hExprCost w (eLoad (eAdd (eV dvTblPtr) (eC s1OffNE))) = 114 := rfl
  have hwd300 : 300 ≤ wdArr := le_trans (sp1_ge300_add hb300) (Nat.le_of_lt hbne_wd)
  have hs300 : 300 ≤ sPtr := le_trans (sp1_ge300_add (sp1_ge300_add hwd300)) hwd_s
  refine hReject_hForRange_at (by omega) (le_trans (by decide) h512)
    dvQ dvQBnd (sp1_dv300 h512) (sp1_dv300 h512) (by decide)
    (eC 0) (eLoad (eAdd (eV dvTblPtr) (eC s1OffNE))) sp1EBody (sp1_eBody_allSlotsLt w h512)
    eStepC eStepC (by decide) (by decide) trivial (sp1_vi h300_w (by decide))
    m1 r1 rem1 e₀ 0 nE hw1 hp1 hh1 hz1 trivial (evalHExpr_const (Nat.two_pow_pos w)) hhi
    (by omega) (by omega)
    (sp1EInv w m1.workMem cp0 bBitsE valS sPtr wdArr gVal nE)
    (sp1_eInv_frame hwd300 hs300) (sp1_eInv_init hcp1)
    (fun _ _ hI => ⟨hI.2.1, hI.2.2.1, hI.2.2.2.1⟩)
    (fun n wm' om' rem' hn_gt hI hwm' hrem' => by
      obtain ⟨wc, rc, hres⟩ := sp1_eInv_step (R := R) (A := A) (u := u) (Dc := Dc) hw
        (Nat.le_of_lt he₀_lt) hce1 hcur1 hwa1 hgm1 htbl1 hpl1 hvs1 hp4 hne hcp300 hce_w hce_wd
        hbE_w hp300 hp4_wd hb300 hbne_wd hwd_s hs_w hne_half hGoodPrev n wm' om' rem'
        (by simpa only [Nat.sub_zero] using hn_gt) hI hwm' hrem'
      exact ⟨wc, om', rc, hres⟩)
    (fun m2 r2 rem2 hp2 hh2 hz2 hwm2 hI2 hrem2 hpc2 => ?_)
    (by rw [hloC, hhiC]; exact le_trans (sp1_forRange_rej_cost he₀_lt) hrem) hpc
  rcases hI2 with ⟨_, _, _, _, hcp2, _, hkp2⟩
  rw [show nE - (nE - 0 - e₀) = e₀ by omega] at hcp2
  have hslot2 : ∀ s, 32 ≤ s → s < 300 → s ∉ sp1ELoopClobs → m2.workMem s = m1.workMem s :=
    fun s h1 h2 hn => hkp2 s h1 hn
      (Or.inl (sp1_lt_300 (sp1_ge300_add hwd300) h2)) (Or.inl (sp1_lt_300 hs300 h2))
  have hmem2 : ∀ x, 300 ≤ x → x < wdArr → m2.workMem x = m1.workMem x := fun x h1 h2 =>
    hkp2 x (sp1_ge32 h1) (sp1_not_mem_300 sp1ELoop_lt300 h1)
      (Or.inl (lt_of_lt_of_le h2 (Nat.le_add_right _ _)))
      (Or.inl (by omega))
  have hcp2_le : cp0 + e₀ * bBitsE ≤ ce := by
    cases e₀ with
    | zero => simpa using hcp0_le
    | succ k => exact (hGoodPrev ⟨k, Nat.lt_succ_self k⟩).1
  have hbad2 : ce < cp0 + e₀ * bBitsE + bBitsE ∨
      ∃ j : Fin bBitsE, 2 ≤ m2.workMem (cp0 + e₀ * bBitsE + j.val) := by
    by_cases hc : ce < cp0 + e₀ * bBitsE + bBitsE
    · exact Or.inl hc
    · refine Or.inr ?_
      have hc' : cp0 + (e₀ + 1) * bBitsE ≤ ce := by rw [Nat.add_mul, Nat.one_mul]; omega
      have hnb : ¬ ∀ j : Fin bBitsE, m1.workMem (cp0 + e₀ * bBitsE + j.val) < 2 :=
        fun h => he₀_bad ⟨hc', h⟩
      push Not at hnb
      obtain ⟨j, hj⟩ := hnb
      have hjl := j.isLt
      exact ⟨j, by
        rw [hmem2 _ (sp1_ge300_add (sp1_ge300_add hcp300)) (by omega)]; exact hj⟩
  have hrcC : hExprCost w (eLoad (eAdd (eV dvPlanPtr) (eC 4))) = 114 := rfl
  dsimp only [sp1EBody] at hpc2 ⊢
  refine sp1_reject_mSeqList_head _ _ m2 r2 rem2 ?_
  exact hReject_hReadChoiceBitsLE hw (eLoad (eAdd (eV dvPlanPtr) (eC 4))) dvTmpA
    (by decide) (by decide) (by decide) (sp1_vi h300_w (by decide))
    m2 r2 rem2 (cp0 + e₀ * bBitsE) ce bBitsE hwm2 hp2 hh2 hz2 hcp2
    ((hslot2 _ (by decide) (by decide) (by decide)).trans hce1)
    (sp1_ge300_add hcp300) hce_w hcp2_le hbE_w
    (sp1_ld_plan_ok (by decide) (by decide) hp300 (by omega)
      ((hslot2 _ (by decide) (by decide) (by decide)).trans hpl1)
      ((hmem2 _ (sp1_ge300_add hp300) hp4_wd).trans hp4))
    hbad2
    (by rw [hrcC]; exact le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hrem2)
    (sp1_pc_head _ _ hpc2)

private lemma sp1_iter_not_adm {N : WireNetworkSpec} {H' : ℝ}
    (S_rn : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S_rn)
    {Γ : Type} {numΓ : ℕ} (cΓ : Fin numΓ ≃ Γ) (a : (γ : Γ) → N.I → ℕ)
    {wm : ℕ → ℕ} {cp ce bBitsS bBitsE : ℕ} (γ : Fin numΓ)
    (hBad : ¬ substIterGood S_rn E cΓ a wm cp ce bBitsS bBitsE γ)
    (hS_fit : cp + γ.val * (bBitsS + Fintype.card N.E * bBitsE) + bBitsS ≤ ce)
    (hS_bits : ∀ j : Fin bBitsS,
      wm (cp + γ.val * (bBitsS + Fintype.card N.E * bBitsE) + j.val) < 2)
    (hE_good : ∀ e : Fin (Fintype.card N.E),
      cp + γ.val * (bBitsS + Fintype.card N.E * bBitsE) + bBitsS + (e.val + 1) * bBitsE ≤ ce ∧
      ∀ j : Fin bBitsE,
        wm (cp + γ.val * (bBitsS + Fintype.card N.E * bBitsE) + bBitsS +
          e.val * bBitsE + j.val) < 2) :
    let cpG := cp + γ.val * (bBitsS + Fintype.card N.E * bBitsE)
    let valS := decodeLEBits wm cpG bBitsS
    let valSepN : N.E → ℕ := fun e =>
      decodeLEBits wm (cpG + bBitsS + (eIdx N e).val * bBitsE) bBitsE
    ¬ (valS ≤ detDepth E.T (a (cΓ γ)) * E.P.W.sm ∧
      (∀ e, valSepN e ≤ detDepth E.T (a (cΓ γ)) * E.P.W.Sm) ∧
      S_rn.natEnergyOK E.C0_nat (a (cΓ γ)) (valS, valSepN) = true) := by
  intro cpG valS valSepN hAdm
  apply hBad
  let nE := Fintype.card N.E
  let stepBits := bBitsS + nE * bBitsE
  have hfit_all : cp + (γ.val + 1) * stepBits ≤ ce := by
    have hrew : cp + (γ.val + 1) * stepBits = cpG + bBitsS + nE * bBitsE := by
      dsimp only [cpG, stepBits, nE]; ring
    rw [hrew]
    cases hnE : nE with
    | zero => simpa [cpG] using hS_fit
    | succ k =>
      have hk : k < Fintype.card N.E := by change k < nE; omega
      exact (hE_good ⟨k, hk⟩).1
  refine ⟨hfit_all, fun k => ?_, hAdm⟩
  by_cases hkS : k.val < bBitsS
  · exact hS_bits ⟨k.val, hkS⟩
  · have hk_rem : k.val - bBitsS < nE * bBitsE := by
      have := k.isLt; dsimp only [nE]; omega
    have hbE_pos : 0 < bBitsE := Nat.pos_of_ne_zero fun h => by
      have h0 : nE * bBitsE = 0 := by rw [h, Nat.mul_zero]
      omega
    have he_lt : (k.val - bBitsS) / bBitsE < nE :=
      Nat.div_lt_of_lt_mul (hk_rem.trans_eq (Nat.mul_comm nE bBitsE))
    have hj_lt : (k.val - bBitsS) % bBitsE < bBitsE := Nat.mod_lt _ hbE_pos
    have hbit := (hE_good ⟨_, he_lt⟩).2 ⟨_, hj_lt⟩
    dsimp only at hbit
    have hdm := Nat.div_add_mod' (k.val - bBitsS) bBitsE
    rwa [show cp + γ.val * (bBitsS + Fintype.card N.E * bBitsE) + bBitsS +
        (k.val - bBitsS) / bBitsE * bBitsE + (k.val - bBitsS) % bBitsE =
        cp + γ.val * (bBitsS + Fintype.card N.E * bBitsE) + k.val by omega] at hbit

lemma evalRStmt_hBuildSubstPass1Iter_reject {N : WireNetworkSpec} {H' : ℝ}
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (S_rn : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S_rn)
    {Γ : Type} {numΓ : ℕ} (cΓ : Fin numΓ ≃ Γ) (a : (γ : Γ) → N.I → ℕ)
    {maxA maxWc bBitsS bBitsE cp ce : ℕ} (haLe : ∀ γ i, a γ i ≤ maxA)
    {libOff basePtr planPtr planEnd wdArr progArr sBase locBase : ℕ}
    (m : SeqMachine) (r rem : ℕ)
    (hBase300 : 300 ≤ basePtr)
    (hBaseWd : basePtr + (s1StaticWords S_rn E libOff basePtr).length ≤ wdArr)
    (h300_pl : 300 ≤ planPtr) (hPlEnd : planPtr + 12 ≤ planEnd)
    (hAArr : 300 ≤ m.workMem (planPtr + 8) ∧
      m.workMem (planPtr + 8) + numΓ * Fintype.card N.I ≤ planEnd)
    (hPlDisj : planEnd ≤ wdArr) (hWdEnd : wdArr + numΓ * Fintype.card N.E ≤ progArr)
    (hPrEnd : progArr + 4 * (numΓ * Fintype.card N.V) ≤ sBase)
    (hSEnd : sBase + numΓ * Fintype.card N.E ≤ locBase)
    (hLocEnd : locBase + numΓ * Fintype.card N.V * s1FrameSize N E.P < 2 ^ w)
    (hPl3 : m.workMem (planPtr + 3) = bBitsS)
    (hPl4 : m.workMem (planPtr + 4) = bBitsE)
    (hAArrEq : ∀ (γ' : Fin numΓ) (i : Fin (Fintype.card N.I)),
      m.workMem (m.workMem (planPtr + 8) + γ'.val * Fintype.card N.I + i.val) =
        a (cΓ γ') ((iIdx N).symm i))
    (hEO : S1EmitOK S_rn E libOff w maxA maxWc)
    (hS1 : S1MemOK S_rn E libOff basePtr m.workMem)
    (hbS_w : bBitsS ≤ w) (hbE_w : bBitsE ≤ w)
    (hwm : ∀ x, m.workMem x < 2 ^ w) (hp : m.padded = false) (hh : m.halted = none)
    (hz : m.regs rZeroReg = 0)
    (hTbl : m.workMem dvTblPtr = basePtr) (hW : m.workMem dvW = w)
    (hPl : m.workMem dvPlanPtr = planPtr) (hWA : m.workMem dvSubstWdArr = wdArr)
    (hCE : m.workMem dvChoiceEnd = ce) (hce_w : ce + 1 < 2 ^ w)
    (γ : Fin numΓ) (hGam : m.workMem dvStageM = γ.val)
    (hCP : m.workMem dvChoicePtr = cp + γ.val * (bBitsS + Fintype.card N.E * bBitsE))
    (hcp300 : 300 ≤ cp) (hcp_le : cp + γ.val * (bBitsS + Fintype.card N.E * bBitsE) ≤ ce)
    (hce_wd : ce ≤ wdArr)
    (hCur : m.workMem dvSubstCurOff = sBase + γ.val * Fintype.card N.E)
    (hBad : ¬ substIterGood S_rn E cΓ a m.workMem cp ce bBitsS bBitsE γ)
    (hrem : buildSubstPass1IterCost S_rn E bBitsS bBitsE w ≤ rem)
    (hpc : m.pc + 5 * (compileMemStmt w hBuildSubstPass1Iter).instrCount < 2 ^ w) :
    evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w hBuildSubstPass1Iter) m r rem =
      none := by
  let nI := Fintype.card N.I; let nE := Fintype.card N.E
  let stepBits := bBitsS + nE * bBitsE
  let cpG := cp + γ.val * stepBits
  let sPtr := sBase + γ.val * nE
  let aPtr := m.workMem (planPtr + 8) + γ.val * nI
  have h512 := sp1_512 hw
  have h300_w : 300 ≤ 2 ^ w := le_trans (by decide) h512
  have hHdr := sp1_s1Hdr_le S_rn E libOff basePtr
  have hbni_wd : basePtr + s1OffNI < wdArr := by dsimp only [s1OffNI, s1HdrSize] at hHdr ⊢; omega
  have hbne_wd : basePtr + s1OffNE < wdArr := by dsimp only [s1OffNE, s1HdrSize] at hHdr ⊢; omega
  have hnI_half : nI < 2 ^ (w - 1) := by have := hEO.small_lt; dsimp only [nI]; omega
  have hnE_half : nE < 2 ^ (w - 1) := by have := hEO.small_lt; dsimp only [nE]; omega
  have hgnI : γ.val * nI + nI ≤ numΓ * nI := by
    have := sp1_succ_mul_le (n := nI) γ.isLt; rwa [Nat.add_mul, Nat.one_mul] at this
  have hgnE : γ.val * nE + nE ≤ numΓ * nE := by
    have := sp1_succ_mul_le (n := nE) γ.isLt; rwa [Nat.add_mul, Nat.one_mul] at this
  have ha_pl : aPtr + nI ≤ planEnd := by dsimp only [aPtr, nI] at hgnI ⊢; omega
  have hwd_s : wdArr + γ.val * nE + nE ≤ sPtr := by dsimp only [sPtr, nE] at hgnE ⊢; omega
  have hs_loc : sPtr + nE ≤ locBase := by dsimp only [sPtr, nE] at hgnE ⊢; omega
  have hwd_pr : wdArr ≤ progArr := le_trans (Nat.le_add_right _ _) hWdEnd
  have hpr_sb : progArr ≤ sBase := le_trans (Nat.le_add_right _ _) hPrEnd
  have hsb_s : sBase ≤ sPtr := Nat.le_add_right _ _
  have hsb_loc : sBase ≤ locBase := le_trans (Nat.le_add_right _ _) hSEnd
  have hloc_w : locBase < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hLocEnd
  have hwd_w : wdArr < 2 ^ w := lt_of_le_of_lt (le_trans hwd_pr (le_trans hpr_sb hsb_loc)) hloc_w
  have hcpG300 : 300 ≤ cpG := sp1_ge300_add hcp300
  have ha300 : 300 ≤ aPtr := sp1_ge300_add hAArr.1
  have hwd300 : 300 ≤ wdArr := le_trans hBase300 (le_trans (Nat.le_add_right _ _) hBaseWd)
  have hs300 : 300 ≤ sPtr := le_trans hwd300 (le_trans hwd_pr (le_trans hpr_sb hsb_s))
  have hBaseW : basePtr + (s1StaticWords S_rn E libOff basePtr).length < 2 ^ w :=
    lt_of_le_of_lt hBaseWd hwd_w
  have ha_wd : aPtr + nI ≤ wdArr := le_trans ha_pl hPlDisj
  have haW : aPtr + nI < 2 ^ w := lt_of_le_of_lt ha_wd hwd_w
  have hsW : sPtr + nE < 2 ^ w := lt_of_le_of_lt hs_loc hloc_w
  have hpl_lt : ∀ k, k < 12 → planPtr + k < wdArr := fun k hk =>
    lt_of_lt_of_le (Nat.add_lt_add_left hk planPtr) (le_trans hPlEnd hPlDisj)
  let c1 := readChoiceCost 114 bBitsS
  let c2 := 350 + nE * ((readChoiceCost 114 bBitsE + 100 * w + 900) + 174)
  let c3 := 600 + 100 * w
  let c4 := s1CheckCost nI nE w
  have hrem0 : c1 + (c2 + (c3 + c4)) ≤ rem := by
    refine le_trans ?_ hrem
    dsimp only [c1, c2, c3, c4, buildSubstPass1IterCost, nI, nE]; omega
  let s0 := hReadChoiceBitsLE (eLoad (eAdd (eV dvPlanPtr) (eC 3))) dvValS
  let s1 := hForRange dvQ dvQBnd (eC 0) (eLoad (eAdd (eV dvTblPtr) (eC s1OffNE))) sp1EBody
  let s3 := hAssign dvS1ValS (eV dvValS)
  let s4 := hAssign dvS1SPtr (eV dvSubstCurOff)
  let s5 := hAssign dvS1APtr (eAdd (eLoad (eAdd (eV dvPlanPtr) (eC 8)))
    (eMul (eV dvStageM) (eLoad (eAdd (eV dvTblPtr) (eC s1OffNI)))))
  let postRest : List MemStmt :=
    [ hS1FindDetGI, hS1ComputeCntWidth,
      hForRange dvRoundK dvS0Flag (eC 0) (eLoad (eAdd (eV dvTblPtr) (eC s1OffNV))) sp1VBody,
      hAssign dvSubstCurOff (eAdd (eV dvSubstCurOff) (eLoad (eAdd (eV dvTblPtr) (eC s1OffNE)))) ]
  let postList : List MemStmt := hS1CheckBoxAdmitted :: postRest
  have hItEq : hBuildSubstPass1Iter = mSeqList (s0 :: s1 :: s3 :: s4 :: s5 :: postList) := rfl
  have hsAll : (mSeqList (s0 :: s1 :: s3 :: s4 :: s5 :: postList)).AllSlotsLt (2 ^ w) :=
    hItEq ▸ hBuildSubstPass1Iter_allSlotsLt w (le_trans (by decide) h512) h300_w
  rw [hItEq] at hpc ⊢
  have hrc1C : hExprCost w (eLoad (eAdd (eV dvPlanPtr) (eC 3))) = 114 := rfl
  have hbSE_ok := sp1_ld_plan_ok (w := w) (R := R) (A := A) (Dc := Dc) (dstSlot := dvValS)
    (by decide) (by decide) h300_pl (lt_trans (hpl_lt 3 (by decide)) hwd_w) hPl hPl3
  by_cases hSBad : ce < cpG + bBitsS ∨ ∃ j : Fin bBitsS, 2 ≤ m.workMem (cpG + j.val)
  · refine sp1_reject_mSeqList_head _ _ m r rem ?_
    exact hReject_hReadChoiceBitsLE hw (eLoad (eAdd (eV dvPlanPtr) (eC 3))) dvValS
      (by decide) (by decide) (by decide) (sp1_vi h300_w (by decide))
      m r rem cpG ce bBitsS hwm hp hh hz hCP hCE hcpG300 hce_w hcp_le hbS_w hbSE_ok hSBad
      (by rw [hrc1C]; exact le_trans (Nat.le_add_right _ _) hrem0) (sp1_pc_head _ _ hpc)
  · push Not at hSBad
    rcases hSBad with ⟨hS_fit, hS_bits⟩
    let valS := decodeLEBits m.workMem cpG bBitsS
    obtain ⟨w1, r1, e1, hr1, hv1_cp, hv1_vs, fr1⟩ :=
      evalMemStmt_hReadChoiceBitsLE (R := R) (A := A) (u := u) (Dc := Dc) hw
        (eLoad (eAdd (eV dvPlanPtr) (eC 3))) dvValS (by decide) (by decide) (by decide)
        (sp1_vi h300_w (by decide)) m.workMem m.outMem rem cpG ce bBitsS hwm hCP hCE
        hcpG300 hce_w hcp_le hbS_w hS_fit hbSE_ok hS_bits
        (by rw [hrc1C]; exact le_trans (Nat.le_add_right _ _) hrem0)
    rw [hrc1C] at hr1
    have hv1_vs' : w1 dvValS = valS := hv1_vs
    have hw1 := (evalMemStmt_props w R A u Dc (by omega) rem _ m.workMem m.outMem w1 m.outMem
      r1 e1 hwm).2
    have h1_300 : ∀ x, 300 ≤ x → w1 x = m.workMem x := fun x hx =>
      fr1 x (sp1_ge32 hx) (sp1_not_mem_300 sp1RcS_lt300 hx)
    have hrem1 := sp1_rem_step hrem0 hr1
    have h1_ce : w1 dvChoiceEnd = ce := (fr1 _ (by decide) (by decide)).trans hCE
    have h1_cur : w1 dvSubstCurOff = sPtr := (fr1 _ (by decide) (by decide)).trans hCur
    have h1_wa : w1 dvSubstWdArr = wdArr := (fr1 _ (by decide) (by decide)).trans hWA
    have h1_gm : w1 dvStageM = γ.val := (fr1 _ (by decide) (by decide)).trans hGam
    have h1_tbl : w1 dvTblPtr = basePtr := (fr1 _ (by decide) (by decide)).trans hTbl
    have h1_pl : w1 dvPlanPtr = planPtr := (fr1 _ (by decide) (by decide)).trans hPl
    have h1_p4 : w1 (planPtr + 4) = bBitsE := (h1_300 _ (sp1_ge300_add h300_pl)).trans hPl4
    have h1_ne : w1 (basePtr + s1OffNE) = nE :=
      (h1_300 _ (sp1_ge300_add hBase300)).trans hS1.hdr_nE
    by_cases hEBad : ∃ e : Fin nE, ¬ (cpG + bBitsS + (e.val + 1) * bBitsE ≤ ce ∧
        ∀ j : Fin bBitsE, w1 (cpG + bBitsS + e.val * bBitsE + j.val) < 2)
    · have hs0_lt := ((hAllSlotsLt_mSeqList_append [s0] (s1 :: s3 :: s4 :: s5 :: postList)
        (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)).mp hsAll).1
      refine hReject_mSeqList_append_right (by omega) [s0] (s1 :: s3 :: s4 :: s5 :: postList)
        (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hs0_lt m r rem hwm hp hh hz hpc e1 ?_
      intro m1 r1' rem1 hp1 hh1 hz1 hpc1 hwm1 _ hr1_le _
      refine sp1_reject_mSeqList_head _ _ m1 r1' rem1 ?_
      exact sp1_eLoop_reject (nE := nE) hw m1 r1' rem1 (hwm1.symm ▸ hw1) hp1 hh1 hz1
        (hwm1.symm ▸ hv1_cp) (hwm1.symm ▸ h1_ce) (hwm1.symm ▸ h1_cur) (hwm1.symm ▸ h1_wa)
        (hwm1.symm ▸ h1_gm) (hwm1.symm ▸ h1_tbl) (hwm1.symm ▸ h1_pl) (hwm1.symm ▸ hv1_vs')
        (hwm1.symm ▸ h1_p4) (hwm1.symm ▸ h1_ne) (sp1_ge300_add hcpG300) hS_fit hce_w hce_wd
        hbE_w h300_pl (hpl_lt 4 (by decide)) hBase300 hbne_wd hwd_s hsW hnE_half
        (hwm1.symm ▸ hEBad)
        (le_trans (le_trans (Nat.le_add_right _ _) hrem1) hr1_le)
        (sp1_pc_after_append [s0] s1 (s3 :: s4 :: s5 :: postList) (List.cons_ne_nil _ _) hpc hpc1)
    · push Not at hEBad
      obtain ⟨w2, r2, e2, hr2, hw2, _, h2_es, fr2⟩ :=
        sp1_eLoop_run (R := R) (A := A) (u := u) (Dc := Dc) (om := m.outMem)
          (nE := nE) (r1 := r1) hw hw1 hv1_cp h1_ce h1_cur h1_wa h1_gm h1_tbl h1_pl hv1_vs'
          h1_p4 h1_ne (sp1_ge300_add hcpG300) hce_w hce_wd hbE_w h300_pl (hpl_lt 4 (by decide))
          hBase300 hbne_wd hwd_s hsW hnE_half hEBad (le_trans (Nat.le_add_right _ _) hrem1)
      have hrem2 := sp1_rem_step hrem1 hr2
      have h2_slot : ∀ s, 32 ≤ s → s < 300 → s ∉ sp1ELoopClobs → w2 s = w1 s := fun s h1 h2 hn =>
        fr2 s h1 hn (Or.inl (sp1_lt_300 (sp1_ge300_add hwd300) h2))
          (Or.inl (sp1_lt_300 hs300 h2))
      have h2_lt_wd : ∀ x, 300 ≤ x → x < wdArr → w2 x = m.workMem x := fun x h1 h2 =>
        (fr2 x (sp1_ge32 h1) (sp1_not_mem_300 sp1ELoop_lt300 h1)
          (Or.inl (lt_of_lt_of_le h2 (Nat.le_add_right _ _)))
          (Or.inl (lt_of_lt_of_le h2
            (le_trans hwd_pr (le_trans hpr_sb hsb_s))))).trans (h1_300 x h1)
      have h2_tbl : w2 dvTblPtr = basePtr :=
        (h2_slot _ (by decide) (by decide) (by decide)).trans h1_tbl
      obtain ⟨w5, r5, e35, _, hr5, hw5, h5_vs, h5_sp, h5_ap, fr5⟩ :=
        sp1_iter_setup3 (R := R) (A := A) (u := u) (Dc := Dc) (om := m.outMem)
          (nI := nI) (r2 := r2) hw hw2
          ((h2_slot _ (by decide) (by decide) (by decide)).trans hv1_vs')
          ((h2_slot _ (by decide) (by decide) (by decide)).trans h1_cur)
          ((h2_slot _ (by decide) (by decide) (by decide)).trans h1_pl)
          ((h2_slot _ (by decide) (by decide) (by decide)).trans h1_gm) h2_tbl
          h300_pl (lt_trans (hpl_lt 8 (by decide)) hwd_w)
          (h2_lt_wd _ (sp1_ge300_add h300_pl) (hpl_lt 8 (by decide)))
          hBase300 (lt_trans hbni_wd hwd_w)
          ((h2_lt_wd _ (sp1_ge300_add hBase300) hbni_wd).trans hS1.hdr_nI)
          hnI_half (lt_of_le_of_lt (Nat.le_add_right aPtr nI) haW)
          (le_trans (Nat.le_add_right _ _) hrem2)
      have hrem5 := sp1_rem_step hrem2 hr5
      let preList : List MemStmt := [s0, s1, s3, s4, s5]
      have hev_pre : evalMemStmt w R A u Dc (mSeqList preList) m.workMem m.outMem rem =
          some (w5, m.outMem, r5) :=
        hMemStmt_seq_eq (by omega) hwm e1 (hMemStmt_seq_eq (by omega) hw1 e2 e35)
      have hpre_lt := ((hAllSlotsLt_mSeqList_append preList postList
        (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)).mp hsAll).1
      refine hReject_mSeqList_append_right (by omega) preList postList
        (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hpre_lt m r rem hwm hp hh hz hpc hev_pre ?_
      intro m5 r5' rem5 hp5 hh5 hz5 hpc5 hwm5 _ hr5_le _
      have h5_300 : ∀ x, 300 ≤ x → w5 x = w2 x := fun x hx =>
        fr5 x (sp1_ge32 hx) (sp1_not_mem_300 sp1Setup3_lt300 hx)
      have h5_s1 := s1MemOK_of_frame hS1 fun x hx1 hx2 =>
        (h5_300 x (le_trans hBase300 hx1)).trans
          (h2_lt_wd x (le_trans hBase300 hx1) (lt_of_lt_of_le hx2 hBaseWd))
      have h5_a : ∀ i : Fin nI, w5 (aPtr + i.val) = a (cΓ γ) ((iIdx N).symm i) := fun i =>
        (h5_300 _ (sp1_ge300_add ha300)).trans
          ((h2_lt_wd _ (sp1_ge300_add ha300)
            (lt_of_lt_of_le (Nat.add_lt_add_left i.isLt aPtr) ha_wd)).trans (hAArrEq γ i))
      let valSepN : N.E → ℕ := fun e =>
        decodeLEBits m.workMem (cpG + bBitsS + (eIdx N e).val * bBitsE) bBitsE
      have h5_s : ∀ e : Fin nE, w5 (sPtr + e.val) = valSepN ((eIdx N).symm e) := fun e => by
        rw [h5_300 _ (sp1_ge300_add hs300), (h2_es e).1]
        dsimp only [valSepN]; rw [Equiv.apply_symm_apply]
        exact Finset.sum_congr rfl fun j _ => by
          rw [h1_300 _ (sp1_ge300_add (sp1_ge300_add (sp1_ge300_add hcpG300)))]
      have hE_good0 : ∀ e : Fin nE, cpG + bBitsS + (e.val + 1) * bBitsE ≤ ce ∧
          ∀ j : Fin bBitsE, m.workMem (cpG + bBitsS + e.val * bBitsE + j.val) < 2 := fun e =>
        ⟨(hEBad e).1, fun j => by
          rw [← h1_300 _ (sp1_ge300_add (sp1_ge300_add (sp1_ge300_add hcpG300)))]
          exact (hEBad e).2 j⟩
      have h5_bad := sp1_iter_not_adm S_rn E cΓ a γ hBad hS_fit hS_bits hE_good0
      have h5_tbl : w5 dvTblPtr = basePtr := (fr5 _ (by decide) (by decide)).trans h2_tbl
      have h5_w : w5 dvW = w := (fr5 _ (by decide) (by decide)).trans
        ((h2_slot _ (by decide) (by decide) (by decide)).trans
          ((fr1 _ (by decide) (by decide)).trans hW))
      refine sp1_reject_mSeqList_head _ _ m5 r5' rem5 ?_
      exact evalRStmt_hS1CheckBoxAdmitted_reject S_rn E (by omega)
        (le_trans (by decide) h512) (le_trans (by decide) hBase300)
        (le_trans (by decide) ha300) (le_trans (by decide) hs300)
        hBaseW haW hsW hEO.arith (hwm5.symm ▸ hw5) hp5 hh5 hz5
        (hwm5.symm ▸ h5_s1) (hwm5.symm ▸ h5_tbl) (hwm5.symm ▸ h5_ap) (hwm5.symm ▸ h5_sp)
        valS (hwm5.symm ▸ h5_vs) (hwm5.symm ▸ h5_w) (a (cΓ γ)) (haLe (cΓ γ))
        (hwm5.symm ▸ h5_a) valSepN (hwm5.symm ▸ h5_s) h5_bad
        (le_trans hrem5 hr5_le)
        (sp1_pc_after_append preList hS1CheckBoxAdmitted postRest (List.cons_ne_nil _ _) hpc hpc5)

/-! ##### `hBuildSubstPass1` prologue, loop invariant, correctness, and rejection -/

private abbrev sp1ProlClobs : List ℕ :=
  [dvSubstWdArr, dvSubstProgArr, dvSubstCurOff, dvSubstLocPtr]

private lemma sp1Prol_lt300 : ∀ y ∈ sp1ProlClobs, y < 300 := sp1_all_lt300 (by decide)
private lemma sp1Prol_sub_all : ∀ y ∈ sp1ProlClobs, y ∈ buildSubstPass1Clobs :=
  sp1_all_sub (by decide)

private lemma sp1_a_add_mul_ld {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s c rem : ℕ) {a planPtr basePtr numG nX : ℕ}
    (hs : 32 ≤ s ∧ s < 300) (hwm : ∀ x, wm x < 2 ^ w)
    (ha : wm s = a) (hpl : wm dvPlanPtr = planPtr) (htbl : wm dvTblPtr = basePtr)
    (hp32 : 32 ≤ planPtr) (hp1w : planPtr + 1 < 2 ^ w) (hng : wm (planPtr + 1) = numG)
    (hb32 : 32 ≤ basePtr) (hbcw : basePtr + c < 2 ^ w) (hnx : wm (basePtr + c) = nX)
    (hnx_half : nX < 2 ^ (w - 1)) (hlt : a + numG * nX < 2 ^ w)
    (hrem : 66 * w + 390 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (hAssign dst (eAdd (eV s) (eMul (eLoad (eAdd (eV dvPlanPtr) (eC 1)))
          (eLoad (eAdd (eV dvTblPtr) (eC c)))))) wm om rem = some (wm', om, rem') ∧
      rem - (66 * w + 390) ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧
      wm' dst = a + numG * nX ∧
      (∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have h512 := sp1_512 hw
  obtain ⟨hl1, he1⟩ := sp1_ld_add_c (w := w) (R := R) (A := A) (Dc := Dc) hpl hp32 hp1w hng
  obtain ⟨hl2, he2⟩ := sp1_ld_add_c (w := w) (R := R) (A := A) (Dc := Dc) htbl hb32 hbcw hnx
  have hev := evalHExpr_add (sp1_ev_var ha)
    (evalHExpr_mul he1 he2 (lt_of_le_of_lt (Nat.le_add_left _ _) hlt) hnx_half) hlt
  have hceq : hExprCost w (eAdd (eV s) (eMul (eLoad (eAdd (eV dvPlanPtr) (eC 1)))
      (eLoad (eAdd (eV dvTblPtr) (eC c))))) + 24 = 66 * w + 390 := by
    dsimp only [hExprCost]; ring
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ := hDoAssign (R := R) (A := A) (u := u) (Dc := Dc)
    (dst := dst)
    (e := eAdd (eV s) (eMul (eLoad (eAdd (eV dvPlanPtr) (eC 1)))
      (eLoad (eAdd (eV dvTblPtr) (eC c)))))
    (om := om) (rem := rem) (by omega) (by simp [HExpr.depth])
    ⟨⟨hs.1, by omega⟩, ⟨⟨sp1_dv300 h512, trivial⟩, ⟨sp1_dv300 h512, trivial⟩⟩⟩
    hwm ⟨trivial, ⟨hl1, hl2⟩⟩ hev (hceq.symm ▸ hrem)
  exact ⟨wm', rem', he, hceq ▸ hr, hw', hv, hf⟩

private lemma sp1_a_add_4mul_ld {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (rem : ℕ) {progArr planPtr basePtr numG nV : ℕ}
    (hwm : ∀ x, wm x < 2 ^ w)
    (hpa : wm dvSubstProgArr = progArr) (hpl : wm dvPlanPtr = planPtr)
    (htbl : wm dvTblPtr = basePtr)
    (hp32 : 32 ≤ planPtr) (hp1w : planPtr + 1 < 2 ^ w) (hng : wm (planPtr + 1) = numG)
    (hb32 : 32 ≤ basePtr) (hbnv : basePtr + s1OffNV < 2 ^ w)
    (hnv : wm (basePtr + s1OffNV) = nV)
    (hnv_half : nV < 2 ^ (w - 1)) (hgnv_half : numG * nV < 2 ^ (w - 1))
    (hlt : progArr + 4 * (numG * nV) < 2 ^ w) (hrem : 132 * w + 480 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (hAssign dvSubstCurOff (eAdd (eV dvSubstProgArr) (eMul (eC 4)
          (eMul (eLoad (eAdd (eV dvPlanPtr) (eC 1)))
            (eLoad (eAdd (eV dvTblPtr) (eC s1OffNV))))))) wm om rem = some (wm', om, rem') ∧
      rem - (132 * w + 480) ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧
      wm' dvSubstCurOff = progArr + 4 * (numG * nV) ∧
      (∀ x, 32 ≤ x → x ≠ dvSubstCurOff → wm' x = wm x) := by
  have h512 := sp1_512 hw
  have h300 : 300 ≤ 2 ^ w := le_trans (by decide) h512
  obtain ⟨hl1, he1⟩ := sp1_ld_add_c (w := w) (R := R) (A := A) (Dc := Dc) hpl hp32 hp1w hng
  obtain ⟨hl2, he2⟩ := sp1_ld_add_c (w := w) (R := R) (A := A) (Dc := Dc) htbl hb32 hbnv hnv
  have h4lt : 4 * (numG * nV) < 2 ^ w := lt_of_le_of_lt (Nat.le_add_left _ _) hlt
  have hgnv_lt : numG * nV < 2 ^ w := by omega
  have hev := evalHExpr_add (sp1_ev_var hpa)
    (evalHExpr_mul (evalHExpr_const (by omega : 4 < 2 ^ w))
      (evalHExpr_mul he1 he2 hgnv_lt hnv_half) h4lt hgnv_half) hlt
  have hceq : hExprCost w (eAdd (eV dvSubstProgArr) (eMul (eC 4)
      (eMul (eLoad (eAdd (eV dvPlanPtr) (eC 1)))
        (eLoad (eAdd (eV dvTblPtr) (eC s1OffNV)))))) + 24 = 132 * w + 480 := by
    dsimp only [hExprCost]; ring
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ := hDoAssign (R := R) (A := A) (u := u) (Dc := Dc)
    (dst := dvSubstCurOff)
    (e := eAdd (eV dvSubstProgArr) (eMul (eC 4)
      (eMul (eLoad (eAdd (eV dvPlanPtr) (eC 1)))
        (eLoad (eAdd (eV dvTblPtr) (eC s1OffNV))))))
    (om := om) (rem := rem) (by omega) (by decide) (sp1_vi h300 (by decide))
    hwm ⟨trivial, ⟨trivial, ⟨hl1, hl2⟩⟩⟩ hev (hceq.symm ▸ hrem)
  exact ⟨wm', rem', he, hceq ▸ hr, hw', hv, hf⟩

private lemma sp1_pass1_prologue {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (rem : ℕ) {hpInit planPtr basePtr numG nE nV : ℕ}
    (hwm : ∀ x, wm x < 2 ^ w)
    (hHp : wm dvHeap = hpInit) (hPl : wm dvPlanPtr = planPtr) (hTbl : wm dvTblPtr = basePtr)
    (hp300 : 300 ≤ planPtr) (hp1w : planPtr + 1 < 2 ^ w) (hPl1 : wm (planPtr + 1) = numG)
    (hb300 : 300 ≤ basePtr) (hbne : basePtr + s1OffNE < 2 ^ w)
    (hbnv : basePtr + s1OffNV < 2 ^ w)
    (hne : wm (basePtr + s1OffNE) = nE) (hnv : wm (basePtr + s1OffNV) = nV)
    (hne_half : nE < 2 ^ (w - 1)) (hnv_half : nV < 2 ^ (w - 1))
    (hgnv_half : numG * nV < 2 ^ (w - 1))
    (hloc_w : hpInit + numG * nE + 4 * (numG * nV) + numG * nE < 2 ^ w)
    (hrem : 264 * w + 1308 ≤ rem) :
    let s0 := hAssign dvSubstWdArr (eV dvHeap)
    let s1 := hAssign dvSubstProgArr (eAdd (eV dvHeap)
      (eMul (eLoad (eAdd (eV dvPlanPtr) (eC 1))) (eLoad (eAdd (eV dvTblPtr) (eC s1OffNE)))))
    let s2 := hAssign dvSubstCurOff (eAdd (eV dvSubstProgArr) (eMul (eC 4)
      (eMul (eLoad (eAdd (eV dvPlanPtr) (eC 1))) (eLoad (eAdd (eV dvTblPtr) (eC s1OffNV))))))
    let s3 := hAssign dvSubstLocPtr (eAdd (eV dvSubstCurOff)
      (eMul (eLoad (eAdd (eV dvPlanPtr) (eC 1))) (eLoad (eAdd (eV dvTblPtr) (eC s1OffNE)))))
    let progArr := hpInit + numG * nE
    let sBase := progArr + 4 * (numG * nV)
    let locBase := sBase + numG * nE
    ∃ w4 r4,
      evalMemStmt w R A u Dc (mSeqList [s0, s1, s2, s3]) wm om rem = some (w4, om, r4) ∧
      (∀ t wF rF, evalMemStmt w R A u Dc t w4 om r4 = some (wF, om, rF) →
        evalMemStmt w R A u Dc (.seq s0 (.seq s1 (.seq s2 (.seq s3 t)))) wm om rem =
          some (wF, om, rF)) ∧
      rem - (264 * w + 1308) ≤ r4 ∧ (∀ x, w4 x < 2 ^ w) ∧
      w4 dvSubstWdArr = hpInit ∧ w4 dvSubstProgArr = progArr ∧
      w4 dvSubstCurOff = sBase ∧ w4 dvSubstLocPtr = locBase ∧
      (∀ x, 32 ≤ x → x ∉ sp1ProlClobs → w4 x = wm x) := by
  intro s0 s1 s2 s3 progArr sBase locBase
  have hc0 : 48 + ((66 * w + 390) + ((132 * w + 480) + (66 * w + 390))) = 264 * w + 1308 := by
    ring
  have hrem0 : 48 + ((66 * w + 390) + ((132 * w + 480) + (66 * w + 390))) ≤ rem :=
    hc0.symm ▸ hrem
  have hsb_w : sBase < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hloc_w
  have hpr_w : progArr < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hsb_w
  have hp1_300 : 300 ≤ planPtr + 1 := sp1_ge300_add hp300
  have hbne_300 : 300 ≤ basePtr + s1OffNE := sp1_ge300_add hb300
  have hbnv_300 : 300 ≤ basePtr + s1OffNV := sp1_ge300_add hb300
  obtain ⟨w1, r1, e1, hr1, hw1, hv1, fr1⟩ :=
    sp1_a_var (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvSubstWdArr dvHeap rem
      (by decide) hwm hHp (le_trans (Nat.le_add_right _ _) hrem0)
  have hrem1 := sp1_rem_step hrem0 hr1
  have h1_pl := (fr1 _ (by decide) (by decide)).trans hPl
  have h1_tbl := (fr1 _ (by decide) (by decide)).trans hTbl
  have h1_p1 := (fr1 _ (sp1_ge32 hp1_300) (sp1_300_ne hp1_300)).trans hPl1
  have h1_ne := (fr1 _ (sp1_ge32 hbne_300) (sp1_300_ne hbne_300)).trans hne
  have h1_nv := (fr1 _ (sp1_ge32 hbnv_300) (sp1_300_ne hbnv_300)).trans hnv
  obtain ⟨w2, r2, e2, hr2, hw2, hv2, fr2⟩ :=
    sp1_a_add_mul_ld (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw
      dvSubstProgArr dvHeap s1OffNE r1 (by decide) hw1
      ((fr1 _ (by decide) (by decide)).trans hHp) h1_pl h1_tbl
      (sp1_ge32 hp300) hp1w h1_p1 (sp1_ge32 hb300) hbne h1_ne hne_half hpr_w
      (le_trans (Nat.le_add_right _ _) hrem1)
  have hrem2 := sp1_rem_step hrem1 hr2
  have h2_pl := (fr2 _ (by decide) (by decide)).trans h1_pl
  have h2_tbl := (fr2 _ (by decide) (by decide)).trans h1_tbl
  have h2_p1 := (fr2 _ (sp1_ge32 hp1_300) (sp1_300_ne hp1_300)).trans h1_p1
  have h2_ne := (fr2 _ (sp1_ge32 hbne_300) (sp1_300_ne hbne_300)).trans h1_ne
  have h2_nv := (fr2 _ (sp1_ge32 hbnv_300) (sp1_300_ne hbnv_300)).trans h1_nv
  obtain ⟨w3, r3, e3, hr3, hw3, hv3, fr3⟩ :=
    sp1_a_add_4mul_ld (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw r2 hw2
      hv2 h2_pl h2_tbl (sp1_ge32 hp300) hp1w h2_p1 (sp1_ge32 hb300) hbnv h2_nv
      hnv_half hgnv_half hsb_w (le_trans (Nat.le_add_right _ _) hrem2)
  have hrem3 := sp1_rem_step hrem2 hr3
  obtain ⟨w4, r4, e4, hr4, hw4, hv4, fr4⟩ :=
    sp1_a_add_mul_ld (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw
      dvSubstLocPtr dvSubstCurOff s1OffNE r3 (by decide) hw3 hv3
      ((fr3 _ (by decide) (by decide)).trans h2_pl)
      ((fr3 _ (by decide) (by decide)).trans h2_tbl)
      (sp1_ge32 hp300) hp1w ((fr3 _ (sp1_ge32 hp1_300) (sp1_300_ne hp1_300)).trans h2_p1)
      (sp1_ge32 hb300) hbne ((fr3 _ (sp1_ge32 hbne_300) (sp1_300_ne hbne_300)).trans h2_ne)
      hne_half hloc_w hrem3
  have hceq : 48 + (66 * w + 390) + (132 * w + 480) + (66 * w + 390) = 264 * w + 1308 := by ring
  refine ⟨w4, r4,
    hMemStmt_seq_eq (by omega) hwm e1 (hMemStmt_seq_eq (by omega) hw1 e2
      (hMemStmt_seq_eq (by omega) hw2 e3 e4)),
    fun _ _ _ ht => hMemStmt_seq_eq (by omega) hwm e1 (hMemStmt_seq_eq (by omega) hw1 e2
      (hMemStmt_seq_eq (by omega) hw2 e3 (hMemStmt_seq_eq (by omega) hw3 e4 ht))),
    sp1_rem_sub2 (sp1_rem_sub3 hr1 hr2 hr3 le_rfl) hr4 (le_of_eq hceq), hw4,
    (fr4 _ (by decide) (by decide)).trans ((fr3 _ (by decide) (by decide)).trans
      ((fr2 _ (by decide) (by decide)).trans hv1)),
    (fr4 _ (by decide) (by decide)).trans ((fr3 _ (by decide) (by decide)).trans hv2),
    (fr4 _ (by decide) (by decide)).trans hv3, hv4,
    fun x hx hn => (fr4 x hx (sp1_ne_of_not_mem (by decide) hn)).trans
      ((fr3 x hx (sp1_ne_of_not_mem (by decide) hn)).trans
        ((fr2 x hx (sp1_ne_of_not_mem (by decide) hn)).trans
          (fr1 x hx (sp1_ne_of_not_mem (by decide) hn))))⟩

private lemma sp1_pass1_cost_le (w loopC : ℕ) :
    (264 * w + 1308) + ((350 + loopC) + 48) ≤ 2200 + 400 * w + loopC := by
  have h : 264 * w ≤ 400 * w := Nat.mul_le_mul_right w (by decide)
  omega

private lemma sp1_pass1_cost_le' (w loopC : ℕ) :
    (264 * w + 1308) + (350 + loopC) + 48 ≤ 2200 + 400 * w + loopC := by
  have h := sp1_pass1_cost_le w loopC; omega

private lemma sp1_pass1_end_eq {N : WireNetworkSpec} {H' : ℝ}
    (S_rn : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S_rn)
    (hpInit numΓ : ℕ) :
    hpInit + numΓ * Fintype.card N.E + 4 * (numΓ * Fintype.card N.V) +
      numΓ * Fintype.card N.E + numΓ * Fintype.card N.V * s1FrameSize N E.P =
      hpInit + buildSubstPass1HeapSz S_rn E numΓ := by
  dsimp only [buildSubstPass1HeapSz]; ring

private lemma sp1_gnV_half {w hpInit a b c : ℕ} (hw : 9 ≤ w)
    (h : hpInit + a + 4 * b + a + c < 2 ^ w) : b < 2 ^ (w - 1) := by
  have hHalf := sp1_half_eq hw; omega

private lemma sp1_decodeSubstChoice_congr {wm1 wm2 : ℕ → ℕ}
    {cp ce bBitsS bBitsE nE g : ℕ}
    (hfr : ∀ x, cp ≤ x → x < ce → wm1 x = wm2 x)
    (hfit : cp + (g + 1) * (bBitsS + nE * bBitsE) ≤ ce) :
    decodeSubstChoice wm1 cp bBitsS bBitsE nE g =
      decodeSubstChoice wm2 cp bBitsS bBitsE nE g := by
  have hsb : cp + g * (bBitsS + nE * bBitsE) + bBitsS + nE * bBitsE ≤ ce := by
    rw [Nat.add_mul, Nat.one_mul] at hfit; omega
  have hdec : ∀ ptr len, cp ≤ ptr → ptr + len ≤ ce →
      decodeLEBits wm1 ptr len = decodeLEBits wm2 ptr len := fun ptr len h1 h2 =>
    Finset.sum_congr rfl fun j _ => by
      have hj := j.isLt; rw [hfr _ (by omega) (by omega)]
  refine Prod.ext (hdec _ _ (Nat.le_add_right _ _) (by omega)) (funext fun e => ?_)
  have he := sp1_succ_mul_le (n := bBitsE) e.isLt
  rw [Nat.add_mul, Nat.one_mul] at he
  exact hdec _ _ (by omega) (by omega)

private lemma sp1_substIterGood_congr {N : WireNetworkSpec} {H' : ℝ}
    {S_rn : ExactRatNormSpec N H'} {E : ExplicitS1Realization N H' S_rn}
    {Γ : Type} {numΓ : ℕ} {cΓ : Fin numΓ ≃ Γ} {a : (γ : Γ) → N.I → ℕ}
    {wm1 wm2 : ℕ → ℕ} {cp ce bBitsS bBitsE : ℕ} {γ : Fin numΓ}
    (hfr : ∀ x, cp ≤ x → x < ce → wm1 x = wm2 x)
    (hg : substIterGood S_rn E cΓ a wm1 cp ce bBitsS bBitsE γ) :
    substIterGood S_rn E cΓ a wm2 cp ce bBitsS bBitsE γ := by
  rcases hg with ⟨h1, h2, h3⟩
  have hdec := sp1_decodeSubstChoice_congr hfr h1
  refine ⟨h1, fun k => ?_, ?_⟩
  · have hk := k.isLt
    have hlt : cp + γ.val * (bBitsS + Fintype.card N.E * bBitsE) + k.val < ce := by
      have hmul := sp1_idx_mul_lt (Nat.lt_succ_self γ.val) hk
      rw [Nat.add_assoc]; exact lt_of_lt_of_le (Nat.add_lt_add_left hmul cp) h1
    rw [← hfr _ (by omega) hlt]; exact h2 k
  · dsimp only at h3 ⊢; rwa [← hdec]

private lemma sp1_aArr_frame {N : WireNetworkSpec} {Γ : Type} {numΓ : ℕ}
    {cΓ : Fin numΓ ≃ Γ} {a : (γ : Γ) → N.I → ℕ} {wm wm' : ℕ → ℕ}
    {planPtr planEnd hpInit : ℕ}
    (h300_pl : 300 ≤ planPtr) (hPlEnd : planPtr + 12 ≤ planEnd) (hPlDisj : planEnd ≤ hpInit)
    (hAArr : 300 ≤ wm (planPtr + 8) ∧ wm (planPtr + 8) + numΓ * Fintype.card N.I ≤ planEnd)
    (hAArrEq : ∀ (γ' : Fin numΓ) (i : Fin (Fintype.card N.I)),
      wm (wm (planPtr + 8) + γ'.val * Fintype.card N.I + i.val) = a (cΓ γ') ((iIdx N).symm i))
    (hmem : ∀ x, 300 ≤ x → x < hpInit → wm' x = wm x) :
    (300 ≤ wm' (planPtr + 8) ∧ wm' (planPtr + 8) + numΓ * Fintype.card N.I ≤ planEnd) ∧
    (∀ (γ' : Fin numΓ) (i : Fin (Fintype.card N.I)),
      wm' (wm' (planPtr + 8) + γ'.val * Fintype.card N.I + i.val) =
        a (cΓ γ') ((iIdx N).symm i)) := by
  have hp8 : wm' (planPtr + 8) = wm (planPtr + 8) :=
    hmem _ (sp1_ge300_add h300_pl) (by omega)
  refine ⟨hp8.symm ▸ hAArr, fun γ' i => ?_⟩
  have hlt := sp1_idx_mul_lt γ'.isLt i.isLt
  rw [hp8, hmem _ (sp1_ge300_add (sp1_ge300_add hAArr.1)) (by omega)]
  exact hAArrEq γ' i

private def sp1P1Inv {N : WireNetworkSpec} {H' : ℝ}
    (S_rn : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S_rn)
    {Γ : Type} {numΓ : ℕ} (cΓ : Fin numΓ ≃ Γ) (a : (γ : Γ) → N.I → ℕ)
    (wm : ℕ → ℕ) (libOff hpInit cp bBitsS bBitsE : ℕ)
    (n : ℕ) (wm' : ℕ → ℕ) : Prop :=
  let nE := Fintype.card N.E; let nV := Fintype.card N.V
  let stepBits := bBitsS + nE * bBitsE
  let progArr := hpInit + numΓ * nE
  let sBase := progArr + 4 * (numΓ * nV)
  let locBase := sBase + numΓ * nE
  let pass1End := locBase + numΓ * nV * s1FrameSize N E.P
  n ≤ numΓ ∧ wm' dvStageN = numΓ ∧ wm' dvStageM = numΓ - n ∧ (0 < n → wm' dvStageM < numΓ) ∧
  wm' dvSubstWdArr = hpInit ∧ wm' dvSubstProgArr = progArr ∧
  wm' dvChoicePtr = cp + (numΓ - n) * stepBits ∧
  wm' dvSubstCurOff = sBase + (numΓ - n) * nE ∧
  wm' dvSubstLocPtr = locBase + (numΓ - n) * nV * s1FrameSize N E.P ∧
  (∀ (γ : Fin (numΓ - n)) (e : Fin nE),
    wm' (hpInit + γ.val * nE + e.val) =
      (decodeSubstChoice wm cp bBitsS bBitsE nE γ.val).1 +
        (decodeSubstChoice wm cp bBitsS bBitsE nE γ.val).2 e) ∧
  (∀ (γ : Fin (numΓ - n)) (v₀ : Fin nV),
    sp1VRowOK S_rn E libOff progArr locBase γ.val
      (a (cΓ ⟨γ.val, lt_of_lt_of_le γ.isLt (Nat.sub_le _ _)⟩))
      (decodeSubstChoice wm cp bBitsS bBitsE nE γ.val).1
      (fun e => (decodeSubstChoice wm cp bBitsS bBitsE nE γ.val).2 (eIdx N e)) wm' v₀) ∧
  (∀ x, 32 ≤ x → x ∉ buildSubstPass1Clobs → (x < hpInit ∨ pass1End ≤ x) → wm' x = wm x)

private lemma sp1_p1Inv_frame {N : WireNetworkSpec} {H' : ℝ}
    {S_rn : ExactRatNormSpec N H'} {E : ExplicitS1Realization N H' S_rn}
    {Γ : Type} {numΓ : ℕ} {cΓ : Fin numΓ ≃ Γ} {a : (γ : Γ) → N.I → ℕ}
    {wm : ℕ → ℕ} {libOff hpInit cp bBitsS bBitsE : ℕ} (hhp300 : 300 ≤ hpInit) :
    ∀ n wm₁ wm₂, (∀ x, 32 ≤ x → wm₁ x = wm₂ x) →
      sp1P1Inv S_rn E cΓ a wm libOff hpInit cp bBitsS bBitsE n wm₁ →
      sp1P1Inv S_rn E cΓ a wm libOff hpInit cp bBitsS bBitsE n wm₂ := by
  intro n wm₁ wm₂ hfr ⟨hnle, hb, hm, hl, hwa, hpa, hcp, hcur, hloc, hwd, hvs, hkp⟩
  have hpr300 : 300 ≤ hpInit + numΓ * Fintype.card N.E := sp1_ge300_add hhp300
  have hloc300 : 300 ≤ hpInit + numΓ * Fintype.card N.E + 4 * (numΓ * Fintype.card N.V) +
      numΓ * Fintype.card N.E := sp1_ge300_add (sp1_ge300_add hpr300)
  exact ⟨hnle, (hfr _ (by decide)).symm.trans hb, (hfr _ (by decide)).symm.trans hm,
    fun hn => (hfr dvStageM (by decide)).symm ▸ hl hn,
    (hfr _ (by decide)).symm.trans hwa, (hfr _ (by decide)).symm.trans hpa,
    (hfr _ (by decide)).symm.trans hcp, (hfr _ (by decide)).symm.trans hcur,
    (hfr _ (by decide)).symm.trans hloc,
    fun γ e => (hfr _ (sp1_ge32 (sp1_ge300_add (sp1_ge300_add hhp300)))).symm.trans (hwd γ e),
    fun γ v₀ => sp1_vRowOK_frame (hvs γ v₀)
      (fun _ _ => (hfr _ (sp1_ge32 (sp1_ge300_add (sp1_ge300_add hpr300)))).symm)
      (fun x hx1 _ => (hfr x (sp1_ge32 (le_trans (sp1_ge300_add hloc300) hx1))).symm),
    fun x hx hn hrg => (hfr x hx).symm.trans (hkp x hx hn hrg)⟩

private lemma sp1_p1Inv_init {N : WireNetworkSpec} {H' : ℝ}
    {S_rn : ExactRatNormSpec N H'} {E : ExplicitS1Realization N H' S_rn}
    {Γ : Type} {numΓ : ℕ} {cΓ : Fin numΓ ≃ Γ} {a : (γ : Γ) → N.I → ℕ}
    {wm w4 : ℕ → ℕ} {libOff hpInit cp bBitsS bBitsE : ℕ}
    (hwa : w4 dvSubstWdArr = hpInit)
    (hpa : w4 dvSubstProgArr = hpInit + numΓ * Fintype.card N.E)
    (hcur : w4 dvSubstCurOff = hpInit + numΓ * Fintype.card N.E + 4 * (numΓ * Fintype.card N.V))
    (hloc : w4 dvSubstLocPtr = hpInit + numΓ * Fintype.card N.E +
      4 * (numΓ * Fintype.card N.V) + numΓ * Fintype.card N.E)
    (hcp : wm dvChoicePtr = cp)
    (fr4 : ∀ x, 32 ≤ x → x ∉ sp1ProlClobs → w4 x = wm x) :
    ∀ wm2, (∀ x, 32 ≤ x → wm2 x =
        Function.update (Function.update w4 dvStageM 0) dvStageN numΓ x) →
      sp1P1Inv S_rn E cΓ a wm libOff hpInit cp bBitsS bBitsE (numΓ - 0) wm2 := by
  intro wm2 hinit
  have hget : ∀ s, 32 ≤ s → s ≠ dvStageN → s ≠ dvStageM → wm2 s = w4 s := fun s h1 h2 h3 => by
    rw [hinit s h1, Function.update_of_ne h2, Function.update_of_ne h3]
  have hm : wm2 dvStageM = 0 := by
    rw [hinit _ (by decide), Function.update_of_ne (by decide), Function.update_self]
  have hb : wm2 dvStageN = numΓ := by rw [hinit _ (by decide), Function.update_self]
  have hcp2 : wm2 dvChoicePtr = cp :=
    (hget _ (by decide) (by decide) (by decide)).trans ((fr4 _ (by decide) (by decide)).trans hcp)
  refine ⟨Nat.sub_le _ _, hb, by simpa using hm, fun hn => by omega,
    (hget _ (by decide) (by decide) (by decide)).trans hwa,
    (hget _ (by decide) (by decide) (by decide)).trans hpa,
    by simpa using hcp2,
    by simpa using (hget _ (by decide) (by decide) (by decide)).trans hcur,
    by simpa using (hget _ (by decide) (by decide) (by decide)).trans hloc,
    fun γ => absurd γ.isLt (by omega), fun γ => absurd γ.isLt (by omega),
    fun x hx hn _ => (hget x hx (sp1_ne_of_not_mem (by decide) hn)
      (sp1_ne_of_not_mem (by decide) hn)).trans (fr4 x hx (sp1_not_mem_sub sp1Prol_sub_all hn))⟩

private lemma sp1_p1Inv_step {N : WireNetworkSpec} {H' : ℝ}
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (S_rn : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S_rn)
    {Γ : Type} {numΓ : ℕ} (cΓ : Fin numΓ ≃ Γ) (a : (γ : Γ) → N.I → ℕ)
    {maxA maxWc bBitsS bBitsE cp ce kLim : ℕ} (haLe : ∀ γ i, a γ i ≤ maxA)
    {libOff basePtr planPtr planEnd hpInit : ℕ} {wm : ℕ → ℕ}
    (hkLim : kLim ≤ numΓ)
    (hBase300 : 300 ≤ basePtr)
    (hBaseInit : basePtr + (s1StaticWords S_rn E libOff basePtr).length ≤ hpInit)
    (h300_pl : 300 ≤ planPtr) (hPlEnd : planPtr + 12 ≤ planEnd)
    (hAArr : 300 ≤ wm (planPtr + 8) ∧ wm (planPtr + 8) + numΓ * Fintype.card N.I ≤ planEnd)
    (hPlDisj : planEnd ≤ hpInit)
    (hEndW : hpInit + numΓ * Fintype.card N.E + 4 * (numΓ * Fintype.card N.V) +
      numΓ * Fintype.card N.E + numΓ * Fintype.card N.V * s1FrameSize N E.P < 2 ^ w)
    (hPl3 : wm (planPtr + 3) = bBitsS) (hPl4 : wm (planPtr + 4) = bBitsE)
    (hPl5 : wm (planPtr + 5) = s1FrameSize N E.P)
    (hAArrEq : ∀ (γ' : Fin numΓ) (i : Fin (Fintype.card N.I)),
      wm (wm (planPtr + 8) + γ'.val * Fintype.card N.I + i.val) = a (cΓ γ') ((iIdx N).symm i))
    (hEO : S1EmitOK S_rn E libOff w maxA maxWc)
    (hS1 : S1MemOK S_rn E libOff basePtr wm)
    (hbS_w : bBitsS ≤ w) (hbE_w : bBitsE ≤ w)
    (hTbl : wm dvTblPtr = basePtr) (hW : wm dvW = w) (hPl : wm dvPlanPtr = planPtr)
    (hCE : wm dvChoiceEnd = ce) (hcp300 : 300 ≤ cp) (hce_w : ce + 1 < 2 ^ w)
    (hce_init : ce ≤ hpInit)
    (hGoodG : ∀ γ : Fin kLim,
      substIterGood S_rn E cΓ a wm cp ce bBitsS bBitsE ⟨γ.val, lt_of_lt_of_le γ.isLt hkLim⟩)
    (n : ℕ) (wm' om' : ℕ → ℕ) (rem' : ℕ)
    (hn_gt : numΓ - kLim < n)
    (hI : sp1P1Inv S_rn E cΓ a wm libOff hpInit cp bBitsS bBitsE n wm')
    (hwm' : ∀ x, wm' x < 2 ^ w)
    (hrem' : buildSubstPass1IterCost S_rn E bBitsS bBitsE w ≤ rem') :
    ∃ wm1 rem1,
      evalMemStmt w R A u Dc hBuildSubstPass1Iter wm' om' rem' = some (wm1, om', rem1) ∧
      rem' - buildSubstPass1IterCost S_rn E bBitsS bBitsE w ≤ rem1 ∧
      wm1 dvStageM = wm' dvStageM ∧ wm1 dvStageN = wm' dvStageN ∧
      sp1P1Inv S_rn E cΓ a wm libOff hpInit cp bBitsS bBitsE (n - 1)
        (Function.update wm1 dvStageM (wm' dvStageM + 1)) := by
  let nE := Fintype.card N.E; let nV := Fintype.card N.V; let fSz := s1FrameSize N E.P
  let progArr := hpInit + numΓ * nE
  let sBase := progArr + 4 * (numΓ * nV)
  let locBase := sBase + numΓ * nE
  let pass1End := locBase + numΓ * nV * fSz
  rcases hI with ⟨hnle, hb, hm, _, hwa, hpa, hcp, hcur, hloc, hwd, hvs, hkp⟩
  have hγK : numΓ - n < kLim := by omega
  let γ : Fin numΓ := ⟨numΓ - n, lt_of_lt_of_le hγK hkLim⟩
  have hhp300 : 300 ≤ hpInit := le_trans hBase300 (le_trans (Nat.le_add_right _ _) hBaseInit)
  have hpr300 : 300 ≤ progArr := sp1_ge300_add hhp300
  have hsb300 : 300 ≤ sBase := sp1_ge300_add hpr300
  have hloc300 : 300 ≤ locBase := sp1_ge300_add hsb300
  have hhp_pr : hpInit ≤ progArr := Nat.le_add_right _ _
  have hpr_sb : progArr ≤ sBase := Nat.le_add_right _ _
  have hsb_loc : sBase ≤ locBase := Nat.le_add_right _ _
  have hloc_end : locBase ≤ pass1End := Nat.le_add_right _ _
  have hslot : ∀ s, 32 ≤ s → s < 300 → s ∉ buildSubstPass1Clobs → wm' s = wm s :=
    fun s h1 h2 hn => hkp s h1 hn (Or.inl (sp1_lt_300 hhp300 h2))
  have hmem : ∀ x, 300 ≤ x → x < hpInit → wm' x = wm x := fun x h1 h2 =>
    hkp x (sp1_ge32 h1) (sp1_not_mem_300 sp1All_lt300 h1) (Or.inl h2)
  have hpl_lt : ∀ k, k < 12 → planPtr + k < hpInit := fun k hk =>
    lt_of_lt_of_le (Nat.add_lt_add_left hk planPtr) (le_trans hPlEnd hPlDisj)
  obtain ⟨hAArr', hAArrEq'⟩ := sp1_aArr_frame h300_pl hPlEnd hPlDisj hAArr hAArrEq hmem
  have hgood0 : substIterGood S_rn E cΓ a wm cp ce bBitsS bBitsE γ := hGoodG ⟨numΓ - n, hγK⟩
  have hcp_fr : ∀ x, cp ≤ x → x < ce → wm x = wm' x := fun x h1 h2 =>
    (hmem x (le_trans hcp300 h1) (lt_of_lt_of_le h2 hce_init)).symm
  have hgood' := sp1_substIterGood_congr hcp_fr hgood0
  have hdec : decodeSubstChoice wm' cp bBitsS bBitsE nE γ.val =
      decodeSubstChoice wm cp bBitsS bBitsE nE γ.val :=
    (sp1_decodeSubstChoice_congr hcp_fr hgood0.1).symm
  have hcp_le' : cp + γ.val * (bBitsS + nE * bBitsE) ≤ ce :=
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) cp) hgood0.1
  have hres := evalMemStmt_hBuildSubstPass1Iter (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om') (rem := rem') hw S_rn E cΓ a haLe hBase300 hBaseInit h300_pl hPlEnd
    hAArr' hPlDisj (le_refl progArr) (le_refl sBase) (le_refl locBase) hEndW
    ((hmem _ (sp1_ge300_add h300_pl) (hpl_lt 3 (by decide))).trans hPl3)
    ((hmem _ (sp1_ge300_add h300_pl) (hpl_lt 4 (by decide))).trans hPl4)
    ((hmem _ (sp1_ge300_add h300_pl) (hpl_lt 5 (by decide))).trans hPl5)
    hAArrEq' hEO
    (s1MemOK_of_frame hS1 fun x hx1 hx2 =>
      hmem x (le_trans hBase300 hx1) (lt_of_lt_of_le hx2 hBaseInit))
    hbS_w hbE_w
    ((hslot _ (by decide) (by decide) (by decide)).trans hTbl)
    ((hslot _ (by decide) (by decide) (by decide)).trans hW)
    ((hslot _ (by decide) (by decide) (by decide)).trans hPl)
    hwa hpa ((hslot _ (by decide) (by decide) (by decide)).trans hCE) hce_w
    γ hm hcp hcp300 hcp_le' hce_init hcur hloc hwm' hgood' hrem'
  dsimp only at hres
  rw [show decodeSubstChoice wm' cp bBitsS bBitsE (Fintype.card N.E) γ.val =
      decodeSubstChoice wm cp bBitsS bBitsE (Fintype.card N.E) γ.val from hdec] at hres
  dsimp only [decodeSubstChoice] at hres
  obtain ⟨wm1, rem1, hev1, hrem1, hv1_cp, hv1_cur, hv1_loc, hv1_wd, hv1_vs, fr1⟩ := hres
  have h1_slot : ∀ s, 32 ≤ s → s < 300 → s ∉ buildSubstPass1IterClobs → wm1 s = wm' s :=
    fun s h1 h2 hn => fr1 s h1 hn
      (Or.inl (sp1_lt_300 (sp1_ge300_add hhp300) h2))
      (Or.inl (sp1_lt_300 (sp1_ge300_add hpr300) h2))
      (Or.inl (sp1_lt_300 (sp1_ge300_add hsb300) h2))
      (Or.inl (sp1_lt_300 (sp1_ge300_add hloc300) h2))
  have hwd_hi : hpInit + (γ.val + 1) * nE ≤ progArr :=
    Nat.add_le_add_left (sp1_succ_mul_le γ.isLt) hpInit
  have hpr_hi : progArr + 4 * ((γ.val + 1) * nV) ≤ sBase :=
    Nat.add_le_add_left (Nat.mul_le_mul_left 4 (sp1_succ_mul_le γ.isLt)) progArr
  have hsb_hi : sBase + (γ.val + 1) * nE ≤ locBase :=
    Nat.add_le_add_left (sp1_succ_mul_le γ.isLt) sBase
  have hloc_hi : locBase + (γ.val + 1) * nV * fSz ≤ pass1End :=
    Nat.add_le_add_left (Nat.mul_le_mul_right fSz (sp1_succ_mul_le γ.isLt)) locBase
  have hsub : numΓ - (n - 1) = γ.val + 1 := by dsimp only [γ]; omega
  refine ⟨wm1, rem1, hev1, hrem1,
    h1_slot _ (by decide) (by decide) (by decide),
    h1_slot _ (by decide) (by decide) (by decide),
    by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Function.update_of_ne (by decide), h1_slot _ (by decide) (by decide) (by decide), hb]
  · rw [Function.update_self, hm, hsub]
  · intro _; rw [Function.update_self, hm]; omega
  · rw [Function.update_of_ne (by decide), h1_slot _ (by decide) (by decide) (by decide), hwa]
  · rw [Function.update_of_ne (by decide), h1_slot _ (by decide) (by decide) (by decide), hpa]
  · rw [Function.update_of_ne (by decide), hsub]; exact hv1_cp
  · rw [Function.update_of_ne (by decide), hsub]; exact hv1_cur
  · rw [Function.update_of_ne (by decide), hsub]; exact hv1_loc
  · intro γ' e
    have hx300 : 300 ≤ hpInit + γ'.val * nE + e.val := sp1_ge300_add (sp1_ge300_add hhp300)
    rw [Function.update_of_ne (sp1_300_ne hx300)]
    by_cases heq : γ'.val = γ.val
    · rw [heq]; exact hv1_wd e
    · have hprev : γ'.val < γ.val := by have := γ'.isLt; dsimp only [γ] at heq hsub ⊢; omega
      have hlt_wd : hpInit + γ'.val * nE + e.val < hpInit + γ.val * nE := by
        rw [Nat.add_assoc]; exact Nat.add_lt_add_left (sp1_idx_mul_lt hprev e.isLt) hpInit
      have hlt_pr : hpInit + γ'.val * nE + e.val < progArr :=
        lt_of_lt_of_le hlt_wd (Nat.add_le_add_left
          (Nat.mul_le_mul_right nE (Nat.le_of_lt γ.isLt)) hpInit)
      rw [fr1 _ (sp1_ge32 hx300) (sp1_not_mem_300 sp1Iter_lt300 hx300)
        (Or.inl hlt_wd)
        (Or.inl (lt_of_lt_of_le hlt_pr (Nat.le_add_right _ _)))
        (Or.inl (lt_of_lt_of_le (lt_of_lt_of_le hlt_pr hpr_sb) (Nat.le_add_right _ _)))
        (Or.inl (lt_of_lt_of_le (lt_of_lt_of_le hlt_pr (le_trans hpr_sb hsb_loc))
          (Nat.le_add_right _ _)))]
      exact hwd ⟨γ'.val, hprev⟩ e
  · intro γ' v₀
    by_cases heq : γ'.val = γ.val
    · have hfin : (⟨γ'.val, lt_of_lt_of_le γ'.isLt (Nat.sub_le _ _)⟩ : Fin numΓ) = γ :=
        Fin.ext heq
      rw [hfin, heq]
      exact sp1_vRowOK_frame (hv1_vs v₀)
        (fun _ _ => Function.update_of_ne
          (sp1_300_ne (sp1_ge300_add (sp1_ge300_add hpr300))) _ _)
        (fun x hx1 _ => Function.update_of_ne
          (sp1_300_ne (le_trans (sp1_ge300_add hloc300) hx1)) _ _)
    · have hprev : γ'.val < γ.val := by have := γ'.isLt; dsimp only [γ] at heq hsub ⊢; omega
      have hgv_lt : γ'.val * nV + v₀.val < γ.val * nV := sp1_idx_mul_lt hprev v₀.isLt
      have hfl : (γ'.val * nV + v₀.val) * fSz + fSz ≤ γ.val * nV * fSz := by
        have h1 := sp1_succ_mul_le (n := fSz) hgv_lt
        rwa [Nat.add_mul, Nat.one_mul] at h1
      exact sp1_vRowOK_frame (hvs ⟨γ'.val, hprev⟩ v₀)
        (fun d hd => by
          have hx300 : 300 ≤ progArr + 4 * (γ'.val * nV + v₀.val) + d :=
            sp1_ge300_add (sp1_ge300_add hpr300)
          have hlt_p : progArr + 4 * (γ'.val * nV + v₀.val) + d < progArr + 4 * (γ.val * nV) :=
            sp1_idx_lt hgv_lt hd le_rfl
          have hlt_sb : progArr + 4 * (γ'.val * nV + v₀.val) + d < sBase :=
            lt_of_lt_of_le hlt_p (Nat.add_le_add_left (Nat.mul_le_mul_left 4
              (Nat.mul_le_mul_right nV (Nat.le_of_lt γ.isLt))) progArr)
          have hge_pr : progArr ≤ progArr + 4 * (γ'.val * nV + v₀.val) + d :=
            le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
          rw [Function.update_of_ne (sp1_300_ne hx300)]
          exact fr1 _ (sp1_ge32 hx300) (sp1_not_mem_300 sp1Iter_lt300 hx300)
            (Or.inr (le_trans hwd_hi hge_pr)) (Or.inl hlt_p)
            (Or.inl (lt_of_lt_of_le hlt_sb (Nat.le_add_right _ _)))
            (Or.inl (lt_of_lt_of_le (lt_of_lt_of_le hlt_sb hsb_loc) (Nat.le_add_right _ _))))
        (fun x hx1 hx2 => by
          have hge_loc : locBase ≤ x := le_trans (Nat.le_add_right _ _) hx1
          have hx300 : 300 ≤ x := le_trans hloc300 hge_loc
          rw [Function.update_of_ne (sp1_300_ne hx300)]
          exact fr1 x (sp1_ge32 hx300) (sp1_not_mem_300 sp1Iter_lt300 hx300)
            (Or.inr (le_trans hwd_hi (le_trans hpr_sb (le_trans hsb_loc hge_loc))))
            (Or.inr (le_trans hpr_hi (le_trans hsb_loc hge_loc)))
            (Or.inr (le_trans hsb_hi hge_loc))
            (Or.inl (lt_of_lt_of_le hx2 (by
              change locBase + (γ'.val * nV + v₀.val) * fSz + fSz ≤ locBase + γ.val * nV * fSz
              rw [Nat.add_assoc locBase]
              exact Nat.add_le_add_left hfl locBase))))
  · intro x hx hnc hrg
    rw [Function.update_of_ne (sp1_ne_of_not_mem (by decide) hnc)]
    have hn_it := sp1_not_mem_sub sp1Iter_sub_all hnc
    refine (fr1 x hx hn_it ?_ ?_ ?_ ?_).trans (hkp x hx hnc hrg)
    · exact hrg.imp (fun h => lt_of_lt_of_le h (Nat.le_add_right _ _))
        (fun h => le_trans hwd_hi (le_trans hpr_sb (le_trans hsb_loc (le_trans hloc_end h))))
    · exact hrg.imp (fun h => lt_of_lt_of_le h (le_trans hhp_pr (Nat.le_add_right _ _)))
        (fun h => le_trans hpr_hi (le_trans hsb_loc (le_trans hloc_end h)))
    · exact hrg.imp
        (fun h => lt_of_lt_of_le h (le_trans (le_trans hhp_pr hpr_sb) (Nat.le_add_right _ _)))
        (fun h => le_trans hsb_hi (le_trans hloc_end h))
    · exact hrg.imp
        (fun h => lt_of_lt_of_le h
          (le_trans (le_trans hhp_pr (le_trans hpr_sb hsb_loc)) (Nat.le_add_right _ _)))
        (fun h => le_trans hloc_hi h)

lemma evalMemStmt_hBuildSubstPass1 {N : WireNetworkSpec} {H' : ℝ}
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (S_rn : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S_rn)
    {Γ : Type} {numΓ : ℕ} (cΓ : Fin numΓ ≃ Γ) (a : (γ : Γ) → N.I → ℕ)
    {maxA maxWc bBitsS bBitsE cp ce : ℕ} (haLe : ∀ γ i, a γ i ≤ maxA)
    {libOff basePtr planPtr planEnd hpInit : ℕ} {wm om : ℕ → ℕ}
    (hBase300 : 300 ≤ basePtr)
    (hBaseInit : basePtr + (s1StaticWords S_rn E libOff basePtr).length ≤ hpInit)
    (h300_pl : 300 ≤ planPtr) (hPlEnd : planPtr + 12 ≤ planEnd)
    (hAArr : 300 ≤ wm (planPtr + 8) ∧ wm (planPtr + 8) + numΓ * Fintype.card N.I ≤ planEnd)
    (hPlDisj : planEnd ≤ hpInit)
    (hHpEnd : hpInit + buildSubstPass1HeapSz S_rn E numΓ < 2 ^ w)
    (hPl1 : wm (planPtr + 1) = numΓ) (hPl3 : wm (planPtr + 3) = bBitsS)
    (hPl4 : wm (planPtr + 4) = bBitsE) (hPl5 : wm (planPtr + 5) = s1FrameSize N E.P)
    (hAArrEq : ∀ (γ' : Fin numΓ) (i : Fin (Fintype.card N.I)),
      wm (wm (planPtr + 8) + γ'.val * Fintype.card N.I + i.val) = a (cΓ γ') ((iIdx N).symm i))
    (hEO : S1EmitOK S_rn E libOff w maxA maxWc)
    (hS1 : S1MemOK S_rn E libOff basePtr wm)
    (hbS_w : bBitsS ≤ w) (hbE_w : bBitsE ≤ w)
    (hTbl : wm dvTblPtr = basePtr) (hW : wm dvW = w) (hPl : wm dvPlanPtr = planPtr)
    (hHp : wm dvHeap = hpInit) (hCP : wm dvChoicePtr = cp) (hCE : wm dvChoiceEnd = ce)
    (hcp300 : 300 ≤ cp) (hce_w : ce + 1 < 2 ^ w) (_hcp_le : cp ≤ ce) (hce_init : ce ≤ hpInit)
    (hwm : ∀ x, wm x < 2 ^ w)
    (hAllGood : ∀ γ : Fin numΓ, substIterGood S_rn E cΓ a wm cp ce bBitsS bBitsE γ)
    {rem : ℕ} (hrem : buildSubstPass1Cost S_rn E numΓ bBitsS bBitsE w ≤ rem) :
    let nI := Fintype.card N.I; let nE := Fintype.card N.E; let nV := Fintype.card N.V
    let stepBits := bBitsS + nE * bBitsE
    let wdArr := hpInit
    let progArr := wdArr + numΓ * nE
    let sBase := progArr + 4 * (numΓ * nV)
    let locBase := sBase + numΓ * nE
    let pass1End := locBase + numΓ * nV * s1FrameSize N E.P
    ∃ wm' rem',
      evalMemStmt w R A u Dc hBuildSubstPass1 wm om rem = some (wm', om, rem') ∧
      rem - buildSubstPass1Cost S_rn E numΓ bBitsS bBitsE w ≤ rem' ∧
      wm' dvSubstWdArr = wdArr ∧ wm' dvSubstProgArr = progArr ∧
      wm' dvHeap = pass1End ∧ pass1End = hpInit + buildSubstPass1HeapSz S_rn E numΓ ∧
      wm' dvChoicePtr = cp + numΓ * stepBits ∧
      (∀ (γ : Fin numΓ) (e : Fin nE),
        let (valS, valSep) := decodeSubstChoice wm cp bBitsS bBitsE nE γ.val
        wm' (wdArr + γ.val * nE + e.val) = valS + valSep e) ∧
      (∀ (γ : Fin numΓ) (v₀ : Fin nV),
        let (valS, valSep) := decodeSubstChoice wm cp bBitsS bBitsE nE γ.val
        let valSepN := fun e => valSep (eIdx N e)
        let fBase := locBase + (γ.val * nV + v₀.val) * s1FrameSize N E.P
        let arrEnd := fBase + s1LocSize + 2 * nI + 2 * nE
        let hpStart := if detDepth E.T (a (cΓ γ)) = 0 then arrEnd else arrEnd + 7 * s1MaxOps N E.P
        let K := (E.R (a (cΓ γ))).Kprog (valS, valSepN) ((Fintype.equivFin N.V).symm v₀)
        let ops := K.ops.map fun op => match op with
          | .repeatBlock c x t args => .repeatBlock c x (t + libOff) args
          | .s1Repeat c r x t a => .s1Repeat c r x t a
        let pRow := progArr + 4 * (γ.val * nV + v₀.val)
        wm' pRow = K.numIn + K.numHid ∧
        wm' (pRow + 1) = K.numHid ∧
        wm' (pRow + 2) = arrEnd ∧
        wm' (pRow + 3) = ops.length ∧
        ops.length ≤ s1MaxOps N E.P ∧
        ∃ hpEnd, hpStart ≤ hpEnd ∧ hpEnd ≤ fBase + s1FrameSize N E.P ∧
          SymOpsMem wm' arrEnd hpStart hpEnd ops) ∧
      (∀ x, 32 ≤ x → x ∉ buildSubstPass1Clobs → (x < hpInit ∨ pass1End ≤ x) →
        wm' x = wm x) := by
  intro nI nE nV stepBits wdArr progArr sBase locBase pass1End
  have h512 := sp1_512 hw
  have h300_w : 300 ≤ 2 ^ w := le_trans (by decide) h512
  have hEnd_eq : pass1End = hpInit + buildSubstPass1HeapSz S_rn E numΓ :=
    sp1_pass1_end_eq S_rn E hpInit numΓ
  have hEndW : pass1End < 2 ^ w := hEnd_eq.symm ▸ hHpEnd
  have hloc_w : locBase < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hEndW
  have hhp_w : hpInit < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hHpEnd
  have hhp300 : 300 ≤ hpInit := le_trans hBase300 (le_trans (Nat.le_add_right _ _) hBaseInit)
  have hpr300 : 300 ≤ progArr := sp1_ge300_add hhp300
  have hloc300 : 300 ≤ locBase := sp1_ge300_add (sp1_ge300_add hpr300)
  have hHdr := sp1_s1Hdr_le S_rn E libOff basePtr
  have hbne_w : basePtr + s1OffNE < 2 ^ w :=
    lt_trans (by dsimp only [s1OffNE, s1HdrSize] at hHdr ⊢; omega) hhp_w
  have hbnv_w : basePtr + s1OffNV < 2 ^ w :=
    lt_trans (by dsimp only [s1OffNV, s1HdrSize] at hHdr ⊢; omega) hhp_w
  have hp1_w : planPtr + 1 < 2 ^ w := lt_trans (by omega) hhp_w
  have hnE_half : nE < 2 ^ (w - 1) := by have := hEO.small_lt; dsimp only [nE]; omega
  have hnV_half : nV < 2 ^ (w - 1) := by have := hEO.small_lt; dsimp only [nV]; omega
  have hgnV_half : numΓ * nV < 2 ^ (w - 1) := sp1_gnV_half hw hEndW
  let itCost := buildSubstPass1IterCost S_rn E bBitsS bBitsE w
  let loopC := numΓ * (itCost + 174)
  have hrem0 : (264 * w + 1308) + ((350 + loopC) + 48) ≤ rem :=
    le_trans (sp1_pass1_cost_le w loopC) hrem
  obtain ⟨w4, r4, _, e03, hr4, hw4, h4_wa, h4_pa, h4_cur, h4_loc, fr4⟩ :=
    sp1_pass1_prologue (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw rem hwm
      hHp hPl hTbl h300_pl hp1_w hPl1 hBase300 hbne_w hbnv_w hS1.hdr_nE hS1.hdr_nV
      hnE_half hnV_half hgnV_half hloc_w (le_trans (Nat.le_add_right _ _) hrem0)
  have hrem4 := sp1_rem_step hrem0 hr4
  have hp1_300 : 300 ≤ planPtr + 1 := sp1_ge300_add h300_pl
  have hhi : ∀ wm1, (∀ x, 32 ≤ x → x ≠ dvStageM → wm1 x = w4 x) →
      (eLoad (eAdd (eV dvPlanPtr) (eC 1))).LoadsGe 32 w R A Dc wm1 ∧
        evalHExpr w R A Dc wm1 (eLoad (eAdd (eV dvPlanPtr) (eC 1))) = some numΓ :=
    fun wm1 hfr => sp1_ld_add_c
      ((hfr _ (by decide) (by decide)).trans ((fr4 _ (by decide) (by decide)).trans hPl))
      (sp1_ge32 h300_pl) hp1_w
      ((hfr _ (sp1_ge32 hp1_300) (sp1_300_ne hp1_300)).trans
        ((fr4 _ (sp1_ge32 hp1_300) (sp1_not_mem_300 sp1Prol_lt300 hp1_300)).trans hPl1))
  have hloC : hExprCost w (eC 0) = 18 := rfl
  have hhiC : hExprCost w (eLoad (eAdd (eV dvPlanPtr) (eC 1))) = 114 := rfl
  have hfr_le : (hExprCost w (eC 0) + 24) +
      (hExprCost w (eLoad (eAdd (eV dvPlanPtr) (eC 1))) + 24) +
      ((numΓ - 0) * (itCost + 174) + 36) ≤ 350 + loopC := by
    rw [hloC, hhiC, Nat.sub_zero]; change 42 + 138 + (loopC + 36) ≤ 350 + loopC; omega
  obtain ⟨w5, r5, e5, hr5, hI5⟩ :=
    evalMemStmt_hForRange_run_om (R := R) (A := A) (u := u) (Dc := Dc) (by omega)
      dvStageM dvStageN (sp1_dv300 h512) (sp1_dv300 h512) (by decide)
      (eC 0) (eLoad (eAdd (eV dvPlanPtr) (eC 1))) hBuildSubstPass1Iter itCost
      (by decide) (by decide) trivial (sp1_vi h300_w (by decide))
      w4 om r4 0 numΓ hw4 trivial (evalHExpr_const (Nat.two_pow_pos w)) hhi
      (Nat.zero_le _) (hPl1 ▸ hwm (planPtr + 1))
      (sp1P1Inv S_rn E cΓ a wm libOff hpInit cp bBitsS bBitsE)
      (sp1_p1Inv_frame hhp300) (sp1_p1Inv_init h4_wa h4_pa h4_cur h4_loc hCP fr4)
      (fun _ _ hI => ⟨hI.2.1, hI.2.2.1, hI.2.2.2.1⟩)
      (fun n wm' om' rem' hn hI hwm' hrem' =>
        sp1_p1Inv_step hw S_rn E cΓ a haLe le_rfl hBase300 hBaseInit h300_pl hPlEnd hAArr
          hPlDisj hEndW hPl3 hPl4 hPl5 hAArrEq hEO hS1 hbS_w hbE_w hTbl hW hPl hCE
          hcp300 hce_w hce_init (fun γ => hAllGood γ) n wm' om' rem'
          (by rwa [Nat.sub_self]) hI hwm' hrem')
      (le_trans hfr_le (le_trans (Nat.le_add_right _ _) hrem4))
  have hr5' : r4 - (350 + loopC) ≤ r5 := le_trans (Nat.sub_le_sub_left hfr_le r4) hr5
  have hrem5 := sp1_rem_step hrem4 hr5'
  have hw5 := (evalMemStmt_props w R A u Dc (by omega) r4 _ w4 om w5 om r5 e5 hw4).2
  rcases hI5 with ⟨_, _, _, _, h5_wa, h5_pa, h5_cp, _, h5_loc, h5_wd, h5_vs, h5_kp⟩
  rw [Nat.sub_zero] at h5_cp h5_loc
  obtain ⟨w6, r6, e6, hr6, _, hv6, fr6⟩ :=
    sp1_a_var (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvHeap dvSubstLocPtr r5
      (by decide) hw5 h5_loc hrem5
  have h6_300 : ∀ x, 300 ≤ x → w6 x = w5 x := fun x hx =>
    fr6 x (sp1_ge32 hx) (sp1_300_ne hx)
  refine ⟨w6, r6, e03 _ _ _ (hMemStmt_seq_eq (by omega) hw4 e5 e6),
    sp1_rem_sub3 hr4 hr5' hr6 (sp1_pass1_cost_le' w loopC),
    (fr6 _ (by decide) (by decide)).trans h5_wa,
    (fr6 _ (by decide) (by decide)).trans h5_pa,
    hv6, hEnd_eq, (fr6 _ (by decide) (by decide)).trans h5_cp,
    fun γ e => (h6_300 _ (sp1_ge300_add (sp1_ge300_add hhp300))).trans
      (h5_wd ⟨γ.val, by rw [Nat.sub_zero]; exact γ.isLt⟩ e),
    fun γ v₀ => sp1_vRowOK_frame (h5_vs ⟨γ.val, by rw [Nat.sub_zero]; exact γ.isLt⟩ v₀)
      (fun _ _ => h6_300 _ (sp1_ge300_add (sp1_ge300_add hpr300)))
      (fun x hx1 _ => h6_300 x (le_trans (sp1_ge300_add hloc300) hx1)),
    fun x hx hnc hrg => (fr6 x hx (sp1_ne_of_not_mem (by decide) hnc)).trans (h5_kp x hx hnc hrg)⟩

lemma evalRStmt_hBuildSubstPass1_reject {N : WireNetworkSpec} {H' : ℝ}
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (S_rn : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S_rn)
    {Γ : Type} {numΓ : ℕ} (cΓ : Fin numΓ ≃ Γ) (a : (γ : Γ) → N.I → ℕ)
    {maxA maxWc bBitsS bBitsE cp ce : ℕ} (haLe : ∀ γ i, a γ i ≤ maxA)
    {libOff basePtr planPtr planEnd hpInit : ℕ}
    (m : SeqMachine) (r rem : ℕ)
    (hBase300 : 300 ≤ basePtr)
    (hBaseInit : basePtr + (s1StaticWords S_rn E libOff basePtr).length ≤ hpInit)
    (h300_pl : 300 ≤ planPtr) (hPlEnd : planPtr + 12 ≤ planEnd)
    (hAArr : 300 ≤ m.workMem (planPtr + 8) ∧
      m.workMem (planPtr + 8) + numΓ * Fintype.card N.I ≤ planEnd)
    (hPlDisj : planEnd ≤ hpInit)
    (hHpEnd : hpInit + buildSubstPass1HeapSz S_rn E numΓ < 2 ^ w)
    (hPl1 : m.workMem (planPtr + 1) = numΓ) (hPl3 : m.workMem (planPtr + 3) = bBitsS)
    (hPl4 : m.workMem (planPtr + 4) = bBitsE)
    (hPl5 : m.workMem (planPtr + 5) = s1FrameSize N E.P)
    (hAArrEq : ∀ (γ' : Fin numΓ) (i : Fin (Fintype.card N.I)),
      m.workMem (m.workMem (planPtr + 8) + γ'.val * Fintype.card N.I + i.val) =
        a (cΓ γ') ((iIdx N).symm i))
    (hEO : S1EmitOK S_rn E libOff w maxA maxWc)
    (hS1 : S1MemOK S_rn E libOff basePtr m.workMem)
    (hbS_w : bBitsS ≤ w) (hbE_w : bBitsE ≤ w)
    (hwm : ∀ x, m.workMem x < 2 ^ w) (hp : m.padded = false) (hh : m.halted = none)
    (hz : m.regs rZeroReg = 0)
    (hTbl : m.workMem dvTblPtr = basePtr) (hW : m.workMem dvW = w)
    (hPl : m.workMem dvPlanPtr = planPtr) (hHp : m.workMem dvHeap = hpInit)
    (hCP : m.workMem dvChoicePtr = cp) (hCE : m.workMem dvChoiceEnd = ce)
    (hcp300 : 300 ≤ cp) (hce_w : ce + 1 < 2 ^ w) (hcp_le : cp ≤ ce) (hce_init : ce ≤ hpInit)
    (hBad : ¬ ∀ γ : Fin numΓ, substIterGood S_rn E cΓ a m.workMem cp ce bBitsS bBitsE γ)
    (hrem : buildSubstPass1Cost S_rn E numΓ bBitsS bBitsE w ≤ rem)
    (hpc : m.pc + 5 * (compileMemStmt w hBuildSubstPass1).instrCount < 2 ^ w) :
    evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w hBuildSubstPass1) m r rem = none := by
  let nE := Fintype.card N.E; let nV := Fintype.card N.V
  let progArr := hpInit + numΓ * nE
  let sBase := progArr + 4 * (numΓ * nV)
  let locBase := sBase + numΓ * nE
  let pass1End := locBase + numΓ * nV * s1FrameSize N E.P
  have h512 := sp1_512 hw
  have h300_w : 300 ≤ 2 ^ w := le_trans (by decide) h512
  have hEnd_eq : pass1End = hpInit + buildSubstPass1HeapSz S_rn E numΓ :=
    sp1_pass1_end_eq S_rn E hpInit numΓ
  have hEndW : pass1End < 2 ^ w := hEnd_eq.symm ▸ hHpEnd
  have hloc_w : locBase < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hEndW
  have hhp_w : hpInit < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hHpEnd
  have hhp300 : 300 ≤ hpInit := le_trans hBase300 (le_trans (Nat.le_add_right _ _) hBaseInit)
  have hHdr := sp1_s1Hdr_le S_rn E libOff basePtr
  have hbne_w : basePtr + s1OffNE < 2 ^ w :=
    lt_trans (by dsimp only [s1OffNE, s1HdrSize] at hHdr ⊢; omega) hhp_w
  have hbnv_w : basePtr + s1OffNV < 2 ^ w :=
    lt_trans (by dsimp only [s1OffNV, s1HdrSize] at hHdr ⊢; omega) hhp_w
  have hp1_w : planPtr + 1 < 2 ^ w := lt_trans (by omega) hhp_w
  have hnE_half : nE < 2 ^ (w - 1) := by have := hEO.small_lt; dsimp only [nE]; omega
  have hnV_half : nV < 2 ^ (w - 1) := by have := hEO.small_lt; dsimp only [nV]; omega
  have hgnV_half : numΓ * nV < 2 ^ (w - 1) := sp1_gnV_half hw hEndW
  let itCost := buildSubstPass1IterCost S_rn E bBitsS bBitsE w
  let loopC := numΓ * (itCost + 174)
  have hrem0 : (264 * w + 1308) + ((350 + loopC) + 48) ≤ rem :=
    le_trans (sp1_pass1_cost_le w loopC) hrem
  obtain ⟨w4, r4, hev_pre, _, hr4, hw4, h4_wa, h4_pa, h4_cur, h4_loc, fr4⟩ :=
    sp1_pass1_prologue (R := R) (A := A) (u := u) (Dc := Dc) (om := m.outMem) hw rem hwm
      hHp hPl hTbl h300_pl hp1_w hPl1 hBase300 hbne_w hbnv_w hS1.hdr_nE hS1.hdr_nV
      hnE_half hnV_half hgnV_half hloc_w (le_trans (Nat.le_add_right _ _) hrem0)
  have hrem4 := sp1_rem_step hrem0 hr4
  let preList : List MemStmt :=
    [ hAssign dvSubstWdArr (eV dvHeap),
      hAssign dvSubstProgArr (eAdd (eV dvHeap)
        (eMul (eLoad (eAdd (eV dvPlanPtr) (eC 1))) (eLoad (eAdd (eV dvTblPtr) (eC s1OffNE))))),
      hAssign dvSubstCurOff (eAdd (eV dvSubstProgArr) (eMul (eC 4)
        (eMul (eLoad (eAdd (eV dvPlanPtr) (eC 1))) (eLoad (eAdd (eV dvTblPtr) (eC s1OffNV)))))),
      hAssign dvSubstLocPtr (eAdd (eV dvSubstCurOff)
        (eMul (eLoad (eAdd (eV dvPlanPtr) (eC 1))) (eLoad (eAdd (eV dvTblPtr) (eC s1OffNE))))) ]
  let sLoop := hForRange dvStageM dvStageN (eC 0) (eLoad (eAdd (eV dvPlanPtr) (eC 1)))
    hBuildSubstPass1Iter
  let postList : List MemStmt := [sLoop, hAssign dvHeap (eV dvSubstLocPtr)]
  have hP1Eq : hBuildSubstPass1 = mSeqList (preList ++ postList) := rfl
  have hsAll : (mSeqList (preList ++ postList)).AllSlotsLt (2 ^ w) :=
    hP1Eq ▸ hBuildSubstPass1_allSlotsLt w (le_trans (by decide) h512) h300_w
  have hpre_lt := ((hAllSlotsLt_mSeqList_append preList postList
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)).mp hsAll).1
  rw [hP1Eq] at hpc ⊢
  refine hReject_mSeqList_append_right (by omega) preList postList
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hpre_lt m r rem hwm hp hh hz hpc hev_pre ?_
  intro m4 r4' rem4 hp4 hh4 hz4 hpc4 hwm4 _ hr4_le _
  refine sp1_reject_mSeqList_head _ _ m4 r4' rem4 ?_
  obtain ⟨γb, hγb⟩ := Classical.not_forall.mp hBad
  obtain ⟨γ₀, hγ₀_lt, hγ₀_bad, hγ_prev⟩ := exists_first_fin
    (fun k => ∃ hk : k < numΓ, ¬ substIterGood S_rn E cΓ a m.workMem cp ce bBitsS bBitsE ⟨k, hk⟩)
    ⟨γb.val, γb.isLt, γb.isLt, hγb⟩
  have hGoodPrev : ∀ γ : Fin γ₀,
      substIterGood S_rn E cΓ a m.workMem cp ce bBitsS bBitsE
        ⟨γ.val, lt_trans γ.isLt hγ₀_lt⟩ := fun γ =>
    Classical.byContradiction fun hc =>
      hγ_prev γ.val γ.isLt ⟨lt_trans γ.isLt hγ₀_lt, hc⟩
  have hp1_300 : 300 ≤ planPtr + 1 := sp1_ge300_add h300_pl
  have hhi : ∀ wm1, (∀ x, 32 ≤ x → x ≠ dvStageM → wm1 x = m4.workMem x) →
      (eLoad (eAdd (eV dvPlanPtr) (eC 1))).LoadsGe 32 w R A Dc wm1 ∧
        evalHExpr w R A Dc wm1 (eLoad (eAdd (eV dvPlanPtr) (eC 1))) = some numΓ :=
    fun wm1 hfr => sp1_ld_add_c
      ((hfr _ (by decide) (by decide)).trans
        (hwm4 ▸ (fr4 _ (by decide) (by decide)).trans hPl))
      (sp1_ge32 h300_pl) hp1_w
      ((hfr _ (sp1_ge32 hp1_300) (sp1_300_ne hp1_300)).trans
        (hwm4 ▸ (fr4 _ (sp1_ge32 hp1_300) (sp1_not_mem_300 sp1Prol_lt300 hp1_300)).trans hPl1))
  have hloC : hExprCost w (eC 0) = 18 := rfl
  have hhiC : hExprCost w (eLoad (eAdd (eV dvPlanPtr) (eC 1))) = 114 := rfl
  refine hReject_hForRange_at (by omega) (le_trans (by decide) h512)
    dvStageM dvStageN (sp1_dv300 h512) (sp1_dv300 h512) (by decide)
    (eC 0) (eLoad (eAdd (eV dvPlanPtr) (eC 1))) hBuildSubstPass1Iter
    (hBuildSubstPass1Iter_allSlotsLt w (le_trans (by decide) h512) h300_w)
    itCost itCost (by decide) (by decide) trivial (sp1_vi h300_w (by decide))
    m4 r4' rem4 γ₀ 0 numΓ (hwm4.symm ▸ hw4) hp4 hh4 hz4
    trivial (evalHExpr_const (Nat.two_pow_pos w)) hhi
    (by simpa only [Nat.sub_zero] using hγ₀_lt) (hPl1 ▸ hwm (planPtr + 1))
    (sp1P1Inv S_rn E cΓ a m.workMem libOff hpInit cp bBitsS bBitsE)
    (sp1_p1Inv_frame hhp300)
    (fun wm2 hi => sp1_p1Inv_init h4_wa h4_pa h4_cur h4_loc hCP fr4 wm2
      (fun x hx => by rw [hi x hx, hwm4]))
    (fun _ _ hI => ⟨hI.2.1, hI.2.2.1, hI.2.2.2.1⟩)
    (fun n wm' om' rem' hn_gt hI hwm' hrem' => by
      obtain ⟨wm1, rem1, hres⟩ := sp1_p1Inv_step (R := R) (A := A) (u := u) (Dc := Dc) hw
        S_rn E cΓ a haLe (Nat.le_of_lt hγ₀_lt) hBase300 hBaseInit h300_pl hPlEnd hAArr hPlDisj
        hEndW hPl3 hPl4 hPl5 hAArrEq hEO hS1 hbS_w hbE_w hTbl hW hPl hCE hcp300 hce_w hce_init
        hGoodPrev n wm' om' rem' (by simpa only [Nat.sub_zero] using hn_gt) hI hwm' hrem'
      exact ⟨wm1, om', rem1, hres⟩)
    (fun m1 r1' rem1 hp1 hh1 hz1 hm1_lt hI1 hrem1 hpc1 => ?_)
    (by
      rw [hloC, hhiC]
      exact le_trans (sp1_forRange_rej_cost hγ₀_lt)
        (le_trans (le_trans (Nat.le_add_right _ _) hrem4) hr4_le))
    (sp1_pc_after_append preList sLoop [hAssign dvHeap (eV dvSubstLocPtr)]
      (List.cons_ne_nil _ _) hpc hpc4)
  rcases hI1 with ⟨_, _, hm1, _, hwa1, _, hcp1, hcur1, _, _, _, hkp1⟩
  have hsub : numΓ - (numΓ - 0 - γ₀) = γ₀ := by omega
  rw [hsub] at hm1 hcp1 hcur1
  have hslot1 : ∀ s, 32 ≤ s → s < 300 → s ∉ buildSubstPass1Clobs →
      m1.workMem s = m.workMem s :=
    fun s h1 h2 hn => hkp1 s h1 hn (Or.inl (sp1_lt_300 hhp300 h2))
  have hmem1 : ∀ x, 300 ≤ x → x < hpInit → m1.workMem x = m.workMem x := fun x h1 h2 =>
    hkp1 x (sp1_ge32 h1) (sp1_not_mem_300 sp1All_lt300 h1) (Or.inl h2)
  have hpl_lt : ∀ k, k < 12 → planPtr + k < hpInit := fun k hk =>
    lt_of_lt_of_le (Nat.add_lt_add_left hk planPtr) (le_trans hPlEnd hPlDisj)
  obtain ⟨hAArr1, hAArrEq1⟩ := sp1_aArr_frame h300_pl hPlEnd hPlDisj hAArr hAArrEq hmem1
  have hcp_le1 : cp + γ₀ * (bBitsS + nE * bBitsE) ≤ ce := by
    cases γ₀ with
    | zero => simpa using hcp_le
    | succ k => exact (hGoodPrev ⟨k, Nat.lt_succ_self k⟩).1
  have hbad1 : ¬ substIterGood S_rn E cΓ a m1.workMem cp ce bBitsS bBitsE ⟨γ₀, hγ₀_lt⟩ :=
    fun hg => hγ₀_bad.2 (sp1_substIterGood_congr
      (fun x h1 h2 => hmem1 x (le_trans hcp300 h1) (lt_of_lt_of_le h2 hce_init)) hg)
  exact evalRStmt_hBuildSubstPass1Iter_reject hw S_rn E cΓ a haLe m1 r1' rem1
    hBase300 hBaseInit h300_pl hPlEnd hAArr1 hPlDisj
    (le_refl progArr) (le_refl sBase) (le_refl locBase) hEndW
    ((hmem1 _ (sp1_ge300_add h300_pl) (hpl_lt 3 (by decide))).trans hPl3)
    ((hmem1 _ (sp1_ge300_add h300_pl) (hpl_lt 4 (by decide))).trans hPl4)
    hAArrEq1 hEO
    (s1MemOK_of_frame hS1 fun x hx1 hx2 =>
      hmem1 x (le_trans hBase300 hx1) (lt_of_lt_of_le hx2 hBaseInit))
    hbS_w hbE_w hm1_lt hp1 hh1 hz1
    ((hslot1 _ (by decide) (by decide) (by decide)).trans hTbl)
    ((hslot1 _ (by decide) (by decide) (by decide)).trans hW)
    ((hslot1 _ (by decide) (by decide) (by decide)).trans hPl)
    hwa1 ((hslot1 _ (by decide) (by decide) (by decide)).trans hCE) hce_w
    ⟨γ₀, hγ₀_lt⟩ hm1 hcp1 hcp300 hcp_le1 hce_init hcur1 hbad1 hrem1 hpc1

end MemStmtDiag

end Superlinear.CompressionBridge
