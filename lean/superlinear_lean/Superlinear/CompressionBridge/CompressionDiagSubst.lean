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

public import Superlinear.CompressionBridge.CompressionDiagSubstPass1
public import Superlinear.CompressionBridge.CompressionDiagSubstPart2

/-!
# Compression-to-Diag `hBuildSubstDesc`, `hBuildSubst`, and Rejection (`§4B.3b.3a`, Final)
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

section MemStmtDiag

/-! ##### Private micro-lemmas for arithmetic, framing, expressions, and loops -/

private def sbVarsInB : HExpr → Bool
  | .const _ => true
  | .var s => decide (32 ≤ s ∧ s < 300)
  | .bin _ e1 e2 => sbVarsInB e1 && sbVarsInB e2
  | .load e => sbVarsInB e
  | .descr e => sbVarsInB e

private lemma sb_vi {w : ℕ} (h300 : 300 ≤ 2 ^ w) :
    ∀ {e : HExpr}, sbVarsInB e = true → e.VarsIn 32 (2 ^ w)
  | .const _, _ => trivial
  | .var _, h => by
    simp only [sbVarsInB, decide_eq_true_eq] at h
    exact ⟨h.1, lt_of_lt_of_le h.2 h300⟩
  | .bin _ _ _, h => by
    simp only [sbVarsInB, Bool.and_eq_true] at h
    exact ⟨sb_vi h300 h.1, sb_vi h300 h.2⟩
  | .load e, h => sb_vi (e := e) h300 h
  | .descr e, h => sb_vi (e := e) h300 h

private def sbCostP : HExpr → ℕ × ℕ
  | .const _ => (0, 18)
  | .var _ => (0, 24)
  | .bin op e1 e2 =>
    let p1 := sbCostP e1
    let p2 := sbCostP e2
    let po := match op with
      | .mul => (66, 72)
      | .div | .mod => (96, 78)
      | _ => (0, 42)
    (p1.1 + p2.1 + po.1, p1.2 + p2.2 + po.2)
  | .load e => ((sbCostP e).1, (sbCostP e).2 + 30)
  | .descr e => ((sbCostP e).1, (sbCostP e).2 + 30)

private lemma sb_cost_eq (w : ℕ) :
    ∀ e : HExpr, hExprCost w e = (sbCostP e).1 * w + (sbCostP e).2
  | .const _ => by simp [hExprCost, sbCostP]
  | .var _ => by simp [hExprCost, sbCostP]
  | .bin op e1 e2 => by
    have h1 := sb_cost_eq w e1
    have h2 := sb_cost_eq w e2
    cases op <;> simp only [hExprCost, sbCostP, h1, h2] <;> ring
  | .load e => by simp only [hExprCost, sbCostP, sb_cost_eq w e, Nat.add_assoc]
  | .descr e => by simp only [hExprCost, sbCostP, sb_cost_eq w e, Nat.add_assoc]

private lemma sb_lin_le (w : ℕ) {a1 b1 a2 b2 : ℕ} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    a1 * w + b1 ≤ a2 * w + b2 :=
  Nat.add_le_add (Nat.mul_le_mul_right w ha) hb

private lemma sb_512 {w : ℕ} (hw : 9 ≤ w) : 512 ≤ 2 ^ w :=
  le_trans (by decide : 512 ≤ 2 ^ 9) (Nat.pow_le_pow_right (by decide) hw)

private lemma sb_pow_half {w : ℕ} (hw : 9 ≤ w) : 2 ^ w = 2 * 2 ^ (w - 1) := by
  calc 2 ^ w = 2 ^ ((w - 1) + 1) := by congr 1; omega
    _ = 2 * 2 ^ (w - 1) := pow_succ' 2 (w - 1)

private lemma sb_half_of_mul {w c x : ℕ} (hw : 9 ≤ w) (hc : 2 ≤ c) (h : c * x < 2 ^ w) :
    x < 2 ^ (w - 1) := by
  have hp := sb_pow_half hw
  have h2 : 2 * x ≤ c * x := Nat.mul_le_mul_right x hc
  omega

private lemma sb_not_mem_300 {l : List ℕ} (hl : ∀ y ∈ l, y < 300) {x : ℕ} (hx : 300 ≤ x) :
    x ∉ l := fun h => absurd (hl x h) (by omega)

private lemma sb_not_mem_sub {l1 l2 : List ℕ} (hsub : ∀ y ∈ l1, y ∈ l2) {x : ℕ}
    (hx : x ∉ l2) : x ∉ l1 := fun h => hx (hsub x h)

private lemma sb_ne_of_not_mem {l : List ℕ} {d x : ℕ} (hd : d ∈ l) (hx : x ∉ l) : x ≠ d :=
  fun h => hx (h ▸ hd)

private lemma sb_ne_300 {s x : ℕ} (hs : s < 300) (hx : 300 ≤ x) : s ≠ x := by omega

private lemma sb_300_ne {x s : ℕ} (hx : 300 ≤ x) (hs : s < 300) : x ≠ s := by omega

private lemma sb_lt_300 {s x : ℕ} (hs : s < 300) (hx : 300 ≤ x) : s < x := by omega

private lemma sb_32 {x : ℕ} (hx : 300 ≤ x) : 32 ≤ x := by omega

private lemma sb_ge_add {a b c : ℕ} (h : a ≤ b) : a ≤ b + c :=
  le_trans h (Nat.le_add_right b c)

private lemma sb_add_lt_of_le {a b c d : ℕ} (h1 : a + c ≤ d) (h2 : b < c) : a + b < d := by omega

private lemma sb_add_ne_add {d a b : ℕ} (h : a ≠ b) : d + a ≠ d + b := by omega

private lemma sb_ne_add_pos {d b : ℕ} (h : 0 < b) : d ≠ d + b := by omega

private lemma sb_rg_sub {x a b c d : ℕ} (h1 : a ≤ c) (h2 : d ≤ b) (h : x < a ∨ b ≤ x) :
    x < c ∨ d ≤ x :=
  h.imp (fun hx => lt_of_lt_of_le hx h1) (fun hx => le_trans h2 hx)

private lemma sb_rg_ne {x d k c : ℕ} (hc : c < k) (h : x < d ∨ d + k ≤ x) : x ≠ d + c := by omega

private lemma sb_rg_ne0 {x d k : ℕ} (hk : 0 < k) (h : x < d ∨ d + k ≤ x) : x ≠ d := by omega

private lemma sb_2d_lt {a b m n : ℕ} (ha : a < m) (hb : b < n) : a * n + b < m * n :=
  calc a * n + b < a * n + n := Nat.add_lt_add_left hb _
    _ = (a + 1) * n := by ring
    _ ≤ m * n := Nat.mul_le_mul_right n ha

private lemma sb_idx_le {p c i n m : ℕ} (hi : i < n) (h : p + c * n ≤ m) :
    p + c * i + c ≤ m := by
  have h1 : c * (i + 1) ≤ c * n := Nat.mul_le_mul_left c hi
  rw [Nat.mul_add, Nat.mul_one] at h1
  omega

private lemma sb_idx_lt {p c i n d m : ℕ} (hi : i < n) (hd : d < c) (h : p + c * n ≤ m) :
    p + c * i + d < m :=
  sb_add_lt_of_le (sb_idx_le hi h) hd

private lemma sb_idx_lt0 {p c i n m : ℕ} (hi : i < n) (hc : 0 < c) (h : p + c * n ≤ m) :
    p + c * i < m := by simpa using sb_idx_lt hi hc h

private lemma sb_row_lt_row {p c k i t : ℕ} (hk : k < i) (ht : t < c) :
    p + c * k + t < p + c * i :=
  sb_idx_lt hk ht le_rfl

private def SbRem (r0 c r1 : ℕ) : Prop := r0 - c ≤ r1

private lemma sb_rem_of {r0 r1 a : ℕ} (h : r0 - a ≤ r1) : SbRem r0 a r1 := h

private lemma sb_rem_out {r0 r1 a : ℕ} (h : SbRem r0 a r1) : r0 - a ≤ r1 := h

private lemma sb_rem_sub {r0 r1 a b : ℕ} (h1 : r0 - a ≤ r1) (hab : a ≤ b) : r0 - b ≤ r1 := by
  omega

private lemma sb_rem_step {r0 r1 a b : ℕ} (h0 : a + b ≤ r0) (h1 : SbRem r0 a r1) : b ≤ r1 := by
  dsimp only [SbRem] at h1; omega

private lemma sb_rem_trans {r0 r1 r2 a b : ℕ} (h1 : SbRem r0 a r1) (h2 : SbRem r1 b r2) :
    SbRem r0 (a + b) r2 := by
  dsimp only [SbRem] at h1 h2 ⊢; omega

private lemma sb_rem_mono {r0 r1 a b : ℕ} (h1 : SbRem r0 a r1) (hab : a ≤ b) : SbRem r0 b r1 :=
  sb_rem_sub h1 hab

private lemma sb_rem_lin {w r0 r1 r2 a1 b1 a2 b2 a3 b3 : ℕ}
    (h1 : SbRem r0 (a1 * w + b1) r1) (h2 : SbRem r1 (a2 * w + b2) r2)
    (ha : a1 + a2 = a3) (hb : b1 + b2 = b3) :
    SbRem r0 (a3 * w + b3) r2 := by
  subst ha; subst hb; dsimp only [SbRem] at h1 h2 ⊢; rw [Nat.add_mul]; omega

private lemma sb_need0 {w r0 a b A B : ℕ} (h0 : A * w + B ≤ r0) (ha : a ≤ A) (hb : b ≤ B) :
    a * w + b ≤ r0 :=
  le_trans (sb_lin_le w ha hb) h0

private lemma sb_need {w r0 rk a b c d A B : ℕ} (h0 : A * w + B ≤ r0)
    (hr : SbRem r0 (a * w + b) rk) (ha : a + c ≤ A) (hb : b + d ≤ B) :
    c * w + d ≤ rk := by
  have h1 : (a + c) * w + (b + d) ≤ r0 := le_trans (sb_lin_le w ha hb) h0
  dsimp only [SbRem] at hr; rw [Nat.add_mul] at h1; omega

private def SbEv (w R A : ℕ) (Dc wm : ℕ → ℕ) (e : HExpr) (v : ℕ) : Prop :=
  e.LoadsGe 32 w R A Dc wm ∧ evalHExpr w R A Dc wm e = some v

private lemma sb_ev_c {w R A : ℕ} {Dc wm : ℕ → ℕ} {c : ℕ} (hc : c < 2 ^ w) :
    SbEv w R A Dc wm (eC c) c :=
  ⟨trivial, evalHExpr_const hc⟩

private lemma sb_ev_c9 {w R A : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w) {c : ℕ} (hc : c < 512) :
    SbEv w R A Dc wm (eC c) c :=
  sb_ev_c (lt_of_lt_of_le hc (sb_512 hw))

private lemma sb_ev_v {w R A : ℕ} {Dc wm : ℕ → ℕ} {s v : ℕ} (hs : wm s = v) :
    SbEv w R A Dc wm (eV s) v :=
  ⟨trivial, by rw [← hs]; exact evalHExpr_var s⟩

private lemma sb_ev_add {w R A : ℕ} {Dc wm : ℕ → ℕ} {e1 e2 : HExpr} {a b : ℕ}
    (h1 : SbEv w R A Dc wm e1 a) (h2 : SbEv w R A Dc wm e2 b) (hlt : a + b < 2 ^ w) :
    SbEv w R A Dc wm (eAdd e1 e2) (a + b) :=
  ⟨⟨h1.1, h2.1⟩, evalHExpr_add h1.2 h2.2 hlt⟩

private lemma sb_ev_mul {w R A : ℕ} {Dc wm : ℕ → ℕ} {e1 e2 : HExpr} {a b : ℕ}
    (h1 : SbEv w R A Dc wm e1 a) (h2 : SbEv w R A Dc wm e2 b)
    (hab : a * b < 2 ^ w) (hb : b < 2 ^ (w - 1)) :
    SbEv w R A Dc wm (eMul e1 e2) (a * b) :=
  ⟨⟨h1.1, h2.1⟩, evalHExpr_mul h1.2 h2.2 hab hb⟩

private lemma sb_ev_load {w R A : ℕ} {Dc wm : ℕ → ℕ} {e : HExpr} {a v : ℕ}
    (h1 : SbEv w R A Dc wm e a) (h32 : 32 ≤ a) (hm : wm a = v) :
    SbEv w R A Dc wm (eLoad e) v :=
  ⟨⟨h1.1, a, h1.2, h32⟩, (evalHExpr_load h1.2).trans (congrArg some hm)⟩

private lemma sb_ev_add_c {w R A : ℕ} {Dc wm : ℕ → ℕ} {s a c : ℕ}
    (hs : wm s = a) (hlt : a + c < 2 ^ w) :
    SbEv w R A Dc wm (eAdd (eV s) (eC c)) (a + c) :=
  sb_ev_add (sb_ev_v hs) (sb_ev_c (by omega)) hlt

private lemma sb_ev_load_v {w R A : ℕ} {Dc wm : ℕ → ℕ} {s a v : ℕ}
    (hs : wm s = a) (h32 : 32 ≤ a) (hm : wm a = v) :
    SbEv w R A Dc wm (eLoad (eV s)) v :=
  sb_ev_load (sb_ev_v hs) h32 hm

private lemma sb_ev_load_c {w R A : ℕ} {Dc wm : ℕ → ℕ} {s a c v : ℕ}
    (hs : wm s = a) (h32 : 32 ≤ a) (hlt : a + c < 2 ^ w) (hm : wm (a + c) = v) :
    SbEv w R A Dc wm (eLoad (eAdd (eV s) (eC c))) v :=
  sb_ev_load (sb_ev_add_c hs hlt) (by omega) hm

private lemma sb_ev_add_cmul {w R A : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w) {s1 c s2 a i : ℕ}
    (hc : c < 512) (h1 : wm s1 = a) (h2 : wm s2 = i)
    (hi : i < 2 ^ (w - 1)) (hlt : a + c * i < 2 ^ w) :
    SbEv w R A Dc wm (eAdd (eV s1) (eMul (eC c) (eV s2))) (a + c * i) :=
  sb_ev_add (sb_ev_v h1) (sb_ev_mul (sb_ev_c9 hw hc) (sb_ev_v h2) (by omega) hi) hlt

private lemma sb_assign {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (dst : ℕ) (e : HExpr) (cw cc rem : ℕ) {v : ℕ}
    (hd : e.depth ≤ 32) (hvi : sbVarsInB e = true)
    (hc : (sbCostP e).1 ≤ cw ∧ (sbCostP e).2 + 24 ≤ cc)
    (hwm : ∀ x, wm x < 2 ^ w) (hev : SbEv w R A Dc wm e v)
    (hrem : cw * w + cc ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst e) wm om rem = some (wm', om, rem') ∧
      SbRem rem (cw * w + cc) rem' ∧ (∀ x, wm' x < 2 ^ w) ∧ wm' dst = v ∧
      (∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have h512 := sb_512 hw
  have hcle : hExprCost w e + 24 ≤ cw * w + cc := by
    rw [sb_cost_eq, Nat.add_assoc]; exact sb_lin_le w hc.1 hc.2
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc) (dst := dst) (e := e)
      (om := om) (rem := rem) (val := v) (by omega) hd (sb_vi (by omega) hvi)
      hwm hev.1 hev.2 (le_trans hcle hrem)
  exact ⟨wm', rem', he, sb_rem_sub hr hcle, hw', hv, hf⟩

private lemma sb_store {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (aE vE : HExpr) (cw cc rem : ℕ) {addr v : ℕ}
    (hd1 : aE.depth ≤ 32) (hd2 : 1 + vE.depth ≤ 32)
    (hv1 : sbVarsInB aE = true) (hv2 : sbVarsInB vE = true)
    (hc : (sbCostP aE).1 + (sbCostP vE).1 ≤ cw ∧ (sbCostP aE).2 + (sbCostP vE).2 + 30 ≤ cc)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : SbEv w R A Dc wm aE addr) (hv : SbEv w R A Dc wm vE v)
    (hrem : cw * w + cc ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hStore aE vE) wm om rem = some (wm', om, rem') ∧
      SbRem rem (cw * w + cc) rem' ∧ (∀ x, wm' x < 2 ^ w) ∧ wm' addr = v ∧
      (∀ x, 32 ≤ x → x ≠ addr → wm' x = wm x) := by
  have h512 := sb_512 hw
  have hcle : hExprCost w aE + hExprCost w vE + 30 ≤ cw * w + cc := by
    rw [sb_cost_eq, sb_cost_eq]
    have h1 := sb_lin_le w hc.1 hc.2
    rw [Nat.add_mul] at h1
    omega
  obtain ⟨wm', rem', he, hr, hw', hv', hf⟩ :=
    hDoStore (R := R) (A := A) (u := u) (Dc := Dc) (addrE := aE) (valE := vE)
      (om := om) (rem := rem) (addr := addr) (val := v) (by omega) hd1 hd2
      (sb_vi (by omega) hv1) (sb_vi (by omega) hv2) hwm ha.1 hv.1 ha.2 hv.2 (le_trans hcle hrem)
  exact ⟨wm', rem', he, sb_rem_sub hr hcle, hw', hv', hf⟩

private def sbSeqPre : List MemStmt → MemStmt → MemStmt
  | [], t => t
  | s :: ss, t => .seq s (sbSeqPre ss t)

private lemma sb_for0_sum {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (idx bnd : ℕ) (hidx : 32 ≤ idx ∧ idx < 300) (hbnd : 32 ≤ bnd ∧ bnd < 300)
    (hne : idx ≠ bnd) (hiE : HExpr) (body : MemStmt) (hcw hcc : ℕ) (stepC : ℕ → ℕ)
    (hhiD : hiE.depth ≤ 32) (hhiV : sbVarsInB hiE = true)
    (hcost : (sbCostP hiE).1 ≤ hcw ∧ (sbCostP hiE).2 + 102 ≤ hcc)
    (wm om : ℕ → ℕ) (rem hi : ℕ) (hwm : ∀ x, wm x < 2 ^ w) (hhi_w : hi < 2 ^ w)
    (hhi_ev : ∀ wm1, (∀ x, 32 ≤ x → x ≠ idx → wm1 x = wm x) → SbEv w R A Dc wm1 hiE hi)
    (P : ℕ → (ℕ → ℕ) → Prop)
    (hP_frame : ∀ k wm₁ wm₂, (∀ x, 32 ≤ x → wm₁ x = wm₂ x) → P k wm₁ → P k wm₂)
    (hP_init : ∀ wm2, (∀ x, 32 ≤ x → x ≠ idx → x ≠ bnd → wm2 x = wm x) → P 0 wm2)
    (hStep : ∀ (k : Fin hi) wm1 om1 rem1, wm1 idx = k.val → wm1 bnd = hi →
      P k.val wm1 → (∀ x, wm1 x < 2 ^ w) → stepC k.val ≤ rem1 →
      ∃ wm2 rem2,
        evalMemStmt w R A u Dc body wm1 om1 rem1 = some (wm2, om1, rem2) ∧
        SbRem rem1 (stepC k.val) rem2 ∧ wm2 idx = k.val ∧ wm2 bnd = hi ∧
        P (k.val + 1) (Function.update wm2 idx (k.val + 1)))
    (hrem : hcw * w + hcc + (∑ k : Fin hi, (stepC k.val + 174)) ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hForRange idx bnd (eC 0) hiE body) wm om rem =
        some (wm', om, rem') ∧
      SbRem rem (hcw * w + hcc + (∑ k : Fin hi, (stepC k.val + 174))) rem' ∧
      (∀ x, wm' x < 2 ^ w) ∧ P hi wm' := by
  have h512 := sb_512 hw
  have hw1 : 1 ≤ w := by omega
  have h300 : 300 ≤ 2 ^ w := by omega
  have hcle : (hExprCost w (eC 0) + 24) + (hExprCost w hiE + 24) +
      ((∑ k : Fin (hi - 0), (stepC (0 + k.val) + 174)) + 36) ≤
      hcw * w + hcc + (∑ k : Fin hi, (stepC k.val + 174)) := by
    have h0 : hExprCost w (eC 0) = 18 := rfl
    have h1 := sb_lin_le w hcost.1 hcost.2
    have hs : (∑ k : Fin (hi - 0), (stepC (0 + k.val) + 174)) =
        ∑ k : Fin hi, (stepC k.val + 174) := by
      simp only [Nat.sub_zero, Nat.zero_add]
    rw [h0, sb_cost_eq w hiE, hs]
    omega
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun n wm' =>
    wm' bnd = hi ∧ wm' idx = hi - n ∧ (0 < n → wm' idx < hi) ∧ P (hi - n) wm'
  obtain ⟨wm', rem', he, hr, hIF⟩ :=
    evalMemStmt_hForRange_run_sum_om (R := R) (A := A) (u := u) (Dc := Dc) hw1
      idx bnd ⟨hidx.1, lt_of_lt_of_le hidx.2 h300⟩ ⟨hbnd.1, lt_of_lt_of_le hbnd.2 h300⟩
      hne (eC 0) hiE body stepC (by decide) hhiD trivial (sb_vi h300 hhiV)
      wm om rem 0 hi hwm trivial (evalHExpr_const (by omega)) hhi_ev (Nat.zero_le _) hhi_w
      Inv
      (fun n wm₁ wm₂ hfr ⟨hb, hi', hlt, hP⟩ =>
        ⟨(hfr bnd hbnd.1).symm.trans hb, (hfr idx hidx.1).symm.trans hi',
          fun hn => (hfr idx hidx.1).symm ▸ hlt hn, hP_frame (hi - n) wm₁ wm₂ hfr hP⟩)
      (fun wm2 hinit => by
        have hb : wm2 bnd = hi := by rw [hinit bnd hbnd.1, Function.update_self]
        have hi' : wm2 idx = 0 := by
          rw [hinit idx hidx.1, Function.update_of_ne hne, Function.update_self]
        have hsub : hi - (hi - 0) = 0 := by omega
        refine ⟨hb, by omega, fun hn => by omega, ?_⟩
        rw [hsub]
        exact hP_init wm2 fun x hx hxi hxb => by
          rw [hinit x hx, Function.update_of_ne hxb, Function.update_of_ne hxi])
      (fun _ _ ⟨hb, hi', hlt, _⟩ => ⟨hb, hi', hlt⟩)
      (fun n wm1 om1 rem1 hn hn_le ⟨hb, hi', _, hP⟩ hwm1 hrem1 => by
        have hk : hi - n < hi := by omega
        obtain ⟨wm2, rem2, he2, hr2, hi2, hb2, hP2⟩ :=
          hStep ⟨hi - n, hk⟩ wm1 om1 rem1 hi' hb hP hwm1 hrem1
        have hsub : hi - (n - 1) = (hi - n) + 1 := by omega
        refine ⟨wm2, rem2, he2, hr2, hi2.trans hi'.symm, hb2.trans hb.symm, ?_⟩
        rw [hi']
        refine ⟨by rw [Function.update_of_ne hne.symm, hb2],
          by rw [Function.update_self, hsub],
          fun hn1 => by rw [Function.update_self]; omega,
          by rw [hsub]; exact hP2⟩)
      (le_trans hcle hrem)
  have hwm' := (evalMemStmt_props w R A u Dc hw1 rem _ wm om wm' om rem' he hwm).2
  have hP0 : P hi wm' := by simpa only [Nat.sub_zero] using hIF.2.2.2
  exact ⟨wm', rem', he, sb_rem_sub hr hcle, hwm', hP0⟩

/-! ##### Pure list, prefix-sum, and memory-framing helpers -/

private lemma sb_nodup_len_le {α : Type*} [Fintype α] {l : List α}
    (hnd : l.Nodup) : l.length ≤ Fintype.card α := by
  classical
  rw [← List.toFinset_card_of_nodup hnd]; exact Finset.card_le_univ _

private lemma sb_inc_dem_le (N : WireNetworkSpec) (v : N.V) :
    (incDemSrc N v).length + (incDemDst N v).length ≤ 2 * Fintype.card N.I := by
  have h1 := sb_nodup_len_le (incDemSrc_nodup N v)
  have h2 := sb_nodup_len_le (incDemDst_nodup N v)
  omega

private lemma sb_inc_sup_le (N : WireNetworkSpec) (v : N.V) :
    (incSupSrc N v).length + (incSupDst N v).length ≤ 2 * Fintype.card N.E := by
  have h1 := sb_nodup_len_le (incSupSrc_nodup N v)
  have h2 := sb_nodup_len_le (incSupDst_nodup N v)
  omega

private lemma sb_sum_map_le {α : Type*} (f : α → ℕ) (M : ℕ) :
    ∀ (l : List α), (∀ x ∈ l, f x ≤ M) → (l.map f).sum ≤ l.length * M
  | [], _ => by simp
  | x :: xs, h => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have hx := h x List.mem_cons_self
    have hxs := sb_sum_map_le f M xs (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

private lemma sb_sum_fin_le_const {n M : ℕ} (f : Fin n → ℕ) (h : ∀ i, f i ≤ M) :
    ∑ i : Fin n, f i ≤ n * M :=
  calc ∑ i : Fin n, f i ≤ ∑ _ : Fin n, M := Finset.sum_le_sum fun i _ => h i
    _ = n * M := by simp

private lemma sb_finPrefixTake_mono {m : ℕ} (f : Fin m → ℕ) {a b : ℕ} (h : a ≤ b) :
    finPrefixTake f a ≤ finPrefixTake f b := by
  simp only [finPrefixTake]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hj : j.val < a
  · rw [if_pos hj, if_pos (lt_of_lt_of_le hj h)]
  · rw [if_neg hj]; exact Nat.zero_le _

private lemma sb_finPrefixTake_step_le {m : ℕ} (f : Fin m → ℕ) (i : Fin m) :
    finPrefixTake f i.val + f i ≤ ∑ j : Fin m, f j := by
  rw [← finPrefixTake_full f, ← finPrefixTake_succ f i.isLt]
  exact sb_finPrefixTake_mono f i.isLt

private def sbTakeFlat {α : Type*} {n : ℕ} (f : Fin n → List α) (k : ℕ) : List α :=
  ((List.finRange k).map fun i => if hi : i.val < n then f ⟨i.val, hi⟩ else []).flatten

private lemma sb_takeFlat_zero {α : Type*} {n : ℕ} (f : Fin n → List α) :
    sbTakeFlat f 0 = [] := by simp [sbTakeFlat]

private lemma sb_takeFlat_succ {α : Type*} {n : ℕ} (f : Fin n → List α) (k : Fin n) :
    sbTakeFlat f (k.val + 1) = sbTakeFlat f k.val ++ f k := by
  dsimp only [sbTakeFlat]
  rw [List.finRange_succ_last, List.map_append, List.flatten_append]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.map_map, Function.comp_def, Fin.val_castSucc, Fin.val_last, dif_pos k.isLt, Fin.eta]

private lemma sb_takeFlat_len {α : Type*} {n : ℕ} (f : Fin n → List α) :
    ∀ {k : ℕ}, k ≤ n → (sbTakeFlat f k).length = finPrefixTake (fun i => (f i).length) k
  | 0, _ => by rw [sb_takeFlat_zero, finPrefixTake_zero]; rfl
  | k + 1, hk => by
    have hk' : k < n := hk
    rw [sb_takeFlat_succ f ⟨k, hk'⟩, List.length_append, sb_takeFlat_len f (Nat.le_of_lt hk'),
      finPrefixTake_succ (fun i => (f i).length) hk']

private lemma sb_takeFlat_full {α : Type*} {n : ℕ} (f : Fin n → List α) :
    sbTakeFlat f n = (List.finRange n).flatMap f := by
  dsimp only [sbTakeFlat]
  rw [List.flatMap_def]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  rw [dif_pos i.isLt, Fin.eta]

private lemma sb_flatMap_len {α : Type*} {n : ℕ} (f : Fin n → List α) :
    ((List.finRange n).flatMap f).length = ∑ i : Fin n, (f i).length := by
  rw [← sb_takeFlat_full f, sb_takeFlat_len f le_rfl, finPrefixTake_full]

private lemma sb_s1Hdr_le {N : WireNetworkSpec} {H' : ℝ}
    (S_rn : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S_rn)
    (libOff basePtr : ℕ) :
    s1HdrSize ≤ (s1StaticWords S_rn E libOff basePtr).length := by
  dsimp only [s1StaticWords]; rw [List.length_append, s1StaticHdr_length]; omega

private lemma sb_fg_hdr_range {wm : ℕ → ℕ} {fgPtr : ℕ} {sh : FGShape} {S : CanonSlots sh}
    {numV numA : ℕ} {cV : Fin numV ≃ sh.Pos} {cA : Fin numA ≃ sh.Arc} {lo hi : ℕ}
    (hF : FGMem wm fgPtr S cV cA lo hi) : lo ≤ fgPtr ∧ fgPtr + 4 ≤ hi := by
  rcases hF with ⟨_, _, h2, h3, h4, h5, _, _⟩
  exact ⟨h2, by omega⟩

private def sbDescRow {sh sh' : FGShape} {D : LocalData sh sh'}
    {S : CanonSlots sh} {S' : CanonSlots sh'} {lib : List TermCircuit} {libEq : ℕ}
    (St : FlatStep D S S' lib libEq) {numV : ℕ} (oldCV : Fin numV ≃ sh.Pos)
    (wm : ℕ → ℕ) (d : ℕ) (w' : sh'.Pos) (lo hi : ℕ) : Prop :=
  let pK := St.pK w'
  let ch := St.children w'
  wm d = S'.nBits w' ∧ wm (d + 1) = St.τ w' ∧ wm (d + 2) = pK.numHid ∧
  (0 < pK.ops.length →
    lo ≤ wm (d + 3) ∧ wm (d + 3) + 7 * pK.ops.length ≤ hi ∧
    SymOpsMem wm (wm (d + 3)) lo hi pK.ops) ∧
  wm (d + 4) = pK.ops.length ∧ wm (d + 5) = ch.length ∧
  (0 < ch.length →
    lo ≤ wm (d + 6) ∧ wm (d + 6) + 3 * ch.length ≤ hi ∧
    ∀ i : Fin ch.length,
      let c := wm (d + 6) + 3 * i.val
      let cp := St.copies w' i
      wm c = (oldCV.symm (ch[i.val]'i.isLt).1).val ∧
      (0 < cp.length → lo ≤ wm (c + 1) ∧ wm (c + 1) + 3 * cp.length ≤ hi ∧
        ∀ j : Fin cp.length,
          let r := cp[j.val]'j.isLt
          let q := wm (c + 1) + 3 * j.val
          wm q = r.1 ∧ wm (q + 1) = r.2.1 ∧ wm (q + 2) = r.2.2) ∧
      wm (c + 2) = cp.length)

private lemma sb_descRow_frame_mono {sh sh' : FGShape} {D : LocalData sh sh'}
    {S : CanonSlots sh} {S' : CanonSlots sh'} {lib : List TermCircuit} {libEq : ℕ}
    {St : FlatStep D S S' lib libEq} {numV : ℕ} {oldCV : Fin numV ≃ sh.Pos}
    {wm1 wm2 : ℕ → ℕ} {d : ℕ} {w' : sh'.Pos} {lo1 hi1 lo2 hi2 : ℕ}
    (hlo : lo2 ≤ lo1) (hhi : hi1 ≤ hi2)
    (hRow : ∀ t < 7, wm2 (d + t) = wm1 (d + t))
    (hHp : ∀ x, lo1 ≤ x → x < hi1 → wm2 x = wm1 x)
    (h : sbDescRow St oldCV wm1 d w' lo1 hi1) :
    sbDescRow St oldCV wm2 d w' lo2 hi2 := by
  rcases h with ⟨d0, d1, d2, d3, d4, d5, d6⟩
  have hr0 : wm2 d = wm1 d := by simpa using hRow 0 (by decide)
  refine ⟨hr0.trans d0, (hRow 1 (by decide)).trans d1, (hRow 2 (by decide)).trans d2,
    ?_, (hRow 4 (by decide)).trans d4, (hRow 5 (by decide)).trans d5, ?_⟩
  · intro hpK
    obtain ⟨a, b, c⟩ := d3 hpK
    rw [hRow 3 (by decide)]
    exact ⟨le_trans hlo a, le_trans b hhi,
      symOpsMem_mono hlo hhi (symOpsMem_frame c
        (fun x hx1 hx2 => hHp x (by omega) (by omega)) hHp)⟩
  · intro hch
    obtain ⟨a, b, ci⟩ := d6 hch
    rw [hRow 6 (by decide)]
    refine ⟨le_trans hlo a, le_trans b hhi, fun i => ?_⟩
    obtain ⟨c0, c1, c2⟩ := ci i
    have hce : ∀ t < 3, wm2 (wm1 (d + 6) + 3 * i.val + t) = wm1 (wm1 (d + 6) + 3 * i.val + t) :=
      fun t ht => hHp _ (sb_ge_add (sb_ge_add a)) (sb_idx_lt i.isLt ht b)
    have hce0 : wm2 (wm1 (d + 6) + 3 * i.val) = wm1 (wm1 (d + 6) + 3 * i.val) := by
      simpa using hce 0 (by decide)
    refine ⟨hce0.trans c0, fun hcp => ?_, (hce 2 (by decide)).trans c2⟩
    obtain ⟨p0, p1, p2⟩ := c1 hcp
    rw [hce 1 (by decide)]
    refine ⟨le_trans hlo p0, le_trans p1 hhi, fun j => ?_⟩
    obtain ⟨j0, j1, j2⟩ := p2 j
    have hpe : ∀ t < 3,
        wm2 (wm1 (wm1 (d + 6) + 3 * i.val + 1) + 3 * j.val + t) =
          wm1 (wm1 (wm1 (d + 6) + 3 * i.val + 1) + 3 * j.val + t) :=
      fun t ht => hHp _ (sb_ge_add (sb_ge_add p0)) (sb_idx_lt j.isLt ht p1)
    have hpe0 : wm2 (wm1 (wm1 (d + 6) + 3 * i.val + 1) + 3 * j.val) =
        wm1 (wm1 (wm1 (d + 6) + 3 * i.val + 1) + 3 * j.val) := by
      simpa using hpe 0 (by decide)
    exact ⟨hpe0.trans j0, (hpe 1 (by decide)).trans j1, (hpe 2 (by decide)).trans j2⟩

private lemma sb_nao_frame {sh' : FGShape} {S' : CanonSlots sh'} {numV numA' naoP hp1 : ℕ}
    {cV : Fin numV ≃ sh'.Pos} {cA' : Fin numA' ≃ sh'.Arc} {wm wm' : ℕ → ℕ}
    (h300 : 300 ≤ naoP) (hend : naoP + 2 * numA' ≤ hp1)
    (hfr : ∀ x, 300 ≤ x → x < hp1 → wm' x = wm x)
    (hNAO : ∀ e : Fin numA',
      (∃ (k0 : Fin numV) (j0 : Fin (S'.outDeg (cV k0))),
        (S'.outSlots (cV k0) j0).1 = cA' e ∧ wm (naoP + 2 * e.val) = S'.outOff (cV k0) j0) ∧
      (∃ (k1 : Fin numV) (j1 : Fin (S'.inDeg (cV k1))),
        (S'.inSlots (cV k1) j1).1 = cA' e ∧ wm (naoP + 2 * e.val + 1) = S'.inOff (cV k1) j1)) :
    ∀ e : Fin numA',
      (∃ (k0 : Fin numV) (j0 : Fin (S'.outDeg (cV k0))),
        (S'.outSlots (cV k0) j0).1 = cA' e ∧ wm' (naoP + 2 * e.val) = S'.outOff (cV k0) j0) ∧
      (∃ (k1 : Fin numV) (j1 : Fin (S'.inDeg (cV k1))),
        (S'.inSlots (cV k1) j1).1 = cA' e ∧ wm' (naoP + 2 * e.val + 1) = S'.inOff (cV k1) j1) :=
  fun e => by
    have h0 := hfr (naoP + 2 * e.val) (sb_ge_add h300) (sb_idx_lt0 e.isLt (by decide) hend)
    have h1 := hfr (naoP + 2 * e.val + 1) (sb_ge_add (sb_ge_add h300))
      (sb_idx_lt e.isLt (by decide) hend)
    rw [h0, h1]; exact hNAO e

private lemma sb_progRow_frame {wm wm' : ℕ → ℕ} {progArr numΓ nV hpLo hp1 tot : ℕ}
    {ops : List SymOp} {γ : Fin numΓ} {v₀ : Fin nV}
    (h300_lo : 300 ≤ hpLo) (h300_p : 300 ≤ progArr) (hpEnd : progArr + 4 * (numΓ * nV) ≤ hp1)
    (hfr : ∀ x, 300 ≤ x → x < hp1 → wm' x = wm x)
    (h0 : wm (progArr + 4 * (γ.val * nV + v₀.val)) = tot)
    (h1 : hpLo ≤ wm (progArr + 4 * (γ.val * nV + v₀.val) + 2))
    (h2 : wm (progArr + 4 * (γ.val * nV + v₀.val) + 2) + 7 * ops.length ≤ hp1)
    (h3 : wm (progArr + 4 * (γ.val * nV + v₀.val) + 3) = ops.length)
    (h4 : SymOpsMem wm (wm (progArr + 4 * (γ.val * nV + v₀.val) + 2)) hpLo hp1 ops) :
    wm' (progArr + 4 * (γ.val * nV + v₀.val)) = tot ∧
    hpLo ≤ wm' (progArr + 4 * (γ.val * nV + v₀.val) + 2) ∧
    wm' (progArr + 4 * (γ.val * nV + v₀.val) + 2) + 7 * ops.length ≤ hp1 ∧
    wm' (progArr + 4 * (γ.val * nV + v₀.val) + 3) = ops.length ∧
    SymOpsMem wm' (wm' (progArr + 4 * (γ.val * nV + v₀.val) + 2)) hpLo hp1 ops := by
  have hi := sb_2d_lt γ.isLt v₀.isLt
  have hr : ∀ d < 4, wm' (progArr + 4 * (γ.val * nV + v₀.val) + d) =
      wm (progArr + 4 * (γ.val * nV + v₀.val) + d) :=
    fun d hd => hfr _ (sb_ge_add (sb_ge_add h300_p)) (sb_idx_lt hi hd hpEnd)
  have hr0 : wm' (progArr + 4 * (γ.val * nV + v₀.val)) =
      wm (progArr + 4 * (γ.val * nV + v₀.val)) := by simpa using hr 0 (by decide)
  rw [hr0, hr 2 (by decide), hr 3 (by decide)]
  exact ⟨h0, h1, h2, h3, symOpsMem_frame h4
    (fun x hx1 hx2 => hfr x (by omega) (by omega))
    (fun x hx1 hx2 => hfr x (by omega) hx2)⟩

/-! ##### Clobber lists and straight-line blocks for `hBuildSubstDesc` -/

private def sbProlClobs : List ℕ :=
  [dvDescPtr, dvHeap, dvS5Ptr, dvS3Ptr, dvWorkF, dvWorkG, dvWorkH]

private def sbPre10Clobs : List ℕ :=
  [dvS0Ptr, dvS1Ptr, dvS2Ptr, dvAux1, dvAux2, dvSubstSitePtr, dvAux0]

private def sbPreCntClobs : List ℕ :=
  [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvAux0]

private def sbMid5Clobs : List ℕ :=
  [dvNewOpPtr, dvHeap, dvHidSum]

private def sbSiteLoopClobs : List ℕ :=
  [dvStageM, dvStageN] ++ buildSubstDescSiteClobs

private def sbVBodyClobs : List ℕ :=
  sbPre10Clobs ++ sbPreCntClobs ++ sbMid5Clobs ++ sbSiteLoopClobs ++ buildSubstDescCopiesClobs

private lemma sb_descClobs_lt300 : ∀ x ∈ buildSubstDescClobs, x < 300 := by decide
private lemma sb_prolClobs_sub : ∀ x ∈ sbProlClobs, x ∈ buildSubstDescClobs := by decide
private lemma sb_pre10_lt300 : ∀ x ∈ sbPre10Clobs, x < 300 := by decide
private lemma sb_preCnt_lt300 : ∀ x ∈ sbPreCntClobs, x < 300 := by decide
private lemma sb_mid5_lt300 : ∀ x ∈ sbMid5Clobs, x < 300 := by decide
private lemma sb_siteClobs_lt300 : ∀ x ∈ buildSubstDescSiteClobs, x < 300 := by decide
private lemma sb_siteLoopClobs_lt300 : ∀ x ∈ sbSiteLoopClobs, x < 300 := by decide
private lemma sb_copiesClobs_lt300 : ∀ x ∈ buildSubstDescCopiesClobs, x < 300 := by decide
private lemma sb_vBodyClobs_sub : ∀ x ∈ sbVBodyClobs, x ∈ buildSubstDescClobs := by decide
private lemma sb_vBodyClobs_lt300 : ∀ x ∈ sbVBodyClobs, x < 300 :=
  fun x hx => sb_descClobs_lt300 x (sb_vBodyClobs_sub x hx)
private lemma sb_pre10_sub_vb : ∀ x ∈ sbPre10Clobs, x ∈ sbVBodyClobs := by decide
private lemma sb_preCnt_sub_vb : ∀ x ∈ sbPreCntClobs, x ∈ sbVBodyClobs := by decide
private lemma sb_mid5_sub_vb : ∀ x ∈ sbMid5Clobs, x ∈ sbVBodyClobs := by decide
private lemma sb_siteLoop_sub_vb : ∀ x ∈ sbSiteLoopClobs, x ∈ sbVBodyClobs := by decide
private lemma sb_copies_sub_vb : ∀ x ∈ buildSubstDescCopiesClobs, x ∈ sbVBodyClobs := by decide
private lemma sb_site_sub_loop : ∀ x ∈ buildSubstDescSiteClobs, x ∈ sbSiteLoopClobs := by decide
private lemma sb_siteLoop_sub_desc : ∀ x ∈ sbSiteLoopClobs, x ∈ buildSubstDescClobs := by decide

private def sbIsPersist (x : ℕ) : Bool :=
  (32 ≤ x && x ≤ 48) || (50 ≤ x && x ≤ 59) || (63 ≤ x && x ≤ 75) || (x == 164) ||
    (200 ≤ x && x ≤ 203) || (205 ≤ x && x ≤ 211) || (x == 218) || (x == 219) ||
    (x == 265) || (x == 276)

private lemma sb_persist_chk0 :
    ([dvP0, dvP1, dvP2, dvCurFg].all fun x => !sbIsPersist x) = true := by decide
private lemma sb_persist_chk1 :
    (buildSubstPass1Clobs.all fun x => !sbIsPersist x) = true := by decide
private lemma sb_persist_chk2 :
    (buildSubstInitFGClobs.all fun x => !sbIsPersist x) = true := by decide
private lemma sb_persist_chk3 :
    (buildSubstDescClobs.all fun x => !sbIsPersist x) = true := by decide
private lemma sb_persist_chk4 :
    (allocAndExecFlatStepClobs.all fun x => !sbIsPersist x) = true := by decide

private lemma sb_buildSubstClobs_no_persist : ∀ x ∈ buildSubstClobs, sbIsPersist x = false := by
  intro x hx
  have hof : ∀ {l : List ℕ}, (l.all fun y => !sbIsPersist y) = true → x ∈ l →
      sbIsPersist x = false := fun hl hm => by
    have := List.all_eq_true.mp hl x hm; simpa using this
  simp only [buildSubstClobs, List.mem_append] at hx
  rcases hx with (((h | h) | h) | h) | h
  · exact hof sb_persist_chk0 h
  · exact hof sb_persist_chk1 h
  · exact hof sb_persist_chk2 h
  · exact hof sb_persist_chk3 h
  · exact hof sb_persist_chk4 h

private lemma sb_desc_prol {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    {hp1 planPtr basePtr oldFgPtr numV nV nE vhPtr vTbl aTbl rem : ℕ}
    (hwm : ∀ x, wm x < 2 ^ w)
    (hPl300 : 300 ≤ planPtr) (hPl11_w : planPtr + 11 < 2 ^ w)
    (hB300 : 300 ≤ basePtr) (hBnV_w : basePtr + s1OffNV < 2 ^ w)
    (hBnE_w : basePtr + s1OffNE < 2 ^ w)
    (hF300 : 300 ≤ oldFgPtr) (hF3_w : oldFgPtr + 3 < 2 ^ w)
    (hNumV_half : numV < 2 ^ (w - 1)) (hHpL0_w : hp1 + 7 * numV < 2 ^ w)
    (hHp : wm dvHeap = hp1) (hPl : wm dvPlanPtr = planPtr)
    (hTbl : wm dvTblPtr = basePtr) (hCF : wm dvCurFg = oldFgPtr)
    (hmNV : wm planPtr = numV) (hmVH : wm (planPtr + 11) = vhPtr)
    (hmnV : wm (basePtr + s1OffNV) = nV) (hmnE : wm (basePtr + s1OffNE) = nE)
    (hmVT : wm (oldFgPtr + 2) = vTbl) (hmAT : wm (oldFgPtr + 3) = aTbl)
    (hrem : 66 * w + 972 ≤ rem) :
    ∃ wm' rem',
      (∀ sTail wF rF, evalMemStmt w R A u Dc sTail wm' om rem' = some (wF, om, rF) →
        evalMemStmt w R A u Dc (sbSeqPre
          [ hAssign dvDescPtr (eV dvHeap),
            hAssign dvHeap (eAdd (eV dvHeap) (eMul (eC 7) (eLoad (eV dvPlanPtr)))),
            hAssign dvS5Ptr (eLoad (eAdd (eV dvTblPtr) (eC s1OffNV))),
            hAssign dvS3Ptr (eLoad (eAdd (eV dvPlanPtr) (eC 11))),
            hAssign dvWorkF (eLoad (eAdd (eV dvCurFg) (eC 2))),
            hAssign dvWorkG (eLoad (eAdd (eV dvCurFg) (eC 3))),
            hAssign dvWorkH (eLoad (eAdd (eV dvTblPtr) (eC s1OffNE))) ] sTail)
          wm om rem = some (wF, om, rF)) ∧
      SbRem rem (66 * w + 972) rem' ∧ (∀ x, wm' x < 2 ^ w) ∧
      wm' dvDescPtr = hp1 ∧ wm' dvHeap = hp1 + 7 * numV ∧ wm' dvS5Ptr = nV ∧
      wm' dvS3Ptr = vhPtr ∧ wm' dvWorkF = vTbl ∧ wm' dvWorkG = aTbl ∧ wm' dvWorkH = nE ∧
      (∀ x, 32 ≤ x → x ∉ sbProlClobs → wm' x = wm x) := by
  have hw1 : 1 ≤ w := by omega
  obtain ⟨w1, r1, e1, hr1, hw1', v1, f1⟩ :=
    sb_assign (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvDescPtr (eV dvHeap)
      0 48 rem (by decide) (by decide) (by decide) hwm (sb_ev_v hHp)
      (sb_need0 hrem (by decide) (by decide))
  have h1_hp : w1 dvHeap = hp1 := (f1 _ (by decide) (by decide)).trans hHp
  have h1_pl : w1 dvPlanPtr = planPtr := (f1 _ (by decide) (by decide)).trans hPl
  have h1_nv : w1 planPtr = numV := (f1 _ (sb_32 hPl300) (sb_300_ne hPl300 (by decide))).trans hmNV
  obtain ⟨w2, r2, e2, hr2, hw2', v2, f2⟩ :=
    sb_assign (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvHeap
      (eAdd (eV dvHeap) (eMul (eC 7) (eLoad (eV dvPlanPtr)))) 66 234 r1
      (by decide) (by decide) (by decide) hw1'
      (sb_ev_add (sb_ev_v h1_hp)
        (sb_ev_mul (sb_ev_c9 hw (by decide)) (sb_ev_load_v h1_pl (sb_32 hPl300) h1_nv)
          (by omega) hNumV_half) hHpL0_w)
      (sb_need hrem hr1 (by decide) (by decide))
  have hc2 : SbRem rem (66 * w + 282) r2 := sb_rem_lin hr1 hr2 (by decide) (by decide)
  have k2 : ∀ x, 32 ≤ x → x ∉ [dvDescPtr, dvHeap] → w2 x = wm x := fun x hx hn =>
    (f2 x hx (sb_ne_of_not_mem (by decide) hn)).trans
      (f1 x hx (sb_ne_of_not_mem (by decide) hn))
  obtain ⟨w3, r3, e3, hr3, hw3', v3, f3⟩ :=
    sb_assign (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvS5Ptr
      (eLoad (eAdd (eV dvTblPtr) (eC s1OffNV))) 0 138 r2
      (by decide) (by decide) (by decide) hw2'
      (sb_ev_load_c ((k2 _ (by decide) (by decide)).trans hTbl) (sb_32 hB300) hBnV_w
        ((k2 _ (sb_32 (sb_ge_add hB300))
          (sb_not_mem_300 (by decide) (sb_ge_add hB300))).trans hmnV))
      (sb_need hrem hc2 (by decide) (by decide))
  have hc3 : SbRem rem (66 * w + 420) r3 := sb_rem_lin hc2 hr3 (by decide) (by decide)
  have k3 : ∀ x, 32 ≤ x → x ∉ [dvDescPtr, dvHeap, dvS5Ptr] → w3 x = wm x := fun x hx hn =>
    (f3 x hx (sb_ne_of_not_mem (by decide) hn)).trans (k2 x hx (sb_not_mem_sub (by decide) hn))
  obtain ⟨w4, r4, e4, hr4, hw4', v4, f4⟩ :=
    sb_assign (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvS3Ptr
      (eLoad (eAdd (eV dvPlanPtr) (eC 11))) 0 138 r3
      (by decide) (by decide) (by decide) hw3'
      (sb_ev_load_c ((k3 _ (by decide) (by decide)).trans hPl) (sb_32 hPl300) hPl11_w
        ((k3 _ (sb_32 (sb_ge_add hPl300))
          (sb_not_mem_300 (by decide) (sb_ge_add hPl300))).trans hmVH))
      (sb_need hrem hc3 (by decide) (by decide))
  have hc4 : SbRem rem (66 * w + 558) r4 := sb_rem_lin hc3 hr4 (by decide) (by decide)
  have k4 : ∀ x, 32 ≤ x → x ∉ [dvDescPtr, dvHeap, dvS5Ptr, dvS3Ptr] → w4 x = wm x :=
    fun x hx hn => (f4 x hx (sb_ne_of_not_mem (by decide) hn)).trans
      (k3 x hx (sb_not_mem_sub (by decide) hn))
  obtain ⟨w5, r5, e5, hr5, hw5', v5, f5⟩ :=
    sb_assign (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvWorkF
      (eLoad (eAdd (eV dvCurFg) (eC 2))) 0 138 r4
      (by decide) (by decide) (by decide) hw4'
      (sb_ev_load_c ((k4 _ (by decide) (by decide)).trans hCF) (sb_32 hF300) (by omega)
        ((k4 _ (sb_32 (sb_ge_add hF300))
          (sb_not_mem_300 (by decide) (sb_ge_add hF300))).trans hmVT))
      (sb_need hrem hc4 (by decide) (by decide))
  have hc5 : SbRem rem (66 * w + 696) r5 := sb_rem_lin hc4 hr5 (by decide) (by decide)
  have k5 : ∀ x, 32 ≤ x → x ∉ [dvDescPtr, dvHeap, dvS5Ptr, dvS3Ptr, dvWorkF] → w5 x = wm x :=
    fun x hx hn => (f5 x hx (sb_ne_of_not_mem (by decide) hn)).trans
      (k4 x hx (sb_not_mem_sub (by decide) hn))
  obtain ⟨w6, r6, e6, hr6, hw6', v6, f6⟩ :=
    sb_assign (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvWorkG
      (eLoad (eAdd (eV dvCurFg) (eC 3))) 0 138 r5
      (by decide) (by decide) (by decide) hw5'
      (sb_ev_load_c ((k5 _ (by decide) (by decide)).trans hCF) (sb_32 hF300) hF3_w
        ((k5 _ (sb_32 (sb_ge_add hF300))
          (sb_not_mem_300 (by decide) (sb_ge_add hF300))).trans hmAT))
      (sb_need hrem hc5 (by decide) (by decide))
  have hc6 : SbRem rem (66 * w + 834) r6 := sb_rem_lin hc5 hr6 (by decide) (by decide)
  have k6 : ∀ x, 32 ≤ x → x ∉ [dvDescPtr, dvHeap, dvS5Ptr, dvS3Ptr, dvWorkF, dvWorkG] →
      w6 x = wm x := fun x hx hn =>
    (f6 x hx (sb_ne_of_not_mem (by decide) hn)).trans (k5 x hx (sb_not_mem_sub (by decide) hn))
  obtain ⟨w7, r7, e7, hr7, hw7', v7, f7⟩ :=
    sb_assign (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvWorkH
      (eLoad (eAdd (eV dvTblPtr) (eC s1OffNE))) 0 138 r6
      (by decide) (by decide) (by decide) hw6'
      (sb_ev_load_c ((k6 _ (by decide) (by decide)).trans hTbl) (sb_32 hB300) hBnE_w
        ((k6 _ (sb_32 (sb_ge_add hB300))
          (sb_not_mem_300 (by decide) (sb_ge_add hB300))).trans hmnE))
      (sb_need hrem hc6 (by decide) (by decide))
  have hc7 : SbRem rem (66 * w + 972) r7 := sb_rem_lin hc6 hr7 (by decide) (by decide)
  refine ⟨w7, r7, fun _ _ _ ht =>
    hMemStmt_seq_eq hw1 hwm e1 (hMemStmt_seq_eq hw1 hw1' e2 (hMemStmt_seq_eq hw1 hw2' e3
      (hMemStmt_seq_eq hw1 hw3' e4 (hMemStmt_seq_eq hw1 hw4' e5 (hMemStmt_seq_eq hw1 hw5' e6
        (hMemStmt_seq_eq hw1 hw6' e7 ht)))))),
    hc7, hw7',
    by rw [f7 _ (by decide) (by decide), f6 _ (by decide) (by decide),
      f5 _ (by decide) (by decide), f4 _ (by decide) (by decide),
      f3 _ (by decide) (by decide), f2 _ (by decide) (by decide), v1],
    by rw [f7 _ (by decide) (by decide), f6 _ (by decide) (by decide),
      f5 _ (by decide) (by decide), f4 _ (by decide) (by decide),
      f3 _ (by decide) (by decide), v2],
    by rw [f7 _ (by decide) (by decide), f6 _ (by decide) (by decide),
      f5 _ (by decide) (by decide), f4 _ (by decide) (by decide), v3],
    by rw [f7 _ (by decide) (by decide), f6 _ (by decide) (by decide),
      f5 _ (by decide) (by decide), v4],
    by rw [f7 _ (by decide) (by decide), f6 _ (by decide) (by decide), v5],
    by rw [f7 _ (by decide) (by decide), v6],
    v7,
    fun x hx hn => (f7 x hx (sb_ne_of_not_mem (by decide) hn)).trans
      (k6 x hx (sb_not_mem_sub (by decide) hn))⟩

private lemma sb_desc_pre10 {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    {hp1 vhPtr nBitsP vi nb tau nS siteArr rem : ℕ}
    (hwm : ∀ x, wm x < 2 ^ w)
    (hvi_half : vi < 2 ^ (w - 1))
    (hD300 : 300 ≤ hp1 + 7 * vi) (hD5_w : hp1 + 7 * vi + 5 < 2 ^ w)
    (hP300 : 300 ≤ vhPtr + 9 * vi) (hP6_w : vhPtr + 9 * vi + 6 < 2 ^ w)
    (hN300 : 300 ≤ nBitsP) (hN_w : nBitsP + vi < 2 ^ w)
    (hDP : wm dvDescPtr = hp1) (hS3 : wm dvS3Ptr = vhPtr)
    (hWD : wm dvWorkD = nBitsP) (hV : wm dvV = vi)
    (hmNB : wm (nBitsP + vi) = nb) (hm4 : wm (vhPtr + 9 * vi + 4) = tau)
    (hm5 : wm (vhPtr + 9 * vi + 5) = nS) (hm6 : wm (vhPtr + 9 * vi + 6) = siteArr)
    (hrem : 132 * w + 1356 ≤ rem) :
    let dRow := hp1 + 7 * vi
    let pRow := vhPtr + 9 * vi
    ∃ wm' rem',
      (∀ sTail wF rF, evalMemStmt w R A u Dc sTail wm' om rem' = some (wF, om, rF) →
        evalMemStmt w R A u Dc (sbSeqPre
          [ hAssign dvS0Ptr (eAdd (eV dvDescPtr) (eMul (eC 7) (eV dvV))),
            hAssign dvS1Ptr (eAdd (eV dvS3Ptr) (eMul (eC 9) (eV dvV))),
            hAssign dvS2Ptr (eLoad (eAdd (eV dvWorkD) (eV dvV))),
            hAssign dvAux1 (eLoad (eAdd (eV dvS1Ptr) (eC 4))),
            hAssign dvAux2 (eLoad (eAdd (eV dvS1Ptr) (eC 5))),
            hAssign dvSubstSitePtr (eLoad (eAdd (eV dvS1Ptr) (eC 6))),
            hStore (eV dvS0Ptr) (eV dvS2Ptr),
            hStore (eAdd (eV dvS0Ptr) (eC 1)) (eV dvAux1),
            hStore (eAdd (eV dvS0Ptr) (eC 5)) (eC 1),
            hAssign dvAux0 (eC 0) ] sTail) wm om rem = some (wF, om, rF)) ∧
      SbRem rem (132 * w + 1356) rem' ∧ (∀ x, wm' x < 2 ^ w) ∧
      wm' dvS0Ptr = dRow ∧ wm' dvS1Ptr = pRow ∧ wm' dvS2Ptr = nb ∧
      wm' dvAux1 = tau ∧ wm' dvAux2 = nS ∧ wm' dvSubstSitePtr = siteArr ∧ wm' dvAux0 = 0 ∧
      wm' dRow = nb ∧ wm' (dRow + 1) = tau ∧ wm' (dRow + 5) = 1 ∧
      (∀ x, 32 ≤ x → x ∉ sbPre10Clobs → x ≠ dRow → x ≠ dRow + 1 → x ≠ dRow + 5 →
        wm' x = wm x) := by
  intro dRow pRow
  have hw1 : 1 ≤ w := by omega
  obtain ⟨w1, r1, e1, hr1, hw1', v1, f1⟩ :=
    sb_assign (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvS0Ptr
      (eAdd (eV dvDescPtr) (eMul (eC 7) (eV dvV))) 66 204 rem
      (by decide) (by decide) (by decide) hwm
      (sb_ev_add_cmul hw (by decide) hDP hV hvi_half (by omega))
      (sb_need0 hrem (by decide) (by decide))
  obtain ⟨w2, r2, e2, hr2, hw2', v2, f2⟩ :=
    sb_assign (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvS1Ptr
      (eAdd (eV dvS3Ptr) (eMul (eC 9) (eV dvV))) 66 204 r1
      (by decide) (by decide) (by decide) hw1'
      (sb_ev_add_cmul hw (by decide) ((f1 _ (by decide) (by decide)).trans hS3)
        ((f1 _ (by decide) (by decide)).trans hV) hvi_half (by omega))
      (sb_need hrem hr1 (by decide) (by decide))
  have hc2 : SbRem rem (132 * w + 408) r2 := sb_rem_lin hr1 hr2 (by decide) (by decide)
  have k2 : ∀ x, 32 ≤ x → x ∉ [dvS0Ptr, dvS1Ptr] → w2 x = wm x := fun x hx hn =>
    (f2 x hx (sb_ne_of_not_mem (by decide) hn)).trans (f1 x hx (sb_ne_of_not_mem (by decide) hn))
  obtain ⟨w3, r3, e3, hr3, hw3', v3, f3⟩ :=
    sb_assign (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvS2Ptr
      (eLoad (eAdd (eV dvWorkD) (eV dvV))) 0 144 r2
      (by decide) (by decide) (by decide) hw2'
      (sb_ev_load (sb_ev_add (sb_ev_v ((k2 _ (by decide) (by decide)).trans hWD))
        (sb_ev_v ((k2 _ (by decide) (by decide)).trans hV)) hN_w)
        (sb_32 (sb_ge_add hN300))
        ((k2 _ (sb_32 (sb_ge_add hN300))
          (sb_not_mem_300 (by decide) (sb_ge_add hN300))).trans hmNB))
      (sb_need hrem hc2 (by decide) (by decide))
  have hc3 : SbRem rem (132 * w + 552) r3 := sb_rem_lin hc2 hr3 (by decide) (by decide)
  have k3 : ∀ x, 32 ≤ x → x ∉ [dvS0Ptr, dvS1Ptr, dvS2Ptr] → w3 x = wm x := fun x hx hn =>
    (f3 x hx (sb_ne_of_not_mem (by decide) hn)).trans (k2 x hx (sb_not_mem_sub (by decide) hn))
  have h3_s1 : w3 dvS1Ptr = pRow := (f3 _ (by decide) (by decide)).trans v2
  obtain ⟨w4, r4, e4, hr4, hw4', v4, f4⟩ :=
    sb_assign (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvAux1
      (eLoad (eAdd (eV dvS1Ptr) (eC 4))) 0 138 r3
      (by decide) (by decide) (by decide) hw3'
      (sb_ev_load_c h3_s1 (sb_32 hP300) (by dsimp only [pRow]; omega)
        ((k3 _ (sb_32 (sb_ge_add hP300))
          (sb_not_mem_300 (by decide) (sb_ge_add hP300))).trans hm4))
      (sb_need hrem hc3 (by decide) (by decide))
  have hc4 : SbRem rem (132 * w + 690) r4 := sb_rem_lin hc3 hr4 (by decide) (by decide)
  have k4 : ∀ x, 32 ≤ x → x ∉ [dvS0Ptr, dvS1Ptr, dvS2Ptr, dvAux1] → w4 x = wm x :=
    fun x hx hn => (f4 x hx (sb_ne_of_not_mem (by decide) hn)).trans
      (k3 x hx (sb_not_mem_sub (by decide) hn))
  have h4_s1 : w4 dvS1Ptr = pRow := (f4 _ (by decide) (by decide)).trans h3_s1
  obtain ⟨w5, r5, e5, hr5, hw5', v5, f5⟩ :=
    sb_assign (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvAux2
      (eLoad (eAdd (eV dvS1Ptr) (eC 5))) 0 138 r4
      (by decide) (by decide) (by decide) hw4'
      (sb_ev_load_c h4_s1 (sb_32 hP300) (by dsimp only [pRow]; omega)
        ((k4 _ (sb_32 (sb_ge_add hP300))
          (sb_not_mem_300 (by decide) (sb_ge_add hP300))).trans hm5))
      (sb_need hrem hc4 (by decide) (by decide))
  have hc5 : SbRem rem (132 * w + 828) r5 := sb_rem_lin hc4 hr5 (by decide) (by decide)
  have k5 : ∀ x, 32 ≤ x → x ∉ [dvS0Ptr, dvS1Ptr, dvS2Ptr, dvAux1, dvAux2] → w5 x = wm x :=
    fun x hx hn => (f5 x hx (sb_ne_of_not_mem (by decide) hn)).trans
      (k4 x hx (sb_not_mem_sub (by decide) hn))
  have h5_s1 : w5 dvS1Ptr = pRow := (f5 _ (by decide) (by decide)).trans h4_s1
  obtain ⟨w6, r6, e6, hr6, hw6', v6, f6⟩ :=
    sb_assign (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvSubstSitePtr
      (eLoad (eAdd (eV dvS1Ptr) (eC 6))) 0 138 r5
      (by decide) (by decide) (by decide) hw5'
      (sb_ev_load_c h5_s1 (sb_32 hP300) hP6_w
        ((k5 _ (sb_32 (sb_ge_add hP300))
          (sb_not_mem_300 (by decide) (sb_ge_add hP300))).trans hm6))
      (sb_need hrem hc5 (by decide) (by decide))
  have hc6 : SbRem rem (132 * w + 966) r6 := sb_rem_lin hc5 hr6 (by decide) (by decide)
  have k6 : ∀ x, 32 ≤ x → x ∉ [dvS0Ptr, dvS1Ptr, dvS2Ptr, dvAux1, dvAux2, dvSubstSitePtr] →
      w6 x = wm x := fun x hx hn =>
    (f6 x hx (sb_ne_of_not_mem (by decide) hn)).trans (k5 x hx (sb_not_mem_sub (by decide) hn))
  have h6_s0 : w6 dvS0Ptr = dRow := by
    rw [f6 _ (by decide) (by decide), f5 _ (by decide) (by decide), f4 _ (by decide) (by decide),
      f3 _ (by decide) (by decide), f2 _ (by decide) (by decide), v1]
  have h6_s1 : w6 dvS1Ptr = pRow := (f6 _ (by decide) (by decide)).trans h5_s1
  have h6_s2 : w6 dvS2Ptr = nb := by
    rw [f6 _ (by decide) (by decide), f5 _ (by decide) (by decide),
      f4 _ (by decide) (by decide), v3]
  have h6_a1 : w6 dvAux1 = tau := by
    rw [f6 _ (by decide) (by decide), f5 _ (by decide) (by decide), v4]
  have h6_a2 : w6 dvAux2 = nS := (f6 _ (by decide) (by decide)).trans v5
  obtain ⟨w7, r7, e7, hr7, hw7', v7, f7⟩ :=
    sb_store (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw (eV dvS0Ptr) (eV dvS2Ptr)
      0 78 r6 (by decide) (by decide) (by decide) (by decide) (by decide) hw6'
      (sb_ev_v h6_s0) (sb_ev_v h6_s2) (sb_need hrem hc6 (by decide) (by decide))
  have hc7 : SbRem rem (132 * w + 1044) r7 := sb_rem_lin hc6 hr7 (by decide) (by decide)
  have h7_s0 : w7 dvS0Ptr = dRow :=
    (f7 _ (by decide) (sb_ne_300 (by decide) hD300)).trans h6_s0
  have h7_a1 : w7 dvAux1 = tau :=
    (f7 _ (by decide) (sb_ne_300 (by decide) hD300)).trans h6_a1
  obtain ⟨w8, r8, e8, hr8, hw8', v8, f8⟩ :=
    sb_store (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw
      (eAdd (eV dvS0Ptr) (eC 1)) (eV dvAux1) 0 138 r7
      (by decide) (by decide) (by decide) (by decide) (by decide) hw7'
      (sb_ev_add_c h7_s0 (by dsimp only [dRow]; omega)) (sb_ev_v h7_a1)
      (sb_need hrem hc7 (by decide) (by decide))
  have hc8 : SbRem rem (132 * w + 1182) r8 := sb_rem_lin hc7 hr8 (by decide) (by decide)
  have h8_s0 : w8 dvS0Ptr = dRow :=
    (f8 _ (by decide) (sb_ne_300 (by decide) (sb_ge_add hD300))).trans h7_s0
  obtain ⟨w9, r9, e9, hr9, hw9', v9, f9⟩ :=
    sb_store (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw
      (eAdd (eV dvS0Ptr) (eC 5)) (eC 1) 0 132 r8
      (by decide) (by decide) (by decide) (by decide) (by decide) hw8'
      (sb_ev_add_c h8_s0 hD5_w) (sb_ev_c9 hw (by decide))
      (sb_need hrem hc8 (by decide) (by decide))
  have hc9 : SbRem rem (132 * w + 1314) r9 := sb_rem_lin hc8 hr9 (by decide) (by decide)
  obtain ⟨w10, r10, e10, hr10, hw10', v10, f10⟩ :=
    sb_assign (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvAux0 (eC 0) 0 42 r9
      (by decide) (by decide) (by decide) hw9' (sb_ev_c9 hw (by decide))
      (sb_need hrem hc9 (by decide) (by decide))
  have hc10 : SbRem rem (132 * w + 1356) r10 := sb_rem_lin hc9 hr10 (by decide) (by decide)
  have hreg : ∀ s, 32 ≤ s → s < 300 → s ≠ dvAux0 → w10 s = w6 s := fun s h1 h2 h3 => by
    rw [f10 s h1 h3, f9 s h1 (sb_ne_300 h2 (sb_ge_add hD300)),
      f8 s h1 (sb_ne_300 h2 (sb_ge_add hD300)), f7 s h1 (sb_ne_300 h2 hD300)]
  refine ⟨w10, r10, fun _ _ _ ht =>
    hMemStmt_seq_eq hw1 hwm e1 (hMemStmt_seq_eq hw1 hw1' e2 (hMemStmt_seq_eq hw1 hw2' e3
      (hMemStmt_seq_eq hw1 hw3' e4 (hMemStmt_seq_eq hw1 hw4' e5 (hMemStmt_seq_eq hw1 hw5' e6
        (hMemStmt_seq_eq hw1 hw6' e7 (hMemStmt_seq_eq hw1 hw7' e8 (hMemStmt_seq_eq hw1 hw8' e9
          (hMemStmt_seq_eq hw1 hw9' e10 ht))))))))),
    hc10, hw10',
    (hreg _ (by decide) (by decide) (by decide)).trans h6_s0,
    (hreg _ (by decide) (by decide) (by decide)).trans h6_s1,
    (hreg _ (by decide) (by decide) (by decide)).trans h6_s2,
    (hreg _ (by decide) (by decide) (by decide)).trans h6_a1,
    (hreg _ (by decide) (by decide) (by decide)).trans h6_a2,
    (hreg _ (by decide) (by decide) (by decide)).trans v6,
    v10,
    by rw [f10 _ (sb_32 hD300) (sb_300_ne hD300 (by decide)),
      f9 _ (sb_32 hD300) (sb_ne_add_pos (by decide)),
      f8 _ (sb_32 hD300) (sb_ne_add_pos (by decide)), v7],
    by rw [f10 _ (sb_32 (sb_ge_add hD300)) (sb_300_ne (sb_ge_add hD300) (by decide)),
      f9 _ (sb_32 (sb_ge_add hD300)) (sb_add_ne_add (by decide)), v8],
    by rw [f10 _ (sb_32 (sb_ge_add hD300)) (sb_300_ne (sb_ge_add hD300) (by decide)), v9],
    fun x hx hn h0 h1 h5 => by
      rw [f10 x hx (sb_ne_of_not_mem (by decide) hn), f9 x hx h5, f8 x hx h1, f7 x hx h0]
      exact k6 x hx (sb_not_mem_sub (by decide) hn)⟩

private lemma sb_desc_mid5 {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    {dRow hpStart nOps rem : ℕ}
    (hwm : ∀ x, wm x < 2 ^ w)
    (hD300 : 300 ≤ dRow) (hD4_w : dRow + 4 < 2 ^ w)
    (hOpEnd_w : hpStart + 7 * nOps < 2 ^ w)
    (hS0 : wm dvS0Ptr = dRow) (hHp : wm dvHeap = hpStart) (hA0 : wm dvAux0 = nOps)
    (hrem : 66 * w + 570 ≤ rem) :
    ∃ wm' rem',
      (∀ sTail wF rF, evalMemStmt w R A u Dc sTail wm' om rem' = some (wF, om, rF) →
        evalMemStmt w R A u Dc (sbSeqPre
          [ hAssign dvNewOpPtr (eV dvHeap),
            hStore (eAdd (eV dvS0Ptr) (eC 3)) (eV dvNewOpPtr),
            hStore (eAdd (eV dvS0Ptr) (eC 4)) (eV dvAux0),
            hAssign dvHeap (eAdd (eV dvHeap) (eMul (eC 7) (eV dvAux0))),
            hAssign dvHidSum (eC 0) ] sTail) wm om rem = some (wF, om, rF)) ∧
      SbRem rem (66 * w + 570) rem' ∧ (∀ x, wm' x < 2 ^ w) ∧
      wm' dvNewOpPtr = hpStart ∧ wm' dvHeap = hpStart + 7 * nOps ∧ wm' dvHidSum = 0 ∧
      wm' (dRow + 3) = hpStart ∧ wm' (dRow + 4) = nOps ∧
      (∀ x, 32 ≤ x → x ∉ sbMid5Clobs → x ≠ dRow + 3 → x ≠ dRow + 4 → wm' x = wm x) := by
  have hw1 : 1 ≤ w := by omega
  have hnOps_half : nOps < 2 ^ (w - 1) := sb_half_of_mul hw (by decide : 2 ≤ 7) (by omega)
  obtain ⟨w1, r1, e1, hr1, hw1', v1, f1⟩ :=
    sb_assign (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvNewOpPtr (eV dvHeap)
      0 48 rem (by decide) (by decide) (by decide) hwm (sb_ev_v hHp)
      (sb_need0 hrem (by decide) (by decide))
  have h1_s0 : w1 dvS0Ptr = dRow := (f1 _ (by decide) (by decide)).trans hS0
  obtain ⟨w2, r2, e2, hr2, hw2', v2, f2⟩ :=
    sb_store (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw
      (eAdd (eV dvS0Ptr) (eC 3)) (eV dvNewOpPtr) 0 138 r1
      (by decide) (by decide) (by decide) (by decide) (by decide) hw1'
      (sb_ev_add_c h1_s0 (by omega)) (sb_ev_v v1) (sb_need hrem hr1 (by decide) (by decide))
  have hc2 : SbRem rem (0 * w + 186) r2 := sb_rem_lin hr1 hr2 (by decide) (by decide)
  have h2_s0 : w2 dvS0Ptr = dRow :=
    (f2 _ (by decide) (sb_ne_300 (by decide) (sb_ge_add hD300))).trans h1_s0
  have h2_a0 : w2 dvAux0 = nOps :=
    (f2 _ (by decide) (sb_ne_300 (by decide) (sb_ge_add hD300))).trans
      ((f1 _ (by decide) (by decide)).trans hA0)
  obtain ⟨w3, r3, e3, hr3, hw3', v3, f3⟩ :=
    sb_store (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw
      (eAdd (eV dvS0Ptr) (eC 4)) (eV dvAux0) 0 138 r2
      (by decide) (by decide) (by decide) (by decide) (by decide) hw2'
      (sb_ev_add_c h2_s0 hD4_w) (sb_ev_v h2_a0) (sb_need hrem hc2 (by decide) (by decide))
  have hc3 : SbRem rem (0 * w + 324) r3 := sb_rem_lin hc2 hr3 (by decide) (by decide)
  have h3_hp : w3 dvHeap = hpStart :=
    (f3 _ (by decide) (sb_ne_300 (by decide) (sb_ge_add hD300))).trans
      ((f2 _ (by decide) (sb_ne_300 (by decide) (sb_ge_add hD300))).trans
        ((f1 _ (by decide) (by decide)).trans hHp))
  have h3_a0 : w3 dvAux0 = nOps :=
    (f3 _ (by decide) (sb_ne_300 (by decide) (sb_ge_add hD300))).trans h2_a0
  obtain ⟨w4, r4, e4, hr4, hw4', v4, f4⟩ :=
    sb_assign (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvHeap
      (eAdd (eV dvHeap) (eMul (eC 7) (eV dvAux0))) 66 204 r3
      (by decide) (by decide) (by decide) hw3'
      (sb_ev_add_cmul hw (by decide) h3_hp h3_a0 hnOps_half hOpEnd_w)
      (sb_need hrem hc3 (by decide) (by decide))
  have hc4 : SbRem rem (66 * w + 528) r4 := sb_rem_lin hc3 hr4 (by decide) (by decide)
  obtain ⟨w5, r5, e5, hr5, hw5', v5, f5⟩ :=
    sb_assign (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvHidSum (eC 0) 0 42 r4
      (by decide) (by decide) (by decide) hw4' (sb_ev_c9 hw (by decide))
      (sb_need hrem hc4 (by decide) (by decide))
  have hc5 : SbRem rem (66 * w + 570) r5 := sb_rem_lin hc4 hr5 (by decide) (by decide)
  refine ⟨w5, r5, fun _ _ _ ht =>
    hMemStmt_seq_eq hw1 hwm e1 (hMemStmt_seq_eq hw1 hw1' e2 (hMemStmt_seq_eq hw1 hw2' e3
      (hMemStmt_seq_eq hw1 hw3' e4 (hMemStmt_seq_eq hw1 hw4' e5 ht)))),
    hc5, hw5',
    by rw [f5 _ (by decide) (by decide), f4 _ (by decide) (by decide),
      f3 _ (by decide) (sb_ne_300 (by decide) (sb_ge_add hD300)),
      f2 _ (by decide) (sb_ne_300 (by decide) (sb_ge_add hD300)), v1],
    (f5 _ (by decide) (by decide)).trans v4,
    v5,
    by rw [f5 _ (sb_32 (sb_ge_add hD300)) (sb_300_ne (sb_ge_add hD300) (by decide)),
      f4 _ (sb_32 (sb_ge_add hD300)) (sb_300_ne (sb_ge_add hD300) (by decide)),
      f3 _ (sb_32 (sb_ge_add hD300)) (sb_add_ne_add (by decide)), v2],
    by rw [f5 _ (sb_32 (sb_ge_add hD300)) (sb_300_ne (sb_ge_add hD300) (by decide)),
      f4 _ (sb_32 (sb_ge_add hD300)) (sb_300_ne (sb_ge_add hD300) (by decide)), v3],
    fun x hx hn h3 h4 => by
      rw [f5 x hx (sb_ne_of_not_mem (by decide) hn), f4 x hx (sb_ne_of_not_mem (by decide) hn),
        f3 x hx h4, f2 x hx h3, f1 x hx (sb_ne_of_not_mem (by decide) hn)]⟩

/-! ##### Cost and heap-bound helpers for `hBuildSubstDesc` -/

private lemma sb_site_loop_cost_le (w : ℕ) (libEqE : HExpr) {nS : ℕ}
    (dem sup kops : Fin nS → ℕ) (maxArgs : ℕ) :
    ∑ s : Fin nS, (buildSubstDescSiteCost w libEqE (dem s) (sup s) (kops s) maxArgs + 174) ≤
      nS * (3800 + 450 * w) +
      (∑ s, dem s) * (emitEqBlockOpCost w libEqE + 100 * w + 1100) +
      (∑ s, sup s) * (emitEqBlockOpCost w libEqE + 250 * w + 2000) +
      nS * (70 * w + 400) +
      (∑ s, kops s) * (cloneOpStepCost maxArgs w + 200) := by
  have he : ∀ s : Fin nS,
      buildSubstDescSiteCost w libEqE (dem s) (sup s) (kops s) maxArgs + 174 ≤
        (3800 + 450 * w) +
        dem s * (emitEqBlockOpCost w libEqE + 100 * w + 1100) +
        sup s * (emitEqBlockOpCost w libEqE + 250 * w + 2000) +
        (70 * w + 400) +
        kops s * (cloneOpStepCost maxArgs w + 200) := fun s => by
    dsimp only [buildSubstDescSiteCost]
    have hd := Nat.mul_le_mul_left (dem s)
      (by omega : emitEqBlockOpCost w libEqE + 66 * w + 900 ≤
        emitEqBlockOpCost w libEqE + 100 * w + 1100)
    have hs := Nat.mul_le_mul_left (sup s)
      (by omega : emitEqBlockOpCost w libEqE + 198 * w + 1600 ≤
        emitEqBlockOpCost w libEqE + 250 * w + 2000)
    omega
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => he s
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
    ← Finset.sum_mul] at hsum ⊢
  rw [Nat.mul_add nS 3800, Nat.mul_add nS (70 * w)]
  exact hsum

private lemma sb_vertex_cost_le (w : ℕ) (libEqE : HExpr)
    {nS sDem sSup sOps maxArgs oD iD siteSum : ℕ}
    (hsite : siteSum ≤ nS * (3800 + 450 * w) +
      sDem * (emitEqBlockOpCost w libEqE + 100 * w + 1100) +
      sSup * (emitEqBlockOpCost w libEqE + 250 * w + 2000) +
      nS * (70 * w + 400) + sOps * (cloneOpStepCost maxArgs w + 200)) :
    (132 * w + 1356) + ((126 + nS * (198 * w + 1500)) + ((66 * w + 570) +
      ((126 + siteSum) + (2200 + 132 * w + (oD + iD) * (528 * w + 2900))))) ≤
      buildSubstDescVertexCost w libEqE nS sDem sSup sOps maxArgs oD iD := by
  dsimp only [buildSubstDescVertexCost]
  have hp := Nat.mul_le_mul_left nS (by omega : 198 * w + 1500 ≤ 250 * w + 1800)
  have hc := Nat.mul_le_mul_left (oD + iD) (by omega : 528 * w + 2900 ≤ 600 * w + 3400)
  omega

private lemma sb_vertex_cost_each_le (w : ℕ) (libEqE : HExpr)
    {nS sDem sSup sOps nI nE maxS1Ops maxArgs oD iD maxOldDeg : ℕ}
    (hd : sDem ≤ nS * (2 * nI)) (hs : sSup ≤ nS * (2 * nE))
    (hk : sOps ≤ nS * maxS1Ops) (ho : oD ≤ maxOldDeg) (hi : iD ≤ maxOldDeg) :
    buildSubstDescVertexCost w libEqE nS sDem sSup sOps maxArgs oD iD + 174 ≤
      (6200 + 450 * w + 2 * maxOldDeg * (600 * w + 3400)) +
      nS * (6400 + 800 * w + (2 * nI + 2 * nE) * (emitEqBlockOpCost w libEqE + 250 * w + 2000) +
        maxS1Ops * (cloneOpStepCost maxArgs w + 200)) := by
  dsimp only [buildSubstDescVertexCost]
  let eqC := emitEqBlockOpCost w libEqE + 250 * w + 2000
  let clC := cloneOpStepCost maxArgs w + 200
  have hdeg : (oD + iD) * (600 * w + 3400) ≤ 2 * maxOldDeg * (600 * w + 3400) :=
    Nat.mul_le_mul_right _ (by omega)
  have heq_le : emitEqBlockOpCost w libEqE + 100 * w + 1100 ≤ eqC := by dsimp only [eqC]; omega
  have hmd : sDem * (emitEqBlockOpCost w libEqE + 100 * w + 1100) ≤ nS * (2 * nI * eqC) :=
    (Nat.mul_le_mul hd heq_le).trans_eq (by ring)
  have hms : sSup * eqC ≤ nS * (2 * nE * eqC) :=
    (Nat.mul_le_mul_right eqC hs).trans_eq (by ring)
  have hmk : sOps * clC ≤ nS * (maxS1Ops * clC) :=
    (Nat.mul_le_mul_right clC hk).trans_eq (by ring)
  have hns : nS * (250 * w + 1800) + nS * (3800 + 450 * w) + nS * (70 * w + 400) +
      nS * (2 * nI * eqC) + nS * (2 * nE * eqC) + nS * (maxS1Ops * clC) ≤
      nS * (6400 + 800 * w + (2 * nI + 2 * nE) * eqC + maxS1Ops * clC) := by
    have heq : nS * (250 * w + 1800) + nS * (3800 + 450 * w) + nS * (70 * w + 400) +
        nS * (2 * nI * eqC) + nS * (2 * nE * eqC) + nS * (maxS1Ops * clC) =
        nS * (6000 + 770 * w + (2 * nI + 2 * nE) * eqC + maxS1Ops * clC) := by ring
    rw [heq]; exact Nat.mul_le_mul_left nS (by omega)
  dsimp only [eqC, clC] at hmd hms hmk hns
  omega

private lemma sb_vheap_total_le {numV numΓ nV A B : ℕ} (nS f : Fin numV → ℕ)
    (hsumS : ∑ k : Fin numV, nS k = numΓ * nV)
    (heach : ∀ k, f k ≤ A + nS k * B) :
    ∑ k : Fin numV, f k ≤ numV * A + numΓ * nV * B := by
  have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => heach k
  rwa [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
    ← Finset.sum_mul, hsumS] at h1

private lemma sb_desc_cost_le (numV numΓ nI nE nV maxOldDeg maxS1Ops maxArgs w : ℕ)
    (libEqE : HExpr) (nS vC : Fin numV → ℕ)
    (hsumS : ∑ k : Fin numV, nS k = numΓ * nV)
    (heach : ∀ k : Fin numV, vC k + 174 ≤
      (6200 + 450 * w + 2 * maxOldDeg * (600 * w + 3400)) +
      nS k * (6400 + 800 * w + (2 * nI + 2 * nE) *
        (emitEqBlockOpCost w libEqE + 250 * w + 2000) +
        maxS1Ops * (cloneOpStepCost maxArgs w + 200))) :
    (66 * w + 972) + (0 * w + 156 + ∑ k : Fin numV, (vC k + 174)) ≤
      buildSubstDescCost numV numΓ nI nE nV maxOldDeg maxS1Ops maxArgs w libEqE := by
  have h1 := sb_vheap_total_le nS (fun k => vC k + 174) hsumS heach
  dsimp only [buildSubstDescCost]
  omega

private lemma sb_site_heap_sum_eq {nS : ℕ} (dem sup kops args : Fin nS → ℕ) :
    7 * (∑ s : Fin nS, (dem s + sup s + kops s)) +
      (∑ s : Fin nS, (4 * (dem s + sup s) + 2 * args s)) =
      ∑ s : Fin nS, ((dem s + sup s) * 11 + 7 * kops s + 2 * args s) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => by ring

private lemma sb_vheap_each_le {nS oD iD maxOldDeg nI nE maxS1Ops maxArgs : ℕ}
    (dem sup kops args : Fin nS → ℕ)
    (ho : oD ≤ maxOldDeg) (hi : iD ≤ maxOldDeg)
    (hd : ∀ s, dem s ≤ 2 * nI) (hs : ∀ s, sup s ≤ 2 * nE)
    (hk : ∀ s, kops s ≤ maxS1Ops) (ha : ∀ s, args s ≤ kops s * maxArgs) :
    3 + 3 * (oD + iD) +
      ∑ s : Fin nS, ((dem s + sup s) * 11 + 7 * kops s + 2 * args s) ≤
      (3 + 6 * maxOldDeg) +
      nS * ((2 * nI + 2 * nE) * 11 + maxS1Ops * (7 + 2 * maxArgs)) := by
  have hsum : ∑ s : Fin nS, ((dem s + sup s) * 11 + 7 * kops s + 2 * args s) ≤
      nS * ((2 * nI + 2 * nE) * 11 + maxS1Ops * (7 + 2 * maxArgs)) := by
    refine sb_sum_fin_le_const _ fun s => ?_
    have h1 : (dem s + sup s) * 11 ≤ (2 * nI + 2 * nE) * 11 :=
      Nat.mul_le_mul_right 11 (Nat.add_le_add (hd s) (hs s))
    have h2 : args s ≤ maxS1Ops * maxArgs := le_trans (ha s) (Nat.mul_le_mul_right _ (hk s))
    have h3 : maxS1Ops * (7 + 2 * maxArgs) = 7 * maxS1Ops + 2 * (maxS1Ops * maxArgs) := by ring
    have h4 := hk s
    omega
  omega

/-! ##### Generic site-loop and vertex-loop runners for `hBuildSubstDesc` -/

private lemma sb_desc_site_loop {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {nS hpStart opEnd rem : ℕ} {wm0 om : ℕ → ℕ}
    (siteBody : MemStmt) (siteSeg : Fin nS → List SymOp)
    (siteTot siteArgSz siteCost : Fin nS → ℕ)
    (h300 : 300 ≤ hpStart) (hnS_w : nS < 2 ^ w)
    (hOpEnd : opEnd = hpStart + 7 * ∑ s : Fin nS, (siteSeg s).length)
    (hwm0 : ∀ x, wm0 x < 2 ^ w)
    (hA2 : wm0 dvAux2 = nS) (hNOP : wm0 dvNewOpPtr = hpStart)
    (hHp : wm0 dvHeap = opEnd) (hHid : wm0 dvHidSum = 0)
    (hSite : ∀ (s : Fin nS) wm_s om_s rem_s,
      wm_s dvStageM = s.val →
      wm_s dvNewOpPtr = hpStart + 7 * (sbTakeFlat siteSeg s.val).length →
      wm_s dvNewOpPtr + 7 * (siteSeg s).length ≤ opEnd →
      opEnd ≤ wm_s dvHeap →
      wm_s dvHeap ≤ opEnd + finPrefixTake siteArgSz s.val →
      wm_s dvHidSum = finPrefixOff siteTot s →
      (∀ x, 32 ≤ x → x ∉ sbSiteLoopClobs → (x < hpStart ∨ wm_s dvHeap ≤ x) → wm_s x = wm0 x) →
      (∀ x, wm_s x < 2 ^ w) →
      siteCost s ≤ rem_s →
      ∃ ws rs,
        evalMemStmt w R A u Dc siteBody wm_s om_s rem_s = some (ws, om_s, rs) ∧
        rem_s - siteCost s ≤ rs ∧
        ws dvNewOpPtr = wm_s dvNewOpPtr + 7 * (siteSeg s).length ∧
        wm_s dvHeap ≤ ws dvHeap ∧
        ws dvHeap ≤ wm_s dvHeap + siteArgSz s ∧
        ws dvHidSum = finPrefixOff siteTot s + siteTot s ∧
        SymOpsMem ws (wm_s dvNewOpPtr) (wm_s dvHeap) (ws dvHeap) (siteSeg s) ∧
        (∀ x, 32 ≤ x → x ∉ buildSubstDescSiteClobs →
          (x < wm_s dvNewOpPtr ∨ ws dvNewOpPtr ≤ x) →
          (x < wm_s dvHeap ∨ ws dvHeap ≤ x) → ws x = wm_s x))
    (hrem : 126 + (∑ s : Fin nS, (siteCost s + 174)) ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hForRange dvStageM dvStageN (eC 0) (eV dvAux2) siteBody)
        wm0 om rem = some (wm', om, rem') ∧
      SbRem rem (126 + (∑ s : Fin nS, (siteCost s + 174))) rem' ∧
      (∀ x, wm' x < 2 ^ w) ∧
      opEnd ≤ wm' dvHeap ∧
      wm' dvHeap ≤ opEnd + ∑ s : Fin nS, siteArgSz s ∧
      wm' dvHidSum = ∑ s : Fin nS, siteTot s ∧
      SymOpsMem wm' hpStart opEnd (wm' dvHeap) ((List.finRange nS).flatMap siteSeg) ∧
      (∀ x, 32 ≤ x → x ∉ sbSiteLoopClobs → (x < hpStart ∨ wm' dvHeap ≤ x) → wm' x = wm0 x) := by
  have hStart_le : hpStart ≤ opEnd := by rw [hOpEnd]; exact Nat.le_add_right _ _
  let stepC : ℕ → ℕ := fun i => if hi : i < nS then siteCost ⟨i, hi⟩ else 0
  have hsumC : (∑ s : Fin nS, (stepC s.val + 174)) = ∑ s : Fin nS, (siteCost s + 174) :=
    Finset.sum_congr rfl fun s _ => by dsimp only [stepC]; rw [dif_pos s.isLt, Fin.eta]
  let P : ℕ → (ℕ → ℕ) → Prop := fun k wm_s =>
    wm_s dvNewOpPtr = hpStart + 7 * (sbTakeFlat siteSeg k).length ∧
    opEnd ≤ wm_s dvHeap ∧
    wm_s dvHeap ≤ opEnd + finPrefixTake siteArgSz k ∧
    wm_s dvHidSum = finPrefixTake siteTot k ∧
    SymOpsMem wm_s hpStart opEnd (wm_s dvHeap) (sbTakeFlat siteSeg k) ∧
    (∀ x, 32 ≤ x → x ∉ sbSiteLoopClobs → (x < hpStart ∨ wm_s dvHeap ≤ x) → wm_s x = wm0 x)
  obtain ⟨wm', rem', he, hr, hwm', hP⟩ :=
    sb_for0_sum (R := R) (A := A) (u := u) (Dc := Dc) hw dvStageM dvStageN
      (by decide) (by decide) (by decide) (eV dvAux2) siteBody 0 126 stepC
      (by decide) (by decide) (by decide) wm0 om rem nS hwm0 hnS_w
      (fun wm1 hf => sb_ev_v ((hf _ (by decide) (by decide)).trans hA2))
      P
      (fun k w1 w2 hf ⟨hnop, hlo, hhi, hhid, hsym, hkp⟩ => by
        have hhp : w2 dvHeap = w1 dvHeap := (hf _ (by decide)).symm
        refine ⟨(hf _ (by decide)).symm.trans hnop, hhp ▸ hlo, hhp ▸ hhi,
          (hf _ (by decide)).symm.trans hhid, ?_,
          fun x hx hnc hrg => (hf x hx).symm.trans (hkp x hx hnc (hhp ▸ hrg))⟩
        rw [hhp]
        exact symOpsMem_frame hsym
          (fun x hx1 _ => (hf x (by omega)).symm)
          (fun x hx1 _ => (hf x (by omega)).symm))
      (fun w2 hf => by
        have hhp : w2 dvHeap = opEnd := (hf _ (by decide) (by decide) (by decide)).trans hHp
        have hnop0 : w2 dvNewOpPtr = hpStart :=
          (hf dvNewOpPtr (by decide) (by decide) (by decide)).trans hNOP
        refine ⟨by simpa [sb_takeFlat_zero] using hnop0,
          hhp ▸ le_rfl, by rw [hhp, finPrefixTake_zero, Nat.add_zero],
          by rw [finPrefixTake_zero]; exact (hf _ (by decide) (by decide) (by decide)).trans hHid,
          by rw [sb_takeFlat_zero]; exact fun k => Fin.elim0 k,
          fun x hx hnc _ => hf x hx (sb_ne_of_not_mem (by decide) hnc)
            (sb_ne_of_not_mem (by decide) hnc)⟩)
      (fun s wm_s om_s rem_s hm hb ⟨hnop, hlo, hhi, hhid, hsym, hkp⟩ hwm_s hrem_s => by
        have hlen_le : (sbTakeFlat siteSeg s.val).length + (siteSeg s).length ≤
            ∑ j : Fin nS, (siteSeg j).length := by
          rw [sb_takeFlat_len siteSeg (Nat.le_of_lt s.isLt)]
          exact sb_finPrefixTake_step_le (fun j => (siteSeg j).length) s
        have hop_le : wm_s dvNewOpPtr + 7 * (siteSeg s).length ≤ opEnd := by
          rw [hnop, hOpEnd]; omega
        have hhid_off : wm_s dvHidSum = finPrefixOff siteTot s :=
          hhid.trans (finPrefixOff_eq_finPrefixTake siteTot s).symm
        have hsc : stepC s.val = siteCost s := by dsimp only [stepC]; rw [dif_pos s.isLt, Fin.eta]
        obtain ⟨ws, rs, es, hrs, hs_nop, hs_lo, hs_hi, hs_hid, hs_sym, hs_fr⟩ :=
          hSite s wm_s om_s rem_s hm hnop hop_le hlo hhi hhid_off hkp hwm_s (hsc ▸ hrem_s)
        have hws_reg : ∀ x, 32 ≤ x → x < 300 → x ∉ buildSubstDescSiteClobs → ws x = wm_s x :=
          fun x h1 h2 h3 => hs_fr x h1 h3 (Or.inl (by omega)) (Or.inl (by omega))
        have hsym_prev : SymOpsMem ws hpStart opEnd (wm_s dvHeap) (sbTakeFlat siteSeg s.val) :=
          symOpsMem_frame hsym
            (fun x hx1 hx2 => hs_fr x (by omega)
              (sb_not_mem_300 sb_siteClobs_lt300 (by omega))
              (Or.inl (by omega)) (Or.inl (by omega)))
            (fun x hx1 hx2 => hs_fr x (by omega)
              (sb_not_mem_300 sb_siteClobs_lt300 (by omega))
              (Or.inr (by omega)) (Or.inl hx2))
        have hsym_next : SymOpsMem ws hpStart opEnd (ws dvHeap)
            (sbTakeFlat siteSeg (s.val + 1)) := by
          rw [sb_takeFlat_succ siteSeg s]
          exact symOpsMem_append hsym_prev (hnop ▸ hs_sym) hlo hs_lo
        have hne_m : ∀ x, 300 ≤ x → x ≠ dvStageM := fun x hx => sb_300_ne hx (by decide)
        refine ⟨ws, rs, es, hsc.symm ▸ hrs,
          (hws_reg _ (by decide) (by decide) (by decide)).trans hm,
          (hws_reg _ (by decide) (by decide) (by decide)).trans hb,
          by rw [Function.update_of_ne (by decide), hs_nop, hnop, sb_takeFlat_succ siteSeg s,
            List.length_append]; omega,
          by rw [Function.update_of_ne (by decide)]; exact le_trans hlo hs_lo,
          by rw [Function.update_of_ne (by decide), finPrefixTake_succ siteArgSz s.isLt, Fin.eta]
             omega,
          by rw [Function.update_of_ne (by decide), hs_hid, finPrefixOff_eq_finPrefixTake,
            finPrefixTake_succ siteTot s.isLt],
          by rw [Function.update_of_ne (by decide)]
             exact symOpsMem_frame hsym_next
               (fun x hx1 _ => Function.update_of_ne (hne_m x (by omega)) _ _)
               (fun x hx1 _ => Function.update_of_ne (hne_m x (by omega)) _ _),
          fun x hx hnc hrg => by
            rw [Function.update_of_ne (by decide : dvHeap ≠ dvStageM)] at hrg
            rw [Function.update_of_ne (sb_ne_of_not_mem (by decide) hnc)]
            exact (hs_fr x hx (sb_not_mem_sub sb_site_sub_loop hnc)
              (hrg.imp (fun h => by omega) (fun h => by omega))
              (hrg.imp (fun h => by omega) id)).trans
              (hkp x hx hnc (hrg.imp id (fun h => le_trans hs_lo h)))⟩)
      (by simpa only [Nat.zero_mul, Nat.zero_add, hsumC] using hrem)
  rcases hP with ⟨_, hlo, hhi, hhid, hsym, hkp⟩
  rw [finPrefixTake_full] at hhi hhid
  rw [sb_takeFlat_full] at hsym
  exact ⟨wm', rem', he, by simpa only [Nat.zero_mul, Nat.zero_add, hsumC] using hr,
    hwm', hlo, hhi, hhid, hsym, hkp⟩

private lemma sb_desc_vloop {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {sh sh' : FGShape} {D : LocalData sh sh'} {S : CanonSlots sh} {S' : CanonSlots sh'}
    {lib : List TermCircuit} {libEq : ℕ} (St : FlatStep D S S' lib libEq)
    {numV : ℕ} (oldCV : Fin numV ≃ sh.Pos) (cW : Fin numV ≃ sh'.Pos)
    {hp1 planPtr nV vhPtr vTbl aTbl nE rem : ℕ} {wm0 w7 om : ℕ → ℕ}
    (vBody : MemStmt) (vHeapSz vCost : Fin numV → ℕ)
    (h300_hp1 : 300 ≤ hp1) (h300_pl : 300 ≤ planPtr) (hNumV_w : numV < 2 ^ w)
    (hw7 : ∀ x, w7 x < 2 ^ w)
    (h7_pl : w7 dvPlanPtr = planPtr) (h7_nv : w7 planPtr = numV)
    (h7_dp : w7 dvDescPtr = hp1) (h7_hp : w7 dvHeap = hp1 + 7 * numV)
    (h7_s5 : w7 dvS5Ptr = nV) (h7_s3 : w7 dvS3Ptr = vhPtr)
    (h7_wf : w7 dvWorkF = vTbl) (h7_wg : w7 dvWorkG = aTbl) (h7_wh : w7 dvWorkH = nE)
    (h7_kp : ∀ x, 32 ≤ x → x ∉ buildSubstDescClobs → w7 x = wm0 x)
    (hVStep : ∀ (wIdx : Fin numV) wm1 om1 rem1,
      wm1 dvV = wIdx.val → wm1 dvDescPtr = hp1 → wm1 dvS5Ptr = nV → wm1 dvS3Ptr = vhPtr →
      wm1 dvWorkF = vTbl → wm1 dvWorkG = aTbl → wm1 dvWorkH = nE →
      hp1 + 7 * numV ≤ wm1 dvHeap →
      wm1 dvHeap ≤ hp1 + 7 * numV + finPrefixTake vHeapSz wIdx.val →
      (∀ x, 32 ≤ x → x ∉ buildSubstDescClobs → x < hp1 → wm1 x = wm0 x) →
      (∀ x, wm1 x < 2 ^ w) → vCost wIdx ≤ rem1 →
      ∃ ve re,
        evalMemStmt w R A u Dc vBody wm1 om1 rem1 = some (ve, om1, re) ∧
        SbRem rem1 (vCost wIdx) re ∧
        wm1 dvHeap ≤ ve dvHeap ∧ ve dvHeap ≤ wm1 dvHeap + vHeapSz wIdx ∧
        sbDescRow St oldCV ve (hp1 + 7 * wIdx.val) (cW wIdx) (hp1 + 7 * numV) (ve dvHeap) ∧
        (∀ x, 32 ≤ x → x ∉ sbVBodyClobs →
          (x < hp1 + 7 * wIdx.val ∨ hp1 + 7 * wIdx.val + 7 ≤ x) →
          (x < wm1 dvHeap ∨ ve dvHeap ≤ x) → ve x = wm1 x))
    (hrem : 0 * w + 156 + (∑ k : Fin numV, (vCost k + 174)) ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hForRange dvV dvVBnd (eC 0) (eLoad (eV dvPlanPtr)) vBody)
        w7 om rem = some (wm', om, rem') ∧
      SbRem rem (0 * w + 156 + (∑ k : Fin numV, (vCost k + 174))) rem' ∧
      wm' dvDescPtr = hp1 ∧
      hp1 + 7 * numV ≤ wm' dvHeap ∧
      wm' dvHeap ≤ hp1 + 7 * numV + ∑ k : Fin numV, vHeapSz k ∧
      StepDescMem wm' hp1 numV St oldCV cW (hp1 + 7 * numV) (wm' dvHeap) ∧
      (∀ x, 32 ≤ x → x ∉ buildSubstDescClobs → (x < hp1 ∨ wm' dvHeap ≤ x) → wm' x = wm0 x) := by
  let hpL0 := hp1 + 7 * numV
  let stepC : ℕ → ℕ := fun i => if hi : i < numV then vCost ⟨i, hi⟩ else 0
  have hsumC : (∑ k : Fin numV, (stepC k.val + 174)) = ∑ k : Fin numV, (vCost k + 174) :=
    Finset.sum_congr rfl fun k _ => by dsimp only [stepC]; rw [dif_pos k.isLt, Fin.eta]
  let P : ℕ → (ℕ → ℕ) → Prop := fun q wm' =>
    wm' dvDescPtr = hp1 ∧ wm' dvS5Ptr = nV ∧ wm' dvS3Ptr = vhPtr ∧
    wm' dvWorkF = vTbl ∧ wm' dvWorkG = aTbl ∧ wm' dvWorkH = nE ∧
    hpL0 ≤ wm' dvHeap ∧ wm' dvHeap ≤ hpL0 + finPrefixTake vHeapSz q ∧
    (∀ (k : Fin numV), k.val < q →
      sbDescRow St oldCV wm' (hp1 + 7 * k.val) (cW k) hpL0 (wm' dvHeap)) ∧
    (∀ x, 32 ≤ x → x ∉ buildSubstDescClobs → (x < hp1 ∨ wm' dvHeap ≤ x) → wm' x = wm0 x)
  obtain ⟨wm', rem', he, hr, _, hP⟩ :=
    sb_for0_sum (R := R) (A := A) (u := u) (Dc := Dc) hw dvV dvVBnd
      (by decide) (by decide) (by decide) (eLoad (eV dvPlanPtr)) vBody 0 156 stepC
      (by decide) (by decide) (by decide) w7 om rem numV hw7 hNumV_w
      (fun wm1 hf => sb_ev_load_v ((hf _ (by decide) (by decide)).trans h7_pl) (sb_32 h300_pl)
        ((hf _ (sb_32 h300_pl) (sb_300_ne h300_pl (by decide))).trans h7_nv))
      P
      (fun q w1 w2 hf ⟨hdp, hs5, hs3, hwf, hwg, hwh, hlo, hhi, hrows, hkp⟩ => by
        have hhp : w2 dvHeap = w1 dvHeap := (hf _ (by decide)).symm
        refine ⟨(hf _ (by decide)).symm.trans hdp, (hf _ (by decide)).symm.trans hs5,
          (hf _ (by decide)).symm.trans hs3, (hf _ (by decide)).symm.trans hwf,
          (hf _ (by decide)).symm.trans hwg, (hf _ (by decide)).symm.trans hwh,
          hhp ▸ hlo, hhp ▸ hhi, fun k hk => ?_,
          fun x hx hnc hrg => (hf x hx).symm.trans (hkp x hx hnc (hhp ▸ hrg))⟩
        rw [hhp]
        exact sb_descRow_frame_mono le_rfl le_rfl
          (fun t _ => (hf _ (by omega)).symm)
          (fun x hx1 _ => (hf x (by dsimp only [hpL0] at hx1; omega)).symm) (hrows k hk))
      (fun w2 hf => by
        have hhp : w2 dvHeap = hpL0 := (hf _ (by decide) (by decide) (by decide)).trans h7_hp
        exact ⟨(hf _ (by decide) (by decide) (by decide)).trans h7_dp,
          (hf _ (by decide) (by decide) (by decide)).trans h7_s5,
          (hf _ (by decide) (by decide) (by decide)).trans h7_s3,
          (hf _ (by decide) (by decide) (by decide)).trans h7_wf,
          (hf _ (by decide) (by decide) (by decide)).trans h7_wg,
          (hf _ (by decide) (by decide) (by decide)).trans h7_wh,
          hhp ▸ le_rfl, by rw [hhp, finPrefixTake_zero, Nat.add_zero],
          fun _ hk => absurd hk (Nat.not_lt_zero _),
          fun x hx hnc _ => (hf x hx (sb_ne_of_not_mem (by decide) hnc)
            (sb_ne_of_not_mem (by decide) hnc)).trans (h7_kp x hx hnc)⟩)
      (fun wIdx wm1 om1 rem1 hv hb ⟨hdp, hs5, hs3, hwf, hwg, hwh, hlo, hhi, hrows, hkp⟩
          hwm1 hrem1 => by
        have hsc : stepC wIdx.val = vCost wIdx := by
          dsimp only [stepC]; rw [dif_pos wIdx.isLt, Fin.eta]
        obtain ⟨ve, re, ee, hre, he_lo, he_hi, he_row, he_fr⟩ :=
          hVStep wIdx wm1 om1 rem1 hv hdp hs5 hs3 hwf hwg hwh hlo hhi
            (fun x hx hnc hlt => hkp x hx hnc (Or.inl hlt)) hwm1 (hsc ▸ hrem1)
        have hd_hi : hp1 + 7 * wIdx.val + 7 ≤ hpL0 := sb_idx_le wIdx.isLt le_rfl
        have hreg : ∀ s, 32 ≤ s → s < 300 → s ∉ sbVBodyClobs → ve s = wm1 s :=
          fun s h1 h2 h3 => he_fr s h1 h3 (Or.inl (by omega))
            (Or.inl (by dsimp only [hpL0] at hlo; omega))
        have hne_v : ∀ x, 300 ≤ x → x ≠ dvV := fun x hx => sb_300_ne hx (by decide)
        refine ⟨ve, re, ee, hsc.symm ▸ hre,
          (hreg _ (by decide) (by decide) (by decide)).trans hv,
          (hreg _ (by decide) (by decide) (by decide)).trans hb,
          by rw [Function.update_of_ne (by decide)]
             exact (hreg _ (by decide) (by decide) (by decide)).trans hdp,
          by rw [Function.update_of_ne (by decide)]
             exact (hreg _ (by decide) (by decide) (by decide)).trans hs5,
          by rw [Function.update_of_ne (by decide)]
             exact (hreg _ (by decide) (by decide) (by decide)).trans hs3,
          by rw [Function.update_of_ne (by decide)]
             exact (hreg _ (by decide) (by decide) (by decide)).trans hwf,
          by rw [Function.update_of_ne (by decide)]
             exact (hreg _ (by decide) (by decide) (by decide)).trans hwg,
          by rw [Function.update_of_ne (by decide)]
             exact (hreg _ (by decide) (by decide) (by decide)).trans hwh,
          by rw [Function.update_of_ne (by decide)]; exact le_trans hlo he_lo,
          by rw [Function.update_of_ne (by decide), finPrefixTake_succ vHeapSz wIdx.isLt, Fin.eta]
             omega,
          fun k hk => ?_, fun x hx hnc hrg => ?_⟩
        · rw [Function.update_of_ne (by decide : dvHeap ≠ dvV)]
          by_cases hke : k.val = wIdx.val
          · have hkf : k = wIdx := Fin.ext hke
            subst hkf
            exact sb_descRow_frame_mono le_rfl le_rfl
              (fun t _ => Function.update_of_ne (hne_v _ (by omega)) _ _)
              (fun x hx1 _ => Function.update_of_ne
                (hne_v x (by dsimp only [hpL0] at hx1; omega)) _ _) he_row
          · have hklt : k.val < wIdx.val := by omega
            refine sb_descRow_frame_mono le_rfl he_lo (fun t ht => ?_) (fun x hx1 hx2 => ?_)
              (hrows k hklt)
            · have hlt_d := sb_row_lt_row (p := hp1) (c := 7) hklt ht
              rw [Function.update_of_ne (hne_v _ (by omega))]
              exact he_fr _ (by omega) (sb_not_mem_300 sb_vBodyClobs_lt300 (by omega))
                (Or.inl hlt_d) (Or.inl (by omega))
            · have hx300 : 300 ≤ x := by dsimp only [hpL0] at hx1; omega
              rw [Function.update_of_ne (hne_v x hx300)]
              exact he_fr x (sb_32 hx300) (sb_not_mem_300 sb_vBodyClobs_lt300 hx300)
                (Or.inr (le_trans hd_hi hx1)) (Or.inl hx2)
        · rw [Function.update_of_ne (by decide : dvHeap ≠ dvV)] at hrg
          rw [Function.update_of_ne (sb_ne_of_not_mem (by decide) hnc)]
          have hnc' := sb_not_mem_sub sb_vBodyClobs_sub hnc
          rcases hrg with h | h
          · exact (he_fr x hx hnc' (Or.inl (by omega))
              (Or.inl (by dsimp only [hpL0] at hlo; omega))).trans (hkp x hx hnc (Or.inl h))
          · exact (he_fr x hx hnc' (Or.inr (by omega)) (Or.inr h)).trans
              (hkp x hx hnc (Or.inr (le_trans he_lo h))))
      (hsumC.symm ▸ hrem)
  rcases hP with ⟨hdp, _, _, _, _, _, hlo, hhi, hrows, hkp⟩
  rw [finPrefixTake_full] at hhi
  exact ⟨wm', rem', he, hsumC ▸ hr, hdp, hlo, hhi, fun k => hrows k k.isLt, hkp⟩

/-! ##### Sub-statement abbreviations and single-vertex lemma for `hBuildSubstDesc` -/

private noncomputable def sbDescPreCntStmt : MemStmt :=
  hForRange dvI dvIBnd (eC 0) (eV dvAux2) (mSeqList
    [ hAssign dvTmp1 (eAdd (eV dvSubstSitePtr) (eMul (eC 7) (eV dvI))),
      hAssign dvTmp2 (eLoad (eV dvTmp1)),
      hAssign dvTmp3 (eLoad (eAdd (eV dvTmp1) (eC 1))),
      hAssign dvTmp4 (eLoad (eAdd (eV dvSubstProgArr)
        (eAdd (eMul (eC 4) (eAdd (eMul (eV dvTmp2) (eV dvS5Ptr)) (eV dvTmp3))) (eC 3)))),
      hAssign dvAux0 (eAdd (eV dvAux0) (eAdd (eLoad (eAdd (eV dvTmp1) (eC 2)))
        (eAdd (eLoad (eAdd (eV dvTmp1) (eC 4))) (eV dvTmp4)))) ])

private noncomputable def sbDescSiteBody (libEqE : HExpr) : MemStmt :=
  mSeqList
    [ hAssign dvAux3 (eAdd (eV dvSubstSitePtr) (eMul (eC 7) (eV dvStageM))),
      hAssign dvAux4 (eAdd (eAdd (eV dvS2Ptr) (eV dvAux1)) (eV dvHidSum)),
      hAssign dvRoundK (eLoad (eV dvAux3)),
      hAssign dvS0Flag (eLoad (eAdd (eV dvAux3) (eC 1))),
      hAssign dvWorkA (eLoad (eAdd (eV dvAux3) (eC 3))),
      hAssign dvWorkB (eLoad (eAdd (eV dvAux3) (eC 5))),
      hAssign dvSubstCurOff (eLoad (eAdd (eV dvAux3) (eC 6))),
      hForRange dvI dvIBnd (eC 0) (eLoad (eAdd (eV dvAux3) (eC 2))) (mSeqList
        [ hAssign dvTmp1 (eAdd (eV dvWorkA) (eMul (eC 3) (eV dvI))),
          hAssign dvTmp5 (eAdd (eV dvAux4) (eLoad (eV dvTmp1))),
          hAssign dvTmp6 (eAdd (eV dvS2Ptr) (eLoad (eAdd (eV dvTmp1) (eC 1)))),
          hAssign dvTmp7 (eLoad (eAdd (eV dvTmp1) (eC 2))),
          hEmitEqBlockOp libEqE ]),
      hForRange dvI dvIBnd (eC 0) (eLoad (eAdd (eV dvAux3) (eC 4))) (mSeqList
        [ hAssign dvTmp1 (eAdd (eV dvWorkB) (eMul (eC 3) (eV dvI))),
          hAssign dvTmp2 (eLoad (eV dvTmp1)),
          hAssign dvTmp3 (eLoad (eAdd (eV dvTmp1) (eC 1))),
          hAssign dvTmp4 (eLoad (eAdd (eV dvTmp1) (eC 2))),
          hAssign dvTmp7 (eLoad (eAdd (eV dvSubstWdArr)
            (eAdd (eMul (eV dvRoundK) (eV dvWorkH)) (eV dvTmp2)))),
          hAssign dvTmp5 (eAdd (eV dvAux4) (eV dvSubstCurOff)),
          hAssign dvTmp6 (eLoad (eAdd (eV dvWorkE)
            (eAdd (eMul (eC 2) (eV dvTmp3)) (eV dvTmp4)))),
          hAssign dvSubstCurOff (eAdd (eV dvSubstCurOff) (eV dvTmp7)),
          hEmitEqBlockOp libEqE ]),
      hAssign dvTmp1 (eAdd (eV dvSubstProgArr)
        (eMul (eC 4) (eAdd (eMul (eV dvRoundK) (eV dvS5Ptr)) (eV dvS0Flag)))),
      hAssign dvOpPtr (eLoad (eAdd (eV dvTmp1) (eC 2))),
      hAssign dvOpCnt (eLoad (eAdd (eV dvTmp1) (eC 3))),
      hAssign dvWireOff (eV dvAux4),
      hAssign dvHidSum (eAdd (eV dvHidSum) (eLoad (eV dvTmp1))),
      hCloneOpsRange ]

private noncomputable def sbDescCopiesStmt : MemStmt :=
  mSeqList
    [ hStore (eAdd (eV dvS0Ptr) (eC 2)) (eV dvHidSum),
      hAssign dvAux3 (eAdd (eV dvWorkF) (eMul (eC 5) (eV dvV))),
      hAssign dvAux4 (eLoad (eV dvAux3)),
      hAssign dvRoundK (eLoad (eAdd (eV dvAux3) (eC 1))),
      hAssign dvWorkA (eLoad (eAdd (eV dvAux3) (eC 3))),
      hAssign dvWorkB (eLoad (eAdd (eV dvAux3) (eC 4))),
      hAssign dvSubstCopLen (eAdd (eV dvAux4) (eV dvRoundK)),
      hAssign dvWorkC (eV dvHeap),
      hAssign dvSubstLocPtr (eAdd (eV dvWorkC) (eC 3)),
      hStore (eAdd (eV dvS0Ptr) (eC 6)) (eV dvWorkC),
      hStoreTriple (eV dvWorkC) (eV dvV) (eV dvSubstLocPtr) (eV dvSubstCopLen),
      hAssign dvHeap (eAdd (eV dvSubstLocPtr) (eMul (eC 3) (eV dvSubstCopLen))),
      hForRange dvI dvIBnd (eC 0) (eV dvAux4) (mSeqList
        [ hAssign dvTmp1 (eLoad (eAdd (eV dvWorkA) (eMul (eC 2) (eV dvI)))),
          hAssign dvTmp2 (eLoad (eAdd (eAdd (eV dvWorkA) (eMul (eC 2) (eV dvI))) (eC 1))),
          hAssign dvTmp3 (eLoad (eAdd (eV dvWorkG) (eAdd (eMul (eC 3) (eV dvTmp1)) (eC 2)))),
          hAssign dvTmp4 (eAdd (eLoad (eAdd (eV dvS1Ptr) (eC 7))) (eMul (eC 2) (eV dvI))),
          hAssign dvTmp5 (eLoad (eAdd (eV dvTmp4) (eC 1))),
          hIfZero (eLoad (eV dvTmp4))
            (hAssign dvTmp6 (eLoad (eAdd (eV dvWorkE) (eMul (eC 2) (eV dvTmp5)))))
            (hAssign dvTmp6 (eAdd (eV dvS2Ptr) (eV dvTmp5))),
          hStoreTriple (eAdd (eV dvSubstLocPtr) (eMul (eC 3) (eV dvI)))
            (eV dvTmp2) (eV dvTmp6) (eV dvTmp3) ]),
      hForRange dvI dvIBnd (eC 0) (eV dvRoundK) (mSeqList
        [ hAssign dvTmp1 (eLoad (eAdd (eV dvWorkB) (eMul (eC 2) (eV dvI)))),
          hAssign dvTmp2 (eLoad (eAdd (eAdd (eV dvWorkB) (eMul (eC 2) (eV dvI))) (eC 1))),
          hAssign dvTmp3 (eLoad (eAdd (eV dvWorkG) (eAdd (eMul (eC 3) (eV dvTmp1)) (eC 2)))),
          hAssign dvTmp4 (eAdd (eLoad (eAdd (eV dvS1Ptr) (eC 8))) (eMul (eC 2) (eV dvI))),
          hAssign dvTmp5 (eLoad (eAdd (eV dvTmp4) (eC 1))),
          hIfZero (eLoad (eV dvTmp4))
            (hAssign dvTmp6 (eLoad (eAdd (eV dvWorkE)
              (eAdd (eMul (eC 2) (eV dvTmp5)) (eC 1)))))
            (hAssign dvTmp6 (eAdd (eV dvS2Ptr) (eV dvTmp5))),
          hStoreTriple (eAdd (eV dvSubstLocPtr) (eMul (eC 3) (eAdd (eV dvAux4) (eV dvI))))
            (eV dvTmp2) (eV dvTmp6) (eV dvTmp3) ]) ]

private noncomputable def sbDescVBody (libEqE : HExpr) : MemStmt :=
  sbSeqPre
    [ hAssign dvS0Ptr (eAdd (eV dvDescPtr) (eMul (eC 7) (eV dvV))),
      hAssign dvS1Ptr (eAdd (eV dvS3Ptr) (eMul (eC 9) (eV dvV))),
      hAssign dvS2Ptr (eLoad (eAdd (eV dvWorkD) (eV dvV))),
      hAssign dvAux1 (eLoad (eAdd (eV dvS1Ptr) (eC 4))),
      hAssign dvAux2 (eLoad (eAdd (eV dvS1Ptr) (eC 5))),
      hAssign dvSubstSitePtr (eLoad (eAdd (eV dvS1Ptr) (eC 6))),
      hStore (eV dvS0Ptr) (eV dvS2Ptr),
      hStore (eAdd (eV dvS0Ptr) (eC 1)) (eV dvAux1),
      hStore (eAdd (eV dvS0Ptr) (eC 5)) (eC 1),
      hAssign dvAux0 (eC 0) ]
    (.seq sbDescPreCntStmt
      (sbSeqPre
        [ hAssign dvNewOpPtr (eV dvHeap),
          hStore (eAdd (eV dvS0Ptr) (eC 3)) (eV dvNewOpPtr),
          hStore (eAdd (eV dvS0Ptr) (eC 4)) (eV dvAux0),
          hAssign dvHeap (eAdd (eV dvHeap) (eMul (eC 7) (eV dvAux0))),
          hAssign dvHidSum (eC 0) ]
        (.seq (hForRange dvStageM dvStageN (eC 0) (eV dvAux2) (sbDescSiteBody libEqE))
          sbDescCopiesStmt)))

private lemma sb_hBuildSubstDesc_eq (libEqE : HExpr) :
    hBuildSubstDesc libEqE = sbSeqPre
      [ hAssign dvDescPtr (eV dvHeap),
        hAssign dvHeap (eAdd (eV dvHeap) (eMul (eC 7) (eLoad (eV dvPlanPtr)))),
        hAssign dvS5Ptr (eLoad (eAdd (eV dvTblPtr) (eC s1OffNV))),
        hAssign dvS3Ptr (eLoad (eAdd (eV dvPlanPtr) (eC 11))),
        hAssign dvWorkF (eLoad (eAdd (eV dvCurFg) (eC 2))),
        hAssign dvWorkG (eLoad (eAdd (eV dvCurFg) (eC 3))),
        hAssign dvWorkH (eLoad (eAdd (eV dvTblPtr) (eC s1OffNE))) ]
      (hForRange dvV dvVBnd (eC 0) (eLoad (eV dvPlanPtr)) (sbDescVBody libEqE)) := rfl

private lemma sb_copies_len {a b : ℕ} (f1 : Fin a → ℕ × ℕ × ℕ) (f2 : Fin b → ℕ × ℕ × ℕ) :
    ((List.finRange a).map f1 ++ (List.finRange b).map f2).length = a + b := by simp

private lemma sb_desc_vbody_frame {wm1 va wb vc vd ve : ℕ → ℕ}
    {dRow hpStart siteHpEnd cpLen : ℕ}
    (hhs : hpStart ≤ siteHpEnd)
    (fa : ∀ x, 32 ≤ x → x ∉ sbPre10Clobs → x ≠ dRow → x ≠ dRow + 1 → x ≠ dRow + 5 → va x = wm1 x)
    (fb : ∀ x, 32 ≤ x → x ∉ sbPreCntClobs → wb x = va x)
    (fc : ∀ x, 32 ≤ x → x ∉ sbMid5Clobs → x ≠ dRow + 3 → x ≠ dRow + 4 → vc x = wb x)
    (fd : ∀ x, 32 ≤ x → x ∉ sbSiteLoopClobs → (x < hpStart ∨ siteHpEnd ≤ x) → vd x = vc x)
    (fe : ∀ x, 32 ≤ x → x ∉ buildSubstDescCopiesClobs → x ≠ dRow + 2 → x ≠ dRow + 6 →
      (x < siteHpEnd ∨ siteHpEnd + 3 + 3 * cpLen ≤ x) → ve x = vd x)
    {x : ℕ} (hx : 32 ≤ x) (hnc : x ∉ sbVBodyClobs)
    (hr1 : x < dRow ∨ dRow + 7 ≤ x) (hr2 : x < hpStart ∨ siteHpEnd + 3 + 3 * cpLen ≤ x) :
    ve x = wm1 x := by
  rw [fe x hx (sb_not_mem_sub sb_copies_sub_vb hnc) (sb_rg_ne (by decide) hr1)
      (sb_rg_ne (by decide) hr1) (hr2.imp (fun h => lt_of_lt_of_le h hhs) id),
    fd x hx (sb_not_mem_sub sb_siteLoop_sub_vb hnc)
      (hr2.imp id (fun h => by omega)),
    fc x hx (sb_not_mem_sub sb_mid5_sub_vb hnc)
      (sb_rg_ne (by decide) hr1) (sb_rg_ne (by decide) hr1),
    fb x hx (sb_not_mem_sub sb_preCnt_sub_vb hnc),
    fa x hx (sb_not_mem_sub sb_pre10_sub_vb hnc)
      (sb_rg_ne0 (by decide) hr1) (sb_rg_ne (by decide) hr1) (sb_rg_ne (by decide) hr1)]

private lemma sb_desc_drow_pres {va wb vc vd ve : ℕ → ℕ}
    {dRow hpStart siteHpEnd cpLen : ℕ}
    (hD300 : 300 ≤ dRow) (hd_end : dRow + 7 ≤ hpStart) (hhs : hpStart ≤ siteHpEnd)
    (fb : ∀ x, 32 ≤ x → x ∉ sbPreCntClobs → wb x = va x)
    (fc : ∀ x, 32 ≤ x → x ∉ sbMid5Clobs → x ≠ dRow + 3 → x ≠ dRow + 4 → vc x = wb x)
    (fd : ∀ x, 32 ≤ x → x ∉ sbSiteLoopClobs → (x < hpStart ∨ siteHpEnd ≤ x) → vd x = vc x)
    (fe : ∀ x, 32 ≤ x → x ∉ buildSubstDescCopiesClobs → x ≠ dRow + 2 → x ≠ dRow + 6 →
      (x < siteHpEnd ∨ siteHpEnd + 3 + 3 * cpLen ≤ x) → ve x = vd x) :
    ve dRow = va dRow ∧ ve (dRow + 1) = va (dRow + 1) ∧ ve (dRow + 3) = vc (dRow + 3) ∧
      ve (dRow + 4) = vc (dRow + 4) ∧ ve (dRow + 5) = va (dRow + 5) := by
  have hec : ∀ t < 7, t ≠ 2 → t ≠ 6 → ve (dRow + t) = vc (dRow + t) := fun t ht h2 h6 => by
    have h3 : 300 ≤ dRow + t := by omega
    exact (fe _ (sb_32 h3) (sb_not_mem_300 sb_copiesClobs_lt300 h3)
      (by omega) (by omega) (Or.inl (by omega))).trans
      (fd _ (sb_32 h3) (sb_not_mem_300 sb_siteLoopClobs_lt300 h3) (Or.inl (by omega)))
  have hca : ∀ t < 7, t ≠ 3 → t ≠ 4 → vc (dRow + t) = va (dRow + t) := fun t _ h3' h4' => by
    have h3 : 300 ≤ dRow + t := by omega
    exact (fc _ (sb_32 h3) (sb_not_mem_300 sb_mid5_lt300 h3) (by omega) (by omega)).trans
      (fb _ (sb_32 h3) (sb_not_mem_300 sb_preCnt_lt300 h3))
  have h0 := (hec 0 (by decide) (by decide) (by decide)).trans
    (hca 0 (by decide) (by decide) (by decide))
  exact ⟨by simpa using h0,
    (hec 1 (by decide) (by decide) (by decide)).trans (hca 1 (by decide) (by decide) (by decide)),
    hec 3 (by decide) (by decide) (by decide),
    hec 4 (by decide) (by decide) (by decide),
    (hec 5 (by decide) (by decide) (by decide)).trans (hca 5 (by decide) (by decide) (by decide))⟩

private lemma sb_desc_row_mk {sh sh' : FGShape} {D : LocalData sh sh'} {S : CanonSlots sh}
    {S' : CanonSlots sh'} {lib : List TermCircuit} {libEq : ℕ}
    {St : FlatStep D S S' lib libEq} {numV : ℕ} {cV : Fin numV ≃ sh.Pos}
    {ve : ℕ → ℕ} {dRow hpL0 hpStart siteHpEnd cpLen : ℕ} {wIdx : Fin numV} {p : sh'.Pos}
    (hL0 : hpL0 ≤ hpStart) (hOp : hpStart + 7 * (St.pK p).ops.length ≤ siteHpEnd)
    (hch_len : (St.children p).length = 1)
    (hch0 : ((St.children p)[0]'(by omega)).1 = cV wIdx)
    (hcp_len : (St.copies p ⟨0, by omega⟩).length = cpLen)
    (hd0 : ve dRow = S'.nBits p) (hd1 : ve (dRow + 1) = St.τ p)
    (hd2 : ve (dRow + 2) = (St.pK p).numHid) (hd3 : ve (dRow + 3) = hpStart)
    (hd4 : ve (dRow + 4) = (St.pK p).ops.length) (hd5 : ve (dRow + 5) = 1)
    (hd6 : ve (dRow + 6) = siteHpEnd)
    (hsym : SymOpsMem ve hpStart hpL0 (siteHpEnd + 3 + 3 * cpLen) (St.pK p).ops)
    (hc0 : ve siteHpEnd = wIdx.val) (hc1 : ve (siteHpEnd + 1) = siteHpEnd + 3)
    (hc2 : ve (siteHpEnd + 2) = cpLen)
    (hcp : 0 < cpLen → ∀ j : Fin cpLen,
      let r := (St.copies p ⟨0, by omega⟩)[j.val]'(by omega)
      let q := siteHpEnd + 3 + 3 * j.val
      ve q = r.1 ∧ ve (q + 1) = r.2.1 ∧ ve (q + 2) = r.2.2) :
    sbDescRow St cV ve dRow p hpL0 (siteHpEnd + 3 + 3 * cpLen) := by
  refine ⟨hd0, hd1, hd2, fun _ => ?_, hd4, hd5.trans hch_len.symm, fun _ => ?_⟩
  · rw [hd3]; exact ⟨hL0, by omega, hsym⟩
  · rw [hd6]
    refine ⟨by omega, by omega, fun i => ?_⟩
    have hi : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega)
    subst hi
    simp only [Nat.mul_zero, Nat.add_zero]
    refine ⟨by rw [hc0, hch0]; simp, fun hpos => ?_, hc2.trans hcp_len.symm⟩
    rw [hc1]
    refine ⟨by omega, by omega, fun j => ?_⟩
    exact hcp (by omega) ⟨j.val, by omega⟩

private lemma sb_add4_eq (a b c d : ℕ) : a + b + (c + d) = a + b + c + d := by omega

private lemma sb_add5_eq (a b c d e : ℕ) : a + b + (c + d) + e = a + b + c + d + e := by omega

private lemma sb_append4_map {α β : Type*} (l1 l2 l3 l4 : List α) (f : α → β) :
    ((l1 ++ l2) ++ (l3 ++ l4)).map f = (((l1 ++ l2) ++ l3) ++ l4).map f := by
  simp only [List.append_assoc]

private lemma sb_flatMap_congr_eq {α β : Type*} (l : List α) (f g : α → List β)
    (h : ∀ x, f x = g x) : l.flatMap f = l.flatMap g := by
  rw [show f = g from funext h]

private lemma sb_site_hp_lt {hpCur opEnd pre cur tot hpStart extra sumAll B : ℕ}
    (hhi : hpCur ≤ opEnd + pre) (hstep : pre + cur ≤ tot)
    (hsum : opEnd + tot = hpStart + sumAll) (hend : hpStart + (extra + sumAll) < B) :
    hpCur + cur < B := by omega

private lemma sb_site_end_le {siteHpEnd opEnd tot hpStart cp sumAll : ℕ}
    (hhi : siteHpEnd ≤ opEnd + tot) (hsum : opEnd + tot = hpStart + sumAll) :
    siteHpEnd + 3 + 3 * cp ≤ hpStart + (3 + 3 * cp + sumAll) := by omega

private lemma sb_opEnd_lt {hpStart ops7 tot extra sumAll B : ℕ}
    (hsum : ops7 + tot = sumAll) (hend : hpStart + (extra + sumAll) < B) :
    hpStart + ops7 < B := by omega

private lemma sb_ops_lt_of_7 {hpStart nOps B : ℕ} (h : hpStart + 7 * nOps < B) : nOps < B := by
  omega

private lemma sb_ne_of_lt_add {x d c : ℕ} (h : d + 7 ≤ x) (hc : c < 7) : x ≠ d + c := by omega

private lemma sb_ne_of_lt {x d : ℕ} (h : x < d) : x ≠ d := by omega

private lemma sb_ne_of_lt_add_r {x d c : ℕ} (h : x < d) : x ≠ d + c := by omega

private lemma sb_wd_lt {wdArr g nE e numΓ hp1 : ℕ} (hg : g < numΓ) (he : e < nE)
    (h : wdArr + numΓ * nE ≤ hp1) : wdArr + g * nE + e < hp1 := by
  rw [Nat.add_assoc]; exact sb_add_lt_of_le h (sb_2d_lt hg he)

private lemma sb_lt_w_of_half {w x : ℕ} (hw : 9 ≤ w) (h : x < 2 ^ (w - 1)) : x < 2 ^ w := by
  have := sb_pow_half hw; omega

private lemma sb_desc_vbody {N : WireNetworkSpec} {H' : ℝ}
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (S_rn : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S_rn)
    {Γ : Type} [Fintype Γ] [DecidableEq Γ] {numΓ : ℕ} (cΓ : Fin numΓ ≃ Γ)
    (a : (γ : Γ) → N.I → ℕ)
    {sh : FGShape} (S : CanonSlots sh)
    (P : FGState.DemandPlacement sh.dummy
      (familyLocal fun γ => (E.R (a γ)).toOuterWireRealization))
    (ι : (familyLocal fun γ => (E.R (a γ)).toOuterWireRealization).Idx)
    (supOut : ∀ p, List {e : Σ _ : Γ, N.E // P.site ⟨e.1, N.supSrc e.2⟩ = p})
    (supOut_nd : ∀ p, (supOut p).Nodup) (supOut_mem : ∀ p e, e ∈ supOut p)
    (supIn : ∀ p, List {e : Σ _ : Γ, N.E // P.site ⟨e.1, N.supDst e.2⟩ = p})
    (supIn_nd : ∀ p, (supIn p).Nodup) (supIn_mem : ∀ p e, e ∈ supIn p)
    (demU : ∀ p, List {i : Σ _ : Γ, N.I // P.site ⟨i.1, N.demSrc i.2⟩ = p})
    (demU_nd : ∀ p, (demU p).Nodup) (demU_mem : ∀ p i, i ∈ demU p)
    (demW : ∀ p, List {i : Σ _ : Γ, N.I // P.site ⟨i.1, N.demDst i.2⟩ = p})
    (demW_nd : ∀ p, (demW p).Nodup) (demW_mem : ∀ p i, i ∈ demW p)
    (sites : ∀ p, List {v : Σ _ : Γ, N.V // P.site v = p})
    (sites_nd : ∀ p, (sites p).Nodup) (sites_mem : ∀ p v, v ∈ sites p)
    {numV numA numND : ℕ} (cV : Fin numV ≃ sh.Pos) (cA : Fin numA ≃ sh.Arc)
    (cND : Fin numND ≃ P.NonDem)
    {bBitsS bBitsE maxOldDeg maxDeg maxArgs libOff : ℕ}
    (lib : List TermCircuit) (libEq : ℕ)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLibS1 : ∀ i (hi : i < (compileLib (S1Inst.s1Lib E.P)).length),
      lib[libOff + i]? = some (compileLib (S1Inst.s1Lib E.P))[i])
    (libEqE : HExpr) (hdEq : libEqE.depth ≤ 31) (hvEq : libEqE.VarsIn 32 (2 ^ w))
    (hArgsS1 : E.Csym ≤ maxArgs ∧ 2 ≤ maxArgs) (hArgs_half : maxArgs < 2 ^ (w - 1))
    {planPtr planEnd oldFgPtr oldHpLo oldHpHi wdArr progArr nBitsP naoP hp1 : ℕ}
    {wm wm1 om1 : ℕ → ℕ} {rem1 : ℕ}
    (hSP : SubstPlanMem wm planPtr planEnd S_rn E cΓ a S P supOut supOut_nd supOut_mem
      supIn supIn_nd supIn_mem demU demU_nd demU_mem demW demW_nd demW_mem sites cV cA cND
      bBitsS bBitsE maxDeg maxArgs)
    (hFG : FGMem wm oldFgPtr S cV cA oldHpLo oldHpHi)
    (h300_lo : 300 ≤ oldHpLo) (hLoHi : oldHpLo ≤ oldHpHi) (hOldHp1 : oldHpHi ≤ hp1)
    (hPlHp1 : planEnd ≤ hp1)
    (h300_wd : 300 ≤ wdArr) (hWdHp1 : wdArr + numΓ * Fintype.card N.E ≤ hp1)
    (hWdEq : ∀ (γ : Fin numΓ) (e : Fin (Fintype.card N.E)),
      wm (wdArr + γ.val * Fintype.card N.E + e.val) =
        (ι (cΓ γ)).1.1 + (ι (cΓ γ)).1.2 ((eIdx N).symm e))
    (h300_prog : 300 ≤ progArr) (hProgHp1 : progArr + 4 * (numΓ * Fintype.card N.V) ≤ hp1)
    (hProgArr : ∀ (γ : Fin numΓ) (v₀ : Fin (Fintype.card N.V)),
      let K := (E.R (a (cΓ γ))).Kprog (ι (cΓ γ)).1 ((Fintype.equivFin N.V).symm v₀)
      let ops := K.ops.map (shiftSymOp 0 libOff)
      let pRow := progArr + 4 * (γ.val * Fintype.card N.V + v₀.val)
      wm pRow = K.numIn + K.numHid ∧
      oldHpLo ≤ wm (pRow + 2) ∧ wm (pRow + 2) + 7 * ops.length ≤ hp1 ∧
      wm (pRow + 3) = ops.length ∧ ops.length ≤ s1MaxOps N E.P ∧
      SymOpsMem wm (wm (pRow + 2)) oldHpLo hp1 ops)
    (h300_nb : 300 ≤ nBitsP) (hNbHp1 : nBitsP + numV ≤ hp1)
    (hNBits : ∀ wIdx : Fin numV,
      wm (nBitsP + wIdx.val) =
        (S.subst P ι supOut supOut_nd supOut_mem supIn supIn_nd supIn_mem).nBits (cV wIdx))
    (h300_nao : 300 ≤ naoP) (hNaoHp1 : naoP + 2 * (numND + numΓ * Fintype.card N.E) ≤ hp1)
    (hNAO : ∀ e : Fin (numND + numΓ * Fintype.card N.E),
      let S' := S.subst P ι supOut supOut_nd supOut_mem supIn supIn_nd supIn_mem
      let cA' := substArcEquiv (N := N) cND cΓ
      (∃ (k0 : Fin numV) (j0 : Fin (S'.outDeg (cV k0))),
        (S'.outSlots (cV k0) j0).1 = cA' e ∧ wm (naoP + 2 * e.val) = S'.outOff (cV k0) j0) ∧
      (∃ (k1 : Fin numV) (j1 : Fin (S'.inDeg (cV k1))),
        (S'.inSlots (cV k1) j1).1 = cA' e ∧ wm (naoP + 2 * e.val + 1) = S'.inOff (cV k1) j1))
    (hMaxOldDeg : ∀ w', S.outDeg w' ≤ maxOldDeg ∧ S.inDeg w' ≤ maxOldDeg)
    (hMaxOld_half : maxOldDeg < 2 ^ (w - 1))
    (hNumV_half : numV < 2 ^ (w - 1)) (hNumA_half : numA < 2 ^ (w - 1))
    (hNA'_half : 3 * (numND + numΓ * Fintype.card N.E) < 2 ^ (w - 1))
    (hgnV_half : numΓ * Fintype.card N.V < 2 ^ (w - 1))
    (hnV_half : Fintype.card N.V < 2 ^ (w - 1)) (hnE_half : Fintype.card N.E < 2 ^ (w - 1))
    (hWD : wm dvWorkD = nBitsP) (hWE : wm dvWorkE = naoP)
    (hWA : wm dvSubstWdArr = wdArr) (hPA : wm dvSubstProgArr = progArr)
    (hLibEq : ∀ wm', (∀ x, 32 ≤ x → x ∉ buildSubstDescClobs → x < hp1 → wm' x = wm x) →
      libEqE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' libEqE = some libEq)
    (wIdx : Fin numV) (hnS_half : (sites (cV wIdx)).length < 2 ^ (w - 1))
    (hWiresP :
      let St := flatStep_subst S (fun γ => E.R (a γ))
        (fun γ v₀ ιγ => (E.R (a γ)).Kprog_trie ιγ v₀) P ι supOut supOut_nd supOut_mem
        supIn supIn_nd supIn_mem demU demU_nd demU_mem demW demW_nd demW_mem
        sites sites_nd sites_mem lib libEq libOff heqLib hLibOK hLibS1
      (St.pK (cV wIdx)).numIn + (St.pK (cV wIdx)).numHid < 2 ^ w)
    (hv : wm1 dvV = wIdx.val) (hdp : wm1 dvDescPtr = hp1)
    (hs5 : wm1 dvS5Ptr = Fintype.card N.V) (hs3 : wm1 dvS3Ptr = wm (planPtr + 11))
    (hwf : wm1 dvWorkF = wm (oldFgPtr + 2)) (hwg : wm1 dvWorkG = wm (oldFgPtr + 3))
    (hwh : wm1 dvWorkH = Fintype.card N.E)
    (hlo : hp1 + 7 * numV ≤ wm1 dvHeap)
    (hEnd_w : wm1 dvHeap + (3 + 3 * (S.outDeg (cV wIdx) + S.inDeg (cV wIdx)) +
      ∑ s : Fin (sites (cV wIdx)).length,
        (((incDemSrc N ((sites (cV wIdx))[s.val]'s.isLt).1.2).length +
          (incDemDst N ((sites (cV wIdx))[s.val]'s.isLt).1.2).length +
          ((incSupSrc N ((sites (cV wIdx))[s.val]'s.isLt).1.2).length +
            (incSupDst N ((sites (cV wIdx))[s.val]'s.isLt).1.2).length)) * 11 +
          7 * ((E.R (a ((sites (cV wIdx))[s.val]'s.isLt).1.1)).Kprog
            (ι ((sites (cV wIdx))[s.val]'s.isLt).1.1).1
            ((sites (cV wIdx))[s.val]'s.isLt).1.2).ops.length +
          2 * (((E.R (a ((sites (cV wIdx))[s.val]'s.isLt).1.1)).Kprog
            (ι ((sites (cV wIdx))[s.val]'s.isLt).1.1).1
            ((sites (cV wIdx))[s.val]'s.isLt).1.2).ops.map (·.argsLen)).sum)) < 2 ^ w)
    (hkp1 : ∀ x, 32 ≤ x → x ∉ buildSubstDescClobs → x < hp1 → wm1 x = wm x)
    (hwm1 : ∀ x, wm1 x < 2 ^ w)
    (hrem1 : buildSubstDescVertexCost w libEqE (sites (cV wIdx)).length
      (∑ s : Fin (sites (cV wIdx)).length,
        ((incDemSrc N ((sites (cV wIdx))[s.val]'s.isLt).1.2).length +
          (incDemDst N ((sites (cV wIdx))[s.val]'s.isLt).1.2).length))
      (∑ s : Fin (sites (cV wIdx)).length,
        ((incSupSrc N ((sites (cV wIdx))[s.val]'s.isLt).1.2).length +
          (incSupDst N ((sites (cV wIdx))[s.val]'s.isLt).1.2).length))
      (∑ s : Fin (sites (cV wIdx)).length,
        ((E.R (a ((sites (cV wIdx))[s.val]'s.isLt).1.1)).Kprog
          (ι ((sites (cV wIdx))[s.val]'s.isLt).1.1).1
          ((sites (cV wIdx))[s.val]'s.isLt).1.2).ops.length)
      maxArgs (S.outDeg (cV wIdx)) (S.inDeg (cV wIdx)) ≤ rem1) :
    let p := cV wIdx
    let St := flatStep_subst S (fun γ => E.R (a γ))
      (fun γ v₀ ιγ => (E.R (a γ)).Kprog_trie ιγ v₀) P ι supOut supOut_nd supOut_mem
      supIn supIn_nd supIn_mem demU demU_nd demU_mem demW demW_nd demW_mem
      sites sites_nd sites_mem lib libEq libOff heqLib hLibOK hLibS1
    let vC := buildSubstDescVertexCost w libEqE (sites p).length
      (∑ s : Fin (sites p).length,
        ((incDemSrc N ((sites p)[s.val]'s.isLt).1.2).length +
          (incDemDst N ((sites p)[s.val]'s.isLt).1.2).length))
      (∑ s : Fin (sites p).length,
        ((incSupSrc N ((sites p)[s.val]'s.isLt).1.2).length +
          (incSupDst N ((sites p)[s.val]'s.isLt).1.2).length))
      (∑ s : Fin (sites p).length,
        ((E.R (a ((sites p)[s.val]'s.isLt).1.1)).Kprog
          (ι ((sites p)[s.val]'s.isLt).1.1).1 ((sites p)[s.val]'s.isLt).1.2).ops.length)
      maxArgs (S.outDeg p) (S.inDeg p)
    let vSz := 3 + 3 * (S.outDeg p + S.inDeg p) +
      ∑ s : Fin (sites p).length,
        (((incDemSrc N ((sites p)[s.val]'s.isLt).1.2).length +
          (incDemDst N ((sites p)[s.val]'s.isLt).1.2).length +
          ((incSupSrc N ((sites p)[s.val]'s.isLt).1.2).length +
            (incSupDst N ((sites p)[s.val]'s.isLt).1.2).length)) * 11 +
          7 * ((E.R (a ((sites p)[s.val]'s.isLt).1.1)).Kprog
            (ι ((sites p)[s.val]'s.isLt).1.1).1 ((sites p)[s.val]'s.isLt).1.2).ops.length +
          2 * (((E.R (a ((sites p)[s.val]'s.isLt).1.1)).Kprog
            (ι ((sites p)[s.val]'s.isLt).1.1).1
            ((sites p)[s.val]'s.isLt).1.2).ops.map (·.argsLen)).sum)
    ∃ ve re,
      evalMemStmt w R A u Dc (sbDescVBody libEqE) wm1 om1 rem1 = some (ve, om1, re) ∧
      SbRem rem1 vC re ∧
      wm1 dvHeap ≤ ve dvHeap ∧ ve dvHeap ≤ wm1 dvHeap + vSz ∧
      sbDescRow St cV ve (hp1 + 7 * wIdx.val) p (hp1 + 7 * numV) (ve dvHeap) ∧
      (∀ x, 32 ≤ x → x ∉ sbVBodyClobs →
        (x < hp1 + 7 * wIdx.val ∨ hp1 + 7 * wIdx.val + 7 ≤ x) →
        (x < wm1 dvHeap ∨ ve dvHeap ≤ x) → ve x = wm1 x) := by
  intro p St vC vSz
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  let S' := S.subst P ι supOut supOut_nd supOut_mem supIn supIn_nd supIn_mem
  let nS := (sites p).length
  let dRow := hp1 + 7 * wIdx.val
  let pRow := wm (planPtr + 11) + 9 * wIdx.val
  let hpStart := wm1 dvHeap
  let dem : Fin nS → ℕ := fun s =>
    (incDemSrc N ((sites p)[s.val]'s.isLt).1.2).length +
      (incDemDst N ((sites p)[s.val]'s.isLt).1.2).length
  let sup : Fin nS → ℕ := fun s =>
    (incSupSrc N ((sites p)[s.val]'s.isLt).1.2).length +
      (incSupDst N ((sites p)[s.val]'s.isLt).1.2).length
  let sK : Fin nS → SymbolicTermProg := fun s =>
    let v := (sites p)[s.val]'s.isLt
    (E.R (a v.1.1)).Kprog (ι v.1.1).1 v.1.2
  let kops : Fin nS → ℕ := fun s => (sK s).ops.length
  let kargs : Fin nS → ℕ := fun s => ((sK s).ops.map (·.argsLen)).sum
  let siteTot : Fin nS → ℕ := fun s => (sK s).numIn + (sK s).numHid
  let siteArgSz : Fin nS → ℕ := fun s => 4 * (dem s + sup s) + 2 * kargs s
  let siteCost : Fin nS → ℕ := fun s =>
    buildSubstDescSiteCost w libEqE (dem s) (sup s) (kops s) maxArgs
  let siteSeg : Fin nS → List SymOp := fun sIdx =>
    let v := (sites p)[sIdx.val]'sIdx.isLt
    let K := (E.R (a v.1.1)).Kprog (ι v.1.1).1 v.1.2
    let siteBase := S'.nBits p + St.τ p + finPrefixOff siteTot sIdx
    let demSlices :=
      segSliceMap 0 (a v.1.1) (fun i =>
        if h : N.demSrc i = v.1.2 then
          S'.nBits p + finPrefixOff (fun k : Fin (demU p).length =>
            a ((demU p)[k.val]'k.isLt).1.1 ((demU p)[k.val]'k.isLt).1.2)
            ((listMemEquiv (demU p) (demU_nd p) (demU_mem p)).symm
              ⟨⟨v.1.1, i⟩, (congrArg P.site (congrArg (Sigma.mk v.1.1) h)).trans v.2⟩)
        else 0) (incDemSrc N v.1.2) ++
      segSliceMap (segTotal (a v.1.1) (incDemSrc N v.1.2)) (a v.1.1) (fun i =>
        if h : N.demDst i = v.1.2 then
          S'.nBits p + (∑ k : Fin (demU p).length,
            a ((demU p)[k.val]'k.isLt).1.1 ((demU p)[k.val]'k.isLt).1.2) +
            finPrefixOff (fun k : Fin (demW p).length =>
              a ((demW p)[k.val]'k.isLt).1.1 ((demW p)[k.val]'k.isLt).1.2)
              ((listMemEquiv (demW p) (demW_nd p) (demW_mem p)).symm
                ⟨⟨v.1.1, i⟩, (congrArg P.site (congrArg (Sigma.mk v.1.1) h)).trans v.2⟩)
        else 0) (incDemDst N v.1.2)
    let wdγ : N.E → ℕ := fun e => (ι v.1.1).1.1 + (ι v.1.1).1.2 e
    let b1 := segTotal (a v.1.1) (incDemSrc N v.1.2)
    let b2 := b1 + segTotal (a v.1.1) (incDemDst N v.1.2)
    let b3 := b2 + segTotal wdγ (incSupSrc N v.1.2)
    let supSlices :=
      segSliceMap b2 wdγ (fun e =>
        if h : N.supSrc e = v.1.2 then
          S'.outOff p ((S'.outSlots p).symm ⟨.inr ⟨v.1.1, e⟩,
            (congrArg P.site (congrArg (Sigma.mk v.1.1) h)).trans v.2⟩)
        else 0) (incSupSrc N v.1.2) ++
      segSliceMap b3 wdγ (fun e =>
        if h : N.supDst e = v.1.2 then
          S'.inOff p ((S'.inSlots p).symm ⟨.inr ⟨v.1.1, e⟩,
            (congrArg P.site (congrArg (Sigma.mk v.1.1) h)).trans v.2⟩)
        else 0) (incSupDst N v.1.2)
    (demSlices ++ supSlices).map
        (fun s => eqBlockOp libEq (siteBase + s.srcOff) s.dstOff s.len) ++
      K.ops.map (shiftSymOp siteBase libOff)
  have hSeg_len : ∀ s : Fin nS, (siteSeg s).length = dem s + sup s + kops s := fun s => by
    dsimp only [siteSeg, dem, sup, kops, sK]
    simp only [List.length_append, List.length_map, segSliceMap_length]
  have hSeg_flat : (List.finRange nS).flatMap siteSeg = (St.pK p).ops :=
    sb_flatMap_congr_eq _ _ _ fun s => congrArg (· ++ _) (sb_append4_map _ _ _ _ _)
  have hPK_len : (St.pK p).ops.length = ∑ s : Fin nS, (dem s + sup s + kops s) := by
    rw [← hSeg_flat, sb_flatMap_len]
    exact Finset.sum_congr rfl fun s _ => hSeg_len s
  have hPK_len_seg : (St.pK p).ops.length = ∑ s : Fin nS, (siteSeg s).length := by
    rw [← hSeg_flat, sb_flatMap_len]
  -- Basic range facts (no omega in huge context)
  have h300_hp1 : 300 ≤ hp1 := le_trans h300_lo (le_trans hLoHi hOldHp1)
  have hhp1_st : hp1 ≤ hpStart := le_trans (Nat.le_add_right _ _) hlo
  have h300_st : 300 ≤ hpStart := le_trans h300_hp1 hhp1_st
  have hst_w : hpStart < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hEnd_w
  have hhp1_w : hp1 < 2 ^ w := lt_of_le_of_lt hhp1_st hst_w
  have hd_lo : hp1 ≤ dRow := Nat.le_add_right _ _
  have hD300 : 300 ≤ dRow := le_trans h300_hp1 hd_lo
  have hd_hi : dRow + 7 ≤ hp1 + 7 * numV := sb_idx_le wIdx.isLt le_rfl
  have hd_end : dRow + 7 ≤ hpStart := le_trans hd_hi hlo
  have hrh := hSP.range_hdr
  have hrv := hSP.range_vertHdr
  have hP300 : 300 ≤ pRow := sb_ge_add hrv.1
  have hP_hi : pRow + 9 ≤ hp1 := le_trans (sb_idx_le wIdx.isLt hrv.2) hPlHp1
  have hpl11_lt : planPtr + 11 < hp1 :=
    sb_add_lt_of_le (le_trans hrh.2 hPlHp1) (by decide : 11 < 12)
  have hfg_r := sb_fg_hdr_range hFG
  have hF300 : 300 ≤ oldFgPtr := le_trans h300_lo hfg_r.1
  have hF_hi : oldFgPtr + 4 ≤ hp1 := le_trans hfg_r.2 hOldHp1
  have hmem1 : ∀ x, 300 ≤ x → x < hp1 → wm1 x = wm x := fun x h1 h2 =>
    hkp1 x (sb_32 h1) (sb_not_mem_300 sb_descClobs_lt300 h1) h2
  have hreg1 : ∀ s, 32 ≤ s → s < 300 → s ∉ buildSubstDescClobs → wm1 s = wm s :=
    fun s h1 h2 h3 => hkp1 s h1 h3 (sb_lt_300 h2 h300_hp1)
  obtain ⟨_, _, _, _, _, _, _, _, v8, v9, _, _, _, _⟩ := hSP.vert_ok wIdx
  have htau_eq : wm (pRow + 4) = St.τ p := v8
  have hnS_eq : wm (pRow + 5) = nS := v9
  let siteArr := wm (pRow + 6)
  let opEnd := hpStart + 7 * (St.pK p).ops.length
  have hsum_eq := sb_site_heap_sum_eq dem sup kops kargs
  have hop_tot : opEnd + ∑ s : Fin nS, siteArgSz s =
      hpStart + ∑ s : Fin nS, ((dem s + sup s) * 11 + 7 * kops s + 2 * kargs s) := by
    dsimp only [opEnd, siteArgSz]; rw [hPK_len, Nat.add_assoc, hsum_eq]
  have hopEnd_w : opEnd < 2 ^ w := by
    dsimp only [opEnd]; rw [hPK_len]; exact sb_opEnd_lt hsum_eq hEnd_w
  have hPK_len_w : (St.pK p).ops.length < 2 ^ w := sb_ops_lt_of_7 hopEnd_w
  -- Budget split
  let cA_ := 132 * w + 1356
  let cB := 126 + nS * (198 * w + 1500)
  let cC := 66 * w + 570
  let cD := 126 + ∑ s : Fin nS, (siteCost s + 174)
  let cE := 2200 + 132 * w + (S.outDeg p + S.inDeg p) * (528 * w + 2900)
  have hcost_le : cA_ + (cB + (cC + (cD + cE))) ≤ vC :=
    sb_vertex_cost_le w libEqE (sb_site_loop_cost_le w libEqE dem sup kops maxArgs)
  have hrA0 : cA_ + (cB + (cC + (cD + cE))) ≤ rem1 := le_trans hcost_le hrem1
  -- Block A: pre10
  obtain ⟨va, ra, ea, hra, hva, ha_s0, ha_s1, ha_s2, ha_a1, ha_a2, ha_sp, ha_a0,
      ha_d0, ha_d1, ha_d5, fa⟩ :=
    sb_desc_pre10 (R := R) (A := A) (u := u) (Dc := Dc) (om := om1) hw hwm1
      (lt_trans wIdx.isLt hNumV_half) hD300
      (lt_trans (sb_add_lt_of_le hd_end (by decide)) hst_w)
      hP300 (lt_trans (sb_add_lt_of_le hP_hi (by decide)) hhp1_w)
      h300_nb (lt_trans (sb_add_lt_of_le hNbHp1 wIdx.isLt) hhp1_w)
      hdp hs3 ((hreg1 _ (by decide) (by decide) (by decide)).trans hWD) hv
      ((hmem1 _ (sb_ge_add h300_nb) (sb_add_lt_of_le hNbHp1 wIdx.isLt)).trans (hNBits wIdx))
      ((hmem1 _ (sb_ge_add hP300) (sb_add_lt_of_le hP_hi (by decide))).trans htau_eq)
      ((hmem1 _ (sb_ge_add hP300) (sb_add_lt_of_le hP_hi (by decide))).trans hnS_eq)
      (hmem1 _ (sb_ge_add hP300) (sb_add_lt_of_le hP_hi (by decide)))
      (le_trans (Nat.le_add_right _ _) hrA0)
  have hrB0 := sb_rem_step hrA0 hra
  have ha_reg : ∀ s, 32 ≤ s → s < 300 → s ∉ sbPre10Clobs → va s = wm1 s :=
    fun s h1 h2 h3 => fa s h1 h3 (sb_ne_300 h2 hD300) (sb_ne_300 h2 (sb_ge_add hD300))
      (sb_ne_300 h2 (sb_ge_add hD300))
  have ha_lo : ∀ x, 300 ≤ x → x < hp1 → va x = wm x := fun x h1 h2 =>
    have hxd : x < dRow := lt_of_lt_of_le h2 hd_lo
    (fa x (sb_32 h1) (sb_not_mem_300 sb_pre10_lt300 h1)
      (sb_ne_of_lt hxd) (sb_ne_of_lt_add_r hxd) (sb_ne_of_lt_add_r hxd)).trans (hmem1 x h1 h2)
  have ha_sp_mem := substPlanMem_frame hSP fun x h1 h2 => ha_lo x h1 (lt_of_lt_of_le h2 hPlHp1)
  have ha_sa_eq : siteArr = va (va (planPtr + 11) + 9 * wIdx.val + 6) := by
    rw [ha_lo _ (sb_ge_add hrh.1) hpl11_lt,
      ha_lo _ (sb_ge_add hP300) (sb_add_lt_of_le hP_hi (by decide))]
  -- Block B: preCount
  obtain ⟨wb, rb, eb, hrb, hb_a0, fb⟩ :=
    evalMemStmt_hBuildSubstDesc_preCount (R := R) (A := A) (u := u) (Dc := Dc) (om := om1)
      hw S_rn E cΓ a S P ι supOut supOut_nd supOut_mem supIn supIn_nd supIn_mem
      demU demU_nd demU_mem demW demW_nd demW_mem sites sites_nd sites_mem cV cA cND
      lib libEq heqLib hLibOK hLibS1 ha_sp_mem wIdx
      (le_of_lt (lt_of_le_of_lt hPlHp1 hhp1_w)) hnS_half hgnV_half hnV_half
      h300_prog (lt_of_le_of_lt hProgHp1 hhp1_w)
      (fun γ v₀ => (ha_lo _ (sb_ge_add (sb_ge_add h300_prog))
        (sb_idx_lt (sb_2d_lt γ.isLt v₀.isLt) (by decide) hProgHp1)).trans
        ((hProgArr γ v₀).2.2.2.1.trans (List.length_map _)))
      ha_sa_eq ha_sp ha_a2
      ((ha_reg _ (by decide) (by decide) (by decide)).trans
        ((hreg1 _ (by decide) (by decide) (by decide)).trans hPA))
      ((ha_reg _ (by decide) (by decide) (by decide)).trans hs5)
      ha_a0 hPK_len_w hva (le_trans (Nat.le_add_right _ _) hrB0)
  have hwb := (evalMemStmt_props w R A u Dc hw1 ra _ va om1 wb om1 rb eb hva).2
  have hrb' : SbRem ra cB rb := hrb
  have hrC0 := sb_rem_step hrB0 hrb'
  -- Block C: mid5
  obtain ⟨vc, rc, ec, hrc, hvc, hc_nop, hc_hp, hc_hid, hc_d3, hc_d4, fc⟩ :=
    sb_desc_mid5 (R := R) (A := A) (u := u) (Dc := Dc) (om := om1) hw hwb hD300
      (lt_trans (sb_add_lt_of_le hd_end (by decide)) hst_w) hopEnd_w
      ((fb _ (by decide) (by decide)).trans ha_s0)
      ((fb _ (by decide) (by decide)).trans (ha_reg _ (by decide) (by decide) (by decide)))
      hb_a0 (le_trans (Nat.le_add_right _ _) hrC0)
  have hrD0 := sb_rem_step hrC0 hrc
  have hc_reg_a : ∀ s, 32 ≤ s → s < 300 → s ∉ sbMid5Clobs → s ∉ sbPreCntClobs → vc s = va s :=
    fun s h1 h2 h3 h4 =>
      (fc s h1 h3 (sb_ne_300 h2 (sb_ge_add hD300)) (sb_ne_300 h2 (sb_ge_add hD300))).trans
        (fb s h1 h4)
  have hc_lo_wm : ∀ x, 32 ≤ x → x ∉ buildSubstDescClobs → x < hp1 → vc x = wm x :=
    fun x hx hnc hlt => by
      have hxd : x < dRow := lt_of_lt_of_le hlt hd_lo
      have hvb := sb_not_mem_sub sb_vBodyClobs_sub hnc
      rw [fc x hx (sb_not_mem_sub sb_mid5_sub_vb hvb)
          (sb_ne_of_lt_add_r hxd) (sb_ne_of_lt_add_r hxd),
        fb x hx (sb_not_mem_sub sb_preCnt_sub_vb hvb),
        fa x hx (sb_not_mem_sub sb_pre10_sub_vb hvb)
          (sb_ne_of_lt hxd) (sb_ne_of_lt_add_r hxd) (sb_ne_of_lt_add_r hxd)]
      exact hkp1 x hx hnc hlt
  -- Block D: site loop
  obtain ⟨vd, rd, ed, hrd, hvd, hd_hplo, hd_hphi, hd_hid, hd_sym, fd⟩ :=
    sb_desc_site_loop (R := R) (A := A) (u := u) (Dc := Dc) (om := om1) (opEnd := opEnd) hw
      (sbDescSiteBody libEqE) siteSeg siteTot siteArgSz siteCost
      h300_st (sb_lt_w_of_half hw hnS_half)
      (congrArg (hpStart + 7 * ·) hPK_len_seg) hvc
      ((hc_reg_a _ (by decide) (by decide) (by decide) (by decide)).trans ha_a2)
      hc_nop hc_hp hc_hid
      (fun sIdx wm_s om_s rem_s hm' hnop hop_le hhlo hhhi hhid hkp_s hwm_s hrem_s => by
        have hs_reg : ∀ s, 32 ≤ s → s < 300 → s ∉ sbSiteLoopClobs → wm_s s = vc s :=
          fun s h1 h2 h3 => hkp_s s h1 h3 (Or.inl (sb_lt_300 h2 h300_st))
        have hs_lo_wm : ∀ x, 32 ≤ x → x ∉ buildSubstDescClobs → x < hp1 → wm_s x = wm x :=
          fun x hx hnc hlt =>
            (hkp_s x hx (sb_not_mem_sub sb_siteLoop_sub_desc hnc)
              (Or.inl (lt_of_lt_of_le hlt hhp1_st))).trans (hc_lo_wm x hx hnc hlt)
        have hs_mem : ∀ x, 300 ≤ x → x < hp1 → wm_s x = wm x := fun x h1 h2 =>
          hs_lo_wm x (sb_32 h1) (sb_not_mem_300 sb_descClobs_lt300 h1) h2
        have hs_sp := substPlanMem_frame hSP fun x h1 h2 =>
          hs_mem x h1 (lt_of_lt_of_le h2 hPlHp1)
        have hs_sptr : wm_s dvSubstSitePtr = wm_s (wm_s (planPtr + 11) + 9 * wIdx.val + 6) := by
          rw [hs_mem _ (sb_ge_add hrh.1) hpl11_lt,
            hs_mem _ (sb_ge_add hP300) (sb_add_lt_of_le hP_hi (by decide))]
          exact (hs_reg _ (by decide) (by decide) (by decide)).trans
            ((hc_reg_a _ (by decide) (by decide) (by decide) (by decide)).trans ha_sp)
        have hOpCur : wm_s dvNewOpPtr + 7 *
            ((incDemSrc N ((sites p)[sIdx.val]'sIdx.isLt).1.2).length +
              (incDemDst N ((sites p)[sIdx.val]'sIdx.isLt).1.2).length +
              (incSupSrc N ((sites p)[sIdx.val]'sIdx.isLt).1.2).length +
              (incSupDst N ((sites p)[sIdx.val]'sIdx.isLt).1.2).length +
              kops sIdx) ≤ wm_s dvHeap := by
          rw [← sb_add5_eq]
          exact le_trans (hSeg_len sIdx ▸ hop_le) hhlo
        have hHpS_lt : wm_s dvHeap + siteArgSz sIdx < 2 ^ w :=
          sb_site_hp_lt hhhi (sb_finPrefixTake_step_le siteArgSz sIdx) hop_tot hEnd_w
        have hHpS_lt' : wm_s dvHeap +
            4 * ((incDemSrc N ((sites p)[sIdx.val]'sIdx.isLt).1.2).length +
              (incDemDst N ((sites p)[sIdx.val]'sIdx.isLt).1.2).length +
              (incSupSrc N ((sites p)[sIdx.val]'sIdx.isLt).1.2).length +
              (incSupDst N ((sites p)[sIdx.val]'sIdx.isLt).1.2).length) +
            2 * kargs sIdx < 2 ^ w := by
          rw [← sb_add4_eq, Nat.add_assoc]; exact hHpS_lt
        obtain ⟨ws, rs, es, hrs, hs_nop, hs_lo, hs_hi, hs_hid, hs_sym, hs_fr⟩ :=
          evalMemStmt_hBuildSubstDesc_site (R := R) (A := A) (u := u) (Dc := Dc) (om := om_s)
            hw S_rn E cΓ a S P ι supOut supOut_nd supOut_mem supIn supIn_nd supIn_mem
            demU demU_nd demU_mem demW demW_nd demW_mem sites sites_nd sites_mem cV cA cND
            lib libEq heqLib hLibOK hLibS1 libEqE hdEq hvEq hArgsS1 hArgs_half
            hs_sp wIdx sIdx h300_lo (le_trans hLoHi hOldHp1) hPlHp1 h300_wd hWdHp1
            (fun γ e => (hs_mem _ (sb_ge_add (sb_ge_add h300_wd))
              (sb_wd_lt γ.isLt e.isLt hWdHp1)).trans (hWdEq γ e))
            h300_prog hProgHp1
            (fun γ v₀ => by
              obtain ⟨p0, p1, p2, p3, _, p5⟩ := hProgArr γ v₀
              exact sb_progRow_frame h300_lo h300_prog hProgHp1 hs_mem p0 p1 p2 p3 p5)
            h300_nao hNaoHp1 (sb_nao_frame h300_nao hNaoHp1 hs_mem hNAO)
            hgnV_half hnV_half hnE_half hNA'_half
            (hnop.symm ▸ sb_ge_add hhp1_st) hOpCur hHpS_lt' hWiresP hm' hs_sptr
            ((hs_reg _ (by decide) (by decide) (by decide)).trans
              ((hc_reg_a _ (by decide) (by decide) (by decide) (by decide)).trans ha_s2))
            ((hs_reg _ (by decide) (by decide) (by decide)).trans
              ((hc_reg_a _ (by decide) (by decide) (by decide) (by decide)).trans ha_a1))
            hhid
            ((hs_lo_wm _ (by decide) (by decide) (sb_lt_300 (by decide) h300_hp1)).trans hWA)
            ((hs_reg _ (by decide) (by decide) (by decide)).trans
              ((hc_reg_a _ (by decide) (by decide) (by decide) (by decide)).trans
                ((ha_reg _ (by decide) (by decide) (by decide)).trans hwh)))
            ((hs_lo_wm _ (by decide) (by decide) (sb_lt_300 (by decide) h300_hp1)).trans hWE)
            ((hs_lo_wm _ (by decide) (by decide) (sb_lt_300 (by decide) h300_hp1)).trans hPA)
            ((hs_reg _ (by decide) (by decide) (by decide)).trans
              ((hc_reg_a _ (by decide) (by decide) (by decide) (by decide)).trans
                ((ha_reg _ (by decide) (by decide) (by decide)).trans hs5)))
            rfl rfl
            (fun wm' hfr => hLibEq wm' fun x hx hnc hlt =>
              (hfr x hx hnc hlt).trans (hs_lo_wm x hx hnc hlt))
            hwm_s hrem_s
        exact ⟨ws, rs, es, hrs, hs_nop, hs_lo,
          by dsimp only [siteArgSz]; rw [← Nat.add_assoc]; exact hs_hi,
          hs_hid, hs_sym, hs_fr⟩)
      (le_trans (Nat.le_add_right _ _) hrD0)
  have hrE0 := sb_rem_step hrD0 hrd
  let siteHpEnd := vd dvHeap
  let cpLen := S.outDeg p + S.inDeg p
  have hst_op : hpStart ≤ opEnd := Nat.le_add_right _ _
  have hst_se : hpStart ≤ siteHpEnd := le_trans hst_op hd_hplo
  have hd_se_le : siteHpEnd + 3 + 3 * cpLen ≤ hpStart + vSz :=
    sb_site_end_le hd_hphi hop_tot
  have hd_reg_a : ∀ s, 32 ≤ s → s < 300 → s ∉ sbSiteLoopClobs → s ∉ sbMid5Clobs →
      s ∉ sbPreCntClobs → vd s = va s := fun s h1 h2 h3 h4 h5 =>
    (fd s h1 h3 (Or.inl (sb_lt_300 h2 h300_st))).trans (hc_reg_a s h1 h2 h4 h5)
  have hd_lo_wm : ∀ x, 32 ≤ x → x ∉ buildSubstDescClobs → x < hp1 → vd x = wm x :=
    fun x hx hnc hlt =>
      (fd x hx (sb_not_mem_sub sb_siteLoop_sub_desc hnc)
        (Or.inl (lt_of_lt_of_le hlt hhp1_st))).trans (hc_lo_wm x hx hnc hlt)
  have hd_mem : ∀ x, 300 ≤ x → x < hp1 → vd x = wm x := fun x h1 h2 =>
    hd_lo_wm x (sb_32 h1) (sb_not_mem_300 sb_descClobs_lt300 h1) h2
  have hd_sp := substPlanMem_frame hSP fun x h1 h2 => hd_mem x h1 (lt_of_lt_of_le h2 hPlHp1)
  have hd_fg := fgMem_frame hFG fun x h1 h2 =>
    hd_mem x (le_trans h300_lo h1) (lt_of_lt_of_le h2 hOldHp1)
  have hd_s1 : vd dvS1Ptr = vd (planPtr + 11) + 9 * wIdx.val := by
    rw [hd_mem _ (sb_ge_add hrh.1) hpl11_lt]
    exact (hd_reg_a _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha_s1
  have hd_wf : vd dvWorkF = vd (oldFgPtr + 2) := by
    rw [hd_mem _ (sb_ge_add hF300) (sb_add_lt_of_le hF_hi (by decide))]
    exact (hd_reg_a _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((ha_reg _ (by decide) (by decide) (by decide)).trans hwf)
  have hd_wg : vd dvWorkG = vd (oldFgPtr + 3) := by
    rw [hd_mem _ (sb_ge_add hF300) (sb_add_lt_of_le hF_hi (by decide))]
    exact (hd_reg_a _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((ha_reg _ (by decide) (by decide) (by decide)).trans hwg)
  -- Block E: copies
  obtain ⟨ve, re, ee, hre, he_hp, he_d2, he_d6, he_c0, he_c1, he_c2, he_cp, fe⟩ :=
    evalMemStmt_hBuildSubstDesc_copies (R := R) (A := A) (u := u) (Dc := Dc) (om := om1)
      hw S_rn E cΓ a S P ι supOut supOut_nd supOut_mem supIn supIn_nd supIn_mem
      demU demU_nd demU_mem demW demW_nd demW_mem sites sites_nd sites_mem cV cA cND
      lib libEq heqLib hLibOK hLibS1 hd_sp hd_fg wIdx
      h300_lo hPlHp1 hOldHp1 h300_nao hNaoHp1 (sb_nao_frame h300_nao hNaoHp1 hd_mem hNAO)
      hNumV_half hNumA_half hNA'_half hMaxOldDeg hMaxOld_half
      hd_lo (le_trans hd_end hst_se) (lt_of_le_of_lt hd_se_le hEnd_w)
      ((hd_reg_a _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((ha_reg _ (by decide) (by decide) (by decide)).trans hv))
      ((hd_reg_a _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha_s0)
      hd_s1 hWiresP hd_wf hd_wg
      ((hd_lo_wm _ (by decide) (by decide) (sb_lt_300 (by decide) h300_hp1)).trans hWE)
      ((hd_reg_a _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha_s2)
      hd_hid rfl hvd hrE0
  -- Combine execution, cost, row invariant, and frame
  have hev : evalMemStmt w R A u Dc (sbDescVBody libEqE) wm1 om1 rem1 = some (ve, om1, re) :=
    ea _ _ _ (hMemStmt_seq_eq hw1 hva eb (ec _ _ _ (hMemStmt_seq_eq hw1 hvc ed ee)))
  have hrem_all : SbRem rem1 vC re :=
    sb_rem_mono (sb_rem_trans hra (sb_rem_trans hrb'
      (sb_rem_trans hrc (sb_rem_trans hrd (sb_rem_of hre))))) hcost_le
  obtain ⟨hd0, hd1, hd3, hd4, hd5⟩ := sb_desc_drow_pres hD300 hd_end hst_se fb fc fd fe
  have hsym_d : SymOpsMem vd hpStart opEnd siteHpEnd (St.pK p).ops := hSeg_flat ▸ hd_sym
  have hfe_hp : ∀ x, hpStart ≤ x → x < siteHpEnd → ve x = vd x := fun x h1 h2 =>
    have hx3 : 300 ≤ x := le_trans h300_st h1
    have hdx : dRow + 7 ≤ x := le_trans hd_end h1
    fe x (sb_32 hx3) (sb_not_mem_300 sb_copiesClobs_lt300 hx3)
      (sb_ne_of_lt_add hdx (by decide)) (sb_ne_of_lt_add hdx (by decide)) (Or.inl h2)
  have hsym_e : SymOpsMem ve hpStart (hp1 + 7 * numV) (siteHpEnd + 3 + 3 * cpLen)
      (St.pK p).ops :=
    symOpsMem_mono (le_trans hlo hst_op) (sb_ge_add (Nat.le_add_right _ _))
      (symOpsMem_frame hsym_d
        (fun x h1 h2 => hfe_hp x h1 (lt_of_lt_of_le h2 hd_hplo))
        (fun x h1 h2 => hfe_hp x (le_trans hst_op h1) h2))
  have hrow : sbDescRow St cV ve dRow p (hp1 + 7 * numV) (siteHpEnd + 3 + 3 * cpLen) :=
    sb_desc_row_mk hlo hd_hplo rfl rfl (sb_copies_len _ _)
      (hd0.trans ha_d0) (hd1.trans ha_d1) he_d2 (hd3.trans hc_d3) (hd4.trans hc_d4)
      (hd5.trans ha_d5) he_d6 hsym_e he_c0 he_c1 he_c2 he_cp
  exact ⟨ve, re, hev, hrem_all,
    he_hp.symm ▸ sb_ge_add (sb_ge_add hst_se),
    he_hp.symm ▸ hd_se_le,
    he_hp.symm ▸ hrow,
    fun x hx hnc hr1 hr2 => sb_desc_vbody_frame hst_se fa fb fc fd fe hx hnc hr1 (he_hp ▸ hr2)⟩

lemma evalMemStmt_hBuildSubstDesc {N : WireNetworkSpec} {H' : ℝ}
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (S_rn : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S_rn)
    {Γ : Type} [Fintype Γ] [DecidableEq Γ] {numΓ : ℕ} (cΓ : Fin numΓ ≃ Γ)
    (a : (γ : Γ) → N.I → ℕ)
    {sh : FGShape} (S : CanonSlots sh)
    (P : FGState.DemandPlacement sh.dummy
      (familyLocal fun γ => (E.R (a γ)).toOuterWireRealization))
    (ι : (familyLocal fun γ => (E.R (a γ)).toOuterWireRealization).Idx)
    (supOut : ∀ p, List {e : Σ _ : Γ, N.E // P.site ⟨e.1, N.supSrc e.2⟩ = p})
    (supOut_nd : ∀ p, (supOut p).Nodup) (supOut_mem : ∀ p e, e ∈ supOut p)
    (supIn : ∀ p, List {e : Σ _ : Γ, N.E // P.site ⟨e.1, N.supDst e.2⟩ = p})
    (supIn_nd : ∀ p, (supIn p).Nodup) (supIn_mem : ∀ p e, e ∈ supIn p)
    (demU : ∀ p, List {i : Σ _ : Γ, N.I // P.site ⟨i.1, N.demSrc i.2⟩ = p})
    (demU_nd : ∀ p, (demU p).Nodup) (demU_mem : ∀ p i, i ∈ demU p)
    (demW : ∀ p, List {i : Σ _ : Γ, N.I // P.site ⟨i.1, N.demDst i.2⟩ = p})
    (demW_nd : ∀ p, (demW p).Nodup) (demW_mem : ∀ p i, i ∈ demW p)
    (sites : ∀ p, List {v : Σ _ : Γ, N.V // P.site v = p})
    (sites_nd : ∀ p, (sites p).Nodup) (sites_mem : ∀ p v, v ∈ sites p)
    {numV numA numND : ℕ} (cV : Fin numV ≃ sh.Pos) (cA : Fin numA ≃ sh.Arc)
    (cND : Fin numND ≃ P.NonDem)
    {bBitsS bBitsE maxOldDeg maxDeg maxArgs libOff : ℕ}
    (lib : List TermCircuit) (libEq : ℕ)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLibS1 : ∀ i (hi : i < (compileLib (S1Inst.s1Lib E.P)).length),
      lib[libOff + i]? = some (compileLib (S1Inst.s1Lib E.P))[i])
    (libEqE : HExpr) (hdEq : libEqE.depth ≤ 31) (hvEq : libEqE.VarsIn 32 (2 ^ w))
    (hArgsS1 : E.Csym ≤ maxArgs ∧ 2 ≤ maxArgs) (hArgs_half : maxArgs < 2 ^ (w - 1))
    {basePtr planPtr planEnd oldFgPtr oldHpLo oldHpHi wdArr progArr nBitsP naoP hp1 : ℕ}
    {wm om : ℕ → ℕ}
    (hSP : SubstPlanMem wm planPtr planEnd S_rn E cΓ a S P supOut supOut_nd supOut_mem
      supIn supIn_nd supIn_mem demU demU_nd demU_mem demW demW_nd demW_mem sites cV cA cND
      bBitsS bBitsE maxDeg maxArgs)
    (hFG : FGMem wm oldFgPtr S cV cA oldHpLo oldHpHi)
    (hS1 : S1MemOK S_rn E libOff basePtr wm)
    (hBase300 : 300 ≤ basePtr)
    (hBase1 : basePtr + (s1StaticWords S_rn E libOff basePtr).length ≤ hp1)
    (h300_lo : 300 ≤ oldHpLo) (hLoHi : oldHpLo ≤ oldHpHi) (hOldHp1 : oldHpHi ≤ hp1)
    (hPlHp1 : planEnd ≤ hp1)
    (h300_wd : 300 ≤ wdArr) (hWdHp1 : wdArr + numΓ * Fintype.card N.E ≤ hp1)
    (hWdEq : ∀ (γ : Fin numΓ) (e : Fin (Fintype.card N.E)),
      wm (wdArr + γ.val * Fintype.card N.E + e.val) =
        (ι (cΓ γ)).1.1 + (ι (cΓ γ)).1.2 ((eIdx N).symm e))
    (h300_prog : 300 ≤ progArr) (hProgHp1 : progArr + 4 * (numΓ * Fintype.card N.V) ≤ hp1)
    (hProgArr : ∀ (γ : Fin numΓ) (v₀ : Fin (Fintype.card N.V)),
      let K := (E.R (a (cΓ γ))).Kprog (ι (cΓ γ)).1 ((Fintype.equivFin N.V).symm v₀)
      let ops := K.ops.map (shiftSymOp 0 libOff)
      let pRow := progArr + 4 * (γ.val * Fintype.card N.V + v₀.val)
      wm pRow = K.numIn + K.numHid ∧
      oldHpLo ≤ wm (pRow + 2) ∧ wm (pRow + 2) + 7 * ops.length ≤ hp1 ∧
      wm (pRow + 3) = ops.length ∧ ops.length ≤ s1MaxOps N E.P ∧
      SymOpsMem wm (wm (pRow + 2)) oldHpLo hp1 ops)
    (h300_nb : 300 ≤ nBitsP) (hNbHp1 : nBitsP + numV ≤ hp1)
    (hNBits : ∀ wIdx : Fin numV,
      wm (nBitsP + wIdx.val) =
        (S.subst P ι supOut supOut_nd supOut_mem supIn supIn_nd supIn_mem).nBits (cV wIdx))
    (h300_nao : 300 ≤ naoP) (hNaoHp1 : naoP + 2 * (numND + numΓ * Fintype.card N.E) ≤ hp1)
    (hNAO : ∀ e : Fin (numND + numΓ * Fintype.card N.E),
      let S' := S.subst P ι supOut supOut_nd supOut_mem supIn supIn_nd supIn_mem
      let cA' := substArcEquiv (N := N) cND cΓ
      (∃ (k0 : Fin numV) (j0 : Fin (S'.outDeg (cV k0))),
        (S'.outSlots (cV k0) j0).1 = cA' e ∧ wm (naoP + 2 * e.val) = S'.outOff (cV k0) j0) ∧
      (∃ (k1 : Fin numV) (j1 : Fin (S'.inDeg (cV k1))),
        (S'.inSlots (cV k1) j1).1 = cA' e ∧ wm (naoP + 2 * e.val + 1) = S'.inOff (cV k1) j1))
    (hMaxOldDeg : ∀ w', S.outDeg w' ≤ maxOldDeg ∧ S.inDeg w' ≤ maxOldDeg)
    (hMaxOld_half : maxOldDeg < 2 ^ (w - 1))
    (hNumV_half : numV < 2 ^ (w - 1)) (hNumA_half : numA < 2 ^ (w - 1))
    (hNA'_half : 3 * (numND + numΓ * Fintype.card N.E) < 2 ^ (w - 1))
    (hgnV_half : numΓ * Fintype.card N.V < 2 ^ (w - 1))
    (hnV_half : Fintype.card N.V < 2 ^ (w - 1)) (hnE_half : Fintype.card N.E < 2 ^ (w - 1))
    (hWires :
      let St := flatStep_subst S (fun γ => E.R (a γ))
        (fun γ v₀ ιγ => (E.R (a γ)).Kprog_trie ιγ v₀) P ι supOut supOut_nd supOut_mem
        supIn supIn_nd supIn_mem demU demU_nd demU_mem demW demW_nd demW_mem
        sites sites_nd sites_mem lib libEq libOff heqLib hLibOK hLibS1
      ∀ w', (St.pK w').numIn + (St.pK w').numHid < 2 ^ w)
    (hHpEnd : hp1 + 7 * numV + numV * (3 + 6 * maxOldDeg) +
      numΓ * Fintype.card N.V *
        ((2 * Fintype.card N.I + 2 * Fintype.card N.E) * 11 +
          s1MaxOps N E.P * (7 + 2 * maxArgs)) < 2 ^ w)
    (hTbl : wm dvTblPtr = basePtr) (hPl : wm dvPlanPtr = planPtr)
    (hCF : wm dvCurFg = oldFgPtr) (hWD : wm dvWorkD = nBitsP) (hWE : wm dvWorkE = naoP)
    (hWA : wm dvSubstWdArr = wdArr) (hPA : wm dvSubstProgArr = progArr) (hHp : wm dvHeap = hp1)
    (hLibEq : ∀ wm', (∀ x, 32 ≤ x → x ∉ buildSubstDescClobs → x < hp1 → wm' x = wm x) →
      libEqE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' libEqE = some libEq)
    (hwm : ∀ x, wm x < 2 ^ w)
    {rem : ℕ}
    (hrem : buildSubstDescCost numV numΓ (Fintype.card N.I) (Fintype.card N.E)
      (Fintype.card N.V) maxOldDeg (s1MaxOps N E.P) maxArgs w libEqE ≤ rem) :
    let St := flatStep_subst S (fun γ => E.R (a γ))
      (fun γ v₀ ιγ => (E.R (a γ)).Kprog_trie ιγ v₀)
      P ι supOut supOut_nd supOut_mem supIn supIn_nd supIn_mem demU demU_nd demU_mem
      demW demW_nd demW_mem sites sites_nd sites_mem lib libEq libOff heqLib hLibOK hLibS1
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hBuildSubstDesc libEqE) wm om rem = some (wm', om, rem') ∧
      rem - buildSubstDescCost numV numΓ (Fintype.card N.I) (Fintype.card N.E)
        (Fintype.card N.V) maxOldDeg (s1MaxOps N E.P) maxArgs w libEqE ≤ rem' ∧
      wm' dvDescPtr = hp1 ∧
      hp1 + 7 * numV ≤ wm' dvHeap ∧
      wm' dvHeap ≤ hp1 + 7 * numV + numV * (3 + 6 * maxOldDeg) +
        numΓ * Fintype.card N.V *
          ((2 * Fintype.card N.I + 2 * Fintype.card N.E) * 11 +
            s1MaxOps N E.P * (7 + 2 * maxArgs)) ∧
      StepDescMem wm' hp1 numV St cV cV oldHpLo (wm' dvHeap) ∧
      (∀ x, 32 ≤ x → x ∉ buildSubstDescClobs → (x < hp1 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro St
  let nI := Fintype.card N.I; let nE := Fintype.card N.E; let nV := Fintype.card N.V
  let siteDem : ∀ (k : Fin numV), Fin (sites (cV k)).length → ℕ := fun k s =>
    (incDemSrc N ((sites (cV k))[s.val]'s.isLt).1.2).length +
      (incDemDst N ((sites (cV k))[s.val]'s.isLt).1.2).length
  let siteSup : ∀ (k : Fin numV), Fin (sites (cV k)).length → ℕ := fun k s =>
    (incSupSrc N ((sites (cV k))[s.val]'s.isLt).1.2).length +
      (incSupDst N ((sites (cV k))[s.val]'s.isLt).1.2).length
  let siteK : ∀ (k : Fin numV), Fin (sites (cV k)).length → SymbolicTermProg := fun k s =>
    let v := (sites (cV k))[s.val]'s.isLt
    (E.R (a v.1.1)).Kprog (ι v.1.1).1 v.1.2
  let vHeapSz : Fin numV → ℕ := fun k =>
    3 + 3 * (S.outDeg (cV k) + S.inDeg (cV k)) +
      ∑ s : Fin (sites (cV k)).length,
        ((siteDem k s + siteSup k s) * 11 + 7 * (siteK k s).ops.length +
          2 * ((siteK k s).ops.map (·.argsLen)).sum)
  let vCost : Fin numV → ℕ := fun k =>
    buildSubstDescVertexCost w libEqE (sites (cV k)).length
      (∑ s, siteDem k s) (∑ s, siteSup k s) (∑ s, (siteK k s).ops.length)
      maxArgs (S.outDeg (cV k)) (S.inDeg (cV k))
  have hCardΓ : Fintype.card Γ = numΓ :=
    (Fintype.card_congr cΓ.symm).trans (Fintype.card_fin numΓ)
  have hsumS : ∑ k : Fin numV, (sites (cV k)).length = numΓ * nV := by
    rw [subst_sum_sites_length cV P.site sites sites_nd sites_mem, hCardΓ]
  have hk_bd : ∀ k s, (siteK k s).ops.length ≤ s1MaxOps N E.P := fun k s => by
    let v := (sites (cV k))[s.val]'s.isLt
    have h0 := (hProgArr (cΓ.symm v.1.1) (Fintype.equivFin N.V v.1.2)).2.2.2.2.1
    dsimp only at h0
    rw [List.length_map, cΓ.apply_symm_apply, (Fintype.equivFin N.V).symm_apply_apply] at h0
    exact h0
  have hsum_vHeap : ∑ k : Fin numV, vHeapSz k ≤
      numV * (3 + 6 * maxOldDeg) +
        numΓ * nV * ((2 * nI + 2 * nE) * 11 + s1MaxOps N E.P * (7 + 2 * maxArgs)) :=
    sb_vheap_total_le (fun k => (sites (cV k)).length) vHeapSz hsumS fun k =>
      sb_vheap_each_le (siteDem k) (siteSup k) (fun s => (siteK k s).ops.length)
        (fun s => ((siteK k s).ops.map (·.argsLen)).sum)
        (hMaxOldDeg (cV k)).1 (hMaxOldDeg (cV k)).2
        (fun s => sb_inc_dem_le N _) (fun s => sb_inc_sup_le N _) (hk_bd k)
        (fun s => sb_sum_map_le _ maxArgs _ fun op hop =>
          let v := (sites (cV k))[s.val]'s.isLt
          le_trans ((E.R (a v.1.1)).Kprog_args_le (ι v.1.1).1 (ι v.1.1).2 v.1.2 op hop) hArgsS1.1)
  have hcost_le : (66 * w + 972) + (0 * w + 156 + ∑ k : Fin numV, (vCost k + 174)) ≤
      buildSubstDescCost numV numΓ nI nE nV maxOldDeg (s1MaxOps N E.P) maxArgs w libEqE :=
    sb_desc_cost_le numV numΓ nI nE nV maxOldDeg (s1MaxOps N E.P) maxArgs w libEqE
      (fun k => (sites (cV k)).length) vCost hsumS fun k =>
        sb_vertex_cost_each_le w libEqE
          (sb_sum_fin_le_const _ fun s => sb_inc_dem_le N _)
          (sb_sum_fin_le_const _ fun s => sb_inc_sup_le N _)
          (sb_sum_fin_le_const _ (hk_bd k))
          (hMaxOldDeg (cV k)).1 (hMaxOldDeg (cV k)).2
  have hrem0 := le_trans hcost_le hrem
  have hHpL0_sum_w : hp1 + 7 * numV + ∑ k : Fin numV, vHeapSz k < 2 ^ w :=
    lt_of_le_of_lt (Nat.add_le_add_left hsum_vHeap _)
      (by rw [← Nat.add_assoc]; exact hHpEnd)
  have hHpL0_w : hp1 + 7 * numV < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hHpL0_sum_w
  have hhp1_w : hp1 < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hHpL0_w
  have h300_hp1 : 300 ≤ hp1 := le_trans h300_lo (le_trans hLoHi hOldHp1)
  have hrh := hSP.range_hdr
  have hfg_r := sb_fg_hdr_range hFG
  have hHdr : basePtr + s1HdrSize ≤ hp1 :=
    le_trans (Nat.add_le_add_left (sb_s1Hdr_le S_rn E libOff basePtr) basePtr) hBase1
  obtain ⟨w7, r7, eProl, hr7, hw7, h7_dp, h7_hp, h7_s5, h7_s3, h7_wf, h7_wg, h7_wh, f7⟩ :=
    sb_desc_prol (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw hwm
      hrh.1 (lt_trans (sb_add_lt_of_le (le_trans hrh.2 hPlHp1) (by decide)) hhp1_w)
      hBase300 (lt_trans (sb_add_lt_of_le hHdr (by decide)) hhp1_w)
      (lt_trans (sb_add_lt_of_le hHdr (by decide)) hhp1_w)
      (le_trans h300_lo hfg_r.1)
      (lt_trans (sb_add_lt_of_le (le_trans hfg_r.2 hOldHp1) (by decide)) hhp1_w)
      hNumV_half hHpL0_w hHp hPl hTbl hCF hSP.hdr_numV rfl hS1.hdr_nV hS1.hdr_nE rfl rfl
      (le_trans (Nat.le_add_right _ _) hrem0)
  have h7_kp : ∀ x, 32 ≤ x → x ∉ buildSubstDescClobs → w7 x = wm x :=
    fun x hx hnc => f7 x hx (sb_not_mem_sub sb_prolClobs_sub hnc)
  obtain ⟨wm', rem', eLoop, hrLoop, hdp, hlo, hhi, hdesc, hkp⟩ :=
    sb_desc_vloop (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw St cV cV
      (sbDescVBody libEqE) vHeapSz vCost h300_hp1 hrh.1 (sb_lt_w_of_half hw hNumV_half) hw7
      ((f7 _ (by decide) (by decide)).trans hPl)
      ((h7_kp _ (sb_32 hrh.1) (sb_not_mem_300 sb_descClobs_lt300 hrh.1)).trans hSP.hdr_numV)
      h7_dp h7_hp h7_s5 h7_s3 h7_wf h7_wg h7_wh h7_kp
      (fun wIdx wm1 om1 rem1 hv hdp1 hs5 hs3 hwf hwg hwh hlo1 hhi1 hkp1 hwm1 hrem1 => by
        have hnS_le : (sites (cV wIdx)).length ≤ numΓ * nV :=
          hsumS ▸ Finset.single_le_sum (f := fun k => (sites (cV k)).length)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ wIdx)
        have hEnd1 : wm1 dvHeap + vHeapSz wIdx < 2 ^ w :=
          lt_of_le_of_lt (Nat.add_le_add_right hhi1 _)
            (by rw [Nat.add_assoc]
                exact lt_of_le_of_lt
                  (Nat.add_le_add_left (sb_finPrefixTake_step_le vHeapSz wIdx) _) hHpL0_sum_w)
        exact sb_desc_vbody hw S_rn E cΓ a S P ι supOut supOut_nd supOut_mem
          supIn supIn_nd supIn_mem demU demU_nd demU_mem demW demW_nd demW_mem
          sites sites_nd sites_mem cV cA cND lib libEq heqLib hLibOK hLibS1
          libEqE hdEq hvEq hArgsS1 hArgs_half hSP hFG h300_lo hLoHi hOldHp1 hPlHp1
          h300_wd hWdHp1 hWdEq h300_prog hProgHp1 hProgArr h300_nb hNbHp1 hNBits
          h300_nao hNaoHp1 hNAO hMaxOldDeg hMaxOld_half hNumV_half hNumA_half hNA'_half
          hgnV_half hnV_half hnE_half hWD hWE hWA hPA hLibEq wIdx
          (lt_of_le_of_lt hnS_le hgnV_half) (hWires (cV wIdx))
          hv hdp1 hs5 hs3 hwf hwg hwh hlo1 hEnd1 hkp1 hwm1 hrem1)
      (sb_rem_step hrem0 hr7)
  refine ⟨wm', rem', by rw [sb_hBuildSubstDesc_eq]; exact eProl _ _ _ eLoop,
    sb_rem_out (sb_rem_mono (sb_rem_trans hr7 hrLoop) hcost_le),
    hdp, hlo,
    le_trans hhi
      ((Nat.add_le_add_left hsum_vHeap (hp1 + 7 * numV)).trans_eq (Nat.add_assoc _ _ _).symm),
    fun k => sb_descRow_frame_mono (le_trans (le_trans hLoHi hOldHp1) (Nat.le_add_right _ _))
      le_rfl (fun _ _ => rfl) (fun _ _ _ => rfl) (hdesc k),
    hkp⟩

/-! ##### Helpers and main theorems for `hBuildSubst` and rejection -/

private def sbP012Clobs : List ℕ := [dvP0, dvP1, dvP2]

private lemma sb_all_lt300_of {l : List ℕ} (h : (l.all fun x => decide (x < 300)) = true) :
    ∀ x ∈ l, x < 300 := fun x hx => of_decide_eq_true (List.all_eq_true.mp h x hx)

private lemma sb_p012_lt300 : ∀ x ∈ sbP012Clobs, x < 300 := by decide
private lemma sb_p1Clobs_lt300 : ∀ x ∈ buildSubstPass1Clobs, x < 300 :=
  sb_all_lt300_of (by decide)
private lemma sb_fgClobs_lt300 : ∀ x ∈ buildSubstInitFGClobs, x < 300 :=
  sb_all_lt300_of (by decide)
private lemma sb_execClobs_lt300 : ∀ x ∈ allocAndExecFlatStepClobs, x < 300 :=
  sb_all_lt300_of (by decide)

private lemma sb_p012_sub_all : ∀ x ∈ sbP012Clobs, x ∈ buildSubstClobs := by
  intro x hx; simp only [sbP012Clobs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> simp [buildSubstClobs]

private lemma sb_p1_sub_all : ∀ x ∈ buildSubstPass1Clobs, x ∈ buildSubstClobs :=
  fun _ hx => by simp [buildSubstClobs, hx]

private lemma sb_fg_sub_all : ∀ x ∈ buildSubstInitFGClobs, x ∈ buildSubstClobs :=
  fun _ hx => by simp [buildSubstClobs, hx]

private lemma sb_desc_sub_all : ∀ x ∈ buildSubstDescClobs, x ∈ buildSubstClobs :=
  fun _ hx => by simp [buildSubstClobs, hx]

private lemma sb_exec_sub_all : ∀ x ∈ allocAndExecFlatStepClobs, x ∈ buildSubstClobs :=
  fun _ hx => by simp [buildSubstClobs, hx]

private lemma sb_curFg_mem_all : dvCurFg ∈ buildSubstClobs := by simp [buildSubstClobs]

private lemma sb_not_mem_of_all {l : List ℕ} {s : ℕ} (h : (l.all fun x => x != s) = true) :
    s ∉ l := fun hm => by
  have := List.all_eq_true.mp h s hm; simp at this

private lemma sb_pass2_p012 {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    {oldOpsPtr descPtr planPtr numV rem : ℕ}
    (hwm : ∀ x, wm x < 2 ^ w) (hPl300 : 300 ≤ planPtr)
    (hCO : wm dvCurOpsPtr = oldOpsPtr) (hDP : wm dvDescPtr = descPtr)
    (hPl : wm dvPlanPtr = planPtr) (hmNV : wm planPtr = numV)
    (hrem : 0 * w + 174 ≤ rem) :
    ∃ wm' rem',
      (∀ sTail wF rF, evalMemStmt w R A u Dc sTail wm' om rem' = some (wF, om, rF) →
        evalMemStmt w R A u Dc (sbSeqPre
          [ hAssign dvP0 (eV dvCurOpsPtr),
            hAssign dvP1 (eV dvDescPtr),
            hAssign dvP2 (eLoad (eV dvPlanPtr)) ] sTail) wm om rem = some (wF, om, rF)) ∧
      SbRem rem (0 * w + 174) rem' ∧ (∀ x, wm' x < 2 ^ w) ∧
      wm' dvP0 = oldOpsPtr ∧ wm' dvP1 = descPtr ∧ wm' dvP2 = numV ∧
      (∀ x, 32 ≤ x → x ∉ sbP012Clobs → wm' x = wm x) := by
  have hw1 : 1 ≤ w := by omega
  obtain ⟨w1, r1, e1, hr1, hw1', v1, f1⟩ :=
    sb_assign (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvP0 (eV dvCurOpsPtr)
      0 48 rem (by decide) (by decide) (by decide) hwm (sb_ev_v hCO)
      (sb_need0 hrem (by decide) (by decide))
  obtain ⟨w2, r2, e2, hr2, hw2', v2, f2⟩ :=
    sb_assign (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvP1 (eV dvDescPtr)
      0 48 r1 (by decide) (by decide) (by decide) hw1'
      (sb_ev_v ((f1 _ (by decide) (by decide)).trans hDP))
      (sb_need hrem hr1 (by decide) (by decide))
  have hc2 : SbRem rem (0 * w + 96) r2 := sb_rem_lin hr1 hr2 (by decide) (by decide)
  have h2_pl : w2 dvPlanPtr = planPtr :=
    (f2 _ (by decide) (by decide)).trans ((f1 _ (by decide) (by decide)).trans hPl)
  have h2_nv : w2 planPtr = numV :=
    (f2 _ (sb_32 hPl300) (sb_300_ne hPl300 (by decide))).trans
      ((f1 _ (sb_32 hPl300) (sb_300_ne hPl300 (by decide))).trans hmNV)
  obtain ⟨w3, r3, e3, hr3, hw3', v3, f3⟩ :=
    sb_assign (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvP2 (eLoad (eV dvPlanPtr))
      0 78 r2 (by decide) (by decide) (by decide) hw2'
      (sb_ev_load_v h2_pl (sb_32 hPl300) h2_nv)
      (sb_need hrem hc2 (by decide) (by decide))
  have hc3 : SbRem rem (0 * w + 174) r3 := sb_rem_lin hc2 hr3 (by decide) (by decide)
  exact ⟨w3, r3, fun _ _ _ ht =>
    hMemStmt_seq_eq hw1 hwm e1 (hMemStmt_seq_eq hw1 hw1' e2 (hMemStmt_seq_eq hw1 hw2' e3 ht)),
    hc3, hw3',
    (f3 _ (by decide) (by decide)).trans ((f2 _ (by decide) (by decide)).trans v1),
    (f3 _ (by decide) (by decide)).trans v2, v3,
    fun x hx hn => (f3 x hx (sb_ne_of_not_mem (by decide) hn)).trans
      ((f2 x hx (sb_ne_of_not_mem (by decide) hn)).trans
        (f1 x hx (sb_ne_of_not_mem (by decide) hn)))⟩

private lemma sb_pass1_ops_eq {f : SymOp → SymOp} (libOff : ℕ) (l : List SymOp)
    (h1 : ∀ c x t args, f (.repeatBlock c x t args) = .repeatBlock c x (t + libOff) args)
    (h2 : ∀ c r x t a, f (.s1Repeat c r x t a) = .s1Repeat c r x t a) :
    l.map f = l.map (shiftSymOp 0 libOff) :=
  List.map_congr_left fun op _ => by
    cases op with
    | repeatBlock c x t args => rw [h1]; simp [shiftSymOp]
    | s1Repeat c r x t a => rw [h2]; simp [shiftSymOp]

private lemma sb_pass1_prog_row {w1 w2 : ℕ → ℕ}
    {oldHpLo hpInit numΓ nI nE nV maxOps fSz pass1End fgEnd tot hpStart hpEnd : ℕ}
    {ops1 ops : List SymOp} (γ : Fin numΓ) (v₀ : Fin nV)
    (h300_lo : 300 ≤ oldHpLo) (hLoInit : oldHpLo ≤ hpInit)
    (hFSz : s1LocSize + 2 * nI + 2 * nE + 7 * maxOps ≤ fSz)
    (hP1Eq : hpInit + numΓ * nE + 4 * (numΓ * nV) + numΓ * nE + numΓ * nV * fSz = pass1End)
    (hP1Fg : pass1End ≤ fgEnd)
    (hfr : ∀ x, 300 ≤ x → x < pass1End → w2 x = w1 x)
    (hArrSt : hpInit + numΓ * nE + 4 * (numΓ * nV) + numΓ * nE +
      (γ.val * nV + v₀.val) * fSz + s1LocSize + 2 * nI + 2 * nE ≤ hpStart)
    (r0 : w1 (hpInit + numΓ * nE + 4 * (γ.val * nV + v₀.val)) = tot)
    (r2 : w1 (hpInit + numΓ * nE + 4 * (γ.val * nV + v₀.val) + 2) =
      hpInit + numΓ * nE + 4 * (numΓ * nV) + numΓ * nE +
        (γ.val * nV + v₀.val) * fSz + s1LocSize + 2 * nI + 2 * nE)
    (r3 : w1 (hpInit + numΓ * nE + 4 * (γ.val * nV + v₀.val) + 3) = ops1.length)
    (r4 : ops1.length ≤ maxOps)
    (hpe : hpEnd ≤ hpInit + numΓ * nE + 4 * (numΓ * nV) + numΓ * nE +
      (γ.val * nV + v₀.val) * fSz + fSz)
    (hsym : SymOpsMem w1
      (hpInit + numΓ * nE + 4 * (numΓ * nV) + numΓ * nE +
        (γ.val * nV + v₀.val) * fSz + s1LocSize + 2 * nI + 2 * nE) hpStart hpEnd ops1)
    (hops : ops1 = ops) :
    let pRow := hpInit + numΓ * nE + 4 * (γ.val * nV + v₀.val)
    w2 pRow = tot ∧ oldHpLo ≤ w2 (pRow + 2) ∧ w2 (pRow + 2) + 7 * ops.length ≤ fgEnd ∧
      w2 (pRow + 3) = ops.length ∧ ops.length ≤ maxOps ∧
      SymOpsMem w2 (w2 (pRow + 2)) oldHpLo fgEnd ops := by
  subst hops
  intro pRow
  have hi := sb_2d_lt γ.isLt v₀.isLt
  have hmul : (γ.val * nV + v₀.val + 1) * fSz ≤ numΓ * nV * fSz :=
    Nat.mul_le_mul_right fSz hi
  rw [Nat.add_mul, Nat.one_mul] at hmul
  have hrow : ∀ d < 4, w2 (pRow + d) = w1 (pRow + d) := fun d hd =>
    hfr _ (by dsimp only [pRow]; omega) (by dsimp only [pRow]; omega)
  have hrow0 : w2 pRow = w1 pRow := by simpa using hrow 0 (by decide)
  rw [hrow0, hrow 2 (by decide), hrow 3 (by decide), r2]
  refine ⟨r0, by omega, by omega, r3, r4, ?_⟩
  exact symOpsMem_mono (by omega) (by omega)
    (symOpsMem_frame hsym
      (fun x hx1 hx2 => hfr x (by omega) (by omega))
      (fun x hx1 hx2 => hfr x (by omega) (by omega)))

private lemma sb_if_add_ge (c : Prop) [Decidable c] (a b : ℕ) :
    a ≤ (if c then a else a + b) := by
  split_ifs <;> omega

private lemma sb_eo_nV_nE_half {N : WireNetworkSpec} {H' : ℝ}
    {S_rn : ExactRatNormSpec N H'} {E : ExplicitS1Realization N H' S_rn}
    {libOff w maxA maxWc : ℕ} (hEO : S1EmitOK S_rn E libOff w maxA maxWc) :
    Fintype.card N.V < 2 ^ (w - 1) ∧ Fintype.card N.E < 2 ^ (w - 1) := by
  have h := hEO.small_lt; omega

private lemma sb_pass1_bounds {w hpInit numΓ nE nV fSz : ℕ} (hw : 9 ≤ w)
    (h : hpInit + (2 * numΓ * nE + 4 * numΓ * nV + numΓ * nV * fSz) < 2 ^ w) :
    hpInit + numΓ * nE ≤ hpInit + (2 * numΓ * nE + 4 * numΓ * nV + numΓ * nV * fSz) ∧
    hpInit + numΓ * nE + 4 * (numΓ * nV) ≤
      hpInit + (2 * numΓ * nE + 4 * numΓ * nV + numΓ * nV * fSz) ∧
    numΓ * nV < 2 ^ (w - 1) := by
  have h2 : 2 * numΓ * nE = 2 * (numΓ * nE) := by ring
  have h4 : 4 * numΓ * nV = 4 * (numΓ * nV) := by ring
  refine ⟨by omega, by omega, sb_half_of_mul hw (by decide : 2 ≤ 4) (by omega)⟩

private lemma sb_heap_split {hpInit p1 fg desc exec B : ℕ}
    (h : hpInit + (p1 + fg + desc + exec + 64) < B) :
    hpInit + p1 < B ∧ hpInit + p1 + fg < B ∧ hpInit + p1 + fg + desc < B ∧
      hpInit + p1 + fg + desc + exec < B := by omega

private lemma sb_fg_layout {p1End numV numA' maxDeg fgEnd sumDeg : ℕ}
    (hlo : p1End + 4 * numV + 3 * numA' + 4 + 5 * numV + 3 * numA' + numV + 2 * numA' ≤ fgEnd)
    (hhi : fgEnd ≤ p1End + 4 * numV + 3 * numA' + 4 + 5 * numV + 3 * numA' + numV + 2 * numA' +
      sumDeg)
    (hsum : sumDeg ≤ 4 * numV * maxDeg) :
    p1End ≤ fgEnd ∧
    p1End + 4 * numV + 3 * numA' + 4 + 5 * numV + 3 * numA' + numV ≤ fgEnd ∧
    fgEnd ≤ p1End + (4 * numV + 3 * numA' + (4 + 6 * numV + 5 * numA' + 4 * numV * maxDeg)) := by
  omega

private lemma sb_fg_deg_sum_le {numV maxDeg : ℕ} (oD iD : Fin numV → ℕ)
    (h : ∀ k, oD k ≤ maxDeg ∧ iD k ≤ maxDeg) :
    ∑ k : Fin numV, 2 * (oD k + iD k) ≤ 4 * numV * maxDeg := by
  have h1 := sb_sum_fin_le_const (fun k => 2 * (oD k + iD k)) (M := 4 * maxDeg) fun k => by
    have := h k; omega
  exact h1.trans_eq (by ring)

private lemma sb_fg_hp_lt {p1End a b c B : ℕ} (h : p1End + (a + b + c) < B) :
    p1End + a + b + c < B := by omega

private lemma sb_desc_hp_lt {fgEnd base a b c B : ℕ} (h1 : fgEnd ≤ base)
    (h2 : base + (a + b + c) < B) : fgEnd + a + b + c < B := by omega

private lemma sb_desc_end_le {fgEnd descEnd base a b c : ℕ} (h1 : fgEnd ≤ base)
    (h2 : descEnd ≤ fgEnd + a + b + c) : descEnd ≤ base + (a + b + c) := by omega

private lemma sb_exec_hp_lt {descEnd base a s bd B : ℕ} (h1 : descEnd ≤ base) (h2 : s ≤ bd)
    (h3 : base + (a + bd) < B) : descEnd + a + s < B := by omega

private lemma sb_exec_end_le {hpF descEnd hpInit p1 fg desc a s bd : ℕ}
    (h1 : descEnd ≤ hpInit + p1 + fg + desc) (h2 : hpF ≤ descEnd + a + s) (h3 : s ≤ bd) :
    hpF ≤ hpInit + (p1 + fg + desc + (a + bd) + 64) := by omega

private lemma sb_wires_sub {nIn tau hid rest B : ℕ} (h : nIn + (tau + hid + rest) < B) :
    nIn + tau + hid < B ∧ nIn < B := by omega

private lemma sb_allocExecCost_mono {numV sumCh sumOps sumOpsBd maxArgs w : ℕ} {libEqE : HExpr}
    (hch : sumCh = numV) (hops : sumOps ≤ sumOpsBd) :
    allocAndExecFlatStepCost numV sumCh sumOps maxArgs w libEqE ≤
      allocAndExecFlatStepCost numV numV sumOpsBd maxArgs w libEqE := by
  rw [hch]
  dsimp only [allocAndExecFlatStepCost, execFlatStepCost]
  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_right _ hops) _) _

private lemma sb_subst_cost_le {w c1 c2 c3 c4 c4Bd : ℕ} (h4 : c4 ≤ c4Bd) :
    c1 + (c2 + (c3 + ((0 * w + 174) + (c4 + (0 * w + 48))))) ≤ c1 + c2 + c3 + c4Bd + 1000 := by
  omega

private lemma sb_subst_p1_cost_le (c1 c2 c3 c4 : ℕ) : c1 ≤ c1 + c2 + c3 + c4 + 1000 := by omega

private lemma sb_argsLen_flatMap {n M : ℕ} {α : Type*} (sl : Fin n → List α)
    (mk : Fin n → α → SymOp) (ks : Fin n → List SymOp) (shf : Fin n → SymOp → SymOp)
    (h1 : ∀ i s, (mk i s).argsLen ≤ M)
    (h2 : ∀ i op, op ∈ ks i → (shf i op).argsLen ≤ M) :
    ∀ op ∈ (List.finRange n).flatMap (fun i => (sl i).map (mk i) ++ (ks i).map (shf i)),
      op.argsLen ≤ M := by
  intro op hop
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_append, List.mem_map] at hop
  rcases hop with ⟨i, ⟨s, _, rfl⟩ | ⟨op0, hop0, rfl⟩⟩
  · exact h1 i s
  · exact h2 i op0 hop0

private lemma sb_sum_fin_one {n : ℕ} (hn : n = 1) (f : Fin n → ℕ) :
    ∑ i : Fin n, f i = f ⟨0, by omega⟩ := by
  subst hn; exact Fin.sum_univ_one f

private lemma sb_next_ops_sum_le {numV numΓ nV K maxOldDeg : ℕ}
    (oldO newO nS : Fin numV → ℕ)
    (hsumS : ∑ k : Fin numV, nS k = numΓ * nV)
    (hper : ∀ k, newO k ≤ oldO k + nS k * K + 2 * maxOldDeg) :
    ∑ k : Fin numV, newO k ≤ (∑ k, oldO k) + numΓ * nV * K + 2 * numV * maxOldDeg := by
  have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hper k
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hsumS,
    Finset.sum_const, Finset.card_fin, smul_eq_mul] at h1
  have h2 : numV * (2 * maxOldDeg) = 2 * numV * maxOldDeg := by ring
  rwa [h2] at h1

private lemma sb_exec_heap_sum_le {numV maxArgs bd : ℕ} (ops : Fin numV → List SymOp)
    (hargs : ∀ k, ∀ op ∈ ops k, op.argsLen ≤ maxArgs)
    (hlen : ∑ k : Fin numV, (ops k).length ≤ bd) :
    ∑ k : Fin numV, (7 * (ops k).length + 2 * ((ops k).map (·.argsLen)).sum) ≤
      bd * (7 + 2 * maxArgs) := by
  have hper : ∀ k : Fin numV,
      7 * (ops k).length + 2 * ((ops k).map (·.argsLen)).sum ≤
        (ops k).length * (7 + 2 * maxArgs) := fun k => by
    have hm := sb_sum_map_le (·.argsLen) maxArgs (ops k) (hargs k)
    have heq : (ops k).length * (7 + 2 * maxArgs) =
        7 * (ops k).length + 2 * ((ops k).length * maxArgs) := by ring
    omega
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hper k
  rw [← Finset.sum_mul] at hsum
  exact le_trans hsum (Nat.mul_le_mul_right _ hlen)

private lemma sb_subst_frame_all {wm w1 w2 w3 w6 w7 w8 : ℕ → ℕ}
    {hpInit p1End fgEnd descEnd hp7 : ℕ}
    (h01 : hpInit ≤ p1End) (h12 : p1End ≤ fgEnd) (h23 : fgEnd ≤ descEnd) (h37 : descEnd ≤ hp7)
    (f1 : ∀ x, 32 ≤ x → x ∉ buildSubstPass1Clobs → (x < hpInit ∨ p1End ≤ x) → w1 x = wm x)
    (f2 : ∀ x, 32 ≤ x → x ∉ buildSubstInitFGClobs → (x < p1End ∨ fgEnd ≤ x) → w2 x = w1 x)
    (f3 : ∀ x, 32 ≤ x → x ∉ buildSubstDescClobs → (x < fgEnd ∨ descEnd ≤ x) → w3 x = w2 x)
    (f6 : ∀ x, 32 ≤ x → x ∉ sbP012Clobs → w6 x = w3 x)
    (f7 : ∀ x, 32 ≤ x → x ∉ allocAndExecFlatStepClobs → (x < descEnd ∨ hp7 ≤ x) → w7 x = w6 x)
    (f8 : ∀ x, 32 ≤ x → x ≠ dvCurFg → w8 x = w7 x)
    {x : ℕ} (hx : 32 ≤ x) (hnc : x ∉ buildSubstClobs) (hrg : x < hpInit ∨ hp7 ≤ x) :
    w8 x = wm x := by
  rw [f8 x hx (sb_ne_of_not_mem sb_curFg_mem_all hnc),
    f7 x hx (sb_not_mem_sub sb_exec_sub_all hnc)
      (sb_rg_sub (le_trans h01 (le_trans h12 h23)) le_rfl hrg),
    f6 x hx (sb_not_mem_sub sb_p012_sub_all hnc),
    f3 x hx (sb_not_mem_sub sb_desc_sub_all hnc)
      (sb_rg_sub (le_trans h01 h12) h37 hrg),
    f2 x hx (sb_not_mem_sub sb_fg_sub_all hnc)
      (sb_rg_sub h01 (le_trans h23 h37) hrg),
    f1 x hx (sb_not_mem_sub sb_p1_sub_all hnc)
      (sb_rg_sub le_rfl (le_trans h12 (le_trans h23 h37)) hrg)]

private lemma sb_hBuildSubst_eq (libEqE : HExpr) :
    hBuildSubst libEqE = .seq hBuildSubstPass1
      (.seq hBuildSubstInitFG
        (.seq (hBuildSubstDesc libEqE)
          (sbSeqPre
            [ hAssign dvP0 (eV dvCurOpsPtr),
              hAssign dvP1 (eV dvDescPtr),
              hAssign dvP2 (eLoad (eV dvPlanPtr)) ]
            (.seq (hAllocAndRunExecFlatStep libEqE) (hAssign dvCurFg (eV dvTmpFg)))))) := rfl

private lemma sb_per_ops_le {pk oD iD oldO nS K maxOldDeg : ℕ}
    (hpk : pk ≤ nS * K) (ho : oD ≤ maxOldDeg) (hi : iD ≤ maxOldDeg) :
    pk + (oD + iD + oldO) ≤ oldO + nS * K + 2 * maxOldDeg := by omega

private lemma sb_site_ops_le {d1 d2 s1 s2 k nI nE maxK : ℕ}
    (hd : d1 + d2 ≤ 2 * nI) (hs : s1 + s2 ≤ 2 * nE) (hk : k ≤ maxK) :
    d1 + d2 + s1 + s2 + k ≤ 2 * nI + 2 * nE + maxK := by omega

lemma evalMemStmt_hBuildSubst {N : WireNetworkSpec} {H' : ℝ}
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (S_rn : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S_rn)
    {Γ : Type} [Fintype Γ] [DecidableEq Γ] {numΓ : ℕ} (cΓ : Fin numΓ ≃ Γ)
    (a : (γ : Γ) → N.I → ℕ)
    {sh : FGShape} (S : CanonSlots sh)
    (P : FGState.DemandPlacement sh.dummy
      (familyLocal fun γ => (E.R (a γ)).toOuterWireRealization))
    (ι : (familyLocal fun γ => (E.R (a γ)).toOuterWireRealization).Idx)
    (supOut : ∀ p, List {e : Σ _ : Γ, N.E // P.site ⟨e.1, N.supSrc e.2⟩ = p})
    (supOut_nd : ∀ p, (supOut p).Nodup) (supOut_mem : ∀ p e, e ∈ supOut p)
    (supIn : ∀ p, List {e : Σ _ : Γ, N.E // P.site ⟨e.1, N.supDst e.2⟩ = p})
    (supIn_nd : ∀ p, (supIn p).Nodup) (supIn_mem : ∀ p e, e ∈ supIn p)
    (demU : ∀ p, List {i : Σ _ : Γ, N.I // P.site ⟨i.1, N.demSrc i.2⟩ = p})
    (demU_nd : ∀ p, (demU p).Nodup) (demU_mem : ∀ p i, i ∈ demU p)
    (demW : ∀ p, List {i : Σ _ : Γ, N.I // P.site ⟨i.1, N.demDst i.2⟩ = p})
    (demW_nd : ∀ p, (demW p).Nodup) (demW_mem : ∀ p i, i ∈ demW p)
    (sites : ∀ p, List {v : Σ _ : Γ, N.V // P.site v = p})
    (sites_nd : ∀ p, (sites p).Nodup) (sites_mem : ∀ p v, v ∈ sites p)
    {numV numA numND : ℕ} (cV : Fin numV ≃ sh.Pos) (cA : Fin numA ≃ sh.Arc)
    (cND : Fin numND ≃ P.NonDem)
    {bBitsS bBitsE maxOldDeg maxDeg maxArgs maxA maxWc libOff cp ce : ℕ}
    (lib : List TermCircuit) (libEq : ℕ)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLibS1 : ∀ i (hi : i < (compileLib (S1Inst.s1Lib E.P)).length),
      lib[libOff + i]? = some (compileLib (S1Inst.s1Lib E.P))[i])
    (libEqE : HExpr) (hdEq : libEqE.depth ≤ 31) (hvEq : libEqE.VarsIn 32 (2 ^ w))
    {oldFgPtr oldOpsPtr oldHpLo oldHpHi basePtr planPtr planEnd hpInit : ℕ}
    {F : sh.Factors} (C : CanonSymFactors S F lib)
    {wm om : ℕ → ℕ}
    (haLe : ∀ γ i, a γ i ≤ maxA)
    (hEO : S1EmitOK S_rn E libOff w maxA maxWc)
    (hS1 : S1MemOK S_rn E libOff basePtr wm)
    (hFG : FGMem wm oldFgPtr S cV cA oldHpLo oldHpHi)
    (hOpsArr : OpsArrMem wm oldOpsPtr numV cV C oldHpLo oldHpHi)
    (hSP : SubstPlanMem wm planPtr planEnd S_rn E cΓ a S P supOut supOut_nd supOut_mem
      supIn supIn_nd supIn_mem demU demU_nd demU_mem demW demW_nd demW_mem sites cV cA cND
      bBitsS bBitsE maxDeg maxArgs)
    (hBase300 : 300 ≤ basePtr)
    (hBaseInit : basePtr + (s1StaticWords S_rn E libOff basePtr).length ≤ hpInit)
    (h300_lo : 300 ≤ oldHpLo) (hLoHi : oldHpLo ≤ oldHpHi) (hOldHp1 : oldHpHi ≤ hpInit)
    (h300_ops : 300 ≤ oldOpsPtr) (hOpsEnd : oldOpsPtr + 4 * numV ≤ hpInit)
    (hPlDisj : planEnd ≤ hpInit)
    (hcp300 : 300 ≤ cp) (hcp_le : cp ≤ ce) (hce_w : ce + 1 < 2 ^ w) (hce_init : ce ≤ hpInit)
    (hbS_w : bBitsS ≤ w) (hbE_w : bBitsE ≤ w)
    (hMaxOldDeg : ∀ w', S.outDeg w' ≤ maxOldDeg ∧ S.inDeg w' ≤ maxOldDeg)
    (hMaxDeg : ∀ w',
      (S.subst P ι supOut supOut_nd supOut_mem supIn supIn_nd supIn_mem).outDeg w' ≤ maxDeg ∧
      (S.subst P ι supOut supOut_nd supOut_mem supIn supIn_nd supIn_mem).inDeg w' ≤ maxDeg)
    (hArgsC : ∀ v, ∀ op ∈ (C.p v).ops, op.argsLen ≤ maxArgs)
    (hArgsS1 : E.Csym ≤ maxArgs ∧ 2 ≤ maxArgs)
    (hMaxOld_half : maxOldDeg < 2 ^ (w - 1)) (hMaxDeg_half : maxDeg < 2 ^ (w - 1))
    (hArgs_half : maxArgs < 2 ^ (w - 1))
    (hNumV_half : numV < 2 ^ (w - 1)) (hNumA_half : numA < 2 ^ (w - 1))
    (hNA'_half : 3 * (numND + numΓ * Fintype.card N.E) < 2 ^ (w - 1))
    (hWires :
      let St := flatStep_subst S (fun γ => E.R (a γ))
        (fun γ v₀ ιγ => (E.R (a γ)).Kprog_trie ιγ v₀)
        P ι supOut supOut_nd supOut_mem supIn supIn_nd supIn_mem demU demU_nd demU_mem
        demW demW_nd demW_mem sites sites_nd sites_mem lib libEq libOff heqLib hLibOK hLibS1
      let Cnext := applyFlatStep St heqLib hLibOK C
      ∀ w', (Cnext.p w').numIn + (Cnext.p w').numHid < 2 ^ w)
    (hHpEnd : hpInit + buildSubstHeapSz S_rn E numV numND numΓ maxOldDeg maxDeg maxArgs
      (∑ k : Fin numV, (C.p (cV k)).ops.length) < 2 ^ w)
    (hTbl : wm dvTblPtr = basePtr) (hW : wm dvW = w) (hPl : wm dvPlanPtr = planPtr)
    (hCF : wm dvCurFg = oldFgPtr) (hCO : wm dvCurOpsPtr = oldOpsPtr)
    (hHp : wm dvHeap = hpInit) (hCP : wm dvChoicePtr = cp) (hCE : wm dvChoiceEnd = ce)
    (hLibEq : ∀ wm', (∀ x, 32 ≤ x → x ∉ buildSubstClobs → x < hpInit → wm' x = wm x) →
      libEqE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' libEqE = some libEq)
    (hwm : ∀ x, wm x < 2 ^ w)
    (hAllGood : ∀ γ : Fin numΓ, substIterGood S_rn E cΓ a wm cp ce bBitsS bBitsE γ)
    (hChoiceEq : ∀ γ : Fin numΓ,
      let (valS, valSep) := decodeSubstChoice wm cp bBitsS bBitsE (Fintype.card N.E) γ.val
      (ι (cΓ γ)).1 = (valS, fun e => valSep (eIdx N e)))
    {rem : ℕ}
    (hrem : buildSubstCost S_rn E numV numND numΓ maxOldDeg maxDeg maxArgs
      (∑ k : Fin numV, (C.p (cV k)).ops.length) bBitsS bBitsE w libEqE ≤ rem) :
    let nE := Fintype.card N.E
    let S' := S.subst P ι supOut supOut_nd supOut_mem supIn supIn_nd supIn_mem
    let St := flatStep_subst S (fun γ => E.R (a γ))
      (fun γ v₀ ιγ => (E.R (a γ)).Kprog_trie ιγ v₀)
      P ι supOut supOut_nd supOut_mem supIn supIn_nd supIn_mem demU demU_nd demU_mem
      demW demW_nd demW_mem sites sites_nd sites_mem lib libEq libOff heqLib hLibOK hLibS1
    let Cnext := applyFlatStep St heqLib hLibOK C
    let cA' := substArcEquiv (N := N) cND cΓ
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hBuildSubst libEqE) wm om rem = some (wm', om, rem') ∧
      rem - buildSubstCost S_rn E numV numND numΓ maxOldDeg maxDeg maxArgs
        (∑ k : Fin numV, (C.p (cV k)).ops.length) bBitsS bBitsE w libEqE ≤ rem' ∧
      FGMem wm' (wm' dvCurFg) S' cV cA' oldHpLo (wm' dvHeap) ∧
      300 ≤ wm' dvCurOpsPtr ∧
      wm' dvCurOpsPtr + 4 * numV ≤ wm' dvHeap ∧
      OpsArrMem wm' (wm' dvCurOpsPtr) numV (sh := sh.substShape P ι) cV Cnext
        oldHpLo (wm' dvHeap) ∧
      wm' dvChoicePtr = cp + numΓ * (bBitsS + nE * bBitsE) ∧
      hpInit ≤ wm' dvHeap ∧
      wm' dvHeap ≤ hpInit + buildSubstHeapSz S_rn E numV numND numΓ maxOldDeg maxDeg maxArgs
        (∑ k : Fin numV, (C.p (cV k)).ops.length) ∧
      (∀ w', ∀ op ∈ (Cnext.p w').ops, op.argsLen ≤ maxArgs) ∧
      (∀ x, 32 ≤ x → x ∉ buildSubstClobs → (x < hpInit ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro nE S' St Cnext cA'
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  let nI := Fintype.card N.I
  let nV := Fintype.card N.V
  let numA' := numND + numΓ * nE
  let sumOldOps := ∑ k : Fin numV, (C.p (cV k)).ops.length
  let s1Ops := s1MaxOps N E.P
  let sumNextBd := sumOldOps + numΓ * nV * (2 * nI + 2 * nE + s1Ops) + 2 * numV * maxOldDeg
  let pass1Sz := buildSubstPass1HeapSz S_rn E numΓ
  let fgSz := 4 * numV + 3 * numA' + (4 + 6 * numV + 5 * numA' + 4 * numV * maxDeg)
  let descSz := 7 * numV + numV * (3 + 6 * maxOldDeg) +
    numΓ * nV * ((2 * nI + 2 * nE) * 11 + s1Ops * (7 + 2 * maxArgs))
  have hLoInit : oldHpLo ≤ hpInit := le_trans hLoHi hOldHp1
  have h300_init : 300 ≤ hpInit := le_trans h300_lo hLoInit
  obtain ⟨hP1_w, hFG_w, hDesc_w, hExec_w⟩ := sb_heap_split hHpEnd
  obtain ⟨hnV_half, hnE_half⟩ := sb_eo_nV_nE_half hEO
  obtain ⟨hWd_p1, hProg_p1, hgnV_half⟩ := sb_pass1_bounds hw hP1_w
  have hCardΓ : Fintype.card Γ = numΓ :=
    (Fintype.card_congr cΓ.symm).trans (Fintype.card_fin numΓ)
  have hsumS : ∑ k : Fin numV, (sites (cV k)).length = numΓ * nV := by
    rw [subst_sum_sites_length cV P.site sites sites_nd sites_mem, hCardΓ]
  have hSt_wires : ∀ w', (St.pK w').numIn + (St.pK w').numHid < 2 ^ w := fun w' => by
    have hw' := hWires w'
    change S'.nBits w' + (St.τ w' + (St.pK w').numHid + _) < 2 ^ w at hw'
    exact (sb_wires_sub hw').1
  have hBits_w : ∀ k : Fin numV, S'.nBits (cV k) < 2 ^ w := fun k => by
    have hw' := hWires (cV k)
    change S'.nBits (cV k) + (St.τ (cV k) + (St.pK (cV k)).numHid + _) < 2 ^ w at hw'
    exact (sb_wires_sub hw').2
  have hArgsK : ∀ w', ∀ op ∈ (St.pK w').ops, op.argsLen ≤ maxArgs := fun w' =>
    sb_argsLen_flatMap _ _ _ _
      (fun _ _ => (eqBlockOp_argsLen _ _ _ _).symm ▸ hArgsS1.2)
      (fun i op0 hop0 => by
        rw [shiftSymOp_argsLen]
        let v := (sites w')[i.val]'i.isLt
        exact le_trans ((E.R (a v.1.1)).Kprog_args_le (ι v.1.1).1 (ι v.1.1).2 v.1.2 op0 hop0)
          hArgsS1.1)
  have hArgsNext : ∀ w', ∀ op ∈ (Cnext.p w').ops, op.argsLen ≤ maxArgs := fun w' =>
    applyFlatStep_argsLen_le St heqLib hLibOK C w' maxArgs hArgsS1.2 (hArgsK w')
      (fun _ op0 hop0 => hArgsC _ op0 hop0)
  -- Budget decomposition (using c4Bd until Stage 1 gives s1Ops bound)
  let c1 := buildSubstPass1Cost S_rn E numΓ bBitsS bBitsE w
  let c2 := buildSubstInitFGCost numV numND numΓ nE maxDeg w
  let c3 := buildSubstDescCost numV numΓ nI nE nV maxOldDeg s1Ops maxArgs w libEqE
  let c4Bd := allocAndExecFlatStepCost numV numV sumNextBd maxArgs w libEqE
  have hcost_bd : c1 + (c2 + (c3 + ((0 * w + 174) + (c4Bd + (0 * w + 48))))) ≤
      buildSubstCost S_rn E numV numND numΓ maxOldDeg maxDeg maxArgs sumOldOps bBitsS bBitsE w
        libEqE := sb_subst_cost_le le_rfl
  have hr0 := le_trans hcost_bd hrem
  -- Stage 1: hBuildSubstPass1
  obtain ⟨w1, r1, e1, hr1, h1_wa, h1_pa, h1_hp, h1_p1eq, h1_cp, h1_wd, h1_vs, h1_kp⟩ :=
    evalMemStmt_hBuildSubstPass1 (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw S_rn E cΓ a haLe hBase300 hBaseInit hSP.range_hdr.1 hSP.range_hdr.2 hSP.range_aArr
      hPlDisj hP1_w hSP.hdr_numG hSP.hdr_bS hSP.hdr_bE hSP.hdr_s1Sz hSP.aArr_eq hEO hS1
      hbS_w hbE_w hTbl hW hPl hHp hCP hCE hcp300 hce_w hcp_le hce_init hwm hAllGood
      (le_trans (Nat.le_add_right _ _) hr0)
  have hw1' := (evalMemStmt_props w R A u Dc hw1 rem _ wm om w1 om r1 e1 hwm).2
  have hr1' : SbRem rem c1 r1 := hr1
  have hr1_rem := sb_rem_step hr0 hr1'
  let pass1End := hpInit + pass1Sz
  have hInit_p1 : hpInit ≤ pass1End := Nat.le_add_right _ _
  have h300_p1 : 300 ≤ pass1End := le_trans h300_init hInit_p1
  have h1_hp' : w1 dvHeap = pass1End := h1_hp.trans h1_p1eq
  have h1_kp' : ∀ x, 32 ≤ x → x ∉ buildSubstPass1Clobs →
      (x < hpInit ∨ pass1End ≤ x) → w1 x = wm x :=
    fun x hx hnc hrg => h1_kp x hx hnc (h1_p1eq.symm ▸ hrg)
  have h1_mem : ∀ x, 300 ≤ x → x < hpInit → w1 x = wm x := fun x h1 h2 =>
    h1_kp' x (sb_32 h1) (sb_not_mem_300 sb_p1Clobs_lt300 h1) (Or.inl h2)
  have h1_reg : ∀ s, 32 ≤ s → s < 300 → s ∉ buildSubstPass1Clobs → w1 s = wm s :=
    fun s h1 h2 h3 => h1_kp' s h1 h3 (Or.inl (sb_lt_300 h2 h300_init))
  have h1_sp := substPlanMem_frame hSP fun x h1 h2 => h1_mem x h1 (lt_of_lt_of_le h2 hPlDisj)
  have h1_fg := fgMem_frame hFG fun x h1 h2 =>
    h1_mem x (le_trans h300_lo h1) (lt_of_lt_of_le h2 hOldHp1)
  have h1_s1 := s1MemOK_of_frame hS1 fun x h1 h2 =>
    h1_mem x (le_trans hBase300 h1) (lt_of_lt_of_le h2 hBaseInit)
  have h1_wdEq : ∀ (γ : Fin numΓ) (e : Fin nE),
      w1 (hpInit + γ.val * nE + e.val) =
        (ι (cΓ γ)).1.1 + (ι (cΓ γ)).1.2 ((eIdx N).symm e) := fun γ e => by
    have hch := hChoiceEq γ
    have hwd := h1_wd γ e
    cases hdec : decodeSubstChoice wm cp bBitsS bBitsE nE γ.val with
    | mk valS valSep =>
      dsimp only at hch hwd
      change (let (vs, vsp) := decodeSubstChoice wm cp bBitsS bBitsE nE γ.val
        (ι (cΓ γ)).1 = (vs, fun e => vsp (eIdx N e))) at hch
      rw [hdec] at hch hwd
      dsimp only at hch hwd
      rw [hch]
      dsimp only
      rw [(eIdx N).apply_symm_apply]
      exact hwd
  -- Stage 2: hBuildSubstInitFG
  obtain ⟨w2, r2, e2, hr2, h2_tfg, h2_wd, h2_we, h2_hp_lo, h2_hp_hi, h2_fg, h2_nb, h2_nao, h2_kp⟩ :=
    evalMemStmt_hBuildSubstInitFG (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw S_rn E cΓ a S P ι supOut supOut_nd supOut_mem supIn supIn_nd supIn_mem
      demU demU_nd demU_mem demW demW_nd demW_mem sites cV cA cND
      h1_sp h1_fg h1_s1 hBase300 (le_trans hBaseInit hInit_p1)
      h300_lo hLoHi (le_trans hOldHp1 hInit_p1) (le_trans hPlDisj hInit_p1)
      h300_init hWd_p1 h1_wdEq
      ((h1_reg _ (by decide) (by decide) (sb_not_mem_of_all (by decide))).trans hTbl)
      ((h1_reg _ (by decide) (by decide) (sb_not_mem_of_all (by decide))).trans hPl)
      ((h1_reg _ (by decide) (by decide) (sb_not_mem_of_all (by decide))).trans hCF)
      h1_wa h1_hp' hMaxDeg hnE_half hNumV_half hNumA_half hNA'_half hMaxDeg_half hBits_w
      (sb_fg_hp_lt hFG_w) hw1' (le_trans (Nat.le_add_right _ _) hr1_rem)
  have hw2' := (evalMemStmt_props w R A u Dc hw1 r1 _ w1 om w2 om r2 e2 hw1').2
  have hr2' : SbRem r1 c2 r2 := hr2
  have hr2_rem := sb_rem_step hr1_rem hr2'
  let fgPtr := pass1End + 4 * numV + 3 * numA'
  let nBitsP := fgPtr + 4 + 5 * numV + 3 * numA'
  let naoP := nBitsP + numV
  let fgEnd := w2 dvHeap
  obtain ⟨hP1_fg, hNb_fg, h2_fgEnd_bd⟩ :=
    sb_fg_layout h2_hp_lo h2_hp_hi
      (sb_fg_deg_sum_le (fun k => S'.outDeg (cV k)) (fun k => S'.inDeg (cV k))
        fun k => hMaxDeg (cV k))
  have hInit_fg : hpInit ≤ fgEnd := le_trans hInit_p1 hP1_fg
  have h300_fg : 300 ≤ fgEnd := le_trans h300_init hInit_fg
  have h300_nb : 300 ≤ nBitsP :=
    sb_ge_add (sb_ge_add (sb_ge_add (sb_ge_add (sb_ge_add h300_p1))))
  have h300_nao : 300 ≤ naoP := sb_ge_add h300_nb
  have h2_mem1 : ∀ x, 300 ≤ x → x < pass1End → w2 x = w1 x := fun x h1 h2 =>
    h2_kp x (sb_32 h1) (sb_not_mem_300 sb_fgClobs_lt300 h1) (Or.inl h2)
  have h2_mem0 : ∀ x, 300 ≤ x → x < hpInit → w2 x = wm x := fun x h1 h2 =>
    (h2_mem1 x h1 (lt_of_lt_of_le h2 hInit_p1)).trans (h1_mem x h1 h2)
  have h2_reg1 : ∀ s, 32 ≤ s → s < 300 → s ∉ buildSubstInitFGClobs → w2 s = w1 s :=
    fun s h1 h2 h3 => h2_kp s h1 h3 (Or.inl (sb_lt_300 h2 h300_p1))
  have h2_keep0 : ∀ x, 32 ≤ x → x ∉ buildSubstClobs → x < hpInit → w2 x = wm x :=
    fun x hx hnc hlt =>
      (h2_kp x hx (sb_not_mem_sub sb_fg_sub_all hnc)
        (Or.inl (lt_of_lt_of_le hlt hInit_p1))).trans
        (h1_kp' x hx (sb_not_mem_sub sb_p1_sub_all hnc) (Or.inl hlt))
  have h2_sp := substPlanMem_frame hSP fun x h1 h2 => h2_mem0 x h1 (lt_of_lt_of_le h2 hPlDisj)
  have h2_s1 := s1MemOK_of_frame hS1 fun x h1 h2 =>
    h2_mem0 x (le_trans hBase300 h1) (lt_of_lt_of_le h2 hBaseInit)
  have h2_oldFg := fgMem_frame hFG fun x h1 h2 =>
    h2_mem0 x (le_trans h300_lo h1) (lt_of_lt_of_le h2 hOldHp1)
  have h2_progArr : ∀ (γ : Fin numΓ) (v₀ : Fin nV),
      let K := (E.R (a (cΓ γ))).Kprog (ι (cΓ γ)).1 ((Fintype.equivFin N.V).symm v₀)
      let ops := K.ops.map (shiftSymOp 0 libOff)
      let pRow := (hpInit + numΓ * nE) + 4 * (γ.val * nV + v₀.val)
      w2 pRow = K.numIn + K.numHid ∧
      oldHpLo ≤ w2 (pRow + 2) ∧ w2 (pRow + 2) + 7 * ops.length ≤ fgEnd ∧
      w2 (pRow + 3) = ops.length ∧ ops.length ≤ s1Ops ∧
      SymOpsMem w2 (w2 (pRow + 2)) oldHpLo fgEnd ops := fun γ v₀ => by
    have hch := hChoiceEq γ
    have hvs := h1_vs γ v₀
    dsimp only at hch hvs
    cases hdec : decodeSubstChoice wm cp bBitsS bBitsE nE γ.val with
    | mk valS valSep =>
      change (let (vs, vsp) := decodeSubstChoice wm cp bBitsS bBitsE nE γ.val
        (ι (cΓ γ)).1 = (vs, fun e => vsp (eIdx N e))) at hch
      rw [hdec] at hch hvs
      dsimp only at hch hvs
      rw [← hch] at hvs
      obtain ⟨r0', _, r2', r3', r4', hpE, _, hpe, hsym⟩ := hvs
      exact sb_pass1_prog_row γ v₀ h300_lo hLoInit (Nat.le_add_right _ _) h1_p1eq hP1_fg
        h2_mem1 (sb_if_add_ge _ _ _) r0' r2' r3' r4' hpe hsym
        (sb_pass1_ops_eq libOff _ (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl))
  -- Stage 3: hBuildSubstDesc
  obtain ⟨w3, r3, e3, hr3, h3_dp, h3_hp_lo, h3_hp_hi, h3_desc, h3_kp⟩ :=
    evalMemStmt_hBuildSubstDesc (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw S_rn E cΓ a S P ι supOut supOut_nd supOut_mem supIn supIn_nd supIn_mem
      demU demU_nd demU_mem demW demW_nd demW_mem sites sites_nd sites_mem cV cA cND
      lib libEq heqLib hLibOK hLibS1 libEqE hdEq hvEq hArgsS1 hArgs_half
      h2_sp h2_oldFg h2_s1 hBase300 (le_trans hBaseInit hInit_fg)
      h300_lo hLoHi (le_trans hOldHp1 hInit_fg) (le_trans hPlDisj hInit_fg)
      h300_init (le_trans hWd_p1 hP1_fg)
      (fun γ e => (h2_mem1 _ (sb_ge_add (sb_ge_add h300_init))
        (sb_wd_lt γ.isLt e.isLt hWd_p1)).trans (h1_wdEq γ e))
      (sb_ge_add h300_init) (le_trans hProg_p1 hP1_fg) h2_progArr
      h300_nb hNb_fg h2_nb h300_nao h2_hp_lo h2_nao
      hMaxOldDeg hMaxOld_half hNumV_half hNumA_half hNA'_half hgnV_half hnV_half hnE_half
      hSt_wires (sb_desc_hp_lt h2_fgEnd_bd hDesc_w)
      ((h2_reg1 _ (by decide) (by decide) (sb_not_mem_of_all (by decide))).trans
        ((h1_reg _ (by decide) (by decide) (sb_not_mem_of_all (by decide))).trans hTbl))
      ((h2_reg1 _ (by decide) (by decide) (sb_not_mem_of_all (by decide))).trans
        ((h1_reg _ (by decide) (by decide) (sb_not_mem_of_all (by decide))).trans hPl))
      ((h2_reg1 _ (by decide) (by decide) (sb_not_mem_of_all (by decide))).trans
        ((h1_reg _ (by decide) (by decide) (sb_not_mem_of_all (by decide))).trans hCF))
      h2_wd h2_we
      ((h2_reg1 _ (by decide) (by decide) (sb_not_mem_of_all (by decide))).trans h1_wa)
      ((h2_reg1 _ (by decide) (by decide) (sb_not_mem_of_all (by decide))).trans h1_pa)
      rfl
      (fun wm' hfr => hLibEq wm' fun x hx hnc hlt =>
        (hfr x hx (sb_not_mem_sub sb_desc_sub_all hnc) (lt_of_lt_of_le hlt hInit_fg)).trans
          (h2_keep0 x hx hnc hlt))
      hw2' (le_trans (Nat.le_add_right _ _) hr2_rem)
  have hw3' := (evalMemStmt_props w R A u Dc hw1 r2 _ w2 om w3 om r3 e3 hw2').2
  have hr3' : SbRem r2 c3 r3 := hr3
  have hr3_rem := sb_rem_step hr2_rem hr3'
  let descEnd := w3 dvHeap
  have hFg_desc : fgEnd ≤ descEnd := le_trans (Nat.le_add_right _ _) h3_hp_lo
  have hInit_desc : hpInit ≤ descEnd := le_trans hInit_fg hFg_desc
  have h300_desc : 300 ≤ descEnd := le_trans h300_fg hFg_desc
  have h3_descEnd_bd : descEnd ≤ hpInit + pass1Sz + fgSz + descSz :=
    sb_desc_end_le h2_fgEnd_bd h3_hp_hi
  have h3_reg2 : ∀ s, 32 ≤ s → s < 300 → s ∉ buildSubstDescClobs → w3 s = w2 s :=
    fun s h1 h2 h3 => h3_kp s h1 h3 (Or.inl (sb_lt_300 h2 h300_fg))
  have h3_mem2 : ∀ x, 300 ≤ x → x < fgEnd → w3 x = w2 x := fun x h1 h2 =>
    h3_kp x (sb_32 h1) (sb_not_mem_300 sb_descClobs_lt300 h1) (Or.inl h2)
  have h3_keep0 : ∀ x, 32 ≤ x → x ∉ buildSubstClobs → x < hpInit → w3 x = wm x :=
    fun x hx hnc hlt =>
      (h3_kp x hx (sb_not_mem_sub sb_desc_sub_all hnc)
        (Or.inl (lt_of_lt_of_le hlt hInit_fg))).trans (h2_keep0 x hx hnc hlt)
  -- Assign dvP0, dvP1, dvP2
  have h3_co : w3 dvCurOpsPtr = oldOpsPtr :=
    (h3_reg2 _ (by decide) (by decide) (sb_not_mem_of_all (by decide))).trans
      ((h2_reg1 _ (by decide) (by decide) (sb_not_mem_of_all (by decide))).trans
        ((h1_reg _ (by decide) (by decide) (sb_not_mem_of_all (by decide))).trans hCO))
  have h3_pl : w3 dvPlanPtr = planPtr :=
    (h3_reg2 _ (by decide) (by decide) (sb_not_mem_of_all (by decide))).trans
      ((h2_reg1 _ (by decide) (by decide) (sb_not_mem_of_all (by decide))).trans
        ((h1_reg _ (by decide) (by decide) (sb_not_mem_of_all (by decide))).trans hPl))
  have hrh := hSP.range_hdr
  have hpl_lt : planPtr < hpInit := by
    simpa using sb_add_lt_of_le (le_trans hrh.2 hPlDisj) (by decide : 0 < 12)
  have h3_nv : w3 planPtr = numV :=
    (h3_mem2 _ hrh.1 (lt_of_lt_of_le hpl_lt hInit_fg)).trans
      ((h2_mem0 _ hrh.1 hpl_lt).trans hSP.hdr_numV)
  obtain ⟨w6, r6, eP012, hr6, hw6', h6_p0, h6_p1, h6_p2, f6⟩ :=
    sb_pass2_p012 (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw hw3' hrh.1
      h3_co h3_dp h3_pl h3_nv (le_trans (Nat.le_add_right _ _) hr3_rem)
  have hr6_rem := sb_rem_step hr3_rem hr6
  have h6_mem3 : ∀ x, 300 ≤ x → w6 x = w3 x := fun x h1 =>
    f6 x (sb_32 h1) (sb_not_mem_300 sb_p012_lt300 h1)
  have h6_mem0 : ∀ x, 300 ≤ x → x < hpInit → w6 x = wm x := fun x h1 h2 =>
    (h6_mem3 x h1).trans ((h3_mem2 x h1 (lt_of_lt_of_le h2 hInit_fg)).trans (h2_mem0 x h1 h2))
  have h6_keep0 : ∀ x, 32 ≤ x → x ∉ buildSubstClobs → x < hpInit → w6 x = wm x :=
    fun x hx hnc hlt => (f6 x hx (sb_not_mem_sub sb_p012_sub_all hnc)).trans
      (h3_keep0 x hx hnc hlt)
  have h6_ops : OpsArrMem w6 oldOpsPtr numV cV C oldHpLo descEnd :=
    opsArrMem_mono cV le_rfl (le_trans hOldHp1 hInit_desc)
      (opsArrMem_frame cV hOpsArr
        (fun x h1 h2 => h6_mem0 x (le_trans h300_ops h1) (lt_of_lt_of_le h2 hOpsEnd))
        (fun x h1 h2 => h6_mem0 x (le_trans h300_lo h1) (lt_of_lt_of_le h2 hOldHp1)))
  have h6_desc : StepDescMem w6 fgEnd numV St cV cV oldHpLo descEnd :=
    stepDescMem_frame (sh' := sh.substShape P ι) cV cV h3_desc
      (fun x h1 _ => h6_mem3 x (le_trans h300_fg h1))
      (fun x h1 _ => h6_mem3 x (le_trans h300_lo h1))
  -- Sum bounds for hAllocAndRunExecFlatStep
  have hSumCh_eq : ∑ wIdx : Fin numV, (St.children (cV wIdx)).length = numV := by
    have h1 : ∀ wIdx : Fin numV, (St.children (cV wIdx)).length = 1 := fun _ => rfl
    simp only [h1, Finset.sum_const, Finset.card_fin, smul_eq_mul, Nat.mul_one]
  have hSumNextOps_bd : ∑ wIdx : Fin numV, (Cnext.p (cV wIdx)).ops.length ≤ sumNextBd :=
    sb_next_ops_sum_le (fun k => (C.p (cV k)).ops.length)
      (fun k => (Cnext.p (cV k)).ops.length) (fun k => (sites (cV k)).length) hsumS fun k => by
        let p := cV k
        have hflat := applyFlatStep_ops_length St heqLib hLibOK C p
        have hch_sum := sb_sum_fin_one (rfl : (St.children p).length = 1)
          (fun i => (St.copies p i).length + (C.p ((St.children p)[i]'i.isLt).1).ops.length)
        have hcp : (St.copies p ⟨0, Nat.zero_lt_one⟩).length = S.outDeg p + S.inDeg p :=
          sb_copies_len _ _
        have hpk : (St.pK p).ops.length ≤ (sites p).length * (2 * nI + 2 * nE + s1Ops) := by
          refine (sb_flatMap_len _).le.trans (sb_sum_fin_le_const _ fun i => ?_)
          let v := (sites p)[i.val]'i.isLt
          have hk0 := (h2_progArr (cΓ.symm v.1.1) (Fintype.equivFin N.V v.1.2)).2.2.2.2.1
          dsimp only at hk0
          rw [List.length_map, cΓ.apply_symm_apply, (Fintype.equivFin N.V).symm_apply_apply] at hk0
          simp only [List.length_append, List.length_map, segSliceMap_length]
          exact sb_site_ops_le (sb_inc_dem_le N v.1.2) (sb_inc_sup_le N v.1.2) hk0
        rw [hflat, hch_sum, hcp]
        exact sb_per_ops_le hpk (hMaxOldDeg p).1 (hMaxOldDeg p).2
  have hExecHp_bd : ∑ wIdx : Fin numV, (7 * (Cnext.p (cV wIdx)).ops.length +
      2 * ((Cnext.p (cV wIdx)).ops.map (·.argsLen)).sum) ≤ sumNextBd * (7 + 2 * maxArgs) :=
    sb_exec_heap_sum_le (fun k => (Cnext.p (cV k)).ops)
      (fun k => hArgsNext (cV k)) hSumNextOps_bd
  have h6_hp_end := sb_exec_hp_lt h3_descEnd_bd hExecHp_bd hExec_w
  have hc4_le : allocAndExecFlatStepCost numV
      (∑ wIdx : Fin numV, (St.children (cV wIdx)).length)
      (∑ wIdx : Fin numV, (Cnext.p (cV wIdx)).ops.length) maxArgs w libEqE ≤ c4Bd :=
    sb_allocExecCost_mono hSumCh_eq hSumNextOps_bd
  -- Stage 4: hAllocAndRunExecFlatStep
  obtain ⟨w7, r7, e7, hr7, h7_cop, h7_hplo, h7_hphi, h7_opsArr, h7_kp⟩ :=
    evalMemStmt_hAllocAndRunExecFlatStep (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw libEqE libEq heqLib hLibOK C St cV cV oldOpsPtr fgEnd oldHpLo descEnd descEnd maxArgs
      hdEq hvEq hArgsC hArgsK hArgs_half
      h300_lo (le_trans hLoInit hInit_desc) le_rfl
      h300_ops (le_trans hOpsEnd hInit_desc)
      h300_fg h3_hp_lo h300_desc h6_ops h6_desc hNumV_half hWires h6_hp_end hw6'
      h6_p0 h6_p1 h6_p2 (f6 _ (by decide) (by decide))
      (fun wm' hfr => hLibEq wm' fun x hx hnc hlt =>
        (hfr x hx (sb_not_mem_sub sb_exec_sub_all hnc)
          (Or.inl (lt_of_lt_of_le hlt hInit_desc))
          (Or.inl (lt_of_lt_of_le hlt (sb_ge_add hInit_desc)))).trans
          (h6_keep0 x hx hnc hlt))
      (le_trans hc4_le (le_trans (Nat.le_add_right _ _) hr6_rem))
  have hw7' := (evalMemStmt_props w R A u Dc hw1 r6 _ w6 om w7 om r7 e7 hw6').2
  have hr7' : SbRem r6 c4Bd r7 := sb_rem_mono hr7 hc4_le
  have hr7_rem := sb_rem_step hr6_rem hr7'
  have hDesc_7 : descEnd ≤ w7 dvHeap := le_trans (Nat.le_add_right _ _) h7_hplo
  -- Final: dvCurFg := dvTmpFg
  have h7_tfg : w7 dvTmpFg = fgPtr :=
    (h7_kp _ (by decide) (sb_not_mem_of_all (by decide))
      (Or.inl (sb_lt_300 (by decide) h300_desc))).trans
      ((f6 _ (by decide) (by decide)).trans
        ((h3_reg2 _ (by decide) (by decide) (sb_not_mem_of_all (by decide))).trans h2_tfg))
  obtain ⟨w8, r8, e8, hr8, _, hv8, f8⟩ :=
    sb_assign (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvCurFg (eV dvTmpFg)
      0 48 r7 (by decide) (by decide) (by decide) hw7' (sb_ev_v h7_tfg) hr7_rem
  have hev_all : evalMemStmt w R A u Dc (hBuildSubst libEqE) wm om rem = some (w8, om, r8) := by
    rw [sb_hBuildSubst_eq]
    exact hMemStmt_seq_eq hw1 hwm e1 (hMemStmt_seq_eq hw1 hw1' e2
      (hMemStmt_seq_eq hw1 hw2' e3 (eP012 _ _ _ (hMemStmt_seq_eq hw1 hw6' e7 e8))))
  have hrem_all : SbRem rem (buildSubstCost S_rn E numV numND numΓ maxOldDeg maxDeg maxArgs
      sumOldOps bBitsS bBitsE w libEqE) r8 :=
    sb_rem_mono (sb_rem_trans hr1' (sb_rem_trans hr2' (sb_rem_trans hr3'
      (sb_rem_trans hr6 (sb_rem_trans hr7' hr8))))) hcost_bd
  have h8_hp : w8 dvHeap = w7 dvHeap := f8 _ (by decide) (by decide)
  have h8_cop : w8 dvCurOpsPtr = descEnd := (f8 _ (by decide) (by decide)).trans h7_cop
  have h8_mem7 : ∀ x, 300 ≤ x → w8 x = w7 x := fun x h1 =>
    f8 x (sb_32 h1) (sb_300_ne h1 (by decide))
  have h8_fg : FGMem w8 (w8 dvCurFg) S' cV cA' oldHpLo (w8 dvHeap) := by
    rw [hv8, h8_hp]
    refine fgMem_mono le_rfl (le_trans hFg_desc hDesc_7) (fgMem_frame h2_fg fun x h1 h2 => ?_)
    have hx3 : 300 ≤ x := le_trans h300_lo h1
    exact (h8_mem7 x hx3).trans
      ((h7_kp x (sb_32 hx3) (sb_not_mem_300 sb_execClobs_lt300 hx3)
        (Or.inl (lt_of_lt_of_le h2 hFg_desc))).trans
        ((h6_mem3 x hx3).trans (h3_mem2 x hx3 h2)))
  have h8_opsArr : OpsArrMem w8 (w8 dvCurOpsPtr) numV (sh := sh.substShape P ι) cV Cnext
      oldHpLo (w8 dvHeap) := by
    rw [h8_cop, h8_hp]
    rw [h7_cop] at h7_opsArr
    exact opsArrMem_mono (sh := sh.substShape P ι) cV
      (sb_ge_add (le_trans hLoInit hInit_desc)) le_rfl
      (opsArrMem_frame (sh := sh.substShape P ι) cV h7_opsArr
        (fun x h1 _ => h8_mem7 x (le_trans h300_desc h1))
        (fun x h1 _ => h8_mem7 x (le_trans (sb_ge_add h300_desc) h1)))
  have h8_cp : w8 dvChoicePtr = cp + numΓ * (bBitsS + nE * bBitsE) :=
    (f8 _ (by decide) (by decide)).trans
      ((h7_kp _ (by decide) (sb_not_mem_of_all (by decide))
        (Or.inl (sb_lt_300 (by decide) h300_desc))).trans
        ((f6 _ (by decide) (by decide)).trans
          ((h3_reg2 _ (by decide) (by decide) (sb_not_mem_of_all (by decide))).trans
            ((h2_reg1 _ (by decide) (by decide) (sb_not_mem_of_all (by decide))).trans h1_cp))))
  have h8_hp_bd : w8 dvHeap ≤ hpInit + buildSubstHeapSz S_rn E numV numND numΓ maxOldDeg maxDeg
      maxArgs sumOldOps :=
    h8_hp.symm ▸ sb_exec_end_le h3_descEnd_bd h7_hphi hExecHp_bd
  exact ⟨w8, r8, hev_all, sb_rem_out hrem_all, h8_fg,
    h8_cop.symm ▸ h300_desc,
    by rw [h8_cop, h8_hp]; exact h7_hplo,
    h8_opsArr, h8_cp,
    h8_hp.symm ▸ le_trans hInit_desc hDesc_7,
    h8_hp_bd, hArgsNext,
    fun x hx hnc hrg => sb_subst_frame_all hInit_p1 hP1_fg hFg_desc hDesc_7
      h1_kp' h2_kp h3_kp f6 h7_kp f8 hx hnc (h8_hp ▸ hrg)⟩

private lemma sb_pc_seq_lt {w pc B : ℕ} {s1 s2 : MemStmt}
    (h : pc + 5 * (compileMemStmt w (.seq s1 s2)).instrCount < B) :
    pc + 5 * (compileMemStmt w s1).instrCount < B := by
  dsimp only [compileMemStmt, RStmt.instrCount] at h; omega

private lemma sb_evalRStmt_seq_none {w R A u r rem : ℕ} {Dc : ℕ → ℕ} {m : SeqMachine}
    {s1 s2 : MemStmt}
    (h : evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w s1) m r rem = none) :
    evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w (.seq s1 s2)) m r rem = none := by
  dsimp only [compileMemStmt]; rw [evalRStmt_seq, h]

lemma evalRStmt_hBuildSubst_reject {N : WireNetworkSpec} {H' : ℝ}
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (S_rn : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S_rn)
    {Γ : Type} [Fintype Γ] [DecidableEq Γ] {numΓ : ℕ} (cΓ : Fin numΓ ≃ Γ)
    (a : (γ : Γ) → N.I → ℕ)
    {sh : FGShape} (S : CanonSlots sh)
    (P : FGState.DemandPlacement sh.dummy
      (familyLocal fun γ => (E.R (a γ)).toOuterWireRealization))
    (supOut : ∀ p, List {e : Σ _ : Γ, N.E // P.site ⟨e.1, N.supSrc e.2⟩ = p})
    (supOut_nd : ∀ p, (supOut p).Nodup) (supOut_mem : ∀ p e, e ∈ supOut p)
    (supIn : ∀ p, List {e : Σ _ : Γ, N.E // P.site ⟨e.1, N.supDst e.2⟩ = p})
    (supIn_nd : ∀ p, (supIn p).Nodup) (supIn_mem : ∀ p e, e ∈ supIn p)
    (demU : ∀ p, List {i : Σ _ : Γ, N.I // P.site ⟨i.1, N.demSrc i.2⟩ = p})
    (demU_nd : ∀ p, (demU p).Nodup) (demU_mem : ∀ p i, i ∈ demU p)
    (demW : ∀ p, List {i : Σ _ : Γ, N.I // P.site ⟨i.1, N.demDst i.2⟩ = p})
    (demW_nd : ∀ p, (demW p).Nodup) (demW_mem : ∀ p i, i ∈ demW p)
    (sites : ∀ p, List {v : Σ _ : Γ, N.V // P.site v = p})
    {numV numA numND : ℕ} (cV : Fin numV ≃ sh.Pos) (cA : Fin numA ≃ sh.Arc)
    (cND : Fin numND ≃ P.NonDem)
    {bBitsS bBitsE maxOldDeg maxDeg maxArgs maxA maxWc libOff cp ce : ℕ}
    (libEqE : HExpr)
    {basePtr planPtr planEnd hpInit : ℕ}
    (haLe : ∀ γ i, a γ i ≤ maxA)
    (m : SeqMachine) (r rem : ℕ)
    (hSP : SubstPlanMem m.workMem planPtr planEnd S_rn E cΓ a S P supOut supOut_nd supOut_mem
      supIn supIn_nd supIn_mem demU demU_nd demU_mem demW demW_nd demW_mem sites cV cA cND
      bBitsS bBitsE maxDeg maxArgs)
    (hBase300 : 300 ≤ basePtr)
    (hBaseInit : basePtr + (s1StaticWords S_rn E libOff basePtr).length ≤ hpInit)
    (hPlDisj : planEnd ≤ hpInit)
    (hHpEnd : hpInit + buildSubstPass1HeapSz S_rn E numΓ < 2 ^ w)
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
    (sumOldOps : ℕ)
    (hrem : buildSubstCost S_rn E numV numND numΓ maxOldDeg maxDeg maxArgs sumOldOps bBitsS bBitsE w
      libEqE ≤ rem)
    (hpc : m.pc + 5 * (compileMemStmt w (hBuildSubst libEqE)).instrCount < 2 ^ w) :
    evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w (hBuildSubst libEqE)) m r rem =
      none :=
  sb_evalRStmt_seq_none
    (evalRStmt_hBuildSubstPass1_reject hw S_rn E cΓ a haLe m r rem hBase300 hBaseInit
      hSP.range_hdr.1 hSP.range_hdr.2 hSP.range_aArr hPlDisj hHpEnd
      hSP.hdr_numG hSP.hdr_bS hSP.hdr_bE hSP.hdr_s1Sz hSP.aArr_eq hEO hS1 hbS_w hbE_w
      hwm hp hh hz hTbl hW hPl hHp hCP hCE hcp300 hce_w hcp_le hce_init hBad
      (le_trans (sb_subst_p1_cost_le _ _ _ _) hrem)
      (sb_pc_seq_lt hpc))

end MemStmtDiag

end Superlinear.CompressionBridge
