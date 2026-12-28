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
# Compression-to-Diag `hBuildSubstInitFG` and `hBuildSubstDesc` Sub-lemmas (`§4B.3b.3a`, Part 2)
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

section MemStmtDiag

/-! ##### Private micro-lemmas for expression evaluation, costs, framing, and loops -/

private def spVarsInB : HExpr → Bool
  | .const _ => true
  | .var s => decide (32 ≤ s ∧ s < 300)
  | .bin _ e1 e2 => spVarsInB e1 && spVarsInB e2
  | .load e => spVarsInB e
  | .descr e => spVarsInB e

private lemma sp_vi {w : ℕ} (h300 : 300 ≤ 2 ^ w) :
    ∀ {e : HExpr}, spVarsInB e = true → e.VarsIn 32 (2 ^ w)
  | .const _, _ => trivial
  | .var _, h => by
    simp only [spVarsInB, decide_eq_true_eq] at h
    exact ⟨h.1, lt_of_lt_of_le h.2 h300⟩
  | .bin _ _ _, h => by
    simp only [spVarsInB, Bool.and_eq_true] at h
    exact ⟨sp_vi h300 h.1, sp_vi h300 h.2⟩
  | .load e, h => sp_vi (e := e) h300 h
  | .descr e, h => sp_vi (e := e) h300 h

private def spCostP : HExpr → ℕ × ℕ
  | .const _ => (0, 18)
  | .var _ => (0, 24)
  | .bin op e1 e2 =>
    let p1 := spCostP e1
    let p2 := spCostP e2
    let po := match op with
      | .mul => (66, 72)
      | .div | .mod => (96, 78)
      | _ => (0, 42)
    (p1.1 + p2.1 + po.1, p1.2 + p2.2 + po.2)
  | .load e => ((spCostP e).1, (spCostP e).2 + 30)
  | .descr e => ((spCostP e).1, (spCostP e).2 + 30)

private lemma sp_cost_eq (w : ℕ) :
    ∀ e : HExpr, hExprCost w e = (spCostP e).1 * w + (spCostP e).2
  | .const _ => by simp [hExprCost, spCostP]
  | .var _ => by simp [hExprCost, spCostP]
  | .bin op e1 e2 => by
    have h1 := sp_cost_eq w e1
    have h2 := sp_cost_eq w e2
    cases op <;> simp only [hExprCost, spCostP, h1, h2] <;> ring
  | .load e => by simp only [hExprCost, spCostP, sp_cost_eq w e, Nat.add_assoc]
  | .descr e => by simp only [hExprCost, spCostP, sp_cost_eq w e, Nat.add_assoc]

private lemma sp_lin_le (w : ℕ) {a1 b1 a2 b2 : ℕ} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    a1 * w + b1 ≤ a2 * w + b2 :=
  Nat.add_le_add (Nat.mul_le_mul_right w ha) hb

private lemma sp_512 {w : ℕ} (hw : 9 ≤ w) : 512 ≤ 2 ^ w :=
  le_trans (by decide : 512 ≤ 2 ^ 9) (Nat.pow_le_pow_right (by decide) hw)

private lemma sp_pow_half {w : ℕ} (hw : 9 ≤ w) : 2 ^ w = 2 * 2 ^ (w - 1) := by
  calc 2 ^ w = 2 ^ ((w - 1) + 1) := by congr 1; omega
    _ = 2 * 2 ^ (w - 1) := pow_succ' 2 (w - 1)

private lemma sp_not_mem_300 {l : List ℕ} (hl : ∀ y ∈ l, y < 300) {x : ℕ} (hx : 300 ≤ x) :
    x ∉ l := fun h => absurd (hl x h) (by omega)

private lemma sp_not_mem_sub {l1 l2 : List ℕ} (hsub : ∀ y ∈ l1, y ∈ l2) {x : ℕ}
    (hx : x ∉ l2) : x ∉ l1 := fun h => hx (hsub x h)

private lemma sp_ne_of_not_mem {l : List ℕ} {d x : ℕ} (hd : d ∈ l) (hx : x ∉ l) : x ≠ d :=
  fun h => hx (h ▸ hd)

private lemma sp_ne_300 {s x : ℕ} (hs : s < 300) (hx : 300 ≤ x) : s ≠ x := by omega

private lemma sp_300_ne {x s : ℕ} (hx : 300 ≤ x) (hs : s < 300) : x ≠ s := by omega

private lemma sp_lt_300 {s x : ℕ} (hs : s < 300) (hx : 300 ≤ x) : s < x := by omega

private lemma sp_32 {x : ℕ} (hx : 300 ≤ x) : 32 ≤ x := by omega

private def SpRem (r0 c r1 : ℕ) : Prop := r0 - c ≤ r1

private lemma sp_rem_step {r0 r1 a b : ℕ} (h0 : a + b ≤ r0) (h1 : SpRem r0 a r1) : b ≤ r1 := by
  dsimp only [SpRem] at h1; omega

private lemma sp_rem_sub {r0 r1 a b : ℕ} (h1 : r0 - a ≤ r1) (hab : a ≤ b) : r0 - b ≤ r1 := by
  omega

private lemma sp_rem_of {r0 r1 a : ℕ} (h : r0 - a ≤ r1) : SpRem r0 a r1 := h

private lemma sp_rem_out {r0 r1 a : ℕ} (h : SpRem r0 a r1) : r0 - a ≤ r1 := h

private lemma sp_rem_trans {r0 r1 r2 a b : ℕ} (h1 : SpRem r0 a r1) (h2 : SpRem r1 b r2) :
    SpRem r0 (a + b) r2 := by
  dsimp only [SpRem] at *; omega

private lemma sp_rem_mono {r0 r1 a b : ℕ} (h1 : SpRem r0 a r1) (hab : a ≤ b) : SpRem r0 b r1 :=
  sp_rem_sub h1 hab

private lemma sp_rem_lin {w r0 r1 r2 a1 b1 a2 b2 : ℕ}
    (h1 : SpRem r0 (a1 * w + b1) r1) (h2 : SpRem r1 (a2 * w + b2) r2) :
    SpRem r0 ((a1 + a2) * w + (b1 + b2)) r2 := by
  dsimp only [SpRem] at *; rw [Nat.add_mul]; omega

private lemma sp_rem_lin_le {w r0 r1 a1 b1 a2 b2 : ℕ}
    (h1 : SpRem r0 (a1 * w + b1) r1) (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    SpRem r0 (a2 * w + b2) r1 :=
  sp_rem_mono h1 (sp_lin_le w ha hb)

private lemma sp_need0 {w r0 a b A B : ℕ} (h0 : A * w + B ≤ r0) (ha : a ≤ A) (hb : b ≤ B) :
    a * w + b ≤ r0 :=
  le_trans (sp_lin_le w ha hb) h0

private lemma sp_need {w r0 rk a b c d A B : ℕ} (h0 : A * w + B ≤ r0)
    (hr : SpRem r0 (a * w + b) rk) (ha : a + c ≤ A) (hb : b + d ≤ B) :
    c * w + d ≤ rk := by
  have h1 : (a + c) * w + (b + d) ≤ r0 := le_trans (sp_lin_le w ha hb) h0
  dsimp only [SpRem] at hr; rw [Nat.add_mul] at h1; omega

private lemma sp_need0_ext {w r0 a b A B E : ℕ} (h0 : E + (A * w + B) ≤ r0)
    (ha : a ≤ A) (hb : b ≤ B) : a * w + b ≤ r0 :=
  le_trans (sp_lin_le w ha hb) (le_trans (Nat.le_add_left _ _) h0)

private lemma sp_need_ext {w r0 rk a b c d A B E : ℕ} (h0 : E + (A * w + B) ≤ r0)
    (hr : SpRem r0 (a * w + b) rk) (ha : a + c ≤ A) (hb : b + d ≤ B) :
    c * w + d ≤ rk :=
  sp_need (le_trans (Nat.le_add_left _ _) h0) hr ha hb

private lemma sp_need_E {w r0 rk a b A B E : ℕ} (h0 : E + (A * w + B) ≤ r0)
    (hr : SpRem r0 (a * w + b) rk) (ha : a ≤ A) (hb : b ≤ B) : E ≤ rk := by
  have h1 : a * w + b ≤ A * w + B := sp_lin_le w ha hb
  dsimp only [SpRem] at hr; omega

private lemma sp_rem_lin_E {w r0 r1 r2 a b A B E : ℕ}
    (h1 : SpRem r0 (a * w + b) r1) (h2 : r1 - E ≤ r2) (ha : a ≤ A) (hb : b ≤ B) :
    r0 - (E + (A * w + B)) ≤ r2 := by
  have hle : a * w + b ≤ A * w + B := sp_lin_le w ha hb
  dsimp only [SpRem] at h1; omega

private lemma sp_rg_sub {x a b c d : ℕ} (h1 : a ≤ c) (h2 : d ≤ b) (h : x < a ∨ b ≤ x) :
    x < c ∨ d ≤ x :=
  h.imp (fun hx => lt_of_lt_of_le hx h1) (fun hx => le_trans h2 hx)

private lemma sp_ge_add {a b c : ℕ} (h : a ≤ b) : a ≤ b + c :=
  le_trans h (Nat.le_add_right b c)

private lemma sp_add_lt_of_le {a b c d : ℕ} (h1 : a + c ≤ d) (h2 : b < c) : a + b < d := by omega

private lemma sp_add_le_of_le {a b c d : ℕ} (h1 : a + c ≤ d) (h2 : b ≤ c) : a + b ≤ d := by omega

private lemma sp_add_ne_add {d a b : ℕ} (h : a ≠ b) : d + a ≠ d + b := by omega

private lemma sp_ne_add_pos {d b : ℕ} (h : 0 < b) : d ≠ d + b := by omega

private lemma sp_2d_lt {a b m n : ℕ} (ha : a < m) (hb : b < n) : a * n + b < m * n :=
  calc a * n + b < a * n + n := Nat.add_lt_add_left hb _
    _ = (a + 1) * n := by ring
    _ ≤ m * n := Nat.mul_le_mul_right n ha

private lemma sp_div_lt {k m n : ℕ} (hk : k < m * n) : k / n < m :=
  Nat.div_lt_of_lt_mul (hk.trans_eq (Nat.mul_comm m n))

private lemma sp_idx_lt {p c i n d m : ℕ} (hi : i < n) (hd : d < c) (h : p + c * n ≤ m) :
    p + c * i + d < m := by
  have h1 : c * (i + 1) ≤ c * n := Nat.mul_le_mul_left c hi
  rw [Nat.mul_add, Nat.mul_one] at h1
  omega

private lemma sp_idx_lt0 {p c i n m : ℕ} (hi : i < n) (hc : 0 < c) (h : p + c * n ≤ m) :
    p + c * i < m := by simpa using sp_idx_lt hi hc h

private lemma sp_sum_finRange : ∀ {n : ℕ} (f : Fin n → ℕ),
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i
  | 0, _ => by simp
  | n + 1, f => by
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
    exact congrArg (f 0 + ·) (sp_sum_finRange (fun i => f i.succ))

private lemma sp_fin_prefix_sum_le {n : ℕ} (f : Fin n → ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n), (∑ j : Fin k, f ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) ≤ ∑ j : Fin n, f j
  | k, hk => by
    let g : Fin n → ℕ := fun j => if j.val < k then f j else 0
    have hle : ∑ j : Fin n, g j ≤ ∑ j : Fin n, f j :=
      Finset.sum_le_sum fun j _ => by dsimp only [g]; split_ifs <;> omega
    refine le_trans (le_of_eq ?_) hle
    have haux : ∀ (m : ℕ) (hm : k ≤ m) (h : Fin m → ℕ),
        (∑ j : Fin k, h ⟨j.val, lt_of_lt_of_le j.isLt hm⟩) =
          ∑ j : Fin m, if j.val < k then h j else 0 := by
      intro m
      induction m with
      | zero =>
        intro hm h
        have hk0 : k = 0 := by omega
        subst hk0; simp
      | succ m ih =>
        intro hm h
        rw [Fin.sum_univ_castSucc]
        by_cases hkm : k = m + 1
        · subst hkm
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last, Nat.lt_succ_self, ↓reduceIte]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [if_pos (Nat.lt_succ_of_lt j.isLt)]
          rfl
        · have hkm' : k ≤ m := by omega
          simp only [Fin.val_castSucc, Fin.val_last, if_neg (by omega : ¬ m < k), Nat.add_zero]
          exact ih hkm' (fun j => h j.castSucc)
    exact haux n hk f

private lemma sp_fin_sum_succ {n k : ℕ} (f : Fin n → ℕ) (hk : k < n) :
    (∑ j : Fin (k + 1), f ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) =
      (∑ j : Fin k, f ⟨j.val, lt_trans j.isLt hk⟩) + f ⟨k, hk⟩ := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]

private def SpEv (w R A : ℕ) (Dc wm : ℕ → ℕ) (e : HExpr) (v : ℕ) : Prop :=
  e.LoadsGe 32 w R A Dc wm ∧ evalHExpr w R A Dc wm e = some v

private lemma sp_ev_eq {w R A : ℕ} {Dc wm : ℕ → ℕ} {e : HExpr} {v1 : ℕ} (v2 : ℕ)
    (h : SpEv w R A Dc wm e v1) (heq : v1 = v2) : SpEv w R A Dc wm e v2 :=
  heq ▸ h

private lemma sp_ev_c {w R A : ℕ} {Dc wm : ℕ → ℕ} {c : ℕ} (hc : c < 2 ^ w) :
    SpEv w R A Dc wm (eC c) c :=
  ⟨trivial, evalHExpr_const hc⟩

private lemma sp_ev_c9 {w R A : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w) {c : ℕ} (hc : c < 512) :
    SpEv w R A Dc wm (eC c) c :=
  sp_ev_c (lt_of_lt_of_le hc (sp_512 hw))

private lemma sp_ev_v {w R A : ℕ} {Dc wm : ℕ → ℕ} {s v : ℕ} (hs : wm s = v) :
    SpEv w R A Dc wm (eV s) v :=
  ⟨trivial, by rw [← hs]; exact evalHExpr_var s⟩

private lemma sp_ev_add {w R A : ℕ} {Dc wm : ℕ → ℕ} {e1 e2 : HExpr} {a b : ℕ}
    (h1 : SpEv w R A Dc wm e1 a) (h2 : SpEv w R A Dc wm e2 b) (hlt : a + b < 2 ^ w) :
    SpEv w R A Dc wm (eAdd e1 e2) (a + b) :=
  ⟨⟨h1.1, h2.1⟩, evalHExpr_add h1.2 h2.2 hlt⟩

private lemma sp_ev_mul {w R A : ℕ} {Dc wm : ℕ → ℕ} {e1 e2 : HExpr} {a b : ℕ}
    (h1 : SpEv w R A Dc wm e1 a) (h2 : SpEv w R A Dc wm e2 b)
    (hab : a * b < 2 ^ w) (hb : b < 2 ^ (w - 1)) :
    SpEv w R A Dc wm (eMul e1 e2) (a * b) :=
  ⟨⟨h1.1, h2.1⟩, evalHExpr_mul h1.2 h2.2 hab hb⟩

private lemma sp_ev_load {w R A : ℕ} {Dc wm : ℕ → ℕ} {e : HExpr} {a v : ℕ}
    (h1 : SpEv w R A Dc wm e a) (h32 : 32 ≤ a) (hm : wm a = v) :
    SpEv w R A Dc wm (eLoad e) v :=
  ⟨⟨h1.1, a, h1.2, h32⟩, (evalHExpr_load h1.2).trans (congrArg some hm)⟩

private lemma sp_ev_add_c {w R A : ℕ} {Dc wm : ℕ → ℕ} {s a c : ℕ}
    (hs : wm s = a) (hlt : a + c < 2 ^ w) :
    SpEv w R A Dc wm (eAdd (eV s) (eC c)) (a + c) :=
  sp_ev_add (sp_ev_v hs) (sp_ev_c (by omega)) hlt

private lemma sp_ev_load_v {w R A : ℕ} {Dc wm : ℕ → ℕ} {s a v : ℕ}
    (hs : wm s = a) (h32 : 32 ≤ a) (hm : wm a = v) :
    SpEv w R A Dc wm (eLoad (eV s)) v :=
  sp_ev_load (sp_ev_v hs) h32 hm

private lemma sp_ev_load_c {w R A : ℕ} {Dc wm : ℕ → ℕ} {s a c v : ℕ}
    (hs : wm s = a) (h32 : 32 ≤ a) (hlt : a + c < 2 ^ w) (hm : wm (a + c) = v) :
    SpEv w R A Dc wm (eLoad (eAdd (eV s) (eC c))) v :=
  sp_ev_load (sp_ev_add_c hs hlt) (by omega) hm

private lemma sp_ev_cmul {w R A : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w) {c s i : ℕ}
    (hc : c < 512) (hs : wm s = i) (hi : i < 2 ^ (w - 1)) (hlt : c * i < 2 ^ w) :
    SpEv w R A Dc wm (eMul (eC c) (eV s)) (c * i) :=
  sp_ev_mul (sp_ev_c9 hw hc) (sp_ev_v hs) hlt hi

private lemma sp_ev_add_cmul {w R A : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w) {s1 c s2 a i : ℕ}
    (hc : c < 512) (h1 : wm s1 = a) (h2 : wm s2 = i)
    (hi : i < 2 ^ (w - 1)) (hlt : a + c * i < 2 ^ w) :
    SpEv w R A Dc wm (eAdd (eV s1) (eMul (eC c) (eV s2))) (a + c * i) :=
  sp_ev_add (sp_ev_v h1) (sp_ev_cmul hw hc h2 hi (by omega)) hlt

private lemma sp_assign {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (dst : ℕ) (e : HExpr) (cw cc rem : ℕ) {v : ℕ}
    (hd : e.depth ≤ 32) (hvi : spVarsInB e = true)
    (hc : (spCostP e).1 ≤ cw ∧ (spCostP e).2 + 24 ≤ cc)
    (hwm : ∀ x, wm x < 2 ^ w) (hev : SpEv w R A Dc wm e v)
    (hrem : cw * w + cc ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst e) wm om rem = some (wm', om, rem') ∧
      SpRem rem (cw * w + cc) rem' ∧ (∀ x, wm' x < 2 ^ w) ∧ wm' dst = v ∧
      (∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have h512 := sp_512 hw
  have hcle : hExprCost w e + 24 ≤ cw * w + cc := by
    rw [sp_cost_eq, Nat.add_assoc]; exact sp_lin_le w hc.1 hc.2
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc) (dst := dst) (e := e)
      (om := om) (rem := rem) (val := v) (by omega) hd (sp_vi (by omega) hvi)
      hwm hev.1 hev.2 (le_trans hcle hrem)
  exact ⟨wm', rem', he, sp_rem_sub hr hcle, hw', hv, hf⟩

private lemma sp_store {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (aE vE : HExpr) (cw cc rem : ℕ) {addr v : ℕ}
    (hd1 : aE.depth ≤ 32) (hd2 : 1 + vE.depth ≤ 32)
    (hv1 : spVarsInB aE = true) (hv2 : spVarsInB vE = true)
    (hc : (spCostP aE).1 + (spCostP vE).1 ≤ cw ∧ (spCostP aE).2 + (spCostP vE).2 + 30 ≤ cc)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : SpEv w R A Dc wm aE addr) (hv : SpEv w R A Dc wm vE v)
    (hrem : cw * w + cc ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hStore aE vE) wm om rem = some (wm', om, rem') ∧
      SpRem rem (cw * w + cc) rem' ∧ (∀ x, wm' x < 2 ^ w) ∧ wm' addr = v ∧
      (∀ x, 32 ≤ x → x ≠ addr → wm' x = wm x) := by
  have h512 := sp_512 hw
  have hcle : hExprCost w aE + hExprCost w vE + 30 ≤ cw * w + cc := by
    rw [sp_cost_eq, sp_cost_eq]
    have h1 : ((spCostP aE).1 + (spCostP vE).1) * w +
        ((spCostP aE).2 + (spCostP vE).2 + 30) ≤ cw * w + cc := sp_lin_le w hc.1 hc.2
    linarith
  obtain ⟨wm', rem', he, hr, hw', hv', hf⟩ :=
    hDoStore (R := R) (A := A) (u := u) (Dc := Dc) (addrE := aE) (valE := vE)
      (om := om) (rem := rem) (addr := addr) (val := v) (by omega) hd1 hd2
      (sp_vi (by omega) hv1) (sp_vi (by omega) hv2) hwm ha.1 hv.1 ha.2 hv.2 (le_trans hcle hrem)
  exact ⟨wm', rem', he, sp_rem_sub hr hcle, hw', hv', hf⟩

private lemma sp_triple {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (pE v0 v1 v2 : HExpr) (cw cc rem ptr : ℕ) {x0 x1 x2 : ℕ}
    (hpD : pE.depth ≤ 30) (h0D : v0.depth ≤ 31) (h1D : v1.depth ≤ 31) (h2D : v2.depth ≤ 31)
    (hpV : spVarsInB pE = true) (h0V : spVarsInB v0 = true)
    (h1V : spVarsInB v1 = true) (h2V : spVarsInB v2 = true)
    (hc : 3 * (spCostP pE).1 + (spCostP v0).1 + (spCostP v1).1 + (spCostP v2).1 ≤ cw ∧
      3 * (spCostP pE).2 + (spCostP v0).2 + (spCostP v1).2 + (spCostP v2).2 + 210 ≤ cc)
    (hwm : ∀ x, wm x < 2 ^ w) (hptr32 : 32 ≤ ptr) (hptr_w : ptr + 2 < 2 ^ w)
    (hAll : ∀ wm', (∀ x, 32 ≤ x → (x < ptr ∨ ptr + 2 ≤ x) → wm' x = wm x) →
      SpEv w R A Dc wm' pE ptr ∧ SpEv w R A Dc wm' v0 x0 ∧
      SpEv w R A Dc wm' v1 x1 ∧ SpEv w R A Dc wm' v2 x2)
    (hrem : cw * w + cc ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hStoreTriple pE v0 v1 v2) wm om rem = some (wm', om, rem') ∧
      SpRem rem (cw * w + cc) rem' ∧ (∀ x, wm' x < 2 ^ w) ∧
      wm' ptr = x0 ∧ wm' (ptr + 1) = x1 ∧ wm' (ptr + 2) = x2 ∧
      (∀ x, 32 ≤ x → (x < ptr ∨ ptr + 3 ≤ x) → wm' x = wm x) := by
  have h512 := sp_512 hw
  have hcle : 3 * hExprCost w pE + hExprCost w v0 + hExprCost w v1 + hExprCost w v2 + 210 ≤
      cw * w + cc := by
    rw [sp_cost_eq, sp_cost_eq, sp_cost_eq, sp_cost_eq]
    have h1 := sp_lin_le w hc.1 hc.2
    linarith
  have h0 := hAll wm (fun _ _ _ => rfl)
  have hne_to : ∀ (wm' : ℕ → ℕ), (∀ x, 32 ≤ x → x ≠ ptr → wm' x = wm x) →
      ∀ x, 32 ≤ x → (x < ptr ∨ ptr + 2 ≤ x) → wm' x = wm x :=
    fun _ hf x hx hr => hf x hx (by omega)
  obtain ⟨wm', rem', he, hr, hw0, hw1, hw2, hf⟩ :=
    evalMemStmt_hStoreTriple (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem)
      (by omega) hpD h0D h1D h2D
      (sp_vi (by omega) hpV) (sp_vi (by omega) h0V) (sp_vi (by omega) h1V) (sp_vi (by omega) h2V)
      hwm hptr32 hptr_w h0.1.1 h0.2.1.1
      (fun wm' hfr => (hAll wm' (hne_to wm' hfr)).2.2.1.1)
      (fun wm' hfr => (hAll wm' hfr).2.2.2.1)
      h0.1.2 h0.2.1.2
      (fun wm' hfr => (hAll wm' (hne_to wm' hfr)).2.2.1.2)
      (fun wm' hfr => (hAll wm' hfr).2.2.2.2)
      (fun wm' hfr => (hAll wm' hfr).1)
      (le_trans hcle hrem)
  have hw' := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm' om rem' he hwm).2
  exact ⟨wm', rem', he, sp_rem_sub hr hcle, hw', hw0, hw1, hw2, hf⟩

private lemma sp_for0 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (idx bnd : ℕ) (hidx : 32 ≤ idx ∧ idx < 300) (hbnd : 32 ≤ bnd ∧ bnd < 300)
    (hne : idx ≠ bnd) (hiE : HExpr) (body : MemStmt) (hcw hcc stepC : ℕ)
    (hhiD : hiE.depth ≤ 32) (hhiV : spVarsInB hiE = true)
    (hcost : (spCostP hiE).1 ≤ hcw ∧ (spCostP hiE).2 + 102 ≤ hcc)
    (wm om : ℕ → ℕ) (rem hi : ℕ) (hwm : ∀ x, wm x < 2 ^ w) (hhi_w : hi < 2 ^ w)
    (hhi_ev : ∀ wm1, (∀ x, 32 ≤ x → x ≠ idx → wm1 x = wm x) → SpEv w R A Dc wm1 hiE hi)
    (P : ℕ → (ℕ → ℕ) → Prop)
    (hP_fr : ∀ k wm1 wm2, (∀ x, 32 ≤ x → wm1 x = wm2 x) → P k wm1 → P k wm2)
    (hP_init : ∀ wm2, (∀ x, 32 ≤ x → x ≠ idx → x ≠ bnd → wm2 x = wm x) → P 0 wm2)
    (hStep : ∀ k wm' om' rem', k < hi → wm' idx = k → wm' bnd = hi →
      P k wm' → (∀ x, wm' x < 2 ^ w) → stepC ≤ rem' →
      ∃ wm1 rem1,
        evalMemStmt w R A u Dc body wm' om' rem' = some (wm1, om', rem1) ∧
        rem' - stepC ≤ rem1 ∧ wm1 idx = k ∧ wm1 bnd = hi ∧
        P (k + 1) (Function.update wm1 idx (k + 1)))
    (hrem : hcw * w + hcc + hi * (stepC + 174) ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hForRange idx bnd (eC 0) hiE body) wm om rem =
        some (wm', om, rem') ∧
      SpRem rem (hcw * w + hcc + hi * (stepC + 174)) rem' ∧
      (∀ x, wm' x < 2 ^ w) ∧ P hi wm' := by
  have h512 := sp_512 hw
  have hcle : (hExprCost w (eC 0) + 24) + (hExprCost w hiE + 24) +
      ((hi - 0) * (stepC + 174) + 36) ≤ hcw * w + hcc + hi * (stepC + 174) := by
    rw [sp_cost_eq w (eC 0), sp_cost_eq w hiE, Nat.sub_zero]
    have h1 := sp_lin_le w hcost.1 hcost.2
    dsimp only [spCostP]; omega
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun n wm' =>
    n ≤ hi ∧ wm' bnd = hi ∧ wm' idx = hi - n ∧ P (hi - n) wm'
  obtain ⟨wm', rem', he, hr, hI0⟩ :=
    evalMemStmt_hForRange_run_om (R := R) (A := A) (u := u) (Dc := Dc) (by omega)
      idx bnd ⟨hidx.1, by omega⟩ ⟨hbnd.1, by omega⟩ hne (eC 0) hiE body stepC
      (by decide) hhiD trivial (sp_vi (by omega) hhiV) wm om rem 0 hi hwm
      trivial (evalHExpr_const (by omega)) hhi_ev (Nat.zero_le _) hhi_w Inv
      (fun n wm1 wm2 hfr ⟨hn, hb, hi', hP⟩ =>
        ⟨hn, (hfr bnd hbnd.1).symm.trans hb, (hfr idx hidx.1).symm.trans hi',
          hP_fr (hi - n) wm1 wm2 hfr hP⟩)
      (fun wm2 hinit => by
        refine ⟨by omega, ?_, ?_, ?_⟩
        · rw [hinit bnd hbnd.1, Function.update_self]
        · rw [hinit idx hidx.1, Function.update_of_ne hne, Function.update_self]; omega
        · rw [show hi - (hi - 0) = 0 by omega]
          exact hP_init wm2 fun x hx hxi hxb => by
            rw [hinit x hx, Function.update_of_ne hxb, Function.update_of_ne hxi])
      (fun _ _ ⟨hn, hb, hi', _⟩ => ⟨hb, hi', fun hpos => by omega⟩)
      (fun n wm' om' rem' hpos ⟨hn, hb, hi', hP⟩ hwm' hrem' => by
        have hk : hi - n < hi := by omega
        obtain ⟨wm1, rem1, he1, hr1, hi1, hb1, hP1⟩ :=
          hStep (hi - n) wm' om' rem' hk hi' hb hP hwm' hrem'
        have hsub : hi - (n - 1) = hi - n + 1 := by omega
        refine ⟨wm1, rem1, he1, hr1, hi1.trans hi'.symm, hb1.trans hb.symm,
          by omega, ?_, ?_, ?_⟩
        · rw [Function.update_of_ne hne.symm, hb1]
        · rw [Function.update_self, hi', hsub]
        · rw [hi', hsub]; exact hP1)
      (le_trans hcle hrem)
  have hw' := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm' om rem' he hwm).2
  have hPf := hI0.2.2.2
  rw [Nat.sub_zero] at hPf
  exact ⟨wm', rem', he, sp_rem_sub hr hcle, hw', hPf⟩

private lemma sp_seq {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {s1 s2 : MemStmt} {wm om wm1 om1 wm2 om2 : ℕ → ℕ} {r r1 r2 : ℕ}
    (hwm : ∀ x, wm x < 2 ^ w)
    (h1 : evalMemStmt w R A u Dc s1 wm om r = some (wm1, om1, r1))
    (h2 : evalMemStmt w R A u Dc s2 wm1 om1 r1 = some (wm2, om2, r2)) :
    evalMemStmt w R A u Dc (.seq s1 s2) wm om r = some (wm2, om2, r2) :=
  hMemStmt_seq_eq (by omega) hwm h1 h2

private lemma sp_mSeq_append {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) :
    ∀ (xs ys : List MemStmt) {wm om wm1 om1 wm2 om2 : ℕ → ℕ} {r r1 r2 : ℕ},
      xs ≠ [] → ys ≠ [] → (∀ x, wm x < 2 ^ w) →
      evalMemStmt w R A u Dc (mSeqList xs) wm om r = some (wm1, om1, r1) →
      evalMemStmt w R A u Dc (mSeqList ys) wm1 om1 r1 = some (wm2, om2, r2) →
      evalMemStmt w R A u Dc (mSeqList (xs ++ ys)) wm om r = some (wm2, om2, r2)
  | [], _, _, _, _, _, _, _, _, _, _, hxs, _, _, _, _ => absurd rfl hxs
  | [x], y :: ys, _, _, _, _, _, _, _, _, _, _, _, hwm, h1, h2 =>
    sp_seq hw hwm h1 h2
  | [_], [], _, _, _, _, _, _, _, _, _, _, hys, _, _, _ => absurd rfl hys
  | x :: x' :: xs, ys, wm, om, wm1, om1, wm2, om2, r, r1, r2, _, hys, hwm, h1, h2 => by
    change evalMemStmt w R A u Dc (.seq x (mSeqList (x' :: xs))) wm om r =
      some (wm1, om1, r1) at h1
    rw [evalMemStmt] at h1
    cases hx : evalMemStmt w R A u Dc x wm om r with
    | none => rw [hx] at h1; cases h1
    | some p =>
      rcases p with ⟨wm0, om0, r0⟩
      rw [hx] at h1
      dsimp only at h1
      have hpr := evalMemStmt_props w R A u Dc (by omega) r x wm om wm0 om0 r0 hx hwm
      rw [dif_pos hpr.1] at h1
      have htail := sp_mSeq_append hw (x' :: xs) ys (List.cons_ne_nil _ _) hys hpr.2 h1 h2
      exact sp_seq hw hwm hx htail

/-! ##### `hBuildSubstInitFG` sub-lemmas -/

private lemma sp_initFG_pro {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (planPtr numV hp1 vhPtr rem : ℕ)
    (hPl300 : 300 ≤ planPtr) (hPl_w : planPtr + 11 < 2 ^ w)
    (hNumV_half : numV < 2 ^ (w - 1)) (hHp_w : hp1 + 4 * numV < 2 ^ w)
    (hwm : ∀ x, wm x < 2 ^ w) (hHp : wm dvHeap = hp1) (hPl : wm dvPlanPtr = planPtr)
    (hNV : wm planPtr = numV) (hVH : wm (planPtr + 11) = vhPtr)
    (hrem : 132 * w + 660 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mSeqList
        [ hAssign dvS0Ptr (eV dvHeap),
          hAssign dvS1Ptr (eAdd (eV dvS0Ptr) (eMul (eC 2) (eLoad (eV dvPlanPtr)))),
          hAssign dvS2Ptr (eAdd (eV dvS1Ptr) (eMul (eC 2) (eLoad (eV dvPlanPtr)))),
          hAssign dvS3Ptr (eLoad (eAdd (eV dvPlanPtr) (eC 11))) ]) wm om rem =
        some (wm', om, rem') ∧
      SpRem rem (132 * w + 660) rem' ∧ (∀ x, wm' x < 2 ^ w) ∧
      wm' dvS0Ptr = hp1 ∧ wm' dvS1Ptr = hp1 + 2 * numV ∧
      wm' dvS2Ptr = hp1 + 4 * numV ∧ wm' dvS3Ptr = vhPtr ∧
      (∀ x, 32 ≤ x → x ∉ [dvS0Ptr, dvS1Ptr, dvS2Ptr, dvS3Ptr] → wm' x = wm x) := by
  obtain ⟨w1, r1, e1, hr1, hw1, v1, f1⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvS0Ptr (eV dvHeap) 0 48 rem (by decide) (by decide) (by decide) hwm
    (sp_ev_v hHp) (sp_need0 hrem (by decide) (by decide))
  have h1_pl : w1 dvPlanPtr = planPtr := (f1 _ (by decide) (by decide)).trans hPl
  have h1_nv : w1 planPtr = numV := (f1 _ (by omega) (sp_300_ne hPl300 (by decide))).trans hNV
  obtain ⟨w2, r2, e2, hr2, hw2, v2, f2⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvS1Ptr (eAdd (eV dvS0Ptr) (eMul (eC 2) (eLoad (eV dvPlanPtr)))) 66 234 r1
    (by decide) (by decide) (by decide) hw1
    (sp_ev_add (sp_ev_v v1) (sp_ev_mul (sp_ev_c9 hw (by decide))
      (sp_ev_load_v h1_pl (by omega) h1_nv) (by omega) hNumV_half) (by omega))
    (sp_need hrem hr1 (by decide) (by decide))
  have hr12 := sp_rem_lin hr1 hr2
  have h2_pl : w2 dvPlanPtr = planPtr := (f2 _ (by decide) (by decide)).trans h1_pl
  have h2_nv : w2 planPtr = numV := (f2 _ (by omega) (sp_300_ne hPl300 (by decide))).trans h1_nv
  obtain ⟨w3, r3, e3, hr3, hw3, v3, f3⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvS2Ptr (eAdd (eV dvS1Ptr) (eMul (eC 2) (eLoad (eV dvPlanPtr)))) 66 234 r2
    (by decide) (by decide) (by decide) hw2
    (sp_ev_eq (hp1 + 4 * numV) (sp_ev_add (sp_ev_v v2) (sp_ev_mul (sp_ev_c9 hw (by decide))
      (sp_ev_load_v h2_pl (by omega) h2_nv) (by omega) hNumV_half) (by omega)) (by omega))
    (sp_need hrem hr12 (by decide) (by decide))
  have hr13 := sp_rem_lin hr12 hr3
  have h3_pl : w3 dvPlanPtr = planPtr := (f3 _ (by decide) (by decide)).trans h2_pl
  have h3_vh : w3 (planPtr + 11) = vhPtr :=
    (f3 _ (by omega) (sp_300_ne (by omega) (by decide))).trans
      ((f2 _ (by omega) (sp_300_ne (by omega) (by decide))).trans
        ((f1 _ (by omega) (sp_300_ne (by omega) (by decide))).trans hVH))
  obtain ⟨w4, r4, e4, hr4, hw4, v4, f4⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvS3Ptr (eLoad (eAdd (eV dvPlanPtr) (eC 11))) 0 138 r3
    (by decide) (by decide) (by decide) hw3
    (sp_ev_load_c h3_pl (by omega) hPl_w h3_vh) (sp_need hrem hr13 (by decide) (by decide))
  refine ⟨w4, r4, sp_seq hw hwm e1 (sp_seq hw hw1 e2 (sp_seq hw hw2 e3 e4)),
    sp_rem_lin_le (sp_rem_lin hr13 hr4) (by decide) (by decide), hw4,
    (f4 _ (by decide) (by decide)).trans ((f3 _ (by decide) (by decide)).trans
      ((f2 _ (by decide) (by decide)).trans v1)),
    (f4 _ (by decide) (by decide)).trans ((f3 _ (by decide) (by decide)).trans v2),
    (f4 _ (by decide) (by decide)).trans v3, v4, fun x hx hn => ?_⟩
  rw [f4 x hx (sp_ne_of_not_mem (by decide) hn), f3 x hx (sp_ne_of_not_mem (by decide) hn),
    f2 x hx (sp_ne_of_not_mem (by decide) hn), f1 x hx (sp_ne_of_not_mem (by decide) hn)]

private lemma sp_initFG_vBody {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (numV vhPtr hp1 k rem : ℕ)
    (hVh300 : 300 ≤ vhPtr) (hVhHp : vhPtr + 9 * numV ≤ hp1)
    (hk : k < numV) (hk_half : k < 2 ^ (w - 1)) (hHp_w : hp1 + 4 * numV < 2 ^ w)
    (hwm : ∀ x, wm x < 2 ^ w) (hV : wm dvV = k)
    (hS0 : wm dvS0Ptr = hp1) (hS1 : wm dvS1Ptr = hp1 + 2 * numV) (hS3 : wm dvS3Ptr = vhPtr)
    (hrem : 330 * w + 1560 ≤ rem) :
    let row := vhPtr + 9 * k
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mSeqList
        [ hAssign dvTmp1 (eAdd (eV dvS3Ptr) (eMul (eC 9) (eV dvV))),
          hStore (eAdd (eV dvS0Ptr) (eMul (eC 2) (eV dvV))) (eLoad (eAdd (eV dvTmp1) (eC 1))),
          hStore (eAdd (eAdd (eV dvS0Ptr) (eMul (eC 2) (eV dvV))) (eC 1)) (eLoad (eV dvTmp1)),
          hStore (eAdd (eV dvS1Ptr) (eMul (eC 2) (eV dvV))) (eLoad (eAdd (eV dvTmp1) (eC 3))),
          hStore (eAdd (eAdd (eV dvS1Ptr) (eMul (eC 2) (eV dvV))) (eC 1))
            (eLoad (eAdd (eV dvTmp1) (eC 2))) ]) wm om rem = some (wm', om, rem') ∧
      SpRem rem (330 * w + 1560) rem' ∧
      wm' (hp1 + 2 * k) = wm (row + 1) ∧ wm' (hp1 + 2 * k + 1) = wm row ∧
      wm' (hp1 + 2 * numV + 2 * k) = wm (row + 3) ∧
      wm' (hp1 + 2 * numV + 2 * k + 1) = wm (row + 2) ∧
      (∀ x, 32 ≤ x → x ≠ dvTmp1 → x ≠ hp1 + 2 * k → x ≠ hp1 + 2 * k + 1 →
        x ≠ hp1 + 2 * numV + 2 * k → x ≠ hp1 + 2 * numV + 2 * k + 1 → wm' x = wm x) := by
  intro row
  have hrow_lo : 300 ≤ row := sp_ge_add hVh300
  have hrow_hi : row + 4 ≤ hp1 := sp_idx_lt hk (by decide : 3 < 9) hVhHp
  have hhp_lo : 300 ≤ hp1 := le_trans (sp_ge_add hrow_lo) hrow_hi
  have hhp_w0 : hp1 < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hHp_w
  have hrow_w : ∀ d, d < 4 → row + d < 2 ^ w := fun d hd =>
    lt_trans (sp_add_lt_of_le hrow_hi hd) hhp_w0
  have ho0_3 : 300 ≤ hp1 + 2 * k := sp_ge_add hhp_lo
  have ho1_3 : 300 ≤ hp1 + 2 * k + 1 := sp_ge_add ho0_3
  have hi0_3 : 300 ≤ hp1 + 2 * numV + 2 * k := sp_ge_add (sp_ge_add hhp_lo)
  have hi1_3 : 300 ≤ hp1 + 2 * numV + 2 * k + 1 := sp_ge_add hi0_3
  have ho1_w : hp1 + 2 * k + 1 < 2 ^ w := by omega
  have hi1_w : hp1 + 2 * numV + 2 * k + 1 < 2 ^ w := by omega
  have hrow_ne : ∀ d y, d < 4 → hp1 ≤ y → row + d ≠ y := fun d _ hd hy =>
    Nat.ne_of_lt (lt_of_lt_of_le (sp_add_lt_of_le hrow_hi hd) hy)
  obtain ⟨wa, ra, ea, hra, hwa, va, fa⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvTmp1 (eAdd (eV dvS3Ptr) (eMul (eC 9) (eV dvV))) 66 204 rem
    (by decide) (by decide) (by decide) hwm
    (sp_ev_add_cmul hw (by decide) hS3 hV hk_half
      (by simpa [row] using hrow_w 0 (by decide)))
    (sp_need0 hrem (by decide) (by decide))
  have ha_r : ∀ d, d < 4 → wa (row + d) = wm (row + d) := fun d _ =>
    fa _ (sp_32 (sp_ge_add hrow_lo)) (sp_300_ne (sp_ge_add hrow_lo) (by decide))
  obtain ⟨wb, rb, eb, hrb, hwb, vb, fb⟩ := sp_store (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw (eAdd (eV dvS0Ptr) (eMul (eC 2) (eV dvV)))
    (eLoad (eAdd (eV dvTmp1) (eC 1))) 66 324 ra (by decide) (by decide) (by decide) (by decide)
    (by decide) hwa
    (sp_ev_add_cmul hw (by decide) ((fa _ (by decide) (by decide)).trans hS0)
      ((fa _ (by decide) (by decide)).trans hV) hk_half (Nat.lt_of_succ_lt ho1_w))
    (sp_ev_load_c va (sp_32 hrow_lo) (hrow_w 1 (by decide)) (ha_r 1 (by decide)))
    (sp_need hrem hra (by decide) (by decide))
  have hrab := sp_rem_lin hra hrb
  have kb : ∀ s, 32 ≤ s → s < 300 → wb s = wa s := fun s h1 h2 => fb s h1 (sp_ne_300 h2 ho0_3)
  have hb_r : ∀ d, d < 4 → wb (row + d) = wm (row + d) := fun d hd =>
    (fb _ (sp_32 (sp_ge_add hrow_lo)) (hrow_ne d _ hd (Nat.le_add_right _ _))).trans (ha_r d hd)
  obtain ⟨wc, rc, ec, hrc, hwc, vc, fc⟩ := sp_store (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw (eAdd (eAdd (eV dvS0Ptr) (eMul (eC 2) (eV dvV))) (eC 1))
    (eLoad (eV dvTmp1)) 66 324 rb (by decide) (by decide) (by decide) (by decide) (by decide)
    hwb (sp_ev_add (sp_ev_add_cmul hw (by decide)
        ((kb _ (by decide) (by decide)).trans ((fa _ (by decide) (by decide)).trans hS0))
        ((kb _ (by decide) (by decide)).trans ((fa _ (by decide) (by decide)).trans hV))
        hk_half (Nat.lt_of_succ_lt ho1_w)) (sp_ev_c9 hw (by decide)) ho1_w)
    (sp_ev_load_v ((kb _ (by decide) (by decide)).trans va) (sp_32 hrow_lo)
      (by simpa using hb_r 0 (by decide)))
    (sp_need hrem hrab (by decide) (by decide))
  have hrac := sp_rem_lin hrab hrc
  have kc : ∀ s, 32 ≤ s → s < 300 → wc s = wa s := fun s h1 h2 =>
    (fc s h1 (sp_ne_300 h2 ho1_3)).trans (kb s h1 h2)
  have hc_r : ∀ d, d < 4 → wc (row + d) = wm (row + d) := fun d hd =>
    (fc _ (sp_32 (sp_ge_add hrow_lo))
      (hrow_ne d _ hd (sp_ge_add (Nat.le_add_right _ _)))).trans (hb_r d hd)
  obtain ⟨wd, rd, ed, hrd, hwd, vd, fd⟩ := sp_store (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw (eAdd (eV dvS1Ptr) (eMul (eC 2) (eV dvV)))
    (eLoad (eAdd (eV dvTmp1) (eC 3))) 66 324 rc (by decide) (by decide) (by decide) (by decide)
    (by decide) hwc (sp_ev_add_cmul hw (by decide)
      ((kc _ (by decide) (by decide)).trans ((fa _ (by decide) (by decide)).trans hS1))
      ((kc _ (by decide) (by decide)).trans ((fa _ (by decide) (by decide)).trans hV))
      hk_half (Nat.lt_of_succ_lt hi1_w))
    (sp_ev_load_c ((kc _ (by decide) (by decide)).trans va) (sp_32 hrow_lo)
      (hrow_w 3 (by decide)) (hc_r 3 (by decide)))
    (sp_need hrem hrac (by decide) (by decide))
  have hrad := sp_rem_lin hrac hrd
  have kd : ∀ s, 32 ≤ s → s < 300 → wd s = wa s := fun s h1 h2 =>
    (fd s h1 (sp_ne_300 h2 hi0_3)).trans (kc s h1 h2)
  have hd_r : ∀ d, d < 4 → wd (row + d) = wm (row + d) := fun d hd =>
    (fd _ (sp_32 (sp_ge_add hrow_lo))
      (hrow_ne d _ hd (sp_ge_add (Nat.le_add_right _ _)))).trans (hc_r d hd)
  obtain ⟨we, re, ee, hre, _, ve, fe⟩ := sp_store (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw (eAdd (eAdd (eV dvS1Ptr) (eMul (eC 2) (eV dvV))) (eC 1))
    (eLoad (eAdd (eV dvTmp1) (eC 2))) 66 384 rd (by decide) (by decide) (by decide) (by decide)
    (by decide) hwd (sp_ev_add (sp_ev_add_cmul hw (by decide)
        ((kd _ (by decide) (by decide)).trans ((fa _ (by decide) (by decide)).trans hS1))
        ((kd _ (by decide) (by decide)).trans ((fa _ (by decide) (by decide)).trans hV))
        hk_half (Nat.lt_of_succ_lt hi1_w)) (sp_ev_c9 hw (by decide)) hi1_w)
    (sp_ev_load_c ((kd _ (by decide) (by decide)).trans va) (sp_32 hrow_lo)
      (hrow_w 2 (by decide)) (hd_r 2 (by decide)))
    (sp_need hrem hrad (by decide) (by decide))
  have h01 : hp1 + 2 * k < hp1 + 2 * k + 1 := Nat.lt_succ_self _
  have h12 : hp1 + 2 * k + 1 < hp1 + 2 * numV + 2 * k := by omega
  have h23 : hp1 + 2 * numV + 2 * k < hp1 + 2 * numV + 2 * k + 1 := Nat.lt_succ_self _
  refine ⟨we, re, sp_seq hw hwm ea (sp_seq hw hwa eb (sp_seq hw hwb ec (sp_seq hw hwc ed ee))),
    sp_rem_lin_le (sp_rem_lin hrad hre) (by decide) (by decide),
    (fe _ (sp_32 ho0_3) (Nat.ne_of_lt (lt_trans h01 (lt_trans h12 h23)))).trans
      ((fd _ (sp_32 ho0_3) (Nat.ne_of_lt (lt_trans h01 h12))).trans
        ((fc _ (sp_32 ho0_3) (Nat.ne_of_lt h01)).trans vb)),
    (fe _ (sp_32 ho1_3) (Nat.ne_of_lt (lt_trans h12 h23))).trans
      ((fd _ (sp_32 ho1_3) (Nat.ne_of_lt h12)).trans vc),
    (fe _ (sp_32 hi0_3) (Nat.ne_of_lt h23)).trans vd, ve,
    fun x hx ht h0 h1 h2 h3 => by
      rw [fe x hx h3, fd x hx h2, fc x hx h1, fb x hx h0, fa x hx ht]⟩

private lemma sp_initFG_vLoop {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (planPtr numV vhPtr hp1 rem : ℕ)
    (hPl300 : 300 ≤ planPtr) (hPlHp : planPtr < hp1)
    (hVh300 : 300 ≤ vhPtr) (hVhHp : vhPtr + 9 * numV ≤ hp1)
    (hNumV_half : numV < 2 ^ (w - 1)) (hHp_w : hp1 + 4 * numV < 2 ^ w)
    (hwm : ∀ x, wm x < 2 ^ w) (hPl : wm dvPlanPtr = planPtr) (hNV : wm planPtr = numV)
    (hS0 : wm dvS0Ptr = hp1) (hS1 : wm dvS1Ptr = hp1 + 2 * numV) (hS3 : wm dvS3Ptr = vhPtr)
    (hrem : 156 + numV * (330 * w + 1734) ≤ rem) :
    let body := mSeqList
      [ hAssign dvTmp1 (eAdd (eV dvS3Ptr) (eMul (eC 9) (eV dvV))),
        hStore (eAdd (eV dvS0Ptr) (eMul (eC 2) (eV dvV))) (eLoad (eAdd (eV dvTmp1) (eC 1))),
        hStore (eAdd (eAdd (eV dvS0Ptr) (eMul (eC 2) (eV dvV))) (eC 1)) (eLoad (eV dvTmp1)),
        hStore (eAdd (eV dvS1Ptr) (eMul (eC 2) (eV dvV))) (eLoad (eAdd (eV dvTmp1) (eC 3))),
        hStore (eAdd (eAdd (eV dvS1Ptr) (eMul (eC 2) (eV dvV))) (eC 1))
          (eLoad (eAdd (eV dvTmp1) (eC 2))) ]
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hForRange dvV dvVBnd (eC 0) (eLoad (eV dvPlanPtr)) body)
        wm om rem = some (wm', om, rem') ∧
      SpRem rem (156 + numV * (330 * w + 1734)) rem' ∧ (∀ x, wm' x < 2 ^ w) ∧
      (∀ k : Fin numV,
        wm' (hp1 + 2 * k.val) = wm (vhPtr + 9 * k.val + 1) ∧
        wm' (hp1 + 2 * k.val + 1) = wm (vhPtr + 9 * k.val) ∧
        wm' (hp1 + 2 * numV + 2 * k.val) = wm (vhPtr + 9 * k.val + 3) ∧
        wm' (hp1 + 2 * numV + 2 * k.val + 1) = wm (vhPtr + 9 * k.val + 2)) ∧
      (∀ x, 32 ≤ x → x ∉ [dvV, dvVBnd, dvTmp1] →
        (x < hp1 ∨ hp1 + 4 * numV ≤ x) → wm' x = wm x) := by
  intro body
  have hhp3 : 300 ≤ hp1 := le_trans hPl300 hPlHp.le
  let P : ℕ → (ℕ → ℕ) → Prop := fun m wm' =>
    (∀ k : Fin m,
      wm' (hp1 + 2 * k.val) = wm (vhPtr + 9 * k.val + 1) ∧
      wm' (hp1 + 2 * k.val + 1) = wm (vhPtr + 9 * k.val) ∧
      wm' (hp1 + 2 * numV + 2 * k.val) = wm (vhPtr + 9 * k.val + 3) ∧
      wm' (hp1 + 2 * numV + 2 * k.val + 1) = wm (vhPtr + 9 * k.val + 2)) ∧
    (∀ x, 32 ≤ x → x ∉ [dvV, dvVBnd, dvTmp1] →
      (x < hp1 ∨ hp1 + 4 * numV ≤ x) → wm' x = wm x)
  obtain ⟨wm', rem', he, hr, hw', hP⟩ := sp_for0 (R := R) (A := A) (u := u) (Dc := Dc) hw
    dvV dvVBnd (by decide) (by decide) (by decide) (eLoad (eV dvPlanPtr)) body
    0 156 (330 * w + 1560) (by decide) (by decide) (by decide) wm om rem numV hwm (by omega)
    (fun w1 hf => sp_ev_load_v ((hf _ (by decide) (by decide)).trans hPl) (sp_32 hPl300)
      ((hf _ (sp_32 hPl300) (sp_300_ne hPl300 (by decide))).trans hNV))
    P
    (fun _ w1 w2 hf ⟨ho, hk⟩ => ⟨fun k => by
        obtain ⟨a0, a1, a2, a3⟩ := ho k
        exact ⟨(hf _ (sp_32 (sp_ge_add hhp3))).symm.trans a0,
          (hf _ (sp_32 (sp_ge_add (sp_ge_add hhp3)))).symm.trans a1,
          (hf _ (sp_32 (sp_ge_add (sp_ge_add hhp3)))).symm.trans a2,
          (hf _ (sp_32 (sp_ge_add (sp_ge_add (sp_ge_add hhp3))))).symm.trans a3⟩,
      fun x hx hn hrg => (hf x hx).symm.trans (hk x hx hn hrg)⟩)
    (fun _ hf => ⟨fun k => Fin.elim0 k, fun x hx hn _ =>
      hf x hx (sp_ne_of_not_mem (by decide) hn) (sp_ne_of_not_mem (by decide) hn)⟩)
    (fun k wm' om' rem' hk hvk hbk ⟨ho, hkp⟩ hwm' hrem' => by
      have hs : ∀ s, 32 ≤ s → s < 300 → s ∉ [dvV, dvVBnd, dvTmp1] → wm' s = wm s :=
        fun s h1 h2 hn => hkp s h1 hn (Or.inl (sp_lt_300 h2 hhp3))
      obtain ⟨we, re, ee, hre, o0, o1, i0, i1, hke⟩ :=
        sp_initFG_vBody (R := R) (A := A) (u := u) (Dc := Dc) (om := om') hw
          numV vhPtr hp1 k rem' hVh300 hVhHp hk (lt_trans hk hNumV_half) hHp_w hwm' hvk
          ((hs _ (by decide) (by decide) (by decide)).trans hS0)
          ((hs _ (by decide) (by decide) (by decide)).trans hS1)
          ((hs _ (by decide) (by decide) (by decide)).trans hS3) hrem'
      have hrm : ∀ d, d < 4 → wm' (vhPtr + 9 * k + d) = wm (vhPtr + 9 * k + d) := fun d hd =>
        hkp _ (sp_32 (sp_ge_add (sp_ge_add hVh300)))
          (sp_not_mem_300 (by decide) (sp_ge_add (sp_ge_add hVh300)))
          (Or.inl (sp_idx_lt hk (lt_trans hd (by decide : 4 < 9)) hVhHp))
      have hke_s : ∀ s, 32 ≤ s → s < 300 → s ≠ dvTmp1 → we s = wm' s := fun s h1 h2 ht =>
        hke s h1 ht (sp_ne_300 h2 (sp_ge_add hhp3)) (sp_ne_300 h2 (sp_ge_add (sp_ge_add hhp3)))
          (sp_ne_300 h2 (sp_ge_add (sp_ge_add hhp3)))
          (sp_ne_300 h2 (sp_ge_add (sp_ge_add (sp_ge_add hhp3))))
      refine ⟨we, re, ee, sp_rem_out hre,
        (hke_s dvV (by decide) (by decide) (by decide)).trans hvk,
        (hke_s dvVBnd (by decide) (by decide) (by decide)).trans hbk, fun j => ?_,
        fun x hx hn hrg => ?_⟩
      · rw [Function.update_of_ne (sp_300_ne (sp_ge_add hhp3) (by decide)),
          Function.update_of_ne (sp_300_ne (sp_ge_add (sp_ge_add hhp3)) (by decide)),
          Function.update_of_ne (sp_300_ne (sp_ge_add (sp_ge_add hhp3)) (by decide)),
          Function.update_of_ne (sp_300_ne (sp_ge_add (sp_ge_add (sp_ge_add hhp3))) (by decide))]
        by_cases hjk : j.val = k
        · rw [hjk]
          exact ⟨o0.trans (hrm 1 (by decide)),
            o1.trans (by simpa using hrm 0 (by decide)),
            i0.trans (hrm 3 (by decide)), i1.trans (hrm 2 (by decide))⟩
        · have hjlt : j.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hjk
          obtain ⟨a0, a1, a2, a3⟩ := ho ⟨j.val, hjlt⟩
          have hne_m : ∀ x, 300 ≤ x →
              (x < hp1 + 2 * k ∨ (hp1 + 2 * numV ≤ x ∧ x < hp1 + 2 * numV + 2 * k)) →
              we x = wm' x := fun x hx3 hxr =>
            hke x (sp_32 hx3) (sp_300_ne hx3 (by decide))
              (by omega) (by omega) (by omega) (by omega)
          exact ⟨(hne_m _ (sp_ge_add hhp3) (Or.inl (by omega))).trans a0,
            (hne_m _ (sp_ge_add (sp_ge_add hhp3)) (Or.inl (by omega))).trans a1,
            (hne_m _ (sp_ge_add (sp_ge_add hhp3)) (Or.inr ⟨Nat.le_add_right _ _, by omega⟩)).trans
              a2,
            (hne_m _ (sp_ge_add (sp_ge_add (sp_ge_add hhp3)))
              (Or.inr ⟨sp_ge_add (Nat.le_add_right _ _), by omega⟩)).trans a3⟩
      · rw [Function.update_of_ne (sp_ne_of_not_mem (by decide) hn),
          hke x hx (sp_ne_of_not_mem (by decide) hn) (by omega) (by omega) (by omega) (by omega)]
        exact hkp x hx hn hrg)
    (by simpa [Nat.add_assoc] using hrem)
  exact ⟨wm', rem', he, by simpa [Nat.add_assoc] using hr, hw', hP.1, hP.2⟩

private lemma sp_initFG_ndLoop {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (planPtr numND numA ndPtr aTblPtr arcInPtr rem : ℕ)
    (hPl300 : 300 ≤ planPtr) (hPlArc : planPtr + 10 ≤ arcInPtr)
    (hNd300 : 300 ≤ ndPtr) (hNdArc : ndPtr + 3 * numND ≤ arcInPtr)
    (hAt300 : 300 ≤ aTblPtr) (hAtArc : aTblPtr + 3 * numA ≤ arcInPtr)
    (hND_half : numND < 2 ^ (w - 1)) (hA_half : numA < 2 ^ (w - 1))
    (hArc_w : arcInPtr + 3 * numND < 2 ^ w)
    (hOldLt : ∀ k : Fin numND, wm (ndPtr + 3 * k.val + 2) < numA)
    (hwm : ∀ x, wm x < 2 ^ w) (hPl : wm dvPlanPtr = planPtr)
    (hNND : wm (planPtr + 2) = numND) (hNDP : wm (planPtr + 9) = ndPtr)
    (hS2 : wm dvS2Ptr = arcInPtr) (hT1 : wm dvTmp1 = aTblPtr)
    (hrem : 216 + numND * (330 * w + 1794) ≤ rem) :
    let body := mSeqList
      [ hAssign dvTmp2 (eAdd (eLoad (eAdd (eV dvPlanPtr) (eC 9))) (eMul (eC 3) (eV dvI))),
        hAssign dvTmp3 (eLoad (eAdd (eV dvTmp2) (eC 2))),
        hStoreTriple (eAdd (eV dvS2Ptr) (eMul (eC 3) (eV dvI)))
          (eLoad (eV dvTmp2)) (eLoad (eAdd (eV dvTmp2) (eC 1)))
          (eLoad (eAdd (eV dvTmp1) (eAdd (eMul (eC 3) (eV dvTmp3)) (eC 2)))) ]
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (hForRange dvI dvIBnd (eC 0) (eLoad (eAdd (eV dvPlanPtr) (eC 2))) body)
        wm om rem = some (wm', om, rem') ∧
      SpRem rem (216 + numND * (330 * w + 1794)) rem' ∧ (∀ x, wm' x < 2 ^ w) ∧
      (∀ k : Fin numND,
        wm' (arcInPtr + 3 * k.val) = wm (ndPtr + 3 * k.val) ∧
        wm' (arcInPtr + 3 * k.val + 1) = wm (ndPtr + 3 * k.val + 1) ∧
        wm' (arcInPtr + 3 * k.val + 2) = wm (aTblPtr + 3 * wm (ndPtr + 3 * k.val + 2) + 2)) ∧
      (∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd, dvTmp2, dvTmp3] →
        (x < arcInPtr ∨ arcInPtr + 3 * numND ≤ x) → wm' x = wm x) := by
  intro body
  let P : ℕ → (ℕ → ℕ) → Prop := fun m wm' =>
    (∀ k : Fin m,
      wm' (arcInPtr + 3 * k.val) = wm (ndPtr + 3 * k.val) ∧
      wm' (arcInPtr + 3 * k.val + 1) = wm (ndPtr + 3 * k.val + 1) ∧
      wm' (arcInPtr + 3 * k.val + 2) = wm (aTblPtr + 3 * wm (ndPtr + 3 * k.val + 2) + 2)) ∧
    (∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd, dvTmp2, dvTmp3] →
      (x < arcInPtr ∨ arcInPtr + 3 * numND ≤ x) → wm' x = wm x)
  obtain ⟨wm', rem', he, hr, hw', hP⟩ := sp_for0 (R := R) (A := A) (u := u) (Dc := Dc) hw
    dvI dvIBnd (by decide) (by decide) (by decide) (eLoad (eAdd (eV dvPlanPtr) (eC 2))) body
    0 216 (330 * w + 1620) (by decide) (by decide) (by decide) wm om rem numND hwm (by omega)
    (fun w1 hf => sp_ev_load_c ((hf _ (by decide) (by decide)).trans hPl) (by omega) (by omega)
      ((hf _ (by omega) (sp_300_ne (by omega) (by decide))).trans hNND))
    P
    (fun _ w1 w2 hf ⟨ho, hk⟩ => ⟨fun k => by
        obtain ⟨a0, a1, a2⟩ := ho k
        exact ⟨(hf _ (by omega)).symm.trans a0, (hf _ (by omega)).symm.trans a1,
          (hf _ (by omega)).symm.trans a2⟩,
      fun x hx hn hrg => (hf x hx).symm.trans (hk x hx hn hrg)⟩)
    (fun _ hf => ⟨fun k => Fin.elim0 k, fun x hx hn _ =>
      hf x hx (sp_ne_of_not_mem (by decide) hn) (sp_ne_of_not_mem (by decide) hn)⟩)
    (fun k wm' om' rem' hk hik hbk ⟨ho, hkp⟩ hwm' hrem' => by
      have hk_half : k < 2 ^ (w - 1) := lt_trans hk hND_half
      let row := ndPtr + 3 * k
      let oldA := wm (row + 2)
      let dst := arcInPtr + 3 * k
      have holdA : oldA < numA := hOldLt ⟨k, hk⟩
      have holdA_half : oldA < 2 ^ (w - 1) := lt_trans holdA hA_half
      have hlo : ∀ x, 300 ≤ x → x < arcInPtr → wm' x = wm x := fun x hx1 hx2 =>
        hkp x (by omega) (sp_not_mem_300 (by decide) hx1) (Or.inl hx2)
      have hpl' : wm' dvPlanPtr = planPtr :=
        (hkp _ (by decide) (by decide) (Or.inl (sp_lt_300 (by decide) (by omega)))).trans hPl
      have hs2' : wm' dvS2Ptr = arcInPtr :=
        (hkp _ (by decide) (by decide) (Or.inl (sp_lt_300 (by decide) (by omega)))).trans hS2
      have ht1' : wm' dvTmp1 = aTblPtr :=
        (hkp _ (by decide) (by decide) (Or.inl (sp_lt_300 (by decide) (by omega)))).trans hT1
      obtain ⟨wa, ra, ea, hra, hwa, va, fa⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
        (om := om') hw dvTmp2
        (eAdd (eLoad (eAdd (eV dvPlanPtr) (eC 9))) (eMul (eC 3) (eV dvI))) 66 294 rem'
        (by decide) (by decide) (by decide) hwm'
        (sp_ev_add (sp_ev_load_c hpl' (by omega) (by omega)
            ((hlo _ (by omega) (by omega)).trans hNDP))
          (sp_ev_cmul hw (by decide) hik hk_half (by omega)) (by omega))
        (sp_need0 hrem' (by decide) (by decide))
      have ha_r2 : wa (row + 2) = oldA :=
        (fa _ (by omega) (sp_300_ne (by omega) (by decide))).trans (hlo _ (by omega) (by omega))
      obtain ⟨wb, rb, eb, hrb, hwb, vb, fb⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
        (om := om') hw dvTmp3 (eLoad (eAdd (eV dvTmp2) (eC 2))) 0 138 ra
        (by decide) (by decide) (by decide) hwa
        (sp_ev_load_c va (by omega) (by omega) ha_r2) (sp_need hrem' hra (by decide) (by decide))
      have hrab := sp_rem_lin hra hrb
      have hb_lo : ∀ x, 300 ≤ x → x < arcInPtr → wb x = wm x := fun x hx1 hx2 =>
        (fb x (by omega) (sp_300_ne hx1 (by decide))).trans
          ((fa x (by omega) (sp_300_ne hx1 (by decide))).trans (hlo x hx1 hx2))
      have hb_s2 : wb dvS2Ptr = arcInPtr :=
        (fb _ (by decide) (by decide)).trans ((fa _ (by decide) (by decide)).trans hs2')
      have hb_i : wb dvI = k :=
        (fb _ (by decide) (by decide)).trans ((fa _ (by decide) (by decide)).trans hik)
      have hb_t1 : wb dvTmp1 = aTblPtr :=
        (fb _ (by decide) (by decide)).trans ((fa _ (by decide) (by decide)).trans ht1')
      have hb_t2 : wb dvTmp2 = row := (fb _ (by decide) (by decide)).trans va
      obtain ⟨wc, rc, ec, hrc, _, c0, c1, c2, fc⟩ := sp_triple (R := R) (A := A) (u := u)
        (Dc := Dc) (om := om') hw (eAdd (eV dvS2Ptr) (eMul (eC 3) (eV dvI)))
        (eLoad (eV dvTmp2)) (eLoad (eAdd (eV dvTmp2) (eC 1)))
        (eLoad (eAdd (eV dvTmp1) (eAdd (eMul (eC 3) (eV dvTmp3)) (eC 2))))
        264 1188 rb dst (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        hwb (by dsimp only [dst]; omega) (by dsimp only [dst]; omega)
        (fun w'' hf => by
          have hfs : ∀ s, 32 ≤ s → s < 300 → w'' s = wb s := fun s h1 h2 =>
            hf s h1 (Or.inl (by dsimp only [dst]; omega))
          have hfm : ∀ x, 300 ≤ x → x < arcInPtr → w'' x = wm x := fun x h1 h2 =>
            (hf x (by omega) (Or.inl (by dsimp only [dst]; omega))).trans (hb_lo x h1 h2)
          have ht2'' := (hfs dvTmp2 (by decide) (by decide)).trans hb_t2
          refine ⟨sp_ev_add_cmul hw (by decide) ((hfs dvS2Ptr (by decide) (by decide)).trans hb_s2)
              ((hfs dvI (by decide) (by decide)).trans hb_i) hk_half (by omega),
            sp_ev_load_v ht2'' (by omega) (hfm row (by omega) (by omega)),
            sp_ev_load_c ht2'' (by omega) (by omega) (hfm (row + 1) (by omega) (by omega)),
            sp_ev_load (sp_ev_eq (aTblPtr + 3 * oldA + 2) (sp_ev_add
              (sp_ev_v ((hfs dvTmp1 (by decide) (by decide)).trans hb_t1))
              (sp_ev_add (sp_ev_cmul hw (by decide)
                  ((hfs dvTmp3 (by decide) (by decide)).trans vb) holdA_half (by omega))
                (sp_ev_c9 hw (by decide)) (by omega)) (by omega)) (Nat.add_assoc _ _ _).symm)
              (by omega) (hfm (aTblPtr + 3 * oldA + 2) (by omega) (by omega))⟩)
        (sp_need hrem' hrab (by decide) (by decide))
      have hkc : ∀ x, 32 ≤ x → x ∉ [dvTmp2, dvTmp3] → (x < dst ∨ dst + 3 ≤ x) → wc x = wm' x :=
        fun x hx hn hr => by
          rw [fc x hx hr, fb x hx (sp_ne_of_not_mem (by decide) hn),
            fa x hx (sp_ne_of_not_mem (by decide) hn)]
      refine ⟨wc, rc, sp_seq hw hwm' ea (sp_seq hw hwa eb ec),
        sp_rem_out (sp_rem_lin_le (sp_rem_lin hrab hrc) (by decide) (by decide)),
        (hkc dvI (by decide) (by decide) (Or.inl (sp_lt_300 (by decide) (by omega)))).trans hik,
        (hkc dvIBnd (by decide) (by decide) (Or.inl (sp_lt_300 (by decide) (by omega)))).trans hbk,
        fun j => ?_, fun x hx hn hrg => ?_⟩
      · rw [Function.update_of_ne (sp_300_ne (by omega) (by decide)),
          Function.update_of_ne (sp_300_ne (by omega) (by decide)),
          Function.update_of_ne (sp_300_ne (by omega) (by decide))]
        by_cases hjk : j.val = k
        · rw [hjk]; exact ⟨c0, c1, c2⟩
        · obtain ⟨a0, a1, a2⟩ := ho ⟨j.val, by omega⟩
          exact ⟨(hkc _ (by omega) (sp_not_mem_300 (by decide) (by omega))
              (Or.inl (by dsimp only [dst]; omega))).trans a0,
            (hkc _ (by omega) (sp_not_mem_300 (by decide) (by omega))
              (Or.inl (by dsimp only [dst]; omega))).trans a1,
            (hkc _ (by omega) (sp_not_mem_300 (by decide) (by omega))
              (Or.inl (by dsimp only [dst]; omega))).trans a2⟩
      · rw [Function.update_of_ne (sp_ne_of_not_mem (by decide) hn),
          hkc x hx (sp_not_mem_sub (by decide) hn) (by dsimp only [dst]; omega)]
        exact hkp x hx hn hrg)
    (by simpa [Nat.add_assoc] using hrem)
  exact ⟨wm', rem', he, by simpa [Nat.add_assoc] using hr, hw', hP.1, hP.2⟩

private lemma sp_initFG_supLoop {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (planPtr basePtr numND numΓ nE supPtr wdArr arcInPtr rem : ℕ)
    (hPl300 : 300 ≤ planPtr) (hPlSup : planPtr + 11 ≤ arcInPtr + 3 * numND)
    (hB300 : 300 ≤ basePtr) (hBSup : basePtr + s1OffNE < arcInPtr + 3 * numND)
    (hSp300 : 300 ≤ supPtr) (hSpSup : supPtr + 2 * (numΓ * nE) ≤ arcInPtr + 3 * numND)
    (hWd300 : 300 ≤ wdArr) (hWdSup : wdArr + numΓ * nE ≤ arcInPtr + 3 * numND)
    (hnE_half : nE < 2 ^ (w - 1)) (hA'_half : numND + numΓ * nE < 2 ^ (w - 1))
    (hEnd_w : arcInPtr + 3 * (numND + numΓ * nE) < 2 ^ w)
    (hwm : ∀ x, wm x < 2 ^ w) (hPl : wm dvPlanPtr = planPtr) (hTbl : wm dvTblPtr = basePtr)
    (hNG : wm (planPtr + 1) = numΓ) (hNND : wm (planPtr + 2) = numND)
    (hSPP : wm (planPtr + 10) = supPtr) (hNE : wm (basePtr + s1OffNE) = nE)
    (hS2 : wm dvS2Ptr = arcInPtr) (hWA : wm dvSubstWdArr = wdArr)
    (hrem : 66 * w + 402 + numΓ * nE * (264 * w + 1974) ≤ rem) :
    let supCntE := eMul (eLoad (eAdd (eV dvPlanPtr) (eC 1)))
      (eLoad (eAdd (eV dvTblPtr) (eC s1OffNE)))
    let body := mSeqList
      [ hAssign dvTmp2 (eAdd (eLoad (eAdd (eV dvPlanPtr) (eC 10))) (eMul (eC 2) (eV dvI))),
        hStoreTriple (eAdd (eV dvS2Ptr)
            (eMul (eC 3) (eAdd (eLoad (eAdd (eV dvPlanPtr) (eC 2))) (eV dvI))))
          (eLoad (eV dvTmp2)) (eLoad (eAdd (eV dvTmp2) (eC 1)))
          (eLoad (eAdd (eV dvSubstWdArr) (eV dvI))) ]
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hForRange dvI dvIBnd (eC 0) supCntE body) wm om rem =
        some (wm', om, rem') ∧
      SpRem rem (66 * w + 402 + numΓ * nE * (264 * w + 1974)) rem' ∧ (∀ x, wm' x < 2 ^ w) ∧
      (∀ k : Fin (numΓ * nE),
        wm' (arcInPtr + 3 * numND + 3 * k.val) = wm (supPtr + 2 * k.val) ∧
        wm' (arcInPtr + 3 * numND + 3 * k.val + 1) = wm (supPtr + 2 * k.val + 1) ∧
        wm' (arcInPtr + 3 * numND + 3 * k.val + 2) = wm (wdArr + k.val)) ∧
      (∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd, dvTmp2] →
        (x < arcInPtr + 3 * numND ∨ arcInPtr + 3 * (numND + numΓ * nE) ≤ x) → wm' x = wm x) := by
  intro supCntE body
  let supArr := arcInPtr + 3 * numND
  let supCnt := numΓ * nE
  let P : ℕ → (ℕ → ℕ) → Prop := fun m wm' =>
    (∀ k : Fin m,
      wm' (supArr + 3 * k.val) = wm (supPtr + 2 * k.val) ∧
      wm' (supArr + 3 * k.val + 1) = wm (supPtr + 2 * k.val + 1) ∧
      wm' (supArr + 3 * k.val + 2) = wm (wdArr + k.val)) ∧
    (∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd, dvTmp2] →
      (x < supArr ∨ supArr + 3 * supCnt ≤ x) → wm' x = wm x)
  obtain ⟨wm', rem', he, hr, hw', hP⟩ := sp_for0 (R := R) (A := A) (u := u) (Dc := Dc) hw
    dvI dvIBnd (by decide) (by decide) (by decide) supCntE body
    66 402 (264 * w + 1800) (by decide) (by decide) (by decide) wm om rem supCnt hwm
    (by dsimp only [supCnt]; omega)
    (fun w1 hf => sp_ev_mul
      (sp_ev_load_c ((hf _ (by decide) (by decide)).trans hPl) (by omega) (by omega)
        ((hf _ (by omega) (sp_300_ne (by omega) (by decide))).trans hNG))
      (sp_ev_load_c ((hf _ (by decide) (by decide)).trans hTbl) (by omega) (by omega)
        ((hf _ (by omega) (sp_300_ne (by omega) (by decide))).trans hNE))
      (by omega) hnE_half)
    P
    (fun _ w1 w2 hf ⟨ho, hk⟩ => ⟨fun k => by
        obtain ⟨a0, a1, a2⟩ := ho k
        exact ⟨(hf _ (by omega)).symm.trans a0, (hf _ (by omega)).symm.trans a1,
          (hf _ (by omega)).symm.trans a2⟩,
      fun x hx hn hrg => (hf x hx).symm.trans (hk x hx hn hrg)⟩)
    (fun _ hf => ⟨fun k => Fin.elim0 k, fun x hx hn _ =>
      hf x hx (sp_ne_of_not_mem (by decide) hn) (sp_ne_of_not_mem (by decide) hn)⟩)
    (fun k wm' om' rem' hk hik hbk ⟨ho, hkp⟩ hwm' hrem' => by
      have hk_lt : k < numΓ * nE := hk
      have hk_half : k < 2 ^ (w - 1) := by omega
      have hndk_half : numND + k < 2 ^ (w - 1) := by omega
      let row := supPtr + 2 * k
      let dst := supArr + 3 * k
      have hlo : ∀ x, 300 ≤ x → x < supArr → wm' x = wm x := fun x hx1 hx2 =>
        hkp x (by omega) (sp_not_mem_300 (by decide) hx1) (Or.inl hx2)
      have hpl' : wm' dvPlanPtr = planPtr :=
        (hkp _ (by decide) (by decide) (Or.inl (sp_lt_300 (by decide) (by omega)))).trans hPl
      have hs2' : wm' dvS2Ptr = arcInPtr :=
        (hkp _ (by decide) (by decide) (Or.inl (sp_lt_300 (by decide) (by omega)))).trans hS2
      have hwa' : wm' dvSubstWdArr = wdArr :=
        (hkp _ (by decide) (by decide) (Or.inl (sp_lt_300 (by decide) (by omega)))).trans hWA
      obtain ⟨wa, ra, ea, hra, hwa, va, fa⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
        (om := om') hw dvTmp2
        (eAdd (eLoad (eAdd (eV dvPlanPtr) (eC 10))) (eMul (eC 2) (eV dvI))) 66 294 rem'
        (by decide) (by decide) (by decide) hwm'
        (sp_ev_add (sp_ev_load_c hpl' (by omega) (by omega)
            ((hlo _ (by omega) (by omega)).trans hSPP))
          (sp_ev_cmul hw (by decide) hik hk_half (by omega)) (by omega))
        (sp_need0 hrem' (by decide) (by decide))
      have ha_lo : ∀ x, 300 ≤ x → x < supArr → wa x = wm x := fun x hx1 hx2 =>
        (fa x (by omega) (sp_300_ne hx1 (by decide))).trans (hlo x hx1 hx2)
      obtain ⟨wb, rb, eb, hrb, _, b0, b1, b2, fb⟩ := sp_triple (R := R) (A := A) (u := u)
        (Dc := Dc) (om := om') hw
        (eAdd (eV dvS2Ptr) (eMul (eC 3) (eAdd (eLoad (eAdd (eV dvPlanPtr) (eC 2))) (eV dvI))))
        (eLoad (eV dvTmp2)) (eLoad (eAdd (eV dvTmp2) (eC 1)))
        (eLoad (eAdd (eV dvSubstWdArr) (eV dvI)))
        198 1506 ra dst (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        hwa (by dsimp only [dst, supArr]; omega) (by dsimp only [dst, supArr]; omega)
        (fun w'' hf => by
          have hfs : ∀ s, 32 ≤ s → s < 300 → w'' s = wa s := fun s h1 h2 =>
            hf s h1 (Or.inl (by dsimp only [dst, supArr]; omega))
          have hfm : ∀ x, 300 ≤ x → x < supArr → w'' x = wm x := fun x h1 h2 =>
            (hf x (by omega) (Or.inl (by dsimp only [dst, supArr]; omega))).trans (ha_lo x h1 h2)
          have ht2'' := (hfs dvTmp2 (by decide) (by decide)).trans va
          have hi'' := (hfs dvI (by decide) (by decide)).trans
            ((fa _ (by decide) (by decide)).trans hik)
          have hpl'' := (hfs dvPlanPtr (by decide) (by decide)).trans
            ((fa _ (by decide) (by decide)).trans hpl')
          have hs2'' := (hfs dvS2Ptr (by decide) (by decide)).trans
            ((fa _ (by decide) (by decide)).trans hs2')
          have hwa'' := (hfs dvSubstWdArr (by decide) (by decide)).trans
            ((fa _ (by decide) (by decide)).trans hwa')
          refine ⟨sp_ev_eq dst (sp_ev_add (sp_ev_v hs2'')
              (sp_ev_mul (sp_ev_c9 hw (by decide))
                (sp_ev_add (sp_ev_load_c hpl'' (by omega) (by omega)
                    ((hfm _ (by omega) (by omega)).trans hNND))
                  (sp_ev_v hi'') (by omega)) (by omega) hndk_half) (by omega))
              (by dsimp only [dst, supArr]; omega),
            sp_ev_load_v ht2'' (by omega) (hfm row (by omega) (by omega)),
            sp_ev_load_c ht2'' (by omega) (by omega) (hfm (row + 1) (by omega) (by omega)),
            sp_ev_load (sp_ev_add (sp_ev_v hwa'') (sp_ev_v hi'') (by omega))
              (by omega) (hfm (wdArr + k) (by omega) (by omega))⟩)
        (sp_need hrem' hra (by decide) (by decide))
      have hkb : ∀ x, 32 ≤ x → x ≠ dvTmp2 → (x < dst ∨ dst + 3 ≤ x) → wb x = wm' x :=
        fun x hx ht hr => (fb x hx hr).trans (fa x hx ht)
      refine ⟨wb, rb, sp_seq hw hwm' ea eb,
        sp_rem_out (sp_rem_lin_le (sp_rem_lin hra hrb) (by decide) (by decide)),
        (hkb dvI (by decide) (by decide) (Or.inl (sp_lt_300 (by decide) (by omega)))).trans hik,
        (hkb dvIBnd (by decide) (by decide) (Or.inl (sp_lt_300 (by decide) (by omega)))).trans hbk,
        fun j => ?_, fun x hx hn hrg => ?_⟩
      · rw [Function.update_of_ne (sp_300_ne (by omega) (by decide)),
          Function.update_of_ne (sp_300_ne (by omega) (by decide)),
          Function.update_of_ne (sp_300_ne (by omega) (by decide))]
        by_cases hjk : j.val = k
        · rw [hjk]; exact ⟨b0, b1, b2⟩
        · obtain ⟨a0, a1, a2⟩ := ho ⟨j.val, by omega⟩
          exact ⟨(hkb _ (by omega) (sp_300_ne (by omega) (by decide))
              (Or.inl (by dsimp only [dst]; omega))).trans a0,
            (hkb _ (by omega) (sp_300_ne (by omega) (by decide))
              (Or.inl (by dsimp only [dst]; omega))).trans a1,
            (hkb _ (by omega) (sp_300_ne (by omega) (by decide))
              (Or.inl (by dsimp only [dst]; omega))).trans a2⟩
      · rw [Function.update_of_ne (sp_ne_of_not_mem (by decide) hn),
          hkb x hx (sp_ne_of_not_mem (by decide) hn) (by dsimp only [dst]; omega)]
        exact hkp x hx hn hrg)
    (by simpa [supCnt, Nat.add_assoc] using hrem)
  exact ⟨wm', rem', he, by simpa [supCnt, Nat.add_assoc] using hr, hw', hP.1,
    fun x hx hn hrg => hP.2 x hx hn (by dsimp only [supArr, supCnt]; omega)⟩

private lemma sp_initFG_epi {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (planPtr basePtr numV numND numΓ nE s0 s1 s2 rem : ℕ)
    (hPl300 : 300 ≤ planPtr) (hPl_w : planPtr + 2 < 2 ^ w)
    (hB300 : 300 ≤ basePtr) (hB_w : basePtr + s1OffNE < 2 ^ w)
    (hnE_half : nE < 2 ^ (w - 1)) (hA'_half : numND + numΓ * nE < 2 ^ (w - 1))
    (hFg_w : s2 + 3 * (numND + numΓ * nE) < 2 ^ w)
    (hwm : ∀ x, wm x < 2 ^ w) (hPl : wm dvPlanPtr = planPtr) (hTbl : wm dvTblPtr = basePtr)
    (hNV : wm planPtr = numV) (hNG : wm (planPtr + 1) = numΓ)
    (hNND : wm (planPtr + 2) = numND) (hNE : wm (basePtr + s1OffNE) = nE)
    (hS0 : wm dvS0Ptr = s0) (hS1 : wm dvS1Ptr = s1) (hS2 : wm dvS2Ptr = s2)
    (hrem : 198 * w + 1338 ≤ rem) :
    let numND_E := eLoad (eAdd (eV dvPlanPtr) (eC 2))
    let supCnt_E := eMul (eLoad (eAdd (eV dvPlanPtr) (eC 1)))
      (eLoad (eAdd (eV dvTblPtr) (eC s1OffNE)))
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mSeqList
        [ hAssign dvHeap (eAdd (eV dvS2Ptr) (eMul (eC 3) (eAdd numND_E supCnt_E))),
          hAssign dvP2 (eLoad (eV dvPlanPtr)),
          hAssign dvTmpD (eAdd numND_E supCnt_E),
          hAssign dvWorkA (eV dvS0Ptr),
          hAssign dvWorkB (eV dvS1Ptr),
          hAssign dvWorkC (eV dvS2Ptr) ]) wm om rem = some (wm', om, rem') ∧
      SpRem rem (198 * w + 1338) rem' ∧ (∀ x, wm' x < 2 ^ w) ∧
      wm' dvHeap = s2 + 3 * (numND + numΓ * nE) ∧ wm' dvP2 = numV ∧
      wm' dvTmpD = numND + numΓ * nE ∧ wm' dvWorkA = s0 ∧ wm' dvWorkB = s1 ∧ wm' dvWorkC = s2 ∧
      (∀ x, 32 ≤ x → x ∉ [dvHeap, dvP2, dvTmpD, dvWorkA, dvWorkB, dvWorkC] → wm' x = wm x) := by
  intro numND_E supCnt_E
  have hna_ev : ∀ w', w' dvPlanPtr = planPtr → w' dvTblPtr = basePtr →
      w' (planPtr + 1) = numΓ → w' (planPtr + 2) = numND → w' (basePtr + s1OffNE) = nE →
      SpEv w R A Dc w' (eAdd numND_E supCnt_E) (numND + numΓ * nE) :=
    fun _ hp ht hg hd he => sp_ev_add (sp_ev_load_c hp (by omega) hPl_w hd)
      (sp_ev_mul (sp_ev_load_c hp (by omega) (by omega) hg)
        (sp_ev_load_c ht (by omega) hB_w he) (by omega) hnE_half) (by omega)
  obtain ⟨w1, r1, e1, hr1, hw1, v1, f1⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvHeap (eAdd (eV dvS2Ptr) (eMul (eC 3) (eAdd numND_E supCnt_E))) 132 636 rem
    (by decide) (by decide) (by decide) hwm
    (sp_ev_add (sp_ev_v hS2) (sp_ev_mul (sp_ev_c9 hw (by decide))
      (hna_ev wm hPl hTbl hNG hNND hNE) (by omega) hA'_half) hFg_w)
    (sp_need0 hrem (by decide) (by decide))
  obtain ⟨w2, r2, e2, hr2, hw2, v2, f2⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvP2 (eLoad (eV dvPlanPtr)) 0 78 r1 (by decide) (by decide) (by decide) hw1
    (sp_ev_load_v ((f1 _ (by decide) (by decide)).trans hPl) (by omega)
      ((f1 _ (by omega) (sp_300_ne hPl300 (by decide))).trans hNV))
    (sp_need hrem hr1 (by decide) (by decide))
  have hr12 := sp_rem_lin hr1 hr2
  have h2m : ∀ x, 300 ≤ x → w2 x = wm x := fun x hx =>
    (f2 x (by omega) (sp_300_ne hx (by decide))).trans (f1 x (by omega) (sp_300_ne hx (by decide)))
  obtain ⟨w3, r3, e3, hr3, hw3, v3, f3⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvTmpD (eAdd numND_E supCnt_E) 66 480 r2 (by decide) (by decide) (by decide) hw2
    (hna_ev w2 ((f2 _ (by decide) (by decide)).trans ((f1 _ (by decide) (by decide)).trans hPl))
      ((f2 _ (by decide) (by decide)).trans ((f1 _ (by decide) (by decide)).trans hTbl))
      ((h2m _ (by omega)).trans hNG) ((h2m _ (by omega)).trans hNND)
      ((h2m _ (by omega)).trans hNE)) (sp_need hrem hr12 (by decide) (by decide))
  have hr13 := sp_rem_lin hr12 hr3
  obtain ⟨w4, r4, e4, hr4, hw4, v4, f4⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvWorkA (eV dvS0Ptr) 0 48 r3 (by decide) (by decide) (by decide) hw3
    (sp_ev_v ((f3 _ (by decide) (by decide)).trans ((f2 _ (by decide) (by decide)).trans
      ((f1 _ (by decide) (by decide)).trans hS0)))) (sp_need hrem hr13 (by decide) (by decide))
  have hr14 := sp_rem_lin hr13 hr4
  obtain ⟨w5, r5, e5, hr5, hw5, v5, f5⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvWorkB (eV dvS1Ptr) 0 48 r4 (by decide) (by decide) (by decide) hw4
    (sp_ev_v ((f4 _ (by decide) (by decide)).trans ((f3 _ (by decide) (by decide)).trans
      ((f2 _ (by decide) (by decide)).trans ((f1 _ (by decide) (by decide)).trans hS1)))))
    (sp_need hrem hr14 (by decide) (by decide))
  have hr15 := sp_rem_lin hr14 hr5
  obtain ⟨w6, r6, e6, hr6, hw6, v6, f6⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvWorkC (eV dvS2Ptr) 0 48 r5 (by decide) (by decide) (by decide) hw5
    (sp_ev_v ((f5 _ (by decide) (by decide)).trans ((f4 _ (by decide) (by decide)).trans
      ((f3 _ (by decide) (by decide)).trans ((f2 _ (by decide) (by decide)).trans
        ((f1 _ (by decide) (by decide)).trans hS2))))))
    (sp_need hrem hr15 (by decide) (by decide))
  refine ⟨w6, r6, sp_seq hw hwm e1 (sp_seq hw hw1 e2 (sp_seq hw hw2 e3
      (sp_seq hw hw3 e4 (sp_seq hw hw4 e5 e6)))),
    sp_rem_lin_le (sp_rem_lin hr15 hr6) (by decide) (by decide), hw6,
    (f6 _ (by decide) (by decide)).trans ((f5 _ (by decide) (by decide)).trans
      ((f4 _ (by decide) (by decide)).trans ((f3 _ (by decide) (by decide)).trans
        ((f2 _ (by decide) (by decide)).trans v1)))),
    (f6 _ (by decide) (by decide)).trans ((f5 _ (by decide) (by decide)).trans
      ((f4 _ (by decide) (by decide)).trans ((f3 _ (by decide) (by decide)).trans v2))),
    (f6 _ (by decide) (by decide)).trans ((f5 _ (by decide) (by decide)).trans
      ((f4 _ (by decide) (by decide)).trans v3)),
    (f6 _ (by decide) (by decide)).trans ((f5 _ (by decide) (by decide)).trans v4),
    (f6 _ (by decide) (by decide)).trans v5, v6, fun x hx hn => ?_⟩
  rw [f6 x hx (sp_ne_of_not_mem (by decide) hn), f5 x hx (sp_ne_of_not_mem (by decide) hn),
    f4 x hx (sp_ne_of_not_mem (by decide) hn), f3 x hx (sp_ne_of_not_mem (by decide) hn),
    f2 x hx (sp_ne_of_not_mem (by decide) hn), f1 x hx (sp_ne_of_not_mem (by decide) hn)]

private lemma sp_initFG_cost_le (numV numND numΓ nE maxDeg w : ℕ) :
    (132 * w + 660) + (156 + numV * (330 * w + 1734)) + 138 +
      (216 + numND * (330 * w + 1794)) + (66 * w + 402 + numΓ * nE * (264 * w + 1974)) +
      (198 * w + 1338) + buildFGFromListsCost numV (numND + numΓ * nE) maxDeg w ≤
      buildSubstInitFGCost numV numND numΓ nE maxDeg w := by
  have h1 : numV * (330 * w + 1734) ≤ numV * (400 * w + 2400) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : numND * (330 * w + 1794) ≤ numND * (400 * w + 2400) :=
    Nat.mul_le_mul_left _ (by omega)
  have h3 : numΓ * nE * (264 * w + 1974) ≤ numΓ * nE * (350 * w + 2600) :=
    Nat.mul_le_mul_left _ (by omega)
  dsimp only [buildSubstInitFGCost]
  omega

private lemma sp_initFG_rem7 {r0 r1 r2 r3 r4 r5 r6 r7 c1 c2 c3 c4 c5 c6 c7 tot : ℕ}
    (ht : c1 + c2 + c3 + c4 + c5 + c6 + c7 ≤ tot)
    (h1 : r0 - c1 ≤ r1) (h2 : r1 - c2 ≤ r2) (h3 : r2 - c3 ≤ r3) (h4 : r3 - c4 ≤ r4)
    (h5 : r4 - c5 ≤ r5) (h6 : r5 - c6 ≤ r6) (h7 : r6 - c7 ≤ r7) : r0 - tot ≤ r7 := by omega

private lemma sp_initFG_assoc7 {c1 c2 c3 c4 c5 c6 c7 r : ℕ}
    (h : c1 + c2 + c3 + c4 + c5 + c6 + c7 ≤ r) :
    c1 + (c2 + (c3 + (c4 + (c5 + (c6 + c7))))) ≤ r := by omega

private lemma sp_map_append_len {α β γ : Type*} (f : α → γ) (g : β → γ)
    (l1 : List α) (l2 : List β) : (l1.map f ++ l2.map g).length = l1.length + l2.length := by
  simp

private lemma sp_subst_outSlots_get {sh : FGShape} (S : CanonSlots sh)
    {L : LocalRealization} (P : FGState.DemandPlacement sh.dummy L) (ι : L.Idx)
    (supOut : ∀ p, List {e : L.E ι // P.site (L.supSrc ι e) = p})
    (supOut_nd : ∀ p, (supOut p).Nodup) (supOut_mem : ∀ p e, e ∈ supOut p)
    (supIn : ∀ p, List {e : L.E ι // P.site (L.supDst ι e) = p})
    (supIn_nd : ∀ p, (supIn p).Nodup) (supIn_mem : ∀ p e, e ∈ supIn p)
    {γ : Type*} (f : (sh.substShape P ι).Arc → γ) (p : sh.Pos) (j : ℕ)
    (hj1 : j < ((substNonDemOutList S P p).map (fun e => f (.inl e.1)) ++
      (supOut p).map (fun e => f (.inr e.1))).length)
    (hj2 : j < (substNonDemOutList S P p).length + (supOut p).length) :
    ((substNonDemOutList S P p).map (fun e => f (.inl e.1)) ++
      (supOut p).map (fun e => f (.inr e.1)))[j]'hj1 =
      f ((S.subst P ι supOut supOut_nd supOut_mem supIn supIn_nd supIn_mem).outSlots
        p ⟨j, hj2⟩).1 := by
  have hstep :
      ((S.subst P ι supOut supOut_nd supOut_mem supIn supIn_nd supIn_mem).outSlots
        p ⟨j, hj2⟩).1 =
        (Sum.elim
          (fun e : {e : P.NonDem // sh.src e.1 = p} =>
            (⟨.inl e.1, e.2⟩ : {e // (sh.substShape P ι).src e = p}))
          (fun e : {e : L.E ι // P.site (L.supSrc ι e) = p} => ⟨.inr e.1, e.2⟩)
          (Sum.map
            (fun i : Fin (substNonDemOutList S P p).length =>
              (substNonDemOutList S P p)[i.val]'i.isLt)
            (fun i : Fin (supOut p).length => (supOut p)[i.val]'i.isLt)
            (finSumFinEquiv.symm (⟨j, hj2⟩ :
              Fin ((substNonDemOutList S P p).length + (supOut p).length))))).1 := rfl
  rw [hstep, finSumFinEquiv_symm_mk hj2]
  by_cases hm : j < (substNonDemOutList S P p).length
  · rw [dif_pos hm, List.getElem_append_left (by rw [List.length_map]; exact hm),
      List.getElem_map, Sum.map_inl, Sum.elim_inl]
  · rw [dif_neg hm,
      List.getElem_append_right (by rw [List.length_map]; exact Nat.le_of_not_lt hm),
      List.getElem_map, Sum.map_inr, Sum.elim_inr]
    simp only [List.length_map]

private lemma sp_subst_inSlots_get {sh : FGShape} (S : CanonSlots sh)
    {L : LocalRealization} (P : FGState.DemandPlacement sh.dummy L) (ι : L.Idx)
    (supOut : ∀ p, List {e : L.E ι // P.site (L.supSrc ι e) = p})
    (supOut_nd : ∀ p, (supOut p).Nodup) (supOut_mem : ∀ p e, e ∈ supOut p)
    (supIn : ∀ p, List {e : L.E ι // P.site (L.supDst ι e) = p})
    (supIn_nd : ∀ p, (supIn p).Nodup) (supIn_mem : ∀ p e, e ∈ supIn p)
    {γ : Type*} (f : (sh.substShape P ι).Arc → γ) (p : sh.Pos) (j : ℕ)
    (hj1 : j < ((substNonDemInList S P p).map (fun e => f (.inl e.1)) ++
      (supIn p).map (fun e => f (.inr e.1))).length)
    (hj2 : j < (substNonDemInList S P p).length + (supIn p).length) :
    ((substNonDemInList S P p).map (fun e => f (.inl e.1)) ++
      (supIn p).map (fun e => f (.inr e.1)))[j]'hj1 =
      f ((S.subst P ι supOut supOut_nd supOut_mem supIn supIn_nd supIn_mem).inSlots
        p ⟨j, hj2⟩).1 := by
  have hstep :
      ((S.subst P ι supOut supOut_nd supOut_mem supIn supIn_nd supIn_mem).inSlots
        p ⟨j, hj2⟩).1 =
        (Sum.elim
          (fun e : {e : P.NonDem // sh.dst e.1 = p} =>
            (⟨.inl e.1, e.2⟩ : {e // (sh.substShape P ι).dst e = p}))
          (fun e : {e : L.E ι // P.site (L.supDst ι e) = p} => ⟨.inr e.1, e.2⟩)
          (Sum.map
            (fun i : Fin (substNonDemInList S P p).length =>
              (substNonDemInList S P p)[i.val]'i.isLt)
            (fun i : Fin (supIn p).length => (supIn p)[i.val]'i.isLt)
            (finSumFinEquiv.symm (⟨j, hj2⟩ :
              Fin ((substNonDemInList S P p).length + (supIn p).length))))).1 := rfl
  rw [hstep, finSumFinEquiv_symm_mk hj2]
  by_cases hm : j < (substNonDemInList S P p).length
  · rw [dif_pos hm, List.getElem_append_left (by rw [List.length_map]; exact hm),
      List.getElem_map, Sum.map_inl, Sum.elim_inl]
  · rw [dif_neg hm,
      List.getElem_append_right (by rw [List.length_map]; exact Nat.le_of_not_lt hm),
      List.getElem_map, Sum.map_inr, Sum.elim_inr]
    simp only [List.length_map]

lemma evalMemStmt_hBuildSubstInitFG {N : WireNetworkSpec} {H' : ℝ}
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
    {numV numA numND : ℕ} (cV : Fin numV ≃ sh.Pos) (cA : Fin numA ≃ sh.Arc)
    (cND : Fin numND ≃ P.NonDem)
    {bBitsS bBitsE maxDeg maxArgs : ℕ}
    {libOff basePtr planPtr planEnd oldFgPtr oldHpLo oldHpHi wdArr hp1 : ℕ}
    {wm om : ℕ → ℕ}
    (hSP : SubstPlanMem wm planPtr planEnd S_rn E cΓ a S P supOut supOut_nd supOut_mem
      supIn supIn_nd supIn_mem demU demU_nd demU_mem demW demW_nd demW_mem sites cV cA cND
      bBitsS bBitsE maxDeg maxArgs)
    (hFG : FGMem wm oldFgPtr S cV cA oldHpLo oldHpHi)
    (hS1 : S1MemOK S_rn E libOff basePtr wm)
    (hBase300 : 300 ≤ basePtr)
    (hBase1 : basePtr + (s1StaticWords S_rn E libOff basePtr).length ≤ hp1)
    (h300_lo : 300 ≤ oldHpLo) (_hLoHi : oldHpLo ≤ oldHpHi) (hOldHp1 : oldHpHi ≤ hp1)
    (hPlHp1 : planEnd ≤ hp1)
    (h300_wd : 300 ≤ wdArr) (hWdHp1 : wdArr + numΓ * Fintype.card N.E ≤ hp1)
    (hWdEq : ∀ (γ : Fin numΓ) (e : Fin (Fintype.card N.E)),
      wm (wdArr + γ.val * Fintype.card N.E + e.val) =
        (ι (cΓ γ)).1.1 + (ι (cΓ γ)).1.2 ((eIdx N).symm e))
    (hTbl : wm dvTblPtr = basePtr) (hPl : wm dvPlanPtr = planPtr)
    (hCF : wm dvCurFg = oldFgPtr) (hWA : wm dvSubstWdArr = wdArr) (hHp : wm dvHeap = hp1)
    (hMaxDeg : ∀ w',
      (S.subst P ι supOut supOut_nd supOut_mem supIn supIn_nd supIn_mem).outDeg w' ≤ maxDeg ∧
      (S.subst P ι supOut supOut_nd supOut_mem supIn supIn_nd supIn_mem).inDeg w' ≤ maxDeg)
    (hnE_half : Fintype.card N.E < 2 ^ (w - 1))
    (hNumV_half : numV < 2 ^ (w - 1)) (hNumA_half : numA < 2 ^ (w - 1))
    (hNumA'_half : 3 * (numND + numΓ * Fintype.card N.E) < 2 ^ (w - 1))
    (hMaxDeg_half : maxDeg < 2 ^ (w - 1))
    (hBits_w : ∀ k : Fin numV,
      (S.subst P ι supOut supOut_nd supOut_mem supIn supIn_nd supIn_mem).nBits (cV k) < 2 ^ w)
    (hHpEnd : hp1 + 4 * numV + 3 * (numND + numΓ * Fintype.card N.E) +
      (4 + 6 * numV + 5 * (numND + numΓ * Fintype.card N.E) + 4 * numV * maxDeg) < 2 ^ w)
    (hwm : ∀ x, wm x < 2 ^ w)
    {rem : ℕ} (hrem : buildSubstInitFGCost numV numND numΓ (Fintype.card N.E) maxDeg w ≤ rem) :
    let nE := Fintype.card N.E
    let numA' := numND + numΓ * nE
    let cA' := substArcEquiv (N := N) cND cΓ
    let S' := S.subst P ι supOut supOut_nd supOut_mem supIn supIn_nd supIn_mem
    let fgPtr := hp1 + 4 * numV + 3 * numA'
    let nBitsP := fgPtr + 4 + 5 * numV + 3 * numA'
    let naoP := nBitsP + numV
    ∃ wm' rem',
      evalMemStmt w R A u Dc hBuildSubstInitFG wm om rem = some (wm', om, rem') ∧
      rem - buildSubstInitFGCost numV numND numΓ nE maxDeg w ≤ rem' ∧
      wm' dvTmpFg = fgPtr ∧ wm' dvWorkD = nBitsP ∧ wm' dvWorkE = naoP ∧
      naoP + 2 * numA' ≤ wm' dvHeap ∧
      wm' dvHeap ≤ naoP + 2 * numA' +
        ∑ k : Fin numV, 2 * (S'.outDeg (cV k) + S'.inDeg (cV k)) ∧
      FGMem wm' fgPtr S' cV cA' oldHpLo (wm' dvHeap) ∧
      (∀ k : Fin numV, wm' (nBitsP + k.val) = S'.nBits (cV k)) ∧
      (∀ e : Fin numA',
        (∃ (k0 : Fin numV) (j0 : Fin (S'.outDeg (cV k0))),
          (S'.outSlots (cV k0) j0).1 = cA' e ∧ wm' (naoP + 2 * e.val) = S'.outOff (cV k0) j0) ∧
        (∃ (k1 : Fin numV) (j1 : Fin (S'.inDeg (cV k1))),
          (S'.inSlots (cV k1) j1).1 = cA' e ∧
            wm' (naoP + 2 * e.val + 1) = S'.inOff (cV k1) j1)) ∧
      (∀ x, 32 ≤ x → x ∉ buildSubstInitFGClobs → (x < hp1 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro nE numA' cA' S' fgPtr nBitsP naoP
  have hrh := hSP.range_hdr
  have hrn := hSP.range_ndArcs
  have hrs : 300 ≤ wm (planPtr + 10) ∧ wm (planPtr + 10) + 2 * (numΓ * nE) ≤ planEnd :=
    hSP.range_supArcs
  have hrv := hSP.range_vertHdr
  have hWdHp1' : wdArr + numΓ * nE ≤ hp1 := hWdHp1
  have hNA'_h : 3 * numA' < 2 ^ (w - 1) := hNumA'_half
  have hHpEnd' : fgPtr + (4 + 6 * numV + 5 * numA' + 4 * numV * maxDeg) < 2 ^ w := hHpEnd
  rcases hFG with ⟨_, _, hfg_lo, hfg_v, hfg_a, hfg_hi, _, hfg_arcs⟩
  have hB_ne : basePtr + s1OffNE < hp1 := by
    have hl : s1HdrSize ≤ (s1StaticWords S_rn E libOff basePtr).length := by
      dsimp only [s1StaticWords]; rw [List.length_append, s1StaticHdr_length]
      exact Nat.le_add_right _ _
    exact sp_add_lt_of_le hBase1 (lt_of_lt_of_le (by decide : s1OffNE < s1HdrSize) hl)
  have hPl12 : planPtr + 12 ≤ hp1 := le_trans hrh.2 hPlHp1
  have hPl_d : ∀ d, d < 12 → planPtr + d < hp1 := fun d hd => sp_add_lt_of_le hPl12 hd
  have hPl_lt : planPtr < hp1 := by simpa using hPl_d 0 (by decide)
  have hhp1_300 : 300 ≤ hp1 := le_trans hrh.1 hPl_lt.le
  have hfg_w : fgPtr < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hHpEnd'
  have hfg_ge : hp1 ≤ fgPtr := sp_ge_add (Nat.le_add_right _ _)
  have hhp1_w : hp1 < 2 ^ w := lt_of_le_of_lt hfg_ge hfg_w
  let vhPtr := wm (planPtr + 11)
  let ndPtr := wm (planPtr + 9)
  let supPtr := wm (planPtr + 10)
  let aTblPtr := wm (oldFgPtr + 3)
  let arcInPtr := hp1 + 4 * numV
  have hhp_arc : hp1 ≤ arcInPtr := Nat.le_add_right _ _
  have harc_fg : arcInPtr ≤ fgPtr := Nat.le_add_right _ _
  have harc_w : arcInPtr < 2 ^ w := lt_of_le_of_lt harc_fg hfg_w
  have harc_300 : 300 ≤ arcInPtr := sp_ge_add hhp1_300
  have hsup_fg : arcInPtr + 3 * numND ≤ fgPtr :=
    Nat.add_le_add_left (Nat.mul_le_mul_left 3 (Nat.le_add_right _ _)) _
  have hvh_hp : vhPtr + 9 * numV ≤ hp1 := le_trans hrv.2 hPlHp1
  have hnd_hp : ndPtr + 3 * numND ≤ hp1 := le_trans hrn.2 hPlHp1
  have hsp_hp : supPtr + 2 * (numΓ * nE) ≤ hp1 := le_trans hrs.2 hPlHp1
  have hofg_300 : 300 ≤ oldFgPtr := le_trans h300_lo hfg_lo
  have hofg4_at : oldFgPtr + 4 ≤ aTblPtr := le_trans hfg_v (le_trans (Nat.le_add_right _ _) hfg_a)
  have hat_300 : 300 ≤ aTblPtr := le_trans (sp_ge_add hofg_300) hofg4_at
  have hat_hp : aTblPtr + 3 * numA ≤ hp1 := le_trans hfg_hi hOldHp1
  have hofg3_hp : oldFgPtr + 3 < hp1 :=
    sp_add_lt_of_le (le_trans hofg4_at (le_trans (Nat.le_add_right _ _) hat_hp)) (by decide)
  have hlo_hp1 : oldHpLo ≤ hp1 := le_trans hfg_lo (le_trans (Nat.le_add_right _ _) hofg3_hp.le)
  have hA'_half : numND + numΓ * nE < 2 ^ (w - 1) :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)) hNA'_h
  have hND_half : numND < 2 ^ (w - 1) := lt_of_le_of_lt (Nat.le_add_right _ _) hA'_half
  have hcost := sp_initFG_cost_le numV numND numΓ nE maxDeg w
  have hb0 := sp_initFG_assoc7 (le_trans hcost hrem)
  obtain ⟨w1, r1, e1, hr1, hw1, h1_s0, h1_s1, h1_s2, h1_s3, f1⟩ :=
    sp_initFG_pro (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw
      planPtr numV hp1 vhPtr rem hrh.1 (lt_trans (hPl_d 11 (by decide)) hhp1_w)
      hNumV_half harc_w hwm hHp hPl hSP.hdr_numV rfl (le_trans (Nat.le_add_right _ _) hb0)
  have hb1 := sp_rem_step hb0 hr1
  have h1_m : ∀ x, 300 ≤ x → w1 x = wm x := fun x hx =>
    f1 x (sp_32 hx) (sp_not_mem_300 (by decide) hx)
  obtain ⟨w2, r2, e2, hr2, hw2, h2_hdr, f2⟩ :=
    sp_initFG_vLoop (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw
      planPtr numV vhPtr hp1 r1 hrh.1 hPl_lt hrv.1 hvh_hp
      hNumV_half harc_w hw1
      ((f1 _ (by decide) (by decide)).trans hPl) ((h1_m _ hrh.1).trans hSP.hdr_numV)
      h1_s0 h1_s1 h1_s3 (le_trans (Nat.le_add_right _ _) hb1)
  have hb2 := sp_rem_step hb1 hr2
  have h2_lo : ∀ x, 300 ≤ x → x < hp1 → w2 x = wm x := fun x hx hl =>
    (f2 x (sp_32 hx) (sp_not_mem_300 (by decide) hx) (Or.inl hl)).trans (h1_m x hx)
  have h2_cf : w2 dvCurFg = oldFgPtr :=
    (f2 _ (by decide) (by decide) (Or.inl (sp_lt_300 (by decide) hhp1_300))).trans
      ((f1 _ (by decide) (by decide)).trans hCF)
  obtain ⟨w3, r3, e3, hr3, hw3, h3_t1, f3⟩ :=
    sp_assign (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw
      dvTmp1 (eLoad (eAdd (eV dvCurFg) (eC 3))) 0 138 r2 (by decide) (by decide) (by decide) hw2
      (sp_ev_load_c h2_cf (sp_32 hofg_300) (lt_trans hofg3_hp hhp1_w)
        (h2_lo _ (sp_ge_add hofg_300) hofg3_hp))
      (by simpa using le_trans (Nat.le_add_right _ _) hb2)
  have hr3' : SpRem r2 138 r3 := by simpa using hr3
  have hb3 := sp_rem_step hb2 hr3'
  have h3_lo : ∀ x, 300 ≤ x → x < hp1 → w3 x = wm x := fun x hx hl =>
    (f3 x (sp_32 hx) (sp_300_ne hx (by decide))).trans (h2_lo x hx hl)
  have h3_s2 : w3 dvS2Ptr = arcInPtr :=
    (f3 _ (by decide) (by decide)).trans
      ((f2 _ (by decide) (by decide) (Or.inl (sp_lt_300 (by decide) hhp1_300))).trans h1_s2)
  have h3_pl : w3 dvPlanPtr = planPtr :=
    (f3 _ (by decide) (by decide)).trans
      ((f2 _ (by decide) (by decide) (Or.inl (sp_lt_300 (by decide) hhp1_300))).trans
        ((f1 _ (by decide) (by decide)).trans hPl))
  have h3_oldLt : ∀ k : Fin numND, w3 (ndPtr + 3 * k.val + 2) < numA := fun k => by
    rw [h3_lo _ (sp_ge_add (sp_ge_add hrn.1)) (sp_idx_lt k.isLt (by decide : 2 < 3) hnd_hp)]
    rw [(hSP.ndArcs_eq k).2.2]; exact Fin.isLt _
  obtain ⟨w4, r4, e4, hr4, hw4, h4_nd, f4⟩ :=
    sp_initFG_ndLoop (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw
      planPtr numND numA ndPtr aTblPtr arcInPtr r3
      hrh.1 (le_trans (sp_add_le_of_le hPl12 (by decide)) hhp_arc)
      hrn.1 (le_trans hnd_hp hhp_arc) hat_300 (le_trans hat_hp hhp_arc)
      hND_half hNumA_half (lt_of_le_of_lt hsup_fg hfg_w) h3_oldLt hw3 h3_pl
      ((h3_lo _ (sp_ge_add hrh.1) (hPl_d 2 (by decide))).trans hSP.hdr_numND)
      (h3_lo _ (sp_ge_add hrh.1) (hPl_d 9 (by decide))) h3_s2 h3_t1
      (le_trans (Nat.le_add_right _ _) hb3)
  have hb4 := sp_rem_step hb3 hr4
  have h4_lo : ∀ x, 300 ≤ x → x < hp1 → w4 x = wm x := fun x hx hl =>
    (f4 x (sp_32 hx) (sp_not_mem_300 (by decide) hx)
      (Or.inl (lt_of_lt_of_le hl hhp_arc))).trans (h3_lo x hx hl)
  have h4_s : ∀ s, 32 ≤ s → s < 300 → s ∉ [dvI, dvIBnd, dvTmp2, dvTmp3] → w4 s = w3 s :=
    fun s h1 h2 hn => f4 s h1 hn (Or.inl (sp_lt_300 h2 harc_300))
  have h4_tbl : w4 dvTblPtr = basePtr :=
    (h4_s _ (by decide) (by decide) (by decide)).trans
      ((f3 _ (by decide) (by decide)).trans
        ((f2 _ (by decide) (by decide) (Or.inl (sp_lt_300 (by decide) hhp1_300))).trans
          ((f1 _ (by decide) (by decide)).trans hTbl)))
  have h4_wa : w4 dvSubstWdArr = wdArr :=
    (h4_s _ (by decide) (by decide) (by decide)).trans
      ((f3 _ (by decide) (by decide)).trans
        ((f2 _ (by decide) (by decide) (Or.inl (sp_lt_300 (by decide) hhp1_300))).trans
          ((f1 _ (by decide) (by decide)).trans hWA)))
  have hhp_sup : hp1 ≤ arcInPtr + 3 * numND := sp_ge_add hhp_arc
  obtain ⟨w5, r5, e5, hr5, hw5, h5_sup, f5⟩ :=
    sp_initFG_supLoop (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw
      planPtr basePtr numND numΓ nE supPtr wdArr arcInPtr r4
      hrh.1 (le_trans (sp_add_le_of_le hPl12 (by decide)) hhp_sup)
      hBase300 (lt_of_lt_of_le hB_ne hhp_sup)
      hrs.1 (le_trans hsp_hp hhp_sup) h300_wd (le_trans hWdHp1' hhp_sup)
      hnE_half hA'_half hfg_w hw4
      ((h4_s _ (by decide) (by decide) (by decide)).trans h3_pl) h4_tbl
      ((h4_lo _ (sp_ge_add hrh.1) (hPl_d 1 (by decide))).trans hSP.hdr_numG)
      ((h4_lo _ (sp_ge_add hrh.1) (hPl_d 2 (by decide))).trans hSP.hdr_numND)
      (h4_lo _ (sp_ge_add hrh.1) (hPl_d 10 (by decide)))
      ((h4_lo _ (sp_ge_add hBase300) hB_ne).trans hS1.hdr_nE)
      ((h4_s _ (by decide) (by decide) (by decide)).trans h3_s2) h4_wa
      (le_trans (Nat.le_add_right _ _) hb4)
  have hb5 := sp_rem_step hb4 hr5
  have h5_lo : ∀ x, 300 ≤ x → x < hp1 → w5 x = wm x := fun x hx hl =>
    (f5 x (sp_32 hx) (sp_not_mem_300 (by decide) hx)
      (Or.inl (lt_of_lt_of_le hl hhp_sup))).trans (h4_lo x hx hl)
  have h5_s : ∀ s, 32 ≤ s → s < 300 → s ∉ [dvI, dvIBnd, dvTmp2] → w5 s = w4 s :=
    fun s h1 h2 hn => f5 s h1 hn (Or.inl (sp_lt_300 h2 (sp_ge_add harc_300)))
  have h5_s0 : w5 dvS0Ptr = hp1 :=
    (h5_s _ (by decide) (by decide) (by decide)).trans
      ((h4_s _ (by decide) (by decide) (by decide)).trans
        ((f3 _ (by decide) (by decide)).trans
          ((f2 _ (by decide) (by decide) (Or.inl (sp_lt_300 (by decide) hhp1_300))).trans h1_s0)))
  have h5_s1 : w5 dvS1Ptr = hp1 + 2 * numV :=
    (h5_s _ (by decide) (by decide) (by decide)).trans
      ((h4_s _ (by decide) (by decide) (by decide)).trans
        ((f3 _ (by decide) (by decide)).trans
          ((f2 _ (by decide) (by decide) (Or.inl (sp_lt_300 (by decide) hhp1_300))).trans h1_s1)))
  have h5_s2 : w5 dvS2Ptr = arcInPtr :=
    (h5_s _ (by decide) (by decide) (by decide)).trans
      ((h4_s _ (by decide) (by decide) (by decide)).trans h3_s2)
  obtain ⟨w6, r6, e6, hr6, hw6, h6_hp, h6_p2, h6_td, h6_wa, h6_wb, h6_wc, f6⟩ :=
    sp_initFG_epi (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw
      planPtr basePtr numV numND numΓ nE hp1 (hp1 + 2 * numV) arcInPtr r5
      hrh.1 (lt_trans (hPl_d 2 (by decide)) hhp1_w) hBase300 (lt_trans hB_ne hhp1_w)
      hnE_half hA'_half hfg_w hw5
      ((h5_s _ (by decide) (by decide) (by decide)).trans
        ((h4_s _ (by decide) (by decide) (by decide)).trans h3_pl))
      ((h5_s _ (by decide) (by decide) (by decide)).trans h4_tbl)
      ((h5_lo _ hrh.1 hPl_lt).trans hSP.hdr_numV)
      ((h5_lo _ (sp_ge_add hrh.1) (hPl_d 1 (by decide))).trans hSP.hdr_numG)
      ((h5_lo _ (sp_ge_add hrh.1) (hPl_d 2 (by decide))).trans hSP.hdr_numND)
      ((h5_lo _ (sp_ge_add hBase300) hB_ne).trans hS1.hdr_nE)
      h5_s0 h5_s1 h5_s2 (le_trans (Nat.le_add_right _ _) hb5)
  have hb6 := sp_rem_step hb5 hr6
  have h6_m : ∀ x, 300 ≤ x → w6 x = w5 x := fun x hx =>
    f6 x (sp_32 hx) (sp_not_mem_300 (by decide) hx)
  have h6_keep : ∀ x, 32 ≤ x → x ∉ buildSubstInitFGClobs → (x < hp1 ∨ fgPtr ≤ x) →
      w6 x = wm x := fun x hx hn hrg => by
    rw [f6 x hx (sp_not_mem_sub (by decide) hn),
      f5 x hx (sp_not_mem_sub (by decide) hn) (sp_rg_sub hhp_sup le_rfl hrg),
      f4 x hx (sp_not_mem_sub (by decide) hn) (sp_rg_sub hhp_arc hsup_fg hrg),
      f3 x hx (sp_ne_of_not_mem (by decide) hn),
      f2 x hx (sp_not_mem_sub (by decide) hn) (sp_rg_sub le_rfl harc_fg hrg),
      f1 x hx (sp_not_mem_sub (by decide) hn)]
  have h6_hdr : ∀ x, hp1 ≤ x → x < arcInPtr → w6 x = w2 x := fun x hx1 hx2 => by
    have hx3 : 300 ≤ x := le_trans hhp1_300 hx1
    rw [h6_m x hx3,
      f5 x (sp_32 hx3) (sp_not_mem_300 (by decide) hx3)
        (Or.inl (lt_of_lt_of_le hx2 (Nat.le_add_right _ _))),
      f4 x (sp_32 hx3) (sp_not_mem_300 (by decide) hx3) (Or.inl hx2),
      f3 x (sp_32 hx3) (sp_300_ne hx3 (by decide))]
  have hih_arc : hp1 + 2 * numV + 2 * numV ≤ arcInPtr := by
    dsimp only [arcInPtr]; rw [Nat.add_assoc, ← Nat.add_mul]
  have hoh_arc : hp1 + 2 * numV ≤ arcInPtr := le_trans (Nat.le_add_right _ _) hih_arc
  let outListPtrs : Fin numV → ℕ := fun k => wm (vhPtr + 9 * k.val + 1)
  let inListPtrs : Fin numV → ℕ := fun k => wm (vhPtr + 9 * k.val + 3)
  have h6_oh : ∀ k : Fin numV, w6 (hp1 + 2 * k.val) = outListPtrs k ∧
      w6 (hp1 + 2 * k.val + 1) = S'.outDeg (cV k) := fun k => by
    obtain ⟨o0, o1, _, _⟩ := h2_hdr k
    rw [h6_hdr _ (Nat.le_add_right _ _) (sp_idx_lt0 k.isLt (by decide) hoh_arc),
      h6_hdr _ (sp_ge_add (Nat.le_add_right _ _)) (sp_idx_lt k.isLt (by decide : 1 < 2) hoh_arc),
      o0, o1, h1_m _ (sp_ge_add (sp_ge_add hrv.1)), h1_m _ (sp_ge_add hrv.1)]
    refine ⟨rfl, ?_⟩
    exact (hSP.vert_ok k).1.trans (sp_map_append_len _ _ _ _)
  have h6_ih : ∀ k : Fin numV, w6 (hp1 + 2 * numV + 2 * k.val) = inListPtrs k ∧
      w6 (hp1 + 2 * numV + 2 * k.val + 1) = S'.inDeg (cV k) := fun k => by
    obtain ⟨_, _, i0, i1⟩ := h2_hdr k
    rw [h6_hdr _ (sp_ge_add (Nat.le_add_right _ _)) (sp_idx_lt0 k.isLt (by decide) hih_arc),
      h6_hdr _ (sp_ge_add (sp_ge_add (Nat.le_add_right _ _)))
        (sp_idx_lt k.isLt (by decide : 1 < 2) hih_arc),
      i0, i1, h1_m _ (sp_ge_add (sp_ge_add hrv.1)), h1_m _ (sp_ge_add (sp_ge_add hrv.1))]
    refine ⟨rfl, ?_⟩
    exact (hSP.vert_ok k).2.2.2.2.1.trans (sp_map_append_len _ _ _ _)
  have h6_ol : ∀ k : Fin numV, 0 < S'.outDeg (cV k) →
      300 ≤ outListPtrs k ∧ outListPtrs k + S'.outDeg (cV k) ≤ fgPtr ∧
      ∀ j : Fin (S'.outDeg (cV k)),
        w6 (outListPtrs k + j.val) = (cA'.symm (S'.outSlots (cV k) j).1).val := fun k _ => by
    obtain ⟨_, v1, v2, v3, _⟩ := hSP.vert_ok k
    let oL := (substNonDemOutList S P (cV k)).map (fun e => cA'.symm (.inl e.1)) ++
      (supOut (cV k)).map (fun e => cA'.symm (.inr e.1))
    have hlen : S'.outDeg (cV k) = oL.length := (sp_map_append_len _ _ _ _).symm
    have hv1 : 300 ≤ outListPtrs k := v1
    have hv2 : outListPtrs k + oL.length ≤ planEnd := v2
    refine ⟨hv1, by rw [hlen]; exact le_trans hv2 (le_trans hPlHp1 hfg_ge), fun j => ?_⟩
    have hj : j.val < oL.length := hlen ▸ j.isLt
    rw [h6_m _ (sp_ge_add hv1),
      h5_lo _ (sp_ge_add hv1) (sp_add_lt_of_le (le_trans hv2 hPlHp1) hj)]
    have hv3 : wm (outListPtrs k + j.val) = (oL[j.val]'hj).val := v3 ⟨j.val, hj⟩
    rw [hv3]
    exact congrArg Fin.val (sp_subst_outSlots_get S P ι supOut supOut_nd supOut_mem
      supIn supIn_nd supIn_mem cA'.symm (cV k) j.val hj j.isLt)
  have h6_il : ∀ k : Fin numV, 0 < S'.inDeg (cV k) →
      300 ≤ inListPtrs k ∧ inListPtrs k + S'.inDeg (cV k) ≤ fgPtr ∧
      ∀ j : Fin (S'.inDeg (cV k)),
        w6 (inListPtrs k + j.val) = (cA'.symm (S'.inSlots (cV k) j).1).val := fun k _ => by
    obtain ⟨_, _, _, _, _, v5, v6, v7, _⟩ := hSP.vert_ok k
    let iL := (substNonDemInList S P (cV k)).map (fun e => cA'.symm (.inl e.1)) ++
      (supIn (cV k)).map (fun e => cA'.symm (.inr e.1))
    have hlen : S'.inDeg (cV k) = iL.length := (sp_map_append_len _ _ _ _).symm
    have hv5 : 300 ≤ inListPtrs k := v5
    have hv6 : inListPtrs k + iL.length ≤ planEnd := v6
    refine ⟨hv5, by rw [hlen]; exact le_trans hv6 (le_trans hPlHp1 hfg_ge), fun j => ?_⟩
    have hj : j.val < iL.length := hlen ▸ j.isLt
    rw [h6_m _ (sp_ge_add hv5),
      h5_lo _ (sp_ge_add hv5) (sp_add_lt_of_le (le_trans hv6 hPlHp1) hj)]
    have hv7 : wm (inListPtrs k + j.val) = (iL[j.val]'hj).val := v7 ⟨j.val, hj⟩
    rw [hv7]
    exact congrArg Fin.val (sp_subst_inSlots_get S P ι supOut supOut_nd supOut_mem
      supIn supIn_nd supIn_mem cA'.symm (cV k) j.val hj j.isLt)
  have h6_ai : ∀ aIdx : Fin numA',
      w6 (arcInPtr + 3 * aIdx.val) = (cV.symm ((sh.substShape P ι).src (cA' aIdx))).val ∧
      w6 (arcInPtr + 3 * aIdx.val + 1) = (cV.symm ((sh.substShape P ι).dst (cA' aIdx))).val ∧
      w6 (arcInPtr + 3 * aIdx.val + 2) = (sh.substShape P ι).b (cA' aIdx) := fun aIdx => by
    by_cases hlt : aIdx.val < numND
    · have h4eq : ∀ d, d < 3 → w6 (arcInPtr + 3 * aIdx.val + d) =
          w4 (arcInPtr + 3 * aIdx.val + d) := fun d hd => by
        have hx3 : 300 ≤ arcInPtr + 3 * aIdx.val + d := sp_ge_add (sp_ge_add harc_300)
        rw [h6_m _ hx3, f5 _ (sp_32 hx3) (sp_not_mem_300 (by decide) hx3)
          (Or.inl (sp_idx_lt hlt hd le_rfl))]
      obtain ⟨a0, a1, a2⟩ := h4_nd ⟨aIdx.val, hlt⟩
      have hnd := hSP.ndArcs_eq ⟨aIdx.val, hlt⟩
      have h3r0 : w3 (ndPtr + 3 * aIdx.val) = wm (ndPtr + 3 * aIdx.val) :=
        h3_lo _ (sp_ge_add hrn.1) (sp_idx_lt0 hlt (by decide) hnd_hp)
      have h3r1 : w3 (ndPtr + 3 * aIdx.val + 1) = wm (ndPtr + 3 * aIdx.val + 1) :=
        h3_lo _ (sp_ge_add (sp_ge_add hrn.1)) (sp_idx_lt hlt (by decide : 1 < 3) hnd_hp)
      have h3r2 : w3 (ndPtr + 3 * aIdx.val + 2) = (cA.symm (cND ⟨aIdx.val, hlt⟩).1).val :=
        (h3_lo _ (sp_ge_add (sp_ge_add hrn.1))
          (sp_idx_lt hlt (by decide : 2 < 3) hnd_hp)).trans hnd.2.2
      have hold_lt : (cA.symm (cND ⟨aIdx.val, hlt⟩).1).val < numA := Fin.isLt _
      have hfb := (hfg_arcs (cA.symm (cND ⟨aIdx.val, hlt⟩).1)).2.2
      dsimp only at hfb; rw [Equiv.apply_symm_apply] at hfb
      have h3b : w3 (aTblPtr + 3 * (cA.symm (cND ⟨aIdx.val, hlt⟩).1).val + 2) =
          sh.b (cND ⟨aIdx.val, hlt⟩).1 :=
        (h3_lo _ (sp_ge_add (sp_ge_add hat_300))
          (sp_idx_lt hold_lt (by decide : 2 < 3) hat_hp)).trans hfb
      have hcA : cA' aIdx = .inl (cND ⟨aIdx.val, hlt⟩) := substArcEquiv_apply_lt cND cΓ aIdx hlt
      rw [hcA]
      refine ⟨Eq.trans (by simpa using h4eq 0 (by decide)) (a0.trans (h3r0.trans hnd.1)),
        (h4eq 1 (by decide)).trans (a1.trans (h3r1.trans hnd.2.1)),
        (h4eq 2 (by decide)).trans (a2.trans (by rw [h3r2]; exact h3b))⟩
    · have hge : numND ≤ aIdx.val := Nat.le_of_not_lt hlt
      let q := aIdx.val - numND
      have hq : q < numΓ * nE := Nat.sub_lt_left_of_lt_add hge aIdx.isLt
      have hnE_pos : 0 < nE := Nat.pos_of_ne_zero fun h => by
        rw [h, Nat.mul_zero] at hq; exact Nat.not_lt_zero _ hq
      let γ : Fin numΓ := ⟨q / nE, sp_div_lt hq⟩
      let e : Fin nE := ⟨q % nE, Nat.mod_lt q hnE_pos⟩
      have hqe : γ.val * nE + e.val = q := Nat.div_add_mod' q nE
      have harc : arcInPtr + 3 * aIdx.val = arcInPtr + 3 * numND + 3 * q := by
        rw [Nat.add_assoc arcInPtr, ← Nat.mul_add, Nat.add_sub_of_le hge]
      obtain ⟨s0, s1, s2⟩ := h5_sup ⟨q, hq⟩
      have hsp := hSP.supArcs_eq γ e
      have hwd := hWdEq γ e
      change wm (supPtr + 2 * (γ.val * nE + e.val)) = _ ∧
        wm (supPtr + 2 * (γ.val * nE + e.val) + 1) = _ at hsp
      change wm (wdArr + γ.val * nE + e.val) = _ at hwd
      rw [hqe] at hsp
      rw [Nat.add_assoc, hqe] at hwd
      have hcA : cA' aIdx = .inr ⟨cΓ γ, (eIdx N).symm e⟩ :=
        substArcEquiv_apply_ge cND cΓ aIdx hge
      rw [hcA, harc, h6_m _ (sp_ge_add (sp_ge_add harc_300)),
        h6_m _ (sp_ge_add (sp_ge_add (sp_ge_add harc_300))),
        h6_m _ (sp_ge_add (sp_ge_add (sp_ge_add harc_300))), s0, s1, s2,
        h4_lo _ (sp_ge_add hrs.1) (sp_idx_lt0 hq (by decide) hsp_hp),
        h4_lo _ (sp_ge_add (sp_ge_add hrs.1)) (sp_idx_lt hq (by decide : 1 < 2) hsp_hp),
        h4_lo _ (sp_ge_add h300_wd) (sp_add_lt_of_le hWdHp1' hq)]
      exact ⟨hsp.1, hsp.2, hwd⟩
  have hsum_deg : ∑ k : Fin numV, 2 * (S'.outDeg (cV k) + S'.inDeg (cV k)) ≤
      4 * numV * maxDeg := by
    calc ∑ k : Fin numV, 2 * (S'.outDeg (cV k) + S'.inDeg (cV k))
        ≤ ∑ _ : Fin numV, 2 * (maxDeg + maxDeg) := Finset.sum_le_sum fun k _ => by
          have hm : S'.outDeg (cV k) ≤ maxDeg ∧ S'.inDeg (cV k) ≤ maxDeg := hMaxDeg (cV k)
          exact Nat.mul_le_mul_left 2 (Nat.add_le_add hm.1 hm.2)
      _ = 4 * numV * maxDeg := by simp; ring
  have hfg_end : fgPtr + 4 + 5 * numV + 3 * numA' + numV + 2 * numA' +
      ∑ k : Fin numV, 2 * (S'.outDeg (cV k) + S'.inDeg (cV k)) < 2 ^ w := by
    have h1 : fgPtr + 4 + 5 * numV + 3 * numA' + numV + 2 * numA' + 4 * numV * maxDeg =
        fgPtr + (4 + 6 * numV + 5 * numA' + 4 * numV * maxDeg) := by ring
    exact lt_of_le_of_lt (Nat.add_le_add_left hsum_deg _) (h1 ▸ hHpEnd')
  obtain ⟨w7, r7, e7, hr7, h7_tfg, h7_wd, h7_we, h7_lo, h7_hi, h7_fg, h7_nb, h7_nao, f7⟩ :=
    evalMemStmt_hBuildFGFromLists (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r6)
      hw S' cV cA' hw6 hp1 (hp1 + 2 * numV) arcInPtr oldHpLo fgPtr maxDeg outListPtrs inListPtrs
      h300_lo (le_trans hlo_hp1 hfg_ge)
      hhp1_300 (le_trans hoh_arc harc_fg) (sp_ge_add hhp1_300) (le_trans hih_arc harc_fg)
      harc_300 le_rfl
      h6_oh h6_ol h6_ih h6_il h6_ai hMaxDeg hMaxDeg_half hNumV_half hNA'_h
      hfg_end hBits_w h6_p2 h6_td h6_wa h6_wb h6_wc h6_hp hb6
  have e67 := sp_mSeq_append hw _ [hBuildFGFromLists]
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hw5 e6 e7
  have e27 := sp_seq hw hw1 e2 (sp_seq hw hw2 e3 (sp_seq hw hw3 e4 (sp_seq hw hw4 e5 e67)))
  have hev_all : evalMemStmt w R A u Dc hBuildSubstInitFG wm om rem = some (w7, om, r7) :=
    sp_mSeq_append hw _ _ (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hwm e1 e27
  refine ⟨w7, r7, hev_all,
    sp_initFG_rem7 hcost hr1 hr2 hr3' hr4 hr5 hr6 hr7,
    h7_tfg, h7_wd, h7_we, h7_lo, h7_hi, h7_fg, h7_nb, h7_nao, fun x hx hn hrg => ?_⟩
  have hfg_le_hp : fgPtr ≤ w7 dvHeap :=
    le_trans (sp_ge_add (sp_ge_add (sp_ge_add (sp_ge_add (Nat.le_add_right _ _))))) h7_lo
  exact (f7 x hx (sp_not_mem_sub (by decide) hn)
    (hrg.imp (fun h => lt_of_lt_of_le h hfg_ge) id)).trans
    (h6_keep x hx hn (hrg.imp id (fun h => le_trans hfg_le_hp h)))

/-! ##### `subst_nao_out`, `subst_nao_in`, and `evalMemStmt_hBuildSubstDesc_preCount` -/

lemma subst_nao_out {sh : FGShape} (S : CanonSlots sh)
    {L : LocalRealization} (P : FGState.DemandPlacement sh.dummy L) (ι : L.Idx)
    (supOut : ∀ p, List {e : L.E ι // P.site (L.supSrc ι e) = p})
    (supOut_nd : ∀ p, (supOut p).Nodup) (supOut_mem : ∀ p e, e ∈ supOut p)
    (supIn : ∀ p, List {e : L.E ι // P.site (L.supDst ι e) = p})
    (supIn_nd : ∀ p, (supIn p).Nodup) (supIn_mem : ∀ p e, e ∈ supIn p)
    {numV numA' : ℕ} (cV : Fin numV ≃ sh.Pos) (cA' : Fin numA' ≃ (sh.substShape P ι).Arc)
    (wm : ℕ → ℕ) (naoP : ℕ)
    (hNAO : ∀ e : Fin numA',
      ∃ (k0 : Fin numV) (j0 : Fin ((S.subst P ι supOut supOut_nd supOut_mem
          supIn supIn_nd supIn_mem).outDeg (cV k0))),
        ((S.subst P ι supOut supOut_nd supOut_mem supIn supIn_nd supIn_mem).outSlots
          (cV k0) j0).1 = cA' e ∧
        wm (naoP + 2 * e.val) = (S.subst P ι supOut supOut_nd supOut_mem
          supIn supIn_nd supIn_mem).outOff (cV k0) j0)
    (p : sh.Pos) (arc : (sh.substShape P ι).Arc)
    (hsrc : (sh.substShape P ι).src arc = p) :
    let S' := S.subst P ι supOut supOut_nd supOut_mem supIn supIn_nd supIn_mem
    wm (naoP + 2 * (cA'.symm arc).val) = S'.outOff p ((S'.outSlots p).symm ⟨arc, hsrc⟩) := by
  intro S'
  obtain ⟨k0, j0, ha0, ho0⟩ := hNAO (cA'.symm arc)
  rw [Equiv.apply_symm_apply] at ha0
  have hpk : cV k0 = p := by
    have h1 := (S'.outSlots (cV k0) j0).2
    change (sh.substShape P ι).src (S'.outSlots (cV k0) j0).1 = cV k0 at h1
    rw [ha0, hsrc] at h1
    exact h1.symm
  subst hpk
  have hj0 : j0 = (S'.outSlots (cV k0)).symm ⟨arc, hsrc⟩ :=
    (S'.outSlots (cV k0)).injective (by
      apply Subtype.ext
      rw [ha0]
      exact (congrArg Subtype.val ((S'.outSlots (cV k0)).apply_symm_apply ⟨arc, hsrc⟩)).symm)
  rw [ho0, hj0]

lemma subst_nao_in {sh : FGShape} (S : CanonSlots sh)
    {L : LocalRealization} (P : FGState.DemandPlacement sh.dummy L) (ι : L.Idx)
    (supOut : ∀ p, List {e : L.E ι // P.site (L.supSrc ι e) = p})
    (supOut_nd : ∀ p, (supOut p).Nodup) (supOut_mem : ∀ p e, e ∈ supOut p)
    (supIn : ∀ p, List {e : L.E ι // P.site (L.supDst ι e) = p})
    (supIn_nd : ∀ p, (supIn p).Nodup) (supIn_mem : ∀ p e, e ∈ supIn p)
    {numV numA' : ℕ} (cV : Fin numV ≃ sh.Pos) (cA' : Fin numA' ≃ (sh.substShape P ι).Arc)
    (wm : ℕ → ℕ) (naoP : ℕ)
    (hNAO : ∀ e : Fin numA',
      ∃ (k1 : Fin numV) (j1 : Fin ((S.subst P ι supOut supOut_nd supOut_mem
          supIn supIn_nd supIn_mem).inDeg (cV k1))),
        ((S.subst P ι supOut supOut_nd supOut_mem supIn supIn_nd supIn_mem).inSlots
          (cV k1) j1).1 = cA' e ∧
        wm (naoP + 2 * e.val + 1) = (S.subst P ι supOut supOut_nd supOut_mem
          supIn supIn_nd supIn_mem).inOff (cV k1) j1)
    (p : sh.Pos) (arc : (sh.substShape P ι).Arc)
    (hdst : (sh.substShape P ι).dst arc = p) :
    let S' := S.subst P ι supOut supOut_nd supOut_mem supIn supIn_nd supIn_mem
    wm (naoP + 2 * (cA'.symm arc).val + 1) = S'.inOff p ((S'.inSlots p).symm ⟨arc, hdst⟩) := by
  intro S'
  obtain ⟨k1, j1, ha1, ho1⟩ := hNAO (cA'.symm arc)
  rw [Equiv.apply_symm_apply] at ha1
  have hpk : cV k1 = p := by
    have h1 := (S'.inSlots (cV k1) j1).2
    change (sh.substShape P ι).dst (S'.inSlots (cV k1) j1).1 = cV k1 at h1
    rw [ha1, hdst] at h1
    exact h1.symm
  subst hpk
  have hj1 : j1 = (S'.inSlots (cV k1)).symm ⟨arc, hdst⟩ :=
    (S'.inSlots (cV k1)).injective (by
      apply Subtype.ext
      rw [ha1]
      exact (congrArg Subtype.val ((S'.inSlots (cV k1)).apply_symm_apply ⟨arc, hdst⟩)).symm)
  rw [ho1, hj1]

private lemma sp_preCount_loop {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (siteArr progArr nS numΓ nV rem : ℕ) (f : Fin nS → ℕ)
    (hSA300 : 300 ≤ siteArr) (hSA_w : siteArr + 7 * nS ≤ 2 ^ w)
    (hPA300 : 300 ≤ progArr) (hPA_w : progArr + 4 * (numΓ * nV) < 2 ^ w)
    (hnS_half : nS < 2 ^ (w - 1)) (hgnV_half : numΓ * nV < 2 ^ (w - 1))
    (hnV_half : nV < 2 ^ (w - 1))
    (hRow : ∀ s : Fin nS,
      wm (siteArr + 7 * s.val) < numΓ ∧
      wm (siteArr + 7 * s.val + 1) < nV ∧
      wm (siteArr + 7 * s.val + 2) + wm (siteArr + 7 * s.val + 4) +
        wm (progArr + 4 * (wm (siteArr + 7 * s.val) * nV + wm (siteArr + 7 * s.val + 1)) + 3) =
        f s)
    (hSum_w : (∑ s : Fin nS, f s) < 2 ^ w)
    (hwm : ∀ x, wm x < 2 ^ w) (hSPtr : wm dvSubstSitePtr = siteArr)
    (hAux2 : wm dvAux2 = nS) (hPA : wm dvSubstProgArr = progArr)
    (hS5 : wm dvS5Ptr = nV) (hAux0 : wm dvAux0 = 0)
    (hrem : 126 + nS * (198 * w + 1500) ≤ rem) :
    let body := mSeqList
      [ hAssign dvTmp1 (eAdd (eV dvSubstSitePtr) (eMul (eC 7) (eV dvI))),
        hAssign dvTmp2 (eLoad (eV dvTmp1)),
        hAssign dvTmp3 (eLoad (eAdd (eV dvTmp1) (eC 1))),
        hAssign dvTmp4 (eLoad (eAdd (eV dvSubstProgArr)
          (eAdd (eMul (eC 4) (eAdd (eMul (eV dvTmp2) (eV dvS5Ptr)) (eV dvTmp3))) (eC 3)))),
        hAssign dvAux0 (eAdd (eV dvAux0) (eAdd (eLoad (eAdd (eV dvTmp1) (eC 2)))
          (eAdd (eLoad (eAdd (eV dvTmp1) (eC 4))) (eV dvTmp4)))) ]
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hForRange dvI dvIBnd (eC 0) (eV dvAux2) body) wm om rem =
        some (wm', om, rem') ∧
      rem - (126 + nS * (198 * w + 1500)) ≤ rem' ∧
      wm' dvAux0 = ∑ s : Fin nS, f s ∧
      (∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvAux0] →
        wm' x = wm x) := by
  intro body
  let P : ℕ → (ℕ → ℕ) → Prop := fun m wm' =>
    ∃ hm : m ≤ nS,
      wm' dvAux0 = ∑ j : Fin m, f ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ ∧
      (∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvAux0] → wm' x = wm x)
  obtain ⟨wm', rem', he, hr, _, hP⟩ := sp_for0 (R := R) (A := A) (u := u) (Dc := Dc) hw
    dvI dvIBnd (by decide) (by decide) (by decide) (eV dvAux2) body
    0 126 (198 * w + 1326) (by decide) (by decide) (by decide) wm om rem nS hwm (by omega)
    (fun w1 hf => sp_ev_v ((hf _ (by decide) (by decide)).trans hAux2))
    P
    (fun _ w1 w2 hf ⟨hm, ha0, hk⟩ => ⟨hm, (hf _ (by decide)).symm.trans ha0,
      fun x hx hn => (hf x hx).symm.trans (hk x hx hn)⟩)
    (fun _ hf => ⟨Nat.zero_le _, by
        rw [hf dvAux0 (by decide) (by decide) (by decide), hAux0]; simp,
      fun x hx hn => hf x hx (sp_ne_of_not_mem (by decide) hn) (sp_ne_of_not_mem (by decide) hn)⟩)
    (fun k wm' om' rem' hk hik hbk ⟨_, ha0, hkp⟩ hwm' hrem' => by
      have hk_half : k < 2 ^ (w - 1) := lt_trans hk hnS_half
      let sRow := siteArr + 7 * k
      obtain ⟨hg_lt, hv_lt, hf_eq⟩ := hRow ⟨k, hk⟩
      have hgv_lt : wm sRow * nV + wm (sRow + 1) < numΓ * nV := sp_2d_lt hg_lt hv_lt
      have hgv_half : wm sRow * nV + wm (sRow + 1) < 2 ^ (w - 1) := lt_trans hgv_lt hgnV_half
      let pRow := progArr + 4 * (wm sRow * nV + wm (sRow + 1))
      have hm0 : ∀ x, 300 ≤ x → wm' x = wm x := fun x hx =>
        hkp x (sp_32 hx) (sp_not_mem_300 (by decide) hx)
      obtain ⟨wa, ra, ea, hra, hwa, va, fa⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
        (om := om') hw dvTmp1 (eAdd (eV dvSubstSitePtr) (eMul (eC 7) (eV dvI))) 66 204 rem'
        (by decide) (by decide) (by decide) hwm'
        (sp_ev_add_cmul hw (by decide) ((hkp _ (by decide) (by decide)).trans hSPtr)
          hik hk_half (by omega)) (sp_need0 hrem' (by decide) (by decide))
      obtain ⟨wb, rb, eb, hrb, hwb, vb, fb⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
        (om := om') hw dvTmp2 (eLoad (eV dvTmp1)) 0 78 ra (by decide) (by decide) (by decide) hwa
        (sp_ev_load_v va (by omega)
          ((fa _ (by omega) (sp_300_ne (by omega) (by decide))).trans (hm0 sRow (by omega))))
        (sp_need hrem' hra (by decide) (by decide))
      have hrab := sp_rem_lin hra hrb
      have hb_t1 : wb dvTmp1 = sRow := (fb _ (by decide) (by decide)).trans va
      obtain ⟨wc, rc, ec, hrc, hwc, vc, fc⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
        (om := om') hw dvTmp3 (eLoad (eAdd (eV dvTmp1) (eC 1))) 0 138 rb
        (by decide) (by decide) (by decide) hwb
        (sp_ev_load_c hb_t1 (by omega) (by dsimp only [sRow]; omega)
          ((fb _ (by omega) (sp_300_ne (by omega) (by decide))).trans
            ((fa _ (by omega) (sp_300_ne (by omega) (by decide))).trans
              (hm0 (sRow + 1) (by omega))))) (sp_need hrem' hrab (by decide) (by decide))
      have hrac := sp_rem_lin hrab hrc
      have hc_m : ∀ x, 300 ≤ x → wc x = wm x := fun x hx =>
        (fc x (sp_32 hx) (sp_300_ne hx (by decide))).trans
          ((fb x (sp_32 hx) (sp_300_ne hx (by decide))).trans
            ((fa x (sp_32 hx) (sp_300_ne hx (by decide))).trans (hm0 x hx)))
      have hc_pa : wc dvSubstProgArr = progArr :=
        (fc _ (by decide) (by decide)).trans ((fb _ (by decide) (by decide)).trans
          ((fa _ (by decide) (by decide)).trans ((hkp _ (by decide) (by decide)).trans hPA)))
      have hc_s5 : wc dvS5Ptr = nV :=
        (fc _ (by decide) (by decide)).trans ((fb _ (by decide) (by decide)).trans
          ((fa _ (by decide) (by decide)).trans ((hkp _ (by decide) (by decide)).trans hS5)))
      obtain ⟨wd, rd, ed, hrd, hwd, vd, fd⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
        (om := om') hw dvTmp4
        (eLoad (eAdd (eV dvSubstProgArr)
          (eAdd (eMul (eC 4) (eAdd (eMul (eV dvTmp2) (eV dvS5Ptr)) (eV dvTmp3))) (eC 3))))
        132 456 rc (by decide) (by decide) (by decide) hwc
        (sp_ev_load (sp_ev_eq (pRow + 3) (sp_ev_add (sp_ev_v hc_pa)
          (sp_ev_add (sp_ev_mul (sp_ev_c9 hw (by decide))
            (sp_ev_add (sp_ev_mul (sp_ev_v ((fc _ (by decide) (by decide)).trans vb))
                (sp_ev_v hc_s5) (by omega) hnV_half)
              (sp_ev_v vc) (by omega)) (by omega) hgv_half)
            (sp_ev_c9 hw (by decide)) (by omega)) (by omega)) (Nat.add_assoc _ _ _).symm)
          (by omega) (hc_m (pRow + 3) (by dsimp only [pRow]; omega)))
        (sp_need hrem' hrac (by decide) (by decide))
      have hrad := sp_rem_lin hrac hrd
      have hd_m : ∀ x, 300 ≤ x → wd x = wm x := fun x hx =>
        (fd x (sp_32 hx) (sp_300_ne hx (by decide))).trans (hc_m x hx)
      have hd_t1 : wd dvTmp1 = sRow :=
        (fd _ (by decide) (by decide)).trans ((fc _ (by decide) (by decide)).trans hb_t1)
      let acc := ∑ j : Fin k, f ⟨j.val, lt_trans j.isLt hk⟩
      have hd_a0 : wd dvAux0 = acc :=
        (fd _ (by decide) (by decide)).trans ((fc _ (by decide) (by decide)).trans
          ((fb _ (by decide) (by decide)).trans ((fa _ (by decide) (by decide)).trans ha0)))
      have hstep_sum := sp_fin_sum_succ f hk
      have hacc_lt : acc + f ⟨k, hk⟩ < 2 ^ w := by
        have hle := sp_fin_prefix_sum_le f (k + 1) hk
        rw [hstep_sum] at hle
        exact lt_of_le_of_lt hle hSum_w
      have hf_eq' : wm (sRow + 2) + (wm (sRow + 4) + wm (pRow + 3)) = f ⟨k, hk⟩ := by
        rw [← Nat.add_assoc]; exact hf_eq
      obtain ⟨we, re, ee, hre, _, ve, fe⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
        (om := om') hw dvAux0
        (eAdd (eV dvAux0) (eAdd (eLoad (eAdd (eV dvTmp1) (eC 2)))
          (eAdd (eLoad (eAdd (eV dvTmp1) (eC 4))) (eV dvTmp4))))
        0 426 rd (by decide) (by decide) (by decide) hwd
        (sp_ev_eq (acc + f ⟨k, hk⟩) (sp_ev_add (sp_ev_v hd_a0)
          (sp_ev_add (sp_ev_load_c hd_t1 (by omega) (by dsimp only [sRow]; omega)
              (hd_m (sRow + 2) (by omega)))
            (sp_ev_add (sp_ev_load_c hd_t1 (by omega) (by dsimp only [sRow]; omega)
                (hd_m (sRow + 4) (by omega)))
              (sp_ev_v vd) (by omega)) (by omega)) (by omega)) (by rw [hf_eq']))
        (sp_need hrem' hrad (by decide) (by decide))
      have hke : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvAux0] → we x = wm' x :=
        fun x hx hn => by
          rw [fe x hx (sp_ne_of_not_mem (by decide) hn), fd x hx (sp_ne_of_not_mem (by decide) hn),
            fc x hx (sp_ne_of_not_mem (by decide) hn), fb x hx (sp_ne_of_not_mem (by decide) hn),
            fa x hx (sp_ne_of_not_mem (by decide) hn)]
      refine ⟨we, re, sp_seq hw hwm' ea (sp_seq hw hwa eb (sp_seq hw hwb ec (sp_seq hw hwc ed ee))),
        sp_rem_out (sp_rem_lin_le (sp_rem_lin hrad hre) (by decide) (by decide)),
        (hke dvI (by decide) (by decide)).trans hik,
        (hke dvIBnd (by decide) (by decide)).trans hbk,
        ⟨hk, by rw [Function.update_of_ne (by decide), ve, hstep_sum], fun x hx hn => by
          rw [Function.update_of_ne (sp_ne_of_not_mem (by decide) hn),
            hke x hx (sp_not_mem_sub (by decide) hn)]
          exact hkp x hx hn⟩⟩)
    (by simpa [Nat.add_assoc] using hrem)
  exact ⟨wm', rem', he, sp_rem_out (by simpa [Nat.add_assoc] using hr), hP.2.1, hP.2.2⟩

lemma evalMemStmt_hBuildSubstDesc_preCount {N : WireNetworkSpec} {H' : ℝ}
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
    {bBitsS bBitsE maxDeg maxArgs libOff : ℕ}
    (lib : List TermCircuit) (libEq : ℕ)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLibS1 : ∀ i (hi : i < (compileLib (S1Inst.s1Lib E.P)).length),
      lib[libOff + i]? = some (compileLib (S1Inst.s1Lib E.P))[i])
    {planPtr planEnd progArr siteArr : ℕ} {wm om : ℕ → ℕ}
    (hSP : SubstPlanMem wm planPtr planEnd S_rn E cΓ a S P supOut supOut_nd supOut_mem
      supIn supIn_nd supIn_mem demU demU_nd demU_mem demW demW_nd demW_mem sites cV cA cND
      bBitsS bBitsE maxDeg maxArgs)
    (wIdx : Fin numV) (hPlEnd : planEnd ≤ 2 ^ w)
    (hnS_half : (sites (cV wIdx)).length < 2 ^ (w - 1))
    (hgnV_half : numΓ * Fintype.card N.V < 2 ^ (w - 1))
    (hnV_half : Fintype.card N.V < 2 ^ (w - 1))
    (h300_prog : 300 ≤ progArr)
    (hProgEnd : progArr + 4 * (numΓ * Fintype.card N.V) < 2 ^ w)
    (hProgOpsLen : ∀ (γ : Fin numΓ) (v₀ : Fin (Fintype.card N.V)),
      let K := (E.R (a (cΓ γ))).Kprog (ι (cΓ γ)).1 ((Fintype.equivFin N.V).symm v₀)
      wm (progArr + 4 * (γ.val * Fintype.card N.V + v₀.val) + 3) = K.ops.length)
    (hSiteArr : siteArr = wm (wm (planPtr + 11) + 9 * wIdx.val + 6))
    (hSPtr : wm dvSubstSitePtr = siteArr)
    (hAux2 : wm dvAux2 = (sites (cV wIdx)).length)
    (hPA : wm dvSubstProgArr = progArr)
    (hS5 : wm dvS5Ptr = Fintype.card N.V)
    (hAux0 : wm dvAux0 = 0)
    (hOps_lt : ((flatStep_subst S (fun γ => E.R (a γ))
      (fun γ v₀ ιγ => (E.R (a γ)).Kprog_trie ιγ v₀)
      P ι supOut supOut_nd supOut_mem supIn supIn_nd supIn_mem demU demU_nd demU_mem
      demW demW_nd demW_mem sites sites_nd sites_mem lib libEq libOff heqLib hLibOK
      hLibS1).pK (cV wIdx)).ops.length < 2 ^ w)
    (hwm : ∀ x, wm x < 2 ^ w)
    {rem : ℕ} (hrem : 126 + (sites (cV wIdx)).length * (198 * w + 1500) ≤ rem) :
    let St := flatStep_subst S (fun γ => E.R (a γ))
      (fun γ v₀ ιγ => (E.R (a γ)).Kprog_trie ιγ v₀)
      P ι supOut supOut_nd supOut_mem supIn supIn_nd supIn_mem demU demU_nd demU_mem
      demW demW_nd demW_mem sites sites_nd sites_mem lib libEq libOff heqLib hLibOK hLibS1
    let stmt := hForRange dvI dvIBnd (eC 0) (eV dvAux2) (mSeqList
      [ hAssign dvTmp1 (eAdd (eV dvSubstSitePtr) (eMul (eC 7) (eV dvI))),
        hAssign dvTmp2 (eLoad (eV dvTmp1)),
        hAssign dvTmp3 (eLoad (eAdd (eV dvTmp1) (eC 1))),
        hAssign dvTmp4 (eLoad (eAdd (eV dvSubstProgArr)
          (eAdd (eMul (eC 4) (eAdd (eMul (eV dvTmp2) (eV dvS5Ptr)) (eV dvTmp3))) (eC 3)))),
        hAssign dvAux0 (eAdd (eV dvAux0) (eAdd (eLoad (eAdd (eV dvTmp1) (eC 2)))
          (eAdd (eLoad (eAdd (eV dvTmp1) (eC 4))) (eV dvTmp4)))) ])
    ∃ wm' rem',
      evalMemStmt w R A u Dc stmt wm om rem = some (wm', om, rem') ∧
      rem - (126 + (sites (cV wIdx)).length * (198 * w + 1500)) ≤ rem' ∧
      wm' dvAux0 = (St.pK (cV wIdx)).ops.length ∧
      (∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvAux0] →
        wm' x = wm x) := by
  intro St stmt
  let p := cV wIdx
  let nS := (sites p).length
  let f : Fin nS → ℕ := fun sIdx =>
    let v := (sites p)[sIdx.val]'sIdx.isLt
    (incDemSrc N v.1.2).length + (incDemDst N v.1.2).length +
      ((incSupSrc N v.1.2).length + (incSupDst N v.1.2).length) +
      ((E.R (a v.1.1)).Kprog (ι v.1.1).1 v.1.2).ops.length
  have hOpsLen : (St.pK p).ops.length = ∑ sIdx : Fin nS, f sIdx := by
    have hfm : ∀ (g : Fin nS → List SymOp),
        (∀ i, (g i).length = f i) → ((List.finRange nS).flatMap g).length = ∑ i : Fin nS, f i := by
      intro g hg
      rw [List.length_flatMap, sp_sum_finRange]
      exact Finset.sum_congr rfl fun i _ => hg i
    refine hfm _ fun i => ?_
    simp only [f, List.length_append, List.length_map, segSliceMap_length, Nat.add_assoc]
    rfl
  obtain ⟨_, _, _, _, _, _, _, _, _, _, v10, v11, vs, _⟩ := hSP.vert_ok wIdx
  have hSA300 : 300 ≤ siteArr := hSiteArr ▸ v10
  have hSA_w : siteArr + 7 * nS ≤ 2 ^ w := le_trans (hSiteArr ▸ v11) hPlEnd
  have hRow : ∀ s : Fin nS,
      wm (siteArr + 7 * s.val) < numΓ ∧
      wm (siteArr + 7 * s.val + 1) < Fintype.card N.V ∧
      wm (siteArr + 7 * s.val + 2) + wm (siteArr + 7 * s.val + 4) +
        wm (progArr + 4 * (wm (siteArr + 7 * s.val) * Fintype.card N.V +
          wm (siteArr + 7 * s.val + 1)) + 3) = f s := fun s => by
    obtain ⟨s0, s1, s2, _, _, _, s6, _⟩ := vs s
    let v := (sites p)[s.val]'s.isLt
    have hs0 : wm (siteArr + 7 * s.val) = (cΓ.symm v.1.1).val := hSiteArr ▸ s0
    have hs1 : wm (siteArr + 7 * s.val + 1) = (Fintype.equivFin N.V v.1.2).val := hSiteArr ▸ s1
    have hs2 : wm (siteArr + 7 * s.val + 2) =
        (incDemSrc N v.1.2).length + (incDemDst N v.1.2).length := by
      rw [hSiteArr, s2]; simp [List.length_append, segSliceMap_length, v, p]
    have hs6 : wm (siteArr + 7 * s.val + 4) =
        (incSupSrc N v.1.2).length + (incSupDst N v.1.2).length := by
      rw [hSiteArr, s6]; simp [List.length_append, List.length_map, v, p]
    have hpl := hProgOpsLen (cΓ.symm v.1.1) (Fintype.equivFin N.V v.1.2)
    dsimp only at hpl
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at hpl
    exact ⟨hs0 ▸ Fin.isLt _, hs1 ▸ Fin.isLt _, by rw [hs0, hs1, hs2, hs6, hpl]⟩
  obtain ⟨wm', rem', he, hr, ha0, hfr⟩ :=
    sp_preCount_loop (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw
      siteArr progArr nS numΓ (Fintype.card N.V) rem f hSA300 hSA_w h300_prog hProgEnd
      hnS_half hgnV_half hnV_half hRow (hOpsLen ▸ hOps_lt) hwm hSPtr hAux2 hPA hS5 hAux0 hrem
  exact ⟨wm', rem', he, hr, ha0.trans hOpsLen.symm, hfr⟩

/-! ##### `hBuildSubstDesc` site sub-lemmas -/

private lemma sp_ev_add_vmul {w R A : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w) {s1 s2 c a i : ℕ}
    (hc : c < 256) (h1 : wm s1 = a) (h2 : wm s2 = i) (hlt : a + c * i < 2 ^ w) :
    SpEv w R A Dc wm (eAdd (eV s1) (eMul (eV s2) (eC c))) (a + c * i) := by
  have h512 := sp_512 hw
  have hhalf := sp_pow_half hw
  exact sp_ev_add (sp_ev_v h1)
    (sp_ev_eq (c * i) (sp_ev_mul (sp_ev_v h2) (sp_ev_c9 hw (by omega))
      (by rw [Nat.mul_comm]; omega) (by omega)) (Nat.mul_comm i c)) hlt

private lemma sp_symOpsMem_singleton {wm : ℕ → ℕ} {p lo hi : ℕ} {op : SymOp}
    (h : SymOpMem wm p op lo hi) : SymOpsMem wm p lo hi [op] := fun k => by
  have hk : k.val = 0 := Nat.lt_one_iff.mp k.isLt
  simpa [hk] using h

private lemma sp_take_succ {α : Type*} (l : List α) {k : ℕ} (hk : k < l.length) :
    l.take (k + 1) = l.take k ++ [l[k]'hk] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk]; rfl

private lemma sp_take_map_sum_le {α : Type*} (f : α → ℕ) (l : List α) (k : ℕ) :
    ((l.take k).map f).sum ≤ (l.map f).sum := by
  have h := congrArg (fun xs => (xs.map f).sum) (List.take_append_drop k l)
  rw [List.map_append, List.sum_append] at h
  omega

private lemma sp_clone_pre7 {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (srcPtr q count cktIdx nArgs srcArgs hpCur rem : ℕ)
    (hSrc300 : 300 ≤ srcPtr) (hSrc_w : srcPtr + 7 * q + 6 < 2 ^ w)
    (hHp_w : hpCur + 2 * nArgs < 2 ^ w)
    (hwm : ∀ x, wm x < 2 ^ w) (hSP : wm dvOpPtr = srcPtr) (hQ : wm dvQ = q)
    (hHp : wm dvHeap = hpCur)
    (hm1 : wm (srcPtr + 7 * q + 1) = count) (hm3 : wm (srcPtr + 7 * q + 3) = cktIdx)
    (hm5 : wm (srcPtr + 7 * q + 5) = nArgs) (hm6 : wm (srcPtr + 7 * q + 6) = srcArgs)
    (hrem : 132 * w + 1008 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mSeqList
        [ hAssign dvOpX (eAdd (eV dvOpPtr) (eMul (eV dvQ) (eC 7))),
          hAssign dvTmp1 (eLoad (eAdd (eV dvOpX) (eC 1))),
          hAssign dvOpCkt (eLoad (eAdd (eV dvOpX) (eC 3))),
          hAssign dvOpNArgs (eLoad (eAdd (eV dvOpX) (eC 5))),
          hAssign dvOpArgs (eLoad (eAdd (eV dvOpX) (eC 6))),
          hAssign dvNewArgs (eV dvHeap),
          hAssign dvHeap (eAdd (eV dvHeap) (eMul (eV dvOpNArgs) (eC 2))) ]) wm om rem =
        some (wm', om, rem') ∧
      SpRem rem (132 * w + 1008) rem' ∧ (∀ x, wm' x < 2 ^ w) ∧
      wm' dvTmp1 = count ∧ wm' dvOpCkt = cktIdx ∧ wm' dvOpNArgs = nArgs ∧
      wm' dvOpArgs = srcArgs ∧ wm' dvNewArgs = hpCur ∧ wm' dvHeap = hpCur + 2 * nArgs ∧
      (∀ x, 32 ≤ x → x ∉ [dvOpX, dvTmp1, dvOpCkt, dvOpNArgs, dvOpArgs, dvNewArgs, dvHeap] →
        wm' x = wm x) := by
  let row := srcPtr + 7 * q
  obtain ⟨w1, r1, e1, hr1, hw1, v1, f1⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvOpX (eAdd (eV dvOpPtr) (eMul (eV dvQ) (eC 7))) 66 204 rem
    (by decide) (by decide) (by decide) hwm
    (sp_ev_add_vmul hw (by decide) hSP hQ (by omega)) (sp_need0 hrem (by decide) (by decide))
  have h1m : ∀ x, 300 ≤ x → w1 x = wm x := fun x hx =>
    f1 x (sp_32 hx) (sp_300_ne hx (by decide))
  obtain ⟨w2, r2, e2, hr2, hw2, v2, f2⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvTmp1 (eLoad (eAdd (eV dvOpX) (eC 1))) 0 138 r1
    (by decide) (by decide) (by decide) hw1
    (sp_ev_load_c v1 (by omega) (by omega) ((h1m _ (by omega)).trans hm1))
    (sp_need hrem hr1 (by decide) (by decide))
  have hr12 := sp_rem_lin hr1 hr2
  have h2m : ∀ x, 300 ≤ x → w2 x = wm x := fun x hx =>
    (f2 x (sp_32 hx) (sp_300_ne hx (by decide))).trans (h1m x hx)
  have h2x : w2 dvOpX = row := (f2 _ (by decide) (by decide)).trans v1
  obtain ⟨w3, r3, e3, hr3, hw3, v3, f3⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvOpCkt (eLoad (eAdd (eV dvOpX) (eC 3))) 0 138 r2
    (by decide) (by decide) (by decide) hw2
    (sp_ev_load_c h2x (by omega) (by omega) ((h2m _ (by omega)).trans hm3))
    (sp_need hrem hr12 (by decide) (by decide))
  have hr13 := sp_rem_lin hr12 hr3
  have h3m : ∀ x, 300 ≤ x → w3 x = wm x := fun x hx =>
    (f3 x (sp_32 hx) (sp_300_ne hx (by decide))).trans (h2m x hx)
  have h3x : w3 dvOpX = row := (f3 _ (by decide) (by decide)).trans h2x
  obtain ⟨w4, r4, e4, hr4, hw4, v4, f4⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvOpNArgs (eLoad (eAdd (eV dvOpX) (eC 5))) 0 138 r3
    (by decide) (by decide) (by decide) hw3
    (sp_ev_load_c h3x (by omega) (by omega) ((h3m _ (by omega)).trans hm5))
    (sp_need hrem hr13 (by decide) (by decide))
  have hr14 := sp_rem_lin hr13 hr4
  have h4m : ∀ x, 300 ≤ x → w4 x = wm x := fun x hx =>
    (f4 x (sp_32 hx) (sp_300_ne hx (by decide))).trans (h3m x hx)
  have h4x : w4 dvOpX = row := (f4 _ (by decide) (by decide)).trans h3x
  obtain ⟨w5, r5, e5, hr5, hw5, v5, f5⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvOpArgs (eLoad (eAdd (eV dvOpX) (eC 6))) 0 138 r4
    (by decide) (by decide) (by decide) hw4
    (sp_ev_load_c h4x (by omega) (by omega) ((h4m _ (by omega)).trans hm6))
    (sp_need hrem hr14 (by decide) (by decide))
  have hr15 := sp_rem_lin hr14 hr5
  have h5hp : w5 dvHeap = hpCur :=
    (f5 _ (by decide) (by decide)).trans ((f4 _ (by decide) (by decide)).trans
      ((f3 _ (by decide) (by decide)).trans ((f2 _ (by decide) (by decide)).trans
        ((f1 _ (by decide) (by decide)).trans hHp))))
  obtain ⟨w6, r6, e6, hr6, hw6, v6, f6⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvNewArgs (eV dvHeap) 0 48 r5 (by decide) (by decide) (by decide) hw5
    (sp_ev_v h5hp) (sp_need hrem hr15 (by decide) (by decide))
  have hr16 := sp_rem_lin hr15 hr6
  obtain ⟨w7, r7, e7, hr7, hw7, v7, f7⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvHeap (eAdd (eV dvHeap) (eMul (eV dvOpNArgs) (eC 2))) 66 204 r6
    (by decide) (by decide) (by decide) hw6
    (sp_ev_add_vmul hw (by decide) ((f6 _ (by decide) (by decide)).trans h5hp)
      ((f6 _ (by decide) (by decide)).trans ((f5 _ (by decide) (by decide)).trans v4)) hHp_w)
    (sp_need hrem hr16 (by decide) (by decide))
  refine ⟨w7, r7, sp_seq hw hwm e1 (sp_seq hw hw1 e2 (sp_seq hw hw2 e3 (sp_seq hw hw3 e4
      (sp_seq hw hw4 e5 (sp_seq hw hw5 e6 e7))))),
    sp_rem_lin_le (sp_rem_lin hr16 hr7) (by decide) (by decide), hw7,
    (f7 _ (by decide) (by decide)).trans ((f6 _ (by decide) (by decide)).trans
      ((f5 _ (by decide) (by decide)).trans ((f4 _ (by decide) (by decide)).trans
        ((f3 _ (by decide) (by decide)).trans v2)))),
    (f7 _ (by decide) (by decide)).trans ((f6 _ (by decide) (by decide)).trans
      ((f5 _ (by decide) (by decide)).trans ((f4 _ (by decide) (by decide)).trans v3))),
    (f7 _ (by decide) (by decide)).trans ((f6 _ (by decide) (by decide)).trans
      ((f5 _ (by decide) (by decide)).trans v4)),
    (f7 _ (by decide) (by decide)).trans ((f6 _ (by decide) (by decide)).trans v5),
    (f7 _ (by decide) (by decide)).trans v6, v7, fun x hx hn => ?_⟩
  rw [f7 x hx (sp_ne_of_not_mem (by decide) hn), f6 x hx (sp_ne_of_not_mem (by decide) hn),
    f5 x hx (sp_ne_of_not_mem (by decide) hn), f4 x hx (sp_ne_of_not_mem (by decide) hn),
    f3 x hx (sp_ne_of_not_mem (by decide) hn), f2 x hx (sp_ne_of_not_mem (by decide) hn),
    f1 x hx (sp_ne_of_not_mem (by decide) hn)]

private lemma sp_clone_store8 {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (dstPtr q count cktIdx nArgs newArgs rem : ℕ)
    (hDst300 : 300 ≤ dstPtr) (hDst_w : dstPtr + 7 * q + 6 < 2 ^ w)
    (hwm : ∀ x, wm x < 2 ^ w) (hDP : wm dvNewOpPtr = dstPtr) (hQ : wm dvQ = q)
    (hT1 : wm dvTmp1 = count) (hC : wm dvOpCkt = cktIdx)
    (hN : wm dvOpNArgs = nArgs) (hNA : wm dvNewArgs = newArgs)
    (hrem : 66 * w + 1092 ≤ rem) :
    let d := dstPtr + 7 * q
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mSeqList
        [ hAssign dvTmp2 (eAdd (eV dvNewOpPtr) (eMul (eV dvQ) (eC 7))),
          hStore (eV dvTmp2) (eC 0),
          hStore (eAdd (eV dvTmp2) (eC 1)) (eV dvTmp1),
          hStore (eAdd (eV dvTmp2) (eC 2)) (eC 0),
          hStore (eAdd (eV dvTmp2) (eC 3)) (eV dvOpCkt),
          hStore (eAdd (eV dvTmp2) (eC 4)) (eC 0),
          hStore (eAdd (eV dvTmp2) (eC 5)) (eV dvOpNArgs),
          hStore (eAdd (eV dvTmp2) (eC 6)) (eV dvNewArgs) ]) wm om rem = some (wm', om, rem') ∧
      SpRem rem (66 * w + 1092) rem' ∧ (∀ x, wm' x < 2 ^ w) ∧
      wm' d = 0 ∧ wm' (d + 1) = count ∧ wm' (d + 2) = 0 ∧ wm' (d + 3) = cktIdx ∧
      wm' (d + 4) = 0 ∧ wm' (d + 5) = nArgs ∧ wm' (d + 6) = newArgs ∧
      (∀ x, 32 ≤ x → x ≠ dvTmp2 → (x < d ∨ d + 7 ≤ x) → wm' x = wm x) := by
  intro d
  have hd3 : 300 ≤ d := by dsimp only [d]; omega
  obtain ⟨w0, r0, e0, hr0, hw0, v0, f0⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvTmp2 (eAdd (eV dvNewOpPtr) (eMul (eV dvQ) (eC 7))) 66 204 rem
    (by decide) (by decide) (by decide) hwm
    (sp_ev_add_vmul hw (by decide) hDP hQ (by omega)) (sp_need0 hrem (by decide) (by decide))
  obtain ⟨w1, r1, e1, hr1, hw1, s0, f1⟩ := sp_store (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw (eV dvTmp2) (eC 0) 0 72 r0 (by decide) (by decide) (by decide) (by decide)
    (by decide) hw0 (sp_ev_v v0) (sp_ev_c9 hw (by decide))
    (sp_need hrem hr0 (by decide) (by decide))
  have hr01 := sp_rem_lin hr0 hr1
  have k1 : ∀ s, 32 ≤ s → s < 300 → w1 s = w0 s := fun s h1 h2 => f1 s h1 (by omega)
  obtain ⟨w2, r2, e2, hr2, hw2, s1, f2⟩ := sp_store (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw (eAdd (eV dvTmp2) (eC 1)) (eV dvTmp1) 0 138 r1
    (by decide) (by decide) (by decide) (by decide) (by decide) hw1
    (sp_ev_add_c ((k1 _ (by decide) (by decide)).trans v0) (by omega))
    (sp_ev_v ((k1 _ (by decide) (by decide)).trans ((f0 _ (by decide) (by decide)).trans hT1)))
    (sp_need hrem hr01 (by decide) (by decide))
  have hr02 := sp_rem_lin hr01 hr2
  have k2 : ∀ s, 32 ≤ s → s < 300 → w2 s = w0 s := fun s h1 h2 =>
    (f2 s h1 (by omega)).trans (k1 s h1 h2)
  obtain ⟨w3, r3, e3, hr3, hw3, s2, f3⟩ := sp_store (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw (eAdd (eV dvTmp2) (eC 2)) (eC 0) 0 132 r2
    (by decide) (by decide) (by decide) (by decide) (by decide) hw2
    (sp_ev_add_c ((k2 _ (by decide) (by decide)).trans v0) (by omega))
    (sp_ev_c9 hw (by decide)) (sp_need hrem hr02 (by decide) (by decide))
  have hr03 := sp_rem_lin hr02 hr3
  have k3 : ∀ s, 32 ≤ s → s < 300 → w3 s = w0 s := fun s h1 h2 =>
    (f3 s h1 (by omega)).trans (k2 s h1 h2)
  obtain ⟨w4, r4, e4, hr4, hw4, s3, f4⟩ := sp_store (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw (eAdd (eV dvTmp2) (eC 3)) (eV dvOpCkt) 0 138 r3
    (by decide) (by decide) (by decide) (by decide) (by decide) hw3
    (sp_ev_add_c ((k3 _ (by decide) (by decide)).trans v0) (by omega))
    (sp_ev_v ((k3 _ (by decide) (by decide)).trans ((f0 _ (by decide) (by decide)).trans hC)))
    (sp_need hrem hr03 (by decide) (by decide))
  have hr04 := sp_rem_lin hr03 hr4
  have k4 : ∀ s, 32 ≤ s → s < 300 → w4 s = w0 s := fun s h1 h2 =>
    (f4 s h1 (by omega)).trans (k3 s h1 h2)
  obtain ⟨w5, r5, e5, hr5, hw5, s4, f5⟩ := sp_store (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw (eAdd (eV dvTmp2) (eC 4)) (eC 0) 0 132 r4
    (by decide) (by decide) (by decide) (by decide) (by decide) hw4
    (sp_ev_add_c ((k4 _ (by decide) (by decide)).trans v0) (by omega))
    (sp_ev_c9 hw (by decide)) (sp_need hrem hr04 (by decide) (by decide))
  have hr05 := sp_rem_lin hr04 hr5
  have k5 : ∀ s, 32 ≤ s → s < 300 → w5 s = w0 s := fun s h1 h2 =>
    (f5 s h1 (by omega)).trans (k4 s h1 h2)
  obtain ⟨w6, r6, e6, hr6, hw6, s5, f6⟩ := sp_store (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw (eAdd (eV dvTmp2) (eC 5)) (eV dvOpNArgs) 0 138 r5
    (by decide) (by decide) (by decide) (by decide) (by decide) hw5
    (sp_ev_add_c ((k5 _ (by decide) (by decide)).trans v0) (by omega))
    (sp_ev_v ((k5 _ (by decide) (by decide)).trans ((f0 _ (by decide) (by decide)).trans hN)))
    (sp_need hrem hr05 (by decide) (by decide))
  have hr06 := sp_rem_lin hr05 hr6
  have k6 : ∀ s, 32 ≤ s → s < 300 → w6 s = w0 s := fun s h1 h2 =>
    (f6 s h1 (by omega)).trans (k5 s h1 h2)
  obtain ⟨w7, r7, e7, hr7, hw7, s6, f7⟩ := sp_store (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw (eAdd (eV dvTmp2) (eC 6)) (eV dvNewArgs) 0 138 r6
    (by decide) (by decide) (by decide) (by decide) (by decide) hw6
    (sp_ev_add_c ((k6 _ (by decide) (by decide)).trans v0) (by omega))
    (sp_ev_v ((k6 _ (by decide) (by decide)).trans ((f0 _ (by decide) (by decide)).trans hNA)))
    (sp_need hrem hr06 (by decide) (by decide))
  refine ⟨w7, r7, sp_seq hw hwm e0 (sp_seq hw hw0 e1 (sp_seq hw hw1 e2 (sp_seq hw hw2 e3
      (sp_seq hw hw3 e4 (sp_seq hw hw4 e5 (sp_seq hw hw5 e6 e7)))))),
    sp_rem_lin_le (sp_rem_lin hr06 hr7) (by decide) (by decide), hw7,
    by rw [f7 _ (sp_32 hd3) (sp_ne_add_pos (by decide)),
      f6 _ (sp_32 hd3) (sp_ne_add_pos (by decide)),
      f5 _ (sp_32 hd3) (sp_ne_add_pos (by decide)),
      f4 _ (sp_32 hd3) (sp_ne_add_pos (by decide)),
      f3 _ (sp_32 hd3) (sp_ne_add_pos (by decide)),
      f2 _ (sp_32 hd3) (sp_ne_add_pos (by decide)), s0],
    by rw [f7 _ (sp_32 (sp_ge_add hd3)) (sp_add_ne_add (by decide)),
      f6 _ (sp_32 (sp_ge_add hd3)) (sp_add_ne_add (by decide)),
      f5 _ (sp_32 (sp_ge_add hd3)) (sp_add_ne_add (by decide)),
      f4 _ (sp_32 (sp_ge_add hd3)) (sp_add_ne_add (by decide)),
      f3 _ (sp_32 (sp_ge_add hd3)) (sp_add_ne_add (by decide)), s1],
    by rw [f7 _ (sp_32 (sp_ge_add hd3)) (sp_add_ne_add (by decide)),
      f6 _ (sp_32 (sp_ge_add hd3)) (sp_add_ne_add (by decide)),
      f5 _ (sp_32 (sp_ge_add hd3)) (sp_add_ne_add (by decide)),
      f4 _ (sp_32 (sp_ge_add hd3)) (sp_add_ne_add (by decide)), s2],
    by rw [f7 _ (sp_32 (sp_ge_add hd3)) (sp_add_ne_add (by decide)),
      f6 _ (sp_32 (sp_ge_add hd3)) (sp_add_ne_add (by decide)),
      f5 _ (sp_32 (sp_ge_add hd3)) (sp_add_ne_add (by decide)), s3],
    by rw [f7 _ (sp_32 (sp_ge_add hd3)) (sp_add_ne_add (by decide)),
      f6 _ (sp_32 (sp_ge_add hd3)) (sp_add_ne_add (by decide)), s4],
    by rw [f7 _ (sp_32 (sp_ge_add hd3)) (sp_add_ne_add (by decide)), s5], s6,
    fun x hx ht hr => ?_⟩
  have hne : ∀ c, c < 7 → x ≠ d + c := fun c hc => by omega
  rw [f7 x hx (hne 6 (by decide)), f6 x hx (hne 5 (by decide)), f5 x hx (hne 4 (by decide)),
    f4 x hx (hne 3 (by decide)), f3 x hx (hne 2 (by decide)), f2 x hx (hne 1 (by decide)),
    f1 x hx (by simpa using hne 0 (by decide)), f0 x hx ht]

private lemma sp_clone_step_cost_le {w nA maxArgs : ℕ} (h : nA ≤ maxArgs) :
    (132 * w + 1008) + ((200 + nA * (140 * w + 1000)) + (66 * w + 1092)) ≤
      cloneOpStepCost maxArgs w := by
  have hm : nA * (140 * w + 1000) ≤ maxArgs * (140 * w + 1000) := Nat.mul_le_mul_right _ h
  dsimp only [cloneOpStepCost]; omega

private lemma sp_cloneOpsRange_fresh {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (srcPtr srcHpHi dstPtr cnt wireOff hpLo hpStart maxArgs rem : ℕ) (ops : List SymOp)
    (hlen : ops.length = cnt) (hargs : ∀ op ∈ ops, op.argsLen ≤ maxArgs)
    (hLo300 : 300 ≤ hpLo) (hSrcLo : hpLo ≤ srcPtr) (hSrcHi : srcPtr + 7 * cnt ≤ srcHpHi)
    (hSrcDst : srcHpHi ≤ dstPtr) (hDstHi : dstPtr + 7 * cnt ≤ hpStart)
    (hOpsMem : SymOpsMem wm srcPtr hpLo srcHpHi ops)
    (hWire : ∀ op ∈ ops, ∀ j : Fin op.argsLen,
      (match op with
       | .repeatBlock _ _ _ as => (as[j.val]'(by simpa [SymOp.argsLen] using j.isLt)).1 + wireOff
       | .s1Repeat _ _ _ _ _ => 0) < 2 ^ w)
    (hHpEnd : hpStart + 2 * (ops.map (·.argsLen)).sum < 2 ^ w)
    (hwm : ∀ x, wm x < 2 ^ w)
    (hSP : wm dvOpPtr = srcPtr) (hSC : wm dvOpCnt = cnt)
    (hDP : wm dvNewOpPtr = dstPtr) (hWO : wm dvWireOff = wireOff) (hHp : wm dvHeap = hpStart)
    (hrem : 70 * w + 400 + cnt * (cloneOpStepCost maxArgs w + 200) ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc hCloneOpsRange wm om rem = some (wm', om, rem') ∧
      SpRem rem (70 * w + 400 + cnt * (cloneOpStepCost maxArgs w + 200)) rem' ∧
      wm' dvNewOpPtr = dstPtr + 7 * cnt ∧
      hpStart ≤ wm' dvHeap ∧ wm' dvHeap ≤ hpStart + 2 * (ops.map (·.argsLen)).sum ∧
      SymOpsMem wm' dstPtr hpStart (wm' dvHeap) (ops.map (shiftSymOp wireOff 0)) ∧
      (∀ x, 32 ≤ x → x ∉ cloneOpsRangeClobbers →
        (x < dstPtr ∨ dstPtr + 7 * cnt ≤ x) →
        (x < hpStart ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  let clobQ : List ℕ :=
    [dvQ, dvQBnd, dvE, dvEBnd, dvOpX, dvOpCkt, dvOpNArgs, dvOpArgs, dvNewArgs, dvTmp1, dvTmp2,
      dvTmp3, dvHeap]
  let P : ℕ → (ℕ → ℕ) → Prop := fun m wm' =>
    hpStart ≤ wm' dvHeap ∧
    wm' dvHeap ≤ hpStart + 2 * ((ops.take m).map (·.argsLen)).sum ∧
    SymOpsMem wm' dstPtr hpStart (wm' dvHeap) ((ops.take m).map (shiftSymOp wireOff 0)) ∧
    (∀ x, 32 ≤ x → x ∉ clobQ →
      (x < dstPtr ∨ dstPtr + 7 * m ≤ x) →
      (x < hpStart ∨ wm' dvHeap ≤ x) → wm' x = wm x)
  have hSrc300 : 300 ≤ srcPtr := le_trans hLo300 hSrcLo
  have hDst300 : 300 ≤ dstPtr := le_trans (le_trans (sp_ge_add hSrc300) hSrcHi) hSrcDst
  have hDstHp : dstPtr ≤ hpStart := le_trans (Nat.le_add_right _ _) hDstHi
  have hSrcHp : srcHpHi ≤ hpStart := le_trans hSrcDst hDstHp
  have hHpS300 : 300 ≤ hpStart := le_trans hDst300 hDstHp
  have hHpS_w : hpStart < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hHpEnd
  have hSrcHi_w : srcHpHi < 2 ^ w := lt_of_le_of_lt hSrcHp hHpS_w
  have hmul_le : cnt * (cloneOpStepCost maxArgs w + 174) ≤
      cnt * (cloneOpStepCost maxArgs w + 200) := Nat.mul_le_mul_left _ (by omega)
  let body := mSeqList
    [ hAssign dvOpX (eAdd (eV dvOpPtr) (eMul (eV dvQ) (eC 7))),
      hAssign dvTmp1 (eLoad (eAdd (eV dvOpX) (eC 1))),
      hAssign dvOpCkt (eLoad (eAdd (eV dvOpX) (eC 3))),
      hAssign dvOpNArgs (eLoad (eAdd (eV dvOpX) (eC 5))),
      hAssign dvOpArgs (eLoad (eAdd (eV dvOpX) (eC 6))),
      hAssign dvNewArgs (eV dvHeap),
      hAssign dvHeap (eAdd (eV dvHeap) (eMul (eV dvOpNArgs) (eC 2))),
      hForRange dvE dvEBnd (eC 0) (eV dvOpNArgs) (mSeqList [
        hAssign dvTmp2 (eAdd (eV dvOpArgs) (eMul (eV dvE) (eC 2))),
        hAssign dvTmp3 (eAdd (eV dvNewArgs) (eMul (eV dvE) (eC 2))),
        hStore (eV dvTmp3) (eAdd (eLoad (eV dvTmp2)) (eV dvWireOff)),
        hStore (eAdd (eV dvTmp3) (eC 1)) (eLoad (eAdd (eV dvTmp2) (eC 1))) ]),
      hAssign dvTmp2 (eAdd (eV dvNewOpPtr) (eMul (eV dvQ) (eC 7))),
      hStore (eV dvTmp2) (eC 0),
      hStore (eAdd (eV dvTmp2) (eC 1)) (eV dvTmp1),
      hStore (eAdd (eV dvTmp2) (eC 2)) (eC 0),
      hStore (eAdd (eV dvTmp2) (eC 3)) (eV dvOpCkt),
      hStore (eAdd (eV dvTmp2) (eC 4)) (eC 0),
      hStore (eAdd (eV dvTmp2) (eC 5)) (eV dvOpNArgs),
      hStore (eAdd (eV dvTmp2) (eC 6)) (eV dvNewArgs) ]
  obtain ⟨wL, rL, eL, hrL, hwL, hL_lo, hL_hi, hL_sym, hL_kp⟩ :=
    sp_for0 (R := R) (A := A) (u := u) (Dc := Dc) hw dvQ dvQBnd
      (by decide) (by decide) (by decide) (eV dvOpCnt) body 0 126 (cloneOpStepCost maxArgs w)
      (by decide) (by decide) (by decide) wm om rem cnt hwm (by omega)
      (fun w1 hf => sp_ev_v ((hf _ (by decide) (by decide)).trans hSC)) P
      (fun _ w1 w2 hf ⟨hlo, hhi, hs, hk⟩ => by
        have hhp : w2 dvHeap = w1 dvHeap := (hf dvHeap (by decide)).symm
        refine ⟨hhp ▸ hlo, hhp ▸ hhi, ?_, fun x hx hn r1 r2 =>
          (hf x hx).symm.trans (hk x hx hn r1 (hhp ▸ r2))⟩
        rw [hhp]; exact symOpsMem_frame hs (fun x _ _ => (hf x (by omega)).symm)
          (fun x _ _ => (hf x (by omega)).symm))
      (fun w2 hf => by
        have hhp : w2 dvHeap = hpStart :=
          (hf dvHeap (by decide) (by decide) (by decide)).trans hHp
        exact ⟨hhp ▸ le_rfl, by simp [hhp], by simpa using symOpsMem_nil _ _ _ _,
          fun x hx hn _ _ => hf x hx (sp_ne_of_not_mem (by decide) hn)
            (sp_ne_of_not_mem (by decide) hn)⟩)
      (fun q wm' om' rem' hq hqq hqb ⟨hhlo, hhhi, hsym_prev, hkp⟩ hwm' hrem' => by
        have hq_ops : q < ops.length := hlen ▸ hq
        have hop_mem := hOpsMem ⟨q, hq_ops⟩
        cases hop : ops[q]'hq_ops with
        | s1Repeat _ _ _ _ _ => rw [hop] at hop_mem; exact False.elim hop_mem
        | repeatBlock count isXor cktIdx args =>
          rw [hop] at hop_mem
          rcases hop_mem with ⟨rfl, _, m1, _, m3, _, m5, ha_lo, ha_hi, ha_eq⟩
          let hpCur := wm' dvHeap
          let srcArgs := wm (srcPtr + 7 * q + 6)
          have hna_le : args.length ≤ maxArgs := by
            simpa [hop, SymOp.argsLen] using hargs (ops[q]'hq_ops) (List.getElem_mem hq_ops)
          have htsum : ((ops.take (q + 1)).map (·.argsLen)).sum =
              ((ops.take q).map (·.argsLen)).sum + args.length := by
            rw [list_take_succ_sum (·.argsLen) ops q hq_ops, hop]; rfl
          have htsum_le := sp_take_map_sum_le (·.argsLen) ops (q + 1)
          have hhp_le_end : hpCur + 2 * args.length ≤
              hpStart + 2 * ((ops.take (q + 1)).map (·.argsLen)).sum := by
            rw [htsum, Nat.mul_add, ← Nat.add_assoc]; exact Nat.add_le_add_right hhhi _
          have hhp_w : hpCur + 2 * args.length < 2 ^ w :=
            lt_of_le_of_lt
              (le_trans hhp_le_end (Nat.add_le_add_left (Nat.mul_le_mul_left 2 htsum_le) _))
              hHpEnd
          have hhpC300 : 300 ≤ hpCur := le_trans hHpS300 hhlo
          have hsq300 : 300 ≤ srcPtr + 7 * q := sp_ge_add hSrc300
          have hdq300 : 300 ≤ dstPtr + 7 * q := sp_ge_add hDst300
          have hsq_lt : ∀ d, d < 7 → srcPtr + 7 * q + d < srcHpHi :=
            fun d hd => sp_idx_lt hq hd hSrcHi
          have hdq_le_hpS : dstPtr + 7 * q + 7 ≤ hpStart :=
            sp_idx_lt hq (by decide : 6 < 7) hDstHi
          have hdq_le_hpC : dstPtr + 7 * q + 7 ≤ hpCur := le_trans hdq_le_hpS hhlo
          have hdq_succ : dstPtr + 7 * (q + 1) = dstPtr + 7 * q + 7 := by
            rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
          have hsa_lo : 300 ≤ srcArgs := le_trans hLo300 ha_lo
          have hsa_hi : srcArgs + 2 * args.length ≤ srcHpHi := ha_hi
          have hlo_m : ∀ x, 300 ≤ x → x < srcHpHi → wm' x = wm x := fun x hx1 hx2 =>
            hkp x (sp_32 hx1) (sp_not_mem_300 (by decide) hx1)
              (Or.inl (lt_of_lt_of_le hx2 hSrcDst)) (Or.inl (lt_of_lt_of_le hx2 hSrcHp))
          have hsp' : wm' dvOpPtr = srcPtr :=
            (hkp _ (by decide) (by decide) (Or.inl (sp_lt_300 (by decide) hDst300))
              (Or.inl (sp_lt_300 (by decide) hHpS300))).trans hSP
          have hdp' : wm' dvNewOpPtr = dstPtr :=
            (hkp _ (by decide) (by decide) (Or.inl (sp_lt_300 (by decide) hDst300))
              (Or.inl (sp_lt_300 (by decide) hHpS300))).trans hDP
          have hwo' : wm' dvWireOff = wireOff :=
            (hkp _ (by decide) (by decide) (Or.inl (sp_lt_300 (by decide) hDst300))
              (Or.inl (sp_lt_300 (by decide) hHpS300))).trans hWO
          have hcb := sp_clone_step_cost_le (w := w) hna_le
          have hcb0 := le_trans hcb hrem'
          obtain ⟨w1, r1, e1, hr1, hw1, v_t1, v_c, v_n, v_a, v_na, v_hp, f1⟩ :=
            sp_clone_pre7 (R := R) (A := A) (u := u) (Dc := Dc) (om := om') hw
              srcPtr q count cktIdx args.length srcArgs hpCur rem' hSrc300
              (lt_trans (hsq_lt 6 (by decide)) hSrcHi_w) hhp_w hwm' hsp' hqq rfl
              ((hlo_m _ (sp_ge_add hsq300) (hsq_lt 1 (by decide))).trans m1)
              ((hlo_m _ (sp_ge_add hsq300) (hsq_lt 3 (by decide))).trans m3)
              ((hlo_m _ (sp_ge_add hsq300) (hsq_lt 5 (by decide))).trans m5)
              (hlo_m _ (sp_ge_add hsq300) (hsq_lt 6 (by decide)))
              (le_trans (Nat.le_add_right _ _) hcb0)
          have hcb1 := sp_rem_step hcb0 hr1
          have h1_lo : ∀ x, 300 ≤ x → x < srcHpHi → w1 x = wm x := fun x hx1 hx2 =>
            (f1 x (sp_32 hx1) (sp_not_mem_300 (by decide) hx1)).trans (hlo_m x hx1 hx2)
          obtain ⟨w2, r2, e2, hr2, h2_args, f2⟩ :=
            evalMemStmt_hCloneArgsLoop (R := R) (A := A) (u := u) (Dc := Dc) (om := om') (rem := r1)
              hw srcArgs hpCur args.length wireOff args rfl hsa_lo hhpC300 hhp_w
              (lt_of_le_of_lt hsa_hi hSrcHi_w)
              (Or.inl (le_trans hsa_hi (le_trans hSrcHp hhlo)))
              (fun j => ⟨(h1_lo _ (sp_ge_add hsa_lo)
                  (sp_idx_lt0 j.isLt (by decide) hsa_hi)).trans (ha_eq j).1,
                (h1_lo _ (sp_ge_add (sp_ge_add hsa_lo))
                  (sp_idx_lt j.isLt (by decide : 1 < 2) hsa_hi)).trans (ha_eq j).2⟩)
              (fun j => hWire (.repeatBlock count false cktIdx args)
                (hop ▸ List.getElem_mem hq_ops) ⟨j.val, j.isLt⟩)
              hw1 v_a v_na v_n ((f1 _ (by decide) (by decide)).trans hwo')
              (le_trans (Nat.le_add_right _ _) hcb1)
          have hr2' : SpRem r1 (200 + args.length * (140 * w + 1000)) r2 := hr2
          clear hr2
          have hcb2 := sp_rem_step hcb1 hr2'
          have hw2 := (evalMemStmt_props w R A u Dc (le_trans (by decide : 1 ≤ 9) hw)
            r1 _ w1 om' w2 om' r2 e2 hw1).2
          have h2s : ∀ s, 32 ≤ s → s < 300 → s ∉ [dvE, dvEBnd, dvTmp2, dvTmp3] → w2 s = w1 s :=
            fun s h1 h2 hn => f2 s h1 hn (Or.inl (sp_lt_300 h2 hhpC300))
          obtain ⟨w3, r3, e3, hr3, _, s0, s1, s2, s3, s4, s5, s6, f3⟩ :=
            sp_clone_store8 (R := R) (A := A) (u := u) (Dc := Dc) (om := om') hw
              dstPtr q count cktIdx args.length hpCur r2 hDst300
              (lt_trans (sp_idx_lt hq (by decide : 6 < 7) hDstHi) hHpS_w) hw2
              ((h2s _ (by decide) (by decide) (by decide)).trans
                ((f1 _ (by decide) (by decide)).trans hdp'))
              ((h2s _ (by decide) (by decide) (by decide)).trans
                ((f1 _ (by decide) (by decide)).trans hqq))
              ((h2s _ (by decide) (by decide) (by decide)).trans v_t1)
              ((h2s _ (by decide) (by decide) (by decide)).trans v_c)
              ((h2s _ (by decide) (by decide) (by decide)).trans v_n)
              ((h2s _ (by decide) (by decide) (by decide)).trans v_na) hcb2
          let clobB : List ℕ :=
            [dvE, dvEBnd, dvOpX, dvOpCkt, dvOpNArgs, dvOpArgs, dvNewArgs, dvTmp1, dvTmp2,
              dvTmp3, dvHeap]
          have hk3 : ∀ x, 32 ≤ x → x ∉ clobB →
              (x < dstPtr + 7 * q ∨ dstPtr + 7 * q + 7 ≤ x) →
              (x < hpCur ∨ hpCur + 2 * args.length ≤ x) → w3 x = wm' x :=
            fun x hx hn rD rH =>
              (f3 x hx (sp_ne_of_not_mem (by decide) hn) rD).trans
                ((f2 x hx (sp_not_mem_sub (by decide) hn) rH).trans
                  (f1 x hx (sp_not_mem_sub (by decide) hn)))
          have h3_hp : w3 dvHeap = hpCur + 2 * args.length :=
            (f3 _ (by decide) (by decide) (Or.inl (sp_lt_300 (by decide) hdq300))).trans
              ((h2s _ (by decide) (by decide) (by decide)).trans v_hp)
          have h3_q : w3 dvQ = q :=
            (hk3 _ (by decide) (by decide) (Or.inl (sp_lt_300 (by decide) hdq300))
              (Or.inl (sp_lt_300 (by decide) hhpC300))).trans hqq
          have h3_qb : w3 dvQBnd = cnt :=
            (hk3 _ (by decide) (by decide) (Or.inl (sp_lt_300 (by decide) hdq300))
              (Or.inl (sp_lt_300 (by decide) hhpC300))).trans hqb
          have hcur_op : SymOpMem w3 (dstPtr + 7 * q)
              (shiftSymOp wireOff 0 (.repeatBlock count false cktIdx args))
              hpStart (hpCur + 2 * args.length) := by
            refine ⟨rfl, s0, s1, s2, by simpa using s3, s4, by simpa using s5,
              by rw [s6]; exact hhlo, by rw [s6, List.length_map], fun j => ?_⟩
            rw [s6]
            have hj : j.val < args.length := by simpa using j.isLt
            have hj3 : 300 ≤ hpCur + 2 * j.val := sp_ge_add hhpC300
            have ha0 := (f3 (hpCur + 2 * j.val) (sp_32 hj3) (sp_300_ne hj3 (by decide))
              (Or.inr (sp_ge_add hdq_le_hpC))).trans (h2_args ⟨j.val, hj⟩).1
            have ha1 := (f3 (hpCur + 2 * j.val + 1) (sp_32 (sp_ge_add hj3))
              (sp_300_ne (sp_ge_add hj3) (by decide))
              (Or.inr (sp_ge_add (sp_ge_add hdq_le_hpC)))).trans (h2_args ⟨j.val, hj⟩).2
            simp only [List.getElem_map, ha0, ha1, and_self]
          have hplen : ((ops.take q).map (shiftSymOp wireOff 0)).length = q := by
            rw [List.length_map, List.length_take_of_le hq_ops.le]
          have hprev3 : SymOpsMem w3 dstPtr hpStart (hpCur + 2 * args.length)
              ((ops.take q).map (shiftSymOp wireOff 0)) :=
            symOpsMem_mono le_rfl (Nat.le_add_right _ _)
              (symOpsMem_frame hsym_prev
                (fun x hx1 hx2 => by
                  have hx3 : 300 ≤ x := le_trans hDst300 hx1
                  rw [hplen] at hx2
                  exact hk3 x (sp_32 hx3) (sp_not_mem_300 (by decide) hx3) (Or.inl hx2)
                    (Or.inl (lt_of_lt_of_le hx2 (le_trans (Nat.le_add_right _ _) hdq_le_hpC))))
                (fun x hx1 hx2 => by
                  have hx3 : 300 ≤ x := le_trans hHpS300 hx1
                  exact hk3 x (sp_32 hx3) (sp_not_mem_300 (by decide) hx3)
                    (Or.inr (le_trans hdq_le_hpS hx1)) (Or.inl hx2)))
          have hsym3 : SymOpsMem w3 dstPtr hpStart (hpCur + 2 * args.length)
              ((ops.take (q + 1)).map (shiftSymOp wireOff 0)) := by
            rw [sp_take_succ ops hq_ops, List.map_append, List.map_singleton, hop]
            exact symOpsMem_append_eq hprev3 (by rw [hplen]; exact sp_symOpsMem_singleton hcur_op)
          have e23 := sp_seq hw hw1 e2 e3
          have e123 : evalMemStmt w R A u Dc body wm' om' rem' = some (w3, om', r3) :=
            sp_mSeq_append hw _ (_ :: _) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hwm' e1 e23
          refine ⟨w3, r3, e123,
            sp_rem_out (sp_rem_mono (sp_rem_trans hr1 (sp_rem_trans hr2' hr3)) hcb),
            h3_q, h3_qb, ?_, ?_, ?_, fun x hx hn rD rH => ?_⟩
          · rw [Function.update_of_ne (by decide), h3_hp]; exact sp_ge_add hhlo
          · rw [Function.update_of_ne (by decide), h3_hp]; exact hhp_le_end
          · rw [Function.update_of_ne (by decide), h3_hp]
            exact symOpsMem_frame hsym3
              (fun x hx1 _ =>
                Function.update_of_ne (sp_300_ne (le_trans hDst300 hx1) (by decide)) _ _)
              (fun x hx1 _ =>
                Function.update_of_ne (sp_300_ne (le_trans hHpS300 hx1) (by decide)) _ _)
          · rw [Function.update_of_ne (by decide), h3_hp] at rH
            rw [hdq_succ] at rD
            rw [Function.update_of_ne (sp_ne_of_not_mem (by decide) hn)]
            exact (hk3 x hx (sp_not_mem_sub (by decide) hn)
              (sp_rg_sub (Nat.le_add_right _ _) le_rfl rD)
              (sp_rg_sub hhlo le_rfl rH)).trans
              (hkp x hx hn (sp_rg_sub le_rfl (Nat.le_add_right _ _) rD)
                (sp_rg_sub le_rfl (Nat.le_add_right _ _) rH)))
      (by omega)
  have htake_all : ops.take cnt = ops := by rw [← hlen, List.take_length]
  rw [htake_all] at hL_hi hL_sym
  have htot_le : (0 * w + 126 + cnt * (cloneOpStepCost maxArgs w + 174)) + (66 * w + 204) ≤
      70 * w + 400 + cnt * (cloneOpStepCost maxArgs w + 200) := by omega
  obtain ⟨wF, rF, eF, hrF, _, vF, fF⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvNewOpPtr (eAdd (eV dvNewOpPtr) (eMul (eV dvOpCnt) (eC 7))) 66 204 rL
    (by decide) (by decide) (by decide) hwL
    (sp_ev_add_vmul hw (by decide)
      ((hL_kp _ (by decide) (by decide) (Or.inl (sp_lt_300 (by decide) (by omega)))
        (Or.inl (sp_lt_300 (by decide) (by omega)))).trans hDP)
      ((hL_kp _ (by decide) (by decide) (Or.inl (sp_lt_300 (by decide) (by omega)))
        (Or.inl (sp_lt_300 (by decide) (by omega)))).trans hSC) (by omega))
    (sp_rem_step (le_trans htot_le hrem) hrL)
  have hF_hp : wF dvHeap = wL dvHeap := fF _ (by decide) (by decide)
  refine ⟨wF, rF, sp_seq hw hwm eL eF, sp_rem_mono (sp_rem_trans hrL hrF) htot_le,
    vF, hF_hp ▸ hL_lo, hF_hp ▸ hL_hi, ?_,
    fun x hx hn rD rH => ?_⟩
  · rw [hF_hp]
    exact symOpsMem_frame hL_sym
      (fun x _ _ => fF x (by omega) (sp_300_ne (by omega) (by decide)))
      (fun x _ _ => fF x (by omega) (sp_300_ne (by omega) (by decide)))
  · rw [hF_hp] at rH
    exact (fF x hx (sp_ne_of_not_mem (by decide) hn)).trans
      (hL_kp x hx (sp_not_mem_sub (by decide) hn) rD rH)

private lemma sp_site_pro {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (siteArr sIdx nBits tau hid rem : ℕ)
    (hSA300 : 300 ≤ siteArr) (hs_half : sIdx < 2 ^ (w - 1))
    (hsRow_w : siteArr + 7 * sIdx + 6 < 2 ^ w) (hBase_w : nBits + tau + hid < 2 ^ w)
    (hwm : ∀ x, wm x < 2 ^ w) (hSPtr : wm dvSubstSitePtr = siteArr)
    (hSM : wm dvStageM = sIdx) (hS2 : wm dvS2Ptr = nBits)
    (hA1 : wm dvAux1 = tau) (hHid : wm dvHidSum = hid)
    (hrem : 66 * w + 1014 ≤ rem) :
    let sRow := siteArr + 7 * sIdx
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mSeqList
        [ hAssign dvAux3 (eAdd (eV dvSubstSitePtr) (eMul (eC 7) (eV dvStageM))),
          hAssign dvAux4 (eAdd (eAdd (eV dvS2Ptr) (eV dvAux1)) (eV dvHidSum)),
          hAssign dvRoundK (eLoad (eV dvAux3)),
          hAssign dvS0Flag (eLoad (eAdd (eV dvAux3) (eC 1))),
          hAssign dvWorkA (eLoad (eAdd (eV dvAux3) (eC 3))),
          hAssign dvWorkB (eLoad (eAdd (eV dvAux3) (eC 5))),
          hAssign dvSubstCurOff (eLoad (eAdd (eV dvAux3) (eC 6))) ]) wm om rem =
        some (wm', om, rem') ∧
      SpRem rem (66 * w + 1014) rem' ∧ (∀ x, wm' x < 2 ^ w) ∧
      wm' dvAux3 = sRow ∧ wm' dvAux4 = nBits + tau + hid ∧
      wm' dvRoundK = wm sRow ∧ wm' dvS0Flag = wm (sRow + 1) ∧
      wm' dvWorkA = wm (sRow + 3) ∧ wm' dvWorkB = wm (sRow + 5) ∧
      wm' dvSubstCurOff = wm (sRow + 6) ∧
      (∀ x, 32 ≤ x →
        x ∉ [dvAux3, dvAux4, dvRoundK, dvS0Flag, dvWorkA, dvWorkB, dvSubstCurOff] →
        wm' x = wm x) := by
  intro sRow
  obtain ⟨w1, r1, e1, hr1, hw1, v1, f1⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvAux3 (eAdd (eV dvSubstSitePtr) (eMul (eC 7) (eV dvStageM))) 66 204 rem
    (by decide) (by decide) (by decide) hwm
    (sp_ev_add_cmul hw (by decide) hSPtr hSM hs_half (by omega))
    (sp_need0 hrem (by decide) (by decide))
  obtain ⟨w2, r2, e2, hr2, hw2, v2, f2⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvAux4 (eAdd (eAdd (eV dvS2Ptr) (eV dvAux1)) (eV dvHidSum)) 0 180 r1
    (by decide) (by decide) (by decide) hw1
    (sp_ev_add (sp_ev_add (sp_ev_v ((f1 _ (by decide) (by decide)).trans hS2))
        (sp_ev_v ((f1 _ (by decide) (by decide)).trans hA1)) (by omega))
      (sp_ev_v ((f1 _ (by decide) (by decide)).trans hHid)) hBase_w)
    (sp_need hrem hr1 (by decide) (by decide))
  have hr12 := sp_rem_lin hr1 hr2
  have h2m : ∀ x, 300 ≤ x → w2 x = wm x := fun x hx =>
    (f2 x (sp_32 hx) (sp_300_ne hx (by decide))).trans (f1 x (sp_32 hx) (sp_300_ne hx (by decide)))
  have h2a : w2 dvAux3 = sRow := (f2 _ (by decide) (by decide)).trans v1
  obtain ⟨w3, r3, e3, hr3, hw3, v3, f3⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvRoundK (eLoad (eV dvAux3)) 0 78 r2 (by decide) (by decide) (by decide) hw2
    (sp_ev_load_v h2a (by omega) (h2m sRow (by omega)))
    (sp_need hrem hr12 (by decide) (by decide))
  have hr13 := sp_rem_lin hr12 hr3
  have h3m : ∀ x, 300 ≤ x → w3 x = wm x := fun x hx =>
    (f3 x (sp_32 hx) (sp_300_ne hx (by decide))).trans (h2m x hx)
  have h3a : w3 dvAux3 = sRow := (f3 _ (by decide) (by decide)).trans h2a
  obtain ⟨w4, r4, e4, hr4, hw4, v4, f4⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvS0Flag (eLoad (eAdd (eV dvAux3) (eC 1))) 0 138 r3
    (by decide) (by decide) (by decide) hw3
    (sp_ev_load_c h3a (by omega) (by omega) (h3m _ (by omega)))
    (sp_need hrem hr13 (by decide) (by decide))
  have hr14 := sp_rem_lin hr13 hr4
  have h4m : ∀ x, 300 ≤ x → w4 x = wm x := fun x hx =>
    (f4 x (sp_32 hx) (sp_300_ne hx (by decide))).trans (h3m x hx)
  have h4a : w4 dvAux3 = sRow := (f4 _ (by decide) (by decide)).trans h3a
  obtain ⟨w5, r5, e5, hr5, hw5, v5, f5⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvWorkA (eLoad (eAdd (eV dvAux3) (eC 3))) 0 138 r4
    (by decide) (by decide) (by decide) hw4
    (sp_ev_load_c h4a (by omega) (by omega) (h4m _ (by omega)))
    (sp_need hrem hr14 (by decide) (by decide))
  have hr15 := sp_rem_lin hr14 hr5
  have h5m : ∀ x, 300 ≤ x → w5 x = wm x := fun x hx =>
    (f5 x (sp_32 hx) (sp_300_ne hx (by decide))).trans (h4m x hx)
  have h5a : w5 dvAux3 = sRow := (f5 _ (by decide) (by decide)).trans h4a
  obtain ⟨w6, r6, e6, hr6, hw6, v6, f6⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvWorkB (eLoad (eAdd (eV dvAux3) (eC 5))) 0 138 r5
    (by decide) (by decide) (by decide) hw5
    (sp_ev_load_c h5a (by omega) (by omega) (h5m _ (by omega)))
    (sp_need hrem hr15 (by decide) (by decide))
  have hr16 := sp_rem_lin hr15 hr6
  have h6m : ∀ x, 300 ≤ x → w6 x = wm x := fun x hx =>
    (f6 x (sp_32 hx) (sp_300_ne hx (by decide))).trans (h5m x hx)
  have h6a : w6 dvAux3 = sRow := (f6 _ (by decide) (by decide)).trans h5a
  obtain ⟨w7, r7, e7, hr7, hw7, v7, f7⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvSubstCurOff (eLoad (eAdd (eV dvAux3) (eC 6))) 0 138 r6
    (by decide) (by decide) (by decide) hw6
    (sp_ev_load_c h6a (by omega) (by omega) (h6m _ (by omega)))
    (sp_need hrem hr16 (by decide) (by decide))
  refine ⟨w7, r7, sp_seq hw hwm e1 (sp_seq hw hw1 e2 (sp_seq hw hw2 e3 (sp_seq hw hw3 e4
      (sp_seq hw hw4 e5 (sp_seq hw hw5 e6 e7))))),
    sp_rem_lin_le (sp_rem_lin hr16 hr7) (by decide) (by decide), hw7,
    (f7 _ (by decide) (by decide)).trans h6a,
    (f7 _ (by decide) (by decide)).trans ((f6 _ (by decide) (by decide)).trans
      ((f5 _ (by decide) (by decide)).trans ((f4 _ (by decide) (by decide)).trans
        ((f3 _ (by decide) (by decide)).trans v2)))),
    (f7 _ (by decide) (by decide)).trans ((f6 _ (by decide) (by decide)).trans
      ((f5 _ (by decide) (by decide)).trans ((f4 _ (by decide) (by decide)).trans v3))),
    (f7 _ (by decide) (by decide)).trans ((f6 _ (by decide) (by decide)).trans
      ((f5 _ (by decide) (by decide)).trans v4)),
    (f7 _ (by decide) (by decide)).trans ((f6 _ (by decide) (by decide)).trans v5),
    (f7 _ (by decide) (by decide)).trans v6, v7, fun x hx hn => ?_⟩
  rw [f7 x hx (sp_ne_of_not_mem (by decide) hn), f6 x hx (sp_ne_of_not_mem (by decide) hn),
    f5 x hx (sp_ne_of_not_mem (by decide) hn), f4 x hx (sp_ne_of_not_mem (by decide) hn),
    f3 x hx (sp_ne_of_not_mem (by decide) hn), f2 x hx (sp_ne_of_not_mem (by decide) hn),
    f1 x hx (sp_ne_of_not_mem (by decide) hn)]

private lemma sp_site_epi {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (progArr γIdx vIdx numΓ nV siteBase hid kTot rem : ℕ)
    (hPA300 : 300 ≤ progArr) (hPA_w : progArr + 4 * (numΓ * nV) < 2 ^ w)
    (hg : γIdx < numΓ) (hv : vIdx < nV)
    (hnV_half : nV < 2 ^ (w - 1)) (hgnV_half : numΓ * nV < 2 ^ (w - 1))
    (hHid_w : hid + kTot < 2 ^ w)
    (hwm : ∀ x, wm x < 2 ^ w) (hPA : wm dvSubstProgArr = progArr)
    (hRK : wm dvRoundK = γIdx) (hS5 : wm dvS5Ptr = nV) (hSF : wm dvS0Flag = vIdx)
    (hA4 : wm dvAux4 = siteBase) (hHid : wm dvHidSum = hid)
    (hP0 : wm (progArr + 4 * (γIdx * nV + vIdx)) = kTot)
    (hrem : 132 * w + 834 ≤ rem) :
    let pRow := progArr + 4 * (γIdx * nV + vIdx)
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mSeqList
        [ hAssign dvTmp1 (eAdd (eV dvSubstProgArr)
            (eMul (eC 4) (eAdd (eMul (eV dvRoundK) (eV dvS5Ptr)) (eV dvS0Flag)))),
          hAssign dvOpPtr (eLoad (eAdd (eV dvTmp1) (eC 2))),
          hAssign dvOpCnt (eLoad (eAdd (eV dvTmp1) (eC 3))),
          hAssign dvWireOff (eV dvAux4),
          hAssign dvHidSum (eAdd (eV dvHidSum) (eLoad (eV dvTmp1))) ]) wm om rem =
        some (wm', om, rem') ∧
      SpRem rem (132 * w + 834) rem' ∧ (∀ x, wm' x < 2 ^ w) ∧
      wm' dvOpPtr = wm (pRow + 2) ∧ wm' dvOpCnt = wm (pRow + 3) ∧
      wm' dvWireOff = siteBase ∧ wm' dvHidSum = hid + kTot ∧
      (∀ x, 32 ≤ x → x ∉ [dvTmp1, dvOpPtr, dvOpCnt, dvWireOff, dvHidSum] → wm' x = wm x) := by
  intro pRow
  have hgv : γIdx * nV + vIdx < numΓ * nV := sp_2d_lt hg hv
  have hgv_half : γIdx * nV + vIdx < 2 ^ (w - 1) := lt_trans hgv hgnV_half
  obtain ⟨w1, r1, e1, hr1, hw1, v1, f1⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvTmp1
    (eAdd (eV dvSubstProgArr) (eMul (eC 4) (eAdd (eMul (eV dvRoundK) (eV dvS5Ptr)) (eV dvS0Flag))))
    132 366 rem (by decide) (by decide) (by decide) hwm
    (sp_ev_add (sp_ev_v hPA) (sp_ev_mul (sp_ev_c9 hw (by decide))
      (sp_ev_add (sp_ev_mul (sp_ev_v hRK) (sp_ev_v hS5) (by omega) hnV_half)
        (sp_ev_v hSF) (by omega)) (by omega) hgv_half) (by omega))
    (sp_need0 hrem (by decide) (by decide))
  have h1m : ∀ x, 300 ≤ x → w1 x = wm x := fun x hx => f1 x (sp_32 hx) (sp_300_ne hx (by decide))
  obtain ⟨w2, r2, e2, hr2, hw2, v2, f2⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvOpPtr (eLoad (eAdd (eV dvTmp1) (eC 2))) 0 138 r1
    (by decide) (by decide) (by decide) hw1
    (sp_ev_load_c v1 (by omega) (by omega) (h1m _ (by omega)))
    (sp_need hrem hr1 (by decide) (by decide))
  have hr12 := sp_rem_lin hr1 hr2
  have h2m : ∀ x, 300 ≤ x → w2 x = wm x := fun x hx =>
    (f2 x (sp_32 hx) (sp_300_ne hx (by decide))).trans (h1m x hx)
  obtain ⟨w3, r3, e3, hr3, hw3, v3, f3⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvOpCnt (eLoad (eAdd (eV dvTmp1) (eC 3))) 0 138 r2
    (by decide) (by decide) (by decide) hw2
    (sp_ev_load_c ((f2 _ (by decide) (by decide)).trans v1) (by omega) (by omega)
      (h2m _ (by omega))) (sp_need hrem hr12 (by decide) (by decide))
  have hr13 := sp_rem_lin hr12 hr3
  obtain ⟨w4, r4, e4, hr4, hw4, v4, f4⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvWireOff (eV dvAux4) 0 48 r3 (by decide) (by decide) (by decide) hw3
    (sp_ev_v ((f3 _ (by decide) (by decide)).trans ((f2 _ (by decide) (by decide)).trans
      ((f1 _ (by decide) (by decide)).trans hA4)))) (sp_need hrem hr13 (by decide) (by decide))
  have hr14 := sp_rem_lin hr13 hr4
  have h4p0 : w4 pRow = kTot :=
    (f4 _ (by omega) (sp_300_ne (by omega) (by decide))).trans
      ((f3 _ (by omega) (sp_300_ne (by omega) (by decide))).trans
        ((h2m _ (by omega)).trans hP0))
  obtain ⟨w5, r5, e5, hr5, hw5, v5, f5⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvHidSum (eAdd (eV dvHidSum) (eLoad (eV dvTmp1))) 0 144 r4
    (by decide) (by decide) (by decide) hw4
    (sp_ev_add (sp_ev_v ((f4 _ (by decide) (by decide)).trans ((f3 _ (by decide) (by decide)).trans
        ((f2 _ (by decide) (by decide)).trans ((f1 _ (by decide) (by decide)).trans hHid)))))
      (sp_ev_load_v ((f4 _ (by decide) (by decide)).trans ((f3 _ (by decide) (by decide)).trans
        ((f2 _ (by decide) (by decide)).trans v1))) (by omega) h4p0) hHid_w)
    (sp_need hrem hr14 (by decide) (by decide))
  refine ⟨w5, r5, sp_seq hw hwm e1 (sp_seq hw hw1 e2 (sp_seq hw hw2 e3 (sp_seq hw hw3 e4 e5))),
    sp_rem_lin_le (sp_rem_lin hr14 hr5) (by decide) (by decide), hw5,
    (f5 _ (by decide) (by decide)).trans ((f4 _ (by decide) (by decide)).trans
      ((f3 _ (by decide) (by decide)).trans v2)),
    (f5 _ (by decide) (by decide)).trans ((f4 _ (by decide) (by decide)).trans v3),
    (f5 _ (by decide) (by decide)).trans v4, v5, fun x hx hn => ?_⟩
  rw [f5 x hx (sp_ne_of_not_mem (by decide) hn), f4 x hx (sp_ne_of_not_mem (by decide) hn),
    f3 x hx (sp_ne_of_not_mem (by decide) hn), f2 x hx (sp_ne_of_not_mem (by decide) hn),
    f1 x hx (sp_ne_of_not_mem (by decide) hn)]

private def spDemLoopClobs : List ℕ :=
  [dvI, dvIBnd, dvTmp1, dvTmp5, dvTmp6, dvTmp7] ++ emitEqBlockClobbers

private lemma sp_site_demLoop {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (libEqE : HExpr) (hdEq : libEqE.depth ≤ 31) (hvEq : libEqE.VarsIn 32 (2 ^ w))
    (libEq sRow demPtr nBits siteBase hp1 opStart hpCur rem : ℕ) (slices : List Slice)
    (hSR300 : 300 ≤ sRow) (hSR_hp : sRow + 3 ≤ hp1)
    (hDP300 : 300 ≤ demPtr) (hDP_hp : demPtr + 3 * slices.length ≤ hp1)
    (hOpLo : hp1 ≤ opStart) (hOpHi : opStart + 7 * slices.length ≤ hpCur)
    (hHp_w : hpCur + 4 * slices.length < 2 ^ w)
    (hSl : ∀ k : Fin slices.length,
      let sl := slices[k.val]'k.isLt
      let q := demPtr + 3 * k.val
      wm q = sl.srcOff ∧ nBits + wm (q + 1) = sl.dstOff ∧ wm (q + 2) = sl.len ∧
      siteBase + sl.srcOff < 2 ^ w ∧ sl.dstOff < 2 ^ w)
    (hwm : ∀ x, wm x < 2 ^ w) (hA3 : wm dvAux3 = sRow) (hA4 : wm dvAux4 = siteBase)
    (hS2 : wm dvS2Ptr = nBits) (hWA : wm dvWorkA = demPtr)
    (hSR2 : wm (sRow + 2) = slices.length)
    (hNOP : wm dvNewOpPtr = opStart) (hHp : wm dvHeap = hpCur)
    (hLibEq : ∀ wm', (∀ x, 32 ≤ x → x ∉ buildSubstDescClobs → x < hp1 → wm' x = wm x) →
      libEqE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' libEqE = some libEq)
    (hrem : 216 + slices.length * (emitEqBlockOpCost w libEqE + 66 * w + 864) ≤ rem) :
    let body := mSeqList
      [ hAssign dvTmp1 (eAdd (eV dvWorkA) (eMul (eC 3) (eV dvI))),
        hAssign dvTmp5 (eAdd (eV dvAux4) (eLoad (eV dvTmp1))),
        hAssign dvTmp6 (eAdd (eV dvS2Ptr) (eLoad (eAdd (eV dvTmp1) (eC 1)))),
        hAssign dvTmp7 (eLoad (eAdd (eV dvTmp1) (eC 2))),
        hEmitEqBlockOp libEqE ]
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (hForRange dvI dvIBnd (eC 0) (eLoad (eAdd (eV dvAux3) (eC 2))) body) wm om rem =
        some (wm', om, rem') ∧
      SpRem rem (216 + slices.length * (emitEqBlockOpCost w libEqE + 66 * w + 864)) rem' ∧
      (∀ x, wm' x < 2 ^ w) ∧
      wm' dvNewOpPtr = opStart + 7 * slices.length ∧
      wm' dvHeap = hpCur + 4 * slices.length ∧
      SymOpsMem wm' opStart hpCur (hpCur + 4 * slices.length)
        (slices.map fun s => eqBlockOp libEq (siteBase + s.srcOff) s.dstOff s.len) ∧
      (∀ x, 32 ≤ x → x ∉ spDemLoopClobs →
        (x < opStart ∨ opStart + 7 * slices.length ≤ x) →
        (x < hpCur ∨ hpCur + 4 * slices.length ≤ x) → wm' x = wm x) := by
  intro body
  have hhalf := sp_pow_half hw
  have hhp1_300 : 300 ≤ hp1 := le_trans (sp_ge_add hSR300) hSR_hp
  have hop300 : 300 ≤ opStart := le_trans hhp1_300 hOpLo
  have hop_hc : opStart ≤ hpCur := le_trans (Nat.le_add_right _ _) hOpHi
  have hhp1_hc : hp1 ≤ hpCur := le_trans hOpLo hop_hc
  have hhc300 : 300 ≤ hpCur := le_trans hop300 hop_hc
  have hhp1_w : hp1 < 2 ^ w := lt_of_le_of_lt (le_trans hhp1_hc (Nat.le_add_right _ _)) hHp_w
  have hnD_half : slices.length < 2 ^ (w - 1) := by omega
  let nD := slices.length
  let mkOp : Slice → SymOp := fun s => eqBlockOp libEq (siteBase + s.srcOff) s.dstOff s.len
  let stepC := emitEqBlockOpCost w libEqE + (66 * w + 690)
  let P : ℕ → (ℕ → ℕ) → Prop := fun m wm' =>
    wm' dvNewOpPtr = opStart + 7 * m ∧ wm' dvHeap = hpCur + 4 * m ∧
    SymOpsMem wm' opStart hpCur (hpCur + 4 * m) ((slices.take m).map mkOp) ∧
    (∀ x, 32 ≤ x → x ∉ spDemLoopClobs →
      (x < opStart ∨ opStart + 7 * m ≤ x) →
      (x < hpCur ∨ hpCur + 4 * m ≤ x) → wm' x = wm x)
  have hstep_eq : 0 * w + 216 + nD * (stepC + 174) =
      216 + nD * (emitEqBlockOpCost w libEqE + 66 * w + 864) := by
    dsimp only [stepC]; ring
  obtain ⟨wm', rem', he, hr, hw', hP⟩ := sp_for0 (R := R) (A := A) (u := u) (Dc := Dc) hw
    dvI dvIBnd (by decide) (by decide) (by decide) (eLoad (eAdd (eV dvAux3) (eC 2))) body
    0 216 stepC (by decide) (by decide) (by decide) wm om rem nD hwm (by dsimp only [nD]; omega)
    (fun w1 hf => sp_ev_load_c ((hf _ (by decide) (by decide)).trans hA3) (by omega) (by omega)
      ((hf _ (by omega) (sp_300_ne (by omega) (by decide))).trans hSR2)) P
    (fun _ w1 w2 hf ⟨hn, hh, hs, hk⟩ =>
      ⟨(hf _ (by decide)).symm.trans hn, (hf _ (by decide)).symm.trans hh,
        symOpsMem_frame hs (fun x _ _ => (hf x (by omega)).symm)
          (fun x _ _ => (hf x (by omega)).symm),
        fun x hx hnc r1 r2 => (hf x hx).symm.trans (hk x hx hnc r1 r2)⟩)
    (fun _ hf => ⟨by simpa using (hf _ (by decide) (by decide) (by decide)).trans hNOP,
      by simpa using (hf _ (by decide) (by decide) (by decide)).trans hHp,
      by simpa using symOpsMem_nil _ _ _ _,
      fun x hx hnc _ _ => hf x hx (sp_ne_of_not_mem (by decide) hnc)
        (sp_ne_of_not_mem (by decide) hnc)⟩)
    (fun k wm' om' rem' hk hik hbk ⟨hnop, hhp, hsym, hkp⟩ hwm' hrem' => by
      have hk_lt : k < slices.length := hk
      have hk_half : k < 2 ^ (w - 1) := lt_trans hk_lt hnD_half
      let sl := slices[k]'hk_lt
      let q := demPtr + 3 * k
      have hq300 : 300 ≤ q := sp_ge_add hDP300
      have hq0_hp : q < hp1 := sp_idx_lt0 hk_lt (by decide) hDP_hp
      have hq1_hp : q + 1 < hp1 := sp_idx_lt hk_lt (by decide : 1 < 3) hDP_hp
      have hq2_hp : q + 2 < hp1 := sp_idx_lt hk_lt (by decide : 2 < 3) hDP_hp
      obtain ⟨hq0, hq1, hq2, hsrc_w, hdst_w⟩ := hSl ⟨k, hk_lt⟩
      have hlo : ∀ x, 300 ≤ x → x < hp1 → wm' x = wm x := fun x hx1 hx2 =>
        hkp x (sp_32 hx1) (sp_not_mem_300 (by decide) hx1)
          (Or.inl (lt_of_lt_of_le hx2 hOpLo)) (Or.inl (lt_of_lt_of_le hx2 hhp1_hc))
      have hs : ∀ s, 32 ≤ s → s < 300 → s ∉ spDemLoopClobs → wm' s = wm s := fun s h1 h2 hn =>
        hkp s h1 hn (Or.inl (sp_lt_300 h2 hop300)) (Or.inl (sp_lt_300 h2 hhc300))
      obtain ⟨w1, r1, e1, hr1, hw1, v1, f1⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
        (om := om') hw dvTmp1 (eAdd (eV dvWorkA) (eMul (eC 3) (eV dvI))) 66 204 rem'
        (by decide) (by decide) (by decide) hwm'
        (sp_ev_add_cmul hw (by decide) ((hs _ (by decide) (by decide) (by decide)).trans hWA)
          hik hk_half (lt_trans hq0_hp hhp1_w)) (sp_need0_ext hrem' (by decide) (by decide))
      have h1m : ∀ x, 300 ≤ x → x < hp1 → w1 x = wm x := fun x h1 h2 =>
        (f1 x (sp_32 h1) (sp_300_ne h1 (by decide))).trans (hlo x h1 h2)
      obtain ⟨w2, r2, e2, hr2, hw2, v2, f2⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
        (om := om') hw dvTmp5 (eAdd (eV dvAux4) (eLoad (eV dvTmp1))) 0 144 r1
        (by decide) (by decide) (by decide) hw1
        (sp_ev_add (sp_ev_v ((f1 _ (by decide) (by decide)).trans
            ((hs _ (by decide) (by decide) (by decide)).trans hA4)))
          (sp_ev_load_v v1 (sp_32 hq300) ((h1m q hq300 hq0_hp).trans hq0)) hsrc_w)
        (sp_need_ext hrem' hr1 (by decide) (by decide))
      have hr12 := sp_rem_lin hr1 hr2
      have h2m : ∀ x, 300 ≤ x → x < hp1 → w2 x = wm x := fun x h1 h2 =>
        (f2 x (sp_32 h1) (sp_300_ne h1 (by decide))).trans (h1m x h1 h2)
      obtain ⟨w3, r3, e3, hr3, hw3, v3, f3⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
        (om := om') hw dvTmp6 (eAdd (eV dvS2Ptr) (eLoad (eAdd (eV dvTmp1) (eC 1)))) 0 204 r2
        (by decide) (by decide) (by decide) hw2
        (sp_ev_eq sl.dstOff (sp_ev_add (sp_ev_v ((f2 _ (by decide) (by decide)).trans
              ((f1 _ (by decide) (by decide)).trans
                ((hs _ (by decide) (by decide) (by decide)).trans hS2))))
            (sp_ev_load_c ((f2 _ (by decide) (by decide)).trans v1) (sp_32 hq300)
              (lt_trans hq1_hp hhp1_w) (h2m (q + 1) (sp_ge_add hq300) hq1_hp))
            (by rw [hq1]; exact hdst_w)) hq1)
        (sp_need_ext hrem' hr12 (by decide) (by decide))
      have hr13 := sp_rem_lin hr12 hr3
      have h3m : ∀ x, 300 ≤ x → x < hp1 → w3 x = wm x := fun x h1 h2 =>
        (f3 x (sp_32 h1) (sp_300_ne h1 (by decide))).trans (h2m x h1 h2)
      obtain ⟨w4, r4, e4, hr4, hw4, v4, f4⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
        (om := om') hw dvTmp7 (eLoad (eAdd (eV dvTmp1) (eC 2))) 0 138 r3
        (by decide) (by decide) (by decide) hw3
        (sp_ev_load_c ((f3 _ (by decide) (by decide)).trans ((f2 _ (by decide) (by decide)).trans
            v1)) (sp_32 hq300) (lt_trans hq2_hp hhp1_w)
          ((h3m (q + 2) (sp_ge_add hq300) hq2_hp).trans hq2))
        (sp_need_ext hrem' hr13 (by decide) (by decide))
      have hr14 := sp_rem_lin hr13 hr4
      have hk4 : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp5, dvTmp6, dvTmp7] → w4 x = wm' x :=
        fun x hx hn => by
          rw [f4 x hx (sp_ne_of_not_mem (by decide) hn), f3 x hx (sp_ne_of_not_mem (by decide) hn),
            f2 x hx (sp_ne_of_not_mem (by decide) hn), f1 x hx (sp_ne_of_not_mem (by decide) hn)]
      let opA := opStart + 7 * k
      let hpA := hpCur + 4 * k
      have hopA3 : 300 ≤ opA := sp_ge_add hop300
      have hhpA3 : 300 ≤ hpA := sp_ge_add hhc300
      have hopA_succ : opStart + 7 * (k + 1) = opA + 7 := by
        dsimp only [opA]; rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
      have hhpA_succ : hpCur + 4 * (k + 1) = hpA + 4 := by
        dsimp only [hpA]; rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
      have hopA_hc : opA + 7 ≤ hpCur := sp_idx_lt hk_lt (by decide : 6 < 7) hOpHi
      have hhpA_w : hpA + 4 < 2 ^ w :=
        lt_of_le_of_lt (sp_idx_lt hk_lt (by decide : 3 < 4) le_rfl) hHp_w
      have hopA_w : opA + 7 < 2 ^ w := lt_of_le_of_lt (sp_ge_add (sp_ge_add hopA_hc)) hhpA_w
      obtain ⟨w5, r5, e5, hr5, h5_nop, h5_hp, h5_op, f5⟩ :=
        evalMemStmt_hEmitEqBlockOp (R := R) (A := A) (u := u) (Dc := Dc) (om := om') (rem := r4)
          hw libEqE libEq (siteBase + sl.srcOff) sl.dstOff sl.len opA hpCur hpA hdEq hvEq
          hopA3 hhpA3 hopA_w hhpA_w (Or.inl (sp_ge_add hopA_hc)) (Nat.le_add_right _ _) hw4
          ((f4 _ (by decide) (by decide)).trans ((f3 _ (by decide) (by decide)).trans v2))
          ((f4 _ (by decide) (by decide)).trans v3) v4
          ((hk4 _ (by decide) (by decide)).trans hnop) ((hk4 _ (by decide) (by decide)).trans hhp)
          (fun w'' hf => hLibEq w'' fun x hx hnc hlt =>
            (hf x hx (sp_ne_of_not_mem (by decide) hnc)
              (Or.inl (lt_of_lt_of_le hlt (sp_ge_add hOpLo)))
              (Or.inl (lt_of_lt_of_le hlt (sp_ge_add hhp1_hc)))).trans
              ((hk4 x hx (sp_not_mem_sub (by decide) hnc)).trans
                (hkp x hx (sp_not_mem_sub (by decide) hnc)
                  (Or.inl (lt_of_lt_of_le hlt hOpLo)) (Or.inl (lt_of_lt_of_le hlt hhp1_hc)))))
          (sp_need_E hrem' hr14 (by decide) (by decide))
      have hrem5 : SpRem rem' stepC r5 := sp_rem_lin_E hr14 hr5 (by decide) (by decide)
      clear hr5
      let clobB : List ℕ := [dvTmp1, dvTmp5, dvTmp6, dvTmp7] ++ emitEqBlockClobbers
      have hk5 : ∀ x, 32 ≤ x → x ∉ clobB → (x < opA ∨ opA + 7 ≤ x) →
          (x < hpA ∨ hpA + 4 ≤ x) → w5 x = wm' x := fun x hx hn rO rH =>
        (f5 x hx (sp_not_mem_sub (by decide) hn) rO rH).trans
          (hk4 x hx (sp_not_mem_sub (by decide) hn))
      have hplen : ((slices.take k).map mkOp).length = k := by
        rw [List.length_map, List.length_take_of_le hk_lt.le]
      have hprev5 : SymOpsMem w5 opStart hpCur (hpA + 4) ((slices.take k).map mkOp) :=
        symOpsMem_mono le_rfl (Nat.le_add_right _ _)
          (symOpsMem_frame hsym
            (fun x hx1 hx2 => by
              have hx3 : 300 ≤ x := le_trans hop300 hx1
              rw [hplen] at hx2
              exact hk5 x (sp_32 hx3) (sp_not_mem_300 (by decide) hx3) (Or.inl hx2)
                (Or.inl (lt_of_lt_of_le hx2
                  (sp_ge_add (le_trans (Nat.le_add_right _ _) hopA_hc)))))
            (fun x hx1 hx2 => by
              have hx3 : 300 ≤ x := le_trans hhc300 hx1
              exact hk5 x (sp_32 hx3) (sp_not_mem_300 (by decide) hx3)
                (Or.inr (le_trans hopA_hc hx1)) (Or.inl hx2)))
      have hsym5 : SymOpsMem w5 opStart hpCur (hpCur + 4 * (k + 1))
          ((slices.take (k + 1)).map mkOp) := by
        rw [sp_take_succ slices hk_lt, List.map_append, List.map_singleton, hhpA_succ]
        exact symOpsMem_append_eq hprev5 (by rw [hplen]; exact sp_symOpsMem_singleton h5_op)
      refine ⟨w5, r5, sp_seq hw hwm' e1 (sp_seq hw hw1 e2 (sp_seq hw hw2 e3
          (sp_seq hw hw3 e4 e5))), sp_rem_out hrem5,
        (hk5 dvI (by decide) (by decide) (Or.inl (sp_lt_300 (by decide) hopA3))
          (Or.inl (sp_lt_300 (by decide) hhpA3))).trans hik,
        (hk5 dvIBnd (by decide) (by decide) (Or.inl (sp_lt_300 (by decide) hopA3))
          (Or.inl (sp_lt_300 (by decide) hhpA3))).trans hbk,
        by rw [Function.update_of_ne (by decide), h5_nop, hopA_succ],
        by rw [Function.update_of_ne (by decide), h5_hp, hhpA_succ],
        symOpsMem_frame hsym5
          (fun x hx1 _ => Function.update_of_ne (sp_300_ne (le_trans hop300 hx1) (by decide)) _ _)
          (fun x hx1 _ => Function.update_of_ne (sp_300_ne (le_trans hhc300 hx1) (by decide)) _ _),
        fun x hx hnc rO rH => by
          rw [hopA_succ] at rO; rw [hhpA_succ] at rH
          rw [Function.update_of_ne (sp_ne_of_not_mem (by decide) hnc)]
          exact (hk5 x hx (sp_not_mem_sub (by decide) hnc)
            (sp_rg_sub (Nat.le_add_right _ _) le_rfl rO)
            (sp_rg_sub (Nat.le_add_right _ _) le_rfl rH)).trans
            (hkp x hx hnc (sp_rg_sub le_rfl (Nat.le_add_right _ _) rO)
              (sp_rg_sub le_rfl (Nat.le_add_right _ _) rH))⟩)
    (by rw [hstep_eq]; exact hrem)
  rw [hstep_eq] at hr
  rcases hP with ⟨hnop, hhp, hsym, hkp⟩
  rw [List.take_length] at hsym
  exact ⟨wm', rem', he, hr, hw', hnop, hhp, hsym, hkp⟩

private def spSupLoopClobs : List ℕ :=
  [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvSubstCurOff] ++
    emitEqBlockClobbers

private lemma sp_site_supPre8 {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (supPtr wdArr naoP k γIdx numΓ nE numA' siteBase curOff eVal aVal dVal len dstOff rem : ℕ)
    (hSP300 : 300 ≤ supPtr) (hSP_w : supPtr + 3 * k + 2 < 2 ^ w)
    (hWd300 : 300 ≤ wdArr) (hWd_w : wdArr + numΓ * nE < 2 ^ w)
    (hNao300 : 300 ≤ naoP) (hNao_w : naoP + 2 * numA' < 2 ^ w)
    (hk_half : k < 2 ^ (w - 1)) (hnE_half : nE < 2 ^ (w - 1)) (hA'_half : numA' < 2 ^ (w - 1))
    (hg : γIdx < numΓ) (he : eVal < nE) (ha : aVal < numA') (hd : dVal < 2)
    (hOff_w : siteBase + curOff + len < 2 ^ w)
    (hwm : ∀ x, wm x < 2 ^ w) (hWB : wm dvWorkB = supPtr) (hI : wm dvI = k)
    (hWA : wm dvSubstWdArr = wdArr) (hRK : wm dvRoundK = γIdx) (hWH : wm dvWorkH = nE)
    (hA4 : wm dvAux4 = siteBase) (hCO : wm dvSubstCurOff = curOff) (hWE : wm dvWorkE = naoP)
    (hq0 : wm (supPtr + 3 * k) = eVal) (hq1 : wm (supPtr + 3 * k + 1) = aVal)
    (hq2 : wm (supPtr + 3 * k + 2) = dVal)
    (hwd : wm (wdArr + γIdx * nE + eVal) = len)
    (hnao : wm (naoP + 2 * aVal + dVal) = dstOff)
    (hrem : 198 * w + 1392 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mSeqList
        [ hAssign dvTmp1 (eAdd (eV dvWorkB) (eMul (eC 3) (eV dvI))),
          hAssign dvTmp2 (eLoad (eV dvTmp1)),
          hAssign dvTmp3 (eLoad (eAdd (eV dvTmp1) (eC 1))),
          hAssign dvTmp4 (eLoad (eAdd (eV dvTmp1) (eC 2))),
          hAssign dvTmp7 (eLoad (eAdd (eV dvSubstWdArr)
            (eAdd (eMul (eV dvRoundK) (eV dvWorkH)) (eV dvTmp2)))),
          hAssign dvTmp5 (eAdd (eV dvAux4) (eV dvSubstCurOff)),
          hAssign dvTmp6 (eLoad (eAdd (eV dvWorkE)
            (eAdd (eMul (eC 2) (eV dvTmp3)) (eV dvTmp4)))),
          hAssign dvSubstCurOff (eAdd (eV dvSubstCurOff) (eV dvTmp7)) ]) wm om rem =
        some (wm', om, rem') ∧
      SpRem rem (198 * w + 1392) rem' ∧ (∀ x, wm' x < 2 ^ w) ∧
      wm' dvTmp5 = siteBase + curOff ∧ wm' dvTmp6 = dstOff ∧ wm' dvTmp7 = len ∧
      wm' dvSubstCurOff = curOff + len ∧
      (∀ x, 32 ≤ x →
        x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvSubstCurOff] →
        wm' x = wm x) := by
  have hge : γIdx * nE + eVal < numΓ * nE := sp_2d_lt hg he
  have ha_half : aVal < 2 ^ (w - 1) := lt_trans ha hA'_half
  obtain ⟨w1, r1, e1, hr1, hw1, v1, f1⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvTmp1 (eAdd (eV dvWorkB) (eMul (eC 3) (eV dvI))) 66 204 rem
    (by decide) (by decide) (by decide) hwm
    (sp_ev_add_cmul hw (by decide) hWB hI hk_half (by omega))
    (sp_need0 hrem (by decide) (by decide))
  have m1 : ∀ x, 300 ≤ x → w1 x = wm x := fun x hx => f1 x (sp_32 hx) (sp_300_ne hx (by decide))
  obtain ⟨w2, r2, e2, hr2, hw2, v2, f2⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvTmp2 (eLoad (eV dvTmp1)) 0 78 r1 (by decide) (by decide) (by decide) hw1
    (sp_ev_load_v v1 (by omega) ((m1 _ (by omega)).trans hq0))
    (sp_need hrem hr1 (by decide) (by decide))
  have hr12 := sp_rem_lin hr1 hr2
  have m2 : ∀ x, 300 ≤ x → w2 x = wm x := fun x hx =>
    (f2 x (sp_32 hx) (sp_300_ne hx (by decide))).trans (m1 x hx)
  obtain ⟨w3, r3, e3, hr3, hw3, v3, f3⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvTmp3 (eLoad (eAdd (eV dvTmp1) (eC 1))) 0 138 r2
    (by decide) (by decide) (by decide) hw2
    (sp_ev_load_c ((f2 _ (by decide) (by decide)).trans v1) (by omega) (by omega)
      ((m2 _ (by omega)).trans hq1)) (sp_need hrem hr12 (by decide) (by decide))
  have hr13 := sp_rem_lin hr12 hr3
  have m3 : ∀ x, 300 ≤ x → w3 x = wm x := fun x hx =>
    (f3 x (sp_32 hx) (sp_300_ne hx (by decide))).trans (m2 x hx)
  obtain ⟨w4, r4, e4, hr4, hw4, v4, f4⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvTmp4 (eLoad (eAdd (eV dvTmp1) (eC 2))) 0 138 r3
    (by decide) (by decide) (by decide) hw3
    (sp_ev_load_c ((f3 _ (by decide) (by decide)).trans ((f2 _ (by decide) (by decide)).trans v1))
      (by omega) (by omega) ((m3 _ (by omega)).trans hq2))
    (sp_need hrem hr13 (by decide) (by decide))
  have hr14 := sp_rem_lin hr13 hr4
  have k4 : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4] → w4 x = wm x := fun x hx hn => by
    rw [f4 x hx (sp_ne_of_not_mem (by decide) hn), f3 x hx (sp_ne_of_not_mem (by decide) hn),
      f2 x hx (sp_ne_of_not_mem (by decide) hn), f1 x hx (sp_ne_of_not_mem (by decide) hn)]
  obtain ⟨w5, r5, e5, hr5, hw5, v5, f5⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvTmp7 (eLoad (eAdd (eV dvSubstWdArr)
      (eAdd (eMul (eV dvRoundK) (eV dvWorkH)) (eV dvTmp2)))) 66 306 r4
    (by decide) (by decide) (by decide) hw4
    (sp_ev_load (sp_ev_eq (wdArr + γIdx * nE + eVal)
      (sp_ev_add (sp_ev_v ((k4 _ (by decide) (by decide)).trans hWA))
        (sp_ev_add (sp_ev_mul (sp_ev_v ((k4 _ (by decide) (by decide)).trans hRK))
            (sp_ev_v ((k4 _ (by decide) (by decide)).trans hWH)) (by omega) hnE_half)
          (sp_ev_v ((f4 _ (by decide) (by decide)).trans ((f3 _ (by decide) (by decide)).trans v2)))
          (by omega)) (by omega)) (Nat.add_assoc _ _ _).symm)
      (by omega) ((k4 _ (by omega) (sp_not_mem_300 (by decide) (by omega))).trans hwd))
    (sp_need hrem hr14 (by decide) (by decide))
  have hr15 := sp_rem_lin hr14 hr5
  have h5_co : w5 dvSubstCurOff = curOff :=
    (f5 _ (by decide) (by decide)).trans ((k4 _ (by decide) (by decide)).trans hCO)
  obtain ⟨w6, r6, e6, hr6, hw6, v6, f6⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvTmp5 (eAdd (eV dvAux4) (eV dvSubstCurOff)) 0 114 r5
    (by decide) (by decide) (by decide) hw5
    (sp_ev_add (sp_ev_v ((f5 _ (by decide) (by decide)).trans
        ((k4 _ (by decide) (by decide)).trans hA4))) (sp_ev_v h5_co) (by omega))
    (sp_need hrem hr15 (by decide) (by decide))
  have hr16 := sp_rem_lin hr15 hr6
  have h6_nao : w6 (naoP + 2 * aVal + dVal) = dstOff :=
    (f6 _ (by omega) (sp_300_ne (by omega) (by decide))).trans
      ((f5 _ (by omega) (sp_300_ne (by omega) (by decide))).trans
        ((k4 _ (by omega) (sp_not_mem_300 (by decide) (by omega))).trans hnao))
  obtain ⟨w7, r7, e7, hr7, hw7, v7, f7⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvTmp6 (eLoad (eAdd (eV dvWorkE)
      (eAdd (eMul (eC 2) (eV dvTmp3)) (eV dvTmp4)))) 66 300 r6
    (by decide) (by decide) (by decide) hw6
    (sp_ev_load (sp_ev_eq (naoP + 2 * aVal + dVal)
      (sp_ev_add (sp_ev_v ((f6 _ (by decide) (by decide)).trans
          ((f5 _ (by decide) (by decide)).trans ((k4 _ (by decide) (by decide)).trans hWE))))
        (sp_ev_add (sp_ev_cmul hw (by decide)
            ((f6 _ (by decide) (by decide)).trans ((f5 _ (by decide) (by decide)).trans
              ((f4 _ (by decide) (by decide)).trans v3))) ha_half (by omega))
          (sp_ev_v ((f6 _ (by decide) (by decide)).trans ((f5 _ (by decide) (by decide)).trans v4)))
          (by omega)) (by omega)) (Nat.add_assoc _ _ _).symm)
      (by omega) h6_nao) (sp_need hrem hr16 (by decide) (by decide))
  have hr17 := sp_rem_lin hr16 hr7
  obtain ⟨w8, r8, e8, hr8, hw8, v8, f8⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvSubstCurOff (eAdd (eV dvSubstCurOff) (eV dvTmp7)) 0 114 r7
    (by decide) (by decide) (by decide) hw7
    (sp_ev_add (sp_ev_v ((f7 _ (by decide) (by decide)).trans
        ((f6 _ (by decide) (by decide)).trans h5_co)))
      (sp_ev_v ((f7 _ (by decide) (by decide)).trans ((f6 _ (by decide) (by decide)).trans v5)))
      (by omega)) (sp_need hrem hr17 (by decide) (by decide))
  refine ⟨w8, r8, sp_seq hw hwm e1 (sp_seq hw hw1 e2 (sp_seq hw hw2 e3 (sp_seq hw hw3 e4
      (sp_seq hw hw4 e5 (sp_seq hw hw5 e6 (sp_seq hw hw6 e7 e8)))))),
    sp_rem_lin_le (sp_rem_lin hr17 hr8) (by decide) (by decide), hw8,
    (f8 _ (by decide) (by decide)).trans ((f7 _ (by decide) (by decide)).trans v6),
    (f8 _ (by decide) (by decide)).trans v7,
    (f8 _ (by decide) (by decide)).trans ((f7 _ (by decide) (by decide)).trans
      ((f6 _ (by decide) (by decide)).trans v5)), v8, fun x hx hn => ?_⟩
  rw [f8 x hx (sp_ne_of_not_mem (by decide) hn), f7 x hx (sp_ne_of_not_mem (by decide) hn),
    f6 x hx (sp_ne_of_not_mem (by decide) hn), f5 x hx (sp_ne_of_not_mem (by decide) hn),
    k4 x hx (sp_not_mem_sub (by decide) hn)]

private lemma sp_site_supLoop {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (libEqE : HExpr) (hdEq : libEqE.depth ≤ 31) (hvEq : libEqE.VarsIn 32 (2 ^ w))
    (libEq sRow supPtr wdArr naoP γIdx numΓ nE numA' siteBase off0 hp1 opStart hpCur rem : ℕ)
    (slices : List Slice)
    (hSR300 : 300 ≤ sRow) (hSR_hp : sRow + 5 ≤ hp1)
    (hSP300 : 300 ≤ supPtr) (hSP_hp : supPtr + 3 * slices.length ≤ hp1)
    (hWd300 : 300 ≤ wdArr) (hWd_hp : wdArr + numΓ * nE ≤ hp1)
    (hNao300 : 300 ≤ naoP) (hNao_hp : naoP + 2 * numA' ≤ hp1)
    (hg : γIdx < numΓ) (hnE_half : nE < 2 ^ (w - 1)) (hA'_half : numA' < 2 ^ (w - 1))
    (hOpLo : hp1 ≤ opStart) (hOpHi : opStart + 7 * slices.length ≤ hpCur)
    (hHp_w : hpCur + 4 * slices.length < 2 ^ w)
    (hSl : ∀ k : Fin slices.length,
      let sl := slices[k.val]'k.isLt
      let q := supPtr + 3 * k.val
      wm q < nE ∧ wm (q + 1) < numA' ∧ wm (q + 2) < 2 ∧
      sl.srcOff = off0 + ((slices.take k.val).map Slice.len).sum ∧
      wm (wdArr + γIdx * nE + wm q) = sl.len ∧
      wm (naoP + 2 * wm (q + 1) + wm (q + 2)) = sl.dstOff ∧
      siteBase + sl.srcOff + sl.len < 2 ^ w)
    (hwm : ∀ x, wm x < 2 ^ w) (hA3 : wm dvAux3 = sRow) (hA4 : wm dvAux4 = siteBase)
    (hWB : wm dvWorkB = supPtr) (hWA : wm dvSubstWdArr = wdArr)
    (hRK : wm dvRoundK = γIdx) (hWH : wm dvWorkH = nE) (hWE : wm dvWorkE = naoP)
    (hCO : wm dvSubstCurOff = off0) (hSR4 : wm (sRow + 4) = slices.length)
    (hNOP : wm dvNewOpPtr = opStart) (hHp : wm dvHeap = hpCur)
    (hLibEq : ∀ wm', (∀ x, 32 ≤ x → x ∉ buildSubstDescClobs → x < hp1 → wm' x = wm x) →
      libEqE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' libEqE = some libEq)
    (hrem : 216 + slices.length * (emitEqBlockOpCost w libEqE + 198 * w + 1566) ≤ rem) :
    let body := mSeqList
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
        hEmitEqBlockOp libEqE ]
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (hForRange dvI dvIBnd (eC 0) (eLoad (eAdd (eV dvAux3) (eC 4))) body) wm om rem =
        some (wm', om, rem') ∧
      SpRem rem (216 + slices.length * (emitEqBlockOpCost w libEqE + 198 * w + 1566)) rem' ∧
      (∀ x, wm' x < 2 ^ w) ∧
      wm' dvNewOpPtr = opStart + 7 * slices.length ∧
      wm' dvHeap = hpCur + 4 * slices.length ∧
      SymOpsMem wm' opStart hpCur (hpCur + 4 * slices.length)
        (slices.map fun s => eqBlockOp libEq (siteBase + s.srcOff) s.dstOff s.len) ∧
      (∀ x, 32 ≤ x → x ∉ spSupLoopClobs →
        (x < opStart ∨ opStart + 7 * slices.length ≤ x) →
        (x < hpCur ∨ hpCur + 4 * slices.length ≤ x) → wm' x = wm x) := by
  intro body
  have hhalf := sp_pow_half hw
  have hhp1_300 : 300 ≤ hp1 := le_trans (sp_ge_add hSR300) hSR_hp
  have hop300 : 300 ≤ opStart := le_trans hhp1_300 hOpLo
  have hop_hc : opStart ≤ hpCur := le_trans (Nat.le_add_right _ _) hOpHi
  have hhp1_hc : hp1 ≤ hpCur := le_trans hOpLo hop_hc
  have hhc300 : 300 ≤ hpCur := le_trans hop300 hop_hc
  have hhp1_w : hp1 < 2 ^ w := lt_of_le_of_lt (le_trans hhp1_hc (Nat.le_add_right _ _)) hHp_w
  have hnS_half : slices.length < 2 ^ (w - 1) := by omega
  let nS := slices.length
  let mkOp : Slice → SymOp := fun s => eqBlockOp libEq (siteBase + s.srcOff) s.dstOff s.len
  let stepC := emitEqBlockOpCost w libEqE + (198 * w + 1392)
  let P : ℕ → (ℕ → ℕ) → Prop := fun m wm' =>
    wm' dvNewOpPtr = opStart + 7 * m ∧ wm' dvHeap = hpCur + 4 * m ∧
    wm' dvSubstCurOff = off0 + ((slices.take m).map Slice.len).sum ∧
    SymOpsMem wm' opStart hpCur (hpCur + 4 * m) ((slices.take m).map mkOp) ∧
    (∀ x, 32 ≤ x → x ∉ spSupLoopClobs →
      (x < opStart ∨ opStart + 7 * m ≤ x) →
      (x < hpCur ∨ hpCur + 4 * m ≤ x) → wm' x = wm x)
  have hstep_eq : 0 * w + 216 + nS * (stepC + 174) =
      216 + nS * (emitEqBlockOpCost w libEqE + 198 * w + 1566) := by
    dsimp only [stepC]; ring
  obtain ⟨wm', rem', he, hr, hw', hP⟩ := sp_for0 (R := R) (A := A) (u := u) (Dc := Dc) hw
    dvI dvIBnd (by decide) (by decide) (by decide) (eLoad (eAdd (eV dvAux3) (eC 4))) body
    0 216 stepC (by decide) (by decide) (by decide) wm om rem nS hwm (by dsimp only [nS]; omega)
    (fun w1 hf => sp_ev_load_c ((hf _ (by decide) (by decide)).trans hA3) (by omega) (by omega)
      ((hf _ (by omega) (sp_300_ne (by omega) (by decide))).trans hSR4)) P
    (fun _ w1 w2 hf ⟨hn, hh, hco, hs, hk⟩ =>
      ⟨(hf _ (by decide)).symm.trans hn, (hf _ (by decide)).symm.trans hh,
        (hf _ (by decide)).symm.trans hco,
        symOpsMem_frame hs (fun x _ _ => (hf x (by omega)).symm)
          (fun x _ _ => (hf x (by omega)).symm),
        fun x hx hnc r1 r2 => (hf x hx).symm.trans (hk x hx hnc r1 r2)⟩)
    (fun _ hf => ⟨by simpa using (hf _ (by decide) (by decide) (by decide)).trans hNOP,
      by simpa using (hf _ (by decide) (by decide) (by decide)).trans hHp,
      by simpa using (hf _ (by decide) (by decide) (by decide)).trans hCO,
      by simpa using symOpsMem_nil _ _ _ _,
      fun x hx hnc _ _ => hf x hx (sp_ne_of_not_mem (by decide) hnc)
        (sp_ne_of_not_mem (by decide) hnc)⟩)
    (fun k wm' om' rem' hk hik hbk ⟨hnop, hhp, hco, hsym, hkp⟩ hwm' hrem' => by
      have hk_lt : k < slices.length := hk
      have hk_half : k < 2 ^ (w - 1) := lt_trans hk_lt hnS_half
      let sl := slices[k]'hk_lt
      let q := supPtr + 3 * k
      have hq300 : 300 ≤ q := sp_ge_add hSP300
      have hq0_hp : q < hp1 := sp_idx_lt0 hk_lt (by decide) hSP_hp
      have hq1_hp : q + 1 < hp1 := sp_idx_lt hk_lt (by decide : 1 < 3) hSP_hp
      have hq2_hp : q + 2 < hp1 := sp_idx_lt hk_lt (by decide : 2 < 3) hSP_hp
      obtain ⟨he_lt, ha_lt, hd_lt, hsrc_eq, hwd_eq, hnao_eq, hoff_w⟩ := hSl ⟨k, hk_lt⟩
      have hge : γIdx * nE + wm q < numΓ * nE := sp_2d_lt hg he_lt
      have hwd_lt : wdArr + γIdx * nE + wm q < hp1 := by
        rw [Nat.add_assoc]; exact sp_add_lt_of_le hWd_hp hge
      have hnao_lt : naoP + 2 * wm (q + 1) + wm (q + 2) < hp1 := sp_idx_lt ha_lt hd_lt hNao_hp
      have hlo : ∀ x, 300 ≤ x → x < hp1 → wm' x = wm x := fun x hx1 hx2 =>
        hkp x (sp_32 hx1) (sp_not_mem_300 (by decide) hx1)
          (Or.inl (lt_of_lt_of_le hx2 hOpLo)) (Or.inl (lt_of_lt_of_le hx2 hhp1_hc))
      have hs : ∀ s, 32 ≤ s → s < 300 → s ∉ spSupLoopClobs → wm' s = wm s := fun s h1 h2 hn =>
        hkp s h1 hn (Or.inl (sp_lt_300 h2 hop300)) (Or.inl (sp_lt_300 h2 hhc300))
      obtain ⟨w1, r1, e1, hr1, hw1, v5, v6, v7, vco, f1⟩ :=
        sp_site_supPre8 (R := R) (A := A) (u := u) (Dc := Dc) (om := om') hw
          supPtr wdArr naoP k γIdx numΓ nE numA' siteBase sl.srcOff
          (wm q) (wm (q + 1)) (wm (q + 2)) sl.len sl.dstOff rem'
          hSP300 (lt_trans hq2_hp hhp1_w) hWd300 (lt_of_le_of_lt hWd_hp hhp1_w)
          hNao300 (lt_of_le_of_lt hNao_hp hhp1_w)
          hk_half hnE_half hA'_half hg he_lt ha_lt hd_lt hoff_w hwm'
          ((hs _ (by decide) (by decide) (by decide)).trans hWB) hik
          ((hs _ (by decide) (by decide) (by decide)).trans hWA)
          ((hs _ (by decide) (by decide) (by decide)).trans hRK)
          ((hs _ (by decide) (by decide) (by decide)).trans hWH)
          ((hs _ (by decide) (by decide) (by decide)).trans hA4)
          (hco.trans hsrc_eq.symm)
          ((hs _ (by decide) (by decide) (by decide)).trans hWE)
          (hlo q hq300 hq0_hp) (hlo (q + 1) (sp_ge_add hq300) hq1_hp)
          (hlo (q + 2) (sp_ge_add hq300) hq2_hp)
          ((hlo _ (sp_ge_add (sp_ge_add hWd300)) hwd_lt).trans hwd_eq)
          ((hlo _ (sp_ge_add (sp_ge_add hNao300)) hnao_lt).trans hnao_eq)
          (sp_need0_ext hrem' (by decide) (by decide))
      let opA := opStart + 7 * k
      let hpA := hpCur + 4 * k
      have hopA3 : 300 ≤ opA := sp_ge_add hop300
      have hhpA3 : 300 ≤ hpA := sp_ge_add hhc300
      have hopA_succ : opStart + 7 * (k + 1) = opA + 7 := by
        dsimp only [opA]; rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
      have hhpA_succ : hpCur + 4 * (k + 1) = hpA + 4 := by
        dsimp only [hpA]; rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
      have hopA_hc : opA + 7 ≤ hpCur := sp_idx_lt hk_lt (by decide : 6 < 7) hOpHi
      have hhpA_w : hpA + 4 < 2 ^ w :=
        lt_of_le_of_lt (sp_idx_lt hk_lt (by decide : 3 < 4) le_rfl) hHp_w
      have hopA_w : opA + 7 < 2 ^ w := lt_of_le_of_lt (sp_ge_add (sp_ge_add hopA_hc)) hhpA_w
      obtain ⟨w2, r2, e2, hr2, h2_nop, h2_hp, h2_op, f2⟩ :=
        evalMemStmt_hEmitEqBlockOp (R := R) (A := A) (u := u) (Dc := Dc) (om := om') (rem := r1)
          hw libEqE libEq (siteBase + sl.srcOff) sl.dstOff sl.len opA hpCur hpA hdEq hvEq
          hopA3 hhpA3 hopA_w hhpA_w (Or.inl (sp_ge_add hopA_hc)) (Nat.le_add_right _ _) hw1
          v5 v6 v7 ((f1 _ (by decide) (by decide)).trans hnop)
          ((f1 _ (by decide) (by decide)).trans hhp)
          (fun w'' hf => hLibEq w'' fun x hx hnc hlt =>
            (hf x hx (sp_ne_of_not_mem (by decide) hnc)
              (Or.inl (lt_of_lt_of_le hlt (sp_ge_add hOpLo)))
              (Or.inl (lt_of_lt_of_le hlt (sp_ge_add hhp1_hc)))).trans
              ((f1 x hx (sp_not_mem_sub (by decide) hnc)).trans
                (hkp x hx (sp_not_mem_sub (by decide) hnc)
                  (Or.inl (lt_of_lt_of_le hlt hOpLo)) (Or.inl (lt_of_lt_of_le hlt hhp1_hc)))))
          (sp_need_E hrem' hr1 (by decide) (by decide))
      have hrem2 : SpRem rem' stepC r2 := sp_rem_lin_E hr1 hr2 (by decide) (by decide)
      clear hr2
      let clobB : List ℕ :=
        [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvSubstCurOff] ++
          emitEqBlockClobbers
      have hk2 : ∀ x, 32 ≤ x → x ∉ clobB → (x < opA ∨ opA + 7 ≤ x) →
          (x < hpA ∨ hpA + 4 ≤ x) → w2 x = wm' x := fun x hx hn rO rH =>
        (f2 x hx (sp_not_mem_sub (by decide) hn) rO rH).trans
          (f1 x hx (sp_not_mem_sub (by decide) hn))
      have hplen : ((slices.take k).map mkOp).length = k := by
        rw [List.length_map, List.length_take_of_le hk_lt.le]
      have hprev2 : SymOpsMem w2 opStart hpCur (hpA + 4) ((slices.take k).map mkOp) :=
        symOpsMem_mono le_rfl (Nat.le_add_right _ _)
          (symOpsMem_frame hsym
            (fun x hx1 hx2 => by
              have hx3 : 300 ≤ x := le_trans hop300 hx1
              rw [hplen] at hx2
              exact hk2 x (sp_32 hx3) (sp_not_mem_300 (by decide) hx3) (Or.inl hx2)
                (Or.inl (lt_of_lt_of_le hx2
                  (sp_ge_add (le_trans (Nat.le_add_right _ _) hopA_hc)))))
            (fun x hx1 hx2 => by
              have hx3 : 300 ≤ x := le_trans hhc300 hx1
              exact hk2 x (sp_32 hx3) (sp_not_mem_300 (by decide) hx3)
                (Or.inr (le_trans hopA_hc hx1)) (Or.inl hx2)))
      have hsym2 : SymOpsMem w2 opStart hpCur (hpCur + 4 * (k + 1))
          ((slices.take (k + 1)).map mkOp) := by
        rw [sp_take_succ slices hk_lt, List.map_append, List.map_singleton, hhpA_succ]
        exact symOpsMem_append_eq hprev2 (by rw [hplen]; exact sp_symOpsMem_singleton h2_op)
      have e12 : evalMemStmt w R A u Dc body wm' om' rem' = some (w2, om', r2) :=
        sp_mSeq_append hw _ [hEmitEqBlockOp libEqE]
          (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hwm' e1 e2
      have h2_co : w2 dvSubstCurOff = sl.srcOff + sl.len :=
        (f2 _ (by decide) (by decide) (Or.inl (sp_lt_300 (by decide) hopA3))
          (Or.inl (sp_lt_300 (by decide) hhpA3))).trans vco
      refine ⟨w2, r2, e12, sp_rem_out hrem2,
        (hk2 dvI (by decide) (by decide) (Or.inl (sp_lt_300 (by decide) hopA3))
          (Or.inl (sp_lt_300 (by decide) hhpA3))).trans hik,
        (hk2 dvIBnd (by decide) (by decide) (Or.inl (sp_lt_300 (by decide) hopA3))
          (Or.inl (sp_lt_300 (by decide) hhpA3))).trans hbk,
        by rw [Function.update_of_ne (by decide), h2_nop, hopA_succ],
        by rw [Function.update_of_ne (by decide), h2_hp, hhpA_succ],
        by rw [Function.update_of_ne (by decide), h2_co, hsrc_eq,
          list_take_succ_sum Slice.len slices k hk_lt, Nat.add_assoc],
        symOpsMem_frame hsym2
          (fun x hx1 _ => Function.update_of_ne (sp_300_ne (le_trans hop300 hx1) (by decide)) _ _)
          (fun x hx1 _ => Function.update_of_ne (sp_300_ne (le_trans hhc300 hx1) (by decide)) _ _),
        fun x hx hnc rO rH => by
          rw [hopA_succ] at rO; rw [hhpA_succ] at rH
          rw [Function.update_of_ne (sp_ne_of_not_mem (by decide) hnc)]
          exact (hk2 x hx (sp_not_mem_sub (by decide) hnc)
            (sp_rg_sub (Nat.le_add_right _ _) le_rfl rO)
            (sp_rg_sub (Nat.le_add_right _ _) le_rfl rH)).trans
            (hkp x hx hnc (sp_rg_sub le_rfl (Nat.le_add_right _ _) rO)
              (sp_rg_sub le_rfl (Nat.le_add_right _ _) rH))⟩)
    (by rw [hstep_eq]; exact hrem)
  rw [hstep_eq] at hr
  rcases hP with ⟨hnop, hhp, _, hsym, hkp⟩
  rw [List.take_length] at hsym
  exact ⟨wm', rem', he, hr, hw', hnop, hhp, hsym, hkp⟩

noncomputable def buildSubstDescSiteCost (w : ℕ) (libEqE : HExpr)
    (nDem nSup nS1Ops maxArgs : ℕ) : ℕ :=
  3000 + 396 * w + nDem * (emitEqBlockOpCost w libEqE + 66 * w + 900) +
    nSup * (emitEqBlockOpCost w libEqE + 198 * w + 1600) +
    70 * w + 400 + nS1Ops * (cloneOpStepCost maxArgs w + 200)

/-- Exact register slots clobbered by one iteration of `hBuildSubstDesc`'s site loop. -/
def buildSubstDescSiteClobs : List ℕ :=
  [dvAux3, dvAux4, dvRoundK, dvS0Flag, dvWorkA, dvWorkB, dvSubstCurOff,
    dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7,
    dvOpPtr, dvOpCnt, dvWireOff, dvHidSum, dvNewOpPtr, dvHeap] ++
    emitEqBlockClobbers ++ cloneOpsRangeClobbers

lemma buildSubstDescSiteClobs_sub :
    ∀ x ∈ buildSubstDescSiteClobs, x ∈ buildSubstDescClobs := by decide

private lemma sp_site_cost_le (w : ℕ) (libEqE : HExpr) (nDem nSup nOps maxArgs : ℕ) :
    (66 * w + 1014) + ((216 + nDem * (emitEqBlockOpCost w libEqE + 66 * w + 864)) +
      ((216 + nSup * (emitEqBlockOpCost w libEqE + 198 * w + 1566)) +
        ((132 * w + 834) + (70 * w + 400 + nOps * (cloneOpStepCost maxArgs w + 200))))) ≤
      buildSubstDescSiteCost w libEqE nDem nSup nOps maxArgs := by
  have h1 : nDem * (emitEqBlockOpCost w libEqE + 66 * w + 864) ≤
      nDem * (emitEqBlockOpCost w libEqE + 66 * w + 900) := Nat.mul_le_mul_left _ (by omega)
  have h2 : nSup * (emitEqBlockOpCost w libEqE + 198 * w + 1566) ≤
      nSup * (emitEqBlockOpCost w libEqE + 198 * w + 1600) := Nat.mul_le_mul_left _ (by omega)
  dsimp only [buildSubstDescSiteCost]; omega

private lemma sp_segSliceMap_map_len {α : Type*} (w dst : α → ℕ) :
    ∀ (base : ℕ) (ls : List α), (segSliceMap base w dst ls).map Slice.len = ls.map w
  | _, [] => rfl
  | base, x :: xs => congrArg (w x :: ·) (sp_segSliceMap_map_len w dst (base + w x) xs)

private lemma sp_segSliceMap_get {α : Type*} (w dst : α → ℕ) :
    ∀ (base : ℕ) (ls : List α) (k : ℕ) (hk : k < ls.length),
      (segSliceMap base w dst ls)[k]'(by rw [segSliceMap_length]; exact hk) =
        ⟨base + ((ls.take k).map w).sum, dst (ls[k]'hk), w (ls[k]'hk)⟩
  | _, [], _, hk => by simp at hk
  | _, _ :: _, 0, _ => by simp [segSliceMap]
  | base, x :: xs, k + 1, hk => by
    have ih := sp_segSliceMap_get w dst (base + w x) xs k (Nat.lt_of_succ_lt_succ hk)
    simpa [segSliceMap, Nat.add_assoc] using ih

private lemma sp_site_run {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (libEqE : HExpr) (hdEq : libEqE.depth ≤ 31) (hvEq : libEqE.VarsIn 32 (2 ^ w))
    (libEq siteArr sIdx nBits tau hid γIdx vIdx demPtr supPtr off0 kTot
      wdArr progArr naoP numΓ nE nV numA' maxArgs hpLo hp1 opStart hpCur rem : ℕ)
    (demSlices supSlices : List Slice) (ops0 : List SymOp)
    (hLo300 : 300 ≤ hpLo) (hLoHp1 : hpLo ≤ hp1)
    (hSA300 : 300 ≤ siteArr) (hsRow_hp : siteArr + 7 * sIdx + 7 ≤ hp1)
    (hDP300 : 300 ≤ demPtr) (hDP_hp : demPtr + 3 * demSlices.length ≤ hp1)
    (hSP300 : 300 ≤ supPtr) (hSP_hp : supPtr + 3 * supSlices.length ≤ hp1)
    (hWd300 : 300 ≤ wdArr) (hWd_hp : wdArr + numΓ * nE ≤ hp1)
    (hPA300 : 300 ≤ progArr) (hPA_hp : progArr + 4 * (numΓ * nV) ≤ hp1)
    (hNao300 : 300 ≤ naoP) (hNao_hp : naoP + 2 * numA' ≤ hp1)
    (hg : γIdx < numΓ) (hv : vIdx < nV)
    (hgnV_half : numΓ * nV < 2 ^ (w - 1)) (hnV_half : nV < 2 ^ (w - 1))
    (hnE_half : nE < 2 ^ (w - 1)) (hA'_half : numA' < 2 ^ (w - 1))
    (hOpLo : hp1 ≤ opStart)
    (hOpHi : opStart + 7 * (demSlices.length + supSlices.length + ops0.length) ≤ hpCur)
    (hHp_w : hpCur + 4 * (demSlices.length + supSlices.length) +
      2 * (ops0.map (·.argsLen)).sum < 2 ^ w)
    (hBase_w : nBits + tau + hid + kTot < 2 ^ w)
    (hs0 : wm (siteArr + 7 * sIdx) = γIdx) (hs1 : wm (siteArr + 7 * sIdx + 1) = vIdx)
    (hs2 : wm (siteArr + 7 * sIdx + 2) = demSlices.length)
    (hs3 : wm (siteArr + 7 * sIdx + 3) = demPtr)
    (hs4 : wm (siteArr + 7 * sIdx + 4) = supSlices.length)
    (hs5 : wm (siteArr + 7 * sIdx + 5) = supPtr)
    (hs6 : wm (siteArr + 7 * sIdx + 6) = off0)
    (hDemSl : ∀ k : Fin demSlices.length,
      let sl := demSlices[k.val]'k.isLt
      let q := demPtr + 3 * k.val
      wm q = sl.srcOff ∧ nBits + wm (q + 1) = sl.dstOff ∧ wm (q + 2) = sl.len ∧
      (nBits + tau + hid) + sl.srcOff < 2 ^ w ∧ sl.dstOff < 2 ^ w)
    (hSupSl : ∀ k : Fin supSlices.length,
      let sl := supSlices[k.val]'k.isLt
      let q := supPtr + 3 * k.val
      wm q < nE ∧ wm (q + 1) < numA' ∧ wm (q + 2) < 2 ∧
      sl.srcOff = off0 + ((supSlices.take k.val).map Slice.len).sum ∧
      wm (wdArr + γIdx * nE + wm q) = sl.len ∧
      wm (naoP + 2 * wm (q + 1) + wm (q + 2)) = sl.dstOff ∧
      (nBits + tau + hid) + sl.srcOff + sl.len < 2 ^ w)
    (hProg :
      let pRow := progArr + 4 * (γIdx * nV + vIdx)
      wm pRow = kTot ∧ hpLo ≤ wm (pRow + 2) ∧ wm (pRow + 2) + 7 * ops0.length ≤ hp1 ∧
      wm (pRow + 3) = ops0.length ∧ SymOpsMem wm (wm (pRow + 2)) hpLo hp1 ops0)
    (hargs : ∀ op ∈ ops0, op.argsLen ≤ maxArgs)
    (hWire : ∀ op ∈ ops0, ∀ j : Fin op.argsLen,
      (match op with
       | .repeatBlock _ _ _ as =>
         (as[j.val]'(by simpa [SymOp.argsLen] using j.isLt)).1 + (nBits + tau + hid)
       | .s1Repeat _ _ _ _ _ => 0) < 2 ^ w)
    (hwm : ∀ x, wm x < 2 ^ w)
    (hSM : wm dvStageM = sIdx) (hSPtr : wm dvSubstSitePtr = siteArr)
    (hS2 : wm dvS2Ptr = nBits) (hA1 : wm dvAux1 = tau) (hHid : wm dvHidSum = hid)
    (hWA : wm dvSubstWdArr = wdArr) (hWH : wm dvWorkH = nE) (hWE : wm dvWorkE = naoP)
    (hPA : wm dvSubstProgArr = progArr) (hS5 : wm dvS5Ptr = nV)
    (hNOP : wm dvNewOpPtr = opStart) (hHp : wm dvHeap = hpCur)
    (hLibEq : ∀ wm', (∀ x, 32 ≤ x → x ∉ buildSubstDescClobs → x < hp1 → wm' x = wm x) →
      libEqE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' libEqE = some libEq)
    (hrem : buildSubstDescSiteCost w libEqE demSlices.length supSlices.length
      ops0.length maxArgs ≤ rem) :
    let siteBase := nBits + tau + hid
    let siteOps := (demSlices ++ supSlices).map
        (fun s => eqBlockOp libEq (siteBase + s.srcOff) s.dstOff s.len) ++
      ops0.map (shiftSymOp siteBase 0)
    let body := mSeqList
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
    ∃ wm' rem',
      evalMemStmt w R A u Dc body wm om rem = some (wm', om, rem') ∧
      rem - buildSubstDescSiteCost w libEqE demSlices.length supSlices.length
        ops0.length maxArgs ≤ rem' ∧
      wm' dvNewOpPtr = opStart + 7 * siteOps.length ∧
      hpCur ≤ wm' dvHeap ∧
      wm' dvHeap ≤ hpCur + 4 * (demSlices.length + supSlices.length) +
        2 * (ops0.map (·.argsLen)).sum ∧
      wm' dvHidSum = hid + kTot ∧
      SymOpsMem wm' opStart hpCur (wm' dvHeap) siteOps ∧
      (∀ x, 32 ≤ x → x ∉ buildSubstDescSiteClobs →
        (x < opStart ∨ wm' dvNewOpPtr ≤ x) →
        (x < hpCur ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro siteBase siteOps body
  have hhalf := sp_pow_half hw
  let sRow := siteArr + 7 * sIdx
  let nD := demSlices.length
  let nS := supSlices.length
  let op1 := opStart + 7 * nD
  let op2 := op1 + 7 * nS
  let hp1' := hpCur + 4 * nD
  let hp2' := hp1' + 4 * nS
  let pRow := progArr + 4 * (γIdx * nV + vIdx)
  have hgv : γIdx * nV + vIdx < numΓ * nV := sp_2d_lt hg hv
  have hhp1_300 : 300 ≤ hp1 := le_trans hLo300 hLoHp1
  have hop_300 : 300 ≤ opStart := le_trans hhp1_300 hOpLo
  have hhc_300 : 300 ≤ hpCur := le_trans hop_300 (le_trans (Nat.le_add_right _ _) hOpHi)
  have hhp1_w : hp1 < 2 ^ w := by omega
  have hcost := sp_site_cost_le w libEqE nD nS ops0.length maxArgs
  have hb0 := le_trans hcost hrem
  obtain ⟨w1, r1, e1, hr1, hw1, h1_a3, h1_a4, h1_rk, h1_sf, h1_wa, h1_wb, h1_co, f1⟩ :=
    sp_site_pro (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw
      siteArr sIdx nBits tau hid rem hSA300 (by omega) (by omega) (by omega)
      hwm hSPtr hSM hS2 hA1 hHid (le_trans (Nat.le_add_right _ _) hb0)
  have hb1 := sp_rem_step hb0 hr1
  have h1_m : ∀ x, 300 ≤ x → w1 x = wm x := fun x hx =>
    f1 x (sp_32 hx) (sp_not_mem_300 (by decide) hx)
  obtain ⟨w2, r2, e2, hr2, hw2, h2_nop, h2_hp, h2_sym, f2⟩ :=
    sp_site_demLoop (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw
      libEqE hdEq hvEq libEq sRow demPtr nBits siteBase hp1 opStart hpCur r1 demSlices
      (sp_ge_add hSA300) (by dsimp only [sRow]; omega) hDP300 hDP_hp hOpLo (by omega) (by omega)
      (fun k => by
        dsimp only
        rw [h1_m _ (sp_ge_add hDP300), h1_m _ (sp_ge_add (sp_ge_add hDP300)),
          h1_m _ (sp_ge_add (sp_ge_add hDP300))]
        exact hDemSl k)
      hw1 h1_a3 h1_a4 ((f1 _ (by decide) (by decide)).trans hS2) (h1_wa.trans hs3)
      ((h1_m _ (sp_ge_add (sp_ge_add hSA300))).trans hs2)
      ((f1 _ (by decide) (by decide)).trans hNOP) ((f1 _ (by decide) (by decide)).trans hHp)
      (fun w'' hf => hLibEq w'' fun x hx hnc hlt =>
        (hf x hx hnc hlt).trans (f1 x hx (sp_not_mem_sub (by decide) hnc)))
      (le_trans (Nat.le_add_right _ _) hb1)
  have hb2 := sp_rem_step hb1 hr2
  have h2_lo : ∀ x, 300 ≤ x → x < hp1 → w2 x = wm x := fun x hx hlt =>
    (f2 x (sp_32 hx) (sp_not_mem_300 (by decide) hx)
      (Or.inl (lt_of_lt_of_le hlt hOpLo))
      (Or.inl (lt_of_lt_of_le hlt (le_trans hOpLo (le_trans (Nat.le_add_right _ _) hOpHi))))).trans
      (h1_m x hx)
  have h2_s : ∀ s, 32 ≤ s → s < 300 → s ∉ spDemLoopClobs → w2 s = w1 s := fun s h1 h2 hn =>
    f2 s h1 hn (Or.inl (sp_lt_300 h2 hop_300)) (Or.inl (sp_lt_300 h2 hhc_300))
  obtain ⟨w3, r3, e3, hr3, hw3, h3_nop, h3_hp, h3_sym, f3⟩ :=
    sp_site_supLoop (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw
      libEqE hdEq hvEq libEq sRow supPtr wdArr naoP γIdx numΓ nE numA' siteBase off0
      hp1 op1 hp1' r2 supSlices
      (sp_ge_add hSA300) (by dsimp only [sRow]; omega) hSP300 hSP_hp hWd300 hWd_hp hNao300 hNao_hp
      hg hnE_half hA'_half (sp_ge_add hOpLo) (by dsimp only [op1, hp1', nD]; omega)
      (by dsimp only [hp1', nD]; omega)
      (fun k => by
        obtain ⟨he_k, ha_k, hd_k, hsr_k, hwd_k, hnao_k, hoff_k⟩ := hSupSl k
        have hq0 := h2_lo (supPtr + 3 * k.val) (sp_ge_add hSP300)
          (by simpa using sp_idx_lt k.isLt (by decide : 0 < 3) hSP_hp)
        have hq1 := h2_lo (supPtr + 3 * k.val + 1) (sp_ge_add (sp_ge_add hSP300))
          (sp_idx_lt k.isLt (by decide : 1 < 3) hSP_hp)
        have hq2 := h2_lo (supPtr + 3 * k.val + 2) (sp_ge_add (sp_ge_add hSP300))
          (sp_idx_lt k.isLt (by decide : 2 < 3) hSP_hp)
        have hge_k : γIdx * nE + wm (supPtr + 3 * k.val) < numΓ * nE := sp_2d_lt hg he_k
        have hwd2 := h2_lo (wdArr + γIdx * nE + wm (supPtr + 3 * k.val))
          (sp_ge_add (sp_ge_add hWd300))
          (by rw [Nat.add_assoc]; exact sp_add_lt_of_le hWd_hp hge_k)
        have hnao2 := h2_lo (naoP + 2 * wm (supPtr + 3 * k.val + 1) + wm (supPtr + 3 * k.val + 2))
          (sp_ge_add (sp_ge_add hNao300)) (sp_idx_lt ha_k hd_k hNao_hp)
        dsimp only
        rw [hq0, hq1, hq2, hwd2, hnao2]
        exact ⟨he_k, ha_k, hd_k, hsr_k, hwd_k, hnao_k, hoff_k⟩)
      hw2 ((h2_s _ (by decide) (by decide) (by decide)).trans h1_a3)
      ((h2_s _ (by decide) (by decide) (by decide)).trans h1_a4)
      ((h2_s _ (by decide) (by decide) (by decide)).trans (h1_wb.trans hs5))
      ((h2_s _ (by decide) (by decide) (by decide)).trans
        ((f1 _ (by decide) (by decide)).trans hWA))
      ((h2_s _ (by decide) (by decide) (by decide)).trans (h1_rk.trans hs0))
      ((h2_s _ (by decide) (by decide) (by decide)).trans
        ((f1 _ (by decide) (by decide)).trans hWH))
      ((h2_s _ (by decide) (by decide) (by decide)).trans
        ((f1 _ (by decide) (by decide)).trans hWE))
      ((h2_s _ (by decide) (by decide) (by decide)).trans (h1_co.trans hs6))
      ((h2_lo _ (sp_ge_add (sp_ge_add hSA300))
        (sp_add_lt_of_le hsRow_hp (by decide))).trans hs4)
      h2_nop h2_hp
      (fun w'' hf => hLibEq w'' fun x hx hnc hlt =>
        (hf x hx hnc hlt).trans
          ((f2 x hx (sp_not_mem_sub (by decide) hnc)
            (Or.inl (lt_of_lt_of_le hlt hOpLo))
            (Or.inl (lt_of_lt_of_le hlt
              (le_trans hOpLo (le_trans (Nat.le_add_right _ _) hOpHi))))).trans
            (f1 x hx (sp_not_mem_sub (by decide) hnc))))
      (le_trans (Nat.le_add_right _ _) hb2)
  have hb3 := sp_rem_step hb2 hr3
  have hop1_300 : 300 ≤ op1 := sp_ge_add hop_300
  have hhp1'_300 : 300 ≤ hp1' := sp_ge_add hhc_300
  have h3_lo : ∀ x, 300 ≤ x → x < hp1 → w3 x = wm x := fun x hx hlt =>
    (f3 x (sp_32 hx) (sp_not_mem_300 (by decide) hx)
      (Or.inl (lt_of_lt_of_le hlt (sp_ge_add hOpLo)))
      (Or.inl (lt_of_lt_of_le hlt
        (sp_ge_add (le_trans hOpLo (le_trans (Nat.le_add_right _ _) hOpHi)))))).trans
      (h2_lo x hx hlt)
  have h3_s : ∀ s, 32 ≤ s → s < 300 → s ∉ spSupLoopClobs → w3 s = w2 s := fun s h1 h2 hn =>
    f3 s h1 hn (Or.inl (sp_lt_300 h2 hop1_300)) (Or.inl (sp_lt_300 h2 hhp1'_300))
  have h3_s1 : ∀ s, 32 ≤ s → s < 300 → s ∉ spSupLoopClobs → w3 s = w1 s := fun s h1 h2 hn =>
    (h3_s s h1 h2 hn).trans (h2_s s h1 h2 (sp_not_mem_sub (by decide) hn))
  rcases hProg with ⟨hp0, hp2_lo, hp2_hi, hp3, hp_sym⟩
  obtain ⟨w4, r4, e4, hr4, hw4, h4_op, h4_oc, h4_wo, h4_hid, f4⟩ :=
    sp_site_epi (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw
      progArr γIdx vIdx numΓ nV siteBase hid kTot r3 hPA300 (lt_of_le_of_lt hPA_hp hhp1_w)
      hg hv hnV_half hgnV_half (by omega) hw3
      ((h3_s1 _ (by decide) (by decide) (by decide)).trans
        ((f1 _ (by decide) (by decide)).trans hPA))
      ((h3_s1 _ (by decide) (by decide) (by decide)).trans (h1_rk.trans hs0))
      ((h3_s1 _ (by decide) (by decide) (by decide)).trans
        ((f1 _ (by decide) (by decide)).trans hS5))
      ((h3_s1 _ (by decide) (by decide) (by decide)).trans (h1_sf.trans hs1))
      ((h3_s1 _ (by decide) (by decide) (by decide)).trans h1_a4)
      ((h3_s1 _ (by decide) (by decide) (by decide)).trans
        ((f1 _ (by decide) (by decide)).trans hHid))
      ((h3_lo pRow (sp_ge_add hPA300)
        (by simpa [pRow] using sp_idx_lt hgv (by decide : 0 < 4) hPA_hp)).trans hp0)
      (le_trans (Nat.le_add_right _ _) hb3)
  have hb4 := sp_rem_step hb3 hr4
  have h4_m : ∀ x, 300 ≤ x → w4 x = w3 x := fun x hx =>
    f4 x (sp_32 hx) (sp_not_mem_300 (by decide) hx)
  have h4_lo : ∀ x, 300 ≤ x → x < hp1 → w4 x = wm x := fun x hx hlt =>
    (h4_m x hx).trans (h3_lo x hx hlt)
  have hp_sym4 : SymOpsMem w4 (wm (pRow + 2)) hpLo hp1 ops0 :=
    symOpsMem_frame hp_sym
      (fun x hx1 hx2 => h4_lo x (le_trans hLo300 (le_trans hp2_lo hx1))
        (lt_of_lt_of_le hx2 hp2_hi))
      (fun x hx1 hx2 => h4_lo x (le_trans hLo300 hx1) hx2)
  have hop2_le_hc : op2 + 7 * ops0.length ≤ hpCur := by
    have : op2 + 7 * ops0.length = opStart + 7 * (nD + nS + ops0.length) := by
      dsimp only [op2, op1]; ring
    rw [this]; exact hOpHi
  have hhp2_eq : hp2' = hpCur + 4 * (nD + nS) := by dsimp only [hp2', hp1']; ring
  obtain ⟨w5, r5, e5, hr5, h5_nop, h5_hlo, h5_hhi, h5_sym, f5⟩ :=
    sp_cloneOpsRange_fresh (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw
      (wm (pRow + 2)) hp1 op2 ops0.length siteBase hpLo hp2' maxArgs r4 ops0 rfl hargs
      hLo300 hp2_lo hp2_hi (sp_ge_add (sp_ge_add hOpLo))
      (sp_ge_add (sp_ge_add hop2_le_hc)) hp_sym4 hWire
      (by rw [hhp2_eq]; exact hHp_w) hw4
      (h4_op.trans (h3_lo _ (sp_ge_add (sp_ge_add hPA300))
        (sp_idx_lt hgv (by decide : 2 < 4) hPA_hp)))
      (h4_oc.trans ((h3_lo _ (sp_ge_add (sp_ge_add hPA300))
        (sp_idx_lt hgv (by decide : 3 < 4) hPA_hp)).trans hp3))
      ((f4 _ (by decide) (by decide)).trans h3_nop) h4_wo
      ((f4 _ (by decide) (by decide)).trans h3_hp) hb4
  have e45 := sp_mSeq_append hw _ [hCloneOpsRange]
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hw3 e4 e5
  have e25 := sp_seq hw hw1 e2 (sp_seq hw hw2 e3 e45)
  have hev : evalMemStmt w R A u Dc body wm om rem = some (w5, om, r5) :=
    sp_mSeq_append hw _ _ (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hwm e1 e25
  have hlen_ops : siteOps.length = nD + nS + ops0.length := by
    simp [siteOps, nD, nS, List.length_append, List.length_map, Nat.add_assoc]
  have hnop_eq : w5 dvNewOpPtr = opStart + 7 * siteOps.length := by
    rw [h5_nop, hlen_ops]; dsimp only [op2, op1]; ring
  have hhc_le_hp2 : hpCur ≤ hp2' := sp_ge_add (Nat.le_add_right _ _)
  have h5_fr_m : ∀ x, 300 ≤ x → (x < op2 ∨ op2 + 7 * ops0.length ≤ x) → x < hp2' →
      w5 x = w3 x := fun x hx rO hlt =>
    (f5 x (sp_32 hx) (sp_not_mem_300 (by decide) hx) rO (Or.inl hlt)).trans (h4_m x hx)
  have hsym_dem : SymOpsMem w5 opStart hpCur (w5 dvHeap)
      (demSlices.map fun s => eqBlockOp libEq (siteBase + s.srcOff) s.dstOff s.len) := by
    refine symOpsMem_mono le_rfl (le_trans (Nat.le_add_right _ _) h5_hlo) ?_
    refine symOpsMem_frame h2_sym (fun x hx1 hx2 => ?_) (fun x hx1 hx2 => ?_)
    · rw [List.length_map] at hx2
      have hx3 : 300 ≤ x := le_trans hop_300 hx1
      have hlt_hc : x < hpCur :=
        lt_of_lt_of_le hx2 (le_trans (sp_ge_add (Nat.le_add_right op1 (7 * nS))) hop2_le_hc)
      exact (h5_fr_m x hx3 (Or.inl (lt_of_lt_of_le hx2 (Nat.le_add_right _ _)))
        (lt_of_lt_of_le hlt_hc hhc_le_hp2)).trans
        (f3 x (sp_32 hx3) (sp_not_mem_300 (by decide) hx3) (Or.inl hx2)
          (Or.inl (lt_of_lt_of_le hlt_hc (Nat.le_add_right _ _))))
    · have hx3 : 300 ≤ x := le_trans hhc_300 hx1
      have hge_op2 : op2 + 7 * ops0.length ≤ x := le_trans hop2_le_hc hx1
      exact (h5_fr_m x hx3 (Or.inr hge_op2) (lt_of_lt_of_le hx2 (Nat.le_add_right _ _))).trans
        (f3 x (sp_32 hx3) (sp_not_mem_300 (by decide) hx3)
          (Or.inr (le_trans (Nat.le_add_right _ _) hge_op2)) (Or.inl hx2))
  have hsym_sup : SymOpsMem w5 op1 hpCur (w5 dvHeap)
      (supSlices.map fun s => eqBlockOp libEq (siteBase + s.srcOff) s.dstOff s.len) := by
    refine symOpsMem_mono (Nat.le_add_right hpCur (4 * nD)) h5_hlo ?_
    refine symOpsMem_frame h3_sym (fun x hx1 hx2 => ?_) (fun x hx1 hx2 => ?_)
    · rw [List.length_map] at hx2
      exact h5_fr_m x (le_trans hop1_300 hx1) (Or.inl hx2)
        (lt_of_lt_of_le hx2 (le_trans (le_trans (Nat.le_add_right _ _) hop2_le_hc) hhc_le_hp2))
    · exact h5_fr_m x (le_trans hhp1'_300 hx1)
        (Or.inr (le_trans hop2_le_hc (le_trans (Nat.le_add_right _ _) hx1))) hx2
  have hsym_cl : SymOpsMem w5 op2 hpCur (w5 dvHeap) (ops0.map (shiftSymOp siteBase 0)) :=
    symOpsMem_mono hhc_le_hp2 le_rfl h5_sym
  have hsym_all : SymOpsMem w5 opStart hpCur (w5 dvHeap) siteOps := by
    dsimp only [siteOps]
    rw [List.map_append]
    have hds := symOpsMem_append_eq hsym_dem (by rw [List.length_map]; exact hsym_sup)
    refine symOpsMem_append_eq hds ?_
    rw [List.length_append, List.length_map, List.length_map,
      show opStart + 7 * (nD + nS) = op2 by dsimp only [op2, op1]; ring]
    exact hsym_cl
  have hrem_all := sp_rem_out (sp_rem_mono
    (sp_rem_trans hr1 (sp_rem_trans hr2 (sp_rem_trans hr3 (sp_rem_trans hr4 hr5)))) hcost)
  refine ⟨w5, r5, hev, hrem_all, hnop_eq, le_trans hhc_le_hp2 h5_hlo,
    by rw [← hhp2_eq]; exact h5_hhi,
    (f5 dvHidSum (by decide) (by decide)
      (Or.inl (sp_lt_300 (by decide) (sp_ge_add hop1_300)))
      (Or.inl (sp_lt_300 (by decide) (sp_ge_add hhp1'_300)))).trans h4_hid,
    hsym_all, fun x hx hnc rO rH => ?_⟩
  rw [h5_nop] at rO
  rw [f5 x hx (sp_not_mem_sub (by decide) hnc)
      (sp_rg_sub (sp_ge_add (Nat.le_add_right _ _)) le_rfl rO)
      (sp_rg_sub hhc_le_hp2 le_rfl rH),
    f4 x hx (sp_not_mem_sub (by decide) hnc),
    f3 x hx (sp_not_mem_sub (by decide) hnc)
      (sp_rg_sub (Nat.le_add_right _ _) (Nat.le_add_right _ _) rO)
      (sp_rg_sub (Nat.le_add_right _ _) h5_hlo rH),
    f2 x hx (sp_not_mem_sub (by decide) hnc)
      (sp_rg_sub le_rfl (sp_ge_add (Nat.le_add_right _ _)) rO)
      (sp_rg_sub le_rfl (le_trans (Nat.le_add_right _ _) h5_hlo) rH),
    f1 x hx (sp_not_mem_sub (by decide) hnc)]

lemma evalMemStmt_hBuildSubstDesc_site {N : WireNetworkSpec} {H' : ℝ}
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
    {bBitsS bBitsE maxDeg maxArgs libOff : ℕ}
    (lib : List TermCircuit) (libEq : ℕ)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLibS1 : ∀ i (hi : i < (compileLib (S1Inst.s1Lib E.P)).length),
      lib[libOff + i]? = some (compileLib (S1Inst.s1Lib E.P))[i])
    (libEqE : HExpr) (hdEq : libEqE.depth ≤ 31) (hvEq : libEqE.VarsIn 32 (2 ^ w))
    (hArgsS1 : E.Csym ≤ maxArgs ∧ 2 ≤ maxArgs) (_hArgs_half : maxArgs < 2 ^ (w - 1))
    {planPtr planEnd wdArr progArr naoP hpLo hp1 opStart hpCur : ℕ} {wm om : ℕ → ℕ}
    (hSP : SubstPlanMem wm planPtr planEnd S_rn E cΓ a S P supOut supOut_nd supOut_mem
      supIn supIn_nd supIn_mem demU demU_nd demU_mem demW demW_nd demW_mem sites cV cA cND
      bBitsS bBitsE maxDeg maxArgs)
    (wIdx : Fin numV) (sIdx : Fin (sites (cV wIdx)).length)
    (h300_lo : 300 ≤ hpLo) (hLoHp1 : hpLo ≤ hp1)
    (hPlHp1 : planEnd ≤ hp1) (h300_wd : 300 ≤ wdArr)
    (hWdHp1 : wdArr + numΓ * Fintype.card N.E ≤ hp1)
    (hWdEq : ∀ (γ : Fin numΓ) (e : Fin (Fintype.card N.E)),
      wm (wdArr + γ.val * Fintype.card N.E + e.val) =
        (ι (cΓ γ)).1.1 + (ι (cΓ γ)).1.2 ((eIdx N).symm e))
    (h300_prog : 300 ≤ progArr) (hProgHp1 : progArr + 4 * (numΓ * Fintype.card N.V) ≤ hp1)
    (hProgArr : ∀ (γ : Fin numΓ) (v₀ : Fin (Fintype.card N.V)),
      let K := (E.R (a (cΓ γ))).Kprog (ι (cΓ γ)).1 ((Fintype.equivFin N.V).symm v₀)
      let ops := K.ops.map (shiftSymOp 0 libOff)
      let pRow := progArr + 4 * (γ.val * Fintype.card N.V + v₀.val)
      wm pRow = K.numIn + K.numHid ∧
      hpLo ≤ wm (pRow + 2) ∧ wm (pRow + 2) + 7 * ops.length ≤ hp1 ∧
      wm (pRow + 3) = ops.length ∧
      SymOpsMem wm (wm (pRow + 2)) hpLo hp1 ops)
    (h300_nao : 300 ≤ naoP) (hNaoHp1 : naoP + 2 * (numND + numΓ * Fintype.card N.E) ≤ hp1)
    (hNAO : ∀ e : Fin (numND + numΓ * Fintype.card N.E),
      let S' := S.subst P ι supOut supOut_nd supOut_mem supIn supIn_nd supIn_mem
      let cA' := substArcEquiv (N := N) cND cΓ
      (∃ (k0 : Fin numV) (j0 : Fin (S'.outDeg (cV k0))),
        (S'.outSlots (cV k0) j0).1 = cA' e ∧ wm (naoP + 2 * e.val) = S'.outOff (cV k0) j0) ∧
      (∃ (k1 : Fin numV) (j1 : Fin (S'.inDeg (cV k1))),
        (S'.inSlots (cV k1) j1).1 = cA' e ∧ wm (naoP + 2 * e.val + 1) = S'.inOff (cV k1) j1))
    (hgnV_half : numΓ * Fintype.card N.V < 2 ^ (w - 1))
    (hnV_half : Fintype.card N.V < 2 ^ (w - 1))
    (hnE_half : Fintype.card N.E < 2 ^ (w - 1))
    (hNA'_half : 3 * (numND + numΓ * Fintype.card N.E) < 2 ^ (w - 1))
    (hOpStartLo : hp1 ≤ opStart)
    (hOpEndCur : opStart + 7 *
      ((incDemSrc N ((sites (cV wIdx))[sIdx.val]'sIdx.isLt).1.2).length +
        (incDemDst N ((sites (cV wIdx))[sIdx.val]'sIdx.isLt).1.2).length +
        (incSupSrc N ((sites (cV wIdx))[sIdx.val]'sIdx.isLt).1.2).length +
        (incSupDst N ((sites (cV wIdx))[sIdx.val]'sIdx.isLt).1.2).length +
        ((E.R (a ((sites (cV wIdx))[sIdx.val]'sIdx.isLt).1.1)).Kprog
          (ι ((sites (cV wIdx))[sIdx.val]'sIdx.isLt).1.1).1
          ((sites (cV wIdx))[sIdx.val]'sIdx.isLt).1.2).ops.length) ≤ hpCur)
    (hHpEnd : hpCur +
      4 * ((incDemSrc N ((sites (cV wIdx))[sIdx.val]'sIdx.isLt).1.2).length +
        (incDemDst N ((sites (cV wIdx))[sIdx.val]'sIdx.isLt).1.2).length +
        (incSupSrc N ((sites (cV wIdx))[sIdx.val]'sIdx.isLt).1.2).length +
        (incSupDst N ((sites (cV wIdx))[sIdx.val]'sIdx.isLt).1.2).length) +
      2 * (((E.R (a ((sites (cV wIdx))[sIdx.val]'sIdx.isLt).1.1)).Kprog
        (ι ((sites (cV wIdx))[sIdx.val]'sIdx.isLt).1.1).1
        ((sites (cV wIdx))[sIdx.val]'sIdx.isLt).1.2).ops.map (·.argsLen)).sum < 2 ^ w)
    (hWires :
      let St := flatStep_subst S (fun γ => E.R (a γ))
        (fun γ v₀ ιγ => (E.R (a γ)).Kprog_trie ιγ v₀) P ι supOut supOut_nd supOut_mem
        supIn supIn_nd supIn_mem demU demU_nd demU_mem demW demW_nd demW_mem
        sites sites_nd sites_mem lib libEq libOff heqLib hLibOK hLibS1
      (St.pK (cV wIdx)).numIn + (St.pK (cV wIdx)).numHid < 2 ^ w)
    (hStageM : wm dvStageM = sIdx.val)
    (hSPtr : wm dvSubstSitePtr = wm (wm (planPtr + 11) + 9 * wIdx.val + 6))
    (hS2 : wm dvS2Ptr = (S.subst P ι supOut supOut_nd supOut_mem supIn supIn_nd supIn_mem).nBits
      (cV wIdx))
    (hAux1 : wm dvAux1 = (flatStep_subst S (fun γ => E.R (a γ))
      (fun γ v₀ ιγ => (E.R (a γ)).Kprog_trie ιγ v₀) P ι supOut supOut_nd supOut_mem
      supIn supIn_nd supIn_mem demU demU_nd demU_mem demW demW_nd demW_mem
      sites sites_nd sites_mem lib libEq libOff heqLib hLibOK hLibS1).τ (cV wIdx))
    (hHid : wm dvHidSum = finPrefixOff (fun i : Fin (sites (cV wIdx)).length =>
      let v := (sites (cV wIdx))[i.val]'i.isLt
      let K := (E.R (a v.1.1)).Kprog (ι v.1.1).1 v.1.2
      K.numIn + K.numHid) sIdx)
    (hWA : wm dvSubstWdArr = wdArr) (hWH : wm dvWorkH = Fintype.card N.E)
    (hWE : wm dvWorkE = naoP) (hPA : wm dvSubstProgArr = progArr)
    (hS5 : wm dvS5Ptr = Fintype.card N.V)
    (hNOP : wm dvNewOpPtr = opStart) (hHp : wm dvHeap = hpCur)
    (hLibEq : ∀ wm', (∀ x, 32 ≤ x → x ∉ buildSubstDescClobs → x < hp1 → wm' x = wm x) →
      libEqE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' libEqE = some libEq)
    (hwm : ∀ x, wm x < 2 ^ w)
    {rem : ℕ}
    (hrem : buildSubstDescSiteCost w libEqE
      ((incDemSrc N ((sites (cV wIdx))[sIdx.val]'sIdx.isLt).1.2).length +
        (incDemDst N ((sites (cV wIdx))[sIdx.val]'sIdx.isLt).1.2).length)
      ((incSupSrc N ((sites (cV wIdx))[sIdx.val]'sIdx.isLt).1.2).length +
        (incSupDst N ((sites (cV wIdx))[sIdx.val]'sIdx.isLt).1.2).length)
      ((E.R (a ((sites (cV wIdx))[sIdx.val]'sIdx.isLt).1.1)).Kprog
        (ι ((sites (cV wIdx))[sIdx.val]'sIdx.isLt).1.1).1
        ((sites (cV wIdx))[sIdx.val]'sIdx.isLt).1.2).ops.length maxArgs ≤ rem) :
    let p := cV wIdx
    let v := (sites p)[sIdx.val]'sIdx.isLt
    let K := (E.R (a v.1.1)).Kprog (ι v.1.1).1 v.1.2
    let nDem := (incDemSrc N v.1.2).length + (incDemDst N v.1.2).length
    let nSup := (incSupSrc N v.1.2).length + (incSupDst N v.1.2).length
    let S' := S.subst P ι supOut supOut_nd supOut_mem supIn supIn_nd supIn_mem
    let St := flatStep_subst S (fun γ => E.R (a γ))
      (fun γ v₀ ιγ => (E.R (a γ)).Kprog_trie ιγ v₀)
      P ι supOut supOut_nd supOut_mem supIn supIn_nd supIn_mem demU demU_nd demU_mem
      demW demW_nd demW_mem sites sites_nd sites_mem lib libEq libOff heqLib hLibOK hLibS1
    let siteTot : Fin (sites p).length → ℕ := fun i =>
      let w := (sites p)[i.val]'i.isLt
      let Kw := (E.R (a w.1.1)).Kprog (ι w.1.1).1 w.1.2
      Kw.numIn + Kw.numHid
    let siteBase := S'.nBits p + St.τ p + finPrefixOff siteTot sIdx
    let demSlices :=
      segSliceMap 0 (a v.1.1) (fun i =>
        if h : N.demSrc i = v.1.2 then
          S'.nBits p + finPrefixOff (fun k : Fin (demU p).length => a ((demU p)[k.val]'k.isLt).1.1
              ((demU p)[k.val]'k.isLt).1.2)
            ((listMemEquiv (demU p) (demU_nd p) (demU_mem p)).symm
              ⟨⟨v.1.1, i⟩, (congrArg P.site (congrArg (Sigma.mk v.1.1) h)).trans v.2⟩)
        else 0) (incDemSrc N v.1.2) ++
      segSliceMap (segTotal (a v.1.1) (incDemSrc N v.1.2)) (a v.1.1) (fun i =>
        if h : N.demDst i = v.1.2 then
          S'.nBits p + (∑ k : Fin (demU p).length, a ((demU p)[k.val]'k.isLt).1.1
              ((demU p)[k.val]'k.isLt).1.2) +
            finPrefixOff (fun k : Fin (demW p).length => a ((demW p)[k.val]'k.isLt).1.1
              ((demW p)[k.val]'k.isLt).1.2)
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
    let siteOps :=
      (demSlices ++ supSlices).map
          (fun s => eqBlockOp libEq (siteBase + s.srcOff) s.dstOff s.len) ++
      K.ops.map (shiftSymOp siteBase libOff)
    let body := mSeqList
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
    ∃ wm' rem',
      evalMemStmt w R A u Dc body wm om rem = some (wm', om, rem') ∧
      rem - buildSubstDescSiteCost w libEqE nDem nSup K.ops.length maxArgs ≤ rem' ∧
      wm' dvNewOpPtr = opStart + 7 * siteOps.length ∧
      hpCur ≤ wm' dvHeap ∧
      wm' dvHeap ≤ hpCur + 4 * (nDem + nSup) + 2 * (K.ops.map (·.argsLen)).sum ∧
      wm' dvHidSum = finPrefixOff siteTot sIdx + siteTot sIdx ∧
      SymOpsMem wm' opStart hpCur (wm' dvHeap) siteOps ∧
      (∀ x, 32 ≤ x → x ∉ buildSubstDescSiteClobs →
        (x < opStart ∨ wm' dvNewOpPtr ≤ x) →
        (x < hpCur ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro p v K nDem nSup S' St siteTot siteBase demSlices wdγ b1 b2 b3 supSlices siteOps body
  let cA' := substArcEquiv (N := N) cND cΓ
  let siteArr := wm (wm (planPtr + 11) + 9 * wIdx.val + 6)
  let sRow := siteArr + 7 * sIdx.val
  let γIdx := cΓ.symm v.1.1
  let vIdx := Fintype.equivFin N.V v.1.2
  let ops0 := K.ops.map (shiftSymOp 0 libOff)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, v10, v11, vs, _⟩ := hSP.vert_ok wIdx
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := vs sIdx
  have hdem_len : demSlices.length = nDem := by
    simp [demSlices, nDem, List.length_append, segSliceMap_length]
  have hsup_len : supSlices.length = nSup := by
    simp [supSlices, nSup, List.length_append, segSliceMap_length]
  have hops0_len : ops0.length = K.ops.length := List.length_map _
  have hops0_sum : (ops0.map (·.argsLen)).sum = (K.ops.map (·.argsLen)).sum := by
    simp [ops0, List.map_map, Function.comp_def, shiftSymOp_argsLen]
  have hWires' : (S'.nBits p + St.τ p) + ∑ i : Fin (sites p).length, siteTot i < 2 ^ w := hWires
  have hBase_w : siteBase + (K.numIn + K.numHid) < 2 ^ w := by
    have hfp : finPrefixOff siteTot sIdx + (K.numIn + K.numHid) ≤
        ∑ i : Fin (sites p).length, siteTot i := finPrefixOff_add_le siteTot sIdx
    dsimp only [siteBase]
    rw [Nat.add_assoc (S'.nBits p + St.τ p)]
    exact lt_of_le_of_lt (Nat.add_le_add_left hfp _) hWires'
  have hK_in : K.numIn = b3 + segTotal wdγ (incSupDst N v.1.2) :=
    (E.R (a v.1.1)).Kprog_numIn (ι v.1.1).1 (ι v.1.1).2 v.1.2
  have hnIn_w : S'.nBits p + St.τ p < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_add_right _ _) hWires'
  let fU : Fin (demU p).length → ℕ := fun k =>
    a ((demU p)[k.val]'k.isLt).1.1 ((demU p)[k.val]'k.isLt).1.2
  let fW : Fin (demW p).length → ℕ := fun k =>
    a ((demW p)[k.val]'k.isLt).1.1 ((demW p)[k.val]'k.isLt).1.2
  have hτ_eq : St.τ p = (∑ k, fU k) + ∑ k, fW k := rfl
  have hsRow_hp : siteArr + 7 * sIdx.val + 7 ≤ hp1 := by
    have h1 : siteArr + 7 * sIdx.val + 6 < planEnd :=
      sp_idx_lt sIdx.isLt (by decide : 6 < 7) v11
    exact le_trans h1 hPlHp1
  have hs2' : wm (sRow + 2) = demSlices.length := by
    rw [hdem_len]; refine s2.trans ?_; simp [nDem, List.length_append, segSliceMap_length, v, p]
  have hs4' : wm (sRow + 3) + 3 * demSlices.length ≤ hp1 := by
    have hlen : wm (sRow + 2) = demSlices.length := hs2'
    refine le_trans ?_ hPlHp1
    have h4 : wm (sRow + 3) + 3 * wm (sRow + 2) ≤ planEnd := by rw [s2]; exact s4
    rwa [hlen] at h4
  have hs6' : wm (sRow + 4) = supSlices.length := by
    rw [hsup_len]; refine s6.trans ?_; simp [nSup, List.length_append, List.length_map, v, p]
  have hs8' : wm (sRow + 5) + 3 * supSlices.length ≤ hp1 := by
    refine le_trans ?_ hPlHp1
    have h8 : wm (sRow + 5) + 3 * wm (sRow + 4) ≤ planEnd := by rw [s6]; exact s8
    rwa [hs6'] at h8
  have hDemSl : ∀ k : Fin demSlices.length,
      let sl := demSlices[k.val]'k.isLt
      let q := wm (sRow + 3) + 3 * k.val
      wm q = sl.srcOff ∧ S'.nBits p + wm (q + 1) = sl.dstOff ∧ wm (q + 2) = sl.len ∧
      siteBase + sl.srcOff < 2 ^ w ∧ sl.dstOff < 2 ^ w := fun k => by
    obtain ⟨hq0, hq1, hq2⟩ := s5 ⟨k.val, by rw [← s2, hs2']; exact k.isLt⟩
    dsimp only at hq0 hq1 hq2 ⊢
    by_cases hlt : k.val < (incDemSrc N v.1.2).length
    · have hsrc := (mem_incDemSrc N v.1.2 ((incDemSrc N v.1.2)[k.val]'hlt)).1
        (List.getElem_mem hlt)
      have hg_abs := sp_segSliceMap_get (a v.1.1)
        (fun i => if h : N.demSrc i = v.1.2 then
          S'.nBits p + finPrefixOff fU ((listMemEquiv (demU p) (demU_nd p) (demU_mem p)).symm
            ⟨⟨v.1.1, i⟩, (congrArg P.site (congrArg (Sigma.mk v.1.1) h)).trans v.2⟩)
        else 0) 0 (incDemSrc N v.1.2) k.val hlt
      have hsl_eq : demSlices[k.val]'k.isLt = _ :=
        (List.getElem_append_left (by rw [segSliceMap_length]; exact hlt)).trans hg_abs
      rw [List.getElem_append_left (by rw [segSliceMap_length]; exact hlt),
        sp_segSliceMap_get _ _ 0 (incDemSrc N v.1.2) k.val hlt] at hq0 hq1 hq2
      dsimp only at hq0 hq1 hq2
      rw [dif_pos hsrc] at hq1
      rw [hsl_eq]; dsimp only; rw [dif_pos hsrc]
      have hts : (((incDemSrc N v.1.2).take k.val).map (a v.1.1)).sum ≤ b1 :=
        sp_take_map_sum_le (a v.1.1) (incDemSrc N v.1.2) k.val
      have hsrc_le : 0 + (((incDemSrc N v.1.2).take k.val).map (a v.1.1)).sum ≤ K.numIn := by
        rw [Nat.zero_add, hK_in]
        exact sp_ge_add (sp_ge_add (sp_ge_add hts))
      let uIdx := (listMemEquiv (demU p) (demU_nd p) (demU_mem p)).symm
        ⟨⟨v.1.1, (incDemSrc N v.1.2)[k.val]'hlt⟩,
          (congrArg P.site (congrArg (Sigma.mk v.1.1) hsrc)).trans v.2⟩
      have hfp := finPrefixOff_add_le fU uIdx
      have hdst_le : S'.nBits p + finPrefixOff fU uIdx ≤ S'.nBits p + St.τ p := by
        rw [hτ_eq]
        exact Nat.add_le_add_left (sp_ge_add (le_trans (Nat.le_add_right _ _) hfp)) _
      exact ⟨hq0, congrArg (S'.nBits p + ·) hq1, hq2,
        lt_of_le_of_lt (Nat.add_le_add_left (sp_ge_add hsrc_le) siteBase) hBase_w,
        lt_of_le_of_lt hdst_le hnIn_w⟩
    · have hge : (incDemSrc N v.1.2).length ≤ k.val := Nat.le_of_not_lt hlt
      let k' := k.val - (incDemSrc N v.1.2).length
      have hk' : k' < (incDemDst N v.1.2).length :=
        Nat.sub_lt_left_of_lt_add hge (k.isLt.trans_eq hdem_len)
      have hdst := (mem_incDemDst N v.1.2 ((incDemDst N v.1.2)[k']'hk')).1 (List.getElem_mem hk')
      have hsl_eq : demSlices[k.val]'k.isLt =
          (segSliceMap b1 (a v.1.1) (fun i =>
            if h : N.demDst i = v.1.2 then
              S'.nBits p + (∑ j, fU j) + finPrefixOff fW
                ((listMemEquiv (demW p) (demW_nd p) (demW_mem p)).symm
                  ⟨⟨v.1.1, i⟩, (congrArg P.site (congrArg (Sigma.mk v.1.1) h)).trans v.2⟩)
            else 0) (incDemDst N v.1.2))[k']'(by rw [segSliceMap_length]; exact hk') := by
        dsimp only [demSlices]
        rw [List.getElem_append_right (by rw [segSliceMap_length]; exact hge)]
        simp only [segSliceMap_length]; rfl
      rw [List.getElem_append_right (by rw [segSliceMap_length]; exact hge)] at hq0 hq1 hq2
      simp only [segSliceMap_length] at hq0 hq1 hq2
      rw [sp_segSliceMap_get _ _ _ (incDemDst N v.1.2) k' hk'] at hq0 hq1 hq2
      dsimp only at hq0 hq1 hq2
      rw [dif_pos hdst] at hq1
      rw [hsl_eq, sp_segSliceMap_get _ _ b1 (incDemDst N v.1.2) k' hk']
      dsimp only; rw [dif_pos hdst]
      have hts : (((incDemDst N v.1.2).take k').map (a v.1.1)).sum ≤
          segTotal (a v.1.1) (incDemDst N v.1.2) :=
        sp_take_map_sum_le (a v.1.1) (incDemDst N v.1.2) k'
      have hsrc_le : b1 + (((incDemDst N v.1.2).take k').map (a v.1.1)).sum ≤ K.numIn := by
        rw [hK_in]
        exact sp_ge_add (sp_ge_add (Nat.add_le_add_left hts b1))
      let wIdx' := (listMemEquiv (demW p) (demW_nd p) (demW_mem p)).symm
        ⟨⟨v.1.1, (incDemDst N v.1.2)[k']'hk'⟩,
          (congrArg P.site (congrArg (Sigma.mk v.1.1) hdst)).trans v.2⟩
      have hfp := finPrefixOff_add_le fW wIdx'
      have hdst_le : S'.nBits p + (∑ j, fU j) + finPrefixOff fW wIdx' ≤ S'.nBits p + St.τ p := by
        rw [hτ_eq, Nat.add_assoc]
        exact Nat.add_le_add_left
          (Nat.add_le_add_left (le_trans (Nat.le_add_right _ _) hfp) _) _
      have hq1' : S'.nBits p + wm (wm (sRow + 3) + 3 * k.val + 1) =
          S'.nBits p + (∑ j, fU j) + finPrefixOff fW wIdx' := by
        rw [hq1]; exact (Nat.add_assoc _ _ _).symm
      exact ⟨hq0, hq1', hq2,
        lt_of_le_of_lt (Nat.add_le_add_left (sp_ge_add hsrc_le) siteBase) hBase_w,
        lt_of_le_of_lt hdst_le hnIn_w⟩
  have hSupSl : ∀ k : Fin supSlices.length,
      let sl := supSlices[k.val]'k.isLt
      let q := wm (sRow + 5) + 3 * k.val
      wm q < Fintype.card N.E ∧ wm (q + 1) < numND + numΓ * Fintype.card N.E ∧ wm (q + 2) < 2 ∧
      sl.srcOff = b2 + ((supSlices.take k.val).map Slice.len).sum ∧
      wm (wdArr + γIdx.val * Fintype.card N.E + wm q) = sl.len ∧
      wm (naoP + 2 * wm (q + 1) + wm (q + 2)) = sl.dstOff ∧
      siteBase + sl.srcOff + sl.len < 2 ^ w := fun k => by
    obtain ⟨hq0, hq1, hq2⟩ := s9 ⟨k.val, by rw [← s6, hs6']; exact k.isLt⟩
    dsimp only at hq0 hq1 hq2 ⊢
    let ss1 := segSliceMap b2 wdγ (fun e =>
      if h : N.supSrc e = v.1.2 then
        S'.outOff p ((S'.outSlots p).symm ⟨.inr ⟨v.1.1, e⟩,
          (congrArg P.site (congrArg (Sigma.mk v.1.1) h)).trans v.2⟩)
      else 0) (incSupSrc N v.1.2)
    let ss2 := segSliceMap b3 wdγ (fun e =>
      if h : N.supDst e = v.1.2 then
        S'.inOff p ((S'.inSlots p).symm ⟨.inr ⟨v.1.1, e⟩,
          (congrArg P.site (congrArg (Sigma.mk v.1.1) h)).trans v.2⟩)
      else 0) (incSupDst N v.1.2)
    have hss1_len : ss1.length = (incSupSrc N v.1.2).length := segSliceMap_length _ _ _ _
    by_cases hlt : k.val < (incSupSrc N v.1.2).length
    · let e₀ := (incSupSrc N v.1.2)[k.val]'hlt
      have hsrc := (mem_incSupSrc N v.1.2 e₀).1 (List.getElem_mem hlt)
      rw [List.getElem_append_left (by rw [List.length_map]; exact hlt),
        List.getElem_map] at hq0 hq1 hq2
      dsimp only at hq0 hq1 hq2
      have hsl_eq : supSlices[k.val]'k.isLt =
          ⟨b2 + (((incSupSrc N v.1.2).take k.val).map wdγ).sum,
            S'.outOff p ((S'.outSlots p).symm ⟨.inr ⟨v.1.1, e₀⟩,
              (congrArg P.site (congrArg (Sigma.mk v.1.1) hsrc)).trans v.2⟩),
            wdγ e₀⟩ := by
        have h1 : supSlices[k.val]'k.isLt = ss1[k.val]'(hss1_len.symm ▸ hlt) :=
          List.getElem_append_left (hss1_len.symm ▸ hlt)
        rw [h1, sp_segSliceMap_get wdγ _ b2 (incSupSrc N v.1.2) k.val hlt]
        dsimp only; rw [dif_pos hsrc]
      have htake : ((supSlices.take k.val).map Slice.len).sum =
          (((incSupSrc N v.1.2).take k.val).map wdγ).sum := by
        change (((ss1 ++ ss2).take k.val).map Slice.len).sum = _
        rw [List.take_append_of_le_length (by rw [hss1_len]; exact hlt.le),
          List.map_take]
        dsimp only [ss1]
        rw [sp_segSliceMap_map_len, ← List.map_take]
      have hwd : wm (wdArr + γIdx.val * Fintype.card N.E + (eIdx N e₀).val) = wdγ e₀ := by
        have h := hWdEq γIdx (eIdx N e₀)
        dsimp only [γIdx] at h
        rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at h
        exact h
      have hnao := subst_nao_out S P ι supOut supOut_nd supOut_mem supIn supIn_nd supIn_mem
        cV cA' wm naoP (fun e => (hNAO e).1) p (.inr ⟨v.1.1, e₀⟩)
        ((congrArg P.site (congrArg (Sigma.mk v.1.1) hsrc)).trans v.2)
      have hts : (((incSupSrc N v.1.2).take k.val).map wdγ).sum + wdγ e₀ ≤
          segTotal wdγ (incSupSrc N v.1.2) := by
        rw [← list_take_succ_sum wdγ (incSupSrc N v.1.2) k.val hlt]
        exact sp_take_map_sum_le wdγ (incSupSrc N v.1.2) (k.val + 1)
      have hoff_le : b2 + (((incSupSrc N v.1.2).take k.val).map wdγ).sum + wdγ e₀ ≤ K.numIn := by
        rw [Nat.add_assoc, hK_in]
        exact sp_ge_add (Nat.add_le_add_left hts b2)
      rw [hsl_eq, hq0, hq1, hq2, htake]
      refine ⟨Fin.isLt _, Fin.isLt _, by decide, rfl, hwd,
        by rw [Nat.add_zero]; exact hnao, ?_⟩
      dsimp only
      rw [Nat.add_assoc siteBase]
      exact lt_of_le_of_lt (Nat.add_le_add_left (sp_ge_add hoff_le) siteBase) hBase_w
    · have hge : (incSupSrc N v.1.2).length ≤ k.val := Nat.le_of_not_lt hlt
      let k' := k.val - (incSupSrc N v.1.2).length
      have hk' : k' < (incSupDst N v.1.2).length :=
        Nat.sub_lt_left_of_lt_add hge (k.isLt.trans_eq hsup_len)
      let e₀ := (incSupDst N v.1.2)[k']'hk'
      have hdst := (mem_incSupDst N v.1.2 e₀).1 (List.getElem_mem hk')
      rw [List.getElem_append_right (by rw [List.length_map]; exact hge),
        List.getElem_map] at hq0 hq1 hq2
      simp only [List.length_map] at hq0 hq1 hq2
      have hsl_eq : supSlices[k.val]'k.isLt =
          ⟨b3 + (((incSupDst N v.1.2).take k').map wdγ).sum,
            S'.inOff p ((S'.inSlots p).symm ⟨.inr ⟨v.1.1, e₀⟩,
              (congrArg P.site (congrArg (Sigma.mk v.1.1) hdst)).trans v.2⟩),
            wdγ e₀⟩ := by
        have h1 : supSlices[k.val]'k.isLt =
            ss2[k']'(by dsimp only [ss2]; rw [segSliceMap_length]; exact hk') := by
          change (ss1 ++ ss2)[k.val]'k.isLt = _
          rw [List.getElem_append_right (by rw [hss1_len]; exact hge)]
          simp only [hss1_len]; rfl
        rw [h1, sp_segSliceMap_get wdγ _ b3 (incSupDst N v.1.2) k' hk']
        dsimp only; rw [dif_pos hdst]
      have htake : ((supSlices.take k.val).map Slice.len).sum =
          segTotal wdγ (incSupSrc N v.1.2) + (((incSupDst N v.1.2).take k').map wdγ).sum := by
        change (((ss1 ++ ss2).take k.val).map Slice.len).sum =
          ((incSupSrc N v.1.2).map wdγ).sum +
            (((incSupDst N v.1.2).take (k.val - (incSupSrc N v.1.2).length)).map wdγ).sum
        rw [List.take_append, List.take_of_length_le (by rw [hss1_len]; exact hge),
          hss1_len, List.map_append, List.sum_append, List.map_take]
        dsimp only [ss1, ss2]
        rw [sp_segSliceMap_map_len, sp_segSliceMap_map_len, ← List.map_take]
      have hwd : wm (wdArr + γIdx.val * Fintype.card N.E + (eIdx N e₀).val) = wdγ e₀ := by
        have h := hWdEq γIdx (eIdx N e₀)
        dsimp only [γIdx] at h
        rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at h
        exact h
      have hnao := subst_nao_in S P ι supOut supOut_nd supOut_mem supIn supIn_nd supIn_mem
        cV cA' wm naoP (fun e => (hNAO e).2) p (.inr ⟨v.1.1, e₀⟩)
        ((congrArg P.site (congrArg (Sigma.mk v.1.1) hdst)).trans v.2)
      have hts : (((incSupDst N v.1.2).take k').map wdγ).sum + wdγ e₀ ≤
          segTotal wdγ (incSupDst N v.1.2) := by
        rw [← list_take_succ_sum wdγ (incSupDst N v.1.2) k' hk']
        exact sp_take_map_sum_le wdγ (incSupDst N v.1.2) (k' + 1)
      have hoff_le : b3 + (((incSupDst N v.1.2).take k').map wdγ).sum + wdγ e₀ ≤ K.numIn := by
        rw [Nat.add_assoc, hK_in]; exact Nat.add_le_add_left hts b3
      rw [hsl_eq, hq0, hq1, hq2, htake]
      refine ⟨Fin.isLt _, Fin.isLt _, by decide, Nat.add_assoc _ _ _, hwd, hnao, ?_⟩
      dsimp only
      rw [Nat.add_assoc siteBase]
      exact lt_of_le_of_lt (Nat.add_le_add_left (sp_ge_add hoff_le) siteBase) hBase_w
  have hProg := hProgArr γIdx vIdx
  dsimp only at hProg
  rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at hProg
  have hargs0 : ∀ op ∈ ops0, op.argsLen ≤ maxArgs := fun op hop => by
    obtain ⟨op0, hop0, rfl⟩ := List.mem_map.mp hop
    rw [shiftSymOp_argsLen]
    exact le_trans ((E.R (a v.1.1)).Kprog_args_le (ι v.1.1).1 (ι v.1.1).2 v.1.2 op0 hop0)
      hArgsS1.1
  have hwire0 : ∀ op ∈ ops0, ∀ j : Fin op.argsLen,
      (match op with
       | .repeatBlock _ _ _ as => (as[j.val]'(by simpa [SymOp.argsLen] using j.isLt)).1 + siteBase
       | .s1Repeat _ _ _ _ _ => 0) < 2 ^ w := fun op hop j => by
    obtain ⟨op0, hop0, rfl⟩ := List.mem_map.mp hop
    obtain ⟨c, tag, args, rfl⟩ :=
      (E.R (a v.1.1)).Kprog_ops_shape (ι v.1.1).1 (ι v.1.1).2 v.1.2 op0 hop0
    obtain ⟨_, _, hwf_a⟩ := ((E.R (a v.1.1)).Kprog_wf (ι v.1.1).1 (ι v.1.1).2 v.1.2).2.2 _ hop0
    have hj : j.val < args.length := by simpa [shiftSymOp, SymOp.argsLen] using j.isLt
    have hle : (args[j.val]'hj).1 ≤ K.numIn + K.numHid := (hwf_a _ (List.getElem_mem hj)).1
    dsimp only [shiftSymOp]
    simp only [List.getElem_map, Nat.add_zero]
    rw [Nat.add_comm]
    exact lt_of_le_of_lt (Nat.add_le_add_left hle siteBase) hBase_w
  have hOpHi' : opStart + 7 * (demSlices.length + supSlices.length + ops0.length) ≤ hpCur := by
    rw [hdem_len, hsup_len, hops0_len]
    have heq : nDem + nSup + K.ops.length =
        (incDemSrc N v.1.2).length + (incDemDst N v.1.2).length +
        (incSupSrc N v.1.2).length + (incSupDst N v.1.2).length + K.ops.length := by
      dsimp only [nDem, nSup]; ring
    rw [heq]; exact hOpEndCur
  have hHp_w' : hpCur + 4 * (demSlices.length + supSlices.length) +
      2 * (ops0.map (·.argsLen)).sum < 2 ^ w := by
    rw [hdem_len, hsup_len, hops0_sum]
    have heq : nDem + nSup =
        (incDemSrc N v.1.2).length + (incDemDst N v.1.2).length +
        (incSupSrc N v.1.2).length + (incSupDst N v.1.2).length := by
      dsimp only [nDem, nSup]; ring
    rw [heq]; exact hHpEnd
  have hA'_half : numND + numΓ * Fintype.card N.E < 2 ^ (w - 1) :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)) hNA'_half
  obtain ⟨wm', rem', hev, hr, hnop, hhlo, hhhi, hhid, hsym, hfr⟩ :=
    sp_site_run (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw
      libEqE hdEq hvEq libEq siteArr sIdx.val (S'.nBits p) (St.τ p) (finPrefixOff siteTot sIdx)
      γIdx.val vIdx.val (wm (sRow + 3)) (wm (sRow + 5)) b2 (K.numIn + K.numHid)
      wdArr progArr naoP numΓ (Fintype.card N.E) (Fintype.card N.V)
      (numND + numΓ * Fintype.card N.E) maxArgs hpLo hp1 opStart hpCur rem
      demSlices supSlices ops0 h300_lo hLoHp1 v10 hsRow_hp s3 hs4' s7 hs8'
      h300_wd hWdHp1 h300_prog hProgHp1 h300_nao hNaoHp1 γIdx.isLt vIdx.isLt
      hgnV_half hnV_half hnE_half hA'_half hOpStartLo hOpHi' hHp_w' hBase_w
      s0 s1 hs2' rfl hs6' rfl s10 hDemSl hSupSl hProg hargs0 hwire0 hwm
      hStageM hSPtr hS2 hAux1 hHid hWA hWH hWE hPA hS5 hNOP hHp hLibEq
      (by rw [hdem_len, hsup_len, hops0_len]; exact hrem)
  have hshift : ops0.map (shiftSymOp siteBase 0) = K.ops.map (shiftSymOp siteBase libOff) := by
    dsimp only [ops0]; rw [List.map_map]
    refine List.map_congr_left fun op _ => ?_
    rw [Function.comp_apply, shiftSymOp_add, Nat.zero_add, Nat.add_zero]
  rw [hdem_len, hsup_len, hops0_len] at hr
  rw [hdem_len, hsup_len, hops0_sum] at hhhi
  dsimp only at hnop hsym
  rw [hshift] at hnop hsym
  exact ⟨wm', rem', hev, hr, hnop, hhlo, hhhi, hhid, hsym, hfr⟩

/-! ##### `hBuildSubstDesc` copies sub-lemmas -/

/-- Exact register slots clobbered by `hBuildSubstDesc`'s per-vertex copy-table block. -/
def buildSubstDescCopiesClobs : List ℕ :=
  [dvAux3, dvAux4, dvRoundK, dvWorkA, dvWorkB, dvSubstCopLen, dvWorkC, dvSubstLocPtr,
    dvHeap, dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6]

lemma buildSubstDescCopiesClobs_sub :
    ∀ x ∈ buildSubstDescCopiesClobs, x ∈ buildSubstDescClobs := by decide

private lemma sp_ifZero_load_v {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (s : ℕ) {a val : ℕ} (sThen sElse : MemStmt) (bcw bcc rem : ℕ)
    (P : (ℕ → ℕ) → Prop)
    (hs : 32 ≤ s ∧ s < 300) (hwm : ∀ x, wm x < 2 ^ w)
    (ha : wm s = a) (ha32 : 32 ≤ a) (hm : wm a = val)
    (hrem : bcw * w + (bcc + 102) ≤ rem)
    (hThen : val = 0 → ∀ w1 r1, (∀ x, 32 ≤ x → w1 x = wm x) → (∀ x, w1 x < 2 ^ w) →
      bcw * w + bcc ≤ r1 →
      ∃ w' r', evalMemStmt w R A u Dc sThen w1 om r1 = some (w', om, r') ∧
        SpRem r1 (bcw * w + bcc) r' ∧ (∀ x, w' x < 2 ^ w) ∧ P w')
    (hElse : val ≠ 0 → ∀ w1 r1, (∀ x, 32 ≤ x → w1 x = wm x) → (∀ x, w1 x < 2 ^ w) →
      bcw * w + bcc ≤ r1 →
      ∃ w' r', evalMemStmt w R A u Dc sElse w1 om r1 = some (w', om, r') ∧
        SpRem r1 (bcw * w + bcc) r' ∧ (∀ x, w' x < 2 ^ w) ∧ P w') :
    ∃ w' r', evalMemStmt w R A u Dc (hIfZero (eLoad (eV s)) sThen sElse) wm om rem =
        some (w', om, r') ∧
      SpRem rem (bcw * w + (bcc + 102)) r' ∧ (∀ x, w' x < 2 ^ w) ∧ P w' := by
  have h512 := sp_512 hw
  have hce : hExprCost w (eLoad (eV s)) = 54 := rfl
  have hev : SpEv w R A Dc wm (eLoad (eV s)) val := sp_ev_load_v ha ha32 hm
  refine evalMemStmt_hIfZero_ex (R := R) (A := A) (u := u) (Dc := Dc) (by omega)
    (by simp [HExpr.depth]) ⟨hs.1, by omega⟩ hwm hev.1 hev.2 (by rw [hce]; omega)
    (fun h0 w1 r1 hf hw1 hr1 => by
      rw [hce] at hr1
      obtain ⟨w', r', he, hr, hw', hP⟩ := hThen h0 w1 r1 hf hw1 (by omega)
      refine ⟨w', r', he, ?_, hw', hP⟩
      dsimp only [SpRem] at hr ⊢; omega)
    (fun hn w1 r1 hf hw1 hr1 => by
      rw [hce] at hr1
      obtain ⟨w', r', he, hr, hw', hP⟩ := hElse hn w1 r1 hf hw1 (by omega)
      refine ⟨w', r', he, ?_, hw', hP⟩
      dsimp only [SpRem] at hr ⊢; omega)

private lemma sp_copies_pro1 {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (dRow hid oldVTbl wIdx oldD inD outP inP rem : ℕ)
    (hDR300 : 300 ≤ dRow) (hDR_w : dRow + 2 < 2 ^ w)
    (hVT300 : 300 ≤ oldVTbl) (hVT_dr : oldVTbl + 5 * wIdx + 5 ≤ dRow)
    (hwIdx_half : wIdx < 2 ^ (w - 1)) (hcp_w : oldD + inD < 2 ^ w)
    (hwm : ∀ x, wm x < 2 ^ w) (hS0 : wm dvS0Ptr = dRow) (hHid : wm dvHidSum = hid)
    (hWF : wm dvWorkF = oldVTbl) (hV : wm dvV = wIdx)
    (hr0 : wm (oldVTbl + 5 * wIdx) = oldD) (hr1 : wm (oldVTbl + 5 * wIdx + 1) = inD)
    (hr3 : wm (oldVTbl + 5 * wIdx + 3) = outP) (hr4 : wm (oldVTbl + 5 * wIdx + 4) = inP)
    (hrem : 66 * w + 948 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mSeqList
        [ hStore (eAdd (eV dvS0Ptr) (eC 2)) (eV dvHidSum),
          hAssign dvAux3 (eAdd (eV dvWorkF) (eMul (eC 5) (eV dvV))),
          hAssign dvAux4 (eLoad (eV dvAux3)),
          hAssign dvRoundK (eLoad (eAdd (eV dvAux3) (eC 1))),
          hAssign dvWorkA (eLoad (eAdd (eV dvAux3) (eC 3))),
          hAssign dvWorkB (eLoad (eAdd (eV dvAux3) (eC 4))),
          hAssign dvSubstCopLen (eAdd (eV dvAux4) (eV dvRoundK)) ]) wm om rem =
        some (wm', om, rem') ∧
      SpRem rem (66 * w + 948) rem' ∧ (∀ x, wm' x < 2 ^ w) ∧
      wm' (dRow + 2) = hid ∧ wm' dvAux4 = oldD ∧ wm' dvRoundK = inD ∧
      wm' dvWorkA = outP ∧ wm' dvWorkB = inP ∧ wm' dvSubstCopLen = oldD + inD ∧
      (∀ x, 32 ≤ x → x ∉ [dvAux3, dvAux4, dvRoundK, dvWorkA, dvWorkB, dvSubstCopLen] →
        x ≠ dRow + 2 → wm' x = wm x) := by
  let row := oldVTbl + 5 * wIdx
  have hrow3 : 300 ≤ row := sp_ge_add hVT300
  have hd2_3 : 300 ≤ dRow + 2 := sp_ge_add hDR300
  have hrow_lt : ∀ d, d < 5 → row + d < dRow := fun d hd => sp_add_lt_of_le hVT_dr hd
  have hrow_w : ∀ d, d < 5 → row + d < 2 ^ w := fun d hd =>
    lt_trans (hrow_lt d hd) (lt_of_le_of_lt (Nat.le_add_right _ _) hDR_w)
  obtain ⟨w1, r1, e1, c1, hw1, v1, f1⟩ := sp_store (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw (eAdd (eV dvS0Ptr) (eC 2)) (eV dvHidSum) 0 138 rem
    (by decide) (by decide) (by decide) (by decide) (by decide) hwm
    (sp_ev_add_c hS0 hDR_w) (sp_ev_v hHid) (sp_need0 hrem (by decide) (by decide))
  have m1 : ∀ d, d < 5 → w1 (row + d) = wm (row + d) := fun d hd =>
    f1 _ (sp_32 (sp_ge_add hrow3))
      (Nat.ne_of_lt (lt_of_lt_of_le (hrow_lt d hd) (Nat.le_add_right _ _)))
  obtain ⟨w2, r2, e2, c2, hw2, v2, f2⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvAux3 (eAdd (eV dvWorkF) (eMul (eC 5) (eV dvV))) 66 204 r1
    (by decide) (by decide) (by decide) hw1
    (sp_ev_add_cmul hw (by decide)
      ((f1 _ (by decide) (sp_ne_300 (by decide) hd2_3)).trans hWF)
      ((f1 _ (by decide) (sp_ne_300 (by decide) hd2_3)).trans hV)
      hwIdx_half (by simpa [row] using hrow_w 0 (by decide)))
    (sp_need hrem c1 (by decide) (by decide))
  have c12 := sp_rem_lin c1 c2
  have m2 : ∀ d, d < 5 → w2 (row + d) = wm (row + d) := fun d hd =>
    (f2 _ (sp_32 (sp_ge_add hrow3)) (sp_300_ne (sp_ge_add hrow3) (by decide))).trans (m1 d hd)
  obtain ⟨w3, r3, e3, c3, hw3, v3, f3⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvAux4 (eLoad (eV dvAux3)) 0 78 r2 (by decide) (by decide) (by decide) hw2
    (sp_ev_load_v v2 (sp_32 hrow3) (Eq.trans (by simpa using m2 0 (by decide)) hr0))
    (sp_need hrem c12 (by decide) (by decide))
  have c13 := sp_rem_lin c12 c3
  have m3 : ∀ d, d < 5 → w3 (row + d) = wm (row + d) := fun d hd =>
    (f3 _ (sp_32 (sp_ge_add hrow3)) (sp_300_ne (sp_ge_add hrow3) (by decide))).trans (m2 d hd)
  obtain ⟨w4, r4, e4, c4, hw4, v4, f4⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvRoundK (eLoad (eAdd (eV dvAux3) (eC 1))) 0 138 r3
    (by decide) (by decide) (by decide) hw3
    (sp_ev_load_c ((f3 _ (by decide) (by decide)).trans v2) (sp_32 hrow3)
      (hrow_w 1 (by decide)) ((m3 1 (by decide)).trans hr1))
    (sp_need hrem c13 (by decide) (by decide))
  have c14 := sp_rem_lin c13 c4
  have m4 : ∀ d, d < 5 → w4 (row + d) = wm (row + d) := fun d hd =>
    (f4 _ (sp_32 (sp_ge_add hrow3)) (sp_300_ne (sp_ge_add hrow3) (by decide))).trans (m3 d hd)
  obtain ⟨w5, r5, e5, c5, hw5, v5, f5⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvWorkA (eLoad (eAdd (eV dvAux3) (eC 3))) 0 138 r4
    (by decide) (by decide) (by decide) hw4
    (sp_ev_load_c ((f4 _ (by decide) (by decide)).trans ((f3 _ (by decide) (by decide)).trans v2))
      (sp_32 hrow3) (hrow_w 3 (by decide)) ((m4 3 (by decide)).trans hr3))
    (sp_need hrem c14 (by decide) (by decide))
  have c15 := sp_rem_lin c14 c5
  have m5 : ∀ d, d < 5 → w5 (row + d) = wm (row + d) := fun d hd =>
    (f5 _ (sp_32 (sp_ge_add hrow3)) (sp_300_ne (sp_ge_add hrow3) (by decide))).trans (m4 d hd)
  obtain ⟨w6, r6, e6, c6, hw6, v6, f6⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvWorkB (eLoad (eAdd (eV dvAux3) (eC 4))) 0 138 r5
    (by decide) (by decide) (by decide) hw5
    (sp_ev_load_c ((f5 _ (by decide) (by decide)).trans ((f4 _ (by decide) (by decide)).trans
        ((f3 _ (by decide) (by decide)).trans v2)))
      (sp_32 hrow3) (hrow_w 4 (by decide)) ((m5 4 (by decide)).trans hr4))
    (sp_need hrem c15 (by decide) (by decide))
  have c16 := sp_rem_lin c15 c6
  obtain ⟨w7, r7, e7, c7, hw7, v7, f7⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvSubstCopLen (eAdd (eV dvAux4) (eV dvRoundK)) 0 114 r6
    (by decide) (by decide) (by decide) hw6
    (sp_ev_add (sp_ev_v ((f6 _ (by decide) (by decide)).trans ((f5 _ (by decide) (by decide)).trans
        ((f4 _ (by decide) (by decide)).trans v3))))
      (sp_ev_v ((f6 _ (by decide) (by decide)).trans ((f5 _ (by decide) (by decide)).trans v4)))
      hcp_w) (sp_need hrem c16 (by decide) (by decide))
  have k71 : ∀ x, 32 ≤ x → x ∉ [dvAux3, dvAux4, dvRoundK, dvWorkA, dvWorkB, dvSubstCopLen] →
      w7 x = w1 x := fun x hx hn => by
    rw [f7 x hx (sp_ne_of_not_mem (by decide) hn), f6 x hx (sp_ne_of_not_mem (by decide) hn),
      f5 x hx (sp_ne_of_not_mem (by decide) hn), f4 x hx (sp_ne_of_not_mem (by decide) hn),
      f3 x hx (sp_ne_of_not_mem (by decide) hn), f2 x hx (sp_ne_of_not_mem (by decide) hn)]
  refine ⟨w7, r7, sp_seq hw hwm e1 (sp_seq hw hw1 e2 (sp_seq hw hw2 e3 (sp_seq hw hw3 e4
      (sp_seq hw hw4 e5 (sp_seq hw hw5 e6 e7))))),
    sp_rem_lin_le (sp_rem_lin c16 c7) (by decide) (by decide), hw7,
    (k71 _ (sp_32 hd2_3) (sp_not_mem_300 (by decide) hd2_3)).trans v1,
    (f7 _ (by decide) (by decide)).trans ((f6 _ (by decide) (by decide)).trans
      ((f5 _ (by decide) (by decide)).trans ((f4 _ (by decide) (by decide)).trans v3))),
    (f7 _ (by decide) (by decide)).trans ((f6 _ (by decide) (by decide)).trans
      ((f5 _ (by decide) (by decide)).trans v4)),
    (f7 _ (by decide) (by decide)).trans ((f6 _ (by decide) (by decide)).trans v5),
    (f7 _ (by decide) (by decide)).trans v6, v7,
    fun x hx hn hd2 => (k71 x hx hn).trans (f1 x hx hd2)⟩

private lemma sp_copies_pro2 {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (dRow hpStart wIdx cpLen rem : ℕ)
    (hDR300 : 300 ≤ dRow) (hDR_hp : dRow + 7 ≤ hpStart)
    (hcp_half : cpLen < 2 ^ (w - 1)) (hHp_w : hpStart + 3 + 3 * cpLen < 2 ^ w)
    (hwm : ∀ x, wm x < 2 ^ w) (hS0 : wm dvS0Ptr = dRow) (hV : wm dvV = wIdx)
    (hCL : wm dvSubstCopLen = cpLen) (hHp : wm dvHeap = hpStart)
    (hrem : 66 * w + 852 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mSeqList
        [ hAssign dvWorkC (eV dvHeap),
          hAssign dvSubstLocPtr (eAdd (eV dvWorkC) (eC 3)),
          hStore (eAdd (eV dvS0Ptr) (eC 6)) (eV dvWorkC),
          hStoreTriple (eV dvWorkC) (eV dvV) (eV dvSubstLocPtr) (eV dvSubstCopLen),
          hAssign dvHeap (eAdd (eV dvSubstLocPtr) (eMul (eC 3) (eV dvSubstCopLen))) ])
        wm om rem = some (wm', om, rem') ∧
      SpRem rem (66 * w + 852) rem' ∧ (∀ x, wm' x < 2 ^ w) ∧
      wm' dvSubstLocPtr = hpStart + 3 ∧ wm' dvHeap = hpStart + 3 + 3 * cpLen ∧
      wm' (dRow + 6) = hpStart ∧
      wm' hpStart = wIdx ∧ wm' (hpStart + 1) = hpStart + 3 ∧ wm' (hpStart + 2) = cpLen ∧
      (∀ x, 32 ≤ x → x ∉ [dvWorkC, dvSubstLocPtr, dvHeap] → x ≠ dRow + 6 →
        (x < hpStart ∨ hpStart + 3 ≤ x) → wm' x = wm x) := by
  have hd6_3 : 300 ≤ dRow + 6 := sp_ge_add hDR300
  have hd6_lt : dRow + 6 < hpStart := sp_add_lt_of_le hDR_hp (by decide)
  have hhp3 : 300 ≤ hpStart := le_trans hd6_3 hd6_lt.le
  have hhp3_w : hpStart + 3 < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hHp_w
  obtain ⟨w1, r1, e1, c1, hw1, v1, f1⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvWorkC (eV dvHeap) 0 48 rem (by decide) (by decide) (by decide) hwm
    (sp_ev_v hHp) (sp_need0 hrem (by decide) (by decide))
  obtain ⟨w2, r2, e2, c2, hw2, v2, f2⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvSubstLocPtr (eAdd (eV dvWorkC) (eC 3)) 0 108 r1
    (by decide) (by decide) (by decide) hw1 (sp_ev_add_c v1 hhp3_w)
    (sp_need hrem c1 (by decide) (by decide))
  have c12 := sp_rem_lin c1 c2
  obtain ⟨w3, r3, e3, c3, hw3, v3, f3⟩ := sp_store (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw (eAdd (eV dvS0Ptr) (eC 6)) (eV dvWorkC) 0 138 r2
    (by decide) (by decide) (by decide) (by decide) (by decide) hw2
    (sp_ev_add_c ((f2 _ (by decide) (by decide)).trans ((f1 _ (by decide) (by decide)).trans hS0))
      (lt_trans hd6_lt (lt_of_le_of_lt (Nat.le_add_right _ _) hhp3_w)))
    (sp_ev_v ((f2 _ (by decide) (by decide)).trans v1))
    (sp_need hrem c12 (by decide) (by decide))
  have c13 := sp_rem_lin c12 c3
  have k3 : ∀ s, 32 ≤ s → s < 300 → w3 s = w2 s := fun s h1 h2 => f3 s h1 (sp_ne_300 h2 hd6_3)
  obtain ⟨w4, r4, e4, c4, hw4, t0, t1, t2, f4⟩ := sp_triple (R := R) (A := A) (u := u)
    (Dc := Dc) (om := om) hw (eV dvWorkC) (eV dvV) (eV dvSubstLocPtr) (eV dvSubstCopLen)
    0 354 r3 hpStart (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hw3 (sp_32 hhp3) (Nat.lt_of_succ_lt hhp3_w)
    (fun w'' hf => by
      have hs : ∀ s, 32 ≤ s → s < 300 → w'' s = w2 s := fun s h1 h2 =>
        (hf s h1 (Or.inl (sp_lt_300 h2 hhp3))).trans (k3 s h1 h2)
      exact ⟨sp_ev_v ((hs _ (by decide) (by decide)).trans
          ((f2 _ (by decide) (by decide)).trans v1)),
        sp_ev_v ((hs _ (by decide) (by decide)).trans ((f2 _ (by decide) (by decide)).trans
          ((f1 _ (by decide) (by decide)).trans hV))),
        sp_ev_v ((hs _ (by decide) (by decide)).trans v2),
        sp_ev_v ((hs _ (by decide) (by decide)).trans ((f2 _ (by decide) (by decide)).trans
          ((f1 _ (by decide) (by decide)).trans hCL)))⟩)
    (sp_need hrem c13 (by decide) (by decide))
  have c14 := sp_rem_lin c13 c4
  have k4 : ∀ s, 32 ≤ s → s < 300 → w4 s = w2 s := fun s h1 h2 =>
    (f4 s h1 (Or.inl (sp_lt_300 h2 hhp3))).trans (k3 s h1 h2)
  obtain ⟨w5, r5, e5, c5, hw5, v5, f5⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvHeap (eAdd (eV dvSubstLocPtr) (eMul (eC 3) (eV dvSubstCopLen))) 66 204 r4
    (by decide) (by decide) (by decide) hw4
    (sp_ev_add_cmul hw (by decide) ((k4 _ (by decide) (by decide)).trans v2)
      ((k4 _ (by decide) (by decide)).trans ((f2 _ (by decide) (by decide)).trans
        ((f1 _ (by decide) (by decide)).trans hCL))) hcp_half hHp_w)
    (sp_need hrem c14 (by decide) (by decide))
  have m5 : ∀ x, 300 ≤ x → w5 x = w4 x := fun x hx => f5 x (sp_32 hx) (sp_300_ne hx (by decide))
  refine ⟨w5, r5, sp_seq hw hwm e1 (sp_seq hw hw1 e2 (sp_seq hw hw2 e3 (sp_seq hw hw3 e4 e5))),
    sp_rem_lin_le (sp_rem_lin c14 c5) (by decide) (by decide), hw5,
    (f5 _ (by decide) (by decide)).trans ((k4 _ (by decide) (by decide)).trans v2), v5,
    (m5 _ hd6_3).trans ((f4 _ (sp_32 hd6_3) (Or.inl hd6_lt)).trans v3),
    (m5 _ hhp3).trans t0, (m5 _ (sp_ge_add hhp3)).trans t1,
    (m5 _ (sp_ge_add hhp3)).trans t2, fun x hx hn hd6 hrg => by
      rw [f5 x hx (sp_ne_of_not_mem (by decide) hn), f4 x hx hrg, f3 x hx hd6,
        f2 x hx (sp_ne_of_not_mem (by decide) hn), f1 x hx (sp_ne_of_not_mem (by decide) hn)]⟩

private lemma sp_copies_pre5 {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (slotVar offC : ℕ) (hSV : 32 ≤ slotVar ∧ slotVar < 300) (hSV_ne : slotVar ≠ dvTmp1)
    (slotP aTbl pRow mapP j numA aIdx sOff len q0 q1 rem : ℕ)
    (hSP300 : 300 ≤ slotP) (hSP_w : slotP + 2 * j + 1 < 2 ^ w)
    (hAT300 : 300 ≤ aTbl) (hAT_w : aTbl + 3 * numA < 2 ^ w)
    (hPR300 : 300 ≤ pRow) (hPR_w : pRow + offC < 2 ^ w)
    (hMP300 : 300 ≤ mapP) (hMP_w : mapP + 2 * j + 1 < 2 ^ w)
    (hj_half : j < 2 ^ (w - 1)) (hA_half : numA < 2 ^ (w - 1)) (ha_lt : aIdx < numA)
    (hwm : ∀ x, wm x < 2 ^ w) (hSlV : wm slotVar = slotP) (hI : wm dvI = j)
    (hWG : wm dvWorkG = aTbl) (hS1 : wm dvS1Ptr = pRow)
    (hs0 : wm (slotP + 2 * j) = aIdx) (hs1 : wm (slotP + 2 * j + 1) = sOff)
    (hat : wm (aTbl + 3 * aIdx + 2) = len) (hmp : wm (pRow + offC) = mapP)
    (hq0 : wm (mapP + 2 * j) = q0) (hq1 : wm (mapP + 2 * j + 1) = q1)
    (hrem : 264 * w + 1254 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mSeqList
        [ hAssign dvTmp1 (eLoad (eAdd (eV slotVar) (eMul (eC 2) (eV dvI)))),
          hAssign dvTmp2 (eLoad (eAdd (eAdd (eV slotVar) (eMul (eC 2) (eV dvI))) (eC 1))),
          hAssign dvTmp3 (eLoad (eAdd (eV dvWorkG) (eAdd (eMul (eC 3) (eV dvTmp1)) (eC 2)))),
          hAssign dvTmp4 (eAdd (eLoad (eAdd (eV dvS1Ptr) (eC offC))) (eMul (eC 2) (eV dvI))),
          hAssign dvTmp5 (eLoad (eAdd (eV dvTmp4) (eC 1))) ]) wm om rem =
        some (wm', om, rem') ∧
      SpRem rem (264 * w + 1254) rem' ∧ (∀ x, wm' x < 2 ^ w) ∧
      wm' dvTmp2 = sOff ∧ wm' dvTmp3 = len ∧ wm' dvTmp4 = mapP + 2 * j ∧
      wm' dvTmp5 = q1 ∧ wm' (mapP + 2 * j) = q0 ∧
      (∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5] → wm' x = wm x) := by
  have ha_half : aIdx < 2 ^ (w - 1) := lt_trans ha_lt hA_half
  have hat_lt : aTbl + 3 * aIdx + 2 < 2 ^ w :=
    sp_idx_lt ha_lt (by decide : 2 < 3) hAT_w.le
  obtain ⟨w1, r1, e1, c1, hw1, v1, f1⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvTmp1 (eLoad (eAdd (eV slotVar) (eMul (eC 2) (eV dvI)))) 66 234 rem
    (by simp [HExpr.depth]) (by simp only [spVarsInB]; rw [decide_eq_true hSV]; decide)
    (by simp [spCostP]) hwm
    (sp_ev_load (sp_ev_add_cmul hw (by decide) hSlV hI hj_half (Nat.lt_of_succ_lt hSP_w))
      (sp_32 (sp_ge_add hSP300)) hs0) (sp_need0 hrem (by decide) (by decide))
  have m1 : ∀ x, 300 ≤ x → w1 x = wm x := fun x hx => f1 x (sp_32 hx) (sp_300_ne hx (by decide))
  obtain ⟨w2, r2, e2, c2, hw2, v2, f2⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvTmp2 (eLoad (eAdd (eAdd (eV slotVar) (eMul (eC 2) (eV dvI))) (eC 1)))
    66 294 r1 (by simp [HExpr.depth]) (by simp only [spVarsInB]; rw [decide_eq_true hSV]; decide)
    (by simp [spCostP]) hw1
    (sp_ev_load (sp_ev_add (sp_ev_add_cmul hw (by decide)
        ((f1 _ hSV.1 hSV_ne).trans hSlV) ((f1 _ (by decide) (by decide)).trans hI)
        hj_half (Nat.lt_of_succ_lt hSP_w)) (sp_ev_c9 hw (by decide)) hSP_w)
      (sp_32 (sp_ge_add (sp_ge_add hSP300))) ((m1 _ (sp_ge_add (sp_ge_add hSP300))).trans hs1))
    (sp_need hrem c1 (by decide) (by decide))
  have c12 := sp_rem_lin c1 c2
  have m2 : ∀ x, 300 ≤ x → w2 x = wm x := fun x hx =>
    (f2 x (sp_32 hx) (sp_300_ne hx (by decide))).trans (m1 x hx)
  obtain ⟨w3, r3, e3, c3, hw3, v3, f3⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvTmp3 (eLoad (eAdd (eV dvWorkG) (eAdd (eMul (eC 3) (eV dvTmp1)) (eC 2))))
    66 294 r2 (by decide) (by decide) (by decide) hw2
    (sp_ev_load (sp_ev_eq (aTbl + 3 * aIdx + 2)
      (sp_ev_add (sp_ev_v ((f2 _ (by decide) (by decide)).trans
          ((f1 _ (by decide) (by decide)).trans hWG)))
        (sp_ev_add (sp_ev_cmul hw (by decide) ((f2 _ (by decide) (by decide)).trans v1)
            ha_half (by omega)) (sp_ev_c9 hw (by decide)) (by omega))
        (by rw [← Nat.add_assoc]; exact hat_lt)) (Nat.add_assoc _ _ _).symm)
      (sp_32 (sp_ge_add (sp_ge_add hAT300))) ((m2 _ (sp_ge_add (sp_ge_add hAT300))).trans hat))
    (sp_need hrem c12 (by decide) (by decide))
  have c13 := sp_rem_lin c12 c3
  have m3 : ∀ x, 300 ≤ x → w3 x = wm x := fun x hx =>
    (f3 x (sp_32 hx) (sp_300_ne hx (by decide))).trans (m2 x hx)
  obtain ⟨w4, r4, e4, c4, hw4, v4, f4⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvTmp4 (eAdd (eLoad (eAdd (eV dvS1Ptr) (eC offC))) (eMul (eC 2) (eV dvI)))
    66 294 r3 (by simp [HExpr.depth]) (by simp only [spVarsInB]; decide) (by simp [spCostP]) hw3
    (sp_ev_add (sp_ev_load_c ((f3 _ (by decide) (by decide)).trans
        ((f2 _ (by decide) (by decide)).trans ((f1 _ (by decide) (by decide)).trans hS1)))
        (sp_32 hPR300) hPR_w ((m3 _ (sp_ge_add hPR300)).trans hmp))
      (sp_ev_cmul hw (by decide) ((f3 _ (by decide) (by decide)).trans
        ((f2 _ (by decide) (by decide)).trans ((f1 _ (by decide) (by decide)).trans hI)))
        hj_half (by omega)) (Nat.lt_of_succ_lt hMP_w))
    (sp_need hrem c13 (by decide) (by decide))
  have c14 := sp_rem_lin c13 c4
  have m4 : ∀ x, 300 ≤ x → w4 x = wm x := fun x hx =>
    (f4 x (sp_32 hx) (sp_300_ne hx (by decide))).trans (m3 x hx)
  obtain ⟨w5, r5, e5, c5, hw5, v5, f5⟩ := sp_assign (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvTmp5 (eLoad (eAdd (eV dvTmp4) (eC 1))) 0 138 r4
    (by decide) (by decide) (by decide) hw4
    (sp_ev_load_c v4 (sp_32 (sp_ge_add hMP300)) hMP_w
      ((m4 _ (sp_ge_add (sp_ge_add hMP300))).trans hq1))
    (sp_need hrem c14 (by decide) (by decide))
  refine ⟨w5, r5, sp_seq hw hwm e1 (sp_seq hw hw1 e2 (sp_seq hw hw2 e3 (sp_seq hw hw3 e4 e5))),
    sp_rem_lin_le (sp_rem_lin c14 c5) (by decide) (by decide), hw5,
    (f5 _ (by decide) (by decide)).trans ((f4 _ (by decide) (by decide)).trans
      ((f3 _ (by decide) (by decide)).trans v2)),
    (f5 _ (by decide) (by decide)).trans ((f4 _ (by decide) (by decide)).trans v3),
    (f5 _ (by decide) (by decide)).trans v4, v5,
    (f5 _ (sp_32 (sp_ge_add hMP300)) (sp_300_ne (sp_ge_add hMP300) (by decide))).trans
      ((m4 _ (sp_ge_add hMP300)).trans hq0), fun x hx hn => ?_⟩
  rw [f5 x hx (sp_ne_of_not_mem (by decide) hn), f4 x hx (sp_ne_of_not_mem (by decide) hn),
    f3 x hx (sp_ne_of_not_mem (by decide) hn), f2 x hx (sp_ne_of_not_mem (by decide) hn),
    f1 x hx (sp_ne_of_not_mem (by decide) hn)]

private lemma sp_copies_outLoop {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (outP aTbl pRow mapP naoP locPtr oldD numA numA' nBits hp1 rem : ℕ)
    (spec : Fin oldD → ℕ × ℕ × ℕ)
    (hHP1_300 : 300 ≤ hp1) (hLocLo : hp1 ≤ locPtr)
    (hLoc_w : locPtr + 3 * oldD < 2 ^ w)
    (hAT300 : 300 ≤ aTbl) (hAT_hp : aTbl + 3 * numA ≤ hp1)
    (hPR300 : 300 ≤ pRow) (hPR_hp : pRow + 8 ≤ hp1)
    (hMP300 : 300 ≤ mapP) (hMP_hp : mapP + 2 * oldD ≤ hp1)
    (hNao300 : 300 ≤ naoP) (hNao_hp : naoP + 2 * numA' ≤ hp1)
    (hOutRg : 0 < oldD → 300 ≤ outP ∧ outP + 2 * oldD ≤ hp1)
    (hD_half : oldD < 2 ^ (w - 1)) (hA_half : numA < 2 ^ (w - 1))
    (hA'_half : numA' < 2 ^ (w - 1))
    (hRow : ∀ j : Fin oldD,
      let aIdx := wm (outP + 2 * j.val)
      let q := mapP + 2 * j.val
      aIdx < numA ∧ wm (outP + 2 * j.val + 1) = (spec j).1 ∧
      wm (aTbl + 3 * aIdx + 2) = (spec j).2.2 ∧
      ((wm q = 0 ∧ wm (q + 1) < numA' ∧ wm (naoP + 2 * wm (q + 1)) = (spec j).2.1) ∨
       (wm q ≠ 0 ∧ nBits + wm (q + 1) = (spec j).2.1 ∧ (spec j).2.1 < 2 ^ w)))
    (hwm : ∀ x, wm x < 2 ^ w) (hA4 : wm dvAux4 = oldD) (hWA : wm dvWorkA = outP)
    (hWG : wm dvWorkG = aTbl) (hS1 : wm dvS1Ptr = pRow) (hWE : wm dvWorkE = naoP)
    (hS2 : wm dvS2Ptr = nBits) (hLP : wm dvSubstLocPtr = locPtr)
    (hMP : wm (pRow + 7) = mapP)
    (hrem : 126 + oldD * (528 * w + 2900) ≤ rem) :
    let body := mSeqList
      [ hAssign dvTmp1 (eLoad (eAdd (eV dvWorkA) (eMul (eC 2) (eV dvI)))),
        hAssign dvTmp2 (eLoad (eAdd (eAdd (eV dvWorkA) (eMul (eC 2) (eV dvI))) (eC 1))),
        hAssign dvTmp3 (eLoad (eAdd (eV dvWorkG) (eAdd (eMul (eC 3) (eV dvTmp1)) (eC 2)))),
        hAssign dvTmp4 (eAdd (eLoad (eAdd (eV dvS1Ptr) (eC 7))) (eMul (eC 2) (eV dvI))),
        hAssign dvTmp5 (eLoad (eAdd (eV dvTmp4) (eC 1))),
        hIfZero (eLoad (eV dvTmp4))
          (hAssign dvTmp6 (eLoad (eAdd (eV dvWorkE) (eMul (eC 2) (eV dvTmp5)))))
          (hAssign dvTmp6 (eAdd (eV dvS2Ptr) (eV dvTmp5))),
        hStoreTriple (eAdd (eV dvSubstLocPtr) (eMul (eC 3) (eV dvI)))
          (eV dvTmp2) (eV dvTmp6) (eV dvTmp3) ]
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hForRange dvI dvIBnd (eC 0) (eV dvAux4) body) wm om rem =
        some (wm', om, rem') ∧
      SpRem rem (126 + oldD * (528 * w + 2900)) rem' ∧ (∀ x, wm' x < 2 ^ w) ∧
      (∀ j : Fin oldD,
        wm' (locPtr + 3 * j.val) = (spec j).1 ∧
        wm' (locPtr + 3 * j.val + 1) = (spec j).2.1 ∧
        wm' (locPtr + 3 * j.val + 2) = (spec j).2.2) ∧
      (∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6] →
        (x < locPtr ∨ locPtr + 3 * oldD ≤ x) → wm' x = wm x) := by
  intro body
  have hloc3 : 300 ≤ locPtr := le_trans hHP1_300 hLocLo
  have hhp1_w : hp1 < 2 ^ w := lt_of_le_of_lt (le_trans hLocLo (Nat.le_add_right _ _)) hLoc_w
  let clob : List ℕ := [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6]
  let P : ℕ → (ℕ → ℕ) → Prop := fun m wm' =>
    ∃ hm : m ≤ oldD,
      (∀ j : Fin m,
        let r := spec ⟨j.val, lt_of_lt_of_le j.isLt hm⟩
        wm' (locPtr + 3 * j.val) = r.1 ∧ wm' (locPtr + 3 * j.val + 1) = r.2.1 ∧
        wm' (locPtr + 3 * j.val + 2) = r.2.2) ∧
      (∀ x, 32 ≤ x → x ∉ clob → (x < locPtr ∨ locPtr + 3 * oldD ≤ x) → wm' x = wm x)
  obtain ⟨wm', rem', he, hr, hw', hP⟩ := sp_for0 (R := R) (A := A) (u := u) (Dc := Dc) hw
    dvI dvIBnd (by decide) (by decide) (by decide) (eV dvAux4) body
    0 126 (528 * w + 2726) (by decide) (by decide) (by decide) wm om rem oldD hwm (by omega)
    (fun w1 hf => sp_ev_v ((hf _ (by decide) (by decide)).trans hA4)) P
    (fun _ _ _ hf ⟨hm, ho, hk⟩ => ⟨hm, fun j => by
        obtain ⟨a0, a1, a2⟩ := ho j
        exact ⟨(hf _ (sp_32 (sp_ge_add hloc3))).symm.trans a0,
          (hf _ (sp_32 (sp_ge_add (sp_ge_add hloc3)))).symm.trans a1,
          (hf _ (sp_32 (sp_ge_add (sp_ge_add hloc3)))).symm.trans a2⟩,
      fun x hx hn hr => (hf x hx).symm.trans (hk x hx hn hr)⟩)
    (fun _ hf => ⟨Nat.zero_le _, fun j => Fin.elim0 j, fun x hx hn _ =>
      hf x hx (sp_ne_of_not_mem (by decide) hn) (sp_ne_of_not_mem (by decide) hn)⟩)
    (fun j wm' om' rem' hj hij hbj ⟨_, ho, hkp⟩ hwm' hrem' => by
      obtain ⟨hOP300, hOP_hp⟩ := hOutRg (Nat.zero_lt_of_lt hj)
      have hj_half : j < 2 ^ (w - 1) := lt_trans hj hD_half
      obtain ⟨ha_lt, hso, hlen, hbr⟩ := hRow ⟨j, hj⟩
      have hlo : ∀ x, 300 ≤ x → x < hp1 → wm' x = wm x := fun x hx hl =>
        hkp x (sp_32 hx) (sp_not_mem_300 (by decide) hx) (Or.inl (lt_of_lt_of_le hl hLocLo))
      have hs : ∀ s, 32 ≤ s → s < 300 → s ∉ clob → wm' s = wm s := fun s h1 h2 hn =>
        hkp s h1 hn (Or.inl (sp_lt_300 h2 hloc3))
      let r := spec ⟨j, hj⟩
      let q := mapP + 2 * j
      let dst := locPtr + 3 * j
      obtain ⟨w1, r1, e1, c1, hw1, v2, v3, v4, v5, vq0, f1⟩ :=
        sp_copies_pre5 (R := R) (A := A) (u := u) (Dc := Dc) (om := om') hw
          dvWorkA 7 (by decide) (by decide) outP aTbl pRow mapP j numA
          (wm (outP + 2 * j)) r.1 r.2.2 (wm q) (wm (q + 1)) rem'
          hOP300 (lt_trans (sp_idx_lt hj (by decide : 1 < 2) hOP_hp) hhp1_w)
          hAT300 (lt_of_le_of_lt hAT_hp hhp1_w)
          hPR300 (lt_trans (sp_add_lt_of_le hPR_hp (by decide)) hhp1_w)
          hMP300 (lt_trans (sp_idx_lt hj (by decide : 1 < 2) hMP_hp) hhp1_w)
          hj_half hA_half ha_lt hwm'
          ((hs _ (by decide) (by decide) (by decide)).trans hWA) hij
          ((hs _ (by decide) (by decide) (by decide)).trans hWG)
          ((hs _ (by decide) (by decide) (by decide)).trans hS1)
          (hlo _ (sp_ge_add hOP300) (sp_idx_lt0 hj (by decide) hOP_hp))
          ((hlo _ (sp_ge_add (sp_ge_add hOP300))
            (sp_idx_lt hj (by decide : 1 < 2) hOP_hp)).trans hso)
          ((hlo _ (sp_ge_add (sp_ge_add hAT300))
            (sp_idx_lt ha_lt (by decide : 2 < 3) hAT_hp)).trans hlen)
          ((hlo _ (sp_ge_add hPR300) (sp_add_lt_of_le hPR_hp (by decide))).trans hMP)
          (hlo _ (sp_ge_add hMP300) (sp_idx_lt0 hj (by decide) hMP_hp))
          (hlo _ (sp_ge_add (sp_ge_add hMP300)) (sp_idx_lt hj (by decide : 1 < 2) hMP_hp))
          (sp_need0 hrem' (by decide) (by decide))
      obtain ⟨w2, r2, e2, c2, hw2, v6, f2⟩ :=
        sp_ifZero_load_v (R := R) (A := A) (u := u) (Dc := Dc) (om := om') hw dvTmp4
          (hAssign dvTmp6 (eLoad (eAdd (eV dvWorkE) (eMul (eC 2) (eV dvTmp5)))))
          (hAssign dvTmp6 (eAdd (eV dvS2Ptr) (eV dvTmp5))) 66 234 r1
          (fun w' => w' dvTmp6 = r.2.1 ∧ ∀ x, 32 ≤ x → x ≠ dvTmp6 → w' x = w1 x)
          (by decide) hw1 v4 (sp_32 (sp_ge_add hMP300)) vq0
          (sp_need hrem' c1 (by decide) (by decide))
          (fun h0 wa ra hfa hwa hra => by
            rcases hbr with ⟨_, hq1_lt, hnao⟩ | ⟨hne, _⟩
            · have hna_lt : naoP + 2 * wm (q + 1) < hp1 :=
                sp_idx_lt0 hq1_lt (by decide) hNao_hp
              have hna_eq : wa (naoP + 2 * wm (q + 1)) = r.2.1 :=
                (hfa _ (sp_32 (sp_ge_add hNao300))).trans
                  ((f1 _ (sp_32 (sp_ge_add hNao300))
                    (sp_not_mem_300 (by decide) (sp_ge_add hNao300))).trans
                    ((hlo _ (sp_ge_add hNao300) hna_lt).trans hnao))
              obtain ⟨wb, rb, eb, cb, hwb, vb, fb⟩ := sp_assign (R := R) (A := A) (u := u)
                (Dc := Dc) (om := om') hw dvTmp6
                (eLoad (eAdd (eV dvWorkE) (eMul (eC 2) (eV dvTmp5)))) 66 234 ra
                (by decide) (by decide) (by decide) hwa
                (sp_ev_load (sp_ev_add_cmul hw (by decide)
                  ((hfa _ (by decide)).trans ((f1 _ (by decide) (by decide)).trans
                    ((hs _ (by decide) (by decide) (by decide)).trans hWE)))
                  ((hfa _ (by decide)).trans v5) (lt_trans hq1_lt hA'_half)
                  (lt_trans hna_lt hhp1_w)) (sp_32 (sp_ge_add hNao300)) hna_eq) hra
              exact ⟨wb, rb, eb, cb, hwb, vb, fun x hx hnx => (fb x hx hnx).trans (hfa x hx)⟩
            · exact absurd h0 hne)
          (fun hn wa ra hfa hwa hra => by
            rcases hbr with ⟨h0, _⟩ | ⟨_, hadd, hr_w⟩
            · exact absurd h0 hn
            · obtain ⟨wb, rb, eb, cb, hwb, vb, fb⟩ := sp_assign (R := R) (A := A) (u := u)
                (Dc := Dc) (om := om') hw dvTmp6 (eAdd (eV dvS2Ptr) (eV dvTmp5)) 0 114 ra
                (by decide) (by decide) (by decide) hwa
                (sp_ev_eq r.2.1 (sp_ev_add
                  (sp_ev_v ((hfa _ (by decide)).trans ((f1 _ (by decide) (by decide)).trans
                    ((hs _ (by decide) (by decide) (by decide)).trans hS2))))
                  (sp_ev_v ((hfa _ (by decide)).trans v5)) (by rw [hadd]; exact hr_w)) hadd)
                (sp_need0 hra (by decide) (by decide))
              exact ⟨wb, rb, eb, sp_rem_lin_le cb (by decide) (by decide), hwb, vb,
                fun x hx hnx => (fb x hx hnx).trans (hfa x hx)⟩)
      have c12 := sp_rem_lin c1 c2
      have hdst3 : 300 ≤ dst := sp_ge_add hloc3
      have hdst_w : dst + 2 < 2 ^ w := sp_idx_lt hj (by decide : 2 < 3) hLoc_w.le
      obtain ⟨w3, r3, e3, c3, _, t0, t1, t2, f3⟩ := sp_triple (R := R) (A := A) (u := u)
        (Dc := Dc) (om := om') hw (eAdd (eV dvSubstLocPtr) (eMul (eC 3) (eV dvI)))
        (eV dvTmp2) (eV dvTmp6) (eV dvTmp3) 198 822 r2 dst
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        hw2 (sp_32 hdst3) hdst_w
        (fun w'' hf => by
          have hfs : ∀ s, 32 ≤ s → s < 300 → w'' s = w2 s := fun s h1 h2 =>
            hf s h1 (Or.inl (sp_lt_300 h2 hdst3))
          exact ⟨sp_ev_add_cmul hw (by decide)
              ((hfs _ (by decide) (by decide)).trans ((f2 _ (by decide) (by decide)).trans
                ((f1 _ (by decide) (by decide)).trans
                  ((hs _ (by decide) (by decide) (by decide)).trans hLP))))
              ((hfs _ (by decide) (by decide)).trans ((f2 _ (by decide) (by decide)).trans
                ((f1 _ (by decide) (by decide)).trans hij)))
              hj_half (lt_of_le_of_lt (Nat.le_add_right _ _) hdst_w),
            sp_ev_v ((hfs _ (by decide) (by decide)).trans
              ((f2 _ (by decide) (by decide)).trans v2)),
            sp_ev_v ((hfs _ (by decide) (by decide)).trans v6),
            sp_ev_v ((hfs _ (by decide) (by decide)).trans
              ((f2 _ (by decide) (by decide)).trans v3))⟩)
        (sp_need hrem' c12 (by decide) (by decide))
      have hk3 : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6] →
          (x < dst ∨ dst + 3 ≤ x) → w3 x = wm' x := fun x hx hn hr =>
        (f3 x hx hr).trans ((f2 x hx (sp_ne_of_not_mem (by decide) hn)).trans
          (f1 x hx (sp_not_mem_sub (by decide) hn)))
      have e123 : evalMemStmt w R A u Dc body wm' om' rem' = some (w3, om', r3) :=
        sp_mSeq_append hw _ [_, _] (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
          hwm' e1 (sp_seq hw hw1 e2 e3)
      refine ⟨w3, r3, e123,
        sp_rem_out (sp_rem_lin_le (sp_rem_lin c12 c3) (by decide) (by decide)),
        (hk3 dvI (by decide) (by decide) (Or.inl (sp_lt_300 (by decide) hdst3))).trans hij,
        (hk3 dvIBnd (by decide) (by decide) (Or.inl (sp_lt_300 (by decide) hdst3))).trans hbj,
        ⟨hj, fun k => ?_, fun x hx hn hrg => ?_⟩⟩
      · rw [Function.update_of_ne (sp_300_ne (sp_ge_add hloc3) (by decide)),
          Function.update_of_ne (sp_300_ne (sp_ge_add (sp_ge_add hloc3)) (by decide)),
          Function.update_of_ne (sp_300_ne (sp_ge_add (sp_ge_add hloc3)) (by decide))]
        by_cases hkj : k.val = j
        · simp only [hkj]; exact ⟨t0, t1, t2⟩
        · have hklt : k.val < j := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) hkj
          obtain ⟨a0, a1, a2⟩ := ho ⟨k.val, hklt⟩
          have hkm : ∀ x, 300 ≤ x → x < dst → w3 x = wm' x := fun x hx hl =>
            hk3 x (sp_32 hx) (sp_not_mem_300 (by decide) hx) (Or.inl hl)
          exact ⟨(hkm _ (sp_ge_add hloc3) (sp_idx_lt0 hklt (by decide) le_rfl)).trans a0,
            (hkm _ (sp_ge_add (sp_ge_add hloc3))
              (sp_idx_lt hklt (by decide : 1 < 3) le_rfl)).trans a1,
            (hkm _ (sp_ge_add (sp_ge_add hloc3))
              (sp_idx_lt hklt (by decide : 2 < 3) le_rfl)).trans a2⟩
      · rw [Function.update_of_ne (sp_ne_of_not_mem (by decide) hn)]
        exact (hk3 x hx (sp_not_mem_sub (by decide) hn)
          (sp_rg_sub (Nat.le_add_right _ _) (sp_idx_lt hj (by decide : 2 < 3) le_rfl) hrg)).trans
          (hkp x hx hn hrg))
    (by simpa [Nat.add_assoc] using hrem)
  exact ⟨wm', rem', he, by simpa [Nat.add_assoc] using hr, hw', hP.2.1, hP.2.2⟩

private lemma sp_copies_inLoop {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (inP aTbl pRow mapP naoP locPtr oldD inD numA numA' nBits hp1 rem : ℕ)
    (spec : Fin inD → ℕ × ℕ × ℕ)
    (hHP1_300 : 300 ≤ hp1) (hLocLo : hp1 ≤ locPtr)
    (hLoc_w : locPtr + 3 * (oldD + inD) < 2 ^ w)
    (hAT300 : 300 ≤ aTbl) (hAT_hp : aTbl + 3 * numA ≤ hp1)
    (hPR300 : 300 ≤ pRow) (hPR_hp : pRow + 9 ≤ hp1)
    (hMP300 : 300 ≤ mapP) (hMP_hp : mapP + 2 * inD ≤ hp1)
    (hNao300 : 300 ≤ naoP) (hNao_hp : naoP + 2 * numA' ≤ hp1)
    (hInRg : 0 < inD → 300 ≤ inP ∧ inP + 2 * inD ≤ hp1)
    (hcp_half : oldD + inD < 2 ^ (w - 1)) (hA_half : numA < 2 ^ (w - 1))
    (hA'_half : numA' < 2 ^ (w - 1))
    (hRow : ∀ j : Fin inD,
      let aIdx := wm (inP + 2 * j.val)
      let q := mapP + 2 * j.val
      aIdx < numA ∧ wm (inP + 2 * j.val + 1) = (spec j).1 ∧
      wm (aTbl + 3 * aIdx + 2) = (spec j).2.2 ∧
      ((wm q = 0 ∧ wm (q + 1) < numA' ∧ wm (naoP + 2 * wm (q + 1) + 1) = (spec j).2.1) ∨
       (wm q ≠ 0 ∧ nBits + wm (q + 1) = (spec j).2.1 ∧ (spec j).2.1 < 2 ^ w)))
    (hwm : ∀ x, wm x < 2 ^ w) (hA4 : wm dvAux4 = oldD) (hRK : wm dvRoundK = inD)
    (hWB : wm dvWorkB = inP) (hWG : wm dvWorkG = aTbl) (hS1 : wm dvS1Ptr = pRow)
    (hWE : wm dvWorkE = naoP) (hS2 : wm dvS2Ptr = nBits) (hLP : wm dvSubstLocPtr = locPtr)
    (hMP : wm (pRow + 8) = mapP)
    (hrem : 126 + inD * (528 * w + 2900) ≤ rem) :
    let body := mSeqList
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
          (eV dvTmp2) (eV dvTmp6) (eV dvTmp3) ]
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hForRange dvI dvIBnd (eC 0) (eV dvRoundK) body) wm om rem =
        some (wm', om, rem') ∧
      SpRem rem (126 + inD * (528 * w + 2900)) rem' ∧ (∀ x, wm' x < 2 ^ w) ∧
      (∀ j : Fin inD,
        wm' (locPtr + 3 * oldD + 3 * j.val) = (spec j).1 ∧
        wm' (locPtr + 3 * oldD + 3 * j.val + 1) = (spec j).2.1 ∧
        wm' (locPtr + 3 * oldD + 3 * j.val + 2) = (spec j).2.2) ∧
      (∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6] →
        (x < locPtr + 3 * oldD ∨ locPtr + 3 * (oldD + inD) ≤ x) → wm' x = wm x) := by
  intro body
  let inBase := locPtr + 3 * oldD
  have hin3 : 300 ≤ inBase := sp_ge_add (le_trans hHP1_300 hLocLo)
  have hin_end : inBase + 3 * inD = locPtr + 3 * (oldD + inD) := by
    dsimp only [inBase]; rw [Nat.mul_add, Nat.add_assoc]
  have hhp1_w : hp1 < 2 ^ w := lt_of_le_of_lt (le_trans hLocLo (Nat.le_add_right _ _)) hLoc_w
  let clob : List ℕ := [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6]
  let P : ℕ → (ℕ → ℕ) → Prop := fun m wm' =>
    ∃ hm : m ≤ inD,
      (∀ j : Fin m,
        let r := spec ⟨j.val, lt_of_lt_of_le j.isLt hm⟩
        wm' (inBase + 3 * j.val) = r.1 ∧ wm' (inBase + 3 * j.val + 1) = r.2.1 ∧
        wm' (inBase + 3 * j.val + 2) = r.2.2) ∧
      (∀ x, 32 ≤ x → x ∉ clob → (x < inBase ∨ inBase + 3 * inD ≤ x) → wm' x = wm x)
  obtain ⟨wm', rem', he, hr, hw', hP⟩ := sp_for0 (R := R) (A := A) (u := u) (Dc := Dc) hw
    dvI dvIBnd (by decide) (by decide) (by decide) (eV dvRoundK) body
    0 126 (528 * w + 2726) (by decide) (by decide) (by decide) wm om rem inD hwm (by omega)
    (fun w1 hf => sp_ev_v ((hf _ (by decide) (by decide)).trans hRK)) P
    (fun _ _ _ hf ⟨hm, ho, hk⟩ => ⟨hm, fun j => by
        obtain ⟨a0, a1, a2⟩ := ho j
        exact ⟨(hf _ (sp_32 (sp_ge_add hin3))).symm.trans a0,
          (hf _ (sp_32 (sp_ge_add (sp_ge_add hin3)))).symm.trans a1,
          (hf _ (sp_32 (sp_ge_add (sp_ge_add hin3)))).symm.trans a2⟩,
      fun x hx hn hr => (hf x hx).symm.trans (hk x hx hn hr)⟩)
    (fun _ hf => ⟨Nat.zero_le _, fun j => Fin.elim0 j, fun x hx hn _ =>
      hf x hx (sp_ne_of_not_mem (by decide) hn) (sp_ne_of_not_mem (by decide) hn)⟩)
    (fun j wm' om' rem' hj hij hbj ⟨_, ho, hkp⟩ hwm' hrem' => by
      obtain ⟨hIP300, hIP_hp⟩ := hInRg (Nat.zero_lt_of_lt hj)
      have hoj_lt : oldD + j < oldD + inD := Nat.add_lt_add_left hj oldD
      have hoj_half : oldD + j < 2 ^ (w - 1) := lt_trans hoj_lt hcp_half
      have hj_half : j < 2 ^ (w - 1) := lt_of_le_of_lt (Nat.le_add_left _ _) hoj_half
      obtain ⟨ha_lt, hso, hlen, hbr⟩ := hRow ⟨j, hj⟩
      have hlo : ∀ x, 300 ≤ x → x < hp1 → wm' x = wm x := fun x hx hl =>
        hkp x (sp_32 hx) (sp_not_mem_300 (by decide) hx)
          (Or.inl (lt_of_lt_of_le hl (sp_ge_add hLocLo)))
      have hs : ∀ s, 32 ≤ s → s < 300 → s ∉ clob → wm' s = wm s := fun s h1 h2 hn =>
        hkp s h1 hn (Or.inl (sp_lt_300 h2 hin3))
      let r := spec ⟨j, hj⟩
      let q := mapP + 2 * j
      let dst := inBase + 3 * j
      have hdst_eq : locPtr + 3 * (oldD + j) = dst := by
        dsimp only [dst, inBase]; rw [Nat.mul_add, Nat.add_assoc]
      obtain ⟨w1, r1, e1, c1, hw1, v2, v3, v4, v5, vq0, f1⟩ :=
        sp_copies_pre5 (R := R) (A := A) (u := u) (Dc := Dc) (om := om') hw
          dvWorkB 8 (by decide) (by decide) inP aTbl pRow mapP j numA
          (wm (inP + 2 * j)) r.1 r.2.2 (wm q) (wm (q + 1)) rem'
          hIP300 (lt_trans (sp_idx_lt hj (by decide : 1 < 2) hIP_hp) hhp1_w)
          hAT300 (lt_of_le_of_lt hAT_hp hhp1_w)
          hPR300 (lt_trans (sp_add_lt_of_le hPR_hp (by decide)) hhp1_w)
          hMP300 (lt_trans (sp_idx_lt hj (by decide : 1 < 2) hMP_hp) hhp1_w)
          hj_half hA_half ha_lt hwm'
          ((hs _ (by decide) (by decide) (by decide)).trans hWB) hij
          ((hs _ (by decide) (by decide) (by decide)).trans hWG)
          ((hs _ (by decide) (by decide) (by decide)).trans hS1)
          (hlo _ (sp_ge_add hIP300) (sp_idx_lt0 hj (by decide) hIP_hp))
          ((hlo _ (sp_ge_add (sp_ge_add hIP300))
            (sp_idx_lt hj (by decide : 1 < 2) hIP_hp)).trans hso)
          ((hlo _ (sp_ge_add (sp_ge_add hAT300))
            (sp_idx_lt ha_lt (by decide : 2 < 3) hAT_hp)).trans hlen)
          ((hlo _ (sp_ge_add hPR300) (sp_add_lt_of_le hPR_hp (by decide))).trans hMP)
          (hlo _ (sp_ge_add hMP300) (sp_idx_lt0 hj (by decide) hMP_hp))
          (hlo _ (sp_ge_add (sp_ge_add hMP300)) (sp_idx_lt hj (by decide : 1 < 2) hMP_hp))
          (sp_need0 hrem' (by decide) (by decide))
      obtain ⟨w2, r2, e2, c2, hw2, v6, f2⟩ :=
        sp_ifZero_load_v (R := R) (A := A) (u := u) (Dc := Dc) (om := om') hw dvTmp4
          (hAssign dvTmp6 (eLoad (eAdd (eV dvWorkE)
            (eAdd (eMul (eC 2) (eV dvTmp5)) (eC 1)))))
          (hAssign dvTmp6 (eAdd (eV dvS2Ptr) (eV dvTmp5))) 66 294 r1
          (fun w' => w' dvTmp6 = r.2.1 ∧ ∀ x, 32 ≤ x → x ≠ dvTmp6 → w' x = w1 x)
          (by decide) hw1 v4 (sp_32 (sp_ge_add hMP300)) vq0
          (sp_need hrem' c1 (by decide) (by decide))
          (fun h0 wa ra hfa hwa hra => by
            rcases hbr with ⟨_, hq1_lt, hnao⟩ | ⟨hne, _⟩
            · have hna_lt : naoP + 2 * wm (q + 1) + 1 < hp1 :=
                sp_idx_lt hq1_lt (by decide : 1 < 2) hNao_hp
              have hna_w : naoP + 2 * wm (q + 1) + 1 < 2 ^ w := lt_trans hna_lt hhp1_w
              have hna3 : 300 ≤ naoP + 2 * wm (q + 1) + 1 := sp_ge_add (sp_ge_add hNao300)
              have hna_eq : wa (naoP + 2 * wm (q + 1) + 1) = r.2.1 :=
                (hfa _ (sp_32 hna3)).trans
                  ((f1 _ (sp_32 hna3) (sp_not_mem_300 (by decide) hna3)).trans
                    ((hlo _ hna3 hna_lt).trans hnao))
              have h2q1_w : 2 * wm (q + 1) + 1 < 2 ^ w :=
                lt_of_le_of_lt (Nat.le_add_left _ naoP) (by rw [← Nat.add_assoc]; exact hna_w)
              obtain ⟨wb, rb, eb, cb, hwb, vb, fb⟩ := sp_assign (R := R) (A := A) (u := u)
                (Dc := Dc) (om := om') hw dvTmp6
                (eLoad (eAdd (eV dvWorkE) (eAdd (eMul (eC 2) (eV dvTmp5)) (eC 1)))) 66 294 ra
                (by decide) (by decide) (by decide) hwa
                (sp_ev_load (sp_ev_eq (naoP + 2 * wm (q + 1) + 1)
                  (sp_ev_add
                    (sp_ev_v ((hfa _ (by decide)).trans ((f1 _ (by decide) (by decide)).trans
                      ((hs _ (by decide) (by decide) (by decide)).trans hWE))))
                    (sp_ev_add (sp_ev_cmul hw (by decide) ((hfa _ (by decide)).trans v5)
                        (lt_trans hq1_lt hA'_half) (Nat.lt_of_succ_lt h2q1_w))
                      (sp_ev_c9 hw (by decide)) h2q1_w)
                    (by rw [← Nat.add_assoc]; exact hna_w)) (Nat.add_assoc _ _ _).symm)
                  (sp_32 hna3) hna_eq) hra
              exact ⟨wb, rb, eb, cb, hwb, vb, fun x hx hnx => (fb x hx hnx).trans (hfa x hx)⟩
            · exact absurd h0 hne)
          (fun hn wa ra hfa hwa hra => by
            rcases hbr with ⟨h0, _⟩ | ⟨_, hadd, hr_w⟩
            · exact absurd h0 hn
            · obtain ⟨wb, rb, eb, cb, hwb, vb, fb⟩ := sp_assign (R := R) (A := A) (u := u)
                (Dc := Dc) (om := om') hw dvTmp6 (eAdd (eV dvS2Ptr) (eV dvTmp5)) 0 114 ra
                (by decide) (by decide) (by decide) hwa
                (sp_ev_eq r.2.1 (sp_ev_add
                  (sp_ev_v ((hfa _ (by decide)).trans ((f1 _ (by decide) (by decide)).trans
                    ((hs _ (by decide) (by decide) (by decide)).trans hS2))))
                  (sp_ev_v ((hfa _ (by decide)).trans v5)) (by rw [hadd]; exact hr_w)) hadd)
                (sp_need0 hra (by decide) (by decide))
              exact ⟨wb, rb, eb, sp_rem_lin_le cb (by decide) (by decide), hwb, vb,
                fun x hx hnx => (fb x hx hnx).trans (hfa x hx)⟩)
      have c12 := sp_rem_lin c1 c2
      have hdst3 : 300 ≤ dst := sp_ge_add hin3
      have hdst_w : dst + 2 < 2 ^ w :=
        sp_idx_lt hj (by decide : 2 < 3) (hin_end ▸ hLoc_w.le)
      have hdst0_w : locPtr + 3 * (oldD + j) < 2 ^ w := by
        rw [hdst_eq]; exact lt_of_le_of_lt (Nat.le_add_right _ _) hdst_w
      have h3oj_w : 3 * (oldD + j) < 2 ^ w := lt_of_le_of_lt (Nat.le_add_left _ _) hdst0_w
      have hoj_w : oldD + j < 2 ^ w :=
        lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)) h3oj_w
      obtain ⟨w3, r3, e3, c3, _, t0, t1, t2, f3⟩ := sp_triple (R := R) (A := A) (u := u)
        (Dc := Dc) (om := om') hw
        (eAdd (eV dvSubstLocPtr) (eMul (eC 3) (eAdd (eV dvAux4) (eV dvI))))
        (eV dvTmp2) (eV dvTmp6) (eV dvTmp3) 198 1020 r2 dst
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        hw2 (sp_32 hdst3) hdst_w
        (fun w'' hf => by
          have hfs : ∀ s, 32 ≤ s → s < 300 → w'' s = w2 s := fun s h1 h2 =>
            hf s h1 (Or.inl (sp_lt_300 h2 hdst3))
          exact ⟨sp_ev_eq dst (sp_ev_add
              (sp_ev_v ((hfs _ (by decide) (by decide)).trans ((f2 _ (by decide) (by decide)).trans
                ((f1 _ (by decide) (by decide)).trans
                  ((hs _ (by decide) (by decide) (by decide)).trans hLP)))))
              (sp_ev_mul (sp_ev_c9 hw (by decide))
                (sp_ev_add
                  (sp_ev_v ((hfs _ (by decide) (by decide)).trans
                    ((f2 _ (by decide) (by decide)).trans ((f1 _ (by decide) (by decide)).trans
                      ((hs _ (by decide) (by decide) (by decide)).trans hA4)))))
                  (sp_ev_v ((hfs _ (by decide) (by decide)).trans
                    ((f2 _ (by decide) (by decide)).trans
                      ((f1 _ (by decide) (by decide)).trans hij)))) hoj_w)
                h3oj_w hoj_half) hdst0_w) hdst_eq,
            sp_ev_v ((hfs _ (by decide) (by decide)).trans
              ((f2 _ (by decide) (by decide)).trans v2)),
            sp_ev_v ((hfs _ (by decide) (by decide)).trans v6),
            sp_ev_v ((hfs _ (by decide) (by decide)).trans
              ((f2 _ (by decide) (by decide)).trans v3))⟩)
        (sp_need hrem' c12 (by decide) (by decide))
      have hk3 : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6] →
          (x < dst ∨ dst + 3 ≤ x) → w3 x = wm' x := fun x hx hn hr =>
        (f3 x hx hr).trans ((f2 x hx (sp_ne_of_not_mem (by decide) hn)).trans
          (f1 x hx (sp_not_mem_sub (by decide) hn)))
      have e123 : evalMemStmt w R A u Dc body wm' om' rem' = some (w3, om', r3) :=
        sp_mSeq_append hw _ [_, _] (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
          hwm' e1 (sp_seq hw hw1 e2 e3)
      refine ⟨w3, r3, e123,
        sp_rem_out (sp_rem_lin_le (sp_rem_lin c12 c3) (by decide) (by decide)),
        (hk3 dvI (by decide) (by decide) (Or.inl (sp_lt_300 (by decide) hdst3))).trans hij,
        (hk3 dvIBnd (by decide) (by decide) (Or.inl (sp_lt_300 (by decide) hdst3))).trans hbj,
        ⟨hj, fun k => ?_, fun x hx hn hrg => ?_⟩⟩
      · rw [Function.update_of_ne (sp_300_ne (sp_ge_add hin3) (by decide)),
          Function.update_of_ne (sp_300_ne (sp_ge_add (sp_ge_add hin3)) (by decide)),
          Function.update_of_ne (sp_300_ne (sp_ge_add (sp_ge_add hin3)) (by decide))]
        by_cases hkj : k.val = j
        · simp only [hkj]; exact ⟨t0, t1, t2⟩
        · have hklt : k.val < j := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) hkj
          obtain ⟨a0, a1, a2⟩ := ho ⟨k.val, hklt⟩
          have hkm : ∀ x, 300 ≤ x → x < dst → w3 x = wm' x := fun x hx hl =>
            hk3 x (sp_32 hx) (sp_not_mem_300 (by decide) hx) (Or.inl hl)
          exact ⟨(hkm _ (sp_ge_add hin3) (sp_idx_lt0 hklt (by decide) le_rfl)).trans a0,
            (hkm _ (sp_ge_add (sp_ge_add hin3))
              (sp_idx_lt hklt (by decide : 1 < 3) le_rfl)).trans a1,
            (hkm _ (sp_ge_add (sp_ge_add hin3))
              (sp_idx_lt hklt (by decide : 2 < 3) le_rfl)).trans a2⟩
      · rw [Function.update_of_ne (sp_ne_of_not_mem (by decide) hn)]
        exact (hk3 x hx (sp_not_mem_sub (by decide) hn)
          (sp_rg_sub (Nat.le_add_right _ _) (sp_idx_lt hj (by decide : 2 < 3) le_rfl) hrg)).trans
          (hkp x hx hn hrg))
    (by simpa [Nat.add_assoc] using hrem)
  exact ⟨wm', rem', he, by simpa [Nat.add_assoc] using hr, hw', hP.2.1,
    fun x hx hn hrg => hP.2.2 x hx hn (hin_end.symm ▸ hrg)⟩

private lemma sp_half_of_3 {w a b : ℕ} (hw : 9 ≤ w) (h : a + 3 * b < 2 ^ w) :
    b < 2 ^ (w - 1) ∧ b < 2 ^ w := by
  have := sp_pow_half hw; omega

private lemma sp_copies_cost_le (w oldD inD : ℕ) :
    (66 * w + 948) + ((66 * w + 852) +
      ((126 + oldD * (528 * w + 2900)) + (126 + inD * (528 * w + 2900)))) ≤
      2200 + 132 * w + (oldD + inD) * (528 * w + 2900) := by
  rw [Nat.add_mul]; omega

private lemma sp_copies_run {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (oldVTbl oldATbl pRow outMap inMap naoP dRow hp1 hpStart
      wIdx oldD inD numA numA' nBits hid rem : ℕ)
    (outSpec : Fin oldD → ℕ × ℕ × ℕ) (inSpec : Fin inD → ℕ × ℕ × ℕ)
    (hHP1_300 : 300 ≤ hp1) (hDRLo : hp1 ≤ dRow) (hDR_hp : dRow + 7 ≤ hpStart)
    (hHp_w : hpStart + 3 + 3 * (oldD + inD) < 2 ^ w)
    (hVT300 : 300 ≤ oldVTbl) (hVT_hp : oldVTbl + 5 * wIdx + 5 ≤ hp1)
    (hAT300 : 300 ≤ oldATbl) (hAT_hp : oldATbl + 3 * numA ≤ hp1)
    (hPR300 : 300 ≤ pRow) (hPR_hp : pRow + 9 ≤ hp1)
    (hOM300 : 300 ≤ outMap) (hOM_hp : outMap + 2 * oldD ≤ hp1)
    (hIM300 : 300 ≤ inMap) (hIM_hp : inMap + 2 * inD ≤ hp1)
    (hNao300 : 300 ≤ naoP) (hNao_hp : naoP + 2 * numA' ≤ hp1)
    (hwIdx_half : wIdx < 2 ^ (w - 1)) (hA_half : numA < 2 ^ (w - 1))
    (hA'_half : numA' < 2 ^ (w - 1))
    (hr0 : wm (oldVTbl + 5 * wIdx) = oldD) (hr1 : wm (oldVTbl + 5 * wIdx + 1) = inD)
    (hOM : wm (pRow + 7) = outMap) (hIM : wm (pRow + 8) = inMap)
    (hOutRg : 0 < oldD →
      300 ≤ wm (oldVTbl + 5 * wIdx + 3) ∧ wm (oldVTbl + 5 * wIdx + 3) + 2 * oldD ≤ hp1)
    (hInRg : 0 < inD →
      300 ≤ wm (oldVTbl + 5 * wIdx + 4) ∧ wm (oldVTbl + 5 * wIdx + 4) + 2 * inD ≤ hp1)
    (hOutRow : ∀ j : Fin oldD,
      let outP := wm (oldVTbl + 5 * wIdx + 3)
      let aIdx := wm (outP + 2 * j.val)
      let q := outMap + 2 * j.val
      aIdx < numA ∧ wm (outP + 2 * j.val + 1) = (outSpec j).1 ∧
      wm (oldATbl + 3 * aIdx + 2) = (outSpec j).2.2 ∧
      ((wm q = 0 ∧ wm (q + 1) < numA' ∧ wm (naoP + 2 * wm (q + 1)) = (outSpec j).2.1) ∨
       (wm q ≠ 0 ∧ nBits + wm (q + 1) = (outSpec j).2.1 ∧ (outSpec j).2.1 < 2 ^ w)))
    (hInRow : ∀ j : Fin inD,
      let inP := wm (oldVTbl + 5 * wIdx + 4)
      let aIdx := wm (inP + 2 * j.val)
      let q := inMap + 2 * j.val
      aIdx < numA ∧ wm (inP + 2 * j.val + 1) = (inSpec j).1 ∧
      wm (oldATbl + 3 * aIdx + 2) = (inSpec j).2.2 ∧
      ((wm q = 0 ∧ wm (q + 1) < numA' ∧ wm (naoP + 2 * wm (q + 1) + 1) = (inSpec j).2.1) ∨
       (wm q ≠ 0 ∧ nBits + wm (q + 1) = (inSpec j).2.1 ∧ (inSpec j).2.1 < 2 ^ w)))
    (hwm : ∀ x, wm x < 2 ^ w) (hV : wm dvV = wIdx) (hS0 : wm dvS0Ptr = dRow)
    (hS1 : wm dvS1Ptr = pRow) (hWF : wm dvWorkF = oldVTbl) (hWG : wm dvWorkG = oldATbl)
    (hWE : wm dvWorkE = naoP) (hS2 : wm dvS2Ptr = nBits) (hHid : wm dvHidSum = hid)
    (hHp : wm dvHeap = hpStart)
    (hrem : 2200 + 132 * w + (oldD + inD) * (528 * w + 2900) ≤ rem) :
    let cpLen := oldD + inD
    let stmt := mSeqList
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
    ∃ wm' rem',
      evalMemStmt w R A u Dc stmt wm om rem = some (wm', om, rem') ∧
      rem - (2200 + 132 * w + cpLen * (528 * w + 2900)) ≤ rem' ∧
      wm' dvHeap = hpStart + 3 + 3 * cpLen ∧
      wm' (dRow + 2) = hid ∧ wm' (dRow + 6) = hpStart ∧
      wm' hpStart = wIdx ∧ wm' (hpStart + 1) = hpStart + 3 ∧ wm' (hpStart + 2) = cpLen ∧
      (∀ j : Fin oldD,
        wm' (hpStart + 3 + 3 * j.val) = (outSpec j).1 ∧
        wm' (hpStart + 3 + 3 * j.val + 1) = (outSpec j).2.1 ∧
        wm' (hpStart + 3 + 3 * j.val + 2) = (outSpec j).2.2) ∧
      (∀ j : Fin inD,
        wm' (hpStart + 3 + 3 * oldD + 3 * j.val) = (inSpec j).1 ∧
        wm' (hpStart + 3 + 3 * oldD + 3 * j.val + 1) = (inSpec j).2.1 ∧
        wm' (hpStart + 3 + 3 * oldD + 3 * j.val + 2) = (inSpec j).2.2) ∧
      (∀ x, 32 ≤ x → x ∉ buildSubstDescCopiesClobs → x ≠ dRow + 2 → x ≠ dRow + 6 →
        (x < hpStart ∨ hpStart + 3 + 3 * cpLen ≤ x) → wm' x = wm x) := by
  intro cpLen stmt
  let outP := wm (oldVTbl + 5 * wIdx + 3)
  let inP := wm (oldVTbl + 5 * wIdx + 4)
  let loc := hpStart + 3
  have hdr3 : 300 ≤ dRow := le_trans hHP1_300 hDRLo
  have hhp3 : 300 ≤ hpStart := le_trans (sp_ge_add hdr3) hDR_hp
  have hloc3 : 300 ≤ loc := sp_ge_add hhp3
  have hhp1_hp : hp1 ≤ hpStart := le_trans hDRLo (le_trans (Nat.le_add_right _ _) hDR_hp)
  have hhp1_loc : hp1 ≤ loc := sp_ge_add hhp1_hp
  obtain ⟨hcp_half, hcp_w⟩ := sp_half_of_3 hw hHp_w
  have hD_half : oldD < 2 ^ (w - 1) := lt_of_le_of_lt (Nat.le_add_right _ _) hcp_half
  have hd2_lt : dRow + 2 < hpStart := sp_add_lt_of_le hDR_hp (by decide)
  have hd6_lt : dRow + 6 < hpStart := sp_add_lt_of_le hDR_hp (by decide)
  have hcost := sp_copies_cost_le w oldD inD
  have hb0 := le_trans hcost hrem
  obtain ⟨w1, r1, e1, c1, hw1, h1_d2, h1_a4, h1_rk, h1_wa, h1_wb, h1_cl, f1⟩ :=
    sp_copies_pro1 (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw
      dRow hid oldVTbl wIdx oldD inD outP inP rem hdr3
      (lt_trans hd2_lt (lt_of_le_of_lt (sp_ge_add (Nat.le_add_right _ _)) hHp_w))
      hVT300 (le_trans hVT_hp hDRLo) hwIdx_half hcp_w hwm hS0 hHid hWF hV
      hr0 hr1 rfl rfl (le_trans (Nat.le_add_right _ _) hb0)
  have hb1 := sp_rem_step hb0 c1
  have s1 : ∀ s, 32 ≤ s → s < 300 →
      s ∉ [dvAux3, dvAux4, dvRoundK, dvWorkA, dvWorkB, dvSubstCopLen] → w1 s = wm s :=
    fun s h1 h2 hn => f1 s h1 hn (sp_ne_300 h2 (sp_ge_add hdr3))
  obtain ⟨w2, r2, e2, c2, hw2, h2_lp, h2_hp, h2_d6, h2_t0, h2_t1, h2_t2, f2⟩ :=
    sp_copies_pro2 (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw
      dRow hpStart wIdx cpLen r1 hdr3 hDR_hp hcp_half hHp_w hw1
      ((s1 _ (by decide) (by decide) (by decide)).trans hS0)
      ((s1 _ (by decide) (by decide) (by decide)).trans hV) h1_cl
      ((s1 _ (by decide) (by decide) (by decide)).trans hHp)
      (le_trans (Nat.le_add_right _ _) hb1)
  have hb2 := sp_rem_step hb1 c2
  have s2 : ∀ s, 32 ≤ s → s < 300 → s ∉ [dvWorkC, dvSubstLocPtr, dvHeap] → w2 s = w1 s :=
    fun s h1 h2 hn => f2 s h1 hn (sp_ne_300 h2 (sp_ge_add hdr3)) (Or.inl (sp_lt_300 h2 hhp3))
  have h2_lo : ∀ x, 300 ≤ x → x < hp1 → w2 x = wm x := fun x hx hl =>
    (f2 x (sp_32 hx) (sp_not_mem_300 (by decide) hx)
      (Nat.ne_of_lt (lt_of_lt_of_le hl (sp_ge_add hDRLo)))
      (Or.inl (lt_of_lt_of_le hl hhp1_hp))).trans
      (f1 x (sp_32 hx) (sp_not_mem_300 (by decide) hx)
        (Nat.ne_of_lt (lt_of_lt_of_le hl (sp_ge_add hDRLo))))
  have hloc_out_le : loc + 3 * oldD ≤ loc + 3 * (oldD + inD) :=
    Nat.add_le_add_left (Nat.mul_le_mul_left 3 (Nat.le_add_right _ _)) _
  obtain ⟨w3, r3, e3, c3, hw3, h3_out, f3⟩ :=
    sp_copies_outLoop (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw
      outP oldATbl pRow outMap naoP loc oldD numA numA' nBits hp1 r2 outSpec
      hHP1_300 hhp1_loc (lt_of_le_of_lt hloc_out_le hHp_w)
      hAT300 hAT_hp hPR300 (sp_add_le_of_le hPR_hp (by decide)) hOM300 hOM_hp hNao300 hNao_hp
      hOutRg hD_half hA_half hA'_half
      (fun j => by
        obtain ⟨hOP3, hOP_hp⟩ := hOutRg (Nat.zero_lt_of_lt j.isLt)
        obtain ⟨ha, hso, hlen, hbr⟩ := hOutRow j
        have ho0 := h2_lo (outP + 2 * j.val) (sp_ge_add hOP3)
          (sp_idx_lt0 j.isLt (by decide) hOP_hp)
        have ho1 := h2_lo (outP + 2 * j.val + 1) (sp_ge_add (sp_ge_add hOP3))
          (sp_idx_lt j.isLt (by decide : 1 < 2) hOP_hp)
        have hat := h2_lo (oldATbl + 3 * wm (outP + 2 * j.val) + 2) (sp_ge_add (sp_ge_add hAT300))
          (sp_idx_lt ha (by decide : 2 < 3) hAT_hp)
        have hq0 := h2_lo (outMap + 2 * j.val) (sp_ge_add hOM300)
          (sp_idx_lt0 j.isLt (by decide) hOM_hp)
        have hq1 := h2_lo (outMap + 2 * j.val + 1) (sp_ge_add (sp_ge_add hOM300))
          (sp_idx_lt j.isLt (by decide : 1 < 2) hOM_hp)
        dsimp only; rw [ho0, ho1, hat, hq0, hq1]
        refine ⟨ha, hso, hlen, hbr.imp (fun ⟨h0, hlt, hn⟩ => ⟨h0, hlt, ?_⟩) id⟩
        exact (h2_lo _ (sp_ge_add hNao300) (sp_idx_lt0 hlt (by decide) hNao_hp)).trans hn)
      hw2 ((s2 _ (by decide) (by decide) (by decide)).trans h1_a4)
      ((s2 _ (by decide) (by decide) (by decide)).trans h1_wa)
      ((s2 _ (by decide) (by decide) (by decide)).trans
        ((s1 _ (by decide) (by decide) (by decide)).trans hWG))
      ((s2 _ (by decide) (by decide) (by decide)).trans
        ((s1 _ (by decide) (by decide) (by decide)).trans hS1))
      ((s2 _ (by decide) (by decide) (by decide)).trans
        ((s1 _ (by decide) (by decide) (by decide)).trans hWE))
      ((s2 _ (by decide) (by decide) (by decide)).trans
        ((s1 _ (by decide) (by decide) (by decide)).trans hS2))
      h2_lp ((h2_lo _ (sp_ge_add hPR300) (sp_add_lt_of_le hPR_hp (by decide))).trans hOM)
      (le_trans (Nat.le_add_right _ _) hb2)
  have hb3 := sp_rem_step hb2 c3
  have s3 : ∀ s, 32 ≤ s → s < 300 →
      s ∉ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6] → w3 s = w2 s :=
    fun s h1 h2 hn => f3 s h1 hn (Or.inl (sp_lt_300 h2 hloc3))
  have h3_lo : ∀ x, 300 ≤ x → x < hp1 → w3 x = wm x := fun x hx hl =>
    (f3 x (sp_32 hx) (sp_not_mem_300 (by decide) hx)
      (Or.inl (lt_of_lt_of_le hl hhp1_loc))).trans (h2_lo x hx hl)
  obtain ⟨w4, r4, e4, c4, _, h4_in, f4⟩ :=
    sp_copies_inLoop (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw
      inP oldATbl pRow inMap naoP loc oldD inD numA numA' nBits hp1 r3 inSpec
      hHP1_300 hhp1_loc hHp_w hAT300 hAT_hp hPR300 hPR_hp hIM300 hIM_hp hNao300 hNao_hp
      hInRg hcp_half hA_half hA'_half
      (fun j => by
        obtain ⟨hIP3, hIP_hp⟩ := hInRg (Nat.zero_lt_of_lt j.isLt)
        obtain ⟨ha, hso, hlen, hbr⟩ := hInRow j
        have hi0 := h3_lo (inP + 2 * j.val) (sp_ge_add hIP3)
          (sp_idx_lt0 j.isLt (by decide) hIP_hp)
        have hi1 := h3_lo (inP + 2 * j.val + 1) (sp_ge_add (sp_ge_add hIP3))
          (sp_idx_lt j.isLt (by decide : 1 < 2) hIP_hp)
        have hat := h3_lo (oldATbl + 3 * wm (inP + 2 * j.val) + 2) (sp_ge_add (sp_ge_add hAT300))
          (sp_idx_lt ha (by decide : 2 < 3) hAT_hp)
        have hq0 := h3_lo (inMap + 2 * j.val) (sp_ge_add hIM300)
          (sp_idx_lt0 j.isLt (by decide) hIM_hp)
        have hq1 := h3_lo (inMap + 2 * j.val + 1) (sp_ge_add (sp_ge_add hIM300))
          (sp_idx_lt j.isLt (by decide : 1 < 2) hIM_hp)
        dsimp only; rw [hi0, hi1, hat, hq0, hq1]
        refine ⟨ha, hso, hlen, hbr.imp (fun ⟨h0, hlt, hn⟩ => ⟨h0, hlt, ?_⟩) id⟩
        exact (h3_lo _ (sp_ge_add (sp_ge_add hNao300))
          (sp_idx_lt hlt (by decide : 1 < 2) hNao_hp)).trans hn)
      hw3
      ((s3 _ (by decide) (by decide) (by decide)).trans
        ((s2 _ (by decide) (by decide) (by decide)).trans h1_a4))
      ((s3 _ (by decide) (by decide) (by decide)).trans
        ((s2 _ (by decide) (by decide) (by decide)).trans h1_rk))
      ((s3 _ (by decide) (by decide) (by decide)).trans
        ((s2 _ (by decide) (by decide) (by decide)).trans h1_wb))
      ((s3 _ (by decide) (by decide) (by decide)).trans
        ((s2 _ (by decide) (by decide) (by decide)).trans
          ((s1 _ (by decide) (by decide) (by decide)).trans hWG)))
      ((s3 _ (by decide) (by decide) (by decide)).trans
        ((s2 _ (by decide) (by decide) (by decide)).trans
          ((s1 _ (by decide) (by decide) (by decide)).trans hS1)))
      ((s3 _ (by decide) (by decide) (by decide)).trans
        ((s2 _ (by decide) (by decide) (by decide)).trans
          ((s1 _ (by decide) (by decide) (by decide)).trans hWE)))
      ((s3 _ (by decide) (by decide) (by decide)).trans
        ((s2 _ (by decide) (by decide) (by decide)).trans
          ((s1 _ (by decide) (by decide) (by decide)).trans hS2)))
      ((s3 _ (by decide) (by decide) (by decide)).trans h2_lp)
      ((h3_lo _ (sp_ge_add hPR300) (sp_add_lt_of_le hPR_hp (by decide))).trans hIM) hb3
  have e24 := sp_mSeq_append hw _ [_, _] (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
    hw1 e2 (sp_seq hw hw2 e3 e4)
  have hev : evalMemStmt w R A u Dc stmt wm om rem = some (w4, om, r4) :=
    sp_mSeq_append hw _ _ (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hwm e1 e24
  have h4_lt_loc : ∀ x, 300 ≤ x → x < loc → w4 x = w2 x := fun x hx hl =>
    (f4 x (sp_32 hx) (sp_not_mem_300 (by decide) hx)
      (Or.inl (lt_of_lt_of_le hl (Nat.le_add_right _ _)))).trans
      (f3 x (sp_32 hx) (sp_not_mem_300 (by decide) hx) (Or.inl hl))
  have h4_lt_in : ∀ x, 300 ≤ x → x < loc + 3 * oldD → w4 x = w3 x := fun x hx hl =>
    f4 x (sp_32 hx) (sp_not_mem_300 (by decide) hx) (Or.inl hl)
  have hhp_loc : hpStart < loc := Nat.lt_add_of_pos_right (by decide)
  refine ⟨w4, r4, hev,
    sp_rem_out (sp_rem_mono (sp_rem_trans c1 (sp_rem_trans c2 (sp_rem_trans c3 c4))) hcost),
    (f4 dvHeap (by decide) (by decide) (Or.inl (sp_lt_300 (by decide) (sp_ge_add hloc3)))).trans
      ((s3 _ (by decide) (by decide) (by decide)).trans h2_hp),
    (h4_lt_loc _ (sp_ge_add hdr3) (lt_trans hd2_lt hhp_loc)).trans
      ((f2 _ (sp_32 (sp_ge_add hdr3)) (sp_not_mem_300 (by decide) (sp_ge_add hdr3))
        (sp_add_ne_add (by decide)) (Or.inl hd2_lt)).trans h1_d2),
    (h4_lt_loc _ (sp_ge_add hdr3) (lt_trans hd6_lt hhp_loc)).trans h2_d6,
    (h4_lt_loc _ hhp3 hhp_loc).trans h2_t0,
    (h4_lt_loc _ (sp_ge_add hhp3) (sp_add_lt_of_le le_rfl (by decide : 1 < 3))).trans h2_t1,
    (h4_lt_loc _ (sp_ge_add hhp3) (sp_add_lt_of_le le_rfl (by decide : 2 < 3))).trans h2_t2,
    fun j => by
      obtain ⟨a0, a1, a2⟩ := h3_out j
      exact ⟨(h4_lt_in _ (sp_ge_add hloc3) (sp_idx_lt0 j.isLt (by decide) le_rfl)).trans a0,
        (h4_lt_in _ (sp_ge_add (sp_ge_add hloc3))
          (sp_idx_lt j.isLt (by decide : 1 < 3) le_rfl)).trans a1,
        (h4_lt_in _ (sp_ge_add (sp_ge_add hloc3))
          (sp_idx_lt j.isLt (by decide : 2 < 3) le_rfl)).trans a2⟩,
    h4_in, fun x hx hn hd2 hd6 hrg => by
      rw [f4 x hx (sp_not_mem_sub (by decide) hn)
          (sp_rg_sub (sp_ge_add hhp_loc.le) le_rfl hrg),
        f3 x hx (sp_not_mem_sub (by decide) hn) (sp_rg_sub hhp_loc.le hloc_out_le hrg),
        f2 x hx (sp_not_mem_sub (by decide) hn) hd6
          (sp_rg_sub le_rfl (Nat.le_add_right _ _) hrg),
        f1 x hx (sp_not_mem_sub (by decide) hn) hd2]⟩

lemma evalMemStmt_hBuildSubstDesc_copies {N : WireNetworkSpec} {H' : ℝ}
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
    {bBitsS bBitsE maxDeg maxOldDeg maxArgs libOff : ℕ}
    (lib : List TermCircuit) (libEq : ℕ)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLibS1 : ∀ i (hi : i < (compileLib (S1Inst.s1Lib E.P)).length),
      lib[libOff + i]? = some (compileLib (S1Inst.s1Lib E.P))[i])
    {planPtr planEnd oldFgPtr oldHpLo oldHpHi naoP dRow hp1 hpStart : ℕ} {wm om : ℕ → ℕ}
    (hSP : SubstPlanMem wm planPtr planEnd S_rn E cΓ a S P supOut supOut_nd supOut_mem
      supIn supIn_nd supIn_mem demU demU_nd demU_mem demW demW_nd demW_mem sites cV cA cND
      bBitsS bBitsE maxDeg maxArgs)
    (hFG : FGMem wm oldFgPtr S cV cA oldHpLo oldHpHi)
    (wIdx : Fin numV)
    (h300_lo : 300 ≤ oldHpLo) (hPlHp1 : planEnd ≤ hp1) (hOldHp1 : oldHpHi ≤ hp1)
    (h300_nao : 300 ≤ naoP) (hNaoHp1 : naoP + 2 * (numND + numΓ * Fintype.card N.E) ≤ hp1)
    (hNAO : ∀ e : Fin (numND + numΓ * Fintype.card N.E),
      let S' := S.subst P ι supOut supOut_nd supOut_mem supIn supIn_nd supIn_mem
      let cA' := substArcEquiv (N := N) cND cΓ
      (∃ (k0 : Fin numV) (j0 : Fin (S'.outDeg (cV k0))),
        (S'.outSlots (cV k0) j0).1 = cA' e ∧ wm (naoP + 2 * e.val) = S'.outOff (cV k0) j0) ∧
      (∃ (k1 : Fin numV) (j1 : Fin (S'.inDeg (cV k1))),
        (S'.inSlots (cV k1) j1).1 = cA' e ∧ wm (naoP + 2 * e.val + 1) = S'.inOff (cV k1) j1))
    (hNumV_half : numV < 2 ^ (w - 1)) (hNumA_half : numA < 2 ^ (w - 1))
    (hNA'_half : 3 * (numND + numΓ * Fintype.card N.E) < 2 ^ (w - 1))
    (_hMaxDeg : ∀ w', S.outDeg w' ≤ maxOldDeg ∧ S.inDeg w' ≤ maxOldDeg)
    (_hMaxDeg_half : maxOldDeg < 2 ^ (w - 1))
    (hDRowLo : hp1 ≤ dRow) (hDRowEnd : dRow + 7 ≤ hpStart)
    (hHpEnd : hpStart + 3 + 3 * (S.outDeg (cV wIdx) + S.inDeg (cV wIdx)) < 2 ^ w)
    (hV : wm dvV = wIdx.val)
    (hS0 : wm dvS0Ptr = dRow)
    (hS1_eq : wm dvS1Ptr = wm (planPtr + 11) + 9 * wIdx.val)
    (hWires :
      let St := flatStep_subst S (fun γ => E.R (a γ))
        (fun γ v₀ ιγ => (E.R (a γ)).Kprog_trie ιγ v₀) P ι supOut supOut_nd supOut_mem
        supIn supIn_nd supIn_mem demU demU_nd demU_mem demW demW_nd demW_mem
        sites sites_nd sites_mem lib libEq libOff heqLib hLibOK hLibS1
      (St.pK (cV wIdx)).numIn + (St.pK (cV wIdx)).numHid < 2 ^ w)
    (hWF : wm dvWorkF = wm (oldFgPtr + 2))
    (hWG : wm dvWorkG = wm (oldFgPtr + 3))
    (hWE : wm dvWorkE = naoP)
    (hS2 : wm dvS2Ptr = (S.subst P ι supOut supOut_nd supOut_mem supIn supIn_nd supIn_mem).nBits
      (cV wIdx))
    (hHid : wm dvHidSum = ((flatStep_subst S (fun γ => E.R (a γ))
      (fun γ v₀ ιγ => (E.R (a γ)).Kprog_trie ιγ v₀) P ι supOut supOut_nd supOut_mem
      supIn supIn_nd supIn_mem demU demU_nd demU_mem demW demW_nd demW_mem
      sites sites_nd sites_mem lib libEq libOff heqLib hLibOK hLibS1).pK (cV wIdx)).numHid)
    (hHp : wm dvHeap = hpStart)
    (hwm : ∀ x, wm x < 2 ^ w)
    {rem : ℕ}
    (hrem : 2200 + 132 * w + (S.outDeg (cV wIdx) + S.inDeg (cV wIdx)) * (528 * w + 2900) ≤ rem) :
    let p := cV wIdx
    let St := flatStep_subst S (fun γ => E.R (a γ))
      (fun γ v₀ ιγ => (E.R (a γ)).Kprog_trie ιγ v₀)
      P ι supOut supOut_nd supOut_mem supIn supIn_nd supIn_mem demU demU_nd demU_mem
      demW demW_nd demW_mem sites sites_nd sites_mem lib libEq libOff heqLib hLibOK hLibS1
    let cpLen := S.outDeg p + S.inDeg p
    let stmt := mSeqList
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
    ∃ wm' rem',
      evalMemStmt w R A u Dc stmt wm om rem = some (wm', om, rem') ∧
      rem - (2200 + 132 * w + cpLen * (528 * w + 2900)) ≤ rem' ∧
      wm' dvHeap = hpStart + 3 + 3 * cpLen ∧
      wm' (dRow + 2) = (St.pK p).numHid ∧
      wm' (dRow + 6) = hpStart ∧
      wm' hpStart = wIdx.val ∧ wm' (hpStart + 1) = hpStart + 3 ∧ wm' (hpStart + 2) = cpLen ∧
      (0 < cpLen → ∀ j : Fin cpLen,
        let r := (St.copies p ⟨0, Nat.zero_lt_one⟩)[j.val]'(by
          have hlen : ∀ (f1 : Fin (S.outDeg p) → ℕ × ℕ × ℕ)
              (f2 : Fin (S.inDeg p) → ℕ × ℕ × ℕ),
              ((List.finRange (S.outDeg p)).map f1 ++ (List.finRange (S.inDeg p)).map f2).length =
                cpLen := fun _ _ => by simp [cpLen]
          exact lt_of_lt_of_eq j.isLt (hlen _ _).symm)
        let q := hpStart + 3 + 3 * j.val
        wm' q = r.1 ∧ wm' (q + 1) = r.2.1 ∧ wm' (q + 2) = r.2.2) ∧
      (∀ x, 32 ≤ x → x ∉ buildSubstDescCopiesClobs → x ≠ dRow + 2 → x ≠ dRow + 6 →
        (x < hpStart ∨ hpStart + 3 + 3 * cpLen ≤ x) → wm' x = wm x) := by
  intro p St cpLen stmt
  let L := familyLocal fun γ => (E.R (a γ)).toOuterWireRealization
  let S' := S.subst P ι supOut supOut_nd supOut_mem supIn supIn_nd supIn_mem
  let cA' := substArcEquiv (N := N) cND cΓ
  let fU : Fin (demU p).length → ℕ := fun k => L.a ((demU p)[k.val]'k.isLt).1
  let fW : Fin (demW p).length → ℕ := fun k => L.a ((demW p)[k.val]'k.isLt).1
  let uW := ∑ k, fU k
  let wW := ∑ k, fW k
  let uEq := listMemEquiv (demU p) (demU_nd p) (demU_mem p)
  let wEq := listMemEquiv (demW p) (demW_nd p) (demW_mem p)
  have hnIn_w : S'.nBits p + (uW + wW) < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_add_right _ _) hWires
  let outSpec : Fin (S.outDeg p) → ℕ × ℕ × ℕ := fun j =>
    let e := S.outSlots p j
    if h : ∃ i : L.I, P.arcOf i = e.1 then
      let i := h.choose
      let hsite : P.site (L.demSrc i) = p :=
        (P.site_demSrc i).trans (by change sh.src (P.arcOf i) = p; rw [h.choose_spec]; exact e.2)
      (S.outOff p j, S'.nBits p + finPrefixOff fU (uEq.symm ⟨i, hsite⟩), sh.b e.1)
    else
      (S.outOff p j, S'.outOff p ((S'.outSlots p).symm ⟨.inl ⟨e.1, h⟩, e.2⟩), sh.b e.1)
  let inSpec : Fin (S.inDeg p) → ℕ × ℕ × ℕ := fun j =>
    let e := S.inSlots p j
    if h : ∃ i : L.I, P.arcOf i = e.1 then
      let i := h.choose
      let hsite : P.site (L.demDst i) = p :=
        (P.site_demDst i).trans (by change sh.dst (P.arcOf i) = p; rw [h.choose_spec]; exact e.2)
      (S.inOff p j, S'.nBits p + uW + finPrefixOff fW (wEq.symm ⟨i, hsite⟩), sh.b e.1)
    else
      (S.inOff p j, S'.inOff p ((S'.inSlots p).symm ⟨.inl ⟨e.1, h⟩, e.2⟩), sh.b e.1)
  rcases hFG with ⟨_, _, hfg_lo, hfg_v, hfg_a, hfg_hi, hfg_V, hfg_A⟩
  obtain ⟨fv0, fv1, _, fv3, fv4⟩ := hfg_V wIdx
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, om3, om_hi, om_eq, im3, im_hi, im_eq⟩ :=
    hSP.vert_ok wIdx
  let oldVTbl := wm (oldFgPtr + 2)
  let oldATbl := wm (oldFgPtr + 3)
  let pRow := wm (planPtr + 11) + 9 * wIdx.val
  have hVT300 : 300 ≤ oldVTbl := le_trans (sp_ge_add (le_trans h300_lo hfg_lo)) hfg_v
  have hAT300 : 300 ≤ oldATbl := le_trans (sp_ge_add hVT300) hfg_a
  have hAT_hp : oldATbl + 3 * numA ≤ hp1 := le_trans hfg_hi hOldHp1
  have hHP1_300 : 300 ≤ hp1 := le_trans (sp_ge_add hAT300) hAT_hp
  have hVT_hp : oldVTbl + 5 * wIdx.val + 5 ≤ hp1 :=
    sp_idx_lt wIdx.isLt (by decide : 4 < 5)
      (le_trans hfg_a (le_trans (Nat.le_add_right _ _) hAT_hp))
  have hPR300 : 300 ≤ pRow := sp_ge_add hSP.range_vertHdr.1
  have hPR_hp : pRow + 9 ≤ hp1 :=
    sp_idx_lt wIdx.isLt (by decide : 8 < 9) (le_trans hSP.range_vertHdr.2 hPlHp1)
  have hA'_half : numND + numΓ * Fintype.card N.E < 2 ^ (w - 1) :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)) hNA'_half
  have hOutRow : ∀ j : Fin (S.outDeg p),
      let outP := wm (oldVTbl + 5 * wIdx.val + 3)
      let aIdx := wm (outP + 2 * j.val)
      let q := wm (pRow + 7) + 2 * j.val
      aIdx < numA ∧ wm (outP + 2 * j.val + 1) = (outSpec j).1 ∧
      wm (oldATbl + 3 * aIdx + 2) = (outSpec j).2.2 ∧
      ((wm q = 0 ∧ wm (q + 1) < numND + numΓ * Fintype.card N.E ∧
          wm (naoP + 2 * wm (q + 1)) = (outSpec j).2.1) ∨
       (wm q ≠ 0 ∧ S'.nBits p + wm (q + 1) = (outSpec j).2.1 ∧ (outSpec j).2.1 < 2 ^ w)) :=
    fun j => by
      obtain ⟨_, _, hfo⟩ := fv3 (Nat.zero_lt_of_lt j.isLt)
      obtain ⟨ho0, ho1⟩ := hfo j
      let e := S.outSlots p j
      have hfb := (hfg_A (cA.symm e.1)).2.2
      rw [Equiv.apply_symm_apply] at hfb
      have hom := om_eq j
      dsimp only [outSpec] at hom ⊢
      rw [ho0, ho1, hfb]
      by_cases h : ∃ i : L.I, P.arcOf i = e.1
      · rw [dif_pos h] at hom ⊢
        obtain ⟨hq0, hq1⟩ := hom
        let hsite : P.site (L.demSrc h.choose) = p :=
          (P.site_demSrc h.choose).trans
            (by change sh.src (P.arcOf h.choose) = p; rw [h.choose_spec]; exact e.2)
        have hfp := finPrefixOff_add_le fU (uEq.symm ⟨h.choose, hsite⟩)
        have hlt_w : S'.nBits p + finPrefixOff fU (uEq.symm ⟨h.choose, hsite⟩) < 2 ^ w :=
          lt_of_le_of_lt (Nat.add_le_add_left
            (sp_ge_add (le_trans (Nat.le_add_right _ _) hfp)) _) hnIn_w
        exact ⟨Fin.isLt _, rfl, rfl,
          Or.inr ⟨by rw [hq0]; decide, congrArg (S'.nBits p + ·) hq1, hlt_w⟩⟩
      · rw [dif_neg h] at hom ⊢
        obtain ⟨hq0, hq1⟩ := hom
        have hnao := subst_nao_out S P ι supOut supOut_nd supOut_mem supIn supIn_nd supIn_mem
          cV cA' wm naoP (fun x => (hNAO x).1) p (.inl ⟨e.1, h⟩) e.2
        exact ⟨Fin.isLt _, rfl, rfl,
          Or.inl ⟨hq0, by rw [hq1]; exact Fin.isLt _, by rw [hq1]; exact hnao⟩⟩
  have hInRow : ∀ j : Fin (S.inDeg p),
      let inP := wm (oldVTbl + 5 * wIdx.val + 4)
      let aIdx := wm (inP + 2 * j.val)
      let q := wm (pRow + 8) + 2 * j.val
      aIdx < numA ∧ wm (inP + 2 * j.val + 1) = (inSpec j).1 ∧
      wm (oldATbl + 3 * aIdx + 2) = (inSpec j).2.2 ∧
      ((wm q = 0 ∧ wm (q + 1) < numND + numΓ * Fintype.card N.E ∧
          wm (naoP + 2 * wm (q + 1) + 1) = (inSpec j).2.1) ∨
       (wm q ≠ 0 ∧ S'.nBits p + wm (q + 1) = (inSpec j).2.1 ∧ (inSpec j).2.1 < 2 ^ w)) :=
    fun j => by
      obtain ⟨_, _, hfi⟩ := fv4 (Nat.zero_lt_of_lt j.isLt)
      obtain ⟨hi0, hi1⟩ := hfi j
      let e := S.inSlots p j
      have hfb := (hfg_A (cA.symm e.1)).2.2
      rw [Equiv.apply_symm_apply] at hfb
      have him := im_eq j
      dsimp only [inSpec] at him ⊢
      rw [hi0, hi1, hfb]
      by_cases h : ∃ i : L.I, P.arcOf i = e.1
      · rw [dif_pos h] at him ⊢
        obtain ⟨hq0, hq1⟩ := him
        let hsite : P.site (L.demDst h.choose) = p :=
          (P.site_demDst h.choose).trans
            (by change sh.dst (P.arcOf h.choose) = p; rw [h.choose_spec]; exact e.2)
        have hfp := finPrefixOff_add_le fW (wEq.symm ⟨h.choose, hsite⟩)
        have hlt_w : S'.nBits p + uW + finPrefixOff fW (wEq.symm ⟨h.choose, hsite⟩) < 2 ^ w := by
          rw [Nat.add_assoc]
          exact lt_of_le_of_lt (Nat.add_le_add_left
            (Nat.add_le_add_left (le_trans (Nat.le_add_right _ _) hfp) _) _) hnIn_w
        exact ⟨Fin.isLt _, rfl, rfl, Or.inr ⟨by rw [hq0]; decide,
          by rw [hq1]; exact (Nat.add_assoc _ _ _).symm, hlt_w⟩⟩
      · rw [dif_neg h] at him ⊢
        obtain ⟨hq0, hq1⟩ := him
        have hnao := subst_nao_in S P ι supOut supOut_nd supOut_mem supIn supIn_nd supIn_mem
          cV cA' wm naoP (fun x => (hNAO x).2) p (.inl ⟨e.1, h⟩) e.2
        exact ⟨Fin.isLt _, rfl, rfl,
          Or.inl ⟨hq0, by rw [hq1]; exact Fin.isLt _, by rw [hq1]; exact hnao⟩⟩
  obtain ⟨wm', rem', hev, hr, hhp', hd2, hd6, ht0, ht1, ht2, hout, hin, hfr⟩ :=
    sp_copies_run (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw
      oldVTbl oldATbl pRow (wm (pRow + 7)) (wm (pRow + 8)) naoP dRow hp1 hpStart
      wIdx.val (S.outDeg p) (S.inDeg p) numA (numND + numΓ * Fintype.card N.E)
      (S'.nBits p) (St.pK p).numHid rem outSpec inSpec
      hHP1_300 hDRowLo hDRowEnd hHpEnd hVT300 hVT_hp hAT300 hAT_hp hPR300 hPR_hp
      om3 (le_trans om_hi hPlHp1) im3 (le_trans im_hi hPlHp1) h300_nao hNaoHp1
      (lt_trans wIdx.isLt hNumV_half) hNumA_half hA'_half fv0 fv1 rfl rfl
      (fun hpos => ⟨le_trans h300_lo (fv3 hpos).1, le_trans (fv3 hpos).2.1 hOldHp1⟩)
      (fun hpos => ⟨le_trans h300_lo (fv4 hpos).1, le_trans (fv4 hpos).2.1 hOldHp1⟩)
      hOutRow hInRow hwm hV hS0 hS1_eq hWF hWG hWE hS2 hHid hHp hrem
  refine ⟨wm', rem', hev, hr, hhp', hd2, hd6, ht0, ht1, ht2, fun _ j => ?_, hfr⟩
  have hcp_eq : St.copies p ⟨0, Nat.zero_lt_one⟩ =
      (List.finRange (S.outDeg p)).map outSpec ++ (List.finRange (S.inDeg p)).map inSpec := rfl
  dsimp only
  simp only [hcp_eq]
  by_cases hlt : j.val < S.outDeg p
  · rw [List.getElem_append_left (by simp [hlt]), List.getElem_map, List.getElem_finRange]
    exact hout ⟨j.val, hlt⟩
  · have hge : S.outDeg p ≤ j.val := Nat.le_of_not_lt hlt
    have hj' : j.val - S.outDeg p < S.inDeg p := Nat.sub_lt_left_of_lt_add hge j.isLt
    rw [List.getElem_append_right (by simp [hge]), List.getElem_map, List.getElem_finRange]
    simp only [List.length_map, List.length_finRange]
    have hq : hpStart + 3 + 3 * j.val =
        hpStart + 3 + 3 * S.outDeg p + 3 * (j.val - S.outDeg p) := by
      rw [Nat.add_assoc (hpStart + 3), ← Nat.mul_add, Nat.add_sub_of_le hge]
    rw [hq]
    exact hin ⟨j.val - S.outDeg p, hj'⟩

end MemStmtDiag

end Superlinear.CompressionBridge
