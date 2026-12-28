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

public import Superlinear.CompressionBridge.CompressionDiagStepHelpersPart1
public import Superlinear.CompressionBridge.CompressionDiagExecFG

/-!
# Compression-to-Diag `padZero`, `coarsen`, and `toLane` Compilers (`§4B.3b.1d`)
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

section MemStmtDiag

/-! ##### Private micro-lemmas for `padZero` -/

private def shp_varsInB : HExpr → Bool
  | .const _ => true
  | .var s => decide (32 ≤ s ∧ s < 294)
  | .bin _ e1 e2 => shp_varsInB e1 && shp_varsInB e2
  | .load e => shp_varsInB e
  | .descr e => shp_varsInB e

private lemma shp_vi {w : ℕ} (h294 : 294 ≤ 2 ^ w) :
    ∀ {e : HExpr}, shp_varsInB e = true → e.VarsIn 32 (2 ^ w)
  | .const _, _ => trivial
  | .var _, h => by
    simp only [shp_varsInB, decide_eq_true_eq] at h
    exact ⟨h.1, lt_of_lt_of_le h.2 h294⟩
  | .bin _ _ _, h => by
    simp only [shp_varsInB, Bool.and_eq_true] at h
    exact ⟨shp_vi h294 h.1, shp_vi h294 h.2⟩
  | .load e, h => shp_vi (e := e) h294 h
  | .descr e, h => shp_vi (e := e) h294 h

private lemma shp_assign_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w)
    {dst : ℕ} {e : HExpr} (hd : dst < 294) (hsp : e.depth ≤ 32) (hv : shp_varsInB e = true) :
    (hAssign dst e).AllSlotsLt (2 ^ w) :=
  hAssign_allSlotsLt w dst e (lt_of_lt_of_le hd h294) h32 hsp (shp_vi h294 hv)

private lemma shp_store_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w)
    {a v : HExpr} (h1 : a.depth ≤ 32) (h2 : 1 + v.depth ≤ 32)
    (hva : shp_varsInB a = true) (hvv : shp_varsInB v = true) :
    (hStore a v).AllSlotsLt (2 ^ w) :=
  hStore_allSlotsLt w a v h32 h1 h2 (shp_vi h294 hva) (shp_vi h294 hvv)

private lemma shp_not_mem_300 {l : List ℕ} (hl : ∀ y ∈ l, y < 300) {x : ℕ} (hx : 300 ≤ x) :
    x ∉ l := fun h => by have := hl x h; omega

private lemma shp_not_mem_sub {l1 l2 : List ℕ} (hs : ∀ y ∈ l1, y ∈ l2) {x : ℕ} (hx : x ∉ l2) :
    x ∉ l1 := fun h => hx (hs x h)

private lemma shp_ne_of_not_mem {l : List ℕ} {x s : ℕ} (hs : s ∈ l) (hx : x ∉ l) : x ≠ s :=
  fun h => hx (h ▸ hs)

private lemma shp_ne_300 {s x : ℕ} (hs : s < 300) (hx : 300 ≤ x) : x ≠ s := by omega

private lemma shp_lt_300 {s x : ℕ} (hs : s < 300) (hx : 300 ≤ x) : s < x := by omega

private lemma shp_32_300 {x : ℕ} (hx : 300 ≤ x) : 32 ≤ x := by omega

private lemma shp_srg {w s : ℕ} (h294 : 294 ≤ 2 ^ w) (hs : 32 ≤ s ∧ s < 294) :
    32 ≤ s ∧ s < 2 ^ w := ⟨hs.1, lt_of_lt_of_le hs.2 h294⟩

private lemma shp_ge_add {a b : ℕ} (h : a ≤ b) (c : ℕ) : a ≤ b + c :=
  le_trans h (Nat.le_add_right b c)

private lemma shp_ge_add2 {a b : ℕ} (h : a ≤ b) (c d : ℕ) : a ≤ b + c + d :=
  shp_ge_add (shp_ge_add h c) d

private lemma shp_lt_add_l {a b c : ℕ} (h : a + b < c) : a < c := by omega

private lemma shp_lt_add3_bc {a b c m : ℕ} (h : a + b + c < m) : c + b < m := by omega

private lemma shp_lt_add3_acb {a b c m : ℕ} (h : a + b + c < m) : a + (c + b) < m := by omega

private lemma shp_add3_comm (a b c : ℕ) : a + (c + b) = a + b + c := by omega

private lemma shp_idx_lt {p k i n d m : ℕ} (hi : i < n) (hd : d < k) (h : p + k * n ≤ m) :
    p + k * i + d < m := by
  have h1 : k * (i + 1) ≤ k * n := Nat.mul_le_mul_left k hi
  rw [Nat.mul_add, Nat.mul_one] at h1; omega

private lemma shp_idx0_lt {p k i n m : ℕ} (hi : i < n) (hk : 0 < k) (h : p + k * n ≤ m) :
    p + k * i < m := by
  have := shp_idx_lt hi hk h; omega

private lemma shp_idx1_lt {p i n m : ℕ} (hi : i < n) (h : p + n ≤ m) : p + i < m := by omega

private lemma shp_disj_ne {p1 n1 p2 n2 x y : ℕ}
    (hd : p1 + n1 ≤ p2 ∨ p2 + n2 ≤ p1) (hx1 : p2 ≤ x) (hx2 : x < p2 + n2)
    (hy1 : p1 ≤ y) (hy2 : y < p1 + n1) : x ≠ y := by omega

private lemma shp_rg_split1 {x p a b : ℕ} (h : x < p ∨ p + a + b ≤ x) :
    x < p ∨ p + a ≤ x := by omega

private lemma shp_rg_split2 {x p a b : ℕ} (h : x < p ∨ p + a + b ≤ x) :
    x < p + a ∨ p + a + b ≤ x := by omega

private lemma shp_rg2_ne0 {x p : ℕ} (h : x < p ∨ p + 2 ≤ x) : x ≠ p := by omega

private lemma shp_rg2_ne1 {x p : ℕ} (h : x < p ∨ p + 2 ≤ x) : x ≠ p + 1 := by omega

private lemma shp_ne_of_lt {a b : ℕ} (h : a < b) : a ≠ b := Nat.ne_of_lt h

private lemma shp_ne_of_gt {a b : ℕ} (h : a < b) : b ≠ a := Nat.ne_of_gt h

private lemma shp_side_cost_le (w cO cZ mO mZ : ℕ) (hO : cO ≤ mO) (hZ : cZ ≤ mZ) :
    (66 * w + 234) + ((66 * w + 294) + (48 + ((66 * w + 234) +
      ((126 + cO) + (114 + ((126 + cZ) + (114 + ((66 * w + 294) + 114)))))))) ≤
      1800 + 300 * w + mO + mZ := by omega

private lemma shp_w9 {w : ℕ} (hw : 9 ≤ w) :
    1 ≤ w ∧ 4 ≤ w ∧ 512 ≤ 2 ^ w ∧ 2 ^ w = 2 * 2 ^ (w - 1) := by
  have h512 : 512 ≤ 2 ^ w :=
    le_trans (by decide : 512 ≤ 2 ^ 9) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    calc 2 ^ w = 2 ^ ((w - 1) + 1) := by congr 1; omega
      _ = 2 * 2 ^ (w - 1) := by rw [pow_succ']
  exact ⟨by omega, by omega, h512, hpow⟩

private lemma shp_rem_step {r0 r1 a b : ℕ} (h0 : a + b ≤ r0) (h1 : r0 - a ≤ r1) : b ≤ r1 := by
  omega

private lemma shp_rem_chain {r0 r1 r2 a b : ℕ} (h1 : r0 - a ≤ r1) (h2 : r1 - b ≤ r2) :
    r0 - (a + b) ≤ r2 := by omega

private lemma shp_rem_mono {r0 r1 a b : ℕ} (hab : a ≤ b) (h : r0 - a ≤ r1) : r0 - b ≤ r1 := by
  omega

private lemma shp_ev_var {w R A : ℕ} {Dc wm : ℕ → ℕ} {s v : ℕ} (h : wm s = v) :
    evalHExpr w R A Dc wm (eV s) = some v := by
  rw [evalHExpr_var, h]

private lemma shp_ev_add_c {w R A : ℕ} {Dc wm : ℕ → ℕ} {s c sv : ℕ}
    (hs : wm s = sv) (hsum : sv + c < 2 ^ w) :
    evalHExpr w R A Dc wm (eAdd (eV s) (eC c)) = some (sv + c) :=
  evalHExpr_add (shp_ev_var hs) (evalHExpr_const (by omega)) hsum

private lemma shp_ev_add_v {w R A : ℕ} {Dc wm : ℕ → ℕ} {s1 s2 v1 v2 : ℕ}
    (h1 : wm s1 = v1) (h2 : wm s2 = v2) (hsum : v1 + v2 < 2 ^ w) :
    evalHExpr w R A Dc wm (eAdd (eV s1) (eV s2)) = some (v1 + v2) :=
  evalHExpr_add (shp_ev_var h1) (shp_ev_var h2) hsum

private lemma shp_ev_mul_cv {w R A : ℕ} {Dc wm : ℕ → ℕ} {c i iv : ℕ}
    (hi : wm i = iv) (hc : c < 2 ^ w) (hih : iv < 2 ^ (w - 1)) (hm : c * iv < 2 ^ w) :
    evalHExpr w R A Dc wm (eMul (eC c) (eV i)) = some (c * iv) :=
  evalHExpr_mul (evalHExpr_const hc) (shp_ev_var hi) hm hih

private lemma shp_ev_add_mul {w R A : ℕ} {Dc wm : ℕ → ℕ} {b c i bv iv : ℕ}
    (hb : wm b = bv) (hi : wm i = iv) (hc : c < 2 ^ w)
    (hih : iv < 2 ^ (w - 1)) (hsum : bv + c * iv < 2 ^ w) :
    evalHExpr w R A Dc wm (eAdd (eV b) (eMul (eC c) (eV i))) = some (bv + c * iv) :=
  evalHExpr_add (shp_ev_var hb) (shp_ev_mul_cv hi hc hih (by omega)) hsum

private lemma shp_ev_add_mul_c {w R A : ℕ} {Dc wm : ℕ → ℕ} {b c i d bv iv : ℕ}
    (hb : wm b = bv) (hi : wm i = iv) (hc : c < 2 ^ w)
    (hih : iv < 2 ^ (w - 1)) (hsum : bv + c * iv + d < 2 ^ w) :
    evalHExpr w R A Dc wm (eAdd (eAdd (eV b) (eMul (eC c) (eV i))) (eC d)) =
      some (bv + c * iv + d) :=
  evalHExpr_add (shp_ev_add_mul hb hi hc hih (by omega)) (evalHExpr_const (by omega)) hsum

private lemma shp_assign {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w)
    (dst : ℕ) (e : HExpr) (cost : ℕ) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hsp : e.depth ≤ 32) (hv : e.VarsIn 32 (2 ^ w))
    (hl : e.LoadsGe 32 w R A Dc wm) (hev : evalHExpr w R A Dc wm e = some val)
    (hcost : hExprCost w e + 24 ≤ cost) (hrem : cost ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst e) wm om rem = some (wm', om, rem') ∧
      rem - cost ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) := by
  obtain ⟨wm', rem', hev', hrem', hlt', hval', hfr'⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc) (dst := dst) (e := e)
      (om := om) (rem := rem) hw hsp hv hwm hl hev (le_trans hcost hrem)
  exact ⟨wm', rem', hev', by omega, hlt', hval', hfr'⟩

private lemma shp_store {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w)
    (addrE valE : HExpr) (cost : ℕ) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {addr val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (h1 : addrE.depth ≤ 32) (h2 : 1 + valE.depth ≤ 32)
    (hv1 : addrE.VarsIn 32 (2 ^ w)) (hv2 : valE.VarsIn 32 (2 ^ w))
    (hl1 : addrE.LoadsGe 32 w R A Dc wm) (hl2 : valE.LoadsGe 32 w R A Dc wm)
    (he1 : evalHExpr w R A Dc wm addrE = some addr)
    (he2 : evalHExpr w R A Dc wm valE = some val)
    (hcost : hExprCost w addrE + hExprCost w valE + 30 ≤ cost) (hrem : cost ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hStore addrE valE) wm om rem = some (wm', om, rem') ∧
      rem - cost ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' addr = val ∧
      (∀ a, 32 ≤ a → a ≠ addr → wm' a = wm a) := by
  obtain ⟨wm', rem', hev', hrem', hlt', hval', hfr'⟩ :=
    hDoStore (R := R) (A := A) (u := u) (Dc := Dc) (addrE := addrE) (valE := valE)
      (om := om) (rem := rem) hw h1 h2 hv1 hv2 hwm hl1 hl2 he1 he2 (le_trans hcost hrem)
  exact ⟨wm', rem', hev', by omega, hlt', hval', hfr'⟩

private lemma shp_a_var {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    (dst s : ℕ) (hs : 32 ≤ s ∧ s < 300) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hv : wm s = val) (hrem : 48 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eV s)) wm om rem = some (wm', om, rem') ∧
      rem - 48 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  have ⟨hw1, _, h512, _⟩ := shp_w9 hw
  shp_assign R A u Dc hw1 dst (eV s) 48 om rem hwm (by simp [HExpr.depth])
    ⟨hs.1, by omega⟩ trivial (shp_ev_var hv) (by dsimp only [hExprCost]; omega) hrem

private lemma shp_a_add_v {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    (dst s1 s2 : ℕ) (hs1 : 32 ≤ s1 ∧ s1 < 300) (hs2 : 32 ≤ s2 ∧ s2 < 300)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {v1 v2 : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (h1 : wm s1 = v1) (h2 : wm s2 = v2) (hsum : v1 + v2 < 2 ^ w)
    (hrem : 114 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eAdd (eV s1) (eV s2))) wm om rem =
        some (wm', om, rem') ∧
      rem - 114 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = v1 + v2 ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  have ⟨hw1, _, h512, _⟩ := shp_w9 hw
  shp_assign R A u Dc hw1 dst (eAdd (eV s1) (eV s2)) 114 om rem hwm (by simp [HExpr.depth])
    ⟨⟨hs1.1, by omega⟩, ⟨hs2.1, by omega⟩⟩ ⟨trivial, trivial⟩ (shp_ev_add_v h1 h2 hsum)
    (by dsimp only [hExprCost]; omega) hrem

private lemma shp_a_add_mul {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    (dst b c i : ℕ) (hb : 32 ≤ b ∧ b < 300) (hi : 32 ≤ i ∧ i < 300) (hc : c < 512)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {bv iv : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hbv : wm b = bv) (hiv : wm i = iv)
    (hih : iv < 2 ^ (w - 1)) (hsum : bv + c * iv < 2 ^ w) (hrem : 66 * w + 204 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eAdd (eV b) (eMul (eC c) (eV i)))) wm om rem =
        some (wm', om, rem') ∧
      rem - (66 * w + 204) ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = bv + c * iv ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  have ⟨hw1, _, h512, _⟩ := shp_w9 hw
  shp_assign R A u Dc hw1 dst (eAdd (eV b) (eMul (eC c) (eV i))) (66 * w + 204) om rem hwm
    (by simp [HExpr.depth]) ⟨⟨hb.1, by omega⟩, ⟨trivial, ⟨hi.1, by omega⟩⟩⟩
    ⟨trivial, ⟨trivial, trivial⟩⟩ (shp_ev_add_mul hbv hiv (by omega) hih hsum)
    (by dsimp only [hExprCost]; omega) hrem

private lemma shp_a_load_v {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    (dst s : ℕ) (hs : 32 ≤ s ∧ s < 300) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {addr val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hv : wm s = addr) (h32 : 32 ≤ addr) (hmem : wm addr = val)
    (hrem : 78 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eLoad (eV s))) wm om rem = some (wm', om, rem') ∧
      rem - 78 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  have ⟨hw1, _, h512, _⟩ := shp_w9 hw
  shp_assign R A u Dc hw1 dst (eLoad (eV s)) 78 om rem hwm (by simp [HExpr.depth])
    ⟨hs.1, by omega⟩ ⟨trivial, addr, shp_ev_var hv, h32⟩
    ((evalHExpr_load (shp_ev_var hv)).trans (congrArg some hmem))
    (by dsimp only [hExprCost]; omega) hrem

private lemma shp_a_load_add_c {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    (dst s c : ℕ) (hs : 32 ≤ s ∧ s < 300) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {sv val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hv : wm s = sv) (h32 : 32 ≤ sv + c)
    (hsum : sv + c < 2 ^ w) (hmem : wm (sv + c) = val) (hrem : 138 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eLoad (eAdd (eV s) (eC c)))) wm om rem =
        some (wm', om, rem') ∧
      rem - 138 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  have ⟨hw1, _, h512, _⟩ := shp_w9 hw
  have ha := shp_ev_add_c (R := R) (A := A) (Dc := Dc) hv hsum
  shp_assign R A u Dc hw1 dst (eLoad (eAdd (eV s) (eC c))) 138 om rem hwm (by simp [HExpr.depth])
    ⟨⟨hs.1, by omega⟩, trivial⟩ ⟨⟨trivial, trivial⟩, sv + c, ha, h32⟩
    ((evalHExpr_load ha).trans (congrArg some hmem))
    (by dsimp only [hExprCost]; omega) hrem

private lemma shp_a_load_add_mul {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    (dst b c i : ℕ) (hb : 32 ≤ b ∧ b < 2 ^ w) (hi : 32 ≤ i ∧ i < 300) (hc : c < 512)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {bv iv val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hbv : wm b = bv) (hiv : wm i = iv)
    (hih : iv < 2 ^ (w - 1)) (h32 : 32 ≤ bv + c * iv) (hsum : bv + c * iv < 2 ^ w)
    (hmem : wm (bv + c * iv) = val) (hrem : 66 * w + 234 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eLoad (eAdd (eV b) (eMul (eC c) (eV i)))))
        wm om rem = some (wm', om, rem') ∧
      rem - (66 * w + 234) ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  have ⟨hw1, _, h512, _⟩ := shp_w9 hw
  have ha := shp_ev_add_mul (R := R) (A := A) (Dc := Dc) hbv hiv (by omega) hih hsum
  shp_assign R A u Dc hw1 dst (eLoad (eAdd (eV b) (eMul (eC c) (eV i)))) (66 * w + 234) om rem hwm
    (by simp [HExpr.depth]) ⟨hb, ⟨trivial, ⟨hi.1, by omega⟩⟩⟩
    ⟨⟨trivial, ⟨trivial, trivial⟩⟩, bv + c * iv, ha, h32⟩
    ((evalHExpr_load ha).trans (congrArg some hmem))
    (by dsimp only [hExprCost]; omega) hrem

private lemma shp_a_load_add_mul_c {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    (dst b c i d : ℕ) (hb : 32 ≤ b ∧ b < 2 ^ w) (hi : 32 ≤ i ∧ i < 300) (hc : c < 512)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {bv iv val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hbv : wm b = bv) (hiv : wm i = iv)
    (hih : iv < 2 ^ (w - 1)) (h32 : 32 ≤ bv + c * iv + d) (hsum : bv + c * iv + d < 2 ^ w)
    (hmem : wm (bv + c * iv + d) = val) (hrem : 66 * w + 294 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (hAssign dst (eLoad (eAdd (eAdd (eV b) (eMul (eC c) (eV i))) (eC d))))
        wm om rem = some (wm', om, rem') ∧
      rem - (66 * w + 294) ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  have ⟨hw1, _, h512, _⟩ := shp_w9 hw
  have ha := shp_ev_add_mul_c (R := R) (A := A) (Dc := Dc) hbv hiv (by omega) hih hsum
  shp_assign R A u Dc hw1 dst (eLoad (eAdd (eAdd (eV b) (eMul (eC c) (eV i))) (eC d)))
    (66 * w + 294) om rem hwm (by simp [HExpr.depth])
    ⟨⟨hb, ⟨trivial, ⟨hi.1, by omega⟩⟩⟩, trivial⟩
    ⟨⟨⟨trivial, ⟨trivial, trivial⟩⟩, trivial⟩, bv + c * iv + d, ha, h32⟩
    ((evalHExpr_load ha).trans (congrArg some hmem))
    (by dsimp only [hExprCost]; omega) hrem

private lemma shp_s_add_mul_v {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    (b c i sv : ℕ) (hb : 32 ≤ b ∧ b < 300) (hi : 32 ≤ i ∧ i < 300) (hsv : 32 ≤ sv ∧ sv < 300)
    (hc : c < 512) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {bv iv val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hbv : wm b = bv) (hiv : wm i = iv) (hval : wm sv = val)
    (hih : iv < 2 ^ (w - 1)) (hsum : bv + c * iv < 2 ^ w) (hrem : 66 * w + 234 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hStore (eAdd (eV b) (eMul (eC c) (eV i))) (eV sv))
        wm om rem = some (wm', om, rem') ∧
      rem - (66 * w + 234) ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' (bv + c * iv) = val ∧
      (∀ a, 32 ≤ a → a ≠ bv + c * iv → wm' a = wm a) :=
  have ⟨hw1, _, h512, _⟩ := shp_w9 hw
  shp_store R A u Dc hw1 (eAdd (eV b) (eMul (eC c) (eV i))) (eV sv) (66 * w + 234) om rem hwm
    (by simp [HExpr.depth]) (by simp [HExpr.depth])
    ⟨⟨hb.1, by omega⟩, ⟨trivial, ⟨hi.1, by omega⟩⟩⟩ ⟨hsv.1, by omega⟩
    ⟨trivial, ⟨trivial, trivial⟩⟩ trivial
    (shp_ev_add_mul hbv hiv (by omega) hih hsum) (shp_ev_var hval)
    (by dsimp only [hExprCost]; omega) hrem

private lemma shp_s_add_mul_c_v {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    (b c i d sv : ℕ) (hb : 32 ≤ b ∧ b < 300) (hi : 32 ≤ i ∧ i < 300) (hsv : 32 ≤ sv ∧ sv < 300)
    (hc : c < 512) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {bv iv val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hbv : wm b = bv) (hiv : wm i = iv) (hval : wm sv = val)
    (hih : iv < 2 ^ (w - 1)) (hsum : bv + c * iv + d < 2 ^ w) (hrem : 66 * w + 294 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hStore (eAdd (eAdd (eV b) (eMul (eC c) (eV i))) (eC d)) (eV sv))
        wm om rem = some (wm', om, rem') ∧
      rem - (66 * w + 294) ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' (bv + c * iv + d) = val ∧
      (∀ a, 32 ≤ a → a ≠ bv + c * iv + d → wm' a = wm a) :=
  have ⟨hw1, _, h512, _⟩ := shp_w9 hw
  shp_store R A u Dc hw1 (eAdd (eAdd (eV b) (eMul (eC c) (eV i))) (eC d)) (eV sv)
    (66 * w + 294) om rem hwm (by simp [HExpr.depth]) (by simp [HExpr.depth])
    ⟨⟨⟨hb.1, by omega⟩, ⟨trivial, ⟨hi.1, by omega⟩⟩⟩, trivial⟩ ⟨hsv.1, by omega⟩
    ⟨⟨trivial, ⟨trivial, trivial⟩⟩, trivial⟩ trivial
    (shp_ev_add_mul_c hbv hiv (by omega) hih hsum) (shp_ev_var hval)
    (by dsimp only [hExprCost]; omega) hrem

/-! ##### `padZero` compiler -/

def hBuildPadZeroSide (hdrReg oldSlotPReg oldDegReg zHdrReg : ℕ) : MemStmt :=
  mSeqList
    [ hAssign dvTmp1 (eLoad (eAdd (eV zHdrReg) (eMul (eC 2) (eV dvV)))),
      hAssign dvTmp2 (eLoad (eAdd (eAdd (eV zHdrReg) (eMul (eC 2) (eV dvV))) (eC 1))),
      hAssign dvTmp3 (eV dvHeap),
      hStore (eAdd (eV hdrReg) (eMul (eC 2) (eV dvV))) (eV dvTmp3),
      hForRange dvI dvIBnd (eC 0) (eV oldDegReg)
        (hStore (eAdd (eV dvTmp3) (eV dvI))
          (eLoad (eAdd (eV oldSlotPReg) (eMul (eC 2) (eV dvI))))),
      hAssign dvTmp3 (eAdd (eV dvTmp3) (eV oldDegReg)),
      hForRange dvI dvIBnd (eC 0) (eV dvTmp2)
        (hStore (eAdd (eV dvTmp3) (eV dvI))
          (eAdd (eLoad (eAdd (eV dvTmp1) (eV dvI))) (eV dvStageN))),
      hAssign dvTmp2 (eAdd (eV dvTmp2) (eV oldDegReg)),
      hStore (eAdd (eAdd (eV hdrReg) (eMul (eC 2) (eV dvV))) (eC 1)) (eV dvTmp2),
      hAssign dvHeap (eAdd (eV dvHeap) (eV dvTmp2)) ]

def hBuildPadZeroVertBody : MemStmt :=
  mSeqList
    [ hAssign dvTmp5 (eAdd (eV dvWorkG) (eMul (eC 5) (eV dvV))),
      hAssign dvWorkH (eLoad (eV dvTmp5)),
      hAssign dvAux0 (eLoad (eAdd (eV dvTmp5) (eC 1))),
      hAssign dvTmp6 (eLoad (eAdd (eV dvTmp5) (eC 3))),
      hAssign dvTmp7 (eLoad (eAdd (eV dvTmp5) (eC 4))),
      hBuildPadZeroSide dvWorkA dvTmp6 dvWorkH dvCurOps2,
      hBuildPadZeroSide dvWorkB dvTmp7 dvAux0 dvStepLibEq ]

def hBuildPadZero : MemStmt :=
  mSeqList
    [ hAssign dvDescPtr (eV dvWorkD),
      hAssign dvCurOps2 (eV dvWorkA),
      hAssign dvStepLibEq (eV dvWorkB),
      hAssign dvTermRet (eV dvWorkC),
      hAssign dvStageM (eV dvTmpD),
      hAssign dvStageN (eLoad (eAdd (eV dvCurFg) (eC 1))),
      hAssign dvWorkG (eLoad (eAdd (eV dvCurFg) (eC 2))),
      hAssign dvWorkF (eLoad (eAdd (eV dvCurFg) (eC 3))),
      hAssign dvWorkA (eV dvHeap),
      hAssign dvWorkB (eAdd (eV dvHeap) (eMul (eC 2) (eV dvP2))),
      hAssign dvWorkC (eAdd (eV dvWorkB) (eMul (eC 2) (eV dvP2))),
      hAssign dvTmpD (eAdd (eV dvStageN) (eV dvStageM)),
      hAssign dvHeap (eAdd (eV dvWorkC) (eMul (eC 3) (eV dvTmpD))),
      hCopyWordRange (eV dvWorkF) (eV dvWorkC) (eMul (eC 3) (eV dvStageN)),
      hCopyWordRange (eV dvTermRet) (eAdd (eV dvWorkC) (eMul (eC 3) (eV dvStageN)))
        (eMul (eC 3) (eV dvStageM)),
      hForRange dvV dvVBnd (eC 0) (eV dvP2) hBuildPadZeroVertBody,
      hBuildFGFromLists,
      hAssign dvWorkB (eV dvHeap),
      hFillIdArr (eV dvWorkB) (eV dvP2),
      hAssign dvHeap (eAdd (eV dvWorkB) (eV dvP2)),
      hAssign dvWorkA (eV dvWorkD),
      hAssign dvWorkC (eV dvWorkE),
      hAssign dvWorkD (eV dvDescPtr),
      hRunUnitArcStepAndExec,
      hAssign dvCurFg (eV dvTmpFg) ]

lemma hBuildPadZeroSide_allSlotsLt (w : ℕ) (hdrReg oldSlotPReg oldDegReg zHdrReg : ℕ)
    (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w)
    (hh : 32 ≤ hdrReg ∧ hdrReg < 2 ^ w) (ho : 32 ≤ oldSlotPReg ∧ oldSlotPReg < 2 ^ w)
    (hd : 32 ≤ oldDegReg ∧ oldDegReg < 2 ^ w) (hz : 32 ≤ zHdrReg ∧ zHdrReg < 2 ^ w) :
    (hBuildPadZeroSide hdrReg oldSlotPReg oldDegReg zHdrReg).AllSlotsLt (2 ^ w) := by
  have hvV : (eV dvV).VarsIn 32 (2 ^ w) := shp_vi h294 (by decide)
  have hvI : (eV dvI).VarsIn 32 (2 ^ w) := shp_vi h294 (by decide)
  have hvT2 : (eV dvTmp2).VarsIn 32 (2 ^ w) := shp_vi h294 (by decide)
  have hvT3 : (eV dvTmp3).VarsIn 32 (2 ^ w) := shp_vi h294 (by decide)
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hAssign_allSlotsLt w dvTmp1 _ (lt_of_lt_of_le (by decide) h294) h32
      (by simp [HExpr.depth]) ⟨hz, ⟨trivial, hvV⟩⟩
  · exact hAssign_allSlotsLt w dvTmp2 _ (lt_of_lt_of_le (by decide) h294) h32
      (by simp [HExpr.depth]) ⟨⟨hz, ⟨trivial, hvV⟩⟩, trivial⟩
  · exact shp_assign_slt h32 h294 (by decide) (by decide) (by decide)
  · exact hStore_allSlotsLt w _ _ h32 (by simp [HExpr.depth]) (by decide)
      ⟨hh, ⟨trivial, hvV⟩⟩ hvT3
  · refine hForRange_allSlotsLt w dvI dvIBnd _ _ _ h32 hvI
      (lt_of_lt_of_le (by decide) h294) (by decide) (by simp [HExpr.depth]) trivial hd ?_
    exact hStore_allSlotsLt w _ _ h32 (by decide) (by simp [HExpr.depth])
      ⟨hvT3, hvI⟩ ⟨ho, ⟨trivial, hvI⟩⟩
  · exact hAssign_allSlotsLt w dvTmp3 _ (lt_of_lt_of_le (by decide) h294) h32
      (by simp [HExpr.depth]) ⟨hvT3, hd⟩
  · refine hForRange_allSlotsLt w dvI dvIBnd _ _ _ h32 hvI
      (lt_of_lt_of_le (by decide) h294) (by decide) (by decide) trivial hvT2 ?_
    exact shp_store_slt h32 h294 (by decide) (by decide) (by decide) (by decide)
  · exact hAssign_allSlotsLt w dvTmp2 _ (lt_of_lt_of_le (by decide) h294) h32
      (by simp [HExpr.depth]) ⟨hvT2, hd⟩
  · exact hStore_allSlotsLt w _ _ h32 (by simp [HExpr.depth]) (by decide)
      ⟨⟨hh, ⟨trivial, hvV⟩⟩, trivial⟩ hvT2
  · exact shp_assign_slt h32 h294 (by decide) (by decide) (by decide)

lemma hBuildPadZeroSide_maxConst {Bnd : ℕ} (hdrReg oldSlotPReg oldDegReg zHdrReg : ℕ)
    (h2 : 2 < Bnd) :
    (hBuildPadZeroSide hdrReg oldSlotPReg oldDegReg zHdrReg).maxConst < Bnd := by
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [hForRange_maxConst, hAssign_maxConst, hStore_maxConst, HExpr.maxConst, max_lt_iff]
    repeat' (first | apply And.intro | omega)

lemma hBuildPadZeroSide_noStoreOut (hdrReg oldSlotPReg oldDegReg zHdrReg : ℕ) :
    (hBuildPadZeroSide hdrReg oldSlotPReg oldDegReg zHdrReg).NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try exact hAssign_noStoreOut _ _
  all_goals try exact hStore_noStoreOut _ _
  all_goals exact hForRange_noStoreOut _ _ _ _ (hStore_noStoreOut _ _)

private lemma shp_vertBody_noStoreOut : hBuildPadZeroVertBody.NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun t ht => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try exact hAssign_noStoreOut _ _
  all_goals exact hBuildPadZeroSide_noStoreOut _ _ _ _

lemma hBuildPadZero_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w) :
    hBuildPadZero.AllSlotsLt (2 ^ w) := by
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try exact shp_assign_slt h32 h294 (by decide) (by decide) (by decide)
  · exact hCopyWordRange_allSlotsLt w _ _ _ h32 h294 (by decide) (by decide) (by decide)
      (shp_vi h294 (by decide)) (shp_vi h294 (by decide)) (shp_vi h294 (by decide))
  · exact hCopyWordRange_allSlotsLt w _ _ _ h32 h294 (by decide) (by decide) (by decide)
      (shp_vi h294 (by decide)) (shp_vi h294 (by decide)) (shp_vi h294 (by decide))
  · refine hForRange_allSlotsLt w dvV dvVBnd _ _ _ h32 (shp_srg h294 (by decide))
      (lt_of_lt_of_le (by decide) h294) (by decide) (by decide) trivial
      (shp_vi h294 (by decide)) ?_
    refine hAllSlotsLt_mSeqList _ fun t ht => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact shp_assign_slt h32 h294 (by decide) (by decide) (by decide)
    · exact hBuildPadZeroSide_allSlotsLt w dvWorkA dvTmp6 dvWorkH dvCurOps2 h32 h294
        (shp_srg h294 (by decide)) (shp_srg h294 (by decide)) (shp_srg h294 (by decide))
        (shp_srg h294 (by decide))
    · exact hBuildPadZeroSide_allSlotsLt w dvWorkB dvTmp7 dvAux0 dvStepLibEq h32 h294
        (shp_srg h294 (by decide)) (shp_srg h294 (by decide)) (shp_srg h294 (by decide))
        (shp_srg h294 (by decide))
  · exact hBuildFGFromLists_allSlotsLt w h32 h294
  · exact hFillIdArr_allSlotsLt w _ _ h32 h294 (by decide) (by decide)
      (shp_vi h294 (by decide)) (shp_vi h294 (by decide))
  · exact hRunUnitArcStepAndExec_allSlotsLt w h32 h294

lemma hBuildPadZero_maxConst {Bnd : ℕ} (h8 : 8 ≤ Bnd) :
    hBuildPadZero.maxConst < Bnd := by
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try
      rw [hAssign_maxConst]
      simp only [HExpr.maxConst, max_lt_iff]
      repeat' (first | apply And.intro | omega)
  · exact hCopyWordRange_maxConst (by omega) (by simp [HExpr.maxConst]; omega)
      (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
  · exact hCopyWordRange_maxConst (by omega) (by simp [HExpr.maxConst]; omega)
      (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
  · rw [hForRange_maxConst]
    refine max_lt (by simp [HExpr.maxConst]; omega)
      (max_lt (by simp [HExpr.maxConst]; omega) (max_lt (by omega) ?_))
    refine mSeqList_maxConst_lt _ (by omega) fun t ht => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      try
        rw [hAssign_maxConst]
        simp only [HExpr.maxConst, max_lt_iff]
        repeat' (first | apply And.intro | omega)
    all_goals exact hBuildPadZeroSide_maxConst _ _ _ _ (by omega)
  · exact hBuildFGFromLists_maxConst (by omega)
  · exact hFillIdArr_maxConst (by omega) (by simp [HExpr.maxConst]; omega)
      (by simp [HExpr.maxConst]; omega)
  · exact hRunUnitArcStepAndExec_maxConst h8

lemma hBuildPadZero_noStoreOut : hBuildPadZero.NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try exact hAssign_noStoreOut _ _
  · exact hCopyWordRange_noStoreOut _ _ _
  · exact hCopyWordRange_noStoreOut _ _ _
  · exact hForRange_noStoreOut _ _ _ _ shp_vertBody_noStoreOut
  · exact hBuildFGFromLists_noStoreOut
  · exact hFillIdArr_noStoreOut _ _
  · exact hRunUnitArcStepAndExec_noStoreOut

def padZeroSideCost (maxOldDeg maxZDeg w : ℕ) : ℕ :=
  1800 + 300 * w + maxOldDeg * (100 * w + 700) + maxZDeg * (100 * w + 700)

def padZeroSideClobs : List ℕ :=
  [dvTmp1, dvTmp2, dvTmp3, dvI, dvIBnd, dvHeap]

private lemma shp_side_loop1 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (oldSlotPReg oldDegReg : ℕ)
    (ho : 32 ≤ oldSlotPReg ∧ oldSlotPReg < 300) (hd : 32 ≤ oldDegReg ∧ oldDegReg < 300)
    (hnO : oldSlotPReg ∉ [dvI, dvIBnd]) (hnD : oldDegReg ∉ [dvI, dvIBnd])
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (listPtr oldSlotP oldDeg : ℕ) (oldIdx : Fin oldDeg → ℕ)
    (hOld : ∀ j : Fin oldDeg, wm (oldSlotP + 2 * j.val) = oldIdx j)
    (h32_op : 0 < oldDeg → 300 ≤ oldSlotP) (hOp_w : 0 < oldDeg → oldSlotP + 2 * oldDeg < 2 ^ w)
    (hOpDisj : 0 < oldDeg → oldSlotP + 2 * oldDeg ≤ listPtr)
    (h32_list : 300 ≤ listPtr) (hList_w : listPtr + oldDeg < 2 ^ w)
    (hOld_half : oldDeg < 2 ^ (w - 1))
    (hT3 : wm dvTmp3 = listPtr) (hOP : wm oldSlotPReg = oldSlotP) (hOD : wm oldDegReg = oldDeg)
    {rem : ℕ} (hrem : 126 + oldDeg * (100 * w + 700) ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (hForRange dvI dvIBnd (eC 0) (eV oldDegReg)
          (hStore (eAdd (eV dvTmp3) (eV dvI))
            (eLoad (eAdd (eV oldSlotPReg) (eMul (eC 2) (eV dvI)))))) wm om rem =
        some (wm', om, rem') ∧
      rem - (126 + oldDeg * (100 * w + 700)) ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      (∀ j : Fin oldDeg, wm' (listPtr + j.val) = oldIdx j) ∧
      (∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd] →
        (x < listPtr ∨ listPtr + oldDeg ≤ x) → wm' x = wm x) := by
  obtain ⟨hw1, _, h512, _⟩ := shp_w9 hw
  have h294 : 294 ≤ 2 ^ w := by omega
  let body := hStore (eAdd (eV dvTmp3) (eV dvI))
    (eLoad (eAdd (eV oldSlotPReg) (eMul (eC 2) (eV dvI))))
  let stepC := 100 * w + 526
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun n w0 =>
    n ≤ oldDeg ∧ w0 dvIBnd = oldDeg ∧ w0 dvI = oldDeg - n ∧
    w0 dvTmp3 = listPtr ∧ w0 oldSlotPReg = oldSlotP ∧
    (∀ j : Fin oldDeg, j.val < oldDeg - n → w0 (listPtr + j.val) = oldIdx j) ∧
    (∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd] → (x < listPtr ∨ listPtr + (oldDeg - n) ≤ x) → w0 x = wm x)
  have hcost_eq : (hExprCost w (eC 0) + 24) + (hExprCost w (eV oldDegReg) + 24) +
      ((oldDeg - 0) * (stepC + 174) + 36) = 126 + oldDeg * (100 * w + 700) := by
    dsimp only [hExprCost, stepC]
    rw [Nat.sub_zero, show 100 * w + 526 + 174 = 100 * w + 700 by omega]; omega
  obtain ⟨w', om', r', he, hr, hInv⟩ := evalMemStmt_hForRange_run (R := R) (A := A) (u := u)
    (Dc := Dc) hw1 dvI dvIBnd (shp_srg h294 (by decide)) (shp_srg h294 (by decide)) (by decide)
    (eC 0) (eV oldDegReg) body stepC (by decide) (by simp [HExpr.depth]) trivial ⟨hd.1, by omega⟩
    wm om rem 0 oldDeg hwm trivial (evalHExpr_const (by omega))
    (fun w1 hw1' => ⟨trivial, shp_ev_var
      ((hw1' oldDegReg hd.1 (shp_ne_of_not_mem (by decide) hnD)).trans hOD)⟩)
    (Nat.zero_le _) (by omega) Inv
    (fun n wA wB heq ⟨hn, hb, hi, ht3, hop, hj, hf⟩ =>
      ⟨hn, (heq dvIBnd (by decide)).symm.trans hb, (heq dvI (by decide)).symm.trans hi,
        (heq dvTmp3 (by decide)).symm.trans ht3, (heq oldSlotPReg ho.1).symm.trans hop,
        fun j hjl => (heq _ (by omega)).symm.trans (hj j hjl),
        fun x hx hn' r0 => (heq x hx).symm.trans (hf x hx hn' r0)⟩)
    (fun w0 hw0 => ⟨le_rfl,
      (hw0 dvIBnd (by decide)).trans (by simp),
      (hw0 dvI (by decide)).trans (by
        rw [Function.update_of_ne (by decide), Function.update_self]; omega),
      (hw0 dvTmp3 (by decide)).trans (by
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hT3),
      (hw0 oldSlotPReg ho.1).trans (by
        rw [Function.update_of_ne (shp_ne_of_not_mem (by decide) hnO),
          Function.update_of_ne (shp_ne_of_not_mem (by decide) hnO)]; exact hOP),
      fun j hjl => by omega,
      fun x hx hn' _ => by
        rw [hw0 x hx, Function.update_of_ne (shp_ne_of_not_mem (by decide) hn'),
          Function.update_of_ne (shp_ne_of_not_mem (by decide) hn')]⟩)
    (fun _ _ ⟨hn, hb, hi, _⟩ => ⟨hb, hi, fun _ => by omega⟩)
    (fun n w0 om0 rem0 hn ⟨hn_le, hb, hi, ht3, hop, hj, hf⟩ hw0 hrem0 => by
      let m := oldDeg - n
      have hm_lt : m < oldDeg := by omega
      have hpos : 0 < oldDeg := by omega
      have h32o := h32_op hpos; have hoW := hOp_w hpos; have hoD := hOpDisj hpos
      have hea := shp_ev_add_v (w := w) (R := R) (A := A) (Dc := Dc) ht3 hi (by omega)
      have hev_a := shp_ev_add_mul (w := w) (R := R) (A := A) (Dc := Dc) hop hi
        (c := 2) (by omega) (by omega) (by omega)
      have h0_op : w0 (oldSlotP + 2 * m) = oldIdx ⟨m, hm_lt⟩ :=
        (hf _ (by omega) (shp_not_mem_300 (by decide) (by omega)) (Or.inl (by omega))).trans
          (hOld ⟨m, hm_lt⟩)
      obtain ⟨wA, rA, heA, hrA, _, hvA, hfA⟩ := shp_store R A u Dc hw1
        (eAdd (eV dvTmp3) (eV dvI)) (eLoad (eAdd (eV oldSlotPReg) (eMul (eC 2) (eV dvI))))
        stepC om0 rem0 hw0 (by decide) (by simp [HExpr.depth]) (shp_vi h294 (by decide))
        ⟨⟨ho.1, by omega⟩, ⟨trivial, shp_vi h294 (by decide)⟩⟩
        ⟨trivial, trivial⟩ ⟨⟨trivial, ⟨trivial, trivial⟩⟩, oldSlotP + 2 * m, hev_a, by omega⟩
        hea ((evalHExpr_load hev_a).trans (congrArg some h0_op))
        (by dsimp only [hExprCost, stepC]; omega) hrem0
      have hne_reg : ∀ s, s < 300 → s ≠ listPtr + m := fun s hs => by omega
      have hA_i : wA dvI = w0 dvI := hfA dvI (by decide) (hne_reg _ (by decide))
      have hA_b : wA dvIBnd = w0 dvIBnd := hfA dvIBnd (by decide) (hne_reg _ (by decide))
      have hm_eq : oldDeg - (n - 1) = m + 1 := by omega
      refine ⟨wA, om0, rA, heA, hrA, hA_i, hA_b, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Function.update_of_ne (by decide), hA_b, hb]
      · rw [Function.update_self, hi, hm_eq]
      · rw [Function.update_of_ne (by decide), hfA dvTmp3 (by decide) (hne_reg _ (by decide)), ht3]
      · rw [Function.update_of_ne (shp_ne_of_not_mem (by decide) hnO),
          hfA oldSlotPReg ho.1 (hne_reg _ ho.2), hop]
      · intro j hjl
        rw [hm_eq] at hjl
        rw [Function.update_of_ne (shp_ne_300 (by decide) (by omega))]
        by_cases hlt : j.val < m
        · exact (hfA _ (by omega) (by omega)).trans (hj j hlt)
        · have jeq : j = ⟨m, hm_lt⟩ := Fin.ext (by dsimp only; omega)
          subst jeq; exact hvA
      · intro x hx hn' r0
        rw [hm_eq] at r0
        rw [Function.update_of_ne (shp_ne_of_not_mem (by decide) hn')]
        exact (hfA x hx (by omega)).trans (hf x hx hn' (by omega)))
    (by rw [hcost_eq]; exact hrem)
  have hom : om' = om := evalMemStmt_hForRange_om_eq hw1 (hStore_noStoreOut _ _) he
  rw [hom] at he
  rw [hcost_eq] at hr
  have hw' := (evalMemStmt_props w R A u Dc hw1 rem _ wm om w' om r' he hwm).2
  obtain ⟨_, _, _, _, _, hj, hf⟩ := hInv
  exact ⟨w', r', he, hr, hw', fun j => hj j (by simp),
    fun x hx hn' r0 => hf x hx hn' (by simpa using r0)⟩

private lemma shp_side_loop2 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (dstPtr zListP zDeg numA : ℕ) (zIdx : Fin zDeg → ℕ)
    (hZ : ∀ j : Fin zDeg, wm (zListP + j.val) = zIdx j)
    (h32_zl : 0 < zDeg → 300 ≤ zListP) (hZl_w : 0 < zDeg → zListP + zDeg < 2 ^ w)
    (hZlDisj : 0 < zDeg → zListP + zDeg ≤ dstPtr)
    (h32_dst : 300 ≤ dstPtr) (hDst_w : dstPtr + zDeg < 2 ^ w)
    (hSum_w : ∀ j : Fin zDeg, zIdx j + numA < 2 ^ w)
    (hT1 : wm dvTmp1 = zListP) (hT2 : wm dvTmp2 = zDeg)
    (hT3 : wm dvTmp3 = dstPtr) (hSN : wm dvStageN = numA)
    {rem : ℕ} (hrem : 126 + zDeg * (100 * w + 700) ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (hForRange dvI dvIBnd (eC 0) (eV dvTmp2)
          (hStore (eAdd (eV dvTmp3) (eV dvI))
            (eAdd (eLoad (eAdd (eV dvTmp1) (eV dvI))) (eV dvStageN)))) wm om rem =
        some (wm', om, rem') ∧
      rem - (126 + zDeg * (100 * w + 700)) ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      (∀ j : Fin zDeg, wm' (dstPtr + j.val) = zIdx j + numA) ∧
      (∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd] →
        (x < dstPtr ∨ dstPtr + zDeg ≤ x) → wm' x = wm x) := by
  obtain ⟨hw1, _, h512, _⟩ := shp_w9 hw
  have h294 : 294 ≤ 2 ^ w := by omega
  let body := hStore (eAdd (eV dvTmp3) (eV dvI))
    (eAdd (eLoad (eAdd (eV dvTmp1) (eV dvI))) (eV dvStageN))
  let stepC := 100 * w + 526
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun n w0 =>
    n ≤ zDeg ∧ w0 dvIBnd = zDeg ∧ w0 dvI = zDeg - n ∧
    w0 dvTmp3 = dstPtr ∧ w0 dvTmp1 = zListP ∧ w0 dvStageN = numA ∧
    (∀ j : Fin zDeg, j.val < zDeg - n → w0 (dstPtr + j.val) = zIdx j + numA) ∧
    (∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd] → (x < dstPtr ∨ dstPtr + (zDeg - n) ≤ x) → w0 x = wm x)
  have hcost_eq : (hExprCost w (eC 0) + 24) + (hExprCost w (eV dvTmp2) + 24) +
      ((zDeg - 0) * (stepC + 174) + 36) = 126 + zDeg * (100 * w + 700) := by
    dsimp only [hExprCost, stepC]
    rw [Nat.sub_zero, show 100 * w + 526 + 174 = 100 * w + 700 by omega]; omega
  obtain ⟨w', om', r', he, hr, hInv⟩ := evalMemStmt_hForRange_run (R := R) (A := A) (u := u)
    (Dc := Dc) hw1 dvI dvIBnd (shp_srg h294 (by decide)) (shp_srg h294 (by decide)) (by decide)
    (eC 0) (eV dvTmp2) body stepC (by decide) (by decide) trivial (shp_vi h294 (by decide))
    wm om rem 0 zDeg hwm trivial (evalHExpr_const (by omega))
    (fun w1 hw1' => ⟨trivial, shp_ev_var ((hw1' dvTmp2 (by decide) (by decide)).trans hT2)⟩)
    (Nat.zero_le _) (by omega) Inv
    (fun n wA wB heq ⟨hn, hb, hi, ht3, ht1, hsn, hj, hf⟩ =>
      ⟨hn, (heq dvIBnd (by decide)).symm.trans hb, (heq dvI (by decide)).symm.trans hi,
        (heq dvTmp3 (by decide)).symm.trans ht3, (heq dvTmp1 (by decide)).symm.trans ht1,
        (heq dvStageN (by decide)).symm.trans hsn,
        fun j hjl => (heq _ (by omega)).symm.trans (hj j hjl),
        fun x hx hn' r0 => (heq x hx).symm.trans (hf x hx hn' r0)⟩)
    (fun w0 hw0 => ⟨le_rfl,
      (hw0 dvIBnd (by decide)).trans (by simp),
      (hw0 dvI (by decide)).trans (by
        rw [Function.update_of_ne (by decide), Function.update_self]; omega),
      (hw0 dvTmp3 (by decide)).trans (by
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hT3),
      (hw0 dvTmp1 (by decide)).trans (by
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hT1),
      (hw0 dvStageN (by decide)).trans (by
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hSN),
      fun j hjl => by omega,
      fun x hx hn' _ => by
        rw [hw0 x hx, Function.update_of_ne (shp_ne_of_not_mem (by decide) hn'),
          Function.update_of_ne (shp_ne_of_not_mem (by decide) hn')]⟩)
    (fun _ _ ⟨hn, hb, hi, _⟩ => ⟨hb, hi, fun _ => by omega⟩)
    (fun n w0 om0 rem0 hn ⟨hn_le, hb, hi, ht3, ht1, hsn, hj, hf⟩ hw0 hrem0 => by
      let m := zDeg - n
      have hm_lt : m < zDeg := by omega
      have hpos : 0 < zDeg := by omega
      have h32z := h32_zl hpos; have hzW := hZl_w hpos; have hzD := hZlDisj hpos
      have hea := shp_ev_add_v (w := w) (R := R) (A := A) (Dc := Dc) ht3 hi (by omega)
      have hez := shp_ev_add_v (w := w) (R := R) (A := A) (Dc := Dc) ht1 hi (by omega)
      have h0_z : w0 (zListP + m) = zIdx ⟨m, hm_lt⟩ :=
        (hf _ (by omega) (shp_not_mem_300 (by decide) (by omega)) (Or.inl (by omega))).trans
          (hZ ⟨m, hm_lt⟩)
      have hev := evalHExpr_add ((evalHExpr_load hez).trans (congrArg some h0_z))
        (shp_ev_var hsn) (hSum_w ⟨m, hm_lt⟩)
      obtain ⟨wA, rA, heA, hrA, _, hvA, hfA⟩ := shp_store R A u Dc hw1
        (eAdd (eV dvTmp3) (eV dvI))
        (eAdd (eLoad (eAdd (eV dvTmp1) (eV dvI))) (eV dvStageN))
        stepC om0 rem0 hw0 (by decide) (by decide)
        (shp_vi h294 (by decide)) (shp_vi h294 (by decide))
        ⟨trivial, trivial⟩ ⟨⟨⟨trivial, trivial⟩, zListP + m, hez, by omega⟩, trivial⟩
        hea hev (by dsimp only [hExprCost, stepC]; omega) hrem0
      have hne_reg : ∀ s, s < 300 → s ≠ dstPtr + m := fun s hs => by omega
      have hA_i : wA dvI = w0 dvI := hfA dvI (by decide) (hne_reg _ (by decide))
      have hA_b : wA dvIBnd = w0 dvIBnd := hfA dvIBnd (by decide) (hne_reg _ (by decide))
      have hm_eq : zDeg - (n - 1) = m + 1 := by omega
      refine ⟨wA, om0, rA, heA, hrA, hA_i, hA_b, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Function.update_of_ne (by decide), hA_b, hb]
      · rw [Function.update_self, hi, hm_eq]
      · rw [Function.update_of_ne (by decide), hfA dvTmp3 (by decide) (hne_reg _ (by decide)), ht3]
      · rw [Function.update_of_ne (by decide), hfA dvTmp1 (by decide) (hne_reg _ (by decide)), ht1]
      · rw [Function.update_of_ne (by decide),
          hfA dvStageN (by decide) (hne_reg _ (by decide)), hsn]
      · intro j hjl
        rw [hm_eq] at hjl
        rw [Function.update_of_ne (shp_ne_300 (by decide) (by omega))]
        by_cases hlt : j.val < m
        · exact (hfA _ (by omega) (by omega)).trans (hj j hlt)
        · have jeq : j = ⟨m, hm_lt⟩ := Fin.ext (by dsimp only; omega)
          subst jeq; exact hvA
      · intro x hx hn' r0
        rw [hm_eq] at r0
        rw [Function.update_of_ne (shp_ne_of_not_mem (by decide) hn')]
        exact (hfA x hx (by omega)).trans (hf x hx hn' (by omega)))
    (by rw [hcost_eq]; exact hrem)
  have hom : om' = om := evalMemStmt_hForRange_om_eq hw1 (hStore_noStoreOut _ _) he
  rw [hom] at he
  rw [hcost_eq] at hr
  have hw' := (evalMemStmt_props w R A u Dc hw1 rem _ wm om w' om r' he hwm).2
  obtain ⟨_, _, _, _, _, _, hj, hf⟩ := hInv
  exact ⟨w', r', he, hr, hw', fun j => hj j (by simp),
    fun x hx hn' r0 => hf x hx hn' (by simpa using r0)⟩

lemma evalMemStmt_hBuildPadZeroSide {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (hdrReg oldSlotPReg oldDegReg zHdrReg : ℕ)
    (hh : 32 ≤ hdrReg ∧ hdrReg < 300) (ho : 32 ≤ oldSlotPReg ∧ oldSlotPReg < 300)
    (hd : 32 ≤ oldDegReg ∧ oldDegReg < 300) (hz : 32 ≤ zHdrReg ∧ zHdrReg < 2 ^ w)
    (hnHdr : hdrReg ∉ padZeroSideClobs) (hnOldP : oldSlotPReg ∉ padZeroSideClobs)
    (hnOldD : oldDegReg ∉ padZeroSideClobs) (hnZ : zHdrReg ∉ padZeroSideClobs)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (hdrPtr v numV numA listPtr oldSlotP oldDeg zHdrP zListP zDeg maxOldDeg maxZDeg : ℕ)
    (oldIdx : Fin oldDeg → ℕ) (zIdx : Fin zDeg → ℕ)
    (hOld : ∀ j : Fin oldDeg, wm (oldSlotP + 2 * j.val) = oldIdx j)
    (hZHdr : wm (zHdrP + 2 * v) = zListP ∧ wm (zHdrP + 2 * v + 1) = zDeg)
    (hZ : ∀ j : Fin zDeg, wm (zListP + j.val) = zIdx j)
    (h32_hdr : 300 ≤ hdrPtr) (hHdr_lt : v < numV) (hHdr_w : hdrPtr + 2 * numV < 2 ^ w)
    (h32_op : 0 < oldDeg → 300 ≤ oldSlotP) (hOp_w : 0 < oldDeg → oldSlotP + 2 * oldDeg < 2 ^ w)
    (h32_zh : 300 ≤ zHdrP) (hZh_w : zHdrP + 2 * numV < 2 ^ w)
    (h32_zl : 0 < zDeg → 300 ≤ zListP) (hZl_w : 0 < zDeg → zListP + zDeg < 2 ^ w)
    (h32_list : 300 ≤ listPtr) (hList_w : listPtr + oldDeg + zDeg < 2 ^ w)
    (hSum_w : ∀ j : Fin zDeg, zIdx j + numA < 2 ^ w)
    (hHdrDisjOp : 0 < oldDeg → hdrPtr + 2 * numV ≤ oldSlotP ∨ oldSlotP + 2 * oldDeg ≤ hdrPtr)
    (_hHdrDisjZh : hdrPtr + 2 * numV ≤ zHdrP ∨ zHdrP + 2 * numV ≤ hdrPtr)
    (hHdrDisjZl : 0 < zDeg → hdrPtr + 2 * numV ≤ zListP ∨ zListP + zDeg ≤ hdrPtr)
    (hHdrDisjList : hdrPtr + 2 * numV ≤ listPtr)
    (hOpDisjList : 0 < oldDeg → oldSlotP + 2 * oldDeg ≤ listPtr)
    (hZlDisjList : 0 < zDeg → zListP + zDeg ≤ listPtr)
    (hOldLe : oldDeg ≤ maxOldDeg) (hZLe : zDeg ≤ maxZDeg)
    (hMaxOld_half : maxOldDeg < 2 ^ (w - 1)) (hNumV_half : numV < 2 ^ (w - 1))
    (hHdr : wm hdrReg = hdrPtr) (hV : wm dvV = v) (hSN : wm dvStageN = numA)
    (hOPR : wm oldSlotPReg = oldSlotP) (hODR : wm oldDegReg = oldDeg)
    (hZHR : wm zHdrReg = zHdrP) (hHp : wm dvHeap = listPtr)
    {rem : ℕ} (hrem : padZeroSideCost maxOldDeg maxZDeg w ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hBuildPadZeroSide hdrReg oldSlotPReg oldDegReg zHdrReg) wm om rem =
        some (wm', om, rem') ∧
      rem - padZeroSideCost maxOldDeg maxZDeg w ≤ rem' ∧
      wm' dvHeap = listPtr + oldDeg + zDeg ∧
      wm' (hdrPtr + 2 * v) = listPtr ∧
      wm' (hdrPtr + 2 * v + 1) = oldDeg + zDeg ∧
      (∀ j : Fin oldDeg, wm' (listPtr + j.val) = oldIdx j) ∧
      (∀ j : Fin zDeg, wm' (listPtr + oldDeg + j.val) = zIdx j + numA) ∧
      (∀ x, 32 ≤ x → x ∉ padZeroSideClobs →
        (x < hdrPtr + 2 * v ∨ hdrPtr + 2 * v + 2 ≤ x) →
        (x < listPtr ∨ listPtr + oldDeg + zDeg ≤ x) → wm' x = wm x) := by
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have hv_half : v < 2 ^ (w - 1) := lt_trans hHdr_lt hNumV_half
  have h300_h0 : 300 ≤ hdrPtr + 2 * v := shp_ge_add h32_hdr _
  have h300_h1 : 300 ≤ hdrPtr + 2 * v + 1 := shp_ge_add h300_h0 1
  have h300_z0 : 300 ≤ zHdrP + 2 * v := shp_ge_add h32_zh _
  have h300_z1 : 300 ≤ zHdrP + 2 * v + 1 := shp_ge_add h300_z0 1
  have h300_lo : 300 ≤ listPtr + oldDeg := shp_ge_add h32_list _
  have hh0_lt : hdrPtr + 2 * v < hdrPtr + 2 * numV := shp_idx0_lt hHdr_lt (by decide) le_rfl
  have hh1_lt : hdrPtr + 2 * v + 1 < hdrPtr + 2 * numV := shp_idx_lt hHdr_lt (by decide) le_rfl
  have hh0_w : hdrPtr + 2 * v < 2 ^ w := lt_trans hh0_lt hHdr_w
  have hh1_w : hdrPtr + 2 * v + 1 < 2 ^ w := lt_trans hh1_lt hHdr_w
  have hz0_w : zHdrP + 2 * v < 2 ^ w := shp_idx0_lt hHdr_lt (by decide) (le_of_lt hZh_w)
  have hz1_w : zHdrP + 2 * v + 1 < 2 ^ w := shp_idx_lt hHdr_lt (by decide) (le_of_lt hZh_w)
  have hh0_lt_list : hdrPtr + 2 * v < listPtr := lt_of_lt_of_le hh0_lt hHdrDisjList
  have hh1_lt_list : hdrPtr + 2 * v + 1 < listPtr := lt_of_lt_of_le hh1_lt hHdrDisjList
  have hlo_w : listPtr + oldDeg < 2 ^ w := shp_lt_add_l hList_w
  let cO := oldDeg * (100 * w + 700)
  let cZ := zDeg * (100 * w + 700)
  have htot : (66 * w + 234) + ((66 * w + 294) + (48 + ((66 * w + 234) +
      ((126 + cO) + (114 + ((126 + cZ) + (114 + ((66 * w + 294) + 114)))))))) ≤
      padZeroSideCost maxOldDeg maxZDeg w :=
    shp_side_cost_le w cO cZ _ _ (Nat.mul_le_mul_right _ hOldLe) (Nat.mul_le_mul_right _ hZLe)
  have hb0 := le_trans htot hrem
  obtain ⟨w1, r1, he1, hr1, hw1_lt, hv1, hf1⟩ := shp_a_load_add_mul R A u Dc hw dvTmp1 zHdrReg 2
    dvV hz (by decide) (by decide) om rem hwm hZHR hV hv_half (shp_32_300 h300_z0) hz0_w hZHdr.1
    (le_trans (Nat.le_add_right _ _) hb0)
  have hb1 := shp_rem_step hb0 hr1
  have h1_zh := (hf1 zHdrReg hz.1 (shp_ne_of_not_mem (by decide) hnZ)).trans hZHR
  have h1_v := (hf1 dvV (by decide) (by decide)).trans hV
  have h1_z1 := (hf1 (zHdrP + 2 * v + 1) (shp_32_300 h300_z1)
    (shp_ne_300 (by decide) h300_z1)).trans hZHdr.2
  obtain ⟨w2, r2, he2, hr2, hw2_lt, hv2, hf2⟩ := shp_a_load_add_mul_c R A u Dc hw dvTmp2 zHdrReg
    2 dvV 1 hz (by decide) (by decide) om r1 hw1_lt h1_zh h1_v hv_half (shp_32_300 h300_z1) hz1_w
    h1_z1 (le_trans (Nat.le_add_right _ _) hb1)
  have hb2 := shp_rem_step hb1 hr2
  have hfr02 : ∀ a, 32 ≤ a → a ∉ [dvTmp1, dvTmp2] → w2 a = wm a := fun a ha hn =>
    (hf2 a ha (shp_ne_of_not_mem (by decide) hn)).trans
      (hf1 a ha (shp_ne_of_not_mem (by decide) hn))
  obtain ⟨w3, r3, he3, hr3, hw3_lt, hv3, hf3⟩ := shp_a_var R A u Dc hw dvTmp3 dvHeap (by decide)
    om r2 hw2_lt ((hfr02 dvHeap (by decide) (by decide)).trans hHp)
    (le_trans (Nat.le_add_right _ _) hb2)
  have hb3 := shp_rem_step hb2 hr3
  have hfr03 : ∀ a, 32 ≤ a → a ∉ [dvTmp1, dvTmp2, dvTmp3] → w3 a = wm a := fun a ha hn =>
    (hf3 a ha (shp_ne_of_not_mem (by decide) hn)).trans
      (hfr02 a ha (shp_not_mem_sub (by decide) hn))
  obtain ⟨w4, r4, he4, hr4, hw4_lt, hv4, hf4⟩ := shp_s_add_mul_v R A u Dc hw hdrReg 2 dvV dvTmp3
    hh (by decide) (by decide) (by decide) om r3 hw3_lt
    ((hfr03 hdrReg hh.1 (shp_not_mem_sub (by decide) hnHdr)).trans hHdr)
    ((hfr03 dvV (by decide) (by decide)).trans hV) hv3 hv_half hh0_w
    (le_trans (Nat.le_add_right _ _) hb3)
  have hb4 := shp_rem_step hb3 hr4
  have hfr04 : ∀ a, 32 ≤ a → a ∉ [dvTmp1, dvTmp2, dvTmp3] → a ≠ hdrPtr + 2 * v → w4 a = wm a :=
    fun a ha hn hne => (hf4 a ha hne).trans (hfr03 a ha hn)
  have h4_t3 : w4 dvTmp3 = listPtr :=
    (hf4 dvTmp3 (by decide) (shp_ne_300 (by decide) h300_h0).symm).trans hv3
  have h4_op : w4 oldSlotPReg = oldSlotP :=
    (hfr04 oldSlotPReg ho.1 (shp_not_mem_sub (by decide) hnOldP)
      (shp_ne_300 ho.2 h300_h0).symm).trans hOPR
  have h4_od : w4 oldDegReg = oldDeg :=
    (hfr04 oldDegReg hd.1 (shp_not_mem_sub (by decide) hnOldD)
      (shp_ne_300 hd.2 h300_h0).symm).trans hODR
  obtain ⟨w5, r5, he5, hr5, hw5_lt, h5_j, h5_f⟩ := shp_side_loop1 (R := R) (A := A) (u := u)
    (Dc := Dc) (om := om) (rem := r4) hw oldSlotPReg oldDegReg ho hd
    (shp_not_mem_sub (by decide) hnOldP) (shp_not_mem_sub (by decide) hnOldD) hw4_lt
    listPtr oldSlotP oldDeg oldIdx
    (fun j => by
      have hpos : 0 < oldDeg := Nat.zero_lt_of_lt j.isLt
      have hx300 : 300 ≤ oldSlotP + 2 * j.val := shp_ge_add (h32_op hpos) _
      exact (hfr04 _ (shp_32_300 hx300) (shp_not_mem_300 (by decide) hx300)
        (shp_disj_ne (hHdrDisjOp hpos) (Nat.le_add_right _ _)
          (shp_idx0_lt j.isLt (by decide) le_rfl) (Nat.le_add_right _ _) hh0_lt)).trans (hOld j))
    h32_op hOp_w hOpDisjList h32_list hlo_w (lt_of_le_of_lt hOldLe hMaxOld_half)
    h4_t3 h4_op h4_od (le_trans (Nat.le_add_right _ _) hb4)
  have hb5 := shp_rem_step hb4 hr5
  have h5_t3 : w5 dvTmp3 = listPtr :=
    (h5_f dvTmp3 (by decide) (by decide) (Or.inl (shp_lt_300 (by decide) h32_list))).trans h4_t3
  have h5_od : w5 oldDegReg = oldDeg :=
    (h5_f oldDegReg hd.1 (shp_not_mem_sub (by decide) hnOldD)
      (Or.inl (shp_lt_300 hd.2 h32_list))).trans h4_od
  obtain ⟨w6, r6, he6, hr6, hw6_lt, hv6, hf6⟩ := shp_a_add_v R A u Dc hw dvTmp3 dvTmp3 oldDegReg
    (by decide) hd om r5 hw5_lt h5_t3 h5_od hlo_w (le_trans (Nat.le_add_right _ _) hb5)
  have hb6 := shp_rem_step hb5 hr6
  have hfr06 : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvI, dvIBnd] →
      x ≠ hdrPtr + 2 * v → (x < listPtr ∨ listPtr + oldDeg ≤ x) → w6 x = wm x :=
    fun x hx hn hne hrg =>
      (hf6 x hx (shp_ne_of_not_mem (by decide) hn)).trans
        ((h5_f x hx (shp_not_mem_sub (by decide) hn) hrg).trans
          (hfr04 x hx (shp_not_mem_sub (by decide) hn) hne))
  have h6_t1 : w6 dvTmp1 = zListP :=
    (hf6 dvTmp1 (by decide) (by decide)).trans
      ((h5_f dvTmp1 (by decide) (by decide) (Or.inl (shp_lt_300 (by decide) h32_list))).trans
        ((hf4 dvTmp1 (by decide) (shp_ne_300 (by decide) h300_h0).symm).trans
          ((hf3 dvTmp1 (by decide) (by decide)).trans
            ((hf2 dvTmp1 (by decide) (by decide)).trans hv1))))
  have h6_t2 : w6 dvTmp2 = zDeg :=
    (hf6 dvTmp2 (by decide) (by decide)).trans
      ((h5_f dvTmp2 (by decide) (by decide) (Or.inl (shp_lt_300 (by decide) h32_list))).trans
        ((hf4 dvTmp2 (by decide) (shp_ne_300 (by decide) h300_h0).symm).trans
          ((hf3 dvTmp2 (by decide) (by decide)).trans hv2)))
  have h6_sn : w6 dvStageN = numA :=
    (hfr06 dvStageN (by decide) (by decide) (shp_ne_300 (by decide) h300_h0).symm
      (Or.inl (shp_lt_300 (by decide) h32_list))).trans hSN
  obtain ⟨w7, r7, he7, hr7, hw7_lt, h7_j, h7_f⟩ := shp_side_loop2 (R := R) (A := A) (u := u)
    (Dc := Dc) (om := om) (rem := r6) hw hw6_lt (listPtr + oldDeg) zListP zDeg numA zIdx
    (fun j => by
      have hpos : 0 < zDeg := Nat.zero_lt_of_lt j.isLt
      have hx300 : 300 ≤ zListP + j.val := shp_ge_add (h32_zl hpos) _
      have hxlt : zListP + j.val < zListP + zDeg := shp_idx1_lt j.isLt le_rfl
      exact (hfr06 _ (shp_32_300 hx300) (shp_not_mem_300 (by decide) hx300)
        (shp_disj_ne (hHdrDisjZl hpos) (Nat.le_add_right _ _) hxlt (Nat.le_add_right _ _) hh0_lt)
        (Or.inl (lt_of_lt_of_le hxlt (hZlDisjList hpos)))).trans (hZ j))
    h32_zl hZl_w (fun hp => le_trans (hZlDisjList hp) (Nat.le_add_right _ _))
    h300_lo hList_w hSum_w h6_t1 h6_t2 hv6 h6_sn (le_trans (Nat.le_add_right _ _) hb6)
  have hb7 := shp_rem_step hb6 hr7
  have hfr07 : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvI, dvIBnd] →
      x ≠ hdrPtr + 2 * v → (x < listPtr ∨ listPtr + oldDeg + zDeg ≤ x) → w7 x = wm x :=
    fun x hx hn hne hrg =>
      (h7_f x hx (shp_not_mem_sub (by decide) hn) (shp_rg_split2 hrg)).trans
        (hfr06 x hx hn hne (shp_rg_split1 hrg))
  have h7_t2 : w7 dvTmp2 = zDeg :=
    (h7_f dvTmp2 (by decide) (by decide) (Or.inl (shp_lt_300 (by decide) h300_lo))).trans h6_t2
  have h7_od : w7 oldDegReg = oldDeg :=
    (hfr07 oldDegReg hd.1 (shp_not_mem_sub (by decide) hnOldD)
      (shp_ne_300 hd.2 h300_h0).symm (Or.inl (shp_lt_300 hd.2 h32_list))).trans hODR
  obtain ⟨w8, r8, he8, hr8, hw8_lt, hv8, hf8⟩ := shp_a_add_v R A u Dc hw dvTmp2 dvTmp2 oldDegReg
    (by decide) hd om r7 hw7_lt h7_t2 h7_od (shp_lt_add3_bc hList_w)
    (le_trans (Nat.le_add_right _ _) hb7)
  have hb8 := shp_rem_step hb7 hr8
  have h8_hdr : w8 hdrReg = hdrPtr :=
    (hf8 hdrReg hh.1 (shp_ne_of_not_mem (by decide) hnHdr)).trans
      ((hfr07 hdrReg hh.1 (shp_not_mem_sub (by decide) hnHdr)
        (shp_ne_300 hh.2 h300_h0).symm (Or.inl (shp_lt_300 hh.2 h32_list))).trans hHdr)
  have h8_v : w8 dvV = v :=
    (hf8 dvV (by decide) (by decide)).trans
      ((hfr07 dvV (by decide) (by decide) (shp_ne_300 (by decide) h300_h0).symm
        (Or.inl (shp_lt_300 (by decide) h32_list))).trans hV)
  obtain ⟨w9, r9, he9, hr9, hw9_lt, hv9, hf9⟩ := shp_s_add_mul_c_v R A u Dc hw hdrReg 2 dvV 1
    dvTmp2 hh (by decide) (by decide) (by decide) om r8 hw8_lt h8_hdr h8_v hv8
    hv_half hh1_w (le_trans (Nat.le_add_right _ _) hb8)
  have hb9 := shp_rem_step hb8 hr9
  have h9_hp : w9 dvHeap = listPtr :=
    (hf9 dvHeap (by decide) (shp_ne_300 (by decide) h300_h1).symm).trans
      ((hf8 dvHeap (by decide) (by decide)).trans
        ((hfr07 dvHeap (by decide) (by decide) (shp_ne_300 (by decide) h300_h0).symm
          (Or.inl (shp_lt_300 (by decide) h32_list))).trans hHp))
  have h9_t2 : w9 dvTmp2 = zDeg + oldDeg :=
    (hf9 dvTmp2 (by decide) (shp_ne_300 (by decide) h300_h1).symm).trans hv8
  obtain ⟨w10, r10, he10, hr10, _, hv10, hf10⟩ := shp_a_add_v R A u Dc hw dvHeap dvHeap dvTmp2
    (by decide) (by decide) om r9 hw9_lt h9_hp h9_t2 (shp_lt_add3_acb hList_w) hb9
  have hev_all : evalMemStmt w R A u Dc (hBuildPadZeroSide hdrReg oldSlotPReg oldDegReg zHdrReg)
      wm om rem = some (w10, om, r10) :=
    hMemStmt_seq_eq hw1 hwm he1 (hMemStmt_seq_eq hw1 hw1_lt he2
      (hMemStmt_seq_eq hw1 hw2_lt he3 (hMemStmt_seq_eq hw1 hw3_lt he4
        (hMemStmt_seq_eq hw1 hw4_lt he5 (hMemStmt_seq_eq hw1 hw5_lt he6
          (hMemStmt_seq_eq hw1 hw6_lt he7 (hMemStmt_seq_eq hw1 hw7_lt he8
            (hMemStmt_seq_eq hw1 hw8_lt he9 he10))))))))
  have hrem_all := shp_rem_mono htot (shp_rem_chain hr1 (shp_rem_chain hr2 (shp_rem_chain hr3
    (shp_rem_chain hr4 (shp_rem_chain hr5 (shp_rem_chain hr6 (shp_rem_chain hr7
      (shp_rem_chain hr8 (shp_rem_chain hr9 hr10)))))))))
  have hfr_tail : ∀ x, 32 ≤ x → x ≠ dvHeap → x ≠ dvTmp2 → x ≠ hdrPtr + 2 * v + 1 →
      w10 x = w7 x := fun x hx h1 h2 h3 =>
    (hf10 x hx h1).trans ((hf9 x hx h3).trans (hf8 x hx h2))
  have htail_hi : ∀ x, 300 ≤ x → x ≠ hdrPtr + 2 * v + 1 → w10 x = w7 x := fun x hx hne =>
    hfr_tail x (shp_32_300 hx) (shp_ne_300 (by decide) hx) (shp_ne_300 (by decide) hx) hne
  refine ⟨w10, r10, hev_all, hrem_all, hv10.trans (shp_add3_comm _ _ _), ?_, ?_, ?_, ?_, ?_⟩
  · refine (htail_hi _ h300_h0 (shp_ne_of_lt (Nat.lt_succ_self _))).trans ?_
    exact (h7_f _ (shp_32_300 h300_h0) (shp_not_mem_300 (by decide) h300_h0)
      (Or.inl (lt_of_lt_of_le hh0_lt_list (Nat.le_add_right _ _)))).trans
      ((hf6 _ (shp_32_300 h300_h0) (shp_ne_300 (by decide) h300_h0)).trans
        ((h5_f _ (shp_32_300 h300_h0) (shp_not_mem_300 (by decide) h300_h0)
          (Or.inl hh0_lt_list)).trans hv4))
  · exact (hf10 _ (shp_32_300 h300_h1) (shp_ne_300 (by decide) h300_h1)).trans
      (hv9.trans (Nat.add_comm zDeg oldDeg))
  · intro j
    have hj300 : 300 ≤ listPtr + j.val := shp_ge_add h32_list _
    refine (htail_hi _ hj300 (shp_ne_of_gt
      (lt_of_lt_of_le hh1_lt_list (Nat.le_add_right _ _)))).trans ?_
    exact (h7_f _ (shp_32_300 hj300) (shp_not_mem_300 (by decide) hj300)
      (Or.inl (shp_idx1_lt j.isLt le_rfl))).trans
      ((hf6 _ (shp_32_300 hj300) (shp_ne_300 (by decide) hj300)).trans (h5_j j))
  · intro j
    have hj300 : 300 ≤ listPtr + oldDeg + j.val := shp_ge_add h300_lo _
    exact (htail_hi _ hj300 (shp_ne_of_gt (lt_of_lt_of_le hh1_lt_list
      (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))).trans (h7_j j)
  · intro x hx hnot hrg0 hrg1
    exact (hfr_tail x hx (shp_ne_of_not_mem (by decide) hnot)
      (shp_ne_of_not_mem (by decide) hnot) (shp_rg2_ne1 hrg0)).trans
      (hfr07 x hx (shp_not_mem_sub (by decide) hnot) (shp_rg2_ne0 hrg0) hrg1)

def buildPadZeroCost (numV numA numZ maxOldDeg maxZDeg sumNextOps maxArgs w : ℕ) : ℕ :=
  4000 + 600 * w + (3 * numA + 3 * numZ) * copyWordStepCost +
    numV * (900 + 200 * w + 2 * padZeroSideCost maxOldDeg maxZDeg w) +
    buildFGFromListsCost numV (numA + numZ) (maxOldDeg + maxZDeg) w +
    numV * fillIdStepCost +
    runUnitArcStepAndExecCost numV maxOldDeg sumNextOps maxArgs w

def buildPadZeroClobs : List ℕ :=
  [dvDescPtr, dvCurOps2, dvStepLibEq, dvTermRet, dvStageM, dvStageN, dvWorkG, dvWorkF,
    dvWorkA, dvWorkB, dvWorkC, dvWorkD, dvTmpD, dvHeap, dvV, dvVBnd, dvTmp5, dvWorkH, dvAux0,
    dvTmp6, dvTmp7, dvCurFg] ++ copyWordRangeClobs ++ padZeroSideClobs ++
    buildFGFromListsClobs ++ fillIdArrClobs ++ runUnitArcStepAndExecClobs

private def shp_pz_pro1List : List MemStmt :=
  [ hAssign dvDescPtr (eV dvWorkD),
    hAssign dvCurOps2 (eV dvWorkA),
    hAssign dvStepLibEq (eV dvWorkB),
    hAssign dvTermRet (eV dvWorkC),
    hAssign dvStageM (eV dvTmpD),
    hAssign dvStageN (eLoad (eAdd (eV dvCurFg) (eC 1))),
    hAssign dvWorkG (eLoad (eAdd (eV dvCurFg) (eC 2))),
    hAssign dvWorkF (eLoad (eAdd (eV dvCurFg) (eC 3))) ]

private def shp_pz_pro1Clobs : List ℕ :=
  [dvDescPtr, dvCurOps2, dvStepLibEq, dvTermRet, dvStageM, dvStageN, dvWorkG, dvWorkF]

private def shp_pz_pro2List : List MemStmt :=
  [ hAssign dvWorkA (eV dvHeap),
    hAssign dvWorkB (eAdd (eV dvHeap) (eMul (eC 2) (eV dvP2))),
    hAssign dvWorkC (eAdd (eV dvWorkB) (eMul (eC 2) (eV dvP2))),
    hAssign dvTmpD (eAdd (eV dvStageN) (eV dvStageM)),
    hAssign dvHeap (eAdd (eV dvWorkC) (eMul (eC 3) (eV dvTmpD))) ]

private def shp_pz_pro2Clobs : List ℕ :=
  [dvWorkA, dvWorkB, dvWorkC, dvTmpD, dvHeap]

private def shp_pz_copyList : List MemStmt :=
  [ hCopyWordRange (eV dvWorkF) (eV dvWorkC) (eMul (eC 3) (eV dvStageN)),
    hCopyWordRange (eV dvTermRet) (eAdd (eV dvWorkC) (eMul (eC 3) (eV dvStageN)))
      (eMul (eC 3) (eV dvStageM)) ]

private def shp_pz_epiList : List MemStmt :=
  [ hAssign dvWorkB (eV dvHeap),
    hFillIdArr (eV dvWorkB) (eV dvP2),
    hAssign dvHeap (eAdd (eV dvWorkB) (eV dvP2)),
    hAssign dvWorkA (eV dvWorkD),
    hAssign dvWorkC (eV dvWorkE),
    hAssign dvWorkD (eV dvDescPtr) ]

private def shp_pz_epiClobs : List ℕ :=
  [dvWorkB, dvHeap, dvWorkA, dvWorkC, dvWorkD] ++ fillIdArrClobs

private def shp_pz_vBodyClobs : List ℕ :=
  [dvTmp5, dvWorkH, dvAux0, dvTmp6, dvTmp7] ++ padZeroSideClobs

private def shp_pz_vLoopClobs : List ℕ :=
  shp_pz_vBodyClobs ++ [dvV, dvVBnd]

private lemma shp_pz_pro1 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (oldFg hpLo zoh zih zai numZ numA oldVTbl oldATbl : ℕ)
    (h32_fg : 300 ≤ oldFg) (hfg_w : oldFg + 3 < 2 ^ w)
    (hfg1 : wm (oldFg + 1) = numA) (hfg2 : wm (oldFg + 2) = oldVTbl)
    (hfg3 : wm (oldFg + 3) = oldATbl)
    (hFg : wm dvCurFg = oldFg) (hWA : wm dvWorkA = zoh) (hWB : wm dvWorkB = zih)
    (hWC : wm dvWorkC = zai) (hWD : wm dvWorkD = hpLo) (hTD : wm dvTmpD = numZ)
    {rem : ℕ} (hrem : 654 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mSeqList shp_pz_pro1List) wm om rem = some (wm', om, rem') ∧
      rem - 654 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧
      wm' dvDescPtr = hpLo ∧ wm' dvCurOps2 = zoh ∧ wm' dvStepLibEq = zih ∧
      wm' dvTermRet = zai ∧ wm' dvStageM = numZ ∧ wm' dvStageN = numA ∧
      wm' dvWorkG = oldVTbl ∧ wm' dvWorkF = oldATbl ∧
      (∀ x, 32 ≤ x → x ∉ shp_pz_pro1Clobs → wm' x = wm x) := by
  have hw1 : 1 ≤ w := by omega
  obtain ⟨w1, r1, he1, hr1, hw1', hv1, hf1⟩ := shp_a_var R A u Dc hw dvDescPtr dvWorkD
    (by decide) om rem hwm hWD (by omega)
  obtain ⟨w2, r2, he2, hr2, hw2', hv2, hf2⟩ := shp_a_var R A u Dc hw dvCurOps2 dvWorkA
    (by decide) om r1 hw1' ((hf1 _ (by decide) (by decide)).trans hWA) (by omega)
  obtain ⟨w3, r3, he3, hr3, hw3', hv3, hf3⟩ := shp_a_var R A u Dc hw dvStepLibEq dvWorkB
    (by decide) om r2 hw2'
    ((hf2 _ (by decide) (by decide)).trans ((hf1 _ (by decide) (by decide)).trans hWB)) (by omega)
  obtain ⟨w4, r4, he4, hr4, hw4', hv4, hf4⟩ := shp_a_var R A u Dc hw dvTermRet dvWorkC
    (by decide) om r3 hw3'
    ((hf3 _ (by decide) (by decide)).trans ((hf2 _ (by decide) (by decide)).trans
      ((hf1 _ (by decide) (by decide)).trans hWC))) (by omega)
  have hfr04 : ∀ x, 32 ≤ x → x ∉ [dvDescPtr, dvCurOps2, dvStepLibEq, dvTermRet] → w4 x = wm x :=
    fun x hx hn => (hf4 x hx (shp_ne_of_not_mem (by decide) hn)).trans
      ((hf3 x hx (shp_ne_of_not_mem (by decide) hn)).trans
        ((hf2 x hx (shp_ne_of_not_mem (by decide) hn)).trans
          (hf1 x hx (shp_ne_of_not_mem (by decide) hn))))
  obtain ⟨w5, r5, he5, hr5, hw5', hv5, hf5⟩ := shp_a_var R A u Dc hw dvStageM dvTmpD
    (by decide) om r4 hw4' ((hfr04 _ (by decide) (by decide)).trans hTD) (by omega)
  have hfr05 : ∀ x, 32 ≤ x → x ∉ [dvDescPtr, dvCurOps2, dvStepLibEq, dvTermRet, dvStageM] →
      w5 x = wm x := fun x hx hn => (hf5 x hx (shp_ne_of_not_mem (by decide) hn)).trans
    (hfr04 x hx (shp_not_mem_sub (by decide) hn))
  have h5_fg := (hfr05 dvCurFg (by decide) (by decide)).trans hFg
  obtain ⟨w6, r6, he6, hr6, hw6', hv6, hf6⟩ := shp_a_load_add_c R A u Dc hw dvStageN dvCurFg 1
    (by decide) om r5 hw5' h5_fg (by omega) (by omega)
    ((hfr05 _ (by omega) (shp_not_mem_300 (by decide) (by omega))).trans hfg1) (by omega)
  have h6_fg := (hf6 dvCurFg (by decide) (by decide)).trans h5_fg
  obtain ⟨w7, r7, he7, hr7, hw7', hv7, hf7⟩ := shp_a_load_add_c R A u Dc hw dvWorkG dvCurFg 2
    (by decide) om r6 hw6' h6_fg (by omega) (by omega)
    ((hf6 _ (by omega) (shp_ne_300 (by decide) (by omega))).trans
      ((hfr05 _ (by omega) (shp_not_mem_300 (by decide) (by omega))).trans hfg2)) (by omega)
  have h7_fg := (hf7 dvCurFg (by decide) (by decide)).trans h6_fg
  obtain ⟨w8, r8, he8, hr8, hw8', hv8, hf8⟩ := shp_a_load_add_c R A u Dc hw dvWorkF dvCurFg 3
    (by decide) om r7 hw7' h7_fg (by omega) hfg_w
    ((hf7 _ (by omega) (shp_ne_300 (by decide) (by omega))).trans
      ((hf6 _ (by omega) (shp_ne_300 (by decide) (by omega))).trans
        ((hfr05 _ (by omega) (shp_not_mem_300 (by decide) (by omega))).trans hfg3))) (by omega)
  have hfr48 : ∀ x, 32 ≤ x → x ∉ [dvStageM, dvStageN, dvWorkG, dvWorkF] → w8 x = w4 x :=
    fun x hx hn => (hf8 x hx (shp_ne_of_not_mem (by decide) hn)).trans
      ((hf7 x hx (shp_ne_of_not_mem (by decide) hn)).trans
        ((hf6 x hx (shp_ne_of_not_mem (by decide) hn)).trans
          (hf5 x hx (shp_ne_of_not_mem (by decide) hn))))
  have hev : evalMemStmt w R A u Dc (mSeqList shp_pz_pro1List) wm om rem = some (w8, om, r8) :=
    hMemStmt_seq_eq hw1 hwm he1 (hMemStmt_seq_eq hw1 hw1' he2 (hMemStmt_seq_eq hw1 hw2' he3
      (hMemStmt_seq_eq hw1 hw3' he4 (hMemStmt_seq_eq hw1 hw4' he5 (hMemStmt_seq_eq hw1 hw5' he6
        (hMemStmt_seq_eq hw1 hw6' he7 he8))))))
  refine ⟨w8, r8, hev, by omega, hw8', ?_, ?_, ?_, ?_, ?_, ?_, ?_, hv8, ?_⟩
  · exact (hfr48 _ (by decide) (by decide)).trans ((hf4 _ (by decide) (by decide)).trans
      ((hf3 _ (by decide) (by decide)).trans ((hf2 _ (by decide) (by decide)).trans hv1)))
  · exact (hfr48 _ (by decide) (by decide)).trans ((hf4 _ (by decide) (by decide)).trans
      ((hf3 _ (by decide) (by decide)).trans hv2))
  · exact (hfr48 _ (by decide) (by decide)).trans ((hf4 _ (by decide) (by decide)).trans hv3)
  · exact (hfr48 _ (by decide) (by decide)).trans hv4
  · exact (hf8 _ (by decide) (by decide)).trans ((hf7 _ (by decide) (by decide)).trans
      ((hf6 _ (by decide) (by decide)).trans hv5))
  · exact (hf8 _ (by decide) (by decide)).trans ((hf7 _ (by decide) (by decide)).trans hv6)
  · exact (hf8 _ (by decide) (by decide)).trans hv7
  · exact fun x hx hn => (hfr48 x hx (shp_not_mem_sub (by decide) hn)).trans
      (hfr04 x hx (shp_not_mem_sub (by decide) hn))

private lemma shp_pz_pro2 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (hpInit numV numA numZ : ℕ)
    (hV_half : numV < 2 ^ (w - 1)) (hAZ_half : numA + numZ < 2 ^ (w - 1))
    (hEnd : hpInit + 2 * numV + 2 * numV + 3 * (numA + numZ) < 2 ^ w)
    (hHp : wm dvHeap = hpInit) (hP2 : wm dvP2 = numV)
    (hSN : wm dvStageN = numA) (hSM : wm dvStageM = numZ)
    {rem : ℕ} (hrem : 198 * w + 774 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mSeqList shp_pz_pro2List) wm om rem = some (wm', om, rem') ∧
      rem - (198 * w + 774) ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧
      wm' dvWorkA = hpInit ∧
      wm' dvWorkB = hpInit + 2 * numV ∧
      wm' dvWorkC = hpInit + 2 * numV + 2 * numV ∧
      wm' dvTmpD = numA + numZ ∧
      wm' dvHeap = hpInit + 2 * numV + 2 * numV + 3 * (numA + numZ) ∧
      (∀ x, 32 ≤ x → x ∉ shp_pz_pro2Clobs → wm' x = wm x) := by
  have hw1 : 1 ≤ w := by omega
  obtain ⟨w1, r1, he1, hr1, hw1', hv1, hf1⟩ := shp_a_var R A u Dc hw dvWorkA dvHeap
    (by decide) om rem hwm hHp (by omega)
  have h1_p2 := (hf1 dvP2 (by decide) (by decide)).trans hP2
  obtain ⟨w2, r2, he2, hr2, hw2', hv2, hf2⟩ := shp_a_add_mul R A u Dc hw dvWorkB dvHeap 2 dvP2
    (by decide) (by decide) (by decide) om r1 hw1'
    ((hf1 dvHeap (by decide) (by decide)).trans hHp) h1_p2 hV_half (by omega) (by omega)
  obtain ⟨w3, r3, he3, hr3, hw3', hv3, hf3⟩ := shp_a_add_mul R A u Dc hw dvWorkC dvWorkB 2 dvP2
    (by decide) (by decide) (by decide) om r2 hw2' hv2
    ((hf2 dvP2 (by decide) (by decide)).trans h1_p2) hV_half (by omega) (by omega)
  have hfr03 : ∀ x, 32 ≤ x → x ∉ [dvWorkA, dvWorkB, dvWorkC] → w3 x = wm x := fun x hx hn =>
    (hf3 x hx (shp_ne_of_not_mem (by decide) hn)).trans
      ((hf2 x hx (shp_ne_of_not_mem (by decide) hn)).trans
        (hf1 x hx (shp_ne_of_not_mem (by decide) hn)))
  obtain ⟨w4, r4, he4, hr4, hw4', hv4, hf4⟩ := shp_a_add_v R A u Dc hw dvTmpD dvStageN dvStageM
    (by decide) (by decide) om r3 hw3'
    ((hfr03 _ (by decide) (by decide)).trans hSN) ((hfr03 _ (by decide) (by decide)).trans hSM)
    (by omega) (by omega)
  obtain ⟨w5, r5, he5, hr5, hw5', hv5, hf5⟩ := shp_a_add_mul R A u Dc hw dvHeap dvWorkC 3 dvTmpD
    (by decide) (by decide) (by decide) om r4 hw4'
    ((hf4 dvWorkC (by decide) (by decide)).trans hv3) hv4 hAZ_half hEnd (by omega)
  have hev : evalMemStmt w R A u Dc (mSeqList shp_pz_pro2List) wm om rem = some (w5, om, r5) :=
    hMemStmt_seq_eq hw1 hwm he1 (hMemStmt_seq_eq hw1 hw1' he2 (hMemStmt_seq_eq hw1 hw2' he3
      (hMemStmt_seq_eq hw1 hw3' he4 he5)))
  refine ⟨w5, r5, hev, by omega, hw5', ?_, ?_, ?_, ?_, hv5, ?_⟩
  · exact (hf5 _ (by decide) (by decide)).trans ((hf4 _ (by decide) (by decide)).trans
      ((hf3 _ (by decide) (by decide)).trans ((hf2 _ (by decide) (by decide)).trans hv1)))
  · exact (hf5 _ (by decide) (by decide)).trans ((hf4 _ (by decide) (by decide)).trans
      ((hf3 _ (by decide) (by decide)).trans hv2))
  · exact (hf5 _ (by decide) (by decide)).trans ((hf4 _ (by decide) (by decide)).trans hv3)
  · exact (hf5 _ (by decide) (by decide)).trans hv4
  · exact fun x hx hn => (hf5 x hx (shp_ne_of_not_mem (by decide) hn)).trans
      ((hf4 x hx (shp_ne_of_not_mem (by decide) hn)).trans
        (hfr03 x hx (shp_not_mem_sub (by decide) hn)))

private lemma shp_pz_copy {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (oldATbl zArcInPtr arcInP numA numZ : ℕ)
    (h32_oa : 300 ≤ oldATbl) (hoaEnd : oldATbl + 3 * numA ≤ arcInP)
    (h32_za : 0 < numZ → 300 ≤ zArcInPtr) (hzaEnd : zArcInPtr + 3 * numZ ≤ arcInP)
    (h32_ai : 300 ≤ arcInP) (hai_w : arcInP + 3 * (numA + numZ) < 2 ^ w)
    (hA_half : numA < 2 ^ (w - 1)) (hZ_half : numZ < 2 ^ (w - 1))
    (hWF : wm dvWorkF = oldATbl) (hWC : wm dvWorkC = arcInP)
    (hTR : wm dvTermRet = zArcInPtr) (hSN : wm dvStageN = numA) (hSM : wm dvStageM = numZ)
    {rem : ℕ} (hrem : 198 * w + 980 + (3 * numA + 3 * numZ) * copyWordStepCost ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mSeqList shp_pz_copyList) wm om rem = some (wm', om, rem') ∧
      rem - (198 * w + 980 + (3 * numA + 3 * numZ) * copyWordStepCost) ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      (∀ k : Fin (3 * numA), wm' (arcInP + k.val) = wm (oldATbl + k.val)) ∧
      (∀ k : Fin (3 * numZ), wm' (arcInP + 3 * numA + k.val) = wm (zArcInPtr + k.val)) ∧
      (∀ x, 32 ≤ x → x ∉ copyWordRangeClobs →
        (x < arcInP ∨ arcInP + 3 * (numA + numZ) ≤ x) → wm' x = wm x) := by
  obtain ⟨hw1, hw4, h512, _⟩ := shp_w9 hw
  have h294 : 294 ≤ 2 ^ w := by omega
  have hc1 : 250 + hExprCost w (eV dvWorkF) + hExprCost w (eV dvWorkC) +
      hExprCost w (eMul (eC 3) (eV dvStageN)) + 3 * numA * copyWordStepCost =
      66 * w + 412 + 3 * numA * copyWordStepCost := by dsimp only [hExprCost]; omega
  have hc2 : 250 + hExprCost w (eV dvTermRet) +
      hExprCost w (eAdd (eV dvWorkC) (eMul (eC 3) (eV dvStageN))) +
      hExprCost w (eMul (eC 3) (eV dvStageM)) + 3 * numZ * copyWordStepCost =
      132 * w + 568 + 3 * numZ * copyWordStepCost := by dsimp only [hExprCost]; omega
  have hadd : (3 * numA + 3 * numZ) * copyWordStepCost =
      3 * numA * copyWordStepCost + 3 * numZ * copyWordStepCost := Nat.add_mul _ _ _
  obtain ⟨w1, r1, he1, hr1, h1_a, hf1⟩ := evalMemStmt_hCopyWordRange (R := R) (A := A) (u := u)
    (Dc := Dc) (om := om) (rem := rem) hw4 (eV dvWorkF) (eV dvWorkC) (eMul (eC 3) (eV dvStageN))
    (by decide) (by decide) (by decide) (shp_vi h294 (by decide)) (shp_vi h294 (by decide))
    (shp_vi h294 (by decide)) hwm oldATbl arcInP (3 * numA) (fun k => wm (oldATbl + k.val))
    (fun _ => rfl) (fun _ => h32_oa) (fun _ => by omega) (fun _ => h32_ai) (fun _ => by omega)
    (fun _ => Or.inl hoaEnd) ⟨trivial, shp_ev_var hWF⟩
    (fun w' hw' => ⟨trivial, shp_ev_var ((hw' dvWorkC (by decide) (by decide)).trans hWC)⟩)
    (fun w' hw' => ⟨⟨trivial, trivial⟩, shp_ev_mul_cv
      ((hw' dvStageN (by decide) (by decide) (by decide) (by decide)).trans hSN)
      (by omega) hA_half (by omega)⟩)
    (by omega) (by rw [hc1]; omega)
  rw [hc1] at hr1
  have hw1' := (evalMemStmt_props w R A u Dc hw1 rem _ wm om w1 om r1 he1 hwm).2
  have h1_reg : ∀ s, 32 ≤ s → s < 300 → s ∉ copyWordRangeClobs → w1 s = wm s :=
    fun s hs1 hs2 hn => hf1 s hs1 hn (Or.inl (shp_lt_300 hs2 h32_ai))
  have h1_tr := (h1_reg dvTermRet (by decide) (by decide) (by decide)).trans hTR
  have h1_wc := (h1_reg dvWorkC (by decide) (by decide) (by decide)).trans hWC
  have h1_sn := (h1_reg dvStageN (by decide) (by decide) (by decide)).trans hSN
  have h1_sm := (h1_reg dvStageM (by decide) (by decide) (by decide)).trans hSM
  obtain ⟨w2, r2, he2, hr2, h2_z, hf2⟩ := evalMemStmt_hCopyWordRange (R := R) (A := A) (u := u)
    (Dc := Dc) (om := om) (rem := r1) hw4 (eV dvTermRet)
    (eAdd (eV dvWorkC) (eMul (eC 3) (eV dvStageN))) (eMul (eC 3) (eV dvStageM))
    (by decide) (by decide) (by decide) (shp_vi h294 (by decide)) (shp_vi h294 (by decide))
    (shp_vi h294 (by decide)) hw1' zArcInPtr (arcInP + 3 * numA) (3 * numZ)
    (fun k => wm (zArcInPtr + k.val))
    (fun k => by
      have hk := k.isLt
      have := h32_za (by omega)
      exact hf1 _ (by omega) (shp_not_mem_300 (by decide) (by omega)) (Or.inl (by omega)))
    (fun hp => h32_za (by omega)) (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
    (fun _ => Or.inl (by omega)) ⟨trivial, shp_ev_var h1_tr⟩
    (fun w' hw' => ⟨⟨trivial, ⟨trivial, trivial⟩⟩, shp_ev_add_mul
      ((hw' dvWorkC (by decide) (by decide)).trans h1_wc)
      ((hw' dvStageN (by decide) (by decide)).trans h1_sn) (by omega) hA_half (by omega)⟩)
    (fun w' hw' => ⟨⟨trivial, trivial⟩, shp_ev_mul_cv
      ((hw' dvStageM (by decide) (by decide) (by decide) (by decide)).trans h1_sm)
      (by omega) hZ_half (by omega)⟩)
    (by omega) (by rw [hc2]; omega)
  rw [hc2] at hr2
  have hw2' := (evalMemStmt_props w R A u Dc hw1 r1 _ w1 om w2 om r2 he2 hw1').2
  refine ⟨w2, r2, hMemStmt_seq_eq hw1 hwm he1 he2, by omega, hw2',
    fun k => (hf2 _ (by omega) (shp_not_mem_300 (by decide) (by omega))
      (Or.inl (by omega))).trans (h1_a k),
    h2_z,
    fun x hx hn hrg => (hf2 x hx hn (by omega)).trans (hf1 x hx hn (by omega))⟩

private lemma shp_vb_cost_le (w sc : ℕ) :
    (66 * w + 204) + (78 + (138 + (138 + (138 + (sc + sc))))) ≤ 726 + 200 * w + 2 * sc := by omega

private lemma shp_pz_cost_le (w cCopy cLoop cFG cFill cExec : ℕ) :
    654 + ((198 * w + 774) + ((198 * w + 980 + cCopy) + ((126 + cLoop) +
      (cFG + ((554 + cFill) + (cExec + 48)))))) ≤
      4000 + 600 * w + cCopy + cLoop + cFG + cFill + cExec := by omega

private lemma shp_vl_cost_eq (w numV sc : ℕ) :
    (hExprCost w (eC 0) + 24) + (hExprCost w (eV dvP2) + 24) +
      ((numV - 0) * ((726 + 200 * w + 2 * sc) + 174) + 36) =
      126 + numV * (900 + 200 * w + 2 * sc) := by
  dsimp only [hExprCost]
  rw [Nat.sub_zero, show 726 + 200 * w + 2 * sc + 174 = 900 + 200 * w + 2 * sc by omega]; omega

private lemma shp_idx2_le {p i n m : ℕ} (hi : i < n) (h : p + 2 * n ≤ m) :
    p + 2 * i + 2 ≤ m := by omega

private lemma shp_rg_mul2_1 {x p m : ℕ} (h : x < p ∨ p + 2 * (m + 1) ≤ x) :
    x < p ∨ p + 2 * m ≤ x := by omega

private lemma shp_rg_mul2_2 {x p m : ℕ} (h : x < p ∨ p + 2 * (m + 1) ≤ x) :
    x < p + 2 * m ∨ p + 2 * m + 2 ≤ x := by omega

private lemma shp_rg_pair_l {x p n : ℕ} (h : x < p ∨ p + 2 * n + 2 * n ≤ x) :
    x < p ∨ p + 2 * (n - 0) ≤ x := by omega

private lemma shp_rg_pair_r {x p n : ℕ} (h : x < p ∨ p + 2 * n + 2 * n ≤ x) :
    x < p + 2 * n ∨ p + 2 * n + 2 * (n - 0) ≤ x := by omega

private lemma shp_sub_succ_eq {N n : ℕ} (hn : 0 < n) (hle : n ≤ N) :
    N - (n - 1) = N - n + 1 := by omega

private lemma shp_sub_lt {N n : ℕ} (hn : 0 < n) (hle : n ≤ N) : N - n < N := by omega

private lemma shp_lt_of_3mul {a b m : ℕ} (h : 3 * (a + b) < m) :
    a + b < m ∧ a < m ∧ b < m := by omega

private lemma shp_pz_heap_arith (hp V AZ : ℕ) :
    hp + 2 * V + 2 * V + 3 * AZ + 2 * AZ + 4 + 5 * V + 3 * AZ + V + 2 * AZ + 4 * AZ =
      hp + 10 * V + 14 * AZ + 4 ∧
    hp + 10 * V + 14 * AZ + 4 + V = hp + (11 * V + 14 * AZ + 4) := by omega

private lemma shp_pz_arc_off {p a e : ℕ} (h : a ≤ e) :
    p + 3 * e = p + 3 * a + 3 * (e - a) ∧
    p + 3 * a + 3 * (e - a) + 1 = p + 3 * a + (3 * (e - a) + 1) ∧
    p + 3 * a + 3 * (e - a) + 2 = p + 3 * a + (3 * (e - a) + 2) := by omega

private lemma shp_pz_mul3_lt {i n : ℕ} (h : i < n) :
    3 * i < 3 * n ∧ 3 * i + 1 < 3 * n ∧ 3 * i + 2 < 3 * n := by omega

private lemma shp_pz_sub_lt_of_add {j a b : ℕ} (h : j < a + b) (hge : ¬ j < a) :
    j - a < b ∧ a + (j - a) = j := by omega

private lemma shp_pz_add_sub_eq (p a j : ℕ) (hge : a ≤ j) :
    p + j = p + a + (j - a) := by omega

private lemma shp_pz_zsum_lt {z a n m : ℕ} (hz : z < n) (h : a + n < m) : z + a < m := by omega

private lemma shp_pz_fg3_lt {fg vt m : ℕ} (h1 : fg + 4 ≤ vt) (h2 : vt < m) :
    fg + 3 < m := by omega

private lemma shp_pz_2mul_2 (x : ℕ) : x + x = 2 * x ∧ 2 * (2 * x) = 4 * x := by omega

private lemma shp_pz_hp_chain {hp midPre top d o ops hp' : ℕ}
    (h1 : midPre ≤ top) (h2 : ops ≤ midPre + d) (h3 : hp' ≤ ops + o)
    (h0 : top = hp) : hp' ≤ hp + d + o := by omega

private lemma shp_pz_hp_lt {midPre top d o m : ℕ}
    (h1 : midPre ≤ top) (h2 : top + d + o < m) : midPre + d + o < m := by omega

private lemma shp_pz_nao_le {p a z m : ℕ} (h : p + 2 * (a + z) ≤ m) :
    p + 2 * a ≤ m := by omega

private lemma shp_pz_rg_sub {x a b c d : ℕ} (h1 : a ≤ b) (h2 : c ≤ d)
    (h : x < a ∨ d ≤ x) : x < b ∨ c ≤ x := by omega

private lemma shp_pz_vertBody {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (m numV numA hpInit oldVTbl zoh zih outP maxOldDeg maxZDeg : ℕ)
    (oDeg iDeg zoDeg ziDeg oldOutP oldInP zoListP ziListP : ℕ)
    (oIdx : Fin oDeg → ℕ) (zoIdx : Fin zoDeg → ℕ)
    (iIdx : Fin iDeg → ℕ) (ziIdx : Fin ziDeg → ℕ)
    (hm_lt : m < numV) (h32_init : 300 ≤ hpInit)
    (h32_vt : 300 ≤ oldVTbl) (hvtEnd : oldVTbl + 5 * numV ≤ hpInit)
    (h32_zoh : 300 ≤ zoh) (hzohEnd : zoh + 2 * numV ≤ hpInit)
    (h32_zih : 300 ≤ zih) (hzihEnd : zih + 2 * numV ≤ hpInit)
    (hOutP_ge : hpInit + 2 * numV + 2 * numV ≤ outP)
    (hOutP_w : outP + (oDeg + zoDeg) + (iDeg + ziDeg) < 2 ^ w)
    (hRow : wm (oldVTbl + 5 * m) = oDeg ∧ wm (oldVTbl + 5 * m + 1) = iDeg ∧
      wm (oldVTbl + 5 * m + 3) = oldOutP ∧ wm (oldVTbl + 5 * m + 4) = oldInP)
    (hOO : 0 < oDeg → 300 ≤ oldOutP ∧ oldOutP + 2 * oDeg ≤ hpInit ∧
      ∀ j : Fin oDeg, wm (oldOutP + 2 * j.val) = oIdx j)
    (hOI : 0 < iDeg → 300 ≤ oldInP ∧ oldInP + 2 * iDeg ≤ hpInit ∧
      ∀ j : Fin iDeg, wm (oldInP + 2 * j.val) = iIdx j)
    (hZOH : wm (zoh + 2 * m) = zoListP ∧ wm (zoh + 2 * m + 1) = zoDeg)
    (hZOL : 0 < zoDeg → 300 ≤ zoListP ∧ zoListP + zoDeg ≤ hpInit ∧
      ∀ j : Fin zoDeg, wm (zoListP + j.val) = zoIdx j)
    (hZIH : wm (zih + 2 * m) = ziListP ∧ wm (zih + 2 * m + 1) = ziDeg)
    (hZIL : 0 < ziDeg → 300 ≤ ziListP ∧ ziListP + ziDeg ≤ hpInit ∧
      ∀ j : Fin ziDeg, wm (ziListP + j.val) = ziIdx j)
    (hZOSum : ∀ j : Fin zoDeg, zoIdx j + numA < 2 ^ w)
    (hZISum : ∀ j : Fin ziDeg, ziIdx j + numA < 2 ^ w)
    (hOLe : oDeg ≤ maxOldDeg) (hILe : iDeg ≤ maxOldDeg)
    (hZOLe : zoDeg ≤ maxZDeg) (hZILe : ziDeg ≤ maxZDeg)
    (hMaxOld_half : maxOldDeg < 2 ^ (w - 1)) (hNumV_half : numV < 2 ^ (w - 1))
    (hV : wm dvV = m) (hWG : wm dvWorkG = oldVTbl)
    (hWA : wm dvWorkA = hpInit) (hWB : wm dvWorkB = hpInit + 2 * numV)
    (hCO : wm dvCurOps2 = zoh) (hSL : wm dvStepLibEq = zih)
    (hSN : wm dvStageN = numA) (hHp : wm dvHeap = outP)
    {rem : ℕ} (hrem : 726 + 200 * w + 2 * padZeroSideCost maxOldDeg maxZDeg w ≤ rem) :
    let inHdrP := hpInit + 2 * numV
    let inP := outP + (oDeg + zoDeg)
    ∃ wm' rem',
      evalMemStmt w R A u Dc hBuildPadZeroVertBody wm om rem = some (wm', om, rem') ∧
      rem - (726 + 200 * w + 2 * padZeroSideCost maxOldDeg maxZDeg w) ≤ rem' ∧
      wm' dvHeap = inP + (iDeg + ziDeg) ∧
      wm' (hpInit + 2 * m) = outP ∧ wm' (hpInit + 2 * m + 1) = oDeg + zoDeg ∧
      wm' (inHdrP + 2 * m) = inP ∧ wm' (inHdrP + 2 * m + 1) = iDeg + ziDeg ∧
      (∀ j : Fin oDeg, wm' (outP + j.val) = oIdx j) ∧
      (∀ j : Fin zoDeg, wm' (outP + oDeg + j.val) = zoIdx j + numA) ∧
      (∀ j : Fin iDeg, wm' (inP + j.val) = iIdx j) ∧
      (∀ j : Fin ziDeg, wm' (inP + iDeg + j.val) = ziIdx j + numA) ∧
      (∀ x, 32 ≤ x → x ∉ shp_pz_vBodyClobs →
        (x < hpInit + 2 * m ∨ hpInit + 2 * m + 2 ≤ x) →
        (x < inHdrP + 2 * m ∨ inHdrP + 2 * m + 2 ≤ x) →
        (x < outP ∨ inP + (iDeg + ziDeg) ≤ x) → wm' x = wm x) := by
  intro inHdrP inP
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have h294 : 294 ≤ 2 ^ w := le_trans (by decide) (shp_w9 hw).2.2.1
  have hm_half : m < 2 ^ (w - 1) := lt_trans hm_lt hNumV_half
  have hinit_le_ih : hpInit ≤ inHdrP := Nat.le_add_right _ _
  have hih_end_le : inHdrP + 2 * numV ≤ outP := hOutP_ge
  have hih_le_out : inHdrP ≤ outP := le_trans (Nat.le_add_right _ _) hih_end_le
  have hinit_le_out : hpInit ≤ outP := le_trans hinit_le_ih hih_le_out
  have h300_ih : 300 ≤ inHdrP := le_trans h32_init hinit_le_ih
  have h300_out : 300 ≤ outP := le_trans h32_init hinit_le_out
  have h300_in : 300 ≤ inP := shp_ge_add h300_out _
  have hin_w : inP < 2 ^ w := shp_lt_add_l hOutP_w
  have hout_w : outP < 2 ^ w := shp_lt_add_l hin_w
  have hinit_w : hpInit < 2 ^ w := lt_of_le_of_lt hinit_le_out hout_w
  have hoh_w : hpInit + 2 * numV < 2 ^ w := lt_of_le_of_lt hih_le_out hout_w
  have hih_w : inHdrP + 2 * numV < 2 ^ w := lt_of_le_of_lt hih_end_le hout_w
  have h300_r0 : 300 ≤ oldVTbl + 5 * m := shp_ge_add h32_vt _
  have hr_w : ∀ d, d < 5 → oldVTbl + 5 * m + d < 2 ^ w := fun d hd =>
    lt_trans (shp_idx_lt hm_lt hd hvtEnd) hinit_w
  have h300_rd : ∀ d, 300 ≤ oldVTbl + 5 * m + d := fun d => shp_ge_add h300_r0 d
  let sc := padZeroSideCost maxOldDeg maxZDeg w
  have htot : (66 * w + 204) + (78 + (138 + (138 + (138 + (sc + sc))))) ≤
      726 + 200 * w + 2 * sc := shp_vb_cost_le w sc
  have hb0 := le_trans htot hrem
  obtain ⟨wA, rA, heA, hrA, hwA, hvA, hfA⟩ := shp_a_add_mul R A u Dc hw dvTmp5 dvWorkG 5 dvV
    (by decide) (by decide) (by decide) om rem hwm hWG hV hm_half
    (lt_trans (shp_idx0_lt hm_lt (by decide) hvtEnd) hinit_w)
    (le_trans (Nat.le_add_right _ _) hb0)
  have hbA := shp_rem_step hb0 hrA
  obtain ⟨wB, rB, heB, hrB, hwB, hvB, hfB⟩ := shp_a_load_v R A u Dc hw dvWorkH dvTmp5
    (by decide) om rA hwA hvA (shp_32_300 h300_r0)
    ((hfA _ (shp_32_300 h300_r0) (shp_ne_300 (by decide) h300_r0)).trans hRow.1)
    (le_trans (Nat.le_add_right _ _) hbA)
  have hbB := shp_rem_step hbA hrB
  have hB_t5 := (hfB dvTmp5 (by decide) (by decide)).trans hvA
  obtain ⟨wC, rC, heC, hrC, hwC, hvC, hfC⟩ := shp_a_load_add_c R A u Dc hw dvAux0 dvTmp5 1
    (by decide) om rB hwB hB_t5 (shp_32_300 (h300_rd 1)) (hr_w 1 (by decide))
    ((hfB _ (shp_32_300 (h300_rd 1)) (shp_ne_300 (by decide) (h300_rd 1))).trans
      ((hfA _ (shp_32_300 (h300_rd 1)) (shp_ne_300 (by decide) (h300_rd 1))).trans hRow.2.1))
    (le_trans (Nat.le_add_right _ _) hbB)
  have hbC := shp_rem_step hbB hrC
  have hC_t5 := (hfC dvTmp5 (by decide) (by decide)).trans hB_t5
  obtain ⟨wD, rD, heD, hrD, hwD, hvD, hfD⟩ := shp_a_load_add_c R A u Dc hw dvTmp6 dvTmp5 3
    (by decide) om rC hwC hC_t5 (shp_32_300 (h300_rd 3)) (hr_w 3 (by decide))
    ((hfC _ (shp_32_300 (h300_rd 3)) (shp_ne_300 (by decide) (h300_rd 3))).trans
      ((hfB _ (shp_32_300 (h300_rd 3)) (shp_ne_300 (by decide) (h300_rd 3))).trans
        ((hfA _ (shp_32_300 (h300_rd 3)) (shp_ne_300 (by decide) (h300_rd 3))).trans hRow.2.2.1)))
    (le_trans (Nat.le_add_right _ _) hbC)
  have hbD := shp_rem_step hbC hrD
  have hD_t5 := (hfD dvTmp5 (by decide) (by decide)).trans hC_t5
  obtain ⟨wE, rE, heE, hrE, hwE, hvE, hfE⟩ := shp_a_load_add_c R A u Dc hw dvTmp7 dvTmp5 4
    (by decide) om rD hwD hD_t5 (shp_32_300 (h300_rd 4)) (hr_w 4 (by decide))
    ((hfD _ (shp_32_300 (h300_rd 4)) (shp_ne_300 (by decide) (h300_rd 4))).trans
      ((hfC _ (shp_32_300 (h300_rd 4)) (shp_ne_300 (by decide) (h300_rd 4))).trans
        ((hfB _ (shp_32_300 (h300_rd 4)) (shp_ne_300 (by decide) (h300_rd 4))).trans
          ((hfA _ (shp_32_300 (h300_rd 4)) (shp_ne_300 (by decide) (h300_rd 4))).trans
            hRow.2.2.2))))
    (le_trans (Nat.le_add_right _ _) hbD)
  have hbE := shp_rem_step hbD hrE
  have hfr0E : ∀ x, 32 ≤ x → x ∉ [dvTmp5, dvWorkH, dvAux0, dvTmp6, dvTmp7] → wE x = wm x :=
    fun x hx hn => (hfE x hx (shp_ne_of_not_mem (by decide) hn)).trans
      ((hfD x hx (shp_ne_of_not_mem (by decide) hn)).trans
        ((hfC x hx (shp_ne_of_not_mem (by decide) hn)).trans
          ((hfB x hx (shp_ne_of_not_mem (by decide) hn)).trans
            (hfA x hx (shp_ne_of_not_mem (by decide) hn)))))
  have hE_hi : ∀ x, 300 ≤ x → wE x = wm x := fun x hx =>
    hfr0E x (shp_32_300 hx) (shp_not_mem_300 (by decide) hx)
  have hE_wh := (hfE dvWorkH (by decide) (by decide)).trans
    ((hfD dvWorkH (by decide) (by decide)).trans ((hfC dvWorkH (by decide) (by decide)).trans hvB))
  have hE_ax := (hfE dvAux0 (by decide) (by decide)).trans
    ((hfD dvAux0 (by decide) (by decide)).trans hvC)
  have hE_t6 := (hfE dvTmp6 (by decide) (by decide)).trans hvD
  obtain ⟨wF, rF, heF, hrF, hF_hp, hF_o0, hF_o1, hF_oo, hF_oz, hfF⟩ :=
    evalMemStmt_hBuildPadZeroSide (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rE)
      hw dvWorkA dvTmp6 dvWorkH dvCurOps2 (by decide) (by decide) (by decide)
      (shp_srg h294 (by decide)) (by decide) (by decide) (by decide) (by decide) hwE
      hpInit m numV numA outP oldOutP oDeg zoh zoListP zoDeg maxOldDeg maxZDeg oIdx zoIdx
      (fun j => let h := hOO (Nat.zero_lt_of_lt j.isLt)
        (hE_hi _ (shp_ge_add h.1 _)).trans (h.2.2 j))
      ⟨(hE_hi _ (shp_ge_add h32_zoh _)).trans hZOH.1,
        (hE_hi _ (shp_ge_add2 h32_zoh _ 1)).trans hZOH.2⟩
      (fun j => let h := hZOL (Nat.zero_lt_of_lt j.isLt)
        (hE_hi _ (shp_ge_add h.1 _)).trans (h.2.2 j))
      h32_init hm_lt hoh_w
      (fun hp => (hOO hp).1) (fun hp => lt_of_le_of_lt (hOO hp).2.1 hinit_w)
      h32_zoh (lt_of_le_of_lt hzohEnd hinit_w)
      (fun hp => (hZOL hp).1) (fun hp => lt_of_le_of_lt (hZOL hp).2.1 hinit_w)
      h300_out (by rw [Nat.add_assoc]; exact hin_w) hZOSum
      (fun hp => Or.inr (hOO hp).2.1) (Or.inr hzohEnd) (fun hp => Or.inr (hZOL hp).2.1)
      hih_le_out (fun hp => le_trans (hOO hp).2.1 hinit_le_out)
      (fun hp => le_trans (hZOL hp).2.1 hinit_le_out)
      hOLe hZOLe hMaxOld_half hNumV_half
      ((hfr0E _ (by decide) (by decide)).trans hWA) ((hfr0E _ (by decide) (by decide)).trans hV)
      ((hfr0E _ (by decide) (by decide)).trans hSN) hE_t6 hE_wh
      ((hfr0E _ (by decide) (by decide)).trans hCO) ((hfr0E _ (by decide) (by decide)).trans hHp)
      (le_trans (Nat.le_add_right _ _) hbE)
  have hbF := shp_rem_step hbE hrF
  have hwF := (evalMemStmt_props w R A u Dc hw1 rE _ wE om wF om rF heF hwE).2
  have hF_reg : ∀ s, 32 ≤ s → s < 300 → s ∉ padZeroSideClobs → wF s = wE s :=
    fun s hs1 hs2 hn => hfF s hs1 hn
      (Or.inl (shp_lt_300 hs2 (shp_ge_add h32_init _))) (Or.inl (shp_lt_300 hs2 h300_out))
  have hF_old : ∀ x, 300 ≤ x → x < hpInit → wF x = wm x := fun x hx hlt =>
    (hfF x (shp_32_300 hx) (shp_not_mem_300 (by decide) hx)
      (Or.inl (lt_of_lt_of_le hlt (Nat.le_add_right _ _)))
      (Or.inl (lt_of_lt_of_le hlt hinit_le_out))).trans (hE_hi x hx)
  have hF_inP : wF dvHeap = inP := hF_hp.trans (Nat.add_assoc _ _ _)
  have hinit_le_in : hpInit ≤ inP := le_trans hinit_le_out (Nat.le_add_right _ _)
  obtain ⟨wG, rG, heG, hrG, hG_hp, hG_i0, hG_i1, hG_io, hG_iz, hfG⟩ :=
    evalMemStmt_hBuildPadZeroSide (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rF)
      hw dvWorkB dvTmp7 dvAux0 dvStepLibEq (by decide) (by decide) (by decide)
      (shp_srg h294 (by decide)) (by decide) (by decide) (by decide) (by decide) hwF
      inHdrP m numV numA inP oldInP iDeg zih ziListP ziDeg maxOldDeg maxZDeg iIdx ziIdx
      (fun j => let h := hOI (Nat.zero_lt_of_lt j.isLt)
        (hF_old _ (shp_ge_add h.1 _) (shp_idx0_lt j.isLt (by decide) h.2.1)).trans (h.2.2 j))
      ⟨(hF_old _ (shp_ge_add h32_zih _) (shp_idx0_lt hm_lt (by decide) hzihEnd)).trans hZIH.1,
        (hF_old _ (shp_ge_add2 h32_zih _ 1) (shp_idx_lt hm_lt (by decide) hzihEnd)).trans hZIH.2⟩
      (fun j => let h := hZIL (Nat.zero_lt_of_lt j.isLt)
        (hF_old _ (shp_ge_add h.1 _) (shp_idx1_lt j.isLt h.2.1)).trans (h.2.2 j))
      h300_ih hm_lt hih_w
      (fun hp => (hOI hp).1) (fun hp => lt_of_le_of_lt (hOI hp).2.1 hinit_w)
      h32_zih (lt_of_le_of_lt hzihEnd hinit_w)
      (fun hp => (hZIL hp).1) (fun hp => lt_of_le_of_lt (hZIL hp).2.1 hinit_w)
      h300_in (by rw [Nat.add_assoc]; exact hOutP_w) hZISum
      (fun hp => Or.inr (le_trans (hOI hp).2.1 hinit_le_ih))
      (Or.inr (le_trans hzihEnd hinit_le_ih))
      (fun hp => Or.inr (le_trans (hZIL hp).2.1 hinit_le_ih))
      (le_trans hih_end_le (Nat.le_add_right _ _))
      (fun hp => le_trans (hOI hp).2.1 hinit_le_in)
      (fun hp => le_trans (hZIL hp).2.1 hinit_le_in)
      hILe hZILe hMaxOld_half hNumV_half
      ((hF_reg _ (by decide) (by decide) (by decide)).trans
        ((hfr0E _ (by decide) (by decide)).trans hWB))
      ((hF_reg _ (by decide) (by decide) (by decide)).trans
        ((hfr0E _ (by decide) (by decide)).trans hV))
      ((hF_reg _ (by decide) (by decide) (by decide)).trans
        ((hfr0E _ (by decide) (by decide)).trans hSN))
      ((hF_reg _ (by decide) (by decide) (by decide)).trans hvE)
      ((hF_reg _ (by decide) (by decide) (by decide)).trans hE_ax)
      ((hF_reg _ (by decide) (by decide) (by decide)).trans
        ((hfr0E _ (by decide) (by decide)).trans hSL))
      hF_inP hbF
  have hev : evalMemStmt w R A u Dc hBuildPadZeroVertBody wm om rem = some (wG, om, rG) :=
    hMemStmt_seq_eq hw1 hwm heA (hMemStmt_seq_eq hw1 hwA heB (hMemStmt_seq_eq hw1 hwB heC
      (hMemStmt_seq_eq hw1 hwC heD (hMemStmt_seq_eq hw1 hwD heE (hMemStmt_seq_eq hw1 hwE heF
        heG)))))
  have hrem_all := shp_rem_mono htot (shp_rem_chain hrA (shp_rem_chain hrB (shp_rem_chain hrC
    (shp_rem_chain hrD (shp_rem_chain hrE (shp_rem_chain hrF hrG))))))
  have hG_keep : ∀ x, 300 ≤ x → (x < inHdrP + 2 * m ∨ inHdrP + 2 * m + 2 ≤ x) → x < inP →
      wG x = wF x := fun x hx r1 r2 =>
    hfG x (shp_32_300 hx) (shp_not_mem_300 (by decide) hx) r1 (Or.inl r2)
  have hoh0_lt_ih : hpInit + 2 * m < inHdrP := shp_idx0_lt hm_lt (by decide) le_rfl
  have hoh1_lt_ih : hpInit + 2 * m + 1 < inHdrP := shp_idx_lt hm_lt (by decide) le_rfl
  have hih_le_in : inHdrP ≤ inP := le_trans hih_le_out (Nat.le_add_right _ _)
  have hihm2_le_out : inHdrP + 2 * m + 2 ≤ outP := shp_idx2_le hm_lt hih_end_le
  refine ⟨wG, rG, hev, hrem_all, hG_hp.trans (Nat.add_assoc _ _ _),
    (hG_keep _ (shp_ge_add h32_init _)
      (Or.inl (lt_of_lt_of_le hoh0_lt_ih (Nat.le_add_right _ _)))
      (lt_of_lt_of_le hoh0_lt_ih hih_le_in)).trans hF_o0,
    (hG_keep _ (shp_ge_add2 h32_init _ 1)
      (Or.inl (lt_of_lt_of_le hoh1_lt_ih (Nat.le_add_right _ _)))
      (lt_of_lt_of_le hoh1_lt_ih hih_le_in)).trans hF_o1,
    hG_i0, hG_i1,
    fun j => (hG_keep _ (shp_ge_add h300_out _)
      (Or.inr (le_trans hihm2_le_out (Nat.le_add_right _ _)))
      (shp_idx1_lt (lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)) le_rfl)).trans (hF_oo j),
    fun j => (hG_keep _ (shp_ge_add2 h300_out _ _)
      (Or.inr (le_trans hihm2_le_out (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
      (shp_idx1_lt j.isLt (le_of_eq (Nat.add_assoc _ _ _)))).trans (hF_oz j),
    hG_io, hG_iz, ?_⟩
  intro x hx hn ro ri rl
  exact (hfG x hx (shp_not_mem_sub (by decide) hn) ri
      (by rw [Nat.add_assoc]; exact shp_rg_split2 rl)).trans
    ((hfF x hx (shp_not_mem_sub (by decide) hn) ro
      (by rw [Nat.add_assoc]; exact shp_rg_split1 rl)).trans
      (hfr0E x hx (shp_not_mem_sub (by decide) hn)))

private lemma shp_pz_vertLoop {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (numV numA hpInit hpV0 oldVTbl zoh zih maxOldDeg maxZDeg : ℕ)
    (oDeg iDeg zoDeg ziDeg oldOutP oldInP zoListP ziListP : Fin numV → ℕ)
    (oIdx : ∀ k, Fin (oDeg k) → ℕ) (zoIdx : ∀ k, Fin (zoDeg k) → ℕ)
    (iIdx : ∀ k, Fin (iDeg k) → ℕ) (ziIdx : ∀ k, Fin (ziDeg k) → ℕ)
    (h32_init : 300 ≤ hpInit) (hV0_ge : hpInit + 2 * numV + 2 * numV ≤ hpV0)
    (hV0_w : hpV0 + ∑ k : Fin numV, ((oDeg k + zoDeg k) + (iDeg k + ziDeg k)) < 2 ^ w)
    (h32_vt : 300 ≤ oldVTbl) (hvtEnd : oldVTbl + 5 * numV ≤ hpInit)
    (h32_zoh : 300 ≤ zoh) (hzohEnd : zoh + 2 * numV ≤ hpInit)
    (h32_zih : 300 ≤ zih) (hzihEnd : zih + 2 * numV ≤ hpInit)
    (hRow : ∀ k : Fin numV, wm (oldVTbl + 5 * k.val) = oDeg k ∧
      wm (oldVTbl + 5 * k.val + 1) = iDeg k ∧
      wm (oldVTbl + 5 * k.val + 3) = oldOutP k ∧ wm (oldVTbl + 5 * k.val + 4) = oldInP k)
    (hOO : ∀ k, 0 < oDeg k → 300 ≤ oldOutP k ∧ oldOutP k + 2 * oDeg k ≤ hpInit ∧
      ∀ j : Fin (oDeg k), wm (oldOutP k + 2 * j.val) = oIdx k j)
    (hOI : ∀ k, 0 < iDeg k → 300 ≤ oldInP k ∧ oldInP k + 2 * iDeg k ≤ hpInit ∧
      ∀ j : Fin (iDeg k), wm (oldInP k + 2 * j.val) = iIdx k j)
    (hZOH : ∀ k : Fin numV, wm (zoh + 2 * k.val) = zoListP k ∧
      wm (zoh + 2 * k.val + 1) = zoDeg k)
    (hZOL : ∀ k, 0 < zoDeg k → 300 ≤ zoListP k ∧ zoListP k + zoDeg k ≤ hpInit ∧
      ∀ j : Fin (zoDeg k), wm (zoListP k + j.val) = zoIdx k j)
    (hZIH : ∀ k : Fin numV, wm (zih + 2 * k.val) = ziListP k ∧
      wm (zih + 2 * k.val + 1) = ziDeg k)
    (hZIL : ∀ k, 0 < ziDeg k → 300 ≤ ziListP k ∧ ziListP k + ziDeg k ≤ hpInit ∧
      ∀ j : Fin (ziDeg k), wm (ziListP k + j.val) = ziIdx k j)
    (hZOSum : ∀ k j, zoIdx k j + numA < 2 ^ w)
    (hZISum : ∀ k j, ziIdx k j + numA < 2 ^ w)
    (hDeg : ∀ k, oDeg k ≤ maxOldDeg ∧ iDeg k ≤ maxOldDeg ∧
      zoDeg k ≤ maxZDeg ∧ ziDeg k ≤ maxZDeg)
    (hMaxOld_half : maxOldDeg < 2 ^ (w - 1)) (hNumV_half : numV < 2 ^ (w - 1))
    (hP2 : wm dvP2 = numV) (hWG : wm dvWorkG = oldVTbl)
    (hWA : wm dvWorkA = hpInit) (hWB : wm dvWorkB = hpInit + 2 * numV)
    (hCO : wm dvCurOps2 = zoh) (hSL : wm dvStepLibEq = zih)
    (hSN : wm dvStageN = numA) (hHp : wm dvHeap = hpV0)
    {rem : ℕ}
    (hrem : 126 + numV * (900 + 200 * w + 2 * padZeroSideCost maxOldDeg maxZDeg w) ≤ rem) :
    let vSz : Fin numV → ℕ := fun k => (oDeg k + zoDeg k) + (iDeg k + ziDeg k)
    let inHdrP := hpInit + 2 * numV
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hForRange dvV dvVBnd (eC 0) (eV dvP2) hBuildPadZeroVertBody)
        wm om rem = some (wm', om, rem') ∧
      rem - (126 + numV * (900 + 200 * w + 2 * padZeroSideCost maxOldDeg maxZDeg w)) ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      wm' dvHeap = hpV0 + ∑ k : Fin numV, vSz k ∧
      (∀ k : Fin numV,
        let outP := hpV0 + finPrefixTake vSz k.val
        let inP := outP + (oDeg k + zoDeg k)
        wm' (hpInit + 2 * k.val) = outP ∧ wm' (hpInit + 2 * k.val + 1) = oDeg k + zoDeg k ∧
        wm' (inHdrP + 2 * k.val) = inP ∧ wm' (inHdrP + 2 * k.val + 1) = iDeg k + ziDeg k ∧
        (∀ j : Fin (oDeg k), wm' (outP + j.val) = oIdx k j) ∧
        (∀ j : Fin (zoDeg k), wm' (outP + oDeg k + j.val) = zoIdx k j + numA) ∧
        (∀ j : Fin (iDeg k), wm' (inP + j.val) = iIdx k j) ∧
        (∀ j : Fin (ziDeg k), wm' (inP + iDeg k + j.val) = ziIdx k j + numA)) ∧
      (∀ x, 32 ≤ x → x ∉ shp_pz_vLoopClobs →
        (x < hpInit ∨ inHdrP + 2 * numV ≤ x) →
        (x < hpV0 ∨ hpV0 + ∑ k : Fin numV, vSz k ≤ x) → wm' x = wm x) := by
  intro vSz inHdrP
  obtain ⟨hw1, _, h512, _⟩ := shp_w9 hw
  have h294 : 294 ≤ 2 ^ w := le_trans (by decide) h512
  have hV_w : numV < 2 ^ w :=
    lt_of_lt_of_le hNumV_half (Nat.pow_le_pow_right (by decide) (Nat.sub_le w 1))
  have h300_ih : 300 ≤ inHdrP := shp_ge_add h32_init _
  have hinit_le_ih : hpInit ≤ inHdrP := Nat.le_add_right _ _
  have hih_le_v0 : inHdrP ≤ hpV0 := le_trans (Nat.le_add_right _ _) hV0_ge
  have hinit_le_v0 : hpInit ≤ hpV0 := le_trans hinit_le_ih hih_le_v0
  have h300_v0 : 300 ≤ hpV0 := le_trans h32_init hinit_le_v0
  let sc := padZeroSideCost maxOldDeg maxZDeg w
  let stepC := 726 + 200 * w + 2 * sc
  have hcost_eq : (hExprCost w (eC 0) + 24) + (hExprCost w (eV dvP2) + 24) +
      ((numV - 0) * (stepC + 174) + 36) = 126 + numV * (900 + 200 * w + 2 * sc) :=
    shp_vl_cost_eq w numV sc
  let KOk : (ℕ → ℕ) → Fin numV → Prop := fun w0 k =>
    let outP := hpV0 + finPrefixTake vSz k.val
    let inP := outP + (oDeg k + zoDeg k)
    w0 (hpInit + 2 * k.val) = outP ∧ w0 (hpInit + 2 * k.val + 1) = oDeg k + zoDeg k ∧
    w0 (inHdrP + 2 * k.val) = inP ∧ w0 (inHdrP + 2 * k.val + 1) = iDeg k + ziDeg k ∧
    (∀ j : Fin (oDeg k), w0 (outP + j.val) = oIdx k j) ∧
    (∀ j : Fin (zoDeg k), w0 (outP + oDeg k + j.val) = zoIdx k j + numA) ∧
    (∀ j : Fin (iDeg k), w0 (inP + j.val) = iIdx k j) ∧
    (∀ j : Fin (ziDeg k), w0 (inP + iDeg k + j.val) = ziIdx k j + numA)
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun n w0 =>
    n ≤ numV ∧ w0 dvVBnd = numV ∧ w0 dvV = numV - n ∧
    w0 dvHeap = hpV0 + finPrefixTake vSz (numV - n) ∧
    (∀ k : Fin numV, k.val < numV - n → KOk w0 k) ∧
    (∀ x, 32 ≤ x → x ∉ shp_pz_vLoopClobs →
      (x < hpInit ∨ hpInit + 2 * (numV - n) ≤ x) →
      (x < inHdrP ∨ inHdrP + 2 * (numV - n) ≤ x) →
      (x < hpV0 ∨ hpV0 + finPrefixTake vSz (numV - n) ≤ x) → w0 x = wm x)
  obtain ⟨w', om', r', he, hr, hInv⟩ := evalMemStmt_hForRange_run (R := R) (A := A) (u := u)
    (Dc := Dc) hw1 dvV dvVBnd (shp_srg h294 (by decide)) (shp_srg h294 (by decide)) (by decide)
    (eC 0) (eV dvP2) hBuildPadZeroVertBody stepC (by decide) (by decide) trivial
    (shp_vi h294 (by decide)) wm om rem 0 numV hwm trivial
    (evalHExpr_const (lt_of_lt_of_le (by decide) h512))
    (fun w1 hw1' => ⟨trivial, shp_ev_var ((hw1' dvP2 (by decide) (by decide)).trans hP2)⟩)
    (Nat.zero_le _) hV_w Inv
    (fun n wA wB heq ⟨hn, hb, hi, hhp, hk, hf⟩ =>
      ⟨hn, (heq dvVBnd (by decide)).symm.trans hb, (heq dvV (by decide)).symm.trans hi,
        (heq dvHeap (by decide)).symm.trans hhp,
        fun k hkl => by
          obtain ⟨a0, a1, b0, b1, c0, c1, d0, d1⟩ := hk k hkl
          have h32v : 32 ≤ hpV0 + finPrefixTake vSz k.val := shp_32_300 (shp_ge_add h300_v0 _)
          exact ⟨(heq _ (shp_32_300 (shp_ge_add h32_init _))).symm.trans a0,
            (heq _ (shp_32_300 (shp_ge_add2 h32_init _ 1))).symm.trans a1,
            (heq _ (shp_32_300 (shp_ge_add h300_ih _))).symm.trans b0,
            (heq _ (shp_32_300 (shp_ge_add2 h300_ih _ 1))).symm.trans b1,
            fun j => (heq _ (shp_ge_add h32v _)).symm.trans (c0 j),
            fun j => (heq _ (shp_ge_add2 h32v _ _)).symm.trans (c1 j),
            fun j => (heq _ (shp_ge_add2 h32v _ _)).symm.trans (d0 j),
            fun j => (heq _ (shp_ge_add (shp_ge_add2 h32v _ _) _)).symm.trans (d1 j)⟩,
        fun x hx hn' r0 r1 r2 => (heq x hx).symm.trans (hf x hx hn' r0 r1 r2)⟩)
    (fun w0 hw0 => ⟨le_rfl,
      (hw0 dvVBnd (by decide)).trans (by simp),
      (hw0 dvV (by decide)).trans (by
        rw [Function.update_of_ne (by decide), Function.update_self, Nat.sub_zero, Nat.sub_self]),
      (hw0 dvHeap (by decide)).trans (by
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          Nat.sub_zero, Nat.sub_self, finPrefixTake_zero, Nat.add_zero]; exact hHp),
      fun k hkl => by
        rw [Nat.sub_zero, Nat.sub_self] at hkl; exact absurd hkl (Nat.not_lt_zero _),
      fun x hx hn' _ _ _ => by
        rw [hw0 x hx, Function.update_of_ne (shp_ne_of_not_mem (by decide) hn'),
          Function.update_of_ne (shp_ne_of_not_mem (by decide) hn')]⟩)
    (fun _ _ ⟨hn, hb, hi, _⟩ => ⟨hb, hi, fun hp => hi ▸ shp_sub_lt hp hn⟩)
    (fun n w0 om0 rem0 hn ⟨hn_le, hb, hi, hhp, hk, hf⟩ hw0 hrem0 => by
      let m := numV - n
      have hm_lt : m < numV := shp_sub_lt hn hn_le
      let kv : Fin numV := ⟨m, hm_lt⟩
      let outP := hpV0 + finPrefixTake vSz m
      have h300_out : 300 ≤ outP := shp_ge_add h300_v0 _
      have hpre_succ : finPrefixTake vSz (m + 1) = finPrefixTake vSz m + vSz kv :=
        finPrefixTake_succ vSz hm_lt
      have hpre_le : finPrefixTake vSz m + vSz kv ≤ ∑ k : Fin numV, vSz k :=
        hpre_succ ▸ finPrefixTake_le vSz (m + 1)
      have hout_end_w : outP + (oDeg kv + zoDeg kv) + (iDeg kv + ziDeg kv) < 2 ^ w := by
        have hle : outP + vSz kv ≤ hpV0 + ∑ k : Fin numV, vSz k := by
          dsimp only [outP]; rw [Nat.add_assoc]; exact Nat.add_le_add_left hpre_le hpV0
        rw [Nat.add_assoc outP]; exact lt_of_le_of_lt hle hV0_w
      have h0_reg : ∀ s, 32 ≤ s → s < 300 → s ∉ shp_pz_vLoopClobs → w0 s = wm s :=
        fun s hs1 hs2 hn' => hf s hs1 hn' (Or.inl (shp_lt_300 hs2 h32_init))
          (Or.inl (shp_lt_300 hs2 h300_ih)) (Or.inl (shp_lt_300 hs2 h300_v0))
      have h0_old : ∀ x, 300 ≤ x → x < hpInit → w0 x = wm x := fun x hx hlt =>
        hf x (shp_32_300 hx) (shp_not_mem_300 (by decide) hx) (Or.inl hlt)
          (Or.inl (lt_of_lt_of_le hlt hinit_le_ih)) (Or.inl (lt_of_lt_of_le hlt hinit_le_v0))
      have hd_k := hDeg kv
      have hr_k := hRow kv
      obtain ⟨wG, rG, heG, hrG, hG_hp, o0, o1, i0, i1, oo, oz, io, iz, hfG⟩ :=
        shp_pz_vertBody (R := R) (A := A) (u := u) (Dc := Dc) (om := om0) (rem := rem0)
          hw hw0 m numV numA hpInit oldVTbl zoh zih outP maxOldDeg maxZDeg
          (oDeg kv) (iDeg kv) (zoDeg kv) (ziDeg kv)
          (oldOutP kv) (oldInP kv) (zoListP kv) (ziListP kv)
          (oIdx kv) (zoIdx kv) (iIdx kv) (ziIdx kv)
          hm_lt h32_init h32_vt hvtEnd h32_zoh hzohEnd h32_zih hzihEnd
          (le_trans hV0_ge (Nat.le_add_right _ _)) hout_end_w
          ⟨(h0_old _ (shp_ge_add h32_vt _)
              (shp_idx0_lt hm_lt (by decide) hvtEnd)).trans hr_k.1,
            (h0_old _ (shp_ge_add2 h32_vt _ 1)
              (shp_idx_lt hm_lt (by decide) hvtEnd)).trans hr_k.2.1,
            (h0_old _ (shp_ge_add2 h32_vt _ 3)
              (shp_idx_lt hm_lt (by decide) hvtEnd)).trans hr_k.2.2.1,
            (h0_old _ (shp_ge_add2 h32_vt _ 4)
              (shp_idx_lt hm_lt (by decide) hvtEnd)).trans hr_k.2.2.2⟩
          (fun hp => let h := hOO kv hp; ⟨h.1, h.2.1,
            fun j => (h0_old _ (shp_ge_add h.1 _)
              (shp_idx0_lt j.isLt (by decide) h.2.1)).trans (h.2.2 j)⟩)
          (fun hp => let h := hOI kv hp; ⟨h.1, h.2.1,
            fun j => (h0_old _ (shp_ge_add h.1 _)
              (shp_idx0_lt j.isLt (by decide) h.2.1)).trans (h.2.2 j)⟩)
          ⟨(h0_old _ (shp_ge_add h32_zoh _)
              (shp_idx0_lt hm_lt (by decide) hzohEnd)).trans (hZOH kv).1,
            (h0_old _ (shp_ge_add2 h32_zoh _ 1)
              (shp_idx_lt hm_lt (by decide) hzohEnd)).trans (hZOH kv).2⟩
          (fun hp => let h := hZOL kv hp; ⟨h.1, h.2.1,
            fun j => (h0_old _ (shp_ge_add h.1 _)
              (shp_idx1_lt j.isLt h.2.1)).trans (h.2.2 j)⟩)
          ⟨(h0_old _ (shp_ge_add h32_zih _)
              (shp_idx0_lt hm_lt (by decide) hzihEnd)).trans (hZIH kv).1,
            (h0_old _ (shp_ge_add2 h32_zih _ 1)
              (shp_idx_lt hm_lt (by decide) hzihEnd)).trans (hZIH kv).2⟩
          (fun hp => let h := hZIL kv hp; ⟨h.1, h.2.1,
            fun j => (h0_old _ (shp_ge_add h.1 _)
              (shp_idx1_lt j.isLt h.2.1)).trans (h.2.2 j)⟩)
          (hZOSum kv) (hZISum kv) hd_k.1 hd_k.2.1 hd_k.2.2.1 hd_k.2.2.2
          hMaxOld_half hNumV_half hi
          ((h0_reg _ (by decide) (by decide) (by decide)).trans hWG)
          ((h0_reg _ (by decide) (by decide) (by decide)).trans hWA)
          ((h0_reg _ (by decide) (by decide) (by decide)).trans hWB)
          ((h0_reg _ (by decide) (by decide) (by decide)).trans hCO)
          ((h0_reg _ (by decide) (by decide) (by decide)).trans hSL)
          ((h0_reg _ (by decide) (by decide) (by decide)).trans hSN)
          hhp hrem0
      have hG_v : wG dvV = w0 dvV := hfG dvV (by decide) (by decide)
        (Or.inl (shp_lt_300 (by decide) (shp_ge_add h32_init _)))
        (Or.inl (shp_lt_300 (by decide) (shp_ge_add h300_ih _)))
        (Or.inl (shp_lt_300 (by decide) h300_out))
      have hG_b : wG dvVBnd = w0 dvVBnd := hfG dvVBnd (by decide) (by decide)
        (Or.inl (shp_lt_300 (by decide) (shp_ge_add h32_init _)))
        (Or.inl (shp_lt_300 (by decide) (shp_ge_add h300_ih _)))
        (Or.inl (shp_lt_300 (by decide) h300_out))
      have hm_eq : numV - (n - 1) = m + 1 := shp_sub_succ_eq hn hn_le
      have hupd : ∀ x, 300 ≤ x → Function.update wG dvV (w0 dvV + 1) x = wG x :=
        fun x hx => Function.update_of_ne (shp_ne_300 (by decide) hx) _ _
      have hG_hi : ∀ x, 300 ≤ x →
          (x < hpInit + 2 * m ∨ hpInit + 2 * m + 2 ≤ x) →
          (x < inHdrP + 2 * m ∨ inHdrP + 2 * m + 2 ≤ x) →
          x < outP → Function.update wG dvV (w0 dvV + 1) x = w0 x := fun x hx r0 r1 r2 =>
        (hupd x hx).trans (hfG x (shp_32_300 hx) (shp_not_mem_300 (by decide) hx)
          r0 r1 (Or.inl r2))
      have hout_eq : outP + (oDeg kv + zoDeg kv) + (iDeg kv + ziDeg kv) =
          hpV0 + (finPrefixTake vSz m + vSz kv) := by
        dsimp only [outP, vSz]; rw [Nat.add_assoc (hpV0 + _), Nat.add_assoc hpV0]
      refine ⟨wG, om0, rG, heG, hrG, hG_v, hG_b, le_trans (Nat.sub_le n 1) hn_le,
        ?_, ?_, ?_, ?_, ?_⟩
      · rw [Function.update_of_ne (by decide), hG_b, hb]
      · rw [Function.update_self, hi, hm_eq]
      · rw [Function.update_of_ne (by decide), hG_hp, hm_eq, hpre_succ]; exact hout_eq
      · intro k hkl
        rw [hm_eq] at hkl
        by_cases hlt : k.val < m
        · obtain ⟨a0, a1, b0, b1, c0, c1, d0, d1⟩ := hk k hlt
          have hpk : finPrefixTake vSz k.val + vSz k ≤ finPrefixTake vSz m :=
            (finPrefixTake_succ vSz k.isLt) ▸ finPrefixTake_mono vSz (Nat.succ_le_of_lt hlt)
          let kp := hpV0 + finPrefixTake vSz k.val
          let kip := kp + (oDeg k + zoDeg k)
          have h300_kp : 300 ≤ kp := shp_ge_add h300_v0 _
          have hpk' : kip + (iDeg k + ziDeg k) ≤ outP := by
            dsimp only [kip, kp, outP]
            rw [Nat.add_assoc (hpV0 + _), Nat.add_assoc hpV0]
            exact Nat.add_le_add_left hpk hpV0
          have hkip_le : kip ≤ outP := le_trans (Nat.le_add_right _ _) hpk'
          have hohm2_le_ih : hpInit + 2 * m + 2 ≤ inHdrP := shp_idx2_le hm_lt le_rfl
          have hihm2_le_v0 : inHdrP + 2 * m + 2 ≤ hpV0 := shp_idx2_le hm_lt hV0_ge
          have hohm2_le_kp : hpInit + 2 * m + 2 ≤ kp :=
            le_trans hohm2_le_ih (le_trans hih_le_v0 (Nat.le_add_right _ _))
          have hihm2_le_kp : inHdrP + 2 * m + 2 ≤ kp :=
            le_trans hihm2_le_v0 (Nat.le_add_right _ _)
          have hih_le_out : inHdrP ≤ outP := le_trans hih_le_v0 (Nat.le_add_right _ _)
          have hihm_le_out : inHdrP + 2 * m ≤ outP :=
            le_trans (le_trans (Nat.le_add_right _ _) hihm2_le_v0) (Nat.le_add_right _ _)
          have hohm_le_ih : hpInit + 2 * m ≤ inHdrP :=
            le_trans (Nat.le_add_right _ _) hohm2_le_ih
          have hok0 : hpInit + 2 * k.val < hpInit + 2 * m := shp_idx0_lt hlt (by decide) le_rfl
          have hok1 : hpInit + 2 * k.val + 1 < hpInit + 2 * m := shp_idx_lt hlt (by decide) le_rfl
          have hik0 : inHdrP + 2 * k.val < inHdrP + 2 * m := shp_idx0_lt hlt (by decide) le_rfl
          have hik1 : inHdrP + 2 * k.val + 1 < inHdrP + 2 * m := shp_idx_lt hlt (by decide) le_rfl
          have hG_kp : ∀ x, kp ≤ x → x < outP → Function.update wG dvV (w0 dvV + 1) x = w0 x :=
            fun x h1 h2 => hG_hi x (le_trans h300_kp h1)
              (Or.inr (le_trans hohm2_le_kp h1)) (Or.inr (le_trans hihm2_le_kp h1)) h2
          exact ⟨(hG_hi _ (shp_ge_add h32_init _) (Or.inl hok0)
              (Or.inl (lt_of_lt_of_le hok0 (le_trans hohm_le_ih (Nat.le_add_right _ _))))
              (lt_of_lt_of_le hok0 (le_trans hohm_le_ih hih_le_out))).trans a0,
            (hG_hi _ (shp_ge_add2 h32_init _ 1) (Or.inl hok1)
              (Or.inl (lt_of_lt_of_le hok1 (le_trans hohm_le_ih (Nat.le_add_right _ _))))
              (lt_of_lt_of_le hok1 (le_trans hohm_le_ih hih_le_out))).trans a1,
            (hG_hi _ (shp_ge_add h300_ih _)
              (Or.inr (le_trans hohm2_le_ih (Nat.le_add_right _ _)))
              (Or.inl hik0) (lt_of_lt_of_le hik0 hihm_le_out)).trans b0,
            (hG_hi _ (shp_ge_add2 h300_ih _ 1)
              (Or.inr (le_trans hohm2_le_ih (le_trans (Nat.le_add_right _ _)
                (Nat.le_add_right _ _))))
              (Or.inl hik1) (lt_of_lt_of_le hik1 hihm_le_out)).trans b1,
            fun j => (hG_kp _ (Nat.le_add_right _ _)
              (shp_idx1_lt (lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)) hkip_le)).trans (c0 j),
            fun j => (hG_kp _ (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
              (shp_idx1_lt j.isLt (le_trans (le_of_eq (Nat.add_assoc _ _ _)) hkip_le))).trans
              (c1 j),
            fun j => (hG_kp _ (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
              (shp_idx1_lt (lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)) hpk')).trans (d0 j),
            fun j => (hG_kp _ (le_trans (Nat.le_add_right _ _)
                (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
              (shp_idx1_lt j.isLt (le_trans (le_of_eq (Nat.add_assoc _ _ _)) hpk'))).trans (d1 j)⟩
        · have hkeq : k = kv := Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp hkl)
            (Nat.le_of_not_lt hlt))
          subst hkeq
          exact ⟨(hupd _ (shp_ge_add h32_init _)).trans o0,
            (hupd _ (shp_ge_add2 h32_init _ 1)).trans o1,
            (hupd _ (shp_ge_add h300_ih _)).trans i0,
            (hupd _ (shp_ge_add2 h300_ih _ 1)).trans i1,
            fun j => (hupd _ (shp_ge_add h300_out _)).trans (oo j),
            fun j => (hupd _ (shp_ge_add2 h300_out _ _)).trans (oz j),
            fun j => (hupd _ (shp_ge_add2 h300_out _ _)).trans (io j),
            fun j => (hupd _ (shp_ge_add (shp_ge_add2 h300_out _ _) _)).trans (iz j)⟩
      · intro x hx hn' r0 r1 r2
        rw [hm_eq] at r0 r1 r2
        rw [hpre_succ] at r2
        have r2' : x < hpV0 ∨ outP + vSz kv ≤ x := by
          dsimp only [outP]; rwa [Nat.add_assoc]
        rw [Function.update_of_ne (shp_ne_of_not_mem (by decide) hn')]
        exact (hfG x hx (shp_not_mem_sub (by decide) hn') (shp_rg_mul2_2 r0) (shp_rg_mul2_2 r1)
          (by
            rw [hout_eq]
            exact r2.imp (fun h => lt_of_lt_of_le h (Nat.le_add_right _ _)) id)).trans
          (hf x hx hn' (shp_rg_mul2_1 r0) (shp_rg_mul2_1 r1)
            (shp_rg_split1 r2')))
    (by rw [hcost_eq]; exact hrem)
  have hom : om' = om := evalMemStmt_hForRange_om_eq hw1 shp_vertBody_noStoreOut he
  rw [hom] at he
  rw [hcost_eq] at hr
  have hw' := (evalMemStmt_props w R A u Dc hw1 rem _ wm om w' om r' he hwm).2
  obtain ⟨_, _, _, hhp', hk', hf'⟩ := hInv
  rw [Nat.sub_zero, finPrefixTake_full] at hhp'
  refine ⟨w', r', he, hr, hw', hhp', fun k => hk' k (by simp),
    fun x hx hn' r0 r1 => hf' x hx hn' (shp_rg_pair_l r0) (shp_rg_pair_r r0)
      (by rw [Nat.sub_zero, finPrefixTake_full]; exact r1)⟩

private lemma shp_pz_epi {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (midFG numV nBitsP naoP hpLo : ℕ)
    (h32_mid : 300 ≤ midFG) (hMid_w : midFG + numV < 2 ^ w)
    (hHp : wm dvHeap = midFG) (hP2 : wm dvP2 = numV)
    (hWD : wm dvWorkD = nBitsP) (hWE : wm dvWorkE = naoP) (hDP : wm dvDescPtr = hpLo)
    {rem : ℕ} (hrem : 554 + numV * fillIdStepCost ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mSeqList shp_pz_epiList) wm om rem = some (wm', om, rem') ∧
      rem - (554 + numV * fillIdStepCost) ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧
      wm' dvWorkA = nBitsP ∧ wm' dvWorkB = midFG ∧ wm' dvWorkC = naoP ∧
      wm' dvWorkD = hpLo ∧ wm' dvHeap = midFG + numV ∧
      (∀ k : Fin numV, wm' (midFG + k.val) = k.val) ∧
      (∀ x, 32 ≤ x → x ∉ shp_pz_epiClobs → (x < midFG ∨ midFG + numV ≤ x) → wm' x = wm x) := by
  obtain ⟨hw1, hw4, h512, _⟩ := shp_w9 hw
  have h294 : 294 ≤ 2 ^ w := by omega
  have hcf : 200 + hExprCost w (eV dvWorkB) + hExprCost w (eV dvP2) + numV * fillIdStepCost =
      248 + numV * fillIdStepCost := rfl
  obtain ⟨w1, r1, he1, hr1, hw1', hv1, hf1⟩ := shp_a_var R A u Dc hw dvWorkB dvHeap
    (by decide) om rem hwm hHp (by omega)
  have h1_p2 := (hf1 dvP2 (by decide) (by decide)).trans hP2
  obtain ⟨w2, r2, he2, hr2, h2_ov, hf2⟩ := evalMemStmt_hFillIdArr (R := R) (A := A) (u := u)
    (Dc := Dc) (om := om) (rem := r1) hw4 (eV dvWorkB) (eV dvP2) (by decide) (by decide)
    (shp_vi h294 (by decide)) (shp_vi h294 (by decide)) hw1' midFG numV
    (fun _ => h32_mid) (fun _ => hMid_w) (by omega) ⟨trivial, shp_ev_var hv1⟩
    (fun w' hw' => ⟨trivial, shp_ev_var ((hw' dvP2 (by decide) (by decide) (by decide)).trans
      h1_p2)⟩) (by rw [hcf]; omega)
  rw [hcf] at hr2
  have hw2' := (evalMemStmt_props w R A u Dc hw1 r1 _ w1 om w2 om r2 he2 hw1').2
  have h2_reg : ∀ s, 32 ≤ s → s < 300 → s ∉ fillIdArrClobs → w2 s = w1 s :=
    fun s hs1 hs2 hn => hf2 s hs1 hn (Or.inl (shp_lt_300 hs2 h32_mid))
  have h2_wb := (h2_reg dvWorkB (by decide) (by decide) (by decide)).trans hv1
  have h2_p2 := (h2_reg dvP2 (by decide) (by decide) (by decide)).trans h1_p2
  obtain ⟨w3, r3, he3, hr3, hw3', hv3, hf3⟩ := shp_a_add_v R A u Dc hw dvHeap dvWorkB dvP2
    (by decide) (by decide) om r2 hw2' h2_wb h2_p2 hMid_w (by omega)
  have h3_wd := (hf3 dvWorkD (by decide) (by decide)).trans
    ((h2_reg dvWorkD (by decide) (by decide) (by decide)).trans
      ((hf1 dvWorkD (by decide) (by decide)).trans hWD))
  obtain ⟨w4, r4, he4, hr4, hw4', hv4, hf4⟩ := shp_a_var R A u Dc hw dvWorkA dvWorkD
    (by decide) om r3 hw3' h3_wd (by omega)
  have h4_we := (hf4 dvWorkE (by decide) (by decide)).trans
    ((hf3 dvWorkE (by decide) (by decide)).trans
      ((h2_reg dvWorkE (by decide) (by decide) (by decide)).trans
        ((hf1 dvWorkE (by decide) (by decide)).trans hWE)))
  obtain ⟨w5, r5, he5, hr5, hw5', hv5, hf5⟩ := shp_a_var R A u Dc hw dvWorkC dvWorkE
    (by decide) om r4 hw4' h4_we (by omega)
  have h5_dp := (hf5 dvDescPtr (by decide) (by decide)).trans
    ((hf4 dvDescPtr (by decide) (by decide)).trans
      ((hf3 dvDescPtr (by decide) (by decide)).trans
        ((h2_reg dvDescPtr (by decide) (by decide) (by decide)).trans
          ((hf1 dvDescPtr (by decide) (by decide)).trans hDP))))
  obtain ⟨w6, r6, he6, hr6, hw6', hv6, hf6⟩ := shp_a_var R A u Dc hw dvWorkD dvDescPtr
    (by decide) om r5 hw5' h5_dp (by omega)
  have hfr26 : ∀ x, 32 ≤ x → x ∉ [dvHeap, dvWorkA, dvWorkC, dvWorkD] → w6 x = w2 x :=
    fun x hx hn => (hf6 x hx (shp_ne_of_not_mem (by decide) hn)).trans
      ((hf5 x hx (shp_ne_of_not_mem (by decide) hn)).trans
        ((hf4 x hx (shp_ne_of_not_mem (by decide) hn)).trans
          (hf3 x hx (shp_ne_of_not_mem (by decide) hn))))
  have hev : evalMemStmt w R A u Dc (mSeqList shp_pz_epiList) wm om rem = some (w6, om, r6) :=
    hMemStmt_seq_eq hw1 hwm he1 (hMemStmt_seq_eq hw1 hw1' he2 (hMemStmt_seq_eq hw1 hw2' he3
      (hMemStmt_seq_eq hw1 hw3' he4 (hMemStmt_seq_eq hw1 hw4' he5 he6))))
  refine ⟨w6, r6, hev, by omega, hw6',
    (hf6 _ (by decide) (by decide)).trans ((hf5 _ (by decide) (by decide)).trans hv4),
    (hfr26 _ (by decide) (by decide)).trans h2_wb,
    (hf6 _ (by decide) (by decide)).trans hv5,
    hv6,
    (hf6 _ (by decide) (by decide)).trans ((hf5 _ (by decide) (by decide)).trans
      ((hf4 _ (by decide) (by decide)).trans hv3)),
    fun k => (hfr26 _ (by omega) (shp_not_mem_300 (by decide) (by omega))).trans (h2_ov k),
    fun x hx hn hrg => (hfr26 x hx (shp_not_mem_sub (by decide) hn)).trans
      ((hf2 x hx (shp_not_mem_sub (by decide) hn) hrg).trans
        (hf1 x hx (shp_ne_of_not_mem (by decide) hn)))⟩

lemma evalMemStmt_hBuildPadZero {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {sh : FGShape} (S : CanonSlots sh)
    {Z : Type} [Fintype Z] [DecidableEq Z] (zsrc zdst : Z → sh.Pos)
    (zOut : ∀ v, List {z : Z // zsrc z = v}) (zOut_nd : ∀ v, (zOut v).Nodup)
    (zOut_mem : ∀ v z, z ∈ zOut v)
    (zIn : ∀ v, List {z : Z // zdst z = v}) (zIn_nd : ∀ v, (zIn v).Nodup)
    (zIn_mem : ∀ v z, z ∈ zIn v)
    {lib : List TermCircuit} (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    {F : sh.Factors} (C : CanonSymFactors S F lib)
    {numV numA numZ : ℕ} (cV : Fin numV ≃ sh.Pos) (cA : Fin numA ≃ sh.Arc) (cZ : Fin numZ ≃ Z)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (oldFg opsPtr zOutHdrPtr zInHdrPtr zArcInPtr hpLo mid1 hpInit maxOldDeg maxZDeg maxArgs : ℕ)
    (zOutListPtrs zInListPtrs : Fin numV → ℕ)
    (hArgsC : ∀ v, ∀ op ∈ (C.p v).ops, op.argsLen ≤ maxArgs)
    (hArgs_half : maxArgs < 2 ^ (w - 1))
    (h32_lo : 300 ≤ hpLo) (hLoMid : hpLo ≤ mid1) (hMidInit : mid1 ≤ hpInit)
    (h32_ops : 300 ≤ opsPtr) (hOpsEnd : opsPtr + 4 * numV ≤ mid1)
    (h32_zoh : 300 ≤ zOutHdrPtr) (hzohEnd : zOutHdrPtr + 2 * numV ≤ hpInit)
    (h32_zih : 300 ≤ zInHdrPtr) (hzihEnd : zInHdrPtr + 2 * numV ≤ hpInit)
    (h32_zai : 0 < numZ → 300 ≤ zArcInPtr) (hzaiEnd : zArcInPtr + 3 * numZ ≤ hpInit)
    (hFG : FGMem wm oldFg S cV cA hpLo mid1)
    (hOpsArr : OpsArrMem wm opsPtr numV cV C hpLo mid1)
    (hZOutHdr : ∀ k : Fin numV, wm (zOutHdrPtr + 2 * k.val) = zOutListPtrs k ∧
      wm (zOutHdrPtr + 2 * k.val + 1) = (zOut (cV k)).length)
    (hZOutList : ∀ k : Fin numV, 0 < (zOut (cV k)).length →
      300 ≤ zOutListPtrs k ∧ zOutListPtrs k + (zOut (cV k)).length ≤ hpInit ∧
      ∀ j : Fin (zOut (cV k)).length,
        wm (zOutListPtrs k + j.val) = (cZ.symm ((zOut (cV k))[j.val]'j.isLt).1).val)
    (hZInHdr : ∀ k : Fin numV, wm (zInHdrPtr + 2 * k.val) = zInListPtrs k ∧
      wm (zInHdrPtr + 2 * k.val + 1) = (zIn (cV k)).length)
    (hZInList : ∀ k : Fin numV, 0 < (zIn (cV k)).length →
      300 ≤ zInListPtrs k ∧ zInListPtrs k + (zIn (cV k)).length ≤ hpInit ∧
      ∀ j : Fin (zIn (cV k)).length,
        wm (zInListPtrs k + j.val) = (cZ.symm ((zIn (cV k))[j.val]'j.isLt).1).val)
    (hZArcIn : ∀ z : Fin numZ,
      wm (zArcInPtr + 3 * z.val) = (cV.symm (zsrc (cZ z))).val ∧
      wm (zArcInPtr + 3 * z.val + 1) = (cV.symm (zdst (cZ z))).val ∧
      wm (zArcInPtr + 3 * z.val + 2) = 0)
    (hMaxOldDeg : ∀ v, S.outDeg v ≤ maxOldDeg ∧ S.inDeg v ≤ maxOldDeg)
    (hMaxZDeg : ∀ v, (zOut v).length ≤ maxZDeg ∧ (zIn v).length ≤ maxZDeg)
    (hDeg_half : maxOldDeg + maxZDeg < 2 ^ (w - 1))
    (hNumV_half : numV < 2 ^ (w - 1)) (hNumA_half : 3 * (numA + numZ) < 2 ^ (w - 1))
    (hNB_w : ∀ k : Fin numV, (S.padZero Z zsrc zdst zOut zOut_nd zOut_mem
      zIn zIn_nd zIn_mem).nBits (cV k) < 2 ^ w)
    (hWires : ∀ v, ((applyFlatStep (flatStep_padZero S Z zsrc zdst zOut zOut_nd zOut_mem
      zIn zIn_nd zIn_mem lib 2 hLibOK) heqLib hLibOK C).p v).numIn +
      ((applyFlatStep (flatStep_padZero S Z zsrc zdst zOut zOut_nd zOut_mem
      zIn zIn_nd zIn_mem lib 2 hLibOK) heqLib hLibOK C).p v).numHid < 2 ^ w)
    (hHpEnd : hpInit + (11 * numV + 14 * (numA + numZ) + 4) +
      (7 * numV + ∑ k : Fin numV, (3 * (S.outDeg (cV k) + S.inDeg (cV k)) + 3)) +
      (4 * numV + ∑ wIdx : Fin numV,
        (7 * ((applyFlatStep (flatStep_padZero S Z zsrc zdst zOut zOut_nd zOut_mem
          zIn zIn_nd zIn_mem lib 2 hLibOK) heqLib hLibOK C).p (cV wIdx)).ops.length +
          2 * (((applyFlatStep (flatStep_padZero S Z zsrc zdst zOut zOut_nd zOut_mem
            zIn zIn_nd zIn_mem lib 2 hLibOK) heqLib hLibOK C).p
            (cV wIdx)).ops.map (·.argsLen)).sum)) < 2 ^ w)
    (hFg : wm dvCurFg = oldFg) (hOps : wm dvCurOpsPtr = opsPtr) (hP2 : wm dvP2 = numV)
    (hWA : wm dvWorkA = zOutHdrPtr) (hWB : wm dvWorkB = zInHdrPtr)
    (hWC : wm dvWorkC = zArcInPtr) (hTD : wm dvTmpD = numZ)
    (hWD : wm dvWorkD = hpLo) (hHp : wm dvHeap = hpInit)
    {rem : ℕ}
    (hrem : buildPadZeroCost numV numA numZ maxOldDeg maxZDeg
      (∑ wIdx : Fin numV, ((applyFlatStep (flatStep_padZero S Z zsrc zdst zOut zOut_nd zOut_mem
        zIn zIn_nd zIn_mem lib 2 hLibOK) heqLib hLibOK C).p (cV wIdx)).ops.length)
      maxArgs w ≤ rem) :
    let St := flatStep_padZero S Z zsrc zdst zOut zOut_nd zOut_mem zIn zIn_nd zIn_mem
      lib 2 hLibOK
    let Cnext := applyFlatStep St heqLib hLibOK C
    let S' := S.padZero Z zsrc zdst zOut zOut_nd zOut_mem zIn zIn_nd zIn_mem
    let cA' : Fin (numA + numZ) ≃ (sh.padZeroShape Z zsrc zdst).Arc :=
      (finSumFinEquiv (m := numA) (n := numZ)).symm.trans (Equiv.sumCongr cA cZ)
    ∃ wm' rem',
      evalMemStmt w R A u Dc hBuildPadZero wm om rem = some (wm', om, rem') ∧
      rem - buildPadZeroCost numV numA numZ maxOldDeg maxZDeg
        (∑ wIdx : Fin numV, (Cnext.p (cV wIdx)).ops.length) maxArgs w ≤ rem' ∧
      FGMem wm' (wm' dvCurFg) S' cV cA' hpLo (wm' dvHeap) ∧
      300 ≤ wm' dvCurOpsPtr ∧
      wm' dvCurOpsPtr + 4 * numV ≤ wm' dvHeap ∧
      OpsArrMem wm' (wm' dvCurOpsPtr) numV (sh := sh.padZeroShape Z zsrc zdst) cV Cnext
        (wm' dvCurOpsPtr + 4 * numV) (wm' dvHeap) ∧
      hpInit ≤ wm' dvHeap ∧
      wm' dvHeap ≤ hpInit + (11 * numV + 14 * (numA + numZ) + 4) +
        (7 * numV + ∑ k : Fin numV, (3 * (S.outDeg (cV k) + S.inDeg (cV k)) + 3)) +
        (4 * numV + ∑ wIdx : Fin numV,
          (7 * (Cnext.p (cV wIdx)).ops.length +
            2 * ((Cnext.p (cV wIdx)).ops.map (·.argsLen)).sum)) ∧
      (∀ x, 32 ≤ x → x ∉ buildPadZeroClobs → (x < hpInit ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro St Cnext S' cA'
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have h32_init : 300 ≤ hpInit := le_trans h32_lo (le_trans hLoMid hMidInit)
  have hFG0 := hFG
  rcases hFG0 with ⟨_, hf_na, hf_lo, hf_r0, hf_r1, hf_r2, hfg_v, hfg_a⟩
  let oldVTbl := wm (oldFg + 2)
  let oldATbl := wm (oldFg + 3)
  let inHdrP := hpInit + 2 * numV
  let arcInP := inHdrP + 2 * numV
  let hpV0 := arcInP + 3 * (numA + numZ)
  let hpFG0 := hpV0 + 2 * (numA + numZ)
  let nBitsP := hpFG0 + 4 + 5 * numV + 3 * (numA + numZ)
  let naoP := nBitsP + numV
  let descSz := 7 * numV + ∑ k : Fin numV, (3 * (S.outDeg (cV k) + S.inDeg (cV k)) + 3)
  let opsSz := 4 * numV + ∑ wIdx : Fin numV,
    (7 * (Cnext.p (cV wIdx)).ops.length + 2 * ((Cnext.p (cV wIdx)).ops.map (·.argsLen)).sum)
  have hHpEnd' : hpInit + (11 * numV + 14 * (numA + numZ) + 4) + descSz + opsSz < 2 ^ w := hHpEnd
  have hHpTop : hpInit + (11 * numV + 14 * (numA + numZ) + 4) < 2 ^ w :=
    shp_lt_add_l (shp_lt_add_l hHpEnd')
  obtain ⟨hAZ_half, hA_half, hZ_half⟩ := shp_lt_of_3mul hNumA_half
  have hAZ_w : numA + numZ < 2 ^ w :=
    lt_of_lt_of_le hAZ_half (Nat.pow_le_pow_right (by decide) (Nat.sub_le w 1))
  obtain ⟨hha1, hha2⟩ := shp_pz_heap_arith hpInit numV (numA + numZ)
  have hinit_le_ih : hpInit ≤ inHdrP := Nat.le_add_right _ _
  have hih_le_ai : inHdrP ≤ arcInP := Nat.le_add_right _ _
  have hai_le_v0 : arcInP ≤ hpV0 := Nat.le_add_right _ _
  have hv0_le_fg : hpV0 ≤ hpFG0 := Nat.le_add_right _ _
  have hfg_le_nb : hpFG0 ≤ nBitsP :=
    le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have hnb_le_nao : nBitsP ≤ naoP := Nat.le_add_right _ _
  have hinit_le_ai : hpInit ≤ arcInP := le_trans hinit_le_ih hih_le_ai
  have hinit_le_v0 : hpInit ≤ hpV0 := le_trans hinit_le_ai hai_le_v0
  have hinit_le_fg : hpInit ≤ hpFG0 := le_trans hinit_le_v0 hv0_le_fg
  have hfg_end_eq : naoP + 2 * (numA + numZ) + 4 * (numA + numZ) =
      hpInit + 10 * numV + 14 * (numA + numZ) + 4 := hha1
  have htop10_le : hpInit + 10 * numV + 14 * (numA + numZ) + 4 ≤
      hpInit + (11 * numV + 14 * (numA + numZ) + 4) :=
    hha2 ▸ Nat.le_add_right _ numV
  have hfg_end_w : naoP + 2 * (numA + numZ) + 4 * (numA + numZ) < 2 ^ w :=
    lt_of_le_of_lt (hfg_end_eq ▸ htop10_le) hHpTop
  have hfg_w : hpFG0 < 2 ^ w := lt_of_le_of_lt
    (le_trans hfg_le_nb (le_trans hnb_le_nao
      (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))) hfg_end_w
  have hv0_w : hpV0 < 2 ^ w := lt_of_le_of_lt hv0_le_fg hfg_w
  have hinit_w : hpInit < 2 ^ w := lt_of_le_of_lt hinit_le_v0 hv0_w
  have h300_fg : 300 ≤ oldFg := le_trans h32_lo hf_lo
  have h300_vt : 300 ≤ oldVTbl := le_trans (shp_ge_add h300_fg 4) hf_r0
  have h300_at : 300 ≤ oldATbl := le_trans (shp_ge_add h300_vt _) hf_r1
  have hat_end : oldATbl + 3 * numA ≤ hpInit := le_trans hf_r2 hMidInit
  have hvt_end : oldVTbl + 5 * numV ≤ hpInit :=
    le_trans hf_r1 (le_trans (Nat.le_add_right _ _) hat_end)
  have hvt_w : oldVTbl < 2 ^ w :=
    lt_of_le_of_lt (le_trans (Nat.le_add_right _ _) hvt_end) hinit_w
  have h300_ih : 300 ≤ inHdrP := le_trans h32_init hinit_le_ih
  have h300_ai : 300 ≤ arcInP := le_trans h32_init hinit_le_ai
  have h300_v0 : 300 ≤ hpV0 := le_trans h32_init hinit_le_v0
  have h300_fg0 : 300 ≤ hpFG0 := le_trans h32_init hinit_le_fg
  have h32_nb : 300 ≤ nBitsP := le_trans h300_fg0 hfg_le_nb
  have h32_nao : 300 ≤ naoP := le_trans h32_nb hnb_le_nao
  have hMaxOld_half : maxOldDeg < 2 ^ (w - 1) := shp_lt_add_l hDeg_half
  let sumOps := ∑ wIdx : Fin numV, (Cnext.p (cV wIdx)).ops.length
  let cCopy := (3 * numA + 3 * numZ) * copyWordStepCost
  let cLoop := numV * (900 + 200 * w + 2 * padZeroSideCost maxOldDeg maxZDeg w)
  let cFG := buildFGFromListsCost numV (numA + numZ) (maxOldDeg + maxZDeg) w
  let cFill := numV * fillIdStepCost
  let cExec := runUnitArcStepAndExecCost numV maxOldDeg sumOps maxArgs w
  have htot : 654 + ((198 * w + 774) + ((198 * w + 980 + cCopy) + ((126 + cLoop) +
      (cFG + ((554 + cFill) + (cExec + 48)))))) ≤
      buildPadZeroCost numV numA numZ maxOldDeg maxZDeg sumOps maxArgs w :=
    shp_pz_cost_le w cCopy cLoop cFG cFill cExec
  have hb0 := le_trans htot hrem
  -- Phase 1: prologue 1 (stmts 1..8)
  obtain ⟨w1, r1, he1, hr1, hw1', h1_dp, h1_co, h1_sl, h1_tr, h1_sm, h1_sn, h1_wg, h1_wf, hf1⟩ :=
    shp_pz_pro1 (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem) hw hwm
      oldFg hpLo zOutHdrPtr zInHdrPtr zArcInPtr numZ numA oldVTbl oldATbl
      h300_fg (shp_pz_fg3_lt hf_r0 hvt_w) hf_na rfl rfl hFg hWA hWB hWC hWD hTD
      (le_trans (Nat.le_add_right _ _) hb0)
  have hb1 := shp_rem_step hb0 hr1
  -- Phase 2: prologue 2 (stmts 9..13)
  obtain ⟨w2, r2, he2, hr2, hw2', h2_wa, h2_wb, h2_wc, h2_td, h2_hp, hf2⟩ :=
    shp_pz_pro2 (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r1) hw hw1'
      hpInit numV numA numZ hNumV_half hAZ_half hv0_w
      ((hf1 _ (by decide) (by decide)).trans hHp) ((hf1 _ (by decide) (by decide)).trans hP2)
      h1_sn h1_sm (le_trans (Nat.le_add_right _ _) hb1)
  have hb2 := shp_rem_step hb1 hr2
  have h2_hi : ∀ x, 300 ≤ x → w2 x = wm x := fun x hx =>
    (hf2 x (shp_32_300 hx) (shp_not_mem_300 (by decide) hx)).trans
      (hf1 x (shp_32_300 hx) (shp_not_mem_300 (by decide) hx))
  -- Phase 3: copy old and zero arc tables (stmts 14..15)
  obtain ⟨w3, r3, he3, hr3, hw3', h3_oa, h3_za, hf3⟩ :=
    shp_pz_copy (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r2) hw hw2'
      oldATbl zArcInPtr arcInP numA numZ h300_at (le_trans hat_end hinit_le_ai)
      h32_zai (le_trans hzaiEnd hinit_le_ai) h300_ai hv0_w hA_half hZ_half
      ((hf2 _ (by decide) (by decide)).trans h1_wf) h2_wc
      ((hf2 _ (by decide) (by decide)).trans h1_tr)
      ((hf2 _ (by decide) (by decide)).trans h1_sn)
      ((hf2 _ (by decide) (by decide)).trans h1_sm)
      (le_trans (Nat.le_add_right _ _) hb2)
  have hb3 := shp_rem_step hb2 hr3
  have h3_reg : ∀ s, 32 ≤ s → s < 300 → s ∉ copyWordRangeClobs → w3 s = w2 s :=
    fun s hs1 hs2 hn => hf3 s hs1 hn (Or.inl (shp_lt_300 hs2 h300_ai))
  have h3_old : ∀ x, 300 ≤ x → x < hpInit → w3 x = wm x := fun x hx hlt =>
    (hf3 x (shp_32_300 hx) (shp_not_mem_300 (by decide) hx)
      (Or.inl (lt_of_lt_of_le hlt hinit_le_ai))).trans (h2_hi x hx)
  -- Phase 4: vertex slot-list loop (stmt 16)
  let oDeg : Fin numV → ℕ := fun k => S.outDeg (cV k)
  let iDeg : Fin numV → ℕ := fun k => S.inDeg (cV k)
  let zoDeg : Fin numV → ℕ := fun k => (zOut (cV k)).length
  let ziDeg : Fin numV → ℕ := fun k => (zIn (cV k)).length
  let vSz : Fin numV → ℕ := fun k => (oDeg k + zoDeg k) + (iDeg k + ziDeg k)
  have hsum_vSz : ∑ k : Fin numV, vSz k = 2 * (numA + numZ) := by
    calc ∑ k : Fin numV, vSz k
        = ∑ k : Fin numV, (S'.outDeg (cV k) + S'.inDeg (cV k)) := rfl
      _ = ∑ k : Fin numV, S'.outDeg (cV k) + ∑ k : Fin numV, S'.inDeg (cV k) :=
          Finset.sum_add_distrib
      _ = (numA + numZ) + (numA + numZ) := by
          rw [fg_sum_outDeg_eq S' cV cA', fg_sum_inDeg_eq S' cV cA']
      _ = 2 * (numA + numZ) := (shp_pz_2mul_2 _).1
  have hsum_s' : ∑ k : Fin numV, 2 * (S'.outDeg (cV k) + S'.inDeg (cV k)) =
      4 * (numA + numZ) := by
    rw [← Finset.mul_sum]
    change 2 * ∑ k : Fin numV, vSz k = _
    rw [hsum_vSz]; exact (shp_pz_2mul_2 _).2
  have h3_p2 : w3 dvP2 = numV := (h3_reg _ (by decide) (by decide) (by decide)).trans
    ((hf2 _ (by decide) (by decide)).trans ((hf1 _ (by decide) (by decide)).trans hP2))
  have h3_wa : w3 dvWorkA = hpInit := (h3_reg _ (by decide) (by decide) (by decide)).trans h2_wa
  have h3_wb : w3 dvWorkB = inHdrP := (h3_reg _ (by decide) (by decide) (by decide)).trans h2_wb
  have h3_wc : w3 dvWorkC = arcInP := (h3_reg _ (by decide) (by decide) (by decide)).trans h2_wc
  have h3_td : w3 dvTmpD = numA + numZ :=
    (h3_reg _ (by decide) (by decide) (by decide)).trans h2_td
  have h3_dp : w3 dvDescPtr = hpLo := (h3_reg _ (by decide) (by decide) (by decide)).trans
    ((hf2 _ (by decide) (by decide)).trans h1_dp)
  obtain ⟨w4, r4, he4, hr4, hw4', h4_hp, h4_k, hf4⟩ :=
    shp_pz_vertLoop (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r3) hw hw3'
      numV numA hpInit hpV0 oldVTbl zOutHdrPtr zInHdrPtr maxOldDeg maxZDeg
      oDeg iDeg zoDeg ziDeg
      (fun k => wm (oldVTbl + 5 * k.val + 3)) (fun k => wm (oldVTbl + 5 * k.val + 4))
      zOutListPtrs zInListPtrs
      (fun k j => (cA.symm (S.outSlots (cV k) j).1).val)
      (fun k j => (cZ.symm ((zOut (cV k))[j.val]'j.isLt).1).val)
      (fun k j => (cA.symm (S.inSlots (cV k) j).1).val)
      (fun k j => (cZ.symm ((zIn (cV k))[j.val]'j.isLt).1).val)
      h32_init hai_le_v0
      (by change hpV0 + ∑ k : Fin numV, vSz k < 2 ^ w; rw [hsum_vSz]; exact hfg_w)
      h300_vt hvt_end h32_zoh hzohEnd h32_zih hzihEnd
      (fun k => by
        have hk := hfg_v k
        exact ⟨(h3_old _ (shp_ge_add h300_vt _)
            (shp_idx0_lt k.isLt (by decide) hvt_end)).trans hk.1,
          (h3_old _ (shp_ge_add2 h300_vt _ 1)
            (shp_idx_lt k.isLt (by decide) hvt_end)).trans hk.2.1,
          h3_old _ (shp_ge_add2 h300_vt _ 3) (shp_idx_lt k.isLt (by decide) hvt_end),
          h3_old _ (shp_ge_add2 h300_vt _ 4) (shp_idx_lt k.isLt (by decide) hvt_end)⟩)
      (fun k hp => by
        obtain ⟨lo, hi, ho⟩ := (hfg_v k).2.2.2.1 hp
        have lo' := le_trans h32_lo lo; have hi' := le_trans hi hMidInit
        exact ⟨lo', hi', fun j => (h3_old _ (shp_ge_add lo' _)
          (shp_idx0_lt j.isLt (by decide) hi')).trans (ho j).1⟩)
      (fun k hp => by
        obtain ⟨lo, hi, ho⟩ := (hfg_v k).2.2.2.2 hp
        have lo' := le_trans h32_lo lo; have hi' := le_trans hi hMidInit
        exact ⟨lo', hi', fun j => (h3_old _ (shp_ge_add lo' _)
          (shp_idx0_lt j.isLt (by decide) hi')).trans (ho j).1⟩)
      (fun k => ⟨(h3_old _ (shp_ge_add h32_zoh _)
          (shp_idx0_lt k.isLt (by decide) hzohEnd)).trans (hZOutHdr k).1,
        (h3_old _ (shp_ge_add2 h32_zoh _ 1)
          (shp_idx_lt k.isLt (by decide) hzohEnd)).trans (hZOutHdr k).2⟩)
      (fun k hp => by
        obtain ⟨lo, hi, hz⟩ := hZOutList k hp
        exact ⟨lo, hi, fun j => (h3_old _ (shp_ge_add lo _)
          (shp_idx1_lt j.isLt hi)).trans (hz j)⟩)
      (fun k => ⟨(h3_old _ (shp_ge_add h32_zih _)
          (shp_idx0_lt k.isLt (by decide) hzihEnd)).trans (hZInHdr k).1,
        (h3_old _ (shp_ge_add2 h32_zih _ 1)
          (shp_idx_lt k.isLt (by decide) hzihEnd)).trans (hZInHdr k).2⟩)
      (fun k hp => by
        obtain ⟨lo, hi, hz⟩ := hZInList k hp
        exact ⟨lo, hi, fun j => (h3_old _ (shp_ge_add lo _)
          (shp_idx1_lt j.isLt hi)).trans (hz j)⟩)
      (fun k j => shp_pz_zsum_lt (cZ.symm ((zOut (cV k))[j.val]'j.isLt).1).isLt hAZ_w)
      (fun k j => shp_pz_zsum_lt (cZ.symm ((zIn (cV k))[j.val]'j.isLt).1).isLt hAZ_w)
      (fun k => ⟨(hMaxOldDeg (cV k)).1, (hMaxOldDeg (cV k)).2,
        (hMaxZDeg (cV k)).1, (hMaxZDeg (cV k)).2⟩)
      hMaxOld_half hNumV_half h3_p2
      ((h3_reg _ (by decide) (by decide) (by decide)).trans
        ((hf2 _ (by decide) (by decide)).trans h1_wg))
      h3_wa h3_wb
      ((h3_reg _ (by decide) (by decide) (by decide)).trans
        ((hf2 _ (by decide) (by decide)).trans h1_co))
      ((h3_reg _ (by decide) (by decide) (by decide)).trans
        ((hf2 _ (by decide) (by decide)).trans h1_sl))
      ((h3_reg _ (by decide) (by decide) (by decide)).trans
        ((hf2 _ (by decide) (by decide)).trans h1_sn))
      ((h3_reg _ (by decide) (by decide) (by decide)).trans h2_hp)
      (le_trans (Nat.le_add_right _ _) hb3)
  have hb4 := shp_rem_step hb3 hr4
  have h4_hp' : w4 dvHeap = hpFG0 := by
    change w4 dvHeap = hpV0 + ∑ k : Fin numV, vSz k at h4_hp
    rw [h4_hp, hsum_vSz]
  have h4_reg : ∀ s, 32 ≤ s → s < 300 → s ∉ shp_pz_vLoopClobs → w4 s = w3 s :=
    fun s hs1 hs2 hn => hf4 s hs1 hn (Or.inl (shp_lt_300 hs2 h32_init))
      (Or.inl (shp_lt_300 hs2 h300_v0))
  have hpk_le : ∀ k : Fin numV,
      hpV0 + finPrefixTake vSz k.val + (oDeg k + zoDeg k) + (iDeg k + ziDeg k) ≤ hpFG0 := by
    intro k
    have hpk : finPrefixTake vSz k.val + vSz k ≤ 2 * (numA + numZ) :=
      hsum_vSz ▸ (finPrefixTake_succ vSz k.isLt) ▸ finPrefixTake_le vSz (k.val + 1)
    rw [Nat.add_assoc (hpV0 + _), Nat.add_assoc hpV0]
    exact Nat.add_le_add_left hpk hpV0
  -- Phase 5: build new FG from lists (stmt 17)
  have h4_outList : ∀ k : Fin numV, 0 < S'.outDeg (cV k) →
      300 ≤ hpV0 + finPrefixTake vSz k.val ∧
      hpV0 + finPrefixTake vSz k.val + S'.outDeg (cV k) ≤ hpFG0 ∧
      ∀ j : Fin (S'.outDeg (cV k)),
        w4 (hpV0 + finPrefixTake vSz k.val + j.val) =
          (cA'.symm (S'.outSlots (cV k) j).1).val := by
    intro k _
    refine ⟨shp_ge_add h300_v0 _, le_trans (Nat.le_add_right _ _) (hpk_le k), fun j => ?_⟩
    by_cases hj : j.val < oDeg k
    · rw [(h4_k k).2.2.2.2.1 ⟨j.val, hj⟩]
      have hs := congrArg Subtype.val (padZero_outSlots_lt S Z zsrc zdst zOut zOut_nd zOut_mem
        zIn zIn_nd zIn_mem (cV k) ⟨j.val, hj⟩)
      change _ = ((padZeroArcEquiv cA cZ).symm (S'.outSlots (cV k) j).1).val
      rw [show (S'.outSlots (cV k) j).1 = .inl (S.outSlots (cV k) ⟨j.val, hj⟩).1 from hs,
        padZeroArcEquiv_symm_inl]
    · obtain ⟨hjz, hjsum⟩ := shp_pz_sub_lt_of_add (a := oDeg k) (b := zoDeg k) j.isLt hj
      rw [shp_pz_add_sub_eq _ _ _ (Nat.le_of_not_lt hj),
        (h4_k k).2.2.2.2.2.1 ⟨j.val - oDeg k, hjz⟩]
      have hjeq : j = ⟨S.outDeg (cV k) + (j.val - oDeg k), Nat.add_lt_add_left hjz _⟩ :=
        Fin.ext hjsum.symm
      have hs : (S'.outSlots (cV k) j).1 = .inr ((zOut (cV k))[j.val - oDeg k]'hjz).1 :=
        (congrArg (fun t => (S'.outSlots (cV k) t).1) hjeq).trans
          (congrArg Subtype.val (padZero_outSlots_ge S Z zsrc zdst zOut zOut_nd zOut_mem
            zIn zIn_nd zIn_mem (cV k) ⟨j.val - oDeg k, hjz⟩))
      change _ = ((padZeroArcEquiv cA cZ).symm (S'.outSlots (cV k) j).1).val
      rw [hs, padZeroArcEquiv_symm_inr, Nat.add_comm]
  have h4_inList : ∀ k : Fin numV, 0 < S'.inDeg (cV k) →
      300 ≤ hpV0 + finPrefixTake vSz k.val + (oDeg k + zoDeg k) ∧
      hpV0 + finPrefixTake vSz k.val + (oDeg k + zoDeg k) + S'.inDeg (cV k) ≤ hpFG0 ∧
      ∀ j : Fin (S'.inDeg (cV k)),
        w4 (hpV0 + finPrefixTake vSz k.val + (oDeg k + zoDeg k) + j.val) =
          (cA'.symm (S'.inSlots (cV k) j).1).val := by
    intro k _
    refine ⟨shp_ge_add2 h300_v0 _ _, hpk_le k, fun j => ?_⟩
    by_cases hj : j.val < iDeg k
    · rw [(h4_k k).2.2.2.2.2.2.1 ⟨j.val, hj⟩]
      have hs := congrArg Subtype.val (padZero_inSlots_lt S Z zsrc zdst zOut zOut_nd zOut_mem
        zIn zIn_nd zIn_mem (cV k) ⟨j.val, hj⟩)
      change _ = ((padZeroArcEquiv cA cZ).symm (S'.inSlots (cV k) j).1).val
      rw [show (S'.inSlots (cV k) j).1 = .inl (S.inSlots (cV k) ⟨j.val, hj⟩).1 from hs,
        padZeroArcEquiv_symm_inl]
    · obtain ⟨hjz, hjsum⟩ := shp_pz_sub_lt_of_add (a := iDeg k) (b := ziDeg k) j.isLt hj
      rw [shp_pz_add_sub_eq _ _ _ (Nat.le_of_not_lt hj),
        (h4_k k).2.2.2.2.2.2.2 ⟨j.val - iDeg k, hjz⟩]
      have hjeq : j = ⟨S.inDeg (cV k) + (j.val - iDeg k), Nat.add_lt_add_left hjz _⟩ :=
        Fin.ext hjsum.symm
      have hs : (S'.inSlots (cV k) j).1 = .inr ((zIn (cV k))[j.val - iDeg k]'hjz).1 :=
        (congrArg (fun t => (S'.inSlots (cV k) t).1) hjeq).trans
          (congrArg Subtype.val (padZero_inSlots_ge S Z zsrc zdst zOut zOut_nd zOut_mem
            zIn zIn_nd zIn_mem (cV k) ⟨j.val - iDeg k, hjz⟩))
      change _ = ((padZeroArcEquiv cA cZ).symm (S'.inSlots (cV k) j).1).val
      rw [hs, padZeroArcEquiv_symm_inr, Nat.add_comm]
  have h4_arcIn : ∀ e : Fin (numA + numZ),
      w4 (arcInP + 3 * e.val) = (cV.symm ((sh.padZeroShape Z zsrc zdst).src (cA' e))).val ∧
      w4 (arcInP + 3 * e.val + 1) = (cV.symm ((sh.padZeroShape Z zsrc zdst).dst (cA' e))).val ∧
      w4 (arcInP + 3 * e.val + 2) = (sh.padZeroShape Z zsrc zdst).b (cA' e) := by
    intro e
    have hkeep : ∀ d, d < 3 → w4 (arcInP + 3 * e.val + d) = w3 (arcInP + 3 * e.val + d) :=
      fun d hd =>
        let hx := shp_ge_add2 h300_ai (3 * e.val) d
        hf4 _ (shp_32_300 hx) (shp_not_mem_300 (by decide) hx)
          (Or.inr (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
          (Or.inl (shp_idx_lt e.isLt hd le_rfl))
    have hk0 : w4 (arcInP + 3 * e.val) = w3 (arcInP + 3 * e.val) := hkeep 0 (by decide)
    rw [hk0, hkeep 1 (by decide), hkeep 2 (by decide)]
    by_cases he : e.val < numA
    · let ea : Fin numA := ⟨e.val, he⟩
      obtain ⟨hm0, hm1, hm2⟩ := shp_pz_mul3_lt he
      have hceq : cA' e = .inl (cA ea) := padZeroArcEquiv_apply_lt cA cZ ea
      have ha0 := (h3_oa ⟨3 * e.val, hm0⟩).trans (h2_hi _ (shp_ge_add h300_at _))
      have ha1 := (h3_oa ⟨3 * e.val + 1, hm1⟩).trans (h2_hi _ (shp_ge_add h300_at _))
      have ha2 := (h3_oa ⟨3 * e.val + 2, hm2⟩).trans (h2_hi _ (shp_ge_add h300_at _))
      dsimp only at ha0 ha1 ha2
      rw [← Nat.add_assoc, ← Nat.add_assoc] at ha1 ha2
      rw [ha0, ha1, ha2, hceq]
      exact hfg_a ea
    · obtain ⟨hez, hesum⟩ := shp_pz_sub_lt_of_add e.isLt he
      let ez : Fin numZ := ⟨e.val - numA, hez⟩
      obtain ⟨hm0, hm1, hm2⟩ := shp_pz_mul3_lt hez
      have h32z := h32_zai (Nat.zero_lt_of_lt hez)
      have heeq : e = ⟨numA + ez.val, Nat.add_lt_add_left hez numA⟩ := Fin.ext hesum.symm
      have hceq : cA' e = .inr (cZ ez) := by
        rw [heeq]; exact padZeroArcEquiv_apply_ge cA cZ ez
      obtain ⟨ho0, ho1, ho2⟩ := shp_pz_arc_off (p := arcInP) (Nat.le_of_not_lt he)
      have hz0 := (h3_za ⟨3 * ez.val, hm0⟩).trans (h2_hi _ (shp_ge_add h32z _))
      have hz1 := (h3_za ⟨3 * ez.val + 1, hm1⟩).trans (h2_hi _ (shp_ge_add h32z _))
      have hz2 := (h3_za ⟨3 * ez.val + 2, hm2⟩).trans (h2_hi _ (shp_ge_add h32z _))
      dsimp only [ez] at hz0 hz1 hz2
      rw [ho0, ho1, ho2, hz0, hz1, hz2, ← Nat.add_assoc zArcInPtr, ← Nat.add_assoc zArcInPtr, hceq]
      exact hZArcIn ez
  obtain ⟨w5, r5, he5, hr5, h5_tfg, h5_wd, h5_we, h5_hp_lo, h5_hp_hi, h5_FGM, h5_nb, h5_naos,
      hf5⟩ := evalMemStmt_hBuildFGFromLists (R := R) (A := A) (u := u) (Dc := Dc)
      (om := om) (rem := r4) hw S' cV cA' hw4' hpInit inHdrP arcInP hpLo hpFG0
      (maxOldDeg + maxZDeg) (fun k => hpV0 + finPrefixTake vSz k.val)
      (fun k => hpV0 + finPrefixTake vSz k.val + (oDeg k + zoDeg k))
      h32_lo (le_trans (le_trans hLoMid hMidInit) hinit_le_fg)
      h32_init (le_trans hih_le_ai (le_trans hai_le_v0 hv0_le_fg))
      h300_ih (le_trans hai_le_v0 hv0_le_fg)
      h300_ai hv0_le_fg
      (fun k => ⟨(h4_k k).1, (h4_k k).2.1⟩) h4_outList
      (fun k => ⟨(h4_k k).2.2.1, (h4_k k).2.2.2.1⟩) h4_inList h4_arcIn
      (fun v => ⟨Nat.add_le_add (hMaxOldDeg v).1 (hMaxZDeg v).1,
        Nat.add_le_add (hMaxOldDeg v).2 (hMaxZDeg v).2⟩)
      hDeg_half hNumV_half hNumA_half
      (by rw [hsum_s']; exact hfg_end_w)
      hNB_w
      ((h4_reg _ (by decide) (by decide) (by decide)).trans h3_p2)
      ((h4_reg _ (by decide) (by decide) (by decide)).trans h3_td)
      ((h4_reg _ (by decide) (by decide) (by decide)).trans h3_wa)
      ((h4_reg _ (by decide) (by decide) (by decide)).trans h3_wb)
      ((h4_reg _ (by decide) (by decide) (by decide)).trans h3_wc)
      h4_hp' (le_trans (Nat.le_add_right _ _) hb4)
  have hb5 := shp_rem_step hb4 hr5
  have hw5' := (evalMemStmt_props w R A u Dc hw1 r4 _ w4 om w5 om r5 he5 hw4').2
  let midFG := w5 dvHeap
  have hmidFG_lo : naoP + 2 * (numA + numZ) ≤ midFG := h5_hp_lo
  have hmidFG_hi : midFG ≤ hpInit + 10 * numV + 14 * (numA + numZ) + 4 := by
    rw [hsum_s'] at h5_hp_hi; exact hfg_end_eq ▸ h5_hp_hi
  have hnao_le_mid : naoP ≤ midFG := le_trans (Nat.le_add_right _ _) hmidFG_lo
  have hfg_le_mid : hpFG0 ≤ midFG := le_trans hfg_le_nb (le_trans hnb_le_nao hnao_le_mid)
  have hinit_le_midFG : hpInit ≤ midFG := le_trans hinit_le_fg hfg_le_mid
  have h32_midFG : 300 ≤ midFG := le_trans h32_nao hnao_le_mid
  have h5_reg : ∀ s, 32 ≤ s → s < 300 → s ∉ buildFGFromListsClobs → w5 s = w4 s :=
    fun s hs1 hs2 hn => hf5 s hs1 hn (Or.inl (shp_lt_300 hs2 h300_fg0))
  have h5_p2 : w5 dvP2 = numV := (h5_reg _ (by decide) (by decide) (by decide)).trans
    ((h4_reg _ (by decide) (by decide) (by decide)).trans h3_p2)
  have h5_dp : w5 dvDescPtr = hpLo := (h5_reg _ (by decide) (by decide) (by decide)).trans
    ((h4_reg _ (by decide) (by decide) (by decide)).trans h3_dp)
  -- Phase 6: fill identity oldV array and load hRunUnitArcStepAndExec args (stmts 18..23)
  let midPre := midFG + numV
  have hmidPre_le : midPre ≤ hpInit + (11 * numV + 14 * (numA + numZ) + 4) :=
    hha2 ▸ Nat.add_le_add_right hmidFG_hi numV
  obtain ⟨w6, r6, he6, hr6, hw6', h6_wa, h6_wb, h6_wc, h6_wd, h6_hp, h6_ov, hf6⟩ :=
    shp_pz_epi (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r5) hw hw5'
      midFG numV nBitsP naoP hpLo h32_midFG (lt_of_le_of_lt hmidPre_le hHpTop)
      rfl h5_p2 h5_wd h5_we h5_dp (le_trans (Nat.le_add_right _ _) hb5)
  have hb6 := shp_rem_step hb5 hr6
  have hfr05 : ∀ x, 32 ≤ x → x ∉ shp_pz_pro1Clobs → x ∉ shp_pz_pro2Clobs →
      x ∉ copyWordRangeClobs → x ∉ shp_pz_vLoopClobs → x ∉ buildFGFromListsClobs →
      (x < hpInit ∨ midFG ≤ x) → w5 x = wm x := fun x hx n1 n2 n3 n4 n5 hrg =>
    (hf5 x hx n5 (shp_pz_rg_sub hinit_le_fg le_rfl hrg)).trans
      ((hf4 x hx n4 (shp_pz_rg_sub le_rfl (le_trans hai_le_v0 (le_trans hv0_le_fg hfg_le_mid)) hrg)
        (by change x < hpV0 ∨ hpV0 + ∑ k : Fin numV, vSz k ≤ x; rw [hsum_vSz]
            exact shp_pz_rg_sub hinit_le_v0 hfg_le_mid hrg)).trans
        ((hf3 x hx n3 (shp_pz_rg_sub hinit_le_ai (le_trans hv0_le_fg hfg_le_mid) hrg)).trans
          ((hf2 x hx n2).trans (hf1 x hx n1))))
  have h6_old : ∀ x, 300 ≤ x → x < hpInit → w6 x = wm x := fun x hx hlt =>
    (hf6 x (shp_32_300 hx) (shp_not_mem_300 (by decide) hx)
      (Or.inl (lt_of_lt_of_le hlt hinit_le_midFG))).trans
      (hfr05 x (shp_32_300 hx) (shp_not_mem_300 (by decide) hx)
        (shp_not_mem_300 (by decide) hx) (shp_not_mem_300 (by decide) hx)
        (shp_not_mem_300 (by decide) hx) (shp_not_mem_300 (by decide) hx) (Or.inl hlt))
  have h6_keep5 : ∀ x, 300 ≤ x → x < midFG → w6 x = w5 x := fun x hx hlt =>
    hf6 x (shp_32_300 hx) (shp_not_mem_300 (by decide) hx) (Or.inl hlt)
  have h6_cfg : w6 dvCurFg = oldFg :=
    (hf6 _ (by decide) (by decide) (Or.inl (shp_lt_300 (by decide) h32_midFG))).trans
      ((hfr05 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (Or.inl (shp_lt_300 (by decide) h32_init))).trans hFg)
  have h6_ops : w6 dvCurOpsPtr = opsPtr :=
    (hf6 _ (by decide) (by decide) (Or.inl (shp_lt_300 (by decide) h32_midFG))).trans
      ((hfr05 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (Or.inl (shp_lt_300 (by decide) h32_init))).trans hOps)
  have h6_p2 : w6 dvP2 = numV :=
    (hf6 _ (by decide) (by decide) (Or.inl (shp_lt_300 (by decide) h32_midFG))).trans h5_p2
  -- Phase 7: run unit-arc step and exec (stmt 24)
  let tgtOut : Fin numA → ℕ := fun e => w5 (naoP + 2 * e.val)
  let tgtIn : Fin numA → ℕ := fun e => w5 (naoP + 2 * e.val + 1)
  have hcp : ∀ w', St.copies w' ⟨0, Nat.zero_lt_one⟩ =
      ((List.finRange (S.outDeg w')).map fun i =>
        (S.outOff w' i, tgtOut (cA.symm (S.outSlots w' i).1), sh.b (S.outSlots w' i).1)) ++
      ((List.finRange (S.inDeg w')).map fun i =>
        (S.inOff w' i, tgtIn (cA.symm (S.inSlots w' i).1), sh.b (S.inSlots w' i).1)) := by
    intro w'
    refine flatStep_padZero_hCp S Z zsrc zdst zOut zOut_nd zOut_mem zIn zIn_nd zIn_mem
      lib 2 hLibOK cA tgtOut tgtIn (fun e => ?_) (fun e => ?_) w' ⟨0, Nat.zero_lt_one⟩
    · obtain ⟨⟨k0, j0, hs0, hv0⟩, _⟩ :=
        h5_naos ⟨e.val, Nat.lt_of_lt_of_le e.isLt (Nat.le_add_right _ _)⟩
      have hap : cA' ⟨e.val, Nat.lt_of_lt_of_le e.isLt (Nat.le_add_right _ _)⟩ = .inl (cA e) :=
        padZeroArcEquiv_apply_lt cA cZ e
      exact hv0.trans (canonSlots_outOff_eq_of_slot S' (hs0.trans hap))
    · obtain ⟨_, ⟨k1, j1, hs1, hv1⟩⟩ :=
        h5_naos ⟨e.val, Nat.lt_of_lt_of_le e.isLt (Nat.le_add_right _ _)⟩
      have hap : cA' ⟨e.val, Nat.lt_of_lt_of_le e.isLt (Nat.le_add_right _ _)⟩ = .inl (cA e) :=
        padZeroArcEquiv_apply_lt cA cZ e
      exact hv1.trans (canonSlots_inOff_eq_of_slot S' (hs1.trans hap))
  have h6_fg_old : FGMem w6 oldFg S cV cA hpLo mid1 :=
    fgMem_frame hFG (fun x hlo hhi => h6_old x (le_trans h32_lo hlo) (lt_of_lt_of_le hhi hMidInit))
  have h6_ops_old : OpsArrMem w6 opsPtr numV cV C hpLo mid1 :=
    opsArrMem_frame cV hOpsArr
      (fun x hlo hhi => h6_old x (le_trans h32_ops hlo)
        (lt_of_lt_of_le (lt_of_lt_of_le hhi hOpsEnd) hMidInit))
      (fun x hlo hhi => h6_old x (le_trans h32_lo hlo) (lt_of_lt_of_le hhi hMidInit))
  have hnao_2a : naoP + 2 * numA ≤ midFG := shp_pz_nao_le hmidFG_lo
  have hmid_le_pre : midFG ≤ midPre := Nat.le_add_right _ _
  obtain ⟨w7, r7, he7, hr7, h7_ops_lo, h7_ops_hi, h7_hp_lo, h7_hp_hi, h7_opsArr, hf7⟩ :=
    evalMemStmt_hRunUnitArcStepAndExec (R := R) (A := A) (u := u) (Dc := Dc)
      (om := om) (rem := r6) hw heqLib hLibOK C St cV cA cV id (fun _ => rfl)
      tgtOut tgtIn (fun _ => rfl) (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) hcp hw6'
      oldFg opsPtr nBitsP midFG naoP hpLo mid1 midPre maxOldDeg maxArgs hArgsC hArgs_half
      h32_lo hLoMid (le_trans hMidInit (le_trans hinit_le_midFG hmid_le_pre))
      h32_ops hOpsEnd h32_nb (le_trans hnao_le_mid hmid_le_pre)
      h32_midFG le_rfl h32_nao (le_trans hnao_2a hmid_le_pre)
      h6_fg_old h6_ops_old
      (fun k => (h6_keep5 _ (shp_ge_add h32_nb _)
        (shp_idx1_lt k.isLt hnao_le_mid)).trans (h5_nb k))
      (fun k => by rw [id_eq, cV.symm_apply_apply]; exact h6_ov k)
      (fun e => ⟨h6_keep5 _ (shp_ge_add h32_nao _) (shp_idx0_lt e.isLt (by decide) hnao_2a),
        h6_keep5 _ (shp_ge_add2 h32_nao _ 1) (shp_idx_lt e.isLt (by decide) hnao_2a)⟩)
      hMaxOldDeg hMaxOld_half hNumV_half hA_half hNumV_half hWires
      (shp_pz_hp_lt hmidPre_le hHpEnd')
      h6_cfg h6_ops h6_p2 h6_wa h6_wb h6_wc h6_wd h6_hp
      (le_trans (Nat.le_add_right _ _) hb6)
  have hb7 := shp_rem_step hb6 hr7
  have hw7' := (evalMemStmt_props w R A u Dc hw1 r6 _ w6 om w7 om r7 he7 hw6').2
  -- Phase 8: commit new dvCurFg (stmt 25)
  have h32_midPre : 300 ≤ midPre := le_trans h32_midFG (Nat.le_add_right _ _)
  have h7_tfg : w7 dvTmpFg = hpFG0 :=
    (hf7 _ (by decide) (by decide) (Or.inl (shp_lt_300 (by decide) h32_midPre))).trans
      ((hf6 _ (by decide) (by decide) (Or.inl (shp_lt_300 (by decide) h32_midFG))).trans h5_tfg)
  obtain ⟨w8, r8, he8, hr8, _, hv8, hf8⟩ := shp_a_var R A u Dc hw dvCurFg dvTmpFg
    (by decide) om r7 hw7' h7_tfg hb7
  -- Assemble mSeqList
  let tail78 : List MemStmt := [hRunUnitArcStepAndExec, hAssign dvCurFg (eV dvTmpFg)]
  have he78 : evalMemStmt w R A u Dc (mSeqList tail78) w6 om r6 = some (w8, om, r8) :=
    hMemStmt_seq_eq hw1 hw6' he7 he8
  have he68 := evalMemStmt_mSeqList_append hw1 shp_pz_epiList tail78
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
    w5 om w6 om w8 om r5 r6 r8 hw5' he6 he78
  let mid45 : List MemStmt :=
    [hForRange dvV dvVBnd (eC 0) (eV dvP2) hBuildPadZeroVertBody, hBuildFGFromLists]
  have he45 : evalMemStmt w R A u Dc (mSeqList mid45) w3 om r3 = some (w5, om, r5) :=
    hMemStmt_seq_eq hw1 hw3' he4 he5
  have he48 := evalMemStmt_mSeqList_append hw1 mid45 (shp_pz_epiList ++ tail78)
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) w3 om w5 om w8 om r3 r5 r8 hw3' he45 he68
  have he38 := evalMemStmt_mSeqList_append hw1 shp_pz_copyList
    (mid45 ++ (shp_pz_epiList ++ tail78)) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
    w2 om w3 om w8 om r2 r3 r8 hw2' he3 he48
  have he28 := evalMemStmt_mSeqList_append hw1 shp_pz_pro2List
    (shp_pz_copyList ++ (mid45 ++ (shp_pz_epiList ++ tail78)))
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
    w1 om w2 om w8 om r1 r2 r8 hw1' he2 he38
  have hev_all : evalMemStmt w R A u Dc hBuildPadZero wm om rem = some (w8, om, r8) :=
    evalMemStmt_mSeqList_append hw1 shp_pz_pro1List
      (shp_pz_pro2List ++ (shp_pz_copyList ++ (mid45 ++ (shp_pz_epiList ++ tail78))))
      (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) wm om w1 om w8 om rem r1 r8 hwm he1 he28
  have hrem_all := shp_rem_mono htot (shp_rem_chain hr1 (shp_rem_chain hr2 (shp_rem_chain hr3
    (shp_rem_chain hr4 (shp_rem_chain hr5 (shp_rem_chain hr6 (shp_rem_chain hr7 hr8)))))))
  have h8_hp : w8 dvHeap = w7 dvHeap := hf8 _ (by decide) (by decide)
  have h8_ops : w8 dvCurOpsPtr = w7 dvCurOpsPtr := hf8 _ (by decide) (by decide)
  have hmidFG_le_7 : midFG ≤ w7 dvHeap :=
    le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _)
      (le_trans h7_ops_lo (le_trans (Nat.le_add_right _ _) h7_hp_lo)))
  have h8_fgm : FGMem w8 hpFG0 S' cV cA' hpLo (w8 dvHeap) := by
    refine fgMem_mono le_rfl (h8_hp ▸ hmidFG_le_7) (fgMem_frame h5_FGM fun x hlo hhi => ?_)
    have hx300 : 300 ≤ x := le_trans h32_lo hlo
    exact (hf8 x (shp_32_300 hx300) (shp_ne_300 (by decide) hx300)).trans
      ((hf7 x (shp_32_300 hx300) (shp_not_mem_300 (by decide) hx300)
        (Or.inl (lt_of_lt_of_le hhi (Nat.le_add_right _ _)))).trans (h6_keep5 x hx300 hhi))
  have h32_ops7 : 300 ≤ w7 dvCurOpsPtr :=
    le_trans h32_midPre (le_trans (Nat.le_add_right _ _) h7_ops_lo)
  have h8_opsArr : OpsArrMem w8 (w8 dvCurOpsPtr) numV (sh := sh.padZeroShape Z zsrc zdst) cV Cnext
      (w8 dvCurOpsPtr + 4 * numV) (w8 dvHeap) := by
    rw [h8_ops, h8_hp]
    exact opsArrMem_frame (sh := sh.padZeroShape Z zsrc zdst) cV h7_opsArr
      (fun x hlo _ => hf8 x (shp_32_300 (le_trans h32_ops7 hlo))
        (shp_ne_300 (by decide) (le_trans h32_ops7 hlo)))
      (fun x hlo _ => hf8 x (shp_32_300 (le_trans (le_trans h32_ops7 (Nat.le_add_right _ _)) hlo))
        (shp_ne_300 (by decide) (le_trans (le_trans h32_ops7 (Nat.le_add_right _ _)) hlo)))
  have h7_ops_hi' : w7 dvCurOpsPtr ≤ midPre + descSz := h7_ops_hi
  have h7_hp_hi' : w7 dvHeap ≤ w7 dvCurOpsPtr + opsSz := by
    dsimp only [opsSz]; rw [← Nat.add_assoc]; exact h7_hp_hi
  refine ⟨w8, r8, hev_all, hrem_all, hv8 ▸ h8_fgm, h8_ops ▸ h32_ops7,
    by rw [h8_ops, h8_hp]; exact h7_hp_lo, h8_opsArr,
    h8_hp ▸ le_trans hinit_le_midFG hmidFG_le_7,
    h8_hp ▸ shp_pz_hp_chain hmidPre_le h7_ops_hi' h7_hp_hi' rfl, ?_⟩
  intro x hx hnot hrg
  rw [h8_hp] at hrg
  have hmidPre_le_7 : midPre ≤ w7 dvHeap :=
    le_trans (Nat.le_add_right _ _)
      (le_trans h7_ops_lo (le_trans (Nat.le_add_right _ _) h7_hp_lo))
  exact (hf8 x hx (shp_ne_of_not_mem (by decide) hnot)).trans
    ((hf7 x hx (shp_not_mem_sub (by decide) hnot)
      (hrg.imp (fun h => lt_of_lt_of_le h (le_trans hinit_le_midFG (Nat.le_add_right _ _)))
        id)).trans
      ((hf6 x hx (shp_not_mem_sub (by decide) hnot)
        (hrg.imp (fun h => lt_of_lt_of_le h hinit_le_midFG)
          (fun h => le_trans hmidPre_le_7 h))).trans
        (hfr05 x hx (shp_not_mem_sub (by decide) hnot) (shp_not_mem_sub (by decide) hnot)
          (shp_not_mem_sub (by decide) hnot) (shp_not_mem_sub (by decide) hnot)
          (shp_not_mem_sub (by decide) hnot)
          (hrg.imp id (fun h => le_trans hmidFG_le_7 h)))))

private def shc_varsInB : HExpr → Bool
  | .const _ => true
  | .var s => decide (32 ≤ s ∧ s < 294)
  | .bin _ e1 e2 => shc_varsInB e1 && shc_varsInB e2
  | .load e => shc_varsInB e
  | .descr e => shc_varsInB e

private lemma shc_vi {w : ℕ} (h294 : 294 ≤ 2 ^ w) :
    ∀ {e : HExpr}, shc_varsInB e = true → e.VarsIn 32 (2 ^ w)
  | .const _, _ => trivial
  | .var _, h => by
    simp only [shc_varsInB, decide_eq_true_eq] at h; exact ⟨h.1, lt_of_lt_of_le h.2 h294⟩
  | .bin _ _ _, h => by
    simp only [shc_varsInB, Bool.and_eq_true] at h; exact ⟨shc_vi h294 h.1, shc_vi h294 h.2⟩
  | .load e, h => shc_vi (e := e) h294 h
  | .descr e, h => shc_vi (e := e) h294 h
private lemma shc_vIn {hi s : ℕ} (hhi : 294 ≤ hi) (hs : 32 ≤ s ∧ s < 294) :
    (eV s).VarsIn 32 hi := ⟨hs.1, lt_of_lt_of_le hs.2 hhi⟩
private lemma shc_sLt {hi s : ℕ} (hhi : 294 ≤ hi) (hs : s < 294) : s < hi :=
  lt_of_lt_of_le hs hhi
private lemma shc_assign_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w)
    {dst : ℕ} {e : HExpr} (hd : dst < 294) (hsp : e.depth ≤ 32) (hv : shc_varsInB e = true) :
    (hAssign dst e).AllSlotsLt (2 ^ w) :=
  hAssign_allSlotsLt w dst e (lt_of_lt_of_le hd h294) h32 hsp (shc_vi h294 hv)
private lemma shc_for_mc {Bnd i b : ℕ} {lo hi : HExpr} {s : MemStmt}
    (h1 : 1 < Bnd) (hlo : lo.maxConst < Bnd) (hhi : hi.maxConst < Bnd) (hs : s.maxConst < Bnd) :
    (hForRange i b lo hi s).maxConst < Bnd := by
  rw [hForRange_maxConst]; exact max_lt hlo (max_lt hhi (max_lt h1 hs))
private lemma shc_notMem300 {l : List ℕ} (hl : ∀ x ∈ l, x < 300) {x : ℕ} (hx : 300 ≤ x) :
    x ∉ l := fun h => Nat.not_lt_of_ge hx (hl x h)
private lemma shc_subMem {l1 l2 : List ℕ} (hsub : ∀ x ∈ l1, x ∈ l2) {x : ℕ}
    (hx : x ∉ l2) : x ∉ l1 := fun h => hx (hsub x h)
private lemma shc_neOfNotMem {l : List ℕ} {x y : ℕ} (hy : y ∈ l) (hx : x ∉ l) : x ≠ y :=
  fun h => hx (h ▸ hy)
private lemma shc_w9 {w : ℕ} (hw : 9 ≤ w) : 1 ≤ w ∧ 2 ≤ w ∧ 4 ≤ w ∧ 294 ≤ 2 ^ w := by
  have h512 : 512 ≤ 2 ^ w :=
    le_trans (by decide : 512 ≤ 2 ^ 9) (Nat.pow_le_pow_right (by decide) hw)
  exact ⟨by omega, by omega, by omega, by omega⟩
private lemma shc_halfLt {w x : ℕ} (hw : 1 ≤ w) (hx : x < 2 ^ (w - 1)) : x < 2 ^ w :=
  lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
private lemma shc_ge32 {p : ℕ} (hp : 300 ≤ p) : 32 ≤ p := le_trans (by decide) hp
private lemma shc_geAdd {k a : ℕ} (ha : k ≤ a) (b : ℕ) : k ≤ a + b :=
  le_trans ha (Nat.le_add_right a b)
private lemma shc_geAdd2 {k a : ℕ} (ha : k ≤ a) (b c : ℕ) : k ≤ a + b + c :=
  shc_geAdd (shc_geAdd ha b) c
private lemma shc_lt300 {s p : ℕ} (hs : s < 300) (hp : 300 ≤ p) : s < p := lt_of_lt_of_le hs hp
private lemma shc_ne300 {s p : ℕ} (hs : s < 300) (hp : 300 ≤ p) : s ≠ p :=
  Nat.ne_of_lt (lt_of_lt_of_le hs hp)
private lemma shc_ne300' {s p : ℕ} (hs : s < 300) (hp : 300 ≤ p) : p ≠ s :=
  Nat.ne_of_gt (lt_of_lt_of_le hs hp)
private lemma shc_updHi {f : ℕ → ℕ} {s v x : ℕ} (hs : s < 300) (hx : 300 ≤ x) :
    Function.update f s v x = f x := Function.update_of_ne (shc_ne300' hs hx) _ _
private lemma shc_upd2_ne {f : ℕ → ℕ} {i b vi vb x : ℕ} (hxb : x ≠ b) (hxi : x ≠ i) :
    Function.update (Function.update f i vi) b vb x = f x := by
  rw [Function.update_of_ne hxb, Function.update_of_ne hxi]
private lemma shc_upd2_fst {f : ℕ → ℕ} {i b vi vb : ℕ} (hib : i ≠ b) :
    Function.update (Function.update f i vi) b vb i = vi := by
  rw [Function.update_of_ne hib, Function.update_self]
private lemma shc_frHeap {w1 w2 : ℕ → ℕ} {dst x : ℕ}
    (hf : ∀ a, 32 ≤ a → a ≠ dst → w2 a = w1 a) (hdst : dst < 300) (hx : 300 ≤ x) :
    w2 x = w1 x := hf x (shc_ge32 hx) (shc_ne300' hdst hx)

private lemma shc_addLtOfLe {p a b hi : ℕ} (h : p + b ≤ hi) (hab : a < b) : p + a < hi := by omega
private lemma shc_ltOfAddLt {a b hi : ℕ} (h : a + b < hi) : a < hi := by omega
private lemma shc_ltOf3Mul {a b : ℕ} (h : 3 * a < b) : a < b := by omega
private lemma shc_strideLe {p s i n hi : ℕ} (hi_lt : i < n) (hend : p + s * n ≤ hi) :
    p + s * i + s ≤ hi := by
  have hm : s * (i + 1) ≤ s * n := Nat.mul_le_mul_left s hi_lt
  rw [Nat.mul_add, Nat.mul_one] at hm; omega
private lemma shc_strideLt {p s i n d hi : ℕ} (hi_lt : i < n) (hd : d < s)
    (hend : p + s * n ≤ hi) : p + s * i + d < hi :=
  shc_addLtOfLe (shc_strideLe hi_lt hend) hd
private lemma shc_strideLt0 {p s i n hi : ℕ} (hi_lt : i < n) (hs : 0 < s)
    (hend : p + s * n ≤ hi) : p + s * i < hi := shc_strideLt hi_lt hs hend
private lemma shc_strideDisj {p s i n d lo hi : ℕ} (hi_lt : i < n) (hd : d < s)
    (h : p + s * n ≤ lo ∨ hi ≤ p) : p + s * i + d < lo ∨ hi ≤ p + s * i + d :=
  h.elim (fun h1 => Or.inl (shc_strideLt hi_lt hd h1)) (fun h2 => Or.inr (shc_geAdd2 h2 _ _))
private lemma shc_strideDisj0 {p s i n lo hi : ℕ} (hi_lt : i < n) (hs : 0 < s)
    (h : p + s * n ≤ lo ∨ hi ≤ p) : p + s * i < lo ∨ hi ≤ p + s * i :=
  shc_strideDisj hi_lt hs h
private lemma shc_linDisj {p i n lo hi : ℕ} (hi_lt : i < n)
    (h : p + n ≤ lo ∨ hi ≤ p) : p + i < lo ∨ hi ≤ p + i :=
  h.elim (fun h1 => Or.inl (shc_addLtOfLe h1 hi_lt)) (fun h2 => Or.inr (shc_geAdd h2 _))
private lemma shc_rgWiden {x lo1 hi1 lo2 hi2 : ℕ} (h1 : lo1 ≤ lo2) (h2 : hi2 ≤ hi1)
    (h : x < lo1 ∨ hi1 ≤ x) : x < lo2 ∨ hi2 ≤ x := by omega
private lemma shc_rgNe {x lo hi p : ℕ} (h1 : lo ≤ p) (h2 : p < hi)
    (h : x < lo ∨ hi ≤ x) : x ≠ p := by omega
private lemma shc_rgStride {x p s k : ℕ} (h : x < p ∨ p + s * (k + 1) ≤ x) :
    (x < p + s * k ∨ p + s * k + s ≤ x) ∧ (x < p ∨ p + s * k ≤ x) := by
  rw [Nat.mul_add, Nat.mul_one] at h; omega
private lemma shc_rgOfNe2 {x p : ℕ} (h0 : x ≠ p) (h1 : x ≠ p + 1) :
    x < p ∨ p + 2 ≤ x := by omega
private lemma shc_rgPairNe {x p e n : ℕ} (he : e < n) (h : x < p ∨ p + 2 * n ≤ x) :
    x ≠ p + 2 * e ∧ x ≠ p + 2 * e + 1 := by omega
private lemma shc_pairRg {p a b : ℕ} (hne : a ≠ b) :
    (p + 2 * a < p + 2 * b ∨ p + 2 * b + 2 ≤ p + 2 * a) ∧
    (p + 2 * a + 1 < p + 2 * b ∨ p + 2 * b + 2 ≤ p + 2 * a + 1) := by omega
private lemma shc_pairNe {p a b : ℕ} (hne : a ≠ b) :
    (p + 2 * a ≠ p + 2 * b ∧ p + 2 * a ≠ p + 2 * b + 1) ∧
    (p + 2 * a + 1 ≠ p + 2 * b ∧ p + 2 * a + 1 ≠ p + 2 * b + 1) := by omega
private lemma shc_subLt {m n : ℕ} (hn : 0 < n) (hle : n ≤ m) : m - n < m := by omega
private lemma shc_subPred {m n : ℕ} (hn : 0 < n) (hle : n ≤ m) :
    m - (n - 1) = m - n + 1 := by omega
private lemma shc_subPredLe {m n : ℕ} (hle : n ≤ m) : n - 1 ≤ m := by omega
private lemma shc_subZeroSelf (m : ℕ) : 0 = m - (m - 0) := by omega
private lemma shc_notLtSubZero {m x : ℕ} (h : x < m - (m - 0)) : False := by omega
private lemma shc_eqOfLtSucc {a b : ℕ} (h1 : a < b + 1) (h2 : ¬ a < b) : a = b := by omega

private lemma shc_remInit {sum tot r0 : ℕ} (hsum : sum ≤ tot) (hrem : tot ≤ r0) :
    sum + (r0 - tot) ≤ r0 := by omega
private lemma shc_headS {a b s r : ℕ} (h : (a + b) + s ≤ r) : a ≤ r := by omega
private lemma shc_tailS {a b s r0 r1 : ℕ} (h : (a + b) + s ≤ r0) (hr : r0 - a ≤ r1) :
    b + s ≤ r1 := by omega
private lemma shc_headL {a s r : ℕ} (h : a + s ≤ r) : a ≤ r := by omega
private lemma shc_tailL {a s r0 r1 : ℕ} (h : a + s ≤ r0) (hr : r0 - a ≤ r1) : s ≤ r1 := by omega
private lemma shc_headSEq {a a' b s r : ℕ} (heq : a' = a) (h : (a + b) + s ≤ r) : a' ≤ r := by
  rw [heq]; exact shc_headS h
private lemma shc_tailSEq {a a' b s r0 r1 : ℕ} (heq : a' = a) (h : (a + b) + s ≤ r0)
    (hr : r0 - a' ≤ r1) : b + s ≤ r1 := by rw [heq] at hr; exact shc_tailS h hr
private lemma shc_headLEq {a a' s r : ℕ} (heq : a' = a) (h : a + s ≤ r) : a' ≤ r := by
  rw [heq]; exact shc_headL h
private lemma shc_tailLEq {a a' s r0 r1 : ℕ} (heq : a' = a) (h : a + s ≤ r0)
    (hr : r0 - a' ≤ r1) : s ≤ r1 := by rw [heq] at hr; exact shc_tailL h hr
private lemma shc_for0VCost (w s n C : ℕ) (hC : 174 ≤ C) :
    (hExprCost w (eC 0) + 24) + (hExprCost w (eV s) + 24) + ((n - 0) * (C - 174 + 174) + 36) =
      126 + n * C := by
  rw [Nat.sub_zero, Nat.sub_add_cancel hC]; dsimp only [hExprCost]; omega

private lemma shc_evVar {w R A : ℕ} {Dc wm : ℕ → ℕ} {s v : ℕ} (h : wm s = v) :
    evalHExpr w R A Dc wm (eV s) = some v := by rw [evalHExpr_var, h]
private lemma shc_evAddC {w R A : ℕ} {Dc wm : ℕ → ℕ} {s c sv : ℕ}
    (hs : wm s = sv) (hsum : sv + c < 2 ^ w) :
    evalHExpr w R A Dc wm (eAdd (eV s) (eC c)) = some (sv + c) :=
  evalHExpr_add (shc_evVar hs) (evalHExpr_const (by omega)) hsum
private lemma shc_evAddV {w R A : ℕ} {Dc wm : ℕ → ℕ} {s1 s2 v1 v2 : ℕ}
    (h1 : wm s1 = v1) (h2 : wm s2 = v2) (hsum : v1 + v2 < 2 ^ w) :
    evalHExpr w R A Dc wm (eAdd (eV s1) (eV s2)) = some (v1 + v2) :=
  evalHExpr_add (shc_evVar h1) (shc_evVar h2) hsum
private lemma shc_evAddMul {w R A : ℕ} {Dc wm : ℕ → ℕ} {b c i bv iv : ℕ}
    (hb : wm b = bv) (hi : wm i = iv) (hc : c < 2 ^ w)
    (hiv : iv < 2 ^ (w - 1)) (hsum : bv + c * iv < 2 ^ w) :
    evalHExpr w R A Dc wm (eAdd (eV b) (eMul (eC c) (eV i))) = some (bv + c * iv) :=
  evalHExpr_add (shc_evVar hb)
    (evalHExpr_mul (evalHExpr_const hc) (shc_evVar hi) (by omega) hiv) hsum
private lemma shc_evAddMulC {w R A : ℕ} {Dc wm : ℕ → ℕ} {b c i d bv iv : ℕ}
    (hb : wm b = bv) (hi : wm i = iv) (hc : c < 2 ^ w)
    (hiv : iv < 2 ^ (w - 1)) (hsum : bv + c * iv + d < 2 ^ w) :
    evalHExpr w R A Dc wm (eAdd (eAdd (eV b) (eMul (eC c) (eV i))) (eC d)) =
      some (bv + c * iv + d) :=
  evalHExpr_add (shc_evAddMul hb hi hc hiv (by omega)) (evalHExpr_const (by omega)) hsum

private abbrev shc_APost (w R A u : ℕ) (Dc : ℕ → ℕ) (dst : ℕ) (e : HExpr)
    (cost : ℕ) (wm om : ℕ → ℕ) (rem val : ℕ) : Prop :=
  ∃ wm' rem', evalMemStmt w R A u Dc (hAssign dst e) wm om rem = some (wm', om, rem') ∧
    rem - cost ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = val ∧
    (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a)
private lemma shc_assign {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (dst : ℕ) (e : HExpr)
    (cost : ℕ) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {val : ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (hsp : e.depth ≤ 32) (hv : e.VarsIn 32 (2 ^ w)) (hl : e.LoadsGe 32 w R A Dc wm)
    (hev : evalHExpr w R A Dc wm e = some val) (hcost : hExprCost w e + 24 ≤ cost)
    (hrem : cost ≤ rem) : shc_APost w R A u Dc dst e cost wm om rem val := by
  obtain ⟨wm', rem', hev', hrem', hlt', hval', hfr'⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc) (dst := dst) (e := e)
      (om := om) (rem := rem) hw hsp hv hwm hl hev (le_trans hcost hrem)
  exact ⟨wm', rem', hev', by omega, hlt', hval', hfr'⟩
private lemma shc_assignC {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (dst c : ℕ)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) (hwm : ∀ a, wm a < 2 ^ w) (hc : c < 2 ^ w)
    (hrem : 42 ≤ rem) : shc_APost w R A u Dc dst (eC c) 42 wm om rem c :=
  shc_assign R A u Dc hw dst (eC c) 42 om rem hwm (by simp [HExpr.depth])
    trivial trivial (evalHExpr_const hc) (by dsimp only [hExprCost]; omega) hrem
private lemma shc_assignV {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (h294 : 294 ≤ 2 ^ w)
    (dst s : ℕ) (hs : 32 ≤ s ∧ s < 294) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hv : wm s = val) (hrem : 48 ≤ rem) :
    shc_APost w R A u Dc dst (eV s) 48 wm om rem val :=
  shc_assign R A u Dc hw dst (eV s) 48 om rem hwm (by simp [HExpr.depth])
    (shc_vIn h294 hs) trivial (shc_evVar hv) (by dsimp only [hExprCost]; omega) hrem
private lemma shc_assignAddV {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (h294 : 294 ≤ 2 ^ w)
    (dst s1 s2 : ℕ) (hs1 : 32 ≤ s1 ∧ s1 < 294) (hs2 : 32 ≤ s2 ∧ s2 < 294)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {v1 v2 : ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (h1 : wm s1 = v1) (h2 : wm s2 = v2) (hsum : v1 + v2 < 2 ^ w) (hrem : 114 ≤ rem) :
    shc_APost w R A u Dc dst (eAdd (eV s1) (eV s2)) 114 wm om rem (v1 + v2) :=
  shc_assign R A u Dc hw dst _ 114 om rem hwm (by simp [HExpr.depth])
    ⟨shc_vIn h294 hs1, shc_vIn h294 hs2⟩ ⟨trivial, trivial⟩ (shc_evAddV h1 h2 hsum)
    (by dsimp only [hExprCost]; omega) hrem
private lemma shc_assignAddMul {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (h294 : 294 ≤ 2 ^ w)
    (dst b c i : ℕ) (hb : 32 ≤ b ∧ b < 294) (hi : 32 ≤ i ∧ i < 294)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {bv iv : ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (hbv : wm b = bv) (hiv : wm i = iv) (hc : c < 294) (hih : iv < 2 ^ (w - 1))
    (hsum : bv + c * iv < 2 ^ w) (hrem : 66 * w + 204 ≤ rem) :
    shc_APost w R A u Dc dst (eAdd (eV b) (eMul (eC c) (eV i))) (66 * w + 204)
      wm om rem (bv + c * iv) :=
  shc_assign R A u Dc hw dst _ (66 * w + 204) om rem hwm (by simp [HExpr.depth])
    ⟨shc_vIn h294 hb, ⟨trivial, shc_vIn h294 hi⟩⟩ ⟨trivial, ⟨trivial, trivial⟩⟩
    (shc_evAddMul hbv hiv (shc_sLt h294 hc) hih hsum) (by dsimp only [hExprCost]; omega) hrem
private lemma shc_assignLoadAddC {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w)
    (h294 : 294 ≤ 2 ^ w) (dst s c : ℕ) (hs : 32 ≤ s ∧ s < 294)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {sv val : ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (hv : wm s = sv) (h32 : 32 ≤ sv + c) (hsum : sv + c < 2 ^ w) (hmem : wm (sv + c) = val)
    (hrem : 138 ≤ rem) : shc_APost w R A u Dc dst (eLoad (eAdd (eV s) (eC c))) 138 wm om rem val :=
  have ha := shc_evAddC (R := R) (A := A) (Dc := Dc) hv hsum
  shc_assign R A u Dc hw dst _ 138 om rem hwm (by simp [HExpr.depth]) ⟨shc_vIn h294 hs, trivial⟩
    ⟨⟨trivial, trivial⟩, sv + c, ha, h32⟩ ((evalHExpr_load ha).trans (congrArg some hmem))
    (by dsimp only [hExprCost]; omega) hrem
private lemma shc_assignLoadAddV {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w)
    (h294 : 294 ≤ 2 ^ w) (dst s1 s2 : ℕ) (hs1 : 32 ≤ s1 ∧ s1 < 294) (hs2 : 32 ≤ s2 ∧ s2 < 294)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {v1 v2 val : ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (h1 : wm s1 = v1) (h2 : wm s2 = v2) (h32 : 32 ≤ v1 + v2) (hsum : v1 + v2 < 2 ^ w)
    (hmem : wm (v1 + v2) = val) (hrem : 144 ≤ rem) :
    shc_APost w R A u Dc dst (eLoad (eAdd (eV s1) (eV s2))) 144 wm om rem val :=
  have ha := shc_evAddV (R := R) (A := A) (Dc := Dc) h1 h2 hsum
  shc_assign R A u Dc hw dst _ 144 om rem hwm (by simp [HExpr.depth])
    ⟨shc_vIn h294 hs1, shc_vIn h294 hs2⟩ ⟨⟨trivial, trivial⟩, v1 + v2, ha, h32⟩
    ((evalHExpr_load ha).trans (congrArg some hmem)) (by dsimp only [hExprCost]; omega) hrem
private lemma shc_assignLoadAddMul {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w)
    (h294 : 294 ≤ 2 ^ w) (dst b c i : ℕ) (hb : 32 ≤ b ∧ b < 294) (hi : 32 ≤ i ∧ i < 294)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {bv iv val : ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (hbv : wm b = bv) (hiv : wm i = iv) (hc : c < 294) (hih : iv < 2 ^ (w - 1))
    (h32 : 32 ≤ bv + c * iv) (hsum : bv + c * iv < 2 ^ w) (hmem : wm (bv + c * iv) = val)
    (hrem : 66 * w + 234 ≤ rem) :
    shc_APost w R A u Dc dst (eLoad (eAdd (eV b) (eMul (eC c) (eV i)))) (66 * w + 234)
      wm om rem val :=
  have ha := shc_evAddMul (R := R) (A := A) (Dc := Dc) hbv hiv (shc_sLt h294 hc) hih hsum
  shc_assign R A u Dc hw dst _ (66 * w + 234) om rem hwm (by simp [HExpr.depth])
    ⟨shc_vIn h294 hb, ⟨trivial, shc_vIn h294 hi⟩⟩ ⟨⟨trivial, ⟨trivial, trivial⟩⟩, bv + c * iv, ha,
      h32⟩ ((evalHExpr_load ha).trans (congrArg some hmem)) (by dsimp only [hExprCost]; omega) hrem
private lemma shc_assignLoadAddMulC {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w)
    (h294 : 294 ≤ 2 ^ w) (dst b c i d : ℕ) (hb : 32 ≤ b ∧ b < 294) (hi : 32 ≤ i ∧ i < 294)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {bv iv val : ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (hbv : wm b = bv) (hiv : wm i = iv) (hc : c < 294) (hih : iv < 2 ^ (w - 1))
    (h32 : 32 ≤ bv + c * iv + d) (hsum : bv + c * iv + d < 2 ^ w)
    (hmem : wm (bv + c * iv + d) = val) (hrem : 66 * w + 294 ≤ rem) :
    shc_APost w R A u Dc dst (eLoad (eAdd (eAdd (eV b) (eMul (eC c) (eV i))) (eC d)))
      (66 * w + 294) wm om rem val :=
  have ha := shc_evAddMulC (R := R) (A := A) (Dc := Dc) hbv hiv (shc_sLt h294 hc) hih hsum
  shc_assign R A u Dc hw dst _ (66 * w + 294) om rem hwm (by simp [HExpr.depth])
    ⟨⟨shc_vIn h294 hb, ⟨trivial, shc_vIn h294 hi⟩⟩, trivial⟩
    ⟨⟨⟨trivial, ⟨trivial, trivial⟩⟩, trivial⟩, bv + c * iv + d, ha, h32⟩
    ((evalHExpr_load ha).trans (congrArg some hmem)) (by dsimp only [hExprCost]; omega) hrem
private lemma shc_finPrefixTake_le {m : ℕ} (f : Fin m → ℕ) (q : ℕ) :
    finPrefixTake f q ≤ ∑ j : Fin m, f j :=
  Finset.sum_le_sum fun _ _ => by split_ifs <;> [exact le_rfl; exact Nat.zero_le _]

def hBuildCoarsenArcs : MemStmt :=
  hForRange dvI dvIBnd (eC 0) (eV dvStageN) (mSeqList
    [ hAssign dvTmp1 (eAdd (eV dvStageM) (eMul (eC 5) (eV dvI))),
      hAssign dvTmp2 (eAdd (eV dvWorkC) (eMul (eC 3) (eV dvI))),
      hStoreTriple (eV dvTmp2) (eLoad (eV dvTmp1))
        (eLoad (eAdd (eV dvTmp1) (eC 1))) (eLoad (eAdd (eV dvTmp1) (eC 2))) ])

def hBuildCoarsenTgt : MemStmt :=
  hForRange dvI dvIBnd (eC 0) (eV dvStageN) (mSeqList
    [ hAssign dvTmp1 (eAdd (eV dvStageM) (eMul (eC 5) (eV dvI))),
      hAssign dvTmp2 (eLoad (eAdd (eV dvWorkE) (eMul (eC 2) (eV dvI)))),
      hAssign dvTmp3 (eLoad (eAdd (eAdd (eV dvWorkE) (eMul (eC 2) (eV dvI))) (eC 1))),
      hAssign dvTmp4 (eLoad (eAdd (eV dvTmp1) (eC 3))),
      hAssign dvTmp5 (eLoad (eAdd (eV dvTmp1) (eC 4))),
      hAssign dvAcc1 (eC 0),
      hForRange dvJ dvJBnd (eC 0) (eV dvTmp5) (mSeqList
        [ hAssign dvTmp6 (eLoad (eAdd (eV dvTmp4) (eV dvJ))),
          hAssign dvTmp7 (eLoad (eAdd (eAdd (eV dvWorkF) (eMul (eC 3) (eV dvTmp6))) (eC 2))),
          hStorePair (eAdd (eV dvWorkC) (eMul (eC 2) (eV dvTmp6)))
            (eAdd (eV dvTmp2) (eV dvAcc1)) (eAdd (eV dvTmp3) (eV dvAcc1)),
          hAssign dvAcc1 (eAdd (eV dvAcc1) (eV dvTmp7)) ]) ])

def hBuildCoarsen : MemStmt :=
  mSeqList
    [ hAssign dvDescPtr (eV dvWorkD),
      hAssign dvStageM (eV dvWorkC),
      hAssign dvStageN (eV dvTmpD),
      hAssign dvTermRet (eLoad (eAdd (eV dvCurFg) (eC 1))),
      hAssign dvWorkC (eV dvHeap),
      hAssign dvHeap (eAdd (eV dvHeap) (eMul (eC 3) (eV dvStageN))),
      hBuildCoarsenArcs,
      hBuildFGFromLists,
      hAssign dvWorkF (eLoad (eAdd (eV dvCurFg) (eC 3))),
      hAssign dvWorkB (eV dvHeap),
      hFillIdArr (eV dvWorkB) (eV dvP2),
      hAssign dvWorkC (eAdd (eV dvWorkB) (eV dvP2)),
      hAssign dvHeap (eAdd (eV dvWorkC) (eMul (eC 2) (eV dvTermRet))),
      hBuildCoarsenTgt,
      hAssign dvWorkA (eV dvWorkD),
      hAssign dvWorkD (eV dvDescPtr),
      hRunUnitArcStepAndExec,
      hAssign dvCurFg (eV dvTmpFg) ]

lemma hBuildCoarsenArcs_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w) :
    hBuildCoarsenArcs.AllSlotsLt (2 ^ w) := by
  refine hForRange_allSlotsLt w dvI dvIBnd _ _ _ h32
    (shc_vIn h294 (by decide)) (shc_sLt h294 (by decide))
    (by decide) (by decide) trivial (shc_vIn h294 (by decide)) ?_
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact shc_assign_slt h32 h294 (by decide) (by decide) (by decide)
  · exact shc_assign_slt h32 h294 (by decide) (by decide) (by decide)
  · exact hStoreTriple_allSlotsLt w _ _ _ _ h32 (by decide) (by decide) (by decide) (by decide)
      (shc_vi h294 (by decide)) (shc_vi h294 (by decide))
      (shc_vi h294 (by decide)) (shc_vi h294 (by decide))

lemma hBuildCoarsenArcs_maxConst {Bnd : ℕ} (h5 : 5 < Bnd) :
    hBuildCoarsenArcs.maxConst < Bnd := by
  refine shc_for_mc (by omega) (by simp [HExpr.maxConst]; omega)
    (by simp [HExpr.maxConst]; omega) ?_
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · simp [hAssign_maxConst, HExpr.maxConst]; omega
  · simp [hAssign_maxConst, HExpr.maxConst]; omega
  · exact hStoreTriple_maxConst (by omega) (by simp [HExpr.maxConst]; omega)
      (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
      (by simp [HExpr.maxConst]; omega)

lemma hBuildCoarsenArcs_noStoreOut : hBuildCoarsenArcs.NoStoreOut = true := by
  refine hForRange_noStoreOut _ _ _ _ (MemStmt.noStoreOut_mSeqList _ fun s hs => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hStoreTriple_noStoreOut _ _ _ _

lemma hBuildCoarsenTgt_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w) :
    hBuildCoarsenTgt.AllSlotsLt (2 ^ w) := by
  refine hForRange_allSlotsLt w dvI dvIBnd _ _ _ h32
    (shc_vIn h294 (by decide)) (shc_sLt h294 (by decide))
    (by decide) (by decide) trivial (shc_vIn h294 (by decide)) ?_
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try exact shc_assign_slt h32 h294 (by decide) (by decide) (by decide)
  refine hForRange_allSlotsLt w dvJ dvJBnd _ _ _ h32
    (shc_vIn h294 (by decide)) (shc_sLt h294 (by decide))
    (by decide) (by decide) trivial (shc_vIn h294 (by decide)) ?_
  refine hAllSlotsLt_mSeqList _ fun t ht => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  all_goals try exact shc_assign_slt h32 h294 (by decide) (by decide) (by decide)
  exact hStorePair_allSlotsLt w _ _ _ h32 (by decide) (by decide) (by decide)
    (shc_vi h294 (by decide)) (shc_vi h294 (by decide)) (shc_vi h294 (by decide))

lemma hBuildCoarsenTgt_maxConst {Bnd : ℕ} (h5 : 5 < Bnd) :
    hBuildCoarsenTgt.maxConst < Bnd := by
  refine shc_for_mc (by omega) (by simp [HExpr.maxConst]; omega)
    (by simp [HExpr.maxConst]; omega) ?_
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [hAssign_maxConst, HExpr.maxConst]; omega)
  refine shc_for_mc (by omega) (by simp [HExpr.maxConst]; omega)
    (by simp [HExpr.maxConst]; omega) ?_
  refine mSeqList_maxConst_lt _ (by omega) fun t ht => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  all_goals try (simp [hAssign_maxConst, HExpr.maxConst]; omega)
  exact hStorePair_maxConst (by omega) (by simp [HExpr.maxConst]; omega)
    (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)

lemma hBuildCoarsenTgt_noStoreOut : hBuildCoarsenTgt.NoStoreOut = true := by
  refine hForRange_noStoreOut _ _ _ _ (MemStmt.noStoreOut_mSeqList _ fun s hs => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try exact hAssign_noStoreOut _ _
  refine hForRange_noStoreOut _ _ _ _ (MemStmt.noStoreOut_mSeqList _ fun t ht => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  all_goals try exact hAssign_noStoreOut _ _
  exact hStorePair_noStoreOut _ _ _

lemma hBuildCoarsen_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w) :
    hBuildCoarsen.AllSlotsLt (2 ^ w) := by
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
  all_goals try exact shc_assign_slt h32 h294 (by decide) (by decide) (by decide)
  · exact hBuildCoarsenArcs_allSlotsLt w h32 h294
  · exact hBuildFGFromLists_allSlotsLt w h32 h294
  · exact hFillIdArr_allSlotsLt w _ _ h32 h294 (by decide) (by decide)
      (shc_vIn h294 (by decide)) (shc_vIn h294 (by decide))
  · exact hBuildCoarsenTgt_allSlotsLt w h32 h294
  · exact hRunUnitArcStepAndExec_allSlotsLt w h32 h294

lemma hBuildCoarsen_maxConst {Bnd : ℕ} (h8 : 8 ≤ Bnd) :
    hBuildCoarsen.maxConst < Bnd := by
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [hAssign_maxConst, HExpr.maxConst]; omega)
  · exact hBuildCoarsenArcs_maxConst (by omega)
  · exact hBuildFGFromLists_maxConst (by omega)
  · exact hFillIdArr_maxConst (by omega) (by simp [HExpr.maxConst]; omega)
      (by simp [HExpr.maxConst]; omega)
  · exact hBuildCoarsenTgt_maxConst (by omega)
  · exact hRunUnitArcStepAndExec_maxConst h8

lemma hBuildCoarsen_noStoreOut : hBuildCoarsen.NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
  all_goals try exact hAssign_noStoreOut _ _
  · exact hBuildCoarsenArcs_noStoreOut
  · exact hBuildFGFromLists_noStoreOut
  · exact hFillIdArr_noStoreOut _ _
  · exact hBuildCoarsenTgt_noStoreOut
  · exact hRunUnitArcStepAndExec_noStoreOut

def coarsenArcsStepCost (w : ℕ) : ℕ := 200 * w + 1600
def coarsenTgtInnerStepCost (w : ℕ) : ℕ := 200 * w + 1500
def coarsenTgtOuterBaseCost (w : ℕ) : ℕ := 200 * w + 2000

def buildCoarsenCost (numV numA numC maxOldDeg maxCoDeg sumNextOps maxArgs w : ℕ) : ℕ :=
  2500 + 300 * w + numC * coarsenArcsStepCost w +
    buildFGFromListsCost numV numC maxCoDeg w +
    numV * fillIdStepCost +
    numC * coarsenTgtOuterBaseCost w + numA * coarsenTgtInnerStepCost w +
    runUnitArcStepAndExecCost numV maxOldDeg sumNextOps maxArgs w

def coarsenArcsClobs : List ℕ := [dvI, dvIBnd, dvTmp1, dvTmp2]

def coarsenTgtClobs : List ℕ :=
  [dvI, dvIBnd, dvJ, dvJBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvAcc1, dvTmp6, dvTmp7]

def buildCoarsenClobs : List ℕ :=
  [dvDescPtr, dvStageM, dvStageN, dvTermRet, dvWorkA, dvWorkB, dvWorkC, dvWorkD, dvWorkF,
    dvHeap, dvCurFg] ++ coarsenArcsClobs ++ buildFGFromListsClobs ++ fillIdArrClobs ++
    coarsenTgtClobs ++ runUnitArcStepAndExecClobs

private lemma shc_arcs_clobs_lt300 : ∀ x ∈ coarsenArcsClobs, x < 300 := by decide
private lemma shc_arcs_body_lt300 : ∀ x ∈ [dvTmp1, dvTmp2], x < 300 := by decide
private lemma shc_arcs_triple_cost (w : ℕ) :
    3 * hExprCost w (eV dvTmp2) + hExprCost w (eLoad (eV dvTmp1)) +
      hExprCost w (eLoad (eAdd (eV dvTmp1) (eC 1))) +
      hExprCost w (eLoad (eAdd (eV dvTmp1) (eC 2))) + 210 = 564 := by
  simp only [hExprCost]
private lemma shc_arcs_step_sum (w : ℕ) :
    (66 * w + 204) + ((66 * w + 204) + 564) ≤ coarsenArcsStepCost w - 174 := by
  dsimp only [coarsenArcsStepCost]; omega
private lemma shc_arcs_outer_sum (w numC : ℕ) :
    126 + numC * coarsenArcsStepCost w ≤ 200 + numC * coarsenArcsStepCost w := by omega

lemma evalMemStmt_hBuildCoarsenArcs {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (cInfoP cArcInP numC : ℕ)
    (srcFn dstFn bFn : Fin numC → ℕ)
    (hCI : ∀ c : Fin numC, wm (cInfoP + 5 * c.val) = srcFn c ∧
      wm (cInfoP + 5 * c.val + 1) = dstFn c ∧ wm (cInfoP + 5 * c.val + 2) = bFn c)
    (h32_ci : 0 < numC → 300 ≤ cInfoP) (hCi_w : 0 < numC → cInfoP + 5 * numC < 2 ^ w)
    (h32_ca : 0 < numC → 300 ≤ cArcInP) (hCa_w : 0 < numC → cArcInP + 3 * numC < 2 ^ w)
    (hDisj : 0 < numC → cInfoP + 5 * numC ≤ cArcInP ∨ cArcInP + 3 * numC ≤ cInfoP)
    (hNumC_w : numC < 2 ^ (w - 1))
    (hSM : wm dvStageM = cInfoP) (hSN : wm dvStageN = numC) (hWC : wm dvWorkC = cArcInP)
    {rem : ℕ} (hrem : 200 + numC * coarsenArcsStepCost w ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc hBuildCoarsenArcs wm om rem = some (wm', om, rem') ∧
      rem - (200 + numC * coarsenArcsStepCost w) ≤ rem' ∧
      (∀ c : Fin numC,
        wm' (cArcInP + 3 * c.val) = srcFn c ∧
        wm' (cArcInP + 3 * c.val + 1) = dstFn c ∧
        wm' (cArcInP + 3 * c.val + 2) = bFn c) ∧
      (∀ x, 32 ≤ x → x ∉ coarsenArcsClobs →
        (x < cArcInP ∨ cArcInP + 3 * numC ≤ x) → wm' x = wm x) := by
  obtain ⟨hw1, hw2, _, h294⟩ := shc_w9 hw
  have hnumC_w : numC < 2 ^ w := shc_halfLt hw1 hNumC_w
  let stepBody := mSeqList
    [ hAssign dvTmp1 (eAdd (eV dvStageM) (eMul (eC 5) (eV dvI))),
      hAssign dvTmp2 (eAdd (eV dvWorkC) (eMul (eC 3) (eV dvI))),
      hStoreTriple (eV dvTmp2) (eLoad (eV dvTmp1))
        (eLoad (eAdd (eV dvTmp1) (eC 1))) (eLoad (eAdd (eV dvTmp1) (eC 2))) ]
  let stepC := coarsenArcsStepCost w - 174
  have hfc := shc_for0VCost w dvStageN numC (coarsenArcsStepCost w)
    (by dsimp only [coarsenArcsStepCost]; omega)
  have hbo := shc_remInit (shc_arcs_outer_sum w numC) hrem
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun n w0 =>
    n ≤ numC ∧ w0 dvIBnd = numC ∧ w0 dvI = numC - n ∧
    w0 dvStageM = cInfoP ∧ w0 dvStageN = numC ∧ w0 dvWorkC = cArcInP ∧
    (∀ c : Fin numC, c.val < numC - n →
      w0 (cArcInP + 3 * c.val) = srcFn c ∧
      w0 (cArcInP + 3 * c.val + 1) = dstFn c ∧
      w0 (cArcInP + 3 * c.val + 2) = bFn c) ∧
    (∀ x, 32 ≤ x → x ∉ coarsenArcsClobs →
      (x < cArcInP ∨ cArcInP + 3 * (numC - n) ≤ x) → w0 x = wm x)
  have hfr_inv : ∀ n wA wB, (∀ x, 32 ≤ x → wA x = wB x) → Inv n wA → Inv n wB := by
    intro n wA wB heq ⟨hn, hb, hi, hsm, hsn, hwc, hc, hf⟩
    exact ⟨hn, (heq dvIBnd (by decide)).symm.trans hb, (heq dvI (by decide)).symm.trans hi,
      (heq dvStageM (by decide)).symm.trans hsm, (heq dvStageN (by decide)).symm.trans hsn,
      (heq dvWorkC (by decide)).symm.trans hwc,
      fun c hcl => let ha := shc_ge32 (h32_ca (Nat.zero_lt_of_lt c.isLt))
        ⟨(heq _ (shc_geAdd ha _)).symm.trans (hc c hcl).1,
         (heq _ (shc_geAdd2 ha _ _)).symm.trans (hc c hcl).2.1,
         (heq _ (shc_geAdd2 ha _ _)).symm.trans (hc c hcl).2.2⟩,
      fun x hx hn' r0 => (heq x hx).symm.trans (hf x hx hn' r0)⟩
  obtain ⟨wm1, om1, rem1, hev1, hrem1, hInv1⟩ :=
    evalMemStmt_hForRange_run (R := R) (A := A) (u := u) (Dc := Dc) hw1
      dvI dvIBnd (shc_vIn h294 (by decide)) (shc_vIn h294 (by decide)) (by decide)
      (eC 0) (eV dvStageN) stepBody stepC (by decide) (by decide) trivial
      (shc_vIn h294 (by decide)) wm om rem 0 numC hwm trivial
      (evalHExpr_const (Nat.two_pow_pos w))
      (fun w' hw' => ⟨trivial, shc_evVar ((hw' dvStageN (by decide) (by decide)).trans hSN)⟩)
      (Nat.zero_le _) hnumC_w Inv hfr_inv
      (fun w0 hw0 => ⟨Nat.sub_le _ _,
        (hw0 dvIBnd (by decide)).trans (Function.update_self _ _ _),
        (hw0 dvI (by decide)).trans ((shc_upd2_fst (by decide)).trans (shc_subZeroSelf numC)),
        (hw0 dvStageM (by decide)).trans ((shc_upd2_ne (by decide) (by decide)).trans hSM),
        (hw0 dvStageN (by decide)).trans ((shc_upd2_ne (by decide) (by decide)).trans hSN),
        (hw0 dvWorkC (by decide)).trans ((shc_upd2_ne (by decide) (by decide)).trans hWC),
        fun _ hcl => (shc_notLtSubZero hcl).elim,
        fun x hx hn' _ => (hw0 x hx).trans (shc_upd2_ne
          (shc_neOfNotMem (by decide) hn') (shc_neOfNotMem (by decide) hn'))⟩)
      (fun n w0 ⟨hn, hb, hi, _⟩ => ⟨hb, hi, fun hpos => hi ▸ shc_subLt hpos hn⟩)
      (fun n w0 om0 rem0 hn ⟨hn_le, hb, hi, hsm, hsn, hwc, hc, hf⟩ hw0 hrem0 => by
        let m := numC - n
        have hm_lt : m < numC := shc_subLt hn hn_le
        have hm_half : m < 2 ^ (w - 1) := lt_trans hm_lt hNumC_w
        let kc : Fin numC := ⟨m, hm_lt⟩
        have hpos : 0 < numC := Nat.zero_lt_of_lt hm_lt
        have h32i := h32_ci hpos; have hciW := le_of_lt (hCi_w hpos)
        have h32a := h32_ca hpos; have hcaW := le_of_lt (hCa_w hpos)
        have hdj := hDisj hpos
        have hci300 : 300 ≤ cInfoP + 5 * m := shc_geAdd h32i _
        have hca300 : 300 ≤ cArcInP + 3 * m := shc_geAdd h32a _
        have hci0_w : cInfoP + 5 * m < 2 ^ w := shc_strideLt0 hm_lt (by decide) hciW
        have hci1_w : cInfoP + 5 * m + 1 < 2 ^ w := shc_strideLt hm_lt (by decide) hciW
        have hci2_w : cInfoP + 5 * m + 2 < 2 ^ w := shc_strideLt hm_lt (by decide) hciW
        have hca0_w : cArcInP + 3 * m < 2 ^ w := shc_strideLt0 hm_lt (by decide) hcaW
        have hca2_w : cArcInP + 3 * m + 2 < 2 ^ w := shc_strideLt hm_lt (by decide) hcaW
        have hbi := shc_remInit (shc_arcs_step_sum w) hrem0
        obtain ⟨w1, r1, hevA, hrA, hw1_lt, hvA, hfA⟩ :=
          shc_assignAddMul R A u Dc hw1 h294 dvTmp1 dvStageM 5 dvI (by decide) (by decide)
            om0 rem0 hw0 hsm hi (by decide) hm_half hci0_w (shc_headS hbi)
        have hbi := shc_tailS hbi hrA
        have h1_wc : w1 dvWorkC = cArcInP := (hfA dvWorkC (by decide) (by decide)).trans hwc
        have h1_i : w1 dvI = m := (hfA dvI (by decide) (by decide)).trans hi
        obtain ⟨w2, r2, hevB, hrB, hw2_lt, hvB, hfB⟩ :=
          shc_assignAddMul R A u Dc hw1 h294 dvTmp2 dvWorkC 3 dvI (by decide) (by decide)
            om0 r1 hw1_lt h1_wc h1_i (by decide) hm_half hca0_w (shc_headS hbi)
        have hbi := shc_tailS hbi hrB
        have hfr02 : ∀ a, 32 ≤ a → a ∉ [dvTmp1, dvTmp2] → w2 a = w0 a := fun a ha hn' =>
          (hfB a ha (shc_neOfNotMem (by decide) hn')).trans
            (hfA a ha (shc_neOfNotMem (by decide) hn'))
        have h2_ci : ∀ d, d < 5 → w2 (cInfoP + 5 * m + d) = wm (cInfoP + 5 * m + d) :=
          fun d hd =>
            have hx300 : 300 ≤ cInfoP + 5 * m + d := shc_geAdd hci300 d
            (hfr02 _ (shc_ge32 hx300) (shc_notMem300 shc_arcs_body_lt300 hx300)).trans
              (hf _ (shc_ge32 hx300) (shc_notMem300 shc_arcs_clobs_lt300 hx300)
                (shc_rgWiden le_rfl
                  (Nat.add_le_add_left (Nat.mul_le_mul_left 3 (le_of_lt hm_lt)) _)
                  (shc_strideDisj hm_lt hd hdj)))
        have h2_t1 : w2 dvTmp1 = cInfoP + 5 * m := (hfB dvTmp1 (by decide) (by decide)).trans hvA
        have hci1_ne : cInfoP + 5 * m + 1 ≠ cArcInP + 3 * m :=
          shc_rgNe (Nat.le_add_right _ _) (shc_strideLt0 hm_lt (by decide) le_rfl)
            (shc_strideDisj hm_lt (by decide) hdj)
        have hci2_rg : cInfoP + 5 * m + 2 < cArcInP + 3 * m ∨
            cArcInP + 3 * m + 2 ≤ cInfoP + 5 * m + 2 :=
          shc_rgWiden (Nat.le_add_right _ _)
            (le_of_lt (shc_strideLt hm_lt (by decide) le_rfl))
            (shc_strideDisj hm_lt (by decide) hdj)
        obtain ⟨w3, r3, hevC, hrC, hv3_0, hv3_1, hv3_2, hf3⟩ :=
          evalMemStmt_hStoreTriple (R := R) (A := A) (u := u) (Dc := Dc) (om := om0) (rem := r2)
            (pE := eV dvTmp2) (v0 := eLoad (eV dvTmp1))
            (v1 := eLoad (eAdd (eV dvTmp1) (eC 1))) (v2 := eLoad (eAdd (eV dvTmp1) (eC 2)))
            hw2 (by decide) (by decide) (by decide) (by decide)
            (shc_vi h294 (by decide)) (shc_vi h294 (by decide))
            (shc_vi h294 (by decide)) (shc_vi h294 (by decide))
            hw2_lt (shc_ge32 hca300) hca2_w trivial
            ⟨trivial, cInfoP + 5 * m, shc_evVar h2_t1, shc_ge32 hci300⟩
            (fun w' hw' => ⟨⟨trivial, trivial⟩, cInfoP + 5 * m + 1,
              shc_evAddC ((hw' dvTmp1 (by decide) (shc_ne300 (by decide) hca300)).trans h2_t1)
                hci1_w, shc_ge32 (shc_geAdd hci300 1)⟩)
            (fun w' hw' => ⟨⟨trivial, trivial⟩, cInfoP + 5 * m + 2,
              shc_evAddC ((hw' dvTmp1 (by decide)
                (Or.inl (shc_lt300 (by decide) hca300))).trans h2_t1) hci2_w,
              shc_ge32 (shc_geAdd hci300 2)⟩)
            (shc_evVar hvB)
            ((evalHExpr_load (shc_evVar h2_t1)).trans
              (congrArg some ((h2_ci 0 (by decide)).trans (hCI kc).1)))
            (fun w' hw' =>
              (evalHExpr_load (shc_evAddC
                ((hw' dvTmp1 (by decide) (shc_ne300 (by decide) hca300)).trans h2_t1)
                hci1_w)).trans (congrArg some
                  ((hw' _ (shc_ge32 (shc_geAdd hci300 1)) hci1_ne).trans
                    ((h2_ci 1 (by decide)).trans (hCI kc).2.1))))
            (fun w' hw' =>
              (evalHExpr_load (shc_evAddC
                ((hw' dvTmp1 (by decide) (Or.inl (shc_lt300 (by decide) hca300))).trans h2_t1)
                hci2_w)).trans (congrArg some
                  ((hw' _ (shc_ge32 (shc_geAdd hci300 2)) hci2_rg).trans
                    ((h2_ci 2 (by decide)).trans (hCI kc).2.2))))
            (fun w' hw' => ⟨trivial, shc_evVar ((hw' dvTmp2 (by decide)
              (Or.inl (shc_lt300 (by decide) hca300))).trans hvB)⟩)
            (shc_headLEq (shc_arcs_triple_cost w) hbi)
        have hev_step := hMemStmt_seq_eq hw1 hw0 hevA (hMemStmt_seq_eq hw1 hw1_lt hevB hevC)
        have hfr03 : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2] →
            (x < cArcInP + 3 * m ∨ cArcInP + 3 * m + 3 ≤ x) → w3 x = w0 x := fun x hx hn' hrg =>
          (hf3 x hx hrg).trans (hfr02 x hx hn')
        have hfrReg : ∀ s, 32 ≤ s → s < 300 → s ∉ [dvTmp1, dvTmp2] → w3 s = w0 s :=
          fun s h1 h2 hn' => hfr03 s h1 hn' (Or.inl (shc_lt300 h2 hca300))
        have hU : ∀ {s v}, 32 ≤ s ∧ s < 300 ∧ s ∉ [dvTmp1, dvTmp2] ∧ s ≠ dvI →
            w0 s = v → Function.update w3 dvI (w0 dvI + 1) s = v := fun h hv =>
          (Function.update_of_ne h.2.2.2 _ _).trans ((hfrReg _ h.1 h.2.1 h.2.2.1).trans hv)
        have hm_eq : numC - (n - 1) = m + 1 := shc_subPred hn hn_le
        refine ⟨w3, om0, r3, hev_step, shc_tailLEq (shc_arcs_triple_cost w) hbi hrC,
          hfrReg dvI (by decide) (by decide) (by decide),
          hfrReg dvIBnd (by decide) (by decide) (by decide),
          shc_subPredLe hn_le, hU (by decide) hb, by rw [Function.update_self, hi, hm_eq],
          hU (by decide) hsm, hU (by decide) hsn, hU (by decide) hwc, ?_, ?_⟩
        · intro c hcl
          rw [hm_eq] at hcl
          have hc300 : 300 ≤ cArcInP + 3 * c.val := shc_geAdd h32a _
          rw [shc_updHi (by decide) hc300, shc_updHi (by decide) (shc_geAdd hc300 1),
            shc_updHi (by decide) (shc_geAdd hc300 2)]
          by_cases hcl' : c.val < m
          · have f0 := hfr03 _ (shc_ge32 hc300) (shc_notMem300 shc_arcs_body_lt300 hc300)
              (Or.inl (shc_strideLt0 hcl' (by decide) le_rfl))
            have f1 := hfr03 _ (shc_ge32 (shc_geAdd hc300 1))
              (shc_notMem300 shc_arcs_body_lt300 (shc_geAdd hc300 1))
              (Or.inl (shc_strideLt hcl' (by decide) le_rfl))
            have f2 := hfr03 _ (shc_ge32 (shc_geAdd hc300 2))
              (shc_notMem300 shc_arcs_body_lt300 (shc_geAdd hc300 2))
              (Or.inl (shc_strideLt hcl' (by decide) le_rfl))
            rw [f0, f1, f2]; exact hc c hcl'
          · have hcf : c = kc := Fin.ext (shc_eqOfLtSucc hcl hcl')
            subst hcf; exact ⟨hv3_0, hv3_1, hv3_2⟩
        · intro x hx hn' hrg
          rw [Function.update_of_ne (shc_neOfNotMem (by decide) hn')]
          rw [hm_eq] at hrg
          obtain ⟨hrg0, hrg1⟩ := shc_rgStride hrg
          exact (hfr03 x hx (shc_subMem (by decide) hn') hrg0).trans (hf x hx hn' hrg1))
      (shc_headLEq hfc hbo)
  have hom1 : om1 = om := evalMemStmt_om_eq hw1 rem _ wm om wm1 om1 rem1
    hBuildCoarsenArcs_noStoreOut hev1
  subst hom1
  obtain ⟨_, _, _, _, _, _, h1_c, h1_f⟩ := hInv1
  exact ⟨wm1, rem1, hev1, shc_tailLEq hfc hbo hrem1,
    fun c => h1_c c (by rw [Nat.sub_zero]; exact c.isLt),
    fun x hx hn hrg => h1_f x hx hn (by rwa [Nat.sub_zero])⟩

private def shc_tgtInClobs : List ℕ := [dvJ, dvJBnd, dvTmp6, dvTmp7, dvAcc1]
private def shc_tgtInBodyClobs : List ℕ := [dvTmp6, dvTmp7, dvAcc1]
private def shc_tgtPreClobs : List ℕ := [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvAcc1]
private def shc_tgtBodyClobs : List ℕ :=
  [dvJ, dvJBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvAcc1, dvTmp6, dvTmp7]

private lemma shc_tgt_clobs_lt300 : ∀ x ∈ coarsenTgtClobs, x < 300 := by decide
private lemma shc_tgt_in_lt300 : ∀ x ∈ shc_tgtInClobs, x < 300 := by decide
private lemma shc_tgt_inBody_lt300 : ∀ x ∈ shc_tgtInBodyClobs, x < 300 := by decide
private lemma shc_tgt_pre_lt300 : ∀ x ∈ shc_tgtPreClobs, x < 300 := by decide
private lemma shc_tgt_body_lt300 : ∀ x ∈ shc_tgtBodyClobs, x < 300 := by decide

private lemma shc_tgt_pair_cost (w : ℕ) :
    2 * hExprCost w (eAdd (eV dvWorkC) (eMul (eC 2) (eV dvTmp6))) +
      hExprCost w (eAdd (eV dvTmp2) (eV dvAcc1)) +
      hExprCost w (eAdd (eV dvTmp3) (eV dvAcc1)) + 120 = 132 * w + 660 := by
  dsimp only [hExprCost]; omega
private lemma shc_tgt_in_step_sum (w : ℕ) :
    144 + ((66 * w + 294) + ((132 * w + 660) + 114)) ≤ coarsenTgtInnerStepCost w - 174 := by
  dsimp only [coarsenTgtInnerStepCost]; omega
private lemma shc_tgt_out_step_sum (w fl : ℕ) :
    (66 * w + 204) + ((66 * w + 234) + ((66 * w + 294) +
      (138 + (138 + (42 + (126 + fl * coarsenTgtInnerStepCost w)))))) ≤
      (coarsenTgtOuterBaseCost w - 174) + fl * coarsenTgtInnerStepCost w := by
  dsimp only [coarsenTgtOuterBaseCost]; omega
private lemma shc_tgt_outer_cost (w S : ℕ) :
    (hExprCost w (eC 0) + 24) + (hExprCost w (eV dvStageN) + 24) + (S + 36) = 126 + S := by
  dsimp only [hExprCost]; omega
private lemma shc_tgt_outer_sum (a b : ℕ) : 126 + (a + b) ≤ 200 + a + b := by omega
private def shc_tgtInnerBody : MemStmt := mSeqList
  [ hAssign dvTmp6 (eLoad (eAdd (eV dvTmp4) (eV dvJ))),
    hAssign dvTmp7 (eLoad (eAdd (eAdd (eV dvWorkF) (eMul (eC 3) (eV dvTmp6))) (eC 2))),
    hStorePair (eAdd (eV dvWorkC) (eMul (eC 2) (eV dvTmp6)))
      (eAdd (eV dvTmp2) (eV dvAcc1)) (eAdd (eV dvTmp3) (eV dvAcc1)),
    hAssign dvAcc1 (eAdd (eV dvAcc1) (eV dvTmp7)) ]

private lemma shc_coarsenTgt_inner {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {w6 om0 : ℕ → ℕ} (hw6 : ∀ a, w6 a < 2 ^ w) (rem6 : ℕ)
    (fp fl oldATbl tgtP numA coO coI : ℕ)
    (eIdx : Fin fl → Fin numA) (fw : Fin fl → ℕ)
    (hFL : ∀ k, w6 (fp + k.val) = (eIdx k).val)
    (hFW : ∀ k, w6 (oldATbl + 3 * (eIdx k).val + 2) = fw k)
    (hInj : ∀ k1 k2, (eIdx k1).val = (eIdx k2).val → k1 = k2)
    (hCoO : ∀ k : Fin fl, coO + finPrefixTake fw k.val < 2 ^ w)
    (hCoI : ∀ k : Fin fl, coI + finPrefixTake fw k.val < 2 ^ w)
    (hSumW : ∑ k : Fin fl, fw k < 2 ^ w)
    (h32_fp : 0 < fl → 300 ≤ fp) (hFp_w : 0 < fl → fp + fl < 2 ^ w)
    (h32_at : 0 < numA → 300 ≤ oldATbl) (hAt_w : 0 < numA → oldATbl + 3 * numA < 2 ^ w)
    (h32_tg : 0 < numA → 300 ≤ tgtP) (hTg_w : 0 < numA → tgtP + 2 * numA < 2 ^ w)
    (hDisjFp : 0 < fl → fp + fl ≤ tgtP ∨ tgtP + 2 * numA ≤ fp)
    (hDisjAt : 0 < numA → oldATbl + 3 * numA ≤ tgtP ∨ tgtP + 2 * numA ≤ oldATbl)
    (hFl_w : fl < 2 ^ w) (hNumA_w : numA < 2 ^ (w - 1))
    (h6_t2 : w6 dvTmp2 = coO) (h6_t3 : w6 dvTmp3 = coI) (h6_t4 : w6 dvTmp4 = fp)
    (h6_t5 : w6 dvTmp5 = fl) (h6_wf : w6 dvWorkF = oldATbl) (h6_wc : w6 dvWorkC = tgtP)
    (h6_acc : w6 dvAcc1 = 0)
    (hrem6 : 126 + fl * coarsenTgtInnerStepCost w ≤ rem6) :
    ∃ w7 r7,
      evalMemStmt w R A u Dc (hForRange dvJ dvJBnd (eC 0) (eV dvTmp5) shc_tgtInnerBody)
        w6 om0 rem6 = some (w7, om0, r7) ∧
      rem6 - (126 + fl * coarsenTgtInnerStepCost w) ≤ r7 ∧
      (∀ k : Fin fl,
        w7 (tgtP + 2 * (eIdx k).val) = coO + finPrefixTake fw k.val ∧
        w7 (tgtP + 2 * (eIdx k).val + 1) = coI + finPrefixTake fw k.val) ∧
      (∀ x, 32 ≤ x → x ∉ shc_tgtInClobs →
        (∀ k : Fin fl, x ≠ tgtP + 2 * (eIdx k).val ∧ x ≠ tgtP + 2 * (eIdx k).val + 1) →
        w7 x = w6 x) := by
  obtain ⟨hw1, hw2, _, h294⟩ := shc_w9 hw
  have h2_w : 2 < 2 ^ w := shc_sLt h294 (by decide)
  let innerBody := shc_tgtInnerBody
  have hfc := shc_for0VCost w dvTmp5 fl (coarsenTgtInnerStepCost w)
    (by dsimp only [coarsenTgtInnerStepCost]; omega)
  let InvIn : ℕ → (ℕ → ℕ) → Prop := fun nj wA =>
    nj ≤ fl ∧ wA dvJBnd = fl ∧ wA dvJ = fl - nj ∧
    wA dvTmp2 = coO ∧ wA dvTmp3 = coI ∧ wA dvTmp4 = fp ∧
    wA dvTmp5 = fl ∧ wA dvWorkF = oldATbl ∧ wA dvWorkC = tgtP ∧
    wA dvAcc1 = finPrefixTake fw (fl - nj) ∧
    (∀ k : Fin fl, k.val < fl - nj →
      wA (tgtP + 2 * (eIdx k).val) = coO + finPrefixTake fw k.val ∧
      wA (tgtP + 2 * (eIdx k).val + 1) = coI + finPrefixTake fw k.val) ∧
    (∀ x, 32 ≤ x → x ∉ shc_tgtInClobs →
      (∀ k : Fin fl, k.val < fl - nj →
        x ≠ tgtP + 2 * (eIdx k).val ∧ x ≠ tgtP + 2 * (eIdx k).val + 1) →
      wA x = w6 x)
  have hfr_invIn : ∀ nj wA wB, (∀ x, 32 ≤ x → wA x = wB x) → InvIn nj wA → InvIn nj wB := by
    intro nj wA wB heq ⟨hnj, hb', hj', ht2, ht3, ht4, ht5, hwf', hwc', hacc, hk', hf'⟩
    exact ⟨hnj, (heq dvJBnd (by decide)).symm.trans hb', (heq dvJ (by decide)).symm.trans hj',
      (heq dvTmp2 (by decide)).symm.trans ht2, (heq dvTmp3 (by decide)).symm.trans ht3,
      (heq dvTmp4 (by decide)).symm.trans ht4, (heq dvTmp5 (by decide)).symm.trans ht5,
      (heq dvWorkF (by decide)).symm.trans hwf', (heq dvWorkC (by decide)).symm.trans hwc',
      (heq dvAcc1 (by decide)).symm.trans hacc,
      fun k hkl => let ht := shc_ge32 (h32_tg (Nat.zero_lt_of_lt (eIdx k).isLt))
        ⟨(heq _ (shc_geAdd ht _)).symm.trans (hk' k hkl).1,
         (heq _ (shc_geAdd2 ht _ _)).symm.trans (hk' k hkl).2⟩,
      fun x hx hn' hnex => (heq x hx).symm.trans (hf' x hx hn' hnex)⟩
  obtain ⟨w7, om7, r7, he7, hr7, hInv7⟩ :=
    evalMemStmt_hForRange_run (R := R) (A := A) (u := u) (Dc := Dc) hw1
      dvJ dvJBnd (shc_vIn h294 (by decide)) (shc_vIn h294 (by decide)) (by decide)
      (eC 0) (eV dvTmp5) innerBody (coarsenTgtInnerStepCost w - 174)
      (by decide) (by decide) trivial (shc_vIn h294 (by decide)) w6 om0 rem6 0 fl hw6 trivial
      (evalHExpr_const (Nat.two_pow_pos w))
      (fun w' hw' => ⟨trivial, shc_evVar ((hw' dvTmp5 (by decide) (by decide)).trans h6_t5)⟩)
      (Nat.zero_le _) hFl_w InvIn hfr_invIn
      (fun w0' hw0' =>
        let hI : ∀ {s v}, 32 ≤ s ∧ s ≠ dvJBnd ∧ s ≠ dvJ → w6 s = v → w0' s = v := fun h hv =>
          (hw0' _ h.1).trans ((shc_upd2_ne h.2.1 h.2.2).trans hv)
        ⟨Nat.sub_le _ _, (hw0' dvJBnd (by decide)).trans (Function.update_self _ _ _),
        (hw0' dvJ (by decide)).trans ((shc_upd2_fst (by decide)).trans (shc_subZeroSelf fl)),
        hI (by decide) h6_t2, hI (by decide) h6_t3, hI (by decide) h6_t4, hI (by decide) h6_t5,
        hI (by decide) h6_wf, hI (by decide) h6_wc,
        hI (by decide) (by rw [h6_acc, ← shc_subZeroSelf fl, finPrefixTake_zero]),
        fun _ hkl => (shc_notLtSubZero hkl).elim,
        fun x hx hn' _ => (hw0' x hx).trans (shc_upd2_ne
          (shc_neOfNotMem (by decide) hn') (shc_neOfNotMem (by decide) hn'))⟩)
      (fun nj wA ⟨hnj, hb', hj', _⟩ => ⟨hb', hj', fun hpos => hj' ▸ shc_subLt hpos hnj⟩)
      (fun nj wA omA remA hnj ⟨hnj_le, hb', hj', ht2, ht3, ht4, ht5, hwf', hwc', hacc, hk', hf'⟩
          hwA hremA => by
        let j := fl - nj
        have hj_lt : j < fl := shc_subLt hnj hnj_le
        let kj : Fin fl := ⟨j, hj_lt⟩
        have hfpos : 0 < fl := Nat.zero_lt_of_lt hj_lt
        have h32f := h32_fp hfpos; have hfW := le_of_lt (hFp_w hfpos)
        have he_lt : (eIdx kj).val < numA := (eIdx kj).isLt
        have he_half : (eIdx kj).val < 2 ^ (w - 1) := lt_trans he_lt hNumA_w
        have ha_pos : 0 < numA := Nat.zero_lt_of_lt he_lt
        have h32a := h32_at ha_pos; have haW := le_of_lt (hAt_w ha_pos)
        have h32t := h32_tg ha_pos; have htW := le_of_lt (hTg_w ha_pos)
        have hfp300 : 300 ≤ fp + j := shc_geAdd h32f j
        have hat300 : 300 ≤ oldATbl + 3 * (eIdx kj).val + 2 := shc_geAdd2 h32a _ _
        have htg300 : 300 ≤ tgtP + 2 * (eIdx kj).val := shc_geAdd h32t _
        have htg0_w : tgtP + 2 * (eIdx kj).val < 2 ^ w := shc_strideLt0 he_lt (by decide) htW
        have htg1_w : tgtP + 2 * (eIdx kj).val + 1 < 2 ^ w := shc_strideLt he_lt (by decide) htW
        have hbi := shc_remInit (shc_tgt_in_step_sum w) hremA
        have hA_fp : wA (fp + j) = (eIdx kj).val :=
          (hf' _ (shc_ge32 hfp300) (shc_notMem300 shc_tgt_in_lt300 hfp300)
            (fun k _ => shc_rgPairNe (eIdx k).isLt (shc_linDisj hj_lt (hDisjFp hfpos)))).trans
            (hFL kj)
        obtain ⟨wB, rB, heB, hrB, hwB_lt, hvB, hfB⟩ :=
          shc_assignLoadAddV R A u Dc hw1 h294 dvTmp6 dvTmp4 dvJ (by decide) (by decide)
            omA remA hwA ht4 hj' (shc_ge32 hfp300) (shc_addLtOfLe hfW hj_lt) hA_fp
            (shc_headS hbi)
        have hbi := shc_tailS hbi hrB
        have hB_wf : wB dvWorkF = oldATbl := (hfB dvWorkF (by decide) (by decide)).trans hwf'
        have hB_at : wB (oldATbl + 3 * (eIdx kj).val + 2) = fw kj :=
          (shc_frHeap hfB (by decide) hat300).trans
            ((hf' _ (shc_ge32 hat300) (shc_notMem300 shc_tgt_in_lt300 hat300)
              (fun k _ => shc_rgPairNe (eIdx k).isLt
                (shc_strideDisj he_lt (by decide) (hDisjAt ha_pos)))).trans (hFW kj))
        obtain ⟨wC, rC, heC, hrC, hwC_lt, hvC, hfC⟩ :=
          shc_assignLoadAddMulC R A u Dc hw1 h294 dvTmp7 dvWorkF 3 dvTmp6 2
            (by decide) (by decide) omA rB hwB_lt hB_wf hvB (by decide) he_half
            (shc_ge32 hat300) (shc_strideLt he_lt (by decide) haW) hB_at (shc_headS hbi)
        have hbi := shc_tailS hbi hrC
        have hfrBC : ∀ a, 32 ≤ a → a ∉ [dvTmp6, dvTmp7] → wC a = wA a := fun a ha hn' =>
          (hfC a ha (shc_neOfNotMem (by decide) hn')).trans
            (hfB a ha (shc_neOfNotMem (by decide) hn'))
        have hC_wc : wC dvWorkC = tgtP := (hfrBC dvWorkC (by decide) (by decide)).trans hwc'
        have hC_t6 : wC dvTmp6 = (eIdx kj).val := (hfC dvTmp6 (by decide) (by decide)).trans hvB
        have hC_t2 : wC dvTmp2 = coO := (hfrBC dvTmp2 (by decide) (by decide)).trans ht2
        have hC_t3 : wC dvTmp3 = coI := (hfrBC dvTmp3 (by decide) (by decide)).trans ht3
        have hC_acc : wC dvAcc1 = finPrefixTake fw j :=
          (hfrBC dvAcc1 (by decide) (by decide)).trans hacc
        obtain ⟨wD, rD, heD, hrD, hvD0, hvD1, hfD⟩ :=
          evalMemStmt_hStorePair (R := R) (A := A) (u := u) (Dc := Dc) (om := omA) (rem := rC)
            (pE := eAdd (eV dvWorkC) (eMul (eC 2) (eV dvTmp6)))
            (v0 := eAdd (eV dvTmp2) (eV dvAcc1)) (v1 := eAdd (eV dvTmp3) (eV dvAcc1))
            hw2 (by decide) (by decide) (by decide)
            (shc_vi h294 (by decide)) (shc_vi h294 (by decide)) (shc_vi h294 (by decide))
            hwC_lt (shc_ge32 htg300) htg1_w
            ⟨trivial, ⟨trivial, trivial⟩⟩ ⟨trivial, trivial⟩ (fun _ _ => ⟨trivial, trivial⟩)
            (shc_evAddMul hC_wc hC_t6 h2_w he_half htg0_w)
            (shc_evAddV hC_t2 hC_acc (hCoO kj))
            (fun w' hw' => shc_evAddV
              ((hw' dvTmp3 (by decide) (shc_ne300 (by decide) htg300)).trans hC_t3)
              ((hw' dvAcc1 (by decide) (shc_ne300 (by decide) htg300)).trans hC_acc) (hCoI kj))
            (fun w' hw' => ⟨⟨trivial, ⟨trivial, trivial⟩⟩, shc_evAddMul
              ((hw' dvWorkC (by decide) (shc_ne300 (by decide) htg300)).trans hC_wc)
              ((hw' dvTmp6 (by decide) (shc_ne300 (by decide) htg300)).trans hC_t6)
              h2_w he_half htg0_w⟩)
            (shc_headSEq (shc_tgt_pair_cost w) hbi)
        have hbi := shc_tailSEq (shc_tgt_pair_cost w) hbi hrD
        have hwD_lt := (evalMemStmt_props w R A u Dc hw1 rC _ wC omA wD omA rD heD hwC_lt).2
        have hD_acc : wD dvAcc1 = finPrefixTake fw j :=
          (hfD dvAcc1 (by decide) (Or.inl (shc_lt300 (by decide) htg300))).trans hC_acc
        have hD_t7 : wD dvTmp7 = fw kj :=
          (hfD dvTmp7 (by decide) (Or.inl (shc_lt300 (by decide) htg300))).trans hvC
        have hstep_sum := finPrefixTake_succ fw hj_lt
        have hacc_next_w : finPrefixTake fw j + fw kj < 2 ^ w :=
          lt_of_le_of_lt (hstep_sum.symm.le.trans (shc_finPrefixTake_le fw (j + 1))) hSumW
        obtain ⟨wE, rE, heE, hrE, _, hvE, hfE⟩ :=
          shc_assignAddV R A u Dc hw1 h294 dvAcc1 dvAcc1 dvTmp7 (by decide) (by decide)
            omA rD hwD_lt hD_acc hD_t7 hacc_next_w (shc_headL hbi)
        have hev_in := hMemStmt_seq_eq hw1 hwA heB (hMemStmt_seq_eq hw1 hwB_lt heC
          (hMemStmt_seq_eq hw1 hwC_lt heD heE))
        have hfr_in : ∀ x, 32 ≤ x → x ∉ shc_tgtInBodyClobs →
            (x < tgtP + 2 * (eIdx kj).val ∨ tgtP + 2 * (eIdx kj).val + 2 ≤ x) →
            wE x = wA x := fun x hx hn' hrg =>
          (hfE x hx (shc_neOfNotMem (by decide) hn')).trans
            ((hfD x hx hrg).trans (hfrBC x hx (shc_subMem (by decide) hn')))
        have hfrReg : ∀ s, 32 ≤ s → s < 300 → s ∉ shc_tgtInBodyClobs → wE s = wA s :=
          fun s h1 h2 hn' => hfr_in s h1 hn' (Or.inl (shc_lt300 h2 htg300))
        have hU : ∀ {s v}, 32 ≤ s ∧ s < 300 ∧ s ∉ shc_tgtInBodyClobs ∧ s ≠ dvJ →
            wA s = v → Function.update wE dvJ (wA dvJ + 1) s = v := fun h hv =>
          (Function.update_of_ne h.2.2.2 _ _).trans ((hfrReg _ h.1 h.2.1 h.2.2.1).trans hv)
        have hj_eq : fl - (nj - 1) = j + 1 := shc_subPred hnj hnj_le
        refine ⟨wE, omA, rE, hev_in, shc_tailL hbi hrE,
          hfrReg dvJ (by decide) (by decide) (by decide),
          hfrReg dvJBnd (by decide) (by decide) (by decide),
          shc_subPredLe hnj_le, hU (by decide) hb', by rw [Function.update_self, hj', hj_eq],
          hU (by decide) ht2, hU (by decide) ht3, hU (by decide) ht4, hU (by decide) ht5,
          hU (by decide) hwf', hU (by decide) hwc',
          by rw [Function.update_of_ne (by decide), hvE, hj_eq, hstep_sum], ?_, ?_⟩
        · intro k hkl
          rw [hj_eq] at hkl
          have hk300 : 300 ≤ tgtP + 2 * (eIdx k).val := shc_geAdd h32t _
          rw [shc_updHi (by decide) hk300, shc_updHi (by decide) (shc_geAdd hk300 1)]
          by_cases hlt : k.val < j
          · have hne : (eIdx k).val ≠ (eIdx kj).val := fun heq =>
              Nat.ne_of_lt hlt (congrArg Fin.val (hInj k kj heq))
            obtain ⟨hr0, hr1⟩ := shc_pairRg (p := tgtP) hne
            have f0 := hfr_in _ (shc_ge32 hk300) (shc_notMem300 shc_tgt_inBody_lt300 hk300) hr0
            have f1 := hfr_in _ (shc_ge32 (shc_geAdd hk300 1))
              (shc_notMem300 shc_tgt_inBody_lt300 (shc_geAdd hk300 1)) hr1
            rw [f0, f1]; exact hk' k hlt
          · have kfin : k = kj := Fin.ext (shc_eqOfLtSucc hkl hlt)
            subst kfin
            exact ⟨(shc_frHeap hfE (by decide) htg300).trans hvD0,
              (shc_frHeap hfE (by decide) (shc_geAdd htg300 1)).trans hvD1⟩
        · intro x hx hn' hnex
          rw [Function.update_of_ne (shc_neOfNotMem (by decide) hn')]
          rw [hj_eq] at hnex
          have hne_kj := hnex kj (Nat.lt_succ_self j)
          exact (hfr_in x hx (shc_subMem (by decide) hn')
            (shc_rgOfNe2 hne_kj.1 hne_kj.2)).trans
            (hf' x hx hn' fun k hkl => hnex k (Nat.lt_succ_of_lt hkl)))
      (by rw [hfc]; exact hrem6)
  have hns : (hForRange dvJ dvJBnd (eC 0) (eV dvTmp5) innerBody).NoStoreOut = true :=
    hForRange_noStoreOut _ _ _ _ (MemStmt.noStoreOut_mSeqList _ fun t ht => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      all_goals try exact hAssign_noStoreOut _ _
      exact hStorePair_noStoreOut _ _ _)
  have hom7 : om7 = om0 := evalMemStmt_om_eq hw1 rem6 _ w6 om0 w7 om7 r7 hns he7
  subst hom7
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h7_k, h7_f⟩ := hInv7
  exact ⟨w7, r7, he7, by rwa [hfc] at hr7,
    fun k => h7_k k (by rw [Nat.sub_zero]; exact k.isLt),
    fun x hx hn' hnex => h7_f x hx hn' fun k _ => hnex k⟩

lemma evalMemStmt_hBuildCoarsenTgt {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (cInfoP naoP oldATbl tgtP numC numA : ℕ)
    (coOut coIn : Fin numC → ℕ) (fineP fineLen : Fin numC → ℕ)
    (fineEIdx : ∀ c : Fin numC, Fin (fineLen c) → Fin numA)
    (fineW : ∀ c : Fin numC, Fin (fineLen c) → ℕ)
    (hNao : ∀ c : Fin numC, wm (naoP + 2 * c.val) = coOut c ∧
      wm (naoP + 2 * c.val + 1) = coIn c)
    (hCI : ∀ c : Fin numC, wm (cInfoP + 5 * c.val + 3) = fineP c ∧
      wm (cInfoP + 5 * c.val + 4) = fineLen c)
    (hFineL : ∀ c k, wm (fineP c + k.val) = (fineEIdx c k).val)
    (hFineW : ∀ c k, wm (oldATbl + 3 * (fineEIdx c k).val + 2) = fineW c k)
    (hFineDisj : ∀ c1 k1 c2 k2, (fineEIdx c1 k1).val = (fineEIdx c2 k2).val →
      c1 = c2 ∧ HEq k1 k2)
    (hFineSum_len : ∑ c : Fin numC, fineLen c = numA)
    (hCoOutBd : ∀ c (k : Fin (fineLen c)), coOut c + finPrefixTake (fineW c) k.val < 2 ^ w)
    (hCoInBd : ∀ c (k : Fin (fineLen c)), coIn c + finPrefixTake (fineW c) k.val < 2 ^ w)
    (hSumW_lt : ∀ c, ∑ k : Fin (fineLen c), fineW c k < 2 ^ w)
    (h32_ci : 0 < numC → 300 ≤ cInfoP) (hCi_w : 0 < numC → cInfoP + 5 * numC < 2 ^ w)
    (h32_no : 0 < numC → 300 ≤ naoP) (hNo_w : 0 < numC → naoP + 2 * numC < 2 ^ w)
    (h32_fp : ∀ c, 0 < fineLen c → 300 ≤ fineP c)
    (hFp_w : ∀ c, 0 < fineLen c → fineP c + fineLen c < 2 ^ w)
    (h32_at : 0 < numA → 300 ≤ oldATbl) (hAt_w : 0 < numA → oldATbl + 3 * numA < 2 ^ w)
    (h32_tg : 0 < numA → 300 ≤ tgtP) (hTg_w : 0 < numA → tgtP + 2 * numA < 2 ^ w)
    (hDisjCi : 0 < numC → cInfoP + 5 * numC ≤ tgtP ∨ tgtP + 2 * numA ≤ cInfoP)
    (hDisjNo : 0 < numC → naoP + 2 * numC ≤ tgtP ∨ tgtP + 2 * numA ≤ naoP)
    (hDisjFp : ∀ c, 0 < fineLen c → fineP c + fineLen c ≤ tgtP ∨ tgtP + 2 * numA ≤ fineP c)
    (hDisjAt : 0 < numA → oldATbl + 3 * numA ≤ tgtP ∨ tgtP + 2 * numA ≤ oldATbl)
    (hNumC_w : numC < 2 ^ (w - 1)) (hNumA_w : numA < 2 ^ (w - 1))
    (hSM : wm dvStageM = cInfoP) (hSN : wm dvStageN = numC)
    (hWE : wm dvWorkE = naoP) (hWF : wm dvWorkF = oldATbl) (hWC : wm dvWorkC = tgtP)
    {rem : ℕ}
    (hrem : 200 + numC * coarsenTgtOuterBaseCost w + numA * coarsenTgtInnerStepCost w ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc hBuildCoarsenTgt wm om rem = some (wm', om, rem') ∧
      rem - (200 + numC * coarsenTgtOuterBaseCost w + numA * coarsenTgtInnerStepCost w) ≤ rem' ∧
      (∀ c (k : Fin (fineLen c)),
        wm' (tgtP + 2 * (fineEIdx c k).val) = coOut c + finPrefixTake (fineW c) k.val ∧
        wm' (tgtP + 2 * (fineEIdx c k).val + 1) = coIn c + finPrefixTake (fineW c) k.val) ∧
      (∀ x, 32 ≤ x → x ∉ coarsenTgtClobs → (x < tgtP ∨ tgtP + 2 * numA ≤ x) → wm' x = wm x) := by
  obtain ⟨hw1, _, _, h294⟩ := shc_w9 hw
  have hnumC_w : numC < 2 ^ w := shc_halfLt hw1 hNumC_w
  have hnumA_w : numA < 2 ^ w := shc_halfLt hw1 hNumA_w
  let innerBody := shc_tgtInnerBody
  let outerBody := mSeqList
    [ hAssign dvTmp1 (eAdd (eV dvStageM) (eMul (eC 5) (eV dvI))),
      hAssign dvTmp2 (eLoad (eAdd (eV dvWorkE) (eMul (eC 2) (eV dvI)))),
      hAssign dvTmp3 (eLoad (eAdd (eAdd (eV dvWorkE) (eMul (eC 2) (eV dvI))) (eC 1))),
      hAssign dvTmp4 (eLoad (eAdd (eV dvTmp1) (eC 3))),
      hAssign dvTmp5 (eLoad (eAdd (eV dvTmp1) (eC 4))),
      hAssign dvAcc1 (eC 0),
      hForRange dvJ dvJBnd (eC 0) (eV dvTmp5) innerBody ]
  let outerCostFn : ℕ → ℕ := fun cVal =>
    if hc : cVal < numC then
      (coarsenTgtOuterBaseCost w - 174) + fineLen ⟨cVal, hc⟩ * coarsenTgtInnerStepCost w
    else coarsenTgtOuterBaseCost w - 174
  have h174_out : 174 ≤ coarsenTgtOuterBaseCost w :=
    Nat.le_trans (by decide) (Nat.le_add_left 2000 (200 * w))
  have hsum_cost : (∑ c : Fin numC, (outerCostFn (0 + c.val) + 174)) =
      numC * coarsenTgtOuterBaseCost w + numA * coarsenTgtInnerStepCost w := by
    have heq : ∀ c : Fin numC, outerCostFn (0 + c.val) + 174 =
        coarsenTgtOuterBaseCost w + fineLen c * coarsenTgtInnerStepCost w := fun c => by
      dsimp only [outerCostFn]
      rw [Nat.zero_add, dif_pos c.isLt, Nat.add_right_comm, Nat.sub_add_cancel h174_out]
    calc (∑ c : Fin numC, (outerCostFn (0 + c.val) + 174))
        = ∑ c : Fin numC, (coarsenTgtOuterBaseCost w + fineLen c * coarsenTgtInnerStepCost w) :=
          Finset.sum_congr rfl fun c _ => heq c
      _ = (∑ _c : Fin numC, coarsenTgtOuterBaseCost w) +
            ∑ c : Fin numC, fineLen c * coarsenTgtInnerStepCost w := Finset.sum_add_distrib
      _ = numC * coarsenTgtOuterBaseCost w +
            (∑ c : Fin numC, fineLen c) * coarsenTgtInnerStepCost w := by
          rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, Finset.sum_mul]
      _ = numC * coarsenTgtOuterBaseCost w + numA * coarsenTgtInnerStepCost w := by
          rw [hFineSum_len]
  have hfc : (hExprCost w (eC 0) + 24) + (hExprCost w (eV dvStageN) + 24) +
      ((∑ k : Fin (numC - 0), (outerCostFn (0 + k.val) + 174)) + 36) =
      126 + (numC * coarsenTgtOuterBaseCost w + numA * coarsenTgtInnerStepCost w) := by
    rw [shc_tgt_outer_cost]; exact congrArg (126 + ·) hsum_cost
  have hbo := shc_remInit (shc_tgt_outer_sum _ _) hrem
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun n w0 =>
    n ≤ numC ∧ w0 dvIBnd = numC ∧ w0 dvI = numC - n ∧
    w0 dvStageM = cInfoP ∧ w0 dvStageN = numC ∧ w0 dvWorkE = naoP ∧
    w0 dvWorkF = oldATbl ∧ w0 dvWorkC = tgtP ∧
    (∀ c : Fin numC, c.val < numC - n → ∀ k : Fin (fineLen c),
      w0 (tgtP + 2 * (fineEIdx c k).val) = coOut c + finPrefixTake (fineW c) k.val ∧
      w0 (tgtP + 2 * (fineEIdx c k).val + 1) = coIn c + finPrefixTake (fineW c) k.val) ∧
    (∀ x, 32 ≤ x → x ∉ coarsenTgtClobs → (x < tgtP ∨ tgtP + 2 * numA ≤ x) → w0 x = wm x)
  have hfr_inv : ∀ n wA wB, (∀ x, 32 ≤ x → wA x = wB x) → Inv n wA → Inv n wB := by
    intro n wA wB heq ⟨hn, hb, hi, hsm, hsn, hwe, hwf, hwc, hck, hf⟩
    exact ⟨hn, (heq dvIBnd (by decide)).symm.trans hb, (heq dvI (by decide)).symm.trans hi,
      (heq dvStageM (by decide)).symm.trans hsm, (heq dvStageN (by decide)).symm.trans hsn,
      (heq dvWorkE (by decide)).symm.trans hwe, (heq dvWorkF (by decide)).symm.trans hwf,
      (heq dvWorkC (by decide)).symm.trans hwc,
      fun c hcl k => let ht := shc_ge32 (h32_tg (Nat.zero_lt_of_lt (fineEIdx c k).isLt))
        ⟨(heq _ (shc_geAdd ht _)).symm.trans (hck c hcl k).1,
         (heq _ (shc_geAdd2 ht _ _)).symm.trans (hck c hcl k).2⟩,
      fun x hx hn' r0 => (heq x hx).symm.trans (hf x hx hn' r0)⟩
  obtain ⟨wm1, om1, rem1, hev1, hrem1, hInv1⟩ :=
    evalMemStmt_hForRange_run_sum (R := R) (A := A) (u := u) (Dc := Dc) hw1
      dvI dvIBnd (shc_vIn h294 (by decide)) (shc_vIn h294 (by decide)) (by decide)
      (eC 0) (eV dvStageN) outerBody outerCostFn (by decide) (by decide) trivial
      (shc_vIn h294 (by decide)) wm om rem 0 numC hwm trivial
      (evalHExpr_const (Nat.two_pow_pos w))
      (fun w' hw' => ⟨trivial, shc_evVar ((hw' dvStageN (by decide) (by decide)).trans hSN)⟩)
      (Nat.zero_le _) hnumC_w Inv hfr_inv
      (fun w0 hw0 =>
        let hI : ∀ {s v}, 32 ≤ s ∧ s ≠ dvIBnd ∧ s ≠ dvI → wm s = v → w0 s = v := fun h hv =>
          (hw0 _ h.1).trans ((shc_upd2_ne h.2.1 h.2.2).trans hv)
        ⟨Nat.sub_le _ _, (hw0 dvIBnd (by decide)).trans (Function.update_self _ _ _),
        (hw0 dvI (by decide)).trans ((shc_upd2_fst (by decide)).trans (shc_subZeroSelf numC)),
        hI (by decide) hSM, hI (by decide) hSN, hI (by decide) hWE, hI (by decide) hWF,
        hI (by decide) hWC, fun _ hcl => (shc_notLtSubZero hcl).elim,
        fun x hx hn' _ => (hw0 x hx).trans (shc_upd2_ne
          (shc_neOfNotMem (by decide) hn') (shc_neOfNotMem (by decide) hn'))⟩)
      (fun n w0 ⟨hn, hb, hi, _⟩ => ⟨hb, hi, fun hpos => hi ▸ shc_subLt hpos hn⟩)
      (fun n w0 om0 rem0 hn _ ⟨hn_le, hb, hi, hsm, hsn, hwe, hwf, hwc, hck, hf⟩ hw0 hrem0 => by
        let m := numC - n
        have hm_lt : m < numC := shc_subLt hn hn_le
        have hm_half : m < 2 ^ (w - 1) := lt_trans hm_lt hNumC_w
        let kc : Fin numC := ⟨m, hm_lt⟩
        have hpos : 0 < numC := Nat.zero_lt_of_lt hm_lt
        have h32c := h32_ci hpos; have hcW := le_of_lt (hCi_w hpos)
        have h32n := h32_no hpos; have hnW := le_of_lt (hNo_w hpos)
        have hfl_le : fineLen kc ≤ numA :=
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ kc)).trans_eq
            hFineSum_len
        have hfl_w : fineLen kc < 2 ^ w := lt_of_le_of_lt hfl_le hnumA_w
        have h0_hp : ∀ x, 300 ≤ x → (x < tgtP ∨ tgtP + 2 * numA ≤ x) → w0 x = wm x :=
          fun x hx hr => hf x (shc_ge32 hx) (shc_notMem300 shc_tgt_clobs_lt300 hx) hr
        have hoc : outerCostFn m =
            (coarsenTgtOuterBaseCost w - 174) + fineLen kc * coarsenTgtInnerStepCost w :=
          dif_pos hm_lt
        have hbi := shc_remInit (shc_tgt_out_step_sum w (fineLen kc)) (hoc ▸ hrem0)
        have hci300 : 300 ≤ cInfoP + 5 * m := shc_geAdd h32c _
        have hno300 : 300 ≤ naoP + 2 * m := shc_geAdd h32n _
        obtain ⟨w1, r1, he1, hr1, hw1_lt, hv1, hf1⟩ :=
          shc_assignAddMul R A u Dc hw1 h294 dvTmp1 dvStageM 5 dvI (by decide) (by decide)
            om0 rem0 hw0 hsm hi (by decide) hm_half (shc_strideLt0 hm_lt (by decide) hcW)
            (shc_headS hbi)
        have hbi := shc_tailS hbi hr1
        have h1_we : w1 dvWorkE = naoP := (hf1 dvWorkE (by decide) (by decide)).trans hwe
        have h1_i : w1 dvI = m := (hf1 dvI (by decide) (by decide)).trans hi
        have h1_no0 : w1 (naoP + 2 * m) = coOut kc :=
          (shc_frHeap hf1 (by decide) hno300).trans
            ((h0_hp _ hno300 (shc_strideDisj0 hm_lt (by decide) (hDisjNo hpos))).trans (hNao kc).1)
        obtain ⟨w2, r2, he2, hr2, hw2_lt, hv2, hf2⟩ :=
          shc_assignLoadAddMul R A u Dc hw1 h294 dvTmp2 dvWorkE 2 dvI (by decide) (by decide)
            om0 r1 hw1_lt h1_we h1_i (by decide) hm_half (shc_ge32 hno300)
            (shc_strideLt0 hm_lt (by decide) hnW) h1_no0 (shc_headS hbi)
        have hbi := shc_tailS hbi hr2
        have h2_we : w2 dvWorkE = naoP := (hf2 dvWorkE (by decide) (by decide)).trans h1_we
        have h2_i : w2 dvI = m := (hf2 dvI (by decide) (by decide)).trans h1_i
        have hno1_300 : 300 ≤ naoP + 2 * m + 1 := shc_geAdd hno300 1
        have h2_no1 : w2 (naoP + 2 * m + 1) = coIn kc :=
          (shc_frHeap hf2 (by decide) hno1_300).trans
            ((shc_frHeap hf1 (by decide) hno1_300).trans
              ((h0_hp _ hno1_300 (shc_strideDisj hm_lt (by decide) (hDisjNo hpos))).trans
                (hNao kc).2))
        obtain ⟨w3, r3, he3, hr3, hw3_lt, hv3, hf3⟩ :=
          shc_assignLoadAddMulC R A u Dc hw1 h294 dvTmp3 dvWorkE 2 dvI 1 (by decide) (by decide)
            om0 r2 hw2_lt h2_we h2_i (by decide) hm_half (shc_ge32 hno1_300)
            (shc_strideLt hm_lt (by decide) hnW) h2_no1 (shc_headS hbi)
        have hbi := shc_tailS hbi hr3
        have hfr03 : ∀ a, 32 ≤ a → a ∉ [dvTmp1, dvTmp2, dvTmp3] → w3 a = w0 a := fun a ha hn' =>
          (hf3 a ha (shc_neOfNotMem (by decide) hn')).trans
            ((hf2 a ha (shc_neOfNotMem (by decide) hn')).trans
              (hf1 a ha (shc_neOfNotMem (by decide) hn')))
        have h3_t1 : w3 dvTmp1 = cInfoP + 5 * m :=
          (hf3 dvTmp1 (by decide) (by decide)).trans
            ((hf2 dvTmp1 (by decide) (by decide)).trans hv1)
        have hci3_300 : 300 ≤ cInfoP + 5 * m + 3 := shc_geAdd hci300 3
        have h3_ci3 : w3 (cInfoP + 5 * m + 3) = fineP kc :=
          (hfr03 _ (shc_ge32 hci3_300) (shc_notMem300 (by decide) hci3_300)).trans
            ((h0_hp _ hci3_300 (shc_strideDisj hm_lt (by decide) (hDisjCi hpos))).trans (hCI kc).1)
        obtain ⟨w4, r4, he4, hr4, hw4_lt, hv4, hf4⟩ :=
          shc_assignLoadAddC R A u Dc hw1 h294 dvTmp4 dvTmp1 3 (by decide)
            om0 r3 hw3_lt h3_t1 (shc_ge32 hci3_300) (shc_strideLt hm_lt (by decide) hcW)
            h3_ci3 (shc_headS hbi)
        have hbi := shc_tailS hbi hr4
        have h4_t1 : w4 dvTmp1 = cInfoP + 5 * m := (hf4 dvTmp1 (by decide) (by decide)).trans h3_t1
        have hci4_300 : 300 ≤ cInfoP + 5 * m + 4 := shc_geAdd hci300 4
        have h4_ci4 : w4 (cInfoP + 5 * m + 4) = fineLen kc :=
          (shc_frHeap hf4 (by decide) hci4_300).trans
            ((hfr03 _ (shc_ge32 hci4_300) (shc_notMem300 (by decide) hci4_300)).trans
              ((h0_hp _ hci4_300 (shc_strideDisj hm_lt (by decide) (hDisjCi hpos))).trans
                (hCI kc).2))
        obtain ⟨w5, r5, he5, hr5, hw5_lt, hv5, hf5⟩ :=
          shc_assignLoadAddC R A u Dc hw1 h294 dvTmp5 dvTmp1 4 (by decide)
            om0 r4 hw4_lt h4_t1 (shc_ge32 hci4_300) (shc_strideLt hm_lt (by decide) hcW)
            h4_ci4 (shc_headS hbi)
        have hbi := shc_tailS hbi hr5
        obtain ⟨w6, r6, he6, hr6, hw6_lt, hv6, hf6⟩ :=
          shc_assignC R A u Dc hw1 dvAcc1 0 om0 r5 hw5_lt (Nat.two_pow_pos w) (shc_headS hbi)
        have hbi := shc_tailS hbi hr6
        have hfr06 : ∀ a, 32 ≤ a → a ∉ shc_tgtPreClobs → w6 a = w0 a := fun a ha hn' =>
          (hf6 a ha (shc_neOfNotMem (by decide) hn')).trans
            ((hf5 a ha (shc_neOfNotMem (by decide) hn')).trans
              ((hf4 a ha (shc_neOfNotMem (by decide) hn')).trans
                (hfr03 a ha (shc_subMem (by decide) hn'))))
        have h6_hp : ∀ x, 300 ≤ x → (x < tgtP ∨ tgtP + 2 * numA ≤ x) → w6 x = wm x :=
          fun x hx hr => (hfr06 x (shc_ge32 hx) (shc_notMem300 shc_tgt_pre_lt300 hx)).trans
            (h0_hp x hx hr)
        have h6_t2 : w6 dvTmp2 = coOut kc :=
          (hf6 dvTmp2 (by decide) (by decide)).trans ((hf5 dvTmp2 (by decide) (by decide)).trans
            ((hf4 dvTmp2 (by decide) (by decide)).trans
              ((hf3 dvTmp2 (by decide) (by decide)).trans hv2)))
        have h6_t3 : w6 dvTmp3 = coIn kc :=
          (hf6 dvTmp3 (by decide) (by decide)).trans ((hf5 dvTmp3 (by decide) (by decide)).trans
            ((hf4 dvTmp3 (by decide) (by decide)).trans hv3))
        have h6_t4 : w6 dvTmp4 = fineP kc :=
          (hf6 dvTmp4 (by decide) (by decide)).trans
            ((hf5 dvTmp4 (by decide) (by decide)).trans hv4)
        have h6_t5 : w6 dvTmp5 = fineLen kc := (hf6 dvTmp5 (by decide) (by decide)).trans hv5
        have h6_wf : w6 dvWorkF = oldATbl := (hfr06 dvWorkF (by decide) (by decide)).trans hwf
        have h6_wc : w6 dvWorkC = tgtP := (hfr06 dvWorkC (by decide) (by decide)).trans hwc
        obtain ⟨w7, r7, he7, hr7, h7_k, h7_f⟩ :=
          shc_coarsenTgt_inner (R := R) (A := A) (u := u) (Dc := Dc) (om0 := om0) hw hw6_lt r6
            (fineP kc) (fineLen kc) oldATbl tgtP numA (coOut kc) (coIn kc)
            (fineEIdx kc) (fineW kc)
            (fun k => let hfp := Nat.zero_lt_of_lt k.isLt
              (h6_hp _ (shc_geAdd (h32_fp kc hfp) _)
                (shc_linDisj k.isLt (hDisjFp kc hfp))).trans (hFineL kc k))
            (fun k => let hap := Nat.zero_lt_of_lt (fineEIdx kc k).isLt
              (h6_hp _ (shc_geAdd2 (h32_at hap) _ _)
                (shc_strideDisj (fineEIdx kc k).isLt (by decide) (hDisjAt hap))).trans
                (hFineW kc k))
            (fun k1 k2 heq => eq_of_heq (hFineDisj kc k1 kc k2 heq).2)
            (hCoOutBd kc) (hCoInBd kc) (hSumW_lt kc)
            (h32_fp kc) (hFp_w kc) h32_at hAt_w h32_tg hTg_w
            (hDisjFp kc) hDisjAt hfl_w hNumA_w
            h6_t2 h6_t3 h6_t4 h6_t5 h6_wf h6_wc hv6 (shc_headL hbi)
        have hev_out : evalMemStmt w R A u Dc outerBody w0 om0 rem0 = some (w7, om0, r7) :=
          hMemStmt_seq_eq hw1 hw0 he1 (hMemStmt_seq_eq hw1 hw1_lt he2
            (hMemStmt_seq_eq hw1 hw2_lt he3 (hMemStmt_seq_eq hw1 hw3_lt he4
              (hMemStmt_seq_eq hw1 hw4_lt he5 (hMemStmt_seq_eq hw1 hw5_lt he6 he7)))))
        have hfr_out : ∀ x, 32 ≤ x → x ∉ shc_tgtBodyClobs →
            (∀ k : Fin (fineLen kc), x ≠ tgtP + 2 * (fineEIdx kc k).val ∧
              x ≠ tgtP + 2 * (fineEIdx kc k).val + 1) → w7 x = w0 x := fun x hx hn' hnex =>
          (h7_f x hx (shc_subMem (by decide) hn') hnex).trans
            (hfr06 x hx (shc_subMem (by decide) hn'))
        have hfrReg : ∀ s, 32 ≤ s → s < 300 → s ∉ shc_tgtBodyClobs → w7 s = w0 s :=
          fun s h1 h2 hn' => hfr_out s h1 hn' fun k =>
            let ht := shc_geAdd (h32_tg (Nat.zero_lt_of_lt (fineEIdx kc k).isLt))
              (2 * (fineEIdx kc k).val)
            ⟨shc_ne300 h2 ht, shc_ne300 h2 (shc_geAdd ht 1)⟩
        have hU : ∀ {s v}, 32 ≤ s ∧ s < 300 ∧ s ∉ shc_tgtBodyClobs ∧ s ≠ dvI →
            w0 s = v → Function.update w7 dvI (w0 dvI + 1) s = v := fun h hv =>
          (Function.update_of_ne h.2.2.2 _ _).trans ((hfrReg _ h.1 h.2.1 h.2.2.1).trans hv)
        have hm_eq : numC - (n - 1) = m + 1 := shc_subPred hn hn_le
        refine ⟨w7, om0, r7, hev_out, hoc.symm ▸ shc_tailL hbi hr7,
          hfrReg dvI (by decide) (by decide) (by decide),
          hfrReg dvIBnd (by decide) (by decide) (by decide),
          shc_subPredLe hn_le, hU (by decide) hb, by rw [Function.update_self, hi, hm_eq],
          hU (by decide) hsm, hU (by decide) hsn, hU (by decide) hwe, hU (by decide) hwf,
          hU (by decide) hwc, ?_, ?_⟩
        · intro c hcl k
          rw [hm_eq] at hcl
          have ht300 : 300 ≤ tgtP + 2 * (fineEIdx c k).val :=
            shc_geAdd (h32_tg (Nat.zero_lt_of_lt (fineEIdx c k).isLt)) _
          rw [shc_updHi (by decide) ht300, shc_updHi (by decide) (shc_geAdd ht300 1)]
          by_cases hcl' : c.val < m
          · have hne : ∀ k' : Fin (fineLen kc),
                (fineEIdx c k).val ≠ (fineEIdx kc k').val := fun k' heq =>
              Nat.ne_of_lt hcl' (congrArg Fin.val (hFineDisj c k kc k' heq).1)
            have f0 := hfr_out _ (shc_ge32 ht300) (shc_notMem300 shc_tgt_body_lt300 ht300)
              (fun k' => (shc_pairNe (p := tgtP) (hne k')).1)
            have f1 := hfr_out _ (shc_ge32 (shc_geAdd ht300 1))
              (shc_notMem300 shc_tgt_body_lt300 (shc_geAdd ht300 1))
              (fun k' => (shc_pairNe (p := tgtP) (hne k')).2)
            rw [f0, f1]; exact hck c hcl' k
          · have cfin : c = kc := Fin.ext (shc_eqOfLtSucc hcl hcl')
            subst cfin; exact h7_k k
        · intro x hx hn' r0
          rw [Function.update_of_ne (shc_neOfNotMem (by decide) hn')]
          exact (hfr_out x hx (shc_subMem (by decide) hn')
            (fun k => shc_rgPairNe (fineEIdx kc k).isLt r0)).trans (hf x hx hn' r0))
      (shc_headLEq hfc hbo)
  have hom1 : om1 = om := evalMemStmt_om_eq hw1 rem _ wm om wm1 om1 rem1
    hBuildCoarsenTgt_noStoreOut hev1
  subst hom1
  obtain ⟨_, _, _, _, _, _, _, _, h1_ck, h1_f⟩ := hInv1
  exact ⟨wm1, rem1, hev1, shc_tailLEq hfc hbo hrem1,
    fun c k => h1_ck c (by rw [Nat.sub_zero]; exact c.isLt) k, h1_f⟩

private lemma shc_lt300_of_all {l : List ℕ} (h : l.all (fun x => decide (x < 300)) = true) :
    ∀ x ∈ l, x < 300 := fun x hx => of_decide_eq_true (List.all_eq_true.mp h x hx)
private lemma shc_notMem_of_all {l : List ℕ} {s : ℕ}
    (h : l.all (fun x => decide (x ≠ s)) = true) : s ∉ l :=
  fun hs => of_decide_eq_true (List.all_eq_true.mp h s hs) rfl

private def shc_coProClobs : List ℕ := [dvDescPtr, dvStageM, dvStageN, dvTermRet, dvWorkC, dvHeap]
private def shc_coMidClobs : List ℕ := [dvWorkF, dvWorkB, dvWorkC, dvHeap] ++ fillIdArrClobs
private def shc_co816Clobs : List ℕ :=
  [dvWorkF, dvWorkB, dvWorkC, dvHeap, dvWorkA, dvWorkD] ++ fillIdArrClobs ++ coarsenTgtClobs
private lemma shc_coPro_lt300 : ∀ x ∈ shc_coProClobs, x < 300 := by decide
private lemma shc_coMid_lt300 : ∀ x ∈ shc_coMidClobs, x < 300 := by decide
private lemma shc_co816_lt300 : ∀ x ∈ shc_co816Clobs, x < 300 := by decide
private lemma shc_bfg_lt300 : ∀ x ∈ buildFGFromListsClobs, x < 300 := shc_lt300_of_all rfl
private lemma shc_rua_lt300 : ∀ x ∈ runUnitArcStepAndExecClobs, x < 300 := fun x hx => by
  simp only [runUnitArcStepAndExecClobs, List.mem_append] at hx
  rcases hx with (h | h) | h <;> exact shc_lt300_of_all rfl x h
private lemma shc_tmpFg_not_rua : dvTmpFg ∉ runUnitArcStepAndExecClobs := fun hx => by
  simp only [runUnitArcStepAndExecClobs, List.mem_append] at hx
  rcases hx with (h | h) | h <;> exact shc_notMem_of_all rfl h
private lemma shc_coPro_sub : ∀ x ∈ shc_coProClobs, x ∈ buildCoarsenClobs := fun _ hx => by
  simp only [shc_coProClobs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [buildCoarsenClobs, List.mem_append, List.mem_cons, true_or, or_true]
private lemma shc_co816_sub : ∀ x ∈ shc_co816Clobs, x ∈ buildCoarsenClobs := fun _ hx => by
  simp only [shc_co816Clobs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with ((rfl | rfl | rfl | rfl | rfl | rfl) | h) | h <;>
    simp only [buildCoarsenClobs, List.mem_append, List.mem_cons, true_or, or_true, *]
private lemma shc_ca_sub : ∀ x ∈ coarsenArcsClobs, x ∈ buildCoarsenClobs := fun _ h => by
  simp only [buildCoarsenClobs, List.mem_append, h, true_or, or_true]
private lemma shc_bfg_sub : ∀ x ∈ buildFGFromListsClobs, x ∈ buildCoarsenClobs := fun _ h => by
  simp only [buildCoarsenClobs, List.mem_append, h, true_or, or_true]
private lemma shc_rua_sub : ∀ x ∈ runUnitArcStepAndExecClobs, x ∈ buildCoarsenClobs := fun _ h => by
  simp only [buildCoarsenClobs, List.mem_append, h, or_true]
private lemma shc_curFg_mem : dvCurFg ∈ buildCoarsenClobs := by
  simp only [buildCoarsenClobs, List.mem_append, List.mem_cons, true_or, or_true]
private lemma shc_fillId_vv_cost (w n : ℕ) :
    200 + hExprCost w (eV dvWorkB) + hExprCost w (eV dvP2) + n * fillIdStepCost =
      248 + n * fillIdStepCost := by simp only [hExprCost]
private lemma shc_coarsen_cost_sum (numV numA numC maxOldDeg maxCoDeg sumOps maxArgs w : ℕ) :
    48 + (48 + (48 + (138 + (48 + ((66 * w + 204) + ((200 + numC * coarsenArcsStepCost w) +
      (buildFGFromListsCost numV numC maxCoDeg w + (138 + (48 + ((248 + numV * fillIdStepCost) +
        (114 + ((66 * w + 204) + ((200 + numC * coarsenTgtOuterBaseCost w +
          numA * coarsenTgtInnerStepCost w) + (48 + (48 +
            (runUnitArcStepAndExecCost numV maxOldDeg sumOps maxArgs w + 48)))))))))))))))) ≤
      buildCoarsenCost numV numA numC maxOldDeg maxCoDeg sumOps maxArgs w := by
  dsimp only [buildCoarsenCost]; omega

private lemma shc_co_hp_fg {hpInit nV nC nA dSz oSz M : ℕ}
    (h : hpInit + (7 * nV + 12 * nC + 2 * nA + 4) + dSz + oSz < M) :
    hpInit + 3 * nC + 4 + 5 * nV + 3 * nC + nV + 2 * nC + 4 * nC < M := by omega
private lemma shc_co_hp_fg0 {hpInit nV nC M : ℕ}
    (h : hpInit + 3 * nC + 4 + 5 * nV + 3 * nC + nV + 2 * nC + 4 * nC < M) :
    hpInit + 3 * nC < M := by omega
private lemma shc_co_hp_mid {hpInit nV nC midFG : ℕ}
    (h : midFG ≤ hpInit + 3 * nC + 4 + 5 * nV + 3 * nC + nV + 2 * nC + 4 * nC) :
    midFG ≤ hpInit + 6 * nV + 12 * nC + 4 := by omega
private lemma shc_co_hp_pre {hpInit nV nC nA midFG : ℕ}
    (h : midFG ≤ hpInit + 6 * nV + 12 * nC + 4) :
    midFG + nV + 2 * nA ≤ hpInit + (7 * nV + 12 * nC + 2 * nA + 4) := by omega
private lemma shc_co_hp_run {a b dSz oSz M : ℕ} (hab : a ≤ b)
    (h : b + dSz + oSz < M) : a + dSz + oSz < M := by omega
private lemma shc_co_hp_hi {midPre b dSz opsP nV oSum hp : ℕ}
    (h1 : midPre ≤ b) (h2 : opsP ≤ midPre + dSz) (h3 : hp ≤ opsP + 4 * nV + oSum) :
    hp ≤ b + dSz + (4 * nV + oSum) := by omega
private lemma shc_co_sum2 (a : ℕ) : 2 * (a + a) = 4 * a := by omega

private lemma shc_outOff_eq {sh : FGShape} (S : CanonSlots sh) {v1 v2 : sh.Pos} (hv : v1 = v2)
    (j : Fin (S.outDeg v1)) {a : sh.Arc} (ha : (S.outSlots v1 j).1 = a) (h2 : sh.src a = v2) :
    S.outOff v1 j = S.outOff v2 ((S.outSlots v2).symm ⟨a, h2⟩) := by
  subst hv; exact congrArg (S.outOff v1) ((S.outSlots v1).injective
    (Subtype.ext (by rw [ha, Equiv.apply_symm_apply])))
private lemma shc_inOff_eq {sh : FGShape} (S : CanonSlots sh) {v1 v2 : sh.Pos} (hv : v1 = v2)
    (j : Fin (S.inDeg v1)) {a : sh.Arc} (ha : (S.inSlots v1 j).1 = a) (h2 : sh.dst a = v2) :
    S.inOff v1 j = S.inOff v2 ((S.inSlots v2).symm ⟨a, h2⟩) := by
  subst hv; exact congrArg (S.inOff v1) ((S.inSlots v1).injective
    (Subtype.ext (by rw [ha, Equiv.apply_symm_apply])))
private lemma shc_outOff_symm_congr {sh : FGShape} (S : CanonSlots sh) {v1 v2 : sh.Pos}
    (hv : v1 = v2) {a1 a2 : sh.Arc} (ha : a1 = a2) (h1 : sh.src a1 = v1) (h2 : sh.src a2 = v2) :
    S.outOff v1 ((S.outSlots v1).symm ⟨a1, h1⟩) =
      S.outOff v2 ((S.outSlots v2).symm ⟨a2, h2⟩) := by subst hv; subst ha; rfl
private lemma shc_inOff_symm_congr {sh : FGShape} (S : CanonSlots sh) {v1 v2 : sh.Pos}
    (hv : v1 = v2) {a1 a2 : sh.Arc} (ha : a1 = a2) (h1 : sh.dst a1 = v1) (h2 : sh.dst a2 = v2) :
    S.inOff v1 ((S.inSlots v1).symm ⟨a1, h1⟩) =
      S.inOff v2 ((S.inSlots v2).symm ⟨a2, h2⟩) := by subst hv; subst ha; rfl
private lemma shc_dep_congr {α C : Type} {g : α → C} (f : ∀ c : C, {e : α // g e = c} → ℕ)
    {c1 c2 : C} (hc : c1 = c2) {e1 e2 : α} (he : e1 = e2) (h1 : g e1 = c1) (h2 : g e2 = c2) :
    f c1 ⟨e1, h1⟩ = f c2 ⟨e2, h2⟩ := by subst hc; subst he; rfl

lemma evalMemStmt_hBuildCoarsen {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {sh : FGShape} (S : CanonSlots sh)
    {C : Type} [Fintype C] [DecidableEq C] (g : sh.Arc → C)
    (csrc cdst : C → sh.Pos) (hsrc : ∀ e, sh.src e = csrc (g e))
    (hdst : ∀ e, sh.dst e = cdst (g e)) (bC : C → ℕ)
    (cOut : ∀ v, List {c : C // csrc c = v}) (cOut_nd : ∀ v, (cOut v).Nodup)
    (cOut_mem : ∀ v c, c ∈ cOut v)
    (cIn : ∀ v, List {c : C // cdst c = v}) (cIn_nd : ∀ v, (cIn v).Nodup)
    (cIn_mem : ∀ v c, c ∈ cIn v)
    (fine : ∀ c : C, List {e : sh.Arc // g e = c}) (fine_nd : ∀ c, (fine c).Nodup)
    (fine_mem : ∀ c e, e ∈ fine c)
    (hsum : ∀ c, bC c = ∑ k : Fin (fine c).length, sh.b ((fine c)[k.val]'k.isLt).1)
    {lib : List TermCircuit} (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    {F : sh.Factors} (Cf : CanonSymFactors S F lib)
    {numV numA numC : ℕ} (cV : Fin numV ≃ sh.Pos) (cA : Fin numA ≃ sh.Arc) (cC : Fin numC ≃ C)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (oldFg opsPtr cOutHdrPtr cInHdrPtr cInfoPtr hpLo mid1 hpInit
      maxOldDeg maxCoDeg maxArgs : ℕ)
    (cOutListPtrs cInListPtrs : Fin numV → ℕ) (fineListPtrs : Fin numC → ℕ)
    (hArgsC : ∀ v, ∀ op ∈ (Cf.p v).ops, op.argsLen ≤ maxArgs)
    (hArgs_half : maxArgs < 2 ^ (w - 1))
    (h32_lo : 300 ≤ hpLo) (hLoMid : hpLo ≤ mid1) (hMidInit : mid1 ≤ hpInit)
    (h32_ops : 300 ≤ opsPtr) (hOpsEnd : opsPtr + 4 * numV ≤ mid1)
    (h32_coh : 300 ≤ cOutHdrPtr) (hcohEnd : cOutHdrPtr + 2 * numV ≤ hpInit)
    (h32_cih : 300 ≤ cInHdrPtr) (hcihEnd : cInHdrPtr + 2 * numV ≤ hpInit)
    (h32_ci : 0 < numC → 300 ≤ cInfoPtr) (hciEnd : cInfoPtr + 5 * numC ≤ hpInit)
    (hFG : FGMem wm oldFg S cV cA hpLo mid1)
    (hOpsArr : OpsArrMem wm opsPtr numV cV Cf hpLo mid1)
    (hCOutHdr : ∀ k : Fin numV, wm (cOutHdrPtr + 2 * k.val) = cOutListPtrs k ∧
      wm (cOutHdrPtr + 2 * k.val + 1) = (cOut (cV k)).length)
    (hCOutList : ∀ k : Fin numV, 0 < (cOut (cV k)).length →
      300 ≤ cOutListPtrs k ∧ cOutListPtrs k + (cOut (cV k)).length ≤ hpInit ∧
      ∀ j : Fin (cOut (cV k)).length,
        wm (cOutListPtrs k + j.val) = (cC.symm ((cOut (cV k))[j.val]'j.isLt).1).val)
    (hCInHdr : ∀ k : Fin numV, wm (cInHdrPtr + 2 * k.val) = cInListPtrs k ∧
      wm (cInHdrPtr + 2 * k.val + 1) = (cIn (cV k)).length)
    (hCInList : ∀ k : Fin numV, 0 < (cIn (cV k)).length →
      300 ≤ cInListPtrs k ∧ cInListPtrs k + (cIn (cV k)).length ≤ hpInit ∧
      ∀ j : Fin (cIn (cV k)).length,
        wm (cInListPtrs k + j.val) = (cC.symm ((cIn (cV k))[j.val]'j.isLt).1).val)
    (hCInfo : ∀ c : Fin numC,
      wm (cInfoPtr + 5 * c.val) = (cV.symm (csrc (cC c))).val ∧
      wm (cInfoPtr + 5 * c.val + 1) = (cV.symm (cdst (cC c))).val ∧
      wm (cInfoPtr + 5 * c.val + 2) = bC (cC c) ∧
      wm (cInfoPtr + 5 * c.val + 3) = fineListPtrs c ∧
      wm (cInfoPtr + 5 * c.val + 4) = (fine (cC c)).length)
    (hFineList : ∀ c : Fin numC, 0 < (fine (cC c)).length →
      300 ≤ fineListPtrs c ∧ fineListPtrs c + (fine (cC c)).length ≤ hpInit ∧
      ∀ k : Fin (fine (cC c)).length,
        wm (fineListPtrs c + k.val) = (cA.symm ((fine (cC c))[k.val]'k.isLt).1).val)
    (hMaxOldDeg : ∀ v, S.outDeg v ≤ maxOldDeg ∧ S.inDeg v ≤ maxOldDeg)
    (hMaxCoDeg : ∀ v, (cOut v).length ≤ maxCoDeg ∧ (cIn v).length ≤ maxCoDeg)
    (hMaxOld_half : maxOldDeg < 2 ^ (w - 1)) (hMaxCo_half : maxCoDeg < 2 ^ (w - 1))
    (hNumV_half : numV < 2 ^ (w - 1)) (hNumA_half : 3 * numA < 2 ^ (w - 1))
    (hNumC_half : 3 * numC < 2 ^ (w - 1))
    (hNB_w : ∀ k : Fin numV, (S.coarsen csrc cdst bC cOut cOut_nd cOut_mem
      cIn cIn_nd cIn_mem).nBits (cV k) < 2 ^ w)
    (hWires : ∀ v, ((applyFlatStep (flatStep_coarsen S g csrc cdst hsrc hdst bC cOut cOut_nd
      cOut_mem cIn cIn_nd cIn_mem fine fine_nd fine_mem hsum lib 2 hLibOK) heqLib hLibOK
      Cf).p v).numIn +
      ((applyFlatStep (flatStep_coarsen S g csrc cdst hsrc hdst bC cOut cOut_nd
      cOut_mem cIn cIn_nd cIn_mem fine fine_nd fine_mem hsum lib 2 hLibOK) heqLib hLibOK
      Cf).p v).numHid < 2 ^ w)
    (hHpEnd : hpInit + (7 * numV + 12 * numC + 2 * numA + 4) +
      (7 * numV + ∑ k : Fin numV, (3 * (S.outDeg (cV k) + S.inDeg (cV k)) + 3)) +
      (4 * numV + ∑ wIdx : Fin numV,
        (7 * ((applyFlatStep (flatStep_coarsen S g csrc cdst hsrc hdst bC cOut cOut_nd cOut_mem
          cIn cIn_nd cIn_mem fine fine_nd fine_mem hsum lib 2 hLibOK) heqLib hLibOK Cf).p
          (cV wIdx)).ops.length +
          2 * (((applyFlatStep (flatStep_coarsen S g csrc cdst hsrc hdst bC cOut cOut_nd cOut_mem
            cIn cIn_nd cIn_mem fine fine_nd fine_mem hsum lib 2 hLibOK) heqLib hLibOK Cf).p
            (cV wIdx)).ops.map (·.argsLen)).sum)) < 2 ^ w)
    (hFg : wm dvCurFg = oldFg) (hOps : wm dvCurOpsPtr = opsPtr) (hP2 : wm dvP2 = numV)
    (hWA : wm dvWorkA = cOutHdrPtr) (hWB : wm dvWorkB = cInHdrPtr)
    (hWC : wm dvWorkC = cInfoPtr) (hTD : wm dvTmpD = numC)
    (hWD : wm dvWorkD = hpLo) (hHp : wm dvHeap = hpInit)
    {rem : ℕ}
    (hrem : buildCoarsenCost numV numA numC maxOldDeg maxCoDeg
      (∑ wIdx : Fin numV, ((applyFlatStep (flatStep_coarsen S g csrc cdst hsrc hdst bC cOut cOut_nd
        cOut_mem cIn cIn_nd cIn_mem fine fine_nd fine_mem hsum lib 2 hLibOK) heqLib hLibOK
        Cf).p (cV wIdx)).ops.length) maxArgs w ≤ rem) :
    let St := flatStep_coarsen S g csrc cdst hsrc hdst bC cOut cOut_nd cOut_mem
      cIn cIn_nd cIn_mem fine fine_nd fine_mem hsum lib 2 hLibOK
    let Cnext := applyFlatStep St heqLib hLibOK Cf
    let S' := S.coarsen csrc cdst bC cOut cOut_nd cOut_mem cIn cIn_nd cIn_mem
    ∃ wm' rem',
      evalMemStmt w R A u Dc hBuildCoarsen wm om rem = some (wm', om, rem') ∧
      rem - buildCoarsenCost numV numA numC maxOldDeg maxCoDeg
        (∑ wIdx : Fin numV, (Cnext.p (cV wIdx)).ops.length) maxArgs w ≤ rem' ∧
      FGMem wm' (wm' dvCurFg) S' cV cC hpLo (wm' dvHeap) ∧
      300 ≤ wm' dvCurOpsPtr ∧
      wm' dvCurOpsPtr + 4 * numV ≤ wm' dvHeap ∧
      OpsArrMem (sh := sh.coarsenShape csrc cdst bC) wm' (wm' dvCurOpsPtr) numV cV Cnext
        (wm' dvCurOpsPtr + 4 * numV) (wm' dvHeap) ∧
      hpInit ≤ wm' dvHeap ∧
      wm' dvHeap ≤ hpInit + (7 * numV + 12 * numC + 2 * numA + 4) +
        (7 * numV + ∑ k : Fin numV, (3 * (S.outDeg (cV k) + S.inDeg (cV k)) + 3)) +
        (4 * numV + ∑ wIdx : Fin numV,
          (7 * (Cnext.p (cV wIdx)).ops.length +
            2 * ((Cnext.p (cV wIdx)).ops.map (·.argsLen)).sum)) ∧
      (∀ x, 32 ≤ x → x ∉ buildCoarsenClobs → (x < hpInit ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro St Cnext S'
  obtain ⟨hw1, _, hw4, h294⟩ := shc_w9 hw
  have hV_w : numV < 2 ^ w := shc_halfLt hw1 hNumV_half
  have hA_half : numA < 2 ^ (w - 1) := shc_ltOf3Mul hNumA_half
  have hC_half : numC < 2 ^ (w - 1) := shc_ltOf3Mul hNumC_half
  have hLoInit : hpLo ≤ hpInit := le_trans hLoMid hMidInit
  have h32_init : 300 ≤ hpInit := le_trans h32_lo hLoInit
  have ⟨_, hf_na, hf_lo, hf_r0, hf_r1, hf_r2, _, hfg_a⟩ := hFG
  let oldATbl := wm (oldFg + 3)
  have hfg300 : 300 ≤ oldFg := le_trans h32_lo hf_lo
  have hfg4_le_at : oldFg + 4 ≤ oldATbl :=
    le_trans hf_r0 (le_trans (Nat.le_add_right _ _) hf_r1)
  have hat300 : 300 ≤ oldATbl := le_trans hfg300 (le_trans (Nat.le_add_right _ _) hfg4_le_at)
  have hat_le_init : oldATbl + 3 * numA ≤ hpInit := le_trans hf_r2 hMidInit
  have hfg4_le_init : oldFg + 4 ≤ hpInit :=
    le_trans hfg4_le_at (le_trans (Nat.le_add_right _ _) hat_le_init)
  let cArcInP := hpInit
  let hpFG0 := hpInit + 3 * numC
  have hinit_le_fg0 : hpInit ≤ hpFG0 := Nat.le_add_right _ _
  have hfg_end_w : hpFG0 + 4 + 5 * numV + 3 * numC + numV + 2 * numC + 4 * numC < 2 ^ w :=
    shc_co_hp_fg hHpEnd
  have hpFG0_w : hpFG0 < 2 ^ w := shc_co_hp_fg0 hfg_end_w
  have hinit_w : hpInit < 2 ^ w := lt_of_le_of_lt hinit_le_fg0 hpFG0_w
  have hbo := shc_remInit (shc_coarsen_cost_sum numV numA numC maxOldDeg maxCoDeg
    (∑ wIdx : Fin numV, (Cnext.p (cV wIdx)).ops.length) maxArgs w) hrem
  obtain ⟨w1, r1, he1, hr1, hw1_lt, hv1, hf1⟩ :=
    shc_assignV R A u Dc hw1 h294 dvDescPtr dvWorkD (by decide) om rem hwm hWD (shc_headS hbo)
  have hbo := shc_tailS hbo hr1
  obtain ⟨w2, r2, he2, hr2, hw2_lt, hv2, hf2⟩ :=
    shc_assignV R A u Dc hw1 h294 dvStageM dvWorkC (by decide) om r1 hw1_lt
      ((hf1 dvWorkC (by decide) (by decide)).trans hWC) (shc_headS hbo)
  have hbo := shc_tailS hbo hr2
  obtain ⟨w3, r3, he3, hr3, hw3_lt, hv3, hf3⟩ :=
    shc_assignV R A u Dc hw1 h294 dvStageN dvTmpD (by decide) om r2 hw2_lt
      ((hf2 dvTmpD (by decide) (by decide)).trans
        ((hf1 dvTmpD (by decide) (by decide)).trans hTD)) (shc_headS hbo)
  have hbo := shc_tailS hbo hr3
  have hfr03 : ∀ a, 32 ≤ a → a ∉ [dvDescPtr, dvStageM, dvStageN] → w3 a = wm a := fun a ha hn' =>
    (hf3 a ha (shc_neOfNotMem (by decide) hn')).trans
      ((hf2 a ha (shc_neOfNotMem (by decide) hn')).trans
        (hf1 a ha (shc_neOfNotMem (by decide) hn')))
  have h3_fg : w3 dvCurFg = oldFg := (hfr03 dvCurFg (by decide) (by decide)).trans hFg
  have hfg1_300 : 300 ≤ oldFg + 1 := shc_geAdd hfg300 1
  have hfg1_w : oldFg + 1 < 2 ^ w :=
    lt_trans (shc_addLtOfLe hfg4_le_init (by decide)) hinit_w
  obtain ⟨w4, r4, he4, hr4, hw4_lt, hv4, hf4⟩ :=
    shc_assignLoadAddC R A u Dc hw1 h294 dvTermRet dvCurFg 1 (by decide) om r3 hw3_lt h3_fg
      (shc_ge32 hfg1_300) hfg1_w
      ((hfr03 _ (shc_ge32 hfg1_300) (shc_notMem300 (by decide) hfg1_300)).trans hf_na)
      (shc_headS hbo)
  have hbo := shc_tailS hbo hr4
  have h4_hp : w4 dvHeap = hpInit :=
    (hf4 dvHeap (by decide) (by decide)).trans ((hfr03 dvHeap (by decide) (by decide)).trans hHp)
  obtain ⟨w5, r5, he5, hr5, hw5_lt, hv5, hf5⟩ :=
    shc_assignV R A u Dc hw1 h294 dvWorkC dvHeap (by decide) om r4 hw4_lt h4_hp (shc_headS hbo)
  have hbo := shc_tailS hbo hr5
  have h5_hp : w5 dvHeap = hpInit := (hf5 dvHeap (by decide) (by decide)).trans h4_hp
  have h5_sn : w5 dvStageN = numC :=
    (hf5 dvStageN (by decide) (by decide)).trans ((hf4 dvStageN (by decide) (by decide)).trans hv3)
  obtain ⟨w6, r6, he6, hr6, hw6_lt, hv6, hf6⟩ :=
    shc_assignAddMul R A u Dc hw1 h294 dvHeap dvHeap 3 dvStageN (by decide) (by decide)
      om r5 hw5_lt h5_hp h5_sn (by decide) hC_half hpFG0_w (shc_headS hbo)
  have hbo := shc_tailS hbo hr6
  have hfr06 : ∀ a, 32 ≤ a → a ∉ shc_coProClobs → w6 a = wm a := fun a ha hn' =>
    (hf6 a ha (shc_neOfNotMem (by decide) hn')).trans
      ((hf5 a ha (shc_neOfNotMem (by decide) hn')).trans
        ((hf4 a ha (shc_neOfNotMem (by decide) hn')).trans
          (hfr03 a ha (shc_subMem (by decide) hn'))))
  have h6_hp_eq : ∀ x, 300 ≤ x → w6 x = wm x :=
    fun x hx => hfr06 x (shc_ge32 hx) (shc_notMem300 shc_coPro_lt300 hx)
  have h6_sm : w6 dvStageM = cInfoPtr :=
    (hf6 dvStageM (by decide) (by decide)).trans ((hf5 dvStageM (by decide) (by decide)).trans
      ((hf4 dvStageM (by decide) (by decide)).trans
        ((hf3 dvStageM (by decide) (by decide)).trans hv2)))
  have h6_sn : w6 dvStageN = numC := (hf6 dvStageN (by decide) (by decide)).trans h5_sn
  have h6_wc : w6 dvWorkC = cArcInP := (hf6 dvWorkC (by decide) (by decide)).trans hv5
  have h6_tr : w6 dvTermRet = numA :=
    (hf6 dvTermRet (by decide) (by decide)).trans
      ((hf5 dvTermRet (by decide) (by decide)).trans hv4)
  have h6_dp : w6 dvDescPtr = hpLo :=
    (hf6 dvDescPtr (by decide) (by decide)).trans ((hf5 dvDescPtr (by decide) (by decide)).trans
      ((hf4 dvDescPtr (by decide) (by decide)).trans ((hf3 dvDescPtr (by decide) (by decide)).trans
        ((hf2 dvDescPtr (by decide) (by decide)).trans hv1))))
  obtain ⟨w7, r7, he7, hr7, h7_ai, hf7⟩ :=
    evalMemStmt_hBuildCoarsenArcs (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r6)
      hw hw6_lt cInfoPtr cArcInP numC (fun c => (cV.symm (csrc (cC c))).val)
      (fun c => (cV.symm (cdst (cC c))).val) (fun c => bC (cC c))
      (fun c => let hc := h32_ci (Nat.zero_lt_of_lt c.isLt)
        ⟨(h6_hp_eq _ (shc_geAdd hc _)).trans (hCInfo c).1,
         (h6_hp_eq _ (shc_geAdd2 hc _ _)).trans (hCInfo c).2.1,
         (h6_hp_eq _ (shc_geAdd2 hc _ _)).trans (hCInfo c).2.2.1⟩)
      h32_ci (fun _ => lt_of_le_of_lt hciEnd hinit_w) (fun _ => h32_init)
      (fun _ => hpFG0_w) (fun _ => Or.inl hciEnd) hC_half h6_sm h6_sn h6_wc (shc_headS hbo)
  have hbo := shc_tailS hbo hr7
  have hw7_lt := (evalMemStmt_props w R A u Dc hw1 r6 _ w6 om w7 om r7 he7 hw6_lt).2
  have hfr07 : ∀ x, 32 ≤ x → x ∉ shc_coProClobs → x ∉ coarsenArcsClobs →
      (x < hpInit ∨ hpFG0 ≤ x) → w7 x = wm x :=
    fun x hx hn1 hn2 hrg => (hf7 x hx hn2 hrg).trans (hfr06 x hx hn1)
  have h7_old : ∀ x, 300 ≤ x → x < hpInit → w7 x = wm x := fun x hx hlt =>
    hfr07 x (shc_ge32 hx) (shc_notMem300 shc_coPro_lt300 hx)
      (shc_notMem300 shc_arcs_clobs_lt300 hx) (Or.inl hlt)
  have h7_r0 : ∀ {s v}, 32 ≤ s ∧ s < 300 ∧ s ∉ shc_coProClobs ∧ s ∉ coarsenArcsClobs →
      wm s = v → w7 s = v := fun h hv =>
    (hfr07 _ h.1 h.2.2.1 h.2.2.2 (Or.inl (shc_lt300 h.2.1 h32_init))).trans hv
  have h7_r6 : ∀ {s v}, 32 ≤ s ∧ s < 300 ∧ s ∉ coarsenArcsClobs → w6 s = v → w7 s = v :=
    fun h hv => (hf7 _ h.1 h.2.2 (Or.inl (shc_lt300 h.2.1 h32_init))).trans hv
  have h7_p2 : w7 dvP2 = numV := h7_r0 (by decide) hP2
  have h7_td : w7 dvTmpD = numC := h7_r0 (by decide) hTD
  have h7_wa : w7 dvWorkA = cOutHdrPtr := h7_r0 (by decide) hWA
  have h7_wb : w7 dvWorkB = cInHdrPtr := h7_r0 (by decide) hWB
  have h7_wc : w7 dvWorkC = cArcInP := h7_r6 (by decide) h6_wc
  have h7_hp : w7 dvHeap = hpFG0 := h7_r6 (by decide) hv6
  have h7_sm : w7 dvStageM = cInfoPtr := h7_r6 (by decide) h6_sm
  have h7_sn : w7 dvStageN = numC := h7_r6 (by decide) h6_sn
  have h7_tr : w7 dvTermRet = numA := h7_r6 (by decide) h6_tr
  have h7_dp : w7 dvDescPtr = hpLo := h7_r6 (by decide) h6_dp
  have hsum_s' : ∑ k : Fin numV, 2 * (S'.outDeg (cV k) + S'.inDeg (cV k)) = 4 * numC := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, fg_sum_outDeg_eq S' cV cC,
      fg_sum_inDeg_eq S' cV cC, shc_co_sum2]
  let nBitsP := hpFG0 + 4 + 5 * numV + 3 * numC
  let naoP := nBitsP + numV
  obtain ⟨w8, r8, he8, hr8, h8_fg, h8_nbP, h8_naoP, h8_hp_lo, h8_hp_hi, h8_FGM, h8_nb, h8_naos,
      hf8⟩ :=
    evalMemStmt_hBuildFGFromLists (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r7)
      hw S' cV cC hw7_lt cOutHdrPtr cInHdrPtr cArcInP hpLo hpFG0 maxCoDeg
      cOutListPtrs cInListPtrs h32_lo (le_trans hLoInit hinit_le_fg0)
      h32_coh (le_trans hcohEnd hinit_le_fg0) h32_cih (le_trans hcihEnd hinit_le_fg0)
      h32_init le_rfl
      (fun k =>
        ⟨(h7_old _ (shc_geAdd h32_coh _) (shc_strideLt0 k.isLt (by decide) hcohEnd)).trans
          (hCOutHdr k).1,
         (h7_old _ (shc_geAdd2 h32_coh _ _) (shc_strideLt k.isLt (by decide) hcohEnd)).trans
          (hCOutHdr k).2⟩)
      (fun k hk => let ⟨a, b, hc⟩ := hCOutList k hk
        ⟨a, le_trans b hinit_le_fg0, fun j =>
          (h7_old _ (shc_geAdd a _) (shc_addLtOfLe b j.isLt)).trans (hc j)⟩)
      (fun k =>
        ⟨(h7_old _ (shc_geAdd h32_cih _) (shc_strideLt0 k.isLt (by decide) hcihEnd)).trans
          (hCInHdr k).1,
         (h7_old _ (shc_geAdd2 h32_cih _ _) (shc_strideLt k.isLt (by decide) hcihEnd)).trans
          (hCInHdr k).2⟩)
      (fun k hk => let ⟨a, b, hc⟩ := hCInList k hk
        ⟨a, le_trans b hinit_le_fg0, fun j =>
          (h7_old _ (shc_geAdd a _) (shc_addLtOfLe b j.isLt)).trans (hc j)⟩)
      h7_ai hMaxCoDeg hMaxCo_half hNumV_half hNumC_half
      (by rw [hsum_s']; exact hfg_end_w) hNB_w h7_p2 h7_td h7_wa h7_wb h7_wc h7_hp
      (shc_headS hbo)
  have hbo := shc_tailS hbo hr8
  have hw8_lt := (evalMemStmt_props w R A u Dc hw1 r7 _ w7 om w8 om r8 he8 hw7_lt).2
  let midFG := w8 dvHeap; let tgtP := midFG + numV; let midPre := tgtP + 2 * numA
  have hfg0_300 : 300 ≤ hpFG0 := le_trans h32_init hinit_le_fg0
  have hfg0_le_nb : hpFG0 ≤ nBitsP :=
    le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
  have hnb_le_nao : nBitsP ≤ naoP := Nat.le_add_right _ _
  have hnao_le_mid : naoP ≤ midFG := le_trans (Nat.le_add_right _ _) h8_hp_lo
  have hfg0_le_mid : hpFG0 ≤ midFG := le_trans hfg0_le_nb (le_trans hnb_le_nao hnao_le_mid)
  have hinit_le_mid : hpInit ≤ midFG := le_trans hinit_le_fg0 hfg0_le_mid
  have hnb300 := le_trans hfg0_300 hfg0_le_nb; have hnao300 := le_trans hnb300 hnb_le_nao
  have hmid300 := le_trans h32_init hinit_le_mid
  have hmid_le_tgt : midFG ≤ tgtP := Nat.le_add_right _ _
  have htgt_le_pre : tgtP ≤ midPre := Nat.le_add_right _ _
  have hmid_le_pre := le_trans hmid_le_tgt htgt_le_pre
  have hinit_le_pre := le_trans hinit_le_mid hmid_le_pre
  have htgt300 := le_trans hmid300 hmid_le_tgt; have hpre300 := le_trans htgt300 htgt_le_pre
  have hmidFG_le : midFG ≤ hpInit + 6 * numV + 12 * numC + 4 :=
    shc_co_hp_mid (by rw [hsum_s'] at h8_hp_hi; exact h8_hp_hi)
  have hpre_le_b := shc_co_hp_pre (nA := numA) hmidFG_le
  have hpre_w : midPre < 2 ^ w := lt_of_le_of_lt hpre_le_b (shc_ltOfAddLt (shc_ltOfAddLt hHpEnd))
  have htgt_w := lt_of_le_of_lt htgt_le_pre hpre_w
  have hmid_w := lt_of_le_of_lt hmid_le_tgt htgt_w
  have hfr08 : ∀ x, 32 ≤ x → x ∉ shc_coProClobs → x ∉ coarsenArcsClobs →
      x ∉ buildFGFromListsClobs → (x < hpInit ∨ midFG ≤ x) → w8 x = wm x :=
    fun x hx hn1 hn2 hn3 hrg =>
      (hf8 x hx hn3 (shc_rgWiden hinit_le_fg0 le_rfl hrg)).trans
        (hfr07 x hx hn1 hn2 (shc_rgWiden le_rfl hfg0_le_mid hrg))
  have h8_old : ∀ x, 300 ≤ x → x < hpInit → w8 x = wm x := fun x hx hlt =>
    hfr08 x (shc_ge32 hx) (shc_notMem300 shc_coPro_lt300 hx)
      (shc_notMem300 shc_arcs_clobs_lt300 hx) (shc_notMem300 shc_bfg_lt300 hx) (Or.inl hlt)
  have h8_r7 : ∀ {s v}, 32 ≤ s ∧ s < 300 → s ∉ buildFGFromListsClobs → w7 s = v → w8 s = v :=
    fun h hn hv => (hf8 _ h.1 hn (Or.inl (shc_lt300 h.2 hfg0_300))).trans hv
  have h8_fg_reg : w8 dvCurFg = oldFg := h8_r7 (by decide) (shc_notMem_of_all rfl)
    (h7_r0 (by decide) hFg)
  have h8_ops : w8 dvCurOpsPtr = opsPtr := h8_r7 (by decide) (shc_notMem_of_all rfl)
    (h7_r0 (by decide) hOps)
  have h8_p2 : w8 dvP2 = numV := h8_r7 (by decide) (shc_notMem_of_all rfl) h7_p2
  have h8_sm : w8 dvStageM = cInfoPtr := h8_r7 (by decide) (shc_notMem_of_all rfl) h7_sm
  have h8_sn : w8 dvStageN = numC := h8_r7 (by decide) (shc_notMem_of_all rfl) h7_sn
  have h8_tr : w8 dvTermRet = numA := h8_r7 (by decide) (shc_notMem_of_all rfl) h7_tr
  have h8_dp : w8 dvDescPtr = hpLo := h8_r7 (by decide) (shc_notMem_of_all rfl) h7_dp
  have hfg3_300 : 300 ≤ oldFg + 3 := shc_geAdd hfg300 3
  have hfg3_lt : oldFg + 3 < hpInit := shc_addLtOfLe hfg4_le_init (by decide)
  obtain ⟨w9, r9, he9, hr9, hw9_lt, hv9, hf9⟩ :=
    shc_assignLoadAddC R A u Dc hw1 h294 dvWorkF dvCurFg 3 (by decide) om r8 hw8_lt h8_fg_reg
      (shc_ge32 hfg3_300) (lt_trans hfg3_lt hinit_w) (h8_old _ hfg3_300 hfg3_lt) (shc_headS hbo)
  have hbo := shc_tailS hbo hr9
  obtain ⟨w10, r10, he10, hr10, hw10_lt, hv10, hf10⟩ :=
    shc_assignV R A u Dc hw1 h294 dvWorkB dvHeap (by decide) om r9 hw9_lt
      (hf9 dvHeap (by decide) (by decide)) (shc_headS hbo)
  have hbo := shc_tailS hbo hr10
  have h10_p2 : w10 dvP2 = numV :=
    (hf10 dvP2 (by decide) (by decide)).trans ((hf9 dvP2 (by decide) (by decide)).trans h8_p2)
  obtain ⟨w11, r11, he11, hr11, h11_ov, hf11⟩ :=
    evalMemStmt_hFillIdArr (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r10)
      hw4 (eV dvWorkB) (eV dvP2) (by decide) (by decide)
      (shc_vIn h294 (by decide)) (shc_vIn h294 (by decide)) hw10_lt midFG numV
      (fun _ => hmid300) (fun _ => htgt_w) hV_w ⟨trivial, shc_evVar hv10⟩
      (fun w' hw' => ⟨trivial, shc_evVar
        ((hw' dvP2 (by decide) (by decide) (by decide)).trans h10_p2)⟩)
      (shc_headSEq (shc_fillId_vv_cost w numV) hbo)
  have hbo := shc_tailSEq (shc_fillId_vv_cost w numV) hbo hr11
  have hw11_lt := (evalMemStmt_props w R A u Dc hw1 r10 _ w10 om w11 om r11 he11 hw10_lt).2
  have h11_wb : w11 dvWorkB = midFG :=
    (hf11 dvWorkB (by decide) (by decide) (Or.inl (shc_lt300 (by decide) hmid300))).trans hv10
  have h11_p2 : w11 dvP2 = numV :=
    (hf11 dvP2 (by decide) (by decide) (Or.inl (shc_lt300 (by decide) hmid300))).trans h10_p2
  obtain ⟨w12, r12, he12, hr12, hw12_lt, hv12, hf12⟩ :=
    shc_assignAddV R A u Dc hw1 h294 dvWorkC dvWorkB dvP2 (by decide) (by decide)
      om r11 hw11_lt h11_wb h11_p2 htgt_w (shc_headS hbo)
  have hbo := shc_tailS hbo hr12
  have h12_tr : w12 dvTermRet = numA :=
    (hf12 dvTermRet (by decide) (by decide)).trans
      ((hf11 dvTermRet (by decide) (by decide) (Or.inl (shc_lt300 (by decide) hmid300))).trans
        ((hf10 dvTermRet (by decide) (by decide)).trans
          ((hf9 dvTermRet (by decide) (by decide)).trans h8_tr)))
  obtain ⟨w13, r13, he13, hr13, hw13_lt, hv13, hf13⟩ :=
    shc_assignAddMul R A u Dc hw1 h294 dvHeap dvWorkC 2 dvTermRet (by decide) (by decide)
      om r12 hw12_lt hv12 h12_tr (by decide) hA_half hpre_w (shc_headS hbo)
  have hbo := shc_tailS hbo hr13
  have hfr813 : ∀ x, 32 ≤ x → x ∉ shc_coMidClobs → (x < midFG ∨ tgtP ≤ x) → w13 x = w8 x :=
    fun x hx hn' hrg =>
      (hf13 x hx (shc_neOfNotMem (by decide) hn')).trans
        ((hf12 x hx (shc_neOfNotMem (by decide) hn')).trans
          ((hf11 x hx (shc_subMem (by decide) hn') hrg).trans
            ((hf10 x hx (shc_neOfNotMem (by decide) hn')).trans
              (hf9 x hx (shc_neOfNotMem (by decide) hn')))))
  have h13_mid : ∀ x, 300 ≤ x → x < midFG → w13 x = w8 x := fun x hx hlt =>
    hfr813 x (shc_ge32 hx) (shc_notMem300 shc_coMid_lt300 hx) (Or.inl hlt)
  have h13_old : ∀ x, 300 ≤ x → x < hpInit → w13 x = wm x := fun x hx hlt =>
    (h13_mid x hx (lt_of_lt_of_le hlt hinit_le_mid)).trans (h8_old x hx hlt)
  have h13_r8 : ∀ {s v}, 32 ≤ s ∧ s < 300 ∧ s ∉ shc_coMidClobs → w8 s = v → w13 s = v :=
    fun h hv => (hfr813 _ h.1 h.2.2 (Or.inl (shc_lt300 h.2.1 hmid300))).trans hv
  have h13_sm : w13 dvStageM = cInfoPtr := h13_r8 (by decide) h8_sm
  have h13_sn : w13 dvStageN = numC := h13_r8 (by decide) h8_sn
  have h13_we : w13 dvWorkE = naoP := h13_r8 (by decide) h8_naoP
  have h13_wf : w13 dvWorkF = oldATbl :=
    (hf13 dvWorkF (by decide) (by decide)).trans ((hf12 dvWorkF (by decide) (by decide)).trans
      ((hf11 dvWorkF (by decide) (by decide) (Or.inl (shc_lt300 (by decide) hmid300))).trans
        ((hf10 dvWorkF (by decide) (by decide)).trans hv9)))
  have h13_wc : w13 dvWorkC = tgtP := (hf13 dvWorkC (by decide) (by decide)).trans hv12
  let coOut : Fin numC → ℕ := fun c => w8 (naoP + 2 * c.val)
  let coIn : Fin numC → ℕ := fun c => w8 (naoP + 2 * c.val + 1)
  let fineLen : Fin numC → ℕ := fun c => (fine (cC c)).length
  let fineEIdx : ∀ c : Fin numC, Fin (fineLen c) → Fin numA := fun c k =>
    cA.symm ((fine (cC c))[k.val]'k.isLt).1
  let fineW : ∀ c : Fin numC, Fin (fineLen c) → ℕ := fun c k =>
    sh.b ((fine (cC c))[k.val]'k.isLt).1
  have hfine_sum_len : ∑ c : Fin numC, fineLen c = numA := by
    let e1 : (Σ c : Fin numC, Fin (fineLen c)) ≃ Σ c : C, {e : sh.Arc // g e = c} :=
      Equiv.sigmaCongr cC fun c => listMemEquiv (fine (cC c)) (fine_nd (cC c)) (fine_mem (cC c))
    let e2 : (Σ c : C, {e : sh.Arc // g e = c}) ≃ sh.Arc :=
      { toFun := fun ⟨_, e⟩ => e.1
        invFun := fun a => ⟨g a, ⟨a, rfl⟩⟩
        left_inv := fun ⟨_, ⟨_, ha⟩⟩ => by subst ha; rfl
        right_inv := fun _ => rfl }
    have hcard : Fintype.card (Σ c : Fin numC, Fin (fineLen c)) = Fintype.card sh.Arc :=
      Fintype.card_congr (e1.trans e2)
    simp only [Fintype.card_sigma, Fintype.card_fin, Fintype.card_congr cA.symm] at hcard
    exact hcard
  have hco_naos : ∀ c : Fin numC,
      coOut c = S'.outOff (csrc (cC c)) ((S'.outSlots (csrc (cC c))).symm ⟨cC c, rfl⟩) ∧
      coIn c = S'.inOff (cdst (cC c)) ((S'.inSlots (cdst (cC c))).symm ⟨cC c, rfl⟩) := fun c => by
    obtain ⟨⟨k0, j0, h0, heq0⟩, ⟨k1, j1, h1, heq1⟩⟩ := h8_naos c
    exact ⟨heq0.trans (shc_outOff_eq S'
        ((S'.outSlots (cV k0) j0).2.symm.trans (congrArg csrc h0)) j0 h0 rfl),
      heq1.trans (shc_inOff_eq S'
        ((S'.inSlots (cV k1) j1).2.symm.trans (congrArg cdst h1)) j1 h1 rfl)⟩
  have hco_out_lt : ∀ c : Fin numC, coOut c + bC (cC c) < 2 ^ w := fun c => by
    rw [(hco_naos c).1]
    let j0 := (S'.outSlots (csrc (cC c))).symm ⟨cC c, rfl⟩
    have ho := S'.outOff_add_le (csrc (cC c)) j0
    have hbw : (sh.coarsenShape csrc cdst bC).b (S'.outSlots (csrc (cC c)) j0).1 = bC (cC c) :=
      congrArg bC (congrArg Subtype.val ((S'.outSlots (csrc (cC c))).apply_symm_apply _))
    rw [hbw] at ho
    have hnb := hNB_w (cV.symm (csrc (cC c)))
    rw [cV.apply_symm_apply] at hnb
    exact lt_of_le_of_lt (le_trans ho (Nat.le_add_right _ _)) hnb
  have hco_in_lt : ∀ c : Fin numC, coIn c + bC (cC c) < 2 ^ w := fun c => by
    rw [(hco_naos c).2]
    let j1 := (S'.inSlots (cdst (cC c))).symm ⟨cC c, rfl⟩
    have hi' := S'.inOff_add_le (cdst (cC c)) j1
    have hbw : (sh.coarsenShape csrc cdst bC).b (S'.inSlots (cdst (cC c)) j1).1 = bC (cC c) :=
      congrArg bC (congrArg Subtype.val ((S'.inSlots (cdst (cC c))).apply_symm_apply _))
    rw [hbw] at hi'
    have hnb := hNB_w (cV.symm (cdst (cC c)))
    rw [cV.apply_symm_apply] at hnb
    exact lt_of_le_of_lt hi' hnb
  have hpf_le : ∀ c (q : ℕ), finPrefixTake (fineW c) q ≤ bC (cC c) := fun c q =>
    (shc_finPrefixTake_le (fineW c) q).trans_eq (hsum (cC c)).symm
  have hfine_disj : ∀ c1 k1 c2 k2, (fineEIdx c1 k1).val = (fineEIdx c2 k2).val →
      c1 = c2 ∧ HEq k1 k2 := fun c1 k1 c2 k2 heq => by
    have hf1' : cA (fineEIdx c1 k1) = cA (fineEIdx c2 k2) := congrArg cA (Fin.ext heq)
    simp only [fineEIdx, cA.apply_symm_apply] at hf1'
    have hcc : c1 = c2 := cC.injective
      (((fine (cC c1))[k1.val]'k1.isLt).2.symm.trans
        ((congrArg g hf1').trans ((fine (cC c2))[k2.val]'k2.isLt).2))
    subst hcc
    have hk_eq : k1 = k2 := Fin.ext ((fine_nd (cC c1)).getElem_inj_iff.mp (Subtype.ext hf1'))
    exact ⟨rfl, hk_eq ▸ HEq.rfl⟩
  have hinit_le_tgt : hpInit ≤ tgtP := le_trans hinit_le_mid hmid_le_tgt
  obtain ⟨w14, r14, he14, hr14, h14_tgt, hf14⟩ :=
    evalMemStmt_hBuildCoarsenTgt (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r13)
      hw hw13_lt cInfoPtr naoP oldATbl tgtP numC numA coOut coIn fineListPtrs fineLen fineEIdx fineW
      (fun c =>
        ⟨h13_mid _ (shc_geAdd hnao300 _) (shc_strideLt0 c.isLt (by decide) h8_hp_lo),
         h13_mid _ (shc_geAdd2 hnao300 _ _) (shc_strideLt c.isLt (by decide) h8_hp_lo)⟩)
      (fun c => let hc := h32_ci (Nat.zero_lt_of_lt c.isLt)
        ⟨(h13_old _ (shc_geAdd2 hc _ _) (shc_strideLt c.isLt (by decide) hciEnd)).trans
          (hCInfo c).2.2.2.1,
         (h13_old _ (shc_geAdd2 hc _ _) (shc_strideLt c.isLt (by decide) hciEnd)).trans
          (hCInfo c).2.2.2.2⟩)
      (fun c k => let hf := hFineList c (Nat.zero_lt_of_lt k.isLt)
        (h13_old _ (shc_geAdd hf.1 _) (shc_addLtOfLe hf.2.1 k.isLt)).trans (hf.2.2 k))
      (fun c k =>
        ((h13_old _ (shc_geAdd2 hat300 _ _)
          (shc_strideLt (fineEIdx c k).isLt (by decide) hat_le_init)).trans
          (hfg_a (fineEIdx c k)).2.2).trans (congrArg sh.b (cA.apply_symm_apply _)))
      hfine_disj hfine_sum_len
      (fun c k => lt_of_le_of_lt (Nat.add_le_add_left (hpf_le c k.val) _) (hco_out_lt c))
      (fun c k => lt_of_le_of_lt (Nat.add_le_add_left (hpf_le c k.val) _) (hco_in_lt c))
      (fun c => lt_of_le_of_lt ((hsum (cC c)).symm.le.trans (Nat.le_add_left _ _)) (hco_out_lt c))
      h32_ci (fun _ => lt_of_le_of_lt hciEnd hinit_w) (fun _ => hnao300)
      (fun _ => lt_of_le_of_lt h8_hp_lo hmid_w) (fun c hc => (hFineList c hc).1)
      (fun c hc => lt_of_le_of_lt (hFineList c hc).2.1 hinit_w) (fun _ => hat300)
      (fun _ => lt_of_le_of_lt hat_le_init hinit_w) (fun _ => htgt300) (fun _ => hpre_w)
      (fun _ => Or.inl (le_trans hciEnd hinit_le_tgt))
      (fun _ => Or.inl (le_trans h8_hp_lo hmid_le_tgt))
      (fun c hc => Or.inl (le_trans (hFineList c hc).2.1 hinit_le_tgt))
      (fun _ => Or.inl (le_trans hat_le_init hinit_le_tgt))
      hC_half hA_half h13_sm h13_sn h13_we h13_wf h13_wc (shc_headS hbo)
  have hbo := shc_tailS hbo hr14
  have hw14_lt := (evalMemStmt_props w R A u Dc hw1 r13 _ w13 om w14 om r14 he14 hw13_lt).2
  have h14_wd : w14 dvWorkD = nBitsP :=
    (hf14 dvWorkD (by decide) (by decide) (Or.inl (shc_lt300 (by decide) htgt300))).trans
      ((hfr813 dvWorkD (by decide) (by decide) (Or.inl (shc_lt300 (by decide) hmid300))).trans
        h8_nbP)
  obtain ⟨w15, r15, he15, hr15, hw15_lt, hv15, hf15⟩ :=
    shc_assignV R A u Dc hw1 h294 dvWorkA dvWorkD (by decide) om r14 hw14_lt h14_wd (shc_headS hbo)
  have hbo := shc_tailS hbo hr15
  have h15_dp : w15 dvDescPtr = hpLo :=
    (hf15 dvDescPtr (by decide) (by decide)).trans
      ((hf14 dvDescPtr (by decide) (by decide) (Or.inl (shc_lt300 (by decide) htgt300))).trans
        ((hfr813 dvDescPtr (by decide) (by decide) (Or.inl (shc_lt300 (by decide) hmid300))).trans
          h8_dp))
  obtain ⟨w16, r16, he16, hr16, hw16_lt, hv16, hf16⟩ :=
    shc_assignV R A u Dc hw1 h294 dvWorkD dvDescPtr (by decide) om r15 hw15_lt h15_dp
      (shc_headS hbo)
  have hbo := shc_tailS hbo hr16
  have hfr816 : ∀ x, 32 ≤ x → x ∉ shc_co816Clobs → (x < midFG ∨ midPre ≤ x) → w16 x = w8 x :=
    fun x hx hn' hrg =>
      (hf16 x hx (shc_neOfNotMem (by decide) hn')).trans
        ((hf15 x hx (shc_neOfNotMem (by decide) hn')).trans
          ((hf14 x hx (shc_subMem (by decide) hn') (shc_rgWiden hmid_le_tgt le_rfl hrg)).trans
            (hfr813 x hx (shc_subMem (by decide) hn') (shc_rgWiden le_rfl htgt_le_pre hrg))))
  have h16_mid : ∀ x, 300 ≤ x → x < midFG → w16 x = w8 x := fun x hx hlt =>
    hfr816 x (shc_ge32 hx) (shc_notMem300 shc_co816_lt300 hx) (Or.inl hlt)
  have h16_old : ∀ x, 300 ≤ x → x < hpInit → w16 x = wm x := fun x hx hlt =>
    (h16_mid x hx (lt_of_lt_of_le hlt hinit_le_mid)).trans (h8_old x hx hlt)
  have h16_r8 : ∀ {s v}, 32 ≤ s ∧ s < 300 ∧ s ∉ shc_co816Clobs → w8 s = v → w16 s = v :=
    fun h hv => (hfr816 _ h.1 h.2.2 (Or.inl (shc_lt300 h.2.1 hmid300))).trans hv
  have h16_fg : w16 dvCurFg = oldFg := h16_r8 (by decide) h8_fg_reg
  have h16_ops : w16 dvCurOpsPtr = opsPtr := h16_r8 (by decide) h8_ops
  have h16_p2 : w16 dvP2 = numV := h16_r8 (by decide) h8_p2
  have h16_wa : w16 dvWorkA = nBitsP := (hf16 dvWorkA (by decide) (by decide)).trans hv15
  have h16_wb : w16 dvWorkB = midFG :=
    (hf16 dvWorkB (by decide) (by decide)).trans ((hf15 dvWorkB (by decide) (by decide)).trans
      ((hf14 dvWorkB (by decide) (by decide) (Or.inl (shc_lt300 (by decide) htgt300))).trans
        ((hf13 dvWorkB (by decide) (by decide)).trans
          ((hf12 dvWorkB (by decide) (by decide)).trans h11_wb))))
  have h16_wc : w16 dvWorkC = tgtP :=
    (hf16 dvWorkC (by decide) (by decide)).trans ((hf15 dvWorkC (by decide) (by decide)).trans
      ((hf14 dvWorkC (by decide) (by decide) (Or.inl (shc_lt300 (by decide) htgt300))).trans
        h13_wc))
  have h16_hp : w16 dvHeap = midPre :=
    (hf16 dvHeap (by decide) (by decide)).trans ((hf15 dvHeap (by decide) (by decide)).trans
      ((hf14 dvHeap (by decide) (by decide) (Or.inl (shc_lt300 (by decide) htgt300))).trans hv13))
  have h16_ov : ∀ k : Fin numV, w16 (midFG + k.val) = k.val := fun k =>
    let hx := shc_geAdd hmid300 k.val
    (shc_frHeap hf16 (by decide) hx).trans ((shc_frHeap hf15 (by decide) hx).trans
      ((hf14 _ (shc_ge32 hx) (shc_notMem300 shc_tgt_clobs_lt300 hx)
        (Or.inl (shc_addLtOfLe le_rfl k.isLt))).trans
        ((shc_frHeap hf13 (by decide) hx).trans
          ((shc_frHeap hf12 (by decide) hx).trans (h11_ov k)))))
  let tgtOut : Fin numA → ℕ := fun e => w14 (tgtP + 2 * e.val)
  let tgtIn : Fin numA → ℕ := fun e => w14 (tgtP + 2 * e.val + 1)
  have h16_tg : ∀ e : Fin numA, w16 (tgtP + 2 * e.val) = tgtOut e ∧
      w16 (tgtP + 2 * e.val + 1) = tgtIn e := fun e =>
    let h0 := shc_geAdd htgt300 (2 * e.val)
    let h1 := shc_geAdd h0 1
    ⟨(shc_frHeap hf16 (by decide) h0).trans (shc_frHeap hf15 (by decide) h0),
     (shc_frHeap hf16 (by decide) h1).trans (shc_frHeap hf15 (by decide) h1)⟩
  have hmid1_le_pre : mid1 ≤ midPre := le_trans hMidInit hinit_le_pre
  have h16_fg_old : FGMem w16 oldFg S cV cA hpLo midPre :=
    fgMem_mono le_rfl hmid1_le_pre (fgMem_frame hFG fun x hlo hhi =>
      h16_old x (le_trans h32_lo hlo) (lt_of_lt_of_le hhi hMidInit))
  have h16_ops_old : OpsArrMem w16 opsPtr numV cV Cf hpLo midPre :=
    opsArrMem_mono cV le_rfl hmid1_le_pre (opsArrMem_frame cV hOpsArr
      (fun x hlo hhi => h16_old x (le_trans h32_ops hlo)
        (lt_of_lt_of_le hhi (le_trans hOpsEnd hMidInit)))
      (fun x hlo hhi => h16_old x (le_trans h32_lo hlo) (lt_of_lt_of_le hhi hMidInit)))
  let fOff : ∀ (c' : C), {a : sh.Arc // g a = c'} → ℕ := fun c' a =>
    finPrefixOff (fun k' : Fin (fine c').length => sh.b ((fine c')[k'.val]'k'.isLt).1)
      ((listMemEquiv (fine c') (fine_nd c') (fine_mem c')).symm a)
  have h_arc_off : ∀ e : Fin numA,
      let c := cC.symm (g (cA e))
      tgtOut e = S'.outOff (csrc (cC c)) ((S'.outSlots (csrc (cC c))).symm ⟨cC c, rfl⟩) +
        fOff (cC c) ⟨cA e, (cC.apply_symm_apply _).symm⟩ ∧
      tgtIn e = S'.inOff (cdst (cC c)) ((S'.inSlots (cdst (cC c))).symm ⟨cC c, rfl⟩) +
        fOff (cC c) ⟨cA e, (cC.apply_symm_apply _).symm⟩ := fun e => by
    let c := cC.symm (g (cA e))
    let memE : {a : sh.Arc // g a = cC c} := ⟨cA e, (cC.apply_symm_apply _).symm⟩
    let k := (listMemEquiv (fine (cC c)) (fine_nd (cC c)) (fine_mem (cC c))).symm memE
    have hfe : fineEIdx c k = e := cA.injective
      ((cA.apply_symm_apply _).trans (congrArg Subtype.val
        ((listMemEquiv (fine (cC c)) (fine_nd (cC c)) (fine_mem (cC c))).apply_symm_apply memE)))
    have h14 := h14_tgt c k
    rw [hfe] at h14
    have htake : finPrefixTake (fineW c) k.val = fOff (cC c) memE :=
      (finPrefixOff_eq_finPrefixTake (fineW c) k).symm
    exact ⟨h14.1.trans (congrArg₂ (· + ·) (hco_naos c).1 htake),
      h14.2.trans (congrArg₂ (· + ·) (hco_naos c).2 htake)⟩
  have hcp_co : ∀ w', St.copies w' ⟨0, by change 0 < 1; decide⟩ =
      ((List.finRange (S.outDeg w')).map fun i =>
        (S.outOff w' i, tgtOut (cA.symm (S.outSlots w' i).1), sh.b (S.outSlots w' i).1)) ++
      ((List.finRange (S.inDeg w')).map fun i =>
        (S.inOff w' i, tgtIn (cA.symm (S.inSlots w' i).1), sh.b (S.inSlots w' i).1)) := by
    intro w'
    dsimp only [St, flatStep_coarsen, flatStep_unitZeroK, flatStep_oneChild]
    congr 1
    · refine List.map_congr_left fun i _ => Prod.ext rfl (Prod.ext ?_ rfl)
      let eIdx := cA.symm (S.outSlots w' i).1
      have hap : cA eIdx = (S.outSlots w' i).1 := cA.apply_symm_apply _
      have hc_eq : g (S.outSlots w' i).1 = cC (cC.symm (g (cA eIdx))) := by
        rw [cC.apply_symm_apply, hap]
      have hv_eq : w' = csrc (cC (cC.symm (g (cA eIdx)))) :=
        ((hsrc _).symm.trans (S.outSlots w' i).2).symm.trans (congrArg csrc hc_eq)
      dsimp only
      rw [(h_arc_off eIdx).1]
      exact congrArg₂ (· + ·) (shc_outOff_symm_congr S' hv_eq hc_eq _ rfl)
        (shc_dep_congr fOff hc_eq hap.symm rfl _)
    · refine List.map_congr_left fun i _ => Prod.ext rfl (Prod.ext ?_ rfl)
      let eIdx := cA.symm (S.inSlots w' i).1
      have hap : cA eIdx = (S.inSlots w' i).1 := cA.apply_symm_apply _
      have hc_eq : g (S.inSlots w' i).1 = cC (cC.symm (g (cA eIdx))) := by
        rw [cC.apply_symm_apply, hap]
      have hv_eq : w' = cdst (cC (cC.symm (g (cA eIdx)))) :=
        ((hdst _).symm.trans (S.inSlots w' i).2).symm.trans (congrArg cdst hc_eq)
      dsimp only
      rw [(h_arc_off eIdx).2]
      exact congrArg₂ (· + ·) (shc_inOff_symm_congr S' hv_eq hc_eq _ rfl)
        (shc_dep_congr fOff hc_eq hap.symm rfl _)
  obtain ⟨w17, r17, he17, hr17, h17_ops_lo, h17_ops_hi, h17_hp_lo, h17_hp_hi, h17_opsArr,
      hf17⟩ :=
    evalMemStmt_hRunUnitArcStepAndExec (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r16)
      hw heqLib hLibOK Cf St cV cA cV id (fun _ => rfl) tgtOut tgtIn
      (fun _ => rfl) (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) hcp_co hw16_lt
      oldFg opsPtr nBitsP midFG tgtP hpLo midPre midPre maxOldDeg maxArgs hArgsC hArgs_half
      h32_lo (le_trans hLoMid hmid1_le_pre) le_rfl h32_ops (le_trans hOpsEnd hmid1_le_pre)
      hnb300 (le_trans hnao_le_mid hmid_le_pre) hmid300 htgt_le_pre htgt300 le_rfl
      h16_fg_old h16_ops_old
      (fun k => (h16_mid _ (shc_geAdd hnb300 _) (shc_addLtOfLe hnao_le_mid k.isLt)).trans (h8_nb k))
      (fun k => (h16_ov k).trans (congrArg Fin.val (cV.symm_apply_apply k)).symm)
      h16_tg hMaxOldDeg hMaxOld_half hNumV_half hA_half hNumV_half hWires
      (shc_co_hp_run hpre_le_b hHpEnd)
      h16_fg h16_ops h16_p2 h16_wa h16_wb h16_wc hv16 h16_hp (shc_headS hbo)
  have hbo := shc_tailS hbo hr17
  have hw17_lt := (evalMemStmt_props w R A u Dc hw1 r16 _ w16 om w17 om r17 he17 hw16_lt).2
  have h17_tfg : w17 dvTmpFg = hpFG0 :=
    (hf17 dvTmpFg (by decide) shc_tmpFg_not_rua (Or.inl (shc_lt300 (by decide) hpre300))).trans
      (h16_r8 (by decide) h8_fg)
  obtain ⟨w18, r18, he18, hr18, _, hv18, hf18⟩ :=
    shc_assignV R A u Dc hw1 h294 dvCurFg dvTmpFg (by decide) om r17 hw17_lt h17_tfg
      (shc_headL hbo)
  have hev_all : evalMemStmt w R A u Dc hBuildCoarsen wm om rem = some (w18, om, r18) :=
    hMemStmt_seq_eq hw1 hwm he1 (hMemStmt_seq_eq hw1 hw1_lt he2
      (hMemStmt_seq_eq hw1 hw2_lt he3 (hMemStmt_seq_eq hw1 hw3_lt he4
        (hMemStmt_seq_eq hw1 hw4_lt he5 (hMemStmt_seq_eq hw1 hw5_lt he6
          (hMemStmt_seq_eq hw1 hw6_lt he7 (hMemStmt_seq_eq hw1 hw7_lt he8
            (hMemStmt_seq_eq hw1 hw8_lt he9 (hMemStmt_seq_eq hw1 hw9_lt he10
              (hMemStmt_seq_eq hw1 hw10_lt he11 (hMemStmt_seq_eq hw1 hw11_lt he12
                (hMemStmt_seq_eq hw1 hw12_lt he13 (hMemStmt_seq_eq hw1 hw13_lt he14
                  (hMemStmt_seq_eq hw1 hw14_lt he15 (hMemStmt_seq_eq hw1 hw15_lt he16
                    (hMemStmt_seq_eq hw1 hw16_lt he17 he18))))))))))))))))
  have h18_hp : w18 dvHeap = w17 dvHeap := hf18 dvHeap (by decide) (by decide)
  have h18_ops : w18 dvCurOpsPtr = w17 dvCurOpsPtr := hf18 dvCurOpsPtr (by decide) (by decide)
  have hpre_le_ops17 : midPre ≤ w17 dvCurOpsPtr := le_trans (Nat.le_add_right _ _) h17_ops_lo
  have hpre_le_hp17 : midPre ≤ w17 dvHeap :=
    le_trans hpre_le_ops17 (le_trans (Nat.le_add_right _ _) h17_hp_lo)
  have hmid_le_hp17 : midFG ≤ w17 dvHeap := le_trans hmid_le_pre hpre_le_hp17
  have hops17_300 : 300 ≤ w17 dvCurOpsPtr := le_trans hpre300 hpre_le_ops17
  have h18_fgm : FGMem w18 hpFG0 S' cV cC hpLo (w18 dvHeap) :=
    fgMem_mono le_rfl (h18_hp ▸ hmid_le_hp17) (fgMem_frame h8_FGM fun x hlo hhi =>
      let hx := le_trans h32_lo hlo
      (shc_frHeap hf18 (by decide) hx).trans
        ((hf17 x (shc_ge32 hx) (shc_notMem300 shc_rua_lt300 hx)
          (Or.inl (lt_of_lt_of_le hhi hmid_le_pre))).trans (h16_mid x hx hhi)))
  have h18_opsArr : OpsArrMem (sh := sh.coarsenShape csrc cdst bC) w18 (w18 dvCurOpsPtr) numV cV
      Cnext (w18 dvCurOpsPtr + 4 * numV) (w18 dvHeap) := by
    rw [h18_ops, h18_hp]
    exact opsArrMem_frame (sh := sh.coarsenShape csrc cdst bC) cV h17_opsArr
      (fun x hlo _ => shc_frHeap hf18 (by decide) (le_trans hops17_300 hlo))
      (fun x hlo _ => shc_frHeap hf18 (by decide) (le_trans (shc_geAdd hops17_300 _) hlo))
  refine ⟨w18, r18, hev_all, shc_tailL hbo hr18, hv18 ▸ h18_fgm,
    h18_ops ▸ hops17_300, by rw [h18_ops, h18_hp]; exact h17_hp_lo, h18_opsArr,
    h18_hp ▸ le_trans hinit_le_pre hpre_le_hp17,
    h18_hp ▸ shc_co_hp_hi hpre_le_b h17_ops_hi h17_hp_hi, ?_⟩
  intro x hx hnot hrg
  have hrg17 : x < hpInit ∨ w17 dvHeap ≤ x := h18_hp ▸ hrg
  exact (hf18 x hx (shc_neOfNotMem shc_curFg_mem hnot)).trans
    ((hf17 x hx (shc_subMem shc_rua_sub hnot) (shc_rgWiden hinit_le_pre le_rfl hrg17)).trans
      ((hfr816 x hx (shc_subMem shc_co816_sub hnot)
        (shc_rgWiden hinit_le_mid hpre_le_hp17 hrg17)).trans
        (hfr08 x hx (shc_subMem shc_coPro_sub hnot) (shc_subMem shc_ca_sub hnot)
          (shc_subMem shc_bfg_sub hnot) (shc_rgWiden le_rfl hmid_le_hp17 hrg17))))

private def sht_varsInB : HExpr → Bool
  | .const _ => true
  | .var s => decide (32 ≤ s ∧ s < 294)
  | .bin _ e1 e2 => sht_varsInB e1 && sht_varsInB e2
  | .load e => sht_varsInB e
  | .descr e => sht_varsInB e

private lemma sht_vi {w : ℕ} (h294 : 294 ≤ 2 ^ w) :
    ∀ {e : HExpr}, sht_varsInB e = true → e.VarsIn 32 (2 ^ w)
  | .const _, _ => trivial
  | .var _, h => by
    simp only [sht_varsInB, decide_eq_true_eq] at h
    exact ⟨h.1, Nat.lt_of_lt_of_le h.2 h294⟩
  | .bin _ _ _, h => by
    simp only [sht_varsInB, Bool.and_eq_true] at h
    exact ⟨sht_vi h294 h.1, sht_vi h294 h.2⟩
  | .load e, h => sht_vi (e := e) h294 h
  | .descr e, h => sht_vi (e := e) h294 h

private lemma sht_assign_slt {w dst : ℕ} {e : HExpr} (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w)
    (hd : dst < 294) (hsp : e.depth ≤ 32) (hv : sht_varsInB e = true) :
    (hAssign dst e).AllSlotsLt (2 ^ w) :=
  hAssign_allSlotsLt w dst e (Nat.lt_of_lt_of_le hd h294) h32 hsp (sht_vi h294 hv)

private lemma sht_store_slt {w : ℕ} {a v : HExpr} (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w)
    (h1 : a.depth ≤ 32) (h2 : 1 + v.depth ≤ 32)
    (hva : sht_varsInB a = true) (hvv : sht_varsInB v = true) :
    (hStore a v).AllSlotsLt (2 ^ w) :=
  hStore_allSlotsLt w a v h32 h1 h2 (sht_vi h294 hva) (sht_vi h294 hvv)

private def sht_slotB (s : ℕ) : Bool := decide (32 ≤ s ∧ s < 294)
private def sht_frB (s dst : ℕ) : Bool := decide (32 ≤ s ∧ s ≠ dst)
private def sht_ltB (a b : ℕ) : Bool := decide (a < b)
private def sht_neB (a b : ℕ) : Bool := decide (a ≠ b)
private def sht_notInB (s : ℕ) (l : List ℕ) : Bool := l.all fun z => decide (s ≠ z)
private def sht_inB (s : ℕ) (l : List ℕ) : Bool := l.any fun z => decide (s = z)
private def sht_allLt300B (l : List ℕ) : Bool := l.all fun z => decide (z < 300)
private def sht_subB (l1 l2 : List ℕ) : Bool :=
  l1.all fun z => l2.any fun y => decide (z = y)

private lemma sht_slot_ge32 {s : ℕ} (h : sht_slotB s = true) : 32 ≤ s := (of_decide_eq_true h).1
private lemma sht_slot_lt300 {s : ℕ} (h : sht_slotB s = true) : s < 300 :=
  Nat.lt_trans (of_decide_eq_true h).2 (by decide)
private lemma sht_slot_ltW {w s : ℕ} (h294 : 294 ≤ 2 ^ w) (h : sht_slotB s = true) :
    32 ≤ s ∧ s < 2 ^ w :=
  ⟨(of_decide_eq_true h).1, Nat.lt_of_lt_of_le (of_decide_eq_true h).2 h294⟩
private lemma sht_lt_ok {a b : ℕ} (h : sht_ltB a b = true) : a < b := of_decide_eq_true h
private lemma sht_ne_ok {a b : ℕ} (h : sht_neB a b = true) : a ≠ b := of_decide_eq_true h

private lemma sht_notIn_ok {s : ℕ} {l : List ℕ} (h : sht_notInB s l = true) : s ∉ l :=
  fun hm => of_decide_eq_true (List.all_eq_true.mp h s hm) rfl

private lemma sht_ne_of_notMem {x s : ℕ} {l : List ℕ} (hx : x ∉ l) (hs : sht_inB s l = true) :
    x ≠ s := fun heq => by
  obtain ⟨y, hy, hsy⟩ := List.any_eq_true.mp hs
  exact hx (heq ▸ of_decide_eq_true hsy ▸ hy)

private lemma sht_notMem_300 {l : List ℕ} {x : ℕ} (hl : sht_allLt300B l = true) (hx : 300 ≤ x) :
    x ∉ l := fun hm =>
  Nat.not_lt_of_ge hx (of_decide_eq_true (List.all_eq_true.mp hl x hm))

private lemma sht_notMem_sub {l1 l2 : List ℕ} {x : ℕ} (hx : x ∉ l2) (hs : sht_subB l1 l2 = true) :
    x ∉ l1 := fun hm => by
  obtain ⟨y, hy, heq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hs x hm)
  exact hx (of_decide_eq_true heq ▸ hy)

private lemma sht_fr {wm wm' : ℕ → ℕ} {dst s v : ℕ}
    (hf : ∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) (hv : wm s = v)
    (h : sht_frB s dst = true) : wm' s = v :=
  let ⟨h1, h2⟩ := of_decide_eq_true h
  (hf s h1 h2).trans hv

private lemma sht_fr_heap {wm wm' : ℕ → ℕ} {dst x : ℕ}
    (hf : ∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) (hd : sht_ltB dst 300 = true)
    (hx : 300 ≤ x) : wm' x = wm x :=
  hf x (Nat.le_trans (by decide) hx)
    (Nat.ne_of_gt (Nat.lt_of_lt_of_le (of_decide_eq_true hd) hx))

private lemma sht_upd_heap {f : ℕ → ℕ} {s y v : ℕ} (hs : sht_ltB s 300 = true) (hy : 300 ≤ y) :
    Function.update f s v y = f y :=
  Function.update_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (of_decide_eq_true hs) hy)) v f

private lemma sht_upd2_reg {wm w0 : ℕ → ℕ} {i b lo hi s v : ℕ}
    (hw0 : ∀ a, 32 ≤ a → w0 a = Function.update (Function.update wm i lo) b hi a)
    (hs : sht_slotB s = true) (hnb : sht_neB s b = true) (hni : sht_neB s i = true)
    (hv : wm s = v) : w0 s = v := by
  rw [hw0 s (sht_slot_ge32 hs), Function.update_of_ne (sht_ne_ok hnb),
    Function.update_of_ne (sht_ne_ok hni), hv]

private lemma sht_w_bounds {w : ℕ} (hw : 9 ≤ w) :
    1 ≤ w ∧ 2 ≤ w ∧ 294 ≤ 2 ^ w ∧ 2 ^ (w - 1) < 2 ^ w := by
  have h512 : 512 ≤ 2 ^ w :=
    Nat.le_trans (by decide : 512 ≤ 2 ^ 9) (Nat.pow_le_pow_right (by decide) hw)
  exact ⟨by omega, by omega, by omega, Nat.pow_lt_pow_right (by decide) (by omega)⟩

private lemma sht_c_lt {w c : ℕ} (h294 : 294 ≤ 2 ^ w) (hc : sht_ltB c 294 = true) :
    c < 2 ^ w := Nat.lt_of_lt_of_le (sht_lt_ok hc) h294
private lemma sht_ge32 {a : ℕ} (h : 300 ≤ a) : 32 ≤ a := Nat.le_trans (by decide) h
private lemma sht_ge_add {k a : ℕ} (h : k ≤ a) (b : ℕ) : k ≤ a + b :=
  Nat.le_trans h (Nat.le_add_right a b)
private lemma sht_ge_add2 {k a : ℕ} (h : k ≤ a) (b c : ℕ) : k ≤ a + b + c :=
  sht_ge_add (sht_ge_add h b) c
private lemma sht_lt300 {s p : ℕ} (hs : sht_slotB s = true) (hp : 300 ≤ p) : s < p :=
  Nat.lt_of_lt_of_le (sht_slot_lt300 hs) hp
private lemma sht_ne300 {s p : ℕ} (hs : sht_slotB s = true) (hp : 300 ≤ p) : s ≠ p :=
  Nat.ne_of_lt (sht_lt300 hs hp)
private lemma sht_sub_lt {d n : ℕ} (hpos : 0 < n) (hle : n ≤ d) : d - n < d := by omega
private lemma sht_sub_succ {d n : ℕ} (hpos : 0 < n) (hle : n ≤ d) : d - (n - 1) = d - n + 1 := by
  omega
private lemma sht_sub_le {d n : ℕ} (hle : n ≤ d) : n - 1 ≤ d := by omega
private lemma sht_eq_of_lt_succ {a m : ℕ} (h : a < m + 1) (hn : ¬ a < m) : a = m := by omega
private lemma sht_mul_add_lt {a b m n : ℕ} (ha : a < m) (hb : b < n) : a * n + b < m * n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb (a * n))
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right n ha)

private lemma sht_stride_lt {p s i n d hi : ℕ} (hi_lt : i < n) (hd : d < s)
    (hend : p + s * n ≤ hi) : p + s * i + d < hi := by
  have hm : s * (i + 1) ≤ s * n := Nat.mul_le_mul_left s hi_lt
  rw [Nat.mul_add, Nat.mul_one] at hm; omega

private lemma sht_stride_lt' {p s i n d hi : ℕ} (hi_lt : i < n) (hd : d < s)
    (hend : p + s * n < hi) : p + s * i + d < hi :=
  sht_stride_lt hi_lt hd (Nat.le_of_lt hend)

private lemma sht_stride_disj {p s i n d q k k' : ℕ} (hi_lt : i < n) (hd : d < s)
    (hdisj : p + s * n ≤ q ∨ q + k ≤ p) (hk : k' ≤ k) :
    p + s * i + d < q ∨ q + k' ≤ p + s * i + d := by
  rcases hdisj with h | h
  · exact Or.inl (sht_stride_lt hi_lt hd h)
  · exact Or.inr (by omega)

private lemma sht_range1_step {x p m : ℕ} (h : x < p ∨ p + (m + 1) ≤ x) :
    x ≠ p + m ∧ (x < p ∨ p + m ≤ x) := by omega
private lemma sht_range2_step {x p m : ℕ} (h : x < p ∨ p + 2 * (m + 1) ≤ x) :
    (x < p + 2 * m ∨ p + 2 * m + 2 ≤ x) ∧ (x < p ∨ p + 2 * m ≤ x) := by omega
private lemma sht_old2_lt {p e m : ℕ} (h : e < m) :
    p + 2 * e < p + 2 * m ∧ p + 2 * e + 1 < p + 2 * m := by omega
private lemma sht_add_lt_of_add_lt {a b c m : ℕ} (h : a + b < m) (hcb : c ≤ b) :
    a + c < m := by omega
private lemma sht_rg_widen {x a b c d : ℕ} (h : x < a ∨ d ≤ x) (hab : a ≤ b) (hcd : c ≤ d) :
    x < b ∨ c ≤ x := by omega

private lemma sht_rem_use {k r c rest : ℕ} (h : k + (c + rest) ≤ r) : c ≤ r := by omega
private lemma sht_rem_adv {k r r' c rest : ℕ} (h : k + (c + rest) ≤ r) (hr : r - c ≤ r') :
    k + rest ≤ r' := by omega
private lemma sht_rem_use1 {k r c : ℕ} (h : k + c ≤ r) : c ≤ r := by omega
private lemma sht_rem_adv1 {k r r' c : ℕ} (h : k + c ≤ r) (hr : r - c ≤ r') : k ≤ r' := by omega

private lemma sht_for_rem {rem n c tot : ℕ} (ht : c + 174 = tot) (h : 200 + n * tot ≤ rem) :
    (18 + 24) + (24 + 24) + ((n - 0) * (c + 174) + 36) ≤ rem := by
  rw [Nat.sub_zero, ht]; omega

private lemma sht_for_rem_out {rem rem' n c tot : ℕ} (ht : c + 174 = tot)
    (h : rem - ((18 + 24) + (24 + 24) + ((n - 0) * (c + 174) + 36)) ≤ rem') :
    rem - (200 + n * tot) ≤ rem' := by
  rw [Nat.sub_zero, ht] at h; omega

private lemma sht_ev_var {w R A : ℕ} {Dc wm : ℕ → ℕ} {s v : ℕ} (h : wm s = v) :
    evalHExpr w R A Dc wm (eV s) = some v := by
  rw [evalHExpr_var, h]

private lemma sht_ev_add_c {w R A : ℕ} {Dc wm : ℕ → ℕ} {s c sv : ℕ}
    (hs : wm s = sv) (hsum : sv + c < 2 ^ w) :
    evalHExpr w R A Dc wm (eAdd (eV s) (eC c)) = some (sv + c) :=
  evalHExpr_add (sht_ev_var hs) (evalHExpr_const (by omega)) hsum

private lemma sht_ev_add_v {w R A : ℕ} {Dc wm : ℕ → ℕ} {s1 s2 v1 v2 : ℕ}
    (h1 : wm s1 = v1) (h2 : wm s2 = v2) (hsum : v1 + v2 < 2 ^ w) :
    evalHExpr w R A Dc wm (eAdd (eV s1) (eV s2)) = some (v1 + v2) :=
  evalHExpr_add (sht_ev_var h1) (sht_ev_var h2) hsum

private lemma sht_ev_add_mul {w R A : ℕ} {Dc wm : ℕ → ℕ} {b c i bv iv : ℕ}
    (hb : wm b = bv) (hi : wm i = iv) (hc : c < 2 ^ w)
    (hiv : iv < 2 ^ (w - 1)) (hsum : bv + c * iv < 2 ^ w) :
    evalHExpr w R A Dc wm (eAdd (eV b) (eMul (eC c) (eV i))) = some (bv + c * iv) :=
  evalHExpr_add (sht_ev_var hb)
    (evalHExpr_mul (evalHExpr_const hc) (sht_ev_var hi) (by omega) hiv) hsum

private lemma sht_ev_add_mul_c {w R A : ℕ} {Dc wm : ℕ → ℕ} {b c i d bv iv : ℕ}
    (hb : wm b = bv) (hi : wm i = iv) (hc : c < 2 ^ w)
    (hiv : iv < 2 ^ (w - 1)) (hsum : bv + c * iv + d < 2 ^ w) :
    evalHExpr w R A Dc wm (eAdd (eAdd (eV b) (eMul (eC c) (eV i))) (eC d)) =
      some (bv + c * iv + d) :=
  evalHExpr_add (sht_ev_add_mul hb hi hc hiv (by omega)) (evalHExpr_const (by omega)) hsum

private lemma sht_assign {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w)
    (dst : ℕ) (e : HExpr) (cost : ℕ) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hsp : e.depth ≤ 32) (hv : e.VarsIn 32 (2 ^ w))
    (hl : e.LoadsGe 32 w R A Dc wm) (hev : evalHExpr w R A Dc wm e = some val)
    (hcost : hExprCost w e + 24 ≤ cost) (hrem : cost ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst e) wm om rem = some (wm', om, rem') ∧
      rem - cost ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) := by
  obtain ⟨wm', rem', hev', hrem', hlt', hval', hfr'⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc) (dst := dst) (e := e)
      (om := om) (rem := rem) hw hsp hv hwm hl hev (Nat.le_trans hcost hrem)
  exact ⟨wm', rem', hev', by omega, hlt', hval', hfr'⟩

private lemma sht_assign_v {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (h294 : 294 ≤ 2 ^ w)
    (dst s : ℕ) (hs : sht_slotB s = true) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hv : wm s = val) (hrem : 48 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eV s)) wm om rem = some (wm', om, rem') ∧
      rem - 48 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  sht_assign R A u Dc hw dst (eV s) 48 om rem hwm (by simp [HExpr.depth])
    (sht_slot_ltW h294 hs) trivial (sht_ev_var hv) (by dsimp only [hExprCost]; omega) hrem

private lemma sht_assign_add_v {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (h294 : 294 ≤ 2 ^ w)
    (dst s1 s2 : ℕ) (hs1 : sht_slotB s1 = true) (hs2 : sht_slotB s2 = true)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {v1 v2 : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (h1 : wm s1 = v1) (h2 : wm s2 = v2) (hsum : v1 + v2 < 2 ^ w)
    (hrem : 114 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eAdd (eV s1) (eV s2))) wm om rem =
        some (wm', om, rem') ∧
      rem - 114 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = v1 + v2 ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  sht_assign R A u Dc hw dst (eAdd (eV s1) (eV s2)) 114 om rem hwm (by simp [HExpr.depth])
    ⟨sht_slot_ltW h294 hs1, sht_slot_ltW h294 hs2⟩ ⟨trivial, trivial⟩ (sht_ev_add_v h1 h2 hsum)
    (by dsimp only [hExprCost]; omega) hrem

private lemma sht_assign_add_mul {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w)
    (h294 : 294 ≤ 2 ^ w) (dst b c i : ℕ) (hb : sht_slotB b = true) (hi : sht_slotB i = true)
    (hc : sht_ltB c 294 = true) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {bv iv : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hbv : wm b = bv) (hiv : wm i = iv)
    (hih : iv < 2 ^ (w - 1)) (hsum : bv + c * iv < 2 ^ w) (hrem : 66 * w + 204 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eAdd (eV b) (eMul (eC c) (eV i)))) wm om rem =
        some (wm', om, rem') ∧
      rem - (66 * w + 204) ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = bv + c * iv ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  sht_assign R A u Dc hw dst (eAdd (eV b) (eMul (eC c) (eV i))) (66 * w + 204) om rem hwm
    (by simp [HExpr.depth]) ⟨sht_slot_ltW h294 hb, ⟨trivial, sht_slot_ltW h294 hi⟩⟩
    ⟨trivial, ⟨trivial, trivial⟩⟩ (sht_ev_add_mul hbv hiv (sht_c_lt h294 hc) hih hsum)
    (by dsimp only [hExprCost]; omega) hrem

private lemma sht_assign_load_v {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (h294 : 294 ≤ 2 ^ w)
    (dst s : ℕ) (hs : sht_slotB s = true) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {addr val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hv : wm s = addr) (h32 : 32 ≤ addr) (hmem : wm addr = val)
    (hrem : 78 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eLoad (eV s))) wm om rem = some (wm', om, rem') ∧
      rem - 78 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  sht_assign R A u Dc hw dst (eLoad (eV s)) 78 om rem hwm (by simp [HExpr.depth])
    (sht_slot_ltW h294 hs) ⟨trivial, addr, sht_ev_var hv, h32⟩
    ((evalHExpr_load (sht_ev_var hv)).trans (congrArg some hmem))
    (by dsimp only [hExprCost]; omega) hrem

private lemma sht_assign_load_add_c {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w)
    (h294 : 294 ≤ 2 ^ w) (dst s c : ℕ) (hs : sht_slotB s = true)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {sv val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hv : wm s = sv) (h32 : 32 ≤ sv + c)
    (hsum : sv + c < 2 ^ w) (hmem : wm (sv + c) = val) (hrem : 138 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eLoad (eAdd (eV s) (eC c)))) wm om rem =
        some (wm', om, rem') ∧
      rem - 138 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  have ha := sht_ev_add_c (R := R) (A := A) (Dc := Dc) hv hsum
  sht_assign R A u Dc hw dst (eLoad (eAdd (eV s) (eC c))) 138 om rem hwm (by simp [HExpr.depth])
    ⟨sht_slot_ltW h294 hs, trivial⟩ ⟨⟨trivial, trivial⟩, sv + c, ha, h32⟩
    ((evalHExpr_load ha).trans (congrArg some hmem))
    (by dsimp only [hExprCost]; omega) hrem

private lemma sht_assign_load_add_mul_c {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w)
    (h294 : 294 ≤ 2 ^ w) (dst b c i d : ℕ) (hb : sht_slotB b = true) (hi : sht_slotB i = true)
    (hc : sht_ltB c 294 = true) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {bv iv val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hbv : wm b = bv) (hiv : wm i = iv)
    (hih : iv < 2 ^ (w - 1)) (h32 : 32 ≤ bv + c * iv + d)
    (hsum : bv + c * iv + d < 2 ^ w) (hmem : wm (bv + c * iv + d) = val)
    (hrem : 66 * w + 294 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (hAssign dst (eLoad (eAdd (eAdd (eV b) (eMul (eC c) (eV i))) (eC d))))
        wm om rem = some (wm', om, rem') ∧
      rem - (66 * w + 294) ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  have ha := sht_ev_add_mul_c (R := R) (A := A) (Dc := Dc) hbv hiv (sht_c_lt h294 hc) hih hsum
  sht_assign R A u Dc hw dst (eLoad (eAdd (eAdd (eV b) (eMul (eC c) (eV i))) (eC d)))
    (66 * w + 294) om rem hwm (by simp [HExpr.depth])
    ⟨⟨sht_slot_ltW h294 hb, ⟨trivial, sht_slot_ltW h294 hi⟩⟩, trivial⟩
    ⟨⟨⟨trivial, ⟨trivial, trivial⟩⟩, trivial⟩, bv + c * iv + d, ha, h32⟩
    ((evalHExpr_load ha).trans (congrArg some hmem))
    (by dsimp only [hExprCost]; omega) hrem

private lemma sht_store_pair_add_mul {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw2 : 2 ≤ w)
    (h294 : 294 ≤ 2 ^ w) (b i s0 s1 : ℕ)
    (hb : sht_slotB b = true) (hi : sht_slotB i = true)
    (hs0 : sht_slotB s0 = true) (hs1 : sht_slotB s1 = true)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {bv iv x0 x1 : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hbv : wm b = bv) (hiv : wm i = iv)
    (h0 : wm s0 = x0) (h1 : wm s1 = x1) (hih : iv < 2 ^ (w - 1))
    (h300 : 300 ≤ bv + 2 * iv) (hsum : bv + 2 * iv + 1 < 2 ^ w)
    (hrem : 132 * w + 528 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hStorePair (eAdd (eV b) (eMul (eC 2) (eV i))) (eV s0) (eV s1))
        wm om rem = some (wm', om, rem') ∧
      rem - (132 * w + 528) ≤ rem' ∧
      wm' (bv + 2 * iv) = x0 ∧ wm' (bv + 2 * iv + 1) = x1 ∧
      (∀ x, 32 ≤ x → (x < bv + 2 * iv ∨ bv + 2 * iv + 2 ≤ x) → wm' x = wm x) := by
  have hc2 : 2 < 2 ^ w := sht_c_lt h294 rfl
  have hsum0 : bv + 2 * iv < 2 ^ w := by omega
  have hcost : 2 * hExprCost w (eAdd (eV b) (eMul (eC 2) (eV i))) +
      hExprCost w (eV s0) + hExprCost w (eV s1) + 120 ≤ 132 * w + 528 := by
    dsimp only [hExprCost]; omega
  obtain ⟨wm', rem', hev, hr, hv0, hv1, hf⟩ :=
    evalMemStmt_hStorePair (R := R) (A := A) (u := u) (Dc := Dc)
      (pE := eAdd (eV b) (eMul (eC 2) (eV i))) (v0 := eV s0) (v1 := eV s1)
      (om := om) (rem := rem)
      hw2 (by simp [HExpr.depth]) (by simp [HExpr.depth]) (by simp [HExpr.depth])
      ⟨sht_slot_ltW h294 hb, ⟨trivial, sht_slot_ltW h294 hi⟩⟩
      (sht_slot_ltW h294 hs0) (sht_slot_ltW h294 hs1) hwm (sht_ge32 h300) hsum
      ⟨trivial, ⟨trivial, trivial⟩⟩ trivial (fun _ _ => trivial)
      (sht_ev_add_mul hbv hiv hc2 hih hsum0) (sht_ev_var h0)
      (fun w' hw' => sht_ev_var ((hw' s1 (sht_slot_ge32 hs1) (sht_ne300 hs1 h300)).trans h1))
      (fun w' hw' => ⟨⟨trivial, ⟨trivial, trivial⟩⟩,
        sht_ev_add_mul ((hw' b (sht_slot_ge32 hb) (sht_ne300 hb h300)).trans hbv)
          ((hw' i (sht_slot_ge32 hi) (sht_ne300 hi h300)).trans hiv) hc2 hih hsum0⟩)
      (Nat.le_trans hcost hrem)
  exact ⟨wm', rem', hev, by omega, hv0, hv1, hf⟩

private lemma sht_symGraphGeomMem_frame {wm wm' : ℕ → ℕ} {cf : CanonCfg} {b : cf.G.Arc → ℕ}
    {hpLo hp0 : ℕ} (hS : SymGraphGeomMem wm cf b hpLo hp0)
    (hSc : wm' dvCurNX = wm dvCurNX ∧ wm' dvCurD = wm dvCurD ∧ wm' dvCurL = wm dvCurL ∧
      wm' dvCurNumPos = wm dvCurNumPos ∧ wm' dvCurGraph = wm dvCurGraph ∧
      wm' dvCurWidths = wm dvCurWidths)
    (hMem : ∀ x, hpLo ≤ x → x < hp0 → wm' x = wm x) :
    SymGraphGeomMem wm' cf b hpLo hp0 := by
  rcases hS with ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩
  rcases hSc with ⟨s1, s2, s3, s4, s5, s6⟩
  dsimp only [SymGraphGeomMem]
  rw [s5, s6]
  refine ⟨s1.trans g1, s2.trans g2, s3.trans g3, s4.trans g4, g5, g6, g7,
    fun ix h => ?_, fun ix ig h => ?_⟩
  · have hi : ix.val * cf.G.d + h.val < cf.nX * cf.G.d := sht_mul_add_lt ix.isLt h.isLt
    have hfr : ∀ r < 6, wm' (wm dvCurGraph + 6 * (ix.val * cf.G.d + h.val) + r) =
        wm (wm dvCurGraph + 6 * (ix.val * cf.G.d + h.val) + r) := fun r hr =>
      hMem _ (by omega) (by omega)
    obtain ⟨e0, e1, e2, e3, e4, e5⟩ := g8 ix h
    exact ⟨(hfr 0 (by decide)).trans e0, (hfr 1 (by decide)).trans e1,
      (hfr 2 (by decide)).trans e2, (hfr 3 (by decide)).trans e3,
      (hfr 4 (by decide)).trans e4, (hfr 5 (by decide)).trans e5⟩
  · have hp : ix.val * 2 ^ cf.G.L + ig.val < cf.nX * 2 ^ cf.G.L :=
      sht_mul_add_lt ix.isLt ig.isLt
    have ha : (ix.val * 2 ^ cf.G.L + ig.val) * cf.G.d + h.val <
        cf.nX * 2 ^ cf.G.L * cf.G.d := sht_mul_add_lt hp h.isLt
    exact (hMem _ (by omega) (by omega)).trans (g9 ix ig h)

def hBuildToLaneNBits : MemStmt :=
  hForRange dvI dvIBnd (eC 0) (eV dvCurNumPos)
    (hStore (eAdd (eV dvWorkA) (eV dvI))
      (eLoad (eAdd (eAdd (eV dvWorkG) (eMul (eC 5) (eV dvI))) (eC 2))))

def hBuildToLaneTgt : MemStmt :=
  hForRange dvI dvIBnd (eC 0) (eV dvTermRet) (mSeqList
    [ hAssign dvTmp1 (eAdd (eV dvRoundK) (eMul (eC 4) (eV dvI))),
      hAssign dvTmp2 (eLoad (eV dvTmp1)),
      hAssign dvTmp3 (eLoad (eAdd (eV dvTmp1) (eC 1))),
      hAssign dvTmp4 (eLoad (eAdd (eV dvTmp1) (eC 2))),
      hAssign dvTmp5 (eLoad (eAdd (eV dvTmp1) (eC 3))),
      hAssign dvTmp6 (eLoad (eAdd (eAdd (eV dvWorkG) (eMul (eC 5) (eV dvTmp2))) (eC 3))),
      hAssign dvTmp6 (eLoad (eAdd (eAdd (eV dvTmp6) (eMul (eC 2) (eV dvTmp3))) (eC 1))),
      hAssign dvTmp7 (eLoad (eAdd (eAdd (eV dvWorkG) (eMul (eC 5) (eV dvTmp4))) (eC 4))),
      hAssign dvTmp7 (eLoad (eAdd (eAdd (eV dvTmp7) (eMul (eC 2) (eV dvTmp5))) (eC 1))),
      hStorePair (eAdd (eV dvWorkC) (eMul (eC 2) (eV dvI))) (eV dvTmp6) (eV dvTmp7) ])

def hBuildToLane : MemStmt :=
  mSeqList
    [ hAssign dvStageM (eV dvCurFg),
      hAssign dvStageN (eV dvWorkA),
      hAssign dvRoundK (eV dvWorkB),
      hAssign dvDescPtr (eV dvWorkD),
      hAssign dvTermRet (eLoad (eAdd (eV dvStageM) (eC 1))),
      hFG_fromSymGraph,
      hAssign dvWorkG (eLoad (eAdd (eV dvCurFg) (eC 2))),
      hAssign dvWorkA (eV dvHeap),
      hBuildToLaneNBits,
      hAssign dvWorkC (eAdd (eV dvWorkA) (eV dvCurNumPos)),
      hAssign dvHeap (eAdd (eV dvWorkC) (eMul (eC 2) (eV dvTermRet))),
      hBuildToLaneTgt,
      hAssign dvCurFg (eV dvStageM),
      hAssign dvP2 (eV dvCurNumPos),
      hAssign dvWorkB (eV dvStageN),
      hAssign dvWorkD (eV dvDescPtr),
      hRunUnitArcStepAndExec ]

lemma hBuildToLaneNBits_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w) :
    hBuildToLaneNBits.AllSlotsLt (2 ^ w) :=
  hForRange_allSlotsLt w dvI dvIBnd _ _ _ h32 (sht_slot_ltW h294 rfl)
    (sht_slot_ltW h294 rfl).2 (by decide) (by decide) trivial (sht_vi h294 rfl)
    (sht_store_slt h32 h294 (by decide) (by decide) rfl rfl)

lemma hBuildToLaneTgt_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w) :
    hBuildToLaneTgt.AllSlotsLt (2 ^ w) := by
  refine hForRange_allSlotsLt w dvI dvIBnd _ _ _ h32 (sht_slot_ltW h294 rfl)
    (sht_slot_ltW h294 rfl).2 (by decide) (by decide) trivial (sht_vi h294 rfl) ?_
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try exact sht_assign_slt h32 h294 (by decide) (by decide) rfl
  exact hStorePair_allSlotsLt w _ _ _ h32 (by decide) (by decide) (by decide)
    (sht_vi h294 rfl) (sht_vi h294 rfl) (sht_vi h294 rfl)

lemma hBuildToLane_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w) :
    hBuildToLane.AllSlotsLt (2 ^ w) := by
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
  all_goals try exact sht_assign_slt h32 h294 (by decide) (by decide) rfl
  · exact hFG_fromSymGraph_allSlotsLt w h32 (by omega)
  · exact hBuildToLaneNBits_allSlotsLt w h32 h294
  · exact hBuildToLaneTgt_allSlotsLt w h32 h294
  · exact hRunUnitArcStepAndExec_allSlotsLt w h32 h294

lemma hBuildToLane_maxConst {Bnd : ℕ} (h8 : 8 ≤ Bnd) :
    hBuildToLane.maxConst < Bnd := by
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
  all_goals try (simp [hAssign_maxConst, HExpr.maxConst]; omega)
  · exact hFG_fromSymGraph_maxConst (by omega)
  · rw [hBuildToLaneNBits, hForRange_maxConst]
    simp [hStore_maxConst, HExpr.maxConst]; omega
  · rw [hBuildToLaneTgt, hForRange_maxConst]
    refine max_lt (by simp [HExpr.maxConst]; omega) (max_lt (by simp [HExpr.maxConst]; omega)
      (max_lt (by omega) ?_))
    refine mSeqList_maxConst_lt _ (by omega) fun t ht => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [hAssign_maxConst, HExpr.maxConst]; omega)
    exact hStorePair_maxConst (by omega) (by simp [HExpr.maxConst]; omega)
      (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
  · exact hRunUnitArcStepAndExec_maxConst h8

private lemma sht_hBuildToLaneTgt_noStoreOut : hBuildToLaneTgt.NoStoreOut = true := by
  refine hForRange_noStoreOut _ _ _ _ (MemStmt.noStoreOut_mSeqList _ fun t ht => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try exact hAssign_noStoreOut _ _
  exact hStorePair_noStoreOut _ _ _

lemma hBuildToLane_noStoreOut : hBuildToLane.NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
  all_goals try exact hAssign_noStoreOut _ _
  · exact hFG_fromSymGraph_noStoreOut
  · exact hForRange_noStoreOut _ _ _ _ (hStore_noStoreOut _ _)
  · exact sht_hBuildToLaneTgt_noStoreOut
  · exact hRunUnitArcStepAndExec_noStoreOut

def toLaneNBitsStepCost (w : ℕ) : ℕ := 200 * w + 700
def toLaneTgtStepCost (w : ℕ) : ℕ := 600 * w + 2500

def buildToLaneCost (numA nX' numPos' d' maxOldDeg sumNextOps maxArgs w : ℕ) : ℕ :=
  2500 + 300 * w + fgFromSymGraphCost nX' numPos' d' w +
    numPos' * toLaneNBitsStepCost w + numA * toLaneTgtStepCost w +
    runUnitArcStepAndExecCost numPos' maxOldDeg sumNextOps maxArgs w

def toLaneNBitsClobs : List ℕ := [dvI, dvIBnd]
def toLaneTgtClobs : List ℕ := [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5,
  dvTmp6, dvTmp7]

def buildToLaneClobs : List ℕ :=
  [dvStageM, dvStageN, dvRoundK, dvDescPtr, dvTermRet, dvWorkG, dvWorkA, dvWorkC, dvHeap,
    dvCurFg, dvP2, dvWorkB, dvWorkD] ++ fgFromSymGraphClobs ++ toLaneNBitsClobs ++
    toLaneTgtClobs ++ runUnitArcStepAndExecClobs

private lemma sht_store_nbits {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w)
    (h294 : 294 ≤ 2 ^ w) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {nb vt m val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hwa : wm dvWorkA = nb) (hi : wm dvI = m)
    (hwg : wm dvWorkG = vt) (hmh : m < 2 ^ (w - 1)) (hnb : nb + m < 2 ^ w)
    (h32v : 32 ≤ vt + 5 * m + 2) (hvt : vt + 5 * m + 2 < 2 ^ w)
    (hmem : wm (vt + 5 * m + 2) = val) (hrem : 200 * w + 526 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (hStore (eAdd (eV dvWorkA) (eV dvI))
          (eLoad (eAdd (eAdd (eV dvWorkG) (eMul (eC 5) (eV dvI))) (eC 2))))
        wm om rem = some (wm', om, rem') ∧
      rem - (200 * w + 526) ≤ rem' ∧ wm' (nb + m) = val ∧
      (∀ a, 32 ≤ a → a ≠ nb + m → wm' a = wm a) := by
  have ha := sht_ev_add_v (R := R) (A := A) (Dc := Dc) hwa hi hnb
  have hv := sht_ev_add_mul_c (R := R) (A := A) (Dc := Dc) hwg hi
    (sht_c_lt h294 rfl) hmh hvt
  have hcost : hExprCost w (eAdd (eV dvWorkA) (eV dvI)) +
      hExprCost w (eLoad (eAdd (eAdd (eV dvWorkG) (eMul (eC 5) (eV dvI))) (eC 2))) + 30 ≤
      200 * w + 526 := by dsimp only [hExprCost]; omega
  obtain ⟨wm', rem', hev, hr, _, hval, hfr⟩ :=
    hDoStore (R := R) (A := A) (u := u) (Dc := Dc)
      (addrE := eAdd (eV dvWorkA) (eV dvI))
      (valE := eLoad (eAdd (eAdd (eV dvWorkG) (eMul (eC 5) (eV dvI))) (eC 2)))
      (om := om) (rem := rem) hw (by decide) (by decide)
      (sht_vi h294 rfl) (sht_vi h294 rfl) hwm ⟨trivial, trivial⟩
      ⟨⟨⟨trivial, ⟨trivial, trivial⟩⟩, trivial⟩, vt + 5 * m + 2, hv, h32v⟩
      ha ((evalHExpr_load hv).trans (congrArg some hmem)) (Nat.le_trans hcost hrem)
  exact ⟨wm', rem', hev, by omega, hval, hfr⟩

lemma evalMemStmt_hBuildToLaneNBits {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (newVTbl nBitsP numPos' : ℕ) (nBitsFn : Fin numPos' → ℕ)
    (hVT : ∀ k : Fin numPos', wm (newVTbl + 5 * k.val + 2) = nBitsFn k)
    (h32_vt : 0 < numPos' → 300 ≤ newVTbl)
    (hVt_w : 0 < numPos' → newVTbl + 5 * numPos' < 2 ^ w)
    (h32_nb : 0 < numPos' → 300 ≤ nBitsP)
    (hNb_w : 0 < numPos' → nBitsP + numPos' < 2 ^ w)
    (hDisj : 0 < numPos' → newVTbl + 5 * numPos' ≤ nBitsP ∨ nBitsP + numPos' ≤ newVTbl)
    (hNumP_w : numPos' < 2 ^ (w - 1))
    (hNP : wm dvCurNumPos = numPos') (hWG : wm dvWorkG = newVTbl) (hWA : wm dvWorkA = nBitsP)
    {rem : ℕ} (hrem : 200 + numPos' * toLaneNBitsStepCost w ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc hBuildToLaneNBits wm om rem = some (wm', om, rem') ∧
      rem - (200 + numPos' * toLaneNBitsStepCost w) ≤ rem' ∧
      (∀ k : Fin numPos', wm' (nBitsP + k.val) = nBitsFn k) ∧
      (∀ x, 32 ≤ x → x ∉ toLaneNBitsClobs → (x < nBitsP ∨ nBitsP + numPos' ≤ x) →
        wm' x = wm x) := by
  obtain ⟨hw1, _, h294, hhalf⟩ := sht_w_bounds hw
  have hnumP_w : numPos' < 2 ^ w := Nat.lt_trans hNumP_w hhalf
  let stepBody := hStore (eAdd (eV dvWorkA) (eV dvI))
    (eLoad (eAdd (eAdd (eV dvWorkG) (eMul (eC 5) (eV dvI))) (eC 2)))
  let stepC := 200 * w + 526
  have hstep_eq : stepC + 174 = toLaneNBitsStepCost w := Nat.add_assoc (200 * w) 526 174
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun n w0 =>
    n ≤ numPos' ∧ w0 dvIBnd = numPos' ∧ w0 dvI = numPos' - n ∧
    w0 dvCurNumPos = numPos' ∧ w0 dvWorkG = newVTbl ∧ w0 dvWorkA = nBitsP ∧
    (∀ k : Fin numPos', k.val < numPos' - n → w0 (nBitsP + k.val) = nBitsFn k) ∧
    (∀ x, 32 ≤ x → x ∉ toLaneNBitsClobs →
      (x < nBitsP ∨ nBitsP + (numPos' - n) ≤ x) → w0 x = wm x)
  have hfr_inv : ∀ n wA wB, (∀ x, 32 ≤ x → wA x = wB x) → Inv n wA → Inv n wB := by
    intro n wA wB heq ⟨hn, hb, hi, hnp, hwg, hwa, hk, hf⟩
    exact ⟨hn, (heq dvIBnd (sht_slot_ge32 rfl)).symm.trans hb,
      (heq dvI (sht_slot_ge32 rfl)).symm.trans hi,
      (heq dvCurNumPos (sht_slot_ge32 rfl)).symm.trans hnp,
      (heq dvWorkG (sht_slot_ge32 rfl)).symm.trans hwg,
      (heq dvWorkA (sht_slot_ge32 rfl)).symm.trans hwa,
      fun k hkl => (heq _ (sht_ge32 (sht_ge_add (h32_nb (Nat.zero_lt_of_lt k.isLt)) _))).symm.trans
        (hk k hkl),
      fun x hx hn' r0 => (heq x hx).symm.trans (hf x hx hn' r0)⟩
  obtain ⟨wm1, om1, rem1, hev1, hrem1, hInv1⟩ :=
    evalMemStmt_hForRange_run (R := R) (A := A) (u := u) (Dc := Dc) hw1
      dvI dvIBnd (sht_slot_ltW h294 rfl) (sht_slot_ltW h294 rfl) (sht_ne_ok rfl)
      (eC 0) (eV dvCurNumPos) stepBody stepC (by decide) (by decide) trivial
      (sht_vi h294 rfl) wm om rem 0 numPos' hwm trivial (evalHExpr_const (Nat.two_pow_pos w))
      (fun w' hw' => ⟨trivial, sht_ev_var (sht_fr hw' hNP rfl)⟩)
      (Nat.zero_le _) hnumP_w Inv hfr_inv
      (fun w0 hw0 => ⟨Nat.sub_le _ _,
        by rw [hw0 dvIBnd (sht_slot_ge32 rfl), Function.update_self],
        by rw [hw0 dvI (sht_slot_ge32 rfl), Function.update_of_ne (sht_ne_ok rfl),
             Function.update_self, Nat.sub_zero, Nat.sub_self],
        sht_upd2_reg hw0 rfl rfl rfl hNP,
        sht_upd2_reg hw0 rfl rfl rfl hWG,
        sht_upd2_reg hw0 rfl rfl rfl hWA,
        fun _ hkl => by
          rw [Nat.sub_zero, Nat.sub_self] at hkl; exact absurd hkl (Nat.not_lt_zero _),
        fun x hx hn' _ => by
          rw [hw0 x hx, Function.update_of_ne (sht_ne_of_notMem hn' rfl),
            Function.update_of_ne (sht_ne_of_notMem hn' rfl)]⟩)
      (fun n w0 ⟨hn, hb, hi, _⟩ => ⟨hb, hi, fun hpos => by rw [hi]; exact sht_sub_lt hpos hn⟩)
      (fun n w0 om0 rem0 hn ⟨hn_le, hb, hi, hnp, hwg, hwa, hk, hf⟩ hw0 hrem0 => by
        let m := numPos' - n
        have hm_lt : m < numPos' := sht_sub_lt hn hn_le
        let kc : Fin numPos' := ⟨m, hm_lt⟩
        have hpos : 0 < numPos' := Nat.zero_lt_of_lt hm_lt
        have h32v := h32_vt hpos; have hvtW := hVt_w hpos
        have h32n := h32_nb hpos; have hnbW := hNb_w hpos
        have h300_vm : 300 ≤ newVTbl + 5 * m + 2 := sht_ge_add2 h32v (5 * m) 2
        have h300_nm : 300 ≤ nBitsP + m := sht_ge_add h32n m
        have h0_vt : w0 (newVTbl + 5 * m + 2) = nBitsFn kc :=
          (hf _ (sht_ge32 h300_vm) (sht_notMem_300 rfl h300_vm)
            (sht_stride_disj hm_lt (by decide) (hDisj hpos) (Nat.le_of_lt hm_lt))).trans (hVT kc)
        obtain ⟨w1, r1, hevA, hrA, hvA, hfA⟩ :=
          sht_store_nbits R A u Dc hw1 h294 om0 rem0 hw0 hwa hi hwg
            (Nat.lt_trans hm_lt hNumP_w)
            (Nat.lt_trans (Nat.add_lt_add_left hm_lt nBitsP) hnbW)
            (sht_ge32 h300_vm) (sht_stride_lt' hm_lt (by decide) hvtW) h0_vt hrem0
        have hm_eq : numPos' - (n - 1) = m + 1 := sht_sub_succ hn hn_le
        have hreg : ∀ s, sht_slotB s = true → w1 s = w0 s := fun s hs =>
          hfA s (sht_slot_ge32 hs) (sht_ne300 hs h300_nm)
        refine ⟨w1, om0, r1, hevA, hrA, hreg dvI rfl, hreg dvIBnd rfl,
          sht_sub_le hn_le, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Function.update_of_ne (sht_ne_ok rfl)]; exact (hreg dvIBnd rfl).trans hb
        · rw [Function.update_self, hi, hm_eq]
        · rw [Function.update_of_ne (sht_ne_ok rfl)]; exact (hreg dvCurNumPos rfl).trans hnp
        · rw [Function.update_of_ne (sht_ne_ok rfl)]; exact (hreg dvWorkG rfl).trans hwg
        · rw [Function.update_of_ne (sht_ne_ok rfl)]; exact (hreg dvWorkA rfl).trans hwa
        · intro k hkl
          rw [hm_eq] at hkl
          rw [sht_upd_heap rfl (sht_ge_add h32n k.val)]
          by_cases hlt : k.val < m
          · exact (hfA _ (sht_ge32 (sht_ge_add h32n k.val))
              (Nat.ne_of_lt (Nat.add_lt_add_left hlt nBitsP))).trans (hk k hlt)
          · have keq : k.val = m := sht_eq_of_lt_succ hkl hlt
            have hkc : k = kc := Fin.ext keq
            rw [hkc]; exact hvA
        · intro x hx hn' r0
          rw [Function.update_of_ne (sht_ne_of_notMem hn' rfl)]
          rw [hm_eq] at r0
          obtain ⟨hne, r0'⟩ := sht_range1_step r0
          exact (hfA x hx hne).trans (hf x hx hn' r0'))
      (sht_for_rem hstep_eq hrem)
  have hom1 : om1 = om := evalMemStmt_hForRange_om_eq hw1 (hStore_noStoreOut _ _) hev1
  subst hom1
  obtain ⟨_, _, _, _, _, _, h1_k, h1_f⟩ := hInv1
  exact ⟨wm1, rem1, hev1, sht_for_rem_out hstep_eq hrem1,
    fun k => h1_k k (by rw [Nat.sub_zero]; exact k.isLt),
    fun x hx hn r0 => h1_f x hx hn (by rw [Nat.sub_zero]; exact r0)⟩

private lemma sht_tgt_budget {w rem : ℕ} (hw : 9 ≤ w) (h : 600 * w + 2326 ≤ rem) :
    (rem - (600 * w + 2326)) + ((66 * w + 204) + (78 + (138 + (138 + (138 +
      ((66 * w + 294) + ((66 * w + 294) + ((66 * w + 294) + ((66 * w + 294) +
        (132 * w + 528)))))))))) ≤ rem := by
  have hsum : (66 * w + 204) + (78 + (138 + (138 + (138 +
      ((66 * w + 294) + ((66 * w + 294) + ((66 * w + 294) + ((66 * w + 294) +
        (132 * w + 528))))))))) = 462 * w + 2400 := by ring
  have h74 : 74 ≤ 138 * w :=
    Nat.le_trans (by decide : 74 ≤ 138 * 9) (Nat.mul_le_mul_left 138 hw)
  have hle : 462 * w + 2400 ≤ 600 * w + 2326 :=
    calc 462 * w + 2400 = 462 * w + 74 + 2326 := by ring
      _ ≤ 462 * w + 138 * w + 2326 := Nat.add_le_add_right (Nat.add_le_add_left h74 _) 2326
      _ = 600 * w + 2326 := by ring
  rw [hsum]
  exact Nat.le_trans (Nat.add_le_add_left hle _) (Nat.le_of_eq (Nat.sub_add_cancel h))

private def sht_tmp15 : List ℕ := [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5]
private def sht_tmp17 : List ℕ := [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7]

lemma evalMemStmt_hBuildToLaneTgt {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (arcTLP newVTbl tgtP numA numPos' d' : ℕ)
    (srcPos dstPos : Fin numA → Fin numPos') (srcH dstJ : Fin numA → Fin d')
    (outOffFn : Fin numPos' → Fin d' → ℕ) (inOffFn : Fin numPos' → Fin d' → ℕ)
    (hATL : ∀ e : Fin numA,
      wm (arcTLP + 4 * e.val) = (srcPos e).val ∧ wm (arcTLP + 4 * e.val + 1) = (srcH e).val ∧
      wm (arcTLP + 4 * e.val + 2) = (dstPos e).val ∧ wm (arcTLP + 4 * e.val + 3) = (dstJ e).val)
    (hOutP : ∀ p : Fin numPos', let outP := wm (newVTbl + 5 * p.val + 3)
      300 ≤ outP ∧ outP + 2 * d' < 2 ^ w ∧
      (outP + 2 * d' ≤ tgtP ∨ tgtP + 2 * numA ≤ outP) ∧
      ∀ j : Fin d', wm (outP + 2 * j.val + 1) = outOffFn p j)
    (hInP : ∀ p : Fin numPos', let inP := wm (newVTbl + 5 * p.val + 4)
      300 ≤ inP ∧ inP + 2 * d' < 2 ^ w ∧
      (inP + 2 * d' ≤ tgtP ∨ tgtP + 2 * numA ≤ inP) ∧
      ∀ j : Fin d', wm (inP + 2 * j.val + 1) = inOffFn p j)
    (h32_atl : 0 < numA → 300 ≤ arcTLP) (hAtl_w : 0 < numA → arcTLP + 4 * numA < 2 ^ w)
    (h32_vt : 0 < numPos' → 300 ≤ newVTbl)
    (hVt_w : 0 < numPos' → newVTbl + 5 * numPos' < 2 ^ w)
    (h32_tg : 0 < numA → 300 ≤ tgtP) (hTg_w : 0 < numA → tgtP + 2 * numA < 2 ^ w)
    (hDisjAtl : 0 < numA → arcTLP + 4 * numA ≤ tgtP ∨ tgtP + 2 * numA ≤ arcTLP)
    (hDisjVt : 0 < numPos' → newVTbl + 5 * numPos' ≤ tgtP ∨ tgtP + 2 * numA ≤ newVTbl)
    (hNumA_w : numA < 2 ^ (w - 1)) (hNumP_w : numPos' < 2 ^ (w - 1)) (hD_w : d' < 2 ^ (w - 1))
    (hRK : wm dvRoundK = arcTLP) (hWG : wm dvWorkG = newVTbl)
    (hWC : wm dvWorkC = tgtP) (hTR : wm dvTermRet = numA)
    {rem : ℕ} (hrem : 200 + numA * toLaneTgtStepCost w ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc hBuildToLaneTgt wm om rem = some (wm', om, rem') ∧
      rem - (200 + numA * toLaneTgtStepCost w) ≤ rem' ∧
      (∀ e : Fin numA,
        wm' (tgtP + 2 * e.val) = outOffFn (srcPos e) (srcH e) ∧
        wm' (tgtP + 2 * e.val + 1) = inOffFn (dstPos e) (dstJ e)) ∧
      (∀ x, 32 ≤ x → x ∉ toLaneTgtClobs → (x < tgtP ∨ tgtP + 2 * numA ≤ x) → wm' x = wm x) := by
  obtain ⟨hw1, hw2, h294, hhalf⟩ := sht_w_bounds hw
  have hnumA_w : numA < 2 ^ w := Nat.lt_trans hNumA_w hhalf
  let stepBody := mSeqList
    [ hAssign dvTmp1 (eAdd (eV dvRoundK) (eMul (eC 4) (eV dvI))),
      hAssign dvTmp2 (eLoad (eV dvTmp1)),
      hAssign dvTmp3 (eLoad (eAdd (eV dvTmp1) (eC 1))),
      hAssign dvTmp4 (eLoad (eAdd (eV dvTmp1) (eC 2))),
      hAssign dvTmp5 (eLoad (eAdd (eV dvTmp1) (eC 3))),
      hAssign dvTmp6 (eLoad (eAdd (eAdd (eV dvWorkG) (eMul (eC 5) (eV dvTmp2))) (eC 3))),
      hAssign dvTmp6 (eLoad (eAdd (eAdd (eV dvTmp6) (eMul (eC 2) (eV dvTmp3))) (eC 1))),
      hAssign dvTmp7 (eLoad (eAdd (eAdd (eV dvWorkG) (eMul (eC 5) (eV dvTmp4))) (eC 4))),
      hAssign dvTmp7 (eLoad (eAdd (eAdd (eV dvTmp7) (eMul (eC 2) (eV dvTmp5))) (eC 1))),
      hStorePair (eAdd (eV dvWorkC) (eMul (eC 2) (eV dvI))) (eV dvTmp6) (eV dvTmp7) ]
  let stepC := 600 * w + 2326
  have hstep_eq : stepC + 174 = toLaneTgtStepCost w := Nat.add_assoc (600 * w) 2326 174
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun n w0 =>
    n ≤ numA ∧ w0 dvIBnd = numA ∧ w0 dvI = numA - n ∧
    w0 dvRoundK = arcTLP ∧ w0 dvWorkG = newVTbl ∧ w0 dvWorkC = tgtP ∧ w0 dvTermRet = numA ∧
    (∀ e : Fin numA, e.val < numA - n →
      w0 (tgtP + 2 * e.val) = outOffFn (srcPos e) (srcH e) ∧
      w0 (tgtP + 2 * e.val + 1) = inOffFn (dstPos e) (dstJ e)) ∧
    (∀ x, 32 ≤ x → x ∉ toLaneTgtClobs →
      (x < tgtP ∨ tgtP + 2 * (numA - n) ≤ x) → w0 x = wm x)
  have hfr_inv : ∀ n wA wB, (∀ x, 32 ≤ x → wA x = wB x) → Inv n wA → Inv n wB := by
    intro n wA wB heq ⟨hn, hb, hi, hrk, hwg, hwc, htr, he, hf⟩
    exact ⟨hn, (heq dvIBnd (sht_slot_ge32 rfl)).symm.trans hb,
      (heq dvI (sht_slot_ge32 rfl)).symm.trans hi,
      (heq dvRoundK (sht_slot_ge32 rfl)).symm.trans hrk,
      (heq dvWorkG (sht_slot_ge32 rfl)).symm.trans hwg,
      (heq dvWorkC (sht_slot_ge32 rfl)).symm.trans hwc,
      (heq dvTermRet (sht_slot_ge32 rfl)).symm.trans htr,
      fun e hel =>
        let ht := h32_tg (Nat.zero_lt_of_lt e.isLt)
        ⟨(heq _ (sht_ge32 (sht_ge_add ht _))).symm.trans (he e hel).1,
         (heq _ (sht_ge32 (sht_ge_add2 ht _ 1))).symm.trans (he e hel).2⟩,
      fun x hx hn' r0 => (heq x hx).symm.trans (hf x hx hn' r0)⟩
  obtain ⟨wm1, om1, rem1, hev1, hrem1, hInv1⟩ :=
    evalMemStmt_hForRange_run (R := R) (A := A) (u := u) (Dc := Dc) hw1
      dvI dvIBnd (sht_slot_ltW h294 rfl) (sht_slot_ltW h294 rfl) (sht_ne_ok rfl)
      (eC 0) (eV dvTermRet) stepBody stepC (by decide) (by decide) trivial
      (sht_vi h294 rfl) wm om rem 0 numA hwm trivial (evalHExpr_const (Nat.two_pow_pos w))
      (fun w' hw' => ⟨trivial, sht_ev_var (sht_fr hw' hTR rfl)⟩)
      (Nat.zero_le _) hnumA_w Inv hfr_inv
      (fun w0 hw0 => ⟨Nat.sub_le _ _,
        by rw [hw0 dvIBnd (sht_slot_ge32 rfl), Function.update_self],
        by rw [hw0 dvI (sht_slot_ge32 rfl), Function.update_of_ne (sht_ne_ok rfl),
             Function.update_self, Nat.sub_zero, Nat.sub_self],
        sht_upd2_reg hw0 rfl rfl rfl hRK,
        sht_upd2_reg hw0 rfl rfl rfl hWG,
        sht_upd2_reg hw0 rfl rfl rfl hWC,
        sht_upd2_reg hw0 rfl rfl rfl hTR,
        fun _ hel => by
          rw [Nat.sub_zero, Nat.sub_self] at hel; exact absurd hel (Nat.not_lt_zero _),
        fun x hx hn' _ => by
          rw [hw0 x hx, Function.update_of_ne (sht_ne_of_notMem hn' rfl),
            Function.update_of_ne (sht_ne_of_notMem hn' rfl)]⟩)
      (fun n w0 ⟨hn, hb, hi, _⟩ => ⟨hb, hi, fun hpos => by rw [hi]; exact sht_sub_lt hpos hn⟩)
      (fun n w0 om0 rem0 hn ⟨hn_le, hb, hi, hrk, hwg, hwc, htr, he, hf⟩ hw0 hrem0 => by
        let m := numA - n
        have hm_lt : m < numA := sht_sub_lt hn hn_le
        let ke : Fin numA := ⟨m, hm_lt⟩
        have ha_pos : 0 < numA := Nat.zero_lt_of_lt hm_lt
        have hp_pos : 0 < numPos' := Nat.zero_lt_of_lt (srcPos ke).isLt
        have h32a := h32_atl ha_pos; have haW := hAtl_w ha_pos
        have h32v := h32_vt hp_pos; have hvW := hVt_w hp_pos
        have h32t := h32_tg ha_pos; have htW := hTg_w ha_pos
        have h2m_le : 2 * m ≤ 2 * numA := Nat.mul_le_mul_left 2 (Nat.le_of_lt hm_lt)
        have h0_hp : ∀ x, 300 ≤ x → (x < tgtP ∨ tgtP + 2 * m ≤ x) → w0 x = wm x :=
          fun x hx hrg => hf x (sht_ge32 hx) (sht_notMem_300 rfl hx) hrg
        have h300_am : 300 ≤ arcTLP + 4 * m := sht_ge_add h32a (4 * m)
        have ha3 : arcTLP + 4 * m + 3 < 2 ^ w := sht_stride_lt' hm_lt (by decide) haW
        have ha0 : arcTLP + 4 * m < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_add_right _ 3) ha3
        have h0_at : ∀ d, d < 4 → w0 (arcTLP + 4 * m + d) = wm (arcTLP + 4 * m + d) :=
          fun d hd => h0_hp _ (sht_ge_add h300_am d)
            (sht_stride_disj hm_lt hd (hDisjAtl ha_pos) h2m_le)
        have hb0 := sht_tgt_budget hw hrem0
        obtain ⟨w1, r1, he1, hr1, hw1_lt, hv1, hf1⟩ :=
          sht_assign_add_mul R A u Dc hw1 h294 dvTmp1 dvRoundK 4 dvI rfl rfl rfl om0 rem0
            hw0 hrk hi (Nat.lt_trans hm_lt hNumA_w) ha0 (sht_rem_use hb0)
        have hb1 := sht_rem_adv hb0 hr1
        obtain ⟨w2, r2, he2, hr2, hw2_lt, hv2, hf2⟩ :=
          sht_assign_load_v R A u Dc hw1 h294 dvTmp2 dvTmp1 rfl om0 r1 hw1_lt hv1
            (sht_ge32 h300_am)
            ((sht_fr_heap hf1 rfl h300_am).trans ((h0_at 0 (by decide)).trans (hATL ke).1))
            (sht_rem_use hb1)
        have hb2 := sht_rem_adv hb1 hr2
        have h2_t1 : w2 dvTmp1 = arcTLP + 4 * m := sht_fr hf2 hv1 rfl
        have h300_a1 : 300 ≤ arcTLP + 4 * m + 1 := sht_ge_add h300_am 1
        obtain ⟨w3, r3, he3, hr3, hw3_lt, hv3, hf3⟩ :=
          sht_assign_load_add_c R A u Dc hw1 h294 dvTmp3 dvTmp1 1 rfl om0 r2 hw2_lt h2_t1
            (sht_ge32 h300_a1) (sht_add_lt_of_add_lt ha3 (by decide))
            ((sht_fr_heap hf2 rfl h300_a1).trans ((sht_fr_heap hf1 rfl h300_a1).trans
              ((h0_at 1 (by decide)).trans (hATL ke).2.1)))
            (sht_rem_use hb2)
        have hb3 := sht_rem_adv hb2 hr3
        have h3_t1 : w3 dvTmp1 = arcTLP + 4 * m := sht_fr hf3 h2_t1 rfl
        have h300_a2 : 300 ≤ arcTLP + 4 * m + 2 := sht_ge_add h300_am 2
        obtain ⟨w4, r4, he4, hr4, hw4_lt, hv4, hf4⟩ :=
          sht_assign_load_add_c R A u Dc hw1 h294 dvTmp4 dvTmp1 2 rfl om0 r3 hw3_lt h3_t1
            (sht_ge32 h300_a2) (sht_add_lt_of_add_lt ha3 (by decide))
            ((sht_fr_heap hf3 rfl h300_a2).trans ((sht_fr_heap hf2 rfl h300_a2).trans
              ((sht_fr_heap hf1 rfl h300_a2).trans ((h0_at 2 (by decide)).trans (hATL ke).2.2.1))))
            (sht_rem_use hb3)
        have hb4 := sht_rem_adv hb3 hr4
        have h4_t1 : w4 dvTmp1 = arcTLP + 4 * m := sht_fr hf4 h3_t1 rfl
        have h300_a3 : 300 ≤ arcTLP + 4 * m + 3 := sht_ge_add h300_am 3
        obtain ⟨w5, r5, he5, hr5, hw5_lt, hv5, hf5⟩ :=
          sht_assign_load_add_c R A u Dc hw1 h294 dvTmp5 dvTmp1 3 rfl om0 r4 hw4_lt h4_t1
            (sht_ge32 h300_a3) ha3
            ((sht_fr_heap hf4 rfl h300_a3).trans ((sht_fr_heap hf3 rfl h300_a3).trans
              ((sht_fr_heap hf2 rfl h300_a3).trans ((sht_fr_heap hf1 rfl h300_a3).trans
                ((h0_at 3 (by decide)).trans (hATL ke).2.2.2)))))
            (sht_rem_use hb4)
        have hb5 := sht_rem_adv hb4 hr5
        have hfr05 : ∀ a, 32 ≤ a → a ∉ sht_tmp15 → w5 a = w0 a := fun a ha hn' =>
          (hf5 a ha (sht_ne_of_notMem hn' rfl)).trans
            ((hf4 a ha (sht_ne_of_notMem hn' rfl)).trans
              ((hf3 a ha (sht_ne_of_notMem hn' rfl)).trans
                ((hf2 a ha (sht_ne_of_notMem hn' rfl)).trans
                  (hf1 a ha (sht_ne_of_notMem hn' rfl)))))
        have hhp05 : ∀ x, 300 ≤ x → w5 x = w0 x := fun x hx =>
          hfr05 x (sht_ge32 hx) (sht_notMem_300 rfl hx)
        have h5_wg : w5 dvWorkG = newVTbl :=
          (hfr05 dvWorkG (sht_slot_ge32 rfl) (sht_notIn_ok rfl)).trans hwg
        have h5_t2 : w5 dvTmp2 = (srcPos ke).val :=
          sht_fr hf5 (sht_fr hf4 (sht_fr hf3 hv2 rfl) rfl) rfl
        have h5_t3 : w5 dvTmp3 = (srcH ke).val := sht_fr hf5 (sht_fr hf4 hv3 rfl) rfl
        have h5_t4 : w5 dvTmp4 = (dstPos ke).val := sht_fr hf5 hv4 rfl
        obtain ⟨ho_32, ho_w, ho_d, ho_eq⟩ := hOutP (srcPos ke)
        obtain ⟨hi_32, hi_w, hi_d, hi_eq⟩ := hInP (dstPos ke)
        let outP := wm (newVTbl + 5 * (srcPos ke).val + 3)
        let inP := wm (newVTbl + 5 * (dstPos ke).val + 4)
        have h300_vo : 300 ≤ newVTbl + 5 * (srcPos ke).val + 3 := sht_ge_add2 h32v _ 3
        have h5_vo : w5 (newVTbl + 5 * (srcPos ke).val + 3) = outP :=
          (hhp05 _ h300_vo).trans (h0_hp _ h300_vo
            (sht_stride_disj (srcPos ke).isLt (by decide) (hDisjVt hp_pos) h2m_le))
        obtain ⟨w6, r6, he6, hr6, hw6_lt, hv6, hf6⟩ :=
          sht_assign_load_add_mul_c R A u Dc hw1 h294 dvTmp6 dvWorkG 5 dvTmp2 3 rfl rfl rfl
            om0 r5 hw5_lt h5_wg h5_t2 (Nat.lt_trans (srcPos ke).isLt hNumP_w)
            (sht_ge32 h300_vo) (sht_stride_lt' (srcPos ke).isLt (by decide) hvW) h5_vo
            (sht_rem_use hb5)
        have hb6 := sht_rem_adv hb5 hr6
        have h6_t3 : w6 dvTmp3 = (srcH ke).val := sht_fr hf6 h5_t3 rfl
        have h300_os : 300 ≤ outP + 2 * (srcH ke).val + 1 := sht_ge_add2 ho_32 _ 1
        have h6_o : w6 (outP + 2 * (srcH ke).val + 1) = outOffFn (srcPos ke) (srcH ke) :=
          ((sht_fr_heap hf6 rfl h300_os).trans ((hhp05 _ h300_os).trans
            (h0_hp _ h300_os (sht_stride_disj (srcH ke).isLt (by decide) ho_d h2m_le)))).trans
            (ho_eq (srcH ke))
        obtain ⟨w7, r7, he7, hr7, hw7_lt, hv7, hf7⟩ :=
          sht_assign_load_add_mul_c R A u Dc hw1 h294 dvTmp6 dvTmp6 2 dvTmp3 1 rfl rfl rfl
            om0 r6 hw6_lt hv6 h6_t3 (Nat.lt_trans (srcH ke).isLt hD_w)
            (sht_ge32 h300_os) (sht_stride_lt' (srcH ke).isLt (by decide) ho_w) h6_o
            (sht_rem_use hb6)
        have hb7 := sht_rem_adv hb6 hr7
        have hfr57 : ∀ a, 32 ≤ a → a ≠ dvTmp6 → w7 a = w5 a := fun a ha hne =>
          (hf7 a ha hne).trans (hf6 a ha hne)
        have hhp07 : ∀ x, 300 ≤ x → w7 x = w0 x := fun x hx =>
          (sht_fr_heap hfr57 rfl hx).trans (hhp05 x hx)
        have h7_wg : w7 dvWorkG = newVTbl := sht_fr hfr57 h5_wg rfl
        have h7_t4 : w7 dvTmp4 = (dstPos ke).val := sht_fr hfr57 h5_t4 rfl
        have h7_t5 : w7 dvTmp5 = (dstJ ke).val := sht_fr hfr57 hv5 rfl
        have h300_vi : 300 ≤ newVTbl + 5 * (dstPos ke).val + 4 := sht_ge_add2 h32v _ 4
        have h7_vi : w7 (newVTbl + 5 * (dstPos ke).val + 4) = inP :=
          (hhp07 _ h300_vi).trans (h0_hp _ h300_vi
            (sht_stride_disj (dstPos ke).isLt (by decide) (hDisjVt hp_pos) h2m_le))
        obtain ⟨w8, r8, he8, hr8, hw8_lt, hv8, hf8⟩ :=
          sht_assign_load_add_mul_c R A u Dc hw1 h294 dvTmp7 dvWorkG 5 dvTmp4 4 rfl rfl rfl
            om0 r7 hw7_lt h7_wg h7_t4 (Nat.lt_trans (dstPos ke).isLt hNumP_w)
            (sht_ge32 h300_vi) (sht_stride_lt' (dstPos ke).isLt (by decide) hvW) h7_vi
            (sht_rem_use hb7)
        have hb8 := sht_rem_adv hb7 hr8
        have h8_t5 : w8 dvTmp5 = (dstJ ke).val := sht_fr hf8 h7_t5 rfl
        have h300_is : 300 ≤ inP + 2 * (dstJ ke).val + 1 := sht_ge_add2 hi_32 _ 1
        have h8_i : w8 (inP + 2 * (dstJ ke).val + 1) = inOffFn (dstPos ke) (dstJ ke) :=
          ((sht_fr_heap hf8 rfl h300_is).trans ((hhp07 _ h300_is).trans
            (h0_hp _ h300_is (sht_stride_disj (dstJ ke).isLt (by decide) hi_d h2m_le)))).trans
            (hi_eq (dstJ ke))
        obtain ⟨w9, r9, he9, hr9, hw9_lt, hv9, hf9⟩ :=
          sht_assign_load_add_mul_c R A u Dc hw1 h294 dvTmp7 dvTmp7 2 dvTmp5 1 rfl rfl rfl
            om0 r8 hw8_lt hv8 h8_t5 (Nat.lt_trans (dstJ ke).isLt hD_w)
            (sht_ge32 h300_is) (sht_stride_lt' (dstJ ke).isLt (by decide) hi_w) h8_i
            (sht_rem_use hb8)
        have hb9 := sht_rem_adv hb8 hr9
        have hfr09 : ∀ a, 32 ≤ a → a ∉ sht_tmp17 → w9 a = w0 a := fun a ha hn' =>
          (hf9 a ha (sht_ne_of_notMem hn' rfl)).trans
            ((hf8 a ha (sht_ne_of_notMem hn' rfl)).trans
              ((hfr57 a ha (sht_ne_of_notMem hn' rfl)).trans
                (hfr05 a ha (sht_notMem_sub hn' rfl))))
        have h9_wc : w9 dvWorkC = tgtP :=
          (hfr09 dvWorkC (sht_slot_ge32 rfl) (sht_notIn_ok rfl)).trans hwc
        have h9_i : w9 dvI = m :=
          (hfr09 dvI (sht_slot_ge32 rfl) (sht_notIn_ok rfl)).trans hi
        have h9_t6 : w9 dvTmp6 = outOffFn (srcPos ke) (srcH ke) :=
          sht_fr hf9 (sht_fr hf8 hv7 rfl) rfl
        have h300_tm : 300 ≤ tgtP + 2 * m := sht_ge_add h32t (2 * m)
        obtain ⟨w10, r10, he10, hr10, hv10_0, hv10_1, hf10⟩ :=
          sht_store_pair_add_mul R A u Dc hw2 h294 dvWorkC dvI dvTmp6 dvTmp7 rfl rfl rfl rfl
            om0 r9 hw9_lt h9_wc h9_i h9_t6 hv9 (Nat.lt_trans hm_lt hNumA_w)
            h300_tm (sht_stride_lt' hm_lt (by decide) htW) (sht_rem_use1 hb9)
        have hev_step : evalMemStmt w R A u Dc stepBody w0 om0 rem0 = some (w10, om0, r10) :=
          hMemStmt_seq_eq hw1 hw0 he1 (hMemStmt_seq_eq hw1 hw1_lt he2
            (hMemStmt_seq_eq hw1 hw2_lt he3 (hMemStmt_seq_eq hw1 hw3_lt he4
              (hMemStmt_seq_eq hw1 hw4_lt he5 (hMemStmt_seq_eq hw1 hw5_lt he6
                (hMemStmt_seq_eq hw1 hw6_lt he7 (hMemStmt_seq_eq hw1 hw7_lt he8
                  (hMemStmt_seq_eq hw1 hw8_lt he9 he10))))))))
        have hfr010 : ∀ x, 32 ≤ x → x ∉ sht_tmp17 →
            (x < tgtP + 2 * m ∨ tgtP + 2 * m + 2 ≤ x) → w10 x = w0 x := fun x hx hn' hrg =>
          (hf10 x hx hrg).trans (hfr09 x hx hn')
        have hreg : ∀ s, sht_slotB s = true → sht_notInB s sht_tmp17 = true → w10 s = w0 s :=
          fun s hs hns => hfr010 s (sht_slot_ge32 hs) (sht_notIn_ok hns)
            (Or.inl (sht_lt300 hs h300_tm))
        have hm_eq : numA - (n - 1) = m + 1 := sht_sub_succ hn hn_le
        refine ⟨w10, om0, r10, hev_step, sht_rem_adv1 hb9 hr10,
          hreg dvI rfl rfl, hreg dvIBnd rfl rfl,
          sht_sub_le hn_le, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Function.update_of_ne (sht_ne_ok rfl)]; exact (hreg dvIBnd rfl rfl).trans hb
        · rw [Function.update_self, hi, hm_eq]
        · rw [Function.update_of_ne (sht_ne_ok rfl)]; exact (hreg dvRoundK rfl rfl).trans hrk
        · rw [Function.update_of_ne (sht_ne_ok rfl)]; exact (hreg dvWorkG rfl rfl).trans hwg
        · rw [Function.update_of_ne (sht_ne_ok rfl)]; exact (hreg dvWorkC rfl rfl).trans hwc
        · rw [Function.update_of_ne (sht_ne_ok rfl)]; exact (hreg dvTermRet rfl rfl).trans htr
        · intro e hel
          rw [hm_eq] at hel
          have hte0 : 300 ≤ tgtP + 2 * e.val := sht_ge_add h32t (2 * e.val)
          have hte1 : 300 ≤ tgtP + 2 * e.val + 1 := sht_ge_add hte0 1
          rw [sht_upd_heap rfl hte0, sht_upd_heap rfl hte1]
          by_cases hel' : e.val < m
          · obtain ⟨hl0, hl1⟩ := sht_old2_lt (p := tgtP) hel'
            exact ⟨(hfr010 _ (sht_ge32 hte0) (sht_notMem_300 rfl hte0) (Or.inl hl0)).trans
                (he e hel').1,
              (hfr010 _ (sht_ge32 hte1) (sht_notMem_300 rfl hte1) (Or.inl hl1)).trans
                (he e hel').2⟩
          · have hke : e = ke := Fin.ext (sht_eq_of_lt_succ hel hel')
            rw [hke]; exact ⟨hv10_0, hv10_1⟩
        · intro x hx hn' r0
          rw [Function.update_of_ne (sht_ne_of_notMem hn' rfl)]
          rw [hm_eq] at r0
          obtain ⟨r00, r01⟩ := sht_range2_step r0
          exact (hfr010 x hx (sht_notMem_sub hn' rfl) r00).trans (hf x hx hn' r01))
      (sht_for_rem hstep_eq hrem)
  have hom1 : om1 = om := evalMemStmt_om_eq hw1 rem hBuildToLaneTgt wm om wm1 om1 rem1
    sht_hBuildToLaneTgt_noStoreOut hev1
  subst hom1
  obtain ⟨_, _, _, _, _, _, _, h1_e, h1_f⟩ := hInv1
  exact ⟨wm1, rem1, hev1, sht_for_rem_out hstep_eq hrem1,
    fun e => h1_e e (by rw [Nat.sub_zero]; exact e.isLt),
    fun x hx hn r0 => h1_f x hx hn (by rw [Nat.sub_zero]; exact r0)⟩

private def sht_btlSave5 : List ℕ := [dvStageM, dvStageN, dvRoundK, dvDescPtr, dvTermRet]
private def sht_btlRegs13 : List ℕ :=
  [dvStageM, dvStageN, dvRoundK, dvDescPtr, dvTermRet, dvWorkG, dvWorkA, dvWorkC, dvHeap,
    dvCurFg, dvP2, dvWorkB, dvWorkD]
private def sht_btlPreClobs : List ℕ :=
  sht_btlRegs13 ++ fgFromSymGraphClobs ++ toLaneNBitsClobs ++ toLaneTgtClobs

private lemma sht_notMem_app_l {l1 l2 : List ℕ} {x : ℕ} (h : x ∉ l1 ++ l2) : x ∉ l1 :=
  fun hm => h (List.mem_append_left l2 hm)
private lemma sht_notMem_app_r {l1 l2 : List ℕ} {x : ℕ} (h : x ∉ l1 ++ l2) : x ∉ l2 :=
  fun hm => h (List.mem_append_right l1 hm)

private lemma sht_fg_lt300 : sht_allLt300B fgFromSymGraphClobs = true := by decide
private lemma sht_btlPre_lt300 : sht_allLt300B sht_btlPreClobs = true := by decide
private lemma sht_btl_lt300 : sht_allLt300B buildToLaneClobs = true := by decide
private lemma sht_btl_ops_notIn_pre : dvCurOpsPtr ∉ sht_btlPreClobs :=
  sht_notIn_ok (by decide)
private lemma sht_btl_geom_notIn :
    dvCurNX ∉ buildToLaneClobs ∧ dvCurD ∉ buildToLaneClobs ∧ dvCurL ∉ buildToLaneClobs ∧
    dvCurNumPos ∉ buildToLaneClobs ∧ dvCurGraph ∉ buildToLaneClobs ∧
    dvCurWidths ∉ buildToLaneClobs :=
  ⟨sht_notIn_ok (by decide), sht_notIn_ok (by decide), sht_notIn_ok (by decide),
    sht_notIn_ok (by decide), sht_notIn_ok (by decide), sht_notIn_ok (by decide)⟩

private lemma sht_btl_budget {w cFG cNB cTgt cRun rem : ℕ}
    (h : 2500 + 300 * w + cFG + cNB + cTgt + cRun ≤ rem) :
    (rem - (2500 + 300 * w + cFG + cNB + cTgt + cRun)) +
      (48 + (48 + (48 + (48 + (138 + (cFG + (138 + (48 + ((200 + cNB) + (114 +
        ((66 * w + 204) + ((200 + cTgt) + (48 + (48 + (48 + (48 + cRun)))))))))))))))) ≤ rem := by
  have hsum : 48 + (48 + (48 + (48 + (138 + (cFG + (138 + (48 + ((200 + cNB) + (114 +
      ((66 * w + 204) + ((200 + cTgt) + (48 + (48 + (48 + (48 + cRun))))))))))))))) =
      (1426 + 66 * w) + (cFG + cNB + cTgt + cRun) := by ring
  have htot : 2500 + 300 * w + cFG + cNB + cTgt + cRun =
      (2500 + 300 * w) + (cFG + cNB + cTgt + cRun) := by ring
  have hle : (1426 + 66 * w) + (cFG + cNB + cTgt + cRun) ≤
      2500 + 300 * w + cFG + cNB + cTgt + cRun := by
    rw [htot]
    exact Nat.add_le_add_right
      (Nat.add_le_add (by decide) (Nat.mul_le_mul_right w (by decide))) _
  rw [hsum]
  exact Nat.le_trans (Nat.add_le_add_left hle _) (Nat.le_of_eq (Nat.sub_add_cancel h))

private lemma sht_btl_hp_bounds {hp0 fgSz np nw na s1 s2 M : ℕ} (hnp : np = nw)
    (h : hp0 + (fgSz + np + 2 * na) + (7 * np + s1) + (4 * np + s2) < M) :
    hp0 + fgSz + np + 2 * na < M ∧
    hp0 + fgSz + np + 2 * na + (7 * nw + s1) + (4 * nw + s2) < M := by
  subst hnp; omega

private lemma sht_btl_hp_hi {hp0 fgSz np nw na s1 s2 opsP hpHi : ℕ} (hnp : np = nw)
    (h1 : opsP ≤ hp0 + fgSz + np + 2 * na + (7 * nw + s1))
    (h2 : hpHi ≤ opsP + 4 * nw + s2) :
    hpHi ≤ hp0 + (fgSz + np + 2 * na) + (7 * np + s1) + (4 * np + s2) := by
  subst hnp; omega

private lemma sht_fg_hdr_lt {fg vt atp nv na hi : ℕ}
    (h2 : fg + 4 ≤ vt) (h3 : vt + 5 * nv ≤ atp) (h4 : atp + 3 * na ≤ hi) :
    fg + 1 < hi ∧ fg + 2 < hi ∧ vt + 5 * nv ≤ hi := by omega

lemma evalMemStmt_hBuildToLane {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (cf' : CanonCfg) (hd'_pos : 0 < cf'.G.d)
    {sh : FGShape} (S : CanonSlots sh)
    (ePos : sh.Pos ≃ cf'.G.Pos) (eArc : sh.Arc ≃ cf'.G.Arc)
    (hsrc : ∀ e, cf'.G.arcSrc (eArc e) = ePos (sh.src e))
    (hdst : ∀ e, cf'.G.arcDst (eArc e) = ePos (sh.dst e))
    {lib : List TermCircuit} (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    {F : sh.Factors} (Cf : CanonSymFactors S F lib)
    {F' : LaneFactors cf'.G (fun f => sh.b (eArc.symm f))}
    (hF' : laneToFG F' = (sh.toLaneLocal cf'.G ePos eArc hsrc hdst).apply F)
    {numV numA : ℕ} (cV : Fin numV ≃ sh.Pos) (cA : Fin numA ≃ sh.Arc)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (oldFg opsPtr oldVPtr arcToLanePtr hpLo mid1 hpInit maxOldDeg maxArgs : ℕ)
    (hArgsC : ∀ v, ∀ op ∈ (Cf.p v).ops, op.argsLen ≤ maxArgs)
    (hArgs_half : maxArgs < 2 ^ (w - 1))
    (h32_lo : 300 ≤ hpLo) (hLoMid : hpLo ≤ mid1) (hMidInit : mid1 ≤ hpInit)
    (h32_ops : 300 ≤ opsPtr) (hOpsEnd : opsPtr + 4 * numV ≤ mid1)
    (h32_ov : 300 ≤ oldVPtr) (hovEnd : oldVPtr + cf'.G.numPos ≤ hpInit)
    (h32_atl : 0 < numA → 300 ≤ arcToLanePtr) (hatlEnd : arcToLanePtr + 4 * numA ≤ hpInit)
    (hSGeom : SymGraphGeomMem wm cf' (fun f => sh.b (eArc.symm f)) hpLo hpInit)
    (hFG : FGMem wm oldFg S cV cA hpLo mid1)
    (hOpsArr : OpsArrMem wm opsPtr numV cV Cf hpLo mid1)
    (hOldV : ∀ k : Fin (cf'.nX * 2 ^ cf'.G.L),
      wm (oldVPtr + k.val) = (cV.symm (ePos.symm (canonPosEquiv cf' k))).val)
    (hATL : ∀ e : Fin numA, let f := eArc (cA e)
      wm (arcToLanePtr + 4 * e.val) = ((canonPosEquiv cf').symm (cf'.G.arcSrc f)).val ∧
      wm (arcToLanePtr + 4 * e.val + 1) = f.1.2.val ∧
      wm (arcToLanePtr + 4 * e.val + 2) = ((canonPosEquiv cf').symm (cf'.G.arcDst f)).val ∧
      wm (arcToLanePtr + 4 * e.val + 3) = (cf'.G.inSlot f.1).val)
    (hMaxOldDeg : ∀ v, S.outDeg v ≤ maxOldDeg ∧ S.inDeg v ≤ maxOldDeg)
    (hMaxOld_half : maxOldDeg < 2 ^ (w - 1))
    (hNumV_half : numV < 2 ^ (w - 1)) (hNumA_half : numA < 2 ^ (w - 1))
    (hD'_half : cf'.G.d < 2 ^ (w - 1)) (h2L'_half : 2 ^ cf'.G.L < 2 ^ (w - 1))
    (hNumP'_half : cf'.G.numPos < 2 ^ (w - 1))
    (hNB_w : ∀ pos, (laneCanonSlots cf'.G (fun f => sh.b (eArc.symm f))).nBits pos < 2 ^ w)
    (hWires : ∀ pos,
      ((applyFlatStep (flatStep_toLane S cf'.G ePos eArc hsrc hdst lib 2 hLibOK)
        heqLib hLibOK Cf).p pos).numIn +
      ((applyFlatStep (flatStep_toLane S cf'.G ePos eArc hsrc hdst lib 2 hLibOK)
        heqLib hLibOK Cf).p pos).numHid < 2 ^ w)
    (hHpEnd : hpInit + (fgFromSymGraphHeapSz cf'.G.numPos cf'.G.d + cf'.G.numPos + 2 * numA) +
      (7 * cf'.G.numPos + ∑ k : Fin (cf'.nX * 2 ^ cf'.G.L),
        (3 * (S.outDeg (ePos.symm (canonPosEquiv cf' k)) +
          S.inDeg (ePos.symm (canonPosEquiv cf' k))) + 3)) +
      (4 * cf'.G.numPos + ∑ k : Fin (cf'.nX * 2 ^ cf'.G.L),
        (7 * ((applyFlatStep (flatStep_toLane S cf'.G ePos eArc hsrc hdst lib 2 hLibOK)
          heqLib hLibOK Cf).p (canonPosEquiv cf' k)).ops.length +
          2 * (((applyFlatStep (flatStep_toLane S cf'.G ePos eArc hsrc hdst lib 2 hLibOK)
            heqLib hLibOK Cf).p (canonPosEquiv cf' k)).ops.map (·.argsLen)).sum)) < 2 ^ w)
    (hFg : wm dvCurFg = oldFg) (hOps : wm dvCurOpsPtr = opsPtr)
    (hWA : wm dvWorkA = oldVPtr) (hWB : wm dvWorkB = arcToLanePtr)
    (hWD : wm dvWorkD = hpLo) (hHp : wm dvHeap = hpInit)
    {rem : ℕ}
    (hrem : buildToLaneCost numA cf'.nX cf'.G.numPos cf'.G.d maxOldDeg
      (∑ k : Fin (cf'.nX * 2 ^ cf'.G.L),
        ((applyFlatStep (flatStep_toLane S cf'.G ePos eArc hsrc hdst lib 2 hLibOK)
          heqLib hLibOK Cf).p (canonPosEquiv cf' k)).ops.length) maxArgs w ≤ rem) :
    let b' : cf'.G.Arc → ℕ := fun f => sh.b (eArc.symm f)
    let St := flatStep_toLane S cf'.G ePos eArc hsrc hdst lib 2 hLibOK
    let Cnext := (applyFlatStep St heqLib hLibOK Cf).congrFactors hF'.symm
    ∃ wm' rem',
      evalMemStmt w R A u Dc hBuildToLane wm om rem = some (wm', om, rem') ∧
      rem - buildToLaneCost numA cf'.nX cf'.G.numPos cf'.G.d maxOldDeg
        (∑ k : Fin (cf'.nX * 2 ^ cf'.G.L), (Cnext.p (canonPosEquiv cf' k)).ops.length)
        maxArgs w ≤ rem' ∧
      SymGraphMem wm' cf' b' Cnext hpLo ∧
      300 ≤ wm' dvCurOpsPtr ∧
      wm' dvCurOpsPtr + 4 * cf'.G.numPos ≤ wm' dvHeap ∧
      hpInit ≤ wm' dvHeap ∧
      wm' dvHeap ≤ hpInit +
        (fgFromSymGraphHeapSz cf'.G.numPos cf'.G.d + cf'.G.numPos + 2 * numA) +
        (7 * cf'.G.numPos + ∑ k : Fin (cf'.nX * 2 ^ cf'.G.L),
          (3 * (S.outDeg (ePos.symm (canonPosEquiv cf' k)) +
            S.inDeg (ePos.symm (canonPosEquiv cf' k))) + 3)) +
        (4 * cf'.G.numPos + ∑ k : Fin (cf'.nX * 2 ^ cf'.G.L),
          (7 * (Cnext.p (canonPosEquiv cf' k)).ops.length +
            2 * ((Cnext.p (canonPosEquiv cf' k)).ops.map (·.argsLen)).sum)) ∧
      (∀ x, 32 ≤ x → x ∉ buildToLaneClobs → (x < hpInit ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro b' St Cnext
  obtain ⟨hw1, _, h294, _⟩ := sht_w_bounds hw
  have hnp_eq : cf'.G.numPos = cf'.nX * 2 ^ cf'.G.L := canonCfg_numPos cf'
  have hLoInit : hpLo ≤ hpInit := Nat.le_trans hLoMid hMidInit
  have h32_init : 300 ≤ hpInit := Nat.le_trans h32_lo hLoInit
  let S' := laneCanonSlots cf'.G b'
  let cW : Fin (cf'.nX * 2 ^ cf'.G.L) ≃ cf'.G.Pos := canonPosEquiv cf'
  let hpAfterFG := hpInit + fgFromSymGraphHeapSz cf'.G.numPos cf'.G.d
  let tgtP := hpAfterFG + cf'.G.numPos
  let hpMid := tgtP + 2 * numA
  obtain ⟨hMid_w, h17_hpEnd⟩ := sht_btl_hp_bounds hnp_eq hHpEnd
  have hInit_le_AFG : hpInit ≤ hpAfterFG := Nat.le_add_right _ _
  have hAFG_le_tgt : hpAfterFG ≤ tgtP := Nat.le_add_right _ _
  have hTgt_le_mid : tgtP ≤ hpMid := Nat.le_add_right _ _
  have hInit_le_tgt : hpInit ≤ tgtP := Nat.le_trans hInit_le_AFG hAFG_le_tgt
  have hInit_le_mid : hpInit ≤ hpMid := Nat.le_trans hInit_le_tgt hTgt_le_mid
  have hAFG_le_mid : hpAfterFG ≤ hpMid := Nat.le_trans hAFG_le_tgt hTgt_le_mid
  have h300_AFG : 300 ≤ hpAfterFG := Nat.le_trans h32_init hInit_le_AFG
  have h300_tgt : 300 ≤ tgtP := Nat.le_trans h300_AFG hAFG_le_tgt
  have hTgt_w : tgtP < 2 ^ w := Nat.lt_of_le_of_lt hTgt_le_mid hMid_w
  have hAfterFG_w : hpAfterFG < 2 ^ w := Nat.lt_of_le_of_lt hAFG_le_tgt hTgt_w
  have hInit_w : hpInit < 2 ^ w := Nat.lt_of_le_of_lt hInit_le_AFG hAfterFG_w
  have hb0 := sht_btl_budget hrem
  obtain ⟨w1, r1, he1, hr1, hw1_lt, hv1, hf1⟩ :=
    sht_assign_v R A u Dc hw1 h294 dvStageM dvCurFg rfl om rem hwm hFg (sht_rem_use hb0)
  have hb1 := sht_rem_adv hb0 hr1
  obtain ⟨w2, r2, he2, hr2, hw2_lt, hv2, hf2⟩ :=
    sht_assign_v R A u Dc hw1 h294 dvStageN dvWorkA rfl om r1 hw1_lt
      (sht_fr hf1 hWA rfl) (sht_rem_use hb1)
  have hb2 := sht_rem_adv hb1 hr2
  obtain ⟨w3, r3, he3, hr3, hw3_lt, hv3, hf3⟩ :=
    sht_assign_v R A u Dc hw1 h294 dvRoundK dvWorkB rfl om r2 hw2_lt
      (sht_fr hf2 (sht_fr hf1 hWB rfl) rfl) (sht_rem_use hb2)
  have hb3 := sht_rem_adv hb2 hr3
  obtain ⟨w4, r4, he4, hr4, hw4_lt, hv4, hf4⟩ :=
    sht_assign_v R A u Dc hw1 h294 dvDescPtr dvWorkD rfl om r3 hw3_lt
      (sht_fr hf3 (sht_fr hf2 (sht_fr hf1 hWD rfl) rfl) rfl) (sht_rem_use hb3)
  have hb4 := sht_rem_adv hb3 hr4
  have h4_sm : w4 dvStageM = oldFg := sht_fr hf4 (sht_fr hf3 (sht_fr hf2 hv1 rfl) rfl) rfl
  have h300_fg1 : 300 ≤ oldFg + 1 := sht_ge_add (Nat.le_trans h32_lo hFG.2.2.1) 1
  have hfg1_lt : oldFg + 1 < mid1 :=
    (sht_fg_hdr_lt hFG.2.2.2.1 hFG.2.2.2.2.1 hFG.2.2.2.2.2.1).1
  have h4_fg1 : w4 (oldFg + 1) = numA :=
    ((sht_fr_heap hf4 rfl h300_fg1).trans ((sht_fr_heap hf3 rfl h300_fg1).trans
      ((sht_fr_heap hf2 rfl h300_fg1).trans (sht_fr_heap hf1 rfl h300_fg1)))).trans hFG.2.1
  obtain ⟨w5, r5, he5, hr5, hw5_lt, hv5, hf5⟩ :=
    sht_assign_load_add_c R A u Dc hw1 h294 dvTermRet dvStageM 1 rfl om r4 hw4_lt h4_sm
      (sht_ge32 h300_fg1) (Nat.lt_trans (Nat.lt_of_lt_of_le hfg1_lt hMidInit) hInit_w)
      h4_fg1 (sht_rem_use hb4)
  have hb5 := sht_rem_adv hb4 hr5
  have hfr05 : ∀ a, 32 ≤ a → a ∉ sht_btlSave5 → w5 a = wm a := fun a ha hn' =>
    (hf5 a ha (sht_ne_of_notMem hn' rfl)).trans
      ((hf4 a ha (sht_ne_of_notMem hn' rfl)).trans
        ((hf3 a ha (sht_ne_of_notMem hn' rfl)).trans
          ((hf2 a ha (sht_ne_of_notMem hn' rfl)).trans
            (hf1 a ha (sht_ne_of_notMem hn' rfl)))))
  have h5_sm : w5 dvStageM = oldFg := sht_fr hf5 h4_sm rfl
  have h5_sn : w5 dvStageN = oldVPtr := sht_fr hf5 (sht_fr hf4 (sht_fr hf3 hv2 rfl) rfl) rfl
  have h5_rk : w5 dvRoundK = arcToLanePtr := sht_fr hf5 (sht_fr hf4 hv3 rfl) rfl
  have h5_dp : w5 dvDescPtr = hpLo := sht_fr hf5 hv4 rfl
  have h5_geom : SymGraphGeomMem w5 cf' b' hpLo hpInit :=
    sht_symGraphGeomMem_frame hSGeom
      ⟨hfr05 _ (sht_slot_ge32 rfl) (sht_notIn_ok rfl),
        hfr05 _ (sht_slot_ge32 rfl) (sht_notIn_ok rfl),
        hfr05 _ (sht_slot_ge32 rfl) (sht_notIn_ok rfl),
        hfr05 _ (sht_slot_ge32 rfl) (sht_notIn_ok rfl),
        hfr05 _ (sht_slot_ge32 rfl) (sht_notIn_ok rfl),
        hfr05 _ (sht_slot_ge32 rfl) (sht_notIn_ok rfl)⟩
      (fun x hlo _ => hfr05 x (sht_ge32 (Nat.le_trans h32_lo hlo))
        (sht_notMem_300 rfl (Nat.le_trans h32_lo hlo)))
  have h5_hp : w5 dvHeap = hpInit :=
    (hfr05 dvHeap (sht_slot_ge32 rfl) (sht_notIn_ok rfl)).trans hHp
  obtain ⟨w6, r6, he6, hr6, h6_FGM, h6_cfg, h6_hp, hf6⟩ :=
    evalMemStmt_hFG_fromSymGraph_geom (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r5)
      hw cf' b' hd'_pos hD'_half h2L'_half h32_lo hLoInit h5_geom hAfterFG_w hNB_w hw5_lt h5_hp
      (sht_rem_use hb5)
  have hb6 := sht_rem_adv hb5 hr6
  have hw6_lt := (evalMemStmt_props w R A u Dc hw1 r5 _ w5 om w6 om r6 he6 hw5_lt).2
  have h6_fgm' : FGMem w6 hpInit S' cW (canonArcEquiv cf' hd'_pos) hpInit hpAfterFG := by
    rw [h6_cfg, h6_hp] at h6_FGM; exact h6_FGM
  rcases h6_fgm' with ⟨_, _, _, g6_r1, g6_r2, g6_r3, g6_v, _⟩
  let newVTbl := w6 (hpInit + 2)
  obtain ⟨_, h6_i2_lt, h6_vt_hi'⟩ := sht_fg_hdr_lt g6_r1 g6_r2 g6_r3
  have h6_vt_hi : newVTbl + 5 * cf'.G.numPos ≤ hpAfterFG := by rwa [hnp_eq]
  have h300_vt : 300 ≤ newVTbl := Nat.le_trans (sht_ge_add h32_init 4) g6_r1
  have hVt_w : newVTbl + 5 * cf'.G.numPos < 2 ^ w := Nat.lt_of_le_of_lt h6_vt_hi hAfterFG_w
  obtain ⟨w7, r7, he7, hr7, hw7_lt, hv7, hf7⟩ :=
    sht_assign_load_add_c R A u Dc hw1 h294 dvWorkG dvCurFg 2 rfl om r6 hw6_lt h6_cfg
      (sht_ge32 (sht_ge_add h32_init 2)) (Nat.lt_trans h6_i2_lt hAfterFG_w) rfl
      (sht_rem_use hb6)
  have hb7 := sht_rem_adv hb6 hr7
  obtain ⟨w8, r8, he8, hr8, hw8_lt, hv8, hf8⟩ :=
    sht_assign_v R A u Dc hw1 h294 dvWorkA dvHeap rfl om r7 hw7_lt
      (sht_fr hf7 h6_hp rfl) (sht_rem_use hb7)
  have hb8 := sht_rem_adv hb7 hr8
  have hfr68 : ∀ a, 32 ≤ a → a ∉ [dvWorkG, dvWorkA] → w8 a = w6 a := fun a ha hn' =>
    (hf8 a ha (sht_ne_of_notMem hn' rfl)).trans (hf7 a ha (sht_ne_of_notMem hn' rfl))
  have hfr58_reg : ∀ s, sht_slotB s = true → sht_notInB s fgFromSymGraphClobs = true →
      sht_notInB s [dvWorkG, dvWorkA] = true → w8 s = w5 s := fun s hs h1 h2 =>
    (hfr68 s (sht_slot_ge32 hs) (sht_notIn_ok h2)).trans
      (hf6 s (sht_slot_ge32 hs) (sht_notIn_ok h1) (Or.inl (sht_lt300 hs h32_init)))
  have h8_np : w8 dvCurNumPos = cf'.G.numPos :=
    (hfr58_reg dvCurNumPos rfl rfl rfl).trans (h5_geom.2.2.2.1.trans hnp_eq.symm)
  have h8_wg : w8 dvWorkG = newVTbl := sht_fr hf8 hv7 rfl
  have h8_vt : ∀ k : Fin cf'.G.numPos,
      w8 (newVTbl + 5 * k.val + 2) = S'.nBits (cW ⟨k.val, hnp_eq ▸ k.isLt⟩) := fun k =>
    let hk3 := sht_ge_add2 h300_vt (5 * k.val) 2
    (hfr68 _ (sht_ge32 hk3) (sht_notMem_300 rfl hk3)).trans (g6_v ⟨k.val, hnp_eq ▸ k.isLt⟩).2.2.1
  obtain ⟨w9, r9, he9, hr9, h9_nb, hf9⟩ :=
    evalMemStmt_hBuildToLaneNBits (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r8)
      hw hw8_lt newVTbl hpAfterFG cf'.G.numPos
      (fun k => S'.nBits (cW ⟨k.val, hnp_eq ▸ k.isLt⟩))
      h8_vt (fun _ => h300_vt) (fun _ => hVt_w) (fun _ => h300_AFG) (fun _ => hTgt_w)
      (fun _ => Or.inl h6_vt_hi) hNumP'_half h8_np h8_wg hv8 (sht_rem_use hb8)
  have hb9 := sht_rem_adv hb8 hr9
  have hw9_lt := (evalMemStmt_props w R A u Dc hw1 r8 _ w8 om w9 om r9 he9 hw8_lt).2
  have h9_wa : w9 dvWorkA = hpAfterFG :=
    (hf9 dvWorkA (sht_slot_ge32 rfl) (sht_notIn_ok rfl)
      (Or.inl (sht_lt300 rfl h300_AFG))).trans hv8
  have h9_np : w9 dvCurNumPos = cf'.G.numPos :=
    (hf9 dvCurNumPos (sht_slot_ge32 rfl) (sht_notIn_ok rfl)
      (Or.inl (sht_lt300 rfl h300_AFG))).trans h8_np
  obtain ⟨w10, r10, he10, hr10, hw10_lt, hv10, hf10⟩ :=
    sht_assign_add_v R A u Dc hw1 h294 dvWorkC dvWorkA dvCurNumPos rfl rfl om r9 hw9_lt
      h9_wa h9_np hTgt_w (sht_rem_use hb9)
  have hb10 := sht_rem_adv hb9 hr10
  have h10_tr : w10 dvTermRet = numA :=
    sht_fr hf10 ((hf9 dvTermRet (sht_slot_ge32 rfl) (sht_notIn_ok rfl)
      (Or.inl (sht_lt300 rfl h300_AFG))).trans ((hfr58_reg dvTermRet rfl rfl rfl).trans hv5)) rfl
  obtain ⟨w11, r11, he11, hr11, hw11_lt, hv11, hf11⟩ :=
    sht_assign_add_mul R A u Dc hw1 h294 dvHeap dvWorkC 2 dvTermRet rfl rfl rfl om r10 hw10_lt
      hv10 h10_tr hNumA_half hMid_w (sht_rem_use hb10)
  have hb11 := sht_rem_adv hb10 hr11
  have hfr811 : ∀ a, 32 ≤ a → a ∉ toLaneNBitsClobs → a ∉ [dvWorkC, dvHeap] →
      (a < hpAfterFG ∨ tgtP ≤ a) → w11 a = w8 a := fun a ha hn1 hn2 hrg =>
    (hf11 a ha (sht_ne_of_notMem hn2 rfl)).trans
      ((hf10 a ha (sht_ne_of_notMem hn2 rfl)).trans (hf9 a ha hn1 hrg))
  have hfr811_reg : ∀ s, sht_slotB s = true → sht_notInB s toLaneNBitsClobs = true →
      sht_notInB s [dvWorkC, dvHeap] = true → w11 s = w8 s := fun s hs h1 h2 =>
    hfr811 s (sht_slot_ge32 hs) (sht_notIn_ok h1) (sht_notIn_ok h2)
      (Or.inl (sht_lt300 hs h300_AFG))
  have hfr611_hp : ∀ x, 300 ≤ x → x < hpAfterFG → w11 x = w6 x := fun x hx hlt =>
    (hfr811 x (sht_ge32 hx) (sht_notMem_300 rfl hx) (sht_notMem_300 rfl hx) (Or.inl hlt)).trans
      (hfr68 x (sht_ge32 hx) (sht_notMem_300 rfl hx))
  have hfr011_hp : ∀ x, 300 ≤ x → x < hpInit → w11 x = wm x := fun x hx hlt =>
    (hfr611_hp x hx (Nat.lt_of_lt_of_le hlt hInit_le_AFG)).trans
      ((hf6 x (sht_ge32 hx) (sht_notMem_300 sht_fg_lt300 hx) (Or.inl hlt)).trans
        (hfr05 x (sht_ge32 hx) (sht_notMem_300 rfl hx)))
  let srcPos : Fin numA → Fin cf'.G.numPos := fun e =>
    ⟨(cW.symm (cf'.G.arcSrc (eArc (cA e)))).val, hnp_eq.symm ▸ (cW.symm _).isLt⟩
  let dstPos : Fin numA → Fin cf'.G.numPos := fun e =>
    ⟨(cW.symm (cf'.G.arcDst (eArc (cA e)))).val, hnp_eq.symm ▸ (cW.symm _).isLt⟩
  let srcH : Fin numA → Fin cf'.G.d := fun e => (eArc (cA e)).1.2
  let dstJ : Fin numA → Fin cf'.G.d := fun e => cf'.G.inSlot (eArc (cA e)).1
  let outOffFn : Fin cf'.G.numPos → Fin cf'.G.d → ℕ := fun p j =>
    S'.outOff (cW ⟨p.val, hnp_eq ▸ p.isLt⟩) j
  let inOffFn : Fin cf'.G.numPos → Fin cf'.G.d → ℕ := fun p j =>
    S'.inOff (cW ⟨p.val, hnp_eq ▸ p.isLt⟩) j
  have h11_rk : w11 dvRoundK = arcToLanePtr :=
    (hfr811_reg dvRoundK rfl rfl rfl).trans ((hfr58_reg dvRoundK rfl rfl rfl).trans h5_rk)
  have h11_wg : w11 dvWorkG = newVTbl := (hfr811_reg dvWorkG rfl rfl rfl).trans h8_wg
  have h11_wc : w11 dvWorkC = tgtP := sht_fr hf11 hv10 rfl
  have h11_tr : w11 dvTermRet = numA := sht_fr hf11 h10_tr rfl
  have h11_atl : ∀ e : Fin numA,
      w11 (arcToLanePtr + 4 * e.val) = (srcPos e).val ∧
      w11 (arcToLanePtr + 4 * e.val + 1) = (srcH e).val ∧
      w11 (arcToLanePtr + 4 * e.val + 2) = (dstPos e).val ∧
      w11 (arcToLanePtr + 4 * e.val + 3) = (dstJ e).val := fun e => by
    have ha := hATL e
    have hlo3 : 300 ≤ arcToLanePtr := h32_atl (Nat.zero_lt_of_lt e.isLt)
    have hfr_e : ∀ d, d < 4 → w11 (arcToLanePtr + 4 * e.val + d) =
        wm (arcToLanePtr + 4 * e.val + d) := fun d hd =>
      hfr011_hp _ (sht_ge_add2 hlo3 _ d) (sht_stride_lt e.isLt hd hatlEnd)
    exact ⟨(hfr_e 0 (by decide)).trans ha.1, (hfr_e 1 (by decide)).trans ha.2.1,
      (hfr_e 2 (by decide)).trans ha.2.2.1, (hfr_e 3 (by decide)).trans ha.2.2.2⟩
  have h11_outP : ∀ p : Fin cf'.G.numPos, let outP := w11 (newVTbl + 5 * p.val + 3)
      300 ≤ outP ∧ outP + 2 * cf'.G.d < 2 ^ w ∧
      (outP + 2 * cf'.G.d ≤ tgtP ∨ tgtP + 2 * numA ≤ outP) ∧
      ∀ j : Fin cf'.G.d, w11 (outP + 2 * j.val + 1) = outOffFn p j := fun p => by
    obtain ⟨ho_lo, ho_hi, ho_j⟩ := (g6_v ⟨p.val, hnp_eq ▸ p.isLt⟩).2.2.2.1 hd'_pos
    have hrow : w11 (newVTbl + 5 * p.val + 3) = w6 (newVTbl + 5 * p.val + 3) :=
      hfr611_hp _ (sht_ge_add2 h300_vt _ 3) (sht_stride_lt p.isLt (by decide) h6_vt_hi)
    dsimp only; rw [hrow]
    have h300_o : 300 ≤ w6 (newVTbl + 5 * p.val + 3) := Nat.le_trans h32_init ho_lo
    have ho_hi' : w6 (newVTbl + 5 * p.val + 3) + 2 * cf'.G.d ≤ hpAfterFG := ho_hi
    exact ⟨h300_o, Nat.lt_of_le_of_lt ho_hi' hAfterFG_w,
      Or.inl (Nat.le_trans ho_hi' hAFG_le_tgt), fun j =>
        (hfr611_hp _ (sht_ge_add2 h300_o _ 1)
          (sht_stride_lt j.isLt (by decide) ho_hi')).trans (ho_j j).2⟩
  have h11_inP : ∀ p : Fin cf'.G.numPos, let inP := w11 (newVTbl + 5 * p.val + 4)
      300 ≤ inP ∧ inP + 2 * cf'.G.d < 2 ^ w ∧
      (inP + 2 * cf'.G.d ≤ tgtP ∨ tgtP + 2 * numA ≤ inP) ∧
      ∀ j : Fin cf'.G.d, w11 (inP + 2 * j.val + 1) = inOffFn p j := fun p => by
    obtain ⟨hi_lo, hi_hi, hi_j⟩ := (g6_v ⟨p.val, hnp_eq ▸ p.isLt⟩).2.2.2.2 hd'_pos
    have hrow : w11 (newVTbl + 5 * p.val + 4) = w6 (newVTbl + 5 * p.val + 4) :=
      hfr611_hp _ (sht_ge_add2 h300_vt _ 4) (sht_stride_lt p.isLt (by decide) h6_vt_hi)
    dsimp only; rw [hrow]
    have h300_i : 300 ≤ w6 (newVTbl + 5 * p.val + 4) := Nat.le_trans h32_init hi_lo
    have hi_hi' : w6 (newVTbl + 5 * p.val + 4) + 2 * cf'.G.d ≤ hpAfterFG := hi_hi
    exact ⟨h300_i, Nat.lt_of_le_of_lt hi_hi' hAfterFG_w,
      Or.inl (Nat.le_trans hi_hi' hAFG_le_tgt), fun j =>
        (hfr611_hp _ (sht_ge_add2 h300_i _ 1)
          (sht_stride_lt j.isLt (by decide) hi_hi')).trans (hi_j j).2⟩
  obtain ⟨w12, r12, he12, hr12, h12_tgt, hf12⟩ :=
    evalMemStmt_hBuildToLaneTgt (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r11)
      hw hw11_lt arcToLanePtr newVTbl tgtP numA cf'.G.numPos cf'.G.d
      srcPos dstPos srcH dstJ outOffFn inOffFn h11_atl h11_outP h11_inP
      h32_atl (fun _ => Nat.lt_of_le_of_lt hatlEnd hInit_w)
      (fun _ => h300_vt) (fun _ => hVt_w) (fun _ => h300_tgt) (fun _ => hMid_w)
      (fun _ => Or.inl (Nat.le_trans hatlEnd hInit_le_tgt))
      (fun _ => Or.inl (Nat.le_trans h6_vt_hi hAFG_le_tgt))
      hNumA_half hNumP'_half hD'_half h11_rk h11_wg h11_wc h11_tr (sht_rem_use hb11)
  have hb12 := sht_rem_adv hb11 hr12
  have hw12_lt := (evalMemStmt_props w R A u Dc hw1 r11 _ w11 om w12 om r12 he12 hw11_lt).2
  have hfr12_reg : ∀ s, sht_slotB s = true → sht_notInB s toLaneTgtClobs = true → w12 s = w11 s :=
    fun s hs h1 => hf12 s (sht_slot_ge32 hs) (sht_notIn_ok h1) (Or.inl (sht_lt300 hs h300_tgt))
  have h12_sm : w12 dvStageM = oldFg :=
    (hfr12_reg dvStageM rfl rfl).trans ((hfr811_reg dvStageM rfl rfl rfl).trans
      ((hfr58_reg dvStageM rfl rfl rfl).trans h5_sm))
  have h12_np : w12 dvCurNumPos = cf'.G.numPos :=
    (hfr12_reg dvCurNumPos rfl rfl).trans ((hfr811_reg dvCurNumPos rfl rfl rfl).trans h8_np)
  have h12_sn : w12 dvStageN = oldVPtr :=
    (hfr12_reg dvStageN rfl rfl).trans ((hfr811_reg dvStageN rfl rfl rfl).trans
      ((hfr58_reg dvStageN rfl rfl rfl).trans h5_sn))
  have h12_dp : w12 dvDescPtr = hpLo :=
    (hfr12_reg dvDescPtr rfl rfl).trans ((hfr811_reg dvDescPtr rfl rfl rfl).trans
      ((hfr58_reg dvDescPtr rfl rfl rfl).trans h5_dp))
  obtain ⟨w13, r13, he13, hr13, hw13_lt, hv13, hf13⟩ :=
    sht_assign_v R A u Dc hw1 h294 dvCurFg dvStageM rfl om r12 hw12_lt h12_sm (sht_rem_use hb12)
  have hb13 := sht_rem_adv hb12 hr13
  obtain ⟨w14, r14, he14, hr14, hw14_lt, hv14, hf14⟩ :=
    sht_assign_v R A u Dc hw1 h294 dvP2 dvCurNumPos rfl om r13 hw13_lt
      (sht_fr hf13 h12_np rfl) (sht_rem_use hb13)
  have hb14 := sht_rem_adv hb13 hr14
  obtain ⟨w15, r15, he15, hr15, hw15_lt, hv15, hf15⟩ :=
    sht_assign_v R A u Dc hw1 h294 dvWorkB dvStageN rfl om r14 hw14_lt
      (sht_fr hf14 (sht_fr hf13 h12_sn rfl) rfl) (sht_rem_use hb14)
  have hb15 := sht_rem_adv hb14 hr15
  obtain ⟨w16, r16, he16, hr16, hw16_lt, hv16, hf16⟩ :=
    sht_assign_v R A u Dc hw1 h294 dvWorkD dvDescPtr rfl om r15 hw15_lt
      (sht_fr hf15 (sht_fr hf14 (sht_fr hf13 h12_dp rfl) rfl) rfl) (sht_rem_use hb15)
  have hb16 := sht_rem_adv hb15 hr16
  have hfr1216 : ∀ a, 32 ≤ a → a ∉ [dvCurFg, dvP2, dvWorkB, dvWorkD] → w16 a = w12 a :=
    fun a ha hn' => (hf16 a ha (sht_ne_of_notMem hn' rfl)).trans
      ((hf15 a ha (sht_ne_of_notMem hn' rfl)).trans
        ((hf14 a ha (sht_ne_of_notMem hn' rfl)).trans
          (hf13 a ha (sht_ne_of_notMem hn' rfl))))
  have hfr016 : ∀ x, 32 ≤ x → x ∉ sht_btlPreClobs → (x < hpInit ∨ hpMid ≤ x) → w16 x = wm x := by
    intro x hx hn hrg
    have hn_tgt := sht_notMem_app_r hn
    have hn_123 := sht_notMem_app_l hn
    have hn_nb := sht_notMem_app_r hn_123
    have hn_12 := sht_notMem_app_l hn_123
    have hn_fg := sht_notMem_app_r hn_12
    have hn_r13 := sht_notMem_app_l hn_12
    exact (hfr1216 x hx (sht_notMem_sub hn_r13 rfl)).trans
      ((hf12 x hx hn_tgt (sht_rg_widen hrg hInit_le_tgt (Nat.le_refl _))).trans
        ((hfr811 x hx hn_nb (sht_notMem_sub hn_r13 rfl)
            (sht_rg_widen hrg hInit_le_AFG hTgt_le_mid)).trans
          ((hfr68 x hx (sht_notMem_sub hn_r13 rfl)).trans
            ((hf6 x hx hn_fg (by
                rw [h6_hp]; exact sht_rg_widen hrg (Nat.le_refl _) hAFG_le_mid)).trans
              (hfr05 x hx (sht_notMem_sub hn_r13 rfl))))))
  have hfr016_hp : ∀ x, 300 ≤ x → x < hpInit → w16 x = wm x := fun x hx hlt =>
    hfr016 x (sht_ge32 hx) (sht_notMem_300 sht_btlPre_lt300 hx) (Or.inl hlt)
  have h16_fg_reg : w16 dvCurFg = oldFg :=
    sht_fr hf16 (sht_fr hf15 (sht_fr hf14 hv13 rfl) rfl) rfl
  have h16_ops_reg : w16 dvCurOpsPtr = opsPtr :=
    (hfr016 dvCurOpsPtr (sht_slot_ge32 rfl) sht_btl_ops_notIn_pre
      (Or.inl (sht_lt300 rfl h32_init))).trans hOps
  have h16_p2 : w16 dvP2 = cf'.nX * 2 ^ cf'.G.L :=
    (sht_fr hf16 (sht_fr hf15 hv14 rfl) rfl).trans hnp_eq
  have h16_wa : w16 dvWorkA = hpAfterFG :=
    (hfr1216 dvWorkA (sht_slot_ge32 rfl) (sht_notIn_ok rfl)).trans
      ((hfr12_reg dvWorkA rfl rfl).trans (sht_fr hf11 (sht_fr hf10 h9_wa rfl) rfl))
  have h16_wb : w16 dvWorkB = oldVPtr := sht_fr hf16 hv15 rfl
  have h16_wc : w16 dvWorkC = tgtP :=
    (hfr1216 dvWorkC (sht_slot_ge32 rfl) (sht_notIn_ok rfl)).trans
      ((hfr12_reg dvWorkC rfl rfl).trans h11_wc)
  have h16_hp : w16 dvHeap = hpMid :=
    (hfr1216 dvHeap (sht_slot_ge32 rfl) (sht_notIn_ok rfl)).trans
      ((hfr12_reg dvHeap rfl rfl).trans hv11)
  have h16_fg : FGMem w16 oldFg S cV cA hpLo mid1 :=
    fgMem_frame hFG (fun x hlo hhi =>
      hfr016_hp x (Nat.le_trans h32_lo hlo) (Nat.lt_of_lt_of_le hhi hMidInit))
  have h16_ops : OpsArrMem w16 opsPtr numV cV Cf hpLo mid1 :=
    opsArrMem_frame cV hOpsArr
      (fun x hlo hhi => hfr016_hp x (Nat.le_trans h32_ops hlo)
        (Nat.lt_of_lt_of_le hhi (Nat.le_trans hOpsEnd hMidInit)))
      (fun x hlo hhi => hfr016_hp x (Nat.le_trans h32_lo hlo)
        (Nat.lt_of_lt_of_le hhi hMidInit))
  have h16_nb : ∀ k : Fin (cf'.nX * 2 ^ cf'.G.L),
      w16 (hpAfterFG + k.val) = S'.nBits (cW k) := fun k => by
    have hk_lt : k.val < cf'.G.numPos := hnp_eq.symm ▸ k.isLt
    have hk3 : 300 ≤ hpAfterFG + k.val := sht_ge_add h300_AFG k.val
    exact (hfr1216 _ (sht_ge32 hk3) (sht_notMem_300 rfl hk3)).trans
      ((hf12 _ (sht_ge32 hk3) (sht_notMem_300 rfl hk3)
          (Or.inl (Nat.add_lt_add_left hk_lt hpAfterFG))).trans
        ((sht_fr_heap hf11 rfl hk3).trans
          ((sht_fr_heap hf10 rfl hk3).trans (h9_nb ⟨k.val, hk_lt⟩))))
  have h16_ov : ∀ k : Fin (cf'.nX * 2 ^ cf'.G.L),
      w16 (oldVPtr + k.val) = (cV.symm (ePos.symm (cW k))).val := fun k =>
    (hfr016_hp _ (sht_ge_add h32_ov k.val)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hnp_eq.symm ▸ k.isLt) oldVPtr) hovEnd)).trans
      (hOldV k)
  let tgtOut : Fin numA → ℕ := fun e => S'.outOff (cf'.G.arcSrc (eArc (cA e))) (eArc (cA e)).1.2
  let tgtIn : Fin numA → ℕ := fun e =>
    S'.inOff (cf'.G.arcDst (eArc (cA e))) (cf'.G.inSlot (eArc (cA e)).1)
  have h16_tgt : ∀ e : Fin numA, w16 (tgtP + 2 * e.val) = tgtOut e ∧
      w16 (tgtP + 2 * e.val + 1) = tgtIn e := fun e => by
    have h1 := h12_tgt e
    have ht0 : 300 ≤ tgtP + 2 * e.val := sht_ge_add h300_tgt (2 * e.val)
    have ht1 : 300 ≤ tgtP + 2 * e.val + 1 := sht_ge_add ht0 1
    have hout_eq : outOffFn (srcPos e) (srcH e) = tgtOut e :=
      congrArg (fun p => S'.outOff p (eArc (cA e)).1.2)
        (cW.apply_symm_apply (cf'.G.arcSrc (eArc (cA e))))
    have hin_eq : inOffFn (dstPos e) (dstJ e) = tgtIn e :=
      congrArg (fun p => S'.inOff p (cf'.G.inSlot (eArc (cA e)).1))
        (cW.apply_symm_apply (cf'.G.arcDst (eArc (cA e))))
    exact ⟨(hfr1216 _ (sht_ge32 ht0) (sht_notMem_300 rfl ht0)).trans (h1.1.trans hout_eq),
      (hfr1216 _ (sht_ge32 ht1) (sht_notMem_300 rfl ht1)).trans (h1.2.trans hin_eq)⟩
  let sumOps := ∑ k : Fin (cf'.nX * 2 ^ cf'.G.L),
    ((applyFlatStep St heqLib hLibOK Cf).p (cW k)).ops.length
  have hcRun_eq : runUnitArcStepAndExecCost (cf'.nX * 2 ^ cf'.G.L) maxOldDeg sumOps maxArgs w =
      runUnitArcStepAndExecCost cf'.G.numPos maxOldDeg sumOps maxArgs w := by
    rw [← hnp_eq]
  obtain ⟨w17, r17, he17, hr17, h17_ops_lo, h17_ops_hi, h17_hp_lo, h17_hp_hi, h17_opsArr, hf17⟩ :=
    evalMemStmt_hRunUnitArcStepAndExec (R := R) (A := A) (u := u) (Dc := Dc)
      (om := om) (rem := r16) hw heqLib hLibOK Cf St cV cA cW (fun w' => ePos.symm w')
      (fun w' => ePos.apply_symm_apply w') tgtOut tgtIn (fun _ => rfl) (fun _ => rfl)
      (fun _ => ⟨rfl, rfl⟩)
      (fun w' => by
        refine congrArg₂ List.append (List.map_congr_left fun i _ => ?_)
          (List.map_congr_left fun i _ => ?_)
        · refine Prod.ext rfl (Prod.ext ?_ rfl)
          dsimp only [tgtOut]; rw [cA.apply_symm_apply]
          have hs : cf'.G.arcSrc (eArc (S.outSlots (ePos.symm w') i).1) = w' :=
            (hsrc _).trans (by rw [(S.outSlots (ePos.symm w') i).2, ePos.apply_symm_apply])
          exact congrArg (fun p => S'.outOff p (eArc (S.outSlots (ePos.symm w') i).1).1.2) hs.symm
        · refine Prod.ext rfl (Prod.ext ?_ rfl)
          dsimp only [tgtIn]; rw [cA.apply_symm_apply]
          have hd : cf'.G.arcDst (eArc (S.inSlots (ePos.symm w') i).1) = w' :=
            (hdst _).trans (by rw [(S.inSlots (ePos.symm w') i).2, ePos.apply_symm_apply])
          exact congrArg
            (fun p => S'.inOff p (cf'.G.inSlot (eArc (S.inSlots (ePos.symm w') i).1).1)) hd.symm)
      hw16_lt oldFg opsPtr hpAfterFG oldVPtr tgtP hpLo mid1 hpMid maxOldDeg maxArgs
      hArgsC hArgs_half h32_lo hLoMid (Nat.le_trans hMidInit hInit_le_mid)
      h32_ops hOpsEnd h300_AFG (by rw [← hnp_eq]; exact hTgt_le_mid)
      h32_ov (by rw [← hnp_eq]; exact Nat.le_trans hovEnd hInit_le_mid)
      h300_tgt (Nat.le_refl _) h16_fg h16_ops h16_nb h16_ov h16_tgt
      hMaxOldDeg hMaxOld_half hNumV_half hNumA_half (hnp_eq ▸ hNumP'_half)
      hWires h17_hpEnd h16_fg_reg h16_ops_reg h16_p2 h16_wa h16_wb h16_wc hv16 h16_hp
      (by change runUnitArcStepAndExecCost (cf'.nX * 2 ^ cf'.G.L) maxOldDeg sumOps maxArgs w ≤ r16
          rw [hcRun_eq]; exact sht_rem_use1 hb16)
  have hr17' : r16 - runUnitArcStepAndExecCost cf'.G.numPos maxOldDeg sumOps maxArgs w ≤ r17 := by
    rw [← hcRun_eq]; exact hr17
  have hev_all : evalMemStmt w R A u Dc hBuildToLane wm om rem = some (w17, om, r17) :=
    hMemStmt_seq_eq hw1 hwm he1 (hMemStmt_seq_eq hw1 hw1_lt he2
      (hMemStmt_seq_eq hw1 hw2_lt he3 (hMemStmt_seq_eq hw1 hw3_lt he4
      (hMemStmt_seq_eq hw1 hw4_lt he5 (hMemStmt_seq_eq hw1 hw5_lt he6
      (hMemStmt_seq_eq hw1 hw6_lt he7 (hMemStmt_seq_eq hw1 hw7_lt he8
      (hMemStmt_seq_eq hw1 hw8_lt he9 (hMemStmt_seq_eq hw1 hw9_lt he10
      (hMemStmt_seq_eq hw1 hw10_lt he11 (hMemStmt_seq_eq hw1 hw11_lt he12
      (hMemStmt_seq_eq hw1 hw12_lt he13 (hMemStmt_seq_eq hw1 hw13_lt he14
      (hMemStmt_seq_eq hw1 hw14_lt he15 (hMemStmt_seq_eq hw1 hw15_lt he16
      he17)))))))))))))))
  have hMid_le_ops : hpMid ≤ w17 dvCurOpsPtr :=
    Nat.le_trans (Nat.le_add_right hpMid _) h17_ops_lo
  have hInit_le_ops : hpInit ≤ w17 dvCurOpsPtr := Nat.le_trans hInit_le_mid hMid_le_ops
  have hOps_le_hp : w17 dvCurOpsPtr ≤ w17 dvHeap :=
    Nat.le_trans (Nat.le_add_right _ _) h17_hp_lo
  have hMid_le_hp : hpMid ≤ w17 dvHeap := Nat.le_trans hMid_le_ops hOps_le_hp
  have hfr017 : ∀ x, 32 ≤ x → x ∉ buildToLaneClobs →
      (x < hpInit ∨ w17 dvHeap ≤ x) → w17 x = wm x := fun x hx hnot hrg =>
    (hf17 x hx (sht_notMem_app_r hnot)
      (sht_rg_widen hrg hInit_le_mid (Nat.le_refl _))).trans
      (hfr016 x hx (sht_notMem_app_l hnot)
        (sht_rg_widen hrg (Nat.le_refl _) hMid_le_hp))
  obtain ⟨gn1, gn2, gn3, gn4, gn5, gn6⟩ := sht_btl_geom_notIn
  have h17_geom : SymGraphGeomMem w17 cf' b' hpLo hpInit :=
    sht_symGraphGeomMem_frame hSGeom
      ⟨hfr017 _ (sht_slot_ge32 rfl) gn1 (Or.inl (sht_lt300 rfl h32_init)),
        hfr017 _ (sht_slot_ge32 rfl) gn2 (Or.inl (sht_lt300 rfl h32_init)),
        hfr017 _ (sht_slot_ge32 rfl) gn3 (Or.inl (sht_lt300 rfl h32_init)),
        hfr017 _ (sht_slot_ge32 rfl) gn4 (Or.inl (sht_lt300 rfl h32_init)),
        hfr017 _ (sht_slot_ge32 rfl) gn5 (Or.inl (sht_lt300 rfl h32_init)),
        hfr017 _ (sht_slot_ge32 rfl) gn6 (Or.inl (sht_lt300 rfl h32_init))⟩
      (fun x hlo hhi => hfr017 x (sht_ge32 (Nat.le_trans h32_lo hlo))
        (sht_notMem_300 sht_btl_lt300 (Nat.le_trans h32_lo hlo)) (Or.inl hhi))
  rcases h17_geom with ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩
  have h17_sym : SymGraphMem w17 cf' b' Cnext hpLo :=
    ⟨g1, g2, g3, g4, g5, g6, Nat.le_trans g7 hInit_le_ops, h17_hp_lo, g8, g9, fun ix ig => by
      let k : Fin (cf'.nX * 2 ^ cf'.G.L) :=
        ⟨ix.val * 2 ^ cf'.G.L + ig.val, sht_mul_add_lt ix.isLt ig.isLt⟩
      have hk := h17_opsArr k
      have heq_pos : cW k = (cf'.eX ix, (finVecEquiv cf'.G.L).symm ig) :=
        canonPosEquiv_apply cf' ix ig
      dsimp only [OpsArrMem] at hk
      rw [heq_pos] at hk
      exact hk⟩
  exact ⟨w17, r17, hev_all, sht_rem_adv1 hb16 hr17', h17_sym,
    Nat.le_trans h32_init hInit_le_ops, by rw [hnp_eq]; exact h17_hp_lo,
    Nat.le_trans hInit_le_ops hOps_le_hp,
    sht_btl_hp_hi hnp_eq h17_ops_hi h17_hp_hi, hfr017⟩

end MemStmtDiag

end Superlinear.CompressionBridge
