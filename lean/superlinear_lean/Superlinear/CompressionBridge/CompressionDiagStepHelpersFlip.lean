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

/-!
# Compression-to-Diag `flatStep_flip` Compiler (`hBuildFlip`, `§4B.3b.1c`)
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

section MemStmtDiag

/-! ##### Private micro-lemmas for `AllSlotsLt`, `maxConst`, framing, and single-step execution -/

private def flpVarsInB : HExpr → Bool
  | .const _ => true
  | .var s => decide (32 ≤ s ∧ s < 294)
  | .bin _ e1 e2 => flpVarsInB e1 && flpVarsInB e2
  | .load e => flpVarsInB e
  | .descr e => flpVarsInB e

private lemma flp_vi {w : ℕ} (h294 : 294 ≤ 2 ^ w) :
    ∀ {e : HExpr}, flpVarsInB e = true → e.VarsIn 32 (2 ^ w)
  | .const _, _ => trivial
  | .var _, h => by
    simp only [flpVarsInB, decide_eq_true_eq] at h
    exact ⟨h.1, lt_of_lt_of_le h.2 h294⟩
  | .bin _ _ _, h => by
    simp only [flpVarsInB, Bool.and_eq_true] at h
    exact ⟨flp_vi h294 h.1, flp_vi h294 h.2⟩
  | .load e, h => flp_vi (e := e) h294 h
  | .descr e, h => flp_vi (e := e) h294 h

private lemma flp_vin {hi s : ℕ} (hhi : 294 ≤ hi) (hs : 32 ≤ s ∧ s < 294) :
    (eV s).VarsIn 32 hi :=
  ⟨hs.1, lt_of_lt_of_le hs.2 hhi⟩

private lemma flp_slt {hi s : ℕ} (hhi : 294 ≤ hi) (hs : s < 294) : s < hi :=
  lt_of_lt_of_le hs hhi

private lemma flp_assign_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w)
    {dst : ℕ} {e : HExpr} (hd : dst < 294) (hsp : e.depth ≤ 32) (hv : flpVarsInB e = true) :
    (hAssign dst e).AllSlotsLt (2 ^ w) :=
  hAssign_allSlotsLt w dst e (lt_of_lt_of_le hd h294) h32 hsp (flp_vi h294 hv)

private lemma flp_store_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w)
    {a v : HExpr} (h1 : a.depth ≤ 32) (h2 : 1 + v.depth ≤ 32)
    (hva : flpVarsInB a = true) (hvv : flpVarsInB v = true) :
    (hStore a v).AllSlotsLt (2 ^ w) :=
  hStore_allSlotsLt w a v h32 h1 h2 (flp_vi h294 hva) (flp_vi h294 hvv)

private lemma flp_not_mem_300 {l : List ℕ} (hl : ∀ y ∈ l, y < 300) {x : ℕ} (hx : 300 ≤ x) :
    x ∉ l := fun h => by have := hl x h; omega

private lemma flp_not_mem_sub {l1 l2 : List ℕ} (hsub : ∀ y ∈ l1, y ∈ l2) {x : ℕ}
    (hx : x ∉ l2) : x ∉ l1 := fun h => hx (hsub x h)

private lemma flp_ne_of_not_mem {l : List ℕ} {d x : ℕ} (hd : d ∈ l) (hx : x ∉ l) : x ≠ d :=
  fun h => hx (h ▸ hd)

private lemma flp_ne_300 {s x : ℕ} (hs : s < 300) (hx : 300 ≤ x) : x ≠ s := by omega

private lemma flp_lt_300 {s x : ℕ} (hs : s < 300) (hx : 300 ≤ x) : s < x := by omega

private lemma flp_512 {w : ℕ} (hw : 9 ≤ w) : 512 ≤ 2 ^ w :=
  le_trans (by decide : 512 ≤ 2 ^ 9) (Nat.pow_le_pow_right (by decide) hw)

private lemma flp_pow_half {w : ℕ} (hw : 9 ≤ w) : 2 ^ w = 2 * 2 ^ (w - 1) := by
  calc 2 ^ w = 2 ^ ((w - 1) + 1) := by congr 1; omega
    _ = 2 * 2 ^ (w - 1) := by rw [pow_succ']

private lemma flp_vin300 {w s : ℕ} (hw : 9 ≤ w) (hs : 32 ≤ s ∧ s < 300) :
    (eV s).VarsIn 32 (2 ^ w) :=
  ⟨hs.1, lt_of_lt_of_le (lt_trans hs.2 (by decide : 300 < 512)) (flp_512 hw)⟩

private lemma flp_sub_le {a b c : ℕ} (h : a - b ≤ c) : a ≤ c + b :=
  Nat.sub_le_iff_le_add.mp h

private lemma flp_sub_of_le {a b c : ℕ} (h : a ≤ c + b) : a - b ≤ c :=
  Nat.sub_le_iff_le_add.mpr h

private lemma flp_rem_step {r0 r1 a b : ℕ} (h0 : a + b ≤ r0) (h1 : r0 - a ≤ r1) : b ≤ r1 := by
  omega

private lemma flp_sub_trans {r0 r1 r2 a b : ℕ} (h1 : r0 - a ≤ r1) (h2 : r1 - b ≤ r2) :
    r0 - (a + b) ≤ r2 := by omega

private lemma flp_sub_mono {r0 r1 a b : ℕ} (h1 : r0 - a ≤ r1) (hab : a ≤ b) :
    r0 - b ≤ r1 := by omega

private lemma flp_rem_take {r a b : ℕ} (h : a + b ≤ r) : a ≤ r :=
  le_trans (Nat.le_add_right a b) h

private lemma flp_ge32 {x : ℕ} (hx : 300 ≤ x) : 32 ≤ x := by omega

private lemma flp_ge_add {a : ℕ} (ha : 300 ≤ a) (b : ℕ) : 300 ≤ a + b :=
  le_trans ha (Nat.le_add_right a b)

private lemma flp_ge_add2 {a : ℕ} (ha : 300 ≤ a) (b c : ℕ) : 300 ≤ a + b + c :=
  flp_ge_add (flp_ge_add ha b) c

private lemma flp_fr_hi {w1 w2 : ℕ → ℕ} {d : ℕ} (hd : d < 300)
    (hf : ∀ a, 32 ≤ a → a ≠ d → w2 a = w1 a) {x : ℕ} (hx : 300 ≤ x) :
    w2 x = w1 x :=
  hf x (flp_ge32 hx) (flp_ne_300 hd hx)

private lemma flp_add_lt_of_le {a d k m : ℕ} (hd : d ≤ k) (h : a + k < m) : a + d < m := by omega

private lemma flp_idx_lt {p k i n d m : ℕ} (hi : i < n) (hd : d < k) (h : p + k * n ≤ m) :
    p + k * i + d < m := by
  have h1 : k * (i + 1) ≤ k * n := Nat.mul_le_mul_left k hi
  rw [Nat.mul_add, Nat.mul_one] at h1
  omega

private lemma flp_idx_lt0 {p k i n m : ℕ} (hi : i < n) (hk : 0 < k) (h : p + k * n ≤ m) :
    p + k * i < m :=
  flp_idx_lt hi hk h

private lemma flp_idx_le_end {p k i n m : ℕ} (hi : i < n) (h : p + k * n ≤ m) :
    p + k * i + k ≤ m := by
  have h1 : k * (i + 1) ≤ k * n := Nat.mul_le_mul_left k hi
  rw [Nat.mul_add, Nat.mul_one] at h1
  omega

private lemma flp_disj_idx {p k i n d q s m : ℕ} (hi : i < n) (hd : d < k) (hm : m ≤ n)
    (h : p + k * n ≤ q ∨ q + s * n ≤ p) :
    p + k * i + d < q ∨ q + s * m ≤ p + k * i + d := by
  rcases h with h | h
  · exact Or.inl (flp_idx_lt hi hd h)
  · exact Or.inr (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left s hm) q)
      (le_trans h (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))

private lemma flp_disj_1 {p i n q s m : ℕ} (hi : i < n) (hm : m ≤ n)
    (h : p + n ≤ q ∨ q + s * n ≤ p) :
    p + i < q ∨ q + s * m ≤ p + i := by
  rcases h with h | h
  · exact Or.inl (lt_of_lt_of_le (Nat.add_lt_add_left hi p) h)
  · exact Or.inr (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left s hm) q)
      (le_trans h (Nat.le_add_right _ _)))

private lemma flp_rg_step {x q s m : ℕ} (h : x < q ∨ q + s * (m + 1) ≤ x) :
    (x < q + s * m ∨ q + s * m + s ≤ x) ∧ (x < q ∨ q + s * m ≤ x) := by
  rw [Nat.mul_add, Nat.mul_one] at h
  exact ⟨by omega, by omega⟩

private lemma flp_sub_succ {n N : ℕ} (hn : 0 < n) (hle : n ≤ N) :
    N - (n - 1) = N - n + 1 := by omega

private lemma flp_sub_lt {n N : ℕ} (hn : 0 < n) (hle : n ≤ N) : N - n < N := by omega

private lemma flp_sub_pred_le {n N : ℕ} (hle : n ≤ N) : n - 1 ≤ N := by omega

private lemma flp_w1 {w : ℕ} (hw : 9 ≤ w) : 1 ≤ w := by omega

private lemma flp_lt_of_half {w n : ℕ} (hw : 9 ≤ w) (h : n < 2 ^ (w - 1)) : n < 2 ^ w := by
  have := flp_pow_half hw; omega

private lemma flp_lt_of_mul3 {a b : ℕ} (h : 3 * a < b) : a < b := by omega

private lemma flp_lt_of_mul2 {a b : ℕ} (h : 2 * a < b) : a < b := by omega

private lemma flp_assoc6 {a b c d e f r : ℕ} (h : a + b + c + d + e + f ≤ r) :
    a + (b + (c + (d + (e + f)))) ≤ r := by omega

private lemma flp_sub6 {r0 r1 r2 r3 r4 r5 r6 a b c d e f tot : ℕ}
    (ht : a + b + c + d + e + f ≤ tot)
    (h1 : r0 - a ≤ r1) (h2 : r1 - b ≤ r2) (h3 : r2 - c ≤ r3)
    (h4 : r3 - d ≤ r4) (h5 : r4 - e ≤ r5) (h6 : r5 - f ≤ r6) :
    r0 - tot ≤ r6 := by omega

private lemma flp_assoc7 {a b c d e f g r : ℕ}
    (h : a + b + c + d + e + f + g ≤ r) :
    a + (b + (c + (d + (e + (f + g))))) ≤ r := by omega

private lemma flp_sub7 {r0 r1 r2 r3 r4 r5 r6 r7 a b c d e f g tot : ℕ}
    (ht : a + b + c + d + e + f + g ≤ tot)
    (h1 : r0 - a ≤ r1) (h2 : r1 - b ≤ r2) (h3 : r2 - c ≤ r3) (h4 : r3 - d ≤ r4)
    (h5 : r4 - e ≤ r5) (h6 : r5 - f ≤ r6) (h7 : r6 - g ≤ r7) :
    r0 - tot ≤ r7 := by omega

private lemma flp_for_cost (c n sc : ℕ) :
    (18 + 24) + (c + 24) + ((n - 0) * (sc + 174) + 36) = 102 + c + n * (sc + 174) := by
  rw [Nat.sub_zero]; omega

private lemma flp_ev_var {w R A : ℕ} {Dc wm : ℕ → ℕ} {s v : ℕ} (h : wm s = v) :
    evalHExpr w R A Dc wm (eV s) = some v := by
  rw [evalHExpr_var, h]

private lemma flp_ev_add_c {w R A : ℕ} {Dc wm : ℕ → ℕ} {s c sv : ℕ}
    (hs : wm s = sv) (hsum : sv + c < 2 ^ w) :
    evalHExpr w R A Dc wm (eAdd (eV s) (eC c)) = some (sv + c) :=
  evalHExpr_add (flp_ev_var hs) (evalHExpr_const (by omega)) hsum

private lemma flp_ev_add_v {w R A : ℕ} {Dc wm : ℕ → ℕ} {s1 s2 v1 v2 : ℕ}
    (h1 : wm s1 = v1) (h2 : wm s2 = v2) (hsum : v1 + v2 < 2 ^ w) :
    evalHExpr w R A Dc wm (eAdd (eV s1) (eV s2)) = some (v1 + v2) :=
  evalHExpr_add (flp_ev_var h1) (flp_ev_var h2) hsum

private lemma flp_ev_add_mul {w R A : ℕ} {Dc wm : ℕ → ℕ} {b c i bv iv : ℕ}
    (hb : wm b = bv) (hi : wm i = iv) (hc : c < 2 ^ w)
    (hiv : iv < 2 ^ (w - 1)) (hsum : bv + c * iv < 2 ^ w) :
    evalHExpr w R A Dc wm (eAdd (eV b) (eMul (eC c) (eV i))) = some (bv + c * iv) :=
  evalHExpr_add (flp_ev_var hb)
    (evalHExpr_mul (evalHExpr_const hc) (flp_ev_var hi) (by omega) hiv) hsum

private lemma flp_assign {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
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
      (om := om) (rem := rem) (by omega) hsp hv hwm hl hev (le_trans hcost hrem)
  exact ⟨wm', rem', hev', by omega, hlt', hval', hfr'⟩

private lemma flp_store {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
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
      (om := om) (rem := rem) (by omega) h1 h2 hv1 hv2 hwm hl1 hl2 he1 he2 (le_trans hcost hrem)
  exact ⟨wm', rem', hev', by omega, hlt', hval', hfr'⟩

private lemma flp_a_const {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    (dst c : ℕ) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ)
    (hwm : ∀ a, wm a < 2 ^ w) (hc : c < 512) (hrem : 42 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eC c)) wm om rem = some (wm', om, rem') ∧
      rem - 42 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = c ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  flp_assign R A u Dc hw dst (eC c) 42 om rem hwm (by simp [HExpr.depth]) trivial trivial
    (evalHExpr_const (lt_of_lt_of_le hc (flp_512 hw))) (by dsimp only [hExprCost]; omega) hrem

private lemma flp_a_var {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    (dst s : ℕ) (hs : 32 ≤ s ∧ s < 300) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hv : wm s = val) (hrem : 48 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eV s)) wm om rem = some (wm', om, rem') ∧
      rem - 48 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  flp_assign R A u Dc hw dst (eV s) 48 om rem hwm (by simp [HExpr.depth])
    (flp_vin300 hw hs) trivial (flp_ev_var hv) (by dsimp only [hExprCost]; omega) hrem

private lemma flp_a_add_c {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    (dst s c : ℕ) (hs : 32 ≤ s ∧ s < 300) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {sv : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hv : wm s = sv) (hsum : sv + c < 2 ^ w) (hrem : 108 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eAdd (eV s) (eC c))) wm om rem =
        some (wm', om, rem') ∧
      rem - 108 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = sv + c ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  flp_assign R A u Dc hw dst (eAdd (eV s) (eC c)) 108 om rem hwm (by simp [HExpr.depth])
    ⟨flp_vin300 hw hs, trivial⟩ ⟨trivial, trivial⟩ (flp_ev_add_c hv hsum)
    (by dsimp only [hExprCost]; omega) hrem

private lemma flp_a_add_v {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    (dst s1 s2 : ℕ) (hs1 : 32 ≤ s1 ∧ s1 < 300) (hs2 : 32 ≤ s2 ∧ s2 < 300)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {v1 v2 : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (h1 : wm s1 = v1) (h2 : wm s2 = v2)
    (hsum : v1 + v2 < 2 ^ w) (hrem : 114 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eAdd (eV s1) (eV s2))) wm om rem =
        some (wm', om, rem') ∧
      rem - 114 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = v1 + v2 ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  flp_assign R A u Dc hw dst (eAdd (eV s1) (eV s2)) 114 om rem hwm (by simp [HExpr.depth])
    ⟨flp_vin300 hw hs1, flp_vin300 hw hs2⟩ ⟨trivial, trivial⟩ (flp_ev_add_v h1 h2 hsum)
    (by dsimp only [hExprCost]; omega) hrem

private lemma flp_a_add_mul {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    (dst b c i : ℕ) (hb : 32 ≤ b ∧ b < 300) (hi : 32 ≤ i ∧ i < 300) (hc : c < 512)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {bv iv : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hbv : wm b = bv) (hiv : wm i = iv)
    (hih : iv < 2 ^ (w - 1)) (hsum : bv + c * iv < 2 ^ w) (hrem : 66 * w + 204 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eAdd (eV b) (eMul (eC c) (eV i)))) wm om rem =
        some (wm', om, rem') ∧
      rem - (66 * w + 204) ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = bv + c * iv ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  flp_assign R A u Dc hw dst (eAdd (eV b) (eMul (eC c) (eV i))) (66 * w + 204) om rem hwm
    (by simp [HExpr.depth]) ⟨flp_vin300 hw hb, ⟨trivial, flp_vin300 hw hi⟩⟩
    ⟨trivial, ⟨trivial, trivial⟩⟩
    (flp_ev_add_mul hbv hiv (lt_of_lt_of_le hc (flp_512 hw)) hih hsum)
    (by dsimp only [hExprCost]; omega) hrem

private lemma flp_a_load_v {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    (dst s : ℕ) (hs : 32 ≤ s ∧ s < 300) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {addr val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hv : wm s = addr) (h32 : 32 ≤ addr) (hmem : wm addr = val)
    (hrem : 78 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eLoad (eV s))) wm om rem = some (wm', om, rem') ∧
      rem - 78 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  flp_assign R A u Dc hw dst (eLoad (eV s)) 78 om rem hwm (by simp [HExpr.depth])
    (flp_vin300 hw hs) ⟨trivial, addr, flp_ev_var hv, h32⟩
    ((evalHExpr_load (flp_ev_var hv)).trans (congrArg some hmem))
    (by dsimp only [hExprCost]; omega) hrem

private lemma flp_a_load_add_c {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    (dst s c : ℕ) (hs : 32 ≤ s ∧ s < 300) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {sv val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hv : wm s = sv) (h32 : 32 ≤ sv) (hsum : sv + c < 2 ^ w)
    (hmem : wm (sv + c) = val) (hrem : 138 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eLoad (eAdd (eV s) (eC c)))) wm om rem =
        some (wm', om, rem') ∧
      rem - 138 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  have ha := flp_ev_add_c (R := R) (A := A) (Dc := Dc) hv hsum
  flp_assign R A u Dc hw dst (eLoad (eAdd (eV s) (eC c))) 138 om rem hwm (by simp [HExpr.depth])
    ⟨flp_vin300 hw hs, trivial⟩
    ⟨⟨trivial, trivial⟩, sv + c, ha, le_trans h32 (Nat.le_add_right _ _)⟩
    ((evalHExpr_load ha).trans (congrArg some hmem))
    (by dsimp only [hExprCost]; omega) hrem

private lemma flp_a_load_add_mul {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    (dst b c i : ℕ) (hb : 32 ≤ b ∧ b < 300) (hi : 32 ≤ i ∧ i < 300) (hc : c < 512)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {bv iv val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hbv : wm b = bv) (hiv : wm i = iv) (hih : iv < 2 ^ (w - 1))
    (h32 : 32 ≤ bv) (hsum : bv + c * iv < 2 ^ w) (hmem : wm (bv + c * iv) = val)
    (hrem : 66 * w + 234 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eLoad (eAdd (eV b) (eMul (eC c) (eV i))))) wm om rem =
        some (wm', om, rem') ∧
      rem - (66 * w + 234) ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  have ha := flp_ev_add_mul (R := R) (A := A) (Dc := Dc) hbv hiv
    (lt_of_lt_of_le hc (flp_512 hw)) hih hsum
  flp_assign R A u Dc hw dst (eLoad (eAdd (eV b) (eMul (eC c) (eV i)))) (66 * w + 234) om rem hwm
    (by simp [HExpr.depth]) ⟨flp_vin300 hw hb, ⟨trivial, flp_vin300 hw hi⟩⟩
    ⟨⟨trivial, ⟨trivial, trivial⟩⟩, bv + c * iv, ha, le_trans h32 (Nat.le_add_right _ _)⟩
    ((evalHExpr_load ha).trans (congrArg some hmem))
    (by dsimp only [hExprCost]; omega) hrem

private lemma flp_s_add_vv {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    (s1 s2 sv : ℕ) (hs1 : 32 ≤ s1 ∧ s1 < 300) (hs2 : 32 ≤ s2 ∧ s2 < 300)
    (hsv : 32 ≤ sv ∧ sv < 300) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {v1 v2 val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (h1 : wm s1 = v1) (h2 : wm s2 = v2) (hsum : v1 + v2 < 2 ^ w)
    (hval : wm sv = val) (hrem : 144 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hStore (eAdd (eV s1) (eV s2)) (eV sv)) wm om rem =
        some (wm', om, rem') ∧
      rem - 144 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' (v1 + v2) = val ∧
      (∀ a, 32 ≤ a → a ≠ v1 + v2 → wm' a = wm a) :=
  flp_store R A u Dc hw (eAdd (eV s1) (eV s2)) (eV sv) 144 om rem hwm
    (by simp [HExpr.depth]) (by simp [HExpr.depth])
    ⟨flp_vin300 hw hs1, flp_vin300 hw hs2⟩ (flp_vin300 hw hsv)
    ⟨trivial, trivial⟩ trivial (flp_ev_add_v h1 h2 hsum) (flp_ev_var hval)
    (by dsimp only [hExprCost]; omega) hrem

private lemma flp_s_add_mul_v {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    (b c i sv : ℕ) (hb : 32 ≤ b ∧ b < 300) (hi : 32 ≤ i ∧ i < 300) (hsv : 32 ≤ sv ∧ sv < 300)
    (hc : c < 512) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {bv iv val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hbv : wm b = bv) (hiv : wm i = iv) (hih : iv < 2 ^ (w - 1))
    (hsum : bv + c * iv < 2 ^ w) (hval : wm sv = val) (hrem : 66 * w + 234 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hStore (eAdd (eV b) (eMul (eC c) (eV i))) (eV sv)) wm om rem =
        some (wm', om, rem') ∧
      rem - (66 * w + 234) ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' (bv + c * iv) = val ∧
      (∀ a, 32 ≤ a → a ≠ bv + c * iv → wm' a = wm a) :=
  flp_store R A u Dc hw (eAdd (eV b) (eMul (eC c) (eV i))) (eV sv) (66 * w + 234) om rem hwm
    (by simp [HExpr.depth]) (by simp [HExpr.depth])
    ⟨flp_vin300 hw hb, ⟨trivial, flp_vin300 hw hi⟩⟩ (flp_vin300 hw hsv)
    ⟨trivial, ⟨trivial, trivial⟩⟩ trivial
    (flp_ev_add_mul hbv hiv (lt_of_lt_of_le hc (flp_512 hw)) hih hsum) (flp_ev_var hval)
    (by dsimp only [hExprCost]; omega) hrem

private lemma flp_s_add_mul_c_v {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    (b c i d sv : ℕ) (hb : 32 ≤ b ∧ b < 300) (hi : 32 ≤ i ∧ i < 300) (hsv : 32 ≤ sv ∧ sv < 300)
    (hc : c < 512) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {bv iv val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hbv : wm b = bv) (hiv : wm i = iv) (hih : iv < 2 ^ (w - 1))
    (hsum : bv + c * iv + d < 2 ^ w) (hval : wm sv = val) (hrem : 66 * w + 294 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (hStore (eAdd (eAdd (eV b) (eMul (eC c) (eV i))) (eC d)) (eV sv)) wm om rem =
        some (wm', om, rem') ∧
      rem - (66 * w + 294) ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' (bv + c * iv + d) = val ∧
      (∀ a, 32 ≤ a → a ≠ bv + c * iv + d → wm' a = wm a) :=
  flp_store R A u Dc hw (eAdd (eAdd (eV b) (eMul (eC c) (eV i))) (eC d)) (eV sv)
    (66 * w + 294) om rem hwm (by simp [HExpr.depth]) (by simp [HExpr.depth])
    ⟨⟨flp_vin300 hw hb, ⟨trivial, flp_vin300 hw hi⟩⟩, trivial⟩ (flp_vin300 hw hsv)
    ⟨⟨trivial, ⟨trivial, trivial⟩⟩, trivial⟩ trivial
    (evalHExpr_add (flp_ev_add_mul hbv hiv (lt_of_lt_of_le hc (flp_512 hw)) hih (by omega))
      (evalHExpr_const (by omega)) hsum)
    (flp_ev_var hval) (by dsimp only [hExprCost]; omega) hrem

private lemma flp_ifz_load_add_vv {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    (s1 s2 : ℕ) (sT sE : MemStmt) (hs1 : 32 ≤ s1 ∧ s1 < 300) (hs2 : 32 ≤ s2 ∧ s2 < 300)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {v1 v2 val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (h1 : wm s1 = v1) (h2 : wm s2 = v2) (h32 : 32 ≤ v1)
    (hsum : v1 + v2 < 2 ^ w) (hmem : wm (v1 + v2) = val) (hrem : 144 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hIfZero (eLoad (eAdd (eV s1) (eV s2))) sT sE) wm om rem =
        evalMemStmt w R A u Dc (if val = 0 then sT else sE) wm' om rem' ∧
      rem - 144 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ (∀ a, 32 ≤ a → wm' a = wm a) := by
  have ha := flp_ev_add_v (R := R) (A := A) (Dc := Dc) h1 h2 hsum
  obtain ⟨wm', rem', he, hr, hlt, hfr⟩ := hRun_hIfZero (R := R) (A := A) (u := u) (Dc := Dc)
    (e := eLoad (eAdd (eV s1) (eV s2))) (sThen := sT) (sElse := sE) (om := om) (rem := rem)
    (by omega) (by simp [HExpr.depth]) ⟨flp_vin300 hw hs1, flp_vin300 hw hs2⟩ hwm
    ⟨⟨trivial, trivial⟩, v1 + v2, ha, le_trans h32 (Nat.le_add_right _ _)⟩
    ((evalHExpr_load ha).trans (congrArg some hmem)) (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, hlt, hfr⟩

private lemma flp_store_pair_v {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    (p s0 s1 : ℕ) (hp : 32 ≤ p ∧ p < 300) (hs0 : 32 ≤ s0 ∧ s0 < 300) (hs1 : 32 ≤ s1 ∧ s1 < 300)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {ptr x0 x1 : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hptr300 : 300 ≤ ptr) (hptr_w : ptr + 1 < 2 ^ w)
    (hpv : wm p = ptr) (h0v : wm s0 = x0) (h1v : wm s1 = x1) (hrem : 216 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hStorePair (eV p) (eV s0) (eV s1)) wm om rem =
        some (wm', om, rem') ∧
      rem - 216 ≤ rem' ∧ wm' ptr = x0 ∧ wm' (ptr + 1) = x1 ∧
      (∀ x, 32 ≤ x → (x < ptr ∨ ptr + 2 ≤ x) → wm' x = wm x) := by
  obtain ⟨wm', rem', he, hr, a0, a1, hf⟩ := evalMemStmt_hStorePair
    (R := R) (A := A) (u := u) (Dc := Dc) (pE := eV p) (v0 := eV s0) (v1 := eV s1)
    (om := om) (rem := rem) (by omega) (by simp [HExpr.depth]) (by simp [HExpr.depth])
    (by simp [HExpr.depth]) (flp_vin300 hw hp) (flp_vin300 hw hs0) (flp_vin300 hw hs1)
    hwm (by omega) hptr_w trivial trivial (fun _ _ => trivial)
    (flp_ev_var hpv) (flp_ev_var h0v)
    (fun w' hw' => flp_ev_var ((hw' s1 hs1.1 (by omega)).trans h1v))
    (fun w' hw' => ⟨trivial, flp_ev_var ((hw' p hp.1 (by omega)).trans hpv)⟩)
    (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, a0, a1, hf⟩

private lemma flp_store_triple_v {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    (p s0 s1 s2 : ℕ) (hp : 32 ≤ p ∧ p < 300) (hs0 : 32 ≤ s0 ∧ s0 < 300)
    (hs1 : 32 ≤ s1 ∧ s1 < 300) (hs2 : 32 ≤ s2 ∧ s2 < 300)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {ptr x0 x1 x2 : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hptr300 : 300 ≤ ptr) (hptr_w : ptr + 2 < 2 ^ w)
    (hpv : wm p = ptr) (h0v : wm s0 = x0) (h1v : wm s1 = x1) (h2v : wm s2 = x2)
    (hrem : 354 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hStoreTriple (eV p) (eV s0) (eV s1) (eV s2)) wm om rem =
        some (wm', om, rem') ∧
      rem - 354 ≤ rem' ∧ wm' ptr = x0 ∧ wm' (ptr + 1) = x1 ∧ wm' (ptr + 2) = x2 ∧
      (∀ x, 32 ≤ x → (x < ptr ∨ ptr + 3 ≤ x) → wm' x = wm x) := by
  obtain ⟨wm', rem', he, hr, a0, a1, a2, hf⟩ := evalMemStmt_hStoreTriple
    (R := R) (A := A) (u := u) (Dc := Dc) (pE := eV p) (v0 := eV s0) (v1 := eV s1) (v2 := eV s2)
    (om := om) (rem := rem) (by omega) (by simp [HExpr.depth]) (by simp [HExpr.depth])
    (by simp [HExpr.depth]) (by simp [HExpr.depth])
    (flp_vin300 hw hp) (flp_vin300 hw hs0) (flp_vin300 hw hs1) (flp_vin300 hw hs2)
    hwm (by omega) hptr_w trivial trivial (fun _ _ => trivial) (fun _ _ => trivial)
    (flp_ev_var hpv) (flp_ev_var h0v)
    (fun w' hw' => flp_ev_var ((hw' s1 hs1.1 (by omega)).trans h1v))
    (fun w' hw' => flp_ev_var ((hw' s2 hs2.1 (Or.inl (by omega))).trans h2v))
    (fun w' hw' => ⟨trivial, flp_ev_var ((hw' p hp.1 (Or.inl (by omega))).trans hpv)⟩)
    (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, a0, a1, a2, hf⟩

private lemma flp_assign_mc {Bnd dst k : ℕ} {e : HExpr} (hk : e.maxConst ≤ k) (hB : k < Bnd) :
    (hAssign dst e).maxConst < Bnd := by
  rw [hAssign_maxConst]; exact lt_of_le_of_lt hk hB

private lemma flp_store_mc {Bnd k : ℕ} {a v : HExpr}
    (ha : a.maxConst ≤ k) (hv : v.maxConst ≤ k) (hB : k < Bnd) :
    (hStore a v).maxConst < Bnd := by
  rw [hStore_maxConst]; exact max_lt (lt_of_le_of_lt ha hB) (lt_of_le_of_lt hv hB)

private lemma flp_getElem_congr {l1 l2 : List ℕ} (h : l1 = l2) {r : ℕ} (hr : r < l1.length) :
    l1[r]'hr = l2[r]'(h ▸ hr) := by
  subst h; rfl

def hFlipFilterAppend (slotPtrE degE : HExpr) (wantRev : Bool) : MemStmt :=
  mSeqList
    [ hAssign dvTmpC slotPtrE,
      hForRange dvI dvIBnd (eC 0) degE
        (mSeqList
          [ hAssign dvTmp1 (eLoad (eAdd (eV dvTmpC) (eMul (eC 2) (eV dvI)))),
            hIfZero (eLoad (eAdd (eV dvCurOps2) (eV dvTmp1)))
              (if wantRev then .nop else
                mSeqList
                  [ hStore (eAdd (eV dvHeap) (eV dvAcc1)) (eV dvTmp1),
                    hAssign dvAcc1 (eAdd (eV dvAcc1) (eC 1)) ])
              (if wantRev then
                mSeqList
                  [ hStore (eAdd (eV dvHeap) (eV dvAcc1)) (eV dvTmp1),
                    hAssign dvAcc1 (eAdd (eV dvAcc1) (eC 1)) ]
              else .nop) ]) ]

lemma hFlipFilterAppend_allSlotsLt (w : ℕ) (sE dE : HExpr) (wantRev : Bool)
    (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w) (hsD : sE.depth ≤ 32) (hdD : dE.depth ≤ 32)
    (hsV : sE.VarsIn 32 (2 ^ w)) (hdV : dE.VarsIn 32 (2 ^ w)) :
    (hFlipFilterAppend sE dE wantRev).AllSlotsLt (2 ^ w) := by
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact hAssign_allSlotsLt w dvTmpC _ (flp_slt h294 (by decide)) h32 hsD hsV
  · refine hForRange_allSlotsLt w dvI dvIBnd _ _ _ h32
      (flp_vin h294 (by decide)) (flp_slt h294 (by decide))
      (by decide) hdD trivial hdV ?_
    refine hAllSlotsLt_mSeqList _ fun t ht => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact flp_assign_slt h32 h294 (by decide) (by decide) (by decide)
    · have hpush : (mSeqList [hStore (eAdd (eV dvHeap) (eV dvAcc1)) (eV dvTmp1),
          hAssign dvAcc1 (eAdd (eV dvAcc1) (eC 1))]).AllSlotsLt (2 ^ w) := by
        refine hAllSlotsLt_mSeqList _ fun z hz => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact flp_store_slt h32 h294 (by decide) (by decide) (by decide) (by decide)
        · exact flp_assign_slt h32 h294 (by decide) (by decide) (by decide)
      refine hIfZero_allSlotsLt w _ _ _ h32 (by decide) (flp_vi h294 (by decide)) ?_ ?_
      · cases wantRev <;> [exact hpush; exact trivial]
      · cases wantRev <;> [exact trivial; exact hpush]

lemma hFlipFilterAppend_maxConst {Bnd : ℕ} {sE dE : HExpr} {wantRev : Bool}
    (h2 : 2 < Bnd) (hs : sE.maxConst < Bnd) (hd : dE.maxConst < Bnd) :
    (hFlipFilterAppend sE dE wantRev).maxConst < Bnd := by
  refine mSeqList_maxConst_lt _ (by omega) fun s hs' => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
  rcases hs' with rfl | rfl
  · rw [hAssign_maxConst]; exact hs
  · rw [hForRange_maxConst]
    refine max_lt (by simp [HExpr.maxConst]; omega) (max_lt hd (max_lt (by omega) ?_))
    refine mSeqList_maxConst_lt _ (by omega) fun t ht => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact flp_assign_mc (k := 2) (by decide) h2
    · rw [hIfZero_maxConst]
      have hpush : (mSeqList [hStore (eAdd (eV dvHeap) (eV dvAcc1)) (eV dvTmp1),
          hAssign dvAcc1 (eAdd (eV dvAcc1) (eC 1))]).maxConst < Bnd := by
        refine mSeqList_maxConst_lt _ (by omega) fun z hz => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact flp_store_mc (k := 0) (by decide) (by decide) (by omega)
        · exact flp_assign_mc (k := 1) (by decide) (by omega)
      refine max_lt (by simp [HExpr.maxConst]; omega) (max_lt ?_ ?_)
      · cases wantRev
        · exact hpush
        · simp [MemStmt.maxConst]; omega
      · cases wantRev
        · simp [MemStmt.maxConst]; omega
        · exact hpush

private lemma flp_filterBody_noStoreOut (wantRev : Bool) :
    (mSeqList
      [ hAssign dvTmp1 (eLoad (eAdd (eV dvTmpC) (eMul (eC 2) (eV dvI)))),
        hIfZero (eLoad (eAdd (eV dvCurOps2) (eV dvTmp1)))
          (if wantRev then .nop else
            mSeqList
              [ hStore (eAdd (eV dvHeap) (eV dvAcc1)) (eV dvTmp1),
                hAssign dvAcc1 (eAdd (eV dvAcc1) (eC 1)) ])
          (if wantRev then
            mSeqList
              [ hStore (eAdd (eV dvHeap) (eV dvAcc1)) (eV dvTmp1),
                hAssign dvAcc1 (eAdd (eV dvAcc1) (eC 1)) ]
          else .nop) ]).NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun t ht => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact hAssign_noStoreOut _ _
  · have hpush : (mSeqList [hStore (eAdd (eV dvHeap) (eV dvAcc1)) (eV dvTmp1),
        hAssign dvAcc1 (eAdd (eV dvAcc1) (eC 1))]).NoStoreOut = true := by
      refine MemStmt.noStoreOut_mSeqList _ fun z hz => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> [exact hStore_noStoreOut _ _; exact hAssign_noStoreOut _ _]
    refine hIfZero_noStoreOut _ ?_ ?_
    · cases wantRev <;> [exact hpush; rfl]
    · cases wantRev <;> [rfl; exact hpush]

lemma hFlipFilterAppend_noStoreOut (sE dE : HExpr) (wantRev : Bool) :
    (hFlipFilterAppend sE dE wantRev).NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact hAssign_noStoreOut _ _
  · exact hForRange_noStoreOut _ _ _ _ (flp_filterBody_noStoreOut wantRev)

def flipFilterStepCost (w : ℕ) : ℕ := 100 * w + 1000

def flipFilterClobs : List ℕ := [dvTmpC, dvI, dvIBnd, dvTmp1, dvAcc1]

lemma evalMemStmt_hFlipFilterAppend {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (sE dE : HExpr) (wantRev : Bool) (hsD : sE.depth ≤ 32) (hdD : dE.depth ≤ 32)
    (hsV : sE.VarsIn 32 (2 ^ w)) (hdV : dE.VarsIn 32 (2 ^ w))
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (slotPtr deg revArrPtr listPtr cnt0 : ℕ)
    (eIdxFn : Fin deg → ℕ) (revFn : Fin deg → Bool)
    (hSlots : ∀ k : Fin deg, wm (slotPtr + 2 * k.val) = eIdxFn k)
    (hRev : ∀ k : Fin deg, wm (revArrPtr + eIdxFn k) = 0 ↔ revFn k = false)
    (hRev_w : ∀ k : Fin deg, revArrPtr + eIdxFn k < 2 ^ w)
    (h32_slot : 0 < deg → 300 ≤ slotPtr) (hSlot_w : 0 < deg → slotPtr + 2 * deg < 2 ^ w)
    (h32_rev : 0 < deg → 300 ≤ revArrPtr)
    (h32_list : 0 < deg → 300 ≤ listPtr)
    (hList_w : listPtr + cnt0 + deg < 2 ^ w)
    (hSlotDisj : 0 < deg → slotPtr + 2 * deg ≤ listPtr + cnt0 ∨ listPtr + cnt0 + deg ≤ slotPtr)
    (hRevDisj : ∀ k : Fin deg, revArrPtr + eIdxFn k < listPtr + cnt0 ∨
      listPtr + cnt0 + deg ≤ revArrPtr + eIdxFn k)
    (hDeg_w : deg < 2 ^ (w - 1))
    (hHp : wm dvHeap = listPtr) (hCO2 : wm dvCurOps2 = revArrPtr) (hAcc : wm dvAcc1 = cnt0)
    (hsL : sE.LoadsGe 32 w R A Dc wm ∧ evalHExpr w R A Dc wm sE = some slotPtr)
    (hdL : ∀ wm', (∀ a, 32 ≤ a → a ≠ dvTmpC → a ≠ dvI → wm' a = wm a) →
      dE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' dE = some deg)
    {rem : ℕ} (hrem : 400 + hExprCost w sE + hExprCost w dE +
      deg * flipFilterStepCost w ≤ rem) :
    let appList : List ℕ := (List.finRange deg).filterMap fun k =>
      if revFn k == wantRev then some (eIdxFn k) else none
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hFlipFilterAppend sE dE wantRev) wm om rem = some (wm', om, rem') ∧
      rem - (400 + hExprCost w sE + hExprCost w dE + deg * flipFilterStepCost w) ≤ rem' ∧
      wm' dvAcc1 = cnt0 + appList.length ∧
      (∀ r : Fin appList.length, wm' (listPtr + cnt0 + r.val) = appList[r.val]'r.isLt) ∧
      (∀ x, 32 ≤ x → x ∉ flipFilterClobs →
        (x < listPtr + cnt0 ∨ listPtr + cnt0 + appList.length ≤ x) → wm' x = wm x) := by
  intro appList
  have hw1 : 1 ≤ w := by omega
  have hp_pow : 2 ^ w = 2 * 2 ^ (w - 1) := flp_pow_half hw
  have hstep_le : 66 * w + 630 + 174 ≤ flipFilterStepCost w := by
    dsimp only [flipFilterStepCost]; omega
  have hmul_le : deg * (66 * w + 630 + 174) ≤ deg * flipFilterStepCost w :=
    Nat.mul_le_mul_left deg hstep_le
  obtain ⟨wm1, rem1, hev1, hrem1, hwm1_lt, hv1, hfr1⟩ :=
    flp_assign R A u Dc hw dvTmpC sE (hExprCost w sE + 24) om rem hwm hsD hsV
      hsL.1 hsL.2 le_rfl (by omega)
  have hdL1 : ∀ wm', (∀ a, 32 ≤ a → a ≠ dvI → wm' a = wm1 a) →
      dE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' dE = some deg :=
    fun wm' hw' => hdL wm' fun a ha htc hi => (hw' a ha hi).trans (hfr1 a ha htc)
  let pref : ℕ → List ℕ := fun m => ((List.finRange deg).take m).filterMap fun k =>
    if revFn k == wantRev then some (eIdxFn k) else none
  have hpref_len : ∀ m, (pref m).length ≤ m := fun m =>
    le_trans (List.length_filterMap_le _ _) (by simp [List.length_take])
  let pushStmt := mSeqList
    [ hStore (eAdd (eV dvHeap) (eV dvAcc1)) (eV dvTmp1),
      hAssign dvAcc1 (eAdd (eV dvAcc1) (eC 1)) ]
  let stepBody := mSeqList
    [ hAssign dvTmp1 (eLoad (eAdd (eV dvTmpC) (eMul (eC 2) (eV dvI)))),
      hIfZero (eLoad (eAdd (eV dvCurOps2) (eV dvTmp1)))
        (if wantRev then .nop else pushStmt)
        (if wantRev then pushStmt else .nop) ]
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun n w0 =>
    n ≤ deg ∧ w0 dvIBnd = deg ∧ w0 dvI = deg - n ∧
    w0 dvTmpC = slotPtr ∧ w0 dvHeap = listPtr ∧ w0 dvCurOps2 = revArrPtr ∧
    w0 dvAcc1 = cnt0 + (pref (deg - n)).length ∧
    (∀ r (hr : r < (pref (deg - n)).length),
      w0 (listPtr + cnt0 + r) = (pref (deg - n))[r]'hr) ∧
    (∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd, dvTmp1, dvAcc1] →
      (x < listPtr + cnt0 ∨ listPtr + cnt0 + (pref (deg - n)).length ≤ x) → w0 x = wm1 x)
  have hfr_inv : ∀ n w1 w2, (∀ x, 32 ≤ x → w1 x = w2 x) → Inv n w1 → Inv n w2 := by
    intro n w1 w2 heq ⟨hn, hb, hi, htc, hhp, hco, hacc, hr, hk⟩
    exact ⟨hn, (heq dvIBnd (by decide)).symm.trans hb,
      (heq dvI (by decide)).symm.trans hi,
      (heq dvTmpC (by decide)).symm.trans htc,
      (heq dvHeap (by decide)).symm.trans hhp,
      (heq dvCurOps2 (by decide)).symm.trans hco,
      (heq dvAcc1 (by decide)).symm.trans hacc,
      fun r hrl => (heq _ (by
        have := hpref_len (deg - n)
        have := h32_list (by omega); omega)).symm.trans (hr r hrl),
      fun x hx hnot hrg => (heq x hx).symm.trans (hk x hx hnot hrg)⟩
  have hloop_lt300 : ∀ y ∈ [dvI, dvIBnd, dvTmp1, dvAcc1], y < 300 := by decide
  obtain ⟨wm2, om2, rem2, hev2, hrem2, hInv2⟩ := evalMemStmt_hForRange_run (u := u) hw1
    dvI dvIBnd (flp_vin300 hw (by decide)) (flp_vin300 hw (by decide)) (by decide)
    (eC 0) dE stepBody (66 * w + 630) (by decide) hdD trivial hdV wm1 om rem1 0 deg
    hwm1_lt trivial (evalHExpr_const (Nat.two_pow_pos w)) hdL1 (Nat.zero_le _) (by omega)
    Inv hfr_inv
    (fun w0 hw0 => by
      have hp0 : pref (deg - (deg - 0)) = [] := by simp [pref]
      refine ⟨Nat.sub_le _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hw0 dvIBnd (by decide), Function.update_self]
      · rw [hw0 dvI (by decide), Function.update_of_ne (by decide), Function.update_self]; omega
      · rw [hw0 dvTmpC (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), hv1]
      · rw [hw0 dvHeap (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), hfr1 dvHeap (by decide) (by decide), hHp]
      · rw [hw0 dvCurOps2 (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), hfr1 dvCurOps2 (by decide) (by decide), hCO2]
      · rw [hw0 dvAcc1 (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), hfr1 dvAcc1 (by decide) (by decide), hAcc, hp0]
        simp
      · intro r hrl; rw [hp0] at hrl; exact absurd hrl (Nat.not_lt_zero r)
      · intro x hx hnot _
        rw [hw0 x hx, Function.update_of_ne (flp_ne_of_not_mem (by decide) hnot),
          Function.update_of_ne (flp_ne_of_not_mem (by decide) hnot)])
    (fun _ _ ⟨hn, hb, hi, _⟩ => ⟨hb, hi, fun _ => by omega⟩)
    (fun n w0 om0 rem0 hn ⟨hn_le, hb, hi, htc, hhp, hco, hacc, hr, hk⟩ hw0 hrem0 => by
      let m := deg - n
      have hm_lt : m < deg := by omega
      let k : Fin deg := ⟨m, hm_lt⟩
      have hlen_le : (pref m).length ≤ m := hpref_len m
      have hpos : 0 < deg := Nat.zero_lt_of_lt hm_lt
      have h32s := h32_slot hpos
      have hsW := hSlot_w hpos
      have h32r := h32_rev hpos
      have h32l := h32_list hpos
      have h0_i : w0 dvI = m := hi
      have he_slot : w0 (slotPtr + 2 * m) = eIdxFn k := by
        have hrg : slotPtr + 2 * m < listPtr + cnt0 ∨
            listPtr + cnt0 + (pref m).length ≤ slotPtr + 2 * m := by
          rcases hSlotDisj hpos with h | h <;> omega
        rw [hk _ (by omega) (flp_not_mem_300 hloop_lt300 (by omega)) hrg,
          hfr1 _ (by omega) (flp_ne_300 (by decide) (by omega))]
        exact hSlots k
      obtain ⟨w1, r1, hevA, hremA, hw1_lt, hvA, hfrA⟩ :=
        flp_a_load_add_mul R A u Dc hw dvTmp1 dvTmpC 2 dvI (by decide) (by decide) (by decide)
          om0 rem0 hw0 htc h0_i (by omega) (by omega) (by omega) he_slot (by omega)
      have h1_co : w1 dvCurOps2 = revArrPtr := (hfrA dvCurOps2 (by decide) (by decide)).trans hco
      have h1_rev : w1 (revArrPtr + eIdxFn k) = wm (revArrPtr + eIdxFn k) := by
        have hrg : revArrPtr + eIdxFn k < listPtr + cnt0 ∨
            listPtr + cnt0 + (pref m).length ≤ revArrPtr + eIdxFn k := by
          rcases hRevDisj k with h | h <;> omega
        rw [hfrA _ (by omega) (flp_ne_300 (by decide) (by omega)),
          hk _ (by omega) (flp_not_mem_300 hloop_lt300 (by omega)) hrg,
          hfr1 _ (by omega) (flp_ne_300 (by decide) (by omega))]
      obtain ⟨w2, r2, hevB, hremB, hw2_lt, hfrB⟩ :=
        flp_ifz_load_add_vv R A u Dc hw dvCurOps2 dvTmp1
          (if wantRev then .nop else pushStmt) (if wantRev then pushStmt else .nop)
          (by decide) (by decide) om0 r1 hw1_lt h1_co hvA (by omega) (hRev_w k) h1_rev (by omega)
      have htake : (List.finRange deg).take (m + 1) = (List.finRange deg).take m ++ [k] := by
        rw [List.take_succ_eq_append_getElem (by simp [hm_lt]), List.getElem_finRange]
        rfl
      have hpref_succ : pref (m + 1) =
          pref m ++ (if revFn k == wantRev then [eIdxFn k] else []) := by
        dsimp only [pref]
        rw [htake, List.filterMap_append]
        congr 1
        by_cases hmatch : revFn k = wantRev <;> simp [hmatch]
      have hm_eq : deg - (n - 1) = m + 1 := by omega
      by_cases hhit : revFn k = wantRev
      · have heq_b : (if wm (revArrPtr + eIdxFn k) = 0 then
            (if wantRev then .nop else pushStmt) else
            (if wantRev then pushStmt else .nop)) = pushStmt := by
          by_cases hzero : wm (revArrPtr + eIdxFn k) = 0
          · have hwr : wantRev = false := hhit.symm.trans ((hRev k).mp hzero)
            simp [hzero, hwr]
          · have hrt : revFn k = true :=
              Bool.eq_true_of_not_eq_false fun h => hzero ((hRev k).mpr h)
            have hwr : wantRev = true := hhit.symm.trans hrt
            simp [hzero, hwr]
        rw [heq_b] at hevB
        have h2_hp : w2 dvHeap = listPtr :=
          (hfrB dvHeap (by decide)).trans ((hfrA dvHeap (by decide) (by decide)).trans hhp)
        have h2_acc : w2 dvAcc1 = cnt0 + (pref m).length :=
          (hfrB dvAcc1 (by decide)).trans ((hfrA dvAcc1 (by decide) (by decide)).trans hacc)
        have h2_t1 : w2 dvTmp1 = eIdxFn k := (hfrB dvTmp1 (by decide)).trans hvA
        obtain ⟨w3, r3, hev3, hrem3, hw3_lt, hv3, hfr3⟩ :=
          flp_s_add_vv R A u Dc hw dvHeap dvAcc1 dvTmp1 (by decide) (by decide) (by decide)
            om0 r2 hw2_lt h2_hp h2_acc (by omega) h2_t1 (by omega)
        have h3_acc : w3 dvAcc1 = cnt0 + (pref m).length :=
          (hfr3 dvAcc1 (by decide) (by dsimp [dvAcc1]; omega)).trans h2_acc
        obtain ⟨w4, r4, hev4, hrem4, _, hv4, hfr4⟩ :=
          flp_a_add_c R A u Dc hw dvAcc1 dvAcc1 1 (by decide) om0 r3 hw3_lt h3_acc
            (by omega) (by omega)
        have hev_p : evalMemStmt w R A u Dc pushStmt w2 om0 r2 = some (w4, om0, r4) :=
          hMemStmt_seq_eq hw1 hw2_lt hev3 hev4
        have hev_step : evalMemStmt w R A u Dc stepBody w0 om0 rem0 = some (w4, om0, r4) :=
          hMemStmt_seq_eq hw1 hw0 hevA (hevB.trans hev_p)
        have hfr04 : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvAcc1] →
            x ≠ listPtr + (cnt0 + (pref m).length) → w4 x = w0 x := fun x hx hnt hne =>
          (hfr4 x hx (flp_ne_of_not_mem (by decide) hnt)).trans
            ((hfr3 x hx hne).trans ((hfrB x hx).trans
              (hfrA x hx (flp_ne_of_not_mem (by decide) hnt))))
        have hp_app : pref (deg - (n - 1)) = pref m ++ [eIdxFn k] := by
          rw [hm_eq, hpref_succ, hhit]; simp
        have hp_len : (pref (deg - (n - 1))).length = (pref m).length + 1 := by
          rw [hp_app]; simp
        have h4_i : w4 dvI = w0 dvI :=
          hfr04 dvI (by decide) (by decide) (by dsimp [dvI]; omega)
        have h4_b : w4 dvIBnd = w0 dvIBnd :=
          hfr04 dvIBnd (by decide) (by decide) (by dsimp [dvIBnd]; omega)
        refine ⟨w4, om0, r4, hev_step, by omega, h4_i, h4_b,
          by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Function.update_of_ne (by decide), h4_b, hb]
        · rw [Function.update_self, h0_i, hm_eq]
        · rw [Function.update_of_ne (by decide)]
          exact (hfr04 dvTmpC (by decide) (by decide) (by dsimp [dvTmpC]; omega)).trans htc
        · rw [Function.update_of_ne (by decide)]
          exact (hfr04 dvHeap (by decide) (by decide) (by dsimp [dvHeap]; omega)).trans hhp
        · rw [Function.update_of_ne (by decide)]
          exact (hfr04 dvCurOps2 (by decide) (by decide) (by dsimp [dvCurOps2]; omega)).trans hco
        · rw [Function.update_of_ne (by decide), hv4, hp_len]; omega
        · intro r hrl
          rw [Function.update_of_ne (flp_ne_300 (by decide) (by omega)),
            flp_getElem_congr hp_app hrl]
          by_cases hr_lt : r < (pref m).length
          · rw [hfr04 _ (by omega) (flp_not_mem_300 (by decide) (by omega)) (by omega),
              hr r hr_lt, List.getElem_append_left hr_lt]
          · have hreq : r = (pref m).length := by omega
            subst hreq
            rw [hfr4 _ (by omega) (flp_ne_300 (by decide) (by omega)),
              show listPtr + cnt0 + (pref m).length = listPtr + (cnt0 + (pref m).length) by omega,
              hv3, List.getElem_append_right le_rfl]
            simp
        · intro x hx hnot hrg
          rw [Function.update_of_ne (flp_ne_of_not_mem (by decide) hnot)]
          rw [hp_len] at hrg
          exact (hfr04 x hx (flp_not_mem_sub (by decide) hnot) (by omega)).trans
            (hk x hx hnot (hrg.imp id fun h =>
              le_trans (Nat.add_le_add_left (Nat.le_succ _) _) h))
      · have heq_b : (if wm (revArrPtr + eIdxFn k) = 0 then
            (if wantRev then .nop else pushStmt) else
            (if wantRev then pushStmt else .nop)) = .nop := by
          by_cases hzero : wm (revArrPtr + eIdxFn k) = 0
          · have hrf : revFn k = false := (hRev k).mp hzero
            have hwr : wantRev = true := by cases wantRev <;> simp_all
            simp [hzero, hwr]
          · have hrt : revFn k = true :=
              Bool.eq_true_of_not_eq_false fun h => hzero ((hRev k).mpr h)
            have hwr : wantRev = false := by cases wantRev <;> simp_all
            simp [hzero, hwr]
        rw [heq_b] at hevB
        have hnop : evalMemStmt w R A u Dc .nop w2 om0 r2 = some (w2, om0, r2) := by
          rw [evalMemStmt]
        have hev_step : evalMemStmt w R A u Dc stepBody w0 om0 rem0 = some (w2, om0, r2) :=
          hMemStmt_seq_eq hw1 hw0 hevA (hevB.trans hnop)
        have hfr02 : ∀ x, 32 ≤ x → x ≠ dvTmp1 → w2 x = w0 x := fun x hx hne =>
          (hfrB x hx).trans (hfrA x hx hne)
        have hp_same : pref (deg - (n - 1)) = pref m := by
          rw [hm_eq, hpref_succ]
          have hbf : (revFn k == wantRev) = false := beq_false_of_ne hhit
          simp [hbf]
        have h2_i : w2 dvI = w0 dvI := hfr02 dvI (by decide) (by decide)
        have h2_b : w2 dvIBnd = w0 dvIBnd := hfr02 dvIBnd (by decide) (by decide)
        refine ⟨w2, om0, r2, hev_step, by omega, h2_i, h2_b,
          by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Function.update_of_ne (by decide), h2_b, hb]
        · rw [Function.update_self, h0_i, hm_eq]
        · rw [Function.update_of_ne (by decide)]
          exact (hfr02 dvTmpC (by decide) (by decide)).trans htc
        · rw [Function.update_of_ne (by decide)]
          exact (hfr02 dvHeap (by decide) (by decide)).trans hhp
        · rw [Function.update_of_ne (by decide)]
          exact (hfr02 dvCurOps2 (by decide) (by decide)).trans hco
        · rw [Function.update_of_ne (by decide), hp_same]
          exact (hfr02 dvAcc1 (by decide) (by decide)).trans hacc
        · intro r hrl
          rw [Function.update_of_ne (flp_ne_300 (by decide) (by omega)),
            flp_getElem_congr hp_same hrl]
          exact (hfr02 _ (by omega) (flp_ne_300 (by decide) (by omega))).trans
            (hr r (hp_same ▸ hrl))
        · intro x hx hnot hrg
          rw [Function.update_of_ne (flp_ne_of_not_mem (by decide) hnot)]
          rw [hp_same] at hrg
          exact (hfr02 x hx (flp_ne_of_not_mem (by decide) hnot)).trans (hk x hx hnot hrg))
    (by
      change (18 + 24) + (hExprCost w dE + 24) + ((deg - 0) * (66 * w + 630 + 174) + 36) ≤ rem1
      rw [flp_for_cost]; omega)
  have hom2 : om2 = om := evalMemStmt_hForRange_om_eq hw1 (flp_filterBody_noStoreOut wantRev) hev2
  rw [hom2] at hev2
  change rem1 - ((18 + 24) + (hExprCost w dE + 24) +
    ((deg - 0) * (66 * w + 630 + 174) + 36)) ≤ rem2 at hrem2
  rw [flp_for_cost] at hrem2
  have hev_all : evalMemStmt w R A u Dc (hFlipFilterAppend sE dE wantRev) wm om rem =
      some (wm2, om, rem2) := hMemStmt_seq_eq hw1 hwm hev1 hev2
  obtain ⟨_, _, _, _, _, _, h2_acc, h2_r, h2_k⟩ := hInv2
  have hp_eq : pref (deg - 0) = appList := by
    dsimp only [pref, appList]
    rw [Nat.sub_zero, List.take_of_length_le (by rw [List.length_finRange])]
  refine ⟨wm2, rem2, hev_all, by omega, by rw [← hp_eq]; exact h2_acc, ?_, ?_⟩
  · intro r
    have h2' := h2_r r.val (hp_eq.symm ▸ r.isLt)
    exact h2'.trans (flp_getElem_congr hp_eq _)
  · intro x hx hnot hrg
    rw [← hp_eq] at hrg
    exact (h2_k x hx (flp_not_mem_sub (by decide) hnot) hrg).trans
      (hfr1 x hx (flp_ne_of_not_mem (by decide) hnot))

def hBuildFlipSide (hdrReg p0Reg d0Reg p1Reg d1Reg : ℕ) : MemStmt :=
  mSeqList
    [ hAssign dvAcc1 (eC 0),
      hStore (eAdd (eV hdrReg) (eMul (eC 2) (eV dvV))) (eV dvHeap),
      hFlipFilterAppend (eV p0Reg) (eV d0Reg) false,
      hFlipFilterAppend (eV p1Reg) (eV d1Reg) true,
      hStore (eAdd (eAdd (eV hdrReg) (eMul (eC 2) (eV dvV))) (eC 1)) (eV dvAcc1),
      hAssign dvHeap (eAdd (eV dvHeap) (eV dvAcc1)) ]

lemma hBuildFlipSide_allSlotsLt (w : ℕ) (hdrReg p0Reg d0Reg p1Reg d1Reg : ℕ)
    (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w)
    (hh : 32 ≤ hdrReg ∧ hdrReg < 2 ^ w) (hp0 : 32 ≤ p0Reg ∧ p0Reg < 2 ^ w)
    (hd0 : 32 ≤ d0Reg ∧ d0Reg < 2 ^ w) (hp1 : 32 ≤ p1Reg ∧ p1Reg < 2 ^ w)
    (hd1 : 32 ≤ d1Reg ∧ d1Reg < 2 ^ w) :
    (hBuildFlipSide hdrReg p0Reg d0Reg p1Reg d1Reg).AllSlotsLt (2 ^ w) := by
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact flp_assign_slt h32 h294 (by decide) (by decide) (by decide)
  · exact hStore_allSlotsLt w _ _ h32 (by simp [HExpr.depth]) (by simp [HExpr.depth])
      ⟨hh, ⟨trivial, flp_vin h294 (by decide)⟩⟩ (flp_vin h294 (by decide))
  · exact hFlipFilterAppend_allSlotsLt w _ _ false h32 h294
      (by simp [HExpr.depth]) (by simp [HExpr.depth]) hp0 hd0
  · exact hFlipFilterAppend_allSlotsLt w _ _ true h32 h294
      (by simp [HExpr.depth]) (by simp [HExpr.depth]) hp1 hd1
  · exact hStore_allSlotsLt w _ _ h32 (by simp [HExpr.depth]) (by simp [HExpr.depth])
      ⟨⟨hh, ⟨trivial, flp_vin h294 (by decide)⟩⟩, trivial⟩ (flp_vin h294 (by decide))
  · exact flp_assign_slt h32 h294 (by decide) (by decide) (by decide)

lemma hBuildFlipSide_maxConst {Bnd : ℕ} (hdrReg p0Reg d0Reg p1Reg d1Reg : ℕ)
    (h2 : 2 < Bnd) :
    (hBuildFlipSide hdrReg p0Reg d0Reg p1Reg d1Reg).maxConst < Bnd := by
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [hAssign_maxConst, HExpr.maxConst]; omega
  · simp [hStore_maxConst, HExpr.maxConst]; omega
  · exact hFlipFilterAppend_maxConst h2 (by simp [HExpr.maxConst]; omega)
      (by simp [HExpr.maxConst]; omega)
  · exact hFlipFilterAppend_maxConst h2 (by simp [HExpr.maxConst]; omega)
      (by simp [HExpr.maxConst]; omega)
  · simp [hStore_maxConst, HExpr.maxConst]; omega
  · simp [hAssign_maxConst, HExpr.maxConst]; omega

lemma hBuildFlipSide_noStoreOut (hdrReg p0Reg d0Reg p1Reg d1Reg : ℕ) :
    (hBuildFlipSide hdrReg p0Reg d0Reg p1Reg d1Reg).NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hAssign_noStoreOut _ _
  · exact hStore_noStoreOut _ _
  · exact hFlipFilterAppend_noStoreOut _ _ _
  · exact hFlipFilterAppend_noStoreOut _ _ _
  · exact hStore_noStoreOut _ _
  · exact hAssign_noStoreOut _ _

def buildFlipSideCost (maxDeg w : ℕ) : ℕ :=
  1400 + 200 * w + 2 * maxDeg * flipFilterStepCost w

def buildFlipSideClobs : List ℕ :=
  [dvAcc1, dvHeap] ++ flipFilterClobs

lemma evalMemStmt_hBuildFlipSide {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (hdrReg p0Reg d0Reg p1Reg d1Reg : ℕ)
    (hh : 32 ≤ hdrReg ∧ hdrReg < 300) (hp0 : 32 ≤ p0Reg ∧ p0Reg < 300)
    (hd0 : 32 ≤ d0Reg ∧ d0Reg < 300) (hp1 : 32 ≤ p1Reg ∧ p1Reg < 300)
    (hd1 : 32 ≤ d1Reg ∧ d1Reg < 300)
    (hn0 : p0Reg ∉ [dvAcc1, dvHeap, dvTmpC, dvI] ∧ d0Reg ∉ [dvAcc1, dvHeap, dvTmpC, dvI])
    (hn1 : p1Reg ∉ [dvAcc1, dvHeap] ++ flipFilterClobs ∧
      d1Reg ∉ [dvAcc1, dvHeap] ++ flipFilterClobs)
    (hnh : hdrReg ∉ buildFlipSideClobs)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (hdrPtr v numV revArrPtr listPtr p0 deg0 p1 deg1 maxDeg : ℕ)
    (eIdx0 : Fin deg0 → ℕ) (rev0 : Fin deg0 → Bool)
    (eIdx1 : Fin deg1 → ℕ) (rev1 : Fin deg1 → Bool)
    (hSl0 : ∀ k : Fin deg0, wm (p0 + 2 * k.val) = eIdx0 k)
    (hRv0 : ∀ k : Fin deg0, wm (revArrPtr + eIdx0 k) = 0 ↔ rev0 k = false)
    (hRv0_w : ∀ k : Fin deg0, revArrPtr + eIdx0 k < 2 ^ w)
    (hSl1 : ∀ k : Fin deg1, wm (p1 + 2 * k.val) = eIdx1 k)
    (hRv1 : ∀ k : Fin deg1, wm (revArrPtr + eIdx1 k) = 0 ↔ rev1 k = false)
    (hRv1_w : ∀ k : Fin deg1, revArrPtr + eIdx1 k < 2 ^ w)
    (h32_hdr : 300 ≤ hdrPtr) (hHdr_lt : v < numV) (hHdr_w : hdrPtr + 2 * numV < 2 ^ w)
    (h32_p0 : 0 < deg0 → 300 ≤ p0) (hP0_w : 0 < deg0 → p0 + 2 * deg0 < 2 ^ w)
    (h32_p1 : 0 < deg1 → 300 ≤ p1) (hP1_w : 0 < deg1 → p1 + 2 * deg1 < 2 ^ w)
    (h32_rev : 0 < deg0 + deg1 → 300 ≤ revArrPtr)
    (h32_list : 300 ≤ listPtr) (hList_w : listPtr + deg0 + deg1 < 2 ^ w)
    (hHdrDisj0 : 0 < deg0 → hdrPtr + 2 * numV ≤ p0 ∨ p0 + 2 * deg0 ≤ hdrPtr)
    (hHdrDisj1 : 0 < deg1 → hdrPtr + 2 * numV ≤ p1 ∨ p1 + 2 * deg1 ≤ hdrPtr)
    (hHdrDisjRev0 : ∀ k : Fin deg0, revArrPtr + eIdx0 k < hdrPtr ∨
      hdrPtr + 2 * numV ≤ revArrPtr + eIdx0 k)
    (hHdrDisjRev1 : ∀ k : Fin deg1, revArrPtr + eIdx1 k < hdrPtr ∨
      hdrPtr + 2 * numV ≤ revArrPtr + eIdx1 k)
    (hHdrDisjList : hdrPtr + 2 * numV ≤ listPtr)
    (hP0Disj : 0 < deg0 → p0 + 2 * deg0 ≤ listPtr)
    (hP1Disj : 0 < deg1 → p1 + 2 * deg1 ≤ listPtr)
    (hRev0Disj : ∀ k : Fin deg0, revArrPtr + eIdx0 k < listPtr)
    (hRev1Disj : ∀ k : Fin deg1, revArrPtr + eIdx1 k < listPtr)
    (hDeg0_le : deg0 ≤ maxDeg) (hDeg1_le : deg1 ≤ maxDeg)
    (hMaxDeg_half : maxDeg < 2 ^ (w - 1)) (hNumV_half : numV < 2 ^ (w - 1))
    (hHdr : wm hdrReg = hdrPtr) (hV : wm dvV = v)
    (hP0R : wm p0Reg = p0) (hD0R : wm d0Reg = deg0)
    (hP1R : wm p1Reg = p1) (hD1R : wm d1Reg = deg1)
    (hHp : wm dvHeap = listPtr) (hCO2 : wm dvCurOps2 = revArrPtr)
    {rem : ℕ} (hrem : buildFlipSideCost maxDeg w ≤ rem) :
    let app0 := (List.finRange deg0).filterMap fun k =>
      if rev0 k == false then some (eIdx0 k) else none
    let app1 := (List.finRange deg1).filterMap fun k =>
      if rev1 k == true then some (eIdx1 k) else none
    let appAll := app0 ++ app1
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hBuildFlipSide hdrReg p0Reg d0Reg p1Reg d1Reg) wm om rem =
        some (wm', om, rem') ∧
      rem - buildFlipSideCost maxDeg w ≤ rem' ∧
      wm' dvHeap = listPtr + appAll.length ∧
      wm' (hdrPtr + 2 * v) = listPtr ∧
      wm' (hdrPtr + 2 * v + 1) = appAll.length ∧
      (∀ j : Fin appAll.length, wm' (listPtr + j.val) = appAll[j.val]'j.isLt) ∧
      (∀ x, 32 ≤ x → x ∉ buildFlipSideClobs →
        (x < hdrPtr + 2 * v ∨ hdrPtr + 2 * v + 2 ≤ x) →
        (x < listPtr ∨ listPtr + appAll.length ≤ x) → wm' x = wm x) := by
  intro app0 app1 appAll
  have hw1 : 1 ≤ w := by omega
  have hlen0 : app0.length ≤ deg0 := le_trans (List.length_filterMap_le _ _) (by simp)
  have hlen1 : app1.length ≤ deg1 := le_trans (List.length_filterMap_le _ _) (by simp)
  have hlen_all : appAll.length = app0.length + app1.length := List.length_append
  let fc := flipFilterStepCost w
  have hd0_c : deg0 * fc ≤ maxDeg * fc := Nat.mul_le_mul_right fc hDeg0_le
  have hd1_c : deg1 * fc ≤ maxDeg * fc := Nat.mul_le_mul_right fc hDeg1_le
  have hcost_tot : 42 + (66 * w + 234) + (400 + 24 + 24 + deg0 * fc) +
      (400 + 24 + 24 + deg1 * fc) + (66 * w + 294) + 114 ≤ buildFlipSideCost maxDeg w := by
    change 42 + (66 * w + 234) + (400 + 24 + 24 + deg0 * fc) +
      (400 + 24 + 24 + deg1 * fc) + (66 * w + 294) + 114 ≤ 1400 + 200 * w + 2 * maxDeg * fc
    have h2m : 2 * maxDeg * fc = maxDeg * fc + maxDeg * fc := by
      rw [Nat.two_mul, Nat.add_mul]
    omega
  have hb0 := flp_assoc6 (le_trans hcost_tot hrem)
  have hff_lt300 : ∀ y ∈ flipFilterClobs, y < 300 := by decide
  have haff_lt300 : ∀ y ∈ ([dvAcc1] ++ flipFilterClobs), y < 300 := by decide
  have h300_hv : 300 ≤ hdrPtr + 2 * v := flp_ge_add h32_hdr _
  have h300_hv1 : 300 ≤ hdrPtr + 2 * v + 1 := flp_ge_add h300_hv 1
  obtain ⟨w1, r1, hev1, hr1, hw1_lt, hv1, hf1⟩ :=
    flp_a_const R A u Dc hw dvAcc1 0 om rem hwm (by decide) (flp_rem_take hb0)
  have hb1 := flp_rem_step hb0 hr1
  have h1_hdr : w1 hdrReg = hdrPtr :=
    (hf1 hdrReg hh.1 (flp_ne_of_not_mem (by decide) hnh)).trans hHdr
  have h1_v : w1 dvV = v := (hf1 dvV (by decide) (by decide)).trans hV
  have h1_hp : w1 dvHeap = listPtr := (hf1 dvHeap (by decide) (by decide)).trans hHp
  obtain ⟨w2, r2, hev2, hr2, hw2_lt, hv2, hf2⟩ :=
    flp_s_add_mul_v R A u Dc hw hdrReg 2 dvV dvHeap hh (by decide) (by decide) (by decide)
      om r1 hw1_lt h1_hdr h1_v (lt_trans hHdr_lt hNumV_half)
      (flp_idx_lt0 hHdr_lt (by decide) (le_of_lt hHdr_w)) h1_hp (flp_rem_take hb1)
  have hb2 := flp_rem_step hb1 hr2
  have hfr02 : ∀ a, 32 ≤ a → a ≠ dvAcc1 → a ≠ hdrPtr + 2 * v → w2 a = wm a := fun a ha hna hnh0 =>
    (hf2 a ha hnh0).trans (hf1 a ha hna)
  have h2_hp : w2 dvHeap = listPtr :=
    (hfr02 dvHeap (by decide) (by decide) (flp_ne_300 (by decide) h300_hv).symm).trans hHp
  have h2_co : w2 dvCurOps2 = revArrPtr :=
    (hfr02 dvCurOps2 (by decide) (by decide) (flp_ne_300 (by decide) h300_hv).symm).trans hCO2
  have h2_acc : w2 dvAcc1 = 0 :=
    (hf2 dvAcc1 (by decide) (flp_ne_300 (by decide) h300_hv).symm).trans hv1
  have h2_p0 : w2 p0Reg = p0 :=
    (hfr02 p0Reg hp0.1 (flp_ne_of_not_mem (by decide) hn0.1)
      (flp_ne_300 hp0.2 h300_hv).symm).trans hP0R
  have h2_d0 : w2 d0Reg = deg0 :=
    (hfr02 d0Reg hd0.1 (flp_ne_of_not_mem (by decide) hn0.2)
      (flp_ne_300 hd0.2 h300_hv).symm).trans hD0R
  obtain ⟨w3, r3, hev3, hr3, h3_acc, h3_sl, hf3⟩ :=
    evalMemStmt_hFlipFilterAppend (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r2)
      hw (eV p0Reg) (eV d0Reg) false (by simp [HExpr.depth]) (by simp [HExpr.depth])
      (flp_vin300 hw hp0) (flp_vin300 hw hd0) hw2_lt p0 deg0 revArrPtr listPtr 0 eIdx0 rev0
      (fun k => by
        have hk := Nat.zero_lt_of_lt k.isLt
        have h300 := flp_ge_add (h32_p0 hk) (2 * k.val)
        have hne : p0 + 2 * k.val ≠ hdrPtr + 2 * v := by
          rcases hHdrDisj0 hk with h | h
          · exact ne_of_gt (lt_of_lt_of_le (flp_idx_lt0 hHdr_lt (by decide) h)
              (Nat.le_add_right _ _))
          · exact ne_of_lt (lt_of_lt_of_le (flp_idx_lt0 k.isLt (by decide) h)
              (Nat.le_add_right _ _))
        exact (hfr02 _ (flp_ge32 h300) (flp_ne_300 (by decide) h300) hne).trans (hSl0 k))
      (fun k => by
        have h300 := flp_ge_add
          (h32_rev (lt_of_lt_of_le (Nat.zero_lt_of_lt k.isLt) (Nat.le_add_right _ _))) (eIdx0 k)
        have hne : revArrPtr + eIdx0 k ≠ hdrPtr + 2 * v := by
          rcases hHdrDisjRev0 k with h | h
          · exact ne_of_lt (lt_of_lt_of_le h (Nat.le_add_right _ _))
          · exact ne_of_gt (flp_idx_lt0 hHdr_lt (by decide) h)
        rw [hfr02 _ (flp_ge32 h300) (flp_ne_300 (by decide) h300) hne]
        exact hRv0 k)
      hRv0_w h32_p0 hP0_w (fun h => h32_rev (lt_of_lt_of_le h (Nat.le_add_right _ _)))
      (fun _ => h32_list)
      (by rw [Nat.add_zero]; exact lt_of_le_of_lt (Nat.le_add_right _ deg1) hList_w)
      (fun h => Or.inl (by rw [Nat.add_zero]; exact hP0Disj h))
      (fun k => Or.inl (by rw [Nat.add_zero]; exact hRev0Disj k))
      (lt_of_le_of_lt hDeg0_le hMaxDeg_half) h2_hp h2_co h2_acc
      ⟨trivial, flp_ev_var h2_p0⟩
      (fun w' hw' => ⟨trivial, flp_ev_var ((hw' d0Reg hd0.1
        (flp_ne_of_not_mem (by decide) hn0.2)
        (flp_ne_of_not_mem (by decide) hn0.2)).trans h2_d0)⟩)
      (flp_rem_take hb2)
  have hb3 := flp_rem_step hb2 hr3
  rw [Nat.zero_add] at h3_acc
  have hw3_lt := (evalMemStmt_props w R A u Dc hw1 r2 _ w2 om w3 om r3 hev3 hw2_lt).2
  have hfr03 : ∀ a, 32 ≤ a → a ∉ ([dvAcc1] ++ flipFilterClobs) → a ≠ hdrPtr + 2 * v →
      (a < listPtr ∨ listPtr + app0.length ≤ a) → w3 a = wm a := fun a ha hn hnh0 hrg =>
    (hf3 a ha (flp_not_mem_sub (by decide) hn) (by rwa [Nat.add_zero])).trans
      (hfr02 a ha (flp_ne_of_not_mem (by decide) hn) hnh0)
  have h3_hp : w3 dvHeap = listPtr :=
    (hfr03 dvHeap (by decide) (by decide) (flp_ne_300 (by decide) h300_hv).symm
      (Or.inl (flp_lt_300 (by decide) h32_list))).trans hHp
  have h3_co : w3 dvCurOps2 = revArrPtr :=
    (hfr03 dvCurOps2 (by decide) (by decide) (flp_ne_300 (by decide) h300_hv).symm
      (Or.inl (flp_lt_300 (by decide) h32_list))).trans hCO2
  have h3_p1 : w3 p1Reg = p1 :=
    (hfr03 p1Reg hp1.1 (flp_not_mem_sub (by decide) hn1.1) (flp_ne_300 hp1.2 h300_hv).symm
      (Or.inl (flp_lt_300 hp1.2 h32_list))).trans hP1R
  have h3_d1 : w3 d1Reg = deg1 :=
    (hfr03 d1Reg hd1.1 (flp_not_mem_sub (by decide) hn1.2) (flp_ne_300 hd1.2 h300_hv).symm
      (Or.inl (flp_lt_300 hd1.2 h32_list))).trans hD1R
  have hlist1_w : listPtr + app0.length + deg1 < 2 ^ w :=
    lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left hlen0 _) _) hList_w
  obtain ⟨w4, r4, hev4, hr4, h4_acc, h4_sl, hf4⟩ :=
    evalMemStmt_hFlipFilterAppend (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r3)
      hw (eV p1Reg) (eV d1Reg) true (by simp [HExpr.depth]) (by simp [HExpr.depth])
      (flp_vin300 hw hp1) (flp_vin300 hw hd1) hw3_lt p1 deg1 revArrPtr listPtr app0.length
      eIdx1 rev1
      (fun k => by
        have hk := Nat.zero_lt_of_lt k.isLt
        have h300 := flp_ge_add (h32_p1 hk) (2 * k.val)
        have hne : p1 + 2 * k.val ≠ hdrPtr + 2 * v := by
          rcases hHdrDisj1 hk with h | h
          · exact ne_of_gt (lt_of_lt_of_le (flp_idx_lt0 hHdr_lt (by decide) h)
              (Nat.le_add_right _ _))
          · exact ne_of_lt (lt_of_lt_of_le (flp_idx_lt0 k.isLt (by decide) h)
              (Nat.le_add_right _ _))
        exact (hfr03 _ (flp_ge32 h300) (flp_not_mem_300 haff_lt300 h300) hne
          (Or.inl (flp_idx_lt0 k.isLt (by decide) (hP1Disj hk)))).trans (hSl1 k))
      (fun k => by
        have h300 := flp_ge_add
          (h32_rev (lt_of_lt_of_le (Nat.zero_lt_of_lt k.isLt) (Nat.le_add_left _ _))) (eIdx1 k)
        have hne : revArrPtr + eIdx1 k ≠ hdrPtr + 2 * v := by
          rcases hHdrDisjRev1 k with h | h
          · exact ne_of_lt (lt_of_lt_of_le h (Nat.le_add_right _ _))
          · exact ne_of_gt (flp_idx_lt0 hHdr_lt (by decide) h)
        rw [hfr03 _ (flp_ge32 h300) (flp_not_mem_300 haff_lt300 h300) hne (Or.inl (hRev1Disj k))]
        exact hRv1 k)
      hRv1_w h32_p1 hP1_w (fun h => h32_rev (lt_of_lt_of_le h (Nat.le_add_left _ _)))
      (fun _ => h32_list) hlist1_w
      (fun h => Or.inl (le_trans (hP1Disj h) (Nat.le_add_right _ _)))
      (fun k => Or.inl (lt_of_lt_of_le (hRev1Disj k) (Nat.le_add_right _ _)))
      (lt_of_le_of_lt hDeg1_le hMaxDeg_half) h3_hp h3_co h3_acc
      ⟨trivial, flp_ev_var h3_p1⟩
      (fun w' hw' => ⟨trivial, flp_ev_var ((hw' d1Reg hd1.1
        (flp_ne_of_not_mem (by decide) hn1.2)
        (flp_ne_of_not_mem (by decide) hn1.2)).trans h3_d1)⟩)
      (flp_rem_take hb3)
  have hb4 := flp_rem_step hb3 hr4
  have hw4_lt := (evalMemStmt_props w R A u Dc hw1 r3 _ w3 om w4 om r4 hev4 hw3_lt).2
  have hfr04 : ∀ a, 32 ≤ a → a ∉ ([dvAcc1] ++ flipFilterClobs) → a ≠ hdrPtr + 2 * v →
      (a < listPtr ∨ listPtr + appAll.length ≤ a) → w4 a = wm a := fun a ha hn hnh0 hrg => by
    rw [hlen_all] at hrg
    have h4r : a < listPtr + app0.length ∨ listPtr + app0.length + app1.length ≤ a :=
      hrg.imp (fun h => lt_of_lt_of_le h (Nat.le_add_right _ _))
        (fun h => (Nat.add_assoc _ _ _).symm ▸ h)
    have h3r : a < listPtr ∨ listPtr + app0.length ≤ a :=
      hrg.imp id (fun h => le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) h)
    exact (hf4 a ha (flp_not_mem_sub (by decide) hn) h4r).trans (hfr03 a ha hn hnh0 h3r)
  have h4_hdr : w4 hdrReg = hdrPtr :=
    (hfr04 hdrReg hh.1 (flp_not_mem_sub (by decide) hnh) (flp_ne_300 hh.2 h300_hv).symm
      (Or.inl (flp_lt_300 hh.2 h32_list))).trans hHdr
  have h4_v : w4 dvV = v :=
    (hfr04 dvV (by decide) (by decide) (flp_ne_300 (by decide) h300_hv).symm
      (Or.inl (flp_lt_300 (by decide) h32_list))).trans hV
  have h4_hp : w4 dvHeap = listPtr :=
    (hfr04 dvHeap (by decide) (by decide) (flp_ne_300 (by decide) h300_hv).symm
      (Or.inl (flp_lt_300 (by decide) h32_list))).trans hHp
  have h4_acc' : w4 dvAcc1 = appAll.length := h4_acc.trans hlen_all.symm
  obtain ⟨w5, r5, hev5, hr5, hw5_lt, hv5, hf5⟩ :=
    flp_s_add_mul_c_v R A u Dc hw hdrReg 2 dvV 1 dvAcc1 hh (by decide) (by decide) (by decide)
      om r4 hw4_lt h4_hdr h4_v (lt_trans hHdr_lt hNumV_half)
      (flp_idx_lt hHdr_lt (by decide : 1 < 2) (le_of_lt hHdr_w)) h4_acc' (flp_rem_take hb4)
  have hb5 := flp_rem_step hb4 hr5
  have h5_hp : w5 dvHeap = listPtr :=
    (hf5 dvHeap (by decide) (flp_ne_300 (by decide) h300_hv1).symm).trans h4_hp
  have h5_acc : w5 dvAcc1 = appAll.length :=
    (hf5 dvAcc1 (by decide) (flp_ne_300 (by decide) h300_hv1).symm).trans h4_acc'
  have hlist_all_w : listPtr + appAll.length < 2 ^ w := by
    rw [hlen_all, ← Nat.add_assoc]
    exact lt_of_le_of_lt (Nat.add_le_add_left hlen1 _) hlist1_w
  obtain ⟨w6, r6, hev6, hr6, _, hv6, hf6⟩ :=
    flp_a_add_v R A u Dc hw dvHeap dvHeap dvAcc1 (by decide) (by decide)
      om r5 hw5_lt h5_hp h5_acc hlist_all_w hb5
  have hev_all : evalMemStmt w R A u Dc (hBuildFlipSide hdrReg p0Reg d0Reg p1Reg d1Reg) wm om rem =
      some (w6, om, r6) :=
    hMemStmt_seq_eq hw1 hwm hev1 (hMemStmt_seq_eq hw1 hw1_lt hev2
      (hMemStmt_seq_eq hw1 hw2_lt hev3 (hMemStmt_seq_eq hw1 hw3_lt hev4
        (hMemStmt_seq_eq hw1 hw4_lt hev5 hev6))))
  have hfr_tail : ∀ a, 32 ≤ a → a ≠ dvHeap → a ≠ hdrPtr + 2 * v + 1 → w6 a = w4 a :=
    fun a ha hnhp hnh1 => (hf6 a ha hnhp).trans (hf5 a ha hnh1)
  have hhv_lt_list : hdrPtr + 2 * v < listPtr :=
    flp_idx_lt0 hHdr_lt (by decide) hHdrDisjList
  have hhv1_lt_list : hdrPtr + 2 * v + 1 < listPtr :=
    flp_idx_lt hHdr_lt (by decide : 1 < 2) hHdrDisjList
  refine ⟨w6, r6, hev_all, flp_sub6 hcost_tot hr1 hr2 hr3 hr4 hr5 hr6, hv6, ?_, ?_, ?_, ?_⟩
  · rw [hfr_tail _ (flp_ge32 h300_hv) (flp_ne_300 (by decide) h300_hv)
        (Nat.ne_of_lt (Nat.lt_succ_self _)),
      hf4 _ (flp_ge32 h300_hv) (flp_not_mem_300 hff_lt300 h300_hv)
        (Or.inl (lt_of_lt_of_le hhv_lt_list (Nat.le_add_right _ _))),
      hf3 _ (flp_ge32 h300_hv) (flp_not_mem_300 hff_lt300 h300_hv)
        (Or.inl (by rwa [Nat.add_zero])), hv2]
  · exact (hf6 _ (flp_ge32 h300_hv1) (flp_ne_300 (by decide) h300_hv1)).trans hv5
  · intro j
    have h300j := flp_ge_add h32_list j.val
    rw [hfr_tail _ (flp_ge32 h300j) (flp_ne_300 (by decide) h300j)
      (ne_of_gt (lt_of_lt_of_le hhv1_lt_list (Nat.le_add_right _ _)))]
    by_cases hj : j.val < app0.length
    · rw [hf4 _ (flp_ge32 h300j) (flp_not_mem_300 hff_lt300 h300j)
        (Or.inl (Nat.add_lt_add_left hj listPtr))]
      have h3j := h3_sl ⟨j.val, hj⟩
      rw [Nat.add_zero] at h3j
      exact h3j.trans (List.getElem_append_left hj).symm
    · have hge : app0.length ≤ j.val := Nat.le_of_not_lt hj
      have hj1 : j.val - app0.length < app1.length :=
        Nat.sub_lt_left_of_lt_add hge (hlen_all ▸ j.isLt)
      have hidx : listPtr + j.val = listPtr + app0.length + (j.val - app0.length) := by
        rw [Nat.add_assoc, Nat.add_sub_cancel' hge]
      rw [hidx]
      exact (h4_sl ⟨j.val - app0.length, hj1⟩).trans (List.getElem_append_right hge).symm
  · intro x hx hnot hrg0 hrg1
    have hne0 : x ≠ hdrPtr + 2 * v := hrg0.elim ne_of_lt
      (fun h => ne_of_gt (lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) h))
    have hne1 : x ≠ hdrPtr + 2 * v + 1 := hrg0.elim
      (fun h => ne_of_lt (lt_trans h (Nat.lt_succ_self _)))
      (fun h => ne_of_gt (lt_of_lt_of_le (Nat.lt_succ_self _) h))
    exact (hfr_tail x hx (flp_ne_of_not_mem (by decide) hnot) hne1).trans
      (hfr04 x hx (flp_not_mem_sub (by decide) hnot) hne0 hrg1)

def hBuildFlipVertBody : MemStmt :=
  mSeqList
    [ hAssign dvTmp5 (eAdd (eV dvWorkG) (eMul (eC 5) (eV dvV))),
      hAssign dvWorkH (eLoad (eV dvTmp5)),
      hAssign dvAux0 (eLoad (eAdd (eV dvTmp5) (eC 1))),
      hAssign dvTmp6 (eLoad (eAdd (eV dvTmp5) (eC 3))),
      hAssign dvTmp7 (eLoad (eAdd (eV dvTmp5) (eC 4))),
      hBuildFlipSide dvWorkA dvTmp6 dvWorkH dvTmp7 dvAux0,
      hBuildFlipSide dvWorkB dvTmp7 dvAux0 dvTmp6 dvWorkH ]

def hBuildFlipArcs : MemStmt :=
  hForRange dvI dvIBnd (eC 0) (eV dvTmpD) (mSeqList
    [ hAssign dvTmp1 (eAdd (eV dvWorkF) (eMul (eC 3) (eV dvI))),
      hAssign dvTmp2 (eAdd (eV dvWorkC) (eMul (eC 3) (eV dvI))),
      hAssign dvTmp3 (eLoad (eV dvTmp1)),
      hAssign dvTmp4 (eLoad (eAdd (eV dvTmp1) (eC 1))),
      hAssign dvTmp5 (eLoad (eAdd (eV dvTmp1) (eC 2))),
      hIfZero (eLoad (eAdd (eV dvCurOps2) (eV dvI)))
        (hStoreTriple (eV dvTmp2) (eV dvTmp3) (eV dvTmp4) (eV dvTmp5))
        (hStoreTriple (eV dvTmp2) (eV dvTmp4) (eV dvTmp3) (eV dvTmp5)) ])

def hBuildFlipTgt : MemStmt :=
  hForRange dvI dvIBnd (eC 0) (eV dvTmpD) (mSeqList
    [ hAssign dvTmp1 (eAdd (eV dvWorkE) (eMul (eC 2) (eV dvI))),
      hAssign dvTmp2 (eLoad (eV dvTmp1)),
      hAssign dvTmp3 (eLoad (eAdd (eV dvTmp1) (eC 1))),
      hAssign dvTmp4 (eAdd (eV dvWorkC) (eMul (eC 2) (eV dvI))),
      hIfZero (eLoad (eAdd (eV dvCurOps2) (eV dvI)))
        (hStorePair (eV dvTmp4) (eV dvTmp2) (eV dvTmp3))
        (hStorePair (eV dvTmp4) (eV dvTmp3) (eV dvTmp2)) ])

def hBuildFlip : MemStmt :=
  mSeqList
    [ hAssign dvCurOps2 (eV dvWorkA),
      hAssign dvDescPtr (eV dvWorkD),
      hAssign dvTmpD (eLoad (eAdd (eV dvCurFg) (eC 1))),
      hAssign dvWorkG (eLoad (eAdd (eV dvCurFg) (eC 2))),
      hAssign dvWorkF (eLoad (eAdd (eV dvCurFg) (eC 3))),
      hAssign dvWorkA (eV dvHeap),
      hAssign dvWorkB (eAdd (eV dvHeap) (eMul (eC 2) (eV dvP2))),
      hAssign dvWorkC (eAdd (eV dvWorkB) (eMul (eC 2) (eV dvP2))),
      hAssign dvHeap (eAdd (eV dvWorkC) (eMul (eC 3) (eV dvTmpD))),
      hForRange dvV dvVBnd (eC 0) (eV dvP2) hBuildFlipVertBody,
      hBuildFlipArcs,
      hBuildFGFromLists,
      hAssign dvWorkB (eV dvHeap),
      hFillIdArr (eV dvWorkB) (eV dvP2),
      hAssign dvHeap (eAdd (eV dvWorkB) (eV dvP2)),
      hAssign dvWorkC (eV dvHeap),
      hBuildFlipTgt,
      hAssign dvHeap (eAdd (eV dvWorkC) (eMul (eC 2) (eV dvTmpD))),
      hAssign dvWorkA (eV dvWorkD),
      hAssign dvWorkD (eV dvDescPtr),
      hRunUnitArcStepAndExec,
      hAssign dvCurFg (eV dvTmpFg) ]

lemma hBuildFlipVertBody_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w) :
    hBuildFlipVertBody.AllSlotsLt (2 ^ w) := by
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact flp_assign_slt h32 h294 (by decide) (by decide) (by decide)
  · exact flp_assign_slt h32 h294 (by decide) (by decide) (by decide)
  · exact flp_assign_slt h32 h294 (by decide) (by decide) (by decide)
  · exact flp_assign_slt h32 h294 (by decide) (by decide) (by decide)
  · exact flp_assign_slt h32 h294 (by decide) (by decide) (by decide)
  · exact hBuildFlipSide_allSlotsLt w dvWorkA dvTmp6 dvWorkH dvTmp7 dvAux0 h32 h294
      (flp_vin h294 (by decide)) (flp_vin h294 (by decide)) (flp_vin h294 (by decide))
      (flp_vin h294 (by decide)) (flp_vin h294 (by decide))
  · exact hBuildFlipSide_allSlotsLt w dvWorkB dvTmp7 dvAux0 dvTmp6 dvWorkH h32 h294
      (flp_vin h294 (by decide)) (flp_vin h294 (by decide)) (flp_vin h294 (by decide))
      (flp_vin h294 (by decide)) (flp_vin h294 (by decide))

lemma hBuildFlip_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w) :
    hBuildFlip.AllSlotsLt (2 ^ w) := by
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact flp_assign_slt h32 h294 (by decide) (by decide) (by decide)
  · exact flp_assign_slt h32 h294 (by decide) (by decide) (by decide)
  · exact flp_assign_slt h32 h294 (by decide) (by decide) (by decide)
  · exact flp_assign_slt h32 h294 (by decide) (by decide) (by decide)
  · exact flp_assign_slt h32 h294 (by decide) (by decide) (by decide)
  · exact flp_assign_slt h32 h294 (by decide) (by decide) (by decide)
  · exact flp_assign_slt h32 h294 (by decide) (by decide) (by decide)
  · exact flp_assign_slt h32 h294 (by decide) (by decide) (by decide)
  · exact flp_assign_slt h32 h294 (by decide) (by decide) (by decide)
  · exact hForRange_allSlotsLt w dvV dvVBnd _ _ _ h32
      (flp_vin h294 (by decide)) (flp_slt h294 (by decide))
      (by decide) (by decide) trivial (flp_vin h294 (by decide))
      (hBuildFlipVertBody_allSlotsLt w h32 h294)
  · refine hForRange_allSlotsLt w dvI dvIBnd _ _ _ h32
      (flp_vin h294 (by decide)) (flp_slt h294 (by decide))
      (by decide) (by decide) trivial (flp_vin h294 (by decide)) ?_
    refine hAllSlotsLt_mSeqList _ fun t ht => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact flp_assign_slt h32 h294 (by decide) (by decide) (by decide)
    · exact flp_assign_slt h32 h294 (by decide) (by decide) (by decide)
    · exact flp_assign_slt h32 h294 (by decide) (by decide) (by decide)
    · exact flp_assign_slt h32 h294 (by decide) (by decide) (by decide)
    · exact flp_assign_slt h32 h294 (by decide) (by decide) (by decide)
    · exact hIfZero_allSlotsLt w _ _ _ h32 (by decide) (flp_vi h294 (by decide))
        (hStoreTriple_allSlotsLt w _ _ _ _ h32 (by decide) (by decide) (by decide) (by decide)
          (flp_vin h294 (by decide)) (flp_vin h294 (by decide))
          (flp_vin h294 (by decide)) (flp_vin h294 (by decide)))
        (hStoreTriple_allSlotsLt w _ _ _ _ h32 (by decide) (by decide) (by decide) (by decide)
          (flp_vin h294 (by decide)) (flp_vin h294 (by decide))
          (flp_vin h294 (by decide)) (flp_vin h294 (by decide)))
  · exact hBuildFGFromLists_allSlotsLt w h32 h294
  · exact flp_assign_slt h32 h294 (by decide) (by decide) (by decide)
  · exact hFillIdArr_allSlotsLt w _ _ h32 h294 (by decide) (by decide)
      (flp_vin h294 (by decide)) (flp_vin h294 (by decide))
  · exact flp_assign_slt h32 h294 (by decide) (by decide) (by decide)
  · exact flp_assign_slt h32 h294 (by decide) (by decide) (by decide)
  · refine hForRange_allSlotsLt w dvI dvIBnd _ _ _ h32
      (flp_vin h294 (by decide)) (flp_slt h294 (by decide))
      (by decide) (by decide) trivial (flp_vin h294 (by decide)) ?_
    refine hAllSlotsLt_mSeqList _ fun t ht => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact flp_assign_slt h32 h294 (by decide) (by decide) (by decide)
    · exact flp_assign_slt h32 h294 (by decide) (by decide) (by decide)
    · exact flp_assign_slt h32 h294 (by decide) (by decide) (by decide)
    · exact flp_assign_slt h32 h294 (by decide) (by decide) (by decide)
    · exact hIfZero_allSlotsLt w _ _ _ h32 (by decide) (flp_vi h294 (by decide))
        (hStorePair_allSlotsLt w _ _ _ h32 (by decide) (by decide) (by decide)
          (flp_vin h294 (by decide)) (flp_vin h294 (by decide)) (flp_vin h294 (by decide)))
        (hStorePair_allSlotsLt w _ _ _ h32 (by decide) (by decide) (by decide)
          (flp_vin h294 (by decide)) (flp_vin h294 (by decide)) (flp_vin h294 (by decide)))
  · exact flp_assign_slt h32 h294 (by decide) (by decide) (by decide)
  · exact flp_assign_slt h32 h294 (by decide) (by decide) (by decide)
  · exact flp_assign_slt h32 h294 (by decide) (by decide) (by decide)
  · exact hRunUnitArcStepAndExec_allSlotsLt w h32 h294
  · exact flp_assign_slt h32 h294 (by decide) (by decide) (by decide)

lemma hBuildFlip_maxConst {Bnd : ℕ} (h8 : 8 ≤ Bnd) : hBuildFlip.maxConst < Bnd := by
  have h5 : 5 < Bnd := by omega
  have h0 : 0 < Bnd := by omega
  have h1 : 1 < Bnd := by omega
  have h2 : 2 < Bnd := by omega
  refine mSeqList_maxConst_lt _ h0 fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact flp_assign_mc (k := 5) (by decide) h5
  · exact flp_assign_mc (k := 5) (by decide) h5
  · exact flp_assign_mc (k := 5) (by decide) h5
  · exact flp_assign_mc (k := 5) (by decide) h5
  · exact flp_assign_mc (k := 5) (by decide) h5
  · exact flp_assign_mc (k := 5) (by decide) h5
  · exact flp_assign_mc (k := 5) (by decide) h5
  · exact flp_assign_mc (k := 5) (by decide) h5
  · exact flp_assign_mc (k := 5) (by decide) h5
  · rw [hForRange_maxConst]
    refine max_lt h0 (max_lt h0 (max_lt h1 ?_))
    refine mSeqList_maxConst_lt _ h0 fun t ht => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact flp_assign_mc (k := 5) (by decide) h5
    · exact flp_assign_mc (k := 5) (by decide) h5
    · exact flp_assign_mc (k := 5) (by decide) h5
    · exact flp_assign_mc (k := 5) (by decide) h5
    · exact flp_assign_mc (k := 5) (by decide) h5
    · exact hBuildFlipSide_maxConst dvWorkA dvTmp6 dvWorkH dvTmp7 dvAux0 h2
    · exact hBuildFlipSide_maxConst dvWorkB dvTmp7 dvAux0 dvTmp6 dvWorkH h2
  · dsimp only [hBuildFlipArcs]; rw [hForRange_maxConst]
    refine max_lt h0 (max_lt h0 (max_lt h1 ?_))
    refine mSeqList_maxConst_lt _ h0 fun t ht => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact flp_assign_mc (k := 5) (by decide) h5
    · exact flp_assign_mc (k := 5) (by decide) h5
    · exact flp_assign_mc (k := 5) (by decide) h5
    · exact flp_assign_mc (k := 5) (by decide) h5
    · exact flp_assign_mc (k := 5) (by decide) h5
    · rw [hIfZero_maxConst]
      refine max_lt (lt_of_le_of_lt (by decide : _ ≤ 0) h0) (max_lt ?_ ?_)
      · exact hStoreTriple_maxConst h2 h0 h0 h0 h0
      · exact hStoreTriple_maxConst h2 h0 h0 h0 h0
  · exact hBuildFGFromLists_maxConst (by omega)
  · exact flp_assign_mc (k := 5) (by decide) h5
  · exact hFillIdArr_maxConst h1 h0 h0
  · exact flp_assign_mc (k := 5) (by decide) h5
  · exact flp_assign_mc (k := 5) (by decide) h5
  · dsimp only [hBuildFlipTgt]; rw [hForRange_maxConst]
    refine max_lt h0 (max_lt h0 (max_lt h1 ?_))
    refine mSeqList_maxConst_lt _ h0 fun t ht => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact flp_assign_mc (k := 5) (by decide) h5
    · exact flp_assign_mc (k := 5) (by decide) h5
    · exact flp_assign_mc (k := 5) (by decide) h5
    · exact flp_assign_mc (k := 5) (by decide) h5
    · rw [hIfZero_maxConst]
      refine max_lt (lt_of_le_of_lt (by decide : _ ≤ 0) h0) (max_lt ?_ ?_)
      · exact hStorePair_maxConst h1 h0 h0 h0
      · exact hStorePair_maxConst h1 h0 h0 h0
  · exact flp_assign_mc (k := 5) (by decide) h5
  · exact flp_assign_mc (k := 5) (by decide) h5
  · exact flp_assign_mc (k := 5) (by decide) h5
  · exact hRunUnitArcStepAndExec_maxConst h8
  · exact flp_assign_mc (k := 5) (by decide) h5

private lemma flp_vertBody_noStoreOut : hBuildFlipVertBody.NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun t ht => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try exact hAssign_noStoreOut _ _
  all_goals exact hBuildFlipSide_noStoreOut _ _ _ _ _

private lemma flp_arcsBody_noStoreOut :
    (mSeqList
      [ hAssign dvTmp1 (eAdd (eV dvWorkF) (eMul (eC 3) (eV dvI))),
        hAssign dvTmp2 (eAdd (eV dvWorkC) (eMul (eC 3) (eV dvI))),
        hAssign dvTmp3 (eLoad (eV dvTmp1)),
        hAssign dvTmp4 (eLoad (eAdd (eV dvTmp1) (eC 1))),
        hAssign dvTmp5 (eLoad (eAdd (eV dvTmp1) (eC 2))),
        hIfZero (eLoad (eAdd (eV dvCurOps2) (eV dvI)))
          (hStoreTriple (eV dvTmp2) (eV dvTmp3) (eV dvTmp4) (eV dvTmp5))
          (hStoreTriple (eV dvTmp2) (eV dvTmp4) (eV dvTmp3) (eV dvTmp5)) ]).NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun t ht => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try exact hAssign_noStoreOut _ _
  exact hIfZero_noStoreOut _ (hStoreTriple_noStoreOut _ _ _ _) (hStoreTriple_noStoreOut _ _ _ _)

private lemma flp_tgtBody_noStoreOut :
    (mSeqList
      [ hAssign dvTmp1 (eAdd (eV dvWorkE) (eMul (eC 2) (eV dvI))),
        hAssign dvTmp2 (eLoad (eV dvTmp1)),
        hAssign dvTmp3 (eLoad (eAdd (eV dvTmp1) (eC 1))),
        hAssign dvTmp4 (eAdd (eV dvWorkC) (eMul (eC 2) (eV dvI))),
        hIfZero (eLoad (eAdd (eV dvCurOps2) (eV dvI)))
          (hStorePair (eV dvTmp4) (eV dvTmp2) (eV dvTmp3))
          (hStorePair (eV dvTmp4) (eV dvTmp3) (eV dvTmp2)) ]).NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun t ht => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  all_goals try exact hAssign_noStoreOut _ _
  exact hIfZero_noStoreOut _ (hStorePair_noStoreOut _ _ _) (hStorePair_noStoreOut _ _ _)

lemma hBuildFlip_noStoreOut : hBuildFlip.NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try exact hAssign_noStoreOut _ _
  · exact hForRange_noStoreOut _ _ _ _ flp_vertBody_noStoreOut
  · exact hForRange_noStoreOut _ _ _ _ flp_arcsBody_noStoreOut
  · exact hBuildFGFromLists_noStoreOut
  · exact hFillIdArr_noStoreOut _ _
  · exact hForRange_noStoreOut _ _ _ _ flp_tgtBody_noStoreOut
  · exact hRunUnitArcStepAndExec_noStoreOut

def buildFlipCost (numV numA maxDeg sumNextOps maxArgs w : ℕ) : ℕ :=
  3000 + 400 * w + numV * (900 + 200 * w + 2 * buildFlipSideCost maxDeg w) +
    numA * (2600 + 300 * w) +
    buildFGFromListsCost numV numA (2 * maxDeg) w +
    numV * fillIdStepCost +
    runUnitArcStepAndExecCost numV maxDeg sumNextOps maxArgs w

def buildFlipClobs : List ℕ :=
  [dvCurOps2, dvDescPtr, dvTmpD, dvWorkG, dvWorkF, dvWorkA, dvWorkB, dvWorkC, dvWorkD, dvHeap,
    dvV, dvVBnd, dvTmp5, dvWorkH, dvAux0, dvTmp6, dvTmp7, dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3,
    dvTmp4, dvCurFg] ++ buildFlipSideClobs ++ buildFGFromListsClobs ++ fillIdArrClobs ++
    runUnitArcStepAndExecClobs

lemma list_map_filterMap_neg {α β : Type*} (l : List α) (P : α → Prop)
    [DecidablePred P] (f : ∀ a, ¬P a → β) (g : β → ℕ) (h : α → ℕ)
    (hgh : ∀ a ha, g (f a ha) = h a) :
    (l.filterMap fun a => if ha : P a then none else some (f a ha)).map g =
      l.filterMap fun a => if decide (P a) == false then some (h a) else none := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    by_cases hp : P a
    · simp [hp, ih]
    · simp [hp, hgh a hp, ih]

lemma list_map_filterMap_pos {α β : Type*} (l : List α) (P : α → Prop)
    [DecidablePred P] (f : ∀ a, P a → β) (g : β → ℕ) (h : α → ℕ)
    (hgh : ∀ a ha, g (f a ha) = h a) :
    (l.filterMap fun a => if ha : P a then some (f a ha) else none).map g =
      l.filterMap fun a => if decide (P a) == true then some (h a) else none := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    by_cases hp : P a
    · simp [hp, hgh a hp, ih]
    · simp [hp, ih]

private lemma flp_arcs_step_budget (w : ℕ) :
    (66 * w + 204) + (66 * w + 204) + 78 + 138 + 138 + 144 + 354 ≤ 1260 + 132 * w := by omega

private lemma flp_arcs_sc_eq (w : ℕ) : 1260 + 132 * w + 174 = 1434 + 132 * w := by omega

private lemma flp_arcs_l_lt300 :
    ∀ y ∈ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5], y < 300 := by decide

private lemma flp_arcs_b_lt300 :
    ∀ y ∈ [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5], y < 300 := by decide

private lemma flp_eval_hBuildFlipArcs_tight {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (oldATbl arcInP revArrPtr numA : ℕ)
    (srcFn dstFn wFn : Fin numA → ℕ) (revFn : Fin numA → Bool)
    (hAT : ∀ e : Fin numA, wm (oldATbl + 3 * e.val) = srcFn e ∧
      wm (oldATbl + 3 * e.val + 1) = dstFn e ∧ wm (oldATbl + 3 * e.val + 2) = wFn e)
    (hRv : ∀ e : Fin numA, wm (revArrPtr + e.val) = 0 ↔ revFn e = false)
    (h32_at : 0 < numA → 300 ≤ oldATbl) (hAt_w : 0 < numA → oldATbl + 3 * numA < 2 ^ w)
    (h32_ai : 0 < numA → 300 ≤ arcInP) (hAi_w : 0 < numA → arcInP + 3 * numA < 2 ^ w)
    (h32_rv : 0 < numA → 300 ≤ revArrPtr) (hRv_w : 0 < numA → revArrPtr + numA < 2 ^ w)
    (hDisjAt : 0 < numA → oldATbl + 3 * numA ≤ arcInP ∨ arcInP + 3 * numA ≤ oldATbl)
    (hDisjRv : 0 < numA → revArrPtr + numA ≤ arcInP ∨ arcInP + 3 * numA ≤ revArrPtr)
    (hNumA_w : numA < 2 ^ (w - 1))
    (hWF : wm dvWorkF = oldATbl) (hWC : wm dvWorkC = arcInP)
    (hCO2 : wm dvCurOps2 = revArrPtr) (hTD : wm dvTmpD = numA)
    {rem : ℕ} (hrem : 126 + numA * (1434 + 132 * w) ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc hBuildFlipArcs wm om rem = some (wm', om, rem') ∧
      rem - (126 + numA * (1434 + 132 * w)) ≤ rem' ∧
      (∀ e : Fin numA,
        wm' (arcInP + 3 * e.val) = (if revFn e then dstFn e else srcFn e) ∧
        wm' (arcInP + 3 * e.val + 1) = (if revFn e then srcFn e else dstFn e) ∧
        wm' (arcInP + 3 * e.val + 2) = wFn e) ∧
      (∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5] →
        (x < arcInP ∨ arcInP + 3 * numA ≤ x) → wm' x = wm x) := by
  have hw1 : 1 ≤ w := flp_w1 hw
  have hnumA_w : numA < 2 ^ w := flp_lt_of_half hw hNumA_w
  let stepBody := mSeqList
    [ hAssign dvTmp1 (eAdd (eV dvWorkF) (eMul (eC 3) (eV dvI))),
      hAssign dvTmp2 (eAdd (eV dvWorkC) (eMul (eC 3) (eV dvI))),
      hAssign dvTmp3 (eLoad (eV dvTmp1)),
      hAssign dvTmp4 (eLoad (eAdd (eV dvTmp1) (eC 1))),
      hAssign dvTmp5 (eLoad (eAdd (eV dvTmp1) (eC 2))),
      hIfZero (eLoad (eAdd (eV dvCurOps2) (eV dvI)))
        (hStoreTriple (eV dvTmp2) (eV dvTmp3) (eV dvTmp4) (eV dvTmp5))
        (hStoreTriple (eV dvTmp2) (eV dvTmp4) (eV dvTmp3) (eV dvTmp5)) ]
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun n w0 =>
    n ≤ numA ∧ w0 dvIBnd = numA ∧ w0 dvI = numA - n ∧
    w0 dvWorkF = oldATbl ∧ w0 dvWorkC = arcInP ∧ w0 dvCurOps2 = revArrPtr ∧
    w0 dvTmpD = numA ∧
    (∀ e : Fin numA, e.val < numA - n →
      w0 (arcInP + 3 * e.val) = (if revFn e then dstFn e else srcFn e) ∧
      w0 (arcInP + 3 * e.val + 1) = (if revFn e then srcFn e else dstFn e) ∧
      w0 (arcInP + 3 * e.val + 2) = wFn e) ∧
    (∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5] →
      (x < arcInP ∨ arcInP + 3 * (numA - n) ≤ x) → w0 x = wm x)
  have hfr_inv : ∀ n wA wB, (∀ x, 32 ≤ x → wA x = wB x) → Inv n wA → Inv n wB := by
    intro n wA wB heq ⟨hn, hb, hi, hwf, hwc, hco, htd, he, hf⟩
    exact ⟨hn, (heq dvIBnd (by decide)).symm.trans hb,
      (heq dvI (by decide)).symm.trans hi,
      (heq dvWorkF (by decide)).symm.trans hwf,
      (heq dvWorkC (by decide)).symm.trans hwc,
      (heq dvCurOps2 (by decide)).symm.trans hco,
      (heq dvTmpD (by decide)).symm.trans htd,
      fun e hel =>
        let h300 := flp_ge_add (h32_ai (Nat.zero_lt_of_lt e.isLt)) (3 * e.val)
        ⟨(heq _ (flp_ge32 h300)).symm.trans (he e hel).1,
          (heq _ (flp_ge32 (flp_ge_add h300 1))).symm.trans (he e hel).2.1,
          (heq _ (flp_ge32 (flp_ge_add h300 2))).symm.trans (he e hel).2.2⟩,
      fun x hx hn' r0 => (heq x hx).symm.trans (hf x hx hn' r0)⟩
  obtain ⟨wm1, om1, rem1, hev1, hrem1, hInv1⟩ := evalMemStmt_hForRange_run (u := u) hw1
    dvI dvIBnd (flp_vin300 hw (by decide)) (flp_vin300 hw (by decide)) (by decide)
    (eC 0) (eV dvTmpD) stepBody (1260 + 132 * w) (by decide) (by decide) trivial
    (flp_vin300 hw (by decide)) wm om rem 0 numA hwm trivial
    (evalHExpr_const (Nat.two_pow_pos w))
    (fun w' hw' => ⟨trivial, flp_ev_var ((hw' dvTmpD (by decide) (by decide)).trans hTD)⟩)
    (Nat.zero_le _) hnumA_w Inv hfr_inv
    (fun w0 hw0 => by
      refine ⟨Nat.sub_le _ _, ?_, ?_, ?_, ?_, ?_, ?_,
        fun _ hel => by
          rw [Nat.sub_zero, Nat.sub_self] at hel; exact absurd hel (Nat.not_lt_zero _),
        ?_⟩
      · rw [hw0 dvIBnd (by decide), Function.update_self]
      · rw [hw0 dvI (by decide), Function.update_of_ne (by decide), Function.update_self,
          Nat.sub_zero, Nat.sub_self]
      · rw [hw0 dvWorkF (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), hWF]
      · rw [hw0 dvWorkC (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), hWC]
      · rw [hw0 dvCurOps2 (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), hCO2]
      · rw [hw0 dvTmpD (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), hTD]
      · intro x hx hn _
        rw [hw0 x hx, Function.update_of_ne (flp_ne_of_not_mem (by decide) hn),
          Function.update_of_ne (flp_ne_of_not_mem (by decide) hn)])
    (fun _ _ ⟨hn, hb, hi, _⟩ => ⟨hb, hi, fun hp => hi ▸ flp_sub_lt hp hn⟩)
    (fun n w0 om0 rem0 hn ⟨hn_le, hb, hi, hwf, hwc, hco, htd, he, hf⟩ hw0 hrem0 => by
      let m := numA - n
      have hm_lt : m < numA := flp_sub_lt hn hn_le
      have hm_le : m ≤ numA := le_of_lt hm_lt
      let ke : Fin numA := ⟨m, hm_lt⟩
      have hpos : 0 < numA := Nat.zero_lt_of_lt hm_lt
      have h32a := h32_at hpos; have haW := le_of_lt (hAt_w hpos)
      have h32i := h32_ai hpos; have hiW := le_of_lt (hAi_w hpos)
      have h32r := h32_rv hpos; have hrW := hRv_w hpos
      have h300_am : 300 ≤ oldATbl + 3 * m := flp_ge_add h32a _
      have h300_im : 300 ≤ arcInP + 3 * m := flp_ge_add h32i _
      have h300_rm : 300 ≤ revArrPtr + m := flp_ge_add h32r _
      have h0_i : w0 dvI = m := hi
      have h0_at : ∀ d, d < 3 → w0 (oldATbl + 3 * m + d) = wm (oldATbl + 3 * m + d) :=
        fun d hd => hf _ (flp_ge32 (flp_ge_add h300_am d))
          (flp_not_mem_300 flp_arcs_l_lt300 (flp_ge_add h300_am d))
          (flp_disj_idx hm_lt hd hm_le (hDisjAt hpos))
      have hsb := flp_arcs_step_budget w
      have b0 := flp_assoc7 (le_trans hsb hrem0)
      obtain ⟨w1, r1, hev1, hr1, hw1_lt, hv1, hf1⟩ :=
        flp_a_add_mul R A u Dc hw dvTmp1 dvWorkF 3 dvI (by decide) (by decide) (by decide)
          om0 rem0 hw0 hwf h0_i (lt_trans hm_lt hNumA_w)
          (flp_idx_lt0 hm_lt (by decide) haW) (flp_rem_take b0)
      have b1 := flp_rem_step b0 hr1
      have h1_wc : w1 dvWorkC = arcInP := (hf1 dvWorkC (by decide) (by decide)).trans hwc
      have h1_i : w1 dvI = m := (hf1 dvI (by decide) (by decide)).trans h0_i
      obtain ⟨w2, r2, hev2, hr2, hw2_lt, hv2, hf2⟩ :=
        flp_a_add_mul R A u Dc hw dvTmp2 dvWorkC 3 dvI (by decide) (by decide) (by decide)
          om0 r1 hw1_lt h1_wc h1_i (lt_trans hm_lt hNumA_w)
          (flp_idx_lt0 hm_lt (by decide) hiW) (flp_rem_take b1)
      have b2 := flp_rem_step b1 hr2
      have h2_t1 : w2 dvTmp1 = oldATbl + 3 * m := (hf2 dvTmp1 (by decide) (by decide)).trans hv1
      have h2_hi : ∀ x, 300 ≤ x → w2 x = w0 x := fun x hx =>
        (flp_fr_hi (by decide) hf2 hx).trans (flp_fr_hi (by decide) hf1 hx)
      obtain ⟨w3, r3, hev3, hr3, hw3_lt, hv3, hf3⟩ :=
        flp_a_load_v R A u Dc hw dvTmp3 dvTmp1 (by decide) om0 r2 hw2_lt h2_t1 (flp_ge32 h300_am)
          ((h2_hi _ h300_am).trans ((h0_at 0 (by decide)).trans (hAT ke).1)) (flp_rem_take b2)
      have b3 := flp_rem_step b2 hr3
      have h3_t1 : w3 dvTmp1 = oldATbl + 3 * m := (hf3 dvTmp1 (by decide) (by decide)).trans h2_t1
      have h3_hi : ∀ x, 300 ≤ x → w3 x = w0 x := fun x hx =>
        (flp_fr_hi (by decide) hf3 hx).trans (h2_hi x hx)
      obtain ⟨w4, r4, hev4, hr4, hw4_lt, hv4, hf4⟩ :=
        flp_a_load_add_c R A u Dc hw dvTmp4 dvTmp1 1 (by decide) om0 r3 hw3_lt h3_t1
          (flp_ge32 h300_am) (flp_idx_lt hm_lt (by decide : 1 < 3) haW)
          ((h3_hi _ (flp_ge_add h300_am 1)).trans ((h0_at 1 (by decide)).trans (hAT ke).2.1))
          (flp_rem_take b3)
      have b4 := flp_rem_step b3 hr4
      have h4_t1 : w4 dvTmp1 = oldATbl + 3 * m := (hf4 dvTmp1 (by decide) (by decide)).trans h3_t1
      have h4_hi : ∀ x, 300 ≤ x → w4 x = w0 x := fun x hx =>
        (flp_fr_hi (by decide) hf4 hx).trans (h3_hi x hx)
      obtain ⟨w5, r5, hev5, hr5, hw5_lt, hv5, hf5⟩ :=
        flp_a_load_add_c R A u Dc hw dvTmp5 dvTmp1 2 (by decide) om0 r4 hw4_lt h4_t1
          (flp_ge32 h300_am) (flp_idx_lt hm_lt (by decide : 2 < 3) haW)
          ((h4_hi _ (flp_ge_add h300_am 2)).trans ((h0_at 2 (by decide)).trans (hAT ke).2.2))
          (flp_rem_take b4)
      have b5 := flp_rem_step b4 hr5
      have hfr05 : ∀ a, 32 ≤ a → a ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5] → w5 a = w0 a :=
        fun a ha hn' =>
          (hf5 a ha (flp_ne_of_not_mem (by decide) hn')).trans
            ((hf4 a ha (flp_ne_of_not_mem (by decide) hn')).trans
              ((hf3 a ha (flp_ne_of_not_mem (by decide) hn')).trans
                ((hf2 a ha (flp_ne_of_not_mem (by decide) hn')).trans
                  (hf1 a ha (flp_ne_of_not_mem (by decide) hn')))))
      have h5_co : w5 dvCurOps2 = revArrPtr :=
        (hfr05 dvCurOps2 (by decide) (by decide)).trans hco
      have h5_i : w5 dvI = m := (hfr05 dvI (by decide) (by decide)).trans h0_i
      have h5_rv : w5 (revArrPtr + m) = wm (revArrPtr + m) :=
        (flp_fr_hi (by decide) hf5 h300_rm).trans ((h4_hi _ h300_rm).trans
          (hf _ (flp_ge32 h300_rm) (flp_not_mem_300 flp_arcs_l_lt300 h300_rm)
            (flp_disj_1 hm_lt hm_le (hDisjRv hpos))))
      obtain ⟨w6, r6, hev6, hr6, hw6_lt, hf6⟩ :=
        flp_ifz_load_add_vv R A u Dc hw dvCurOps2 dvI
          (hStoreTriple (eV dvTmp2) (eV dvTmp3) (eV dvTmp4) (eV dvTmp5))
          (hStoreTriple (eV dvTmp2) (eV dvTmp4) (eV dvTmp3) (eV dvTmp5))
          (by decide) (by decide) om0 r5 hw5_lt h5_co h5_i (flp_ge32 h32r)
          (lt_trans (Nat.add_lt_add_left hm_lt _) hrW) h5_rv (flp_rem_take b5)
      have b6 := flp_rem_step b5 hr6
      have h6_t2 : w6 dvTmp2 = arcInP + 3 * m :=
        (hf6 dvTmp2 (by decide)).trans ((hf5 dvTmp2 (by decide) (by decide)).trans
          ((hf4 dvTmp2 (by decide) (by decide)).trans
            ((hf3 dvTmp2 (by decide) (by decide)).trans hv2)))
      have h6_t3 : w6 dvTmp3 = srcFn ke :=
        (hf6 dvTmp3 (by decide)).trans ((hf5 dvTmp3 (by decide) (by decide)).trans
          ((hf4 dvTmp3 (by decide) (by decide)).trans hv3))
      have h6_t4 : w6 dvTmp4 = dstFn ke :=
        (hf6 dvTmp4 (by decide)).trans ((hf5 dvTmp4 (by decide) (by decide)).trans hv4)
      have h6_t5 : w6 dvTmp5 = wFn ke := (hf6 dvTmp5 (by decide)).trans hv5
      have him2_w : arcInP + 3 * m + 2 < 2 ^ w := flp_idx_lt hm_lt (by decide : 2 < 3) hiW
      obtain ⟨w7, r7, hev7, hr7, hv7_0, hv7_1, hv7_2, hf7⟩ : ∃ w7 r7,
          evalMemStmt w R A u Dc (if wm (revArrPtr + m) = 0 then
            hStoreTriple (eV dvTmp2) (eV dvTmp3) (eV dvTmp4) (eV dvTmp5) else
            hStoreTriple (eV dvTmp2) (eV dvTmp4) (eV dvTmp3) (eV dvTmp5)) w6 om0 r6 =
            some (w7, om0, r7) ∧
          r6 - 354 ≤ r7 ∧
          w7 (arcInP + 3 * m) = (if revFn ke then dstFn ke else srcFn ke) ∧
          w7 (arcInP + 3 * m + 1) = (if revFn ke then srcFn ke else dstFn ke) ∧
          w7 (arcInP + 3 * m + 2) = wFn ke ∧
          (∀ x, 32 ≤ x → (x < arcInP + 3 * m ∨ arcInP + 3 * m + 3 ≤ x) → w7 x = w6 x) := by
        by_cases hzero : wm (revArrPtr + m) = 0
        · have hrf : revFn ke = false := (hRv ke).mp hzero
          simp only [hzero, ↓reduceIte, hrf, Bool.false_eq_true]
          exact flp_store_triple_v R A u Dc hw dvTmp2 dvTmp3 dvTmp4 dvTmp5
            (by decide) (by decide) (by decide) (by decide) om0 r6 hw6_lt h300_im him2_w
            h6_t2 h6_t3 h6_t4 h6_t5 b6
        · have hrt : revFn ke = true :=
            Bool.eq_true_of_not_eq_false fun h => hzero ((hRv ke).mpr h)
          simp only [hzero, ↓reduceIte, hrt]
          exact flp_store_triple_v R A u Dc hw dvTmp2 dvTmp4 dvTmp3 dvTmp5
            (by decide) (by decide) (by decide) (by decide) om0 r6 hw6_lt h300_im him2_w
            h6_t2 h6_t4 h6_t3 h6_t5 b6
      have hev_step : evalMemStmt w R A u Dc stepBody w0 om0 rem0 = some (w7, om0, r7) :=
        hMemStmt_seq_eq hw1 hw0 hev1 (hMemStmt_seq_eq hw1 hw1_lt hev2
          (hMemStmt_seq_eq hw1 hw2_lt hev3 (hMemStmt_seq_eq hw1 hw3_lt hev4
            (hMemStmt_seq_eq hw1 hw4_lt hev5 (hev6.trans hev7)))))
      have hfr07 : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5] →
          (x < arcInP + 3 * m ∨ arcInP + 3 * m + 3 ≤ x) → w7 x = w0 x := fun x hx hn' hrg =>
        (hf7 x hx hrg).trans ((hf6 x hx).trans (hfr05 x hx hn'))
      have h7_reg : ∀ s, 32 ≤ s → s < 300 → s ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5] →
          w7 s = w0 s := fun s hs1 hs2 hnt => hfr07 s hs1 hnt (Or.inl (flp_lt_300 hs2 h300_im))
      have hm_eq : numA - (n - 1) = m + 1 := flp_sub_succ hn hn_le
      have h7_i : w7 dvI = w0 dvI := h7_reg dvI (by decide) (by decide) (by decide)
      have h7_b : w7 dvIBnd = w0 dvIBnd := h7_reg dvIBnd (by decide) (by decide) (by decide)
      refine ⟨w7, om0, r7, hev_step, flp_sub7 hsb hr1 hr2 hr3 hr4 hr5 hr6 hr7, h7_i, h7_b,
        flp_sub_pred_le hn_le, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Function.update_of_ne (by decide), h7_b, hb]
      · rw [Function.update_self, h0_i, hm_eq]
      · rw [Function.update_of_ne (by decide),
          h7_reg dvWorkF (by decide) (by decide) (by decide), hwf]
      · rw [Function.update_of_ne (by decide),
          h7_reg dvWorkC (by decide) (by decide) (by decide), hwc]
      · rw [Function.update_of_ne (by decide),
          h7_reg dvCurOps2 (by decide) (by decide) (by decide), hco]
      · rw [Function.update_of_ne (by decide),
          h7_reg dvTmpD (by decide) (by decide) (by decide), htd]
      · intro e hel
        rw [hm_eq] at hel
        have h300e := flp_ge_add h32i (3 * e.val)
        rw [Function.update_of_ne (flp_ne_300 (by decide) h300e),
          Function.update_of_ne (flp_ne_300 (by decide) (flp_ge_add h300e 1)),
          Function.update_of_ne (flp_ne_300 (by decide) (flp_ge_add h300e 2))]
        by_cases hel' : e.val < m
        · have h7e : ∀ d, d < 3 → w7 (arcInP + 3 * e.val + d) = w0 (arcInP + 3 * e.val + d) :=
            fun d hd => hfr07 _ (flp_ge32 (flp_ge_add h300e d))
              (flp_not_mem_300 flp_arcs_b_lt300 (flp_ge_add h300e d))
              (Or.inl (flp_idx_lt hel' hd le_rfl))
          exact ⟨(h7e 0 (by decide)).trans (he e hel').1,
            (h7e 1 (by decide)).trans (he e hel').2.1,
            (h7e 2 (by decide)).trans (he e hel').2.2⟩
        · have heqe : e = ke := Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp hel)
            (Nat.le_of_not_lt hel'))
          subst heqe; exact ⟨hv7_0, hv7_1, hv7_2⟩
      · intro x hx hn' hrg
        rw [Function.update_of_ne (flp_ne_of_not_mem (by decide) hn')]
        rw [hm_eq] at hrg
        obtain ⟨hrg0, hrg1⟩ := flp_rg_step hrg
        exact (hfr07 x hx (flp_not_mem_sub (by decide) hn') hrg0).trans (hf x hx hn' hrg1))
    (by
      change (18 + 24) + (24 + 24) + ((numA - 0) * (1260 + 132 * w + 174) + 36) ≤ rem
      rw [flp_for_cost, flp_arcs_sc_eq]; exact hrem)
  have hom1 : om1 = om := evalMemStmt_hForRange_om_eq hw1 flp_arcsBody_noStoreOut hev1
  rw [hom1] at hev1
  change rem - ((18 + 24) + (24 + 24) + ((numA - 0) * (1260 + 132 * w + 174) + 36)) ≤ rem1 at hrem1
  rw [flp_for_cost, flp_arcs_sc_eq] at hrem1
  obtain ⟨_, _, _, _, _, _, _, h1_e, h1_f⟩ := hInv1
  rw [Nat.sub_zero] at h1_e h1_f
  exact ⟨wm1, rem1, hev1, hrem1, fun e => h1_e e e.isLt, h1_f⟩

lemma evalMemStmt_hBuildFlipArcs {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (oldATbl arcInP revArrPtr numA : ℕ)
    (srcFn dstFn wFn : Fin numA → ℕ) (revFn : Fin numA → Bool)
    (hAT : ∀ e : Fin numA, wm (oldATbl + 3 * e.val) = srcFn e ∧
      wm (oldATbl + 3 * e.val + 1) = dstFn e ∧ wm (oldATbl + 3 * e.val + 2) = wFn e)
    (hRv : ∀ e : Fin numA, wm (revArrPtr + e.val) = 0 ↔ revFn e = false)
    (h32_at : 0 < numA → 300 ≤ oldATbl) (hAt_w : 0 < numA → oldATbl + 3 * numA < 2 ^ w)
    (h32_ai : 0 < numA → 300 ≤ arcInP) (hAi_w : 0 < numA → arcInP + 3 * numA < 2 ^ w)
    (h32_rv : 0 < numA → 300 ≤ revArrPtr) (hRv_w : 0 < numA → revArrPtr + numA < 2 ^ w)
    (hDisjAt : 0 < numA → oldATbl + 3 * numA ≤ arcInP ∨ arcInP + 3 * numA ≤ oldATbl)
    (hDisjRv : 0 < numA → revArrPtr + numA ≤ arcInP ∨ arcInP + 3 * numA ≤ revArrPtr)
    (hNumA_w : numA < 2 ^ (w - 1))
    (hWF : wm dvWorkF = oldATbl) (hWC : wm dvWorkC = arcInP)
    (hCO2 : wm dvCurOps2 = revArrPtr) (hTD : wm dvTmpD = numA)
    {rem : ℕ} (hrem : 200 + numA * (2600 + 200 * w) ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc hBuildFlipArcs wm om rem = some (wm', om, rem') ∧
      rem - (200 + numA * (2600 + 200 * w)) ≤ rem' ∧
      (∀ e : Fin numA,
        wm' (arcInP + 3 * e.val) = (if revFn e then dstFn e else srcFn e) ∧
        wm' (arcInP + 3 * e.val + 1) = (if revFn e then srcFn e else dstFn e) ∧
        wm' (arcInP + 3 * e.val + 2) = wFn e) ∧
      (∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5] →
        (x < arcInP ∨ arcInP + 3 * numA ≤ x) → wm' x = wm x) := by
  have hle : 126 + numA * (1434 + 132 * w) ≤ 200 + numA * (2600 + 200 * w) :=
    Nat.add_le_add (by decide) (Nat.mul_le_mul_left numA (by omega))
  obtain ⟨wm', rem', he, hr, ha, hf⟩ :=
    flp_eval_hBuildFlipArcs_tight (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem)
      hw hwm oldATbl arcInP revArrPtr numA srcFn dstFn wFn revFn hAT hRv h32_at hAt_w h32_ai hAi_w
      h32_rv hRv_w hDisjAt hDisjRv hNumA_w hWF hWC hCO2 hTD (le_trans hle hrem)
  exact ⟨wm', rem', he, flp_sub_mono hr hle, ha, hf⟩

private lemma flp_eval_hBuildFlipTgt_tight {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (naoP tgtP revArrPtr numA : ℕ)
    (p0Fn p1Fn : Fin numA → ℕ) (revFn : Fin numA → Bool)
    (hNao : ∀ e : Fin numA, wm (naoP + 2 * e.val) = p0Fn e ∧
      wm (naoP + 2 * e.val + 1) = p1Fn e)
    (hRv : ∀ e : Fin numA, wm (revArrPtr + e.val) = 0 ↔ revFn e = false)
    (h32_no : 0 < numA → 300 ≤ naoP) (hNo_w : 0 < numA → naoP + 2 * numA < 2 ^ w)
    (h32_tg : 0 < numA → 300 ≤ tgtP) (hTg_w : 0 < numA → tgtP + 2 * numA < 2 ^ w)
    (h32_rv : 0 < numA → 300 ≤ revArrPtr) (hRv_w : 0 < numA → revArrPtr + numA < 2 ^ w)
    (hDisjNo : 0 < numA → naoP + 2 * numA ≤ tgtP ∨ tgtP + 2 * numA ≤ naoP)
    (hDisjRv : 0 < numA → revArrPtr + numA ≤ tgtP ∨ tgtP + 2 * numA ≤ revArrPtr)
    (hNumA_w : numA < 2 ^ (w - 1))
    (hWE : wm dvWorkE = naoP) (hWC : wm dvWorkC = tgtP)
    (hCO2 : wm dvCurOps2 = revArrPtr) (hTD : wm dvTmpD = numA)
    {rem : ℕ} (hrem : 126 + numA * (1158 + 132 * w) ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc hBuildFlipTgt wm om rem = some (wm', om, rem') ∧
      rem - (126 + numA * (1158 + 132 * w)) ≤ rem' ∧
      (∀ e : Fin numA,
        wm' (tgtP + 2 * e.val) = (if revFn e then p1Fn e else p0Fn e) ∧
        wm' (tgtP + 2 * e.val + 1) = (if revFn e then p0Fn e else p1Fn e)) ∧
      (∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4] →
        (x < tgtP ∨ tgtP + 2 * numA ≤ x) → wm' x = wm x) := by
  have hw1 : 1 ≤ w := by omega
  have hp_pow : 2 ^ w = 2 * 2 ^ (w - 1) := flp_pow_half hw
  have hnumA_w : numA < 2 ^ w := by omega
  let stepBody := mSeqList
    [ hAssign dvTmp1 (eAdd (eV dvWorkE) (eMul (eC 2) (eV dvI))),
      hAssign dvTmp2 (eLoad (eV dvTmp1)),
      hAssign dvTmp3 (eLoad (eAdd (eV dvTmp1) (eC 1))),
      hAssign dvTmp4 (eAdd (eV dvWorkC) (eMul (eC 2) (eV dvI))),
      hIfZero (eLoad (eAdd (eV dvCurOps2) (eV dvI)))
        (hStorePair (eV dvTmp4) (eV dvTmp2) (eV dvTmp3))
        (hStorePair (eV dvTmp4) (eV dvTmp3) (eV dvTmp2)) ]
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun n w0 =>
    n ≤ numA ∧ w0 dvIBnd = numA ∧ w0 dvI = numA - n ∧
    w0 dvWorkE = naoP ∧ w0 dvWorkC = tgtP ∧ w0 dvCurOps2 = revArrPtr ∧
    w0 dvTmpD = numA ∧
    (∀ e : Fin numA, e.val < numA - n →
      w0 (tgtP + 2 * e.val) = (if revFn e then p1Fn e else p0Fn e) ∧
      w0 (tgtP + 2 * e.val + 1) = (if revFn e then p0Fn e else p1Fn e)) ∧
    (∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4] →
      (x < tgtP ∨ tgtP + 2 * (numA - n) ≤ x) → w0 x = wm x)
  have hfr_inv : ∀ n wA wB, (∀ x, 32 ≤ x → wA x = wB x) → Inv n wA → Inv n wB := by
    intro n wA wB heq ⟨hn, hb, hi, hwe, hwc, hco, htd, he, hf⟩
    exact ⟨hn, (heq dvIBnd (by decide)).symm.trans hb,
      (heq dvI (by decide)).symm.trans hi,
      (heq dvWorkE (by decide)).symm.trans hwe,
      (heq dvWorkC (by decide)).symm.trans hwc,
      (heq dvCurOps2 (by decide)).symm.trans hco,
      (heq dvTmpD (by decide)).symm.trans htd,
      fun e hel => by
        have h300 := h32_tg (Nat.zero_lt_of_lt e.isLt)
        exact ⟨(heq _ (by omega)).symm.trans (he e hel).1,
          (heq _ (by omega)).symm.trans (he e hel).2⟩,
      fun x hx hn' r0 => (heq x hx).symm.trans (hf x hx hn' r0)⟩
  have hl_lt300 : ∀ y ∈ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4], y < 300 := by decide
  have hb_lt300 : ∀ y ∈ [dvTmp1, dvTmp2, dvTmp3, dvTmp4], y < 300 := by decide
  have hsc_eq : 984 + 132 * w + 174 = 1158 + 132 * w := by omega
  obtain ⟨wm1, om1, rem1, hev1, hrem1, hInv1⟩ := evalMemStmt_hForRange_run (u := u) hw1
    dvI dvIBnd (flp_vin300 hw (by decide)) (flp_vin300 hw (by decide)) (by decide)
    (eC 0) (eV dvTmpD) stepBody (984 + 132 * w) (by decide) (by decide) trivial
    (flp_vin300 hw (by decide)) wm om rem 0 numA hwm trivial
    (evalHExpr_const (Nat.two_pow_pos w))
    (fun w' hw' => ⟨trivial, flp_ev_var ((hw' dvTmpD (by decide) (by decide)).trans hTD)⟩)
    (Nat.zero_le _) hnumA_w Inv hfr_inv
    (fun w0 hw0 => by
      refine ⟨Nat.sub_le _ _, ?_, ?_, ?_, ?_, ?_, ?_, fun _ hel => by omega, ?_⟩
      · rw [hw0 dvIBnd (by decide), Function.update_self]
      · rw [hw0 dvI (by decide), Function.update_of_ne (by decide), Function.update_self]; omega
      · rw [hw0 dvWorkE (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), hWE]
      · rw [hw0 dvWorkC (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), hWC]
      · rw [hw0 dvCurOps2 (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), hCO2]
      · rw [hw0 dvTmpD (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), hTD]
      · intro x hx hn _
        rw [hw0 x hx, Function.update_of_ne (flp_ne_of_not_mem (by decide) hn),
          Function.update_of_ne (flp_ne_of_not_mem (by decide) hn)])
    (fun _ _ ⟨hn, hb, hi, _⟩ => ⟨hb, hi, fun _ => by omega⟩)
    (fun n w0 om0 rem0 hn ⟨hn_le, hb, hi, hwe, hwc, hco, htd, he, hf⟩ hw0 hrem0 => by
      let m := numA - n
      have hm_lt : m < numA := by omega
      let ke : Fin numA := ⟨m, hm_lt⟩
      have hpos : 0 < numA := Nat.zero_lt_of_lt hm_lt
      have h32n := h32_no hpos; have hnW := hNo_w hpos
      have h32t := h32_tg hpos; have htW := hTg_w hpos
      have h32r := h32_rv hpos; have hrW := hRv_w hpos
      have h0_i : w0 dvI = m := hi
      have h0_no : ∀ d, d < 2 → w0 (naoP + 2 * m + d) = wm (naoP + 2 * m + d) := fun d hd =>
        hf _ (by omega) (flp_not_mem_300 hl_lt300 (by omega))
          (by rcases hDisjNo hpos with h | h <;> omega)
      obtain ⟨w1, r1, hev1, hr1, hw1_lt, hv1, hf1⟩ :=
        flp_a_add_mul R A u Dc hw dvTmp1 dvWorkE 2 dvI (by decide) (by decide) (by decide)
          om0 rem0 hw0 hwe h0_i (lt_trans hm_lt hNumA_w) (by omega) (by omega)
      have h1_n0 : w1 (naoP + 2 * m) = p0Fn ke :=
        (hf1 _ (by omega) (flp_ne_300 (by decide) (by omega))).trans
          ((h0_no 0 (by decide)).trans (hNao ke).1)
      obtain ⟨w2, r2, hev2, hr2, hw2_lt, hv2, hf2⟩ :=
        flp_a_load_v R A u Dc hw dvTmp2 dvTmp1 (by decide) om0 r1 hw1_lt hv1 (by omega)
          h1_n0 (by omega)
      have h2_t1 : w2 dvTmp1 = naoP + 2 * m := (hf2 dvTmp1 (by decide) (by decide)).trans hv1
      have h2_n1 : w2 (naoP + 2 * m + 1) = p1Fn ke := by
        rw [hf2 _ (by omega) (flp_ne_300 (by decide) (by omega)),
          hf1 _ (by omega) (flp_ne_300 (by decide) (by omega))]
        exact (h0_no 1 (by decide)).trans (hNao ke).2
      obtain ⟨w3, r3, hev3, hr3, hw3_lt, hv3, hf3⟩ :=
        flp_a_load_add_c R A u Dc hw dvTmp3 dvTmp1 1 (by decide) om0 r2 hw2_lt h2_t1 (by omega)
          (by omega) h2_n1 (by omega)
      have hfr03 : ∀ a, 32 ≤ a → a ∉ [dvTmp1, dvTmp2, dvTmp3] → w3 a = w0 a := fun a ha hn' =>
        (hf3 a ha (flp_ne_of_not_mem (by decide) hn')).trans
          ((hf2 a ha (flp_ne_of_not_mem (by decide) hn')).trans
            (hf1 a ha (flp_ne_of_not_mem (by decide) hn')))
      have h3_wc : w3 dvWorkC = tgtP := (hfr03 dvWorkC (by decide) (by decide)).trans hwc
      have h3_i : w3 dvI = m := (hfr03 dvI (by decide) (by decide)).trans h0_i
      obtain ⟨w4, r4, hev4, hr4, hw4_lt, hv4, hf4⟩ :=
        flp_a_add_mul R A u Dc hw dvTmp4 dvWorkC 2 dvI (by decide) (by decide) (by decide)
          om0 r3 hw3_lt h3_wc h3_i (lt_trans hm_lt hNumA_w) (by omega) (by omega)
      have hfr04 : ∀ a, 32 ≤ a → a ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4] → w4 a = w0 a :=
        fun a ha hn' => (hf4 a ha (flp_ne_of_not_mem (by decide) hn')).trans
          (hfr03 a ha (flp_not_mem_sub (by decide) hn'))
      have h4_co : w4 dvCurOps2 = revArrPtr :=
        (hfr04 dvCurOps2 (by decide) (by decide)).trans hco
      have h4_i : w4 dvI = m := (hfr04 dvI (by decide) (by decide)).trans h0_i
      have h4_rv : w4 (revArrPtr + m) = wm (revArrPtr + m) :=
        (hfr04 _ (by omega) (flp_not_mem_300 hb_lt300 (by omega))).trans
          (hf _ (by omega) (flp_not_mem_300 hl_lt300 (by omega))
            (by rcases hDisjRv hpos with h | h <;> omega))
      obtain ⟨w5, r5, hev5, hr5, hw5_lt, hf5⟩ :=
        flp_ifz_load_add_vv R A u Dc hw dvCurOps2 dvI
          (hStorePair (eV dvTmp4) (eV dvTmp2) (eV dvTmp3))
          (hStorePair (eV dvTmp4) (eV dvTmp3) (eV dvTmp2))
          (by decide) (by decide) om0 r4 hw4_lt h4_co h4_i (by omega) (by omega) h4_rv (by omega)
      have h5_t4 : w5 dvTmp4 = tgtP + 2 * m := (hf5 dvTmp4 (by decide)).trans hv4
      have h5_t2 : w5 dvTmp2 = p0Fn ke :=
        (hf5 dvTmp2 (by decide)).trans ((hf4 dvTmp2 (by decide) (by decide)).trans
          ((hf3 dvTmp2 (by decide) (by decide)).trans hv2))
      have h5_t3 : w5 dvTmp3 = p1Fn ke :=
        (hf5 dvTmp3 (by decide)).trans ((hf4 dvTmp3 (by decide) (by decide)).trans hv3)
      obtain ⟨w6, r6, hev6, hr6, hv6_0, hv6_1, hf6⟩ : ∃ w6 r6,
          evalMemStmt w R A u Dc (if wm (revArrPtr + m) = 0 then
            hStorePair (eV dvTmp4) (eV dvTmp2) (eV dvTmp3) else
            hStorePair (eV dvTmp4) (eV dvTmp3) (eV dvTmp2)) w5 om0 r5 = some (w6, om0, r6) ∧
          r5 - 216 ≤ r6 ∧
          w6 (tgtP + 2 * m) = (if revFn ke then p1Fn ke else p0Fn ke) ∧
          w6 (tgtP + 2 * m + 1) = (if revFn ke then p0Fn ke else p1Fn ke) ∧
          (∀ x, 32 ≤ x → (x < tgtP + 2 * m ∨ tgtP + 2 * m + 2 ≤ x) → w6 x = w5 x) := by
        by_cases hzero : wm (revArrPtr + m) = 0
        · have hrf : revFn ke = false := (hRv ke).mp hzero
          simp only [hzero, ↓reduceIte, hrf, Bool.false_eq_true]
          exact flp_store_pair_v R A u Dc hw dvTmp4 dvTmp2 dvTmp3
            (by decide) (by decide) (by decide) om0 r5 hw5_lt (by omega) (by omega)
            h5_t4 h5_t2 h5_t3 (by omega)
        · have hrt : revFn ke = true :=
            Bool.eq_true_of_not_eq_false fun h => hzero ((hRv ke).mpr h)
          simp only [hzero, ↓reduceIte, hrt]
          exact flp_store_pair_v R A u Dc hw dvTmp4 dvTmp3 dvTmp2
            (by decide) (by decide) (by decide) om0 r5 hw5_lt (by omega) (by omega)
            h5_t4 h5_t3 h5_t2 (by omega)
      have hev_step : evalMemStmt w R A u Dc stepBody w0 om0 rem0 = some (w6, om0, r6) :=
        hMemStmt_seq_eq hw1 hw0 hev1 (hMemStmt_seq_eq hw1 hw1_lt hev2
          (hMemStmt_seq_eq hw1 hw2_lt hev3 (hMemStmt_seq_eq hw1 hw3_lt hev4
            (hev5.trans hev6))))
      have hfr06 : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4] →
          (x < tgtP + 2 * m ∨ tgtP + 2 * m + 2 ≤ x) → w6 x = w0 x := fun x hx hn' hrg =>
        (hf6 x hx hrg).trans ((hf5 x hx).trans (hfr04 x hx hn'))
      have h6_reg : ∀ s, 32 ≤ s → s < 300 → s ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4] →
          w6 s = w0 s := fun s hs1 hs2 hnt => hfr06 s hs1 hnt (Or.inl (by omega))
      have hm_eq : numA - (n - 1) = m + 1 := by omega
      have h6_i : w6 dvI = w0 dvI := h6_reg dvI (by decide) (by decide) (by decide)
      have h6_b : w6 dvIBnd = w0 dvIBnd := h6_reg dvIBnd (by decide) (by decide) (by decide)
      refine ⟨w6, om0, r6, hev_step, by omega, h6_i, h6_b,
        by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Function.update_of_ne (by decide), h6_b, hb]
      · rw [Function.update_self, h0_i, hm_eq]
      · rw [Function.update_of_ne (by decide),
          h6_reg dvWorkE (by decide) (by decide) (by decide), hwe]
      · rw [Function.update_of_ne (by decide),
          h6_reg dvWorkC (by decide) (by decide) (by decide), hwc]
      · rw [Function.update_of_ne (by decide),
          h6_reg dvCurOps2 (by decide) (by decide) (by decide), hco]
      · rw [Function.update_of_ne (by decide),
          h6_reg dvTmpD (by decide) (by decide) (by decide), htd]
      · intro e hel
        rw [hm_eq] at hel
        rw [Function.update_of_ne (flp_ne_300 (by decide) (by omega)),
          Function.update_of_ne (flp_ne_300 (by decide) (by omega))]
        by_cases hel' : e.val < m
        · exact ⟨(hfr06 _ (by omega) (flp_not_mem_300 hb_lt300 (by omega))
            (Or.inl (by omega))).trans (he e hel').1,
            (hfr06 _ (by omega) (flp_not_mem_300 hb_lt300 (by omega))
            (Or.inl (by omega))).trans (he e hel').2⟩
        · have heqe : e = ke := Fin.ext (by dsimp only [ke]; omega)
          subst heqe; exact ⟨hv6_0, hv6_1⟩
      · intro x hx hn' hrg
        rw [Function.update_of_ne (flp_ne_of_not_mem (by decide) hn')]
        rw [hm_eq] at hrg
        exact (hfr06 x hx (flp_not_mem_sub (by decide) hn') (by omega)).trans
          (hf x hx hn' (by omega)))
    (by
      change (18 + 24) + (24 + 24) + ((numA - 0) * (984 + 132 * w + 174) + 36) ≤ rem
      rw [flp_for_cost, hsc_eq]; omega)
  have hom1 : om1 = om := evalMemStmt_hForRange_om_eq hw1 flp_tgtBody_noStoreOut hev1
  subst hom1
  change rem - ((18 + 24) + (24 + 24) + ((numA - 0) * (984 + 132 * w + 174) + 36)) ≤ rem1 at hrem1
  rw [flp_for_cost, hsc_eq] at hrem1
  obtain ⟨_, _, _, _, _, _, _, h1_e, h1_f⟩ := hInv1
  rw [Nat.sub_zero] at h1_e h1_f
  exact ⟨wm1, rem1, hev1, by omega, fun e => h1_e e e.isLt, h1_f⟩

lemma evalMemStmt_hBuildFlipTgt {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (naoP tgtP revArrPtr numA : ℕ)
    (p0Fn p1Fn : Fin numA → ℕ) (revFn : Fin numA → Bool)
    (hNao : ∀ e : Fin numA, wm (naoP + 2 * e.val) = p0Fn e ∧
      wm (naoP + 2 * e.val + 1) = p1Fn e)
    (hRv : ∀ e : Fin numA, wm (revArrPtr + e.val) = 0 ↔ revFn e = false)
    (h32_no : 0 < numA → 300 ≤ naoP) (hNo_w : 0 < numA → naoP + 2 * numA < 2 ^ w)
    (h32_tg : 0 < numA → 300 ≤ tgtP) (hTg_w : 0 < numA → tgtP + 2 * numA < 2 ^ w)
    (h32_rv : 0 < numA → 300 ≤ revArrPtr) (hRv_w : 0 < numA → revArrPtr + numA < 2 ^ w)
    (hDisjNo : 0 < numA → naoP + 2 * numA ≤ tgtP ∨ tgtP + 2 * numA ≤ naoP)
    (hDisjRv : 0 < numA → revArrPtr + numA ≤ tgtP ∨ tgtP + 2 * numA ≤ revArrPtr)
    (hNumA_w : numA < 2 ^ (w - 1))
    (hWE : wm dvWorkE = naoP) (hWC : wm dvWorkC = tgtP)
    (hCO2 : wm dvCurOps2 = revArrPtr) (hTD : wm dvTmpD = numA)
    {rem : ℕ} (hrem : 200 + numA * (2600 + 200 * w) ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc hBuildFlipTgt wm om rem = some (wm', om, rem') ∧
      rem - (200 + numA * (2600 + 200 * w)) ≤ rem' ∧
      (∀ e : Fin numA,
        wm' (tgtP + 2 * e.val) = (if revFn e then p1Fn e else p0Fn e) ∧
        wm' (tgtP + 2 * e.val + 1) = (if revFn e then p0Fn e else p1Fn e)) ∧
      (∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4] →
        (x < tgtP ∨ tgtP + 2 * numA ≤ x) → wm' x = wm x) := by
  have hle : 126 + numA * (1158 + 132 * w) ≤ 200 + numA * (2600 + 200 * w) :=
    Nat.add_le_add (by decide) (Nat.mul_le_mul_left numA (by omega))
  obtain ⟨wm', rem', he, hr, ha, hf⟩ :=
    flp_eval_hBuildFlipTgt_tight (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem)
      hw hwm naoP tgtP revArrPtr numA p0Fn p1Fn revFn hNao hRv h32_no hNo_w h32_tg hTg_w
      h32_rv hRv_w hDisjNo hDisjRv hNumA_w hWE hWC hCO2 hTD (le_trans hle hrem)
  exact ⟨wm', rem', he, flp_sub_mono hr hle, ha, hf⟩

private def flp_proClobs : List ℕ :=
  [dvCurOps2, dvDescPtr, dvTmpD, dvWorkG, dvWorkF, dvWorkA, dvWorkB, dvWorkC, dvHeap]

private def flp_vBodyClobs : List ℕ :=
  [dvTmp5, dvWorkH, dvAux0, dvTmp6, dvTmp7] ++ buildFlipSideClobs

private def flp_vLoopClobs : List ℕ :=
  dvV :: dvVBnd :: flp_vBodyClobs

private def flp_postClobs : List ℕ :=
  [dvWorkA, dvWorkB, dvWorkC, dvWorkD, dvHeap, dvTmpA, dvI, dvIBnd,
    dvTmp1, dvTmp2, dvTmp3, dvTmp4]

private lemma flp_pro_budget (w : ℕ) :
    48 + (48 + (138 + (138 + (138 + (48 + ((66 * w + 204) +
      ((66 * w + 204) + (66 * w + 204)))))))) ≤ 1170 + 198 * w := by omega

private lemma flp_pro_sub {r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 w : ℕ}
    (h1 : r0 - 48 ≤ r1) (h2 : r1 - 48 ≤ r2) (h3 : r2 - 138 ≤ r3)
    (h4 : r3 - 138 ≤ r4) (h5 : r4 - 138 ≤ r5) (h6 : r5 - 48 ≤ r6)
    (h7 : r6 - (66 * w + 204) ≤ r7) (h8 : r7 - (66 * w + 204) ≤ r8)
    (h9 : r8 - (66 * w + 204) ≤ r9) :
    r0 - (1170 + 198 * w) ≤ r9 := by omega

private lemma flp_pro_lt300 : ∀ y ∈ flp_proClobs, y < 300 := by decide
private lemma flp_side_lt300 : ∀ y ∈ buildFlipSideClobs, y < 300 := by decide
private lemma flp_vBody_lt300 : ∀ y ∈ flp_vBodyClobs, y < 300 := by decide
private lemma flp_vLoop_lt300 : ∀ y ∈ flp_vLoopClobs, y < 300 := by decide
private lemma flp_post_lt300 : ∀ y ∈ flp_postClobs, y < 300 := by decide
private lemma flp_bfg_lt300 : ∀ y ∈ buildFGFromListsClobs, y < 300 := by decide
private lemma flp_run_lt300 : ∀ y ∈ runUnitArcStepAndExecClobs, y < 300 := by decide
private lemma flp_pro_sub_all : ∀ y ∈ flp_proClobs, y ∈ buildFlipClobs := by decide
private lemma flp_vLoop_sub_all : ∀ y ∈ flp_vLoopClobs, y ∈ buildFlipClobs := by decide
private lemma flp_arcs_sub_all :
    ∀ y ∈ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5], y ∈ buildFlipClobs := by decide
private lemma flp_post_sub_all : ∀ y ∈ flp_postClobs, y ∈ buildFlipClobs := by decide
private lemma flp_bfg_sub_all : ∀ y ∈ buildFGFromListsClobs, y ∈ buildFlipClobs := fun _ h =>
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
private lemma flp_run_sub_all : ∀ y ∈ runUnitArcStepAndExecClobs, y ∈ buildFlipClobs := fun _ h =>
  List.mem_append_right _ h
private lemma flp_cfg_in_all : dvCurFg ∈ buildFlipClobs := by decide
private lemma flp_tfg_not_run : dvTmpFg ∉ runUnitArcStepAndExecClobs := by decide

private lemma flp_eval_prologue {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) (hwm : ∀ a, wm a < 2 ^ w)
    (oldFg oldVTbl oldATbl revArrPtr hpLo hpInit numV numA : ℕ)
    (h300_fg : 300 ≤ oldFg) (hfg_w : oldFg + 4 < 2 ^ w)
    (hf_na : wm (oldFg + 1) = numA) (hf_vt : wm (oldFg + 2) = oldVTbl)
    (hf_at : wm (oldFg + 3) = oldATbl)
    (hNumV_half : numV < 2 ^ (w - 1)) (hNumA_half : numA < 2 ^ (w - 1))
    (hpV0_w : hpInit + 2 * numV + 2 * numV + 3 * numA < 2 ^ w)
    (hFg : wm dvCurFg = oldFg) (hWA : wm dvWorkA = revArrPtr)
    (hP2 : wm dvP2 = numV) (hWD : wm dvWorkD = hpLo) (hHp : wm dvHeap = hpInit)
    (hrem : 1170 + 198 * w ≤ rem) :
    ∃ w9 r9,
      (∀ {tail : MemStmt} {wf of' : ℕ → ℕ} {rf : ℕ},
        evalMemStmt w R A u Dc tail w9 om r9 = some (wf, of', rf) →
        evalMemStmt w R A u Dc (mSeqList
          [ hAssign dvCurOps2 (eV dvWorkA),
            hAssign dvDescPtr (eV dvWorkD),
            hAssign dvTmpD (eLoad (eAdd (eV dvCurFg) (eC 1))),
            hAssign dvWorkG (eLoad (eAdd (eV dvCurFg) (eC 2))),
            hAssign dvWorkF (eLoad (eAdd (eV dvCurFg) (eC 3))),
            hAssign dvWorkA (eV dvHeap),
            hAssign dvWorkB (eAdd (eV dvHeap) (eMul (eC 2) (eV dvP2))),
            hAssign dvWorkC (eAdd (eV dvWorkB) (eMul (eC 2) (eV dvP2))),
            hAssign dvHeap (eAdd (eV dvWorkC) (eMul (eC 3) (eV dvTmpD))),
            tail ]) wm om rem = some (wf, of', rf)) ∧
      rem - (1170 + 198 * w) ≤ r9 ∧ (∀ a, w9 a < 2 ^ w) ∧
      w9 dvCurOps2 = revArrPtr ∧ w9 dvDescPtr = hpLo ∧ w9 dvTmpD = numA ∧
      w9 dvWorkG = oldVTbl ∧ w9 dvWorkF = oldATbl ∧ w9 dvWorkA = hpInit ∧
      w9 dvWorkB = hpInit + 2 * numV ∧ w9 dvWorkC = hpInit + 2 * numV + 2 * numV ∧
      w9 dvHeap = hpInit + 2 * numV + 2 * numV + 3 * numA ∧
      (∀ x, 32 ≤ x → x ∉ flp_proClobs → w9 x = wm x) := by
  have hw1 : 1 ≤ w := flp_w1 hw
  have h32_fg : 32 ≤ oldFg := flp_ge32 h300_fg
  have b0 := le_trans (flp_pro_budget w) hrem
  obtain ⟨w1, r1, he1, hr1, hw1_lt, hv1, hf1⟩ :=
    flp_a_var R A u Dc hw dvCurOps2 dvWorkA (by decide) om rem hwm hWA (flp_rem_take b0)
  have b1 := flp_rem_step b0 hr1
  have h1_wd : w1 dvWorkD = hpLo := (hf1 dvWorkD (by decide) (by decide)).trans hWD
  obtain ⟨w2, r2, he2, hr2, hw2_lt, hv2, hf2⟩ :=
    flp_a_var R A u Dc hw dvDescPtr dvWorkD (by decide) om r1 hw1_lt h1_wd (flp_rem_take b1)
  have b2 := flp_rem_step b1 hr2
  have h2_fg : w2 dvCurFg = oldFg :=
    (hf2 dvCurFg (by decide) (by decide)).trans ((hf1 dvCurFg (by decide) (by decide)).trans hFg)
  have h2_hi : ∀ x, 300 ≤ x → w2 x = wm x := fun x hx =>
    (flp_fr_hi (by decide) hf2 hx).trans (flp_fr_hi (by decide) hf1 hx)
  obtain ⟨w3, r3, he3, hr3, hw3_lt, hv3, hf3⟩ :=
    flp_a_load_add_c R A u Dc hw dvTmpD dvCurFg 1 (by decide) om r2 hw2_lt h2_fg
      h32_fg (flp_add_lt_of_le (by decide) hfg_w)
      ((h2_hi _ (flp_ge_add h300_fg 1)).trans hf_na) (flp_rem_take b2)
  have b3 := flp_rem_step b2 hr3
  have h3_fg : w3 dvCurFg = oldFg := (hf3 dvCurFg (by decide) (by decide)).trans h2_fg
  have h3_hi : ∀ x, 300 ≤ x → w3 x = wm x := fun x hx =>
    (flp_fr_hi (by decide) hf3 hx).trans (h2_hi x hx)
  obtain ⟨w4, r4, he4, hr4, hw4_lt, hv4, hf4⟩ :=
    flp_a_load_add_c R A u Dc hw dvWorkG dvCurFg 2 (by decide) om r3 hw3_lt h3_fg
      h32_fg (flp_add_lt_of_le (by decide) hfg_w)
      ((h3_hi _ (flp_ge_add h300_fg 2)).trans hf_vt) (flp_rem_take b3)
  have b4 := flp_rem_step b3 hr4
  have h4_fg : w4 dvCurFg = oldFg := (hf4 dvCurFg (by decide) (by decide)).trans h3_fg
  have h4_hi : ∀ x, 300 ≤ x → w4 x = wm x := fun x hx =>
    (flp_fr_hi (by decide) hf4 hx).trans (h3_hi x hx)
  obtain ⟨w5, r5, he5, hr5, hw5_lt, hv5, hf5⟩ :=
    flp_a_load_add_c R A u Dc hw dvWorkF dvCurFg 3 (by decide) om r4 hw4_lt h4_fg
      h32_fg (flp_add_lt_of_le (by decide) hfg_w)
      ((h4_hi _ (flp_ge_add h300_fg 3)).trans hf_at) (flp_rem_take b4)
  have b5 := flp_rem_step b4 hr5
  have hfr05 : ∀ x, 32 ≤ x → x ∉ [dvCurOps2, dvDescPtr, dvTmpD, dvWorkG, dvWorkF] →
      w5 x = wm x := fun x hx hn =>
    (hf5 x hx (flp_ne_of_not_mem (by decide) hn)).trans
      ((hf4 x hx (flp_ne_of_not_mem (by decide) hn)).trans
        ((hf3 x hx (flp_ne_of_not_mem (by decide) hn)).trans
          ((hf2 x hx (flp_ne_of_not_mem (by decide) hn)).trans
            (hf1 x hx (flp_ne_of_not_mem (by decide) hn)))))
  have h5_hp : w5 dvHeap = hpInit := (hfr05 dvHeap (by decide) (by decide)).trans hHp
  have h5_p2 : w5 dvP2 = numV := (hfr05 dvP2 (by decide) (by decide)).trans hP2
  obtain ⟨w6, r6, he6, hr6, hw6_lt, hv6, hf6⟩ :=
    flp_a_var R A u Dc hw dvWorkA dvHeap (by decide) om r5 hw5_lt h5_hp (flp_rem_take b5)
  have b6 := flp_rem_step b5 hr6
  have h6_hp : w6 dvHeap = hpInit := (hf6 dvHeap (by decide) (by decide)).trans h5_hp
  have h6_p2 : w6 dvP2 = numV := (hf6 dvP2 (by decide) (by decide)).trans h5_p2
  have hai_w : hpInit + 2 * numV + 2 * numV < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_add_right _ _) hpV0_w
  obtain ⟨w7, r7, he7, hr7, hw7_lt, hv7, hf7⟩ :=
    flp_a_add_mul R A u Dc hw dvWorkB dvHeap 2 dvP2 (by decide) (by decide) (by decide)
      om r6 hw6_lt h6_hp h6_p2 hNumV_half
      (lt_of_le_of_lt (Nat.le_add_right _ _) hai_w) (flp_rem_take b6)
  have b7 := flp_rem_step b6 hr7
  have h7_p2 : w7 dvP2 = numV := (hf7 dvP2 (by decide) (by decide)).trans h6_p2
  obtain ⟨w8, r8, he8, hr8, hw8_lt, hv8, hf8⟩ :=
    flp_a_add_mul R A u Dc hw dvWorkC dvWorkB 2 dvP2 (by decide) (by decide) (by decide)
      om r7 hw7_lt hv7 h7_p2 hNumV_half hai_w (flp_rem_take b7)
  have b8 := flp_rem_step b7 hr8
  have hfr58 : ∀ x, 32 ≤ x → x ∉ [dvWorkA, dvWorkB, dvWorkC] → w8 x = w5 x := fun x hx hn =>
    (hf8 x hx (flp_ne_of_not_mem (by decide) hn)).trans
      ((hf7 x hx (flp_ne_of_not_mem (by decide) hn)).trans
        (hf6 x hx (flp_ne_of_not_mem (by decide) hn)))
  have h5_td : w5 dvTmpD = numA :=
    (hf5 dvTmpD (by decide) (by decide)).trans ((hf4 dvTmpD (by decide) (by decide)).trans hv3)
  have h8_td : w8 dvTmpD = numA := (hfr58 dvTmpD (by decide) (by decide)).trans h5_td
  obtain ⟨w9, r9, he9, hr9, hw9_lt, hv9, hf9⟩ :=
    flp_a_add_mul R A u Dc hw dvHeap dvWorkC 3 dvTmpD (by decide) (by decide) (by decide)
      om r8 hw8_lt hv8 h8_td hNumA_half hpV0_w b8
  have hfr59 : ∀ x, 32 ≤ x → x ∉ [dvWorkA, dvWorkB, dvWorkC, dvHeap] → w9 x = w5 x :=
    fun x hx hn => (hf9 x hx (flp_ne_of_not_mem (by decide) hn)).trans
      (hfr58 x hx (flp_not_mem_sub (by decide) hn))
  refine ⟨w9, r9, fun ht => ?_, flp_pro_sub hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 hr9, hw9_lt,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hv9, ?_⟩
  · exact hMemStmt_seq_eq hw1 hwm he1 (hMemStmt_seq_eq hw1 hw1_lt he2
      (hMemStmt_seq_eq hw1 hw2_lt he3 (hMemStmt_seq_eq hw1 hw3_lt he4
        (hMemStmt_seq_eq hw1 hw4_lt he5 (hMemStmt_seq_eq hw1 hw5_lt he6
          (hMemStmt_seq_eq hw1 hw6_lt he7 (hMemStmt_seq_eq hw1 hw7_lt he8
            (hMemStmt_seq_eq hw1 hw8_lt he9 ht))))))))
  · exact (hfr59 dvCurOps2 (by decide) (by decide)).trans
      ((hf5 dvCurOps2 (by decide) (by decide)).trans
        ((hf4 dvCurOps2 (by decide) (by decide)).trans
          ((hf3 dvCurOps2 (by decide) (by decide)).trans
            ((hf2 dvCurOps2 (by decide) (by decide)).trans hv1))))
  · exact (hfr59 dvDescPtr (by decide) (by decide)).trans
      ((hf5 dvDescPtr (by decide) (by decide)).trans
        ((hf4 dvDescPtr (by decide) (by decide)).trans
          ((hf3 dvDescPtr (by decide) (by decide)).trans hv2)))
  · exact (hf9 dvTmpD (by decide) (by decide)).trans h8_td
  · exact (hfr59 dvWorkG (by decide) (by decide)).trans
      ((hf5 dvWorkG (by decide) (by decide)).trans hv4)
  · exact (hfr59 dvWorkF (by decide) (by decide)).trans hv5
  · exact (hf9 dvWorkA (by decide) (by decide)).trans
      ((hf8 dvWorkA (by decide) (by decide)).trans
        ((hf7 dvWorkA (by decide) (by decide)).trans hv6))
  · exact (hf9 dvWorkB (by decide) (by decide)).trans
      ((hf8 dvWorkB (by decide) (by decide)).trans hv7)
  · exact (hf9 dvWorkC (by decide) (by decide)).trans hv8
  · intro x hx hn
    exact (hfr59 x hx (flp_not_mem_sub (by decide) hn)).trans
      (hfr05 x hx (flp_not_mem_sub (by decide) hn))

private lemma flp_vb_budget (w sc : ℕ) :
    (66 * w + 204) + 78 + 138 + 138 + 138 + sc + sc ≤ 696 + 66 * w + 2 * sc := by omega

private lemma flp_vb_in_w {outP l od id' M : ℕ} (hl : l ≤ od + id')
    (h : outP + 2 * (od + id') < M) : outP + l + id' + od < M := by omega

private lemma flp_vb_out_w {outP od id' M : ℕ} (h : outP + 2 * (od + id') < M) :
    outP + od + id' < M := by omega

private lemma flp_vb_rg {x outP l1 l2 : ℕ} (h : x < outP ∨ outP + (l1 + l2) ≤ x) :
    (x < outP + l1 ∨ outP + l1 + l2 ≤ x) ∧ (x < outP ∨ outP + l1 ≤ x) := by omega

private lemma flp_eval_vertBody {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    {w0 : ℕ → ℕ} (om0 : ℕ → ℕ) (rem0 : ℕ) (hw0 : ∀ a, w0 a < 2 ^ w)
    (oldVTbl outHdrP inHdrP revArrPtr hpInit outP m numV numA maxDeg : ℕ)
    (outDeg inDeg oldOutP oldInP : ℕ)
    (oIdx : Fin outDeg → ℕ) (oRev : Fin outDeg → Bool)
    (iIdx : Fin inDeg → ℕ) (iRev : Fin inDeg → Bool)
    (outL inL : List ℕ)
    (hOutL : ((List.finRange outDeg).filterMap fun k =>
        if oRev k == false then some (oIdx k) else none) ++
      ((List.finRange inDeg).filterMap fun k =>
        if iRev k == true then some (iIdx k) else none) = outL)
    (hInL : ((List.finRange inDeg).filterMap fun k =>
        if iRev k == false then some (iIdx k) else none) ++
      ((List.finRange outDeg).filterMap fun k =>
        if oRev k == true then some (oIdx k) else none) = inL)
    (h300_vt : 300 ≤ oldVTbl) (hvt_end : oldVTbl + 5 * numV ≤ hpInit)
    (h300_rv : 300 ≤ revArrPtr) (hrv_end : revArrPtr + numA ≤ hpInit)
    (hinit_oh : hpInit ≤ outHdrP) (hoh_ih : outHdrP + 2 * numV ≤ inHdrP)
    (hih_op : inHdrP + 2 * numV ≤ outP)
    (hop_w : outP + 2 * (outDeg + inDeg) < 2 ^ w)
    (hm_lt : m < numV) (hNumV_half : numV < 2 ^ (w - 1))
    (hod_le : outDeg ≤ maxDeg) (hid_le : inDeg ≤ maxDeg) (hMaxDeg_half : maxDeg < 2 ^ (w - 1))
    (hr0 : w0 (oldVTbl + 5 * m) = outDeg) (hr1 : w0 (oldVTbl + 5 * m + 1) = inDeg)
    (hr3 : w0 (oldVTbl + 5 * m + 3) = oldOutP) (hr4 : w0 (oldVTbl + 5 * m + 4) = oldInP)
    (hOutS : 0 < outDeg → 300 ≤ oldOutP ∧ oldOutP + 2 * outDeg ≤ hpInit ∧
      ∀ k : Fin outDeg, w0 (oldOutP + 2 * k.val) = oIdx k)
    (hInS : 0 < inDeg → 300 ≤ oldInP ∧ oldInP + 2 * inDeg ≤ hpInit ∧
      ∀ k : Fin inDeg, w0 (oldInP + 2 * k.val) = iIdx k)
    (hoLt : ∀ k : Fin outDeg, oIdx k < numA) (hiLt : ∀ k : Fin inDeg, iIdx k < numA)
    (hoRv : ∀ k : Fin outDeg, w0 (revArrPtr + oIdx k) = 0 ↔ oRev k = false)
    (hiRv : ∀ k : Fin inDeg, w0 (revArrPtr + iIdx k) = 0 ↔ iRev k = false)
    (hWG : w0 dvWorkG = oldVTbl) (hWA : w0 dvWorkA = outHdrP) (hWB : w0 dvWorkB = inHdrP)
    (hCO : w0 dvCurOps2 = revArrPtr) (hV : w0 dvV = m) (hHp : w0 dvHeap = outP)
    (hrem0 : 696 + 66 * w + 2 * buildFlipSideCost maxDeg w ≤ rem0) :
    ∃ wG rG,
      evalMemStmt w R A u Dc hBuildFlipVertBody w0 om0 rem0 = some (wG, om0, rG) ∧
      rem0 - (696 + 66 * w + 2 * buildFlipSideCost maxDeg w) ≤ rG ∧
      wG dvHeap = outP + (outL.length + inL.length) ∧
      wG (outHdrP + 2 * m) = outP ∧ wG (outHdrP + 2 * m + 1) = outL.length ∧
      wG (inHdrP + 2 * m) = outP + outL.length ∧ wG (inHdrP + 2 * m + 1) = inL.length ∧
      (∀ j : Fin outL.length, wG (outP + j.val) = outL[j.val]'j.isLt) ∧
      (∀ j : Fin inL.length, wG (outP + outL.length + j.val) = inL[j.val]'j.isLt) ∧
      (∀ x, 32 ≤ x → x ∉ flp_vBodyClobs →
        (x < outHdrP + 2 * m ∨ outHdrP + 2 * m + 2 ≤ x) →
        (x < inHdrP + 2 * m ∨ inHdrP + 2 * m + 2 ≤ x) →
        (x < outP ∨ outP + (outL.length + inL.length) ≤ x) → wG x = w0 x) := by
  have hw1 : 1 ≤ w := flp_w1 hw
  have h300_init : 300 ≤ hpInit := le_trans h300_vt (le_trans (Nat.le_add_right _ _) hvt_end)
  have h300_oh : 300 ≤ outHdrP := le_trans h300_init hinit_oh
  have hoh_le_ih : outHdrP ≤ inHdrP := le_trans (Nat.le_add_right _ _) hoh_ih
  have hih_le_op : inHdrP ≤ outP := le_trans (Nat.le_add_right _ _) hih_op
  have hinit_ih : hpInit ≤ inHdrP := le_trans hinit_oh hoh_le_ih
  have hinit_op : hpInit ≤ outP := le_trans hinit_ih hih_le_op
  have h300_ih : 300 ≤ inHdrP := le_trans h300_oh hoh_le_ih
  have h300_op : 300 ≤ outP := le_trans h300_ih hih_le_op
  have hop_lt_w : outP < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hop_w
  have hinit_lt_w : hpInit < 2 ^ w := lt_of_le_of_lt hinit_op hop_lt_w
  have hvt_le_w : oldVTbl + 5 * numV ≤ 2 ^ w := le_of_lt (lt_of_le_of_lt hvt_end hinit_lt_w)
  have h300_vm : 300 ≤ oldVTbl + 5 * m := flp_ge_add h300_vt _
  have hOutL_le : outL.length ≤ outDeg + inDeg := by
    rw [← hOutL, List.length_append]
    exact Nat.add_le_add (le_trans (List.length_filterMap_le _ _) (by simp))
      (le_trans (List.length_filterMap_le _ _) (by simp))
  have hsb := flp_vb_budget w (buildFlipSideCost maxDeg w)
  have b0 := flp_assoc7 (le_trans hsb hrem0)
  obtain ⟨wA, rA, heA, hrA, hwA_lt, hvA, hfA⟩ :=
    flp_a_add_mul R A u Dc hw dvTmp5 dvWorkG 5 dvV (by decide) (by decide) (by decide)
      om0 rem0 hw0 hWG hV (lt_trans hm_lt hNumV_half)
      (flp_idx_lt0 hm_lt (by decide) hvt_le_w) (flp_rem_take b0)
  have b1 := flp_rem_step b0 hrA
  have hA_hi : ∀ x, 300 ≤ x → wA x = w0 x := fun _ hx => flp_fr_hi (by decide) hfA hx
  obtain ⟨wB, rB, heB, hrB, hwB_lt, hvB, hfB⟩ :=
    flp_a_load_v R A u Dc hw dvWorkH dvTmp5 (by decide) om0 rA hwA_lt hvA (flp_ge32 h300_vm)
      ((hA_hi _ h300_vm).trans hr0) (flp_rem_take b1)
  have b2 := flp_rem_step b1 hrB
  have hB_t5 : wB dvTmp5 = oldVTbl + 5 * m := (hfB dvTmp5 (by decide) (by decide)).trans hvA
  have hB_hi : ∀ x, 300 ≤ x → wB x = w0 x := fun x hx =>
    (flp_fr_hi (by decide) hfB hx).trans (hA_hi x hx)
  obtain ⟨wC, rC, heC, hrC, hwC_lt, hvC, hfC⟩ :=
    flp_a_load_add_c R A u Dc hw dvAux0 dvTmp5 1 (by decide) om0 rB hwB_lt hB_t5
      (flp_ge32 h300_vm) (flp_idx_lt hm_lt (by decide : 1 < 5) hvt_le_w)
      ((hB_hi _ (flp_ge_add h300_vm 1)).trans hr1) (flp_rem_take b2)
  have b3 := flp_rem_step b2 hrC
  have hC_t5 : wC dvTmp5 = oldVTbl + 5 * m := (hfC dvTmp5 (by decide) (by decide)).trans hB_t5
  have hC_hi : ∀ x, 300 ≤ x → wC x = w0 x := fun x hx =>
    (flp_fr_hi (by decide) hfC hx).trans (hB_hi x hx)
  obtain ⟨wD, rD, heD, hrD, hwD_lt, hvD, hfD⟩ :=
    flp_a_load_add_c R A u Dc hw dvTmp6 dvTmp5 3 (by decide) om0 rC hwC_lt hC_t5
      (flp_ge32 h300_vm) (flp_idx_lt hm_lt (by decide : 3 < 5) hvt_le_w)
      ((hC_hi _ (flp_ge_add h300_vm 3)).trans hr3) (flp_rem_take b3)
  have b4 := flp_rem_step b3 hrD
  have hD_t5 : wD dvTmp5 = oldVTbl + 5 * m := (hfD dvTmp5 (by decide) (by decide)).trans hC_t5
  have hD_hi : ∀ x, 300 ≤ x → wD x = w0 x := fun x hx =>
    (flp_fr_hi (by decide) hfD hx).trans (hC_hi x hx)
  obtain ⟨wE, rE, heE, hrE, hwE_lt, hvE, hfE⟩ :=
    flp_a_load_add_c R A u Dc hw dvTmp7 dvTmp5 4 (by decide) om0 rD hwD_lt hD_t5
      (flp_ge32 h300_vm) (flp_idx_lt hm_lt (by decide : 4 < 5) hvt_le_w)
      ((hD_hi _ (flp_ge_add h300_vm 4)).trans hr4) (flp_rem_take b4)
  have b5 := flp_rem_step b4 hrE
  have hfr0E : ∀ x, 32 ≤ x → x ∉ [dvTmp5, dvWorkH, dvAux0, dvTmp6, dvTmp7] → wE x = w0 x :=
    fun x hx hn =>
      (hfE x hx (flp_ne_of_not_mem (by decide) hn)).trans
        ((hfD x hx (flp_ne_of_not_mem (by decide) hn)).trans
          ((hfC x hx (flp_ne_of_not_mem (by decide) hn)).trans
            ((hfB x hx (flp_ne_of_not_mem (by decide) hn)).trans
              (hfA x hx (flp_ne_of_not_mem (by decide) hn)))))
  have hE_hi : ∀ x, 300 ≤ x → wE x = w0 x := fun x hx =>
    (flp_fr_hi (by decide) hfE hx).trans (hD_hi x hx)
  have hE_wh : wE dvWorkH = outDeg :=
    (hfE dvWorkH (by decide) (by decide)).trans ((hfD dvWorkH (by decide) (by decide)).trans
      ((hfC dvWorkH (by decide) (by decide)).trans hvB))
  have hE_ax : wE dvAux0 = inDeg :=
    (hfE dvAux0 (by decide) (by decide)).trans ((hfD dvAux0 (by decide) (by decide)).trans hvC)
  have hE_t6 : wE dvTmp6 = oldOutP := (hfE dvTmp6 (by decide) (by decide)).trans hvD
  have hE_wa : wE dvWorkA = outHdrP := (hfr0E dvWorkA (by decide) (by decide)).trans hWA
  have hE_wb : wE dvWorkB = inHdrP := (hfr0E dvWorkB (by decide) (by decide)).trans hWB
  have hE_v : wE dvV = m := (hfr0E dvV (by decide) (by decide)).trans hV
  have hE_hp : wE dvHeap = outP := (hfr0E dvHeap (by decide) (by decide)).trans hHp
  have hE_co : wE dvCurOps2 = revArrPtr := (hfr0E dvCurOps2 (by decide) (by decide)).trans hCO
  have ho_rv_lt : ∀ k : Fin outDeg, revArrPtr + oIdx k < hpInit := fun k =>
    lt_of_lt_of_le (Nat.add_lt_add_left (hoLt k) _) hrv_end
  have hi_rv_lt : ∀ k : Fin inDeg, revArrPtr + iIdx k < hpInit := fun k =>
    lt_of_lt_of_le (Nat.add_lt_add_left (hiLt k) _) hrv_end
  obtain ⟨wF, rF, heF, hrF, hF_hp, hF_o0, hF_o1, hF_ol, hfF⟩ :=
    evalMemStmt_hBuildFlipSide (R := R) (A := A) (u := u) (Dc := Dc) (om := om0) (rem := rE)
      hw dvWorkA dvTmp6 dvWorkH dvTmp7 dvAux0
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hwE_lt
      outHdrP m numV revArrPtr outP oldOutP outDeg oldInP inDeg maxDeg oIdx oRev iIdx iRev
      (fun k =>
        let ho := hOutS (Nat.zero_lt_of_lt k.isLt)
        (hE_hi _ (flp_ge_add ho.1 _)).trans (ho.2.2 k))
      (fun k => by rw [hE_hi _ (flp_ge_add h300_rv _)]; exact hoRv k)
      (fun k => lt_trans (ho_rv_lt k) hinit_lt_w)
      (fun k =>
        let hi := hInS (Nat.zero_lt_of_lt k.isLt)
        (hE_hi _ (flp_ge_add hi.1 _)).trans (hi.2.2 k))
      (fun k => by rw [hE_hi _ (flp_ge_add h300_rv _)]; exact hiRv k)
      (fun k => lt_trans (hi_rv_lt k) hinit_lt_w)
      h300_oh hm_lt (lt_of_le_of_lt (le_trans hoh_ih hih_le_op) hop_lt_w)
      (fun h => (hOutS h).1) (fun h => lt_of_le_of_lt (hOutS h).2.1 hinit_lt_w)
      (fun h => (hInS h).1) (fun h => lt_of_le_of_lt (hInS h).2.1 hinit_lt_w)
      (fun _ => h300_rv) h300_op (flp_vb_out_w hop_w)
      (fun h => Or.inr (le_trans (hOutS h).2.1 hinit_oh))
      (fun h => Or.inr (le_trans (hInS h).2.1 hinit_oh))
      (fun k => Or.inl (lt_of_lt_of_le (ho_rv_lt k) hinit_oh))
      (fun k => Or.inl (lt_of_lt_of_le (hi_rv_lt k) hinit_oh))
      (le_trans hoh_ih hih_le_op)
      (fun h => le_trans (hOutS h).2.1 hinit_op)
      (fun h => le_trans (hInS h).2.1 hinit_op)
      (fun k => lt_of_lt_of_le (ho_rv_lt k) hinit_op)
      (fun k => lt_of_lt_of_le (hi_rv_lt k) hinit_op)
      hod_le hid_le hMaxDeg_half hNumV_half hE_wa hE_v hE_t6 hE_wh hvE hE_ax hE_hp hE_co
      (flp_rem_take b5)
  have b6 := flp_rem_step b5 hrF
  have hwF_lt := (evalMemStmt_props w R A u Dc hw1 rE _ wE om0 wF om0 rF heF hwE_lt).2
  let inP := outP + outL.length
  have hop_le_inP : outP ≤ inP := Nat.le_add_right _ _
  have hinit_inP : hpInit ≤ inP := le_trans hinit_op hop_le_inP
  have hF_inP : wF dvHeap = inP := by dsimp only [inP]; rw [hF_hp, hOutL]
  have hF_reg : ∀ s, 32 ≤ s → s < 300 → s ∉ buildFlipSideClobs → wF s = wE s :=
    fun s hs1 hs2 hnt => hfF s hs1 hnt
      (Or.inl (flp_lt_300 hs2 (flp_ge_add h300_oh _))) (Or.inl (flp_lt_300 hs2 h300_op))
  have hF_old : ∀ x, 300 ≤ x → x < hpInit → wF x = w0 x := fun x hx hlt =>
    (hfF x (flp_ge32 hx) (flp_not_mem_300 flp_side_lt300 hx)
      (Or.inl (lt_of_lt_of_le hlt (le_trans hinit_oh (Nat.le_add_right _ _))))
      (Or.inl (lt_of_lt_of_le hlt hinit_op))).trans (hE_hi x hx)
  obtain ⟨wG, rG, heG, hrG, hG_hp, hG_i0, hG_i1, hG_il, hfG⟩ :=
    evalMemStmt_hBuildFlipSide (R := R) (A := A) (u := u) (Dc := Dc) (om := om0) (rem := rF)
      hw dvWorkB dvTmp7 dvAux0 dvTmp6 dvWorkH
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hwF_lt
      inHdrP m numV revArrPtr inP oldInP inDeg oldOutP outDeg maxDeg iIdx iRev oIdx oRev
      (fun k =>
        let hi := hInS (Nat.zero_lt_of_lt k.isLt)
        (hF_old _ (flp_ge_add hi.1 _) (flp_idx_lt0 k.isLt (by decide) hi.2.1)).trans (hi.2.2 k))
      (fun k => by rw [hF_old _ (flp_ge_add h300_rv _) (hi_rv_lt k)]; exact hiRv k)
      (fun k => lt_trans (hi_rv_lt k) hinit_lt_w)
      (fun k =>
        let ho := hOutS (Nat.zero_lt_of_lt k.isLt)
        (hF_old _ (flp_ge_add ho.1 _) (flp_idx_lt0 k.isLt (by decide) ho.2.1)).trans (ho.2.2 k))
      (fun k => by rw [hF_old _ (flp_ge_add h300_rv _) (ho_rv_lt k)]; exact hoRv k)
      (fun k => lt_trans (ho_rv_lt k) hinit_lt_w)
      h300_ih hm_lt (lt_of_le_of_lt hih_op hop_lt_w)
      (fun h => (hInS h).1) (fun h => lt_of_le_of_lt (hInS h).2.1 hinit_lt_w)
      (fun h => (hOutS h).1) (fun h => lt_of_le_of_lt (hOutS h).2.1 hinit_lt_w)
      (fun _ => h300_rv) (le_trans h300_op hop_le_inP) (flp_vb_in_w hOutL_le hop_w)
      (fun h => Or.inr (le_trans (hInS h).2.1 hinit_ih))
      (fun h => Or.inr (le_trans (hOutS h).2.1 hinit_ih))
      (fun k => Or.inl (lt_of_lt_of_le (hi_rv_lt k) hinit_ih))
      (fun k => Or.inl (lt_of_lt_of_le (ho_rv_lt k) hinit_ih))
      (le_trans hih_op hop_le_inP)
      (fun h => le_trans (hInS h).2.1 hinit_inP)
      (fun h => le_trans (hOutS h).2.1 hinit_inP)
      (fun k => lt_of_lt_of_le (hi_rv_lt k) hinit_inP)
      (fun k => lt_of_lt_of_le (ho_rv_lt k) hinit_inP)
      hid_le hod_le hMaxDeg_half hNumV_half
      ((hF_reg dvWorkB (by decide) (by decide) (by decide)).trans hE_wb)
      ((hF_reg dvV (by decide) (by decide) (by decide)).trans hE_v)
      ((hF_reg dvTmp7 (by decide) (by decide) (by decide)).trans hvE)
      ((hF_reg dvAux0 (by decide) (by decide) (by decide)).trans hE_ax)
      ((hF_reg dvTmp6 (by decide) (by decide) (by decide)).trans hE_t6)
      ((hF_reg dvWorkH (by decide) (by decide) (by decide)).trans hE_wh)
      hF_inP
      ((hF_reg dvCurOps2 (by decide) (by decide) (by decide)).trans hE_co)
      b6
  have hev_step : evalMemStmt w R A u Dc hBuildFlipVertBody w0 om0 rem0 = some (wG, om0, rG) :=
    hMemStmt_seq_eq hw1 hw0 heA (hMemStmt_seq_eq hw1 hwA_lt heB
      (hMemStmt_seq_eq hw1 hwB_lt heC (hMemStmt_seq_eq hw1 hwC_lt heD
        (hMemStmt_seq_eq hw1 hwD_lt heE (hMemStmt_seq_eq hw1 hwE_lt heF heG)))))
  have h300_ohm := flp_ge_add h300_oh (2 * m)
  have hohm0_ih : outHdrP + 2 * m < inHdrP := flp_idx_lt0 hm_lt (by decide) hoh_ih
  have hohm1_ih : outHdrP + 2 * m + 1 < inHdrP := flp_idx_lt hm_lt (by decide : 1 < 2) hoh_ih
  have hih_le_inP : inHdrP ≤ inP := le_trans hih_le_op hop_le_inP
  have hihm_le_op : inHdrP + 2 * m + 2 ≤ outP := flp_idx_le_end hm_lt hih_op
  refine ⟨wG, rG, hev_step, flp_sub7 hsb hrA hrB hrC hrD hrE hrF hrG,
    ?_, ?_, ?_, hG_i0, ?_, ?_, ?_, ?_⟩
  · rw [hG_hp, hInL]; exact Nat.add_assoc _ _ _
  · exact (hfG _ (flp_ge32 h300_ohm) (flp_not_mem_300 flp_side_lt300 h300_ohm)
      (Or.inl (lt_of_lt_of_le hohm0_ih (Nat.le_add_right _ _)))
      (Or.inl (lt_of_lt_of_le hohm0_ih hih_le_inP))).trans hF_o0
  · rw [← hOutL]
    exact (hfG _ (flp_ge32 (flp_ge_add h300_ohm 1))
      (flp_not_mem_300 flp_side_lt300 (flp_ge_add h300_ohm 1))
      (Or.inl (lt_of_lt_of_le hohm1_ih (Nat.le_add_right _ _)))
      (Or.inl (lt_of_lt_of_le hohm1_ih hih_le_inP))).trans hF_o1
  · rw [hG_i1, hInL]
  · intro j
    have h300j := flp_ge_add h300_op j.val
    rw [hfG _ (flp_ge32 h300j) (flp_not_mem_300 flp_side_lt300 h300j)
      (Or.inr (le_trans hihm_le_op (Nat.le_add_right _ _)))
      (Or.inl (Nat.add_lt_add_left j.isLt outP))]
    exact (hF_ol ⟨j.val, hOutL.symm ▸ j.isLt⟩).trans (flp_getElem_congr hOutL _)
  · intro j
    exact (hG_il ⟨j.val, hInL.symm ▸ j.isLt⟩).trans (flp_getElem_congr hInL _)
  · intro x hx hn ro ri rl
    obtain ⟨rlG, rlF⟩ := flp_vb_rg rl
    have fG := hfG x hx (flp_not_mem_sub (by decide) hn) ri (by rw [hInL]; exact rlG)
    have fF := hfF x hx (flp_not_mem_sub (by decide) hn) ro (by rw [hOutL]; exact rlF)
    exact fG.trans (fF.trans (hfr0E x hx (flp_not_mem_sub (by decide) hn)))

private lemma flp_vl_sc_le (w sc : ℕ) :
    696 + 66 * w + 2 * sc + 174 ≤ 900 + 200 * w + 2 * sc := by omega

private lemma flp_vl_op_w {hpInit numV numA pre od id' M : ℕ}
    (hpre : pre ≤ 4 * numA) (hod : od ≤ numA) (hid : id' ≤ numA)
    (h : hpInit + 4 * numV + 11 * numA < M) :
    hpInit + 2 * numV + 2 * numV + 3 * numA + pre + 2 * (od + id') < M := by omega

private lemma flp_eval_vertLoop {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    {sh : FGShape} (S : CanonSlots sh) (rev : sh.Arc → Prop) [DecidablePred rev]
    {numV numA : ℕ} (cV : Fin numV ≃ sh.Pos) (cA : Fin numA ≃ sh.Arc)
    {wm w9 : ℕ → ℕ} (om : ℕ → ℕ) (r9 : ℕ) (hw9 : ∀ a, w9 a < 2 ^ w)
    (oldFg revArrPtr hpLo mid1 hpInit maxDeg : ℕ)
    (vOutList vInList : Fin numV → List ℕ)
    (hvOut_eq : ∀ k : Fin numV, vOutList k =
      ((List.finRange (S.outDeg (cV k))).filterMap fun i =>
        if decide (rev (S.outSlots (cV k) i).1) == false then
          some (cA.symm (S.outSlots (cV k) i).1).val else none) ++
      ((List.finRange (S.inDeg (cV k))).filterMap fun i =>
        if decide (rev (S.inSlots (cV k) i).1) == true then
          some (cA.symm (S.inSlots (cV k) i).1).val else none))
    (hvIn_eq : ∀ k : Fin numV, vInList k =
      ((List.finRange (S.inDeg (cV k))).filterMap fun i =>
        if decide (rev (S.inSlots (cV k) i).1) == false then
          some (cA.symm (S.inSlots (cV k) i).1).val else none) ++
      ((List.finRange (S.outDeg (cV k))).filterMap fun i =>
        if decide (rev (S.outSlots (cV k) i).1) == true then
          some (cA.symm (S.outSlots (cV k) i).1).val else none))
    (hsum_vAlloc : ∑ k : Fin numV, ((vOutList k).length + (vInList k).length) ≤ 4 * numA)
    (h32_lo : 300 ≤ hpLo) (hMidInit : mid1 ≤ hpInit)
    (h32_rev : 300 ≤ revArrPtr) (hRevEnd : revArrPtr + numA ≤ hpInit)
    (hFG : FGMem wm oldFg S cV cA hpLo mid1)
    (hRevArr : ∀ e : Fin numA, wm (revArrPtr + e.val) = 0 ↔ ¬rev (cA e))
    (h9_hi : ∀ x, 300 ≤ x → x < hpInit → w9 x = wm x)
    (hMaxDeg : ∀ v, S.outDeg v ≤ maxDeg ∧ S.inDeg v ≤ maxDeg)
    (hMaxDeg_half : maxDeg < 2 ^ (w - 1)) (hNumV_half : numV < 2 ^ (w - 1))
    (hHp_w : hpInit + 4 * numV + 11 * numA < 2 ^ w)
    (h9_wg : w9 dvWorkG = wm (oldFg + 2)) (h9_wa : w9 dvWorkA = hpInit)
    (h9_wb : w9 dvWorkB = hpInit + 2 * numV) (h9_co2 : w9 dvCurOps2 = revArrPtr)
    (h9_p2 : w9 dvP2 = numV) (h9_hp : w9 dvHeap = hpInit + 2 * numV + 2 * numV + 3 * numA)
    (hrem : 126 + numV * (900 + 200 * w + 2 * buildFlipSideCost maxDeg w) ≤ r9) :
    let inHdrP := hpInit + 2 * numV
    let hpV0 := inHdrP + 2 * numV + 3 * numA
    let vAllocSz : Fin numV → ℕ := fun k => (vOutList k).length + (vInList k).length
    ∃ w10 r10,
      evalMemStmt w R A u Dc (hForRange dvV dvVBnd (eC 0) (eV dvP2) hBuildFlipVertBody)
        w9 om r9 = some (w10, om, r10) ∧
      r9 - (126 + numV * (900 + 200 * w + 2 * buildFlipSideCost maxDeg w)) ≤ r10 ∧
      w10 dvHeap = hpV0 + finPrefixTake vAllocSz numV ∧
      (∀ k : Fin numV,
        let outP := hpV0 + finPrefixTake vAllocSz k.val
        let inP := outP + (vOutList k).length
        w10 (hpInit + 2 * k.val) = outP ∧ w10 (hpInit + 2 * k.val + 1) = (vOutList k).length ∧
        w10 (inHdrP + 2 * k.val) = inP ∧ w10 (inHdrP + 2 * k.val + 1) = (vInList k).length ∧
        (∀ j : Fin (vOutList k).length, w10 (outP + j.val) = (vOutList k)[j.val]'j.isLt) ∧
        (∀ j : Fin (vInList k).length, w10 (inP + j.val) = (vInList k)[j.val]'j.isLt)) ∧
      (∀ x, 32 ≤ x → x ∉ flp_vLoopClobs →
        (x < hpInit ∨ hpV0 + finPrefixTake vAllocSz numV ≤ x) → w10 x = w9 x) := by
  intro inHdrP hpV0 vAllocSz
  have hw1 : 1 ≤ w := flp_w1 hw
  have hV_w : numV < 2 ^ w := flp_lt_of_half hw hNumV_half
  rcases hFG with ⟨_, _, hf_lo, hf_r0, hf_r1, hf_r2, hfg_v, _⟩
  have h300_vt : 300 ≤ wm (oldFg + 2) :=
    le_trans h32_lo (le_trans hf_lo (le_trans (Nat.le_add_right _ _) hf_r0))
  have hvt_end : wm (oldFg + 2) + 5 * numV ≤ hpInit :=
    le_trans hf_r1 (le_trans (Nat.le_add_right _ _) (le_trans hf_r2 hMidInit))
  have h300_init : 300 ≤ hpInit := le_trans h300_vt (le_trans (Nat.le_add_right _ _) hvt_end)
  have hinit_le_ih : hpInit ≤ inHdrP := Nat.le_add_right _ _
  have hih2_le_v0 : inHdrP + 2 * numV ≤ hpV0 := Nat.le_add_right _ _
  have hih_le_v0 : inHdrP ≤ hpV0 := le_trans (Nat.le_add_right _ _) hih2_le_v0
  have h300_ih : 300 ≤ inHdrP := le_trans h300_init hinit_le_ih
  have h300_v0 : 300 ≤ hpV0 := le_trans h300_ih hih_le_v0
  have hsum_od : ∑ k : Fin numV, S.outDeg (cV k) = numA := fg_sum_outDeg_eq S cV cA
  have hsum_id : ∑ k : Fin numV, S.inDeg (cV k) = numA := fg_sum_inDeg_eq S cV cA
  let sc := 696 + 66 * w + 2 * buildFlipSideCost maxDeg w
  have hcost_le : 126 + numV * (sc + 174) ≤
      126 + numV * (900 + 200 * w + 2 * buildFlipSideCost maxDeg w) :=
    Nat.add_le_add_left (Nat.mul_le_mul_left numV (flp_vl_sc_le w _)) 126
  let InvV : ℕ → (ℕ → ℕ) → Prop := fun n w0 =>
    n ≤ numV ∧ w0 dvVBnd = numV ∧ w0 dvV = numV - n ∧
    w0 dvHeap = hpV0 + finPrefixTake vAllocSz (numV - n) ∧
    (∀ k : Fin numV, k.val < numV - n →
      let outP := hpV0 + finPrefixTake vAllocSz k.val
      let inP := outP + (vOutList k).length
      w0 (hpInit + 2 * k.val) = outP ∧ w0 (hpInit + 2 * k.val + 1) = (vOutList k).length ∧
      w0 (inHdrP + 2 * k.val) = inP ∧ w0 (inHdrP + 2 * k.val + 1) = (vInList k).length ∧
      (∀ j : Fin (vOutList k).length, w0 (outP + j.val) = (vOutList k)[j.val]'j.isLt) ∧
      (∀ j : Fin (vInList k).length, w0 (inP + j.val) = (vInList k)[j.val]'j.isLt)) ∧
    (∀ x, 32 ≤ x → x ∉ flp_vLoopClobs →
      (x < hpInit ∨ hpV0 + finPrefixTake vAllocSz (numV - n) ≤ x) → w0 x = w9 x)
  have hfr_invV : ∀ n wA wB, (∀ x, 32 ≤ x → wA x = wB x) → InvV n wA → InvV n wB := by
    intro n wA wB heq ⟨hn, hb, hi, hhp, hk, hf⟩
    refine ⟨hn, (heq dvVBnd (by decide)).symm.trans hb, (heq dvV (by decide)).symm.trans hi,
      (heq dvHeap (by decide)).symm.trans hhp, fun k hkl => ?_,
      fun x hx hn' hrg => (heq x hx).symm.trans (hf x hx hn' hrg)⟩
    obtain ⟨o0, o1, i0, i1, ol, il⟩ := hk k hkl
    exact ⟨(heq _ (flp_ge32 (flp_ge_add h300_init _))).symm.trans o0,
      (heq _ (flp_ge32 (flp_ge_add2 h300_init _ 1))).symm.trans o1,
      (heq _ (flp_ge32 (flp_ge_add h300_ih _))).symm.trans i0,
      (heq _ (flp_ge32 (flp_ge_add2 h300_ih _ 1))).symm.trans i1,
      fun j => (heq _ (flp_ge32 (flp_ge_add2 h300_v0 _ _))).symm.trans (ol j),
      fun j => (heq _ (flp_ge32 (flp_ge_add (flp_ge_add2 h300_v0 _ _) _))).symm.trans (il j)⟩
  obtain ⟨w10, om10, r10, hev10, hr10, hInv10⟩ := evalMemStmt_hForRange_run (u := u) hw1
    dvV dvVBnd (flp_vin300 hw (by decide)) (flp_vin300 hw (by decide)) (by decide)
    (eC 0) (eV dvP2) hBuildFlipVertBody sc (by decide) (by decide) trivial
    (flp_vin300 hw (by decide)) w9 om r9 0 numV hw9 trivial
    (evalHExpr_const (Nat.two_pow_pos w))
    (fun w' hw' => ⟨trivial, flp_ev_var ((hw' dvP2 (by decide) (by decide)).trans h9_p2)⟩)
    (Nat.zero_le _) hV_w InvV hfr_invV
    (fun w0 hw0 => by
      refine ⟨Nat.sub_le _ _, ?_, ?_, ?_,
        fun _ hk => by rw [Nat.sub_zero, Nat.sub_self] at hk; exact absurd hk (Nat.not_lt_zero _),
        ?_⟩
      · rw [hw0 dvVBnd (by decide), Function.update_self]
      · rw [hw0 dvV (by decide), Function.update_of_ne (by decide), Function.update_self,
          Nat.sub_zero, Nat.sub_self]
      · rw [hw0 dvHeap (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), h9_hp, Nat.sub_zero, Nat.sub_self,
          finPrefixTake_zero, Nat.add_zero]
      · intro x hx hn _
        rw [hw0 x hx, Function.update_of_ne (flp_ne_of_not_mem (by decide) hn),
          Function.update_of_ne (flp_ne_of_not_mem (by decide) hn)])
    (fun _ _ ⟨hn, hb, hi, _⟩ => ⟨hb, hi, fun hp => hi ▸ flp_sub_lt hp hn⟩)
    (fun n w0 om0 rem0 hn ⟨hn_le, hb, hi, hhp, hk, hf⟩ hw0 hrem0 => by
      let m := numV - n
      have hm_lt : m < numV := flp_sub_lt hn hn_le
      let kv : Fin numV := ⟨m, hm_lt⟩
      let v := cV kv
      have hpre_le : finPrefixTake vAllocSz m ≤ 4 * numA :=
        le_trans (Nat.le_add_right _ (vAllocSz kv))
          (le_trans (finPrefixTake_add_le vAllocSz kv) hsum_vAlloc)
      have hod_A : S.outDeg v ≤ numA :=
        hsum_od ▸ Finset.single_le_sum (f := fun k => S.outDeg (cV k))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ kv)
      have hid_A : S.inDeg v ≤ numA :=
        hsum_id ▸ Finset.single_le_sum (f := fun k => S.inDeg (cV k))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ kv)
      let outP := hpV0 + finPrefixTake vAllocSz m
      have hv0_le_op : hpV0 ≤ outP := Nat.le_add_right _ _
      have h0_old : ∀ x, 300 ≤ x → x < hpInit → w0 x = wm x := fun x hx hlt =>
        (hf x (flp_ge32 hx) (flp_not_mem_300 flp_vLoop_lt300 hx) (Or.inl hlt)).trans
          (h9_hi x hx hlt)
      have h0_reg : ∀ s, 32 ≤ s → s < 300 → s ∉ flp_vLoopClobs → w0 s = w9 s :=
        fun s hs1 hs2 hnt => hf s hs1 hnt (Or.inl (flp_lt_300 hs2 h300_init))
      obtain ⟨r_od, r_id, _, r_op, r_ip⟩ := hfg_v kv
      have h0_v : w0 dvV = m := hi
      have hdeg_le := hMaxDeg v
      have h300_vm := flp_ge_add h300_vt (5 * m)
      obtain ⟨wG, rG, heG, hrG, hG_hp, hG_o0, hG_o1, hG_i0, hG_i1, hG_ol, hG_il, hfG⟩ :=
        flp_eval_vertBody R A u Dc hw om0 rem0 hw0
          (wm (oldFg + 2)) hpInit inHdrP revArrPtr hpInit outP m numV numA maxDeg
          (S.outDeg v) (S.inDeg v)
          (wm (wm (oldFg + 2) + 5 * m + 3)) (wm (wm (oldFg + 2) + 5 * m + 4))
          (fun j => (cA.symm (S.outSlots v j).1).val)
          (fun j => decide (rev (S.outSlots v j).1))
          (fun j => (cA.symm (S.inSlots v j).1).val)
          (fun j => decide (rev (S.inSlots v j).1))
          (vOutList kv) (vInList kv) (hvOut_eq kv).symm (hvIn_eq kv).symm
          h300_vt hvt_end h32_rev hRevEnd le_rfl le_rfl
          (le_trans hih2_le_v0 hv0_le_op)
          (flp_vl_op_w hpre_le hod_A hid_A hHp_w)
          hm_lt hNumV_half hdeg_le.1 hdeg_le.2 hMaxDeg_half
          ((h0_old _ h300_vm (flp_idx_lt0 hm_lt (by decide) hvt_end)).trans r_od)
          ((h0_old _ (flp_ge_add h300_vm 1)
            (flp_idx_lt hm_lt (by decide : 1 < 5) hvt_end)).trans r_id)
          (h0_old _ (flp_ge_add h300_vm 3) (flp_idx_lt hm_lt (by decide : 3 < 5) hvt_end))
          (h0_old _ (flp_ge_add h300_vm 4) (flp_idx_lt hm_lt (by decide : 4 < 5) hvt_end))
          (fun ho => by
            obtain ⟨hlo, hhi, hs⟩ := r_op ho
            have h3 := le_trans h32_lo hlo
            have he := le_trans hhi hMidInit
            exact ⟨h3, he, fun j =>
              (h0_old _ (flp_ge_add h3 _) (flp_idx_lt0 j.isLt (by decide) he)).trans (hs j).1⟩)
          (fun hi' => by
            obtain ⟨hlo, hhi, hs⟩ := r_ip hi'
            have h3 := le_trans h32_lo hlo
            have he := le_trans hhi hMidInit
            exact ⟨h3, he, fun j =>
              (h0_old _ (flp_ge_add h3 _) (flp_idx_lt0 j.isLt (by decide) he)).trans (hs j).1⟩)
          (fun j => (cA.symm (S.outSlots v j).1).isLt)
          (fun j => (cA.symm (S.inSlots v j).1).isLt)
          (fun j => by
            rw [h0_old _ (flp_ge_add h32_rev _)
              (lt_of_lt_of_le (Nat.add_lt_add_left (cA.symm (S.outSlots v j).1).isLt _) hRevEnd),
              hRevArr (cA.symm (S.outSlots v j).1), Equiv.apply_symm_apply]
            simp)
          (fun j => by
            rw [h0_old _ (flp_ge_add h32_rev _)
              (lt_of_lt_of_le (Nat.add_lt_add_left (cA.symm (S.inSlots v j).1).isLt _) hRevEnd),
              hRevArr (cA.symm (S.inSlots v j).1), Equiv.apply_symm_apply]
            simp)
          ((h0_reg dvWorkG (by decide) (by decide) (by decide)).trans h9_wg)
          ((h0_reg dvWorkA (by decide) (by decide) (by decide)).trans h9_wa)
          ((h0_reg dvWorkB (by decide) (by decide) (by decide)).trans h9_wb)
          ((h0_reg dvCurOps2 (by decide) (by decide) (by decide)).trans h9_co2)
          h0_v hhp hrem0
      have hm_eq : numV - (n - 1) = m + 1 := flp_sub_succ hn hn_le
      have hpre_succ : finPrefixTake vAllocSz (numV - (n - 1)) =
          finPrefixTake vAllocSz m + vAllocSz kv := by
        rw [hm_eq]; exact finPrefixTake_succ vAllocSz hm_lt
      have hohm_le_ih : hpInit + 2 * m + 2 ≤ inHdrP := flp_idx_le_end hm_lt le_rfl
      have hihm_le_v0 : inHdrP + 2 * m + 2 ≤ hpV0 := flp_idx_le_end hm_lt hih2_le_v0
      have hG_reg : ∀ s, 32 ≤ s → s < 300 → s ∉ flp_vBodyClobs → wG s = w0 s :=
        fun s hs1 hs2 hnt => hfG s hs1 hnt
          (Or.inl (flp_lt_300 hs2 (flp_ge_add h300_init _)))
          (Or.inl (flp_lt_300 hs2 (flp_ge_add h300_ih _)))
          (Or.inl (flp_lt_300 hs2 (le_trans h300_v0 hv0_le_op)))
      have hG_v : wG dvV = w0 dvV := hG_reg dvV (by decide) (by decide) (by decide)
      have hG_b : wG dvVBnd = w0 dvVBnd := hG_reg dvVBnd (by decide) (by decide) (by decide)
      refine ⟨wG, om0, rG, heG, hrG, hG_v, hG_b, flp_sub_pred_le hn_le, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Function.update_of_ne (by decide), hG_b, hb]
      · rw [Function.update_self, h0_v, hm_eq]
      · rw [Function.update_of_ne (by decide), hG_hp, hpre_succ]
        exact Nat.add_assoc _ _ _
      · intro k hkl
        rw [hm_eq] at hkl
        dsimp only
        have h300_ok := flp_ge_add h300_init (2 * k.val)
        have h300_ik := flp_ge_add h300_ih (2 * k.val)
        rw [Function.update_of_ne (flp_ne_300 (by decide) h300_ok),
          Function.update_of_ne (flp_ne_300 (by decide) (flp_ge_add h300_ok 1)),
          Function.update_of_ne (flp_ne_300 (by decide) h300_ik),
          Function.update_of_ne (flp_ne_300 (by decide) (flp_ge_add h300_ik 1))]
        by_cases hkl' : k.val < m
        · obtain ⟨o0, o1, i0, i1, ol, il⟩ := hk k hkl'
          have hpre_k : finPrefixTake vAllocSz k.val +
              ((vOutList k).length + (vInList k).length) ≤ finPrefixTake vAllocSz m :=
            (finPrefixTake_succ vAllocSz k.isLt) ▸
              finPrefixTake_mono vAllocSz (Nat.succ_le_of_lt hkl')
          have hG_oh : ∀ d, d < 2 → wG (hpInit + 2 * k.val + d) = w0 (hpInit + 2 * k.val + d) :=
            fun d hd =>
              have hlt : hpInit + 2 * k.val + d < hpInit + 2 * m := flp_idx_lt hkl' hd le_rfl
              have hlt_ih : hpInit + 2 * k.val + d < inHdrP :=
                lt_of_lt_of_le hlt (le_trans (Nat.le_add_right _ 2) hohm_le_ih)
              hfG _ (flp_ge32 (flp_ge_add h300_ok d))
                (flp_not_mem_300 flp_vBody_lt300 (flp_ge_add h300_ok d))
                (Or.inl hlt) (Or.inl (lt_of_lt_of_le hlt_ih (Nat.le_add_right _ _)))
                (Or.inl (lt_of_lt_of_le hlt_ih (le_trans hih_le_v0 hv0_le_op)))
          have hG_ih : ∀ d, d < 2 → wG (inHdrP + 2 * k.val + d) = w0 (inHdrP + 2 * k.val + d) :=
            fun d hd =>
              have hlt : inHdrP + 2 * k.val + d < inHdrP + 2 * m := flp_idx_lt hkl' hd le_rfl
              hfG _ (flp_ge32 (flp_ge_add h300_ik d))
                (flp_not_mem_300 flp_vBody_lt300 (flp_ge_add h300_ik d))
                (Or.inr (le_trans hohm_le_ih
                  (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
                (Or.inl hlt)
                (Or.inl (lt_of_lt_of_le hlt
                  (le_trans (Nat.le_add_right _ 2) (le_trans hihm_le_v0 hv0_le_op))))
          have hG_lp : ∀ x, hpV0 ≤ x → x < outP → wG x = w0 x := fun x hx1 hx2 =>
            hfG x (flp_ge32 (le_trans h300_v0 hx1))
              (flp_not_mem_300 flp_vBody_lt300 (le_trans h300_v0 hx1))
              (Or.inr (le_trans hohm_le_ih (le_trans hih_le_v0 hx1)))
              (Or.inr (le_trans hihm_le_v0 hx1)) (Or.inl hx2)
          refine ⟨(hG_oh 0 (by decide)).trans o0, (hG_oh 1 (by decide)).trans o1,
            (hG_ih 0 (by decide)).trans i0, (hG_ih 1 (by decide)).trans i1,
            fun j => ?_, fun j => ?_⟩
          · rw [Function.update_of_ne (flp_ne_300 (by decide) (flp_ge_add2 h300_v0 _ _))]
            have hj_lt : hpV0 + finPrefixTake vAllocSz k.val + j.val < outP := by
              rw [Nat.add_assoc]
              exact Nat.add_lt_add_left (lt_of_lt_of_le
                (Nat.add_lt_add_left (lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)) _) hpre_k) _
            exact (hG_lp _ (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hj_lt).trans
              (ol j)
          · rw [Function.update_of_ne (flp_ne_300 (by decide)
              (flp_ge_add (flp_ge_add2 h300_v0 _ _) _))]
            have hj_lt : hpV0 + finPrefixTake vAllocSz k.val + (vOutList k).length + j.val <
                outP := by
              rw [Nat.add_assoc, Nat.add_assoc]
              exact Nat.add_lt_add_left (lt_of_lt_of_le
                (Nat.add_lt_add_left (Nat.add_lt_add_left j.isLt _) _) hpre_k) _
            exact (hG_lp _ (le_trans (Nat.le_add_right _ _)
              (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) hj_lt).trans (il j)
        · have hkfin : k = kv := Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp hkl)
            (Nat.le_of_not_lt hkl'))
          subst hkfin
          refine ⟨hG_o0, hG_o1, hG_i0, hG_i1, fun j => ?_, fun j => ?_⟩
          · rw [Function.update_of_ne (flp_ne_300 (by decide) (flp_ge_add2 h300_v0 _ _))]
            exact hG_ol j
          · rw [Function.update_of_ne (flp_ne_300 (by decide)
              (flp_ge_add (flp_ge_add2 h300_v0 _ _) _))]
            exact hG_il j
      · intro x hx hn' hrg
        rw [Function.update_of_ne (flp_ne_of_not_mem (by decide) hn')]
        rw [hpre_succ] at hrg
        have hG_x : wG x = w0 x := hfG x hx (flp_not_mem_sub (by decide) hn')
          (hrg.imp (fun h => lt_of_lt_of_le h (Nat.le_add_right _ _))
            (fun h => le_trans hohm_le_ih (le_trans hih_le_v0
              (le_trans (Nat.le_add_right _ _) h))))
          (hrg.imp (fun h => lt_of_lt_of_le h (le_trans hinit_le_ih (Nat.le_add_right _ _)))
            (fun h => le_trans hihm_le_v0 (le_trans (Nat.le_add_right _ _) h)))
          (hrg.imp (fun h => lt_of_lt_of_le h
              (le_trans hinit_le_ih (le_trans hih_le_v0 hv0_le_op)))
            (fun h => (Nat.add_assoc _ _ _).symm ▸ h))
        exact hG_x.trans (hf x hx hn' (hrg.imp id fun h =>
          le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) h)))
    (by
      change (18 + 24) + (24 + 24) + ((numV - 0) * (sc + 174) + 36) ≤ r9
      rw [flp_for_cost]; exact le_trans hcost_le hrem)
  have hom10 : om10 = om := evalMemStmt_hForRange_om_eq hw1 flp_vertBody_noStoreOut hev10
  rw [hom10] at hev10
  change r9 - ((18 + 24) + (24 + 24) + ((numV - 0) * (sc + 174) + 36)) ≤ r10 at hr10
  rw [flp_for_cost] at hr10
  obtain ⟨_, _, _, h10_hp, h10_k, h10_f⟩ := hInv10
  rw [Nat.sub_zero] at h10_hp h10_k h10_f
  exact ⟨w10, r10, hev10, flp_sub_mono hr10 hcost_le, h10_hp, fun k => h10_k k k.isLt, h10_f⟩

private lemma flp_eval_postFG {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    {w12 : ℕ → ℕ} (om : ℕ → ℕ) (r12 : ℕ) (hw12 : ∀ a, w12 a < 2 ^ w)
    (midFG nBitsP naoP revArrPtr hpLo numV numA : ℕ)
    (p0Fn p1Fn : Fin numA → ℕ) (revFn : Fin numA → Bool)
    (h300_nao : 300 ≤ naoP) (hnao_end : naoP + 2 * numA ≤ midFG)
    (h300_rv : 300 ≤ revArrPtr) (hrv_end : revArrPtr + numA ≤ midFG)
    (hmidPre_w : midFG + numV + 2 * numA < 2 ^ w)
    (hNumV_w : numV < 2 ^ w) (hNumA_half : numA < 2 ^ (w - 1))
    (hNao : ∀ e : Fin numA, w12 (naoP + 2 * e.val) = p0Fn e ∧
      w12 (naoP + 2 * e.val + 1) = p1Fn e)
    (hRv : ∀ e : Fin numA, w12 (revArrPtr + e.val) = 0 ↔ revFn e = false)
    (hHp : w12 dvHeap = midFG) (hP2 : w12 dvP2 = numV) (hTD : w12 dvTmpD = numA)
    (hWD : w12 dvWorkD = nBitsP) (hWE : w12 dvWorkE = naoP)
    (hCO : w12 dvCurOps2 = revArrPtr) (hDP : w12 dvDescPtr = hpLo)
    (hrem : 884 + 66 * w + numV * fillIdStepCost + numA * (1158 + 132 * w) ≤ r12) :
    let tgtP := midFG + numV
    let midPre := tgtP + 2 * numA
    ∃ w20 r20,
      (∀ {tail : MemStmt} {wf of' : ℕ → ℕ} {rf : ℕ},
        evalMemStmt w R A u Dc tail w20 om r20 = some (wf, of', rf) →
        evalMemStmt w R A u Dc (mSeqList
          [ hAssign dvWorkB (eV dvHeap),
            hFillIdArr (eV dvWorkB) (eV dvP2),
            hAssign dvHeap (eAdd (eV dvWorkB) (eV dvP2)),
            hAssign dvWorkC (eV dvHeap),
            hBuildFlipTgt,
            hAssign dvHeap (eAdd (eV dvWorkC) (eMul (eC 2) (eV dvTmpD))),
            hAssign dvWorkA (eV dvWorkD),
            hAssign dvWorkD (eV dvDescPtr),
            tail ]) w12 om r12 = some (wf, of', rf)) ∧
      r12 - (884 + 66 * w + numV * fillIdStepCost + numA * (1158 + 132 * w)) ≤ r20 ∧
      (∀ a, w20 a < 2 ^ w) ∧
      w20 dvWorkA = nBitsP ∧ w20 dvWorkB = midFG ∧ w20 dvWorkC = tgtP ∧
      w20 dvWorkD = hpLo ∧ w20 dvHeap = midPre ∧
      (∀ k : Fin numV, w20 (midFG + k.val) = k.val) ∧
      (∀ e : Fin numA,
        w20 (tgtP + 2 * e.val) = (if revFn e then p1Fn e else p0Fn e) ∧
        w20 (tgtP + 2 * e.val + 1) = (if revFn e then p0Fn e else p1Fn e)) ∧
      (∀ x, 32 ≤ x → x ∉ flp_postClobs → (x < midFG ∨ midPre ≤ x) → w20 x = w12 x) := by
  intro tgtP midPre
  have hw1 : 1 ≤ w := by omega
  have h300_mid : 300 ≤ midFG := by omega
  have h1216_lt300 : ∀ y ∈ [dvWorkB, dvHeap, dvWorkC] ++ fillIdArrClobs, y < 300 := by decide
  have h17_lt300 : ∀ y ∈ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4], y < 300 := by decide
  obtain ⟨w13, r13, he13, hr13, hw13_lt, hv13, hf13⟩ :=
    flp_a_var R A u Dc hw dvWorkB dvHeap (by decide) om r12 hw12 hHp (by omega)
  have h13_p2 : w13 dvP2 = numV := (hf13 dvP2 (by decide) (by decide)).trans hP2
  obtain ⟨w14, r14, he14, hr14, h14_ov, hf14⟩ :=
    evalMemStmt_hFillIdArr (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r13)
      (by omega) (eV dvWorkB) (eV dvP2) (by decide) (by decide)
      (flp_vin300 hw (by decide)) (flp_vin300 hw (by decide)) hw13_lt midFG numV
      (fun _ => h300_mid) (fun _ => by omega) hNumV_w
      ⟨trivial, flp_ev_var hv13⟩
      (fun w' hw' => ⟨trivial, flp_ev_var
        ((hw' dvP2 (by decide) (by decide) (by decide)).trans h13_p2)⟩)
      (by change 200 + 24 + 24 + numV * fillIdStepCost ≤ r13; omega)
  change r13 - (200 + 24 + 24 + numV * fillIdStepCost) ≤ r14 at hr14
  have hw14_lt := (evalMemStmt_props w R A u Dc hw1 r13 _ w13 om w14 om r14 he14 hw13_lt).2
  have h14_wb : w14 dvWorkB = midFG :=
    (hf14 dvWorkB (by decide) (by decide) (Or.inl (by dsimp [dvWorkB]; omega))).trans hv13
  have h14_p2 : w14 dvP2 = numV :=
    (hf14 dvP2 (by decide) (by decide) (Or.inl (by dsimp [dvP2]; omega))).trans h13_p2
  obtain ⟨w15, r15, he15, hr15, hw15_lt, hv15, hf15⟩ :=
    flp_a_add_v R A u Dc hw dvHeap dvWorkB dvP2 (by decide) (by decide)
      om r14 hw14_lt h14_wb h14_p2 (by omega) (by omega)
  obtain ⟨w16, r16, he16, hr16, hw16_lt, hv16, hf16⟩ :=
    flp_a_var R A u Dc hw dvWorkC dvHeap (by decide) om r15 hw15_lt hv15 (by omega)
  have hfr1216 : ∀ x, 32 ≤ x → x ∉ [dvWorkB, dvHeap, dvWorkC] ++ fillIdArrClobs →
      (x < midFG ∨ tgtP ≤ x) → w16 x = w12 x := fun x hx hn hrg =>
    (hf16 x hx (flp_ne_of_not_mem (by decide) hn)).trans
      ((hf15 x hx (flp_ne_of_not_mem (by decide) hn)).trans
        ((hf14 x hx (flp_not_mem_sub (by decide) hn) hrg).trans
          (hf13 x hx (flp_ne_of_not_mem (by decide) hn))))
  have h16_reg : ∀ s, 32 ≤ s → s < 300 → s ∉ [dvWorkB, dvHeap, dvWorkC] ++ fillIdArrClobs →
      w16 s = w12 s := fun s hs1 hs2 hnt => hfr1216 s hs1 hnt (Or.inl (by omega))
  have h16_old : ∀ x, 300 ≤ x → x < midFG → w16 x = w12 x := fun x hx hlt =>
    hfr1216 x (by omega) (flp_not_mem_300 h1216_lt300 hx) (Or.inl hlt)
  have h16_we : w16 dvWorkE = naoP :=
    (h16_reg dvWorkE (by decide) (by decide) (by decide)).trans hWE
  have h16_co : w16 dvCurOps2 = revArrPtr :=
    (h16_reg dvCurOps2 (by decide) (by decide) (by decide)).trans hCO
  have h16_td : w16 dvTmpD = numA := (h16_reg dvTmpD (by decide) (by decide) (by decide)).trans hTD
  obtain ⟨w17, r17, he17, hr17, h17_tgt, hf17⟩ :=
    flp_eval_hBuildFlipTgt_tight (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r16)
      hw hw16_lt naoP tgtP revArrPtr numA p0Fn p1Fn revFn
      (fun e => ⟨(h16_old _ (by omega) (by have := e.isLt; omega)).trans (hNao e).1,
        (h16_old _ (by omega) (by have := e.isLt; omega)).trans (hNao e).2⟩)
      (fun e => by rw [h16_old _ (by omega) (by have := e.isLt; omega)]; exact hRv e)
      (fun _ => h300_nao) (fun _ => by omega)
      (fun _ => by dsimp only [tgtP]; omega) (fun _ => hmidPre_w)
      (fun _ => h300_rv) (fun _ => by omega)
      (fun _ => Or.inl (by dsimp only [tgtP]; omega))
      (fun _ => Or.inl (by dsimp only [tgtP]; omega))
      hNumA_half h16_we hv16 h16_co h16_td (by omega)
  have hw17_lt := (evalMemStmt_props w R A u Dc hw1 r16 _ w16 om w17 om r17 he17 hw16_lt).2
  have h17_reg : ∀ s, 32 ≤ s → s < 300 → s ∉ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4] →
      w17 s = w16 s := fun s hs1 hs2 hnt => hf17 s hs1 hnt (Or.inl (by dsimp only [tgtP]; omega))
  have h17_wc : w17 dvWorkC = tgtP :=
    (h17_reg dvWorkC (by decide) (by decide) (by decide)).trans hv16
  have h17_td : w17 dvTmpD = numA :=
    (h17_reg dvTmpD (by decide) (by decide) (by decide)).trans h16_td
  obtain ⟨w18, r18, he18, hr18, hw18_lt, hv18, hf18⟩ :=
    flp_a_add_mul R A u Dc hw dvHeap dvWorkC 2 dvTmpD (by decide) (by decide) (by decide)
      om r17 hw17_lt h17_wc h17_td hNumA_half hmidPre_w (by omega)
  have h18_wd : w18 dvWorkD = nBitsP :=
    (hf18 dvWorkD (by decide) (by decide)).trans
      ((h17_reg dvWorkD (by decide) (by decide) (by decide)).trans
        ((h16_reg dvWorkD (by decide) (by decide) (by decide)).trans hWD))
  obtain ⟨w19, r19, he19, hr19, hw19_lt, hv19, hf19⟩ :=
    flp_a_var R A u Dc hw dvWorkA dvWorkD (by decide) om r18 hw18_lt h18_wd (by omega)
  have h19_dp : w19 dvDescPtr = hpLo :=
    (hf19 dvDescPtr (by decide) (by decide)).trans
      ((hf18 dvDescPtr (by decide) (by decide)).trans
        ((h17_reg dvDescPtr (by decide) (by decide) (by decide)).trans
          ((h16_reg dvDescPtr (by decide) (by decide) (by decide)).trans hDP)))
  obtain ⟨w20, r20, he20, hr20, hw20_lt, hv20, hf20⟩ :=
    flp_a_var R A u Dc hw dvWorkD dvDescPtr (by decide) om r19 hw19_lt h19_dp (by omega)
  have hfr1720 : ∀ x, 32 ≤ x → x ∉ [dvHeap, dvWorkA, dvWorkD] → w20 x = w17 x := fun x hx hn =>
    (hf20 x hx (flp_ne_of_not_mem (by decide) hn)).trans
      ((hf19 x hx (flp_ne_of_not_mem (by decide) hn)).trans
        (hf18 x hx (flp_ne_of_not_mem (by decide) hn)))
  have h1720_hi : ∀ x, 300 ≤ x → w20 x = w17 x := fun x hx =>
    hfr1720 x (by omega) (flp_not_mem_300 (by decide) hx)
  refine ⟨w20, r20, fun ht => ?_, by omega, hw20_lt, ?_, ?_, ?_, hv20, ?_, ?_, ?_, ?_⟩
  · exact hMemStmt_seq_eq hw1 hw12 he13 (hMemStmt_seq_eq hw1 hw13_lt he14
      (hMemStmt_seq_eq hw1 hw14_lt he15 (hMemStmt_seq_eq hw1 hw15_lt he16
        (hMemStmt_seq_eq hw1 hw16_lt he17 (hMemStmt_seq_eq hw1 hw17_lt he18
          (hMemStmt_seq_eq hw1 hw18_lt he19 (hMemStmt_seq_eq hw1 hw19_lt he20 ht)))))))
  · exact (hf20 dvWorkA (by decide) (by decide)).trans hv19
  · exact (hfr1720 dvWorkB (by decide) (by decide)).trans
      ((h17_reg dvWorkB (by decide) (by decide) (by decide)).trans
        ((hf16 dvWorkB (by decide) (by decide)).trans
          ((hf15 dvWorkB (by decide) (by decide)).trans h14_wb)))
  · exact (hfr1720 dvWorkC (by decide) (by decide)).trans h17_wc
  · exact (hf20 dvHeap (by decide) (by decide)).trans
      ((hf19 dvHeap (by decide) (by decide)).trans hv18)
  · intro k
    rw [h1720_hi _ (by omega),
      hf17 _ (by omega) (flp_not_mem_300 h17_lt300 (by omega))
        (Or.inl (by dsimp only [tgtP]; have := k.isLt; omega)),
      hf16 _ (by omega) (flp_ne_300 (by decide) (by omega)),
      hf15 _ (by omega) (flp_ne_300 (by decide) (by omega))]
    exact h14_ov k
  · intro e
    rw [h1720_hi _ (by dsimp only [tgtP]; omega), h1720_hi _ (by dsimp only [tgtP]; omega)]
    exact h17_tgt e
  · intro x hx hn hrg
    exact (hfr1720 x hx (flp_not_mem_sub (by decide) hn)).trans
      ((hf17 x hx (flp_not_mem_sub (by decide) hn)
        (by dsimp only [midPre, tgtP] at hrg ⊢; omega)).trans
        (hfr1216 x hx (flp_not_mem_sub (by decide) hn)
          (by dsimp only [midPre, tgtP] at hrg ⊢; omega)))

private lemma flp_cost_budget (numV numA maxDeg sumNextOps maxArgs w : ℕ) :
    (1170 + 198 * w) +
      (126 + numV * (900 + 200 * w + 2 * buildFlipSideCost maxDeg w)) +
      (126 + numA * (1434 + 132 * w)) +
      buildFGFromListsCost numV numA (2 * maxDeg) w +
      (884 + 66 * w + numV * fillIdStepCost + numA * (1158 + 132 * w)) +
      runUnitArcStepAndExecCost numV maxDeg sumNextOps maxArgs w + 48 ≤
    buildFlipCost numV numA maxDeg sumNextOps maxArgs w := by
  dsimp only [buildFlipCost]
  have hA : numA * (1434 + 132 * w) + numA * (1158 + 132 * w) ≤ numA * (2600 + 300 * w) := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left numA (by omega)
  omega

private lemma flp_hpV0_le (hpInit numV numA : ℕ) :
    hpInit + 2 * numV + 2 * numV + 3 * numA ≤ hpInit + (11 * numV + 18 * numA + 4) := by omega

private lemma flp_hpLoop_le (hpInit numV numA : ℕ) :
    hpInit + 4 * numV + 11 * numA ≤ hpInit + (11 * numV + 18 * numA + 4) := by omega

private lemma flp_fgEnd_le {hpInit hpFG0 numV numA : ℕ}
    (h : hpFG0 ≤ hpInit + 2 * numV + 2 * numV + 3 * numA + 4 * numA) :
    hpFG0 + 4 + 5 * numV + 3 * numA + numV + 2 * numA + 4 * numA ≤
      hpInit + 10 * numV + 16 * numA + 4 := by omega

private lemma flp_midFG_le_base (hpInit numV numA : ℕ) :
    hpInit + 10 * numV + 16 * numA + 4 ≤ hpInit + (11 * numV + 18 * numA + 4) := by omega

private lemma flp_midPre_le {hpInit midFG numV numA : ℕ}
    (h : midFG ≤ hpInit + 10 * numV + 16 * numA + 4) :
    midFG + numV + 2 * numA ≤ hpInit + (11 * numV + 18 * numA + 4) := by omega

lemma evalMemStmt_hBuildFlip {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {sh : FGShape} (S : CanonSlots sh) (rev : sh.Arc → Prop) [DecidablePred rev]
    {lib : List TermCircuit} (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    {F : sh.Factors} (C : CanonSymFactors S F lib)
    {numV numA : ℕ} (cV : Fin numV ≃ sh.Pos) (cA : Fin numA ≃ sh.Arc)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (oldFg opsPtr revArrPtr hpLo mid1 hpInit maxDeg maxArgs : ℕ)
    (hArgsC : ∀ v, ∀ op ∈ (C.p v).ops, op.argsLen ≤ maxArgs)
    (hArgs_half : maxArgs < 2 ^ (w - 1))
    (h32_lo : 300 ≤ hpLo) (hLoMid : hpLo ≤ mid1) (hMidInit : mid1 ≤ hpInit)
    (h32_ops : 300 ≤ opsPtr) (hOpsEnd : opsPtr + 4 * numV ≤ mid1)
    (h32_rev : 300 ≤ revArrPtr) (hRevEnd : revArrPtr + numA ≤ hpInit)
    (hFG : FGMem wm oldFg S cV cA hpLo mid1)
    (hOpsArr : OpsArrMem wm opsPtr numV cV C hpLo mid1)
    (hRevArr : ∀ e : Fin numA, wm (revArrPtr + e.val) = 0 ↔ ¬rev (cA e))
    (hMaxDeg : ∀ v, S.outDeg v ≤ maxDeg ∧ S.inDeg v ≤ maxDeg)
    (hMaxDeg_half : 2 * maxDeg < 2 ^ (w - 1))
    (hNumV_half : numV < 2 ^ (w - 1)) (hNumA_half : 3 * numA < 2 ^ (w - 1))
    (hNB_w : ∀ k : Fin numV, (S.flip rev).nBits (cV k) < 2 ^ w)
    (hWires : ∀ v, ((applyFlatStep (flatStep_flip S rev lib 2 hLibOK) heqLib hLibOK C).p v).numIn +
      ((applyFlatStep (flatStep_flip S rev lib 2 hLibOK) heqLib hLibOK C).p v).numHid < 2 ^ w)
    (hHpEnd : hpInit + (11 * numV + 18 * numA + 4) +
      (7 * numV + ∑ k : Fin numV, (3 * (S.outDeg (cV k) + S.inDeg (cV k)) + 3)) +
      (4 * numV + ∑ wIdx : Fin numV,
        (7 * ((applyFlatStep (flatStep_flip S rev lib 2 hLibOK) heqLib hLibOK C).p
          (cV wIdx)).ops.length +
          2 * (((applyFlatStep (flatStep_flip S rev lib 2 hLibOK) heqLib hLibOK C).p
            (cV wIdx)).ops.map (·.argsLen)).sum)) < 2 ^ w)
    (hFg : wm dvCurFg = oldFg) (hOps : wm dvCurOpsPtr = opsPtr)
    (hWA : wm dvWorkA = revArrPtr) (hP2 : wm dvP2 = numV)
    (hWD : wm dvWorkD = hpLo) (hHp : wm dvHeap = hpInit)
    {rem : ℕ}
    (hrem : buildFlipCost numV numA maxDeg
      (∑ wIdx : Fin numV, ((applyFlatStep (flatStep_flip S rev lib 2 hLibOK)
        heqLib hLibOK C).p (cV wIdx)).ops.length) maxArgs w ≤ rem) :
    let St := flatStep_flip S rev lib 2 hLibOK
    let Cnext := applyFlatStep St heqLib hLibOK C
    let S' := S.flip rev
    ∃ wm' rem',
      evalMemStmt w R A u Dc hBuildFlip wm om rem = some (wm', om, rem') ∧
      rem - buildFlipCost numV numA maxDeg
        (∑ wIdx : Fin numV, (Cnext.p (cV wIdx)).ops.length) maxArgs w ≤ rem' ∧
      FGMem wm' (wm' dvCurFg) S' cV cA hpLo (wm' dvHeap) ∧
      300 ≤ wm' dvCurOpsPtr ∧
      wm' dvCurOpsPtr + 4 * numV ≤ wm' dvHeap ∧
      OpsArrMem wm' (wm' dvCurOpsPtr) numV (sh := sh.flipShape rev) cV Cnext
        (wm' dvCurOpsPtr + 4 * numV) (wm' dvHeap) ∧
      hpInit ≤ wm' dvHeap ∧
      wm' dvHeap ≤ hpInit + (11 * numV + 18 * numA + 4) +
        (7 * numV + ∑ k : Fin numV, (3 * (S.outDeg (cV k) + S.inDeg (cV k)) + 3)) +
        (4 * numV + ∑ wIdx : Fin numV,
          (7 * (Cnext.p (cV wIdx)).ops.length +
            2 * ((Cnext.p (cV wIdx)).ops.map (·.argsLen)).sum)) ∧
      (∀ x, 32 ≤ x → x ∉ buildFlipClobs → (x < hpInit ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro St Cnext S'
  have hw1 : 1 ≤ w := flp_w1 hw
  have hA_half : numA < 2 ^ (w - 1) := flp_lt_of_mul3 hNumA_half
  have hV_w : numV < 2 ^ w := flp_lt_of_half hw hNumV_half
  have hMDeg_half : maxDeg < 2 ^ (w - 1) := flp_lt_of_mul2 hMaxDeg_half
  have h32_init : 300 ≤ hpInit := le_trans h32_lo (le_trans hLoMid hMidInit)
  let descSz := 7 * numV + ∑ k : Fin numV, (3 * (S.outDeg (cV k) + S.inDeg (cV k)) + 3)
  let opsSum := ∑ wIdx : Fin numV,
    (7 * (Cnext.p (cV wIdx)).ops.length + 2 * ((Cnext.p (cV wIdx)).ops.map (·.argsLen)).sum)
  let sumNextOps := ∑ wIdx : Fin numV, (Cnext.p (cV wIdx)).ops.length
  have hHpEnd' : hpInit + (11 * numV + 18 * numA + 4) + descSz + (4 * numV + opsSum) < 2 ^ w :=
    hHpEnd
  have hHpBase : hpInit + (11 * numV + 18 * numA + 4) < 2 ^ w :=
    lt_of_le_of_lt (le_trans (Nat.le_add_right _ descSz) (Nat.le_add_right _ (4 * numV + opsSum)))
      hHpEnd'
  let c1 := 1170 + 198 * w
  let c2 := 126 + numV * (900 + 200 * w + 2 * buildFlipSideCost maxDeg w)
  let c3 := 126 + numA * (1434 + 132 * w)
  let c4 := buildFGFromListsCost numV numA (2 * maxDeg) w
  let c5 := 884 + 66 * w + numV * fillIdStepCost + numA * (1158 + 132 * w)
  let c6 := runUnitArcStepAndExecCost numV maxDeg sumNextOps maxArgs w
  have hbudget : c1 + c2 + c3 + c4 + c5 + c6 + 48 ≤
      buildFlipCost numV numA maxDeg sumNextOps maxArgs w :=
    flp_cost_budget numV numA maxDeg sumNextOps maxArgs w
  have hb0 : c1 + (c2 + (c3 + (c4 + (c5 + (c6 + 48))))) ≤ rem :=
    flp_assoc7 (le_trans hbudget hrem)
  have ⟨_, hf_na, hf_lo, hf_r0, hf_r1, hf_r2, _, hfg_a⟩ := hFG
  let oldVTbl := wm (oldFg + 2)
  let oldATbl := wm (oldFg + 3)
  let inHdrP := hpInit + 2 * numV
  let arcInP := inHdrP + 2 * numV
  let hpV0 := arcInP + 3 * numA
  have h300_fg : 300 ≤ oldFg := le_trans h32_lo hf_lo
  have hfg4_le : oldFg + 4 ≤ hpInit :=
    le_trans hf_r0 (le_trans (Nat.le_add_right _ _)
      (le_trans hf_r1 (le_trans (Nat.le_add_right _ _) (le_trans hf_r2 hMidInit))))
  have h300_at : 300 ≤ oldATbl :=
    le_trans h300_fg (le_trans (Nat.le_add_right _ _)
      (le_trans hf_r0 (le_trans (Nat.le_add_right _ _) hf_r1)))
  have hat_le : oldATbl + 3 * numA ≤ hpInit := le_trans hf_r2 hMidInit
  have hpV0_w : hpV0 < 2 ^ w :=
    lt_of_le_of_lt (flp_hpV0_le hpInit numV numA) hHpBase
  have hpro_lt300 := flp_pro_lt300
  have hvl_lt300 := flp_vLoop_lt300
  have harc_lt300 := flp_arcs_l_lt300
  have hbfg_lt300 := flp_bfg_lt300
  have hpost_lt300 := flp_post_lt300
  have hrun_lt300 := flp_run_lt300
  obtain ⟨w9, r9, hpro_seq, hr9, hw9_lt, h9_co2, h9_dp, h9_td, h9_wg, h9_wf, h9_wa, h9_wb, h9_wc,
      h9_hp, hf9⟩ :=
    flp_eval_prologue R A u Dc hw om rem hwm oldFg oldVTbl oldATbl revArrPtr hpLo hpInit numV numA
      h300_fg (lt_of_le_of_lt (le_trans hfg4_le (Nat.le_add_right _ _)) hHpBase)
      hf_na rfl rfl hNumV_half hA_half hpV0_w hFg hWA hP2 hWD hHp
      (le_trans (Nat.le_add_right c1 _) hb0)
  have hb1 : c2 + (c3 + (c4 + (c5 + (c6 + 48)))) ≤ r9 := flp_rem_step hb0 hr9
  have h9_p2 : w9 dvP2 = numV := (hf9 dvP2 (by decide) (by decide)).trans hP2
  have h9_hi : ∀ x, 300 ≤ x → x < hpInit → w9 x = wm x := fun x hx _ =>
    hf9 x (le_trans (by decide) hx) (flp_not_mem_300 hpro_lt300 hx)
  let vOutList : Fin numV → List ℕ := fun k =>
    (flipOutList S rev (cV k)).map fun e => (cA.symm e.1).val
  let vInList : Fin numV → List ℕ := fun k =>
    (flipInList S rev (cV k)).map fun e => (cA.symm e.1).val
  let vAllocSz : Fin numV → ℕ := fun k => (vOutList k).length + (vInList k).length
  have hvOut_eq : ∀ k : Fin numV, vOutList k =
      ((List.finRange (S.outDeg (cV k))).filterMap fun i =>
        if decide (rev (S.outSlots (cV k) i).1) == false then
          some (cA.symm (S.outSlots (cV k) i).1).val else none) ++
      ((List.finRange (S.inDeg (cV k))).filterMap fun i =>
        if decide (rev (S.inSlots (cV k) i).1) == true then
          some (cA.symm (S.inSlots (cV k) i).1).val else none) := by
    intro k; dsimp only [vOutList, flipOutList]; rw [List.map_append]
    exact congrArg₂ List.append
      (list_map_filterMap_neg _ _ _ _ _ fun _ _ => rfl)
      (list_map_filterMap_pos _ _ _ _ _ fun _ _ => rfl)
  have hvIn_eq : ∀ k : Fin numV, vInList k =
      ((List.finRange (S.inDeg (cV k))).filterMap fun i =>
        if decide (rev (S.inSlots (cV k) i).1) == false then
          some (cA.symm (S.inSlots (cV k) i).1).val else none) ++
      ((List.finRange (S.outDeg (cV k))).filterMap fun i =>
        if decide (rev (S.outSlots (cV k) i).1) == true then
          some (cA.symm (S.outSlots (cV k) i).1).val else none) := by
    intro k; dsimp only [vInList, flipInList]; rw [List.map_append]
    exact congrArg₂ List.append
      (list_map_filterMap_neg _ _ _ _ _ fun _ _ => rfl)
      (list_map_filterMap_pos _ _ _ _ _ fun _ _ => rfl)
  have hvOut_len : ∀ k : Fin numV, (vOutList k).length = S'.outDeg (cV k) := fun k =>
    List.length_map _
  have hvIn_len : ∀ k : Fin numV, (vInList k).length = S'.inDeg (cV k) := fun k =>
    List.length_map _
  have hsum_vAlloc : ∑ k : Fin numV, vAllocSz k ≤ 4 * numA := by
    calc ∑ k : Fin numV, vAllocSz k
        ≤ ∑ k : Fin numV, 2 * (S.outDeg (cV k) + S.inDeg (cV k)) :=
          Finset.sum_le_sum fun k _ => by
            dsimp only [vAllocSz]; rw [hvOut_len k, hvIn_len k]
            have h1 := flip_outDeg_le S rev (cV k)
            have h2 := flip_inDeg_le S rev (cV k)
            rw [Nat.two_mul]; exact Nat.add_le_add h1 (h2.trans_eq (Nat.add_comm _ _))
      _ = 2 * (∑ k : Fin numV, S.outDeg (cV k) + ∑ k : Fin numV, S.inDeg (cV k)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = 4 * numA := by
          rw [fg_sum_outDeg_eq S cV cA, fg_sum_inDeg_eq S cV cA, ← Nat.two_mul, ← Nat.mul_assoc]
  obtain ⟨w10, r10, hev10, hr10, h10_hp, h10_k, hf10⟩ :=
    flp_eval_vertLoop R A u Dc hw S rev cV cA om r9 hw9_lt oldFg revArrPtr hpLo mid1 hpInit maxDeg
      vOutList vInList hvOut_eq hvIn_eq hsum_vAlloc h32_lo hMidInit h32_rev hRevEnd hFG hRevArr
      h9_hi hMaxDeg hMDeg_half hNumV_half
      (lt_of_le_of_lt (flp_hpLoop_le hpInit numV numA) hHpBase)
      h9_wg h9_wa h9_wb h9_co2 h9_p2 h9_hp (le_trans (Nat.le_add_right c2 _) hb1)
  have hb2 : c3 + (c4 + (c5 + (c6 + 48))) ≤ r10 := flp_rem_step hb1 hr10
  have hw10_lt := (evalMemStmt_props w R A u Dc hw1 r9 _ w9 om w10 om r10 hev10 hw9_lt).2
  let hpFG0 := hpV0 + finPrefixTake vAllocSz numV
  have hinit_le_ih : hpInit ≤ inHdrP := Nat.le_add_right _ _
  have hih_le_ai : inHdrP ≤ arcInP := Nat.le_add_right _ _
  have hai_le_v0 : arcInP ≤ hpV0 := Nat.le_add_right _ _
  have hv0_le_fg0 : hpV0 ≤ hpFG0 := Nat.le_add_right _ _
  have hinit_le_ai : hpInit ≤ arcInP := le_trans hinit_le_ih hih_le_ai
  have hinit_le_fg0 : hpInit ≤ hpFG0 := le_trans hinit_le_ai (le_trans hai_le_v0 hv0_le_fg0)
  have h300_ih : 300 ≤ inHdrP := le_trans h32_init hinit_le_ih
  have h300_ai : 300 ≤ arcInP := le_trans h32_init hinit_le_ai
  have h300_v0 : 300 ≤ hpV0 := le_trans h300_ai hai_le_v0
  have h300_fg0 : 300 ≤ hpFG0 := le_trans h300_v0 hv0_le_fg0
  have h10_hp_le : hpFG0 ≤ hpV0 + 4 * numA := by
    dsimp only [hpFG0]; rw [finPrefixTake_full]; exact Nat.add_le_add_left hsum_vAlloc hpV0
  have h10_reg : ∀ s, 32 ≤ s → s < 300 → s ∉ flp_vLoopClobs → w10 s = w9 s :=
    fun s hs1 hs2 hnt => hf10 s hs1 hnt (Or.inl (flp_lt_300 hs2 h32_init))
  have h10_old : ∀ x, 300 ≤ x → x < hpInit → w10 x = wm x := fun x hx hlt =>
    (hf10 x (le_trans (by decide) hx) (flp_not_mem_300 hvl_lt300 hx) (Or.inl hlt)).trans
      (h9_hi x hx hlt)
  have h10_wf : w10 dvWorkF = oldATbl :=
    (h10_reg dvWorkF (by decide) (by decide) (by decide)).trans h9_wf
  have h10_wc : w10 dvWorkC = arcInP :=
    (h10_reg dvWorkC (by decide) (by decide) (by decide)).trans h9_wc
  have h10_co : w10 dvCurOps2 = revArrPtr :=
    (h10_reg dvCurOps2 (by decide) (by decide) (by decide)).trans h9_co2
  have h10_td : w10 dvTmpD = numA :=
    (h10_reg dvTmpD (by decide) (by decide) (by decide)).trans h9_td
  let revFn : Fin numA → Bool := fun e => decide (rev (cA e))
  obtain ⟨w11, r11, hev11, hr11, h11_ai, hf11⟩ :=
    flp_eval_hBuildFlipArcs_tight (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r10)
      hw hw10_lt oldATbl arcInP revArrPtr numA
      (fun e => (cV.symm (sh.src (cA e))).val)
      (fun e => (cV.symm (sh.dst (cA e))).val)
      (fun e => sh.b (cA e)) revFn
      (fun e => by
        have he := e.isLt
        have hlt0 : oldATbl + 3 * e.val < hpInit := flp_idx_lt he (by decide : 0 < 3) hat_le
        have hlt1 : oldATbl + 3 * e.val + 1 < hpInit := flp_idx_lt he (by decide : 1 < 3) hat_le
        have hlt2 : oldATbl + 3 * e.val + 2 < hpInit := flp_idx_lt he (by decide : 2 < 3) hat_le
        rw [h10_old _ (le_trans h300_at (Nat.le_add_right _ _)) hlt0,
          h10_old _ (le_trans h300_at (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
            hlt1,
          h10_old _ (le_trans h300_at (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
            hlt2]
        exact hfg_a e)
      (fun e => by
        rw [h10_old _ (le_trans h32_rev (Nat.le_add_right _ _))
          (lt_of_lt_of_le (Nat.add_lt_add_left e.isLt _) hRevEnd), hRevArr e]
        simp [revFn])
      (fun _ => h300_at)
      (fun _ => lt_of_le_of_lt (le_trans hat_le (Nat.le_add_right _ _)) hHpBase)
      (fun _ => h300_ai) (fun _ => hpV0_w)
      (fun _ => h32_rev)
      (fun _ => lt_of_le_of_lt (le_trans hRevEnd (Nat.le_add_right _ _)) hHpBase)
      (fun _ => Or.inl (le_trans hat_le hinit_le_ai))
      (fun _ => Or.inl (le_trans hRevEnd hinit_le_ai))
      hA_half h10_wf h10_wc h10_co h10_td (le_trans (Nat.le_add_right c3 _) hb2)
  have hb3 : c4 + (c5 + (c6 + 48)) ≤ r11 := flp_rem_step hb2 hr11
  have hw11_lt := (evalMemStmt_props w R A u Dc hw1 r10 _ w10 om w11 om r11 hev11 hw10_lt).2
  have h11_reg : ∀ s, 32 ≤ s → s < 300 →
      s ∉ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5] → w11 s = w10 s :=
    fun s hs1 hs2 hnt => hf11 s hs1 hnt (Or.inl (flp_lt_300 hs2 h300_ai))
  have h11_lt_ai : ∀ x, 300 ≤ x → x < arcInP → w11 x = w10 x := fun x hx hlt =>
    hf11 x (le_trans (by decide) hx) (flp_not_mem_300 harc_lt300 hx) (Or.inl hlt)
  have h11_ge_v0 : ∀ x, hpV0 ≤ x → w11 x = w10 x := fun x hge =>
    hf11 x (le_trans (by decide) (le_trans h300_v0 hge))
      (flp_not_mem_300 harc_lt300 (le_trans h300_v0 hge)) (Or.inr hge)
  have h11_p2 : w11 dvP2 = numV :=
    (h11_reg dvP2 (by decide) (by decide) (by decide)).trans
      ((h10_reg dvP2 (by decide) (by decide) (by decide)).trans h9_p2)
  have h11_td : w11 dvTmpD = numA :=
    (h11_reg dvTmpD (by decide) (by decide) (by decide)).trans h10_td
  have h11_wa : w11 dvWorkA = hpInit :=
    (h11_reg dvWorkA (by decide) (by decide) (by decide)).trans
      ((h10_reg dvWorkA (by decide) (by decide) (by decide)).trans h9_wa)
  have h11_wb : w11 dvWorkB = inHdrP :=
    (h11_reg dvWorkB (by decide) (by decide) (by decide)).trans
      ((h10_reg dvWorkB (by decide) (by decide) (by decide)).trans h9_wb)
  have h11_wc : w11 dvWorkC = arcInP :=
    (h11_reg dvWorkC (by decide) (by decide) (by decide)).trans h10_wc
  have h11_hp : w11 dvHeap = hpFG0 :=
    (h11_reg dvHeap (by decide) (by decide) (by decide)).trans h10_hp
  have hMaxDeg' : ∀ w', S'.outDeg w' ≤ 2 * maxDeg ∧ S'.inDeg w' ≤ 2 * maxDeg := fun w' => by
    have hdl := hMaxDeg w'
    rw [Nat.two_mul]
    exact ⟨le_trans (flip_outDeg_le S rev w') (Nat.add_le_add hdl.1 hdl.2),
      le_trans (flip_inDeg_le S rev w') (Nat.add_le_add hdl.2 hdl.1)⟩
  have hsum_s' : ∑ k : Fin numV, 2 * (S'.outDeg (cV k) + S'.inDeg (cV k)) = 4 * numA := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib,
      fg_sum_outDeg_eq S' cV cA, fg_sum_inDeg_eq S' cV cA, ← Nat.two_mul, ← Nat.mul_assoc]
  have hfg_end_le : hpFG0 + 4 + 5 * numV + 3 * numA + numV + 2 * numA + 4 * numA ≤
      hpInit + 10 * numV + 16 * numA + 4 := flp_fgEnd_le h10_hp_le
  let nBitsP := hpFG0 + 4 + 5 * numV + 3 * numA
  let naoP := nBitsP + numV
  obtain ⟨w12, r12, hev12, hr12, h12_tfg, h12_nbP, h12_naoP, h12_hp_lo, h12_hp_hi, h12_FGM,
      h12_nb, h12_naos, hf12⟩ :=
    evalMemStmt_hBuildFGFromLists (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r11)
      hw S' cV cA hw11_lt hpInit inHdrP arcInP hpLo hpFG0 (2 * maxDeg)
      (fun k => hpV0 + finPrefixTake vAllocSz k.val)
      (fun k => hpV0 + finPrefixTake vAllocSz k.val + (vOutList k).length)
      h32_lo (le_trans hLoMid (le_trans hMidInit hinit_le_fg0))
      h32_init (le_trans hih_le_ai (le_trans hai_le_v0 hv0_le_fg0))
      h300_ih (le_trans hai_le_v0 hv0_le_fg0)
      h300_ai hv0_le_fg0
      (fun k => by
        have hk' := h10_k k
        rw [h11_lt_ai _ (le_trans h32_init (Nat.le_add_right _ _))
            (lt_of_lt_of_le (flp_idx_lt k.isLt (by decide : 0 < 2) le_rfl) hih_le_ai),
          h11_lt_ai _ (le_trans h32_init (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
            (lt_of_lt_of_le (flp_idx_lt k.isLt (by decide : 1 < 2) le_rfl) hih_le_ai),
          hk'.1, hk'.2.1, hvOut_len k]
        exact ⟨rfl, rfl⟩)
      (fun k _ => by
        have hk' := h10_k k
        have hpk : finPrefixTake vAllocSz k.val + ((vOutList k).length + (vInList k).length) ≤
            finPrefixTake vAllocSz numV :=
          (finPrefixTake_succ vAllocSz k.isLt) ▸
            finPrefixTake_mono vAllocSz (Nat.succ_le_of_lt k.isLt)
        refine ⟨le_trans h300_v0 (Nat.le_add_right _ _), ?_, fun j => ?_⟩
        · rw [← hvOut_len k, Nat.add_assoc]
          exact Nat.add_le_add_left (le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) hpk) _
        · rw [h11_ge_v0 _ (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))]
          have hj : j.val < (vOutList k).length := (hvOut_len k).symm ▸ j.isLt
          exact (hk'.2.2.2.2.1 ⟨j.val, hj⟩).trans (List.getElem_map _))
      (fun k => by
        have hk' := h10_k k
        rw [h11_lt_ai (inHdrP + 2 * k.val) (le_trans h300_ih (Nat.le_add_right _ _))
            (flp_idx_lt0 k.isLt (by decide) le_rfl),
          h11_lt_ai (inHdrP + 2 * k.val + 1)
            (le_trans h300_ih (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
            (flp_idx_lt k.isLt (by decide : 1 < 2) le_rfl),
          hk'.2.2.1, hk'.2.2.2.1, hvIn_len k]
        exact ⟨rfl, rfl⟩)
      (fun k _ => by
        have hk' := h10_k k
        have hpk : finPrefixTake vAllocSz k.val + ((vOutList k).length + (vInList k).length) ≤
            finPrefixTake vAllocSz numV :=
          (finPrefixTake_succ vAllocSz k.isLt) ▸
            finPrefixTake_mono vAllocSz (Nat.succ_le_of_lt k.isLt)
        refine ⟨le_trans h300_v0 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)),
          ?_, fun j => ?_⟩
        · rw [← hvIn_len k, Nat.add_assoc, Nat.add_assoc]
          exact Nat.add_le_add_left hpk _
        · rw [h11_ge_v0 _ (le_trans (Nat.le_add_right _ _)
            (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))]
          have hj : j.val < (vInList k).length := (hvIn_len k).symm ▸ j.isLt
          exact (hk'.2.2.2.2.2 ⟨j.val, hj⟩).trans (List.getElem_map _))
      (fun e => by
        obtain ⟨a0, a1, a2⟩ := h11_ai e
        rw [a0, a1, a2]
        refine ⟨?_, ?_, rfl⟩
        · change (if decide (rev (cA e)) = true then _ else _) =
            (cV.symm (if rev (cA e) then sh.dst (cA e) else sh.src (cA e))).val
          by_cases hre : rev (cA e) <;> simp [hre]
        · change (if decide (rev (cA e)) = true then _ else _) =
            (cV.symm (if rev (cA e) then sh.src (cA e) else sh.dst (cA e))).val
          by_cases hre : rev (cA e) <;> simp [hre])
      hMaxDeg' hMaxDeg_half hNumV_half hNumA_half
      (by
        rw [hsum_s']
        exact lt_of_le_of_lt (le_trans hfg_end_le (flp_midFG_le_base hpInit numV numA)) hHpBase)
      hNB_w h11_p2 h11_td h11_wa h11_wb h11_wc h11_hp
      (le_trans (Nat.le_add_right c4 _) hb3)
  have hb4 : c5 + (c6 + 48) ≤ r12 := flp_rem_step hb3 hr12
  have hw12_lt := (evalMemStmt_props w R A u Dc hw1 r11 _ w11 om w12 om r12 hev12 hw11_lt).2
  let midFG := w12 dvHeap
  have hfg0_le_nb : hpFG0 ≤ nBitsP :=
    le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have hnb_le_nao : nBitsP ≤ naoP := Nat.le_add_right _ _
  have hnao_le_mid : naoP + 2 * numA ≤ midFG := h12_hp_lo
  have hfg0_le_mid : hpFG0 ≤ midFG :=
    le_trans hfg0_le_nb (le_trans hnb_le_nao (le_trans (Nat.le_add_right _ _) hnao_le_mid))
  have hinit_le_mid : hpInit ≤ midFG := le_trans hinit_le_fg0 hfg0_le_mid
  have h300_nb : 300 ≤ nBitsP := le_trans h300_fg0 hfg0_le_nb
  have h300_nao : 300 ≤ naoP := le_trans h300_nb hnb_le_nao
  have h300_mid : 300 ≤ midFG := le_trans h300_fg0 hfg0_le_mid
  have hmidFG_le : midFG ≤ hpInit + 10 * numV + 16 * numA + 4 := by
    rw [hsum_s'] at h12_hp_hi
    exact le_trans h12_hp_hi hfg_end_le
  let tgtP := midFG + numV
  let midPre := tgtP + 2 * numA
  have hmidPre_le : midPre ≤ hpInit + (11 * numV + 18 * numA + 4) := flp_midPre_le hmidFG_le
  have hmidPre_w : midPre < 2 ^ w := lt_of_le_of_lt hmidPre_le hHpBase
  have hmid_le_pre : midFG ≤ midPre := le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hinit_le_pre : hpInit ≤ midPre := le_trans hinit_le_mid hmid_le_pre
  have h300_pre : 300 ≤ midPre := le_trans h300_mid hmid_le_pre
  have h12_reg : ∀ s, 32 ≤ s → s < 300 → s ∉ buildFGFromListsClobs → w12 s = w11 s :=
    fun s hs1 hs2 hnt => hf12 s hs1 hnt (Or.inl (flp_lt_300 hs2 h300_fg0))
  have h12_old : ∀ x, 300 ≤ x → x < hpInit → w12 x = wm x := fun x hx hlt =>
    (hf12 x (le_trans (by decide) hx) (flp_not_mem_300 hbfg_lt300 hx)
      (Or.inl (lt_of_lt_of_le hlt hinit_le_fg0))).trans
      ((h11_lt_ai x hx (lt_of_lt_of_le hlt hinit_le_ai)).trans (h10_old x hx hlt))
  have h12_p2 : w12 dvP2 = numV :=
    (h12_reg dvP2 (by decide) (by decide) (by decide)).trans h11_p2
  have h12_td : w12 dvTmpD = numA :=
    (h12_reg dvTmpD (by decide) (by decide) (by decide)).trans h11_td
  have h12_co : w12 dvCurOps2 = revArrPtr :=
    (h12_reg dvCurOps2 (by decide) (by decide) (by decide)).trans
      ((h11_reg dvCurOps2 (by decide) (by decide) (by decide)).trans h10_co)
  have h12_dp : w12 dvDescPtr = hpLo :=
    (h12_reg dvDescPtr (by decide) (by decide) (by decide)).trans
      ((h11_reg dvDescPtr (by decide) (by decide) (by decide)).trans
        ((h10_reg dvDescPtr (by decide) (by decide) (by decide)).trans h9_dp))
  have h12_cfg : w12 dvCurFg = oldFg :=
    (h12_reg dvCurFg (by decide) (by decide) (by decide)).trans
      ((h11_reg dvCurFg (by decide) (by decide) (by decide)).trans
        ((h10_reg dvCurFg (by decide) (by decide) (by decide)).trans
          ((hf9 dvCurFg (by decide) (by decide)).trans hFg)))
  have h12_ops : w12 dvCurOpsPtr = opsPtr :=
    (h12_reg dvCurOpsPtr (by decide) (by decide) (by decide)).trans
      ((h11_reg dvCurOpsPtr (by decide) (by decide) (by decide)).trans
        ((h10_reg dvCurOpsPtr (by decide) (by decide) (by decide)).trans
          ((hf9 dvCurOpsPtr (by decide) (by decide)).trans hOps)))
  let p0Fn : Fin numA → ℕ := fun e => w12 (naoP + 2 * e.val)
  let p1Fn : Fin numA → ℕ := fun e => w12 (naoP + 2 * e.val + 1)
  obtain ⟨w20, r20, hpost_seq, hr20, hw20_lt, h20_wa, h20_wb, h20_wc, h20_wd, h20_hp, h20_ov,
      h20_tg_raw, hf20⟩ :=
    flp_eval_postFG R A u Dc hw om r12 hw12_lt midFG nBitsP naoP revArrPtr hpLo numV numA
      p0Fn p1Fn revFn h300_nao hnao_le_mid h32_rev (le_trans hRevEnd hinit_le_mid)
      hmidPre_w hV_w hA_half (fun _ => ⟨rfl, rfl⟩)
      (fun e => by
        rw [h12_old _ (le_trans h32_rev (Nat.le_add_right _ _))
          (lt_of_lt_of_le (Nat.add_lt_add_left e.isLt _) hRevEnd), hRevArr e]
        simp [revFn])
      rfl h12_p2 h12_td h12_nbP h12_naoP h12_co h12_dp
      (le_trans (Nat.le_add_right c5 _) hb4)
  have hb5 : c6 + 48 ≤ r20 := flp_rem_step hb4 hr20
  have h20_reg : ∀ s, 32 ≤ s → s < 300 → s ∉ flp_postClobs → w20 s = w12 s :=
    fun s hs1 hs2 hnt => hf20 s hs1 hnt (Or.inl (flp_lt_300 hs2 h300_mid))
  have h20_lt_mid : ∀ x, 300 ≤ x → x < midFG → w20 x = w12 x := fun x hx hlt =>
    hf20 x (le_trans (by decide) hx) (flp_not_mem_300 hpost_lt300 hx) (Or.inl hlt)
  have h20_old : ∀ x, 300 ≤ x → x < hpInit → w20 x = wm x := fun x hx hlt =>
    (h20_lt_mid x hx (lt_of_lt_of_le hlt hinit_le_mid)).trans (h12_old x hx hlt)
  let tgtOut : Fin numA → ℕ := fun e => if rev (cA e) then p1Fn e else p0Fn e
  let tgtIn : Fin numA → ℕ := fun e => if rev (cA e) then p0Fn e else p1Fn e
  have h20_tg : ∀ e : Fin numA, w20 (tgtP + 2 * e.val) = tgtOut e ∧
      w20 (tgtP + 2 * e.val + 1) = tgtIn e := fun e => by
    rw [(h20_tg_raw e).1, (h20_tg_raw e).2]
    by_cases hre : rev (cA e) <;> simp [revFn, tgtOut, tgtIn, hre]
  have h20_fg_old : FGMem w20 oldFg S cV cA hpLo mid1 :=
    fgMem_frame hFG fun x hlo hhi =>
      h20_old x (le_trans h32_lo hlo) (lt_of_lt_of_le hhi hMidInit)
  have h20_ops_old : OpsArrMem w20 opsPtr numV cV C hpLo mid1 :=
    opsArrMem_frame cV hOpsArr
      (fun x hlo hhi => h20_old x (le_trans h32_ops hlo)
        (lt_of_lt_of_le (lt_of_lt_of_le hhi hOpsEnd) hMidInit))
      (fun x hlo hhi => h20_old x (le_trans h32_lo hlo) (lt_of_lt_of_le hhi hMidInit))
  let sh' := sh.flipShape rev
  have hnao_out : ∀ e : Fin numA,
      p0Fn e = S'.outOff (sh'.src (cA e)) ((S'.outSlots (sh'.src (cA e))).symm ⟨cA e, rfl⟩) :=
    fun e => let ⟨⟨_, _, h0, heq0⟩, _⟩ := h12_naos e
      heq0.trans (canonSlots_outOff_eq_of_slot S' h0)
  have hnao_in : ∀ e : Fin numA,
      p1Fn e = S'.inOff (sh'.dst (cA e)) ((S'.inSlots (sh'.dst (cA e))).symm ⟨cA e, rfl⟩) :=
    fun e => let ⟨_, ⟨_, _, h1, heq1⟩⟩ := h12_naos e
      heq1.trans (canonSlots_inOff_eq_of_slot S' h1)
  have htOut : ∀ e, tgtOut e = flipTgtOut S rev cA e := fun e => by
    dsimp only [tgtOut, flipTgtOut, flipArcOut]; rw [hnao_out e, hnao_in e]
  have htIn : ∀ e, tgtIn e = flipTgtIn S rev cA e := fun e => by
    dsimp only [tgtIn, flipTgtIn, flipArcIn]; rw [hnao_out e, hnao_in e]
  have hnb_end_mid : nBitsP + numV ≤ midFG :=
    le_trans (Nat.le_add_right naoP _) hnao_le_mid
  obtain ⟨w21, r21, hev21, hr21, h21_ops_lo, h21_ops_hi, h21_hp_lo, h21_hp_hi, h21_opsArr,
      hf21⟩ :=
    evalMemStmt_hRunUnitArcStepAndExec (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r20)
      hw heqLib hLibOK C St cV cA cV id (fun _ => rfl) tgtOut tgtIn
      (fun _ => rfl) (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩)
      (fun w' => flatStep_flip_hCp S rev lib 2 hLibOK cA tgtOut tgtIn htOut htIn w' _)
      hw20_lt oldFg opsPtr nBitsP midFG tgtP hpLo mid1 midPre maxDeg maxArgs
      hArgsC hArgs_half h32_lo hLoMid (le_trans hMidInit hinit_le_pre)
      h32_ops hOpsEnd h300_nb (le_trans hnb_end_mid hmid_le_pre)
      h300_mid (Nat.le_add_right tgtP _) (le_trans h300_mid (Nat.le_add_right _ _)) le_rfl
      h20_fg_old h20_ops_old
      (fun k => (h20_lt_mid _ (le_trans h300_nb (Nat.le_add_right _ _))
        (lt_of_lt_of_le (Nat.add_lt_add_left k.isLt _) hnb_end_mid)).trans (h12_nb k))
      (fun k => by simpa [cV.symm_apply_apply] using h20_ov k)
      h20_tg hMaxDeg hMDeg_half hNumV_half hA_half hNumV_half hWires
      (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hmidPre_le descSz)
        (4 * numV + opsSum)) hHpEnd')
      ((h20_reg dvCurFg (by decide) (by decide) (by decide)).trans h12_cfg)
      ((h20_reg dvCurOpsPtr (by decide) (by decide) (by decide)).trans h12_ops)
      ((h20_reg dvP2 (by decide) (by decide) (by decide)).trans h12_p2)
      h20_wa h20_wb h20_wc h20_wd h20_hp (le_trans (Nat.le_add_right c6 _) hb5)
  have hb6 : 48 ≤ r21 := flp_rem_step hb5 hr21
  have hw21_lt := (evalMemStmt_props w R A u Dc hw1 r20 _ w20 om w21 om r21 hev21 hw20_lt).2
  have h21_tfg : w21 dvTmpFg = hpFG0 :=
    (hf21 dvTmpFg (by decide) flp_tfg_not_run (Or.inl (flp_lt_300 (by decide) h300_pre))).trans
      ((h20_reg dvTmpFg (by decide) (by decide) (by decide)).trans h12_tfg)
  obtain ⟨w22, r22, hev22, hr22, _, hv22, hf22⟩ :=
    flp_a_var R A u Dc hw dvCurFg dvTmpFg (by decide) om r21 hw21_lt h21_tfg hb6
  have hev_all : evalMemStmt w R A u Dc hBuildFlip wm om rem = some (w22, om, r22) :=
    hpro_seq (hMemStmt_seq_eq hw1 hw9_lt hev10
      (hMemStmt_seq_eq hw1 hw10_lt hev11
        (hMemStmt_seq_eq hw1 hw11_lt hev12
          (hpost_seq (hMemStmt_seq_eq hw1 hw20_lt hev21 hev22)))))
  have h22_hp : w22 dvHeap = w21 dvHeap := hf22 dvHeap (by decide) (by decide)
  have h22_ops : w22 dvCurOpsPtr = w21 dvCurOpsPtr := hf22 dvCurOpsPtr (by decide) (by decide)
  have hpre_le_ops : midPre ≤ w21 dvCurOpsPtr := le_trans (Nat.le_add_right _ _) h21_ops_lo
  have hpre_le_hp21 : midPre ≤ w21 dvHeap :=
    le_trans hpre_le_ops (le_trans (Nat.le_add_right _ _) h21_hp_lo)
  have h300_ops21 : 300 ≤ w21 dvCurOpsPtr := le_trans h300_pre hpre_le_ops
  have h22_fgm : FGMem w22 hpFG0 S' cV cA hpLo (w22 dvHeap) := by
    refine fgMem_mono le_rfl (h22_hp ▸ le_trans hmid_le_pre hpre_le_hp21)
      (fgMem_frame h12_FGM fun x hlo hhi => ?_)
    have hx300 : 300 ≤ x := le_trans h32_lo hlo
    have hx32 : 32 ≤ x := le_trans (by decide) hx300
    exact (hf22 x hx32 (flp_ne_300 (by decide) hx300)).trans
      ((hf21 x hx32 (flp_not_mem_300 hrun_lt300 hx300)
        (Or.inl (lt_of_lt_of_le hhi hmid_le_pre))).trans (h20_lt_mid x hx300 hhi))
  have h22_opsArr : OpsArrMem w22 (w22 dvCurOpsPtr) numV (sh := sh.flipShape rev) cV Cnext
      (w22 dvCurOpsPtr + 4 * numV) (w22 dvHeap) := by
    rw [h22_ops, h22_hp]
    exact opsArrMem_frame (sh := sh.flipShape rev) cV h21_opsArr
      (fun x hlo _ =>
        have hx := le_trans h300_ops21 hlo
        hf22 x (le_trans (by decide) hx) (flp_ne_300 (by decide) hx))
      (fun x hlo _ =>
        have hx := le_trans h300_ops21 (le_trans (Nat.le_add_right _ _) hlo)
        hf22 x (le_trans (by decide) hx) (flp_ne_300 (by decide) hx))
  have h22_hp_hi : w22 dvHeap ≤
      hpInit + (11 * numV + 18 * numA + 4) + descSz + (4 * numV + opsSum) := by
    rw [h22_hp]
    calc w21 dvHeap
        ≤ w21 dvCurOpsPtr + (4 * numV + opsSum) := by
          rw [← Nat.add_assoc]; exact h21_hp_hi
      _ ≤ midPre + descSz + (4 * numV + opsSum) := Nat.add_le_add_right h21_ops_hi _
      _ ≤ hpInit + (11 * numV + 18 * numA + 4) + descSz + (4 * numV + opsSum) :=
          Nat.add_le_add_right (Nat.add_le_add_right hmidPre_le descSz) _
  refine ⟨w22, r22, hev_all,
    flp_sub7 hbudget hr9 hr10 hr11 hr12 hr20 hr21 hr22,
    hv22 ▸ h22_fgm,
    h22_ops ▸ h300_ops21,
    by rw [h22_ops, h22_hp]; exact h21_hp_lo,
    h22_opsArr,
    h22_hp ▸ le_trans hinit_le_pre hpre_le_hp21,
    h22_hp_hi, ?_⟩
  intro x hx hnot hrg
  rw [h22_hp] at hrg
  have f22 := hf22 x hx (flp_ne_of_not_mem flp_cfg_in_all hnot)
  have f21 := hf21 x hx (flp_not_mem_sub flp_run_sub_all hnot)
    (hrg.imp (fun h => lt_of_lt_of_le h hinit_le_pre) id)
  have f20 := hf20 x hx (flp_not_mem_sub flp_post_sub_all hnot)
    (hrg.imp (fun h => lt_of_lt_of_le h hinit_le_mid) (le_trans hpre_le_hp21))
  have f12 := hf12 x hx (flp_not_mem_sub flp_bfg_sub_all hnot)
    (hrg.imp (fun h => lt_of_lt_of_le h hinit_le_fg0)
      (le_trans (le_trans hmid_le_pre hpre_le_hp21)))
  have f11 := hf11 x hx (flp_not_mem_sub flp_arcs_sub_all hnot)
    (hrg.imp (fun h => lt_of_lt_of_le h hinit_le_ai)
      (le_trans (le_trans hv0_le_fg0 (le_trans hfg0_le_mid (le_trans hmid_le_pre hpre_le_hp21)))))
  have f10 := hf10 x hx (flp_not_mem_sub flp_vLoop_sub_all hnot)
    (hrg.imp id (le_trans (le_trans hfg0_le_mid (le_trans hmid_le_pre hpre_le_hp21))))
  have f9 := hf9 x hx (flp_not_mem_sub flp_pro_sub_all hnot)
  exact f22.trans (f21.trans (f20.trans (f12.trans (f11.trans (f10.trans f9)))))

end MemStmtDiag

end Superlinear.CompressionBridge
