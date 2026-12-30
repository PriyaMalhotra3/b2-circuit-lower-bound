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

public import Superlinear.CompressionBridge.CompressionDiagRestParamsPart1

/-!
# Compression-to-Diag `canonRest` Parameter Builders (`St3`, `St4`, `St5`)

Publicly re-exports `CompressionDiagRestParamsPart1` (`hBuildRestMergeParams` for Move 3,
`hBuildRestPadParams` for Move 4, and the `hBuildRestToLaneParams` definition and syntactic
lemmas for Move 5) and proves `evalMemStmt_hBuildRestToLaneParams` (`toLane` plus `canonRestCfg`
`SymGraphGeomMem`, `oldVPtr`, and `arcToLanePtr`).
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

section MemStmtDiag

/-! ### Private `RpRuns` / `RpLin` Micro-Lemmas -/

private lemma rp_512 {w : ℕ} (hw : 9 ≤ w) : 512 ≤ 2 ^ w :=
  le_trans (by decide : 512 ≤ 2 ^ 9) (Nat.pow_le_pow_right (by decide) hw)

private lemma rp_256_half {w : ℕ} (hw : 9 ≤ w) : 256 ≤ 2 ^ (w - 1) :=
  le_trans (by decide : 256 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega))

private lemma rp_pow_split {w : ℕ} (hw : 9 ≤ w) : 2 ^ w = 2 * 2 ^ (w - 1) := by
  calc 2 ^ w = 2 ^ ((w - 1) + 1) := by congr 1; omega
    _ = 2 * 2 ^ (w - 1) := pow_succ' 2 (w - 1)

private def rpSlotB (s : ℕ) : Bool := decide (32 ≤ s ∧ s < 300)
private def rpFrB (s d : ℕ) : Bool := decide (32 ≤ s ∧ s ≠ d)
private def rpInB (s : ℕ) (l : List ℕ) : Bool := l.any fun z => decide (s = z)
private def rpNotInB (s : ℕ) (l : List ℕ) : Bool := l.all fun z => decide (s ≠ z)
private def rpSubB (l1 l2 : List ℕ) : Bool :=
  l1.all fun z => l2.any fun y => decide (z = y)
private def rpAllLt300B (l : List ℕ) : Bool := l.all fun z => decide (z < 300)

private lemma rp_slot_vi {w s : ℕ} (hw : 9 ≤ w) (h : rpSlotB s = true) :
    32 ≤ s ∧ s < 2 ^ w := by
  have hs := of_decide_eq_true h
  have := rp_512 hw
  exact ⟨hs.1, by omega⟩

private lemma rp_fr {wm wm' : ℕ → ℕ} {d s v : ℕ}
    (hf : ∀ x, 32 ≤ x → x ≠ d → wm' x = wm x) (h : rpFrB s d = true) (hv : wm s = v) :
    wm' s = v := by
  have hs := of_decide_eq_true h
  exact (hf s hs.1 hs.2).trans hv

private lemma rp_fr_hp {wm wm' : ℕ → ℕ} {a s v : ℕ}
    (hf : ∀ x, 32 ≤ x → x ≠ a → wm' x = wm x) (ha : 300 ≤ a)
    (hs : rpSlotB s = true) (hv : wm s = v) : wm' s = v := by
  have h := of_decide_eq_true hs
  exact (hf s h.1 (by omega)).trans hv

private lemma rp_fr_ge {wm wm' : ℕ → ℕ} {d x v : ℕ}
    (hf : ∀ y, 32 ≤ y → y ≠ d → wm' y = wm y) (hd : rpSlotB d = true)
    (hx : 300 ≤ x) (hv : wm x = v) : wm' x = v := by
  have h := of_decide_eq_true hd
  exact (hf x (by omega) (by omega)).trans hv

private lemma rp_ne_mem {x s : ℕ} {l : List ℕ} (hx : x ∉ l) (hs : rpInB s l = true) :
    x ≠ s := fun heq => by
  obtain ⟨y, hy, hsy⟩ := List.any_eq_true.mp hs
  exact hx (heq ▸ of_decide_eq_true hsy ▸ hy)

private lemma rp_not_in {s : ℕ} {l : List ℕ} (h : rpNotInB s l = true) : s ∉ l :=
  fun hm => of_decide_eq_true (List.all_eq_true.mp h s hm) rfl

private lemma rp_not_mem_sub {l1 l2 : List ℕ} {x : ℕ} (hx : x ∉ l2)
    (hs : rpSubB l1 l2 = true) : x ∉ l1 := fun hm => by
  obtain ⟨y, hy, heq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hs x hm)
  exact hx (of_decide_eq_true heq ▸ hy)

private lemma rp_not_mem_300 {l : List ℕ} {x : ℕ} (hl : rpAllLt300B l = true)
    (hx : 300 ≤ x) : x ∉ l := fun hm =>
  Nat.not_lt_of_ge hx (of_decide_eq_true (List.all_eq_true.mp hl x hm))

private lemma rp_fr_clob {wm wm' : ℕ → ℕ} {l : List ℕ} {s v : ℕ}
    (hf : ∀ x, 32 ≤ x → x ∉ l → wm' x = wm x)
    (hs : rpSlotB s = true) (hn : rpNotInB s l = true) (hv : wm s = v) : wm' s = v :=
  (hf s (of_decide_eq_true hs).1 (rp_not_in hn)).trans hv

private lemma rp_fr_clob_rg {wm wm' : ℕ → ℕ} {l : List ℕ} {lo hi s v : ℕ}
    (hf : ∀ x, 32 ≤ x → x ∉ l → (x < lo ∨ hi ≤ x) → wm' x = wm x)
    (hlo : 300 ≤ lo) (hs : rpSlotB s = true) (hn : rpNotInB s l = true)
    (hv : wm s = v) : wm' s = v := by
  have h := of_decide_eq_true hs
  exact (hf s h.1 (rp_not_in hn) (Or.inl (by omega))).trans hv

private lemma rp_mul_add_lt {i m j n : ℕ} (hi : i < m) (hj : j < n) :
    i * n + j < m * n := by
  calc i * n + j < i * n + n := Nat.add_lt_add_left hj _
    _ = (i + 1) * n := by ring
    _ ≤ m * n := Nat.mul_le_mul_right n hi

private lemma rp_ev_v {w R A : ℕ} {Dc wm : ℕ → ℕ} {s v : ℕ} (h : wm s = v) :
    evalHExpr w R A Dc wm (eV s) = some v := by
  rw [evalHExpr_var, h]

/-- Fuel-abstracted Hoare predicate preserving `om` and word bounds `< 2 ^ w`. -/
private def RpRuns (w R A u : ℕ) (Dc : ℕ → ℕ) (s : MemStmt) (wm om : ℕ → ℕ)
    (cost : ℕ) (P : (ℕ → ℕ) → Prop) : Prop :=
  ∀ rem, cost ≤ rem → ∃ wm' rem',
    evalMemStmt w R A u Dc s wm om rem = some (wm', om, rem') ∧
    rem - cost ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ P wm'

private lemma rp_weaken {w R A u : ℕ} {Dc : ℕ → ℕ} {s : MemStmt} {wm om : ℕ → ℕ}
    {c' c : ℕ} {P : (ℕ → ℕ) → Prop}
    (h : RpRuns w R A u Dc s wm om c' P) (hc : c' ≤ c) :
    RpRuns w R A u Dc s wm om c P := fun rem hrem => by
  obtain ⟨wm', rem', he, hr, hw', hP⟩ := h rem (le_trans hc hrem)
  exact ⟨wm', rem', he, by omega, hw', hP⟩

private lemma rp_ge32 {a : ℕ} (h : 300 ≤ a) : 32 ≤ a := Nat.le_trans (by decide) h
private lemma rp_ge_add {k a : ℕ} (h : k ≤ a) (b : ℕ) : k ≤ a + b :=
  Nat.le_trans h (Nat.le_add_right a b)
private lemma rp_lt_300 {s p : ℕ} (hs : rpSlotB s = true) (hp : 300 ≤ p) : s < p :=
  Nat.lt_of_lt_of_le (of_decide_eq_true hs).2 hp
private lemma rp_ne_300 {s p : ℕ} (hs : rpSlotB s = true) (hp : 300 ≤ p) : p ≠ s :=
  Nat.ne_of_gt (rp_lt_300 hs hp)
private lemma rp_lt_ne_300 {s p : ℕ} (hs : rpSlotB s = true) (hp : 300 ≤ p) : s ≠ p :=
  Nat.ne_of_lt (rp_lt_300 hs hp)
private lemma rp_heq_hp {w1 w2 : ℕ → ℕ} {i b : ℕ}
    (hi : rpSlotB i = true) (hb : rpSlotB b = true)
    (heq : ∀ x, 32 ≤ x → x ≠ i → x ≠ b → w1 x = w2 x) {y : ℕ} (hy : 300 ≤ y) :
    w2 y = w1 y :=
  (heq y (rp_ge32 hy) (rp_ne_300 hi hy) (rp_ne_300 hb hy)).symm

private def rpLe2 (a1 b1 a b : ℕ) : Bool := Nat.ble a1 a && Nat.ble b1 b

private lemma rp_le2_ok {a1 b1 a b : ℕ} (h : rpLe2 a1 b1 a b = true) : a1 ≤ a ∧ b1 ≤ b := by
  simp only [rpLe2, Bool.and_eq_true] at h
  exact ⟨Nat.le_of_ble_eq_true h.1, Nat.le_of_ble_eq_true h.2⟩

private lemma rp_post_r {w R A u : ℕ} {Dc : ℕ → ℕ} {s : MemStmt} {wm om : ℕ → ℕ}
    {c : ℕ} {P Q : (ℕ → ℕ) → Prop}
    (h : RpRuns w R A u Dc s wm om c P) (hPQ : ∀ wm', (∀ a, wm' a < 2 ^ w) → P wm' → Q wm') :
    RpRuns w R A u Dc s wm om c Q := fun rem hrem => by
  obtain ⟨wm', rem', he, hr, hw', hP⟩ := h rem hrem
  exact ⟨wm', rem', he, hr, hw', hPQ wm' hw' hP⟩

private lemma rp_bind_r {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {s1 s2 : MemStmt} {wm om : ℕ → ℕ} {c1 c2 : ℕ} {P Q : (ℕ → ℕ) → Prop}
    (hwm : ∀ a, wm a < 2 ^ w)
    (h1 : RpRuns w R A u Dc s1 wm om c1 P)
    (h2 : ∀ wm1, (∀ a, wm1 a < 2 ^ w) → P wm1 → RpRuns w R A u Dc s2 wm1 om c2 Q) :
    RpRuns w R A u Dc (.seq s1 s2) wm om (c1 + c2) Q := fun rem hrem => by
  obtain ⟨wm1, rem1, he1, hr1, hw1, hP1⟩ := h1 rem (by omega)
  obtain ⟨wm2, rem2, he2, hr2, hw2, hQ2⟩ := h2 wm1 hw1 hP1 rem1 (by omega)
  exact ⟨wm2, rem2, hMemStmt_seq_eq (by omega) hwm he1 he2, by omega, hw2, hQ2⟩

/-- Linear-cost `RpRuns` (`a * w + b`) enabling metavariable-free `rfl` fuel checking. -/
private def RpLin (w R A u : ℕ) (Dc : ℕ → ℕ) (s : MemStmt) (wm om : ℕ → ℕ)
    (a b : ℕ) (P : (ℕ → ℕ) → Prop) : Prop :=
  RpRuns w R A u Dc s wm om (a * w + b) P

private lemma rp_of_lin {w R A u : ℕ} {Dc : ℕ → ℕ} {s : MemStmt} {wm om : ℕ → ℕ}
    {a b : ℕ} {P : (ℕ → ℕ) → Prop} (h : RpLin w R A u Dc s wm om a b P) :
    RpRuns w R A u Dc s wm om (a * w + b) P := h

private lemma rp_post {w R A u : ℕ} {Dc : ℕ → ℕ} {s : MemStmt} {wm om : ℕ → ℕ}
    {a1 b1 a b : ℕ} {P Q : (ℕ → ℕ) → Prop}
    (h : RpLin w R A u Dc s wm om a1 b1 P)
    (hPQ : ∀ wm', (∀ x, wm' x < 2 ^ w) → P wm' → Q wm')
    (hc : rpLe2 a1 b1 a b = true := by rfl) :
    RpLin w R A u Dc s wm om a b Q := by
  obtain ⟨ha, hb⟩ := rp_le2_ok hc
  exact rp_weaken (rp_post_r h hPQ) (Nat.add_le_add (Nat.mul_le_mul_right w ha) hb)

private lemma rp_bind {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {s1 s2 : MemStmt} {wm om : ℕ → ℕ} {a1 b1 a b : ℕ} {P Q : (ℕ → ℕ) → Prop}
    (hwm : ∀ x, wm x < 2 ^ w)
    (h1 : RpLin w R A u Dc s1 wm om a1 b1 P)
    (h2 : ∀ wm1, (∀ x, wm1 x < 2 ^ w) → P wm1 →
      RpLin w R A u Dc s2 wm1 om (a - a1) (b - b1) Q)
    (hc : rpLe2 a1 b1 a b = true := by rfl) :
    RpLin w R A u Dc (.seq s1 s2) wm om a b Q := by
  obtain ⟨ha, hb⟩ := rp_le2_ok hc
  refine rp_weaken (rp_bind_r hw hwm h1 h2) ?_
  have hmul : a1 * w + (a - a1) * w = a * w := by
    rw [← Nat.add_mul, Nat.add_sub_of_le ha]
  omega

private lemma rp_nop {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ} {a b : ℕ}
    {P : (ℕ → ℕ) → Prop} (hwm : ∀ x, wm x < 2 ^ w) (hP : P wm) :
    RpLin w R A u Dc .nop wm om a b P := fun rem _ =>
  ⟨wm, rem, by rw [evalMemStmt], Nat.sub_le _ _, hwm, hP⟩

private lemma rp_assign {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {dst ca cb val : ℕ} {e : HExpr} {wm om : ℕ → ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hsp : e.depth ≤ 32) (hv : e.VarsIn 32 (2 ^ w))
    (hl : e.LoadsGe 32 w R A Dc wm) (hev : evalHExpr w R A Dc wm e = some val)
    (hc : hExprCost w e + 24 ≤ ca * w + cb) :
    RpLin w R A u Dc (hAssign dst e) wm om ca cb
      (fun wm' => wm' dst = val ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := fun rem hrem => by
  obtain ⟨wm', rem', he, hr, hw', hval, hfr⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc) (dst := dst) (e := e)
      (om := om) (rem := rem) (by omega) hsp hv hwm hl hev (le_trans hc hrem)
  exact ⟨wm', rem', he, by omega, hw', hval, hfr⟩

private lemma rp_store {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {ca cb addr val : ℕ} {aE vE : HExpr} {wm om : ℕ → ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (h1 : aE.depth ≤ 32) (h2 : 1 + vE.depth ≤ 32)
    (hv1 : aE.VarsIn 32 (2 ^ w)) (hv2 : vE.VarsIn 32 (2 ^ w))
    (hl1 : aE.LoadsGe 32 w R A Dc wm) (hl2 : vE.LoadsGe 32 w R A Dc wm)
    (he1 : evalHExpr w R A Dc wm aE = some addr) (he2 : evalHExpr w R A Dc wm vE = some val)
    (hc : hExprCost w aE + hExprCost w vE + 30 ≤ ca * w + cb) :
    RpLin w R A u Dc (hStore aE vE) wm om ca cb
      (fun wm' => wm' addr = val ∧ ∀ x, 32 ≤ x → x ≠ addr → wm' x = wm x) := fun rem hrem => by
  obtain ⟨wm', rem', he, hr, hw', hval, hfr⟩ :=
    hDoStore (R := R) (A := A) (u := u) (Dc := Dc) (addrE := aE) (valE := vE)
      (om := om) (rem := rem) (by omega) h1 h2 hv1 hv2 hwm hl1 hl2 he1 he2 (le_trans hc hrem)
  exact ⟨wm', rem', he, by omega, hw', hval, hfr⟩

private lemma rp_a_c {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (dst c : ℕ) {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w) (hc : c < 2 ^ w) :
    RpLin w R A u Dc (hAssign dst (eC c)) wm om 0 50
      (fun wm' => wm' dst = c ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  rp_assign hw hwm (by simp [HExpr.depth]) trivial trivial (evalHExpr_const hc)
    (by dsimp only [hExprCost]; omega)

private lemma rp_a_v {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s : ℕ) {v : ℕ} {wm om : ℕ → ℕ} (hs : rpSlotB s = true)
    (hwm : ∀ a, wm a < 2 ^ w) (hv : wm s = v) :
    RpLin w R A u Dc (hAssign dst (eV s)) wm om 0 50
      (fun wm' => wm' dst = v ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  rp_assign hw hwm (by simp [HExpr.depth]) (rp_slot_vi hw hs) trivial (rp_ev_v hv)
    (by dsimp only [hExprCost]; omega)

private lemma rp_a_add_c {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s c : ℕ) {a : ℕ} {wm om : ℕ → ℕ} (hs : rpSlotB s = true)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s = a) (hlt : a + c < 2 ^ w) :
    RpLin w R A u Dc (hAssign dst (eAdd (eV s) (eC c))) wm om 0 120
      (fun wm' => wm' dst = a + c ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  rp_assign hw hwm (by simp [HExpr.depth]) ⟨rp_slot_vi hw hs, trivial⟩ ⟨trivial, trivial⟩
    (evalHExpr_add (rp_ev_v ha) (evalHExpr_const (by omega)) hlt)
    (by dsimp only [hExprCost]; omega)

private lemma rp_a_add_v {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s1 s2 : ℕ) {a b : ℕ} {wm om : ℕ → ℕ}
    (hs1 : rpSlotB s1 = true) (hs2 : rpSlotB s2 = true)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s1 = a) (hb : wm s2 = b) (hlt : a + b < 2 ^ w) :
    RpLin w R A u Dc (hAssign dst (eAdd (eV s1) (eV s2))) wm om 0 120
      (fun wm' => wm' dst = a + b ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  rp_assign hw hwm (by simp [HExpr.depth]) ⟨rp_slot_vi hw hs1, rp_slot_vi hw hs2⟩
    ⟨trivial, trivial⟩ (evalHExpr_add (rp_ev_v ha) (rp_ev_v hb) hlt)
    (by dsimp only [hExprCost]; omega)

private lemma rp_a_sub_v {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s1 s2 : ℕ) {a b : ℕ} {wm om : ℕ → ℕ}
    (hs1 : rpSlotB s1 = true) (hs2 : rpSlotB s2 = true)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s1 = a) (hb : wm s2 = b) (hle : b ≤ a) :
    RpLin w R A u Dc (hAssign dst (eSub (eV s1) (eV s2))) wm om 0 120
      (fun wm' => wm' dst = a - b ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  rp_assign hw hwm (by simp [HExpr.depth]) ⟨rp_slot_vi hw hs1, rp_slot_vi hw hs2⟩
    ⟨trivial, trivial⟩
    (evalHExpr_sub (rp_ev_v ha) (rp_ev_v hb) (ha ▸ hwm s1) (hb ▸ hwm s2) hle)
    (by dsimp only [hExprCost]; omega)

private lemma rp_a_mul_c {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s c : ℕ) {a : ℕ} {wm om : ℕ → ℕ} (hs : rpSlotB s = true) (hc : c < 256)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s = a) (hlt : a * c < 2 ^ w) :
    RpLin w R A u Dc (hAssign dst (eMul (eV s) (eC c))) wm om 66 150
      (fun wm' => wm' dst = a * c ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have h512 := rp_512 hw; have hh := rp_256_half hw
  exact rp_assign hw hwm (by simp [HExpr.depth]) ⟨rp_slot_vi hw hs, trivial⟩ ⟨trivial, trivial⟩
    (evalHExpr_mul (rp_ev_v ha) (evalHExpr_const (by omega)) hlt (by omega))
    (by dsimp only [hExprCost]; omega)

private lemma rp_a_mul_v {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s1 s2 : ℕ) {a b : ℕ} {wm om : ℕ → ℕ}
    (hs1 : rpSlotB s1 = true) (hs2 : rpSlotB s2 = true)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s1 = a) (hb : wm s2 = b)
    (hlt : a * b < 2 ^ w) (hbh : b < 2 ^ (w - 1)) :
    RpLin w R A u Dc (hAssign dst (eMul (eV s1) (eV s2))) wm om 66 150
      (fun wm' => wm' dst = a * b ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  rp_assign hw hwm (by simp [HExpr.depth]) ⟨rp_slot_vi hw hs1, rp_slot_vi hw hs2⟩
    ⟨trivial, trivial⟩ (evalHExpr_mul (rp_ev_v ha) (rp_ev_v hb) hlt hbh)
    (by dsimp only [hExprCost]; omega)

private lemma rp_a_add_mul_c {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s1 s2 c : ℕ) {a i : ℕ} {wm om : ℕ → ℕ}
    (hs1 : rpSlotB s1 = true) (hs2 : rpSlotB s2 = true) (hc : c < 256)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s1 = a) (hi : wm s2 = i) (hlt : a + c * i < 2 ^ w) :
    RpLin w R A u Dc (hAssign dst (eAdd (eV s1) (eMul (eV s2) (eC c)))) wm om 66 210
      (fun wm' => wm' dst = a + c * i ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have h512 := rp_512 hw; have hh := rp_256_half hw
  have hm : evalHExpr w R A Dc wm (eMul (eV s2) (eC c)) = some (c * i) := by
    rw [Nat.mul_comm c i]
    exact evalHExpr_mul (rp_ev_v hi) (evalHExpr_const (by omega))
      (by rw [Nat.mul_comm]; omega) (by omega)
  exact rp_assign hw hwm (by simp [HExpr.depth])
    ⟨rp_slot_vi hw hs1, ⟨rp_slot_vi hw hs2, trivial⟩⟩ ⟨trivial, ⟨trivial, trivial⟩⟩
    (evalHExpr_add (rp_ev_v ha) hm hlt) (by dsimp only [hExprCost]; omega)

private lemma rp_a_div_v {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s1 s2 : ℕ) {a b : ℕ} {wm om : ℕ → ℕ}
    (hs1 : rpSlotB s1 = true) (hs2 : rpSlotB s2 = true)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s1 = a) (hb : wm s2 = b)
    (hah : a < 2 ^ (w - 1)) (hb0 : 0 < b) (hb2 : 2 * b ≤ 2 ^ w) :
    RpLin w R A u Dc (hAssign dst (eDiv (eV s1) (eV s2))) wm om 96 160
      (fun wm' => wm' dst = a / b ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  rp_assign hw hwm (by simp [HExpr.depth]) ⟨rp_slot_vi hw hs1, rp_slot_vi hw hs2⟩
    ⟨trivial, trivial⟩ (evalHExpr_div (rp_ev_v ha) (rp_ev_v hb) hah hb0 hb2)
    (by dsimp only [hExprCost]; omega)

private lemma rp_a_mod_v {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s1 s2 : ℕ) {a b : ℕ} {wm om : ℕ → ℕ}
    (hs1 : rpSlotB s1 = true) (hs2 : rpSlotB s2 = true)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s1 = a) (hb : wm s2 = b)
    (hah : a < 2 ^ (w - 1)) (hb0 : 0 < b) (hb2 : 2 * b ≤ 2 ^ w) :
    RpLin w R A u Dc (hAssign dst (eMod (eV s1) (eV s2))) wm om 96 160
      (fun wm' => wm' dst = a % b ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  rp_assign hw hwm (by simp [HExpr.depth]) ⟨rp_slot_vi hw hs1, rp_slot_vi hw hs2⟩
    ⟨trivial, trivial⟩ (evalHExpr_mod (rp_ev_v ha) (rp_ev_v hb) hah hb0 hb2)
    (by dsimp only [hExprCost]; omega)

private lemma rp_a_div_c {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s c : ℕ) {a : ℕ} {wm om : ℕ → ℕ} (hs : rpSlotB s = true)
    (hc0 : 0 < c) (hc : c < 256)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s = a) (hah : a < 2 ^ (w - 1)) :
    RpLin w R A u Dc (hAssign dst (eDiv (eV s) (eC c))) wm om 96 160
      (fun wm' => wm' dst = a / c ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have h512 := rp_512 hw
  exact rp_assign hw hwm (by simp [HExpr.depth]) ⟨rp_slot_vi hw hs, trivial⟩ ⟨trivial, trivial⟩
    (evalHExpr_div (rp_ev_v ha) (evalHExpr_const (by omega)) hah hc0 (by omega))
    (by dsimp only [hExprCost]; omega)

private lemma rp_a_mod_c {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s c : ℕ) {a : ℕ} {wm om : ℕ → ℕ} (hs : rpSlotB s = true)
    (hc0 : 0 < c) (hc : c < 256)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s = a) (hah : a < 2 ^ (w - 1)) :
    RpLin w R A u Dc (hAssign dst (eMod (eV s) (eC c))) wm om 96 160
      (fun wm' => wm' dst = a % c ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have h512 := rp_512 hw
  exact rp_assign hw hwm (by simp [HExpr.depth]) ⟨rp_slot_vi hw hs, trivial⟩ ⟨trivial, trivial⟩
    (evalHExpr_mod (rp_ev_v ha) (evalHExpr_const (by omega)) hah hc0 (by omega))
    (by dsimp only [hExprCost]; omega)

private lemma rp_a_shl1 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s : ℕ) {b : ℕ} {wm om : ℕ → ℕ} (hs : rpSlotB s = true)
    (hwm : ∀ x, wm x < 2 ^ w) (hb : wm s = b) (hbw : b < w) :
    RpLin w R A u Dc (hAssign dst (eShl (eC 1) (eV s))) wm om 0 120
      (fun wm' => wm' dst = 2 ^ b ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have h512 := rp_512 hw
  have hp : 2 ^ b < 2 ^ w := Nat.pow_lt_pow_right (by decide) hbw
  have hev : evalHExpr w R A Dc wm (eShl (eC 1) (eV s)) = some (2 ^ b) := by
    simp [evalHExpr, hb, evalMemBinOp, hbw, ramWordMask, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (show 1 < 2 ^ w by omega), Nat.mod_eq_of_lt hp]
  exact rp_assign hw hwm (by simp [HExpr.depth]) ⟨trivial, rp_slot_vi hw hs⟩
    ⟨trivial, trivial⟩ hev (by dsimp only [hExprCost]; omega)

private lemma rp_a_shr_v {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s1 s2 : ℕ) {a b : ℕ} {wm om : ℕ → ℕ}
    (hs1 : rpSlotB s1 = true) (hs2 : rpSlotB s2 = true)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s1 = a) (hb : wm s2 = b) (hbw : b < w) :
    RpLin w R A u Dc (hAssign dst (eShr (eV s1) (eV s2))) wm om 0 120
      (fun wm' => wm' dst = a >>> b ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have hlt : a >>> b < 2 ^ w := by
    rw [Nat.shiftRight_eq_div_pow]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (ha ▸ hwm s1)
  have hev : evalHExpr w R A Dc wm (eShr (eV s1) (eV s2)) = some (a >>> b) := by
    simp [evalHExpr, ha, hb, evalMemBinOp, hbw, ramWordMask, Nat.mod_eq_of_lt hlt]
  exact rp_assign hw hwm (by simp [HExpr.depth]) ⟨rp_slot_vi hw hs1, rp_slot_vi hw hs2⟩
    ⟨trivial, trivial⟩ hev (by dsimp only [hExprCost]; omega)

private lemma rp_a_load_v {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s : ℕ) {a v : ℕ} {wm om : ℕ → ℕ} (hs : rpSlotB s = true)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s = a) (ha32 : 32 ≤ a) (hm : wm a = v) :
    RpLin w R A u Dc (hAssign dst (eLoad (eV s))) wm om 0 80
      (fun wm' => wm' dst = v ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  rp_assign hw hwm (by simp [HExpr.depth]) (rp_slot_vi hw hs)
    ⟨trivial, a, rp_ev_v ha, ha32⟩
    ((evalHExpr_load (rp_ev_v ha)).trans (congrArg some hm))
    (by dsimp only [hExprCost]; omega)

private lemma rp_a_load_add_c {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s c : ℕ) {a v : ℕ} {wm om : ℕ → ℕ} (hs : rpSlotB s = true)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s = a) (ha32 : 32 ≤ a)
    (hlt : a + c < 2 ^ w) (hm : wm (a + c) = v) :
    RpLin w R A u Dc (hAssign dst (eLoad (eAdd (eV s) (eC c)))) wm om 0 140
      (fun wm' => wm' dst = v ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  have hea := evalHExpr_add (R := R) (A := A) (Dc := Dc)
    (rp_ev_v ha) (evalHExpr_const (by omega)) hlt
  rp_assign hw hwm (by simp [HExpr.depth]) ⟨rp_slot_vi hw hs, trivial⟩
    ⟨⟨trivial, trivial⟩, a + c, hea, by omega⟩
    ((evalHExpr_load hea).trans (congrArg some hm))
    (by dsimp only [hExprCost]; omega)

private lemma rp_a_load_add_v {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s1 s2 : ℕ) {a b v : ℕ} {wm om : ℕ → ℕ}
    (hs1 : rpSlotB s1 = true) (hs2 : rpSlotB s2 = true)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s1 = a) (hb : wm s2 = b) (ha32 : 32 ≤ a)
    (hlt : a + b < 2 ^ w) (hm : wm (a + b) = v) :
    RpLin w R A u Dc (hAssign dst (eLoad (eAdd (eV s1) (eV s2)))) wm om 0 150
      (fun wm' => wm' dst = v ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  have hea := evalHExpr_add (R := R) (A := A) (Dc := Dc) (rp_ev_v ha) (rp_ev_v hb) hlt
  rp_assign hw hwm (by simp [HExpr.depth]) ⟨rp_slot_vi hw hs1, rp_slot_vi hw hs2⟩
    ⟨⟨trivial, trivial⟩, a + b, hea, by omega⟩
    ((evalHExpr_load hea).trans (congrArg some hm))
    (by dsimp only [hExprCost]; omega)

private lemma rp_s_v_v {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (p s : ℕ) {a v : ℕ} {wm om : ℕ → ℕ} (hp : rpSlotB p = true) (hs : rpSlotB s = true)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm p = a) (hv : wm s = v) :
    RpLin w R A u Dc (hStore (eV p) (eV s)) wm om 0 80
      (fun wm' => wm' a = v ∧ ∀ x, 32 ≤ x → x ≠ a → wm' x = wm x) :=
  rp_store hw hwm (by simp [HExpr.depth]) (by simp [HExpr.depth])
    (rp_slot_vi hw hp) (rp_slot_vi hw hs) trivial trivial (rp_ev_v ha) (rp_ev_v hv)
    (by dsimp only [hExprCost]; omega)

private lemma rp_s_add_c_v {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (p c s : ℕ) {a v : ℕ} {wm om : ℕ → ℕ} (hp : rpSlotB p = true) (hs : rpSlotB s = true)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm p = a) (hlt : a + c < 2 ^ w) (hv : wm s = v) :
    RpLin w R A u Dc (hStore (eAdd (eV p) (eC c)) (eV s)) wm om 0 140
      (fun wm' => wm' (a + c) = v ∧ ∀ x, 32 ≤ x → x ≠ a + c → wm' x = wm x) :=
  rp_store hw hwm (by simp [HExpr.depth]) (by simp [HExpr.depth])
    ⟨rp_slot_vi hw hp, trivial⟩ (rp_slot_vi hw hs) ⟨trivial, trivial⟩ trivial
    (evalHExpr_add (rp_ev_v ha) (evalHExpr_const (by omega)) hlt) (rp_ev_v hv)
    (by dsimp only [hExprCost]; omega)

private lemma rp_s_add_v_c {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (p s v : ℕ) {a b : ℕ} {wm om : ℕ → ℕ} (hp : rpSlotB p = true) (hs : rpSlotB s = true)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm p = a) (hb : wm s = b)
    (hlt : a + b < 2 ^ w) (hvw : v < 2 ^ w) :
    RpLin w R A u Dc (hStore (eAdd (eV p) (eV s)) (eC v)) wm om 0 150
      (fun wm' => wm' (a + b) = v ∧ ∀ x, 32 ≤ x → x ≠ a + b → wm' x = wm x) :=
  rp_store hw hwm (by simp [HExpr.depth]) (by simp [HExpr.depth])
    ⟨rp_slot_vi hw hp, rp_slot_vi hw hs⟩ trivial ⟨trivial, trivial⟩ trivial
    (evalHExpr_add (rp_ev_v ha) (rp_ev_v hb) hlt) (evalHExpr_const hvw)
    (by dsimp only [hExprCost]; omega)

private lemma rp_s_add_v_v {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (p s1 s2 : ℕ) {a b v : ℕ} {wm om : ℕ → ℕ}
    (hp : rpSlotB p = true) (hs1 : rpSlotB s1 = true) (hs2 : rpSlotB s2 = true)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm p = a) (hb : wm s1 = b)
    (hlt : a + b < 2 ^ w) (hv : wm s2 = v) :
    RpLin w R A u Dc (hStore (eAdd (eV p) (eV s1)) (eV s2)) wm om 0 150
      (fun wm' => wm' (a + b) = v ∧ ∀ x, 32 ≤ x → x ≠ a + b → wm' x = wm x) :=
  rp_store hw hwm (by simp [HExpr.depth]) (by simp [HExpr.depth])
    ⟨rp_slot_vi hw hp, rp_slot_vi hw hs1⟩ (rp_slot_vi hw hs2) ⟨trivial, trivial⟩ trivial
    (evalHExpr_add (rp_ev_v ha) (rp_ev_v hb) hlt) (rp_ev_v hv)
    (by dsimp only [hExprCost]; omega)

private lemma rp_if_v {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (s : ℕ) {v ca cb : ℕ} {sT sE : MemStmt} {wm om : ℕ → ℕ} {Q : (ℕ → ℕ) → Prop}
    (hs : rpSlotB s = true) (hwm : ∀ x, wm x < 2 ^ w) (hv : wm s = v)
    (hT : v = 0 → ∀ w1, (∀ x, w1 x < 2 ^ w) → (∀ x, 32 ≤ x → w1 x = wm x) →
      RpLin w R A u Dc sT w1 om ca (cb - 60) Q)
    (hE : v ≠ 0 → ∀ w1, (∀ x, w1 x < 2 ^ w) → (∀ x, 32 ≤ x → w1 x = wm x) →
      RpLin w R A u Dc sE w1 om ca (cb - 60) Q)
    (hc : Nat.ble 60 cb = true := by rfl) :
    RpLin w R A u Dc (hIfZero (eV s) sT sE) wm om ca cb Q := fun rem hrem => by
  have hcb := Nat.le_of_ble_eq_true hc
  obtain ⟨w1, r1, heq, hr1, hw1, hf1⟩ := hRun_hIfZero (R := R) (A := A) (u := u) (Dc := Dc)
    (e := eV s) (sThen := sT) (sElse := sE) (om := om) (rem := rem) (by omega)
    (by simp [HExpr.depth]) (rp_slot_vi hw hs) hwm trivial (rp_ev_v hv)
    (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr1
  by_cases h0 : v = 0
  · obtain ⟨w2, r2, he2, hr2, hw2, hQ⟩ := hT h0 w1 hw1 hf1 r1 (by omega)
    exact ⟨w2, r2, heq.trans (by rw [if_pos h0]; exact he2), by omega, hw2, hQ⟩
  · obtain ⟨w2, r2, he2, hr2, hw2, hQ⟩ := hE h0 w1 hw1 hf1 r1 (by omega)
    exact ⟨w2, r2, heq.trans (by rw [if_neg h0]; exact he2), by omega, hw2, hQ⟩

private lemma rp_eq_of_xor_zero {a b : ℕ} (h : a ^^^ b = 0) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro k
  have hk := congrArg (fun x => x.testBit k) h
  rw [Nat.testBit_xor, Nat.zero_testBit] at hk
  cases ha : a.testBit k <;> cases hb : b.testBit k <;> simp [ha, hb] at hk ⊢

private lemma rp_if_xor {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (s1 s2 : ℕ) {a b ca cb : ℕ} {sT sE : MemStmt} {wm om : ℕ → ℕ} {Q : (ℕ → ℕ) → Prop}
    (hs1 : rpSlotB s1 = true) (hs2 : rpSlotB s2 = true)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s1 = a) (hb : wm s2 = b)
    (hT : a = b → ∀ w1, (∀ x, w1 x < 2 ^ w) → (∀ x, 32 ≤ x → w1 x = wm x) →
      RpLin w R A u Dc sT w1 om ca (cb - 120) Q)
    (hE : a ≠ b → ∀ w1, (∀ x, w1 x < 2 ^ w) → (∀ x, 32 ≤ x → w1 x = wm x) →
      RpLin w R A u Dc sE w1 om ca (cb - 120) Q)
    (hc : Nat.ble 120 cb = true := by rfl) :
    RpLin w R A u Dc (hIfZero (eXor (eV s1) (eV s2)) sT sE) wm om ca cb Q :=
  fun rem hrem => by
    have hcb := Nat.le_of_ble_eq_true hc
    obtain ⟨w1, r1, heq, hr1, hw1, hf1⟩ := hRun_hIfZero (R := R) (A := A) (u := u) (Dc := Dc)
      (e := eXor (eV s1) (eV s2)) (sThen := sT) (sElse := sE) (om := om) (rem := rem) (by omega)
      (by simp [HExpr.depth]) ⟨rp_slot_vi hw hs1, rp_slot_vi hw hs2⟩ hwm ⟨trivial, trivial⟩
      (evalHExpr_xor (rp_ev_v ha) (rp_ev_v hb)) (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hr1
    by_cases h0 : a = b
    · have hx : a ^^^ b = 0 := h0 ▸ Nat.xor_self a
      obtain ⟨w2, r2, he2, hr2, hw2, hQ⟩ := hT h0 w1 hw1 hf1 r1 (by omega)
      exact ⟨w2, r2, heq.trans (by rw [if_pos hx]; exact he2), by omega, hw2, hQ⟩
    · have hx : a ^^^ b ≠ 0 := fun h => h0 (rp_eq_of_xor_zero h)
      obtain ⟨w2, r2, he2, hr2, hw2, hQ⟩ := hE h0 w1 hw1 hf1 r1 (by omega)
      exact ⟨w2, r2, heq.trans (by rw [if_neg hx]; exact he2), by omega, hw2, hQ⟩

private lemma rp_if_ult {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (s1 s2 : ℕ) {a b ca cb : ℕ} {sGe sLt : MemStmt} {wm om : ℕ → ℕ} {Q : (ℕ → ℕ) → Prop}
    (hs1 : rpSlotB s1 = true) (hs2 : rpSlotB s2 = true)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s1 = a) (hb : wm s2 = b)
    (hGe : b ≤ a → ∀ w1, (∀ x, w1 x < 2 ^ w) → (∀ x, 32 ≤ x → w1 x = wm x) →
      RpLin w R A u Dc sGe w1 om ca (cb - 120) Q)
    (hLt : a < b → ∀ w1, (∀ x, w1 x < 2 ^ w) → (∀ x, 32 ≤ x → w1 x = wm x) →
      RpLin w R A u Dc sLt w1 om ca (cb - 120) Q)
    (hc : Nat.ble 120 cb = true := by rfl) :
    RpLin w R A u Dc (hIfZero (eUlt (eV s1) (eV s2)) sGe sLt) wm om ca cb Q :=
  fun rem hrem => by
    have hcb := Nat.le_of_ble_eq_true hc
    obtain ⟨w1, r1, heq, hr1, hw1, hf1⟩ := hRun_hIfZero (R := R) (A := A) (u := u) (Dc := Dc)
      (e := eUlt (eV s1) (eV s2)) (sThen := sGe) (sElse := sLt) (om := om) (rem := rem) (by omega)
      (by simp [HExpr.depth]) ⟨rp_slot_vi hw hs1, rp_slot_vi hw hs2⟩ hwm ⟨trivial, trivial⟩
      (evalHExpr_ult (rp_ev_v ha) (rp_ev_v hb)) (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hr1
    by_cases hlt : a < b
    · obtain ⟨w2, r2, he2, hr2, hw2, hQ⟩ := hLt hlt w1 hw1 hf1 r1 (by omega)
      exact ⟨w2, r2, heq.trans (by simp only [if_pos hlt]; exact he2), by omega, hw2, hQ⟩
    · obtain ⟨w2, r2, he2, hr2, hw2, hQ⟩ := hGe (Nat.le_of_not_lt hlt) w1 hw1 hf1 r1 (by omega)
      exact ⟨w2, r2, heq.trans (by simp only [if_neg hlt]; exact he2), by omega, hw2, hQ⟩

/-- Forward-indexed `0..hi` loop rule hiding `idx`/`bnd` updates and `om` preservation. -/
private lemma rp_for0_v {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (idx bnd hiS : ℕ) {hi stepCost : ℕ} {body : MemStmt} {wm om : ℕ → ℕ}
    (hidx : rpSlotB idx = true) (hbnd : rpSlotB bnd = true) (hhiS : rpSlotB hiS = true)
    (hne_ib : idx ≠ bnd) (hne_hi : hiS ≠ idx)
    (hNSO : body.NoStoreOut = true)
    (hwm : ∀ x, wm x < 2 ^ w) (hhi : wm hiS = hi)
    (Inv : ℕ → (ℕ → ℕ) → Prop)
    (hFr : ∀ k w1 w2, (∀ x, 32 ≤ x → x ≠ idx → x ≠ bnd → w1 x = w2 x) →
      Inv k w1 → Inv k w2)
    (hInit : Inv 0 wm)
    (hStep : ∀ k w0 om0, k < hi → Inv k w0 → w0 idx = k → w0 bnd = hi →
      (∀ x, w0 x < 2 ^ w) →
      RpRuns w R A u Dc body w0 om0 stepCost
        (fun w1 => w1 idx = k ∧ w1 bnd = hi ∧ Inv (k + 1) w1)) :
    RpRuns w R A u Dc (hForRange idx bnd (eC 0) (eV hiS) body) wm om
      (150 + hi * (stepCost + 180)) (Inv hi) := fun rem hrem => by
  have hi_vi := rp_slot_vi hw hidx
  have hb_vi := rp_slot_vi hw hbnd
  have hs_vi := rp_slot_vi hw hhiS
  have hmul : hi * (stepCost + 174) ≤ hi * (stepCost + 180) :=
    Nat.mul_le_mul_left hi (by omega)
  let Inv' : ℕ → (ℕ → ℕ) → Prop := fun n w0 =>
    n ≤ hi ∧ w0 bnd = hi ∧ w0 idx = hi - n ∧ Inv (hi - n) w0
  obtain ⟨wm', om', rem', hev, hr, hI⟩ :=
    evalMemStmt_hForRange_run (R := R) (A := A) (u := u) (Dc := Dc) (by omega)
      idx bnd hi_vi hb_vi hne_ib (eC 0) (eV hiS) body stepCost
      (by simp [HExpr.depth]) (by simp [HExpr.depth]) trivial hs_vi wm om rem 0 hi hwm
      trivial (evalHExpr_const (Nat.two_pow_pos w))
      (fun w1 hf1 => ⟨trivial, rp_ev_v ((hf1 hiS hs_vi.1 hne_hi).trans hhi)⟩)
      (Nat.zero_le _) (hhi ▸ hwm hiS) Inv'
      (fun n w1 w2 heq ⟨hn, hb, hix, hIk⟩ =>
        ⟨hn, (heq bnd hb_vi.1).symm.trans hb, (heq idx hi_vi.1).symm.trans hix,
          hFr _ w1 w2 (fun x hx _ _ => heq x hx) hIk⟩)
      (fun w2 hf2 => by
        refine ⟨by omega, ?_, ?_, ?_⟩
        · rw [hf2 bnd hb_vi.1, Function.update_self]
        · rw [hf2 idx hi_vi.1, Function.update_of_ne hne_ib, Function.update_self]; omega
        · rw [Nat.sub_zero, Nat.sub_self]
          exact hFr 0 wm w2 (fun x hx hxi hxb => by
            rw [hf2 x hx, Function.update_of_ne hxb, Function.update_of_ne hxi]) hInit)
      (fun n w0 ⟨hn, hb, hix, _⟩ => ⟨hb, hix, fun hpos => by omega⟩)
      (fun n w0 om0 r0 hpos ⟨hn, hb, hix, hIk⟩ hw0 hr0 => by
        obtain ⟨w1, r1, he1, hr1, _, h1i, h1b, h1I⟩ :=
          hStep (hi - n) w0 om0 (by omega) hIk hix hb hw0 r0 hr0
        refine ⟨w1, om0, r1, he1, hr1, h1i.trans hix.symm, h1b.trans hb.symm,
          by omega, by rw [Function.update_of_ne hne_ib.symm, h1b],
          by rw [Function.update_self, hix]; omega, ?_⟩
        have heq_k : hi - (n - 1) = hi - n + 1 := by omega
        rw [heq_k]
        exact hFr _ w1 _ (fun x _ hxi _ => (Function.update_of_ne hxi _ _).symm) h1I)
      (by dsimp only [hExprCost]; rw [Nat.sub_zero]; omega)
  have hom : om' = om := evalMemStmt_hForRange_om_eq (by omega) hNSO hev
  rw [hom] at hev
  have hwm' := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm' om rem' hev hwm).2
  dsimp only [hExprCost] at hr
  rw [Nat.sub_zero] at hr
  exact ⟨wm', rem', hev, by omega, hwm', by simpa [Inv'] using hI.2.2.2⟩

/-! ### Static-Table Access Helpers (`deg4RefWords`) -/

private lemma rp_flatMap_triple_len {α : Type*} (f g h : α → ℕ) :
    ∀ l : List α, (l.flatMap fun x => [f x, g x, h x]).length = 3 * l.length
  | [] => rfl
  | _ :: xs => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil,
      rp_flatMap_triple_len f g h xs]
    omega

private lemma rp_flatMap_triple_get {α : Type*} (f g h : α → ℕ) :
    ∀ (l : List α) (i : ℕ) (hi : i < l.length),
      (l.flatMap fun x => [f x, g x, h x])[3 * i]'(by
        rw [rp_flatMap_triple_len]; omega) = f l[i] ∧
      (l.flatMap fun x => [f x, g x, h x])[3 * i + 1]'(by
        rw [rp_flatMap_triple_len]; omega) = g l[i]
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | x :: xs, 0, _ => ⟨rfl, rfl⟩
  | x :: xs, i + 1, hi => by
    have hi' : i < xs.length := by simpa using hi
    have ih := rp_flatMap_triple_get f g h xs i hi'
    have h0 : 3 * (i + 1) = 3 * i + 1 + 1 + 1 := by omega
    have h1 : 3 * (i + 1) + 1 = (3 * i + 1) + 1 + 1 + 1 := by omega
    simp only [List.flatMap_cons, List.getElem_cons_succ]
    refine ⟨?_, ?_⟩
    · simp only [h0, List.cons_append, List.nil_append, List.getElem_cons_succ]
      exact ih.1
    · simp only [h1, List.cons_append, List.nil_append, List.getElem_cons_succ]
      exact ih.2

private lemma rp_get_app_mid {α : Type*} (l1 l2 l3 : List α) (i : ℕ) (hi : i < l2.length) :
    (l1 ++ l2 ++ l3)[l1.length + i]'(by simp only [List.length_append]; omega) = l2[i] := by
  rw [List.getElem_append_left (by simp only [List.length_append]; omega),
    List.getElem_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left]

private lemma rp_deg4_D_le_two_padM (kD : ℕ) (hk : 2 ≤ kD) (Dg : Deg4Graph (2 ^ kD)) :
    2 ^ kD ≤ 2 * (refRestData kD hk Dg).padM := by
  let refR := refRestData kD hk Dg
  rw [← refR.padDef_sum]
  have h1 : ∑ _v : Fin refR.G.d, 1 ≤ ∑ v : Fin refR.G.d, refR.padDef v :=
    Finset.sum_le_sum fun v _ => le_trans (by decide) (refR.padDef_bounds v).1
  have hd : refR.G.d = 2 ^ kD := rfl
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hd] using h1

private lemma rp_deg4_facts (kD : ℕ) (hk : 2 ≤ kD) (Dg : Deg4Graph (2 ^ kD))
    (deg4P : ℕ) {wm : ℕ → ℕ}
    (hDeg4 : ∀ i : Fin (deg4RefWords kD hk Dg deg4P).length,
      wm (deg4P + i.val) = (deg4RefWords kD hk Dg deg4P)[i.val]'i.isLt) :
    let D := 2 ^ kD
    let refR := refRestData kD hk Dg
    let ints := allRefIntEdges kD hk Dg
    let padListP := deg4P + 7 + D
    let intP := padListP + 2 * refR.padM
    7 + D + 2 * refR.padM + 3 * ints.length ≤ (deg4RefWords kD hk Dg deg4P).length ∧
    wm deg4P = D ∧
    wm (deg4P + 1) = refR.padM ∧
    wm (deg4P + 2) = ints.length ∧
    wm (deg4P + 4) = padListP ∧
    wm (deg4P + 5) = intP ∧
    (∀ idx (h : idx < 2 * refR.padM),
      wm (padListP + idx) = (refR.padList[idx]'(by rw [refR.padList_length]; exact h)).val) ∧
    (∀ ie (h : ie < ints.length),
      wm (intP + 3 * ie) = (ints[ie]'h).1.1.val ∧
      wm (intP + 3 * ie + 1) = (ints[ie]'h).1.2.1.val) := by
  intro D refR ints padListP intP
  let hdr : List ℕ :=
    [D, refR.padM, ints.length, deg4P + 7, padListP, intP, intP + 3 * ints.length]
  let padDefL : List ℕ := (List.finRange D).map fun v : Fin D => refR.padDef v
  let padListL : List ℕ := (List.finRange (2 * refR.padM)).map fun idx =>
    (refR.padList[idx.val]'(by rw [refR.padList_length]; exact idx.isLt)).val
  let intL : List ℕ := ints.flatMap fun e => [e.1.1.val, e.1.2.1.val, e.1.2.2.val]
  let intRevL : List ℕ := ints.map fun e => ints.idxOf (refR.intRev e)
  let adjL : List ℕ := (List.finRange D).flatMap fun u =>
    (List.finRange D).map fun v => Dg.adjCount u v
  have hw_eq : deg4RefWords kD hk Dg deg4P =
      hdr ++ padDefL ++ padListL ++ intL ++ intRevL ++ adjL := rfl
  have hl_hdr : hdr.length = 7 := rfl
  have hl_pd : padDefL.length = D :=
    (List.length_map (f := fun v : Fin D => refR.padDef v)).trans List.length_finRange
  have hl_pl : padListL.length = 2 * refR.padM := by simp [padListL]
  have hl_il : intL.length = 3 * ints.length := rp_flatMap_triple_len _ _ _ ints
  have hlen : 7 + D + 2 * refR.padM + 3 * ints.length ≤
      (deg4RefWords kD hk Dg deg4P).length := by
    rw [hw_eq]; simp only [List.length_append, hl_hdr, hl_pd, hl_pl, hl_il]; omega
  have hget : ∀ j (hj : j < (deg4RefWords kD hk Dg deg4P).length),
      wm (deg4P + j) = (hdr ++ padDefL ++ padListL ++ intL ++ intRevL ++ adjL)[j]'(hw_eq ▸ hj) :=
    fun j hj => hDeg4 ⟨j, hj⟩
  have hhdr : ∀ j (hj : j < 7), wm (deg4P + j) = hdr[j]'hj := fun j hj => by
    rw [hget j (by omega)]
    rw [List.getElem_append_left, List.getElem_append_left, List.getElem_append_left,
      List.getElem_append_left, List.getElem_append_left]
    all_goals simp only [List.length_append, hl_hdr, hl_pd, hl_pl, hl_il]; omega
  refine ⟨hlen, hhdr 0 (by decide), hhdr 1 (by decide), hhdr 2 (by decide),
    hhdr 4 (by decide), hhdr 5 (by decide), ?_, ?_⟩
  · intro idx hidx
    have ha : padListP + idx = deg4P + (7 + D + idx) := by dsimp only [padListP]; omega
    rw [ha, hget (7 + D + idx) (by omega)]
    have hassoc : hdr ++ padDefL ++ padListL ++ intL ++ intRevL ++ adjL =
        (hdr ++ padDefL) ++ padListL ++ (intL ++ intRevL ++ adjL) := by simp [List.append_assoc]
    have hmid := rp_get_app_mid (hdr ++ padDefL) padListL (intL ++ intRevL ++ adjL) idx
      (by omega)
    have hl1 : (hdr ++ padDefL).length = 7 + D := by simp [hl_hdr, hl_pd]
    simp only [hassoc, ← hl1, hmid, padListL, List.getElem_map, List.getElem_finRange]
    rfl
  · intro ie hie
    have hassoc : hdr ++ padDefL ++ padListL ++ intL ++ intRevL ++ adjL =
        (hdr ++ padDefL ++ padListL) ++ intL ++ (intRevL ++ adjL) := by simp [List.append_assoc]
    have hl1 : (hdr ++ padDefL ++ padListL).length = 7 + D + 2 * refR.padM := by
      simp [hl_hdr, hl_pd, hl_pl]; omega
    have htr := rp_flatMap_triple_get
      (fun e : refR.IntEdge => e.1.1.val) (fun e => e.1.2.1.val) (fun e => e.1.2.2.val)
      ints ie hie
    have ha0 : intP + 3 * ie = deg4P + (7 + D + 2 * refR.padM + 3 * ie) := by
      dsimp only [intP, padListP]; omega
    have ha1 : intP + 3 * ie + 1 = deg4P + (7 + D + 2 * refR.padM + (3 * ie + 1)) := by
      dsimp only [intP, padListP]; omega
    have hm0 := rp_get_app_mid (hdr ++ padDefL ++ padListL) intL (intRevL ++ adjL) (3 * ie)
      (by omega)
    have hm1 := rp_get_app_mid (hdr ++ padDefL ++ padListL) intL (intRevL ++ adjL) (3 * ie + 1)
      (by omega)
    refine ⟨?_, ?_⟩
    · rw [ha0, hget _ (by omega)]; simp only [hassoc, ← hl1, hm0]; exact htr.1
    · rw [ha1, hget _ (by omega)]; simp only [hassoc, ← hl1, hm1]; exact htr.2

private lemma rp_two_mul_le {a Bh B : ℕ} (ha : a < Bh) (hpow : B = 2 * Bh) :
    2 * a ≤ B := by omega

private lemma rp_padEnd_val_eq (refR : RestorationData) (k : Fin refR.padM) :
    (refR.padEnd k false).val =
      (refR.padList[k.val + refR.padM]'(by rw [refR.padList_length]; have := k.isLt; omega)).val ∧
    (refR.padEnd k true).val =
      (refR.padList[k.val]'(by rw [refR.padList_length]; have := k.isLt; omega)).val :=
  ⟨rfl, rfl⟩

/-! #### Execution Sub-Lemmas for `hBuildRestPadParams` -/

private lemma rp_eval_restPadInitA1 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (EB : ExplicitLaneSymBlockParams) {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    {curL L' deg4P D padM padListP : ℕ}
    (hL : curL = EB.kD + L') (hL'w : L' < w) (hkDw : EB.kD < 2 ^ w)
    (h300 : 300 ≤ deg4P) (hd4w : deg4P + 5 ≤ 2 ^ w)
    (hCurL : wm dvCurL = curL) (hD4 : wm dvDeg4Ptr = deg4P)
    (hm0 : wm deg4P = D) (hm1 : wm (deg4P + 1) = padM) (hm4 : wm (deg4P + 4) = padListP) :
    RpLin w R A u Dc (restPadInitA1 EB) wm om 0 650 (fun w' =>
      w' dvWorkH = 2 ^ L' ∧ w' dvWorkE = D ∧ w' dvWorkF = padM ∧ w' dvWorkG = padListP ∧
      ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvWorkH, dvWorkE, dvWorkF, dvWorkG] → w' x = wm x) := by
  dsimp only [restPadInitA1, mSeqList]
  refine rp_bind hw hwm (rp_a_c hw dvTmp1 EB.kD hwm hkDw) ?_
  rintro w1 hw1 ⟨v1, f1⟩
  refine rp_bind hw hw1
    (rp_a_sub_v hw dvTmp2 dvCurL dvTmp1 rfl rfl hw1 (rp_fr f1 rfl hCurL) v1 (by omega)) ?_
  rintro w2 hw2 ⟨v2, f2⟩
  have hv2 : w2 dvTmp2 = L' := v2.trans (by omega)
  refine rp_bind hw hw2 (rp_a_shl1 hw dvWorkH dvTmp2 rfl hw2 hv2 hL'w) ?_
  rintro w3 hw3 ⟨v3, f3⟩
  have h3d : w3 dvDeg4Ptr = deg4P := rp_fr f3 rfl (rp_fr f2 rfl (rp_fr f1 rfl hD4))
  have h3m0 : w3 deg4P = D := rp_fr_ge f3 rfl h300 (rp_fr_ge f2 rfl h300
    (rp_fr_ge f1 rfl h300 hm0))
  refine rp_bind hw hw3 (rp_a_load_v hw dvWorkE dvDeg4Ptr rfl hw3 h3d (by omega) h3m0) ?_
  rintro w4 hw4 ⟨v4, f4⟩
  have h4d : w4 dvDeg4Ptr = deg4P := rp_fr f4 rfl h3d
  have h4m1 : w4 (deg4P + 1) = padM := rp_fr_ge f4 rfl (by omega) (rp_fr_ge f3 rfl (by omega)
    (rp_fr_ge f2 rfl (by omega) (rp_fr_ge f1 rfl (by omega) hm1)))
  refine rp_bind hw hw4
    (rp_a_load_add_c hw dvWorkF dvDeg4Ptr 1 rfl hw4 h4d (by omega) (by omega) h4m1) ?_
  rintro w5 hw5 ⟨v5, f5⟩
  have h5d : w5 dvDeg4Ptr = deg4P := rp_fr f5 rfl h4d
  have h5m4 : w5 (deg4P + 4) = padListP := rp_fr_ge f5 rfl (by omega)
    (rp_fr_ge f4 rfl (by omega) (rp_fr_ge f3 rfl (by omega)
      (rp_fr_ge f2 rfl (by omega) (rp_fr_ge f1 rfl (by omega) hm4))))
  refine rp_post
    (rp_a_load_add_c hw dvWorkG dvDeg4Ptr 4 rfl hw5 h5d (by omega) (by omega) h5m4)
    fun w6 _ ⟨v6, f6⟩ => ?_
  refine ⟨rp_fr f6 rfl (rp_fr f5 rfl (rp_fr f4 rfl v3)),
    rp_fr f6 rfl (rp_fr f5 rfl v4), rp_fr f6 rfl v5, v6, fun x hx hn => ?_⟩
  rw [f6 x hx (rp_ne_mem hn rfl), f5 x hx (rp_ne_mem hn rfl), f4 x hx (rp_ne_mem hn rfl),
    f3 x hx (rp_ne_mem hn rfl), f2 x hx (rp_ne_mem hn rfl), f1 x hx (rp_ne_mem hn rfl)]

private lemma rp_eval_restPadArcEnds {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w) {k dir padM padListP e0 e1 : ℕ}
    (hk : k < padM) (h300 : 300 ≤ padListP) (hplw : padListP + 2 * padM ≤ 2 ^ w)
    (hkv : wm dvTmp4 = k) (hdir : wm dvTmp3 = dir)
    (hM : wm dvWorkF = padM) (hPL : wm dvWorkG = padListP)
    (he0 : wm (padListP + (k + padM)) = e0) (he1 : wm (padListP + k) = e1) :
    RpLin w R A u Dc restPadArcEnds wm om 0 580 (fun w' =>
      w' dvTmp7 = (if dir = 0 then e0 else e1) ∧
      w' dvTmp8 = (if dir = 0 then e1 else e0) ∧
      ∀ x, 32 ≤ x → x ∉ [dvTmp5, dvTmp6, dvTmp7, dvTmp8] → w' x = wm x) := by
  dsimp only [restPadArcEnds, mSeqList]
  refine rp_bind hw hwm
    (rp_a_add_v hw dvTmp5 dvTmp4 dvWorkF rfl rfl hwm hkv hM (by omega)) ?_
  rintro w1 hw1 ⟨v1, f1⟩
  refine rp_bind hw hw1
    (rp_a_load_add_v hw dvTmp5 dvWorkG dvTmp5 rfl rfl hw1
      (rp_fr f1 rfl hPL) v1 (by omega) (by omega) (rp_fr_ge f1 rfl (by omega) he0)) ?_
  rintro w2 hw2 ⟨v2, f2⟩
  refine rp_bind hw hw2
    (rp_a_load_add_v hw dvTmp6 dvWorkG dvTmp4 rfl rfl hw2
      (rp_fr f2 rfl (rp_fr f1 rfl hPL)) (rp_fr f2 rfl (rp_fr f1 rfl hkv))
      (by omega) (by omega) (rp_fr_ge f2 rfl (by omega) (rp_fr_ge f1 rfl (by omega) he1))) ?_
  rintro w3 hw3 ⟨v3, f3⟩
  have h3e0 := rp_fr f3 rfl v2
  have h3d := rp_fr f3 rfl (rp_fr f2 rfl (rp_fr f1 rfl hdir))
  refine rp_if_v hw dvTmp3 rfl hw3 h3d
    (fun hd0 wa hwa hfa => ?_) (fun hd1 wa hwa hfa => ?_)
  · refine rp_bind hw hwa
      (rp_a_v hw dvTmp7 dvTmp5 rfl hwa ((hfa _ (by decide)).trans h3e0)) ?_
    rintro wb hwb ⟨vb, fb⟩
    refine rp_post
      (rp_a_v hw dvTmp8 dvTmp6 rfl hwb (rp_fr fb rfl ((hfa _ (by decide)).trans v3)))
      fun wc _ ⟨vc, fc⟩ => ?_
    refine ⟨by rw [if_pos hd0]; exact rp_fr fc rfl vb, by rw [if_pos hd0]; exact vc,
      fun x hx hn => ?_⟩
    rw [fc x hx (rp_ne_mem hn rfl), fb x hx (rp_ne_mem hn rfl), hfa x hx,
      f3 x hx (rp_ne_mem hn rfl), f2 x hx (rp_ne_mem hn rfl), f1 x hx (rp_ne_mem hn rfl)]
  · refine rp_bind hw hwa
      (rp_a_v hw dvTmp7 dvTmp6 rfl hwa ((hfa _ (by decide)).trans v3)) ?_
    rintro wb hwb ⟨vb, fb⟩
    refine rp_post
      (rp_a_v hw dvTmp8 dvTmp5 rfl hwb (rp_fr fb rfl ((hfa _ (by decide)).trans h3e0)))
      fun wc _ ⟨vc, fc⟩ => ?_
    refine ⟨by rw [if_neg hd1]; exact rp_fr fc rfl vb, by rw [if_neg hd1]; exact vc,
      fun x hx hn => ?_⟩
    rw [fc x hx (rp_ne_mem hn rfl), fb x hx (rp_ne_mem hn rfl), hfa x hx,
      f3 x hx (rp_ne_mem hn rfl), f2 x hx (rp_ne_mem hn rfl), f1 x hx (rp_ne_mem hn rfl)]

/-! ### Part 2: `hBuildRestToLaneParams` (`canonRest` Move 5, `toLane` + `canonRestCfg`) -/

/-! #### `netStaticWords` Access and Pure `canonNewGraph` / `canonRArcList` Lemmas -/

private lemma rp_dIdx_facts (N : WireNetworkSpec) {nV nI nE : ℕ}
    (cV : Fin nV ≃ N.V) (cI : Fin nI ≃ N.I) (cE : Fin nE ≃ N.E)
    (ptr0 : ℕ) {wm : ℕ → ℕ}
    (hD : ∀ i : Fin (netStaticWords N cV cI cE ptr0).length,
      wm (ptr0 + i.val) = (netStaticWords N cV cI cE ptr0)[i.val]'i.isLt) :
    let ssP := ptr0 + 13 + 2 * nI
    let sdP := ssP + nE
    let eCP := ptr0 + 13 + 4 * nI + 3 * nE
    let hE : nE = Fintype.card N.E := (Fintype.card_fin nE).symm.trans (Fintype.card_congr cE)
    13 + 4 * nI + 4 * nE ≤ (netStaticWords N cV cI cE ptr0).length ∧
    wm (ptr0 + 2) = nE ∧
    wm (ptr0 + 5) = ssP ∧
    wm (ptr0 + 6) = sdP ∧
    wm (ptr0 + 10) = eCP ∧
    (∀ ce (h : ce < nE), wm (ssP + ce) = (cV.symm (N.supSrc (cE ⟨ce, h⟩))).val) ∧
    (∀ ce (h : ce < nE), wm (sdP + ce) = (cV.symm (N.supDst (cE ⟨ce, h⟩))).val) ∧
    (∀ ei (h : ei < nE),
      wm (eCP + ei) = (cE.symm ((eIdx N).symm (Fin.cast hE ⟨ei, h⟩))).val) := by
  intro ssP sdP eCP hE
  let dsP := ptr0 + 13
  let ddP := dsP + nI
  let ssP0 := ddP + nI
  let sdP0 := ssP0 + nE
  let cIP := sdP0 + nE
  let iCP := cIP + nI
  let cEP := iCP + nI
  let eCP0 := cEP + nE
  let cVP := eCP0 + nE
  let vCP := cVP + nV
  let hdr : List ℕ := [nV, nI, nE, dsP, ddP, ssP0, sdP0, cIP, iCP, cEP, eCP0, cVP, vCP]
  let demSrcL := (List.finRange nI).map fun i => (cV.symm (N.demSrc (cI i))).val
  let demDstL := (List.finRange nI).map fun i => (cV.symm (N.demDst (cI i))).val
  let supSrcL := (List.finRange nE).map fun e => (cV.symm (N.supSrc (cE e))).val
  let supDstL := (List.finRange nE).map fun e => (cV.symm (N.supDst (cE e))).val
  let cToIL := (List.finRange nI).map fun i => (iIdx N (cI i)).val
  let hI : nI = Fintype.card N.I := (Fintype.card_fin nI).symm.trans (Fintype.card_congr cI)
  let iToCL := (List.finRange nI).map fun i => (cI.symm ((iIdx N).symm (Fin.cast hI i))).val
  let cToEL := (List.finRange nE).map fun e => (eIdx N (cE e)).val
  let eToCL := (List.finRange nE).map fun e => (cE.symm ((eIdx N).symm (Fin.cast hE e))).val
  let pref := hdr ++ demSrcL ++ demDstL ++ supSrcL ++ supDstL ++ cToIL ++ iToCL ++ cToEL ++ eToCL
  obtain ⟨tail, htail⟩ : ∃ tail : List ℕ, netStaticWords N cV cI cE ptr0 = pref ++ tail := by
    have ha : ∀ p a b c d : List ℕ, p ++ a ++ b ++ c ++ d = p ++ (a ++ b ++ c ++ d) :=
      fun _ _ _ _ _ => by simp only [List.append_assoc]
    exact ⟨_, ha pref _ _ _ _⟩
  have hlp : pref.length = 13 + 4 * nI + 4 * nE := by
    simp only [pref, hdr, demSrcL, demDstL, supSrcL, supDstL, cToIL, iToCL, cToEL, eToCL,
      List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_finRange]
    omega
  have hlen : 13 + 4 * nI + 4 * nE ≤ (netStaticWords N cV cI cE ptr0).length := by
    rw [htail, List.length_append, hlp]; omega
  have hget : ∀ j (hj : j < pref.length), wm (ptr0 + j) = pref[j]'hj := fun j hj => by
    have h0 := hD ⟨j, by omega⟩
    dsimp only at h0
    rw [h0]
    simp only [htail, List.getElem_append_left hj]
  have hhdr : ∀ j (hj : j < 13), wm (ptr0 + j) = hdr[j]'hj := fun j hj => by
    rw [hget j (by omega)]
    have ha : pref = [] ++ hdr ++
        (demSrcL ++ demDstL ++ supSrcL ++ supDstL ++ cToIL ++ iToCL ++ cToEL ++ eToCL) := by
      simp [pref, List.append_assoc]
    have hm := rp_get_app_mid [] hdr
      (demSrcL ++ demDstL ++ supSrcL ++ supDstL ++ cToIL ++ iToCL ++ cToEL ++ eToCL) j hj
    simpa [ha] using hm
  have hss_eq : ssP0 = ssP := by dsimp only [ssP0, ddP, dsP, ssP]; omega
  have hsd_eq : sdP0 = sdP := by dsimp only [sdP0, sdP]; rw [hss_eq]
  have hec_eq : eCP0 = eCP := by dsimp only [eCP0, cEP, iCP, cIP, sdP0, ssP0, ddP, dsP, eCP]; omega
  refine ⟨hlen, hhdr 2 (by decide), (hhdr 5 (by decide)).trans hss_eq,
    (hhdr 6 (by decide)).trans hsd_eq, (hhdr 10 (by decide)).trans hec_eq, ?_, ?_, ?_⟩
  · intro ce hce
    have ha : ssP + ce = ptr0 + (13 + 2 * nI + ce) := by dsimp only [ssP]; omega
    rw [ha, hget _ (by omega)]
    let l1 := hdr ++ demSrcL ++ demDstL
    let l3 := supDstL ++ cToIL ++ iToCL ++ cToEL ++ eToCL
    have hp : pref = l1 ++ supSrcL ++ l3 := by simp [pref, l1, l3, List.append_assoc]
    have hl1 : l1.length = 13 + 2 * nI := by
      simp [l1, hdr, demSrcL, demDstL]; omega
    have hm := rp_get_app_mid l1 supSrcL l3 ce (by simp [supSrcL, hce])
    simp only [hp, ← hl1, hm, supSrcL, List.getElem_map, List.getElem_finRange]; rfl
  · intro ce hce
    have ha : sdP + ce = ptr0 + (13 + 2 * nI + nE + ce) := by dsimp only [sdP, ssP]; omega
    rw [ha, hget _ (by omega)]
    let l1 := hdr ++ demSrcL ++ demDstL ++ supSrcL
    let l3 := cToIL ++ iToCL ++ cToEL ++ eToCL
    have hp : pref = l1 ++ supDstL ++ l3 := by simp [pref, l1, l3, List.append_assoc]
    have hl1 : l1.length = 13 + 2 * nI + nE := by
      simp [l1, hdr, demSrcL, demDstL, supSrcL]; omega
    have hm := rp_get_app_mid l1 supDstL l3 ce (by simp [supDstL, hce])
    simp only [hp, ← hl1, hm, supDstL, List.getElem_map, List.getElem_finRange]; rfl
  · intro ei hei
    have ha : eCP + ei = ptr0 + (13 + 4 * nI + 3 * nE + ei) := by dsimp only [eCP]; omega
    rw [ha, hget _ (by omega)]
    let l1 := hdr ++ demSrcL ++ demDstL ++ supSrcL ++ supDstL ++ cToIL ++ iToCL ++ cToEL
    have hp : pref = l1 ++ eToCL ++ [] := by simp [pref, l1, List.append_assoc]
    have hl1 : l1.length = 13 + 4 * nI + 3 * nE := by
      simp [l1, hdr, demSrcL, demDstL, supSrcL, supDstL, cToIL, iToCL, cToEL]; omega
    have hm := rp_get_app_mid l1 eToCL [] ei (by simp [eToCL, hei])
    simp only [hp, ← hl1, hm, eToCL, List.getElem_map, List.getElem_finRange]; rfl

private lemma rp_flatMap_finRange_len {α : Type*} (K : ℕ) :
    ∀ (m : ℕ) (g : Fin m → List α), (∀ i, (g i).length = K) →
      ((List.finRange m).flatMap g).length = m * K
  | 0, _, _ => by simp
  | m + 1, g, hg => by
    rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton, List.length_append,
      List.flatMap_map]
    have ih := rp_flatMap_finRange_len K m (fun i => g i.castSucc) (fun i => hg i.castSucc)
    change ((List.finRange m).flatMap fun i => g i.castSucc).length + (g (Fin.last m)).length = _
    rw [ih, hg (Fin.last m), Nat.succ_mul]

private lemma rp_flatMap_finRange_get {α : Type*} (K : ℕ) (hK : 0 < K) :
    ∀ (m : ℕ) (g : Fin m → List α) (hg : ∀ i, (g i).length = K) (t : ℕ) (ht : t < m * K),
      ((List.finRange m).flatMap g)[t]'(by rw [rp_flatMap_finRange_len K m g hg]; exact ht) =
        (g ⟨t / K, Nat.div_lt_of_lt_mul (ht.trans_eq (Nat.mul_comm _ _))⟩)[t % K]'(by
          rw [hg]; exact Nat.mod_lt _ hK)
  | 0, _, _, _, ht => absurd ht (by simp)
  | m + 1, g, hg, t, ht => by
    have hsplit : (List.finRange (m + 1)).flatMap g =
        ((List.finRange m).flatMap fun i => g i.castSucc) ++ g (Fin.last m) := by
      rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton, List.flatMap_map]
    have hlm : ((List.finRange m).flatMap fun i => g i.castSucc).length = m * K :=
      rp_flatMap_finRange_len K m (fun i => g i.castSucc) (fun i => hg i.castSucc)
    simp only [hsplit]
    by_cases hlt : t < m * K
    · rw [List.getElem_append_left (by omega)]
      exact rp_flatMap_finRange_get K hK m (fun i => g i.castSucc)
        (fun i => hg i.castSucc) t hlt
    · rw [List.getElem_append_right (by omega)]
      simp only [hlm]
      have hge : m * K ≤ t := Nat.le_of_not_lt hlt
      have hsub : t - m * K < K := by rw [Nat.succ_mul] at ht; omega
      have hteq : t = m * K + (t - m * K) := by omega
      have hdiv : t / K = m := by
        have ht' : t = K * m + (t - m * K) := by rw [Nat.mul_comm]; exact hteq
        conv_lhs => rw [ht']
        rw [Nat.mul_add_div hK, Nat.div_eq_of_lt hsub, Nat.add_zero]
      have hmod : t % K = t - m * K := by
        conv_lhs => rw [hteq]
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hsub]
      have hfin : (⟨t / K, Nat.div_lt_of_lt_mul (ht.trans_eq (Nat.mul_comm _ _))⟩ : Fin (m + 1)) =
          Fin.last m := Fin.ext hdiv
      simp only [hfin, hmod]

private lemma rp_filterSubList_append {A V : Type*} [DecidableEq V]
    (l1 l2 : List A) (f : A → V) (v : V) :
    filterSubList (l1 ++ l2) f v = filterSubList l1 f v ++ filterSubList l2 f v := by
  simp [filterSubList, List.filterMap_append]

private lemma rp_filterSubList_take_succ {A V : Type*} [DecidableEq V]
    (allA : List A) (f : A → V) (v : V) (r : ℕ) (hr : r < allA.length) :
    (filterSubList (allA.take (r + 1)) f v).length =
      (filterSubList (allA.take r) f v).length + (if f allA[r] = v then 1 else 0) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hr, Option.toList_some,
    rp_filterSubList_append, List.length_append]
  congr 1
  dsimp only [filterSubList, List.filterMap_cons, List.filterMap_nil]
  by_cases h : f allA[r] = v <;> simp [h]

private lemma rp_listNumOfFilter_getElem {A V : Type*} [Fintype A] [DecidableEq A] [DecidableEq V]
    (allA : List A) (hnd : allA.Nodup) (hcomp : ∀ a, a ∈ allA)
    (f : A → V) {d : ℕ} (hcard : ∀ v, Fintype.card {a : A // f a = v} = d)
    (r : ℕ) (hr : r < allA.length) :
    (listNumOfFilter allA hnd hcomp f hcard (f allA[r]) ⟨allA[r], rfl⟩).val =
      (filterSubList (allA.take r) f (f allA[r])).length := by
  let v := f allA[r]
  have hsp : allA = allA.take r ++ (allA[r] :: allA.drop (r + 1)) := by
    conv_lhs => rw [← List.take_append_drop r allA, List.drop_eq_getElem_cons hr]
  have hfsp : filterSubList allA f v =
      filterSubList (allA.take r) f v ++
        (⟨allA[r], rfl⟩ :: filterSubList (allA.drop (r + 1)) f v) := by
    conv_lhs => rw [hsp]
    rw [rp_filterSubList_append]
    congr 1
    simp [filterSubList, v]
  let k := (filterSubList (allA.take r) f v).length
  have hk : k < (filterSubList allA f v).length := by
    rw [hfsp, List.length_append, List.length_cons]; dsimp only [k]; omega
  have hgk : (filterSubList allA f v)[k]'hk = ⟨allA[r], rfl⟩ := by
    simp only [hfsp, k, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
  let eL := listMemEquiv (filterSubList allA f v) (filterSubList_nodup allA hnd f v)
    (filterSubList_mem allA hcomp f v)
  have heL : eL ⟨k, hk⟩ = ⟨allA[r], rfl⟩ := hgk
  have hsym := eL.symm_apply_apply ⟨k, hk⟩
  rw [heL] at hsym
  exact congrArg Fin.val hsym

private lemma rp_canonRArcList_len_64 (cf : CanonCfg) (n : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) :
    (canonRArcList cf n hn Dg).length = cf.nX * 2 ^ n * 64 := by
  classical
  let e1 := listMemEquiv (canonRArcList cf n hn Dg)
    (canonRArcList_nodup cf n hn Dg) (canonRArcList_mem cf n hn Dg)
  let e2 := arcSlotEquiv (canonRSrc cf n hn Dg hd)
    (listNumOfFilter (canonRArcList cf n hn Dg) (canonRArcList_nodup cf n hn Dg)
      (canonRArcList_mem cf n hn Dg) (canonRSrc cf n hn Dg hd) (canonRSrc_card cf n hn Dg hd))
  rw [← Fintype.card_fin (canonRArcList cf n hn Dg).length, Fintype.card_congr (e1.trans e2),
    Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    ← Fintype.card_congr cf.eX, Fintype.card_fin]

private lemma rp_canonRArcList_segs (cf : CanonCfg) (n : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) :
    let D := 2 ^ n
    let ints := allRefIntEdges n hn Dg
    let padM := (refRestData n hn Dg).padM
    let allA := canonRArcList cf n hn Dg
    let nL1 := cf.nX * D
    let nL12 := nL1 + cf.nX * 2 * ints.length
    allA.length = nL12 + cf.nX * padM * 2 ∧
    (∀ r (hr : r < nL1),
      allA[r]'(by rw [rp_canonRArcList_len_64 cf n hn Dg hd]; dsimp only [nL1, D] at hr; omega) =
        .inl (cf.eX ⟨r / D, Nat.div_lt_of_lt_mul (hr.trans_eq (Nat.mul_comm _ _))⟩,
          ⟨r % D, hd.symm ▸ Nat.mod_lt _ (Nat.two_pow_pos n)⟩)) ∧
    (∀ t (ht : t < cf.nX * 2 * ints.length),
      have hI0 : 0 < ints.length := Nat.pos_of_ne_zero fun h => by
        rw [h, Nat.mul_zero] at ht; exact Nat.not_lt_zero _ ht
      have hq : t / ints.length < cf.nX * 2 :=
        Nat.div_lt_of_lt_mul (ht.trans_eq (Nat.mul_comm _ _))
      allA[nL1 + t]? = some (.inr (.inl
        (cf.eX ⟨t / ints.length / 2, Nat.div_lt_of_lt_mul (hq.trans_eq (Nat.mul_comm _ _))⟩,
          ⟨(t / ints.length) % 2, Nat.mod_lt _ (by decide)⟩,
          ints[t % ints.length]'(Nat.mod_lt _ hI0))))) ∧
    (∀ t (ht : t < cf.nX * padM * 2),
      have hM0 : 0 < padM := restData_padM_pos (refRestData n hn Dg)
      have hq : t / 2 < cf.nX * padM := Nat.div_lt_of_lt_mul (ht.trans_eq (Nat.mul_comm _ _))
      allA[nL12 + t]? = some (.inr (.inr
        (cf.eX ⟨t / 2 / padM, Nat.div_lt_of_lt_mul (hq.trans_eq (Nat.mul_comm _ _))⟩,
          ⟨(t / 2) % padM, Nat.mod_lt _ hM0⟩,
          decide (t % 2 = 1))))) := by
  intro D ints padM allA nL1 nL12
  let L1 : List (CanonRArc cf n hn Dg) := (List.finRange cf.nX).flatMap fun ix =>
    (List.finRange cf.G.d).map fun h => .inl (cf.eX ix, h)
  let L2 : List (CanonRArc cf n hn Dg) := (List.finRange cf.nX).flatMap fun ix =>
    (List.finRange 2).flatMap fun c => ints.map fun e => .inr (.inl (cf.eX ix, c, e))
  let L3 : List (CanonRArc cf n hn Dg) := (List.finRange cf.nX).flatMap fun ix =>
    (List.finRange padM).flatMap fun k =>
      ([false, true] : List Bool).map fun b => .inr (.inr (cf.eX ix, k, b))
  have hall : allA = L1 ++ L2 ++ L3 := rfl
  have hl1 : L1.length = nL1 :=
    rp_flatMap_finRange_len D cf.nX _ (fun _ => by simp [D, hd])
  have hl2 : L2.length = cf.nX * 2 * ints.length := by
    have h := rp_flatMap_finRange_len (2 * ints.length) cf.nX
      (fun ix => (List.finRange 2).flatMap fun c =>
        ints.map fun e => (Sum.inr (Sum.inl (cf.eX ix, c, e)) : CanonRArc cf n hn Dg))
      (fun _ => rp_flatMap_finRange_len ints.length 2 _ (fun _ => by simp))
    exact h.trans (Nat.mul_assoc _ _ _).symm
  have hl3 : L3.length = cf.nX * padM * 2 := by
    have h := rp_flatMap_finRange_len (padM * 2) cf.nX
      (fun ix => (List.finRange padM).flatMap fun k =>
        ([false, true] : List Bool).map fun b =>
          (Sum.inr (Sum.inr (cf.eX ix, k, b)) : CanonRArc cf n hn Dg))
      (fun _ => rp_flatMap_finRange_len 2 padM _ (fun _ => rfl))
    exact h.trans (Nat.mul_assoc _ _ _).symm
  have hlen : allA.length = nL12 + cf.nX * padM * 2 := by
    rw [hall]; simp only [List.length_append, hl1, hl2, hl3, nL12]
  refine ⟨hlen, ?_, ?_, ?_⟩
  · intro r hr
    simp only [hall]
    rw [List.getElem_append_left (by simp only [List.length_append]; omega),
      List.getElem_append_left (by omega)]
    have hg := rp_flatMap_finRange_get D (Nat.two_pow_pos n) cf.nX
      (fun ix => (List.finRange cf.G.d).map fun h =>
        (Sum.inl (cf.eX ix, h) : CanonRArc cf n hn Dg))
      (fun _ => by simp [D, hd]) r hr
    dsimp only [L1]
    rw [hg, List.getElem_map, List.getElem_finRange]; rfl
  · intro t ht
    have hI0 : 0 < ints.length := Nat.pos_of_ne_zero fun h => by
      rw [h, Nat.mul_zero] at ht; exact Nat.not_lt_zero _ ht
    rw [List.getElem?_eq_getElem (by dsimp only [nL12] at hlen; omega)]
    congr 1
    have hm := rp_get_app_mid L1 L2 L3 t (by omega)
    simp only [hall, ← hl1, hm]
    have hg1 := rp_flatMap_finRange_get (2 * ints.length) (by omega) cf.nX
      (fun ix => (List.finRange 2).flatMap fun c =>
        ints.map fun e => (Sum.inr (Sum.inl (cf.eX ix, c, e)) : CanonRArc cf n hn Dg))
      (fun _ => rp_flatMap_finRange_len ints.length 2 _ (fun _ => by simp))
      t (by rwa [← Nat.mul_assoc])
    have hg2 := rp_flatMap_finRange_get ints.length hI0 2
      (fun c => ints.map fun e =>
        (Sum.inr (Sum.inl (cf.eX ⟨t / (2 * ints.length),
          Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm, ← Nat.mul_assoc])⟩, c, e)) :
          CanonRArc cf n hn Dg))
      (fun _ => by simp) (t % (2 * ints.length)) (Nat.mod_lt _ (by omega))
    dsimp only [L2]
    rw [hg1, hg2, List.getElem_map]
    have hd1 : t / (2 * ints.length) = t / ints.length / 2 := by
      rw [Nat.mul_comm 2, Nat.div_div_eq_div_mul]
    have hd2 : t % (2 * ints.length) / ints.length = t / ints.length % 2 := by
      rw [Nat.mul_comm 2, Nat.mod_mul_right_div_self]
    have hd3 : t % (2 * ints.length) % ints.length = t % ints.length :=
      Nat.mod_mod_of_dvd t (dvd_mul_left _ _)
    simp only [hd1, hd2, hd3]
  · intro t ht
    have hM0 : 0 < padM := restData_padM_pos (refRestData n hn Dg)
    rw [List.getElem?_eq_getElem (by omega)]
    congr 1
    have hl12 : (L1 ++ L2).length = nL12 := by simp [hl1, hl2, nL12]
    have hm := rp_get_app_mid (L1 ++ L2) L3 [] t (by omega)
    have hall' : allA = (L1 ++ L2) ++ L3 ++ [] := by simp [hall]
    simp only [hall', ← hl12, hm]
    have hg1 := rp_flatMap_finRange_get (padM * 2) (by omega) cf.nX
      (fun ix => (List.finRange padM).flatMap fun k =>
        ([false, true] : List Bool).map fun b =>
          (Sum.inr (Sum.inr (cf.eX ix, k, b)) : CanonRArc cf n hn Dg))
      (fun _ => rp_flatMap_finRange_len 2 padM _ (fun _ => rfl))
      t (by rwa [← Nat.mul_assoc])
    have hg2 := rp_flatMap_finRange_get 2 (by decide) padM
      (fun k => ([false, true] : List Bool).map fun b =>
        (Sum.inr (Sum.inr (cf.eX ⟨t / (padM * 2),
          Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm, ← Nat.mul_assoc])⟩, k, b)) :
          CanonRArc cf n hn Dg))
      (fun _ => rfl) (t % (padM * 2)) (Nat.mod_lt _ (by omega))
    dsimp only [L3]
    rw [hg1, hg2, List.getElem_map]
    have hd1 : t / (padM * 2) = t / 2 / padM := by
      rw [Nat.mul_comm padM, Nat.div_div_eq_div_mul]
    have hd2 : t % (padM * 2) / 2 = t / 2 % padM := by
      rw [Nat.mul_comm padM, Nat.mod_mul_right_div_self]
    have hd3 : t % (padM * 2) % 2 = t % 2 := Nat.mod_mod_of_dvd t (dvd_mul_left _ _)
    have hb : ([false, true] : List Bool)[t % 2]'(Nat.mod_lt _ (by decide)) =
        decide (t % 2 = 1) := by
      rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
      · simp [h0]
      · simp [h1]
    simp only [hd1, hd2, hd3, hb]

private lemma rp_displ'_val (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L')
    (a : cf.G.BaseArc) :
    (finVecEquiv L' ((restData n L' hn Dg cf.G ⟨hd, hL⟩).displ' a)).val =
      (finVecEquiv cf.G.L (cf.G.displ a)).val >>> n := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_shiftRight]
  dsimp only [finVecEquiv, Equiv.coe_fn_mk]
  by_cases hk : k < L'
  · have hnk : n + k < cf.G.L := by omega
    have h1 := vecToNat_testBit ((restData n L' hn Dg cf.G ⟨hd, hL⟩).displ' a) ⟨k, hk⟩
    have h2 := vecToNat_testBit (cf.G.displ a) ⟨n + k, hnk⟩
    exact h1.trans h2.symm
  · exact (vecToNat_testBit_ge _ (Nat.le_of_not_lt hk)).trans
      (vecToNat_testBit_ge _ (by omega)).symm

private lemma rp_finVecEquiv_zero (L' : ℕ) :
    (finVecEquiv L' (0 : Fin L' → ZMod 2)).val = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.zero_testBit]
  dsimp only [finVecEquiv, Equiv.coe_fn_mk]
  by_cases hk : k < L'
  · exact (vecToNat_testBit _ ⟨k, hk⟩).trans (by simp)
  · exact vecToNat_testBit_ge _ (by omega)

private lemma rp_allRefIntEdges_eq_filter (n : ℕ) (hn : 2 ≤ n) (Dg : Deg4Graph (2 ^ n)) :
    (allRefIntEdges n hn Dg).map Subtype.val =
      (deg4SupEdgesList Dg).filter (fun a => decide (a.1 ≠ a.2.1)) := by
  dsimp only [allRefIntEdges, deg4SupEdgesList]
  rw [List.map_flatMap, List.filter_flatMap]
  refine List.flatMap_congr fun u _ => ?_
  rw [List.map_flatMap, List.filter_flatMap]
  refine List.flatMap_congr fun v _ => ?_
  rw [List.map_filterMap, List.filter_map, List.filter_filter]
  have aux : ∀ l : List (Fin 4),
      l.filterMap (Option.map Subtype.val ∘ fun r =>
        if h : r.val < Dg.adjCount u v ∧ u ≠ v then
          some (⟨(u, v, r), h⟩ : (refRestData n hn Dg).IntEdge) else none) =
      (l.filter (fun r => decide (u ≠ v) && decide (r.val < Dg.adjCount u v))).map
        (fun r => (u, v, r)) := by
    intro l; induction l with
    | nil => rfl
    | cons r rs ih =>
      rw [List.filterMap_cons, List.filter_cons, ih]
      dsimp only [Function.comp_apply]
      by_cases h1 : r.val < Dg.adjCount u v
      · by_cases h2 : u ≠ v
        · have hb : (decide (u ≠ v) && decide (r.val < Dg.adjCount u v)) = true := by simp [h1, h2]
          rw [dif_pos ⟨h1, h2⟩, Option.map_some, hb, if_pos rfl, List.map_cons]; rfl
        · have hb : (decide (u ≠ v) && decide (r.val < Dg.adjCount u v)) = false := by simp [h2]
          rw [dif_neg (fun h => h2 h.2), Option.map_none, hb, if_neg Bool.false_ne_true]
      · have hb : (decide (u ≠ v) && decide (r.val < Dg.adjCount u v)) = false := by simp [h1]
        rw [dif_neg (fun h => h1 h.1), Option.map_none, hb, if_neg Bool.false_ne_true]
  exact aux _

private lemma rp_filter_take_getElem {α : Type*} (l : List α) (p : α → Bool)
    (i : ℕ) (hi : i < l.length) (hp : p l[i] = true) :
    let k := ((l.take i).filter p).length
    ∃ hk : k < (l.filter p).length, (l.filter p)[k]'hk = l[i] := by
  intro k
  have hsp : l.filter p = (l.take i).filter p ++ (l[i] :: (l.drop (i + 1)).filter p) := by
    conv_lhs => rw [← List.take_append_drop i l, List.drop_eq_getElem_cons hi]
    rw [List.filter_append, List.filter_cons_of_pos hp]
  refine ⟨by rw [hsp, List.length_append, List.length_cons]; dsimp only [k]; omega, ?_⟩
  simp only [hsp, k, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]

private lemma rp_canonRest_pos_val (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L')
    (p : (restData n L' hn Dg cf.G ⟨hd, hL⟩).NPos) :
    let cf' := canonRestCfg cf n L' hn Dg hd hL
    ((canonPosEquiv cf').symm (canonRestPosEquiv cf n L' hn Dg hd hL p)).val =
      ((restNPosEquiv (restData n L' hn Dg cf.G ⟨hd, hL⟩) cf.eX).symm p).val := by
  intro cf'
  let k := (canonPosEquiv cf').symm (canonRestPosEquiv cf n L' hn Dg hd hL p)
  have h := canonRest_oldV_val cf n L' hn Dg hd hL k
  have hlp : lanePosEquiv cf' k = canonRestPosEquiv cf n L' hn Dg hd hL p :=
    (canonPosEquiv cf').apply_symm_apply _
  dsimp only at h
  rw [hlp, Equiv.symm_apply_apply] at h
  exact h.symm

private lemma rp_canonRestCfg_eX_symm (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L')
    (x : cf.G.X) (v : Fin (2 ^ n)) :
    ((canonRestCfg cf n L' hn Dg hd hL).eX.symm (x, v)).val =
      (cf.eX.symm x).val * 2 ^ n + v.val := rfl

/-! #### Execution Sub-Lemmas for `hBuildRestToLaneParams` -/

private lemma rp_eval_restToLaneInit1 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (EB : ExplicitLaneSymBlockParams) {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    {curL L' deg4P dIdxP nInt intP nE ssP sdP eCP : ℕ}
    (hL : curL = EB.kD + L') (hkDw : EB.kD < 2 ^ w)
    (h300d4 : 300 ≤ deg4P) (hd4w : deg4P + 6 ≤ 2 ^ w)
    (h300di : 300 ≤ dIdxP) (hdiw : dIdxP + 11 ≤ 2 ^ w)
    (hCurL : wm dvCurL = curL) (hD4 : wm dvDeg4Ptr = deg4P) (hDI : wm dvDIdxPtr = dIdxP)
    (hd2 : wm (deg4P + 2) = nInt) (hd5 : wm (deg4P + 5) = intP)
    (hi2 : wm (dIdxP + 2) = nE) (hi5 : wm (dIdxP + 5) = ssP)
    (hi6 : wm (dIdxP + 6) = sdP) (hi10 : wm (dIdxP + 10) = eCP) :
    RpLin w R A u Dc (restToLaneInit1 EB) wm om 0 1010 (fun w' =>
      w' dvJBnd = EB.kD ∧ w' dvJ = L' ∧ w' dvTmpA = nInt ∧ w' dvTmpB = intP ∧
      w' dvTmpC = nE ∧ w' dvQ = ssP ∧ w' dvQBnd = sdP ∧ w' dvE = eCP ∧
      ∀ x, 32 ≤ x → x ∉ [dvJBnd, dvJ, dvTmpA, dvTmpB, dvTmpC, dvQ, dvQBnd, dvE] →
        w' x = wm x) := by
  dsimp only [restToLaneInit1, mSeqList]
  refine rp_bind hw hwm (rp_a_c hw dvJBnd EB.kD hwm hkDw) ?_; rintro w1 hw1 ⟨v1, f1⟩
  refine rp_bind hw hw1
    (rp_a_sub_v hw dvJ dvCurL dvJBnd rfl rfl hw1 (rp_fr f1 rfl hCurL) v1 (by omega)) ?_
  rintro w2 hw2 ⟨v2, f2⟩
  have h2d4 := rp_fr f2 rfl (rp_fr f1 rfl hD4)
  refine rp_bind hw hw2 (rp_a_load_add_c hw dvTmpA dvDeg4Ptr 2 rfl hw2 h2d4 (by omega)
    (by omega) (rp_fr_ge f2 rfl (by omega) (rp_fr_ge f1 rfl (by omega) hd2))) ?_
  rintro w3 hw3 ⟨v3, f3⟩
  refine rp_bind hw hw3 (rp_a_load_add_c hw dvTmpB dvDeg4Ptr 5 rfl hw3 (rp_fr f3 rfl h2d4)
    (by omega) (by omega) (rp_fr_ge f3 rfl (by omega)
      (rp_fr_ge f2 rfl (by omega) (rp_fr_ge f1 rfl (by omega) hd5)))) ?_
  rintro w4 hw4 ⟨v4, f4⟩
  have h4fr : ∀ x, 32 ≤ x → x ∉ [dvJBnd, dvJ, dvTmpA, dvTmpB] → w4 x = wm x := fun x hx hn => by
    rw [f4 x hx (rp_ne_mem hn rfl), f3 x hx (rp_ne_mem hn rfl),
      f2 x hx (rp_ne_mem hn rfl), f1 x hx (rp_ne_mem hn rfl)]
  have h4di := rp_fr_clob h4fr rfl rfl hDI
  have h4m : ∀ c, w4 (dIdxP + c) = wm (dIdxP + c) := fun c =>
    h4fr _ (by omega) (rp_not_mem_300 rfl (by omega))
  refine rp_bind hw hw4 (rp_a_load_add_c hw dvTmpC dvDIdxPtr 2 rfl hw4 h4di (by omega)
    (by omega) ((h4m 2).trans hi2)) ?_
  rintro w5 hw5 ⟨v5, f5⟩
  refine rp_bind hw hw5 (rp_a_load_add_c hw dvQ dvDIdxPtr 5 rfl hw5 (rp_fr f5 rfl h4di)
    (by omega) (by omega) (rp_fr_ge f5 rfl (by omega) ((h4m 5).trans hi5))) ?_
  rintro w6 hw6 ⟨v6, f6⟩
  refine rp_bind hw hw6 (rp_a_load_add_c hw dvQBnd dvDIdxPtr 6 rfl hw6
    (rp_fr f6 rfl (rp_fr f5 rfl h4di)) (by omega) (by omega)
    (rp_fr_ge f6 rfl (by omega) (rp_fr_ge f5 rfl (by omega) ((h4m 6).trans hi6)))) ?_
  rintro w7 hw7 ⟨v7, f7⟩
  refine rp_post (rp_a_load_add_c hw dvE dvDIdxPtr 10 rfl hw7
    (rp_fr f7 rfl (rp_fr f6 rfl (rp_fr f5 rfl h4di))) (by omega) (by omega)
    (rp_fr_ge f7 rfl (by omega) (rp_fr_ge f6 rfl (by omega)
      (rp_fr_ge f5 rfl (by omega) ((h4m 10).trans hi10))))) fun w8 _ ⟨v8, f8⟩ => ?_
  have h84 : ∀ x, 32 ≤ x → x ∉ [dvTmpC, dvQ, dvQBnd, dvE] → w8 x = w4 x := fun x hx hn => by
    rw [f8 x hx (rp_ne_mem hn rfl), f7 x hx (rp_ne_mem hn rfl),
      f6 x hx (rp_ne_mem hn rfl), f5 x hx (rp_ne_mem hn rfl)]
  exact ⟨rp_fr_clob h84 rfl rfl (rp_fr f4 rfl (rp_fr f3 rfl (rp_fr f2 rfl v1))),
    rp_fr_clob h84 rfl rfl (rp_fr f4 rfl (rp_fr f3 rfl (v2.trans (by omega)))),
    rp_fr_clob h84 rfl rfl (rp_fr f4 rfl v3), rp_fr_clob h84 rfl rfl v4,
    rp_fr f8 rfl (rp_fr f7 rfl (rp_fr f6 rfl v5)), rp_fr f8 rfl (rp_fr f7 rfl v6),
    rp_fr f8 rfl v7, v8, fun x hx hn =>
      (h84 x hx (rp_not_mem_sub hn rfl)).trans (h4fr x hx (rp_not_mem_sub hn rfl))⟩

private lemma rp_eval_restToLaneInit2a {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    {s2Fg s4Fg numA2 s2AT numA4 s4AT : ℕ}
    (h300_2 : 300 ≤ s2Fg) (h2w : s2Fg + 4 ≤ 2 ^ w)
    (h300_4 : 300 ≤ s4Fg) (h4w : s4Fg + 4 ≤ 2 ^ w)
    (hS2 : wm dvNextFg = s2Fg) (hS4 : wm dvCurFg = s4Fg)
    (h21 : wm (s2Fg + 1) = numA2) (h23 : wm (s2Fg + 3) = s2AT)
    (h41 : wm (s4Fg + 1) = numA4) (h43 : wm (s4Fg + 3) = s4AT) :
    RpLin w R A u Dc restToLaneInit2a wm om 0 560 (fun w' =>
      w' dvTmpE = numA2 ∧ w' dvEBnd = s2AT ∧ w' dvTmpF = numA4 ∧ w' dvV = s4AT ∧
      ∀ x, 32 ≤ x → x ∉ [dvTmpE, dvEBnd, dvTmpF, dvV] → w' x = wm x) := by
  dsimp only [restToLaneInit2a, mSeqList]
  refine rp_bind hw hwm (rp_a_load_add_c hw dvTmpE dvNextFg 1 rfl hwm hS2 (by omega)
    (by omega) h21) ?_; rintro w1 hw1 ⟨v1, f1⟩
  refine rp_bind hw hw1 (rp_a_load_add_c hw dvEBnd dvNextFg 3 rfl hw1 (rp_fr f1 rfl hS2)
    (by omega) (by omega) (rp_fr_ge f1 rfl (by omega) h23)) ?_; rintro w2 hw2 ⟨v2, f2⟩
  have h2s4 := rp_fr f2 rfl (rp_fr f1 rfl hS4)
  refine rp_bind hw hw2 (rp_a_load_add_c hw dvTmpF dvCurFg 1 rfl hw2 h2s4 (by omega) (by omega)
    (rp_fr_ge f2 rfl (by omega) (rp_fr_ge f1 rfl (by omega) h41))) ?_; rintro w3 hw3 ⟨v3, f3⟩
  refine rp_post (rp_a_load_add_c hw dvV dvCurFg 3 rfl hw3 (rp_fr f3 rfl h2s4) (by omega)
    (by omega) (rp_fr_ge f3 rfl (by omega) (rp_fr_ge f2 rfl (by omega)
      (rp_fr_ge f1 rfl (by omega) h43)))) fun w4 _ ⟨v4, f4⟩ => ?_
  refine ⟨rp_fr f4 rfl (rp_fr f3 rfl (rp_fr f2 rfl v1)), rp_fr f4 rfl (rp_fr f3 rfl v2),
    rp_fr f4 rfl v3, v4, fun x hx hn => ?_⟩
  rw [f4 x hx (rp_ne_mem hn rfl), f3 x hx (rp_ne_mem hn rfl),
    f2 x hx (rp_ne_mem hn rfl), f1 x hx (rp_ne_mem hn rfl)]

private lemma rp_eval_restToLaneInit2b {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w) {nX D P nInt : ℕ}
    (hD2 : 2 ≤ D) (hDh : D < 2 ^ (w - 1)) (hPh : P < 2 ^ (w - 1)) (hIh : nInt < 2 ^ (w - 1))
    (hRw : nX * D * 64 < 2 ^ w) (hVw : nX * D * P < 2 ^ w)
    (hL12 : nX * D + nX * 2 * nInt ≤ nX * D * 64)
    (hNX : wm dvCurNX = nX) (hD : wm dvWorkE = D) (hP : wm dvWorkH = P)
    (hI : wm dvTmpA = nInt) :
    RpLin w R A u Dc restToLaneInit2b wm om 330 870 (fun w' =>
      w' dvAux2 = nX * D ∧ w' dvAux3 = nX * D * 64 ∧ w' dvTmpD = nX * D * P ∧
      w' dvAux4 = nX * D + nX * 2 * nInt ∧
      ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvAux2, dvAux3, dvTmpD, dvAux4] → w' x = wm x) := by
  have hnX2 : nX * 2 ≤ nX * D := Nat.mul_le_mul_left nX hD2
  dsimp only [restToLaneInit2b, mSeqList]
  refine rp_bind hw hwm (rp_a_mul_v hw dvAux2 dvCurNX dvWorkE rfl rfl hwm hNX hD (by omega) hDh) ?_
  rintro w1 hw1 ⟨v1, f1⟩
  refine rp_bind hw hw1 (rp_a_mul_c hw dvAux3 dvAux2 64 rfl (by decide) hw1 v1 hRw) ?_
  rintro w2 hw2 ⟨v2, f2⟩
  refine rp_bind hw hw2 (rp_a_mul_v hw dvTmpD dvAux2 dvWorkH rfl rfl hw2 (rp_fr f2 rfl v1)
    (rp_fr f2 rfl (rp_fr f1 rfl hP)) hVw hPh) ?_; rintro w3 hw3 ⟨v3, f3⟩
  refine rp_bind hw hw3 (rp_a_mul_c hw dvTmp1 dvCurNX 2 rfl (by decide) hw3
    (rp_fr f3 rfl (rp_fr f2 rfl (rp_fr f1 rfl hNX))) (by omega)) ?_; rintro w4 hw4 ⟨v4, f4⟩
  refine rp_bind hw hw4 (rp_a_mul_v hw dvTmp1 dvTmp1 dvTmpA rfl rfl hw4 v4
    (rp_fr f4 rfl (rp_fr f3 rfl (rp_fr f2 rfl (rp_fr f1 rfl hI)))) (by omega) hIh) ?_
  rintro w5 hw5 ⟨v5, f5⟩
  have h5a2 := rp_fr f5 rfl (rp_fr f4 rfl (rp_fr f3 rfl (rp_fr f2 rfl v1)))
  refine rp_post (rp_a_add_v hw dvAux4 dvAux2 dvTmp1 rfl rfl hw5 h5a2 v5 (by omega))
    fun w6 _ ⟨v6, f6⟩ => ?_
  refine ⟨rp_fr f6 rfl h5a2, rp_fr f6 rfl (rp_fr f5 rfl (rp_fr f4 rfl (rp_fr f3 rfl v2))),
    rp_fr f6 rfl (rp_fr f5 rfl (rp_fr f4 rfl v3)), v6, fun x hx hn => ?_⟩
  rw [f6 x hx (rp_ne_mem hn rfl), f5 x hx (rp_ne_mem hn rfl), f4 x hx (rp_ne_mem hn rfl),
    f3 x hx (rp_ne_mem hn rfl), f2 x hx (rp_ne_mem hn rfl), f1 x hx (rp_ne_mem hn rfl)]

private lemma rp_eval_restToLaneInit3a {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w) {hp0 nR numV numA4 : ℕ}
    (hEnd : hp0 + 6 * nR + 65 * numV + 4 * numA4 < 2 ^ w)
    (hHp : wm dvHeap = hp0) (hR : wm dvAux3 = nR) (hV : wm dvTmpD = numV)
    (hA4 : wm dvTmpF = numA4) :
    RpLin w R A u Dc restToLaneInit3a wm om 198 800 (fun w' =>
      w' dvWorkC = hp0 ∧ w' dvP0 = hp0 + 6 * nR ∧
      w' dvWorkA = hp0 + 6 * nR + 64 * numV ∧
      w' dvWorkB = hp0 + 6 * nR + 65 * numV ∧
      w' dvP1 = hp0 + 6 * nR + 65 * numV + 4 * numA4 ∧
      ∀ x, 32 ≤ x → x ∉ [dvWorkC, dvP0, dvWorkA, dvWorkB, dvP1] → w' x = wm x) := by
  dsimp only [restToLaneInit3a, mSeqList]
  refine rp_bind hw hwm (rp_a_v hw dvWorkC dvHeap rfl hwm hHp) ?_; rintro w1 hw1 ⟨v1, f1⟩
  refine rp_bind hw hw1 (rp_a_add_mul_c hw dvP0 dvWorkC dvAux3 6 rfl rfl (by decide) hw1 v1
    (rp_fr f1 rfl hR) (by omega)) ?_; rintro w2 hw2 ⟨v2, f2⟩
  have h2V := rp_fr f2 rfl (rp_fr f1 rfl hV)
  refine rp_bind hw hw2 (rp_a_add_mul_c hw dvWorkA dvP0 dvTmpD 64 rfl rfl (by decide) hw2 v2
    h2V (by omega)) ?_; rintro w3 hw3 ⟨v3, f3⟩
  refine rp_bind hw hw3 (rp_a_add_v hw dvWorkB dvWorkA dvTmpD rfl rfl hw3 v3 (rp_fr f3 rfl h2V)
    (by omega)) ?_; rintro w4 hw4 ⟨v4, f4⟩
  refine rp_post (rp_a_add_mul_c hw dvP1 dvWorkB dvTmpF 4 rfl rfl (by decide) hw4 v4
    (rp_fr f4 rfl (rp_fr f3 rfl (rp_fr f2 rfl (rp_fr f1 rfl hA4)))) (by omega))
    fun w5 _ ⟨v5, f5⟩ => ?_
  refine ⟨rp_fr f5 rfl (rp_fr f4 rfl (rp_fr f3 rfl (rp_fr f2 rfl v1))),
    rp_fr f5 rfl (rp_fr f4 rfl (rp_fr f3 rfl v2)),
    rp_fr f5 rfl (rp_fr f4 rfl v3), (rp_fr f5 rfl v4).trans (by omega),
    v5.trans (by omega), fun x hx hn => ?_⟩
  rw [f5 x hx (rp_ne_mem hn rfl), f4 x hx (rp_ne_mem hn rfl), f3 x hx (rp_ne_mem hn rfl),
    f2 x hx (rp_ne_mem hn rfl), f1 x hx (rp_ne_mem hn rfl)]

private lemma rp_eval_restToLaneInit3b {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w) {ocP nX' nR nE numA2 : ℕ}
    (hEnd : ocP + 2 * nX' + 2 * nR + nE + numA2 < 2 ^ w)
    (hOC : wm dvP1 = ocP) (hNX' : wm dvAux2 = nX') (hR : wm dvAux3 = nR)
    (hE : wm dvTmpC = nE) (hA2 : wm dvTmpE = numA2) :
    RpLin w R A u Dc restToLaneInit3b wm om 66 690 (fun w' =>
      w' dvP2 = ocP + nX' ∧ w' dvP3 = ocP + 2 * nX' ∧
      w' dvAux0 = ocP + 2 * nX' + 2 * nR ∧
      w' dvAux1 = ocP + 2 * nX' + 2 * nR + nE ∧
      w' dvHeap = ocP + 2 * nX' + 2 * nR + nE + numA2 ∧
      ∀ x, 32 ≤ x → x ∉ [dvP2, dvP3, dvAux0, dvAux1, dvHeap] → w' x = wm x) := by
  dsimp only [restToLaneInit3b, mSeqList]
  refine rp_bind hw hwm (rp_a_add_v hw dvP2 dvP1 dvAux2 rfl rfl hwm hOC hNX' (by omega)) ?_
  rintro w1 hw1 ⟨v1, f1⟩
  refine rp_bind hw hw1 (rp_a_add_v hw dvP3 dvP2 dvAux2 rfl rfl hw1 v1 (rp_fr f1 rfl hNX')
    (by omega)) ?_; rintro w2 hw2 ⟨v2, f2⟩
  refine rp_bind hw hw2 (rp_a_add_mul_c hw dvAux0 dvP3 dvAux3 2 rfl rfl (by decide) hw2 v2
    (rp_fr f2 rfl (rp_fr f1 rfl hR)) (by omega)) ?_; rintro w3 hw3 ⟨v3, f3⟩
  refine rp_bind hw hw3 (rp_a_add_v hw dvAux1 dvAux0 dvTmpC rfl rfl hw3 v3
    (rp_fr f3 rfl (rp_fr f2 rfl (rp_fr f1 rfl hE))) (by omega)) ?_; rintro w4 hw4 ⟨v4, f4⟩
  refine rp_post (rp_a_add_v hw dvHeap dvAux1 dvTmpE rfl rfl hw4 v4
    (rp_fr f4 rfl (rp_fr f3 rfl (rp_fr f2 rfl (rp_fr f1 rfl hA2)))) (by omega))
    fun w5 _ ⟨v5, f5⟩ => ?_
  refine ⟨rp_fr f5 rfl (rp_fr f4 rfl (rp_fr f3 rfl (rp_fr f2 rfl v1))),
    (rp_fr f5 rfl (rp_fr f4 rfl (rp_fr f3 rfl v2))).trans (by omega),
    (rp_fr f5 rfl (rp_fr f4 rfl v3)).trans (by omega),
    (rp_fr f5 rfl v4).trans (by omega), v5.trans (by omega), fun x hx hn => ?_⟩
  rw [f5 x hx (rp_ne_mem hn rfl), f4 x hx (rp_ne_mem hn rfl), f3 x hx (rp_ne_mem hn rfl),
    f2 x hx (rp_ne_mem hn rfl), f1 x hx (rp_ne_mem hn rfl)]

private lemma rp_eval_restToLaneRArcB1 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    {r oldGP nX D kD dx dh disp : ℕ}
    (h300 : 300 ≤ oldGP) (hgw : oldGP + 6 * r + 2 < 2 ^ w)
    (hdx : dx < nX) (hdh : dh < D) (hDh : D < 2 ^ (w - 1))
    (hnXw : nX * D < 2 ^ w) (hkDw : kD < w)
    (hI : wm dvI = r) (hG : wm dvCurGraph = oldGP) (hD : wm dvWorkE = D)
    (hK : wm dvJBnd = kD)
    (hm0 : wm (oldGP + 6 * r) = dx) (hm1 : wm (oldGP + 6 * r + 1) = dh)
    (hm2 : wm (oldGP + 6 * r + 2) = disp) :
    RpLin w R A u Dc restToLaneRArcB1 wm om 132 1010 (fun w' =>
      w' dvTmp1 = r ∧ w' dvTmp2 = dx * D + dh ∧ w' dvAcc1 = disp >>> kD ∧
      ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvAcc1] →
        w' x = wm x) := by
  have hvlt : dx * D + dh < nX * D := rp_mul_add_lt hdx hdh
  dsimp only [restToLaneRArcB1, mSeqList]
  refine rp_bind hw hwm (rp_a_v hw dvTmp1 dvI rfl hwm hI) ?_; rintro w1 hw1 ⟨v1, f1⟩
  refine rp_bind hw hw1 (rp_a_add_mul_c hw dvTmp3 dvCurGraph dvI 6 rfl rfl (by decide) hw1
    (rp_fr f1 rfl hG) (rp_fr f1 rfl hI) (by omega)) ?_; rintro w2 hw2 ⟨v2, f2⟩
  refine rp_bind hw hw2 (rp_a_load_v hw dvTmp4 dvTmp3 rfl hw2 v2 (by omega)
    (rp_fr_ge f2 rfl (by omega) (rp_fr_ge f1 rfl (by omega) hm0))) ?_; rintro w3 hw3 ⟨v3, f3⟩
  refine rp_bind hw hw3 (rp_a_load_add_c hw dvTmp5 dvTmp3 1 rfl hw3 (rp_fr f3 rfl v2) (by omega)
    (by omega) (rp_fr_ge f3 rfl (by omega) (rp_fr_ge f2 rfl (by omega)
      (rp_fr_ge f1 rfl (by omega) hm1)))) ?_; rintro w4 hw4 ⟨v4, f4⟩
  refine rp_bind hw hw4 (rp_a_load_add_c hw dvTmp6 dvTmp3 2 rfl hw4
    (rp_fr f4 rfl (rp_fr f3 rfl v2)) (by omega) hgw
    (rp_fr_ge f4 rfl (by omega) (rp_fr_ge f3 rfl (by omega) (rp_fr_ge f2 rfl (by omega)
      (rp_fr_ge f1 rfl (by omega) hm2))))) ?_; rintro w5 hw5 ⟨v5, f5⟩
  have h5fr : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp3, dvTmp4, dvTmp5, dvTmp6] → w5 x = wm x :=
    fun x hx hn => by
      rw [f5 x hx (rp_ne_mem hn rfl), f4 x hx (rp_ne_mem hn rfl), f3 x hx (rp_ne_mem hn rfl),
        f2 x hx (rp_ne_mem hn rfl), f1 x hx (rp_ne_mem hn rfl)]
  refine rp_bind hw hw5 (rp_a_mul_v hw dvTmp2 dvTmp4 dvWorkE rfl rfl hw5
    (rp_fr f5 rfl (rp_fr f4 rfl v3)) (rp_fr_clob h5fr rfl rfl hD) (by omega) hDh) ?_
  rintro w6 hw6 ⟨v6, f6⟩
  refine rp_bind hw hw6 (rp_a_add_v hw dvTmp2 dvTmp2 dvTmp5 rfl rfl hw6 v6
    (rp_fr f6 rfl (rp_fr f5 rfl v4)) (by omega)) ?_; rintro w7 hw7 ⟨v7, f7⟩
  refine rp_post (rp_a_shr_v hw dvAcc1 dvTmp6 dvJBnd rfl rfl hw7
    (rp_fr f7 rfl (rp_fr f6 rfl v5))
    (rp_fr f7 rfl (rp_fr f6 rfl (rp_fr_clob h5fr rfl rfl hK))) hkDw) fun w8 _ ⟨v8, f8⟩ => ?_
  refine ⟨rp_fr f8 rfl (rp_fr f7 rfl (rp_fr f6 rfl (rp_fr f5 rfl (rp_fr f4 rfl
      (rp_fr f3 rfl (rp_fr f2 rfl v1)))))), rp_fr f8 rfl v7, v8, fun x hx hn => ?_⟩
  rw [f8 x hx (rp_ne_mem hn rfl), f7 x hx (rp_ne_mem hn rfl), f6 x hx (rp_ne_mem hn rfl)]
  exact h5fr x hx (rp_not_mem_sub hn rfl)

private lemma rp_eval_restToLaneRArcB2 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    {r nX D nInt intP eu ev : ℕ}
    (hge : nX * D ≤ r) (hlt : r - nX * D < nX * 2 * nInt) (hrh : r < 2 ^ (w - 1))
    (hI2 : 2 * nInt ≤ 2 ^ w) (hDh : D < 2 ^ (w - 1)) (hnXw : nX * D < 2 ^ w)
    (h300 : 300 ≤ intP) (hiw : intP + 3 * nInt ≤ 2 ^ w)
    (heu : eu < D) (hev : ev < D)
    (hI : wm dvI = r) (hNX' : wm dvAux2 = nX * D) (hnI : wm dvTmpA = nInt)
    (hiP : wm dvTmpB = intP) (hD : wm dvWorkE = D)
    (hm0 : wm (intP + 3 * ((r - nX * D) % nInt)) = eu)
    (hm1 : wm (intP + 3 * ((r - nX * D) % nInt) + 1) = ev) :
    RpLin w R A u Dc restToLaneRArcB2 wm om 420 1470 (fun w' =>
      let ix := (r - nX * D) / nInt / 2
      w' dvTmp1 = ix * D + eu ∧ w' dvTmp2 = ix * D + ev ∧ w' dvAcc1 = 0 ∧
      ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvAcc1] → w' x = wm x) := by
  let t := r - nX * D
  have hI0 : 0 < nInt := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.mul_zero] at hlt; exact Nat.not_lt_zero _ hlt
  have hie : t % nInt < nInt := Nat.mod_lt _ hI0
  have hq : t / nInt < nX * 2 := Nat.div_lt_of_lt_mul (hlt.trans_eq (Nat.mul_comm _ _))
  have hix : t / nInt / 2 < nX := Nat.div_lt_of_lt_mul (hq.trans_eq (Nat.mul_comm _ _))
  have hth : t < 2 ^ (w - 1) := by dsimp only [t]; omega
  have hqh : t / nInt < 2 ^ (w - 1) := lt_of_le_of_lt (Nat.div_le_self _ _) hth
  have hult : t / nInt / 2 * D + eu < nX * D := rp_mul_add_lt hix heu
  have hvlt : t / nInt / 2 * D + ev < nX * D := rp_mul_add_lt hix hev
  dsimp only [t] at hie hult hvlt
  dsimp only [restToLaneRArcB2, mSeqList]
  refine rp_bind hw hwm (rp_a_sub_v hw dvTmp3 dvI dvAux2 rfl rfl hwm hI hNX' hge) ?_
  rintro w1 hw1 ⟨v1, f1⟩
  have h1I := rp_fr f1 rfl hnI
  refine rp_bind hw hw1 (rp_a_mod_v hw dvTmp4 dvTmp3 dvTmpA rfl rfl hw1 v1 h1I hth hI0 hI2) ?_
  rintro w2 hw2 ⟨v2, f2⟩
  refine rp_bind hw hw2 (rp_a_div_v hw dvTmp3 dvTmp3 dvTmpA rfl rfl hw2 (rp_fr f2 rfl v1)
    (rp_fr f2 rfl h1I) hth hI0 hI2) ?_; rintro w3 hw3 ⟨v3, f3⟩
  refine rp_bind hw hw3 (rp_a_div_c hw dvTmp3 dvTmp3 2 rfl (by decide) (by decide) hw3 v3 hqh) ?_
  rintro w4 hw4 ⟨v4, f4⟩
  refine rp_bind hw hw4 (rp_a_mul_v hw dvTmp3 dvTmp3 dvWorkE rfl rfl hw4 v4
    (rp_fr f4 rfl (rp_fr f3 rfl (rp_fr f2 rfl (rp_fr f1 rfl hD)))) (by omega) hDh) ?_
  rintro w5 hw5 ⟨v5, f5⟩
  have h5fr : ∀ x, 32 ≤ x → x ∉ [dvTmp3, dvTmp4] → w5 x = wm x := fun x hx hn => by
    rw [f5 x hx (rp_ne_mem hn rfl), f4 x hx (rp_ne_mem hn rfl), f3 x hx (rp_ne_mem hn rfl),
      f2 x hx (rp_ne_mem hn rfl), f1 x hx (rp_ne_mem hn rfl)]
  refine rp_bind hw hw5 (rp_a_add_mul_c hw dvTmp4 dvTmpB dvTmp4 3 rfl rfl (by decide) hw5
    (rp_fr_clob h5fr rfl rfl hiP) (rp_fr f5 rfl (rp_fr f4 rfl (rp_fr f3 rfl v2))) (by omega)) ?_
  rintro w6 hw6 ⟨v6, f6⟩
  refine rp_bind hw hw6 (rp_a_load_v hw dvTmp1 dvTmp4 rfl hw6 v6 (by omega)
    (rp_fr_ge f6 rfl (by omega) ((h5fr _ (by omega) (rp_not_mem_300 rfl (by omega))).trans hm0))) ?_
  rintro w7 hw7 ⟨v7, f7⟩
  refine rp_bind hw hw7 (rp_a_add_v hw dvTmp1 dvTmp3 dvTmp1 rfl rfl hw7
    (rp_fr f7 rfl (rp_fr f6 rfl v5)) v7 (by omega)) ?_; rintro w8 hw8 ⟨v8, f8⟩
  refine rp_bind hw hw8 (rp_a_load_add_c hw dvTmp2 dvTmp4 1 rfl hw8
    (rp_fr f8 rfl (rp_fr f7 rfl v6)) (by omega) (by omega)
    (rp_fr_ge f8 rfl (by omega) (rp_fr_ge f7 rfl (by omega) (rp_fr_ge f6 rfl (by omega)
      ((h5fr _ (by omega) (rp_not_mem_300 rfl (by omega))).trans hm1))))) ?_
  rintro w9 hw9 ⟨v9, f9⟩
  refine rp_bind hw hw9 (rp_a_add_v hw dvTmp2 dvTmp3 dvTmp2 rfl rfl hw9
    (rp_fr f9 rfl (rp_fr f8 rfl (rp_fr f7 rfl (rp_fr f6 rfl v5)))) v9 (by omega)) ?_
  rintro w10 hw10 ⟨v10, f10⟩
  refine rp_post (rp_a_c hw dvAcc1 0 hw10 (Nat.two_pow_pos w)) fun w11 _ ⟨v11, f11⟩ => ?_
  refine ⟨rp_fr f11 rfl (rp_fr f10 rfl (rp_fr f9 rfl v8)), rp_fr f11 rfl v10, v11,
    fun x hx hn => ?_⟩
  rw [f11 x hx (rp_ne_mem hn rfl), f10 x hx (rp_ne_mem hn rfl), f9 x hx (rp_ne_mem hn rfl),
    f8 x hx (rp_ne_mem hn rfl), f7 x hx (rp_ne_mem hn rfl), f6 x hx (rp_ne_mem hn rfl)]
  exact h5fr x hx (rp_not_mem_sub hn rfl)

private lemma rp_eval_restToLaneRArcB3 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    {r nL12 nX D padM padListP e0 e1 : ℕ}
    (hge : nL12 ≤ r) (hlt : r - nL12 < nX * padM * 2) (hrh : r < 2 ^ (w - 1))
    (hM0 : 0 < padM) (hM2 : 2 * padM ≤ 2 ^ w) (hDh : D < 2 ^ (w - 1)) (hnXw : nX * D < 2 ^ w)
    (h300 : 300 ≤ padListP) (hplw : padListP + 2 * padM ≤ 2 ^ w)
    (he0l : e0 < D) (he1l : e1 < D)
    (hI : wm dvI = r) (hL12 : wm dvAux4 = nL12) (hM : wm dvWorkF = padM)
    (hPL : wm dvWorkG = padListP) (hD : wm dvWorkE = D)
    (he0 : wm (padListP + (((r - nL12) / 2) % padM + padM)) = e0)
    (he1 : wm (padListP + ((r - nL12) / 2) % padM) = e1) :
    RpLin w R A u Dc restToLaneRArcB3 wm om 450 1780 (fun w' =>
      let t := r - nL12
      let ix := t / 2 / padM
      w' dvTmp1 = ix * D + (if t % 2 = 0 then e0 else e1) ∧
      w' dvTmp2 = ix * D + (if t % 2 = 0 then e1 else e0) ∧
      w' dvAcc1 = 0 ∧
      ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8, dvAcc1] →
        w' x = wm x) := by
  let t := r - nL12
  have hth : t < 2 ^ (w - 1) := by dsimp only [t]; omega
  have hqh : t / 2 < 2 ^ (w - 1) := lt_of_le_of_lt (Nat.div_le_self _ _) hth
  have hk : (t / 2) % padM < padM := Nat.mod_lt _ hM0
  have hq : t / 2 < nX * padM := Nat.div_lt_of_lt_mul (hlt.trans_eq (Nat.mul_comm _ _))
  have hix : t / 2 / padM < nX := Nat.div_lt_of_lt_mul (hq.trans_eq (Nat.mul_comm _ _))
  have hs : (if t % 2 = 0 then e0 else e1) < D := by split_ifs <;> assumption
  have hd : (if t % 2 = 0 then e1 else e0) < D := by split_ifs <;> assumption
  have hult := rp_mul_add_lt hix hs
  have hvlt := rp_mul_add_lt hix hd
  dsimp only [t] at hult hvlt
  dsimp only [restToLaneRArcB3, mSeqList]
  refine rp_bind hw hwm (rp_a_sub_v hw dvTmp2 dvI dvAux4 rfl rfl hwm hI hL12 hge) ?_
  rintro w1 hw1 ⟨v1, f1⟩
  refine rp_bind hw hw1 (rp_a_mod_c hw dvTmp3 dvTmp2 2 rfl (by decide) (by decide) hw1 v1 hth) ?_
  rintro w2 hw2 ⟨v2, f2⟩
  refine rp_bind hw hw2 (rp_a_div_c hw dvTmp2 dvTmp2 2 rfl (by decide) (by decide) hw2
    (rp_fr f2 rfl v1) hth) ?_; rintro w3 hw3 ⟨v3, f3⟩
  have h3M := rp_fr f3 rfl (rp_fr f2 rfl (rp_fr f1 rfl hM))
  refine rp_bind hw hw3 (rp_a_mod_v hw dvTmp4 dvTmp2 dvWorkF rfl rfl hw3 v3 h3M hqh hM0 hM2) ?_
  rintro w4 hw4 ⟨v4, f4⟩
  refine rp_bind hw hw4 (rp_a_div_v hw dvTmp2 dvTmp2 dvWorkF rfl rfl hw4 (rp_fr f4 rfl v3)
    (rp_fr f4 rfl h3M) hqh hM0 hM2) ?_; rintro w5 hw5 ⟨v5, f5⟩
  have h5fr : ∀ x, 32 ≤ x → x ∉ [dvTmp2, dvTmp3, dvTmp4] → w5 x = wm x := fun x hx hn => by
    rw [f5 x hx (rp_ne_mem hn rfl), f4 x hx (rp_ne_mem hn rfl), f3 x hx (rp_ne_mem hn rfl),
      f2 x hx (rp_ne_mem hn rfl), f1 x hx (rp_ne_mem hn rfl)]
  refine rp_bind hw hw5 (rp_eval_restPadArcEnds hw hw5 hk h300 hplw
    (rp_fr f5 rfl v4) (rp_fr f5 rfl (rp_fr f4 rfl (rp_fr f3 rfl v2)))
    (rp_fr_clob h5fr rfl rfl hM) (rp_fr_clob h5fr rfl rfl hPL)
    ((h5fr _ (by omega) (rp_not_mem_300 rfl (by omega))).trans he0)
    ((h5fr _ (by omega) (rp_not_mem_300 rfl (by omega))).trans he1)) ?_
  rintro w6 hw6 ⟨v6s, v6t, f6⟩
  refine rp_bind hw hw6 (rp_a_mul_v hw dvTmp2 dvTmp2 dvWorkE rfl rfl hw6
    (rp_fr_clob f6 rfl rfl v5) (rp_fr_clob f6 rfl rfl (rp_fr_clob h5fr rfl rfl hD))
    (by omega) hDh) ?_; rintro w7 hw7 ⟨v7, f7⟩
  refine rp_bind hw hw7 (rp_a_add_v hw dvTmp1 dvTmp2 dvTmp7 rfl rfl hw7 v7
    (rp_fr f7 rfl v6s) (by omega)) ?_; rintro w8 hw8 ⟨v8, f8⟩
  refine rp_bind hw hw8 (rp_a_add_v hw dvTmp2 dvTmp2 dvTmp8 rfl rfl hw8
    (rp_fr f8 rfl v7) (rp_fr f8 rfl (rp_fr f7 rfl v6t)) (by omega)) ?_; rintro w9 hw9 ⟨v9, f9⟩
  refine rp_post (rp_a_c hw dvAcc1 0 hw9 (Nat.two_pow_pos w)) fun w10 _ ⟨v10, f10⟩ => ?_
  refine ⟨rp_fr f10 rfl (rp_fr f9 rfl v8), rp_fr f10 rfl v9, v10, fun x hx hn => ?_⟩
  rw [f10 x hx (rp_ne_mem hn rfl), f9 x hx (rp_ne_mem hn rfl), f8 x hx (rp_ne_mem hn rfl),
    f7 x hx (rp_ne_mem hn rfl), f6 x hx (rp_not_mem_sub hn rfl)]
  exact h5fr x hx (rp_not_mem_sub hn rfl)

private lemma rp_eval_restToLaneEmitCnt {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    {r uu vv os is_ nX' nR ocP icP rsP : ℕ}
    (hu : uu < nX') (hv : vv < nX') (hr : r < nR) (hos : os < 64) (his : is_ < 64)
    (h300 : 300 ≤ ocP) (hOI : ocP + nX' ≤ icP) (hIR : icP + nX' ≤ rsP)
    (hRw : rsP + 2 * nR ≤ 2 ^ w)
    (hI : wm dvI = r) (hU : wm dvTmp1 = uu) (hV : wm dvTmp2 = vv)
    (hOC : wm dvP1 = ocP) (hIC : wm dvP2 = icP) (hRS : wm dvP3 = rsP)
    (hmO : wm (ocP + uu) = os) (hmI : wm (icP + vv) = is_) :
    RpLin w R A u Dc restToLaneEmitCnt wm om 66 1270 (fun w' =>
      w' dvTmp3 = os ∧ w' dvTmp4 = is_ ∧
      w' (ocP + uu) = os + 1 ∧ w' (icP + vv) = is_ + 1 ∧
      w' (rsP + 2 * r) = os ∧ w' (rsP + 2 * r + 1) = is_ ∧
      ∀ x, 32 ≤ x → x ∉ [dvTmp3, dvTmp4, dvTmp5] →
        x ≠ ocP + uu → x ≠ icP + vv → x ≠ rsP + 2 * r → x ≠ rsP + 2 * r + 1 →
        w' x = wm x) := by
  have h512 := rp_512 hw
  have haO : 300 ≤ ocP + uu := by omega
  have haI : 300 ≤ icP + vv := by omega
  have haR : 300 ≤ rsP + 2 * r := by omega
  dsimp only [restToLaneEmitCnt, mSeqList]
  refine rp_bind hw hwm (rp_a_load_add_v hw dvTmp3 dvP1 dvTmp1 rfl rfl hwm hOC hU
    (by omega) (by omega) hmO) ?_; rintro w1 hw1 ⟨v1, f1⟩
  refine rp_bind hw hw1 (rp_a_add_c hw dvTmp5 dvTmp3 1 rfl hw1 v1 (by omega)) ?_
  rintro w2 hw2 ⟨v2, f2⟩
  refine rp_bind hw hw2 (rp_s_add_v_v hw dvP1 dvTmp1 dvTmp5 rfl rfl rfl hw2
    (rp_fr f2 rfl (rp_fr f1 rfl hOC)) (rp_fr f2 rfl (rp_fr f1 rfl hU)) (by omega) v2) ?_
  rintro w3 hw3 ⟨v3, f3⟩
  have h3IC := rp_fr_hp f3 haO rfl (rp_fr f2 rfl (rp_fr f1 rfl hIC))
  have h3V := rp_fr_hp f3 haO rfl (rp_fr f2 rfl (rp_fr f1 rfl hV))
  have h3mI : w3 (icP + vv) = is_ := (f3 _ (by omega) (by omega)).trans
    (rp_fr_ge f2 rfl haI (rp_fr_ge f1 rfl haI hmI))
  refine rp_bind hw hw3 (rp_a_load_add_v hw dvTmp4 dvP2 dvTmp2 rfl rfl hw3 h3IC h3V
    (by omega) (by omega) h3mI) ?_; rintro w4 hw4 ⟨v4, f4⟩
  refine rp_bind hw hw4 (rp_a_add_c hw dvTmp5 dvTmp4 1 rfl hw4 v4 (by omega)) ?_
  rintro w5 hw5 ⟨v5, f5⟩
  refine rp_bind hw hw5 (rp_s_add_v_v hw dvP2 dvTmp2 dvTmp5 rfl rfl rfl hw5
    (rp_fr f5 rfl (rp_fr f4 rfl h3IC)) (rp_fr f5 rfl (rp_fr f4 rfl h3V)) (by omega) v5) ?_
  rintro w6 hw6 ⟨v6, f6⟩
  have h6fr : ∀ x, 32 ≤ x → x ∉ [dvTmp3, dvTmp4, dvTmp5] →
      x ≠ ocP + uu → x ≠ icP + vv → w6 x = wm x := fun x hx hn n1 n2 => by
    rw [f6 x hx n2, f5 x hx (rp_ne_mem hn rfl), f4 x hx (rp_ne_mem hn rfl),
      f3 x hx n1, f2 x hx (rp_ne_mem hn rfl), f1 x hx (rp_ne_mem hn rfl)]
  have h6s : ∀ s val, rpSlotB s = true → rpNotInB s [dvTmp3, dvTmp4, dvTmp5] = true →
      wm s = val → w6 s = val := fun s val hs hn hv0 => by
    have hs' := of_decide_eq_true hs
    exact (h6fr s hs'.1 (rp_not_in hn) (by omega) (by omega)).trans hv0
  refine rp_bind hw hw6 (rp_a_add_mul_c hw dvTmp5 dvP3 dvI 2 rfl rfl (by decide) hw6
    (h6s _ _ rfl rfl hRS) (h6s _ _ rfl rfl hI) (by omega)) ?_; rintro w7 hw7 ⟨v7, f7⟩
  have h7os := rp_fr f7 rfl (rp_fr_hp f6 haI rfl (rp_fr f5 rfl (rp_fr f4 rfl
    (rp_fr_hp f3 haO rfl (rp_fr f2 rfl v1)))))
  have h7is := rp_fr f7 rfl (rp_fr_hp f6 haI rfl (rp_fr f5 rfl v4))
  refine rp_bind hw hw7 (rp_s_v_v hw dvTmp5 dvTmp3 rfl rfl hw7 v7 h7os) ?_
  rintro w8 hw8 ⟨v8, f8⟩
  refine rp_post (rp_s_add_c_v hw dvTmp5 1 dvTmp4 rfl rfl hw8
    (rp_fr_hp f8 haR rfl v7) (by omega) (rp_fr_hp f8 haR rfl h7is)) fun w9 _ ⟨v9, f9⟩ => ?_
  refine ⟨rp_fr_hp f9 (by omega) rfl (rp_fr_hp f8 haR rfl h7os),
    rp_fr_hp f9 (by omega) rfl (rp_fr_hp f8 haR rfl h7is), ?_, ?_, ?_, v9,
    fun x hx hn n1 n2 n3 n4 => ?_⟩
  · rw [f9 _ (by omega) (by omega), f8 _ (by omega) (by omega)]
    exact rp_fr_ge f7 rfl haO ((f6 _ (by omega) (by omega)).trans
      (rp_fr_ge f5 rfl haO (rp_fr_ge f4 rfl haO v3)))
  · rw [f9 _ (by omega) (by omega), f8 _ (by omega) (by omega)]
    exact rp_fr_ge f7 rfl haI v6
  · rw [f9 _ (by omega) (by omega)]; exact v8
  · rw [f9 x hx n4, f8 x hx n3, f7 x hx (rp_ne_mem hn rfl)]; exact h6fr x hx hn n1 n2

private lemma rp_eval_restToLaneWriteHalf {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (sV sSlot s0 s1 s2 off : ℕ)
    (hsV : rpSlotB sV = true) (hsSl : rpSlotB sSlot = true)
    (hs0 : rpSlotB s0 = true) (hs1 : rpSlotB s1 = true) (hs2 : rpSlotB s2 = true)
    (hnSl : rpFrB sSlot dvTmp5 = true) (hn0 : rpFrB s0 dvTmp5 = true)
    (hn1 : rpFrB s1 dvTmp5 = true) (hn2 : rpFrB s2 dvTmp5 = true)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    {gP nX' vv sl v0 v1 v2 : ℕ}
    (hvv : vv < nX') (hsl : sl < 64) (hoff : off + 2 < 6)
    (h300 : 300 ≤ gP) (hgw : gP + 6 * (nX' * 64) ≤ 2 ^ w)
    (hG : wm dvWorkC = gP) (hV : wm sV = vv) (hSl : wm sSlot = sl)
    (h0 : wm s0 = v0) (h1 : wm s1 = v1) (h2 : wm s2 = v2) :
    RpLin w R A u Dc (restToLaneWriteHalf sV sSlot s0 s1 s2 off) wm om 132 900 (fun w' =>
      let b := gP + 6 * (vv * 64 + sl)
      w' (b + off) = v0 ∧ w' (b + (off + 1)) = v1 ∧ w' (b + (off + 2)) = v2 ∧
      ∀ x, 32 ≤ x → x ≠ dvTmp5 → (x < b + off ∨ b + off + 3 ≤ x) → w' x = wm x) := by
  have hidx : vv * 64 + sl < nX' * 64 := rp_mul_add_lt hvv hsl
  let b := gP + 6 * (vv * 64 + sl)
  have hb3 : 300 ≤ b := by dsimp only [b]; omega
  dsimp only [restToLaneWriteHalf, mSeqList]
  refine rp_bind hw hwm (rp_a_mul_c hw dvTmp5 sV 64 hsV (by decide) hwm hV (by omega)) ?_
  rintro w1 hw1 ⟨u1, f1⟩
  refine rp_bind hw hw1 (rp_a_add_v hw dvTmp5 dvTmp5 sSlot rfl hsSl hw1 u1
    (rp_fr f1 hnSl hSl) (by omega)) ?_; rintro w2 hw2 ⟨u2, f2⟩
  refine rp_bind hw hw2 (rp_a_add_mul_c hw dvTmp5 dvWorkC dvTmp5 6 rfl rfl (by decide) hw2
    (rp_fr f2 rfl (rp_fr f1 rfl hG)) u2 (by omega)) ?_; rintro w3 hw3 ⟨u3, f3⟩
  have h30 := rp_fr f3 hn0 (rp_fr f2 hn0 (rp_fr f1 hn0 h0))
  have h31 := rp_fr f3 hn1 (rp_fr f2 hn1 (rp_fr f1 hn1 h1))
  have h32 := rp_fr f3 hn2 (rp_fr f2 hn2 (rp_fr f1 hn2 h2))
  refine rp_bind hw hw3 (rp_s_add_c_v hw dvTmp5 off s0 rfl hs0 hw3 u3 (by omega) h30) ?_
  rintro w4 hw4 ⟨u4, f4⟩
  refine rp_bind hw hw4 (rp_s_add_c_v hw dvTmp5 (off + 1) s1 rfl hs1 hw4
    (rp_fr_hp f4 (by omega) rfl u3) (by omega) (rp_fr_hp f4 (by omega) hs1 h31)) ?_
  rintro w5 hw5 ⟨u5, f5⟩
  refine rp_post (rp_s_add_c_v hw dvTmp5 (off + 2) s2 rfl hs2 hw5
    (rp_fr_hp f5 (by omega) rfl (rp_fr_hp f4 (by omega) rfl u3)) (by omega)
    (rp_fr_hp f5 (by omega) hs2 (rp_fr_hp f4 (by omega) hs2 h32))) fun w6 _ ⟨u6, f6⟩ => ?_
  refine ⟨?_, ?_, u6, fun x hx hn hrg => ?_⟩
  · rw [f6 _ (by omega) (by omega), f5 _ (by omega) (by omega)]; exact u4
  · rw [f6 _ (by omega) (by omega)]; exact u5
  · rw [f6 x hx (by omega), f5 x hx (by omega), f4 x hx (by omega),
      f3 x hx hn, f2 x hx hn, f1 x hx hn]

private lemma rp_eval_restToLaneDecSupA {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w) {a2 numV nE P : ℕ}
    (hge : numV ≤ a2) (ha2h : a2 < 2 ^ (w - 1))
    (hE0 : 0 < nE) (hE2 : 2 * nE ≤ 2 ^ w) (hP0 : 0 < P) (hP2 : 2 * P ≤ 2 ^ w)
    (hA2 : wm dvTmp2 = a2) (hV : wm dvTmpD = numV) (hE : wm dvTmpC = nE) (hP : wm dvWorkH = P) :
    RpLin w R A u Dc restToLaneDecSupA wm om 480 920 (fun w' =>
      let t := a2 - numV
      w' dvTmp3 = t % nE ∧ w' dvTmp4 = (t / nE) % 2 ∧ w' dvTmp2 = t / nE / 2 / P ∧
      ∀ x, 32 ≤ x → x ∉ [dvTmp2, dvTmp3, dvTmp4] → w' x = wm x) := by
  have hth : a2 - numV < 2 ^ (w - 1) := by omega
  have hgh : (a2 - numV) / nE < 2 ^ (w - 1) := lt_of_le_of_lt (Nat.div_le_self _ _) hth
  have h2h : (a2 - numV) / nE / 2 < 2 ^ (w - 1) := lt_of_le_of_lt (Nat.div_le_self _ _) hgh
  dsimp only [restToLaneDecSupA, mSeqList]
  refine rp_bind hw hwm (rp_a_sub_v hw dvTmp2 dvTmp2 dvTmpD rfl rfl hwm hA2 hV hge) ?_
  rintro w1 hw1 ⟨v1, f1⟩
  have h1E := rp_fr f1 rfl hE
  refine rp_bind hw hw1 (rp_a_mod_v hw dvTmp3 dvTmp2 dvTmpC rfl rfl hw1 v1 h1E hth hE0 hE2) ?_
  rintro w2 hw2 ⟨v2, f2⟩
  refine rp_bind hw hw2 (rp_a_div_v hw dvTmp2 dvTmp2 dvTmpC rfl rfl hw2 (rp_fr f2 rfl v1)
    (rp_fr f2 rfl h1E) hth hE0 hE2) ?_; rintro w3 hw3 ⟨v3, f3⟩
  refine rp_bind hw hw3 (rp_a_mod_c hw dvTmp4 dvTmp2 2 rfl (by decide) (by decide) hw3 v3 hgh) ?_
  rintro w4 hw4 ⟨v4, f4⟩
  refine rp_bind hw hw4 (rp_a_div_c hw dvTmp2 dvTmp2 2 rfl (by decide) (by decide) hw4
    (rp_fr f4 rfl v3) hgh) ?_; rintro w5 hw5 ⟨v5, f5⟩
  refine rp_post (rp_a_div_v hw dvTmp2 dvTmp2 dvWorkH rfl rfl hw5 v5
    (rp_fr f5 rfl (rp_fr f4 rfl (rp_fr f3 rfl (rp_fr f2 rfl (rp_fr f1 rfl hP))))) h2h hP0 hP2)
    fun w6 _ ⟨v6, f6⟩ => ?_
  refine ⟨rp_fr f6 rfl (rp_fr f5 rfl (rp_fr f4 rfl (rp_fr f3 rfl v2))),
    rp_fr f6 rfl (rp_fr f5 rfl v4), v6, fun x hx hn => ?_⟩
  rw [f6 x hx (rp_ne_mem hn rfl), f5 x hx (rp_ne_mem hn rfl), f4 x hx (rp_ne_mem hn rfl),
    f3 x hx (rp_ne_mem hn rfl), f2 x hx (rp_ne_mem hn rfl), f1 x hx (rp_ne_mem hn rfl)]

private lemma rp_eval_restToLaneDecSupB {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    {ix ei c ce ie nX nX' nInt nE eCP ceP : ℕ}
    (hix : ix < nX) (hc : c < 2) (hei : ei < nE) (hce : ce < nE) (hie : ie < nInt)
    (hIh : nInt < 2 ^ (w - 1)) (hL12w : nX' + nX * 2 * nInt < 2 ^ w)
    (h300e : 300 ≤ eCP) (hew : eCP + nE ≤ 2 ^ w)
    (h300c : 300 ≤ ceP) (hcw : ceP + nE ≤ 2 ^ w)
    (hixv : wm dvTmp2 = ix) (heiv : wm dvTmp3 = ei) (hcv : wm dvTmp4 = c)
    (heCP : wm dvE = eCP) (hceP : wm dvAux0 = ceP) (hnI : wm dvTmpA = nInt)
    (hNX' : wm dvAux2 = nX') (hm1 : wm (eCP + ei) = ce) (hm2 : wm (ceP + ce) = ie) :
    RpLin w R A u Dc restToLaneDecSupB wm om 132 960 (fun w' =>
      w' dvTmp1 = nX' + ((ix * 2 + c) * nInt + ie) ∧
      ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3] → w' x = wm x) := by
  have hI0 : 0 < nInt := lt_of_le_of_lt (Nat.zero_le _) hie
  have hixc : ix * 2 + c < nX * 2 := rp_mul_add_lt hix hc
  have hlt : (ix * 2 + c) * nInt + ie < nX * 2 * nInt := rp_mul_add_lt hixc hie
  have h2le : nX * 2 ≤ nX * 2 * nInt := Nat.le_mul_of_pos_right _ hI0
  dsimp only [restToLaneDecSupB, mSeqList]
  refine rp_bind hw hwm (rp_a_load_add_v hw dvTmp3 dvE dvTmp3 rfl rfl hwm heCP heiv
    (by omega) (by omega) hm1) ?_; rintro w1 hw1 ⟨v1, f1⟩
  refine rp_bind hw hw1 (rp_a_load_add_v hw dvTmp3 dvAux0 dvTmp3 rfl rfl hw1
    (rp_fr f1 rfl hceP) v1 (by omega) (by omega) (rp_fr_ge f1 rfl (by omega) hm2)) ?_
  rintro w2 hw2 ⟨v2, f2⟩
  refine rp_bind hw hw2 (rp_a_mul_c hw dvTmp2 dvTmp2 2 rfl (by decide) hw2
    (rp_fr f2 rfl (rp_fr f1 rfl hixv)) (by omega)) ?_; rintro w3 hw3 ⟨v3, f3⟩
  refine rp_bind hw hw3 (rp_a_add_v hw dvTmp2 dvTmp2 dvTmp4 rfl rfl hw3 v3
    (rp_fr f3 rfl (rp_fr f2 rfl (rp_fr f1 rfl hcv))) (by omega)) ?_; rintro w4 hw4 ⟨v4, f4⟩
  refine rp_bind hw hw4 (rp_a_mul_v hw dvTmp2 dvTmp2 dvTmpA rfl rfl hw4 v4
    (rp_fr f4 rfl (rp_fr f3 rfl (rp_fr f2 rfl (rp_fr f1 rfl hnI)))) (by omega) hIh) ?_
  rintro w5 hw5 ⟨v5, f5⟩
  refine rp_bind hw hw5 (rp_a_add_v hw dvTmp2 dvTmp2 dvTmp3 rfl rfl hw5 v5
    (rp_fr f5 rfl (rp_fr f4 rfl (rp_fr f3 rfl v2))) (by omega)) ?_; rintro w6 hw6 ⟨v6, f6⟩
  refine rp_post (rp_a_add_v hw dvTmp1 dvAux2 dvTmp2 rfl rfl hw6
    (rp_fr f6 rfl (rp_fr f5 rfl (rp_fr f4 rfl (rp_fr f3 rfl
      (rp_fr f2 rfl (rp_fr f1 rfl hNX')))))) v6 (by omega)) fun w7 _ ⟨v7, f7⟩ => ?_
  refine ⟨v7, fun x hx hn => ?_⟩
  rw [f7 x hx (rp_ne_mem hn rfl), f6 x hx (rp_ne_mem hn rfl), f5 x hx (rp_ne_mem hn rfl),
    f4 x hx (rp_ne_mem hn rfl), f3 x hx (rp_ne_mem hn rfl), f2 x hx (rp_ne_mem hn rfl),
    f1 x hx (rp_ne_mem hn rfl)]

private lemma rp_eval_restToLaneLoadATL {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    {e r rsP s4AT os is_ sp dp wd : ℕ}
    (h300r : 300 ≤ rsP) (hrw : rsP + 2 * r + 1 < 2 ^ w)
    (h300s : 300 ≤ s4AT) (hsw : s4AT + 3 * e + 2 < 2 ^ w)
    (hI : wm dvI = e) (hR : wm dvTmp1 = r) (hRS : wm dvP3 = rsP) (hS4 : wm dvV = s4AT)
    (hr0 : wm (rsP + 2 * r) = os) (hr1 : wm (rsP + 2 * r + 1) = is_)
    (hs0 : wm (s4AT + 3 * e) = sp) (hs1 : wm (s4AT + 3 * e + 1) = dp)
    (hs2 : wm (s4AT + 3 * e + 2) = wd) :
    RpLin w R A u Dc restToLaneLoadATL wm om 132 1000 (fun w' =>
      w' dvTmp2 = os ∧ w' dvTmp3 = is_ ∧ w' dvTmp4 = sp ∧ w' dvTmp5 = dp ∧ w' dvTmp6 = wd ∧
      ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6] → w' x = wm x) := by
  dsimp only [restToLaneLoadATL, mSeqList]
  refine rp_bind hw hwm (rp_a_add_mul_c hw dvTmp1 dvP3 dvTmp1 2 rfl rfl (by decide) hwm hRS hR
    (by omega)) ?_; rintro w1 hw1 ⟨v1, f1⟩
  refine rp_bind hw hw1 (rp_a_load_v hw dvTmp2 dvTmp1 rfl hw1 v1 (by omega)
    (rp_fr_ge f1 rfl (by omega) hr0)) ?_; rintro w2 hw2 ⟨v2, f2⟩
  refine rp_bind hw hw2 (rp_a_load_add_c hw dvTmp3 dvTmp1 1 rfl hw2 (rp_fr f2 rfl v1)
    (by omega) hrw (rp_fr_ge f2 rfl (by omega) (rp_fr_ge f1 rfl (by omega) hr1))) ?_
  rintro w3 hw3 ⟨v3, f3⟩
  refine rp_bind hw hw3 (rp_a_add_mul_c hw dvTmp1 dvV dvI 3 rfl rfl (by decide) hw3
    (rp_fr f3 rfl (rp_fr f2 rfl (rp_fr f1 rfl hS4)))
    (rp_fr f3 rfl (rp_fr f2 rfl (rp_fr f1 rfl hI))) (by omega)) ?_; rintro w4 hw4 ⟨v4, f4⟩
  have h4m : ∀ x, 300 ≤ x → w4 x = wm x := fun x hx =>
    rp_fr_ge f4 rfl hx (rp_fr_ge f3 rfl hx (rp_fr_ge f2 rfl hx (rp_fr_ge f1 rfl hx rfl)))
  refine rp_bind hw hw4 (rp_a_load_v hw dvTmp4 dvTmp1 rfl hw4 v4 (by omega)
    ((h4m _ (by omega)).trans hs0)) ?_; rintro w5 hw5 ⟨v5, f5⟩
  refine rp_bind hw hw5 (rp_a_load_add_c hw dvTmp5 dvTmp1 1 rfl hw5 (rp_fr f5 rfl v4)
    (by omega) (by omega) (rp_fr_ge f5 rfl (by omega) ((h4m _ (by omega)).trans hs1))) ?_
  rintro w6 hw6 ⟨v6, f6⟩
  refine rp_post (rp_a_load_add_c hw dvTmp6 dvTmp1 2 rfl hw6
    (rp_fr f6 rfl (rp_fr f5 rfl v4)) (by omega) hsw
    (rp_fr_ge f6 rfl (by omega) (rp_fr_ge f5 rfl (by omega) ((h4m _ (by omega)).trans hs2))))
    fun w7 _ ⟨v7, f7⟩ => ?_
  refine ⟨rp_fr f7 rfl (rp_fr f6 rfl (rp_fr f5 rfl (rp_fr f4 rfl (rp_fr f3 rfl v2)))),
    rp_fr f7 rfl (rp_fr f6 rfl (rp_fr f5 rfl (rp_fr f4 rfl v3))),
    rp_fr f7 rfl (rp_fr f6 rfl v5), rp_fr f7 rfl v6, v7, fun x hx hn => ?_⟩
  rw [f7 x hx (rp_ne_mem hn rfl), f6 x hx (rp_ne_mem hn rfl), f5 x hx (rp_ne_mem hn rfl),
    f4 x hx (rp_ne_mem hn rfl), f3 x hx (rp_ne_mem hn rfl), f2 x hx (rp_ne_mem hn rfl),
    f1 x hx (rp_ne_mem hn rfl)]

private lemma rp_eval_restToLaneStoreATL {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    {e numV wdP atlP os is_ sp dp wd : ℕ}
    (hsp : sp < numV) (hos : os < 64)
    (h300w : 300 ≤ wdP) (hWA : wdP + 64 * numV ≤ atlP) (haw : atlP + 4 * e + 3 < 2 ^ w)
    (hI : wm dvI = e) (hATL : wm dvWorkB = atlP) (hWD : wm dvP0 = wdP)
    (h2 : wm dvTmp2 = os) (h3 : wm dvTmp3 = is_) (h4 : wm dvTmp4 = sp)
    (h5 : wm dvTmp5 = dp) (h6 : wm dvTmp6 = wd) :
    RpLin w R A u Dc restToLaneStoreATL wm om 132 1130 (fun w' =>
      w' (atlP + 4 * e) = sp ∧ w' (atlP + 4 * e + 1) = os ∧
      w' (atlP + 4 * e + 2) = dp ∧ w' (atlP + 4 * e + 3) = is_ ∧
      w' (wdP + (sp * 64 + os)) = wd ∧
      ∀ x, 32 ≤ x → x ≠ dvTmp1 → (x < atlP + 4 * e ∨ atlP + 4 * e + 4 ≤ x) →
        x ≠ wdP + (sp * 64 + os) → w' x = wm x) := by
  have hwi : sp * 64 + os < numV * 64 := rp_mul_add_lt hsp hos
  have ha0 : 300 ≤ atlP + 4 * e := by omega
  dsimp only [restToLaneStoreATL, mSeqList]
  refine rp_bind hw hwm (rp_a_add_mul_c hw dvTmp1 dvWorkB dvI 4 rfl rfl (by decide) hwm hATL hI
    (by omega)) ?_; rintro w1 hw1 ⟨v1, f1⟩
  refine rp_bind hw hw1 (rp_s_v_v hw dvTmp1 dvTmp4 rfl rfl hw1 v1 (rp_fr f1 rfl h4)) ?_
  rintro w2 hw2 ⟨v2, f2⟩
  refine rp_bind hw hw2 (rp_s_add_c_v hw dvTmp1 1 dvTmp2 rfl rfl hw2
    (rp_fr_hp f2 ha0 rfl v1) (by omega) (rp_fr_hp f2 ha0 rfl (rp_fr f1 rfl h2))) ?_
  rintro w3 hw3 ⟨v3, f3⟩
  refine rp_bind hw hw3 (rp_s_add_c_v hw dvTmp1 2 dvTmp5 rfl rfl hw3
    (rp_fr_hp f3 (by omega) rfl (rp_fr_hp f2 ha0 rfl v1)) (by omega)
    (rp_fr_hp f3 (by omega) rfl (rp_fr_hp f2 ha0 rfl (rp_fr f1 rfl h5)))) ?_
  rintro w4 hw4 ⟨v4, f4⟩
  refine rp_bind hw hw4 (rp_s_add_c_v hw dvTmp1 3 dvTmp3 rfl rfl hw4
    (rp_fr_hp f4 (by omega) rfl (rp_fr_hp f3 (by omega) rfl (rp_fr_hp f2 ha0 rfl v1))) haw
    (rp_fr_hp f4 (by omega) rfl (rp_fr_hp f3 (by omega) rfl
      (rp_fr_hp f2 ha0 rfl (rp_fr f1 rfl h3))))) ?_
  rintro w5 hw5 ⟨v5, f5⟩
  have h5fr : ∀ x, 32 ≤ x → x ≠ dvTmp1 → (x < atlP + 4 * e ∨ atlP + 4 * e + 4 ≤ x) →
      w5 x = wm x := fun x hx hn hrg => by
    rw [f5 x hx (by omega), f4 x hx (by omega), f3 x hx (by omega),
      f2 x hx (by omega), f1 x hx hn]
  have h5s : ∀ s val, rpSlotB s = true → rpFrB s dvTmp1 = true → wm s = val → w5 s = val :=
    fun s val hs hn hv0 => by
      have hs' := of_decide_eq_true hs
      exact (h5fr s hs'.1 (of_decide_eq_true hn).2 (Or.inl (by omega))).trans hv0
  refine rp_bind hw hw5 (rp_a_mul_c hw dvTmp1 dvTmp4 64 rfl (by decide) hw5
    (h5s _ _ rfl rfl h4) (by omega)) ?_; rintro w6 hw6 ⟨v6, f6⟩
  refine rp_bind hw hw6 (rp_a_add_v hw dvTmp1 dvTmp1 dvTmp2 rfl rfl hw6 v6
    (rp_fr f6 rfl (h5s _ _ rfl rfl h2)) (by omega)) ?_; rintro w7 hw7 ⟨v7, f7⟩
  refine rp_post (rp_s_add_v_v hw dvP0 dvTmp1 dvTmp6 rfl rfl rfl hw7
    (rp_fr f7 rfl (rp_fr f6 rfl (h5s _ _ rfl rfl hWD))) v7 (by omega)
    (rp_fr f7 rfl (rp_fr f6 rfl (h5s _ _ rfl rfl h6)))) fun w8 _ ⟨v8, f8⟩ => ?_
  have h85 : ∀ d, d < 4 → w8 (atlP + 4 * e + d) = w5 (atlP + 4 * e + d) := fun d _ =>
    (f8 _ (by omega) (by omega)).trans
      (rp_fr_ge f7 rfl (by omega) (rp_fr_ge f6 rfl (by omega) rfl))
  refine ⟨(h85 0 (by decide)).trans (by
      rw [Nat.add_zero, f5 _ (by omega) (by omega), f4 _ (by omega) (by omega),
        f3 _ (by omega) (by omega)]; exact v2),
    (h85 1 (by decide)).trans (by
      rw [f5 _ (by omega) (by omega), f4 _ (by omega) (by omega)]; exact v3),
    (h85 2 (by decide)).trans (by rw [f5 _ (by omega) (by omega)]; exact v4),
    (h85 3 (by decide)).trans v5, v8, fun x hx hn hrg hnw => ?_⟩
  rw [f8 x hx hnw, f7 x hx hn, f6 x hx hn]; exact h5fr x hx hn hrg

private lemma rp_eval_restToLaneEpilogue {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w) {nX' L' numV gP wdP : ℕ}
    (hNX' : wm dvAux2 = nX') (hL' : wm dvJ = L') (hV : wm dvTmpD = numV)
    (hG : wm dvWorkC = gP) (hW : wm dvP0 = wdP) :
    RpLin w R A u Dc restToLaneEpilogue wm om 0 300 (fun w' =>
      w' dvCurNX = nX' ∧ w' dvCurD = 64 ∧ w' dvCurL = L' ∧ w' dvCurNumPos = numV ∧
      w' dvCurGraph = gP ∧ w' dvCurWidths = wdP ∧
      ∀ x, 32 ≤ x → x ∉ [dvCurNX, dvCurD, dvCurL, dvCurNumPos, dvCurGraph, dvCurWidths] →
        w' x = wm x) := by
  have h512 := rp_512 hw
  dsimp only [restToLaneEpilogue, mSeqList]
  refine rp_bind hw hwm (rp_a_v hw dvCurNX dvAux2 rfl hwm hNX') ?_; rintro w1 hw1 ⟨v1, f1⟩
  refine rp_bind hw hw1 (rp_a_c hw dvCurD 64 hw1 (by omega)) ?_; rintro w2 hw2 ⟨v2, f2⟩
  refine rp_bind hw hw2 (rp_a_v hw dvCurL dvJ rfl hw2 (rp_fr f2 rfl (rp_fr f1 rfl hL'))) ?_
  rintro w3 hw3 ⟨v3, f3⟩
  refine rp_bind hw hw3 (rp_a_v hw dvCurNumPos dvTmpD rfl hw3
    (rp_fr f3 rfl (rp_fr f2 rfl (rp_fr f1 rfl hV)))) ?_; rintro w4 hw4 ⟨v4, f4⟩
  refine rp_bind hw hw4 (rp_a_v hw dvCurGraph dvWorkC rfl hw4
    (rp_fr f4 rfl (rp_fr f3 rfl (rp_fr f2 rfl (rp_fr f1 rfl hG))))) ?_; rintro w5 hw5 ⟨v5, f5⟩
  refine rp_post (rp_a_v hw dvCurWidths dvP0 rfl hw5
    (rp_fr f5 rfl (rp_fr f4 rfl (rp_fr f3 rfl (rp_fr f2 rfl (rp_fr f1 rfl hW))))))
    fun w6 _ ⟨v6, f6⟩ => ?_
  refine ⟨rp_fr f6 rfl (rp_fr f5 rfl (rp_fr f4 rfl (rp_fr f3 rfl (rp_fr f2 rfl v1)))),
    rp_fr f6 rfl (rp_fr f5 rfl (rp_fr f4 rfl (rp_fr f3 rfl v2))),
    rp_fr f6 rfl (rp_fr f5 rfl (rp_fr f4 rfl v3)),
    rp_fr f6 rfl (rp_fr f5 rfl v4), rp_fr f6 rfl v5, v6, fun x hx hn => ?_⟩
  rw [f6 x hx (rp_ne_mem hn rfl), f5 x hx (rp_ne_mem hn rfl), f4 x hx (rp_ne_mem hn rfl),
    f3 x hx (rp_ne_mem hn rfl), f2 x hx (rp_ne_mem hn rfl), f1 x hx (rp_ne_mem hn rfl)]

/-! #### Loop Sub-Lemmas and Main Theorem for `hBuildRestToLaneParams` -/

private lemma rp_deg4_card_cast {D D' : ℕ} (h : D = D') (Dg : Deg4Graph D)
    (hD : 0 < D) (hD' : 0 < D') :
    Fintype.card (deg4_matrix_net (castDeg4 h Dg) hD').E =
      Fintype.card (deg4_matrix_net Dg hD).E := by
  subst h; rfl

private lemma rp_deg4_eIdx_symm_val {D D' : ℕ} (h : D = D') (Dg : Deg4Graph D)
    (hD : 0 < D) (hD' : 0 < D') (ei : ℕ)
    (h1 : ei < Fintype.card (deg4_matrix_net (castDeg4 h Dg) hD').E)
    (h2 : ei < Fintype.card (deg4_matrix_net Dg hD).E) :
    let e1 := (eIdx (deg4_matrix_net (castDeg4 h Dg) hD')).symm ⟨ei, h1⟩
    let e2 := (eIdx (deg4_matrix_net Dg hD)).symm ⟨ei, h2⟩
    e1.1.1.val = e2.1.1.val ∧ e1.1.2.1.val = e2.1.2.1.val ∧ e1.1.2.2 = e2.1.2.2 := by
  subst h; exact ⟨rfl, rfl, rfl⟩

private lemma rp_eval_restToLaneZeroCnt {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w) {nX' ocP icP : ℕ}
    (h300 : 300 ≤ ocP) (hOI : ocP + nX' ≤ icP) (hIw : icP + nX' ≤ 2 ^ w)
    (hNX' : wm dvAux2 = nX') (hOC : wm dvP1 = ocP) (hIC : wm dvP2 = icP) :
    RpRuns w R A u Dc (hForRange dvI dvIBnd (eC 0) (eV dvAux2) restToLaneZeroCntBody) wm om
      (150 + nX' * (0 * w + 300 + 180)) (fun w' =>
        (∀ j < nX', w' (ocP + j) = 0 ∧ w' (icP + j) = 0) ∧
        ∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd] → (x < ocP ∨ icP + nX' ≤ x) → w' x = wm x) := by
  have hic3 : 300 ≤ icP := by omega
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun m wk =>
    (∀ j < m, wk (ocP + j) = 0 ∧ wk (icP + j) = 0) ∧
    ∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd] → (x < ocP ∨ icP + nX' ≤ x) → wk x = wm x
  refine rp_for0_v hw dvI dvIBnd dvAux2 (stepCost := 0 * w + 300)
    rfl rfl rfl (by decide) (by decide) restToLaneZeroCntBody_nso hwm hNX' Inv ?_ ?_ ?_
  · intro m wa wb heq ⟨hj, hf⟩
    exact ⟨fun j hjm => ⟨(rp_heq_hp rfl rfl heq (rp_ge_add h300 j)).trans (hj j hjm).1,
        (rp_heq_hp rfl rfl heq (rp_ge_add hic3 j)).trans (hj j hjm).2⟩,
      fun x hx hn hrg => (heq x hx (rp_ne_mem hn rfl) (rp_ne_mem hn rfl)).symm.trans
        (hf x hx hn hrg)⟩
  · exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
  · intro k w0 om0 hk ⟨hj, hf⟩ hki hkb hw0
    dsimp only [restToLaneZeroCntBody, mSeqList]
    refine rp_of_lin ?_
    have h0O := rp_fr_clob_rg hf h300 rfl rfl hOC
    have h0I := rp_fr_clob_rg hf h300 rfl rfl hIC
    have haO : 300 ≤ ocP + k := rp_ge_add h300 k
    have haI : 300 ≤ icP + k := rp_ge_add hic3 k
    refine rp_bind hw hw0 (rp_s_add_v_c hw dvP1 dvI 0 rfl rfl hw0 h0O hki (by omega)
      (Nat.two_pow_pos w)) ?_; rintro w1 hw1 ⟨v1, f1⟩
    refine rp_post (rp_s_add_v_c hw dvP2 dvI 0 rfl rfl hw1 (rp_fr_hp f1 haO rfl h0I)
      (rp_fr_hp f1 haO rfl hki) (by omega) (Nat.two_pow_pos w)) fun w2 _ ⟨v2, f2⟩ => ?_
    refine ⟨rp_fr_hp f2 haI rfl (rp_fr_hp f1 haO rfl hki),
      rp_fr_hp f2 haI rfl (rp_fr_hp f1 haO rfl hkb), fun j hjk => ?_, fun x hx hn hrg => ?_⟩
    · by_cases hje : j = k
      · subst hje; exact ⟨(f2 _ (rp_ge32 haO) (by omega)).trans v1, v2⟩
      · obtain ⟨a0, a1⟩ := hj j (by omega)
        exact ⟨(f2 _ (rp_ge32 (rp_ge_add h300 j)) (by omega)).trans
            ((f1 _ (rp_ge32 (rp_ge_add h300 j)) (by omega)).trans a0),
          (f2 _ (rp_ge32 (rp_ge_add hic3 j)) (by omega)).trans
            ((f1 _ (rp_ge32 (rp_ge_add hic3 j)) (by omega)).trans a1)⟩
    · exact (f2 x hx (by omega)).trans ((f1 x hx (by omega)).trans (hf x hx hn hrg))

private lemma rp_eval_restToLaneOldVLoop {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w) {numV ovP : ℕ}
    (h300 : 300 ≤ ovP) (hOw : ovP + numV ≤ 2 ^ w)
    (hV : wm dvTmpD = numV) (hOV : wm dvWorkA = ovP) :
    RpRuns w R A u Dc
      (hForRange dvI dvIBnd (eC 0) (eV dvTmpD) (hStore (eAdd (eV dvWorkA) (eV dvI)) (eV dvI)))
      wm om (150 + numV * (0 * w + 150 + 180)) (fun w' =>
        (∀ j < numV, w' (ovP + j) = j) ∧
        ∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd] → (x < ovP ∨ ovP + numV ≤ x) → w' x = wm x) := by
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun m wk =>
    (∀ j < m, wk (ovP + j) = j) ∧
    ∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd] → (x < ovP ∨ ovP + numV ≤ x) → wk x = wm x
  refine rp_for0_v hw dvI dvIBnd dvTmpD (stepCost := 0 * w + 150)
    rfl rfl rfl (by decide) (by decide) (hStore_noStoreOut _ _) hwm hV Inv ?_ ?_ ?_
  · intro m wa wb heq ⟨hj, hf⟩
    exact ⟨fun j hjm => (rp_heq_hp rfl rfl heq (rp_ge_add h300 j)).trans (hj j hjm),
      fun x hx hn hrg => (heq x hx (rp_ne_mem hn rfl) (rp_ne_mem hn rfl)).symm.trans
        (hf x hx hn hrg)⟩
  · exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
  · intro k w0 om0 hk ⟨hj, hf⟩ hki hkb hw0
    refine rp_of_lin (rp_post (rp_s_add_v_v hw dvWorkA dvI dvI rfl rfl rfl hw0
      (rp_fr_clob_rg hf h300 rfl rfl hOV) hki (by omega) hki) fun w1 _ ⟨v1, f1⟩ => ?_)
    have ha := rp_ge_add h300 k
    refine ⟨rp_fr_hp f1 ha rfl hki, rp_fr_hp f1 ha rfl hkb, fun j hjk => ?_,
      fun x hx hn hrg => (f1 x hx (by omega)).trans (hf x hx hn hrg)⟩
    by_cases hje : j = k
    · subst hje; exact v1
    · exact (f1 _ (rp_ge32 (rp_ge_add h300 j)) (by omega)).trans (hj j (by omega))

private lemma rp_eval_restToLaneCeLoop {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {D : ℕ} (Dg : Deg4Graph D) {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    {ssP sdP ceP : ℕ}
    (h300s : 300 ≤ ssP) (hss_le : ssP + (deg4SupEdgesList Dg).length ≤ ceP)
    (h300d : 300 ≤ sdP) (hsd_le : sdP + (deg4SupEdgesList Dg).length ≤ ceP)
    (h300c : 300 ≤ ceP) (hcw : ceP + (deg4SupEdgesList Dg).length ≤ 2 ^ w)
    (hE : wm dvTmpC = (deg4SupEdgesList Dg).length)
    (hSS : wm dvQ = ssP) (hSD : wm dvQBnd = sdP) (hCE : wm dvAux0 = ceP)
    (hAcc : wm dvAcc1 = 0)
    (hmS : ∀ ce (h : ce < (deg4SupEdgesList Dg).length),
      wm (ssP + ce) = ((deg4SupEdgesList Dg)[ce]'h).1.val)
    (hmD : ∀ ce (h : ce < (deg4SupEdgesList Dg).length),
      wm (sdP + ce) = ((deg4SupEdgesList Dg)[ce]'h).2.1.val) :
    let l := deg4SupEdgesList Dg
    let p : Fin D × Fin D × Fin 4 → Bool := fun a => decide (a.1 ≠ a.2.1)
    RpRuns w R A u Dc (hForRange dvI dvIBnd (eC 0) (eV dvTmpC) restToLaneCeBody) wm om
      (150 + l.length * (0 * w + 690 + 180)) (fun w' =>
        (∀ ce (h : ce < l.length), (l[ce]'h).1 ≠ (l[ce]'h).2.1 →
          w' (ceP + ce) = ((l.take ce).filter p).length) ∧
        ∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd, dvTmp1, dvTmp2, dvAcc1] →
          (x < ceP ∨ ceP + l.length ≤ x) → w' x = wm x) := by
  intro l p
  let cl : List ℕ := [dvI, dvIBnd, dvTmp1, dvTmp2, dvAcc1]
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun m wk =>
    wk dvAcc1 = ((l.take m).filter p).length ∧
    (∀ ce (h : ce < l.length), ce < m → (l[ce]'h).1 ≠ (l[ce]'h).2.1 →
      wk (ceP + ce) = ((l.take ce).filter p).length) ∧
    ∀ x, 32 ≤ x → x ∉ cl → (x < ceP ∨ ceP + l.length ≤ x) → wk x = wm x
  refine rp_post_r (rp_for0_v hw dvI dvIBnd dvTmpC (stepCost := 0 * w + 690)
    rfl rfl rfl (by decide) (by decide) restToLaneCeBody_nso hwm hE Inv ?_ ?_ ?_)
    (fun w' _ ⟨_, ha, hf⟩ => ⟨fun ce h hne => ha ce h h hne, hf⟩)
  · intro m wa wb heq ⟨hc, ha, hf⟩
    exact ⟨(heq _ (by decide) (by decide) (by decide)).symm.trans hc,
      fun ce h hcm hne => (rp_heq_hp rfl rfl heq (rp_ge_add h300c ce)).trans (ha ce h hcm hne),
      fun x hx hn hrg => (heq x hx (rp_ne_mem hn rfl) (rp_ne_mem hn rfl)).symm.trans
        (hf x hx hn hrg)⟩
  · exact ⟨hAcc, fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
  · intro k w0 om0 hk ⟨hc, ha, hf⟩ hki hkb hw0
    have hcnt_le : ((l.take k).filter p).length ≤ k :=
      (List.length_filter_le _ _).trans (by rw [List.length_take]; omega)
    have htake : (l.take (k + 1)).filter p =
        (l.take k).filter p ++ (if p (l[k]'hk) then [l[k]'hk] else []) := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.filter_append]
      by_cases hp : p (l[k]'hk) = true
      · rw [List.filter_cons_of_pos hp, List.filter_nil, if_pos hp]
      · rw [List.filter_cons_of_neg hp, List.filter_nil, if_neg hp]
    have h0S : w0 (ssP + k) = (l[k]'hk).1.val :=
      (hf _ (rp_ge32 (rp_ge_add h300s k)) (rp_not_mem_300 rfl (rp_ge_add h300s k))
        (Or.inl (by omega))).trans (hmS k hk)
    have h0D : w0 (sdP + k) = (l[k]'hk).2.1.val :=
      (hf _ (rp_ge32 (rp_ge_add h300d k)) (rp_not_mem_300 rfl (rp_ge_add h300d k))
        (Or.inl (by omega))).trans (hmD k hk)
    dsimp only [restToLaneCeBody, mSeqList]
    refine rp_of_lin ?_
    refine rp_bind hw hw0 (rp_a_load_add_v hw dvTmp1 dvQ dvI rfl rfl hw0
      (rp_fr_clob_rg hf h300c rfl rfl hSS) hki (rp_ge32 h300s) (by omega) h0S) ?_
    rintro w1 hw1 ⟨v1, f1⟩
    refine rp_bind hw hw1 (rp_a_load_add_v hw dvTmp2 dvQBnd dvI rfl rfl hw1
      (rp_fr f1 rfl (rp_fr_clob_rg hf h300c rfl rfl hSD)) (rp_fr f1 rfl hki)
      (rp_ge32 h300d) (by omega) (rp_fr_ge f1 rfl (rp_ge_add h300d k) h0D)) ?_
    rintro w2 hw2 ⟨v2, f2⟩
    refine rp_if_xor hw dvTmp1 dvTmp2 rfl rfl hw2 (rp_fr f2 rfl v1) v2
      (fun heq wa hwa hfa => ?_) (fun hne wa hwa hfa => ?_)
    · refine rp_nop hwa ?_
      have hpf : p (l[k]'hk) = false := by
        dsimp only [p]; simp [Fin.ext heq]
      have hkeep : ∀ x, 32 ≤ x → x ≠ dvTmp1 → x ≠ dvTmp2 → wa x = w0 x := fun x hx n1 n2 =>
        (hfa x hx).trans ((f2 x hx n2).trans (f1 x hx n1))
      refine ⟨(hkeep _ (by decide) (by decide) (by decide)).trans hki,
        (hkeep _ (by decide) (by decide) (by decide)).trans hkb,
        by
          rw [htake, hpf]
          simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
          exact (hkeep _ (by decide) (by decide) (by decide)).trans hc,
        fun ce h hcm hne' => ?_,
        fun x hx hn hrg => (hkeep x hx (rp_ne_mem hn rfl) (rp_ne_mem hn rfl)).trans
          (hf x hx hn hrg)⟩
      have hck : ce ≠ k := fun h' => by subst h'; exact hne' (Fin.ext heq)
      have h3 := rp_ge_add h300c ce
      exact (hkeep _ (rp_ge32 h3) (rp_ne_300 rfl h3) (rp_ne_300 rfl h3)).trans
        (ha ce h (by omega) hne')
    · have hpt : p (l[k]'hk) = true := by
        dsimp only [p]; simp [show (l[k]'hk).1 ≠ (l[k]'hk).2.1 from fun h =>
          hne (congrArg Fin.val h)]
      have hkeep : ∀ x, 32 ≤ x → x ≠ dvTmp1 → x ≠ dvTmp2 → wa x = w0 x := fun x hx n1 n2 =>
        (hfa x hx).trans ((f2 x hx n2).trans (f1 x hx n1))
      have haCE := (hkeep _ (by decide) (by decide) (by decide)).trans
        (rp_fr_clob_rg hf h300c rfl rfl hCE)
      have haI := (hkeep _ (by decide) (by decide) (by decide)).trans hki
      have haAcc := (hkeep _ (by decide) (by decide) (by decide)).trans hc
      have hak := rp_ge_add h300c k
      refine rp_bind hw hwa (rp_s_add_v_v hw dvAux0 dvI dvAcc1 rfl rfl rfl hwa haCE haI
        (by omega) haAcc) ?_; rintro wb hwb ⟨vb, fb⟩
      refine rp_post (rp_a_add_c hw dvAcc1 dvAcc1 1 rfl hwb (rp_fr_hp fb hak rfl haAcc)
        (by omega)) fun wc _ ⟨vc, fc⟩ => ?_
      refine ⟨rp_fr fc rfl (rp_fr_hp fb hak rfl haI),
        rp_fr fc rfl (rp_fr_hp fb hak rfl
          ((hkeep _ (by decide) (by decide) (by decide)).trans hkb)),
        by
          rw [htake, hpt]
          simp only [↓reduceIte, List.length_append, List.length_cons, List.length_nil, zero_add]
          exact vc,
        fun ce h hcm hne' => ?_,
        fun x hx hn hrg => (fc x hx (rp_ne_mem hn rfl)).trans
          ((fb x hx (hrg.elim
            (fun h => Nat.ne_of_lt (lt_of_lt_of_le h (Nat.le_add_right _ _)))
            (fun h => Nat.ne_of_gt (lt_of_lt_of_le (Nat.add_lt_add_left hk ceP) h)))).trans
            ((hkeep x hx (rp_ne_mem hn rfl) (rp_ne_mem hn rfl)).trans (hf x hx hn hrg)))⟩
      by_cases hck : ce = k
      · subst hck; exact rp_fr_ge fc rfl hak vb
      · have h3 := rp_ge_add h300c ce
        exact rp_fr_ge fc rfl h3 ((fb _ (rp_ge32 h3) (by omega)).trans
          ((hkeep _ (rp_ge32 h3) (rp_ne_300 rfl h3) (rp_ne_300 rfl h3)).trans
            (ha ce h (by omega) hne')))

private lemma rp_eval_restToLaneA3Loop {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {numA2 : ℕ} (ps pd : Fin numA2 → ℕ) {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    {s2AT a3P : ℕ}
    (h300s : 300 ≤ s2AT) (hs_le : s2AT + 3 * numA2 ≤ a3P)
    (h300a : 300 ≤ a3P) (haw : a3P + numA2 ≤ 2 ^ w)
    (hA2 : wm dvTmpE = numA2) (hS2 : wm dvEBnd = s2AT) (hA3P : wm dvAux1 = a3P)
    (hCnt : wm dvVBnd = 0)
    (hm : ∀ a : Fin numA2, wm (s2AT + 3 * a.val) = ps a ∧ wm (s2AT + 3 * a.val + 1) = pd a) :
    let extL := mergeExtArcList ps pd numA2
    RpRuns w R A u Dc (hForRange dvI dvIBnd (eC 0) (eV dvTmpE) restToLaneA3Body) wm om
      (150 + numA2 * (66 * w + 820 + 180)) (fun w' =>
        w' dvVBnd = extL.length ∧
        (∀ j (hj : j < extL.length), w' (a3P + j) = (extL[j]'hj).val) ∧
        ∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvVBnd] →
          (x < a3P ∨ a3P + numA2 ≤ x) → w' x = wm x) := by
  let cl : List ℕ := [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvVBnd]
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun m wk =>
    let lm := mergeExtArcList ps pd m
    wk dvVBnd = lm.length ∧
    (∀ j (hj : j < lm.length), wk (a3P + j) = (lm[j]'hj).val) ∧
    ∀ x, 32 ≤ x → x ∉ cl → (x < a3P ∨ a3P + numA2 ≤ x) → wk x = wm x
  refine rp_for0_v hw dvI dvIBnd dvTmpE (stepCost := 66 * w + 820)
    rfl rfl rfl (by decide) (by decide) restToLaneA3Body_nso hwm hA2 Inv ?_ ?_ ?_
  · intro m wa wb heq ⟨hc, ha, hf⟩
    exact ⟨(heq _ (by decide) (by decide) (by decide)).symm.trans hc,
      fun j hj => (rp_heq_hp rfl rfl heq (rp_ge_add h300a j)).trans (ha j hj),
      fun x hx hn hrg => (heq x hx (rp_ne_mem hn rfl) (rp_ne_mem hn rfl)).symm.trans
        (hf x hx hn hrg)⟩
  · exact ⟨hCnt, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
  · intro k w0 om0 hk ⟨hc, ha, hf⟩ hki hkb hw0
    let lk := mergeExtArcList ps pd k
    have hlen : (mergeExtArcList ps pd k).length ≤ k := mergeExtArcList_length_le ps pd k
    have hs3 := rp_ge_add h300s (3 * k)
    have h0s : w0 (s2AT + 3 * k) = ps ⟨k, hk⟩ :=
      (hf _ (rp_ge32 hs3) (rp_not_mem_300 rfl hs3) (Or.inl (by omega))).trans (hm ⟨k, hk⟩).1
    have h0d : w0 (s2AT + 3 * k + 1) = pd ⟨k, hk⟩ :=
      (hf _ (rp_ge32 (rp_ge_add hs3 1)) (rp_not_mem_300 rfl (rp_ge_add hs3 1))
        (Or.inl (by omega))).trans (hm ⟨k, hk⟩).2
    dsimp only [restToLaneA3Body, mSeqList]
    refine rp_of_lin ?_
    refine rp_bind hw hw0 (rp_a_add_mul_c hw dvTmp1 dvEBnd dvI 3 rfl rfl (by decide) hw0
      (rp_fr_clob_rg hf h300a rfl rfl hS2) hki (by omega)) ?_; rintro w1 hw1 ⟨v1, f1⟩
    refine rp_bind hw hw1 (rp_a_load_v hw dvTmp2 dvTmp1 rfl hw1 v1 (rp_ge32 hs3)
      (rp_fr_ge f1 rfl hs3 h0s)) ?_; rintro w2 hw2 ⟨v2, f2⟩
    refine rp_bind hw hw2 (rp_a_load_add_c hw dvTmp3 dvTmp1 1 rfl hw2 (rp_fr f2 rfl v1)
      (rp_ge32 hs3) (by omega) (rp_fr_ge f2 rfl (rp_ge_add hs3 1)
        (rp_fr_ge f1 rfl (rp_ge_add hs3 1) h0d))) ?_; rintro w3 hw3 ⟨v3, f3⟩
    have h3fr : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3] → w3 x = w0 x := fun x hx hn => by
      rw [f3 x hx (rp_ne_mem hn rfl), f2 x hx (rp_ne_mem hn rfl), f1 x hx (rp_ne_mem hn rfl)]
    refine rp_if_xor hw dvTmp2 dvTmp3 rfl rfl hw3 (rp_fr f3 rfl v2) v3
      (fun heq wa hwa hfa => ?_) (fun hne wa hwa hfa => ?_)
    · refine rp_nop hwa ?_
      have hms : mergeExtArcList ps pd (k + 1) = lk := by
        dsimp only [mergeExtArcList, lk]; rw [dif_pos hk, if_neg (not_not.mpr heq)]
      refine ⟨(hfa _ (by decide)).trans (rp_fr_clob h3fr rfl rfl hki),
        (hfa _ (by decide)).trans (rp_fr_clob h3fr rfl rfl hkb), ?_, ?_,
        fun x hx hn hrg => (hfa x hx).trans
          ((h3fr x hx (rp_not_mem_sub hn rfl)).trans (hf x hx hn hrg))⟩
      · rw [hms]; exact (hfa _ (by decide)).trans (rp_fr_clob h3fr rfl rfl hc)
      · simp only [hms]
        intro j hj
        have h3 := rp_ge_add h300a j
        exact (hfa _ (rp_ge32 h3)).trans ((h3fr _ (rp_ge32 h3) (rp_not_mem_300 rfl h3)).trans
          (ha j hj))
    · have hms : mergeExtArcList ps pd (k + 1) = lk ++ [⟨k, hk⟩] := by
        dsimp only [mergeExtArcList, lk]; rw [dif_pos hk, if_pos hne]
      have haP := (hfa _ (by decide)).trans
        (rp_fr_clob h3fr rfl rfl (rp_fr_clob_rg hf h300a rfl rfl hA3P))
      have haC := (hfa _ (by decide)).trans (rp_fr_clob h3fr rfl rfl hc)
      have haI := (hfa _ (by decide)).trans (rp_fr_clob h3fr rfl rfl hki)
      have hac := rp_ge_add h300a lk.length
      refine rp_bind hw hwa (rp_s_add_v_v hw dvAux1 dvVBnd dvI rfl rfl rfl hwa haP haC
        (by omega) haI) ?_; rintro wb hwb ⟨vb, fb⟩
      refine rp_post (rp_a_add_c hw dvVBnd dvVBnd 1 rfl hwb (rp_fr_hp fb hac rfl haC)
        (by omega)) fun wc _ ⟨vc, fc⟩ => ?_
      refine ⟨rp_fr fc rfl (rp_fr_hp fb hac rfl haI),
        rp_fr fc rfl (rp_fr_hp fb hac rfl
          ((hfa _ (by decide)).trans (rp_fr_clob h3fr rfl rfl hkb))), ?_, ?_,
        fun x hx hn hrg => (fc x hx (rp_ne_mem hn rfl)).trans
          ((fb x hx (by omega)).trans ((hfa x hx).trans
            ((h3fr x hx (rp_not_mem_sub hn rfl)).trans (hf x hx hn hrg))))⟩
      · rw [hms, List.length_append, List.length_singleton]; exact vc
      · simp only [hms]
        intro j hj
        by_cases hjl : j < lk.length
        · rw [List.getElem_append_left hjl]
          have h3 := rp_ge_add h300a j
          exact rp_fr_ge fc rfl h3
            ((fb _ (rp_ge32 h3) (Nat.ne_of_lt (Nat.add_lt_add_left hjl a3P))).trans
            ((hfa _ (rp_ge32 h3)).trans
              ((h3fr _ (rp_ge32 h3) (rp_not_mem_300 rfl h3)).trans (ha j hjl))))
        · have hje : j = lk.length := by
            simp only [List.length_append, List.length_singleton] at hj; omega
          subst hje
          simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
          exact rp_fr_ge fc rfl hac vb

private def rpRArcDecClobs : List ℕ :=
  [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8, dvAcc1]

private lemma rp_eval_restToLaneRArcDec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n) (Dg : Deg4Graph (2 ^ n))
    (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L')
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    {r oldGP padListP intP : ℕ}
    (hr : r < (canonRArcList cf n hn Dg).length) (hrh : r < 2 ^ (w - 1))
    (hDh : 2 ^ n < 2 ^ (w - 1)) (hnw : n < w)
    (hI2 : 2 * (allRefIntEdges n hn Dg).length ≤ 2 ^ w)
    (hM2 : 2 * (refRestData n hn Dg).padM ≤ 2 ^ w)
    (hnXw : cf.nX * 2 ^ n < 2 ^ w)
    (h300g : 300 ≤ oldGP) (hgw : oldGP + 6 * (cf.nX * 2 ^ n) ≤ 2 ^ w)
    (h300p : 300 ≤ padListP) (hpw : padListP + 2 * (refRestData n hn Dg).padM ≤ 2 ^ w)
    (h300i : 300 ≤ intP) (hiw : intP + 3 * (allRefIntEdges n hn Dg).length ≤ 2 ^ w)
    (hI : wm dvI = r) (hG : wm dvCurGraph = oldGP) (hD : wm dvWorkE = 2 ^ n)
    (hK : wm dvJBnd = n) (hNX' : wm dvAux2 = cf.nX * 2 ^ n)
    (hL12 : wm dvAux4 = cf.nX * 2 ^ n + cf.nX * 2 * (allRefIntEdges n hn Dg).length)
    (hnI : wm dvTmpA = (allRefIntEdges n hn Dg).length) (hiP : wm dvTmpB = intP)
    (hM : wm dvWorkF = (refRestData n hn Dg).padM) (hPL : wm dvWorkG = padListP)
    (hmG : ∀ (ix : Fin cf.nX) (h : Fin cf.G.d),
      let ent := oldGP + 6 * (ix.val * cf.G.d + h.val)
      wm ent = (cf.eX.symm (cf.G.dst (cf.eX ix, h))).val ∧
      wm (ent + 1) = (cf.G.inSlot (cf.eX ix, h)).val ∧
      wm (ent + 2) = (finVecEquiv cf.G.L (cf.G.displ (cf.eX ix, h))).val)
    (hmPL : ∀ idx (h : idx < 2 * (refRestData n hn Dg).padM),
      wm (padListP + idx) =
        ((refRestData n hn Dg).padList[idx]'(by
          rw [(refRestData n hn Dg).padList_length]; exact h)).val)
    (hmI : ∀ ie (h : ie < (allRefIntEdges n hn Dg).length),
      wm (intP + 3 * ie) = ((allRefIntEdges n hn Dg)[ie]'h).1.1.val ∧
      wm (intP + 3 * ie + 1) = ((allRefIntEdges n hn Dg)[ie]'h).1.2.1.val) :
    let cf' := canonRestCfg cf n L' hn Dg hd hL
    let a := (canonRArcList cf n hn Dg)[r]'hr
    RpLin w R A u Dc restToLaneRArcDec wm om 450 2020 (fun w' =>
      w' dvTmp1 = (cf'.eX.symm (canonRSrc cf n hn Dg hd a)).val ∧
      w' dvTmp2 = (cf'.eX.symm (canonRDst cf n hn Dg hd a)).val ∧
      w' dvAcc1 = (finVecEquiv L' (canonRDispl cf n L' hn Dg hd hL a)).val ∧
      ∀ x, 32 ≤ x → x ∉ rpRArcDecClobs → w' x = wm x) := by
  intro cf' a
  obtain ⟨hlen, hseg1, hseg2, hseg3⟩ := rp_canonRArcList_segs cf n hn Dg hd
  let D := 2 ^ n
  let ints := allRefIntEdges n hn Dg
  let refR := refRestData n hn Dg
  dsimp only [restToLaneRArcDec]
  refine rp_if_ult hw dvI dvAux2 rfl rfl hwm hI hNX'
    (fun hge1 wa hwa hfa => ?_) (fun hlt1 wa hwa hfa => ?_)
  · refine rp_if_ult hw dvI dvAux4 rfl rfl hwa
      ((hfa _ (by decide)).trans hI) ((hfa _ (by decide)).trans hL12)
      (fun hge2 wb hwb hfb => ?_) (fun hlt2 wb hwb hfb => ?_)
    · have hfab : ∀ x, 32 ≤ x → wb x = wm x := fun x hx => (hfb x hx).trans (hfa x hx)
      let nL12 := cf.nX * D + cf.nX * 2 * ints.length
      let t := r - nL12
      have ht : t < cf.nX * refR.padM * 2 := by dsimp only [t, nL12, D, ints, refR]; omega
      have hM0 : 0 < refR.padM := restData_padM_pos refR
      have hk : (t / 2) % refR.padM < refR.padM := Nat.mod_lt _ hM0
      obtain ⟨hpe0, hpe1⟩ := rp_padEnd_val_eq refR ⟨(t / 2) % refR.padM, hk⟩
      have ha_eq : a = .inr (.inr (cf.eX ⟨t / 2 / refR.padM,
          Nat.div_lt_of_lt_mul ((Nat.div_lt_of_lt_mul
            (ht.trans_eq (Nat.mul_comm _ _))).trans_eq (Nat.mul_comm _ _))⟩,
          ⟨(t / 2) % refR.padM, hk⟩, decide (t % 2 = 1))) := by
        have hs := hseg3 t ht
        have hr_eq : cf.nX * 2 ^ n + cf.nX * 2 * (allRefIntEdges n hn Dg).length + t = r :=
          Nat.add_sub_of_le hge2
        rw [hr_eq] at hs
        exact Option.some.inj ((List.getElem?_eq_getElem hr).symm.trans hs)
      have hkM : (t / 2) % refR.padM + refR.padM < 2 * refR.padM :=
        (Nat.add_lt_add_right hk _).trans_eq (Nat.two_mul _).symm
      have hk2M : (t / 2) % refR.padM < 2 * refR.padM :=
        lt_of_le_of_lt (Nat.le_add_right _ _) hkM
      refine rp_post (rp_eval_restToLaneRArcB3 hw hwb hge2 ht hrh hM0 hM2 hDh hnXw h300p hpw
        (refR.padEnd ⟨_, hk⟩ false).isLt (refR.padEnd ⟨_, hk⟩ true).isLt
        ((hfab _ (by decide)).trans hI) ((hfab _ (by decide)).trans hL12)
        ((hfab _ (by decide)).trans hM) ((hfab _ (by decide)).trans hPL)
        ((hfab _ (by decide)).trans hD)
        ((hfab _ (rp_ge32 (rp_ge_add h300p _))).trans
          ((hmPL _ hkM).trans hpe0.symm))
        ((hfab _ (rp_ge32 (rp_ge_add h300p _))).trans
          ((hmPL _ hk2M).trans hpe1.symm))) fun wc _ ⟨vu, vv, vd, fc⟩ => ?_
      refine ⟨vu.trans ?_, vv.trans ?_, vd.trans ?_,
        fun x hx hn' => (fc x hx hn').trans (hfab x hx)⟩
      · rw [ha_eq]; dsimp only [canonRSrc, cf']
        refine Eq.trans ?_ (rp_canonRestCfg_eX_symm cf n L' hn Dg hd hL _ _).symm
        rw [cf.eX.symm_apply_apply]
        change t / 2 / refR.padM * 2 ^ n +
            (if t % 2 = 0 then (refR.padEnd ⟨t / 2 % refR.padM, hk⟩ false).val
              else (refR.padEnd ⟨t / 2 % refR.padM, hk⟩ true).val) =
          t / 2 / refR.padM * 2 ^ n +
            (refR.padEnd ⟨t / 2 % refR.padM, hk⟩ (decide (t % 2 = 1))).val
        rcases Nat.mod_two_eq_zero_or_one t with h0 | h0 <;> simp [h0]
      · rw [ha_eq]; dsimp only [canonRDst, cf']
        refine Eq.trans ?_ (rp_canonRestCfg_eX_symm cf n L' hn Dg hd hL _ _).symm
        rw [cf.eX.symm_apply_apply]
        change t / 2 / refR.padM * 2 ^ n +
            (if t % 2 = 0 then (refR.padEnd ⟨t / 2 % refR.padM, hk⟩ true).val
              else (refR.padEnd ⟨t / 2 % refR.padM, hk⟩ false).val) =
          t / 2 / refR.padM * 2 ^ n +
            (refR.padEnd ⟨t / 2 % refR.padM, hk⟩ (!decide (t % 2 = 1))).val
        rcases Nat.mod_two_eq_zero_or_one t with h0 | h0 <;> simp [h0]
      · rw [ha_eq]; exact (rp_finVecEquiv_zero L').symm
    · have hfab : ∀ x, 32 ≤ x → wb x = wm x := fun x hx => (hfb x hx).trans (hfa x hx)
      let t := r - cf.nX * D
      have ht : t < cf.nX * 2 * ints.length := by dsimp only [t, D, ints]; omega
      have hI0 : 0 < ints.length := Nat.pos_of_ne_zero fun h => by
        rw [h, Nat.mul_zero] at ht; exact Nat.not_lt_zero _ ht
      have hie : t % ints.length < ints.length := Nat.mod_lt _ hI0
      obtain ⟨hie0, hie1⟩ := hmI (t % ints.length) hie
      have ha_eq : a = .inr (.inl (cf.eX ⟨t / ints.length / 2,
          Nat.div_lt_of_lt_mul ((Nat.div_lt_of_lt_mul
            (ht.trans_eq (Nat.mul_comm _ _))).trans_eq (Nat.mul_comm _ _))⟩,
          ⟨(t / ints.length) % 2, Nat.mod_lt _ (by decide)⟩, ints[t % ints.length]'hie)) := by
        have hs := hseg2 t ht
        have hr_eq : cf.nX * 2 ^ n + t = r := Nat.add_sub_of_le hge1
        rw [hr_eq] at hs
        exact Option.some.inj ((List.getElem?_eq_getElem hr).symm.trans hs)
      refine rp_post (rp_eval_restToLaneRArcB2 hw hwb hge1 ht hrh hI2 hDh hnXw h300i hiw
        (ints[t % ints.length]'hie).1.1.isLt (ints[t % ints.length]'hie).1.2.1.isLt
        ((hfab _ (by decide)).trans hI) ((hfab _ (by decide)).trans hNX')
        ((hfab _ (by decide)).trans hnI) ((hfab _ (by decide)).trans hiP)
        ((hfab _ (by decide)).trans hD)
        ((hfab _ (rp_ge32 (rp_ge_add h300i _))).trans hie0)
        ((hfab _ (rp_ge32 (rp_ge_add (rp_ge_add h300i _) 1))).trans hie1))
        fun wc _ ⟨vu, vv, vd, fc⟩ => ?_
      refine ⟨vu.trans ?_, vv.trans ?_, vd.trans ?_,
        fun x hx hn' => (fc x hx (rp_not_mem_sub hn' rfl)).trans (hfab x hx)⟩
      · rw [ha_eq]; dsimp only [canonRSrc, cf']
        refine Eq.trans ?_ (rp_canonRestCfg_eX_symm cf n L' hn Dg hd hL _ _).symm
        rw [cf.eX.symm_apply_apply]
      · rw [ha_eq]; dsimp only [canonRDst, cf']
        refine Eq.trans ?_ (rp_canonRestCfg_eX_symm cf n L' hn Dg hd hL _ _).symm
        rw [cf.eX.symm_apply_apply]
      · rw [ha_eq]; exact (rp_finVecEquiv_zero L').symm
  · let ix : Fin cf.nX := ⟨r / D, Nat.div_lt_of_lt_mul (hlt1.trans_eq (Nat.mul_comm _ _))⟩
    let hh : Fin cf.G.d := ⟨r % D, hd.symm ▸ Nat.mod_lt _ (Nat.two_pow_pos n)⟩
    have hidx : ix.val * cf.G.d + hh.val = r := by
      dsimp only [ix, hh]; rw [hd]; exact Nat.div_add_mod' r D
    obtain ⟨g0, g1, g2⟩ := hmG ix hh
    rw [hidx] at g0 g1 g2
    have ha_eq : a = .inl (cf.eX ix, hh) := hseg1 r hlt1
    have hdh : (cf.G.inSlot (cf.eX ix, hh)).val < 2 ^ n := hd ▸ (cf.G.inSlot _).isLt
    refine rp_post (rp_eval_restToLaneRArcB1 hw hwa h300g (by omega)
      (cf.eX.symm _).isLt hdh hDh hnXw hnw
      ((hfa _ (by decide)).trans hI) ((hfa _ (by decide)).trans hG)
      ((hfa _ (by decide)).trans hD) ((hfa _ (by decide)).trans hK)
      ((hfa _ (rp_ge32 (rp_ge_add h300g _))).trans g0)
      ((hfa _ (rp_ge32 (rp_ge_add (rp_ge_add h300g _) 1))).trans g1)
      ((hfa _ (rp_ge32 (rp_ge_add (rp_ge_add h300g _) 2))).trans g2))
      fun wb _ ⟨vu, vv, vd, fb⟩ => ?_
    refine ⟨vu.trans ?_, vv.trans ?_, vd.trans ?_,
      fun x hx hn' => (fb x hx (rp_not_mem_sub hn' rfl)).trans (hfa x hx)⟩
    · rw [ha_eq]; dsimp only [canonRSrc, cf']
      rw [rp_canonRestCfg_eX_symm, cf.eX.symm_apply_apply]
      exact (Nat.div_add_mod' r D).symm
    · rw [ha_eq]; dsimp only [canonRDst, cf']
      rw [rp_canonRestCfg_eX_symm]; rfl
    · rw [ha_eq]; exact (rp_displ'_val cf n L' hn Dg hd hL (cf.eX ix, hh)).symm

private lemma rp_mul64_inj {u1 s1 u2 s2 : ℕ} (h1 : s1 < 64) (h2 : s2 < 64)
    (h : u1 * 64 + s1 = u2 * 64 + s2) : u1 = u2 ∧ s1 = s2 := by omega

private lemma rp_rarc_pre_bounds {oldGP padListP intP gP ocP icP rsP nX' padM nInt B : ℕ}
    (h300g : 300 ≤ gP) (hog : oldGP + 6 * nX' ≤ gP) (hp : padListP + 2 * padM ≤ gP)
    (hi : intP + 3 * nInt ≤ gP) (hGO : gP + 6 * (nX' * 64) ≤ ocP)
    (hOI : ocP + nX' ≤ icP) (hIR : icP + nX' ≤ rsP)
    (hRw : rsP + 2 * (nX' * 64) ≤ B) :
    300 ≤ ocP ∧ 300 ≤ icP ∧ 300 ≤ rsP ∧ gP ≤ ocP ∧ ocP ≤ icP ∧ ocP ≤ rsP ∧
      nX' < B ∧ oldGP + 6 * nX' ≤ B ∧ padListP + 2 * padM ≤ B ∧
      intP + 3 * nInt ≤ B ∧ gP + 6 * (nX' * 64) ≤ B := by omega

private lemma rp_rarc_og_lt {oldGP nX' gP i d : ℕ} (hi : i < nX') (hd : d < 6)
    (hle : oldGP + 6 * nX' ≤ gP) : oldGP + 6 * i + d < gP := by omega

private lemma rp_rarc_int_lt {intP nI gP i d : ℕ} (hi : i < nI) (hd : d < 3)
    (hle : intP + 3 * nI ≤ gP) : intP + 3 * i + d < gP := by omega

private lemma rp_rarc_hi_ge {gP nR ocP oIdx iIdx y : ℕ}
    (ho : oIdx < nR) (hi : iIdx < nR) (hGO : gP + 6 * nR ≤ ocP) (hy : ocP ≤ y) :
    gP + 6 * iIdx + 3 + 3 ≤ y ∧ gP + 6 * oIdx + 0 + 3 ≤ y := by omega

private lemma rp_rarc_cnt_ne {ocP icP rsP nX' uu vv r s : ℕ}
    (hOI : ocP + nX' ≤ icP) (hIR : icP + nX' ≤ rsP)
    (hu : uu < nX') (hv : vv < nX') (hs : s < nX') :
    (s ≠ uu → ocP + s ≠ ocP + uu ∧ ocP + s ≠ icP + vv ∧
      ocP + s ≠ rsP + 2 * r ∧ ocP + s ≠ rsP + 2 * r + 1) ∧
    (s ≠ vv → icP + s ≠ ocP + uu ∧ icP + s ≠ icP + vv ∧
      icP + s ≠ rsP + 2 * r ∧ icP + s ≠ rsP + 2 * r + 1) := by omega

private lemma rp_rarc_half_oi {gP p q d : ℕ} (hd : d < 3) :
    gP + 6 * p + d < gP + 6 * q + 3 ∨ gP + 6 * q + 3 + 3 ≤ gP + 6 * p + d := by omega

private lemma rp_rarc_half_oo {gP p q d : ℕ} (hne : p ≠ q) (hd : d < 3) :
    gP + 6 * p + d < gP + 6 * q + 0 ∨ gP + 6 * q + 0 + 3 ≤ gP + 6 * p + d := by omega

private lemma rp_rarc_half_io {gP p q d : ℕ} (hd1 : 3 ≤ d) (hd2 : d < 6) :
    gP + 6 * p + d < gP + 6 * q + 0 ∨ gP + 6 * q + 0 + 3 ≤ gP + 6 * p + d := by omega

private lemma rp_rarc_half_ii {gP p q d : ℕ} (hne : p ≠ q) (hd1 : 3 ≤ d) (hd2 : d < 6) :
    gP + 6 * p + d < gP + 6 * q + 3 ∨ gP + 6 * q + 3 + 3 ≤ gP + 6 * p + d := by omega

private lemma rp_rarc_g_ne_hi {gP nR ocP icP rsP nX' uu vv r y : ℕ}
    (hGO : gP + 6 * nR ≤ ocP) (hOI : ocP + nX' ≤ icP) (hIR : icP + nX' ≤ rsP)
    (hy : y < gP + 6 * nR) :
    y ≠ ocP + uu ∧ y ≠ icP + vv ∧ y ≠ rsP + 2 * r ∧ y ≠ rsP + 2 * r + 1 := by omega

private lemma rp_rarc_rs_ne {ocP icP rsP nX' uu vv j r d : ℕ}
    (hOI : ocP + nX' ≤ icP) (hIR : icP + nX' ≤ rsP)
    (hu : uu < nX') (hv : vv < nX') (hjr : j < r) (hd : d < 2) :
    ocP ≤ rsP + 2 * j + d ∧ rsP + 2 * j + d ≠ ocP + uu ∧
      rsP + 2 * j + d ≠ icP + vv ∧ rsP + 2 * j + d ≠ rsP + 2 * r ∧
      rsP + 2 * j + d ≠ rsP + 2 * r + 1 := by omega

private lemma rp_rarc_frame_out {gP nR ocP icP rsP nX' uu vv r oIdx iIdx x : ℕ}
    (hOI : ocP + nX' ≤ icP) (hIR : icP + nX' ≤ rsP)
    (hu : uu < nX') (hv : vv < nX') (hr : r < nR) (ho : oIdx < nR) (hi : iIdx < nR)
    (r1 : x < gP ∨ gP + 6 * nR ≤ x) (r2 : x < ocP ∨ rsP + 2 * nR ≤ x) :
    (x < gP + 6 * iIdx + 3 ∨ gP + 6 * iIdx + 3 + 3 ≤ x) ∧
      (x < gP + 6 * oIdx + 0 ∨ gP + 6 * oIdx + 0 + 3 ≤ x) ∧
      x ≠ ocP + uu ∧ x ≠ icP + vv ∧ x ≠ rsP + 2 * r ∧ x ≠ rsP + 2 * r + 1 := by omega

private lemma rp_rarc_g_in {gP nR p d : ℕ} (hp : p < nR) (hd : d < 6) :
    gP ≤ gP + 6 * p + d ∧ gP + 6 * p + d < gP + 6 * nR := by omega

private lemma rp_eval_restToLaneRArcLoop {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n) (Dg : Deg4Graph (2 ^ n))
    (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L')
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    {oldGP padListP intP gP ocP icP rsP : ℕ}
    (hDh : 2 ^ n < 2 ^ (w - 1)) (hnw : n < w)
    (hI2 : 2 * (allRefIntEdges n hn Dg).length ≤ 2 ^ w)
    (hM2 : 2 * (refRestData n hn Dg).padM ≤ 2 ^ w)
    (hRh : cf.nX * 2 ^ n * 64 < 2 ^ (w - 1))
    (h300og : 300 ≤ oldGP) (hog_le : oldGP + 6 * (cf.nX * 2 ^ n) ≤ gP)
    (h300p : 300 ≤ padListP) (hp_le : padListP + 2 * (refRestData n hn Dg).padM ≤ gP)
    (h300i : 300 ≤ intP) (hi_le : intP + 3 * (allRefIntEdges n hn Dg).length ≤ gP)
    (h300g : 300 ≤ gP) (hGO : gP + 6 * (cf.nX * 2 ^ n * 64) ≤ ocP)
    (hOI : ocP + cf.nX * 2 ^ n ≤ icP) (hIR : icP + cf.nX * 2 ^ n ≤ rsP)
    (hRw : rsP + 2 * (cf.nX * 2 ^ n * 64) ≤ 2 ^ w)
    (hG : wm dvCurGraph = oldGP) (hD : wm dvWorkE = 2 ^ n) (hK : wm dvJBnd = n)
    (hNX' : wm dvAux2 = cf.nX * 2 ^ n) (hNR : wm dvAux3 = cf.nX * 2 ^ n * 64)
    (hL12 : wm dvAux4 = cf.nX * 2 ^ n + cf.nX * 2 * (allRefIntEdges n hn Dg).length)
    (hnI : wm dvTmpA = (allRefIntEdges n hn Dg).length) (hiP : wm dvTmpB = intP)
    (hM : wm dvWorkF = (refRestData n hn Dg).padM) (hPL : wm dvWorkG = padListP)
    (hGP : wm dvWorkC = gP) (hOC : wm dvP1 = ocP) (hIC : wm dvP2 = icP) (hRS : wm dvP3 = rsP)
    (hZero : ∀ j < cf.nX * 2 ^ n, wm (ocP + j) = 0 ∧ wm (icP + j) = 0)
    (hmG : ∀ (ix : Fin cf.nX) (h : Fin cf.G.d),
      let ent := oldGP + 6 * (ix.val * cf.G.d + h.val)
      wm ent = (cf.eX.symm (cf.G.dst (cf.eX ix, h))).val ∧
      wm (ent + 1) = (cf.G.inSlot (cf.eX ix, h)).val ∧
      wm (ent + 2) = (finVecEquiv cf.G.L (cf.G.displ (cf.eX ix, h))).val)
    (hmPL : ∀ idx (h : idx < 2 * (refRestData n hn Dg).padM),
      wm (padListP + idx) =
        ((refRestData n hn Dg).padList[idx]'(by
          rw [(refRestData n hn Dg).padList_length]; exact h)).val)
    (hmI : ∀ ie (h : ie < (allRefIntEdges n hn Dg).length),
      wm (intP + 3 * ie) = ((allRefIntEdges n hn Dg)[ie]'h).1.1.val ∧
      wm (intP + 3 * ie + 1) = ((allRefIntEdges n hn Dg)[ie]'h).1.2.1.val) :
    letI := Classical.decEq (CanonRArc cf n hn Dg)
    let cf' := canonRestCfg cf n L' hn Dg hd hL
    let allA := canonRArcList cf n hn Dg
    let nR := cf.nX * 2 ^ n * 64
    let outNum := listNumOfFilter allA (canonRArcList_nodup cf n hn Dg)
      (canonRArcList_mem cf n hn Dg) (canonRSrc cf n hn Dg hd) (canonRSrc_card cf n hn Dg hd)
    let inNum := listNumOfFilter allA (canonRArcList_nodup cf n hn Dg)
      (canonRArcList_mem cf n hn Dg) (canonRDst cf n hn Dg hd) (canonRDst_card cf n hn Dg hd)
    RpRuns w R A u Dc (hForRange dvI dvIBnd (eC 0) (eV dvAux3) restToLaneRArcBody) wm om
      (150 + nR * (780 * w + 5090 + 180)) (fun w' =>
        (∀ r (hr : r < allA.length),
          w' (rsP + 2 * r) = (outNum _ ⟨allA[r]'hr, rfl⟩).val ∧
          w' (rsP + 2 * r + 1) = (inNum _ ⟨allA[r]'hr, rfl⟩).val) ∧
        (∀ (ix : Fin cf'.nX) (h : Fin cf'.G.d),
          let x := cf'.eX ix
          let entry := gP + 6 * (ix.val * cf'.G.d + h.val)
          let inA := cf'.G.inBase x h
          w' entry = (cf'.eX.symm (cf'.G.dst (x, h))).val ∧
          w' (entry + 1) = (cf'.G.inSlot (x, h)).val ∧
          w' (entry + 2) = (finVecEquiv cf'.G.L (cf'.G.displ (x, h))).val ∧
          w' (entry + 3) = (cf'.eX.symm inA.1).val ∧
          w' (entry + 4) = inA.2.val ∧
          w' (entry + 5) = (finVecEquiv cf'.G.L (cf'.G.displ inA)).val) ∧
        ∀ x, 32 ≤ x → x ∉ (dvI :: dvIBnd :: rpRArcDecClobs) →
          (x < gP ∨ gP + 6 * nR ≤ x) → (x < ocP ∨ rsP + 2 * nR ≤ x) → w' x = wm x) := by
  let := Classical.decEq (CanonRArc cf n hn Dg)
  intro cf' allA nR outNum inNum
  let nX' := cf.nX * 2 ^ n
  let src := canonRSrc cf n hn Dg hd
  let dst := canonRDst cf n hn Dg hd
  let dsp := canonRDispl cf n L' hn Dg hd hL
  let rCl : List ℕ := dvI :: dvIBnd :: rpRArcDecClobs
  have hallLen : allA.length = nR := rp_canonRArcList_len_64 cf n hn Dg hd
  obtain ⟨hoc3, hic3, hrs3, hg_le_o, ho_le_i, ho_le_r, hnXw, hogw, hpw, hiw, hgw⟩ :=
    rp_rarc_pre_bounds h300g hog_le hp_le hi_le hGO hOI hIR hRw
  let uOf : CanonRArc cf n hn Dg → ℕ := fun a => (cf'.eX.symm (src a)).val
  let vOf : CanonRArc cf n hn Dg → ℕ := fun a => (cf'.eX.symm (dst a)).val
  let osOf : CanonRArc cf n hn Dg → ℕ := fun a => (outNum (src a) ⟨a, rfl⟩).val
  let isOf : CanonRArc cf n hn Dg → ℕ := fun a => (inNum (dst a) ⟨a, rfl⟩).val
  let dOf : CanonRArc cf n hn Dg → ℕ := fun a => (finVecEquiv L' (dsp a)).val
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun m wk =>
    (∀ s : Fin nX',
      wk (ocP + s.val) = (filterSubList (allA.take m) src (cf'.eX s)).length ∧
      wk (icP + s.val) = (filterSubList (allA.take m) dst (cf'.eX s)).length) ∧
    (∀ j (hj : j < allA.length), j < m →
      let a := allA[j]'hj
      let oE := gP + 6 * (uOf a * 64 + osOf a)
      let iE := gP + 6 * (vOf a * 64 + isOf a)
      wk (rsP + 2 * j) = osOf a ∧ wk (rsP + 2 * j + 1) = isOf a ∧
      wk oE = vOf a ∧ wk (oE + 1) = isOf a ∧ wk (oE + 2) = dOf a ∧
      wk (iE + 3) = uOf a ∧ wk (iE + 4) = osOf a ∧ wk (iE + 5) = dOf a) ∧
    ∀ x, 32 ≤ x → x ∉ rCl →
      (x < gP ∨ gP + 6 * nR ≤ x) → (x < ocP ∨ rsP + 2 * nR ≤ x) → wk x = wm x
  refine rp_post_r (rp_for0_v hw dvI dvIBnd dvAux3 (stepCost := 780 * w + 5090)
    rfl rfl rfl (by decide) (by decide) restToLaneRArcBody_nso hwm hNR Inv ?_ ?_ ?_)
    (fun w' _ ⟨_, hJ, hf⟩ => ?_)
  · intro m wa wb heq ⟨hC, hJ, hf⟩
    have hp := fun {y} (hy : 300 ≤ y) => rp_heq_hp (i := dvI) (b := dvIBnd) rfl rfl heq hy
    refine ⟨fun s => ⟨(hp (rp_ge_add hoc3 _)).trans (hC s).1,
        (hp (rp_ge_add hic3 _)).trans (hC s).2⟩, fun j hj hjm => ?_,
      fun x hx hn' r1 r2 => (heq x hx (rp_ne_mem hn' rfl) (rp_ne_mem hn' rfl)).symm.trans
        (hf x hx hn' r1 r2)⟩
    obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7⟩ := hJ j hj hjm
    exact ⟨(hp (rp_ge_add hrs3 _)).trans q0,
      (hp (rp_ge_add (rp_ge_add hrs3 _) 1)).trans q1,
      (hp (rp_ge_add h300g _)).trans q2,
      (hp (rp_ge_add (rp_ge_add h300g _) 1)).trans q3,
      (hp (rp_ge_add (rp_ge_add h300g _) 2)).trans q4,
      (hp (rp_ge_add (rp_ge_add h300g _) 3)).trans q5,
      (hp (rp_ge_add (rp_ge_add h300g _) 4)).trans q6,
      (hp (rp_ge_add (rp_ge_add h300g _) 5)).trans q7⟩
  · exact ⟨fun s => hZero s.val s.isLt, fun _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ _ => rfl⟩
  · intro r w0 om0 hr ⟨hC, hJ, hf⟩ hri hrb hw0
    have hrA : r < allA.length := hallLen.symm ▸ hr
    let a := allA[r]'hrA
    have h0s : ∀ s val, rpSlotB s = true → rpNotInB s rCl = true → wm s = val → w0 s = val :=
      fun s val hs hn' hv => (hf s (of_decide_eq_true hs).1 (rp_not_in hn')
        (Or.inl (rp_lt_300 hs h300g)) (Or.inl (rp_lt_300 hs hoc3))).trans hv
    have h0pre : ∀ y, 300 ≤ y → y < gP → w0 y = wm y := fun y hy hlt =>
      hf y (rp_ge32 hy) (rp_not_mem_300 rfl hy) (Or.inl hlt)
        (Or.inl (lt_of_lt_of_le hlt hg_le_o))
    have h0mG : ∀ (ix : Fin cf.nX) (h : Fin cf.G.d),
        let ent := oldGP + 6 * (ix.val * cf.G.d + h.val)
        w0 ent = (cf.eX.symm (cf.G.dst (cf.eX ix, h))).val ∧
        w0 (ent + 1) = (cf.G.inSlot (cf.eX ix, h)).val ∧
        w0 (ent + 2) = (finVecEquiv cf.G.L (cf.G.displ (cf.eX ix, h))).val := fun ix h => by
      have hi : ix.val * cf.G.d + h.val < cf.nX * 2 ^ n :=
        (rp_mul_add_lt ix.isLt h.isLt).trans_eq (congrArg (cf.nX * ·) hd)
      obtain ⟨g0, g1, g2⟩ := hmG ix h
      exact ⟨(h0pre _ (rp_ge_add h300og _)
          (rp_rarc_og_lt hi (by decide : 0 < 6) hog_le)).trans g0,
        (h0pre _ (rp_ge_add (rp_ge_add h300og _) 1)
          (rp_rarc_og_lt hi (by decide : 1 < 6) hog_le)).trans g1,
        (h0pre _ (rp_ge_add (rp_ge_add h300og _) 2)
          (rp_rarc_og_lt hi (by decide : 2 < 6) hog_le)).trans g2⟩
    have h0mPL : ∀ idx (h : idx < 2 * (refRestData n hn Dg).padM),
        w0 (padListP + idx) =
          ((refRestData n hn Dg).padList[idx]'(by
            rw [(refRestData n hn Dg).padList_length]; exact h)).val := fun idx h =>
      (h0pre _ (rp_ge_add h300p idx)
        (lt_of_lt_of_le (Nat.add_lt_add_left h _) hp_le)).trans (hmPL idx h)
    have h0mI : ∀ ie (h : ie < (allRefIntEdges n hn Dg).length),
        w0 (intP + 3 * ie) = ((allRefIntEdges n hn Dg)[ie]'h).1.1.val ∧
        w0 (intP + 3 * ie + 1) = ((allRefIntEdges n hn Dg)[ie]'h).1.2.1.val := fun ie h =>
      ⟨(h0pre _ (rp_ge_add h300i _)
          (rp_rarc_int_lt h (by decide : 0 < 3) hi_le)).trans (hmI ie h).1,
        (h0pre _ (rp_ge_add (rp_ge_add h300i _) 1)
          (rp_rarc_int_lt h (by decide : 1 < 3) hi_le)).trans (hmI ie h).2⟩
    have hu_lt : uOf a < nX' := (cf'.eX.symm (src a)).isLt
    have hv_lt : vOf a < nX' := (cf'.eX.symm (dst a)).isLt
    have hos_lt : osOf a < 64 := (outNum (src a) ⟨a, rfl⟩).isLt
    have his_lt : isOf a < 64 := (inNum (dst a) ⟨a, rfl⟩).isLt
    have hos_eq : w0 (ocP + uOf a) = osOf a :=
      (hC (cf'.eX.symm (src a))).1.trans
        ((congrArg (fun v => (filterSubList (allA.take r) src v).length)
          (cf'.eX.apply_symm_apply (src a))).trans
          (rp_listNumOfFilter_getElem allA _ _ src _ r hrA).symm)
    have his_eq : w0 (icP + vOf a) = isOf a :=
      (hC (cf'.eX.symm (dst a))).2.trans
        ((congrArg (fun v => (filterSubList (allA.take r) dst v).length)
          (cf'.eX.apply_symm_apply (dst a))).trans
          (rp_listNumOfFilter_getElem allA _ _ dst _ r hrA).symm)
    dsimp only [restToLaneRArcBody, mSeqList]
    refine rp_of_lin ?_
    refine rp_bind hw hw0 (rp_eval_restToLaneRArcDec hw cf n L' hn Dg hd hL hw0 hrA
      (lt_trans hr hRh) hDh hnw hI2 hM2 hnXw h300og hogw h300p hpw h300i hiw
      hri (h0s _ _ rfl rfl hG) (h0s _ _ rfl rfl hD) (h0s _ _ rfl rfl hK)
      (h0s _ _ rfl rfl hNX') (h0s _ _ rfl rfl hL12) (h0s _ _ rfl rfl hnI)
      (h0s _ _ rfl rfl hiP) (h0s _ _ rfl rfl hM) (h0s _ _ rfl rfl hPL)
      h0mG h0mPL h0mI) ?_; rintro s1 hs1 ⟨u1, v1, d1, g1⟩
    refine rp_bind hw hs1 (rp_eval_restToLaneEmitCnt hw hs1 hu_lt hv_lt hr hos_lt his_lt
      hoc3 hOI hIR hRw (rp_fr_clob g1 rfl rfl hri) u1 v1
      (rp_fr_clob g1 rfl rfl (h0s _ _ rfl rfl hOC))
      (rp_fr_clob g1 rfl rfl (h0s _ _ rfl rfl hIC))
      (rp_fr_clob g1 rfl rfl (h0s _ _ rfl rfl hRS))
      ((g1 _ (rp_ge32 (rp_ge_add hoc3 _)) (rp_not_mem_300 rfl (rp_ge_add hoc3 _))).trans hos_eq)
      ((g1 _ (rp_ge32 (rp_ge_add hic3 _)) (rp_not_mem_300 rfl (rp_ge_add hic3 _))).trans his_eq))
      ?_; rintro s2 hs2 ⟨os2, is2, oc2, ic2, rs20, rs21, g2⟩
    have h2s : ∀ s val, rpSlotB s = true → rpNotInB s [dvTmp3, dvTmp4, dvTmp5] = true →
        s1 s = val → s2 s = val := fun s val hs hn' hv =>
      (g2 s (of_decide_eq_true hs).1 (rp_not_in hn')
        (rp_ne_300 hs (rp_ge_add hoc3 _)).symm (rp_ne_300 hs (rp_ge_add hic3 _)).symm
        (rp_ne_300 hs (rp_ge_add hrs3 _)).symm
        (rp_ne_300 hs (rp_ge_add (rp_ge_add hrs3 _) 1)).symm).trans hv
    have h2G := h2s _ _ rfl rfl (rp_fr_clob g1 rfl rfl (h0s _ _ rfl rfl hGP))
    have h2u := h2s _ _ rfl rfl u1
    have h2v := h2s _ _ rfl rfl v1
    have h2d := h2s _ _ rfl rfl d1
    refine rp_bind hw hs2 (rp_eval_restToLaneWriteHalf hw dvTmp1 dvTmp3 dvTmp2 dvTmp4 dvAcc1 0
      rfl rfl rfl rfl rfl rfl rfl rfl rfl hs2 hu_lt hos_lt (by decide) h300g hgw
      h2G h2u os2 h2v is2 h2d) ?_; rintro s3 hs3 ⟨o0, o1, o2, g3⟩
    let oE := gP + 6 * (uOf a * 64 + osOf a)
    let iE := gP + 6 * (vOf a * 64 + isOf a)
    have hoE3 : 300 ≤ oE := rp_ge_add h300g _
    have hiE3 : 300 ≤ iE := rp_ge_add h300g _
    have h3s : ∀ s val, rpSlotB s = true → rpFrB s dvTmp5 = true → s2 s = val → s3 s = val :=
      fun s val hs hn' hv => (g3 s (of_decide_eq_true hs).1 (of_decide_eq_true hn').2
        (Or.inl (rp_lt_300 hs hoE3))).trans hv
    refine rp_post (rp_eval_restToLaneWriteHalf hw dvTmp2 dvTmp4 dvTmp1 dvTmp3 dvAcc1 3
      rfl rfl rfl rfl rfl rfl rfl rfl rfl hs3 hv_lt his_lt (by decide) h300g hgw
      (h3s _ _ rfl rfl h2G) (h3s _ _ rfl rfl h2v) (h3s _ _ rfl rfl is2)
      (h3s _ _ rfl rfl h2u) (h3s _ _ rfl rfl os2) (h3s _ _ rfl rfl h2d))
      fun s4 _ ⟨i3, i4, i5, g4⟩ => ?_
    have ho_lt : uOf a * 64 + osOf a < nR := rp_mul_add_lt hu_lt hos_lt
    have hi_lt : vOf a * 64 + isOf a < nR := rp_mul_add_lt hv_lt his_lt
    have h42_hi : ∀ y, ocP ≤ y → s4 y = s2 y := fun y hy => by
      have h3 : 300 ≤ y := le_trans hoc3 hy
      obtain ⟨qi, qo⟩ := rp_rarc_hi_ge ho_lt hi_lt hGO hy
      exact (g4 y (rp_ge32 h3) (rp_ne_300 rfl h3) (Or.inr qi)).trans
        (g3 y (rp_ge32 h3) (rp_ne_300 rfl h3) (Or.inr qo))
    have h4s : ∀ s val, rpSlotB s = true → rpNotInB s rpRArcDecClobs = true →
        w0 s = val → s4 s = val := fun s val hs hn' hv =>
      (g4 s (of_decide_eq_true hs).1 (rp_ne_mem (rp_not_in hn') rfl)
        (Or.inl (rp_lt_300 hs (rp_ge_add hiE3 3)))).trans
        ((g3 s (of_decide_eq_true hs).1 (rp_ne_mem (rp_not_in hn') rfl)
          (Or.inl (rp_lt_300 hs hoE3))).trans
          (h2s s val hs (by
            have hnm := rp_not_mem_sub (l1 := [dvTmp3, dvTmp4, dvTmp5]) (rp_not_in hn') rfl
            exact List.all_eq_true.mpr fun z hz => decide_eq_true fun he => hnm (he ▸ hz))
            (rp_fr_clob g1 hs hn' hv)))
    refine ⟨h4s _ _ rfl rfl hri, h4s _ _ rfl rfl hrb, ?_, ?_, ?_⟩
    · intro s
      have hsO := rp_filterSubList_take_succ allA src (cf'.eX s) r hrA
      have hsI := rp_filterSubList_take_succ allA dst (cf'.eX s) r hrA
      obtain ⟨hcneO, hcneI⟩ := rp_rarc_cnt_ne (r := r) hOI hIR hu_lt hv_lt s.isLt
      constructor
      · rw [h42_hi _ (Nat.le_add_right _ _), hsO]
        by_cases hse : s.val = uOf a
        · have hsrc_eq : src a = cf'.eX s :=
            (cf'.eX.apply_symm_apply (src a)).symm.trans (congrArg cf'.eX (Fin.ext hse.symm))
          rw [if_pos hsrc_eq, hse, oc2, ← (hC s).1, hse, hos_eq]
        · have hsrc_ne : src a ≠ cf'.eX s := fun h => hse
            ((congrArg Fin.val (cf'.eX.symm_apply_apply s)).symm.trans
              (congrArg (fun v => (cf'.eX.symm v).val) h.symm))
          have h3 := rp_ge_add hoc3 s.val
          obtain ⟨n1, n2, n3, n4⟩ := hcneO hse
          rw [if_neg hsrc_ne, Nat.add_zero]
          exact (g2 _ (rp_ge32 h3) (rp_not_mem_300 rfl h3) n1 n2 n3 n4).trans
            ((g1 _ (rp_ge32 h3) (rp_not_mem_300 rfl h3)).trans (hC s).1)
      · rw [h42_hi _ (rp_ge_add ho_le_i s.val), hsI]
        by_cases hse : s.val = vOf a
        · have hdst_eq : dst a = cf'.eX s :=
            (cf'.eX.apply_symm_apply (dst a)).symm.trans (congrArg cf'.eX (Fin.ext hse.symm))
          rw [if_pos hdst_eq, hse, ic2, ← (hC s).2, hse, his_eq]
        · have hdst_ne : dst a ≠ cf'.eX s := fun h => hse
            ((congrArg Fin.val (cf'.eX.symm_apply_apply s)).symm.trans
              (congrArg (fun v => (cf'.eX.symm v).val) h.symm))
          have h3 := rp_ge_add hic3 s.val
          obtain ⟨n1, n2, n3, n4⟩ := hcneI hse
          rw [if_neg hdst_ne, Nat.add_zero]
          exact (g2 _ (rp_ge32 h3) (rp_not_mem_300 rfl h3) n1 n2 n3 n4).trans
            ((g1 _ (rp_ge32 h3) (rp_not_mem_300 rfl h3)).trans (hC s).2)
    · intro j hj hjm
      by_cases hje : j = r
      · subst hje
        have hgo : ∀ d, d < 3 → s4 (oE + d) = s3 (oE + d) := fun d hd' =>
          g4 _ (rp_ge32 (rp_ge_add hoE3 d)) (rp_ne_300 rfl (rp_ge_add hoE3 d))
            (rp_rarc_half_oi hd')
        exact ⟨(h42_hi _ (rp_ge_add ho_le_r _)).trans rs20,
          (h42_hi _ (rp_ge_add (rp_ge_add ho_le_r _) 1)).trans rs21,
          (hgo 0 (by decide)).trans o0, (hgo 1 (by decide)).trans o1,
          (hgo 2 (by decide)).trans o2, i3, i4, i5⟩
      · have hjlt : j < r := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hjm) hje
        obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7⟩ := hJ j hj hjlt
        let aj := allA[j]'hj
        have hane : aj ≠ a := fun h =>
          hje ((List.Nodup.getElem_inj_iff (canonRArcList_nodup cf n hn Dg)).mp h)
        have ho_ne : uOf aj * 64 + osOf aj ≠ uOf a * 64 + osOf a := fun h => by
          obtain ⟨hu, hos⟩ := rp_mul64_inj (outNum (src aj) ⟨aj, rfl⟩).isLt hos_lt h
          apply hane
          apply (arcSlotEquiv src outNum).injective
          exact Prod.ext (cf'.eX.symm.injective (Fin.ext hu)) (Fin.ext hos)
        have hi_ne : vOf aj * 64 + isOf aj ≠ vOf a * 64 + isOf a := fun h => by
          obtain ⟨hv, his⟩ := rp_mul64_inj (inNum (dst aj) ⟨aj, rfl⟩).isLt his_lt h
          apply hane
          apply (arcSlotEquiv dst inNum).injective
          exact Prod.ext (cf'.eX.symm.injective (Fin.ext hv)) (Fin.ext his)
        have hoj_lt : uOf aj * 64 + osOf aj < nR :=
          rp_mul_add_lt (cf'.eX.symm (src aj)).isLt (outNum (src aj) ⟨aj, rfl⟩).isLt
        have hij_lt : vOf aj * 64 + isOf aj < nR :=
          rp_mul_add_lt (cf'.eX.symm (dst aj)).isLt (inNum (dst aj) ⟨aj, rfl⟩).isLt
        have hkg : ∀ y, gP ≤ y → y < gP + 6 * nR →
            (y < oE + 0 ∨ oE + 0 + 3 ≤ y) → (y < iE + 3 ∨ iE + 3 + 3 ≤ y) → s4 y = w0 y :=
          fun y hy1 hy2 r1 r2 => by
            have h3 : 300 ≤ y := le_trans h300g hy1
            obtain ⟨n1, n2, n3, n4⟩ :=
              rp_rarc_g_ne_hi (uu := uOf a) (vv := vOf a) (r := r) hGO hOI hIR hy2
            exact (g4 y (rp_ge32 h3) (rp_ne_300 rfl h3) r2).trans
              ((g3 y (rp_ge32 h3) (rp_ne_300 rfl h3) r1).trans
                ((g2 y (rp_ge32 h3) (rp_not_mem_300 rfl h3) n1 n2 n3 n4).trans
                  (g1 y (rp_ge32 h3) (rp_not_mem_300 rfl h3))))
        have hkr : ∀ d, d < 2 → s4 (rsP + 2 * j + d) = w0 (rsP + 2 * j + d) := fun d hd' => by
          have h3 := rp_ge_add (rp_ge_add hrs3 (2 * j)) d
          obtain ⟨hge, n1, n2, n3, n4⟩ := rp_rarc_rs_ne hOI hIR hu_lt hv_lt hjlt hd'
          exact (h42_hi _ hge).trans
            ((g2 _ (rp_ge32 h3) (rp_not_mem_300 rfl h3) n1 n2 n3 n4).trans
              (g1 _ (rp_ge32 h3) (rp_not_mem_300 rfl h3)))
        have hko : ∀ d, d < 3 →
            s4 (gP + 6 * (uOf aj * 64 + osOf aj) + d) =
              w0 (gP + 6 * (uOf aj * 64 + osOf aj) + d) := fun d hd' => by
          obtain ⟨y1, y2⟩ := rp_rarc_g_in (gP := gP) hoj_lt (Nat.lt_trans hd' (by decide))
          exact hkg _ y1 y2 (rp_rarc_half_oo ho_ne hd') (rp_rarc_half_oi hd')
        have hki : ∀ d, 3 ≤ d → d < 6 →
            s4 (gP + 6 * (vOf aj * 64 + isOf aj) + d) =
              w0 (gP + 6 * (vOf aj * 64 + isOf aj) + d) := fun d hd1 hd2 => by
          obtain ⟨y1, y2⟩ := rp_rarc_g_in (gP := gP) hij_lt hd2
          exact hkg _ y1 y2 (rp_rarc_half_io hd1 hd2) (rp_rarc_half_ii hi_ne hd1 hd2)
        exact ⟨(hkr 0 (by decide)).trans q0, (hkr 1 (by decide)).trans q1,
          (hko 0 (by decide)).trans q2, (hko 1 (by decide)).trans q3,
          (hko 2 (by decide)).trans q4, (hki 3 le_rfl (by decide)).trans q5,
          (hki 4 (by decide) (by decide)).trans q6, (hki 5 (by decide) (by decide)).trans q7⟩
    · intro x hx hn' r1 r2
      obtain ⟨ri, ro, n1, n2, n3, n4⟩ :=
        rp_rarc_frame_out hOI hIR hu_lt hv_lt hr ho_lt hi_lt r1 r2
      exact (g4 x hx (rp_ne_mem hn' rfl) ri).trans
        ((g3 x hx (rp_ne_mem hn' rfl) ro).trans
          ((g2 x hx (rp_not_mem_sub hn' rfl) n1 n2 n3 n4).trans
            ((g1 x hx (rp_not_mem_sub hn' rfl)).trans (hf x hx hn' r1 r2))))
  · refine ⟨fun r hr => ⟨(hJ r hr (hr.trans_eq hallLen)).1, (hJ r hr (hr.trans_eq hallLen)).2.1⟩,
      fun ix h => ?_, hf⟩
    let x := cf'.eX ix
    let ao := (arcSlotEquiv src outNum).symm (x, h)
    obtain ⟨ro, hro, hgo⟩ := List.mem_iff_getElem.mp (canonRArcList_mem cf n hn Dg ao)
    have hJo := hJ ro hro (hro.trans_eq hallLen)
    rw [show allA[ro]'hro = ao from hgo] at hJo
    have hao_eq : (src ao, outNum (src ao) ⟨ao, rfl⟩) = (x, h) :=
      (arcSlotEquiv src outNum).apply_symm_apply (x, h)
    have huo : uOf ao = ix.val :=
      (congrArg (fun v => (cf'.eX.symm v).val)
        (show src ao = x from congrArg Prod.fst hao_eq)).trans
        (congrArg Fin.val (cf'.eX.symm_apply_apply ix))
    have hoso : osOf ao = h.val := congrArg (fun p => p.2.val) hao_eq
    let ai := (arcSlotEquiv dst inNum).symm (x, h)
    obtain ⟨ri, hri, hgi⟩ := List.mem_iff_getElem.mp (canonRArcList_mem cf n hn Dg ai)
    have hJi := hJ ri hri (hri.trans_eq hallLen)
    rw [show allA[ri]'hri = ai from hgi] at hJi
    have hai_eq : (dst ai, inNum (dst ai) ⟨ai, rfl⟩) = (x, h) :=
      (arcSlotEquiv dst inNum).apply_symm_apply (x, h)
    have hvi : vOf ai = ix.val :=
      (congrArg (fun v => (cf'.eX.symm v).val)
        (show dst ai = x from congrArg Prod.fst hai_eq)).trans
        (congrArg Fin.val (cf'.eX.symm_apply_apply ix))
    have hisi : isOf ai = h.val := congrArg (fun p => p.2.val) hai_eq
    have hinB : cf'.G.inBase x h = arcSlotEquiv src outNum ai :=
      ofArcsWith_inBase src dst 64 L' dsp outNum inNum (canonRLoopless cf n hn Dg hd) x h
    have hdisp_in : cf'.G.displ (cf'.G.inBase x h) = dsp ai := by
      rw [hinB]
      change dsp ((arcSlotEquiv src outNum).symm (arcSlotEquiv src outNum ai)) = dsp ai
      rw [Equiv.symm_apply_apply]
    dsimp only at hJo hJi
    rw [huo, hoso] at hJo
    rw [hvi, hisi] at hJi
    refine ⟨hJo.2.2.1, hJo.2.2.2.1, hJo.2.2.2.2.1, ?_, ?_, ?_⟩
    · rw [hinB]; exact hJi.2.2.2.2.2.1
    · rw [hinB]; exact hJi.2.2.2.2.2.2.1
    · rw [hdisp_in]; exact hJi.2.2.2.2.2.2.2

/-! #### Combined Init, `DecodeR`, `ATLLoop`, and `evalMemStmt_hBuildRestToLaneParams` -/

private structure RpTLCfg where
  (oldGP P D padM padListP kD L' nInt intP nE : ℕ)
  (ssP sdP eCP numA2 s2AT numA4 s4AT nX' nR numV nL12 : ℕ)
  (gP wdP ovP atlP ocP icP rsP ceP a3P hp' : ℕ)

private structure RpTLRegs (C : RpTLCfg) (wm : ℕ → ℕ) : Prop where
  oldGP : wm dvCurGraph = C.oldGP
  P : wm dvWorkH = C.P
  D : wm dvWorkE = C.D
  padM : wm dvWorkF = C.padM
  padListP : wm dvWorkG = C.padListP
  kD : wm dvJBnd = C.kD
  L' : wm dvJ = C.L'
  nInt : wm dvTmpA = C.nInt
  intP : wm dvTmpB = C.intP
  nE : wm dvTmpC = C.nE
  ssP : wm dvQ = C.ssP
  sdP : wm dvQBnd = C.sdP
  eCP : wm dvE = C.eCP
  numA2 : wm dvTmpE = C.numA2
  s2AT : wm dvEBnd = C.s2AT
  numA4 : wm dvTmpF = C.numA4
  s4AT : wm dvV = C.s4AT
  nX' : wm dvAux2 = C.nX'
  nR : wm dvAux3 = C.nR
  numV : wm dvTmpD = C.numV
  nL12 : wm dvAux4 = C.nL12
  gP : wm dvWorkC = C.gP
  wdP : wm dvP0 = C.wdP
  ovP : wm dvWorkA = C.ovP
  atlP : wm dvWorkB = C.atlP
  ocP : wm dvP1 = C.ocP
  icP : wm dvP2 = C.icP
  rsP : wm dvP3 = C.rsP
  ceP : wm dvAux0 = C.ceP
  a3P : wm dvAux1 = C.a3P
  hp' : wm dvHeap = C.hp'

private def rpTLInitClobs : List ℕ :=
  [dvTmp1, dvTmp2, dvWorkH, dvWorkE, dvWorkF, dvWorkG, dvJBnd, dvJ, dvTmpA, dvTmpB, dvTmpC,
    dvQ, dvQBnd, dvE, dvTmpE, dvEBnd, dvTmpF, dvV, dvAux2, dvAux3, dvTmpD, dvAux4,
    dvWorkC, dvP0, dvWorkA, dvWorkB, dvP1, dvP2, dvP3, dvAux0, dvAux1, dvHeap]

private def rpTLLoopClobs : List ℕ :=
  [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8, dvAcc1, dvVBnd]

private lemma rpTLRegs_frame {C : RpTLCfg} {w1 w2 : ℕ → ℕ} (h : RpTLRegs C w1)
    (hf : ∀ s, rpSlotB s = true → rpNotInB s rpTLLoopClobs = true → w2 s = w1 s) :
    RpTLRegs C w2 :=
  { oldGP := (hf _ rfl rfl).trans h.oldGP, P := (hf _ rfl rfl).trans h.P,
    D := (hf _ rfl rfl).trans h.D, padM := (hf _ rfl rfl).trans h.padM,
    padListP := (hf _ rfl rfl).trans h.padListP, kD := (hf _ rfl rfl).trans h.kD,
    L' := (hf _ rfl rfl).trans h.L', nInt := (hf _ rfl rfl).trans h.nInt,
    intP := (hf _ rfl rfl).trans h.intP, nE := (hf _ rfl rfl).trans h.nE,
    ssP := (hf _ rfl rfl).trans h.ssP, sdP := (hf _ rfl rfl).trans h.sdP,
    eCP := (hf _ rfl rfl).trans h.eCP, numA2 := (hf _ rfl rfl).trans h.numA2,
    s2AT := (hf _ rfl rfl).trans h.s2AT, numA4 := (hf _ rfl rfl).trans h.numA4,
    s4AT := (hf _ rfl rfl).trans h.s4AT, nX' := (hf _ rfl rfl).trans h.nX',
    nR := (hf _ rfl rfl).trans h.nR, numV := (hf _ rfl rfl).trans h.numV,
    nL12 := (hf _ rfl rfl).trans h.nL12, gP := (hf _ rfl rfl).trans h.gP,
    wdP := (hf _ rfl rfl).trans h.wdP, ovP := (hf _ rfl rfl).trans h.ovP,
    atlP := (hf _ rfl rfl).trans h.atlP, ocP := (hf _ rfl rfl).trans h.ocP,
    icP := (hf _ rfl rfl).trans h.icP, rsP := (hf _ rfl rfl).trans h.rsP,
    ceP := (hf _ rfl rfl).trans h.ceP, a3P := (hf _ rfl rfl).trans h.a3P,
    hp' := (hf _ rfl rfl).trans h.hp' }

private lemma rpTLRegs_of_rg {C : RpTLCfg} {w1 w2 : ℕ → ℕ} {l : List ℕ} {lo hi : ℕ}
    (h : RpTLRegs C w1) (hsub : rpSubB l rpTLLoopClobs = true) (hlo : 300 ≤ lo)
    (hf : ∀ x, 32 ≤ x → x ∉ l → (x < lo ∨ hi ≤ x) → w2 x = w1 x) : RpTLRegs C w2 :=
  rpTLRegs_frame h fun s hs hn =>
    hf s (of_decide_eq_true hs).1 (rp_not_mem_sub (rp_not_in hn) hsub) (Or.inl (rp_lt_300 hs hlo))

private lemma rpTLRegs_of_rg2 {C : RpTLCfg} {w1 w2 : ℕ → ℕ} {l : List ℕ} {lo1 hi1 lo2 hi2 : ℕ}
    (h : RpTLRegs C w1) (hsub : rpSubB l rpTLLoopClobs = true)
    (hlo1 : 300 ≤ lo1) (hlo2 : 300 ≤ lo2)
    (hf : ∀ x, 32 ≤ x → x ∉ l → (x < lo1 ∨ hi1 ≤ x) → (x < lo2 ∨ hi2 ≤ x) → w2 x = w1 x) :
    RpTLRegs C w2 :=
  rpTLRegs_frame h fun s hs hn =>
    hf s (of_decide_eq_true hs).1 (rp_not_mem_sub (rp_not_in hn) hsub)
      (Or.inl (rp_lt_300 hs hlo1)) (Or.inl (rp_lt_300 hs hlo2))

private lemma rpTLRegs_of_one {C : RpTLCfg} {w1 w2 : ℕ → ℕ} {d : ℕ}
    (h : RpTLRegs C w1) (hd : rpInB d rpTLLoopClobs = true)
    (hf : ∀ x, 32 ≤ x → x ≠ d → w2 x = w1 x) : RpTLRegs C w2 :=
  rpTLRegs_frame h fun s hs hn => hf s (of_decide_eq_true hs).1 (rp_ne_mem (rp_not_in hn) hd)

private lemma rp_eval_restToLaneInit {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (EB : ExplicitLaneSymBlockParams) {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    {nX curL L' oldGP deg4P dIdxP s2Fg s4Fg hp0 : ℕ}
    {D padM padListP nInt intP nE ssP sdP eCP numA2 s2AT numA4 s4AT numV : ℕ}
    (hL : curL = EB.kD + L') (hL'w : L' < w) (hkDw : EB.kD < 2 ^ w)
    (hD2 : 2 ≤ D) (hDh : D < 2 ^ (w - 1)) (hPh : 2 ^ L' < 2 ^ (w - 1))
    (hIh : nInt < 2 ^ (w - 1)) (hnumV : nX * D * 2 ^ L' = numV)
    (hRw : nX * D * 64 < 2 ^ w) (hVw : nX * D * 2 ^ L' < 2 ^ w)
    (hL12 : nX * D + nX * 2 * nInt ≤ nX * D * 64)
    (h300d4 : 300 ≤ deg4P) (hd4w : deg4P + 6 ≤ 2 ^ w)
    (h300di : 300 ≤ dIdxP) (hdiw : dIdxP + 11 ≤ 2 ^ w)
    (h300_2 : 300 ≤ s2Fg) (h2w : s2Fg + 4 ≤ 2 ^ w)
    (h300_4 : 300 ≤ s4Fg) (h4w : s4Fg + 4 ≤ 2 ^ w)
    (hEnd3a : hp0 + 6 * (nX * D * 64) + 65 * numV + 4 * numA4 < 2 ^ w)
    (hEnd3b : (hp0 + 6 * (nX * D * 64) + 65 * numV + 4 * numA4) +
      2 * (nX * D) + 2 * (nX * D * 64) + nE + numA2 < 2 ^ w)
    (hNX : wm dvCurNX = nX) (hCurL : wm dvCurL = curL) (hOG : wm dvCurGraph = oldGP)
    (hD4 : wm dvDeg4Ptr = deg4P) (hDI : wm dvDIdxPtr = dIdxP)
    (hS2 : wm dvNextFg = s2Fg) (hS4 : wm dvCurFg = s4Fg) (hHp : wm dvHeap = hp0)
    (hm0 : wm deg4P = D) (hm1 : wm (deg4P + 1) = padM) (hm2 : wm (deg4P + 2) = nInt)
    (hm4 : wm (deg4P + 4) = padListP) (hm5 : wm (deg4P + 5) = intP)
    (hi2 : wm (dIdxP + 2) = nE) (hi5 : wm (dIdxP + 5) = ssP)
    (hi6 : wm (dIdxP + 6) = sdP) (hi10 : wm (dIdxP + 10) = eCP)
    (h21 : wm (s2Fg + 1) = numA2) (h23 : wm (s2Fg + 3) = s2AT)
    (h41 : wm (s4Fg + 1) = numA4) (h43 : wm (s4Fg + 3) = s4AT) :
    let nX' := nX * D
    let nR := nX' * 64
    let ocP := hp0 + 6 * nR + 65 * numV + 4 * numA4
    let C : RpTLCfg :=
      { oldGP := oldGP, P := 2 ^ L', D := D, padM := padM, padListP := padListP,
        kD := EB.kD, L' := L', nInt := nInt, intP := intP, nE := nE,
        ssP := ssP, sdP := sdP, eCP := eCP, numA2 := numA2, s2AT := s2AT,
        numA4 := numA4, s4AT := s4AT, nX' := nX', nR := nR, numV := numV,
        nL12 := nX' + nX * 2 * nInt, gP := hp0, wdP := hp0 + 6 * nR,
        ovP := hp0 + 6 * nR + 64 * numV, atlP := hp0 + 6 * nR + 65 * numV,
        ocP := ocP, icP := ocP + nX', rsP := ocP + 2 * nX',
        ceP := ocP + 2 * nX' + 2 * nR, a3P := ocP + 2 * nX' + 2 * nR + nE,
        hp' := ocP + 2 * nX' + 2 * nR + nE + numA2 }
    RpLin w R A u Dc (restToLaneInit EB) wm om 594 4580 (fun w' =>
      RpTLRegs C w' ∧ ∀ x, 32 ≤ x → x ∉ rpTLInitClobs → w' x = wm x) := by
  intro nX' nR ocP C
  have hd4_5 : deg4P + 5 ≤ 2 ^ w := le_trans (Nat.add_le_add_left (by decide) _) hd4w
  dsimp only [restToLaneInit, mSeqList]
  refine rp_bind hw hwm (rp_eval_restPadInitA1 hw EB hwm hL hL'w hkDw h300d4 hd4_5
    hCurL hD4 hm0 hm1 hm4) ?_
  rintro w1 hw1 ⟨v1P, v1D, v1M, v1PL, f1⟩
  have h1m : ∀ y, 300 ≤ y → w1 y = wm y := fun y hy =>
    f1 y (rp_ge32 hy) (rp_not_mem_300 rfl hy)
  refine rp_bind hw hw1 (rp_eval_restToLaneInit1 hw EB hw1 hL hkDw h300d4 hd4w h300di hdiw
    (rp_fr_clob f1 rfl rfl hCurL) (rp_fr_clob f1 rfl rfl hD4) (rp_fr_clob f1 rfl rfl hDI)
    ((h1m _ (rp_ge_add h300d4 2)).trans hm2) ((h1m _ (rp_ge_add h300d4 5)).trans hm5)
    ((h1m _ (rp_ge_add h300di 2)).trans hi2) ((h1m _ (rp_ge_add h300di 5)).trans hi5)
    ((h1m _ (rp_ge_add h300di 6)).trans hi6) ((h1m _ (rp_ge_add h300di 10)).trans hi10)) ?_
  rintro w2 hw2 ⟨v2K, v2L, v2I, v2IP, v2E, v2SS, v2SD, v2EC, f2⟩
  have h2m : ∀ y, 300 ≤ y → w2 y = wm y := fun y hy =>
    (f2 y (rp_ge32 hy) (rp_not_mem_300 rfl hy)).trans (h1m y hy)
  refine rp_bind hw hw2 (rp_eval_restToLaneInit2a hw hw2 h300_2 h2w h300_4 h4w
    (rp_fr_clob f2 rfl rfl (rp_fr_clob f1 rfl rfl hS2))
    (rp_fr_clob f2 rfl rfl (rp_fr_clob f1 rfl rfl hS4))
    ((h2m _ (rp_ge_add h300_2 1)).trans h21) ((h2m _ (rp_ge_add h300_2 3)).trans h23)
    ((h2m _ (rp_ge_add h300_4 1)).trans h41) ((h2m _ (rp_ge_add h300_4 3)).trans h43)) ?_
  rintro w3 hw3 ⟨v3A2, v3S2, v3A4, v3S4, f3⟩
  refine rp_bind hw hw3 (rp_eval_restToLaneInit2b hw hw3 hD2 hDh hPh hIh hRw hVw hL12
    (rp_fr_clob f3 rfl rfl (rp_fr_clob f2 rfl rfl (rp_fr_clob f1 rfl rfl hNX)))
    (rp_fr_clob f3 rfl rfl (rp_fr_clob f2 rfl rfl v1D))
    (rp_fr_clob f3 rfl rfl (rp_fr_clob f2 rfl rfl v1P))
    (rp_fr_clob f3 rfl rfl v2I)) ?_
  rintro w4 hw4 ⟨v4NX', v4R, v4V0, v4L12, f4⟩
  have v4V : w4 dvTmpD = numV := v4V0.trans hnumV
  refine rp_bind hw hw4 (rp_eval_restToLaneInit3a hw hw4 hEnd3a
    (rp_fr_clob f4 rfl rfl (rp_fr_clob f3 rfl rfl
      (rp_fr_clob f2 rfl rfl (rp_fr_clob f1 rfl rfl hHp))))
    v4R v4V (rp_fr_clob f4 rfl rfl v3A4)) ?_
  rintro w5 hw5 ⟨v5G, v5W, v5OV, v5ATL, v5OC, f5⟩
  refine rp_post (rp_eval_restToLaneInit3b hw hw5 hEnd3b v5OC
    (rp_fr_clob f5 rfl rfl v4NX') (rp_fr_clob f5 rfl rfl v4R)
    (rp_fr_clob f5 rfl rfl (rp_fr_clob f4 rfl rfl (rp_fr_clob f3 rfl rfl v2E)))
    (rp_fr_clob f5 rfl rfl (rp_fr_clob f4 rfl rfl v3A2)))
    fun w6 _ ⟨v6IC, v6RS, v6CE, v6A3, v6Hp, f6⟩ => ?_
  have k5 : ∀ {s v}, rpSlotB s = true →
      rpNotInB s [dvP2, dvP3, dvAux0, dvAux1, dvHeap] = true → w5 s = v → w6 s = v :=
    fun hs h6 hv => rp_fr_clob f6 hs h6 hv
  let c4 : List ℕ := [dvWorkC, dvP0, dvWorkA, dvWorkB, dvP1,
    dvP2, dvP3, dvAux0, dvAux1, dvHeap]
  have f64 : ∀ x, 32 ≤ x → x ∉ c4 → w6 x = w4 x := fun x hx hn =>
    (f6 x hx (rp_not_mem_sub hn rfl)).trans (f5 x hx (rp_not_mem_sub hn rfl))
  let c3 : List ℕ := [dvTmp1, dvAux2, dvAux3, dvTmpD, dvAux4] ++ c4
  have f63 : ∀ x, 32 ≤ x → x ∉ c3 → w6 x = w3 x := fun x hx hn =>
    (f64 x hx (rp_not_mem_sub hn rfl)).trans (f4 x hx (rp_not_mem_sub hn rfl))
  let c2 : List ℕ := [dvTmpE, dvEBnd, dvTmpF, dvV] ++ c3
  have f62 : ∀ x, 32 ≤ x → x ∉ c2 → w6 x = w2 x := fun x hx hn =>
    (f63 x hx (rp_not_mem_sub hn rfl)).trans (f3 x hx (rp_not_mem_sub hn rfl))
  let c1 : List ℕ := [dvJBnd, dvJ, dvTmpA, dvTmpB, dvTmpC, dvQ, dvQBnd, dvE] ++ c2
  have f61 : ∀ x, 32 ≤ x → x ∉ c1 → w6 x = w1 x := fun x hx hn =>
    (f62 x hx (rp_not_mem_sub hn rfl)).trans (f2 x hx (rp_not_mem_sub hn rfl))
  have f60 : ∀ x, 32 ≤ x → x ∉ rpTLInitClobs → w6 x = wm x := fun x hx hn =>
    (f61 x hx (rp_not_mem_sub hn rfl)).trans (f1 x hx (rp_not_mem_sub hn rfl))
  refine ⟨{
    oldGP := rp_fr_clob f60 rfl rfl hOG
    P := rp_fr_clob f61 rfl rfl v1P
    D := rp_fr_clob f61 rfl rfl v1D
    padM := rp_fr_clob f61 rfl rfl v1M
    padListP := rp_fr_clob f61 rfl rfl v1PL
    kD := rp_fr_clob f62 rfl rfl v2K
    L' := rp_fr_clob f62 rfl rfl v2L
    nInt := rp_fr_clob f62 rfl rfl v2I
    intP := rp_fr_clob f62 rfl rfl v2IP
    nE := rp_fr_clob f62 rfl rfl v2E
    ssP := rp_fr_clob f62 rfl rfl v2SS
    sdP := rp_fr_clob f62 rfl rfl v2SD
    eCP := rp_fr_clob f62 rfl rfl v2EC
    numA2 := rp_fr_clob f63 rfl rfl v3A2
    s2AT := rp_fr_clob f63 rfl rfl v3S2
    numA4 := rp_fr_clob f63 rfl rfl v3A4
    s4AT := rp_fr_clob f63 rfl rfl v3S4
    nX' := rp_fr_clob f64 rfl rfl v4NX'
    nR := rp_fr_clob f64 rfl rfl v4R
    numV := rp_fr_clob f64 rfl rfl v4V
    nL12 := rp_fr_clob f64 rfl rfl v4L12
    gP := k5 rfl rfl v5G
    wdP := k5 rfl rfl v5W
    ovP := k5 rfl rfl v5OV
    atlP := k5 rfl rfl v5ATL
    ocP := k5 rfl rfl v5OC
    icP := v6IC
    rsP := v6RS
    ceP := v6CE
    a3P := v6A3
    hp' := v6Hp }, f60⟩

/-- Cardinality of `deg4_matrix_net` supply edges on `restData` equals `deg4SupEdgesList.length`. -/
lemma restToLane_nE_eq (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n) (Dg : Deg4Graph (2 ^ n))
    (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L') :
    Fintype.card (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos).E =
      (deg4SupEdgesList Dg).length := by
  have h1 := rp_deg4_card_cast hd.symm Dg (two_pow_pos_nat n)
    (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos
  have h2 := Fintype.card_congr (deg4EdgeEquiv Dg (two_pow_pos_nat n))
  rw [Fintype.card_fin] at h2
  exact h1.trans h2.symm

/-- Total arc count of `canonRestPadShapeOf` equals `cf.nX * 2 ^ n * 2 ^ L' * 64`. -/
lemma restToLane_numA4_eq (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n) (Dg : Deg4Graph (2 ^ n))
    (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L') (b : cf.G.Arc → ℕ) {H' C₀ : ℝ}
    (Rz' : (a : (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos).I → ℕ) →
      OuterWireRealization (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos) a H' C₀)
    (ι : (restData n L' hn Dg cf.G ⟨hd, hL⟩).TieIdx (RestorationData.zeroSt _ b) Rz')
    {numA4 : ℕ}
    (cA4 : Fin numA4 ≃ (canonRestPadShapeOf cf n L' hn Dg hd hL b Rz' ι).Arc) :
    numA4 = cf.nX * 2 ^ n * 2 ^ L' * 64 := by
  let cf' := canonRestCfg cf n L' hn Dg hd hL
  let e := (cA4.trans (canonRestArcEquivOf cf n L' hn Dg hd hL b Rz' ι)).trans
    (canonArcEquiv cf' (show (0 : ℕ) < 64 by decide)).symm
  have h := Fintype.card_congr e
  rw [Fintype.card_fin, Fintype.card_fin] at h
  exact h

private lemma rp_canonNewArc_slots (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L')
    (p : CanonRArc cf n hn Dg × (Fin L' → ZMod 2)) :
    letI := Classical.decEq (CanonRArc cf n hn Dg)
    let allA := canonRArcList cf n hn Dg
    let outNum := listNumOfFilter allA (canonRArcList_nodup cf n hn Dg)
      (canonRArcList_mem cf n hn Dg) (canonRSrc cf n hn Dg hd) (canonRSrc_card cf n hn Dg hd)
    let inNum := listNumOfFilter allA (canonRArcList_nodup cf n hn Dg)
      (canonRArcList_mem cf n hn Dg) (canonRDst cf n hn Dg hd) (canonRDst_card cf n hn Dg hd)
    let f := canonNewArcEquiv cf n L' hn Dg hd hL p
    f.1.2.val = (outNum (canonRSrc cf n hn Dg hd p.1) ⟨p.1, rfl⟩).val ∧
    ((canonNewGraph cf n L' hn Dg hd hL).inSlot f.1).val =
      (inNum (canonRDst cf n hn Dg hd p.1) ⟨p.1, rfl⟩).val := by
  let := Classical.decEq (CanonRArc cf n hn Dg)
  intro allA outNum inNum f
  refine ⟨rfl, ?_⟩
  change (arcSlotEquiv (canonRDst cf n hn Dg hd) inNum
    ((arcSlotEquiv (canonRSrc cf n hn Dg hd) outNum).symm
      (arcSlotEquiv (canonRSrc cf n hn Dg hd) outNum p.1))).2.val = _
  rw [Equiv.symm_apply_apply]
  rfl

private lemma rp_decodeR_pad (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n)
    (z : Fin (cf.nX * (refRestData n hn Dg).padM * 2 * 2 ^ L')) :
    let allA := canonRArcList cf n hn Dg
    let nL12 := cf.nX * 2 ^ n + cf.nX * 2 * (allRefIntEdges n hn Dg).length
    let r := nL12 + z.val / 2 ^ L'
    let za := restPadArcEquiv cf n L' hn Dg z
    ∃ hr : r < allA.length, allA[r]'hr = .inr (.inr (za.1, za.2.1, za.2.2.1)) := by
  intro allA nL12 r za
  obtain ⟨hlen, _, _, hseg3⟩ := rp_canonRArcList_segs cf n hn Dg hd
  let padM := (refRestData n hn Dg).padM
  let P := 2 ^ L'
  let t := z.val / P
  have hM0 : 0 < padM := restData_padM_pos (refRestData n hn Dg)
  have ht : t < cf.nX * padM * 2 :=
    Nat.div_lt_of_lt_mul (z.isLt.trans_eq (Nat.mul_comm _ _))
  have hq : t / 2 < cf.nX * padM := Nat.div_lt_of_lt_mul (ht.trans_eq (Nat.mul_comm _ _))
  have hix : t / 2 / padM < cf.nX := Nat.div_lt_of_lt_mul (hq.trans_eq (Nat.mul_comm _ _))
  have hk : (t / 2) % padM < padM := Nat.mod_lt _ hM0
  have hig : z.val % P < P := Nat.mod_lt _ (Nat.two_pow_pos L')
  have hr : r < allA.length := (Nat.add_lt_add_left ht nL12).trans_eq hlen.symm
  let za0 : CanonRestPadArc cf n L' hn Dg :=
    (cf.eX ⟨t / 2 / padM, hix⟩, ⟨(t / 2) % padM, hk⟩, decide (t % 2 = 1),
      (finVecEquiv L').symm ⟨z.val % P, hig⟩)
  have hsym : ((restPadArcEquiv cf n L' hn Dg).symm za0).val = z.val := by
    have hsv := canonRest_padArc_symm_val cf n L' hn Dg za0.1 za0.2.1 za0.2.2.1 za0.2.2.2
    dsimp only [za0] at hsv
    rw [cf.eX.symm_apply_apply, (finVecEquiv L').apply_symm_apply] at hsv
    have hb : (if decide (t % 2 = 1) then 1 else 0) = t % 2 := by
      rcases Nat.mod_two_eq_zero_or_one t with h0 | h1 <;> simp [*]
    rw [hb] at hsv
    refine hsv.trans ?_
    change ((t / 2 / padM * padM + t / 2 % padM) * 2 + t % 2) * P + z.val % P = z.val
    rw [Nat.div_add_mod', Nat.div_add_mod']; dsimp only [t]; exact Nat.div_add_mod' _ _
  have hza : za = za0 :=
    (congrArg (restPadArcEquiv cf n L' hn Dg) (Fin.ext hsym.symm)).trans
      ((restPadArcEquiv cf n L' hn Dg).apply_symm_apply za0)
  refine ⟨hr, ?_⟩
  rw [hza]
  exact Option.some.inj ((List.getElem?_eq_getElem hr).symm.trans (hseg3 t ht))

private lemma rp_decodeR_ext (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L')
    (b : cf.G.Arc → ℕ) {H' C₀ : ℝ}
    (Rz' : (a : (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos).I → ℕ) →
      OuterWireRealization (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos) a H' C₀)
    (ι : (restData n L' hn Dg cf.G ⟨hd, hL⟩).TieIdx (RestorationData.zeroSt _ b) Rz')
    (a2 : Fin (cf.nX * (restData n L' hn Dg cf.G ⟨hd, hL⟩).G.d *
        2 ^ (restData n L' hn Dg cf.G ⟨hd, hL⟩).L' +
      cf.nX * 2 ^ (restData n L' hn Dg cf.G ⟨hd, hL⟩).L' * 2 *
        Fintype.card (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
          (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos).E))
    (hlt : a2.val < cf.nX * cf.G.d * 2 ^ L')
    (m : ((restData n L' hn Dg cf.G ⟨hd, hL⟩).shMerge b Rz' ι).Arc)
    (hm : m.1 = substArcEquiv
      (N := deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos)
      (restTieNonDemEquiv (restData n L' hn Dg cf.G ⟨hd, hL⟩) b Rz' cf.eX)
      (restTieGrpEquiv' (restData n L' hn Dg cf.G ⟨hd, hL⟩) cf.eX) a2) :
    let allA := canonRArcList cf n hn Dg
    let r := a2.val / 2 ^ L'
    ∃ hr : r < allA.length,
      allA[r]'hr = (canonRestArcPairEquivOf cf n L' hn Dg hd hL b Rz' ι (.inl m)).1 := by
  intro allA r
  let Rd := restData n L' hn Dg cf.G ⟨hd, hL⟩
  let NR := deg4_matrix_net Rd.Dg Rd.d_pos
  let cND := restTieNonDemEquiv Rd b Rz' cf.eX
  let cΓ := restTieGrpEquiv' Rd cf.eX
  let cA2 := substArcEquiv (N := NR) cND cΓ
  let D := 2 ^ n
  let P := 2 ^ L'
  have hlt' : a2.val < cf.nX * D * P :=
    hlt.trans_eq (congrArg (fun d => cf.nX * d * P) hd)
  have hr1 : r < cf.nX * D := Nat.div_lt_of_lt_mul (hlt'.trans_eq (Nat.mul_comm _ _))
  obtain ⟨hlen, hseg1, _, _⟩ := rp_canonRArcList_segs cf n hn Dg hd
  have hr : r < allA.length := by
    rw [hlen]; exact lt_of_lt_of_le hr1 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  let ix : Fin cf.nX := ⟨r / D, Nat.div_lt_of_lt_mul (hr1.trans_eq (Nat.mul_comm _ _))⟩
  let hh : Fin cf.G.d := ⟨r % D, hd.symm ▸ Nat.mod_lt _ (Nat.two_pow_pos n)⟩
  let ig : Fin P := ⟨a2.val % P, Nat.mod_lt _ (Nat.two_pow_pos L')⟩
  let ag : Rd.NPos := ((cf.eX ix, hh), (finVecEquiv L').symm ig)
  let nd : (Rd.tiePl b Rz').NonDem := ⟨.inl ag, fun ⟨_, h⟩ => Sum.inr_ne_inl h⟩
  have hsym : (cA2.symm (.inl nd)).val = a2.val := by
    refine (substArcEquiv_symm_inl (N := NR) cND cΓ nd).trans ?_
    have h0 : (cND.symm nd).val =
        ((cf.eX.symm (cf.eX ix)).val * Rd.G.d + r % D) * P +
          (finVecEquiv L' ((finVecEquiv L').symm ig)).val := rfl
    rw [cf.eX.symm_apply_apply, (finVecEquiv L').apply_symm_apply] at h0
    refine h0.trans ?_
    have hmul : r / D * Rd.G.d = r / D * D := congrArg (r / D * ·) hd
    refine (congrArg (fun z => (z + r % D) * P + a2.val % P) hmul).trans ?_
    rw [Nat.div_add_mod']; dsimp only [r]; exact Nat.div_add_mod' _ _
  have hcA2 : cA2 a2 = .inl nd :=
    (congrArg cA2 (Fin.ext hsym.symm)).trans (cA2.apply_symm_apply (.inl nd))
  have hm_eq : m.1 = .inl nd := hm.trans hcA2
  rcases m with ⟨mv, mh⟩
  dsimp only at hm_eq
  subst hm_eq
  exact ⟨hr, hseg1 r hr1⟩

private lemma rp_decodeR_sup (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L')
    (b : cf.G.Arc → ℕ) {H' C₀ : ℝ}
    (Rz' : (a : (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos).I → ℕ) →
      OuterWireRealization (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos) a H' C₀)
    (ι : (restData n L' hn Dg cf.G ⟨hd, hL⟩).TieIdx (RestorationData.zeroSt _ b) Rz')
    (a2 : Fin (cf.nX * (restData n L' hn Dg cf.G ⟨hd, hL⟩).G.d *
        2 ^ (restData n L' hn Dg cf.G ⟨hd, hL⟩).L' +
      cf.nX * 2 ^ (restData n L' hn Dg cf.G ⟨hd, hL⟩).L' * 2 *
        Fintype.card (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
          (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos).E))
    (hge : cf.nX * cf.G.d * 2 ^ L' ≤ a2.val)
    (m : ((restData n L' hn Dg cf.G ⟨hd, hL⟩).shMerge b Rz' ι).Arc)
    (hm : m.1 = substArcEquiv
      (N := deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos)
      (restTieNonDemEquiv (restData n L' hn Dg cf.G ⟨hd, hL⟩) b Rz' cf.eX)
      (restTieGrpEquiv' (restData n L' hn Dg cf.G ⟨hd, hL⟩) cf.eX) a2) :
    let l := deg4SupEdgesList Dg
    let nE := l.length
    let N0 := deg4_matrix_net Dg (two_pow_pos_nat n)
    let cE := deg4EdgeEquiv Dg (two_pow_pos_nat n)
    let hE : nE = Fintype.card N0.E := (Fintype.card_fin nE).symm.trans (Fintype.card_congr cE)
    let p : Fin (2 ^ n) × Fin (2 ^ n) × Fin 4 → Bool := fun a => decide (a.1 ≠ a.2.1)
    let ints := allRefIntEdges n hn Dg
    let allA := canonRArcList cf n hn Dg
    let P := 2 ^ L'
    let t := a2.val - cf.nX * cf.G.d * P
    let ei := t % nE
    let c := (t / nE) % 2
    let ix := t / nE / 2 / P
    ∃ (hei : ei < nE),
      let ceFin := cE.symm ((eIdx N0).symm (Fin.cast hE ⟨ei, hei⟩))
      let ie := ((l.take ceFin.val).filter p).length
      let r := cf.nX * 2 ^ n + ((ix * 2 + c) * ints.length + ie)
      ix < cf.nX ∧ c < 2 ∧ (l[ceFin.val]'ceFin.isLt).1 ≠ (l[ceFin.val]'ceFin.isLt).2.1 ∧
      ie < ints.length ∧
      ∃ hr : r < allA.length,
        allA[r]'hr = (canonRestArcPairEquivOf cf n L' hn Dg hd hL b Rz' ι (.inl m)).1 := by
  intro l nE N0 cE hE p ints allA P t ei c ix
  let Rd := restData n L' hn Dg cf.G ⟨hd, hL⟩
  let NR := deg4_matrix_net Rd.Dg Rd.d_pos
  let cND := restTieNonDemEquiv Rd b Rz' cf.eX
  let cΓ := restTieGrpEquiv' Rd cf.eX
  let cA2 := substArcEquiv (N := NR) cND cΓ
  have hNR_card : Fintype.card NR.E = nE := restToLane_nE_eq cf n L' hn Dg hd hL
  have hE0 : 0 < nE := (Fintype.card_pos_iff.mpr N0.nonemptyE).trans_eq hE.symm
  have ht0 : t < cf.nX * P * 2 * Fintype.card NR.E :=
    Nat.sub_lt_left_of_lt_add hge a2.isLt
  have ht : t < cf.nX * P * 2 * nE := ht0.trans_eq (congrArg _ hNR_card)
  have hei : ei < nE := Nat.mod_lt _ hE0
  have hγi : t / nE < cf.nX * P * 2 := Nat.div_lt_of_lt_mul (ht.trans_eq (Nat.mul_comm _ _))
  have hc : c < 2 := Nat.mod_lt _ (by decide)
  have hq2 : t / nE / 2 < cf.nX * P := Nat.div_lt_of_lt_mul (hγi.trans_eq (Nat.mul_comm _ _))
  have hig : (t / nE / 2) % P < P := Nat.mod_lt _ (Nat.two_pow_pos L')
  have hix : ix < cf.nX := Nat.div_lt_of_lt_mul (hq2.trans_eq (Nat.mul_comm _ _))
  let bc : Bool := fin2BoolEquiv ⟨c, hc⟩
  let γ : Rd.TieGrp := (bc, (cf.eX ⟨ix, hix⟩, (finVecEquiv L').symm ⟨(t / nE / 2) % P, hig⟩))
  have hγ_symm : (cΓ.symm γ).val = t / nE := by
    have h0 : (cΓ.symm γ).val =
        ((cf.eX.symm (cf.eX ⟨ix, hix⟩)).val * P +
          (finVecEquiv L' ((finVecEquiv L').symm ⟨(t / nE / 2) % P, hig⟩)).val) * 2 +
          (fin2BoolEquiv.symm bc).val := rfl
    dsimp only [bc] at h0
    rw [cf.eX.symm_apply_apply, (finVecEquiv L').apply_symm_apply,
      fin2BoolEquiv.symm_apply_apply] at h0
    refine h0.trans ?_
    change (t / nE / 2 / P * P + (t / nE / 2) % P) * 2 + (t / nE) % 2 = t / nE
    rw [Nat.div_add_mod', Nat.div_add_mod']
  have heiR : ei < Fintype.card NR.E := hei.trans_eq hNR_card.symm
  let eR : NR.E := (eIdx NR).symm ⟨ei, heiR⟩
  have hsym : (cA2.symm (.inr ⟨γ, eR⟩)).val = a2.val := by
    refine (substArcEquiv_symm_inr (N := NR) cND cΓ γ eR).trans ?_
    rw [hγ_symm, (eIdx NR).apply_symm_apply]
    have hmul : t / nE * Fintype.card NR.E = t / nE * nE := congrArg (t / nE * ·) hNR_card
    refine (congrArg (fun z => cf.nX * cf.G.d * P + z + t % nE) hmul).trans ?_
    rw [Nat.add_assoc, Nat.div_add_mod']; exact Nat.add_sub_of_le hge
  have hcA2 : cA2 a2 = .inr ⟨γ, eR⟩ :=
    (congrArg cA2 (Fin.ext hsym.symm)).trans (cA2.apply_symm_apply (.inr ⟨γ, eR⟩))
  have hm_eq : m.1 = .inr ⟨γ, eR⟩ := hm.trans hcA2
  rcases m with ⟨mv, mh⟩
  dsimp only at hm_eq
  subst hm_eq
  have heR_ne : eR.1.1 ≠ eR.1.2.1 := fun h =>
    mh (congrArg (fun v : Fin Rd.G.d => (((γ.2.1, v), γ.2.2) : Rd.NPos)) h)
  let e0 : N0.E := (eIdx N0).symm (Fin.cast hE ⟨ei, hei⟩)
  obtain ⟨hv1, hv2, hv3⟩ := rp_deg4_eIdx_symm_val hd.symm Dg (two_pow_pos_nat n) Rd.d_pos
    ei heiR (hei.trans_eq hE)
  let ceFin := cE.symm e0
  have hlce : l[ceFin.val]'ceFin.isLt = e0.1 :=
    congrArg Subtype.val (cE.apply_symm_apply e0)
  have hl_ne : (l[ceFin.val]'ceFin.isLt).1 ≠ (l[ceFin.val]'ceFin.isLt).2.1 := by
    rw [hlce]
    intro heq
    exact heR_ne (Fin.ext (hv1.trans ((congrArg Fin.val heq).trans hv2.symm)))
  have hpt : p (l[ceFin.val]'ceFin.isLt) = true := decide_eq_true hl_ne
  obtain ⟨hie_f, hget_f⟩ := rp_filter_take_getElem l p ceFin.val ceFin.isLt hpt
  have hfilt : ints.map Subtype.val = l.filter p := rp_allRefIntEdges_eq_filter n hn Dg
  have hflen : ints.length = (l.filter p).length := by
    have := congrArg List.length hfilt; rwa [List.length_map] at this
  let ie := ((l.take ceFin.val).filter p).length
  have hie : ie < ints.length := hie_f.trans_eq hflen.symm
  have hint_val : (ints[ie]'hie).1 = e0.1 := by
    have hg : (ints.map Subtype.val)[ie]? = (l.filter p)[ie]? :=
      congrArg (fun xs : List (Fin (2 ^ n) × Fin (2 ^ n) × Fin 4) => xs[ie]?) hfilt
    have hl : (ints.map Subtype.val)[ie]? = some (ints[ie]'hie).1 := by
      rw [List.getElem?_eq_getElem (by rw [List.length_map]; exact hie), List.getElem_map]
    have hr' : (l.filter p)[ie]? = some (l[ceFin.val]'ceFin.isLt) :=
      (List.getElem?_eq_getElem hie_f).trans (congrArg some hget_f)
    exact (Option.some.inj (hl.symm.trans (hg.trans hr'))).trans hlce
  have hI0 : 0 < ints.length := lt_of_le_of_lt (Nat.zero_le _) hie
  let s := (ix * 2 + c) * ints.length + ie
  have hs_lt : s < cf.nX * 2 * ints.length :=
    rp_mul_add_lt (rp_mul_add_lt hix hc) hie
  obtain ⟨hlen, _, hseg2, _⟩ := rp_canonRArcList_segs cf n hn Dg hd
  have hr : cf.nX * 2 ^ n + s < allA.length := by
    rw [hlen]; exact lt_of_lt_of_le (Nat.add_lt_add_left hs_lt _) (Nat.le_add_right _ _)
  have hs_div : s / ints.length = ix * 2 + c := by
    dsimp only [s]
    rw [Nat.mul_comm, Nat.mul_add_div hI0, Nat.div_eq_of_lt hie, Nat.add_zero]
  have hs_mod : s % ints.length = ie := by
    dsimp only [s]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hie]
  have hq_div : (ix * 2 + c) / 2 = ix := by
    rw [Nat.mul_comm, Nat.mul_add_div (by decide : 0 < 2), Nat.div_eq_of_lt hc, Nat.add_zero]
  have hq_mod : (ix * 2 + c) % 2 = c := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc]
  have hck : RestorationData.copyIdx bc = ⟨c, hc⟩ := by
    dsimp only [bc, RestorationData.copyIdx, fin2BoolEquiv, Equiv.coe_fn_mk]
    rcases Nat.mod_two_eq_zero_or_one (t / nE) with h0 | h1
    · apply Fin.ext; simp [c, h0]
    · apply Fin.ext; simp [c, h1]
  refine ⟨hei, hix, hc, hl_ne, hie, hr, ?_⟩
  have hsg := Option.some.inj ((List.getElem?_eq_getElem hr).symm.trans (hseg2 s hs_lt))
  rw [hsg]
  dsimp only [canonRestArcPairEquivOf, Equiv.coe_fn_mk, γ]
  congr 2
  refine Prod.ext (congrArg cf.eX (Fin.ext (by dsimp only; rw [hs_div, hq_div])))
    (Prod.ext (Fin.ext (by dsimp only; rw [hs_div, hq_mod, hck])) (Subtype.ext ?_))
  have hget_ie : (ints[s % ints.length]'(Nat.mod_lt _ hI0)).1 = e0.1 := by
    simp only [hs_mod]; exact hint_val
  rw [hget_ie]
  exact Prod.ext (Fin.ext hv1.symm) (Prod.ext (Fin.ext hv2.symm) hv3.symm)

private def RpTLDecSpec (w R A u : ℕ) (Dc : ℕ → ℕ)
    (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n) (Dg : Deg4Graph (2 ^ n))
    {numA2 numA4 : ℕ} (extL : List (Fin numA2))
    (pairOf : Fin numA4 → CanonRArc cf n hn Dg × (Fin L' → ZMod 2)) : Prop :=
  let nE := (deg4SupEdgesList Dg).length
  let nI := (allRefIntEdges n hn Dg).length
  let allA := canonRArcList cf n hn Dg
  ∀ (e : Fin numA4) (w0 om0 : ℕ → ℕ) (eCP ceP a3P : ℕ),
    (∀ a, w0 a < 2 ^ w) → e.val < 2 ^ (w - 1) → numA2 < 2 ^ (w - 1) →
    2 * 2 ^ L' ≤ 2 ^ w → 0 < nE → 2 * nE ≤ 2 ^ w → nI < 2 ^ (w - 1) →
    cf.nX * 2 ^ n * 64 < 2 ^ w → cf.nX * 2 ^ n + cf.nX * 2 * nI < 2 ^ w →
    300 ≤ eCP → eCP + nE ≤ 2 ^ w → 300 ≤ ceP → ceP + nE ≤ 2 ^ w →
    300 ≤ a3P → a3P + extL.length ≤ 2 ^ w →
    w0 dvI = e.val → w0 dvVBnd = extL.length → w0 dvWorkH = 2 ^ L' →
    w0 dvTmpD = cf.nX * cf.G.d * 2 ^ L' → w0 dvTmpC = nE → w0 dvTmpA = nI →
    w0 dvAux2 = cf.nX * 2 ^ n → w0 dvAux4 = cf.nX * 2 ^ n + cf.nX * 2 * nI →
    w0 dvE = eCP → w0 dvAux0 = ceP → w0 dvAux1 = a3P →
    (let N0 := deg4_matrix_net Dg (two_pow_pos_nat n)
     let cE := deg4EdgeEquiv Dg (two_pow_pos_nat n)
     let hEc : nE = Fintype.card N0.E := (Fintype.card_fin _).symm.trans (Fintype.card_congr cE)
     ∀ ei (h : ei < nE),
       w0 (eCP + ei) = (cE.symm ((eIdx N0).symm (Fin.cast hEc ⟨ei, h⟩))).val) →
    (∀ ce (h : ce < nE),
      ((deg4SupEdgesList Dg)[ce]'h).1 ≠ ((deg4SupEdgesList Dg)[ce]'h).2.1 →
      w0 (ceP + ce) = (((deg4SupEdgesList Dg).take ce).filter
        (fun a => decide (a.1 ≠ a.2.1))).length) →
    (∀ j (hj : j < extL.length), w0 (a3P + j) = (extL[j]'hj).val) →
    RpLin w R A u Dc restToLaneDecodeR w0 om0 612 2270 (fun w' =>
      (∃ hr : w' dvTmp1 < allA.length, allA[w' dvTmp1]'hr = (pairOf e).1) ∧
      ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4] → w' x = w0 x)

private lemma rp_eval_restToLaneDecodeR {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n) (Dg : Deg4Graph (2 ^ n))
    (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L') (b : cf.G.Arc → ℕ) {H' C₀ : ℝ}
    (Rz' : (a : (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos).I → ℕ) →
      OuterWireRealization (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos) a H' C₀)
    (ι : (restData n L' hn Dg cf.G ⟨hd, hL⟩).TieIdx (RestorationData.zeroSt _ b) Rz') :
    let Rd := restData n L' hn Dg cf.G ⟨hd, hL⟩
    let sh4 := canonRestPadShapeOf cf n L' hn Dg hd hL b Rz' ι
    let numV := cf.nX * Rd.G.d * 2 ^ Rd.L'
    let numA2 := cf.nX * Rd.G.d * 2 ^ Rd.L' + cf.nX * 2 ^ Rd.L' * 2 *
      Fintype.card (deg4_matrix_net Rd.Dg Rd.d_pos).E
    let cV : Fin numV ≃ Rd.NPos := restNPosEquiv Rd cf.eX
    let cA2 : Fin numA2 ≃ (Rd.shSubst b Rz' ι).Arc :=
      substArcEquiv (N := deg4_matrix_net Rd.Dg Rd.d_pos)
        (restTieNonDemEquiv Rd b Rz' cf.eX) (restTieGrpEquiv' Rd cf.eX)
    let cA3 := mergeExtArcEquiv (sh := Rd.shSubst b Rz' ι) cA2 cV _root_.id
    let extL := mergeExtArcList
      (fun a => (cV.symm (_root_.id ((Rd.shSubst b Rz' ι).src (cA2 a)))).val)
      (fun a => (cV.symm (_root_.id ((Rd.shSubst b Rz' ι).dst (cA2 a)))).val) numA2
    let numA4 := extL.length + cf.nX * (refRestData n hn Dg).padM * 2 * 2 ^ L'
    let cA4 : Fin numA4 ≃ sh4.Arc := padZeroArcEquiv cA3 (restPadArcEquiv cf n L' hn Dg)
    RpTLDecSpec w R A u Dc cf n L' hn Dg extL
      (fun e => canonRestArcPairEquivOf cf n L' hn Dg hd hL b Rz' ι (cA4 e)) := by
  intro Rd sh4 numV numA2 cV cA2 cA3 extL numA4 cA4
  dsimp only [RpTLDecSpec]
  rintro ⟨e, he⟩ wm om eCP ceP a3P hwm heh hA2h hP2 hE0 hE2 hIh hRw hL12w
    h300e hew h300c hcw h300a haw hI hA3 hP hV hE hnI hNX' hL12 heCP hceP ha3P
    hmEC hmCE hmA3
  dsimp only at heh hI
  let allA := canonRArcList cf n hn Dg
  have hP0 : 0 < 2 ^ L' := Nat.two_pow_pos L'
  have hallLen : allA.length = cf.nX * 2 ^ n * 64 := rp_canonRArcList_len_64 cf n hn Dg hd
  dsimp only [restToLaneDecodeR]
  refine rp_if_ult hw dvI dvVBnd rfl rfl hwm hI hA3
    (fun hge wa hwa hfa => ?_) (fun hlt wa hwa hfa => ?_)
  · have hz : e - extL.length < cf.nX * (refRestData n hn Dg).padM * 2 * 2 ^ L' :=
      Nat.sub_lt_left_of_lt_add hge he
    have hzh : e - extL.length < 2 ^ (w - 1) := lt_of_le_of_lt (Nat.sub_le _ _) heh
    obtain ⟨hr, hreq⟩ := rp_decodeR_pad cf n L' hn Dg hd ⟨e - extL.length, hz⟩
    have hrw : cf.nX * 2 ^ n + cf.nX * 2 * (allRefIntEdges n hn Dg).length +
        (e - extL.length) / 2 ^ L' < 2 ^ w := lt_trans (hr.trans_eq hallLen) hRw
    dsimp only [mSeqList]
    refine rp_bind hw hwa (rp_a_sub_v hw dvTmp1 dvI dvVBnd rfl rfl hwa
      ((hfa _ (by decide)).trans hI) ((hfa _ (by decide)).trans hA3) hge) ?_
    rintro w1 hw1 ⟨v1, f1⟩
    refine rp_bind hw hw1 (rp_a_div_v hw dvTmp1 dvTmp1 dvWorkH rfl rfl hw1 v1
      (rp_fr f1 rfl ((hfa _ (by decide)).trans hP)) hzh hP0 hP2) ?_
    rintro w2 hw2 ⟨v2, f2⟩
    refine rp_post (rp_a_add_v hw dvTmp1 dvAux4 dvTmp1 rfl rfl hw2
      (rp_fr f2 rfl (rp_fr f1 rfl ((hfa _ (by decide)).trans hL12))) v2 hrw)
      fun w3 _ ⟨v3, f3⟩ => ?_
    have hc4 : cA4 ⟨e, he⟩ =
        Sum.inr (α := ((Rd.shSubst b Rz' ι).mergeShape _root_.id).Arc)
          (restPadArcEquiv cf n L' hn Dg ⟨e - extL.length, hz⟩) := by
      have hfin : (⟨e, he⟩ : Fin (extL.length + _)) =
          ⟨extL.length + (e - extL.length), Nat.add_lt_add_left hz _⟩ :=
        Fin.ext (Nat.add_sub_of_le hge).symm
      exact (congrArg cA4 hfin).trans
        (padZeroArcEquiv_apply_ge cA3 (restPadArcEquiv cf n L' hn Dg) ⟨e - extL.length, hz⟩)
    refine ⟨⟨lt_of_eq_of_lt v3 hr, ?_⟩, fun x hx hn' =>
      (f3 x hx (rp_ne_mem hn' rfl)).trans ((f2 x hx (rp_ne_mem hn' rfl)).trans
        ((f1 x hx (rp_ne_mem hn' rfl)).trans (hfa x hx)))⟩
    simp only [v3, hc4]; exact hreq
  · let a2 := extL[e]'hlt
    have ha2h : a2.val < 2 ^ (w - 1) := lt_trans a2.isLt hA2h
    have hae_w : a3P + e < 2 ^ w := lt_of_lt_of_le (Nat.add_lt_add_left hlt a3P) haw
    have hc4 : cA4 ⟨e, he⟩ =
        Sum.inl (β := CanonRestPadArc cf n L' hn Dg) (cA3 ⟨e, hlt⟩) :=
      padZeroArcEquiv_apply_lt cA3 (restPadArcEquiv cf n L' hn Dg) ⟨e, hlt⟩
    have hm_val : (cA3 ⟨e, hlt⟩).1 = cA2 a2 :=
      (mergeExtArcEquiv_apply_symm (sh := Rd.shSubst b Rz' ι) cA2 cV _root_.id ⟨e, hlt⟩).symm
    dsimp only [mSeqList]
    refine rp_bind hw hwa (rp_a_load_add_v hw dvTmp2 dvAux1 dvI rfl rfl hwa
      ((hfa _ (by decide)).trans ha3P) ((hfa _ (by decide)).trans hI)
      (rp_ge32 h300a) hae_w
      ((hfa _ (rp_ge32 (rp_ge_add h300a e))).trans (hmA3 e hlt))) ?_
    rintro w1 hw1 ⟨v1, f1⟩
    refine rp_if_ult hw dvTmp2 dvTmpD rfl rfl hw1 v1
      (rp_fr f1 rfl ((hfa _ (by decide)).trans hV))
      (fun hge2 wb hwb hfb => ?_) (fun hlt2 wb hwb hfb => ?_)
    · have hbs : ∀ s val, rpFrB s dvTmp2 = true → wm s = val → wb s = val := fun s val hfr hv =>
        (hfb s (of_decide_eq_true hfr).1).trans
          (rp_fr f1 hfr ((hfa s (of_decide_eq_true hfr).1).trans hv))
      have hbm : ∀ y, 300 ≤ y → wb y = wm y := fun y hy =>
        (hfb y (rp_ge32 hy)).trans (rp_fr_ge f1 rfl hy (hfa y (rp_ge32 hy)))
      obtain ⟨hei, hix, hc, hl_ne, hie, hr, hreq⟩ :=
        rp_decodeR_sup cf n L' hn Dg hd hL b Rz' ι a2 hge2 (cA3 ⟨e, hlt⟩) hm_val
      refine rp_bind hw hwb (rp_eval_restToLaneDecSupA hw hwb hge2 ha2h hE0 hE2 hP0 hP2
        ((hfb _ (by decide)).trans v1) (hbs _ _ rfl hV) (hbs _ _ rfl hE) (hbs _ _ rfl hP)) ?_
      rintro w2 hw2 ⟨u2ei, u2c, u2ix, f2⟩
      have h2m : ∀ y, 300 ≤ y → w2 y = wm y := fun y hy =>
        (f2 y (rp_ge32 hy) (rp_not_mem_300 rfl hy)).trans (hbm y hy)
      let N0 := deg4_matrix_net Dg (two_pow_pos_nat n)
      let cE := deg4EdgeEquiv Dg (two_pow_pos_nat n)
      let hEc : (deg4SupEdgesList Dg).length = Fintype.card N0.E :=
        (Fintype.card_fin _).symm.trans (Fintype.card_congr cE)
      let ceFin := cE.symm ((eIdx N0).symm (Fin.cast hEc ⟨_, hei⟩))
      have hSupB := rp_eval_restToLaneDecSupB (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
        hw hw2 hix hc hei ceFin.isLt hie hIh hL12w
        h300e hew h300c hcw u2ix u2ei u2c
        (rp_fr_clob f2 rfl rfl (hbs _ _ rfl heCP))
        (rp_fr_clob f2 rfl rfl (hbs _ _ rfl hceP))
        (rp_fr_clob f2 rfl rfl (hbs _ _ rfl hnI))
        (rp_fr_clob f2 rfl rfl (hbs _ _ rfl hNX'))
        ((h2m _ (rp_ge_add h300e _)).trans (hmEC _ hei))
        ((h2m _ (rp_ge_add h300c _)).trans (hmCE ceFin.val ceFin.isLt hl_ne))
      refine rp_post hSupB ?_
      rintro w3 _ ⟨v3, f3⟩
      refine ⟨⟨lt_of_eq_of_lt v3 hr, ?_⟩, fun x hx hn' =>
        (f3 x hx (rp_not_mem_sub hn' rfl)).trans
          ((f2 x hx (rp_not_mem_sub hn' rfl)).trans
            ((hfb x hx).trans ((f1 x hx (rp_ne_mem hn' rfl)).trans (hfa x hx))))⟩
      simp only [v3, hc4]; exact hreq
    · obtain ⟨hr, hreq⟩ :=
        rp_decodeR_ext cf n L' hn Dg hd hL b Rz' ι a2 hlt2 (cA3 ⟨e, hlt⟩) hm_val
      refine rp_post (rp_a_div_v hw dvTmp1 dvTmp2 dvWorkH rfl rfl hwb
        ((hfb _ (by decide)).trans v1)
        ((hfb _ (by decide)).trans (rp_fr f1 rfl ((hfa _ (by decide)).trans hP)))
        ha2h hP0 hP2) fun w2 _ ⟨v2, f2⟩ => ?_
      refine ⟨⟨lt_of_eq_of_lt v2 hr, ?_⟩, fun x hx hn' =>
        (f2 x hx (rp_ne_mem hn' rfl)).trans
          ((hfb x hx).trans ((f1 x hx (rp_ne_mem hn' rfl)).trans (hfa x hx)))⟩
      simp only [v2, hc4]; exact hreq

private lemma rp_atl_step_bounds {wdP atlP rsP s4AT numV numA4 nR e r B : ℕ}
    (he : e < numA4) (hr : r < nR)
    (hWA : wdP + 64 * numV ≤ atlP) (hAR : atlP + 4 * numA4 ≤ rsP)
    (hrsw : rsP + 2 * nR ≤ B) (hs4_le : s4AT + 3 * numA4 ≤ wdP) :
    rsP + 2 * r + 1 < B ∧ s4AT + 3 * e + 2 < B ∧ atlP + 4 * e + 3 < B ∧
      s4AT + 3 * e < wdP ∧ s4AT + 3 * e + 1 < wdP ∧ s4AT + 3 * e + 2 < wdP := by omega

private lemma rp_atl_prev_disj {wdP atlP numV e' e sp' os' sp os d : ℕ}
    (he : e' < e) (hd : d < 4) (hsp' : sp' < numV) (hos' : os' < 64)
    (hsp : sp < numV) (hos : os < 64) (hWA : wdP + 64 * numV ≤ atlP)
    (hne : sp' * 64 + os' ≠ sp * 64 + os) :
    (atlP + 4 * e' + d < atlP + 4 * e ∨ atlP + 4 * e + 4 ≤ atlP + 4 * e' + d) ∧
      atlP + 4 * e' + d ≠ wdP + (sp * 64 + os) ∧
      (wdP + (sp' * 64 + os') < atlP + 4 * e ∨
        atlP + 4 * e + 4 ≤ wdP + (sp' * 64 + os')) ∧
      wdP + (sp' * 64 + os') ≠ wdP + (sp * 64 + os) := by omega

private lemma rp_atl_frame_out {wdP atlP numV numA4 e sp os x : ℕ}
    (he : e < numA4) (hsp : sp < numV) (hos : os < 64)
    (r1 : x < wdP ∨ wdP + 64 * numV ≤ x) (r2 : x < atlP ∨ atlP + 4 * numA4 ≤ x) :
    (x < atlP + 4 * e ∨ atlP + 4 * e + 4 ≤ x) ∧ x ≠ wdP + (sp * 64 + os) := by omega

private def rpATLClobs : List ℕ :=
  [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6]

private lemma rp_canonRest_arc_ends (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L')
    (b : cf.G.Arc → ℕ) {H' C₀ : ℝ}
    (Rz' : (a : (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos).I → ℕ) →
      OuterWireRealization (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos) a H' C₀)
    (ι : (restData n L' hn Dg cf.G ⟨hd, hL⟩).TieIdx (RestorationData.zeroSt _ b) Rz')
    (x : (canonRestPadShapeOf cf n L' hn Dg hd hL b Rz' ι).Arc) :
    let Rd := restData n L' hn Dg cf.G ⟨hd, hL⟩
    let sh4 := canonRestPadShapeOf cf n L' hn Dg hd hL b Rz' ι
    let cf' := canonRestCfg cf n L' hn Dg hd hL
    let f := canonRestArcEquivOf cf n L' hn Dg hd hL b Rz' ι x
    ((restNPosEquiv Rd cf.eX).symm (sh4.src x)).val =
      ((canonPosEquiv cf').symm (cf'.G.arcSrc f)).val ∧
    ((restNPosEquiv Rd cf.eX).symm (sh4.dst x)).val =
      ((canonPosEquiv cf').symm (cf'.G.arcDst f)).val := by
  intro Rd sh4 cf' f
  exact ⟨(rp_canonRest_pos_val cf n L' hn Dg hd hL (sh4.src x)).symm.trans
      (congrArg (fun p => ((canonPosEquiv cf').symm p).val)
        (canonRestArcEquivOf_src cf n L' hn Dg hd hL b Rz' ι x).symm),
    (rp_canonRest_pos_val cf n L' hn Dg hd hL (sh4.dst x)).symm.trans
      (congrArg (fun p => ((canonPosEquiv cf').symm p).val)
        (canonRestArcEquivOf_dst cf n L' hn Dg hd hL b Rz' ι x).symm)⟩

private lemma rp_canonRest_arc_slots_eq (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L')
    (p : CanonRArc cf n hn Dg × (Fin L' → ZMod 2))
    {r : ℕ} (hr : r < (canonRArcList cf n hn Dg).length)
    (hreq : (canonRArcList cf n hn Dg)[r]'hr = p.1) :
    letI := Classical.decEq (CanonRArc cf n hn Dg)
    let allA := canonRArcList cf n hn Dg
    let outNum := listNumOfFilter allA (canonRArcList_nodup cf n hn Dg)
      (canonRArcList_mem cf n hn Dg) (canonRSrc cf n hn Dg hd) (canonRSrc_card cf n hn Dg hd)
    let inNum := listNumOfFilter allA (canonRArcList_nodup cf n hn Dg)
      (canonRArcList_mem cf n hn Dg) (canonRDst cf n hn Dg hd) (canonRDst_card cf n hn Dg hd)
    let f := canonNewArcEquiv cf n L' hn Dg hd hL p
    (outNum _ ⟨allA[r]'hr, rfl⟩).val = f.1.2.val ∧
    (inNum _ ⟨allA[r]'hr, rfl⟩).val = ((canonNewGraph cf n L' hn Dg hd hL).inSlot f.1).val := by
  let := Classical.decEq (CanonRArc cf n hn Dg)
  intro allA outNum inNum f
  obtain ⟨h0, h1⟩ := rp_canonNewArc_slots cf n L' hn Dg hd hL p
  exact ⟨(congrArg (fun a => (outNum (canonRSrc cf n hn Dg hd a) ⟨a, rfl⟩).val) hreq).trans h0.symm,
    (congrArg (fun a => (inNum (canonRDst cf n hn Dg hd a) ⟨a, rfl⟩).val) hreq).trans h1.symm⟩

private lemma rp_canonRest_arc_key_inj (cf' : CanonCfg) (hd' : cf'.G.d = 64)
    {f1 f2 : cf'.G.Arc}
    (h : ((canonPosEquiv cf').symm (cf'.G.arcSrc f1)).val * 64 + f1.1.2.val =
      ((canonPosEquiv cf').symm (cf'.G.arcSrc f2)).val * 64 + f2.1.2.val) :
    f1 = f2 := by
  obtain ⟨h1, h2⟩ := rp_mul64_inj (f1.1.2.isLt.trans_eq hd') (f2.1.2.isLt.trans_eq hd') h
  have hsrc : cf'.G.arcSrc f1 = cf'.G.arcSrc f2 :=
    (canonPosEquiv cf').symm.injective (Fin.ext h1)
  have hx : f1.1.1 = f2.1.1 := congrArg (fun p : cf'.G.Pos => p.1) hsrc
  have hg : f1.2 = f2.2 := congrArg (fun p : cf'.G.Pos => p.2) hsrc
  exact Prod.ext (Prod.ext hx (Fin.ext h2)) hg

private lemma rp_eval_restToLaneATLLoop {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    {numV numA4 nR s4AT wdP atlP rsP : ℕ}
    (spOf dpOf osOf isOf wdOf : Fin numA4 → ℕ)
    (hsp_lt : ∀ e, spOf e < numV) (hos_lt : ∀ e, osOf e < 64)
    (hInj : ∀ e1 e2, spOf e1 * 64 + osOf e1 = spOf e2 * 64 + osOf e2 → e1 = e2)
    (h300s4 : 300 ≤ s4AT) (hs4_le : s4AT + 3 * numA4 ≤ wdP)
    (h300w : 300 ≤ wdP) (hWA : wdP + 64 * numV ≤ atlP)
    (hAR : atlP + 4 * numA4 ≤ rsP) (hrsw : rsP + 2 * nR ≤ 2 ^ w)
    (hA4 : wm dvTmpF = numA4) (hRS : wm dvP3 = rsP) (hS4 : wm dvV = s4AT)
    (hWD : wm dvP0 = wdP) (hATL : wm dvWorkB = atlP)
    (hmS4 : ∀ e : Fin numA4,
      wm (s4AT + 3 * e.val) = spOf e ∧
      wm (s4AT + 3 * e.val + 1) = dpOf e ∧
      wm (s4AT + 3 * e.val + 2) = wdOf e)
    (hDec : ∀ (e : Fin numA4) (w0 om0 : ℕ → ℕ),
      (∀ a, w0 a < 2 ^ w) → w0 dvI = e.val →
      (∀ s, rpSlotB s = true → rpNotInB s rpATLClobs = true → w0 s = wm s) →
      (∀ y, 300 ≤ y → y < wdP → w0 y = wm y) →
      (∀ y, rsP ≤ y → w0 y = wm y) →
      RpLin w R A u Dc restToLaneDecodeR w0 om0 612 2270 (fun w' =>
        (w' dvTmp1 < nR ∧
          wm (rsP + 2 * w' dvTmp1) = osOf e ∧
          wm (rsP + 2 * w' dvTmp1 + 1) = isOf e) ∧
        ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4] → w' x = w0 x)) :
    RpRuns w R A u Dc (hForRange dvI dvIBnd (eC 0) (eV dvTmpF) restToLaneATLBody) wm om
      (150 + numA4 * (876 * w + 4400 + 180)) (fun w' =>
        (∀ e : Fin numA4,
          w' (atlP + 4 * e.val) = spOf e ∧
          w' (atlP + 4 * e.val + 1) = osOf e ∧
          w' (atlP + 4 * e.val + 2) = dpOf e ∧
          w' (atlP + 4 * e.val + 3) = isOf e ∧
          w' (wdP + (spOf e * 64 + osOf e)) = wdOf e) ∧
        ∀ x, 32 ≤ x → x ∉ rpATLClobs →
          (x < wdP ∨ wdP + 64 * numV ≤ x) →
          (x < atlP ∨ atlP + 4 * numA4 ≤ x) → w' x = wm x) := by
  have hw_le_a : wdP ≤ atlP := le_trans (Nat.le_add_right _ _) hWA
  have ha_le_r : atlP ≤ rsP := le_trans (Nat.le_add_right _ _) hAR
  have h300atl : 300 ≤ atlP := le_trans h300w hw_le_a
  have h300rs : 300 ≤ rsP := le_trans h300atl ha_le_r
  have hwe_le_r : wdP + 64 * numV ≤ rsP := le_trans hWA ha_le_r
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun m wk =>
    (∀ e : Fin numA4, e.val < m →
      wk (atlP + 4 * e.val) = spOf e ∧
      wk (atlP + 4 * e.val + 1) = osOf e ∧
      wk (atlP + 4 * e.val + 2) = dpOf e ∧
      wk (atlP + 4 * e.val + 3) = isOf e ∧
      wk (wdP + (spOf e * 64 + osOf e)) = wdOf e) ∧
    ∀ x, 32 ≤ x → x ∉ rpATLClobs →
      (x < wdP ∨ wdP + 64 * numV ≤ x) →
      (x < atlP ∨ atlP + 4 * numA4 ≤ x) → wk x = wm x
  refine rp_post_r (rp_for0_v hw dvI dvIBnd dvTmpF (stepCost := 876 * w + 4400)
    rfl rfl rfl (by decide) (by decide) restToLaneATLBody_nso hwm hA4 Inv ?_ ?_ ?_)
    (fun w' _ ⟨ha, hf⟩ => ⟨fun e => ha e e.isLt, hf⟩)
  · intro m wa wb heq ⟨ha, hf⟩
    have hp := fun {y} (hy : 300 ≤ y) => rp_heq_hp (i := dvI) (b := dvIBnd) rfl rfl heq hy
    refine ⟨fun e hem => ?_, fun x hx hn' r1 r2 =>
      (heq x hx (rp_ne_mem hn' rfl) (rp_ne_mem hn' rfl)).symm.trans (hf x hx hn' r1 r2)⟩
    obtain ⟨q0, q1, q2, q3, q4⟩ := ha e hem
    exact ⟨(hp (rp_ge_add h300atl _)).trans q0,
      (hp (rp_ge_add (rp_ge_add h300atl _) 1)).trans q1,
      (hp (rp_ge_add (rp_ge_add h300atl _) 2)).trans q2,
      (hp (rp_ge_add (rp_ge_add h300atl _) 3)).trans q3,
      (hp (rp_ge_add h300w _)).trans q4⟩
  · exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ _ => rfl⟩
  · intro e w0 om0 he ⟨ha, hf⟩ hei heb hw0
    have h0sl : ∀ s, rpSlotB s = true → rpNotInB s rpATLClobs = true → w0 s = wm s :=
      fun s hs hn' => hf s (of_decide_eq_true hs).1 (rp_not_in hn')
        (Or.inl (rp_lt_300 hs h300w)) (Or.inl (rp_lt_300 hs h300atl))
    have h0lo : ∀ y, 300 ≤ y → y < wdP → w0 y = wm y := fun y hy hlt =>
      hf y (rp_ge32 hy) (rp_not_mem_300 rfl hy) (Or.inl hlt)
        (Or.inl (lt_of_lt_of_le hlt hw_le_a))
    have h0hi : ∀ y, rsP ≤ y → w0 y = wm y := fun y hy => by
      have h3 : 300 ≤ y := le_trans h300rs hy
      exact hf y (rp_ge32 h3) (rp_not_mem_300 rfl h3)
        (Or.inr (le_trans hwe_le_r hy)) (Or.inr (le_trans hAR hy))
    dsimp only [restToLaneATLBody, mSeqList]
    refine rp_of_lin ?_
    refine rp_bind hw hw0 (hDec ⟨e, he⟩ w0 om0 hw0 hei h0sl h0lo h0hi) ?_
    rintro s1 hs1 ⟨⟨hrnR, hos_eq, his_eq⟩, g1⟩
    obtain ⟨hrw, hsw, haw_e, hs0l, hs1l, hs2l⟩ :=
      rp_atl_step_bounds he hrnR hWA hAR hrsw hs4_le
    have h1m : ∀ y, 300 ≤ y → s1 y = w0 y := fun y hy =>
      g1 y (rp_ge32 hy) (rp_not_mem_300 rfl hy)
    obtain ⟨ms0, ms1, ms2⟩ := hmS4 ⟨e, he⟩
    refine rp_bind hw hs1 (rp_eval_restToLaneLoadATL hw hs1 h300rs hrw h300s4 hsw
      (rp_fr_clob g1 rfl rfl hei) rfl
      (rp_fr_clob g1 rfl rfl ((h0sl _ rfl rfl).trans hRS))
      (rp_fr_clob g1 rfl rfl ((h0sl _ rfl rfl).trans hS4))
      ((h1m _ (rp_ge_add h300rs _)).trans ((h0hi _ (Nat.le_add_right _ _)).trans hos_eq))
      ((h1m _ (rp_ge_add (rp_ge_add h300rs _) 1)).trans
        ((h0hi _ (rp_ge_add (Nat.le_add_right _ _) 1)).trans his_eq))
      ((h1m _ (rp_ge_add h300s4 _)).trans ((h0lo _ (rp_ge_add h300s4 _) hs0l).trans ms0))
      ((h1m _ (rp_ge_add (rp_ge_add h300s4 _) 1)).trans
        ((h0lo _ (rp_ge_add (rp_ge_add h300s4 _) 1) hs1l).trans ms1))
      ((h1m _ (rp_ge_add (rp_ge_add h300s4 _) 2)).trans
        ((h0lo _ (rp_ge_add (rp_ge_add h300s4 _) 2) hs2l).trans ms2))) ?_
    rintro s2 hs2 ⟨u2os, u2is, u2sp, u2dp, u2wd, g2⟩
    refine rp_post (rp_eval_restToLaneStoreATL hw hs2 (hsp_lt ⟨e, he⟩) (hos_lt ⟨e, he⟩)
      h300w hWA haw_e
      (rp_fr_clob g2 rfl rfl (rp_fr_clob g1 rfl rfl hei))
      (rp_fr_clob g2 rfl rfl (rp_fr_clob g1 rfl rfl ((h0sl _ rfl rfl).trans hATL)))
      (rp_fr_clob g2 rfl rfl (rp_fr_clob g1 rfl rfl ((h0sl _ rfl rfl).trans hWD)))
      u2os u2is u2sp u2dp u2wd)
      fun s3 _ ⟨u30, u31, u32, u33, u3w, g3⟩ => ?_
    have h3fr : ∀ x, 32 ≤ x →
        x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6] →
        (x < atlP + 4 * e ∨ atlP + 4 * e + 4 ≤ x) →
        x ≠ wdP + (spOf ⟨e, he⟩ * 64 + osOf ⟨e, he⟩) → s3 x = w0 x :=
      fun x hx hn' r1 r2 =>
        (g3 x hx (rp_ne_mem hn' rfl) r1 r2).trans
          ((g2 x hx hn').trans (g1 x hx (rp_not_mem_sub hn' rfl)))
    have hae3 := rp_ge_add h300atl (4 * e)
    have hwe3 := rp_ge_add h300w (spOf ⟨e, he⟩ * 64 + osOf ⟨e, he⟩)
    refine ⟨(h3fr dvI (by decide) (rp_not_in rfl) (Or.inl (rp_lt_300 rfl hae3))
        (rp_lt_ne_300 rfl hwe3)).trans hei,
      (h3fr dvIBnd (by decide) (rp_not_in rfl) (Or.inl (rp_lt_300 rfl hae3))
        (rp_lt_ne_300 rfl hwe3)).trans heb,
      fun e' he' => ?_, fun x hx hn' r1 r2 => ?_⟩
    · by_cases hee : e'.val = e
      · have hfeq : e' = ⟨e, he⟩ := Fin.ext hee
        subst hfeq; exact ⟨u30, u31, u32, u33, u3w⟩
      · have helt : e'.val < e := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp he') hee
        obtain ⟨q0, q1, q2, q3, q4⟩ := ha e' helt
        have hwne : spOf e' * 64 + osOf e' ≠ spOf ⟨e, he⟩ * 64 + osOf ⟨e, he⟩ :=
          fun h => hee (congrArg Fin.val (hInj e' ⟨e, he⟩ h))
        have hka : ∀ d, d < 4 → s3 (atlP + 4 * e'.val + d) = w0 (atlP + 4 * e'.val + d) :=
          fun d hd' => by
            have h3 := rp_ge_add (rp_ge_add h300atl (4 * e'.val)) d
            obtain ⟨r1, r2, _, _⟩ := rp_atl_prev_disj helt hd'
              (hsp_lt e') (hos_lt e') (hsp_lt ⟨e, he⟩) (hos_lt ⟨e, he⟩) hWA hwne
            exact h3fr _ (rp_ge32 h3) (rp_not_mem_300 rfl h3) r1 r2
        obtain ⟨_, _, rw1, rw2⟩ := rp_atl_prev_disj helt (by decide : 0 < 4)
          (hsp_lt e') (hos_lt e') (hsp_lt ⟨e, he⟩) (hos_lt ⟨e, he⟩) hWA hwne
        have hw3 := rp_ge_add h300w (spOf e' * 64 + osOf e')
        exact ⟨(hka 0 (by decide)).trans q0, (hka 1 (by decide)).trans q1,
          (hka 2 (by decide)).trans q2, (hka 3 (by decide)).trans q3,
          (h3fr _ (rp_ge32 hw3) (rp_not_mem_300 rfl hw3) rw1 rw2).trans q4⟩
    · obtain ⟨q1, q2⟩ := rp_atl_frame_out he (hsp_lt ⟨e, he⟩) (hos_lt ⟨e, he⟩) r1 r2
      exact (h3fr x hx (rp_not_mem_sub hn' rfl) q1 q2).trans (hf x hx hn' r1 r2)

private lemma rp_rs_lt {rsP nR r d : ℕ} (hr : r < nR) (hd : d ≤ 1) :
    rsP + 2 * r + d < rsP + 2 * nR := by omega

private lemma rp_tl_static_bounds
    {deg4P d4len dIdxP dilen D padM nInt nI nE s2AT numA2 hp0 nX' numV numA4 B Bh : ℕ}
    (hpow : B = 2 * Bh)
    (hd4 : 7 + D + 2 * padM + 3 * nInt ≤ d4len) (hd4_le : deg4P + d4len ≤ hp0)
    (hD2M : D ≤ 2 * padM)
    (hdi : 13 + 4 * nI + 4 * nE ≤ dilen) (hdi_le : dIdxP + dilen ≤ hp0)
    (hs2_le : s2AT + 3 * numA2 ≤ hp0)
    (hEnd : hp0 + (514 * nX' + 65 * numV + 4 * numA4 + nE + numA2) < B) :
    D < Bh ∧ padM < Bh ∧ nInt < Bh ∧ nE < Bh ∧
      nX' * 64 < Bh ∧ numA4 < Bh ∧ numA2 < Bh ∧
      nX' * 64 < B ∧ numV < B ∧
      deg4P + 6 ≤ B ∧ dIdxP + 11 ≤ B ∧
      deg4P + 7 + D + 2 * padM ≤ hp0 ∧
      deg4P + 7 + D + 2 * padM + 3 * nInt ≤ hp0 ∧
      dIdxP + 13 + 2 * nI + nE ≤ hp0 ∧
      dIdxP + 13 + 2 * nI + nE + nE ≤ hp0 ∧
      dIdxP + 13 + 4 * nI + 3 * nE + nE ≤ hp0 := by omega

private lemma rp_tl_heap_bounds {hp0 nX' numV numA2 numA4 nE B : ℕ}
    (hEnd : hp0 + (514 * nX' + 65 * numV + 4 * numA4 + nE + numA2) < B) :
    let nR := nX' * 64
    let ocP := hp0 + 6 * nR + 65 * numV + 4 * numA4
    let hp' := ocP + 2 * nX' + 2 * nR + nE + numA2
    hp' = hp0 + (514 * nX' + 65 * numV + 4 * numA4 + nE + numA2) ∧
      ocP < B ∧ hp' < B ∧
      hp0 + 6 * nR + 64 * numV + numV = hp0 + 6 * nR + 65 * numV ∧
      ocP + nX' + nX' = ocP + 2 * nX' ∧
      hp0 + 6 * nR + numV * 64 ≤ hp' ∧
      hp0 + 6 * nR + 64 * numV + numV ≤ hp' ∧
      hp0 + 6 * nR + 65 * numV + 4 * numA4 ≤ hp' := by
  dsimp only; omega

private lemma rp_tl_cost_le (nX' numV numA2 numA4 nE w : ℕ) :
    (594 * w + 4580) +
      ((150 + nX' * (0 * w + 300 + 180)) +
      ((150 + nX' * 64 * (780 * w + 5090 + 180)) +
      ((0 * w + 50) +
      ((150 + nE * (0 * w + 690 + 180)) +
      ((0 * w + 50) +
      ((150 + numA2 * (66 * w + 820 + 180)) +
      ((150 + numV * (0 * w + 150 + 180)) +
      ((150 + numA4 * (876 * w + 4400 + 180)) +
      (0 * w + 300))))))))) ≤
      restToLaneParamsCost nX' numV numA2 numA4 nE w := by
  dsimp only [restToLaneParamsCost]
  have h1 : nX' * (0 * w + 300 + 180) ≤ nX' * 500 := Nat.mul_le_mul_left _ (by omega)
  have h2 : nX' * 64 * (780 * w + 5090 + 180) ≤ nX' * (64 * (800 * w + 5500)) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have h3 : nE * (0 * w + 690 + 180) ≤ nE * 1000 := Nat.mul_le_mul_left _ (by omega)
  have h4 : numA2 * (66 * w + 820 + 180) ≤ numA2 * (100 * w + 1200) :=
    Nat.mul_le_mul_left _ (by omega)
  have h5 : numV * (0 * w + 150 + 180) ≤ numV * 400 := Nat.mul_le_mul_left _ (by omega)
  have h6 : numA4 * (876 * w + 4400 + 180) ≤ numA4 * (900 * w + 4800) :=
    Nat.mul_le_mul_left _ (by omega)
  have h12 : nX' * 500 + nX' * (64 * (800 * w + 5500)) =
      nX' * (500 + 64 * (800 * w + 5500)) := (Nat.mul_add _ _ _).symm
  omega

private lemma rp_out_mono {x a b lo hi : ℕ} (ha : a ≤ lo) (hb : hi ≤ b)
    (h : x < a ∨ b ≤ x) : x < lo ∨ hi ≤ x :=
  h.elim (fun h1 => Or.inl (lt_of_lt_of_le h1 ha)) (fun h2 => Or.inr (le_trans hb h2))

private lemma rp_tl_sub_init : rpSubB rpTLInitClobs restToLaneParamsClobs = true := rfl
private lemma rp_tl_lt300_init : rpAllLt300B rpTLInitClobs = true := rfl
private lemma rp_tl_sub_rarc :
    rpSubB (dvI :: dvIBnd :: rpRArcDecClobs) restToLaneParamsClobs = true := rfl
private lemma rp_tl_sub_atl : rpSubB rpATLClobs restToLaneParamsClobs = true := rfl
private lemma rp_tl_sub_ce :
    rpSubB [dvI, dvIBnd, dvTmp1, dvTmp2, dvAcc1] restToLaneParamsClobs = true := rfl
private lemma rp_tl_sub_a3 :
    rpSubB [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvVBnd] restToLaneParamsClobs = true := rfl
private lemma rp_tl_sub_epi :
    rpSubB [dvCurNX, dvCurD, dvCurL, dvCurNumPos, dvCurGraph, dvCurWidths]
      restToLaneParamsClobs = true := rfl

private def RpTLRunPost (EB : ExplicitLaneSymBlockParams)
    (cf : CanonCfg) (L' : ℕ) (hd : cf.G.d = 2 ^ EB.kD) (hL : cf.G.L = EB.kD + L')
    (wm : ℕ → ℕ) (hp0 numA2 numA4 : ℕ) (spOf dpOf wdOf : Fin numA4 → ℕ)
    (pairOf : Fin numA4 →
      CanonRArc cf EB.kD (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg × (Fin L' → ZMod 2))
    (w' : ℕ → ℕ) : Prop :=
  let hn := le_trans (two_le_degExp EB.s₀) EB.hkD
  let cf' := canonRestCfg cf EB.kD L' hn EB.Dg hd hL
  let nX' := cf.nX * 2 ^ EB.kD; let numV := cf.nX * cf.G.d * 2 ^ L'
  let nE := (deg4SupEdgesList EB.Dg).length
  let osOf : Fin numA4 → ℕ := fun e =>
    (canonNewArcEquiv cf EB.kD L' hn EB.Dg hd hL (pairOf e)).1.2.val
  let isOf : Fin numA4 → ℕ := fun e =>
    (cf'.G.inSlot (canonNewArcEquiv cf EB.kD L' hn EB.Dg hd hL (pairOf e)).1).val
  let hpEnd := hp0 + (514 * nX' + 65 * numV + 4 * numA4 + nE + numA2)
  w' dvCurNX = nX' ∧ w' dvCurD = 64 ∧ w' dvCurL = L' ∧ w' dvCurNumPos = numV ∧
  w' dvCurGraph = hp0 ∧ w' dvCurWidths = hp0 + 6 * (nX' * 64) ∧
  w' dvWorkA = hp0 + 6 * (nX' * 64) + 64 * numV ∧
  w' dvWorkB = hp0 + 6 * (nX' * 64) + 65 * numV ∧ w' dvHeap = hpEnd ∧
  (∀ (ix : Fin cf'.nX) (h : Fin cf'.G.d),
    let x := cf'.eX ix; let entry := hp0 + 6 * (ix.val * cf'.G.d + h.val)
    let inA := cf'.G.inBase x h
    w' entry = (cf'.eX.symm (cf'.G.dst (x, h))).val ∧
    w' (entry + 1) = (cf'.G.inSlot (x, h)).val ∧
    w' (entry + 2) = (finVecEquiv cf'.G.L (cf'.G.displ (x, h))).val ∧
    w' (entry + 3) = (cf'.eX.symm inA.1).val ∧ w' (entry + 4) = inA.2.val ∧
    w' (entry + 5) = (finVecEquiv cf'.G.L (cf'.G.displ inA)).val) ∧
  (∀ j < numV, w' (hp0 + 6 * (nX' * 64) + 64 * numV + j) = j) ∧
  (∀ e : Fin numA4,
    w' (hp0 + 6 * (nX' * 64) + 65 * numV + 4 * e.val) = spOf e ∧
    w' (hp0 + 6 * (nX' * 64) + 65 * numV + 4 * e.val + 1) = osOf e ∧
    w' (hp0 + 6 * (nX' * 64) + 65 * numV + 4 * e.val + 2) = dpOf e ∧
    w' (hp0 + 6 * (nX' * 64) + 65 * numV + 4 * e.val + 3) = isOf e ∧
    w' (hp0 + 6 * (nX' * 64) + (spOf e * 64 + osOf e)) = wdOf e) ∧
  ∀ x, 32 ≤ x → x ∉ restToLaneParamsClobs → (x < hp0 ∨ hpEnd ≤ x) → w' x = wm x

private lemma rp_eval_restToLane_run {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (EB : ExplicitLaneSymBlockParams)
    (cf : CanonCfg) (L' : ℕ) (hd : cf.G.d = 2 ^ EB.kD) (hL : cf.G.L = EB.kD + L')
    (b : cf.G.Arc → ℕ) {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (s2Fg s4Fg dIdxP deg4P hpLo mid0 mid1 hp0 numA2 numA4 : ℕ)
    (psFn pdFn : Fin numA2 → ℕ) (spOf dpOf wdOf : Fin numA4 → ℕ)
    (pairOf : Fin numA4 →
      CanonRArc cf EB.kD (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg × (Fin L' → ZMod 2))
    (h300_lo : 300 ≤ hpLo) (hLo0 : hpLo ≤ mid0) (h01 : mid0 ≤ mid1) (h1hp : mid1 ≤ hp0)
    (h300_dIdx : 300 ≤ dIdxP)
    (hDIdx_le : dIdxP + (netStaticWords (deg4_matrix_net EB.Dg (two_pow_pos_nat EB.kD))
      (Equiv.refl _) (deg4ProdEquiv (2 ^ EB.kD))
      (deg4EdgeEquiv EB.Dg (two_pow_pos_nat EB.kD)) dIdxP).length ≤ hp0)
    (hDIdx : ∀ i : Fin (netStaticWords (deg4_matrix_net EB.Dg (two_pow_pos_nat EB.kD))
        (Equiv.refl _) (deg4ProdEquiv (2 ^ EB.kD))
        (deg4EdgeEquiv EB.Dg (two_pow_pos_nat EB.kD)) dIdxP).length,
      wm (dIdxP + i.val) = (netStaticWords (deg4_matrix_net EB.Dg (two_pow_pos_nat EB.kD))
        (Equiv.refl _) (deg4ProdEquiv (2 ^ EB.kD))
        (deg4EdgeEquiv EB.Dg (two_pow_pos_nat EB.kD)) dIdxP)[i.val]'i.isLt)
    (h300_deg4 : 300 ≤ deg4P)
    (hDeg4_le : deg4P + (deg4RefWords EB.kD (le_trans (two_le_degExp EB.s₀) EB.hkD)
      EB.Dg deg4P).length ≤ hp0)
    (hDeg4 : ∀ i : Fin (deg4RefWords EB.kD (le_trans (two_le_degExp EB.s₀) EB.hkD)
        EB.Dg deg4P).length,
      wm (deg4P + i.val) = (deg4RefWords EB.kD (le_trans (two_le_degExp EB.s₀) EB.hkD)
        EB.Dg deg4P)[i.val]'i.isLt)
    (h2L'_half : 2 ^ L' < 2 ^ (w - 1))
    (hSGeom : SymGraphGeomMem wm cf b hpLo mid0)
    (h21 : wm (s2Fg + 1) = numA2) (hlo_s2 : hpLo ≤ s2Fg) (hs2_v : s2Fg + 4 ≤ wm (s2Fg + 2))
    (hv2_a : wm (s2Fg + 2) + 5 * (cf.nX * cf.G.d * 2 ^ L') ≤ wm (s2Fg + 3))
    (ha2_m1 : wm (s2Fg + 3) + 3 * numA2 ≤ mid1)
    (hmS2_0 : ∀ a : Fin numA2,
      wm (wm (s2Fg + 3) + 3 * a.val) = psFn a ∧ wm (wm (s2Fg + 3) + 3 * a.val + 1) = pdFn a)
    (h41 : wm (s4Fg + 1) = numA4) (hlo_s4 : hpLo ≤ s4Fg) (hs4_v : s4Fg + 4 ≤ wm (s4Fg + 2))
    (hv4_a : wm (s4Fg + 2) + 5 * (cf.nX * cf.G.d * 2 ^ L') ≤ wm (s4Fg + 3))
    (ha4_m1 : wm (s4Fg + 3) + 3 * numA4 ≤ mid1)
    (hmS4_0 : ∀ a : Fin numA4,
      wm (wm (s4Fg + 3) + 3 * a.val) = spOf a ∧
      wm (wm (s4Fg + 3) + 3 * a.val + 1) = dpOf a ∧
      wm (wm (s4Fg + 3) + 3 * a.val + 2) = wdOf a)
    (hsp_lt : ∀ e, spOf e < cf.nX * cf.G.d * 2 ^ L')
    (hInj : ∀ e1 e2,
      spOf e1 * 64 + (canonNewArcEquiv cf EB.kD L'
        (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg hd hL (pairOf e1)).1.2.val =
      spOf e2 * 64 + (canonNewArcEquiv cf EB.kD L'
        (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg hd hL (pairOf e2)).1.2.val → e1 = e2)
    (hDec : RpTLDecSpec w R A u Dc cf EB.kD L' (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg
      (mergeExtArcList psFn pdFn numA2) pairOf)
    (hNextFg : wm dvNextFg = s2Fg) (hCurFg : wm dvCurFg = s4Fg)
    (hDIdxPtr : wm dvDIdxPtr = dIdxP) (hDeg4Ptr : wm dvDeg4Ptr = deg4P)
    (hHp : wm dvHeap = hp0)
    (hEnd : hp0 + (514 * (cf.nX * 2 ^ EB.kD) + 65 * (cf.nX * cf.G.d * 2 ^ L') +
      4 * numA4 + (deg4SupEdgesList EB.Dg).length + numA2) < 2 ^ w) :
    RpRuns w R A u Dc (hBuildRestToLaneParams EB) wm om
      (restToLaneParamsCost (cf.nX * 2 ^ EB.kD) (cf.nX * cf.G.d * 2 ^ L') numA2 numA4
        (deg4SupEdgesList EB.Dg).length w)
      (RpTLRunPost EB cf L' hd hL wm hp0 numA2 numA4 spOf dpOf wdOf pairOf) := by
  let hn := le_trans (two_le_degExp EB.s₀) EB.hkD
  let cf' := canonRestCfg cf EB.kD L' hn EB.Dg hd hL
  let nX' := cf.nX * 2 ^ EB.kD; let numV := cf.nX * cf.G.d * 2 ^ L'
  let nE := (deg4SupEdgesList EB.Dg).length
  let osOf : Fin numA4 → ℕ := fun e =>
    (canonNewArcEquiv cf EB.kD L' hn EB.Dg hd hL (pairOf e)).1.2.val
  let isOf : Fin numA4 → ℕ := fun e =>
    (cf'.G.inSlot (canonNewArcEquiv cf EB.kD L' hn EB.Dg hd hL (pairOf e)).1).val
  dsimp only [RpTLDecSpec] at hDec
  let D := 2 ^ EB.kD
  let P := 2 ^ L'
  let nR := nX' * 64
  let oldGP := wm dvCurGraph
  let s2AT := wm (s2Fg + 3)
  let s4AT := wm (s4Fg + 3)
  let padListP := deg4P + 7 + D
  let intP := padListP + 2 * (refRestData EB.kD hn EB.Dg).padM
  let ssP := dIdxP + 13 + 2 * (D * D)
  let sdP := ssP + nE
  let eCP := dIdxP + 13 + 4 * (D * D) + 3 * nE
  let wdP := hp0 + 6 * nR
  let ovP := hp0 + 6 * nR + 64 * numV
  let atlP := hp0 + 6 * nR + 65 * numV
  let ocP := hp0 + 6 * nR + 65 * numV + 4 * numA4
  let icP := ocP + nX'
  let rsP := ocP + 2 * nX'
  let ceP := ocP + 2 * nX' + 2 * nR
  let a3P := ocP + 2 * nX' + 2 * nR + nE
  let hp' := ocP + 2 * nX' + 2 * nR + nE + numA2
  obtain ⟨hNX, _, hCurL, _, hlo_og, hog_w, hww_m0, hmG0, _⟩ := hSGeom
  obtain ⟨hd4len, hm0, hm1, hm2, hm4, hm5, hmPL0, hmI0⟩ :=
    rp_deg4_facts EB.kD hn EB.Dg deg4P hDeg4
  obtain ⟨hdilen, hi2, hi5, hi6, hi10, hmSS0, hmSD0, hmEC0⟩ :=
    rp_dIdx_facts (deg4_matrix_net EB.Dg (two_pow_pos_nat EB.kD))
      (Equiv.refl _) (deg4ProdEquiv D) (deg4EdgeEquiv EB.Dg (two_pow_pos_nat EB.kD))
      dIdxP hDIdx
  have hpow := rp_pow_split hw
  have hLo_hp : hpLo ≤ hp0 := le_trans hLo0 (le_trans h01 h1hp)
  have h300_hp : 300 ≤ hp0 := le_trans h300_lo hLo_hp
  have hs2_hp : s2AT + 3 * numA2 ≤ hp0 := le_trans ha2_m1 h1hp
  have hs4_hp : s4AT + 3 * numA4 ≤ hp0 := le_trans ha4_m1 h1hp
  have hog_hp : oldGP + 6 * nX' ≤ hp0 := by
    have h1 : oldGP + 6 * (cf.nX * cf.G.d) ≤ hp0 :=
      le_trans hog_w (le_trans (Nat.le_add_right _ _)
        (le_trans hww_m0 (le_trans h01 h1hp)))
    exact (congrArg (fun d => oldGP + 6 * (cf.nX * d)) hd.symm).le.trans h1
  obtain ⟨hDh, hMh, hIh, hEh, hRh, hA4h, hA2h, hRw, hVw,
      hd4w, hdiw, hpl_hp, hi_hp, hss_hp, hsd_hp, hec_hp⟩ :=
    rp_tl_static_bounds hpow hd4len hDeg4_le (rp_deg4_D_le_two_padM EB.kD hn EB.Dg)
      hdilen hDIdx_le hs2_hp hEnd
  obtain ⟨hhp'_eq, hoc_w, hhp'_w, hov_eq, hic_eq, _, hov_end, _⟩ :=
    rp_tl_heap_bounds hEnd
  have hhalf_le : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (Nat.sub_le w 1)
  have hL'w : L' < w :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_lt_of_le h2L'_half hhalf_le)
  have hkD_lt_w : EB.kD < w :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_lt_of_le hDh hhalf_le)
  have hkDw : EB.kD < 2 ^ w := lt_trans Nat.lt_two_pow_self (lt_of_lt_of_le hDh hhalf_le)
  have hD2 : 2 ≤ D := le_trans (by decide : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hn)
  have hnumV_eq : cf.nX * D * P = numV := congrArg (fun d => cf.nX * d * P) hd.symm
  have hL12_le : nX' + cf.nX * 2 * (allRefIntEdges EB.kD hn EB.Dg).length ≤ nR := by
    have h1 := (rp_canonRArcList_segs cf EB.kD hn EB.Dg hd).1
    have h2 := rp_canonRArcList_len_64 cf EB.kD hn EB.Dg hd
    exact (Nat.le_add_right _ _).trans (h1.symm.trans h2).le
  have hE0 : 0 < nE := by
    have hc := Fintype.card_congr (deg4EdgeEquiv EB.Dg (two_pow_pos_nat EB.kD))
    rw [Fintype.card_fin] at hc
    exact (Fintype.card_pos_iff.mpr
      (deg4_matrix_net EB.Dg (two_pow_pos_nat EB.kD)).nonemptyE).trans_eq hc.symm
  have hP2 : 2 * P ≤ 2 ^ w := rp_two_mul_le h2L'_half hpow
  have hI2 : 2 * (allRefIntEdges EB.kD hn EB.Dg).length ≤ 2 ^ w := rp_two_mul_le hIh hpow
  have hM2 : 2 * (refRestData EB.kD hn EB.Dg).padM ≤ 2 ^ w := rp_two_mul_le hMh hpow
  have hE2 : 2 * nE ≤ 2 ^ w := rp_two_mul_le hEh hpow
  have h300_og : 300 ≤ oldGP := le_trans h300_lo hlo_og
  have h300_s2 : 300 ≤ s2Fg := le_trans h300_lo hlo_s2
  have h300_s4 : 300 ≤ s4Fg := le_trans h300_lo hlo_s4
  have h300_s2a : 300 ≤ s2AT :=
    le_trans (rp_ge_add h300_s2 4) (le_trans hs2_v (le_trans (Nat.le_add_right _ _) hv2_a))
  have h300_s4a : 300 ≤ s4AT :=
    le_trans (rp_ge_add h300_s4 4) (le_trans hs4_v (le_trans (Nat.le_add_right _ _) hv4_a))
  have hhp_le_w : hp0 ≤ 2 ^ w := le_trans (Nat.le_add_right _ _) hEnd.le
  have hs2_4w : s2Fg + 4 ≤ 2 ^ w :=
    le_trans hs2_v (le_trans (Nat.le_add_right _ _)
      (le_trans hv2_a (le_trans (Nat.le_add_right _ _) (le_trans hs2_hp hhp_le_w))))
  have hs4_4w : s4Fg + 4 ≤ 2 ^ w :=
    le_trans hs4_v (le_trans (Nat.le_add_right _ _)
      (le_trans hv4_a (le_trans (Nat.le_add_right _ _) (le_trans hs4_hp hhp_le_w))))
  have h300_pl : 300 ≤ padListP := rp_ge_add (rp_ge_add h300_deg4 7) D
  have h300_ip : 300 ≤ intP := rp_ge_add h300_pl _
  have h300_ss : 300 ≤ ssP := rp_ge_add (rp_ge_add h300_dIdx 13) _
  have h300_sd : 300 ≤ sdP := rp_ge_add h300_ss nE
  have h300_ec : 300 ≤ eCP := rp_ge_add (rp_ge_add (rp_ge_add h300_dIdx 13) _) _
  have h_g_wd : hp0 ≤ wdP := Nat.le_add_right _ _
  have h_wd_ov : wdP ≤ ovP := Nat.le_add_right _ _
  have h_ov_atl : ovP ≤ atlP := (Nat.le_add_right ovP numV).trans_eq hov_eq
  have h_atl_oc : atlP ≤ ocP := Nat.le_add_right _ _
  have h_oc_ic : ocP ≤ icP := Nat.le_add_right _ _
  have h_ic_rs : icP ≤ rsP := (Nat.le_add_right icP nX').trans_eq hic_eq
  have h_rs_ce : rsP ≤ ceP := Nat.le_add_right _ _
  have h_ce_a3 : ceP ≤ a3P := Nat.le_add_right _ _
  have h_a3_hp' : a3P ≤ hp' := Nat.le_add_right _ _
  have h_wd_oc : wdP ≤ ocP := le_trans h_wd_ov (le_trans h_ov_atl h_atl_oc)
  have h_g_oc : hp0 ≤ ocP := le_trans h_g_wd h_wd_oc
  have h_oc_rs : ocP ≤ rsP := le_trans h_oc_ic h_ic_rs
  have h_g_ce : hp0 ≤ ceP := le_trans h_g_oc (le_trans h_oc_rs h_rs_ce)
  have h_g_a3 : hp0 ≤ a3P := le_trans h_g_ce h_ce_a3
  have h_g_ov : hp0 ≤ ovP := le_trans h_g_wd h_wd_ov
  have h_g_atl : hp0 ≤ atlP := le_trans h_g_ov h_ov_atl
  have h_ce_hp' : ceP ≤ hp' := le_trans h_ce_a3 h_a3_hp'
  have h_rs_hp' : rsP ≤ hp' := le_trans h_rs_ce h_ce_hp'
  have h_oc_hp' : ocP ≤ hp' := le_trans h_oc_rs h_rs_hp'
  have h300_wd : 300 ≤ wdP := le_trans h300_hp h_g_wd
  have h300_ov : 300 ≤ ovP := le_trans h300_hp h_g_ov
  have h300_atl : 300 ≤ atlP := le_trans h300_hp h_g_atl
  have h300_oc : 300 ≤ ocP := le_trans h300_hp h_g_oc
  have h300_rs : 300 ≤ rsP := le_trans h300_oc h_oc_rs
  have h300_ce : 300 ≤ ceP := le_trans h300_hp h_g_ce
  have h300_a3 : 300 ≤ a3P := le_trans h300_hp h_g_a3
  dsimp only [hBuildRestToLaneParams, mSeqList]
  refine rp_weaken (c' :=
    (594 * w + 4580) +
      ((150 + nX' * (0 * w + 300 + 180)) +
      ((150 + nX' * 64 * (780 * w + 5090 + 180)) +
      ((0 * w + 50) +
      ((150 + nE * (0 * w + 690 + 180)) +
      ((0 * w + 50) +
      ((150 + numA2 * (66 * w + 820 + 180)) +
      ((150 + numV * (0 * w + 150 + 180)) +
      ((150 + numA4 * (876 * w + 4400 + 180)) +
      (0 * w + 300)))))))))) ?_ (rp_tl_cost_le nX' numV numA2 numA4 nE w)
  refine rp_bind_r hw hwm (rp_of_lin (rp_eval_restToLaneInit hw EB hwm hL hL'w hkDw
    hD2 hDh h2L'_half hIh hnumV_eq hRw (hnumV_eq.symm ▸ hVw) hL12_le
    h300_deg4 hd4w h300_dIdx hdiw h300_s2 hs2_4w h300_s4 hs4_4w hoc_w hhp'_w
    hNX hCurL rfl hDeg4Ptr hDIdxPtr hNextFg hCurFg hHp
    hm0 hm1 hm2 hm4 hm5 hi2 hi5 hi6 hi10 h21 rfl h41 rfl)) ?_
  rintro w1 hw1 ⟨r1, f1⟩
  have p1 : ∀ y, 300 ≤ y → y < hp0 → w1 y = wm y := fun y hy _ =>
    f1 y (rp_ge32 hy) (rp_not_mem_300 rp_tl_lt300_init hy)
  refine rp_bind_r hw hw1 (rp_eval_restToLaneZeroCnt hw hw1 h300_oc le_rfl
    (hic_eq.le.trans (le_trans h_rs_hp' hhp'_w.le)) r1.nX' r1.ocP r1.icP) ?_
  rintro w2 hw2 ⟨hZero, f2⟩
  have r2 := rpTLRegs_of_rg r1 rfl h300_oc f2
  have p2 : ∀ y, 300 ≤ y → y < hp0 → w2 y = wm y := fun y hy hlt =>
    (f2 y (rp_ge32 hy) (rp_not_mem_300 rfl hy)
      (Or.inl (lt_of_lt_of_le hlt h_g_oc))).trans (p1 y hy hlt)
  refine rp_bind_r hw hw2 (rp_eval_restToLaneRArcLoop hw cf EB.kD L' hn EB.Dg hd hL hw2
    hDh hkD_lt_w hI2 hM2 hRh h300_og hog_hp h300_pl hpl_hp h300_ip hi_hp
    h300_hp h_wd_oc le_rfl hic_eq.le (le_trans h_ce_hp' hhp'_w.le)
    r2.oldGP r2.D r2.kD r2.nX' r2.nR r2.nL12 r2.nInt r2.intP r2.padM r2.padListP
    r2.gP r2.ocP r2.icP r2.rsP hZero
    (fun ix h => by
      have hi : ix.val * cf.G.d + h.val < nX' :=
        (rp_mul_add_lt ix.isLt h.isLt).trans_eq (congrArg (cf.nX * ·) hd)
      obtain ⟨g0, g1, g2, _⟩ := hmG0 ix h
      exact ⟨(p2 _ (rp_ge_add h300_og _)
          (rp_rarc_og_lt hi (by decide : 0 < 6) hog_hp)).trans g0,
        (p2 _ (rp_ge_add (rp_ge_add h300_og _) 1)
          (rp_rarc_og_lt hi (by decide : 1 < 6) hog_hp)).trans g1,
        (p2 _ (rp_ge_add (rp_ge_add h300_og _) 2)
          (rp_rarc_og_lt hi (by decide : 2 < 6) hog_hp)).trans g2⟩)
    (fun idx h => (p2 _ (rp_ge_add h300_pl idx)
      (lt_of_lt_of_le (Nat.add_lt_add_left h _) hpl_hp)).trans (hmPL0 idx h))
    (fun ie h => ⟨(p2 _ (rp_ge_add h300_ip _)
        (rp_rarc_int_lt h (by decide : 0 < 3) hi_hp)).trans (hmI0 ie h).1,
      (p2 _ (rp_ge_add (rp_ge_add h300_ip _) 1)
        (rp_rarc_int_lt h (by decide : 1 < 3) hi_hp)).trans (hmI0 ie h).2⟩)) ?_
  rintro w3 hw3 ⟨h3RS, h3G, f3⟩
  have r3 := rpTLRegs_of_rg2 r2 rfl h300_hp h300_oc f3
  have p3 : ∀ y, 300 ≤ y → y < hp0 → w3 y = wm y := fun y hy hlt =>
    (f3 y (rp_ge32 hy) (rp_not_mem_300 rfl hy) (Or.inl hlt)
      (Or.inl (lt_of_lt_of_le hlt h_g_oc))).trans (p2 y hy hlt)
  refine rp_bind_r hw hw3 (rp_of_lin (rp_a_c hw dvAcc1 0 hw3 (Nat.two_pow_pos w))) ?_
  rintro w4 hw4 ⟨v4Acc, f4⟩
  have r4 := rpTLRegs_of_one r3 rfl f4
  have p4 : ∀ y, 300 ≤ y → y < hp0 → w4 y = wm y := fun y hy hlt =>
    rp_fr_ge f4 rfl hy (p3 y hy hlt)
  refine rp_bind_r hw hw4 (rp_eval_restToLaneCeLoop hw EB.Dg hw4
    h300_ss (le_trans hss_hp h_g_ce) h300_sd (le_trans hsd_hp h_g_ce)
    h300_ce (le_trans h_a3_hp' hhp'_w.le) r4.nE r4.ssP r4.sdP r4.ceP v4Acc
    (fun ce h => (p4 _ (rp_ge_add h300_ss ce)
      (lt_of_lt_of_le (Nat.add_lt_add_left h _) hss_hp)).trans (hmSS0 ce h))
    (fun ce h => (p4 _ (rp_ge_add h300_sd ce)
      (lt_of_lt_of_le (Nat.add_lt_add_left h _) hsd_hp)).trans (hmSD0 ce h))) ?_
  rintro w5 hw5 ⟨h5CE, f5⟩
  have r5 := rpTLRegs_of_rg r4 rfl h300_ce f5
  have p5 : ∀ y, 300 ≤ y → y < hp0 → w5 y = wm y := fun y hy hlt =>
    (f5 y (rp_ge32 hy) (rp_not_mem_300 rfl hy)
      (Or.inl (lt_of_lt_of_le hlt h_g_ce))).trans (p4 y hy hlt)
  refine rp_bind_r hw hw5 (rp_of_lin (rp_a_c hw dvVBnd 0 hw5 (Nat.two_pow_pos w))) ?_
  rintro w6 hw6 ⟨v6VB, f6⟩
  have r6 := rpTLRegs_of_one r5 rfl f6
  have p6 : ∀ y, 300 ≤ y → y < hp0 → w6 y = wm y := fun y hy hlt =>
    rp_fr_ge f6 rfl hy (p5 y hy hlt)
  refine rp_bind_r hw hw6 (rp_eval_restToLaneA3Loop hw psFn pdFn hw6
    h300_s2a (le_trans hs2_hp h_g_a3) h300_a3 hhp'_w.le r6.numA2 r6.s2AT r6.a3P v6VB
    (fun a => ⟨(p6 _ (rp_ge_add h300_s2a _)
        (rp_rarc_int_lt a.isLt (by decide : 0 < 3) hs2_hp)).trans (hmS2_0 a).1,
      (p6 _ (rp_ge_add (rp_ge_add h300_s2a _) 1)
        (rp_rarc_int_lt a.isLt (by decide : 1 < 3) hs2_hp)).trans (hmS2_0 a).2⟩)) ?_
  rintro w7 hw7 ⟨h7VB, h7A3, f7⟩
  have r7 := rpTLRegs_of_rg r6 rfl h300_a3 f7
  have p7 : ∀ y, 300 ≤ y → y < hp0 → w7 y = wm y := fun y hy hlt =>
    (f7 y (rp_ge32 hy) (rp_not_mem_300 rfl hy)
      (Or.inl (lt_of_lt_of_le hlt h_g_a3))).trans (p6 y hy hlt)
  refine rp_bind_r hw hw7 (rp_eval_restToLaneOldVLoop hw hw7 h300_ov
    (le_trans hov_end hhp'_w.le) r7.numV r7.ovP) ?_
  rintro w8 hw8 ⟨h8OV, f8⟩
  have r8 := rpTLRegs_of_rg r7 rfl h300_ov f8
  have p8 : ∀ y, 300 ≤ y → y < hp0 → w8 y = wm y := fun y hy hlt =>
    (f8 y (rp_ge32 hy) (rp_not_mem_300 rfl hy)
      (Or.inl (lt_of_lt_of_le hlt h_g_ov))).trans (p7 y hy hlt)
  have h8_ge_rs : ∀ y, rsP ≤ y → w8 y = w7 y := fun y hy => by
    have h3 := le_trans h300_rs hy
    exact f8 y (rp_ge32 h3) (rp_not_mem_300 rfl h3)
      (Or.inr (hov_eq.le.trans (le_trans h_atl_oc (le_trans h_oc_rs hy))))
  have h7_lt_a3 : ∀ y, 300 ≤ y → y < a3P → w7 y = w5 y := fun y hy hlt =>
    (f7 y (rp_ge32 hy) (rp_not_mem_300 rfl hy) (Or.inl hlt)).trans (rp_fr_ge f6 rfl hy rfl)
  have h5_lt_ce : ∀ y, 300 ≤ y → y < ceP → w5 y = w3 y := fun y hy hlt =>
    (f5 y (rp_ge32 hy) (rp_not_mem_300 rfl hy) (Or.inl hlt)).trans (rp_fr_ge f4 rfl hy rfl)
  have h8VB : w8 dvVBnd = (mergeExtArcList psFn pdFn numA2).length :=
    rp_fr_clob_rg f8 h300_ov rfl rfl h7VB
  have ha3_ext_w : a3P + (mergeExtArcList psFn pdFn numA2).length ≤ 2 ^ w :=
    le_trans (Nat.add_le_add_left (mergeExtArcList_length_le psFn pdFn numA2) a3P) hhp'_w.le
  have hallLen : (canonRArcList cf EB.kD hn EB.Dg).length = nR :=
    rp_canonRArcList_len_64 cf EB.kD hn EB.Dg hd
  refine rp_bind_r hw hw8 (rp_eval_restToLaneATLLoop hw hw8 spOf dpOf osOf isOf wdOf
    hsp_lt (fun e => (canonNewArcEquiv cf EB.kD L' hn EB.Dg hd hL (pairOf e)).1.2.isLt)
    hInj h300_s4a (le_trans hs4_hp h_g_wd) h300_wd h_ov_atl h_oc_rs
    (le_trans h_ce_hp' hhp'_w.le) r8.numA4 r8.rsP r8.s4AT r8.wdP r8.atlP
    (fun a => ⟨(p8 _ (rp_ge_add h300_s4a _)
        (rp_rarc_int_lt a.isLt (by decide : 0 < 3) hs4_hp)).trans (hmS4_0 a).1,
      (p8 _ (rp_ge_add (rp_ge_add h300_s4a _) 1)
        (rp_rarc_int_lt a.isLt (by decide : 1 < 3) hs4_hp)).trans (hmS4_0 a).2.1,
      (p8 _ (rp_ge_add (rp_ge_add h300_s4a _) 2)
        (rp_rarc_int_lt a.isLt (by decide : 2 < 3) hs4_hp)).trans (hmS4_0 a).2.2⟩)
    (fun e w0 om0 hw0 hei h0sl h0lo h0hi => by
      refine rp_post (hDec e w0 om0 eCP ceP a3P hw0
        (lt_trans e.isLt hA4h) hA2h hP2 hE0 hE2 hIh hRw (lt_of_le_of_lt hL12_le hRw)
        h300_ec (le_trans hec_hp hhp_le_w) h300_ce (le_trans h_a3_hp' hhp'_w.le)
        h300_a3 ha3_ext_w hei
        ((h0sl _ rfl rfl).trans h8VB) ((h0sl _ rfl rfl).trans r8.P)
        ((h0sl _ rfl rfl).trans r8.numV) ((h0sl _ rfl rfl).trans r8.nE)
        ((h0sl _ rfl rfl).trans r8.nInt) ((h0sl _ rfl rfl).trans r8.nX')
        ((h0sl _ rfl rfl).trans r8.nL12) ((h0sl _ rfl rfl).trans r8.eCP)
        ((h0sl _ rfl rfl).trans r8.ceP) ((h0sl _ rfl rfl).trans r8.a3P)
        (fun ei h => (h0lo _ (rp_ge_add h300_ec ei)
          (lt_of_lt_of_le (Nat.add_lt_add_left h _) (le_trans hec_hp h_g_wd))).trans
          ((p8 _ (rp_ge_add h300_ec ei)
            (lt_of_lt_of_le (Nat.add_lt_add_left h _) hec_hp)).trans (hmEC0 ei h)))
        (fun ce h hne => by
          have h3 := rp_ge_add h300_ce ce
          exact (h0hi _ (rp_ge_add h_rs_ce ce)).trans
            ((h8_ge_rs _ (rp_ge_add h_rs_ce ce)).trans
              ((h7_lt_a3 _ h3 (Nat.add_lt_add_left h ceP)).trans (h5CE ce h hne))))
        (fun j hj => (h0hi _ (rp_ge_add (le_trans h_rs_ce h_ce_a3) j)).trans
          ((h8_ge_rs _ (rp_ge_add (le_trans h_rs_ce h_ce_a3) j)).trans (h7A3 j hj))))
        fun w' _ ⟨⟨hr, hreq⟩, g⟩ => ?_
      have hr' : w' dvTmp1 < nR := hr.trans_eq hallLen
      have hkr : ∀ d, d ≤ 1 → w8 (rsP + 2 * w' dvTmp1 + d) = w3 (rsP + 2 * w' dvTmp1 + d) :=
        fun d hd' => by
          have h3 := rp_ge_add (rp_ge_add h300_rs (2 * w' dvTmp1)) d
          have hlt : rsP + 2 * w' dvTmp1 + d < ceP := rp_rs_lt hr' hd'
          exact (h8_ge_rs _ (rp_ge_add (Nat.le_add_right _ _) d)).trans
            ((h7_lt_a3 _ h3 (lt_of_lt_of_le hlt h_ce_a3)).trans (h5_lt_ce _ h3 hlt))
      obtain ⟨hs0, hs1⟩ :=
        rp_canonRest_arc_slots_eq cf EB.kD L' hn EB.Dg hd hL (pairOf e) hr hreq
      exact ⟨⟨hr', (hkr 0 (Nat.zero_le _)).trans ((h3RS _ hr).1.trans hs0),
        (hkr 1 le_rfl).trans ((h3RS _ hr).2.trans hs1)⟩, g⟩)) ?_
  rintro w9 hw9 ⟨h9ATL, f9⟩
  have r9 := rpTLRegs_of_rg2 r8 rfl h300_wd h300_atl f9
  refine rp_post_r (rp_of_lin (rp_eval_restToLaneEpilogue hw hw9
    r9.nX' r9.L' r9.numV r9.gP r9.wdP))
    fun w10 _ ⟨eNX, eD, eL, eNP, eG, eW, f10⟩ => ?_
  have h10m : ∀ y, 300 ≤ y → w10 y = w9 y := fun y hy =>
    f10 y (rp_ge32 hy) (rp_not_mem_300 rfl hy)
  have h10_g : ∀ y, 300 ≤ y → y < wdP → w10 y = w3 y := fun y hy hlt =>
    (h10m y hy).trans
      ((f9 y (rp_ge32 hy) (rp_not_mem_300 rfl hy) (Or.inl hlt)
        (Or.inl (lt_of_lt_of_le hlt (le_trans h_wd_ov h_ov_atl)))).trans
        ((f8 y (rp_ge32 hy) (rp_not_mem_300 rfl hy)
          (Or.inl (lt_of_lt_of_le hlt h_wd_ov))).trans
          ((h7_lt_a3 y hy (lt_of_lt_of_le hlt
            (le_trans h_wd_oc (le_trans h_oc_rs (le_trans h_rs_ce h_ce_a3))))).trans
            (h5_lt_ce y hy (lt_of_lt_of_le hlt
              (le_trans h_wd_oc (le_trans h_oc_rs h_rs_ce)))))))
  refine ⟨eNX, eD, eL, eNP, eG, eW,
    rp_fr_clob f10 rfl rfl r9.ovP, rp_fr_clob f10 rfl rfl r9.atlP,
    (rp_fr_clob f10 rfl rfl r9.hp').trans hhp'_eq, fun ix h => ?_, fun j hj => ?_,
    fun e => ?_, fun x hx hn' hrg => ?_⟩
  · have hi : ix.val * cf'.G.d + h.val < nR := rp_mul_add_lt ix.isLt h.isLt
    obtain ⟨q0, q1, q2, q3, q4, q5⟩ := h3G ix h
    have hkg : ∀ d, d < 6 →
        w10 (hp0 + 6 * (ix.val * cf'.G.d + h.val) + d) =
          w3 (hp0 + 6 * (ix.val * cf'.G.d + h.val) + d) := fun d hd' =>
      h10_g _ (rp_ge_add (rp_ge_add h300_hp _) d) (rp_rarc_og_lt hi hd' le_rfl)
    exact ⟨(hkg 0 (by decide)).trans q0, (hkg 1 (by decide)).trans q1,
      (hkg 2 (by decide)).trans q2, (hkg 3 (by decide)).trans q3,
      (hkg 4 (by decide)).trans q4, (hkg 5 (by decide)).trans q5⟩
  · have h3 := rp_ge_add h300_ov j
    have hlt : ovP + j < atlP := (Nat.add_lt_add_left hj ovP).trans_eq hov_eq
    exact (h10m _ h3).trans
      ((f9 _ (rp_ge32 h3) (rp_not_mem_300 rfl h3)
        (Or.inr (Nat.le_add_right _ _)) (Or.inl hlt)).trans (h8OV j hj))
  · obtain ⟨q0, q1, q2, q3, q4⟩ := h9ATL e
    exact ⟨(h10m _ (rp_ge_add h300_atl _)).trans q0,
      (h10m _ (rp_ge_add (rp_ge_add h300_atl _) 1)).trans q1,
      (h10m _ (rp_ge_add (rp_ge_add h300_atl _) 2)).trans q2,
      (h10m _ (rp_ge_add (rp_ge_add h300_atl _) 3)).trans q3,
      (h10m _ (rp_ge_add h300_wd _)).trans q4⟩
  · have hrg' : x < hp0 ∨ hp' ≤ x := hrg.imp_right (fun h => hhp'_eq.le.trans h)
    exact (f10 x hx (rp_not_mem_sub hn' rp_tl_sub_epi)).trans
      ((f9 x hx (rp_not_mem_sub hn' rp_tl_sub_atl)
        (rp_out_mono h_g_wd (le_trans h_ov_atl (le_trans h_atl_oc h_oc_hp')) hrg')
        (rp_out_mono h_g_atl h_oc_hp' hrg')).trans
        ((f8 x hx (rp_not_mem_sub hn' rfl) (rp_out_mono h_g_ov hov_end hrg')).trans
          ((f7 x hx (rp_not_mem_sub hn' rp_tl_sub_a3) (rp_out_mono h_g_a3 le_rfl hrg')).trans
            ((f6 x hx (rp_ne_mem hn' rfl)).trans
              ((f5 x hx (rp_not_mem_sub hn' rp_tl_sub_ce) (rp_out_mono h_g_ce h_a3_hp' hrg')).trans
                ((f4 x hx (rp_ne_mem hn' rfl)).trans
                  ((f3 x hx (rp_not_mem_sub hn' rp_tl_sub_rarc)
                    (rp_out_mono le_rfl (le_trans h_wd_oc h_oc_hp') hrg')
                    (rp_out_mono h_g_oc h_ce_hp' hrg')).trans
                    ((f2 x hx (rp_not_mem_sub hn' rfl)
                      (rp_out_mono h_g_oc (hic_eq.le.trans h_rs_hp') hrg')).trans
                      (f1 x hx (rp_not_mem_sub hn' rp_tl_sub_init))))))))))

private lemma rp_fg_unpack4 {wm : ℕ → ℕ} {fg : ℕ} {sh : FGShape} {S : CanonSlots sh}
    {numV numA hpLo hpHi : ℕ} {cV : Fin numV ≃ sh.Pos} {cA : Fin numA ≃ sh.Arc}
    {sp dp : sh.Arc → ℕ} (hFG : FGMem wm fg S cV cA hpLo hpHi)
    (hend : ∀ x, (cV.symm (sh.src x)).val = sp x ∧ (cV.symm (sh.dst x)).val = dp x) :
    wm (fg + 1) = numA ∧ hpLo ≤ fg ∧ fg + 4 ≤ wm (fg + 2) ∧
    wm (fg + 2) + 5 * numV ≤ wm (fg + 3) ∧ wm (fg + 3) + 3 * numA ≤ hpHi ∧
    ∀ a : Fin numA, wm (wm (fg + 3) + 3 * a.val) = sp (cA a) ∧
      wm (wm (fg + 3) + 3 * a.val + 1) = dp (cA a) ∧
      wm (wm (fg + 3) + 3 * a.val + 2) = sh.b (cA a) := by
  obtain ⟨_, h1, h2, h3, h4, h5, _, hm⟩ := hFG
  exact ⟨h1, h2, h3, h4, h5, fun a =>
    ⟨(hm a).1.trans (hend (cA a)).1, (hm a).2.1.trans (hend (cA a)).2, (hm a).2.2⟩⟩

private lemma rp_tl_inj (cf' : CanonCfg) (hd' : cf'.G.d = 64) {α β : Type*} {numA4 : ℕ}
    (cA4 : Fin numA4 ≃ α) (eArc : α ≃ cf'.G.Arc) (pairFn : α → β) (toA : β → cf'.G.Arc)
    (htr : ∀ x, toA (pairFn x) = eArc x) :
    ∀ e1 e2 : Fin numA4,
      ((canonPosEquiv cf').symm (cf'.G.arcSrc (eArc (cA4 e1)))).val * 64 +
        (toA (pairFn (cA4 e1))).1.2.val =
      ((canonPosEquiv cf').symm (cf'.G.arcSrc (eArc (cA4 e2)))).val * 64 +
        (toA (pairFn (cA4 e2))).1.2.val → e1 = e2 := by
  intro e1 e2 h; rw [htr, htr] at h
  exact cA4.injective (eArc.injective (rp_canonRest_arc_key_inj cf' hd' h))

private lemma rp_tl_finish {w R A u : ℕ} {Dc : ℕ → ℕ} (EB : ExplicitLaneSymBlockParams)
    (cf : CanonCfg) (L' : ℕ) (hd : cf.G.d = 2 ^ EB.kD) (hL : cf.G.L = EB.kD + L')
    {wm om : ℕ → ℕ} {hpLo hp0 numV0 numA2 numA4 rem : ℕ} {sh4 : FGShape}
    (cA4 : Fin numA4 ≃ sh4.Arc)
    (eArc : sh4.Arc ≃ (canonRestCfg cf EB.kD L'
      (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg hd hL).G.Arc)
    (pairFn : sh4.Arc →
      CanonRArc cf EB.kD (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg × (Fin L' → ZMod 2))
    (htr : ∀ x, canonNewArcEquiv cf EB.kD L'
      (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg hd hL (pairFn x) = eArc x)
    (hV0 : numV0 = cf.nX * cf.G.d * 2 ^ L') (h300_lo : 300 ≤ hpLo) (hLo_hp : hpLo ≤ hp0)
    (hEnd : hp0 + restToLaneParamsHeapSz (cf.nX * 2 ^ EB.kD) numV0 numA2 numA4
      (deg4SupEdgesList EB.Dg).length < 2 ^ w)
    (hrem : restToLaneParamsCost (cf.nX * 2 ^ EB.kD) numV0 numA2 numA4
      (deg4SupEdgesList EB.Dg).length w ≤ rem)
    (hrun :
      let cf' := canonRestCfg cf EB.kD L' (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg hd hL
      hp0 + (514 * (cf.nX * 2 ^ EB.kD) + 65 * (cf.nX * cf.G.d * 2 ^ L') +
        4 * numA4 + (deg4SupEdgesList EB.Dg).length + numA2) < 2 ^ w →
      RpRuns w R A u Dc (hBuildRestToLaneParams EB) wm om
        (restToLaneParamsCost (cf.nX * 2 ^ EB.kD) (cf.nX * cf.G.d * 2 ^ L') numA2 numA4
          (deg4SupEdgesList EB.Dg).length w)
        (RpTLRunPost EB cf L' hd hL wm hp0 numA2 numA4
          (fun e => ((canonPosEquiv cf').symm (cf'.G.arcSrc (eArc (cA4 e)))).val)
          (fun e => ((canonPosEquiv cf').symm (cf'.G.arcDst (eArc (cA4 e)))).val)
          (fun e => sh4.b (cA4 e)) (fun e => pairFn (cA4 e)))) :
    let hn := le_trans (two_le_degExp EB.s₀) EB.hkD
    let Rd := restData EB.kD L' hn EB.Dg cf.G ⟨hd, hL⟩
    let cf' := canonRestCfg cf EB.kD L' hn EB.Dg hd hL
    let ePos := canonRestPosEquiv cf EB.kD L' hn EB.Dg hd hL
    let cV := restNPosEquiv Rd cf.eX
    let nX' := cf.nX * 2 ^ EB.kD; let nE := (deg4SupEdgesList EB.Dg).length
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hBuildRestToLaneParams EB) wm om rem = some (wm', om, rem') ∧
      rem - restToLaneParamsCost nX' numV0 numA2 numA4 nE w ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧
      wm' dvCurNX = cf'.nX ∧ wm' dvCurD = 64 ∧ wm' dvCurL = L' ∧
      wm' dvCurNumPos = cf'.G.numPos ∧ wm' dvCurGraph = hp0 ∧
      wm' dvCurWidths = hp0 + 6 * (cf'.nX * 64) ∧
      wm' dvHeap = hp0 + restToLaneParamsHeapSz nX' numV0 numA2 numA4 nE ∧
      wm' dvCurGraph + 6 * (cf'.nX * 64) ≤ wm' dvCurWidths ∧
      wm' dvCurWidths + cf'.G.numPos * 64 ≤ wm' dvHeap ∧
      SymGraphGeomMem wm' cf' (fun f => sh4.b (eArc.symm f)) hpLo (wm' dvHeap) ∧
      300 ≤ wm' dvWorkA ∧ wm' dvWorkA + cf'.G.numPos ≤ wm' dvHeap ∧
      300 ≤ wm' dvWorkB ∧ wm' dvWorkB + 4 * numA4 ≤ wm' dvHeap ∧
      (∀ k : Fin (cf'.nX * 2 ^ cf'.G.L),
        wm' (wm' dvWorkA + k.val) = (cV.symm (ePos.symm (canonPosEquiv cf' k))).val) ∧
      (∀ e : Fin numA4, let f := eArc (cA4 e)
        wm' (wm' dvWorkB + 4 * e.val) = ((canonPosEquiv cf').symm (cf'.G.arcSrc f)).val ∧
        wm' (wm' dvWorkB + 4 * e.val + 1) = f.1.2.val ∧
        wm' (wm' dvWorkB + 4 * e.val + 2) = ((canonPosEquiv cf').symm (cf'.G.arcDst f)).val ∧
        wm' (wm' dvWorkB + 4 * e.val + 3) = (cf'.G.inSlot f.1).val) ∧
      (∀ x, 32 ≤ x → x ∉ restToLaneParamsClobs →
        (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  subst hV0; intro hn Rd cf' ePos cV nX' nE
  let numV := cf.nX * cf.G.d * 2 ^ L'
  have hnumV_eq : cf.nX * 2 ^ EB.kD * 2 ^ L' = numV :=
    congrArg (fun d => cf.nX * d * 2 ^ L') hd.symm
  have hnp_eq : cf'.G.numPos = numV := (canonCfg_numPos cf').trans hnumV_eq
  have h300_hp : 300 ≤ hp0 := le_trans h300_lo hLo_hp
  have hEnd' : hp0 + (514 * nX' + 65 * numV + 4 * numA4 + nE + numA2) < 2 ^ w := hEnd
  obtain ⟨hhp'_eq, _, _, _, _, hwd_end, hov_end, hatl_end⟩ := rp_tl_heap_bounds hEnd'
  obtain ⟨wm', rem', hev, hr, hwm', eNX, eD, eL, eNP, eG, eW, eA, eB, eHp,
    hG', hOV', hATL', hfr⟩ := hrun hEnd' rem hrem
  have hwd_e : hp0 + 6 * (nX' * 64) + numV * 64 ≤ wm' dvHeap :=
    (hwd_end.trans_eq hhp'_eq).trans_eq eHp.symm
  have hov_e : hp0 + 6 * (nX' * 64) + 64 * numV + numV ≤ wm' dvHeap :=
    (hov_end.trans_eq hhp'_eq).trans_eq eHp.symm
  have hatl_e : hp0 + 6 * (nX' * 64) + 65 * numV + 4 * numA4 ≤ wm' dvHeap :=
    (hatl_end.trans_eq hhp'_eq).trans_eq eHp.symm
  have hos : ∀ e, (canonNewArcEquiv cf EB.kD L' hn EB.Dg hd hL (pairFn (cA4 e))).1.2.val =
      (eArc (cA4 e)).1.2.val := fun e => congrArg (fun q : cf'.G.Arc => q.1.2.val) (htr (cA4 e))
  have his : ∀ e,
      (cf'.G.inSlot (canonNewArcEquiv cf EB.kD L' hn EB.Dg hd hL (pairFn (cA4 e))).1).val =
      (cf'.G.inSlot (eArc (cA4 e)).1).val :=
    fun e => congrArg (fun q : cf'.G.Arc => (cf'.G.inSlot q.1).val) (htr (cA4 e))
  have hSGeom' : SymGraphGeomMem wm' cf' (fun f => sh4.b (eArc.symm f)) hpLo (wm' dvHeap) := by
    refine ⟨eNX, eD, eL, eNP.trans hnumV_eq.symm, hLo_hp.trans_eq eG.symm,
      by rw [eG, eW]; exact le_rfl, ?_, fun ix h => by dsimp only; rw [eG]; exact hG' ix h, ?_⟩
    · rw [eW]; exact (congrArg (fun v => hp0 + 6 * (nX' * 64) + v * 64) hnumV_eq).le.trans hwd_e
    · intro ix ig h
      let f : cf'.G.Arc := ((cf'.eX ix, h), (finVecEquiv cf'.G.L).symm ig)
      let e : Fin numA4 := cA4.symm (eArc.symm f)
      have hc4 : cA4 e = eArc.symm f := cA4.apply_symm_apply _
      have hf_eq : eArc (cA4 e) = f := (congrArg eArc hc4).trans (eArc.apply_symm_apply f)
      have hsp : ((canonPosEquiv cf').symm (cf'.G.arcSrc (eArc (cA4 e)))).val =
          ix.val * 2 ^ cf'.G.L + ig.val :=
        (congrArg (fun q => ((canonPosEquiv cf').symm (cf'.G.arcSrc q)).val) hf_eq).trans
          (canonPosEquiv_symm cf' ix ig)
      have hsl : (canonNewArcEquiv cf EB.kD L' hn EB.Dg hd hL (pairFn (cA4 e))).1.2.val =
          h.val := (hos e).trans (congrArg (fun q => q.1.2.val) hf_eq)
      have hmul : (ix.val * 2 ^ cf'.G.L + ig.val) * cf'.G.d =
          (ix.val * 2 ^ cf'.G.L + ig.val) * 64 := rfl
      have haddr : wm' dvCurWidths + (ix.val * 2 ^ cf'.G.L + ig.val) * cf'.G.d + h.val =
          hp0 + 6 * (nX' * 64) +
            (((canonPosEquiv cf').symm (cf'.G.arcSrc (eArc (cA4 e)))).val * 64 +
              (canonNewArcEquiv cf EB.kD L' hn EB.Dg hd hL (pairFn (cA4 e))).1.2.val) := by
        rw [eW, hmul, hsp, hsl]; exact Nat.add_assoc _ _ _
      exact (congrArg wm' haddr).trans ((hATL' e).2.2.2.2.trans (congrArg sh4.b hc4))
  refine ⟨wm', rem', hev, hr, hwm', eNX, eD, eL, eNP.trans hnp_eq.symm, eG, eW, eHp,
    by rw [eG, eW]; exact le_rfl, by rw [eW, hnp_eq]; exact hwd_e, hSGeom',
    (rp_ge_add (rp_ge_add h300_hp (6 * (nX' * 64))) (64 * numV)).trans_eq eA.symm,
    by rw [eA, hnp_eq]; exact hov_e,
    (rp_ge_add (rp_ge_add h300_hp (6 * (nX' * 64))) (65 * numV)).trans_eq eB.symm,
    by rw [eB]; exact hatl_e,
    fun k => by
      rw [eA, hOV' k.val (k.isLt.trans_eq hnumV_eq)]
      exact (canonRest_oldV_val cf EB.kD L' hn EB.Dg hd hL k).symm,
    fun e => by
      dsimp only; rw [eB]; obtain ⟨q0, q1, q2, q3, _⟩ := hATL' e
      exact ⟨q0, q1.trans (hos e), q2, q3.trans (his e)⟩,
    fun x hx hn' hrg => hfr x hx hn' (hrg.imp_right (fun h => eHp.symm.le.trans h))⟩

lemma evalMemStmt_hBuildRestToLaneParams {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (EB : ExplicitLaneSymBlockParams)
    (cf : CanonCfg) (L' : ℕ) (hd : cf.G.d = 2 ^ EB.kD) (hL : cf.G.L = EB.kD + L')
    (b : cf.G.Arc → ℕ) {H' C₀ : ℝ}
    (Rz' : (a : (deg4_matrix_net (restData EB.kD L'
        (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg cf.G ⟨hd, hL⟩).Dg
        (restData EB.kD L'
          (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg cf.G ⟨hd, hL⟩).d_pos).I → ℕ) →
      OuterWireRealization (deg4_matrix_net (restData EB.kD L'
        (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg cf.G ⟨hd, hL⟩).Dg
        (restData EB.kD L'
          (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg cf.G ⟨hd, hL⟩).d_pos) a H' C₀)
    (ι : (restData EB.kD L' (le_trans (two_le_degExp EB.s₀) EB.hkD)
        EB.Dg cf.G ⟨hd, hL⟩).TieIdx (RestorationData.zeroSt _ b) Rz')
    {S2 : CanonSlots ((restData EB.kD L' (le_trans (two_le_degExp EB.s₀) EB.hkD)
        EB.Dg cf.G ⟨hd, hL⟩).shSubst b Rz' ι)}
    {S4 : CanonSlots (canonRestPadShapeOf cf EB.kD L'
        (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg hd hL b Rz' ι)}
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (s2Fg s4Fg dIdxP deg4P hpLo mid0 mid1 hp0 : ℕ)
    (h300_lo : 300 ≤ hpLo) (hLo0 : hpLo ≤ mid0) (h01 : mid0 ≤ mid1) (h1hp : mid1 ≤ hp0)
    (h300_dIdx : 300 ≤ dIdxP)
    (hDIdx_le : dIdxP + (netStaticWords (deg4_matrix_net EB.Dg (two_pow_pos_nat EB.kD))
      (Equiv.refl _) (deg4ProdEquiv (2 ^ EB.kD))
      (deg4EdgeEquiv EB.Dg (two_pow_pos_nat EB.kD)) dIdxP).length ≤ hp0)
    (hDIdx : ∀ i : Fin (netStaticWords (deg4_matrix_net EB.Dg (two_pow_pos_nat EB.kD))
        (Equiv.refl _) (deg4ProdEquiv (2 ^ EB.kD))
        (deg4EdgeEquiv EB.Dg (two_pow_pos_nat EB.kD)) dIdxP).length,
      wm (dIdxP + i.val) = (netStaticWords (deg4_matrix_net EB.Dg (two_pow_pos_nat EB.kD))
        (Equiv.refl _) (deg4ProdEquiv (2 ^ EB.kD))
        (deg4EdgeEquiv EB.Dg (two_pow_pos_nat EB.kD)) dIdxP)[i.val]'i.isLt)
    (h300_deg4 : 300 ≤ deg4P)
    (hDeg4_le : deg4P + (deg4RefWords EB.kD (le_trans (two_le_degExp EB.s₀) EB.hkD)
      EB.Dg deg4P).length ≤ hp0)
    (hDeg4 : ∀ i : Fin (deg4RefWords EB.kD (le_trans (two_le_degExp EB.s₀) EB.hkD)
        EB.Dg deg4P).length,
      wm (deg4P + i.val) = (deg4RefWords EB.kD (le_trans (two_le_degExp EB.s₀) EB.hkD)
        EB.Dg deg4P)[i.val]'i.isLt)
    (h2L'_half : 2 ^ L' < 2 ^ (w - 1))
    (hSGeom : SymGraphGeomMem wm cf b hpLo mid0)
    (hFG2 :
      let hn := le_trans (two_le_degExp EB.s₀) EB.hkD
      let Rd := restData EB.kD L' hn EB.Dg cf.G ⟨hd, hL⟩
      FGMem wm s2Fg S2 (restNPosEquiv Rd cf.eX)
        (substArcEquiv (N := deg4_matrix_net Rd.Dg Rd.d_pos)
          (restTieNonDemEquiv Rd b Rz' cf.eX) (restTieGrpEquiv' Rd cf.eX)) hpLo mid1)
    (hFG4 :
      let hn := le_trans (two_le_degExp EB.s₀) EB.hkD
      let Rd := restData EB.kD L' hn EB.Dg cf.G ⟨hd, hL⟩
      let numV := cf.nX * Rd.G.d * 2 ^ Rd.L'
      let numA2 := cf.nX * Rd.G.d * 2 ^ Rd.L' + cf.nX * 2 ^ Rd.L' * 2 *
        Fintype.card (deg4_matrix_net Rd.Dg Rd.d_pos).E
      let cV : Fin numV ≃ Rd.NPos := restNPosEquiv Rd cf.eX
      let cA2 : Fin numA2 ≃ (Rd.shSubst b Rz' ι).Arc :=
        substArcEquiv (N := deg4_matrix_net Rd.Dg Rd.d_pos)
          (restTieNonDemEquiv Rd b Rz' cf.eX) (restTieGrpEquiv' Rd cf.eX)
      let cA3 := mergeExtArcEquiv (sh := Rd.shSubst b Rz' ι) cA2 cV _root_.id
      FGMem wm s4Fg S4 cV (padZeroArcEquiv cA3 (restPadArcEquiv cf EB.kD L' hn EB.Dg))
        hpLo mid1)
    (hNextFg : wm dvNextFg = s2Fg) (hCurFg : wm dvCurFg = s4Fg)
    (hDIdxPtr : wm dvDIdxPtr = dIdxP) (hDeg4Ptr : wm dvDeg4Ptr = deg4P)
    (hHp : wm dvHeap = hp0)
    (hHpEnd :
      let hn := le_trans (two_le_degExp EB.s₀) EB.hkD
      let Rd := restData EB.kD L' hn EB.Dg cf.G ⟨hd, hL⟩
      let nX' := cf.nX * 2 ^ EB.kD; let numV := cf.nX * Rd.G.d * 2 ^ Rd.L'
      let nE := (deg4SupEdgesList EB.Dg).length
      let numA2 := cf.nX * Rd.G.d * 2 ^ Rd.L' + cf.nX * 2 ^ Rd.L' * 2 *
        Fintype.card (deg4_matrix_net Rd.Dg Rd.d_pos).E
      let cV : Fin numV ≃ Rd.NPos := restNPosEquiv Rd cf.eX
      let cA2 : Fin numA2 ≃ (Rd.shSubst b Rz' ι).Arc :=
        substArcEquiv (N := deg4_matrix_net Rd.Dg Rd.d_pos)
          (restTieNonDemEquiv Rd b Rz' cf.eX) (restTieGrpEquiv' Rd cf.eX)
      let numA4 := (mergeExtArcList
        (fun a => (cV.symm (_root_.id ((Rd.shSubst b Rz' ι).src (cA2 a)))).val)
        (fun a => (cV.symm (_root_.id ((Rd.shSubst b Rz' ι).dst (cA2 a)))).val) numA2).length +
        cf.nX * (refRestData EB.kD hn EB.Dg).padM * 2 * 2 ^ L'
      hp0 + restToLaneParamsHeapSz nX' numV numA2 numA4 nE < 2 ^ w)
    {rem : ℕ}
    (hrem :
      let hn := le_trans (two_le_degExp EB.s₀) EB.hkD
      let Rd := restData EB.kD L' hn EB.Dg cf.G ⟨hd, hL⟩
      let nX' := cf.nX * 2 ^ EB.kD; let numV := cf.nX * Rd.G.d * 2 ^ Rd.L'
      let nE := (deg4SupEdgesList EB.Dg).length
      let numA2 := cf.nX * Rd.G.d * 2 ^ Rd.L' + cf.nX * 2 ^ Rd.L' * 2 *
        Fintype.card (deg4_matrix_net Rd.Dg Rd.d_pos).E
      let cV : Fin numV ≃ Rd.NPos := restNPosEquiv Rd cf.eX
      let cA2 : Fin numA2 ≃ (Rd.shSubst b Rz' ι).Arc :=
        substArcEquiv (N := deg4_matrix_net Rd.Dg Rd.d_pos)
          (restTieNonDemEquiv Rd b Rz' cf.eX) (restTieGrpEquiv' Rd cf.eX)
      let numA4 := (mergeExtArcList
        (fun a => (cV.symm (_root_.id ((Rd.shSubst b Rz' ι).src (cA2 a)))).val)
        (fun a => (cV.symm (_root_.id ((Rd.shSubst b Rz' ι).dst (cA2 a)))).val) numA2).length +
        cf.nX * (refRestData EB.kD hn EB.Dg).padM * 2 * 2 ^ L'
      restToLaneParamsCost nX' numV numA2 numA4 nE w ≤ rem) :
    let hn := le_trans (two_le_degExp EB.s₀) EB.hkD
    let Rd := restData EB.kD L' hn EB.Dg cf.G ⟨hd, hL⟩
    let sh4 := canonRestPadShapeOf cf EB.kD L' hn EB.Dg hd hL b Rz' ι
    let cf' := canonRestCfg cf EB.kD L' hn EB.Dg hd hL
    let ePos := canonRestPosEquiv cf EB.kD L' hn EB.Dg hd hL
    let eArc : sh4.Arc ≃ cf'.G.Arc := canonRestArcEquivOf cf EB.kD L' hn EB.Dg hd hL b Rz' ι
    let nX' := cf.nX * 2 ^ EB.kD; let numV := cf.nX * Rd.G.d * 2 ^ Rd.L'
    let nE := (deg4SupEdgesList EB.Dg).length
    let numA2 := cf.nX * Rd.G.d * 2 ^ Rd.L' + cf.nX * 2 ^ Rd.L' * 2 *
      Fintype.card (deg4_matrix_net Rd.Dg Rd.d_pos).E
    let cV : Fin numV ≃ Rd.NPos := restNPosEquiv Rd cf.eX
    let cA2 : Fin numA2 ≃ (Rd.shSubst b Rz' ι).Arc :=
      substArcEquiv (N := deg4_matrix_net Rd.Dg Rd.d_pos)
        (restTieNonDemEquiv Rd b Rz' cf.eX) (restTieGrpEquiv' Rd cf.eX)
    let cA3 := mergeExtArcEquiv (sh := Rd.shSubst b Rz' ι) cA2 cV _root_.id
    let numA4 := (mergeExtArcList
      (fun a => (cV.symm (_root_.id ((Rd.shSubst b Rz' ι).src (cA2 a)))).val)
      (fun a => (cV.symm (_root_.id ((Rd.shSubst b Rz' ι).dst (cA2 a)))).val) numA2).length +
      cf.nX * (refRestData EB.kD hn EB.Dg).padM * 2 * 2 ^ L'
    let cA4 : Fin numA4 ≃ sh4.Arc := padZeroArcEquiv cA3 (restPadArcEquiv cf EB.kD L' hn EB.Dg)
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hBuildRestToLaneParams EB) wm om rem = some (wm', om, rem') ∧
      rem - restToLaneParamsCost nX' numV numA2 numA4 nE w ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧
      wm' dvCurNX = cf'.nX ∧ wm' dvCurD = 64 ∧ wm' dvCurL = L' ∧
      wm' dvCurNumPos = cf'.G.numPos ∧ wm' dvCurGraph = hp0 ∧
      wm' dvCurWidths = hp0 + 6 * (cf'.nX * 64) ∧
      wm' dvHeap = hp0 + restToLaneParamsHeapSz nX' numV numA2 numA4 nE ∧
      wm' dvCurGraph + 6 * (cf'.nX * 64) ≤ wm' dvCurWidths ∧
      wm' dvCurWidths + cf'.G.numPos * 64 ≤ wm' dvHeap ∧
      SymGraphGeomMem wm' cf' (fun f => sh4.b (eArc.symm f)) hpLo (wm' dvHeap) ∧
      300 ≤ wm' dvWorkA ∧ wm' dvWorkA + cf'.G.numPos ≤ wm' dvHeap ∧
      300 ≤ wm' dvWorkB ∧ wm' dvWorkB + 4 * numA4 ≤ wm' dvHeap ∧
      (∀ k : Fin (cf'.nX * 2 ^ cf'.G.L),
        wm' (wm' dvWorkA + k.val) = (cV.symm (ePos.symm (canonPosEquiv cf' k))).val) ∧
      (∀ e : Fin numA4, let f := eArc (cA4 e)
        wm' (wm' dvWorkB + 4 * e.val) = ((canonPosEquiv cf').symm (cf'.G.arcSrc f)).val ∧
        wm' (wm' dvWorkB + 4 * e.val + 1) = f.1.2.val ∧
        wm' (wm' dvWorkB + 4 * e.val + 2) = ((canonPosEquiv cf').symm (cf'.G.arcDst f)).val ∧
        wm' (wm' dvWorkB + 4 * e.val + 3) = (cf'.G.inSlot f.1).val) ∧
      (∀ x, 32 ≤ x → x ∉ restToLaneParamsClobs →
        (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro hn Rd sh4 cf' ePos eArc nX' numV nE numA2 cV cA2 cA3 numA4 cA4
  have hV0 : numV = cf.nX * cf.G.d * 2 ^ L' := rfl
  have hFG2' : FGMem wm s2Fg S2 cV cA2 hpLo mid1 := hFG2
  obtain ⟨_, h21, hlo_s2, hs2_v, hv2_a, ha2_m1, _, hmS2_0⟩ := hFG2'
  have hFG4' : FGMem wm s4Fg (sh := sh4) S4 cV cA4 hpLo mid1 := hFG4
  obtain ⟨h41, hlo_s4, hs4_v, hv4_a, ha4_m1, hmS4⟩ :=
    rp_fg_unpack4 (sh := sh4)
      (sp := fun x => ((canonPosEquiv cf').symm (cf'.G.arcSrc (eArc x))).val)
      (dp := fun x => ((canonPosEquiv cf').symm (cf'.G.arcDst (eArc x))).val)
      hFG4' (rp_canonRest_arc_ends cf EB.kD L' hn EB.Dg hd hL b Rz' ι)
  have hnumV_eq : cf.nX * 2 ^ EB.kD * 2 ^ L' = cf.nX * cf.G.d * 2 ^ L' :=
    congrArg (fun d => cf.nX * d * 2 ^ L') hd.symm
  let pairFn : sh4.Arc → CanonRArc cf EB.kD hn EB.Dg × (Fin L' → ZMod 2) :=
    fun x => canonRestArcPairEquivOf cf EB.kD L' hn EB.Dg hd hL b Rz' ι x
  have htr0 : ∀ x, canonNewArcEquiv cf EB.kD L'
      (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg hd hL (pairFn x) = eArc x := fun _ => rfl
  let psFn : Fin numA2 → ℕ :=
    fun a => (cV.symm (_root_.id ((Rd.shSubst b Rz' ι).src (cA2 a)))).val
  let pdFn : Fin numA2 → ℕ :=
    fun a => (cV.symm (_root_.id ((Rd.shSubst b Rz' ι).dst (cA2 a)))).val
  have hDec0 : RpTLDecSpec w R A u Dc cf EB.kD L' (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg
      (mergeExtArcList psFn pdFn numA2) (fun e => pairFn (cA4 e)) :=
    rp_eval_restToLaneDecodeR (R := R) (A := A) (u := u) (Dc := Dc)
      hw cf EB.kD L' hn EB.Dg hd hL b Rz' ι
  have hEnd0 : hp0 + restToLaneParamsHeapSz (cf.nX * 2 ^ EB.kD) numV numA2 numA4
      (deg4SupEdgesList EB.Dg).length < 2 ^ w := hHpEnd
  have hrem0 : restToLaneParamsCost (cf.nX * 2 ^ EB.kD) numV numA2 numA4
      (deg4SupEdgesList EB.Dg).length w ≤ rem := hrem
  clear hFG2 hFG4 hHpEnd hrem; clear_value cA4 eArc pairFn
  clear cA3; clear_value numA4 cA2 numA2
  refine rp_tl_finish EB cf L' hd hL (sh4 := sh4) (numV0 := numV) (numA2 := numA2)
    (numA4 := numA4) cA4 eArc pairFn htr0 hV0 h300_lo
    (le_trans hLo0 (le_trans h01 h1hp)) hEnd0 hrem0 (fun hEnd' => ?_)
  exact rp_eval_restToLane_run (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
    hw EB cf L' hd hL b hwm s2Fg s4Fg dIdxP deg4P hpLo mid0 mid1 hp0 numA2 numA4 psFn pdFn
    (fun e => ((canonPosEquiv cf').symm (cf'.G.arcSrc (eArc (cA4 e)))).val)
    (fun e => ((canonPosEquiv cf').symm (cf'.G.arcDst (eArc (cA4 e)))).val)
    (fun e => sh4.b (cA4 e)) (fun e => pairFn (cA4 e))
    h300_lo hLo0 h01 h1hp h300_dIdx hDIdx_le hDIdx h300_deg4 hDeg4_le hDeg4 h2L'_half hSGeom
    h21 hlo_s2 hs2_v (le_trans (congrArg (fun v => wm (s2Fg + 2) + 5 * v) hV0.symm).le hv2_a)
    ha2_m1 (fun a => ⟨(hmS2_0 a).1, (hmS2_0 a).2.1⟩)
    h41 hlo_s4 hs4_v (le_trans (congrArg (fun v => wm (s4Fg + 2) + 5 * v) hV0.symm).le hv4_a)
    ha4_m1 hmS4
    (fun e => ((canonPosEquiv cf').symm (cf'.G.arcSrc (eArc (cA4 e)))).isLt.trans_eq hnumV_eq)
    (rp_tl_inj cf' rfl cA4 eArc pairFn
      (canonNewArcEquiv cf EB.kD L' (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg hd hL) htr0)
    hDec0 hNextFg hCurFg hDIdxPtr hDeg4Ptr hHp hEnd'

private def rpIsSafePart2Slot (x : ℕ) : Bool :=
  decide (32 ≤ x ∧ x < 300) && !decide (32 ≤ x ∧ x ≤ 48) && !decide (50 ≤ x ∧ x ≤ 53) &&
  !decide (60 ≤ x ∧ x ≤ 77) && !decide (98 ≤ x ∧ x ≤ 236) && !decide (x = 265) &&
  !decide (270 ≤ x ∧ x ≤ 277) && !decide (x = dvWorkD)

private lemma rp_part2_clobs_noPersistent : restToLaneParamsClobs.all rpIsSafePart2Slot = true :=
  rfl

end MemStmtDiag

end Superlinear.CompressionBridge
