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

public import Superlinear.CompressionBridge.CompressionDiagSubstPlanDef
public import Superlinear.CompressionBridge.CompressionDiagStepHelpersBase
public import Superlinear.CompressionBridge.CompressionDiagExecFG
public import Superlinear.CompressionBridge.CompressionDiagCanonPure3

/-!
# Compression-to-Diag `canonRest` Parameter Builders, Part 1 (`St3`, `St4`)

RAM parameter-array builders for Moves 3 and 4 of canonical restoration:
- `hBuildRestMergeParams` (Move 3, `merge id` with singleton children `[⟨p, rfl⟩]`),
- `hBuildRestPadParams` (Move 4, `padZero` over `CanonRestPadArc`).

Also defines `hBuildRestToLaneParams` (Move 5) and its syntactic lemmas (`AllSlotsLt`,
`maxConst`, `NoStoreOut`, heap size, cost, and clobber list). Its execution theorem
`evalMemStmt_hBuildRestToLaneParams` lives in `CompressionDiagRestParams.lean`, which
publicly re-exports this module.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

section MemStmtDiag

/-! ### Private `AllSlotsLt`, `maxConst`, `NoStoreOut`, and `RpRuns` Micro-Lemmas -/

private def rpVarsInB : HExpr → Bool
  | .const _ => true
  | .var s => decide (32 ≤ s ∧ s < 300)
  | .bin _ e1 e2 => rpVarsInB e1 && rpVarsInB e2
  | .load e => rpVarsInB e
  | .descr e => rpVarsInB e

private lemma rp_vi {w : ℕ} (h300 : 300 ≤ 2 ^ w) :
    ∀ {e : HExpr}, rpVarsInB e = true → e.VarsIn 32 (2 ^ w)
  | .const _, _ => trivial
  | .var _, h => by
    simp only [rpVarsInB, decide_eq_true_eq] at h
    exact ⟨h.1, lt_of_lt_of_le h.2 h300⟩
  | .bin _ _ _, h => by
    simp only [rpVarsInB, Bool.and_eq_true] at h
    exact ⟨rp_vi h300 h.1, rp_vi h300 h.2⟩
  | .load e, h => rp_vi (e := e) h300 h
  | .descr e, h => rp_vi (e := e) h300 h

private lemma rp_assign_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w)
    {dst : ℕ} {e : HExpr} (hd : dst < 300) (hsp : e.depth ≤ 32) (hv : rpVarsInB e = true) :
    (hAssign dst e).AllSlotsLt (2 ^ w) :=
  hAssign_allSlotsLt w dst e (lt_of_lt_of_le hd h300) h32 hsp (rp_vi h300 hv)

private lemma rp_store_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w)
    {a v : HExpr} (h1 : a.depth ≤ 32) (h2 : 1 + v.depth ≤ 32)
    (hva : rpVarsInB a = true) (hvv : rpVarsInB v = true) :
    (hStore a v).AllSlotsLt (2 ^ w) :=
  hStore_allSlotsLt w a v h32 h1 h2 (rp_vi h300 hva) (rp_vi h300 hvv)

private lemma rp_for_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w)
    {idx bnd : ℕ} {lo hi : HExpr} {body : MemStmt}
    (hi1 : 32 ≤ idx ∧ idx < 300) (hb : bnd < 300)
    (dlo : lo.depth ≤ 32) (dhi : hi.depth ≤ 32)
    (vlo : rpVarsInB lo = true) (vhi : rpVarsInB hi = true)
    (hB : body.AllSlotsLt (2 ^ w)) :
    (hForRange idx bnd lo hi body).AllSlotsLt (2 ^ w) :=
  hForRange_allSlotsLt w idx bnd lo hi body h32 ⟨hi1.1, lt_of_lt_of_le hi1.2 h300⟩
    (lt_of_lt_of_le hb h300) dlo dhi (rp_vi h300 vlo) (rp_vi h300 vhi) hB

private lemma rp_if_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w)
    {e : HExpr} {s1 s2 : MemStmt} (de : e.depth ≤ 32) (ve : rpVarsInB e = true)
    (h1 : s1.AllSlotsLt (2 ^ w)) (h2 : s2.AllSlotsLt (2 ^ w)) :
    (hIfZero e s1 s2).AllSlotsLt (2 ^ w) :=
  hIfZero_allSlotsLt w e s1 s2 h32 de (rp_vi h300 ve) h1 h2

private lemma rp_seq_slt {B : ℕ} {s1 s2 : MemStmt}
    (h1 : s1.AllSlotsLt B) (h2 : s2.AllSlotsLt B) : (MemStmt.seq s1 s2).AllSlotsLt B :=
  ⟨h1, h2⟩

private lemma rp_nop_slt {B : ℕ} : (MemStmt.nop).AllSlotsLt B := trivial

private lemma rp_assign_mc {Bnd K dst : ℕ} {e : HExpr} (hK : K < Bnd) (he : e.maxConst ≤ K) :
    (hAssign dst e).maxConst < Bnd := by
  rw [hAssign_maxConst]; exact lt_of_le_of_lt he hK

private lemma rp_store_mc {Bnd K : ℕ} {a v : HExpr} (hK : K < Bnd)
    (ha : a.maxConst ≤ K) (hv : v.maxConst ≤ K) : (hStore a v).maxConst < Bnd := by
  rw [hStore_maxConst]; exact max_lt (lt_of_le_of_lt ha hK) (lt_of_le_of_lt hv hK)

private lemma rp_for_mc {Bnd K idx bnd : ℕ} {lo hi : HExpr} {body : MemStmt}
    (h1 : 1 < Bnd) (hK : K < Bnd) (hlo : lo.maxConst ≤ K) (hhi : hi.maxConst ≤ K)
    (hB : body.maxConst < Bnd) : (hForRange idx bnd lo hi body).maxConst < Bnd := by
  rw [hForRange_maxConst]
  exact max_lt (lt_of_le_of_lt hlo hK) (max_lt (lt_of_le_of_lt hhi hK) (max_lt h1 hB))

private lemma rp_if_mc {Bnd K : ℕ} {e : HExpr} {s1 s2 : MemStmt} (hK : K < Bnd)
    (he : e.maxConst ≤ K) (h1 : s1.maxConst < Bnd) (h2 : s2.maxConst < Bnd) :
    (hIfZero e s1 s2).maxConst < Bnd := by
  rw [hIfZero_maxConst]; exact max_lt (lt_of_le_of_lt he hK) (max_lt h1 h2)

private lemma rp_seq_mc {Bnd : ℕ} {s1 s2 : MemStmt}
    (h1 : s1.maxConst < Bnd) (h2 : s2.maxConst < Bnd) : (MemStmt.seq s1 s2).maxConst < Bnd :=
  max_lt h1 h2

private lemma rp_nop_mc {Bnd : ℕ} (h0 : 0 < Bnd) : (MemStmt.nop).maxConst < Bnd := h0

private lemma rp_seq_nso {s1 s2 : MemStmt}
    (h1 : s1.NoStoreOut = true) (h2 : s2.NoStoreOut = true) :
    (MemStmt.seq s1 s2).NoStoreOut = true := by
  simp [MemStmt.NoStoreOut, h1, h2]

private lemma rp_nop_nso : (MemStmt.nop).NoStoreOut = true := rfl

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

private lemma rp_all_lt300 {l : List ℕ} (hl : rpAllLt300B l = true) :
    ∀ x ∈ l, x < 300 := fun x hx => of_decide_eq_true (List.all_eq_true.mp hl x hx)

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

private lemma rp_s_add_c_c {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (p c v : ℕ) {a : ℕ} {wm om : ℕ → ℕ} (hp : rpSlotB p = true)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm p = a) (hlt : a + c < 2 ^ w) (hvw : v < 2 ^ w) :
    RpLin w R A u Dc (hStore (eAdd (eV p) (eC c)) (eC v)) wm om 0 140
      (fun wm' => wm' (a + c) = v ∧ ∀ x, 32 ≤ x → x ≠ a + c → wm' x = wm x) :=
  rp_store hw hwm (by simp [HExpr.depth]) (by simp [HExpr.depth])
    ⟨rp_slot_vi hw hp, trivial⟩ trivial ⟨trivial, trivial⟩ trivial
    (evalHExpr_add (rp_ev_v ha) (evalHExpr_const (by omega)) hlt) (evalHExpr_const hvw)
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

/-! ### Part 1a: `hBuildRestMergeParams` (`canonRest` Move 3, `merge id`) -/

/-- Loop body of `hBuildRestMergeParams`: sets `pi[i] = i` and `chHdr[i] = (pi + i, 1)`. -/
def restMergeParamsBody : MemStmt :=
  mSeqList [
    hAssign dvTmp1 (eAdd (eV dvWorkA) (eV dvI)),
    hStore (eV dvTmp1) (eV dvI),
    hAssign dvTmp2 (eAdd (eV dvWorkB) (eMul (eV dvI) (eC 2))),
    hStore (eV dvTmp2) (eV dvTmp1),
    hStore (eAdd (eV dvTmp2) (eC 1)) (eC 1)
  ]

/-- Builds `piPtr` and singleton `chHdrPtr` for `merge id` (`canonRest` Move 3). -/
def hBuildRestMergeParams : MemStmt :=
  mSeqList [
    hAssign dvP2 (eLoad (eV dvCurFg)),
    hAssign dvWorkA (eV dvHeap),
    hAssign dvWorkB (eAdd (eV dvWorkA) (eV dvP2)),
    hAssign dvHeap (eAdd (eV dvWorkB) (eMul (eV dvP2) (eC 2))),
    hForRange dvI dvIBnd (eC 0) (eV dvP2) restMergeParamsBody
  ]

/-- Heap words allocated by `hBuildRestMergeParams`. -/
def restMergeParamsHeapSz (numV : ℕ) : ℕ := 3 * numV

/-- Fuel bound for `hBuildRestMergeParams`. -/
def restMergeParamsCost (numV w : ℕ) : ℕ :=
  100 * w + 700 + numV * (100 * w + 900)

/-- Scalar slots modified by `hBuildRestMergeParams`. -/
def restMergeParamsClobs : List ℕ :=
  [dvHeap, dvI, dvIBnd, dvTmp1, dvTmp2, dvP2, dvWorkA, dvWorkB]

lemma restMergeParamsClobs_lt : ∀ x ∈ restMergeParamsClobs, x < 300 :=
  rp_all_lt300 rfl

private lemma restMergeParamsBody_noStoreOut : restMergeParamsBody.NoStoreOut = true := by
  dsimp only [restMergeParamsBody, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_nso
    | with_reducible exact hAssign_noStoreOut _ _
    | with_reducible exact hStore_noStoreOut _ _

lemma hBuildRestMergeParams_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w) :
    hBuildRestMergeParams.AllSlotsLt (2 ^ w) := by
  dsimp only [hBuildRestMergeParams, restMergeParamsBody, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_slt
    | (with_reducible apply rp_assign_slt h32 h300) <;> decide
    | (with_reducible apply rp_store_slt h32 h300) <;> decide
    | (with_reducible apply rp_for_slt h32 h300); decide; decide; decide; decide; decide; decide

lemma hBuildRestMergeParams_maxConst {Bnd : ℕ} (h2 : 2 < Bnd) :
    hBuildRestMergeParams.maxConst < Bnd := by
  have h1 : 1 < Bnd := by omega
  dsimp only [hBuildRestMergeParams, restMergeParamsBody, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_mc
    | (with_reducible apply rp_assign_mc h2); decide
    | (with_reducible apply rp_store_mc h2) <;> decide
    | (with_reducible apply rp_for_mc h1 h2); decide; decide

lemma hBuildRestMergeParams_noStoreOut : hBuildRestMergeParams.NoStoreOut = true := by
  dsimp only [hBuildRestMergeParams, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_nso
    | with_reducible exact hAssign_noStoreOut _ _
    | with_reducible exact hForRange_noStoreOut _ _ _ _ restMergeParamsBody_noStoreOut

private lemma rp_merge_init_arith {hp0 numV B : ℕ} (hEnd : hp0 + 3 * numV < B) :
    hp0 + numV < B ∧ hp0 + numV + 2 * numV < B ∧
      hp0 + numV + 2 * numV = hp0 + 3 * numV ∧
      hp0 + numV ≤ hp0 + 3 * numV ∧ hp0 + numV + 2 * numV ≤ hp0 + 3 * numV := by
  omega

private lemma rp_merge_ch_le {hp0 numV k : ℕ} (hk : k < numV) :
    hp0 + k + 1 ≤ hp0 + 3 * numV := by
  omega

private lemma rp_merge_disj {hp0 numV j k : ℕ} (hjk : j < k) (hk : k < numV) :
    (hp0 + j ≠ hp0 + k ∧ hp0 + j ≠ hp0 + numV + 2 * k ∧
      hp0 + j ≠ hp0 + numV + 2 * k + 1) ∧
    (hp0 + numV + 2 * j ≠ hp0 + k ∧ hp0 + numV + 2 * j ≠ hp0 + numV + 2 * k ∧
      hp0 + numV + 2 * j ≠ hp0 + numV + 2 * k + 1) ∧
    (hp0 + numV + 2 * j + 1 ≠ hp0 + k ∧ hp0 + numV + 2 * j + 1 ≠ hp0 + numV + 2 * k ∧
      hp0 + numV + 2 * j + 1 ≠ hp0 + numV + 2 * k + 1) := by
  omega

private lemma rp_merge_out {hp0 numV k x : ℕ} (hk : k < numV)
    (hrg : x < hp0 ∨ hp0 + 3 * numV ≤ x) :
    x ≠ hp0 + k ∧ x ≠ hp0 + numV + 2 * k ∧ x ≠ hp0 + numV + 2 * k + 1 := by
  omega

private lemma rp_merge_cost_le (numV w : ℕ) :
    (0 * w + 80) + ((0 * w + 50) + ((0 * w + 120) +
      ((66 * w + 210) + (150 + numV * (66 * w + 630 + 180))))) ≤
      restMergeParamsCost numV w := by
  dsimp only [restMergeParamsCost]
  have hm : numV * (66 * w + 630 + 180) ≤ numV * (100 * w + 900) :=
    Nat.mul_le_mul_left numV (by omega)
  omega

private lemma rp_eval_restMergeBody {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w) {k numV hp0 : ℕ}
    (h300 : 300 ≤ hp0) (hk : k < numV) (hEnd : hp0 + 3 * numV < 2 ^ w)
    (hA : wm dvWorkA = hp0) (hB : wm dvWorkB = hp0 + numV) (hI : wm dvI = k) :
    RpLin w R A u Dc restMergeParamsBody wm om 66 630 (fun w' =>
      w' (hp0 + k) = k ∧
      w' (hp0 + numV + 2 * k) = hp0 + k ∧
      w' (hp0 + numV + 2 * k + 1) = 1 ∧
      ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2] →
        x ≠ hp0 + k → x ≠ hp0 + numV + 2 * k → x ≠ hp0 + numV + 2 * k + 1 →
        w' x = wm x) := by
  have hpi3 : 300 ≤ hp0 + k := rp_ge_add h300 k
  have hch3 : 300 ≤ hp0 + numV + 2 * k := rp_ge_add (rp_ge_add h300 numV) (2 * k)
  have hpi_w : hp0 + k < 2 ^ w := by omega
  have hch_w : hp0 + numV + 2 * k < 2 ^ w := by omega
  have hch1_w : hp0 + numV + 2 * k + 1 < 2 ^ w := by omega
  have h1_w : 1 < 2 ^ w := by omega
  have hne_pc : hp0 + k ≠ hp0 + numV + 2 * k := by omega
  have hne_pc1 : hp0 + k ≠ hp0 + numV + 2 * k + 1 := by omega
  have hne_cc1 : hp0 + numV + 2 * k ≠ hp0 + numV + 2 * k + 1 := by omega
  dsimp only [restMergeParamsBody, mSeqList]
  refine rp_bind hw hwm
    (rp_a_add_v hw dvTmp1 dvWorkA dvI rfl rfl hwm hA hI hpi_w) ?_
  rintro s1 hs1 ⟨u1, g1⟩
  refine rp_bind hw hs1
    (rp_s_v_v hw dvTmp1 dvI rfl rfl hs1 u1 (rp_fr g1 rfl hI)) ?_
  rintro s2 hs2 ⟨u2, g2⟩
  refine rp_bind hw hs2
    (rp_a_add_mul_c hw dvTmp2 dvWorkB dvI 2 rfl rfl (by decide) hs2
      (rp_fr_hp g2 hpi3 rfl (rp_fr g1 rfl hB))
      (rp_fr_hp g2 hpi3 rfl (rp_fr g1 rfl hI)) hch_w) ?_
  rintro s3 hs3 ⟨u3, g3⟩
  refine rp_bind hw hs3
    (rp_s_v_v hw dvTmp2 dvTmp1 rfl rfl hs3 u3
      (rp_fr g3 rfl (rp_fr_hp g2 hpi3 rfl u1))) ?_
  rintro s4 hs4 ⟨u4, g4⟩
  refine rp_post
    (rp_s_add_c_c hw dvTmp2 1 1 rfl hs4 (rp_fr_hp g4 hch3 rfl u3) hch1_w h1_w)
    fun s5 _ ⟨u5, g5⟩ => ?_
  refine ⟨(g5 _ (rp_ge32 hpi3) hne_pc1).trans
      ((g4 _ (rp_ge32 hpi3) hne_pc).trans (rp_fr_ge g3 rfl hpi3 u2)),
    (g5 _ (rp_ge32 hch3) hne_cc1).trans u4, u5,
    fun x hx hn n1 n2 n3 =>
      (g5 x hx n3).trans ((g4 x hx n2).trans ((g3 x hx (rp_ne_mem hn rfl)).trans
        ((g2 x hx n1).trans (g1 x hx (rp_ne_mem hn rfl)))))⟩

lemma evalMemStmt_hBuildRestMergeParams {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {sh : FGShape} {numV : ℕ} (cV : Fin numV ≃ sh.Pos)
    (children : ∀ p : sh.Pos, List {v : sh.Pos // _root_.id v = p})
    (hch : ∀ p, children p = [⟨p, rfl⟩])
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (oldFg hp0 : ℕ) (h32_fg : 32 ≤ oldFg) (h300_hp : 300 ≤ hp0)
    (hFg : wm dvCurFg = oldFg) (hFgNumV : wm oldFg = numV) (hHp : wm dvHeap = hp0)
    (hHpEnd : hp0 + restMergeParamsHeapSz numV < 2 ^ w)
    {rem : ℕ} (hrem : restMergeParamsCost numV w ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc hBuildRestMergeParams wm om rem = some (wm', om, rem') ∧
      rem - restMergeParamsCost numV w ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      wm' dvP2 = numV ∧
      wm' dvWorkA = hp0 ∧
      wm' dvWorkB = hp0 + numV ∧
      wm' dvHeap = hp0 + restMergeParamsHeapSz numV ∧
      300 ≤ wm' dvWorkA ∧ wm' dvWorkA + numV ≤ wm' dvHeap ∧
      300 ≤ wm' dvWorkB ∧ wm' dvWorkB + 2 * numV ≤ wm' dvHeap ∧
      (∀ vIdx : Fin numV, wm' (wm' dvWorkA + vIdx.val) = (cV.symm (_root_.id (cV vIdx))).val) ∧
      (∀ wIdx : Fin numV,
        let ch := children (cV wIdx)
        let chP := wm' (wm' dvWorkB + 2 * wIdx.val)
        wm' (wm' dvWorkB + 2 * wIdx.val + 1) = ch.length ∧
        (0 < ch.length → 300 ≤ chP ∧ chP + ch.length ≤ wm' dvHeap) ∧
        ∀ i : Fin ch.length, wm' (chP + i.val) = (cV.symm (ch[i.val]'i.isLt).1).val) ∧
      (∀ x, 32 ≤ x → x ∉ restMergeParamsClobs →
        (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  dsimp only [restMergeParamsHeapSz] at hHpEnd ⊢
  obtain ⟨h1_w, h2_w, h2_eq, h1_le, h2_le⟩ := rp_merge_init_arith hHpEnd
  let lClobs : List ℕ := [dvI, dvIBnd, dvTmp1, dvTmp2]
  have hrun : RpRuns w R A u Dc hBuildRestMergeParams wm om (restMergeParamsCost numV w)
      (fun w' =>
        w' dvP2 = numV ∧ w' dvWorkA = hp0 ∧ w' dvWorkB = hp0 + numV ∧
        w' dvHeap = hp0 + 3 * numV ∧
        (∀ j < numV, w' (hp0 + j) = j ∧ w' (hp0 + numV + 2 * j) = hp0 + j ∧
          w' (hp0 + numV + 2 * j + 1) = 1) ∧
        (∀ x, 32 ≤ x → x ∉ restMergeParamsClobs →
          (x < hp0 ∨ hp0 + 3 * numV ≤ x) → w' x = wm x)) := by
    dsimp only [hBuildRestMergeParams, mSeqList]
    refine rp_weaken (c' := (0 * w + 80) + ((0 * w + 50) + ((0 * w + 120) +
        ((66 * w + 210) + (150 + numV * (66 * w + 630 + 180)))))) ?_
        (rp_merge_cost_le numV w)
    refine rp_bind_r hw hwm
      (rp_of_lin (rp_a_load_v hw dvP2 dvCurFg rfl hwm hFg h32_fg hFgNumV)) ?_
    rintro w1 hw1 ⟨v1, f1⟩
    refine rp_bind_r hw hw1
      (rp_of_lin (rp_a_v hw dvWorkA dvHeap rfl hw1 (rp_fr f1 rfl hHp))) ?_
    rintro w2 hw2 ⟨v2, f2⟩
    have h2p : w2 dvP2 = numV := rp_fr f2 rfl v1
    refine rp_bind_r hw hw2
      (rp_of_lin (rp_a_add_v hw dvWorkB dvWorkA dvP2 rfl rfl hw2 v2 h2p h1_w)) ?_
    rintro w3 hw3 ⟨v3, f3⟩
    have h3p : w3 dvP2 = numV := rp_fr f3 rfl h2p
    refine rp_bind_r hw hw3 (rp_of_lin
      (rp_a_add_mul_c hw dvHeap dvWorkB dvP2 2 rfl rfl (by decide) hw3 v3 h3p h2_w)) ?_
    rintro w4 hw4 ⟨v4, f4⟩
    have h4p : w4 dvP2 = numV := rp_fr f4 rfl h3p
    have h4a : w4 dvWorkA = hp0 := rp_fr f4 rfl (rp_fr f3 rfl v2)
    have h4b : w4 dvWorkB = hp0 + numV := rp_fr f4 rfl v3
    have h4h : w4 dvHeap = hp0 + 3 * numV := v4.trans h2_eq
    let Inv : ℕ → (ℕ → ℕ) → Prop := fun k wk =>
      (∀ j < k, wk (hp0 + j) = j ∧ wk (hp0 + numV + 2 * j) = hp0 + j ∧
        wk (hp0 + numV + 2 * j + 1) = 1) ∧
      (∀ x, 32 ≤ x → x ∉ lClobs → (x < hp0 ∨ hp0 + 3 * numV ≤ x) → wk x = w4 x)
    refine rp_post_r (rp_for0_v hw dvI dvIBnd dvP2 (stepCost := 66 * w + 630)
      rfl rfl rfl (by decide) (by decide) restMergeParamsBody_noStoreOut hw4 h4p Inv
      ?_ ?_ ?_) ?_
    · intro k wa wb heq ⟨hj, hf⟩
      refine ⟨fun j hjk => ?_, fun x hx hn hrg =>
        (heq x hx (rp_ne_mem hn rfl) (rp_ne_mem hn rfl)).symm.trans (hf x hx hn hrg)⟩
      obtain ⟨a0, a1, a2⟩ := hj j hjk
      have hp1 : 300 ≤ hp0 + j := rp_ge_add h300_hp j
      have hc1 : 300 ≤ hp0 + numV + 2 * j := rp_ge_add (rp_ge_add h300_hp numV) (2 * j)
      exact ⟨(rp_heq_hp rfl rfl heq hp1).trans a0,
        (rp_heq_hp rfl rfl heq hc1).trans a1,
        (rp_heq_hp rfl rfl heq (rp_ge_add hc1 1)).trans a2⟩
    · exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
    · intro k w0 om0 hk ⟨hj, hf⟩ hki hkb hw0
      have hpi3 : 300 ≤ hp0 + k := rp_ge_add h300_hp k
      have hch3 : 300 ≤ hp0 + numV + 2 * k := rp_ge_add (rp_ge_add h300_hp numV) (2 * k)
      have hch1 : 300 ≤ hp0 + numV + 2 * k + 1 := rp_ge_add hch3 1
      refine rp_post_r (rp_of_lin (rp_eval_restMergeBody hw hw0 h300_hp hk hHpEnd
        (rp_fr_clob_rg hf h300_hp rfl rfl h4a)
        (rp_fr_clob_rg hf h300_hp rfl rfl h4b) hki))
        fun s5 _ ⟨u0, u1, u2, g⟩ => ?_
      refine ⟨(g dvI (by decide) (rp_not_in rfl) (rp_lt_ne_300 rfl hpi3)
          (rp_lt_ne_300 rfl hch3) (rp_lt_ne_300 rfl hch1)).trans hki,
        (g dvIBnd (by decide) (rp_not_in rfl) (rp_lt_ne_300 rfl hpi3)
          (rp_lt_ne_300 rfl hch3) (rp_lt_ne_300 rfl hch1)).trans hkb,
        fun j hjk => ?_, fun x hx hn hrg => ?_⟩
      · by_cases hje : j = k
        · subst hje; exact ⟨u0, u1, u2⟩
        · have hjlt : j < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hjk) hje
          obtain ⟨a0, a1, a2⟩ := hj j hjlt
          obtain ⟨⟨d00, d01, d02⟩, ⟨d10, d11, d12⟩, ⟨d20, d21, d22⟩⟩ := rp_merge_disj hjlt hk
          have hpj : 300 ≤ hp0 + j := rp_ge_add h300_hp j
          have hcj : 300 ≤ hp0 + numV + 2 * j := rp_ge_add (rp_ge_add h300_hp numV) (2 * j)
          have hcj1 : 300 ≤ hp0 + numV + 2 * j + 1 := rp_ge_add hcj 1
          exact ⟨(g _ (rp_ge32 hpj) (rp_not_mem_300 rfl hpj) d00 d01 d02).trans a0,
            (g _ (rp_ge32 hcj) (rp_not_mem_300 rfl hcj) d10 d11 d12).trans a1,
            (g _ (rp_ge32 hcj1) (rp_not_mem_300 rfl hcj1) d20 d21 d22).trans a2⟩
      · obtain ⟨n1, n2, n3⟩ := rp_merge_out hk hrg
        exact (g x hx (rp_not_mem_sub hn rfl) n1 n2 n3).trans (hf x hx hn hrg)
    · intro w5 _ ⟨hj, hf⟩
      refine ⟨rp_fr_clob_rg hf h300_hp rfl rfl h4p,
        rp_fr_clob_rg hf h300_hp rfl rfl h4a,
        rp_fr_clob_rg hf h300_hp rfl rfl h4b,
        rp_fr_clob_rg hf h300_hp rfl rfl h4h, hj, fun x hx hn hrg =>
          (hf x hx (rp_not_mem_sub hn rfl) hrg).trans
            ((f4 x hx (rp_ne_mem hn rfl)).trans ((f3 x hx (rp_ne_mem hn rfl)).trans
              ((f2 x hx (rp_ne_mem hn rfl)).trans (f1 x hx (rp_ne_mem hn rfl)))))⟩
  obtain ⟨wm', rem', hev, hr, hwm', hp2, hwa, hwb, hwh, hj, hfr⟩ := hrun rem hrem
  refine ⟨wm', rem', hev, hr, hwm', hp2, hwa, hwb, hwh,
    hwa ▸ h300_hp, by rw [hwa, hwh]; exact h1_le,
    hwb ▸ rp_ge_add h300_hp numV, by rw [hwb, hwh]; exact h2_le,
    fun vIdx => by
      rw [hwa, (hj vIdx.val vIdx.isLt).1]
      exact (congrArg Fin.val (cV.symm_apply_apply vIdx)).symm,
    fun wIdx => by
      rw [hwb, hwh, hch (cV wIdx)]
      obtain ⟨a0, a1, a2⟩ := hj wIdx.val wIdx.isLt
      refine ⟨a2, fun _ => ?_, fun i => ?_⟩
      · rw [a1]; exact ⟨rp_ge_add h300_hp wIdx.val, rp_merge_ch_le wIdx.isLt⟩
      · have hi0 : i.val = 0 := Nat.lt_one_iff.mp i.isLt
        rw [a1]
        simp only [hi0, Nat.add_zero, a0, List.getElem_cons_zero, Equiv.symm_apply_apply],
    fun x hx hn hrg => hfr x hx hn (hwh ▸ hrg)⟩

/-! ### Part 1b: `hBuildRestPadParams` (`canonRest` Move 4, `padZero`) -/

/-- Loads `D, padM, padListP` and computes `P = 2 ^ L'` for `hBuildRestPadParams`. -/
def restPadInitA1 (EB : ExplicitLaneSymBlockParams) : MemStmt :=
  mSeqList [
    hAssign dvTmp1 (eC EB.kD),
    hAssign dvTmp2 (eSub (eV dvCurL) (eV dvTmp1)),
    hAssign dvWorkH (eShl (eC 1) (eV dvTmp2)),
    hAssign dvWorkE (eLoad (eV dvDeg4Ptr)),
    hAssign dvWorkF (eLoad (eAdd (eV dvDeg4Ptr) (eC 1))),
    hAssign dvWorkG (eLoad (eAdd (eV dvDeg4Ptr) (eC 4)))
  ]

/-- Computes `numV` (`dvP2`) and `numZ` (`dvTmpD`) for `hBuildRestPadParams`. -/
def restPadInitA2 : MemStmt :=
  mSeqList [
    hAssign dvTmp1 (eMul (eV dvCurNX) (eV dvWorkE)),
    hAssign dvP2 (eMul (eV dvTmp1) (eV dvWorkH)),
    hAssign dvTmp1 (eMul (eV dvCurNX) (eV dvWorkF)),
    hAssign dvTmp1 (eMul (eV dvTmp1) (eC 2)),
    hAssign dvTmpD (eMul (eV dvTmp1) (eV dvWorkH))
  ]

/-- Second half of `hBuildRestPadParams` init: allocates headers, `zArcIn`, and stride-64 bodies. -/
def restPadInitB : MemStmt :=
  mSeqList [
    hAssign dvWorkA (eV dvHeap),
    hAssign dvWorkB (eAdd (eV dvWorkA) (eMul (eV dvP2) (eC 2))),
    hAssign dvWorkC (eAdd (eV dvWorkB) (eMul (eV dvP2) (eC 2))),
    hAssign dvP0 (eAdd (eV dvWorkC) (eMul (eV dvTmpD) (eC 3))),
    hAssign dvP1 (eAdd (eV dvP0) (eMul (eV dvP2) (eC 64))),
    hAssign dvHeap (eAdd (eV dvP1) (eMul (eV dvP2) (eC 64)))
  ]

/-- Decodes `z = dvI` into `ig (Tmp1), ix (Tmp2), dir (Tmp3), k (Tmp4)`. -/
def restPadArcDec : MemStmt :=
  mSeqList [
    hAssign dvTmp1 (eMod (eV dvI) (eV dvWorkH)),
    hAssign dvTmp2 (eDiv (eV dvI) (eV dvWorkH)),
    hAssign dvTmp3 (eMod (eV dvTmp2) (eC 2)),
    hAssign dvTmp2 (eDiv (eV dvTmp2) (eC 2)),
    hAssign dvTmp4 (eMod (eV dvTmp2) (eV dvWorkF)),
    hAssign dvTmp2 (eDiv (eV dvTmp2) (eV dvWorkF))
  ]

/-- Loads oriented padding endpoints `s (Tmp7), t (Tmp8)` for `(k = Tmp4, dir = Tmp3)`. -/
def restPadArcEnds : MemStmt :=
  mSeqList [
    hAssign dvTmp5 (eAdd (eV dvTmp4) (eV dvWorkF)),
    hAssign dvTmp5 (eLoad (eAdd (eV dvWorkG) (eV dvTmp5))),
    hAssign dvTmp6 (eLoad (eAdd (eV dvWorkG) (eV dvTmp4))),
    hIfZero (eV dvTmp3)
      (mSeqList [hAssign dvTmp7 (eV dvTmp5), hAssign dvTmp8 (eV dvTmp6)])
      (mSeqList [hAssign dvTmp7 (eV dvTmp6), hAssign dvTmp8 (eV dvTmp5)])
  ]

/-- Computes `src (Tmp7), dst (Tmp8)` and stores `(src, dst, 0)` at `zArcIn[3 * dvI]`. -/
def restPadArcStore : MemStmt :=
  mSeqList [
    hAssign dvTmp2 (eMul (eV dvTmp2) (eV dvWorkE)),
    hAssign dvTmp7 (eAdd (eV dvTmp2) (eV dvTmp7)),
    hAssign dvTmp7 (eMul (eV dvTmp7) (eV dvWorkH)),
    hAssign dvTmp7 (eAdd (eV dvTmp7) (eV dvTmp1)),
    hAssign dvTmp8 (eAdd (eV dvTmp2) (eV dvTmp8)),
    hAssign dvTmp8 (eMul (eV dvTmp8) (eV dvWorkH)),
    hAssign dvTmp8 (eAdd (eV dvTmp8) (eV dvTmp1)),
    hAssign dvTmp4 (eAdd (eV dvWorkC) (eMul (eV dvI) (eC 3))),
    hStore (eV dvTmp4) (eV dvTmp7),
    hStore (eAdd (eV dvTmp4) (eC 1)) (eV dvTmp8),
    hStore (eAdd (eV dvTmp4) (eC 2)) (eC 0)
  ]

/-- Loop body filling `zArcIn[3 * z .. 3 * z + 2] = (src, dst, 0)` for `z = dvI`. -/
def restPadArcBody : MemStmt :=
  mSeqList [restPadArcDec, restPadArcEnds, restPadArcStore]

/-- Appends `sOut` to `outBase[outC]` and `sIn` to `inBase[inC]`, incrementing both counts. -/
def restPadPushPair (sOut sIn : ℕ) : MemStmt :=
  mSeqList [
    hStore (eAdd (eV dvAux3) (eV dvAcc1)) (eV sOut),
    hAssign dvAcc1 (eAdd (eV dvAcc1) (eC 1)),
    hStore (eAdd (eV dvAux4) (eV dvAcc2)) (eV sIn),
    hAssign dvAcc2 (eAdd (eV dvAcc2) (eC 1))
  ]

/-- Inner loop body scanning padding pair `k = dvJ` for vertex `pIdx = dvI`. -/
def restPadInnerBody : MemStmt :=
  mSeqList [
    hAssign dvTmp1 (eAdd (eV dvJ) (eV dvWorkF)),
    hAssign dvTmp1 (eLoad (eAdd (eV dvWorkG) (eV dvTmp1))),
    hAssign dvTmp2 (eLoad (eAdd (eV dvWorkG) (eV dvJ))),
    hAssign dvTmp3 (eAdd (eV dvAux2) (eV dvJ)),
    hAssign dvTmp3 (eMul (eV dvTmp3) (eC 2)),
    hAssign dvTmp3 (eMul (eV dvTmp3) (eV dvWorkH)),
    hAssign dvTmp3 (eAdd (eV dvTmp3) (eV dvAux0)),
    hAssign dvTmp4 (eAdd (eV dvTmp3) (eV dvWorkH)),
    hIfZero (eXor (eV dvTmp1) (eV dvAux1))
      (restPadPushPair dvTmp3 dvTmp4)
      (hIfZero (eXor (eV dvTmp2) (eV dvAux1))
        (restPadPushPair dvTmp4 dvTmp3)
        .nop)
  ]

/-- Decodes vertex `pIdx = dvI` and initializes stride-64 list bases and counters. -/
def restPadVertPre : MemStmt :=
  mSeqList [
    hAssign dvAux0 (eMod (eV dvI) (eV dvWorkH)),
    hAssign dvTmp1 (eDiv (eV dvI) (eV dvWorkH)),
    hAssign dvAux1 (eMod (eV dvTmp1) (eV dvWorkE)),
    hAssign dvTmp1 (eDiv (eV dvTmp1) (eV dvWorkE)),
    hAssign dvAux2 (eMul (eV dvTmp1) (eV dvWorkF)),
    hAssign dvAux3 (eAdd (eV dvP0) (eMul (eV dvI) (eC 64))),
    hAssign dvAux4 (eAdd (eV dvP1) (eMul (eV dvI) (eC 64))),
    hAssign dvAcc1 (eC 0),
    hAssign dvAcc2 (eC 0)
  ]

/-- Writes `zOutHdr[2 * dvI]` and `zInHdr[2 * dvI]` from `Aux3/Acc1` and `Aux4/Acc2`. -/
def restPadVertPost : MemStmt :=
  mSeqList [
    hAssign dvTmp1 (eAdd (eV dvWorkA) (eMul (eV dvI) (eC 2))),
    hStore (eV dvTmp1) (eV dvAux3),
    hStore (eAdd (eV dvTmp1) (eC 1)) (eV dvAcc1),
    hAssign dvTmp1 (eAdd (eV dvWorkB) (eMul (eV dvI) (eC 2))),
    hStore (eV dvTmp1) (eV dvAux4),
    hStore (eAdd (eV dvTmp1) (eC 1)) (eV dvAcc2)
  ]

/-- Outer loop body building `zOut` and `zIn` lists and headers for vertex `pIdx = dvI`. -/
def restPadVertBody : MemStmt :=
  mSeqList [
    restPadVertPre,
    hForRange dvJ dvJBnd (eC 0) (eV dvWorkF) restPadInnerBody,
    restPadVertPost
  ]

/-- Builds `zOutHdrPtr`, `zInHdrPtr`, list bodies, and `zArcInPtr` for `canonRest` Move 4. -/
def hBuildRestPadParams (EB : ExplicitLaneSymBlockParams) : MemStmt :=
  mSeqList [
    restPadInitA1 EB,
    restPadInitA2,
    restPadInitB,
    hForRange dvI dvIBnd (eC 0) (eV dvTmpD) restPadArcBody,
    hForRange dvI dvIBnd (eC 0) (eV dvP2) restPadVertBody
  ]

/-- Heap words allocated by `hBuildRestPadParams` (`132 * numV + 3 * numZ`). -/
def restPadParamsHeapSz (numV numZ : ℕ) : ℕ := 132 * numV + 3 * numZ

/-- Fuel bound for `hBuildRestPadParams` (linear in `numV, numZ` for fixed `padM`). -/
def restPadParamsCost (numV numZ padM w : ℕ) : ℕ :=
  700 * w + 3000 + numZ * (900 * w + 3500) +
    numV * (800 * w + 2800 + padM * (150 * w + 2200))

/-- Scalar slots modified by `hBuildRestPadParams`. -/
def restPadParamsClobs : List ℕ :=
  [dvHeap, dvI, dvIBnd, dvJ, dvJBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7,
    dvTmp8, dvAcc1, dvAcc2, dvTmpD, dvAux0, dvAux1, dvAux2, dvAux3, dvAux4, dvP0, dvP1, dvP2,
    dvWorkA, dvWorkB, dvWorkC, dvWorkE, dvWorkF, dvWorkG, dvWorkH]

lemma restPadParamsClobs_lt : ∀ x ∈ restPadParamsClobs, x < 300 :=
  rp_all_lt300 rfl

private lemma restPadArcBody_noStoreOut : restPadArcBody.NoStoreOut = true := by
  dsimp only [restPadArcBody, restPadArcDec, restPadArcEnds, restPadArcStore, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_nso
    | with_reducible apply hIfZero_noStoreOut
    | with_reducible exact hAssign_noStoreOut _ _
    | with_reducible exact hStore_noStoreOut _ _

private lemma restPadInnerBody_noStoreOut : restPadInnerBody.NoStoreOut = true := by
  dsimp only [restPadInnerBody, restPadPushPair, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_nso
    | with_reducible apply hIfZero_noStoreOut
    | with_reducible exact hAssign_noStoreOut _ _
    | with_reducible exact hStore_noStoreOut _ _
    | with_reducible exact rp_nop_nso

private lemma restPadVertBody_noStoreOut : restPadVertBody.NoStoreOut = true := by
  dsimp only [restPadVertBody, restPadVertPre, restPadVertPost, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_nso
    | with_reducible exact hAssign_noStoreOut _ _
    | with_reducible exact hStore_noStoreOut _ _
    | with_reducible exact hForRange_noStoreOut _ _ _ _ restPadInnerBody_noStoreOut

lemma hBuildRestPadParams_allSlotsLt (EB : ExplicitLaneSymBlockParams) (w : ℕ)
    (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w) :
    (hBuildRestPadParams EB).AllSlotsLt (2 ^ w) := by
  have hk : (hAssign dvTmp1 (eC EB.kD)).AllSlotsLt (2 ^ w) :=
    rp_assign_slt h32 h300 (by decide) (by simp [HExpr.depth]) rfl
  dsimp only [hBuildRestPadParams, restPadInitA1, restPadInitA2, restPadInitB, restPadArcBody,
    restPadArcDec, restPadArcEnds, restPadArcStore, restPadVertBody, restPadVertPre,
    restPadVertPost, restPadInnerBody, restPadPushPair, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_slt
    | with_reducible exact hk
    | with_reducible exact rp_nop_slt
    | (with_reducible apply rp_assign_slt h32 h300) <;> decide
    | (with_reducible apply rp_store_slt h32 h300) <;> decide
    | (with_reducible apply rp_if_slt h32 h300); decide; decide
    | (with_reducible apply rp_for_slt h32 h300); decide; decide; decide; decide; decide; decide

lemma hBuildRestPadParams_maxConst (EB : ExplicitLaneSymBlockParams) {Bnd : ℕ}
    (h64 : 64 < Bnd) (hkD : EB.kD < Bnd) :
    (hBuildRestPadParams EB).maxConst < Bnd := by
  have h0 : 0 < Bnd := by omega
  have h1 : 1 < Bnd := by omega
  have hk : (hAssign dvTmp1 (eC EB.kD)).maxConst < Bnd := by
    rw [hAssign_maxConst]; exact hkD
  dsimp only [hBuildRestPadParams, restPadInitA1, restPadInitA2, restPadInitB, restPadArcBody,
    restPadArcDec, restPadArcEnds, restPadArcStore, restPadVertBody, restPadVertPre,
    restPadVertPost, restPadInnerBody, restPadPushPair, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_mc
    | with_reducible exact hk
    | with_reducible exact rp_nop_mc h0
    | (with_reducible apply rp_assign_mc h64); decide
    | (with_reducible apply rp_store_mc h64) <;> decide
    | (with_reducible apply rp_if_mc h64); decide
    | (with_reducible apply rp_for_mc h1 h64); decide; decide

lemma hBuildRestPadParams_noStoreOut (EB : ExplicitLaneSymBlockParams) :
    (hBuildRestPadParams EB).NoStoreOut = true := by
  dsimp only [hBuildRestPadParams, restPadInitA1, restPadInitA2, restPadInitB, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_nso
    | with_reducible exact hAssign_noStoreOut _ _
    | with_reducible exact hForRange_noStoreOut _ _ _ _ restPadArcBody_noStoreOut
    | with_reducible exact hForRange_noStoreOut _ _ _ _ restPadVertBody_noStoreOut

/-! #### Pure Prefix Lemmas for `canonRestPadOutList` / `canonRestPadInList` -/

private noncomputable def rpPadPref (refR : RestorationData) (flip : Bool)
    (ix P ig v m : ℕ) : List ℕ :=
  ((List.finRange refR.padM).take m).flatMap fun k =>
    ([false, true] : List Bool).filterMap fun b =>
      if (refR.padEnd k (xor b flip)).val = v then
        some (((ix * refR.padM + k.val) * 2 + (if b then 1 else 0)) * P + ig)
      else none

private lemma rpPadPref_zero (refR : RestorationData) (flip : Bool) (ix P ig v : ℕ) :
    rpPadPref refR flip ix P ig v 0 = [] := rfl

private lemma rpPadPref_succ (refR : RestorationData) (ix P ig v k : ℕ) (hk : k < refR.padM) :
    let e0 := (refR.padEnd ⟨k, hk⟩ false).val
    let e1 := (refR.padEnd ⟨k, hk⟩ true).val
    let z0 := (ix * refR.padM + k) * 2 * P + ig
    let z1 := z0 + P
    rpPadPref refR false ix P ig v (k + 1) =
      rpPadPref refR false ix P ig v k ++
        (if e0 = v then [z0] else if e1 = v then [z1] else []) ∧
    rpPadPref refR true ix P ig v (k + 1) =
      rpPadPref refR true ix P ig v k ++
        (if e0 = v then [z1] else if e1 = v then [z0] else []) := by
  intro e0 e1 z0 z1
  have hne : e0 ≠ e1 := fun h =>
    refR.padEnd_ne ⟨k, hk⟩ true (Fin.ext h)
  have htake : (List.finRange refR.padM).take (k + 1) =
      (List.finRange refR.padM).take k ++ [⟨k, hk⟩] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by rw [List.length_finRange]; exact hk),
      List.getElem_finRange, Option.toList_some]
    rfl
  have hz1 : ((ix * refR.padM + k) * 2 + 1) * P + ig = z1 := by
    dsimp only [z1, z0]; ring
  constructor
  · dsimp only [rpPadPref]
    rw [htake, List.flatMap_append, List.flatMap_singleton]
    congr 1
    by_cases h0 : e0 = v
    · have h1 : e1 ≠ v := fun h => hne (h0.trans h.symm)
      rw [if_pos h0]; dsimp only [e0, e1] at h0 h1; simp [h0, h1, z0]
    · by_cases h1 : e1 = v
      · rw [if_neg h0, if_pos h1]; dsimp only [e0, e1] at h0 h1; simp [h0, h1, hz1]
      · rw [if_neg h0, if_neg h1]; dsimp only [e0, e1] at h0 h1; simp [h0, h1]
  · dsimp only [rpPadPref]
    rw [htake, List.flatMap_append, List.flatMap_singleton]
    congr 1
    by_cases h0 : e0 = v
    · have h1 : e1 ≠ v := fun h => hne (h0.trans h.symm)
      rw [if_pos h0]; dsimp only [e0, e1] at h0 h1; simp [h0, h1, hz1]
    · by_cases h1 : e1 = v
      · rw [if_neg h0, if_pos h1]; dsimp only [e0, e1] at h0 h1; simp [h0, h1, z0]
      · rw [if_neg h0, if_neg h1]; dsimp only [e0, e1] at h0 h1; simp [h0, h1]

private lemma rpPadPref_len_le_full (refR : RestorationData) (flip : Bool)
    (ix P ig v m : ℕ) :
    (rpPadPref refR flip ix P ig v m).length ≤
      (rpPadPref refR flip ix P ig v refR.padM).length := by
  dsimp only [rpPadPref]
  have hfull : (List.finRange refR.padM).take refR.padM = List.finRange refR.padM := by
    simp [List.take_of_length_le]
  conv_rhs =>
    rw [hfull, ← List.take_append_drop m (List.finRange refR.padM),
      List.flatMap_append, List.length_append]
  exact Nat.le_add_right _ _

private lemma rpPadPref_eq_outIn (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L')
    (p : (restData n L' hn Dg cf.G ⟨hd, hL⟩).NPos) :
    let refR := refRestData n hn Dg
    let cZ := restPadArcEquiv cf n L' hn Dg
    let ix := (cf.eX.symm p.1.1).val
    let ig := (finVecEquiv L' p.2).val
    let v := p.1.2.val
    rpPadPref refR false ix (2 ^ L') ig v refR.padM =
      (canonRestPadOutList cf n L' hn Dg hd hL p).map (fun z => (cZ.symm z.1).val) ∧
    rpPadPref refR true ix (2 ^ L') ig v refR.padM =
      (canonRestPadInList cf n L' hn Dg hd hL p).map (fun z => (cZ.symm z.1).val) := by
  intro refR cZ ix ig v
  have hfull : (List.finRange refR.padM).take refR.padM = List.finRange refR.padM := by
    simp [List.take_of_length_le]
  have hcond : ∀ (q : Fin (2 ^ n)),
      (q.val = v) ↔ ((finCastEquiv hd).symm q = p.1.2) := fun q =>
    ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  constructor
  · dsimp only [rpPadPref, canonRestPadOutList]
    rw [hfull, List.map_flatMap]
    refine List.flatMap_congr fun k _ => ?_
    rw [List.map_filterMap]
    refine List.filterMap_congr fun b _ => ?_
    simp only [Bool.xor_false]
    by_cases h : (refR.padEnd k b).val = v
    · rw [if_pos h, dif_pos ((hcond _).mp h)]
      exact congrArg some (canonRest_padArc_symm_val cf n L' hn Dg p.1.1 k b p.2).symm
    · rw [if_neg h, dif_neg (fun h' => h ((hcond _).mpr h'))]; rfl
  · dsimp only [rpPadPref, canonRestPadInList]
    rw [hfull, List.map_flatMap]
    refine List.flatMap_congr fun k _ => ?_
    rw [List.map_filterMap]
    refine List.filterMap_congr fun b _ => ?_
    simp only [Bool.xor_true]
    by_cases h : (refR.padEnd k (!b)).val = v
    · rw [if_pos h, dif_pos ((hcond _).mp h)]
      exact congrArg some (canonRest_padArc_symm_val cf n L' hn Dg p.1.1 k b p.2).symm
    · rw [if_neg h, dif_neg (fun h' => h ((hcond _).mpr h'))]; rfl

private lemma rpPadOutIn_len_le_63 (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L')
    (p : (restData n L' hn Dg cf.G ⟨hd, hL⟩).NPos) :
    (canonRestPadOutList cf n L' hn Dg hd hL p).length ≤ 63 ∧
    (canonRestPadInList cf n L' hn Dg hd hL p).length ≤ 63 := by
  classical
  let refR := refRestData n hn Dg
  let v : Fin (2 ^ n) := finCastEquiv hd p.1.2
  constructor
  · let e1 := listMemEquiv (canonRestPadOutList cf n L' hn Dg hd hL p)
      (canonRestPadOutList_nodup cf n L' hn Dg hd hL p)
      (canonRestPadOutList_mem cf n L' hn Dg hd hL p)
    let e2 : {z : CanonRestPadArc cf n L' hn Dg // canonRestPadSrc cf n L' hn Dg hd hL z = p} ≃
        {kb : Fin refR.padM × Bool // refR.padEnd kb.1 kb.2 = v} :=
      { toFun := fun z => ⟨(z.1.2.1, z.1.2.2.1),
          (finCastEquiv hd).symm_apply_eq.mp (congrArg (fun q => q.1.2) z.2)⟩
        invFun := fun kb => ⟨(p.1.1, kb.1.1, kb.1.2, p.2),
          Prod.ext (Prod.ext rfl ((finCastEquiv hd).symm_apply_eq.mpr kb.2)) rfl⟩
        left_inv := fun ⟨⟨x, k, b, g⟩, hz⟩ => by
          have hx : x = p.1.1 := congrArg (fun q => q.1.1) hz
          have hg : g = p.2 := congrArg Prod.snd hz
          subst hx; subst hg; rfl
        right_inv := fun _ => rfl }
    have hc : (canonRestPadOutList cf n L' hn Dg hd hL p).length = refR.padDef v := by
      rw [← Fintype.card_fin (canonRestPadOutList cf n L' hn Dg hd hL p).length,
        Fintype.card_congr (e1.trans e2)]
      convert refR.card_padEnd v
    exact hc ▸ (refR.padDef_bounds v).2
  · let e1 := listMemEquiv (canonRestPadInList cf n L' hn Dg hd hL p)
      (canonRestPadInList_nodup cf n L' hn Dg hd hL p)
      (canonRestPadInList_mem cf n L' hn Dg hd hL p)
    let e2 : {z : CanonRestPadArc cf n L' hn Dg // canonRestPadDst cf n L' hn Dg hd hL z = p} ≃
        {kb : Fin refR.padM × Bool // refR.padEnd kb.1 (!kb.2) = v} :=
      { toFun := fun z => ⟨(z.1.2.1, z.1.2.2.1),
          (finCastEquiv hd).symm_apply_eq.mp (congrArg (fun q => q.1.2) z.2)⟩
        invFun := fun kb => ⟨(p.1.1, kb.1.1, kb.1.2, p.2),
          Prod.ext (Prod.ext rfl ((finCastEquiv hd).symm_apply_eq.mpr kb.2)) rfl⟩
        left_inv := fun ⟨⟨x, k, b, g⟩, hz⟩ => by
          have hx : x = p.1.1 := congrArg (fun q => q.1.1) hz
          have hg : g = p.2 := congrArg Prod.snd hz
          subst hx; subst hg; rfl
        right_inv := fun _ => rfl }
    have hc : (canonRestPadInList cf n L' hn Dg hd hL p).length = refR.padDef v := by
      rw [← Fintype.card_fin (canonRestPadInList cf n L' hn Dg hd hL p).length,
        Fintype.card_congr (e1.trans e2)]
      convert refR.card_padEnd_not v
    exact hc ▸ (refR.padDef_bounds v).2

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

private lemma rp_eval_restPadInitA2 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    {nX D padM P : ℕ} (hP0 : 0 < P)
    (hDh : D < 2 ^ (w - 1)) (hMh : padM < 2 ^ (w - 1)) (hPh : P < 2 ^ (w - 1))
    (hVw : nX * D * P < 2 ^ w) (hZw : nX * padM * 2 * P < 2 ^ w)
    (hNX : wm dvCurNX = nX) (hD : wm dvWorkE = D) (hM : wm dvWorkF = padM)
    (hP : wm dvWorkH = P) :
    RpLin w R A u Dc restPadInitA2 wm om 330 750 (fun w' =>
      w' dvP2 = nX * D * P ∧ w' dvTmpD = nX * padM * 2 * P ∧
      ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvP2, dvTmpD] → w' x = wm x) := by
  have hnD : nX * D ≤ nX * D * P := Nat.le_mul_of_pos_right _ hP0
  have hnM2 : nX * padM * 2 ≤ nX * padM * 2 * P := Nat.le_mul_of_pos_right _ hP0
  dsimp only [restPadInitA2, mSeqList]
  refine rp_bind hw hwm
    (rp_a_mul_v hw dvTmp1 dvCurNX dvWorkE rfl rfl hwm hNX hD (by omega) hDh) ?_
  rintro w1 hw1 ⟨v1, f1⟩
  refine rp_bind hw hw1
    (rp_a_mul_v hw dvP2 dvTmp1 dvWorkH rfl rfl hw1 v1 (rp_fr f1 rfl hP) hVw hPh) ?_
  rintro w2 hw2 ⟨v2, f2⟩
  refine rp_bind hw hw2
    (rp_a_mul_v hw dvTmp1 dvCurNX dvWorkF rfl rfl hw2
      (rp_fr f2 rfl (rp_fr f1 rfl hNX)) (rp_fr f2 rfl (rp_fr f1 rfl hM)) (by omega) hMh) ?_
  rintro w3 hw3 ⟨v3, f3⟩
  refine rp_bind hw hw3
    (rp_a_mul_c hw dvTmp1 dvTmp1 2 rfl (by decide) hw3 v3 (by omega)) ?_
  rintro w4 hw4 ⟨v4, f4⟩
  refine rp_post
    (rp_a_mul_v hw dvTmpD dvTmp1 dvWorkH rfl rfl hw4 v4
      (rp_fr f4 rfl (rp_fr f3 rfl (rp_fr f2 rfl (rp_fr f1 rfl hP)))) hZw hPh)
    fun w5 _ ⟨v5, f5⟩ => ?_
  refine ⟨rp_fr f5 rfl (rp_fr f4 rfl (rp_fr f3 rfl v2)), v5, fun x hx hn => ?_⟩
  rw [f5 x hx (rp_ne_mem hn rfl), f4 x hx (rp_ne_mem hn rfl), f3 x hx (rp_ne_mem hn rfl),
    f2 x hx (rp_ne_mem hn rfl), f1 x hx (rp_ne_mem hn rfl)]

private lemma rp_eval_restPadInitB {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w) {hp0 numV numZ : ℕ}
    (hEnd : hp0 + (132 * numV + 3 * numZ) < 2 ^ w)
    (hHp : wm dvHeap = hp0) (hV : wm dvP2 = numV) (hZ : wm dvTmpD = numZ) :
    RpLin w R A u Dc restPadInitB wm om 330 1100 (fun w' =>
      w' dvWorkA = hp0 ∧
      w' dvWorkB = hp0 + 2 * numV ∧
      w' dvWorkC = hp0 + 4 * numV ∧
      w' dvP0 = hp0 + 4 * numV + 3 * numZ ∧
      w' dvP1 = hp0 + 68 * numV + 3 * numZ ∧
      w' dvHeap = hp0 + (132 * numV + 3 * numZ) ∧
      ∀ x, 32 ≤ x → x ∉ [dvWorkA, dvWorkB, dvWorkC, dvP0, dvP1, dvHeap] → w' x = wm x) := by
  dsimp only [restPadInitB, mSeqList]
  refine rp_bind hw hwm (rp_a_v hw dvWorkA dvHeap rfl hwm hHp) ?_
  rintro w1 hw1 ⟨v1, f1⟩
  have h1v := rp_fr f1 rfl hV
  refine rp_bind hw hw1
    (rp_a_add_mul_c hw dvWorkB dvWorkA dvP2 2 rfl rfl (by decide) hw1 v1 h1v (by omega)) ?_
  rintro w2 hw2 ⟨v2, f2⟩
  have h2v := rp_fr f2 rfl h1v
  refine rp_bind hw hw2
    (rp_a_add_mul_c hw dvWorkC dvWorkB dvP2 2 rfl rfl (by decide) hw2 v2 h2v (by omega)) ?_
  rintro w3 hw3 ⟨v3, f3⟩
  have h3z := rp_fr f3 rfl (rp_fr f2 rfl (rp_fr f1 rfl hZ))
  refine rp_bind hw hw3
    (rp_a_add_mul_c hw dvP0 dvWorkC dvTmpD 3 rfl rfl (by decide) hw3 v3 h3z (by omega)) ?_
  rintro w4 hw4 ⟨v4, f4⟩
  have h4v := rp_fr f4 rfl (rp_fr f3 rfl h2v)
  refine rp_bind hw hw4
    (rp_a_add_mul_c hw dvP1 dvP0 dvP2 64 rfl rfl (by decide) hw4 v4 h4v (by omega)) ?_
  rintro w5 hw5 ⟨v5, f5⟩
  have h5v := rp_fr f5 rfl h4v
  refine rp_post
    (rp_a_add_mul_c hw dvHeap dvP1 dvP2 64 rfl rfl (by decide) hw5 v5 h5v (by omega))
    fun w6 _ ⟨v6, f6⟩ => ?_
  refine ⟨rp_fr f6 rfl (rp_fr f5 rfl (rp_fr f4 rfl (rp_fr f3 rfl (rp_fr f2 rfl v1)))),
    rp_fr f6 rfl (rp_fr f5 rfl (rp_fr f4 rfl (rp_fr f3 rfl v2))),
    (rp_fr f6 rfl (rp_fr f5 rfl (rp_fr f4 rfl v3))).trans (by omega),
    (rp_fr f6 rfl (rp_fr f5 rfl v4)).trans (by omega),
    (rp_fr f6 rfl v5).trans (by omega), v6.trans (by omega), fun x hx hn => ?_⟩
  rw [f6 x hx (rp_ne_mem hn rfl), f5 x hx (rp_ne_mem hn rfl), f4 x hx (rp_ne_mem hn rfl),
    f3 x hx (rp_ne_mem hn rfl), f2 x hx (rp_ne_mem hn rfl), f1 x hx (rp_ne_mem hn rfl)]

private lemma rp_eval_restPadArcDec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w) {z P padM : ℕ}
    (hzh : z < 2 ^ (w - 1)) (hP0 : 0 < P) (hP2 : 2 * P ≤ 2 ^ w)
    (hM0 : 0 < padM) (hM2 : 2 * padM ≤ 2 ^ w)
    (hz : wm dvI = z) (hP : wm dvWorkH = P) (hM : wm dvWorkF = padM) :
    RpLin w R A u Dc restPadArcDec wm om 576 960 (fun w' =>
      w' dvTmp1 = z % P ∧ w' dvTmp3 = (z / P) % 2 ∧
      w' dvTmp4 = (z / P / 2) % padM ∧ w' dvTmp2 = z / P / 2 / padM ∧
      ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4] → w' x = wm x) := by
  have hq1 : z / P < 2 ^ (w - 1) := lt_of_le_of_lt (Nat.div_le_self _ _) hzh
  have hq2 : z / P / 2 < 2 ^ (w - 1) := lt_of_le_of_lt (Nat.div_le_self _ _) hq1
  dsimp only [restPadArcDec, mSeqList]
  refine rp_bind hw hwm
    (rp_a_mod_v hw dvTmp1 dvI dvWorkH rfl rfl hwm hz hP hzh hP0 hP2) ?_
  rintro w1 hw1 ⟨v1, f1⟩
  refine rp_bind hw hw1
    (rp_a_div_v hw dvTmp2 dvI dvWorkH rfl rfl hw1
      (rp_fr f1 rfl hz) (rp_fr f1 rfl hP) hzh hP0 hP2) ?_
  rintro w2 hw2 ⟨v2, f2⟩
  refine rp_bind hw hw2
    (rp_a_mod_c hw dvTmp3 dvTmp2 2 rfl (by decide) (by decide) hw2 v2 hq1) ?_
  rintro w3 hw3 ⟨v3, f3⟩
  refine rp_bind hw hw3
    (rp_a_div_c hw dvTmp2 dvTmp2 2 rfl (by decide) (by decide) hw3 (rp_fr f3 rfl v2) hq1) ?_
  rintro w4 hw4 ⟨v4, f4⟩
  have h4m := rp_fr f4 rfl (rp_fr f3 rfl (rp_fr f2 rfl (rp_fr f1 rfl hM)))
  refine rp_bind hw hw4
    (rp_a_mod_v hw dvTmp4 dvTmp2 dvWorkF rfl rfl hw4 v4 h4m hq2 hM0 hM2) ?_
  rintro w5 hw5 ⟨v5, f5⟩
  refine rp_post
    (rp_a_div_v hw dvTmp2 dvTmp2 dvWorkF rfl rfl hw5
      (rp_fr f5 rfl v4) (rp_fr f5 rfl h4m) hq2 hM0 hM2)
    fun w6 _ ⟨v6, f6⟩ => ?_
  refine ⟨rp_fr f6 rfl (rp_fr f5 rfl (rp_fr f4 rfl (rp_fr f3 rfl (rp_fr f2 rfl v1)))),
    rp_fr f6 rfl (rp_fr f5 rfl (rp_fr f4 rfl v3)), rp_fr f6 rfl v5, v6, fun x hx hn => ?_⟩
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

private lemma rp_eval_restPadArcStore {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    {z ix ig s t nX D P zArcP : ℕ}
    (hix : ix < nX) (hig : ig < P) (hs : s < D) (ht : t < D)
    (hDh : D < 2 ^ (w - 1)) (hPh : P < 2 ^ (w - 1)) (hVw : nX * D * P < 2 ^ w)
    (h300 : 300 ≤ zArcP) (hzw : zArcP + 3 * z + 2 < 2 ^ w)
    (hz : wm dvI = z) (hixv : wm dvTmp2 = ix) (higv : wm dvTmp1 = ig)
    (hsv : wm dvTmp7 = s) (htv : wm dvTmp8 = t)
    (hD : wm dvWorkE = D) (hP : wm dvWorkH = P) (hZA : wm dvWorkC = zArcP) :
    RpLin w R A u Dc restPadArcStore wm om 264 1500 (fun w' =>
      w' (zArcP + 3 * z) = (ix * D + s) * P + ig ∧
      w' (zArcP + 3 * z + 1) = (ix * D + t) * P + ig ∧
      w' (zArcP + 3 * z + 2) = 0 ∧
      ∀ x, 32 ≤ x → x ∉ [dvTmp2, dvTmp4, dvTmp7, dvTmp8] →
        (x < zArcP + 3 * z ∨ zArcP + 3 * z + 3 ≤ x) → w' x = wm x) := by
  have hP0 : 0 < P := lt_of_le_of_lt (Nat.zero_le _) hig
  have hus : ix * D + s < nX * D := rp_mul_add_lt hix hs
  have hut : ix * D + t < nX * D := rp_mul_add_lt hix ht
  have hu : (ix * D + s) * P + ig < nX * D * P := rp_mul_add_lt hus hig
  have hv : (ix * D + t) * P + ig < nX * D * P := rp_mul_add_lt hut hig
  have hnD : nX * D ≤ nX * D * P := Nat.le_mul_of_pos_right _ hP0
  dsimp only [restPadArcStore, mSeqList]
  refine rp_bind hw hwm
    (rp_a_mul_v hw dvTmp2 dvTmp2 dvWorkE rfl rfl hwm hixv hD (by omega) hDh) ?_
  rintro w1 hw1 ⟨v1, f1⟩
  refine rp_bind hw hw1
    (rp_a_add_v hw dvTmp7 dvTmp2 dvTmp7 rfl rfl hw1 v1 (rp_fr f1 rfl hsv) (by omega)) ?_
  rintro w2 hw2 ⟨v2, f2⟩
  have h2P := rp_fr f2 rfl (rp_fr f1 rfl hP)
  refine rp_bind hw hw2
    (rp_a_mul_v hw dvTmp7 dvTmp7 dvWorkH rfl rfl hw2 v2 h2P (by omega) hPh) ?_
  rintro w3 hw3 ⟨v3, f3⟩
  have h3ig := rp_fr f3 rfl (rp_fr f2 rfl (rp_fr f1 rfl higv))
  refine rp_bind hw hw3
    (rp_a_add_v hw dvTmp7 dvTmp7 dvTmp1 rfl rfl hw3 v3 h3ig (by omega)) ?_
  rintro w4 hw4 ⟨v4, f4⟩
  refine rp_bind hw hw4
    (rp_a_add_v hw dvTmp8 dvTmp2 dvTmp8 rfl rfl hw4
      (rp_fr f4 rfl (rp_fr f3 rfl (rp_fr f2 rfl v1)))
      (rp_fr f4 rfl (rp_fr f3 rfl (rp_fr f2 rfl (rp_fr f1 rfl htv)))) (by omega)) ?_
  rintro w5 hw5 ⟨v5, f5⟩
  refine rp_bind hw hw5
    (rp_a_mul_v hw dvTmp8 dvTmp8 dvWorkH rfl rfl hw5 v5
      (rp_fr f5 rfl (rp_fr f4 rfl (rp_fr f3 rfl h2P))) (by omega) hPh) ?_
  rintro w6 hw6 ⟨v6, f6⟩
  refine rp_bind hw hw6
    (rp_a_add_v hw dvTmp8 dvTmp8 dvTmp1 rfl rfl hw6 v6
      (rp_fr f6 rfl (rp_fr f5 rfl (rp_fr f4 rfl h3ig))) (by omega)) ?_
  rintro w7 hw7 ⟨v7, f7⟩
  have h7fr : ∀ x, 32 ≤ x → x ∉ [dvTmp2, dvTmp7, dvTmp8] → w7 x = wm x := fun x hx hn => by
    rw [f7 x hx (rp_ne_mem hn rfl), f6 x hx (rp_ne_mem hn rfl), f5 x hx (rp_ne_mem hn rfl),
      f4 x hx (rp_ne_mem hn rfl), f3 x hx (rp_ne_mem hn rfl), f2 x hx (rp_ne_mem hn rfl),
      f1 x hx (rp_ne_mem hn rfl)]
  refine rp_bind hw hw7
    (rp_a_add_mul_c hw dvTmp4 dvWorkC dvI 3 rfl rfl (by decide) hw7
      (rp_fr_clob h7fr rfl rfl hZA) (rp_fr_clob h7fr rfl rfl hz) (by omega)) ?_
  rintro w8 hw8 ⟨v8, f8⟩
  have h8u := rp_fr f8 rfl (rp_fr f7 rfl (rp_fr f6 rfl (rp_fr f5 rfl v4)))
  have h8v := rp_fr f8 rfl v7
  refine rp_bind hw hw8 (rp_s_v_v hw dvTmp4 dvTmp7 rfl rfl hw8 v8 h8u) ?_
  rintro w9 hw9 ⟨v9, f9⟩
  have ha0 : 300 ≤ zArcP + 3 * z := by omega
  refine rp_bind hw hw9
    (rp_s_add_c_v hw dvTmp4 1 dvTmp8 rfl rfl hw9
      (rp_fr_hp f9 ha0 rfl v8) (by omega) (rp_fr_hp f9 ha0 rfl h8v)) ?_
  rintro w10 hw10 ⟨v10, f10⟩
  refine rp_post
    (rp_s_add_c_c hw dvTmp4 2 0 rfl hw10
      (rp_fr_hp f10 (by omega) rfl (rp_fr_hp f9 ha0 rfl v8)) hzw (Nat.two_pow_pos w))
    fun w11 _ ⟨v11, f11⟩ => ?_
  refine ⟨?_, ?_, v11, fun x hx hn hrg => ?_⟩
  · rw [f11 _ (by omega) (by omega), f10 _ (by omega) (by omega)]; exact v9
  · rw [f11 _ (by omega) (by omega)]; exact v10
  · rw [f11 x hx (by omega), f10 x hx (by omega), f9 x hx (by omega),
      f8 x hx (rp_ne_mem hn rfl)]
    exact h7fr x hx (rp_not_mem_sub hn rfl)

private lemma rp_eval_restPadPushPair {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (sOut sIn : ℕ) (hsO : rpSlotB sOut = true) (hsI : rpSlotB sIn = true)
    (hneI : rpFrB sIn dvAcc1 = true)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    {outB inB outC inC vO vI : ℕ}
    (h300O : 300 ≤ outB) (h300I : 300 ≤ inB) (hdisj : outB + outC ≠ inB + inC)
    (hOw : outB + outC < 2 ^ w) (hIw : inB + inC < 2 ^ w)
    (hOB : wm dvAux3 = outB) (hIB : wm dvAux4 = inB)
    (hOC : wm dvAcc1 = outC) (hIC : wm dvAcc2 = inC)
    (hvO : wm sOut = vO) (hvI : wm sIn = vI) :
    RpLin w R A u Dc (restPadPushPair sOut sIn) wm om 0 540 (fun w' =>
      w' (outB + outC) = vO ∧ w' (inB + inC) = vI ∧
      w' dvAcc1 = outC + 1 ∧ w' dvAcc2 = inC + 1 ∧
      ∀ x, 32 ≤ x → x ≠ dvAcc1 → x ≠ dvAcc2 →
        x ≠ outB + outC → x ≠ inB + inC → w' x = wm x) := by
  dsimp only [restPadPushPair, mSeqList]
  refine rp_bind hw hwm
    (rp_s_add_v_v hw dvAux3 dvAcc1 sOut rfl rfl hsO hwm hOB hOC hOw hvO) ?_
  rintro w1 hw1 ⟨v1, f1⟩
  have haO : 300 ≤ outB + outC := by omega
  have haI : 300 ≤ inB + inC := by omega
  refine rp_bind hw hw1
    (rp_a_add_c hw dvAcc1 dvAcc1 1 rfl hw1 (rp_fr_hp f1 haO rfl hOC) (by omega)) ?_
  rintro w2 hw2 ⟨v2, f2⟩
  refine rp_bind hw hw2
    (rp_s_add_v_v hw dvAux4 dvAcc2 sIn rfl rfl hsI hw2
      (rp_fr f2 rfl (rp_fr_hp f1 haO rfl hIB))
      (rp_fr f2 rfl (rp_fr_hp f1 haO rfl hIC)) hIw
      (rp_fr f2 hneI (rp_fr_hp f1 haO hsI hvI))) ?_
  rintro w3 hw3 ⟨v3, f3⟩
  refine rp_post
    (rp_a_add_c hw dvAcc2 dvAcc2 1 rfl hw3
      (rp_fr_hp f3 haI rfl (rp_fr f2 rfl (rp_fr_hp f1 haO rfl hIC))) (by omega))
    fun w4 _ ⟨v4, f4⟩ => ?_
  refine ⟨rp_fr_ge f4 rfl haO ((f3 _ (by omega) hdisj).trans (rp_fr_ge f2 rfl haO v1)),
    rp_fr_ge f4 rfl haI v3, rp_fr f4 rfl (rp_fr_hp f3 haI rfl v2), v4,
    fun x hx n1 n2 n3 n4 => by
      rw [f4 x hx n2, f3 x hx n4, f2 x hx n1, f1 x hx n3]⟩

private lemma rp_eval_restPadInnerBody {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (refR : RestorationData) {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    {k ix nX P ig v padListP outB inB : ℕ}
    (hk : k < refR.padM) (hix : ix < nX) (hig : ig < P)
    (hPh : P < 2 ^ (w - 1)) (hZw : nX * refR.padM * 2 * P < 2 ^ w)
    (h300PL : 300 ≤ padListP) (hplw : padListP + 2 * refR.padM ≤ 2 ^ w)
    (h300O : 300 ≤ outB) (hOI : outB + 64 ≤ inB) (hIw : inB + 64 ≤ 2 ^ w)
    (hOlen : (rpPadPref refR false ix P ig v refR.padM).length ≤ 63)
    (hIlen : (rpPadPref refR true ix P ig v refR.padM).length ≤ 63)
    (hPL : ∀ idx (h : idx < 2 * refR.padM),
      wm (padListP + idx) = (refR.padList[idx]'(by rw [refR.padList_length]; exact h)).val)
    (hJ : wm dvJ = k) (hM : wm dvWorkF = refR.padM) (hPLp : wm dvWorkG = padListP)
    (hP : wm dvWorkH = P) (higv : wm dvAux0 = ig) (hvv : wm dvAux1 = v)
    (hixM : wm dvAux2 = ix * refR.padM) (hOB : wm dvAux3 = outB) (hIB : wm dvAux4 = inB)
    (hOC : wm dvAcc1 = (rpPadPref refR false ix P ig v k).length)
    (hIC : wm dvAcc2 = (rpPadPref refR true ix P ig v k).length)
    (hOarr : ∀ j (hj : j < (rpPadPref refR false ix P ig v k).length),
      wm (outB + j) = (rpPadPref refR false ix P ig v k)[j]'hj)
    (hIarr : ∀ j (hj : j < (rpPadPref refR true ix P ig v k).length),
      wm (inB + j) = (rpPadPref refR true ix P ig v k)[j]'hj) :
    RpLin w R A u Dc restPadInnerBody wm om 132 1860 (fun w' =>
      w' dvAcc1 = (rpPadPref refR false ix P ig v (k + 1)).length ∧
      w' dvAcc2 = (rpPadPref refR true ix P ig v (k + 1)).length ∧
      (∀ j (hj : j < (rpPadPref refR false ix P ig v (k + 1)).length),
        w' (outB + j) = (rpPadPref refR false ix P ig v (k + 1))[j]'hj) ∧
      (∀ j (hj : j < (rpPadPref refR true ix P ig v (k + 1)).length),
        w' (inB + j) = (rpPadPref refR true ix P ig v (k + 1))[j]'hj) ∧
      ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvAcc1, dvAcc2] →
        (x < outB ∨ outB + 64 ≤ x) → (x < inB ∨ inB + 64 ≤ x) → w' x = wm x) := by
  let lo := rpPadPref refR false ix P ig v k
  let li := rpPadPref refR true ix P ig v k
  have hlo63 : lo.length ≤ 63 := le_trans (rpPadPref_len_le_full _ _ _ _ _ _ k) hOlen
  have hli63 : li.length ≤ 63 := le_trans (rpPadPref_len_le_full _ _ _ _ _ _ k) hIlen
  have hP0 : 0 < P := lt_of_le_of_lt (Nat.zero_le _) hig
  have hixk : ix * refR.padM + k < nX * refR.padM := rp_mul_add_lt hix hk
  have hixk2 : (ix * refR.padM + k) * 2 + 1 < nX * refR.padM * 2 := by omega
  have hz1_lt : ((ix * refR.padM + k) * 2 + 1) * P + ig < nX * refR.padM * 2 * P :=
    rp_mul_add_lt hixk2 hig
  have hz1_eq : (ix * refR.padM + k) * 2 * P + ig + P =
      ((ix * refR.padM + k) * 2 + 1) * P + ig := by ring
  have h2le : nX * refR.padM * 2 ≤ nX * refR.padM * 2 * P := Nat.le_mul_of_pos_right _ hP0
  obtain ⟨hpe0, hpe1⟩ := rp_padEnd_val_eq refR ⟨k, hk⟩
  obtain ⟨hsO, hsI⟩ := rpPadPref_succ refR ix P ig v k hk
  dsimp only [restPadInnerBody, mSeqList]
  refine rp_bind hw hwm
    (rp_a_add_v hw dvTmp1 dvJ dvWorkF rfl rfl hwm hJ hM (by omega)) ?_
  rintro w1 hw1 ⟨v1, f1⟩
  refine rp_bind hw hw1
    (rp_a_load_add_v hw dvTmp1 dvWorkG dvTmp1 rfl rfl hw1
      (rp_fr f1 rfl hPLp) v1 (by omega) (by omega)
      (rp_fr_ge f1 rfl (by omega) ((hPL (k + refR.padM) (by omega)).trans hpe0.symm))) ?_
  rintro w2 hw2 ⟨v2, f2⟩
  refine rp_bind hw hw2
    (rp_a_load_add_v hw dvTmp2 dvWorkG dvJ rfl rfl hw2
      (rp_fr f2 rfl (rp_fr f1 rfl hPLp)) (rp_fr f2 rfl (rp_fr f1 rfl hJ))
      (by omega) (by omega)
      (rp_fr_ge f2 rfl (by omega) (rp_fr_ge f1 rfl (by omega)
        ((hPL k (by omega)).trans hpe1.symm)))) ?_
  rintro w3 hw3 ⟨v3, f3⟩
  refine rp_bind hw hw3
    (rp_a_add_v hw dvTmp3 dvAux2 dvJ rfl rfl hw3
      (rp_fr f3 rfl (rp_fr f2 rfl (rp_fr f1 rfl hixM)))
      (rp_fr f3 rfl (rp_fr f2 rfl (rp_fr f1 rfl hJ))) (by omega)) ?_
  rintro w4 hw4 ⟨v4, f4⟩
  refine rp_bind hw hw4
    (rp_a_mul_c hw dvTmp3 dvTmp3 2 rfl (by decide) hw4 v4 (by omega)) ?_
  rintro w5 hw5 ⟨v5, f5⟩
  refine rp_bind hw hw5
    (rp_a_mul_v hw dvTmp3 dvTmp3 dvWorkH rfl rfl hw5 v5
      (rp_fr f5 rfl (rp_fr f4 rfl (rp_fr f3 rfl (rp_fr f2 rfl (rp_fr f1 rfl hP)))))
      (by omega) hPh) ?_
  rintro w6 hw6 ⟨v6, f6⟩
  refine rp_bind hw hw6
    (rp_a_add_v hw dvTmp3 dvTmp3 dvAux0 rfl rfl hw6 v6
      (rp_fr f6 rfl (rp_fr f5 rfl (rp_fr f4 rfl (rp_fr f3 rfl
        (rp_fr f2 rfl (rp_fr f1 rfl higv)))))) (by omega)) ?_
  rintro w7 hw7 ⟨v7, f7⟩
  refine rp_bind hw hw7
    (rp_a_add_v hw dvTmp4 dvTmp3 dvWorkH rfl rfl hw7 v7
      (rp_fr f7 rfl (rp_fr f6 rfl (rp_fr f5 rfl (rp_fr f4 rfl
        (rp_fr f3 rfl (rp_fr f2 rfl (rp_fr f1 rfl hP))))))) (by omega)) ?_
  rintro w8 hw8 ⟨v8, f8⟩
  have h8fr : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4] → w8 x = wm x :=
    fun x hx hn => by
      rw [f8 x hx (rp_ne_mem hn rfl), f7 x hx (rp_ne_mem hn rfl), f6 x hx (rp_ne_mem hn rfl),
        f5 x hx (rp_ne_mem hn rfl), f4 x hx (rp_ne_mem hn rfl), f3 x hx (rp_ne_mem hn rfl),
        f2 x hx (rp_ne_mem hn rfl), f1 x hx (rp_ne_mem hn rfl)]
  have h8e0 : w8 dvTmp1 = (refR.padEnd ⟨k, hk⟩ false).val :=
    rp_fr f8 rfl (rp_fr f7 rfl (rp_fr f6 rfl (rp_fr f5 rfl (rp_fr f4 rfl (rp_fr f3 rfl v2)))))
  have h8e1 : w8 dvTmp2 = (refR.padEnd ⟨k, hk⟩ true).val :=
    rp_fr f8 rfl (rp_fr f7 rfl (rp_fr f6 rfl (rp_fr f5 rfl (rp_fr f4 rfl v3))))
  have h8z0 : w8 dvTmp3 = (ix * refR.padM + k) * 2 * P + ig := rp_fr f8 rfl v7
  have h8v : w8 dvAux1 = v := rp_fr_clob h8fr rfl rfl hvv
  have h8OB : w8 dvAux3 = outB := rp_fr_clob h8fr rfl rfl hOB
  have h8IB : w8 dvAux4 = inB := rp_fr_clob h8fr rfl rfl hIB
  have h8OC : w8 dvAcc1 = lo.length := rp_fr_clob h8fr rfl rfl hOC
  have h8IC : w8 dvAcc2 = li.length := rp_fr_clob h8fr rfl rfl hIC
  have happ : ∀ (w' : ℕ → ℕ) (vO vI : ℕ),
      w' (outB + lo.length) = vO → w' (inB + li.length) = vI →
      (∀ x, 32 ≤ x → x ≠ dvAcc1 → x ≠ dvAcc2 →
        x ≠ outB + lo.length → x ≠ inB + li.length → w' x = w8 x) →
      (∀ j (hj : j < (lo ++ [vO]).length), w' (outB + j) = (lo ++ [vO])[j]'hj) ∧
      (∀ j (hj : j < (li ++ [vI]).length), w' (inB + j) = (li ++ [vI])[j]'hj) ∧
      (∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvAcc1, dvAcc2] →
        (x < outB ∨ outB + 64 ≤ x) → (x < inB ∨ inB + 64 ≤ x) → w' x = wm x) := by
    intro w' vO vI hwO hwI hwf
    refine ⟨fun j hj => ?_, fun j hj => ?_, fun x hx hn rO rI => ?_⟩
    · by_cases hjl : j < lo.length
      · rw [List.getElem_append_left hjl,
          hwf _ (by omega) (by dsimp only [dvAcc1]; omega) (by dsimp only [dvAcc2]; omega)
            (by omega) (by omega),
          h8fr _ (by omega) (rp_not_mem_300 rfl (by omega))]
        exact hOarr j hjl
      · have hje : j = lo.length := by
          simp only [List.length_append, List.length_singleton] at hj; omega
        subst hje
        simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
        exact hwO
    · by_cases hjl : j < li.length
      · rw [List.getElem_append_left hjl,
          hwf _ (by omega) (by dsimp only [dvAcc1]; omega) (by dsimp only [dvAcc2]; omega)
            (by omega) (by omega),
          h8fr _ (by omega) (rp_not_mem_300 rfl (by omega))]
        exact hIarr j hjl
      · have hje : j = li.length := by
          simp only [List.length_append, List.length_singleton] at hj; omega
        subst hje
        simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
        exact hwI
    · rw [hwf x hx (rp_ne_mem hn rfl) (rp_ne_mem hn rfl) (by omega) (by omega)]
      exact h8fr x hx (rp_not_mem_sub hn rfl)
  refine rp_if_xor hw dvTmp1 dvAux1 rfl rfl hw8 h8e0 h8v
    (fun he0 wa hwa hfa => ?_) (fun hne0 wa hwa hfa => ?_)
  · refine rp_post (rp_eval_restPadPushPair hw dvTmp3 dvTmp4 rfl rfl rfl hwa
      h300O (by omega) (by omega) (by omega) (by omega)
      ((hfa _ (by decide)).trans h8OB) ((hfa _ (by decide)).trans h8IB)
      ((hfa _ (by decide)).trans h8OC) ((hfa _ (by decide)).trans h8IC)
      ((hfa _ (by decide)).trans h8z0) ((hfa _ (by decide)).trans v8))
      fun wb _ ⟨pO, pI, cO, cI, fp⟩ => ?_
    obtain ⟨qO, qI, qf⟩ := happ wb _ _ pO pI (fun x hx n1 n2 n3 n4 =>
      (fp x hx n1 n2 n3 n4).trans (hfa x hx))
    simp only [hsO, hsI, if_pos he0, List.length_append, List.length_singleton]
    exact ⟨cO, cI, fun j hj => qO j (by simpa using hj),
      fun j hj => qI j (by simpa using hj), qf⟩
  · refine rp_if_xor hw dvTmp2 dvAux1 rfl rfl hwa
      ((hfa _ (by decide)).trans h8e1) ((hfa _ (by decide)).trans h8v)
      (fun he1 wb hwb hfb => ?_) (fun hne1 wb hwb hfb => ?_)
    · have hfab : ∀ x, 32 ≤ x → wb x = w8 x := fun x hx => (hfb x hx).trans (hfa x hx)
      refine rp_post (rp_eval_restPadPushPair hw dvTmp4 dvTmp3 rfl rfl rfl hwb
        h300O (by omega) (by omega) (by omega) (by omega)
        ((hfab _ (by decide)).trans h8OB) ((hfab _ (by decide)).trans h8IB)
        ((hfab _ (by decide)).trans h8OC) ((hfab _ (by decide)).trans h8IC)
        ((hfab _ (by decide)).trans v8) ((hfab _ (by decide)).trans h8z0))
        fun wc _ ⟨pO, pI, cO, cI, fp⟩ => ?_
      obtain ⟨qO, qI, qf⟩ := happ wc _ _ pO pI (fun x hx n1 n2 n3 n4 =>
        (fp x hx n1 n2 n3 n4).trans (hfab x hx))
      simp only [hsO, hsI, if_neg hne0, if_pos he1, List.length_append, List.length_singleton]
      exact ⟨cO, cI, fun j hj => qO j (by simpa using hj),
        fun j hj => qI j (by simpa using hj), qf⟩
    · refine rp_nop hwb ?_
      have hfab : ∀ x, 32 ≤ x → wb x = w8 x := fun x hx => (hfb x hx).trans (hfa x hx)
      simp only [hsO, hsI, if_neg hne0, if_neg hne1, List.append_nil]
      refine ⟨(hfab _ (by decide)).trans h8OC, (hfab _ (by decide)).trans h8IC,
        fun j hj => (hfab _ (by omega)).trans
          ((h8fr _ (by omega) (rp_not_mem_300 rfl (by omega))).trans (hOarr j hj)),
        fun j hj => (hfab _ (by omega)).trans
          ((h8fr _ (by omega) (rp_not_mem_300 rfl (by omega))).trans (hIarr j hj)),
        fun x hx hn _ _ => (hfab x hx).trans (h8fr x hx (rp_not_mem_sub hn rfl))⟩

private lemma rp_eval_restPadVertPre {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    {pIdx nX D P padM outBP inBP : ℕ}
    (hp : pIdx < nX * D * P) (hph : pIdx < 2 ^ (w - 1))
    (hP0 : 0 < P) (hP2 : 2 * P ≤ 2 ^ w) (hD0 : 0 < D) (hD2 : 2 * D ≤ 2 ^ w)
    (hMh : padM < 2 ^ (w - 1)) (hZw : nX * padM * 2 * P < 2 ^ w)
    (hOw : outBP + 64 * pIdx < 2 ^ w) (hIw : inBP + 64 * pIdx < 2 ^ w)
    (hI : wm dvI = pIdx) (hP : wm dvWorkH = P) (hD : wm dvWorkE = D)
    (hM : wm dvWorkF = padM) (hOB : wm dvP0 = outBP) (hIB : wm dvP1 = inBP) :
    RpLin w R A u Dc restPadVertPre wm om 582 1310 (fun w' =>
      w' dvAux0 = pIdx % P ∧ w' dvAux1 = (pIdx / P) % D ∧
      w' dvAux2 = (pIdx / P / D) * padM ∧
      w' dvAux3 = outBP + 64 * pIdx ∧ w' dvAux4 = inBP + 64 * pIdx ∧
      w' dvAcc1 = 0 ∧ w' dvAcc2 = 0 ∧
      ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvAux0, dvAux1, dvAux2, dvAux3, dvAux4, dvAcc1, dvAcc2] →
        w' x = wm x) := by
  have hq : pIdx / P < nX * D := Nat.div_lt_of_lt_mul (hp.trans_eq (Nat.mul_comm _ _))
  have hqh : pIdx / P < 2 ^ (w - 1) := lt_of_le_of_lt (Nat.div_le_self _ _) hph
  have hix : pIdx / P / D < nX := Nat.div_lt_of_lt_mul (hq.trans_eq (Nat.mul_comm _ _))
  have hixM : (pIdx / P / D) * padM < 2 ^ w := by
    have h1 : (pIdx / P / D) * padM ≤ nX * padM := Nat.mul_le_mul_right _ (le_of_lt hix)
    have h2 : nX * padM * 2 ≤ nX * padM * 2 * P := Nat.le_mul_of_pos_right _ hP0
    omega
  dsimp only [restPadVertPre, mSeqList]
  refine rp_bind hw hwm
    (rp_a_mod_v hw dvAux0 dvI dvWorkH rfl rfl hwm hI hP hph hP0 hP2) ?_
  rintro w1 hw1 ⟨v1, f1⟩
  refine rp_bind hw hw1
    (rp_a_div_v hw dvTmp1 dvI dvWorkH rfl rfl hw1
      (rp_fr f1 rfl hI) (rp_fr f1 rfl hP) hph hP0 hP2) ?_
  rintro w2 hw2 ⟨v2, f2⟩
  have h2D := rp_fr f2 rfl (rp_fr f1 rfl hD)
  refine rp_bind hw hw2
    (rp_a_mod_v hw dvAux1 dvTmp1 dvWorkE rfl rfl hw2 v2 h2D hqh hD0 hD2) ?_
  rintro w3 hw3 ⟨v3, f3⟩
  refine rp_bind hw hw3
    (rp_a_div_v hw dvTmp1 dvTmp1 dvWorkE rfl rfl hw3
      (rp_fr f3 rfl v2) (rp_fr f3 rfl h2D) hqh hD0 hD2) ?_
  rintro w4 hw4 ⟨v4, f4⟩
  refine rp_bind hw hw4
    (rp_a_mul_v hw dvAux2 dvTmp1 dvWorkF rfl rfl hw4 v4
      (rp_fr f4 rfl (rp_fr f3 rfl (rp_fr f2 rfl (rp_fr f1 rfl hM)))) hixM hMh) ?_
  rintro w5 hw5 ⟨v5, f5⟩
  have h5fr : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvAux0, dvAux1, dvAux2] → w5 x = wm x :=
    fun x hx hn => by
      rw [f5 x hx (rp_ne_mem hn rfl), f4 x hx (rp_ne_mem hn rfl), f3 x hx (rp_ne_mem hn rfl),
        f2 x hx (rp_ne_mem hn rfl), f1 x hx (rp_ne_mem hn rfl)]
  refine rp_bind hw hw5
    (rp_a_add_mul_c hw dvAux3 dvP0 dvI 64 rfl rfl (by decide) hw5
      (rp_fr_clob h5fr rfl rfl hOB) (rp_fr_clob h5fr rfl rfl hI) hOw) ?_
  rintro w6 hw6 ⟨v6, f6⟩
  refine rp_bind hw hw6
    (rp_a_add_mul_c hw dvAux4 dvP1 dvI 64 rfl rfl (by decide) hw6
      (rp_fr f6 rfl (rp_fr_clob h5fr rfl rfl hIB))
      (rp_fr f6 rfl (rp_fr_clob h5fr rfl rfl hI)) hIw) ?_
  rintro w7 hw7 ⟨v7, f7⟩
  refine rp_bind hw hw7 (rp_a_c hw dvAcc1 0 hw7 (Nat.two_pow_pos w)) ?_
  rintro w8 hw8 ⟨v8, f8⟩
  refine rp_post (rp_a_c hw dvAcc2 0 hw8 (Nat.two_pow_pos w))
    fun w9 _ ⟨v9, f9⟩ => ?_
  have h95 : ∀ s v, rpSlotB s = true →
      rpNotInB s [dvAux3, dvAux4, dvAcc1, dvAcc2] = true → w5 s = v → w9 s = v := by
    intro s v hs hn hv
    have h1 := (of_decide_eq_true hs).1
    have h2 := rp_not_in hn
    rw [f9 s h1 (rp_ne_mem h2 rfl), f8 s h1 (rp_ne_mem h2 rfl),
      f7 s h1 (rp_ne_mem h2 rfl), f6 s h1 (rp_ne_mem h2 rfl), hv]
  refine ⟨h95 _ _ rfl rfl (rp_fr f5 rfl (rp_fr f4 rfl (rp_fr f3 rfl (rp_fr f2 rfl v1)))),
    h95 _ _ rfl rfl (rp_fr f5 rfl (rp_fr f4 rfl v3)),
    h95 _ _ rfl rfl v5,
    rp_fr f9 rfl (rp_fr f8 rfl (rp_fr f7 rfl v6)),
    rp_fr f9 rfl (rp_fr f8 rfl v7),
    rp_fr f9 rfl v8, v9, fun x hx hn => ?_⟩
  rw [f9 x hx (rp_ne_mem hn rfl), f8 x hx (rp_ne_mem hn rfl), f7 x hx (rp_ne_mem hn rfl),
    f6 x hx (rp_ne_mem hn rfl)]
  exact h5fr x hx (rp_not_mem_sub hn rfl)

private lemma rp_eval_restPadVertPost {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    {pIdx zOH zIH outB inB outC inC : ℕ}
    (h300 : 300 ≤ zOH) (hOI : zOH + 2 * pIdx + 2 ≤ zIH + 2 * pIdx)
    (hIw : zIH + 2 * pIdx + 1 < 2 ^ w)
    (hI : wm dvI = pIdx) (hOH : wm dvWorkA = zOH) (hIH : wm dvWorkB = zIH)
    (hOB : wm dvAux3 = outB) (hIB : wm dvAux4 = inB)
    (hOC : wm dvAcc1 = outC) (hIC : wm dvAcc2 = inC) :
    RpLin w R A u Dc restPadVertPost wm om 132 860 (fun w' =>
      w' (zOH + 2 * pIdx) = outB ∧ w' (zOH + 2 * pIdx + 1) = outC ∧
      w' (zIH + 2 * pIdx) = inB ∧ w' (zIH + 2 * pIdx + 1) = inC ∧
      ∀ x, 32 ≤ x → x ≠ dvTmp1 →
        (x < zOH + 2 * pIdx ∨ zOH + 2 * pIdx + 2 ≤ x) →
        (x < zIH + 2 * pIdx ∨ zIH + 2 * pIdx + 2 ≤ x) → w' x = wm x) := by
  have haO : 300 ≤ zOH + 2 * pIdx := by omega
  have haI : 300 ≤ zIH + 2 * pIdx := by omega
  dsimp only [restPadVertPost, mSeqList]
  refine rp_bind hw hwm
    (rp_a_add_mul_c hw dvTmp1 dvWorkA dvI 2 rfl rfl (by decide) hwm hOH hI (by omega)) ?_
  rintro w1 hw1 ⟨v1, f1⟩
  refine rp_bind hw hw1
    (rp_s_v_v hw dvTmp1 dvAux3 rfl rfl hw1 v1 (rp_fr f1 rfl hOB)) ?_
  rintro w2 hw2 ⟨v2, f2⟩
  refine rp_bind hw hw2
    (rp_s_add_c_v hw dvTmp1 1 dvAcc1 rfl rfl hw2
      (rp_fr_hp f2 haO rfl v1) (by omega) (rp_fr_hp f2 haO rfl (rp_fr f1 rfl hOC))) ?_
  rintro w3 hw3 ⟨v3, f3⟩
  refine rp_bind hw hw3
    (rp_a_add_mul_c hw dvTmp1 dvWorkB dvI 2 rfl rfl (by decide) hw3
      (rp_fr_hp f3 (by omega) rfl (rp_fr_hp f2 haO rfl (rp_fr f1 rfl hIH)))
      (rp_fr_hp f3 (by omega) rfl (rp_fr_hp f2 haO rfl (rp_fr f1 rfl hI))) (by omega)) ?_
  rintro w4 hw4 ⟨v4, f4⟩
  refine rp_bind hw hw4
    (rp_s_v_v hw dvTmp1 dvAux4 rfl rfl hw4 v4
      (rp_fr f4 rfl (rp_fr_hp f3 (by omega) rfl (rp_fr_hp f2 haO rfl (rp_fr f1 rfl hIB))))) ?_
  rintro w5 hw5 ⟨v5, f5⟩
  refine rp_post
    (rp_s_add_c_v hw dvTmp1 1 dvAcc2 rfl rfl hw5
      (rp_fr_hp f5 haI rfl v4) hIw
      (rp_fr_hp f5 haI rfl (rp_fr f4 rfl (rp_fr_hp f3 (by omega) rfl
        (rp_fr_hp f2 haO rfl (rp_fr f1 rfl hIC))))))
    fun w6 _ ⟨v6, f6⟩ => ?_
  refine ⟨?_, ?_, ?_, v6, fun x hx hn rO rI => ?_⟩
  · rw [f6 _ (by omega) (by omega), f5 _ (by omega) (by omega)]
    exact rp_fr_ge f4 rfl haO ((f3 _ (by omega) (by omega)).trans v2)
  · rw [f6 _ (by omega) (by omega), f5 _ (by omega) (by omega)]
    exact rp_fr_ge f4 rfl (by omega) v3
  · rw [f6 _ (by omega) (by omega)]; exact v5
  · rw [f6 x hx (by omega), f5 x hx (by omega), f4 x hx hn,
      f3 x hx (by omega), f2 x hx (by omega), f1 x hx hn]

private lemma rp_two_mul_le {a Bh B : ℕ} (ha : a < Bh) (hpow : B = 2 * Bh) :
    2 * a ≤ B := by omega

private lemma rp_pad_seg3_out {base n z x : ℕ} (hz : z < n)
    (hrg : x < base ∨ base + 3 * n ≤ x) :
    x < base + 3 * z ∨ base + 3 * z + 3 ≤ x := by omega

private lemma rp_pad_seg3_disj {base z' z d : ℕ} (h : z' < z) (hd : d < 3) :
    base + 3 * z' + d < base + 3 * z ∨ base + 3 * z + 3 ≤ base + 3 * z' + d := by omega

private lemma rp_pad_seg3_end {base n z B : ℕ} (hz : z < n) (h : base + 3 * n ≤ B) :
    base + 3 * z + 2 < B := by omega

private lemma rp_pad_layout_bounds {deg4P d4len D padM nInt hp0 numV numZ B Bh : ℕ}
    (hpow : B = 2 * Bh) (h300 : 300 ≤ deg4P)
    (hd4 : 7 + D + 2 * padM + 3 * nInt ≤ d4len) (hd4_le : deg4P + d4len ≤ hp0)
    (hD2M : D ≤ 2 * padM) (hEnd : hp0 + (132 * numV + 3 * numZ) < B) :
    300 ≤ hp0 ∧ padM < Bh ∧ D < Bh ∧ deg4P + 5 ≤ B ∧
      deg4P + 7 + D + 2 * padM ≤ hp0 ∧ numV < Bh ∧ numZ < Bh ∧
      numV < B ∧ numZ < B ∧ hp0 + 4 * numV + 3 * numZ ≤ B := by omega

private lemma rp_pad_vert_bounds {hp0 numV numZ p B : ℕ}
    (hp : p < numV) (hEnd : hp0 + (132 * numV + 3 * numZ) < B) :
    hp0 + 4 * numV + 3 * numZ + 64 * p < B ∧
      hp0 + 68 * numV + 3 * numZ + 64 * p < B ∧
      hp0 + 4 * numV + 3 * numZ + 64 * p + 64 ≤ hp0 + 68 * numV + 3 * numZ + 64 * p ∧
      hp0 + 68 * numV + 3 * numZ + 64 * p + 64 ≤ B ∧
      hp0 + 2 * p + 2 ≤ hp0 + 2 * numV + 2 * p ∧
      hp0 + 2 * numV + 2 * p + 1 < B ∧
      hp0 + 2 * p + 2 ≤ hp0 + 4 * numV + 3 * numZ + 64 * p ∧
      hp0 + 2 * numV + 2 * p + 2 ≤ hp0 + 4 * numV + 3 * numZ + 64 * p ∧
      hp0 + 2 * p + 2 ≤ hp0 + 68 * numV + 3 * numZ + 64 * p ∧
      hp0 + 2 * numV + 2 * p + 2 ≤ hp0 + 68 * numV + 3 * numZ + 64 * p := by omega

private lemma rp_pad_vert_prev_hdr {hp0 numV numZ k p d : ℕ}
    (hkp : k < p) (hp : p < numV) (hd : d < 2) :
    ((hp0 + 2 * k + d < hp0 + 2 * p ∨ hp0 + 2 * p + 2 ≤ hp0 + 2 * k + d) ∧
      (hp0 + 2 * k + d < hp0 + 2 * numV + 2 * p ∨
        hp0 + 2 * numV + 2 * p + 2 ≤ hp0 + 2 * k + d) ∧
      (hp0 + 2 * k + d < hp0 + 4 * numV + 3 * numZ + 64 * p ∨
        hp0 + 4 * numV + 3 * numZ + 64 * p + 64 ≤ hp0 + 2 * k + d) ∧
      (hp0 + 2 * k + d < hp0 + 68 * numV + 3 * numZ + 64 * p ∨
        hp0 + 68 * numV + 3 * numZ + 64 * p + 64 ≤ hp0 + 2 * k + d)) ∧
    ((hp0 + 2 * numV + 2 * k + d < hp0 + 2 * p ∨
        hp0 + 2 * p + 2 ≤ hp0 + 2 * numV + 2 * k + d) ∧
      (hp0 + 2 * numV + 2 * k + d < hp0 + 2 * numV + 2 * p ∨
        hp0 + 2 * numV + 2 * p + 2 ≤ hp0 + 2 * numV + 2 * k + d) ∧
      (hp0 + 2 * numV + 2 * k + d < hp0 + 4 * numV + 3 * numZ + 64 * p ∨
        hp0 + 4 * numV + 3 * numZ + 64 * p + 64 ≤ hp0 + 2 * numV + 2 * k + d) ∧
      (hp0 + 2 * numV + 2 * k + d < hp0 + 68 * numV + 3 * numZ + 64 * p ∨
        hp0 + 68 * numV + 3 * numZ + 64 * p + 64 ≤ hp0 + 2 * numV + 2 * k + d)) := by omega

private lemma rp_pad_vert_prev_body {hp0 numV numZ k p j : ℕ}
    (hkp : k < p) (hp : p < numV) (hj : j < 64) :
    ((hp0 + 4 * numV + 3 * numZ + 64 * k + j < hp0 + 2 * p ∨
        hp0 + 2 * p + 2 ≤ hp0 + 4 * numV + 3 * numZ + 64 * k + j) ∧
      (hp0 + 4 * numV + 3 * numZ + 64 * k + j < hp0 + 2 * numV + 2 * p ∨
        hp0 + 2 * numV + 2 * p + 2 ≤ hp0 + 4 * numV + 3 * numZ + 64 * k + j) ∧
      (hp0 + 4 * numV + 3 * numZ + 64 * k + j < hp0 + 4 * numV + 3 * numZ + 64 * p ∨
        hp0 + 4 * numV + 3 * numZ + 64 * p + 64 ≤ hp0 + 4 * numV + 3 * numZ + 64 * k + j) ∧
      (hp0 + 4 * numV + 3 * numZ + 64 * k + j < hp0 + 68 * numV + 3 * numZ + 64 * p ∨
        hp0 + 68 * numV + 3 * numZ + 64 * p + 64 ≤ hp0 + 4 * numV + 3 * numZ + 64 * k + j)) ∧
    ((hp0 + 68 * numV + 3 * numZ + 64 * k + j < hp0 + 2 * p ∨
        hp0 + 2 * p + 2 ≤ hp0 + 68 * numV + 3 * numZ + 64 * k + j) ∧
      (hp0 + 68 * numV + 3 * numZ + 64 * k + j < hp0 + 2 * numV + 2 * p ∨
        hp0 + 2 * numV + 2 * p + 2 ≤ hp0 + 68 * numV + 3 * numZ + 64 * k + j) ∧
      (hp0 + 68 * numV + 3 * numZ + 64 * k + j < hp0 + 4 * numV + 3 * numZ + 64 * p ∨
        hp0 + 4 * numV + 3 * numZ + 64 * p + 64 ≤ hp0 + 68 * numV + 3 * numZ + 64 * k + j) ∧
      (hp0 + 68 * numV + 3 * numZ + 64 * k + j < hp0 + 68 * numV + 3 * numZ + 64 * p ∨
        hp0 + 68 * numV + 3 * numZ + 64 * p + 64 ≤ hp0 + 68 * numV + 3 * numZ + 64 * k + j)) := by
  omega

private lemma rp_pad_vert_frame {hp0 numV numZ p x : ℕ} (hp : p < numV)
    (r1 : x < hp0 ∨ hp0 + 4 * numV ≤ x)
    (r2 : x < hp0 + 4 * numV + 3 * numZ ∨ hp0 + (132 * numV + 3 * numZ) ≤ x) :
    (x < hp0 + 2 * p ∨ hp0 + 2 * p + 2 ≤ x) ∧
      (x < hp0 + 2 * numV + 2 * p ∨ hp0 + 2 * numV + 2 * p + 2 ≤ x) ∧
      (x < hp0 + 4 * numV + 3 * numZ + 64 * p ∨
        hp0 + 4 * numV + 3 * numZ + 64 * p + 64 ≤ x) ∧
      (x < hp0 + 68 * numV + 3 * numZ + 64 * p ∨
        hp0 + 68 * numV + 3 * numZ + 64 * p + 64 ≤ x) := by omega

private lemma rp_pad_arc_keep {hp0 numV numZ z d : ℕ} (hz : z < numZ) (hd : d < 3) :
    hp0 + 4 * numV ≤ hp0 + 4 * numV + 3 * z + d ∧
      hp0 + 4 * numV + 3 * z + d < hp0 + 4 * numV + 3 * numZ := by omega

private lemma rp_pad_outer_frame {hp0 numV numZ x : ℕ}
    (hrg : x < hp0 ∨ hp0 + (132 * numV + 3 * numZ) ≤ x) :
    (x < hp0 ∨ hp0 + 4 * numV ≤ x) ∧
      (x < hp0 + 4 * numV + 3 * numZ ∨ hp0 + (132 * numV + 3 * numZ) ≤ x) ∧
      (x < hp0 + 4 * numV ∨ hp0 + 4 * numV + 3 * numZ ≤ x) := by omega

private lemma rp_pad_end_bounds (hp0 numV numZ : ℕ) :
    hp0 + 2 * numV ≤ hp0 + (132 * numV + 3 * numZ) ∧
      hp0 + 2 * numV + 2 * numV ≤ hp0 + (132 * numV + 3 * numZ) ∧
      hp0 + 4 * numV + 3 * numZ ≤ hp0 + (132 * numV + 3 * numZ) := by omega

private lemma rp_pad_list_end {hp0 numV numZ k len : ℕ} (hk : k < numV) (hl : len ≤ 63) :
    hp0 + 4 * numV + 3 * numZ + 64 * k + len ≤ hp0 + (132 * numV + 3 * numZ) ∧
      hp0 + 68 * numV + 3 * numZ + 64 * k + len ≤ hp0 + (132 * numV + 3 * numZ) := by omega

private lemma rp_pad_vert_cost_le (padM w : ℕ) :
    (582 * w + 1310) + ((150 + padM * (132 * w + 1860 + 180)) + (132 * w + 860)) ≤
      714 * w + 2320 + padM * (132 * w + 2040) := by
  have : padM * (132 * w + 1860 + 180) = padM * (132 * w + 2040) := rfl
  omega

private lemma rp_pad_cost_le (numV numZ padM w : ℕ) :
    (0 * w + 650) + ((330 * w + 750) + ((330 * w + 1100) +
      ((150 + numZ * (840 * w + 3040 + 180)) +
        (150 + numV * (714 * w + 2320 + padM * (132 * w + 2040) + 180))))) ≤
      restPadParamsCost numV numZ padM w := by
  dsimp only [restPadParamsCost]
  have hmZ : numZ * (840 * w + 3040 + 180) ≤ numZ * (900 * w + 3500) :=
    Nat.mul_le_mul_left numZ (by omega)
  have hmP : padM * (132 * w + 2040) ≤ padM * (150 * w + 2200) :=
    Nat.mul_le_mul_left padM (by omega)
  have hmV : numV * (714 * w + 2320 + padM * (132 * w + 2040) + 180) ≤
      numV * (800 * w + 2800 + padM * (150 * w + 2200)) :=
    Nat.mul_le_mul_left numV (by omega)
  omega

private lemma rp_pad_arc_decode_eq (EB : ExplicitLaneSymBlockParams)
    (cf : CanonCfg) (L' : ℕ) (hd : cf.G.d = 2 ^ EB.kD) (hL : cf.G.L = EB.kD + L')
    (z' : Fin (cf.nX * (refRestData EB.kD
      (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg).padM * 2 * 2 ^ L'))
    {z : ℕ} (hze : z'.val = z) :
    let hn := le_trans (two_le_degExp EB.s₀) EB.hkD
    let refR := refRestData EB.kD hn EB.Dg
    let Rd := restData EB.kD L' hn EB.Dg cf.G ⟨hd, hL⟩
    let P := 2 ^ L'
    let D := 2 ^ EB.kD
    let ig := z % P
    let dir := (z / P) % 2
    let k : Fin refR.padM := ⟨(z / P / 2) % refR.padM,
      Nat.mod_lt _ (restData_padM_pos refR)⟩
    let ix := z / P / 2 / refR.padM
    let e0 := (refR.padEnd k false).val
    let e1 := (refR.padEnd k true).val
    let cZ := restPadArcEquiv cf EB.kD L' hn EB.Dg
    (ix * D + (if dir = 0 then e0 else e1)) * P + ig =
      ((restNPosEquiv Rd cf.eX).symm
        (canonRestPadSrc cf EB.kD L' hn EB.Dg hd hL (cZ z'))).val ∧
    (ix * D + (if dir = 0 then e1 else e0)) * P + ig =
      ((restNPosEquiv Rd cf.eX).symm
        (canonRestPadDst cf EB.kD L' hn EB.Dg hd hL (cZ z'))).val := by
  intro hn refR Rd P D ig dir k ix e0 e1 cZ
  have hz : z < cf.nX * refR.padM * 2 * P := hze ▸ z'.isLt
  have hig : ig < P := Nat.mod_lt _ (Nat.two_pow_pos L')
  have hdir : dir < 2 := Nat.mod_lt _ (by decide)
  have hq1 : z / P < cf.nX * refR.padM * 2 :=
    Nat.div_lt_of_lt_mul (hz.trans_eq (Nat.mul_comm _ _))
  have hq2 : z / P / 2 < cf.nX * refR.padM :=
    Nat.div_lt_of_lt_mul (hq1.trans_eq (Nat.mul_comm _ _))
  have hix : ix < cf.nX := Nat.div_lt_of_lt_mul (hq2.trans_eq (Nat.mul_comm _ _))
  let bdir : Bool := decide (dir = 1)
  let za : CanonRestPadArc cf EB.kD L' hn EB.Dg :=
    (cf.eX ⟨ix, hix⟩, k, bdir, (finVecEquiv L').symm ⟨ig, hig⟩)
  have hza_symm : (cZ.symm za).val = z := by
    have hsv := canonRest_padArc_symm_val cf EB.kD L' hn EB.Dg
      (cf.eX ⟨ix, hix⟩) k bdir ((finVecEquiv L').symm ⟨ig, hig⟩)
    rw [cf.eX.symm_apply_apply, (finVecEquiv L').apply_symm_apply] at hsv
    have hb : (if bdir then 1 else 0) = dir := by
      dsimp only [bdir]
      by_cases h1 : dir = 1
      · simp [h1]
      · simp [h1]; omega
    rw [hb] at hsv
    refine hsv.trans ?_
    have e1' : ix * refR.padM + k.val = z / P / 2 := Nat.div_add_mod' _ _
    have e2' : (z / P / 2) * 2 + dir = z / P := Nat.div_add_mod' _ _
    have e3' : (z / P) * P + ig = z := Nat.div_add_mod' _ _
    change ((ix * refR.padM + k.val) * 2 + dir) * P + ig = z
    rw [e1', e2', e3']
  have hcZ : cZ z' = za := by
    have : z' = cZ.symm za := Fin.ext (hze.trans hza_symm.symm)
    rw [this, cZ.apply_symm_apply]
  obtain ⟨hep0, hep1⟩ := canonRest_padArc_endpoints_val cf EB.kD L' hn EB.Dg hd hL za
  dsimp only [za] at hep0 hep1
  rw [cf.eX.symm_apply_apply, (finVecEquiv L').apply_symm_apply] at hep0 hep1
  rw [hcZ]
  dsimp only [Rd]
  rw [hep0, hep1]
  by_cases hd0 : dir = 0
  · have hbf : bdir = false := by dsimp only [bdir]; simp [hd0]
    simp only [hd0, ↓reduceIte, hbf, Bool.not_false, e0, e1, D, P, refR, and_self]
  · have hbt : bdir = true := by dsimp only [bdir]; simp; omega
    simp only [hd0, ↓reduceIte, hbt, Bool.not_true, e0, e1, D, P, refR, and_self]

private def rpPadArcClobs : List ℕ :=
  [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8]

private def rpPadInClobs : List ℕ :=
  [dvJ, dvJBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvAcc1, dvAcc2]

private def rpPadVertClobs : List ℕ :=
  [dvI, dvIBnd, dvJ, dvJBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvAcc1, dvAcc2,
    dvAux0, dvAux1, dvAux2, dvAux3, dvAux4]

private lemma rp_eval_restPadArcLoop {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (EB : ExplicitLaneSymBlockParams)
    (cf : CanonCfg) (L' : ℕ) (hd : cf.G.d = 2 ^ EB.kD) (hL : cf.G.L = EB.kD + L')
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w) {padListP zAP : ℕ}
    (hPh : 2 ^ L' < 2 ^ (w - 1)) (hDh : 2 ^ EB.kD < 2 ^ (w - 1))
    (hMh : (refRestData EB.kD (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg).padM <
      2 ^ (w - 1))
    (hVw : cf.nX * 2 ^ EB.kD * 2 ^ L' < 2 ^ w)
    (hZh : cf.nX * (refRestData EB.kD (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg).padM *
      2 * 2 ^ L' < 2 ^ (w - 1))
    (hpl3 : 300 ≤ padListP)
    (hpl_le : padListP + 2 * (refRestData EB.kD
      (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg).padM ≤ zAP)
    (hzAP3 : 300 ≤ zAP)
    (hzAP_w : zAP + 3 * (cf.nX * (refRestData EB.kD
      (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg).padM * 2 * 2 ^ L') ≤ 2 ^ w)
    (hPL : ∀ idx (hi : idx < 2 * (refRestData EB.kD
        (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg).padM),
      wm (padListP + idx) =
        ((refRestData EB.kD (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg).padList[idx]'(by
          rw [RestorationData.padList_length]; exact hi)).val)
    (hP : wm dvWorkH = 2 ^ L') (hD : wm dvWorkE = 2 ^ EB.kD)
    (hM : wm dvWorkF =
      (refRestData EB.kD (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg).padM)
    (hPLp : wm dvWorkG = padListP) (hC : wm dvWorkC = zAP)
    (hZ : wm dvTmpD = cf.nX * (refRestData EB.kD
      (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg).padM * 2 * 2 ^ L') :
    let hn := le_trans (two_le_degExp EB.s₀) EB.hkD
    let Rd := restData EB.kD L' hn EB.Dg cf.G ⟨hd, hL⟩
    let numZ := cf.nX * (refRestData EB.kD hn EB.Dg).padM * 2 * 2 ^ L'
    let cV := restNPosEquiv Rd cf.eX
    let cZ := restPadArcEquiv cf EB.kD L' hn EB.Dg
    RpRuns w R A u Dc (hForRange dvI dvIBnd (eC 0) (eV dvTmpD) restPadArcBody) wm om
      (150 + numZ * (840 * w + 3040 + 180)) (fun w' =>
        (∀ z : Fin numZ,
          w' (zAP + 3 * z.val) =
            (cV.symm (canonRestPadSrc cf EB.kD L' hn EB.Dg hd hL (cZ z))).val ∧
          w' (zAP + 3 * z.val + 1) =
            (cV.symm (canonRestPadDst cf EB.kD L' hn EB.Dg hd hL (cZ z))).val ∧
          w' (zAP + 3 * z.val + 2) = 0) ∧
        (∀ x, 32 ≤ x → x ∉ rpPadArcClobs → (x < zAP ∨ zAP + 3 * numZ ≤ x) → w' x = wm x)) := by
  intro hn Rd numZ cV cZ
  let refR := refRestData EB.kD hn EB.Dg
  let P := 2 ^ L'
  let D := 2 ^ EB.kD
  have hpow := rp_pow_split hw
  have hP0 : 0 < P := Nat.two_pow_pos L'
  have hM0 : 0 < refR.padM := restData_padM_pos refR
  have hP2 : 2 * P ≤ 2 ^ w := rp_two_mul_le hPh hpow
  have hM2 : 2 * refR.padM ≤ 2 ^ w := rp_two_mul_le hMh hpow
  have hpl_w : padListP + 2 * refR.padM ≤ 2 ^ w :=
    le_trans hpl_le (le_trans (Nat.le_add_right _ _) hzAP_w)
  let InvA : ℕ → (ℕ → ℕ) → Prop := fun m wm0 =>
    (∀ z : Fin numZ, z.val < m →
      wm0 (zAP + 3 * z.val) =
        (cV.symm (canonRestPadSrc cf EB.kD L' hn EB.Dg hd hL (cZ z))).val ∧
      wm0 (zAP + 3 * z.val + 1) =
        (cV.symm (canonRestPadDst cf EB.kD L' hn EB.Dg hd hL (cZ z))).val ∧
      wm0 (zAP + 3 * z.val + 2) = 0) ∧
    (∀ x, 32 ≤ x → x ∉ rpPadArcClobs → (x < zAP ∨ zAP + 3 * numZ ≤ x) → wm0 x = wm x)
  refine rp_post_r (rp_for0_v hw dvI dvIBnd dvTmpD (stepCost := 840 * w + 3040)
    rfl rfl rfl (by decide) (by decide) restPadArcBody_noStoreOut hwm hZ InvA ?_ ?_ ?_)
    (fun w' _ ⟨ha, hf⟩ => ⟨fun z => ha z z.isLt, hf⟩)
  · intro m wa wb heq ⟨ha, hf⟩
    refine ⟨fun z hz => ?_, fun x hx hn' hrg =>
      (heq x hx (rp_ne_mem hn' rfl) (rp_ne_mem hn' rfl)).symm.trans (hf x hx hn' hrg)⟩
    obtain ⟨a0, a1, a2⟩ := ha z hz
    have hge : 300 ≤ zAP + 3 * z.val := rp_ge_add hzAP3 (3 * z.val)
    exact ⟨(rp_heq_hp rfl rfl heq hge).trans a0,
      (rp_heq_hp rfl rfl heq (rp_ge_add hge 1)).trans a1,
      (rp_heq_hp rfl rfl heq (rp_ge_add hge 2)).trans a2⟩
  · exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
  · intro z w0 om0 hz ⟨ha, hf⟩ hzi hzb hw0
    have h0P := rp_fr_clob_rg hf hzAP3 rfl rfl hP
    have h0D := rp_fr_clob_rg hf hzAP3 rfl rfl hD
    have h0M := rp_fr_clob_rg hf hzAP3 rfl rfl hM
    have h0PL := rp_fr_clob_rg hf hzAP3 rfl rfl hPLp
    have h0C := rp_fr_clob_rg hf hzAP3 rfl rfl hC
    have h0plm : ∀ idx (hi : idx < 2 * refR.padM),
        w0 (padListP + idx) =
          (refR.padList[idx]'(by rw [refR.padList_length]; exact hi)).val := fun idx hi =>
      (hf _ (rp_ge32 (rp_ge_add hpl3 idx)) (rp_not_mem_300 rfl (rp_ge_add hpl3 idx))
        (Or.inl (lt_of_lt_of_le (Nat.add_lt_add_left hi padListP) hpl_le))).trans (hPL idx hi)
    let k := (z / P / 2) % refR.padM
    have hig : z % P < P := Nat.mod_lt _ hP0
    have hk : k < refR.padM := Nat.mod_lt _ hM0
    have hkM : k + refR.padM < 2 * refR.padM :=
      (Nat.add_lt_add_right hk refR.padM).trans_eq (Nat.two_mul _).symm
    have hk2M : k < 2 * refR.padM := lt_of_le_of_lt (Nat.le_add_right k refR.padM) hkM
    have hq1 : z / P < cf.nX * refR.padM * 2 :=
      Nat.div_lt_of_lt_mul (hz.trans_eq (Nat.mul_comm _ _))
    have hq2 : z / P / 2 < cf.nX * refR.padM :=
      Nat.div_lt_of_lt_mul (hq1.trans_eq (Nat.mul_comm _ _))
    have hix : z / P / 2 / refR.padM < cf.nX :=
      Nat.div_lt_of_lt_mul (hq2.trans_eq (Nat.mul_comm _ _))
    obtain ⟨hpe0, hpe1⟩ := rp_padEnd_val_eq refR ⟨k, hk⟩
    dsimp only [restPadArcBody, mSeqList]
    refine rp_of_lin ?_
    refine rp_bind hw hw0
      (rp_eval_restPadArcDec hw hw0 (lt_trans hz hZh) hP0 hP2 hM0 hM2 hzi h0P h0M) ?_
    rintro s1 hs1 ⟨u1ig, u1d, u1k, u1ix, g1⟩
    have hpkM3 : 300 ≤ padListP + (k + refR.padM) := rp_ge_add hpl3 _
    have hpk3 : 300 ≤ padListP + k := rp_ge_add hpl3 k
    refine rp_bind hw hs1
      (rp_eval_restPadArcEnds hw hs1 hk hpl3 hpl_w u1k u1d
        (rp_fr_clob g1 rfl rfl h0M) (rp_fr_clob g1 rfl rfl h0PL)
        ((g1 _ (rp_ge32 hpkM3) (rp_not_mem_300 rfl hpkM3)).trans
          ((h0plm (k + refR.padM) hkM).trans hpe0.symm))
        ((g1 _ (rp_ge32 hpk3) (rp_not_mem_300 rfl hpk3)).trans
          ((h0plm k hk2M).trans hpe1.symm))) ?_
    rintro s2 hs2 ⟨u2s, u2t, g2⟩
    have he0_lt : (refR.padEnd ⟨k, hk⟩ false).val < D := (refR.padEnd ⟨k, hk⟩ false).isLt
    have he1_lt : (refR.padEnd ⟨k, hk⟩ true).val < D := (refR.padEnd ⟨k, hk⟩ true).isLt
    refine rp_post
      (rp_eval_restPadArcStore hw hs2 hix hig
        (by split_ifs <;> assumption) (by split_ifs <;> assumption)
        hDh hPh hVw hzAP3 (rp_pad_seg3_end hz hzAP_w)
        (rp_fr_clob g2 rfl rfl (rp_fr_clob g1 rfl rfl hzi))
        (rp_fr_clob g2 rfl rfl u1ix) (rp_fr_clob g2 rfl rfl u1ig) u2s u2t
        (rp_fr_clob g2 rfl rfl (rp_fr_clob g1 rfl rfl h0D))
        (rp_fr_clob g2 rfl rfl (rp_fr_clob g1 rfl rfl h0P))
        (rp_fr_clob g2 rfl rfl (rp_fr_clob g1 rfl rfl h0C)))
      fun s3 _ ⟨u30, u31, u32, g3⟩ => ?_
    have h3fr : ∀ x, 32 ≤ x →
        x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8] →
        (x < zAP + 3 * z ∨ zAP + 3 * z + 3 ≤ x) → s3 x = w0 x := fun x hx hn' hrg =>
      (g3 x hx (rp_not_mem_sub hn' rfl) hrg).trans
        ((g2 x hx (rp_not_mem_sub hn' rfl)).trans (g1 x hx (rp_not_mem_sub hn' rfl)))
    have hzz3 : 300 ≤ zAP + 3 * z := rp_ge_add hzAP3 (3 * z)
    refine ⟨rp_fr_clob_rg h3fr hzz3 rfl rfl hzi,
      rp_fr_clob_rg h3fr hzz3 rfl rfl hzb, fun z' hz' => ?_,
      fun x hx hn' hrg =>
        (h3fr x hx (rp_not_mem_sub hn' rfl) (rp_pad_seg3_out hz hrg)).trans (hf x hx hn' hrg)⟩
    by_cases hze : z'.val = z
    · obtain ⟨hs_eq, ht_eq⟩ := rp_pad_arc_decode_eq EB cf L' hd hL z' hze
      rw [hze]
      exact ⟨u30.trans hs_eq, u31.trans ht_eq, u32⟩
    · have hzlt : z'.val < z := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hz') hze
      obtain ⟨a0, a1, a2⟩ := ha z' hzlt
      have hkz : ∀ d, d < 3 → s3 (zAP + 3 * z'.val + d) = w0 (zAP + 3 * z'.val + d) :=
        fun d hd' =>
          let h3 := rp_ge_add (rp_ge_add hzAP3 (3 * z'.val)) d
          h3fr _ (rp_ge32 h3) (rp_not_mem_300 rfl h3) (rp_pad_seg3_disj hzlt hd')
      exact ⟨(hkz 0 (by decide)).trans a0, (hkz 1 (by decide)).trans a1,
        (hkz 2 (by decide)).trans a2⟩

private lemma rp_eval_restPadInnerLoop {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (refR : RestorationData) {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    {ix nX P ig v padListP outB inB : ℕ}
    (hix : ix < nX) (hig : ig < P) (hPh : P < 2 ^ (w - 1))
    (hZw : nX * refR.padM * 2 * P < 2 ^ w)
    (hpl3 : 300 ≤ padListP) (hpl_le : padListP + 2 * refR.padM ≤ outB)
    (hoB3 : 300 ≤ outB) (hOI : outB + 64 ≤ inB) (hIw : inB + 64 ≤ 2 ^ w)
    (hO63 : (rpPadPref refR false ix P ig v refR.padM).length ≤ 63)
    (hI63 : (rpPadPref refR true ix P ig v refR.padM).length ≤ 63)
    (hPL : ∀ idx (hi : idx < 2 * refR.padM),
      wm (padListP + idx) = (refR.padList[idx]'(by rw [refR.padList_length]; exact hi)).val)
    (hM : wm dvWorkF = refR.padM) (hPLp : wm dvWorkG = padListP)
    (hP : wm dvWorkH = P) (higv : wm dvAux0 = ig) (hvv : wm dvAux1 = v)
    (hixM : wm dvAux2 = ix * refR.padM) (hOB : wm dvAux3 = outB) (hIB : wm dvAux4 = inB)
    (hOC : wm dvAcc1 = 0) (hIC : wm dvAcc2 = 0) :
    RpRuns w R A u Dc (hForRange dvJ dvJBnd (eC 0) (eV dvWorkF) restPadInnerBody) wm om
      (150 + refR.padM * (132 * w + 1860 + 180)) (fun w' =>
        w' dvAcc1 = (rpPadPref refR false ix P ig v refR.padM).length ∧
        w' dvAcc2 = (rpPadPref refR true ix P ig v refR.padM).length ∧
        (∀ j (hj : j < (rpPadPref refR false ix P ig v refR.padM).length),
          w' (outB + j) = (rpPadPref refR false ix P ig v refR.padM)[j]'hj) ∧
        (∀ j (hj : j < (rpPadPref refR true ix P ig v refR.padM).length),
          w' (inB + j) = (rpPadPref refR true ix P ig v refR.padM)[j]'hj) ∧
        (∀ x, 32 ≤ x → x ∉ rpPadInClobs →
          (x < outB ∨ outB + 64 ≤ x) → (x < inB ∨ inB + 64 ≤ x) → w' x = wm x)) := by
  have hiB3 : 300 ≤ inB := le_trans (rp_ge_add hoB3 64) hOI
  have hoB_le_iB : outB ≤ inB := le_trans (Nat.le_add_right _ _) hOI
  have hpl_w : padListP + 2 * refR.padM ≤ 2 ^ w :=
    le_trans hpl_le (le_trans hoB_le_iB (le_trans (Nat.le_add_right _ _) hIw))
  let InvIn : ℕ → (ℕ → ℕ) → Prop := fun m wm1 =>
    wm1 dvAcc1 = (rpPadPref refR false ix P ig v m).length ∧
    wm1 dvAcc2 = (rpPadPref refR true ix P ig v m).length ∧
    (∀ j (hj : j < (rpPadPref refR false ix P ig v m).length),
      wm1 (outB + j) = (rpPadPref refR false ix P ig v m)[j]'hj) ∧
    (∀ j (hj : j < (rpPadPref refR true ix P ig v m).length),
      wm1 (inB + j) = (rpPadPref refR true ix P ig v m)[j]'hj) ∧
    (∀ x, 32 ≤ x → x ∉ rpPadInClobs →
      (x < outB ∨ outB + 64 ≤ x) → (x < inB ∨ inB + 64 ≤ x) → wm1 x = wm x)
  refine rp_for0_v hw dvJ dvJBnd dvWorkF (stepCost := 132 * w + 1860)
    rfl rfl rfl (by decide) (by decide) restPadInnerBody_noStoreOut hwm hM InvIn ?_ ?_ ?_
  · intro m wa wb heq ⟨cO, cI, aO, aI, fi⟩
    exact ⟨(heq _ (by decide) (by decide) (by decide)).symm.trans cO,
      (heq _ (by decide) (by decide) (by decide)).symm.trans cI,
      fun j hj => (rp_heq_hp rfl rfl heq (rp_ge_add hoB3 j)).trans (aO j hj),
      fun j hj => (rp_heq_hp rfl rfl heq (rp_ge_add hiB3 j)).trans (aI j hj),
      fun x hx hn' rO rI =>
        (heq x hx (rp_ne_mem hn' rfl) (rp_ne_mem hn' rfl)).symm.trans (fi x hx hn' rO rI)⟩
  · exact ⟨hOC, hIC, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ _ => rfl⟩
  · intro k wk omk hkm ⟨cO, cI, aO, aI, fi⟩ hkj hkb hwk
    have hks : ∀ s val, rpSlotB s = true → rpNotInB s rpPadInClobs = true →
        wm s = val → wk s = val := fun s val hs hni hv1 =>
      (fi s (of_decide_eq_true hs).1 (rp_not_in hni)
        (Or.inl (rp_lt_300 hs hoB3)) (Or.inl (rp_lt_300 hs hiB3))).trans hv1
    have hkPL : ∀ idx (hi : idx < 2 * refR.padM),
        wk (padListP + idx) =
          (refR.padList[idx]'(by rw [refR.padList_length]; exact hi)).val := fun idx hi => by
      have h3 : 300 ≤ padListP + idx := rp_ge_add hpl3 idx
      have hltO : padListP + idx < outB := lt_of_lt_of_le (Nat.add_lt_add_left hi _) hpl_le
      exact (fi _ (rp_ge32 h3) (rp_not_mem_300 rfl h3)
        (Or.inl hltO) (Or.inl (lt_of_lt_of_le hltO hoB_le_iB))).trans (hPL idx hi)
    refine rp_post_r (rp_of_lin (rp_eval_restPadInnerBody hw refR hwk hkm hix hig hPh
      hZw hpl3 hpl_w hoB3 hOI hIw hO63 hI63 hkPL hkj
      (hks _ _ rfl rfl hM) (hks _ _ rfl rfl hPLp) (hks _ _ rfl rfl hP)
      (hks _ _ rfl rfl higv) (hks _ _ rfl rfl hvv) (hks _ _ rfl rfl hixM)
      (hks _ _ rfl rfl hOB) (hks _ _ rfl rfl hIB) cO cI aO aI))
      fun wk' _ ⟨cO', cI', aO', aI', fk'⟩ => ?_
    exact ⟨(fk' dvJ (by decide) (rp_not_in rfl)
        (Or.inl (rp_lt_300 rfl hoB3)) (Or.inl (rp_lt_300 rfl hiB3))).trans hkj,
      (fk' dvJBnd (by decide) (rp_not_in rfl)
        (Or.inl (rp_lt_300 rfl hoB3)) (Or.inl (rp_lt_300 rfl hiB3))).trans hkb,
      cO', cI', aO', aI', fun x hx hn' rO rI =>
        (fk' x hx (rp_not_mem_sub hn' rfl) rO rI).trans (fi x hx hn' rO rI)⟩

private lemma rp_pad_vert_decode_eq (EB : ExplicitLaneSymBlockParams)
    (cf : CanonCfg) (L' : ℕ) (hd : cf.G.d = 2 ^ EB.kD) (hL : cf.G.L = EB.kD + L')
    {pIdx : ℕ} (hp : pIdx < cf.nX * cf.G.d * 2 ^ L') :
    let hn := le_trans (two_le_degExp EB.s₀) EB.hkD
    let refR := refRestData EB.kD hn EB.Dg
    let Rd := restData EB.kD L' hn EB.Dg cf.G ⟨hd, hL⟩
    let D := 2 ^ EB.kD
    let P := 2 ^ L'
    let ig := pIdx % P
    let v := (pIdx / P) % D
    let ix := pIdx / P / D
    let cV := restNPosEquiv Rd cf.eX
    let cZ := restPadArcEquiv cf EB.kD L' hn EB.Dg
    let pv := cV ⟨pIdx, hp⟩
    let zO := canonRestPadOutList cf EB.kD L' hn EB.Dg hd hL pv
    let zI := canonRestPadInList cf EB.kD L' hn EB.Dg hd hL pv
    pIdx < cf.nX * D * P ∧ ix < cf.nX ∧ ig < P ∧
      (rpPadPref refR false ix P ig v refR.padM).length = zO.length ∧
      (rpPadPref refR true ix P ig v refR.padM).length = zI.length ∧
      zO.length ≤ 63 ∧ zI.length ≤ 63 ∧
      (∀ (j : Fin zO.length) (hj : j.val < (rpPadPref refR false ix P ig v refR.padM).length),
        (rpPadPref refR false ix P ig v refR.padM)[j.val]'hj =
          (cZ.symm (zO[j.val]'j.isLt).1).val) ∧
      (∀ (j : Fin zI.length) (hj : j.val < (rpPadPref refR true ix P ig v refR.padM).length),
        (rpPadPref refR true ix P ig v refR.padM)[j.val]'hj =
          (cZ.symm (zI[j.val]'j.isLt).1).val) := by
  intro hn refR Rd D P ig v ix cV cZ pv zO zI
  have hp' : pIdx < cf.nX * D * P := by dsimp only [D, P]; rw [← hd]; exact hp
  have hig : ig < P := Nat.mod_lt _ (Nat.two_pow_pos L')
  have hv : v < D := Nat.mod_lt _ (Nat.two_pow_pos EB.kD)
  have hq : pIdx / P < cf.nX * D := Nat.div_lt_of_lt_mul (hp'.trans_eq (Nat.mul_comm _ _))
  have hix : ix < cf.nX := Nat.div_lt_of_lt_mul (hq.trans_eq (Nat.mul_comm _ _))
  let pv0 : Rd.NPos :=
    ((cf.eX ⟨ix, hix⟩, Fin.cast hd.symm ⟨v, hv⟩), (finVecEquiv L').symm ⟨ig, hig⟩)
  have hpv : pv = pv0 := by
    have hsym : (cV.symm pv0).val = pIdx := by
      have h0 : (cV.symm pv0).val =
          ((cf.eX.symm (cf.eX ⟨ix, hix⟩)).val * Rd.G.d + v) * P +
            (finVecEquiv L' ((finVecEquiv L').symm ⟨ig, hig⟩)).val := rfl
      rw [cf.eX.symm_apply_apply, (finVecEquiv L').apply_symm_apply] at h0
      have hRd : Rd.G.d = D := hd
      refine h0.trans ?_
      have e1 : ix * D + v = pIdx / P := Nat.div_add_mod' _ _
      have e2 : (pIdx / P) * P + ig = pIdx := Nat.div_add_mod' _ _
      dsimp only; rw [hRd, e1, e2]
    have hfin : (⟨pIdx, hp⟩ : Fin (cf.nX * Rd.G.d * 2 ^ L')) = cV.symm pv0 := Fin.ext hsym.symm
    exact (congrArg cV hfin).trans (cV.apply_symm_apply pv0)
  obtain ⟨hprefO, hprefI⟩ := rpPadPref_eq_outIn cf EB.kD L' hn EB.Dg hd hL pv0
  dsimp only [pv0] at hprefO hprefI
  rw [cf.eX.symm_apply_apply, (finVecEquiv L').apply_symm_apply] at hprefO hprefI
  have hprefO' : rpPadPref refR false ix P ig v refR.padM =
      zO.map (fun z => (cZ.symm z.1).val) := by
    dsimp only [zO]; rw [hpv]; exact hprefO
  have hprefI' : rpPadPref refR true ix P ig v refR.padM =
      zI.map (fun z => (cZ.symm z.1).val) := by
    dsimp only [zI]; rw [hpv]; exact hprefI
  obtain ⟨hlenO, hlenI⟩ := rpPadOutIn_len_le_63 cf EB.kD L' hn EB.Dg hd hL pv
  have hlO : (rpPadPref refR false ix P ig v refR.padM).length = zO.length :=
    (congrArg List.length hprefO').trans (List.length_map _)
  have hlI : (rpPadPref refR true ix P ig v refR.padM).length = zI.length :=
    (congrArg List.length hprefI').trans (List.length_map _)
  refine ⟨hp', hix, hig, hlO, hlI, hlenO, hlenI, fun j hj => ?_, fun j hj => ?_⟩
  · have hg := congrArg (fun l : List ℕ => l[j.val]?) hprefO'
    rw [List.getElem?_eq_getElem hj,
      List.getElem?_eq_getElem (by rw [List.length_map]; exact j.isLt), List.getElem_map] at hg
    exact Option.some.inj hg
  · have hg := congrArg (fun l : List ℕ => l[j.val]?) hprefI'
    rw [List.getElem?_eq_getElem hj,
      List.getElem?_eq_getElem (by rw [List.length_map]; exact j.isLt), List.getElem_map] at hg
    exact Option.some.inj hg

private lemma rp_eval_restPadVertLoop {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (EB : ExplicitLaneSymBlockParams)
    (cf : CanonCfg) (L' : ℕ) (hd : cf.G.d = 2 ^ EB.kD) (hL : cf.G.L = EB.kD + L')
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w) {padListP hp0 : ℕ}
    (hPh : 2 ^ L' < 2 ^ (w - 1)) (hDh : 2 ^ EB.kD < 2 ^ (w - 1))
    (hMh : (refRestData EB.kD (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg).padM <
      2 ^ (w - 1))
    (hVh : cf.nX * cf.G.d * 2 ^ L' < 2 ^ (w - 1))
    (hZw : cf.nX * (refRestData EB.kD (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg).padM *
      2 * 2 ^ L' < 2 ^ w)
    (hpl3 : 300 ≤ padListP)
    (hpl_le : padListP + 2 * (refRestData EB.kD
      (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg).padM ≤ hp0)
    (h300_hp : 300 ≤ hp0)
    (hEnd : hp0 + (132 * (cf.nX * cf.G.d * 2 ^ L') +
      3 * (cf.nX * (refRestData EB.kD (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg).padM *
        2 * 2 ^ L')) < 2 ^ w)
    (hPL : ∀ idx (hi : idx < 2 * (refRestData EB.kD
        (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg).padM),
      wm (padListP + idx) =
        ((refRestData EB.kD (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg).padList[idx]'(by
          rw [RestorationData.padList_length]; exact hi)).val)
    (hV : wm dvP2 = cf.nX * cf.G.d * 2 ^ L')
    (hP : wm dvWorkH = 2 ^ L') (hD : wm dvWorkE = 2 ^ EB.kD)
    (hM : wm dvWorkF =
      (refRestData EB.kD (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg).padM)
    (hPLp : wm dvWorkG = padListP)
    (hA : wm dvWorkA = hp0)
    (hB : wm dvWorkB = hp0 + 2 * (cf.nX * cf.G.d * 2 ^ L'))
    (hP0 : wm dvP0 = hp0 + 4 * (cf.nX * cf.G.d * 2 ^ L') +
      3 * (cf.nX * (refRestData EB.kD (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg).padM *
        2 * 2 ^ L'))
    (hP1 : wm dvP1 = hp0 + 68 * (cf.nX * cf.G.d * 2 ^ L') +
      3 * (cf.nX * (refRestData EB.kD (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg).padM *
        2 * 2 ^ L')) :
    let hn := le_trans (two_le_degExp EB.s₀) EB.hkD
    let Rd := restData EB.kD L' hn EB.Dg cf.G ⟨hd, hL⟩
    let padM := (refRestData EB.kD hn EB.Dg).padM
    let numV := cf.nX * Rd.G.d * 2 ^ L'
    let numZ := cf.nX * padM * 2 * 2 ^ L'
    let cV := restNPosEquiv Rd cf.eX
    let cZ := restPadArcEquiv cf EB.kD L' hn EB.Dg
    let zOut := canonRestPadOutList cf EB.kD L' hn EB.Dg hd hL
    let zIn := canonRestPadInList cf EB.kD L' hn EB.Dg hd hL
    let zOB := hp0 + 4 * numV + 3 * numZ
    let zIB := hp0 + 68 * numV + 3 * numZ
    RpRuns w R A u Dc (hForRange dvI dvIBnd (eC 0) (eV dvP2) restPadVertBody) wm om
      (150 + numV * (714 * w + 2320 + padM * (132 * w + 2040) + 180)) (fun w' =>
        (∀ k : Fin numV,
          w' (hp0 + 2 * k.val) = zOB + 64 * k.val ∧
          w' (hp0 + 2 * k.val + 1) = (zOut (cV k)).length ∧
          w' (hp0 + 2 * numV + 2 * k.val) = zIB + 64 * k.val ∧
          w' (hp0 + 2 * numV + 2 * k.val + 1) = (zIn (cV k)).length ∧
          (∀ j : Fin (zOut (cV k)).length,
            w' (zOB + 64 * k.val + j.val) = (cZ.symm ((zOut (cV k))[j.val]'j.isLt).1).val) ∧
          (∀ j : Fin (zIn (cV k)).length,
            w' (zIB + 64 * k.val + j.val) = (cZ.symm ((zIn (cV k))[j.val]'j.isLt).1).val)) ∧
        (∀ x, 32 ≤ x → x ∉ rpPadVertClobs →
          (x < hp0 ∨ hp0 + 4 * numV ≤ x) →
          (x < zOB ∨ hp0 + (132 * numV + 3 * numZ) ≤ x) → w' x = wm x)) := by
  intro hn Rd padM numV numZ cV cZ zOut zIn zOB zIB
  let refR := refRestData EB.kD hn EB.Dg
  have hpow := rp_pow_split hw
  have hPpos : 0 < 2 ^ L' := Nat.two_pow_pos L'
  have hDpos : 0 < 2 ^ EB.kD := Nat.two_pow_pos EB.kD
  have hP2 : 2 * 2 ^ L' ≤ 2 ^ w := rp_two_mul_le hPh hpow
  have hD2 : 2 * 2 ^ EB.kD ≤ 2 ^ w := rp_two_mul_le hDh hpow
  have hzIH3 : 300 ≤ hp0 + 2 * numV := rp_ge_add h300_hp _
  have hzOB3 : 300 ≤ zOB := rp_ge_add (rp_ge_add h300_hp _) _
  have hzIB3 : 300 ≤ zIB := rp_ge_add (rp_ge_add h300_hp _) _
  have hhp_le_zOB : hp0 ≤ zOB := rp_ge_add (Nat.le_add_right hp0 _) _
  let InvV : ℕ → (ℕ → ℕ) → Prop := fun m wm0 =>
    (∀ k : Fin numV, k.val < m →
      wm0 (hp0 + 2 * k.val) = zOB + 64 * k.val ∧
      wm0 (hp0 + 2 * k.val + 1) = (zOut (cV k)).length ∧
      wm0 (hp0 + 2 * numV + 2 * k.val) = zIB + 64 * k.val ∧
      wm0 (hp0 + 2 * numV + 2 * k.val + 1) = (zIn (cV k)).length ∧
      (∀ j : Fin (zOut (cV k)).length,
        wm0 (zOB + 64 * k.val + j.val) = (cZ.symm ((zOut (cV k))[j.val]'j.isLt).1).val) ∧
      (∀ j : Fin (zIn (cV k)).length,
        wm0 (zIB + 64 * k.val + j.val) = (cZ.symm ((zIn (cV k))[j.val]'j.isLt).1).val)) ∧
    (∀ x, 32 ≤ x → x ∉ rpPadVertClobs →
      (x < hp0 ∨ hp0 + 4 * numV ≤ x) →
      (x < zOB ∨ hp0 + (132 * numV + 3 * numZ) ≤ x) → wm0 x = wm x)
  refine rp_post_r (rp_for0_v hw dvI dvIBnd dvP2
    (stepCost := 714 * w + 2320 + padM * (132 * w + 2040))
    rfl rfl rfl (by decide) (by decide) restPadVertBody_noStoreOut hwm hV InvV ?_ ?_ ?_)
    (fun w' _ ⟨hk, hf⟩ => ⟨fun k => hk k k.isLt, hf⟩)
  · intro m wa wb heq ⟨hk, hf⟩
    have hge : ∀ y, 300 ≤ y → wb y = wa y := fun y hy => rp_heq_hp rfl rfl heq hy
    refine ⟨fun k hkm => ?_, fun x hx hn' r1 r2 =>
      (heq x hx (rp_ne_mem hn' rfl) (rp_ne_mem hn' rfl)).symm.trans (hf x hx hn' r1 r2)⟩
    obtain ⟨a0, a1, a2, a3, a4, a5⟩ := hk k hkm
    exact ⟨(hge _ (rp_ge_add h300_hp _)).trans a0,
      (hge _ (rp_ge_add (rp_ge_add h300_hp _) 1)).trans a1,
      (hge _ (rp_ge_add hzIH3 _)).trans a2,
      (hge _ (rp_ge_add (rp_ge_add hzIH3 _) 1)).trans a3,
      fun j => (hge _ (rp_ge_add (rp_ge_add hzOB3 _) _)).trans (a4 j),
      fun j => (hge _ (rp_ge_add (rp_ge_add hzIB3 _) _)).trans (a5 j)⟩
  · exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ _ => rfl⟩
  · intro pIdx w0 om0 hp ⟨hk, hf⟩ hpi hpb hw0
    have h0s : ∀ s val, rpSlotB s = true → rpNotInB s rpPadVertClobs = true →
        wm s = val → w0 s = val := fun s val hs hv hvm =>
      (hf s (of_decide_eq_true hs).1 (rp_not_in hv)
        (Or.inl (rp_lt_300 hs h300_hp)) (Or.inl (rp_lt_300 hs hzOB3))).trans hvm
    have h0P := h0s dvWorkH _ rfl rfl hP
    have h0D := h0s dvWorkE _ rfl rfl hD
    have h0M := h0s dvWorkF _ rfl rfl hM
    have h0PL := h0s dvWorkG _ rfl rfl hPLp
    have h0A := h0s dvWorkA _ rfl rfl hA
    have h0B := h0s dvWorkB _ rfl rfl hB
    have h0P0 := h0s dvP0 _ rfl rfl hP0
    have h0P1 := h0s dvP1 _ rfl rfl hP1
    obtain ⟨hp'lt, hix, hig, hlO, hlI, hO63, hI63, hgO, hgI⟩ :=
      rp_pad_vert_decode_eq EB cf L' hd hL hp
    obtain ⟨hbOw, hbIw, hbOI, hbI64, hbHOI, hbHIw, hbO1, hbO2, hbI1, hbI2⟩ :=
      rp_pad_vert_bounds hp hEnd
    have hoB3 : 300 ≤ zOB + 64 * pIdx := rp_ge_add hzOB3 (64 * pIdx)
    have hiB3 : 300 ≤ zIB + 64 * pIdx := rp_ge_add hzIB3 (64 * pIdx)
    dsimp only [restPadVertBody, mSeqList]
    refine rp_weaken (c' := (582 * w + 1310) +
        ((150 + padM * (132 * w + 1860 + 180)) + (132 * w + 860))) ?_
        (rp_pad_vert_cost_le padM w)
    refine rp_bind_r hw hw0 (rp_of_lin
      (rp_eval_restPadVertPre hw hw0 hp'lt (lt_trans hp hVh) hPpos hP2 hDpos hD2
        hMh hZw hbOw hbIw hpi h0P h0D h0M h0P0 h0P1)) ?_
    rintro s1 hs1 ⟨u1ig, u1v, u1ixM, u1OB, u1IB, u1OC, u1IC, g1⟩
    have h1PL : ∀ idx (hi : idx < 2 * refR.padM),
        s1 (padListP + idx) =
          (refR.padList[idx]'(by rw [refR.padList_length]; exact hi)).val := fun idx hi => by
      have h3 : 300 ≤ padListP + idx := rp_ge_add hpl3 idx
      have hlt0 : padListP + idx < hp0 := lt_of_lt_of_le (Nat.add_lt_add_left hi _) hpl_le
      exact (g1 _ (rp_ge32 h3) (rp_not_mem_300 rfl h3)).trans
        ((hf _ (rp_ge32 h3) (rp_not_mem_300 rfl h3)
          (Or.inl hlt0) (Or.inl (lt_of_lt_of_le hlt0 hhp_le_zOB))).trans (hPL idx hi))
    refine rp_bind_r hw hs1
      (rp_eval_restPadInnerLoop hw refR hs1 hix hig hPh hZw hpl3
        (le_trans hpl_le (rp_ge_add hhp_le_zOB (64 * pIdx))) hoB3 hbOI hbI64
        (hlO.le.trans hO63) (hlI.le.trans hI63) h1PL
        (rp_fr_clob g1 rfl rfl h0M) (rp_fr_clob g1 rfl rfl h0PL)
        (rp_fr_clob g1 rfl rfl h0P) u1ig u1v u1ixM u1OB u1IB u1OC u1IC) ?_
    rintro s2 hs2 ⟨u2OC, u2IC, u2Oa, u2Ia, g2⟩
    have h2s : ∀ s val, rpSlotB s = true → rpNotInB s rpPadInClobs = true →
        s1 s = val → s2 s = val := fun s val hs hni hv1 =>
      (g2 s (of_decide_eq_true hs).1 (rp_not_in hni)
        (Or.inl (rp_lt_300 hs hoB3)) (Or.inl (rp_lt_300 hs hiB3))).trans hv1
    refine rp_post_r (rp_of_lin
      (rp_eval_restPadVertPost hw hs2 h300_hp hbHOI hbHIw
        (h2s _ _ rfl rfl (rp_fr_clob g1 rfl rfl hpi))
        (h2s _ _ rfl rfl (rp_fr_clob g1 rfl rfl h0A))
        (h2s _ _ rfl rfl (rp_fr_clob g1 rfl rfl h0B))
        (h2s _ _ rfl rfl u1OB) (h2s _ _ rfl rfl u1IB) u2OC u2IC))
      fun s3 _ ⟨u30, u31, u32, u33, g3⟩ => ?_
    have h3i : s3 dvI = pIdx :=
      (g3 dvI (by decide) (by decide)
        (Or.inl (rp_lt_300 rfl (rp_ge_add h300_hp _)))
        (Or.inl (rp_lt_300 rfl (rp_ge_add hzIH3 _)))).trans
        (h2s _ _ rfl rfl (rp_fr_clob g1 rfl rfl hpi))
    have h3b : s3 dvIBnd = numV :=
      (g3 dvIBnd (by decide) (by decide)
        (Or.inl (rp_lt_300 rfl (rp_ge_add h300_hp _)))
        (Or.inl (rp_lt_300 rfl (rp_ge_add hzIH3 _)))).trans
        (h2s _ _ rfl rfl (rp_fr_clob g1 rfl rfl hpb))
    refine ⟨h3i, h3b, fun k' hk' => ?_, fun x hx hn' r1 r2 => ?_⟩
    · by_cases hke : k'.val = pIdx
      · have hk_eq : k' = ⟨pIdx, hp⟩ := Fin.ext hke
        subst hk_eq
        refine ⟨u30, u31.trans hlO, u32, u33.trans hlI, fun j => ?_, fun j => ?_⟩
        · have hj3 := rp_ge_add hoB3 j.val
          have hj' := j.isLt.trans_eq hlO.symm
          exact (g3 _ (rp_ge32 hj3) (rp_ne_300 rfl hj3)
            (Or.inr (rp_ge_add hbO1 j.val)) (Or.inr (rp_ge_add hbO2 j.val))).trans
            ((u2Oa j.val hj').trans (hgO j hj'))
        · have hj3 := rp_ge_add hiB3 j.val
          have hj' := j.isLt.trans_eq hlI.symm
          exact (g3 _ (rp_ge32 hj3) (rp_ne_300 rfl hj3)
            (Or.inr (rp_ge_add hbI1 j.val)) (Or.inr (rp_ge_add hbI2 j.val))).trans
            ((u2Ia j.val hj').trans (hgI j hj'))
      · have hklt : k'.val < pIdx := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk') hke
        obtain ⟨a0, a1, a2, a3, a4, a5⟩ := hk k' hklt
        have hkeep : ∀ y, 300 ≤ y →
            (y < hp0 + 2 * pIdx ∨ hp0 + 2 * pIdx + 2 ≤ y) →
            (y < hp0 + 2 * numV + 2 * pIdx ∨ hp0 + 2 * numV + 2 * pIdx + 2 ≤ y) →
            (y < zOB + 64 * pIdx ∨ zOB + 64 * pIdx + 64 ≤ y) →
            (y < zIB + 64 * pIdx ∨ zIB + 64 * pIdx + 64 ≤ y) →
            s3 y = w0 y := fun y hy r1 r2 r3 r4 =>
          (g3 y (rp_ge32 hy) (rp_ne_300 rfl hy) r1 r2).trans
            ((g2 y (rp_ge32 hy) (rp_not_mem_300 rfl hy) r3 r4).trans
              (g1 y (rp_ge32 hy) (rp_not_mem_300 rfl hy)))
        obtain ⟨⟨o00, o01, o02, o03⟩, ⟨i00, i01, i02, i03⟩⟩ :=
          rp_pad_vert_prev_hdr (hp0 := hp0) (numZ := numZ) hklt hp (by decide : 0 < 2)
        obtain ⟨⟨o10, o11, o12, o13⟩, ⟨i10, i11, i12, i13⟩⟩ :=
          rp_pad_vert_prev_hdr (hp0 := hp0) (numZ := numZ) hklt hp (by decide : 1 < 2)
        obtain ⟨hko, hki⟩ := rpPadOutIn_len_le_63 cf EB.kD L' hn EB.Dg hd hL (cV k')
        refine ⟨(hkeep _ (rp_ge_add h300_hp _) o00 o01 o02 o03).trans a0,
          (hkeep _ (rp_ge_add (rp_ge_add h300_hp _) 1) o10 o11 o12 o13).trans a1,
          (hkeep _ (rp_ge_add hzIH3 _) i00 i01 i02 i03).trans a2,
          (hkeep _ (rp_ge_add (rp_ge_add hzIH3 _) 1) i10 i11 i12 i13).trans a3,
          fun j => ?_, fun j => ?_⟩
        · have hj64 : j.val < 64 := Nat.lt_succ_of_le (le_trans (Nat.le_of_lt j.isLt) hko)
          obtain ⟨⟨b0, b1, b2, b3⟩, _⟩ :=
            rp_pad_vert_prev_body (hp0 := hp0) (numZ := numZ) hklt hp hj64
          exact (hkeep _ (rp_ge_add (rp_ge_add hzOB3 _) _) b0 b1 b2 b3).trans (a4 j)
        · have hj64 : j.val < 64 := Nat.lt_succ_of_le (le_trans (Nat.le_of_lt j.isLt) hki)
          obtain ⟨_, ⟨b0, b1, b2, b3⟩⟩ :=
            rp_pad_vert_prev_body (hp0 := hp0) (numZ := numZ) hklt hp hj64
          exact (hkeep _ (rp_ge_add (rp_ge_add hzIB3 _) _) b0 b1 b2 b3).trans (a5 j)
    · obtain ⟨q1, q2, q3, q4⟩ := rp_pad_vert_frame hp r1 r2
      exact (g3 x hx (rp_ne_mem hn' rfl) q1 q2).trans
        ((g2 x hx (rp_not_mem_sub hn' rfl) q3 q4).trans
          ((g1 x hx (rp_not_mem_sub hn' rfl)).trans (hf x hx hn' r1 r2)))

lemma evalMemStmt_hBuildRestPadParams {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (EB : ExplicitLaneSymBlockParams)
    (cf : CanonCfg) (L' : ℕ) (hd : cf.G.d = 2 ^ EB.kD) (hL : cf.G.L = EB.kD + L')
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (deg4P hp0 : ℕ)
    (h300_deg4 : 300 ≤ deg4P)
    (hDeg4_le : deg4P + (deg4RefWords EB.kD (le_trans (two_le_degExp EB.s₀) EB.hkD)
      EB.Dg deg4P).length ≤ hp0)
    (hDeg4 : ∀ i : Fin (deg4RefWords EB.kD (le_trans (two_le_degExp EB.s₀) EB.hkD)
        EB.Dg deg4P).length,
      wm (deg4P + i.val) = (deg4RefWords EB.kD (le_trans (two_le_degExp EB.s₀) EB.hkD)
        EB.Dg deg4P)[i.val]'i.isLt)
    (h2L'_half : 2 ^ L' < 2 ^ (w - 1))
    (hNX : wm dvCurNX = cf.nX) (hCurL : wm dvCurL = cf.G.L)
    (hDeg4Ptr : wm dvDeg4Ptr = deg4P) (hHp : wm dvHeap = hp0)
    (hHpEnd :
      let hn := le_trans (two_le_degExp EB.s₀) EB.hkD
      let numV := cf.nX * cf.G.d * 2 ^ L'
      let numZ := cf.nX * (refRestData EB.kD hn EB.Dg).padM * 2 * 2 ^ L'
      hp0 + restPadParamsHeapSz numV numZ < 2 ^ w)
    {rem : ℕ}
    (hrem :
      let hn := le_trans (two_le_degExp EB.s₀) EB.hkD
      let padM := (refRestData EB.kD hn EB.Dg).padM
      let numV := cf.nX * cf.G.d * 2 ^ L'
      let numZ := cf.nX * padM * 2 * 2 ^ L'
      restPadParamsCost numV numZ padM w ≤ rem) :
    let hn := le_trans (two_le_degExp EB.s₀) EB.hkD
    let Rd := restData EB.kD L' hn EB.Dg cf.G ⟨hd, hL⟩
    let padM := (refRestData EB.kD hn EB.Dg).padM
    let numV := cf.nX * Rd.G.d * 2 ^ L'
    let numZ := cf.nX * padM * 2 * 2 ^ L'
    let cV : Fin numV ≃ Rd.NPos := restNPosEquiv Rd cf.eX
    let cZ : Fin numZ ≃ CanonRestPadArc cf EB.kD L' hn EB.Dg :=
      restPadArcEquiv cf EB.kD L' hn EB.Dg
    let zOut := canonRestPadOutList cf EB.kD L' hn EB.Dg hd hL
    let zIn := canonRestPadInList cf EB.kD L' hn EB.Dg hd hL
    ∃ (wm' : ℕ → ℕ) (rem' : ℕ) (zOutListPtrs zInListPtrs : Fin numV → ℕ),
      evalMemStmt w R A u Dc (hBuildRestPadParams EB) wm om rem = some (wm', om, rem') ∧
      rem - restPadParamsCost numV numZ padM w ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      wm' dvP2 = numV ∧
      wm' dvTmpD = numZ ∧
      wm' dvHeap = hp0 + restPadParamsHeapSz numV numZ ∧
      300 ≤ wm' dvWorkA ∧ wm' dvWorkA + 2 * numV ≤ wm' dvHeap ∧
      300 ≤ wm' dvWorkB ∧ wm' dvWorkB + 2 * numV ≤ wm' dvHeap ∧
      300 ≤ wm' dvWorkC ∧ wm' dvWorkC + 3 * numZ ≤ wm' dvHeap ∧
      (∀ k : Fin numV, wm' (wm' dvWorkA + 2 * k.val) = zOutListPtrs k ∧
        wm' (wm' dvWorkA + 2 * k.val + 1) = (zOut (cV k)).length) ∧
      (∀ k : Fin numV, 0 < (zOut (cV k)).length →
        300 ≤ zOutListPtrs k ∧ zOutListPtrs k + (zOut (cV k)).length ≤ wm' dvHeap ∧
        ∀ j : Fin (zOut (cV k)).length,
          wm' (zOutListPtrs k + j.val) = (cZ.symm ((zOut (cV k))[j.val]'j.isLt).1).val) ∧
      (∀ k : Fin numV, wm' (wm' dvWorkB + 2 * k.val) = zInListPtrs k ∧
        wm' (wm' dvWorkB + 2 * k.val + 1) = (zIn (cV k)).length) ∧
      (∀ k : Fin numV, 0 < (zIn (cV k)).length →
        300 ≤ zInListPtrs k ∧ zInListPtrs k + (zIn (cV k)).length ≤ wm' dvHeap ∧
        ∀ j : Fin (zIn (cV k)).length,
          wm' (zInListPtrs k + j.val) = (cZ.symm ((zIn (cV k))[j.val]'j.isLt).1).val) ∧
      (∀ z : Fin numZ,
        wm' (wm' dvWorkC + 3 * z.val) =
          (cV.symm (canonRestPadSrc cf EB.kD L' hn EB.Dg hd hL (cZ z))).val ∧
        wm' (wm' dvWorkC + 3 * z.val + 1) =
          (cV.symm (canonRestPadDst cf EB.kD L' hn EB.Dg hd hL (cZ z))).val ∧
        wm' (wm' dvWorkC + 3 * z.val + 2) = 0) ∧
      (∀ x, 32 ≤ x → x ∉ restPadParamsClobs →
        (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro hn Rd padM numV numZ cV cZ zOut zIn
  let D := 2 ^ EB.kD
  let P := 2 ^ L'
  let padListP := deg4P + 7 + D
  have hpow := rp_pow_split hw
  have hP0 : 0 < P := Nat.two_pow_pos L'
  obtain ⟨hd4len, hm0, hm1, _, hm4, _, hPL, _⟩ := rp_deg4_facts EB.kD hn EB.Dg deg4P hDeg4
  have hnumV_eq : cf.nX * D * P = numV := by
    dsimp only [numV, Rd, restData, D, P]; rw [hd]
  have hEnd : hp0 + (132 * numV + 3 * numZ) < 2 ^ w := hHpEnd
  obtain ⟨h300_hp, hMh, hDh, hd4_5w, hpl_le, hVh, hZh, hVw, hZw, hzAP_w⟩ :=
    rp_pad_layout_bounds hpow h300_deg4 hd4len hDeg4_le
      (rp_deg4_D_le_two_padM EB.kD hn EB.Dg) hEnd
  have hhalf_le : 2 ^ (w - 1) ≤ 2 ^ w :=
    Nat.pow_le_pow_right (by decide) (Nat.sub_le w 1)
  have hL'w : L' < w :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_lt_of_le h2L'_half hhalf_le)
  have hkDw : EB.kD < 2 ^ w := lt_trans Nat.lt_two_pow_self (lt_of_lt_of_le hDh hhalf_le)
  have hpl3 : 300 ≤ padListP := rp_ge_add (rp_ge_add h300_deg4 7) D
  have hzAP3 : 300 ≤ hp0 + 4 * numV := rp_ge_add h300_hp (4 * numV)
  have hzOB3 : 300 ≤ hp0 + 4 * numV + 3 * numZ := rp_ge_add hzAP3 (3 * numZ)
  have hzIB3 : 300 ≤ hp0 + 68 * numV + 3 * numZ :=
    rp_ge_add (rp_ge_add h300_hp (68 * numV)) (3 * numZ)
  let zOB := hp0 + 4 * numV + 3 * numZ
  let zIB := hp0 + 68 * numV + 3 * numZ
  let hp' := hp0 + (132 * numV + 3 * numZ)
  have hrun : RpRuns w R A u Dc (hBuildRestPadParams EB) wm om
      (restPadParamsCost numV numZ padM w) (fun w' =>
        w' dvP2 = numV ∧ w' dvTmpD = numZ ∧ w' dvWorkA = hp0 ∧
        w' dvWorkB = hp0 + 2 * numV ∧ w' dvWorkC = hp0 + 4 * numV ∧ w' dvHeap = hp' ∧
        (∀ z : Fin numZ,
          w' (hp0 + 4 * numV + 3 * z.val) =
            (cV.symm (canonRestPadSrc cf EB.kD L' hn EB.Dg hd hL (cZ z))).val ∧
          w' (hp0 + 4 * numV + 3 * z.val + 1) =
            (cV.symm (canonRestPadDst cf EB.kD L' hn EB.Dg hd hL (cZ z))).val ∧
          w' (hp0 + 4 * numV + 3 * z.val + 2) = 0) ∧
        (∀ k : Fin numV,
          w' (hp0 + 2 * k.val) = zOB + 64 * k.val ∧
          w' (hp0 + 2 * k.val + 1) = (zOut (cV k)).length ∧
          w' (hp0 + 2 * numV + 2 * k.val) = zIB + 64 * k.val ∧
          w' (hp0 + 2 * numV + 2 * k.val + 1) = (zIn (cV k)).length ∧
          (∀ j : Fin (zOut (cV k)).length,
            w' (zOB + 64 * k.val + j.val) = (cZ.symm ((zOut (cV k))[j.val]'j.isLt).1).val) ∧
          (∀ j : Fin (zIn (cV k)).length,
            w' (zIB + 64 * k.val + j.val) = (cZ.symm ((zIn (cV k))[j.val]'j.isLt).1).val)) ∧
        (∀ x, 32 ≤ x → x ∉ restPadParamsClobs → (x < hp0 ∨ hp' ≤ x) → w' x = wm x)) := by
    dsimp only [hBuildRestPadParams, mSeqList]
    refine rp_weaken (c' := (0 * w + 650) + ((330 * w + 750) + ((330 * w + 1100) +
        ((150 + numZ * (840 * w + 3040 + 180)) +
          (150 + numV * (714 * w + 2320 + padM * (132 * w + 2040) + 180)))))) ?_
        (rp_pad_cost_le numV numZ padM w)
    refine rp_bind_r hw hwm (rp_of_lin
      (rp_eval_restPadInitA1 hw EB hwm hL hL'w hkDw h300_deg4 hd4_5w
        hCurL hDeg4Ptr hm0 hm1 hm4)) ?_
    rintro w1 hw1 ⟨h1P, h1D, h1M, h1PL, f1⟩
    refine rp_bind_r hw hw1 (rp_of_lin
      (rp_eval_restPadInitA2 hw hw1 hP0 hDh hMh h2L'_half (hnumV_eq.symm ▸ hVw) hZw
        (rp_fr_clob f1 rfl rfl hNX) h1D h1M h1P)) ?_
    rintro w2 hw2 ⟨h2V, h2Z, f2⟩
    have h2V' : w2 dvP2 = numV := h2V.trans hnumV_eq
    refine rp_bind_r hw hw2 (rp_of_lin
      (rp_eval_restPadInitB hw hw2 hEnd
        (rp_fr_clob f2 rfl rfl (rp_fr_clob f1 rfl rfl hHp)) h2V' h2Z)) ?_
    rintro w3 hw3 ⟨h3A, h3B, h3C, h3P0, h3P1, h3Hp, f3⟩
    have h3P := rp_fr_clob f3 rfl rfl (rp_fr_clob f2 rfl rfl h1P)
    have h3D := rp_fr_clob f3 rfl rfl (rp_fr_clob f2 rfl rfl h1D)
    have h3M := rp_fr_clob f3 rfl rfl (rp_fr_clob f2 rfl rfl h1M)
    have h3PL := rp_fr_clob f3 rfl rfl (rp_fr_clob f2 rfl rfl h1PL)
    have h3V := rp_fr_clob f3 rfl rfl h2V'
    have h3Z := rp_fr_clob f3 rfl rfl h2Z
    have h3PLm : ∀ idx (hi : idx < 2 * padM),
        w3 (padListP + idx) =
          ((refRestData EB.kD hn EB.Dg).padList[idx]'(by
            rw [RestorationData.padList_length]; exact hi)).val := fun idx hi => by
      have h3 := rp_ge_add hpl3 idx
      exact (f3 _ (rp_ge32 h3) (rp_not_mem_300 rfl h3)).trans
        ((f2 _ (rp_ge32 h3) (rp_not_mem_300 rfl h3)).trans
          ((f1 _ (rp_ge32 h3) (rp_not_mem_300 rfl h3)).trans (hPL idx hi)))
    refine rp_bind_r hw hw3
      (rp_eval_restPadArcLoop hw EB cf L' hd hL hw3 h2L'_half hDh hMh
        (hnumV_eq.symm ▸ hVw) hZh hpl3 (rp_ge_add hpl_le (4 * numV)) hzAP3 hzAP_w
        h3PLm h3P h3D h3M h3PL h3C h3Z) ?_
    rintro w4 hw4 ⟨h4A, f4⟩
    have h4PLm : ∀ idx (hi : idx < 2 * padM),
        w4 (padListP + idx) =
          ((refRestData EB.kD hn EB.Dg).padList[idx]'(by
            rw [RestorationData.padList_length]; exact hi)).val := fun idx hi => by
      have h3 := rp_ge_add hpl3 idx
      exact (f4 _ (rp_ge32 h3) (rp_not_mem_300 rfl h3)
        (Or.inl (lt_of_lt_of_le (Nat.add_lt_add_left hi _)
          (rp_ge_add hpl_le (4 * numV))))).trans (h3PLm idx hi)
    refine rp_post_r
      (rp_eval_restPadVertLoop hw EB cf L' hd hL hw4 h2L'_half hDh hMh hVh hZw
        hpl3 hpl_le h300_hp hEnd h4PLm
        (rp_fr_clob_rg f4 hzAP3 rfl rfl h3V) (rp_fr_clob_rg f4 hzAP3 rfl rfl h3P)
        (rp_fr_clob_rg f4 hzAP3 rfl rfl h3D) (rp_fr_clob_rg f4 hzAP3 rfl rfl h3M)
        (rp_fr_clob_rg f4 hzAP3 rfl rfl h3PL) (rp_fr_clob_rg f4 hzAP3 rfl rfl h3A)
        (rp_fr_clob_rg f4 hzAP3 rfl rfl h3B) (rp_fr_clob_rg f4 hzAP3 rfl rfl h3P0)
        (rp_fr_clob_rg f4 hzAP3 rfl rfl h3P1))
      fun w5 _ ⟨h5V, f5⟩ => ?_
    have h5s : ∀ s val, rpSlotB s = true → rpNotInB s rpPadVertClobs = true →
        rpNotInB s rpPadArcClobs = true → w3 s = val → w5 s = val := fun s val hs hv ha hv3 =>
      (f5 s (of_decide_eq_true hs).1 (rp_not_in hv)
        (Or.inl (rp_lt_300 hs h300_hp)) (Or.inl (rp_lt_300 hs hzOB3))).trans
        (rp_fr_clob_rg f4 hzAP3 hs ha hv3)
    refine ⟨h5s _ _ rfl rfl rfl h3V, h5s _ _ rfl rfl rfl h3Z,
      h5s _ _ rfl rfl rfl h3A, h5s _ _ rfl rfl rfl h3B,
      h5s _ _ rfl rfl rfl h3C, h5s _ _ rfl rfl rfl h3Hp,
      fun z => ?_, h5V, fun x hx hn' hrg => ?_⟩
    · obtain ⟨a0, a1, a2⟩ := h4A z
      have hka : ∀ d, d < 3 →
          w5 (hp0 + 4 * numV + 3 * z.val + d) = w4 (hp0 + 4 * numV + 3 * z.val + d) :=
        fun d hd' => by
          have h3 := rp_ge_add (rp_ge_add hzAP3 (3 * z.val)) d
          obtain ⟨q1, q2⟩ := rp_pad_arc_keep (hp0 := hp0) (numV := numV) z.isLt hd'
          exact f5 _ (rp_ge32 h3) (rp_not_mem_300 rfl h3) (Or.inr q1) (Or.inl q2)
      exact ⟨(hka 0 (by decide)).trans a0, (hka 1 (by decide)).trans a1,
        (hka 2 (by decide)).trans a2⟩
    · obtain ⟨q1, q2, q3⟩ := rp_pad_outer_frame hrg
      exact (f5 x hx (rp_not_mem_sub hn' rfl) q1 q2).trans
        ((f4 x hx (rp_not_mem_sub hn' rfl) q3).trans
          ((f3 x hx (rp_not_mem_sub hn' rfl)).trans
            ((f2 x hx (rp_not_mem_sub hn' rfl)).trans (f1 x hx (rp_not_mem_sub hn' rfl)))))
  obtain ⟨wm', rem', hev, hr, hwm', hp2, htd, hwa, hwb, hwc, hwh, hza, hzv, hfr⟩ := hrun rem hrem
  obtain ⟨heA, heB, heC⟩ := rp_pad_end_bounds hp0 numV numZ
  refine ⟨wm', rem', fun k => zOB + 64 * k.val, fun k => zIB + 64 * k.val,
    hev, hr, hwm', hp2, htd, hwh,
    hwa ▸ h300_hp, by rw [hwa, hwh]; exact heA,
    hwb ▸ rp_ge_add h300_hp (2 * numV), by rw [hwb, hwh]; exact heB,
    hwc ▸ hzAP3, by rw [hwc, hwh]; exact heC,
    fun k => by rw [hwa]; exact ⟨(hzv k).1, (hzv k).2.1⟩,
    fun k _ =>
      ⟨rp_ge_add hzOB3 (64 * k.val),
        by rw [hwh]; exact (rp_pad_list_end k.isLt
          (rpPadOutIn_len_le_63 cf EB.kD L' hn EB.Dg hd hL (cV k)).1).1,
        (hzv k).2.2.2.2.1⟩,
    fun k => by rw [hwb]; exact ⟨(hzv k).2.2.1, (hzv k).2.2.2.1⟩,
    fun k _ =>
      ⟨rp_ge_add hzIB3 (64 * k.val),
        by rw [hwh]; exact (rp_pad_list_end k.isLt
          (rpPadOutIn_len_le_63 cf EB.kD L' hn EB.Dg hd hL (cV k)).2).2,
        (hzv k).2.2.2.2.2⟩,
    fun z => by rw [hwc]; exact hza z,
    fun x hx hn' hrg => hfr x hx hn' (hwh ▸ hrg)⟩

private def rpIsSafePart1Slot (x : ℕ) : Bool :=
  decide (32 ≤ x ∧ x < 300) &&
  !decide (32 ≤ x ∧ x ≤ 48) &&
  !decide (50 ≤ x ∧ x ≤ 77) &&
  !decide (98 ≤ x ∧ x ≤ 236) &&
  !decide (x = 265) &&
  !decide (270 ≤ x ∧ x ≤ 277) &&
  !decide (x = dvWorkD)

private lemma rp_part1_clobs_noPersistent :
    restMergeParamsClobs.all rpIsSafePart1Slot = true ∧
      restPadParamsClobs.all rpIsSafePart1Slot = true :=
  ⟨rfl, rfl⟩

/-! #### `MemStmt` Definitions for `hBuildRestToLaneParams` -/

/-- Loads `kD, L', nInt, intP, nE, ssP, sdP, eCP` for `hBuildRestToLaneParams`. -/
def restToLaneInit1 (EB : ExplicitLaneSymBlockParams) : MemStmt :=
  mSeqList [
    hAssign dvJBnd (eC EB.kD),
    hAssign dvJ (eSub (eV dvCurL) (eV dvJBnd)),
    hAssign dvTmpA (eLoad (eAdd (eV dvDeg4Ptr) (eC 2))),
    hAssign dvTmpB (eLoad (eAdd (eV dvDeg4Ptr) (eC 5))),
    hAssign dvTmpC (eLoad (eAdd (eV dvDIdxPtr) (eC 2))),
    hAssign dvQ (eLoad (eAdd (eV dvDIdxPtr) (eC 5))),
    hAssign dvQBnd (eLoad (eAdd (eV dvDIdxPtr) (eC 6))),
    hAssign dvE (eLoad (eAdd (eV dvDIdxPtr) (eC 10)))
  ]

/-- Loads `numA2, s2ATbl` from `dvNextFg` and `numA4, s4ATbl` from `dvCurFg`. -/
def restToLaneInit2a : MemStmt :=
  mSeqList [
    hAssign dvTmpE (eLoad (eAdd (eV dvNextFg) (eC 1))),
    hAssign dvEBnd (eLoad (eAdd (eV dvNextFg) (eC 3))),
    hAssign dvTmpF (eLoad (eAdd (eV dvCurFg) (eC 1))),
    hAssign dvV (eLoad (eAdd (eV dvCurFg) (eC 3)))
  ]

/-- Computes `nX' (Aux2), nR (Aux3), numV (TmpD), nL12 (Aux4)`. -/
def restToLaneInit2b : MemStmt :=
  mSeqList [
    hAssign dvAux2 (eMul (eV dvCurNX) (eV dvWorkE)),
    hAssign dvAux3 (eMul (eV dvAux2) (eC 64)),
    hAssign dvTmpD (eMul (eV dvAux2) (eV dvWorkH)),
    hAssign dvTmp1 (eMul (eV dvCurNX) (eC 2)),
    hAssign dvTmp1 (eMul (eV dvTmp1) (eV dvTmpA)),
    hAssign dvAux4 (eAdd (eV dvAux2) (eV dvTmp1))
  ]

/-- Allocates `graphP', widthsP', oldVPtr, arcToLanePtr, outCntP`. -/
def restToLaneInit3a : MemStmt :=
  mSeqList [
    hAssign dvWorkC (eV dvHeap),
    hAssign dvP0 (eAdd (eV dvWorkC) (eMul (eV dvAux3) (eC 6))),
    hAssign dvWorkA (eAdd (eV dvP0) (eMul (eV dvTmpD) (eC 64))),
    hAssign dvWorkB (eAdd (eV dvWorkA) (eV dvTmpD)),
    hAssign dvP1 (eAdd (eV dvWorkB) (eMul (eV dvTmpF) (eC 4)))
  ]

/-- Allocates `inCntP, rArcSlotP, ceToIntP, a3ToA2P` and updates `dvHeap`. -/
def restToLaneInit3b : MemStmt :=
  mSeqList [
    hAssign dvP2 (eAdd (eV dvP1) (eV dvAux2)),
    hAssign dvP3 (eAdd (eV dvP2) (eV dvAux2)),
    hAssign dvAux0 (eAdd (eV dvP3) (eMul (eV dvAux3) (eC 2))),
    hAssign dvAux1 (eAdd (eV dvAux0) (eV dvTmpC)),
    hAssign dvHeap (eAdd (eV dvAux1) (eV dvTmpE))
  ]

/-- Zeroes `outCnt[i]` and `inCnt[i]` for `i = dvI`. -/
def restToLaneZeroCntBody : MemStmt :=
  mSeqList [
    hStore (eAdd (eV dvP1) (eV dvI)) (eC 0),
    hStore (eAdd (eV dvP2) (eV dvI)) (eC 0)
  ]

/-- Decodes external `CanonRArc` (`r < nX'`) into `u (Tmp1), v (Tmp2), disp' (Acc1)`. -/
def restToLaneRArcB1 : MemStmt :=
  mSeqList [
    hAssign dvTmp1 (eV dvI),
    hAssign dvTmp3 (eAdd (eV dvCurGraph) (eMul (eV dvI) (eC 6))),
    hAssign dvTmp4 (eLoad (eV dvTmp3)),
    hAssign dvTmp5 (eLoad (eAdd (eV dvTmp3) (eC 1))),
    hAssign dvTmp6 (eLoad (eAdd (eV dvTmp3) (eC 2))),
    hAssign dvTmp2 (eMul (eV dvTmp4) (eV dvWorkE)),
    hAssign dvTmp2 (eAdd (eV dvTmp2) (eV dvTmp5)),
    hAssign dvAcc1 (eShr (eV dvTmp6) (eV dvJBnd))
  ]

/-- Decodes internal `CanonRArc` (`nX' ≤ r < nL12`) into `u (Tmp1), v (Tmp2), disp' (Acc1)`. -/
def restToLaneRArcB2 : MemStmt :=
  mSeqList [
    hAssign dvTmp3 (eSub (eV dvI) (eV dvAux2)),
    hAssign dvTmp4 (eMod (eV dvTmp3) (eV dvTmpA)),
    hAssign dvTmp3 (eDiv (eV dvTmp3) (eV dvTmpA)),
    hAssign dvTmp3 (eDiv (eV dvTmp3) (eC 2)),
    hAssign dvTmp3 (eMul (eV dvTmp3) (eV dvWorkE)),
    hAssign dvTmp4 (eAdd (eV dvTmpB) (eMul (eV dvTmp4) (eC 3))),
    hAssign dvTmp1 (eLoad (eV dvTmp4)),
    hAssign dvTmp1 (eAdd (eV dvTmp3) (eV dvTmp1)),
    hAssign dvTmp2 (eLoad (eAdd (eV dvTmp4) (eC 1))),
    hAssign dvTmp2 (eAdd (eV dvTmp3) (eV dvTmp2)),
    hAssign dvAcc1 (eC 0)
  ]

/-- Decodes padding `CanonRArc` (`r ≥ nL12`) into `u (Tmp1), v (Tmp2), disp' (Acc1)`. -/
def restToLaneRArcB3 : MemStmt :=
  mSeqList [
    hAssign dvTmp2 (eSub (eV dvI) (eV dvAux4)),
    hAssign dvTmp3 (eMod (eV dvTmp2) (eC 2)),
    hAssign dvTmp2 (eDiv (eV dvTmp2) (eC 2)),
    hAssign dvTmp4 (eMod (eV dvTmp2) (eV dvWorkF)),
    hAssign dvTmp2 (eDiv (eV dvTmp2) (eV dvWorkF)),
    restPadArcEnds,
    hAssign dvTmp2 (eMul (eV dvTmp2) (eV dvWorkE)),
    hAssign dvTmp1 (eAdd (eV dvTmp2) (eV dvTmp7)),
    hAssign dvTmp2 (eAdd (eV dvTmp2) (eV dvTmp8)),
    hAssign dvAcc1 (eC 0)
  ]

/-- Dispatches `r = dvI` to `restToLaneRArcB1`, `restToLaneRArcB2`, or `restToLaneRArcB3`. -/
def restToLaneRArcDec : MemStmt :=
  hIfZero (eUlt (eV dvI) (eV dvAux2))
    (hIfZero (eUlt (eV dvI) (eV dvAux4)) restToLaneRArcB3 restToLaneRArcB2)
    restToLaneRArcB1

/-- Allocates `os (Tmp3), is (Tmp4)` from `outCnt[u], inCnt[v]` and stores `rArcSlot[2*r]`. -/
def restToLaneEmitCnt : MemStmt :=
  mSeqList [
    hAssign dvTmp3 (eLoad (eAdd (eV dvP1) (eV dvTmp1))),
    hAssign dvTmp5 (eAdd (eV dvTmp3) (eC 1)),
    hStore (eAdd (eV dvP1) (eV dvTmp1)) (eV dvTmp5),
    hAssign dvTmp4 (eLoad (eAdd (eV dvP2) (eV dvTmp2))),
    hAssign dvTmp5 (eAdd (eV dvTmp4) (eC 1)),
    hStore (eAdd (eV dvP2) (eV dvTmp2)) (eV dvTmp5),
    hAssign dvTmp5 (eAdd (eV dvP3) (eMul (eV dvI) (eC 2))),
    hStore (eV dvTmp5) (eV dvTmp3),
    hStore (eAdd (eV dvTmp5) (eC 1)) (eV dvTmp4)
  ]

/-- Writes 3 consecutive words `(s0, s1, s2)` at `graphP' + 6 * (sV * 64 + sSlot) + off`. -/
def restToLaneWriteHalf (sV sSlot s0 s1 s2 off : ℕ) : MemStmt :=
  mSeqList [
    hAssign dvTmp5 (eMul (eV sV) (eC 64)),
    hAssign dvTmp5 (eAdd (eV dvTmp5) (eV sSlot)),
    hAssign dvTmp5 (eAdd (eV dvWorkC) (eMul (eV dvTmp5) (eC 6))),
    hStore (eAdd (eV dvTmp5) (eC off)) (eV s0),
    hStore (eAdd (eV dvTmp5) (eC (off + 1))) (eV s1),
    hStore (eAdd (eV dvTmp5) (eC (off + 2))) (eV s2)
  ]

/-- Single-pass body numbering `canonRArcList[dvI]` and filling `graphP'` and `rArcSlot`. -/
def restToLaneRArcBody : MemStmt :=
  mSeqList [
    restToLaneRArcDec,
    restToLaneEmitCnt,
    restToLaneWriteHalf dvTmp1 dvTmp3 dvTmp2 dvTmp4 dvAcc1 0,
    restToLaneWriteHalf dvTmp2 dvTmp4 dvTmp1 dvTmp3 dvAcc1 3
  ]

/-- Loop body building `ceToInt[ce]` for non-loop supply edges `ce = dvI < nE`. -/
def restToLaneCeBody : MemStmt :=
  mSeqList [
    hAssign dvTmp1 (eLoad (eAdd (eV dvQ) (eV dvI))),
    hAssign dvTmp2 (eLoad (eAdd (eV dvQBnd) (eV dvI))),
    hIfZero (eXor (eV dvTmp1) (eV dvTmp2))
      .nop
      (mSeqList [
        hStore (eAdd (eV dvAux0) (eV dvI)) (eV dvAcc1),
        hAssign dvAcc1 (eAdd (eV dvAcc1) (eC 1))
      ])
  ]

/-- Loop body scanning `S2` arc table to build `a3ToA2` and count `numA3 (dvVBnd)`. -/
def restToLaneA3Body : MemStmt :=
  mSeqList [
    hAssign dvTmp1 (eAdd (eV dvEBnd) (eMul (eV dvI) (eC 3))),
    hAssign dvTmp2 (eLoad (eV dvTmp1)),
    hAssign dvTmp3 (eLoad (eAdd (eV dvTmp1) (eC 1))),
    hIfZero (eXor (eV dvTmp2) (eV dvTmp3))
      .nop
      (mSeqList [
        hStore (eAdd (eV dvAux1) (eV dvVBnd)) (eV dvI),
        hAssign dvVBnd (eAdd (eV dvVBnd) (eC 1))
      ])
  ]

/-- Decodes supply arc `a2 = dvTmp2 ≥ numV` into `canonRArcList` index `r = dvTmp1`. -/
def restToLaneDecSupA : MemStmt :=
  mSeqList [
    hAssign dvTmp2 (eSub (eV dvTmp2) (eV dvTmpD)),
    hAssign dvTmp3 (eMod (eV dvTmp2) (eV dvTmpC)),
    hAssign dvTmp2 (eDiv (eV dvTmp2) (eV dvTmpC)),
    hAssign dvTmp4 (eMod (eV dvTmp2) (eC 2)),
    hAssign dvTmp2 (eDiv (eV dvTmp2) (eC 2)),
    hAssign dvTmp2 (eDiv (eV dvTmp2) (eV dvWorkH))
  ]

/-- Combines `ix (Tmp2), ei (Tmp3), c (Tmp4)` into `r = nX' + (ix * 2 + c) * nInt + ie (Tmp1)`. -/
def restToLaneDecSupB : MemStmt :=
  mSeqList [
    hAssign dvTmp3 (eLoad (eAdd (eV dvE) (eV dvTmp3))),
    hAssign dvTmp3 (eLoad (eAdd (eV dvAux0) (eV dvTmp3))),
    hAssign dvTmp2 (eMul (eV dvTmp2) (eC 2)),
    hAssign dvTmp2 (eAdd (eV dvTmp2) (eV dvTmp4)),
    hAssign dvTmp2 (eMul (eV dvTmp2) (eV dvTmpA)),
    hAssign dvTmp2 (eAdd (eV dvTmp2) (eV dvTmp3)),
    hAssign dvTmp1 (eAdd (eV dvAux2) (eV dvTmp2))
  ]

/-- Decodes `e = dvI < numA4` into `canonRArcList` index `r = dvTmp1`. -/
def restToLaneDecodeR : MemStmt :=
  hIfZero (eUlt (eV dvI) (eV dvVBnd))
    (mSeqList [
      hAssign dvTmp1 (eSub (eV dvI) (eV dvVBnd)),
      hAssign dvTmp1 (eDiv (eV dvTmp1) (eV dvWorkH)),
      hAssign dvTmp1 (eAdd (eV dvAux4) (eV dvTmp1))
    ])
    (mSeqList [
      hAssign dvTmp2 (eLoad (eAdd (eV dvAux1) (eV dvI))),
      hIfZero (eUlt (eV dvTmp2) (eV dvTmpD))
        (mSeqList [restToLaneDecSupA, restToLaneDecSupB])
        (hAssign dvTmp1 (eDiv (eV dvTmp2) (eV dvWorkH)))
    ])

/-- Loads `os (Tmp2), is (Tmp3)` from `rArcSlot[2*Tmp1]` and `src, dst, wd` from `s4ATbl[3*I]`. -/
def restToLaneLoadATL : MemStmt :=
  mSeqList [
    hAssign dvTmp1 (eAdd (eV dvP3) (eMul (eV dvTmp1) (eC 2))),
    hAssign dvTmp2 (eLoad (eV dvTmp1)),
    hAssign dvTmp3 (eLoad (eAdd (eV dvTmp1) (eC 1))),
    hAssign dvTmp1 (eAdd (eV dvV) (eMul (eV dvI) (eC 3))),
    hAssign dvTmp4 (eLoad (eV dvTmp1)),
    hAssign dvTmp5 (eLoad (eAdd (eV dvTmp1) (eC 1))),
    hAssign dvTmp6 (eLoad (eAdd (eV dvTmp1) (eC 2)))
  ]

/-- Stores `arcToLane[4*I .. +3]` and `widthsP'[srcPos * 64 + os] = wd`. -/
def restToLaneStoreATL : MemStmt :=
  mSeqList [
    hAssign dvTmp1 (eAdd (eV dvWorkB) (eMul (eV dvI) (eC 4))),
    hStore (eV dvTmp1) (eV dvTmp4),
    hStore (eAdd (eV dvTmp1) (eC 1)) (eV dvTmp2),
    hStore (eAdd (eV dvTmp1) (eC 2)) (eV dvTmp5),
    hStore (eAdd (eV dvTmp1) (eC 3)) (eV dvTmp3),
    hAssign dvTmp1 (eMul (eV dvTmp4) (eC 64)),
    hAssign dvTmp1 (eAdd (eV dvTmp1) (eV dvTmp2)),
    hStore (eAdd (eV dvP0) (eV dvTmp1)) (eV dvTmp6)
  ]

/-- Loop body filling `arcToLane[4*e .. +3]` and `widthsP'` for `e = dvI < numA4`. -/
def restToLaneATLBody : MemStmt :=
  mSeqList [restToLaneDecodeR, restToLaneLoadATL, restToLaneStoreATL]

/-- Updates `dvCurNX..dvCurWidths` to the new degree-64 `canonRestCfg` geometry. -/
def restToLaneEpilogue : MemStmt :=
  mSeqList [
    hAssign dvCurNX (eV dvAux2),
    hAssign dvCurD (eC 64),
    hAssign dvCurL (eV dvJ),
    hAssign dvCurNumPos (eV dvTmpD),
    hAssign dvCurGraph (eV dvWorkC),
    hAssign dvCurWidths (eV dvP0)
  ]

/-- Runs all six initialization and heap-allocation blocks for `hBuildRestToLaneParams`. -/
def restToLaneInit (EB : ExplicitLaneSymBlockParams) : MemStmt :=
  mSeqList [
    restPadInitA1 EB,
    restToLaneInit1 EB,
    restToLaneInit2a,
    restToLaneInit2b,
    restToLaneInit3a,
    restToLaneInit3b
  ]

/-- Builds `canonRestCfg` `SymGraphGeomMem`, `oldVPtr`, and `arcToLanePtr` (Move 5). -/
def hBuildRestToLaneParams (EB : ExplicitLaneSymBlockParams) : MemStmt :=
  mSeqList [
    restToLaneInit EB,
    hForRange dvI dvIBnd (eC 0) (eV dvAux2) restToLaneZeroCntBody,
    hForRange dvI dvIBnd (eC 0) (eV dvAux3) restToLaneRArcBody,
    hAssign dvAcc1 (eC 0),
    hForRange dvI dvIBnd (eC 0) (eV dvTmpC) restToLaneCeBody,
    hAssign dvVBnd (eC 0),
    hForRange dvI dvIBnd (eC 0) (eV dvTmpE) restToLaneA3Body,
    hForRange dvI dvIBnd (eC 0) (eV dvTmpD) (hStore (eAdd (eV dvWorkA) (eV dvI)) (eV dvI)),
    hForRange dvI dvIBnd (eC 0) (eV dvTmpF) restToLaneATLBody,
    restToLaneEpilogue
  ]

/-- Heap words allocated by `hBuildRestToLaneParams`. -/
def restToLaneParamsHeapSz (nX' numV numA2 numA4 nE : ℕ) : ℕ :=
  514 * nX' + 65 * numV + 4 * numA4 + nE + numA2

/-- Fuel bound for `hBuildRestToLaneParams` (linear in `nX', numV, numA2, numA4, nE`). -/
def restToLaneParamsCost (nX' numV numA2 numA4 nE w : ℕ) : ℕ :=
  700 * w + 6500 + nX' * (500 + 64 * (800 * w + 5500)) +
    nE * 1000 + numA2 * (100 * w + 1200) + numV * 400 +
    numA4 * (900 * w + 4800)

/-- Scalar slots modified by `hBuildRestToLaneParams`. -/
def restToLaneParamsClobs : List ℕ :=
  [dvHeap, dvCurNX, dvCurD, dvCurL, dvCurNumPos, dvCurGraph, dvCurWidths,
    dvI, dvIBnd, dvJ, dvJBnd, dvQ, dvQBnd, dvE, dvEBnd, dvV, dvVBnd,
    dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8, dvAcc1,
    dvTmpA, dvTmpB, dvTmpC, dvTmpD, dvTmpE, dvTmpF,
    dvAux0, dvAux1, dvAux2, dvAux3, dvAux4, dvP0, dvP1, dvP2, dvP3,
    dvWorkA, dvWorkB, dvWorkC, dvWorkE, dvWorkF, dvWorkG, dvWorkH]

lemma restToLaneParamsClobs_lt : ∀ x ∈ restToLaneParamsClobs, x < 300 :=
  rp_all_lt300 rfl

lemma restToLaneZeroCntBody_nso : restToLaneZeroCntBody.NoStoreOut = true :=
  rp_seq_nso (hStore_noStoreOut _ _) (hStore_noStoreOut _ _)

lemma restToLaneRArcBody_nso : restToLaneRArcBody.NoStoreOut = true := by
  dsimp only [restToLaneRArcBody, restToLaneRArcDec, restToLaneRArcB1, restToLaneRArcB2,
    restToLaneRArcB3,
    restPadArcEnds, restToLaneEmitCnt, restToLaneWriteHalf, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_nso
    | with_reducible apply hIfZero_noStoreOut
    | with_reducible exact hAssign_noStoreOut _ _
    | with_reducible exact hStore_noStoreOut _ _

lemma restToLaneCeBody_nso : restToLaneCeBody.NoStoreOut = true := by
  dsimp only [restToLaneCeBody, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_nso
    | with_reducible apply hIfZero_noStoreOut
    | with_reducible exact hAssign_noStoreOut _ _
    | with_reducible exact hStore_noStoreOut _ _
    | with_reducible exact rp_nop_nso

lemma restToLaneA3Body_nso : restToLaneA3Body.NoStoreOut = true := by
  dsimp only [restToLaneA3Body, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_nso
    | with_reducible apply hIfZero_noStoreOut
    | with_reducible exact hAssign_noStoreOut _ _
    | with_reducible exact hStore_noStoreOut _ _
    | with_reducible exact rp_nop_nso

lemma restToLaneATLBody_nso : restToLaneATLBody.NoStoreOut = true := by
  dsimp only [restToLaneATLBody, restToLaneDecodeR, restToLaneDecSupA, restToLaneDecSupB,
    restToLaneLoadATL, restToLaneStoreATL, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_nso
    | with_reducible apply hIfZero_noStoreOut
    | with_reducible exact hAssign_noStoreOut _ _
    | with_reducible exact hStore_noStoreOut _ _

private lemma restToLaneRArcBody_slt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w) :
    restToLaneRArcBody.AllSlotsLt (2 ^ w) := by
  dsimp only [restToLaneRArcBody, restToLaneRArcDec, restToLaneRArcB1, restToLaneRArcB2,
    restToLaneRArcB3,
    restPadArcEnds, restToLaneEmitCnt, restToLaneWriteHalf, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_slt
    | (with_reducible apply rp_assign_slt h32 h300) <;> decide
    | (with_reducible apply rp_store_slt h32 h300) <;> decide
    | (with_reducible apply rp_if_slt h32 h300); decide; decide

private lemma restToLaneATLBody_slt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w) :
    restToLaneATLBody.AllSlotsLt (2 ^ w) := by
  dsimp only [restToLaneATLBody, restToLaneDecodeR, restToLaneDecSupA, restToLaneDecSupB,
    restToLaneLoadATL, restToLaneStoreATL, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_slt
    | (with_reducible apply rp_assign_slt h32 h300) <;> decide
    | (with_reducible apply rp_store_slt h32 h300) <;> decide
    | (with_reducible apply rp_if_slt h32 h300); decide; decide

lemma hBuildRestToLaneParams_allSlotsLt (EB : ExplicitLaneSymBlockParams) (w : ℕ)
    (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w) :
    (hBuildRestToLaneParams EB).AllSlotsLt (2 ^ w) := by
  have hk1 : (hAssign dvTmp1 (eC EB.kD)).AllSlotsLt (2 ^ w) :=
    rp_assign_slt h32 h300 (by decide) (by simp [HExpr.depth]) rfl
  have hk2 : (hAssign dvJBnd (eC EB.kD)).AllSlotsLt (2 ^ w) :=
    rp_assign_slt h32 h300 (by decide) (by simp [HExpr.depth]) rfl
  have hR := restToLaneRArcBody_slt w h32 h300
  have hA := restToLaneATLBody_slt w h32 h300
  dsimp only [hBuildRestToLaneParams, restToLaneInit, restPadInitA1, restToLaneInit1,
    restToLaneInit2a,
    restToLaneInit2b,
    restToLaneInit3a, restToLaneInit3b, restToLaneZeroCntBody, restToLaneCeBody, restToLaneA3Body,
    restToLaneEpilogue, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_slt
    | with_reducible exact hk1
    | with_reducible exact hk2
    | with_reducible exact hR
    | with_reducible exact hA
    | with_reducible exact rp_nop_slt
    | (with_reducible apply rp_assign_slt h32 h300) <;> decide
    | (with_reducible apply rp_store_slt h32 h300) <;> decide
    | (with_reducible apply rp_if_slt h32 h300); decide; decide
    | (with_reducible apply rp_for_slt h32 h300); decide; decide; decide; decide; decide; decide

private lemma restToLaneRArcBody_mc {Bnd : ℕ} (h64 : 64 < Bnd) :
    restToLaneRArcBody.maxConst < Bnd := by
  dsimp only [restToLaneRArcBody, restToLaneRArcDec, restToLaneRArcB1, restToLaneRArcB2,
    restToLaneRArcB3,
    restPadArcEnds, restToLaneEmitCnt, restToLaneWriteHalf, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_mc
    | (with_reducible apply rp_assign_mc h64); decide
    | (with_reducible apply rp_store_mc h64) <;> decide
    | (with_reducible apply rp_if_mc h64); decide

private lemma restToLaneATLBody_mc {Bnd : ℕ} (h64 : 64 < Bnd) :
    restToLaneATLBody.maxConst < Bnd := by
  dsimp only [restToLaneATLBody, restToLaneDecodeR, restToLaneDecSupA, restToLaneDecSupB,
    restToLaneLoadATL, restToLaneStoreATL, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_mc
    | (with_reducible apply rp_assign_mc h64); decide
    | (with_reducible apply rp_store_mc h64) <;> decide
    | (with_reducible apply rp_if_mc h64); decide

lemma hBuildRestToLaneParams_maxConst (EB : ExplicitLaneSymBlockParams) {Bnd : ℕ}
    (h64 : 64 < Bnd) (hkD : EB.kD < Bnd) :
    (hBuildRestToLaneParams EB).maxConst < Bnd := by
  have h0 : 0 < Bnd := by omega
  have h1 : 1 < Bnd := by omega
  have hk1 : (hAssign dvTmp1 (eC EB.kD)).maxConst < Bnd := by rw [hAssign_maxConst]; exact hkD
  have hk2 : (hAssign dvJBnd (eC EB.kD)).maxConst < Bnd := by rw [hAssign_maxConst]; exact hkD
  have hR := restToLaneRArcBody_mc h64
  have hA := restToLaneATLBody_mc h64
  dsimp only [hBuildRestToLaneParams, restToLaneInit, restPadInitA1, restToLaneInit1,
    restToLaneInit2a,
    restToLaneInit2b,
    restToLaneInit3a, restToLaneInit3b, restToLaneZeroCntBody, restToLaneCeBody, restToLaneA3Body,
    restToLaneEpilogue, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_mc
    | with_reducible exact hk1
    | with_reducible exact hk2
    | with_reducible exact hR
    | with_reducible exact hA
    | with_reducible exact rp_nop_mc h0
    | (with_reducible apply rp_assign_mc h64); decide
    | (with_reducible apply rp_store_mc h64) <;> decide
    | (with_reducible apply rp_if_mc h64); decide
    | (with_reducible apply rp_for_mc h1 h64); decide; decide

lemma hBuildRestToLaneParams_noStoreOut (EB : ExplicitLaneSymBlockParams) :
    (hBuildRestToLaneParams EB).NoStoreOut = true := by
  dsimp only [hBuildRestToLaneParams, restToLaneInit, restPadInitA1, restToLaneInit1,
    restToLaneInit2a,
    restToLaneInit2b,
    restToLaneInit3a, restToLaneInit3b, restToLaneEpilogue, mSeqList]
  repeat' first
    | with_reducible apply rp_seq_nso
    | with_reducible exact hAssign_noStoreOut _ _
    | with_reducible exact hForRange_noStoreOut _ _ _ _ restToLaneZeroCntBody_nso
    | with_reducible exact hForRange_noStoreOut _ _ _ _ restToLaneRArcBody_nso
    | with_reducible exact hForRange_noStoreOut _ _ _ _ restToLaneCeBody_nso
    | with_reducible exact hForRange_noStoreOut _ _ _ _ restToLaneA3Body_nso
    | with_reducible exact hForRange_noStoreOut _ _ _ _ (hStore_noStoreOut _ _)
    | with_reducible exact hForRange_noStoreOut _ _ _ _ restToLaneATLBody_nso

end MemStmtDiag

end Superlinear.CompressionBridge
