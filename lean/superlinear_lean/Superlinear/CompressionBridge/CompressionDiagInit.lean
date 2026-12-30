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

public import Superlinear.CompressionBridge.CompressionDiagTables

/-!
# Compression-to-Diag `hPushOp3`, Circuit Info, and Base-Arc Lists (`§4B.2c.3b`, Part 1)
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

section MemStmtDiag

/-! #### §4B.2c.3b: `hPushOp3` and `hBuildInit` -/

private lemma init_dv {B w s : ℕ} (h : B ≤ 2 ^ w) (h1 : 32 ≤ s := by decide)
    (h2 : s < B := by decide) : (eV s).VarsIn 32 (2 ^ w) :=
  ⟨h1, Nat.lt_of_lt_of_le h2 h⟩

private lemma init_dvNe {B s b : ℕ} (hb : B ≤ b) (hs : s < B := by decide) : s ≠ b := by
  omega

private lemma init_not_mem {B : ℕ} {xs : List ℕ} {x : ℕ}
    (hxs : ∀ y ∈ xs, y < B) (hx : B ≤ x) : x ∉ xs :=
  fun hm => by have := hxs x hm; omega

private lemma init_eV {w R A : ℕ} {Dc : ℕ → ℕ} {wm : ℕ → ℕ} {s v : ℕ} (h : wm s = v) :
    evalHExpr w R A Dc wm (eV s) = some v := by
  rw [evalHExpr, h]

private lemma init_eC {w R A : ℕ} {Dc : ℕ → ℕ} {wm : ℕ → ℕ} {c : ℕ} (hc : c < 2 ^ w) :
    evalHExpr w R A Dc wm (eC c) = some c :=
  evalHExpr_const hc

private def initVarsInB (lo hi : ℕ) : HExpr → Bool
  | .const _ => true
  | .var s => decide (lo ≤ s ∧ s < hi)
  | .bin _ e₁ e₂ => initVarsInB lo hi e₁ && initVarsInB lo hi e₂
  | .load e => initVarsInB lo hi e
  | .descr e => initVarsInB lo hi e

private lemma init_not_mem_sub {xs ys : List ℕ} {x : ℕ}
    (hx : x ∉ ys) (hsub : ∀ y ∈ xs, y ∈ ys := by decide) : x ∉ xs :=
  fun h => hx (hsub x h)

private lemma init_varsIn {B w : ℕ} (hB : B ≤ 2 ^ w) {e : HExpr}
    (h : initVarsInB 32 B e = true) : e.VarsIn 32 (2 ^ w) := by
  induction e with
  | const _ => exact trivial
  | var _ =>
    simp only [initVarsInB, decide_eq_true_eq] at h
    exact ⟨h.1, Nat.lt_of_lt_of_le h.2 hB⟩
  | bin _ _ _ ih1 ih2 =>
    simp only [initVarsInB, Bool.and_eq_true] at h
    exact ⟨ih1 h.1, ih2 h.2⟩
  | load _ ih => exact ih h
  | descr _ ih => exact ih h

private def initNoLoadB : HExpr → Bool
  | .const _ | .var _ => true
  | .bin _ e₁ e₂ => initNoLoadB e₁ && initNoLoadB e₂
  | .load _ => false
  | .descr e => initNoLoadB e

private lemma init_loadsGe {lo w R A : ℕ} {Dc wm : ℕ → ℕ} {e : HExpr}
    (h : initNoLoadB e = true) : e.LoadsGe lo w R A Dc wm := by
  induction e with
  | const _ => exact trivial
  | var _ => exact trivial
  | bin _ _ _ ih1 ih2 =>
    simp only [initNoLoadB, Bool.and_eq_true] at h
    exact ⟨ih1 h.1, ih2 h.2⟩
  | load _ _ => simp [initNoLoadB] at h
  | descr _ ih => exact ih h

private lemma init_assign_slots {B w dst : ℕ} {e : HExpr}
    (h32 : 32 ≤ 2 ^ w) (hB : B ≤ 2 ^ w)
    (hdst : dst < B := by decide) (hsp : e.depth ≤ 32 := by decide)
    (hv : initVarsInB 32 B e = true := by decide) :
    (hAssign dst e).AllSlotsLt (2 ^ w) :=
  hAssign_allSlotsLt w dst e (Nat.lt_of_lt_of_le hdst hB) h32 hsp (init_varsIn hB hv)

private lemma init_store_slots {B w : ℕ} {a v : HExpr}
    (h32 : 32 ≤ 2 ^ w) (hB : B ≤ 2 ^ w)
    (h1 : a.depth ≤ 32 := by decide) (h2 : 1 + v.depth ≤ 32 := by decide)
    (hv1 : initVarsInB 32 B a = true := by decide)
    (hv2 : initVarsInB 32 B v = true := by decide) :
    (hStore a v).AllSlotsLt (2 ^ w) :=
  hStore_allSlotsLt w a v h32 h1 h2 (init_varsIn hB hv1) (init_varsIn hB hv2)

private lemma init_ifZero_slots {B w : ℕ} {e : HExpr} {s1 s2 : MemStmt}
    (h32 : 32 ≤ 2 ^ w) (hB : B ≤ 2 ^ w)
    (ht : s1.AllSlotsLt (2 ^ w)) (he : s2.AllSlotsLt (2 ^ w))
    (hsp : e.depth ≤ 32 := by decide)
    (hv : initVarsInB 32 B e = true := by decide) :
    (hIfZero e s1 s2).AllSlotsLt (2 ^ w) :=
  hIfZero_allSlotsLt w e s1 s2 h32 hsp (init_varsIn hB hv) ht he

private lemma init_forRange_slots {B w idx bnd : ℕ} {lo hi : HExpr} {s : MemStmt}
    (h32 : 32 ≤ 2 ^ w) (hB : B ≤ 2 ^ w) (hs : s.AllSlotsLt (2 ^ w))
    (hi1 : 32 ≤ idx := by decide) (hi2 : idx < B := by decide)
    (hb : bnd < B := by decide) (hlo : lo.depth ≤ 32 := by decide)
    (hhi : hi.depth ≤ 32 := by decide)
    (hv1 : initVarsInB 32 B lo = true := by decide)
    (hv2 : initVarsInB 32 B hi = true := by decide) :
    (hForRange idx bnd lo hi s).AllSlotsLt (2 ^ w) :=
  hForRange_allSlotsLt w idx bnd lo hi s h32 ⟨hi1, Nat.lt_of_lt_of_le hi2 hB⟩
    (Nat.lt_of_lt_of_le hb hB) hlo hhi (init_varsIn hB hv1) (init_varsIn hB hv2) hs

private lemma init_assign {B w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w) (hB : B ≤ 2 ^ w)
    (dst : ℕ) {e : HExpr} {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hev : evalHExpr w R A Dc wm e = some val)
    (hrem : hExprCost w e + 24 ≤ rem)
    (hl : initNoLoadB e = true := by decide)
    (hsp : e.depth ≤ 32 := by decide)
    (hv : initVarsInB 32 B e = true := by decide) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst e) wm om rem = some (wm', om, rem') ∧
      rem ≤ rem' + (hExprCost w e + 24) ∧
      wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) := by
  obtain ⟨wm', rem', h1, h2, h3, h4⟩ :=
    evalMemStmt_hAssign hw hsp (init_varsIn hB hv) hwm (init_loadsGe hl) hev hrem
  exact ⟨wm', rem', h1, Nat.sub_le_iff_le_add.mp h2, h3, h4⟩

private lemma init_assign_load {B w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w) (hB : B ≤ 2 ^ w)
    (dst : ℕ) {addrE : HExpr} {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {addr val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (ha : evalHExpr w R A Dc wm addrE = some addr)
    (ha32 : 32 ≤ addr) (hval : wm addr = val)
    (hrem : hExprCost w (eLoad addrE) + 24 ≤ rem)
    (hl : initNoLoadB addrE = true := by decide)
    (hsp : (eLoad addrE).depth ≤ 32 := by decide)
    (hv : initVarsInB 32 B (eLoad addrE) = true := by decide) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eLoad addrE)) wm om rem = some (wm', om, rem') ∧
      rem ≤ rem' + (hExprCost w (eLoad addrE) + 24) ∧
      wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) := by
  obtain ⟨wm', rem', h1, h2, h3, h4⟩ :=
    evalMemStmt_hAssign hw hsp (init_varsIn hB hv) hwm ⟨init_loadsGe hl, addr, ha, ha32⟩
      (by rw [evalHExpr_load ha, hval]) hrem
  exact ⟨wm', rem', h1, Nat.sub_le_iff_le_add.mp h2, h3, h4⟩

private lemma init_store {B w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w) (hB : B ≤ 2 ^ w)
    {addrE valE : HExpr} {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {addr val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w)
    (he1 : evalHExpr w R A Dc wm addrE = some addr)
    (he2 : evalHExpr w R A Dc wm valE = some val)
    (hrem : hExprCost w addrE + hExprCost w valE + 30 ≤ rem)
    (hl1 : initNoLoadB addrE = true := by decide)
    (hl2 : initNoLoadB valE = true := by decide)
    (h1 : addrE.depth ≤ 32 := by decide) (h2 : 1 + valE.depth ≤ 32 := by decide)
    (hv1 : initVarsInB 32 B addrE = true := by decide)
    (hv2 : initVarsInB 32 B valE = true := by decide) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hStore addrE valE) wm om rem = some (wm', om, rem') ∧
      rem ≤ rem' + (hExprCost w addrE + hExprCost w valE + 30) ∧
      wm' addr = val ∧
      (∀ a, 32 ≤ a → a ≠ addr → wm' a = wm a) := by
  obtain ⟨wm', rem', e1, e2, e3, e4⟩ :=
    evalMemStmt_hStore hw h1 h2 (init_varsIn hB hv1) (init_varsIn hB hv2) hwm
      (init_loadsGe hl1) (init_loadsGe hl2) he1 he2 hrem
  exact ⟨wm', rem', e1, Nat.sub_le_iff_le_add.mp e2, e3, e4⟩

private lemma init_ifZero {B w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w) (hB : B ≤ 2 ^ w)
    {e : HExpr} (sThen sElse : MemStmt) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hev : evalHExpr w R A Dc wm e = some val)
    (hrem24 : hExprCost w e + 24 ≤ rem)
    (hl : initNoLoadB e = true := by decide)
    (hd : e.depth ≤ 32 := by decide)
    (hv : initVarsInB 32 B e = true := by decide) :
    ∃ wm1 rem1,
      evalMemStmt w R A u Dc (hIfZero e sThen sElse) wm om rem =
        evalMemStmt w R A u Dc (if val = 0 then sThen else sElse) wm1 om rem1 ∧
      rem ≤ rem1 + (hExprCost w e + 24) ∧
      (∀ a, wm1 a < 2 ^ w) ∧
      (∀ a, 32 ≤ a → wm1 a = wm a) := by
  obtain ⟨wm1, rem1, e1, e2, e3, e4⟩ :=
    hRun_hIfZero hw hd (init_varsIn hB hv) hwm (init_loadsGe hl) hev hrem24
  exact ⟨wm1, rem1, e1, Nat.sub_le_iff_le_add.mp e2, e3, e4⟩

private lemma init_idxOf_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (l : List α) (a : α) :
    (l.map f).idxOf (f a) = l.idxOf a := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons]
    by_cases hx : x = a
    · subst hx; simp
    · rw [List.idxOf_cons_ne _ (fun h => hx (hf h)), List.idxOf_cons_ne _ hx, ih]

/-- Emit one `3`-arg `.repeatBlock` op. -/
def hPushOp3 (cE tE off0E str0E off1E str1E off2E str2E : HExpr) : MemStmt :=
  mSeqList
    [ hPushOpHdr cE tE (eC 3),
      hStore (eV dvAcc2) off0E,
      hStore (eAdd (eV dvAcc2) (eC 1)) str0E,
      hStore (eAdd (eV dvAcc2) (eC 2)) off1E,
      hStore (eAdd (eV dvAcc2) (eC 3)) str1E,
      hStore (eAdd (eV dvAcc2) (eC 4)) off2E,
      hStore (eAdd (eV dvAcc2) (eC 5)) str2E ]

lemma hPushOp3_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h200 : 200 ≤ 2 ^ w)
    {cE tE o0 s0 o1 s1 o2 s2 : HExpr} (hcD : cE.depth ≤ 31) (htD : tE.depth ≤ 31)
    (ho0D : o0.depth ≤ 31) (hs0D : s0.depth ≤ 31)
    (ho1D : o1.depth ≤ 31) (hs1D : s1.depth ≤ 31)
    (ho2D : o2.depth ≤ 31) (hs2D : s2.depth ≤ 31)
    (hcV : cE.VarsIn 32 (2 ^ w)) (htV : tE.VarsIn 32 (2 ^ w))
    (ho0V : o0.VarsIn 32 (2 ^ w)) (hs0V : s0.VarsIn 32 (2 ^ w))
    (ho1V : o1.VarsIn 32 (2 ^ w)) (hs1V : s1.VarsIn 32 (2 ^ w))
    (ho2V : o2.VarsIn 32 (2 ^ w)) (hs2V : s2.VarsIn 32 (2 ^ w)) :
    (hPushOp3 cE tE o0 s0 o1 s1 o2 s2).AllSlotsLt (2 ^ w) := by
  dsimp only [hPushOp3]
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hPushOpHdr_allSlotsLt w h32 h200 hcD htD (by decide) hcV htV trivial
  · exact hStore_allSlotsLt w _ _ h32 (by decide) (by omega) (init_dv h200) ho0V
  · exact hStore_allSlotsLt w _ _ h32 (by decide) (by omega) ⟨init_dv h200, trivial⟩ hs0V
  · exact hStore_allSlotsLt w _ _ h32 (by decide) (by omega) ⟨init_dv h200, trivial⟩ ho1V
  · exact hStore_allSlotsLt w _ _ h32 (by decide) (by omega) ⟨init_dv h200, trivial⟩ hs1V
  · exact hStore_allSlotsLt w _ _ h32 (by decide) (by omega) ⟨init_dv h200, trivial⟩ ho2V
  · exact hStore_allSlotsLt w _ _ h32 (by decide) (by omega) ⟨init_dv h200, trivial⟩ hs2V

lemma hPushOp3_maxConst {Bnd : ℕ} (h7 : 7 < Bnd) {cE tE o0 s0 o1 s1 o2 s2 : HExpr}
    (hc : cE.maxConst < Bnd) (ht : tE.maxConst < Bnd)
    (ho0 : o0.maxConst < Bnd) (hs0 : s0.maxConst < Bnd)
    (ho1 : o1.maxConst < Bnd) (hs1 : s1.maxConst < Bnd)
    (ho2 : o2.maxConst < Bnd) (hs2 : s2.maxConst < Bnd) :
    (hPushOp3 cE tE o0 s0 o1 s1 o2 s2).maxConst < Bnd := by
  dsimp only [hPushOp3]
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hPushOpHdr_maxConst h7 hc ht (by simp [HExpr.maxConst]; omega)
  all_goals simp only [hStore_maxConst, HExpr.maxConst]; omega

lemma hPushOp3_noStoreOut (c t o0 s0 o1 s1 o2 s2 : HExpr) :
    (hPushOp3 c t o0 s0 o1 s1 o2 s2).NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hPushOpHdr_noStoreOut _ _ _
  all_goals exact hStore_noStoreOut _ _

private lemma hPushOp3_storeOff {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w)
    {hp0 k vVal : ℕ} {vE : HExpr} {wm om : ℕ → ℕ} {rem : ℕ}
    (hHp200 : 200 ≤ hp0) (hk : hp0 + k < 2 ^ w)
    (hwm : ∀ a, wm a < 2 ^ w) (ha2 : wm dvAcc2 = hp0)
    (hvD : vE.depth ≤ 31) (hvV : vE.VarsIn 32 (2 ^ w))
    (hvE : vE.LoadsGe 32 w R A Dc wm ∧ evalHExpr w R A Dc wm vE = some vVal)
    (hrem : 114 + hExprCost w vE ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hStore (eAdd (eV dvAcc2) (eC k)) vE) wm om rem =
        some (wm', om, rem') ∧
      rem - (114 + hExprCost w vE) ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      wm' (hp0 + k) = vVal ∧
      (∀ a, 32 ≤ a → a ≠ hp0 + k → wm' a = wm a) := by
  have h200 : 200 ≤ 2 ^ w := by omega
  have hea : evalHExpr w R A Dc wm (eAdd (eV dvAcc2) (eC k)) = some (hp0 + k) :=
    evalHExpr_add (init_eV ha2) (init_eC (by omega)) hk
  obtain ⟨wm', rem', hev, hrem', hv, hfr⟩ :=
    evalMemStmt_hStore (addrE := eAdd (eV dvAcc2) (eC k)) (valE := vE) (om := om) (rem := rem)
      hw (by simp [HExpr.depth]) (by omega) ⟨init_dv h200, trivial⟩ hvV hwm
      ⟨trivial, trivial⟩ hvE.1 hea hvE.2
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem'
  exact ⟨wm', rem', hev, by omega,
    (evalMemStmt_props w R A u Dc hw rem _ wm om wm' om rem' hev hwm).2, hv, hfr⟩

private lemma hPushOp3_tail {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w)
    {hp0 o0Val s0Val o1Val s1Val o2Val s2Val : ℕ}
    {o0E s0E o1E s1E o2E s2E : HExpr} {wm1 om : ℕ → ℕ} {rem1 : ℕ}
    (hHp200 : 200 ≤ hp0) (hHpW : hp0 + 6 < 2 ^ w)
    (hwm1 : ∀ a, wm1 a < 2 ^ w) (ha2 : wm1 dvAcc2 = hp0)
    (ho0D : o0E.depth ≤ 31) (hs0D : s0E.depth ≤ 31)
    (ho1D : o1E.depth ≤ 31) (hs1D : s1E.depth ≤ 31)
    (ho2D : o2E.depth ≤ 31) (hs2D : s2E.depth ≤ 31)
    (ho0V : o0E.VarsIn 32 (2 ^ w)) (hs0V : s0E.VarsIn 32 (2 ^ w))
    (ho1V : o1E.VarsIn 32 (2 ^ w)) (hs1V : s1E.VarsIn 32 (2 ^ w))
    (ho2V : o2E.VarsIn 32 (2 ^ w)) (hs2V : s2E.VarsIn 32 (2 ^ w))
    (ho0E : ∀ wm', (∀ x, 32 ≤ x → (x < hp0 ∨ hp0 + 6 ≤ x) → wm' x = wm1 x) →
      o0E.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' o0E = some o0Val)
    (hs0E : ∀ wm', (∀ x, 32 ≤ x → (x < hp0 ∨ hp0 + 6 ≤ x) → wm' x = wm1 x) →
      s0E.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' s0E = some s0Val)
    (ho1E : ∀ wm', (∀ x, 32 ≤ x → (x < hp0 ∨ hp0 + 6 ≤ x) → wm' x = wm1 x) →
      o1E.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' o1E = some o1Val)
    (hs1E : ∀ wm', (∀ x, 32 ≤ x → (x < hp0 ∨ hp0 + 6 ≤ x) → wm' x = wm1 x) →
      s1E.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' s1E = some s1Val)
    (ho2E : ∀ wm', (∀ x, 32 ≤ x → (x < hp0 ∨ hp0 + 6 ≤ x) → wm' x = wm1 x) →
      o2E.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' o2E = some o2Val)
    (hs2E : ∀ wm', (∀ x, 32 ≤ x → (x < hp0 ∨ hp0 + 6 ≤ x) → wm' x = wm1 x) →
      s2E.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' s2E = some s2Val)
    (hrem1 : 624 + hExprCost w o0E + hExprCost w s0E + hExprCost w o1E +
      hExprCost w s1E + hExprCost w o2E + hExprCost w s2E ≤ rem1) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mSeqList
        [ hStore (eV dvAcc2) o0E,
          hStore (eAdd (eV dvAcc2) (eC 1)) s0E,
          hStore (eAdd (eV dvAcc2) (eC 2)) o1E,
          hStore (eAdd (eV dvAcc2) (eC 3)) s1E,
          hStore (eAdd (eV dvAcc2) (eC 4)) o2E,
          hStore (eAdd (eV dvAcc2) (eC 5)) s2E ]) wm1 om rem1 = some (wm', om, rem') ∧
      rem1 - (624 + hExprCost w o0E + hExprCost w s0E + hExprCost w o1E +
        hExprCost w s1E + hExprCost w o2E + hExprCost w s2E) ≤ rem' ∧
      wm' hp0 = o0Val ∧ wm' (hp0 + 1) = s0Val ∧
      wm' (hp0 + 2) = o1Val ∧ wm' (hp0 + 3) = s1Val ∧
      wm' (hp0 + 4) = o2Val ∧ wm' (hp0 + 5) = s2Val ∧
      (∀ x, 32 ≤ x → (x < hp0 ∨ hp0 + 6 ≤ x) → wm' x = wm1 x) := by
  have h200 : 200 ≤ 2 ^ w := by omega
  have ha2_lt : dvAcc2 < hp0 ∨ hp0 + 6 ≤ dvAcc2 := Or.inl (by dsimp only [dvAcc2]; omega)
  have ho0 := ho0E wm1 fun _ _ _ => rfl
  obtain ⟨wm2, rem2, hev2, hr2, hv2, fr2⟩ :=
    evalMemStmt_hStore (addrE := eV dvAcc2) (valE := o0E) (om := om) (rem := rem1)
      hw (by decide) (by omega) (init_dv h200) ho0V hwm1 trivial ho0.1 (init_eV ha2) ho0.2
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr2
  have hw2 := (evalMemStmt_props w R A u Dc hw rem1 _ wm1 om wm2 om rem2 hev2 hwm1).2
  have hk2 : ∀ x, 32 ≤ x → (x < hp0 ∨ hp0 + 6 ≤ x) → wm2 x = wm1 x := fun x hx h =>
    fr2 x hx (by omega)
  obtain ⟨wm3, rem3, hev3, hr3, hw3, hv3, fr3⟩ :=
    hPushOp3_storeOff (k := 1) (om := om) (rem := rem2) hw hHp200 (by omega) hw2
      ((hk2 dvAcc2 (by decide) ha2_lt).trans ha2) hs0D hs0V (hs0E wm2 hk2) (by omega)
  have hk3 : ∀ x, 32 ≤ x → (x < hp0 ∨ hp0 + 6 ≤ x) → wm3 x = wm1 x := fun x hx h =>
    (fr3 x hx (by omega)).trans (hk2 x hx h)
  obtain ⟨wm4, rem4, hev4, hr4, hw4, hv4, fr4⟩ :=
    hPushOp3_storeOff (k := 2) (om := om) (rem := rem3) hw hHp200 (by omega) hw3
      ((hk3 dvAcc2 (by decide) ha2_lt).trans ha2) ho1D ho1V (ho1E wm3 hk3) (by omega)
  have hk4 : ∀ x, 32 ≤ x → (x < hp0 ∨ hp0 + 6 ≤ x) → wm4 x = wm1 x := fun x hx h =>
    (fr4 x hx (by omega)).trans (hk3 x hx h)
  obtain ⟨wm5, rem5, hev5, hr5, hw5, hv5, fr5⟩ :=
    hPushOp3_storeOff (k := 3) (om := om) (rem := rem4) hw hHp200 (by omega) hw4
      ((hk4 dvAcc2 (by decide) ha2_lt).trans ha2) hs1D hs1V (hs1E wm4 hk4) (by omega)
  have hk5 : ∀ x, 32 ≤ x → (x < hp0 ∨ hp0 + 6 ≤ x) → wm5 x = wm1 x := fun x hx h =>
    (fr5 x hx (by omega)).trans (hk4 x hx h)
  obtain ⟨wm6, rem6, hev6, hr6, hw6, hv6, fr6⟩ :=
    hPushOp3_storeOff (k := 4) (om := om) (rem := rem5) hw hHp200 (by omega) hw5
      ((hk5 dvAcc2 (by decide) ha2_lt).trans ha2) ho2D ho2V (ho2E wm5 hk5) (by omega)
  have hk6 : ∀ x, 32 ≤ x → (x < hp0 ∨ hp0 + 6 ≤ x) → wm6 x = wm1 x := fun x hx h =>
    (fr6 x hx (by omega)).trans (hk5 x hx h)
  obtain ⟨wm7, rem7, hev7, hr7, _, hv7, fr7⟩ :=
    hPushOp3_storeOff (k := 5) (om := om) (rem := rem6) hw hHp200 (by omega) hw6
      ((hk6 dvAcc2 (by decide) ha2_lt).trans ha2) hs2D hs2V (hs2E wm6 hk6) (by omega)
  have hev := hMemStmt_seq_eq hw hwm1 hev2 (hMemStmt_seq_eq hw hw2 hev3
    (hMemStmt_seq_eq hw hw3 hev4 (hMemStmt_seq_eq hw hw4 hev5
      (hMemStmt_seq_eq hw hw5 hev6 hev7))))
  refine ⟨wm7, rem7, hev, by omega,
    (fr7 _ (by omega) (by omega)).trans ((fr6 _ (by omega) (by omega)).trans
      ((fr5 _ (by omega) (by omega)).trans ((fr4 _ (by omega) (by omega)).trans
        ((fr3 _ (by omega) (by omega)).trans hv2)))),
    (fr7 _ (by omega) (by omega)).trans ((fr6 _ (by omega) (by omega)).trans
      ((fr5 _ (by omega) (by omega)).trans ((fr4 _ (by omega) (by omega)).trans hv3))),
    (fr7 _ (by omega) (by omega)).trans ((fr6 _ (by omega) (by omega)).trans
      ((fr5 _ (by omega) (by omega)).trans hv4)),
    (fr7 _ (by omega) (by omega)).trans ((fr6 _ (by omega) (by omega)).trans hv5),
    (fr7 _ (by omega) (by omega)).trans hv6, hv7,
    fun x hx h => (fr7 x hx (by omega)).trans (hk6 x hx h)⟩

lemma evalMemStmt_hPushOp3 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {opsPtr opsLen hp0 cVal tVal o0Val s0Val o1Val s1Val o2Val s2Val : ℕ}
    {cE tE o0E s0E o1E s1E o2E s2E : HExpr} {wm om : ℕ → ℕ} {rem : ℕ}
    (hOps200 : 200 ≤ opsPtr) (hDisj : opsPtr + 7 * (opsLen + 1) ≤ hp0)
    (hHpW : hp0 + 6 < 2 ^ w) (hOpsHalf : opsLen < 2 ^ (w - 1))
    (hwm : ∀ a, wm a < 2 ^ w) (hOP : wm dvS1OpsPtr = opsPtr)
    (hOL : wm dvS1OpsLen = opsLen) (hHp : wm dvHeap = hp0)
    (hcD : cE.depth ≤ 31) (htD : tE.depth ≤ 31)
    (ho0D : o0E.depth ≤ 31) (hs0D : s0E.depth ≤ 31)
    (ho1D : o1E.depth ≤ 31) (hs1D : s1E.depth ≤ 31)
    (ho2D : o2E.depth ≤ 31) (hs2D : s2E.depth ≤ 31)
    (hcV : cE.VarsIn 32 (2 ^ w)) (htV : tE.VarsIn 32 (2 ^ w))
    (ho0V : o0E.VarsIn 32 (2 ^ w)) (hs0V : s0E.VarsIn 32 (2 ^ w))
    (ho1V : o1E.VarsIn 32 (2 ^ w)) (hs1V : s1E.VarsIn 32 (2 ^ w))
    (ho2V : o2E.VarsIn 32 (2 ^ w)) (hs2V : s2E.VarsIn 32 (2 ^ w))
    (hcE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) →
      (x < hp0 ∨ hp0 + 6 ≤ x) → wm' x = wm x) →
      cE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' cE = some cVal)
    (htE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) →
      (x < hp0 ∨ hp0 + 6 ≤ x) → wm' x = wm x) →
      tE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' tE = some tVal)
    (ho0E : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) →
      (x < hp0 ∨ hp0 + 6 ≤ x) → wm' x = wm x) →
      o0E.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' o0E = some o0Val)
    (hs0E : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) →
      (x < hp0 ∨ hp0 + 6 ≤ x) → wm' x = wm x) →
      s0E.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' s0E = some s0Val)
    (ho1E : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) →
      (x < hp0 ∨ hp0 + 6 ≤ x) → wm' x = wm x) →
      o1E.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' o1E = some o1Val)
    (hs1E : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) →
      (x < hp0 ∨ hp0 + 6 ≤ x) → wm' x = wm x) →
      s1E.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' s1E = some s1Val)
    (ho2E : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) →
      (x < hp0 ∨ hp0 + 6 ≤ x) → wm' x = wm x) →
      o2E.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' o2E = some o2Val)
    (hs2E : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) →
      (x < hp0 ∨ hp0 + 6 ≤ x) → wm' x = wm x) →
      s2E.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' s2E = some s2Val)
    (hcVal : cVal < 2 ^ w) (htVal : tVal < 2 ^ w)
    (hrem : pushOpHdrCost w + 900 + hExprCost w cE + hExprCost w tE + hExprCost w o0E +
      hExprCost w s0E + hExprCost w o1E + hExprCost w s1E + hExprCost w o2E +
      hExprCost w s2E ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hPushOp3 cE tE o0E s0E o1E s1E o2E s2E) wm om rem =
        some (wm', om, rem') ∧
      rem - (pushOpHdrCost w + 900 + hExprCost w cE + hExprCost w tE + hExprCost w o0E +
        hExprCost w s0E + hExprCost w o1E + hExprCost w s1E + hExprCost w o2E +
        hExprCost w s2E) ≤ rem' ∧
      wm' dvS1OpsLen = opsLen + 1 ∧
      wm' dvHeap = hp0 + 6 ∧
      wm' (opsPtr + 7 * opsLen) = 0 ∧
      wm' (opsPtr + 7 * opsLen + 1) = cVal ∧
      wm' (opsPtr + 7 * opsLen + 2) = 0 ∧
      wm' (opsPtr + 7 * opsLen + 3) = tVal ∧
      wm' (opsPtr + 7 * opsLen + 4) = 0 ∧
      wm' (opsPtr + 7 * opsLen + 5) = 3 ∧
      wm' (opsPtr + 7 * opsLen + 6) = hp0 ∧
      wm' hp0 = o0Val ∧ wm' (hp0 + 1) = s0Val ∧
      wm' (hp0 + 2) = o1Val ∧ wm' (hp0 + 3) = s1Val ∧
      wm' (hp0 + 4) = o2Val ∧ wm' (hp0 + 5) = s2Val ∧
      (∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) →
        (x < hp0 ∨ hp0 + 6 ≤ x) → wm' x = wm x) := by
  have h200 : 200 ≤ 2 ^ w := by omega
  have h3_w : 3 < 2 ^ (w - 1) := by
    have : 2 ^ 3 ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hce : ∀ wm', (∀ x, 32 ≤ x → x ≠ dvTmp7 → wm' x = wm x) →
      cE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' cE = some cVal :=
    fun wm' h => hcE wm' fun x hx hn _ _ => h x hx (fun he => hn (by simp [he]))
  have hte : ∀ wm', (∀ x, 32 ≤ x → x ≠ dvTmp7 →
      (x < opsPtr + 7 * opsLen ∨ opsPtr + 7 * opsLen + 7 ≤ x) → wm' x = wm x) →
      tE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' tE = some tVal :=
    fun wm' h => htE wm' fun x hx hn hd _ => h x hx (fun he => hn (by simp [he])) hd
  obtain ⟨wm1, rem1, hev1, hrem1, hv1_ol, hv1_hp, hv1_a2, hv1_0, hv1_1, hv1_2, hv1_3, hv1_4,
      hv1_5, hv1_6, hfr1⟩ :=
    evalMemStmt_hPushOpHdr hw hOps200 hDisj hHpW hOpsHalf h3_w hwm hOP hOL hHp
      (nE := eC 3) (nArgsVal := 3) (om := om) (rem := rem)
      hcD htD (by decide) hcV htV trivial hce hte
      (fun _ _ => ⟨trivial, init_eC (by omega)⟩)
      hcVal htVal (by omega) (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem1
  have hwm1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm1 om rem1 hev1 hwm).2
  obtain ⟨wm7, rem7, hev27, hrem7, ha0, ha1, ha2, ha3, ha4, ha5, hkeep⟩ :=
    hPushOp3_tail (om := om) (rem1 := rem1) (by omega) (by omega) hHpW hwm1_lt hv1_a2
      ho0D hs0D ho1D hs1D ho2D hs2D ho0V hs0V ho1V hs1V ho2V hs2V
      (fun m hm => ho0E m fun x hx hn hd hh => (hm x hx hh).trans (hfr1 x hx hn hd))
      (fun m hm => hs0E m fun x hx hn hd hh => (hm x hx hh).trans (hfr1 x hx hn hd))
      (fun m hm => ho1E m fun x hx hn hd hh => (hm x hx hh).trans (hfr1 x hx hn hd))
      (fun m hm => hs1E m fun x hx hn hd hh => (hm x hx hh).trans (hfr1 x hx hn hd))
      (fun m hm => ho2E m fun x hx hn hd hh => (hm x hx hh).trans (hfr1 x hx hn hd))
      (fun m hm => hs2E m fun x hx hn hd hh => (hm x hx hh).trans (hfr1 x hx hn hd))
      (by omega)
  have hevAll := hMemStmt_seq_eq (by omega) hwm hev1 hev27
  refine ⟨wm7, rem7, hevAll, by omega,
    (hkeep dvS1OpsLen (by decide) (by dsimp only [dvS1OpsLen]; omega)).trans hv1_ol,
    (hkeep dvHeap (by decide) (by dsimp only [dvHeap]; omega)).trans hv1_hp,
    (hkeep _ (by omega) (by omega)).trans hv1_0, (hkeep _ (by omega) (by omega)).trans hv1_1,
    (hkeep _ (by omega) (by omega)).trans hv1_2, (hkeep _ (by omega) (by omega)).trans hv1_3,
    (hkeep _ (by omega) (by omega)).trans hv1_4, (hkeep _ (by omega) (by omega)).trans hv1_5,
    (hkeep _ (by omega) (by omega)).trans hv1_6,
    ha0, ha1, ha2, ha3, ha4, ha5,
    fun x hx hnot hdis hdh => (hkeep x hx hdh).trans (hfr1 x hx hnot hdis)⟩

lemma symOpMem_push1_build (wm : ℕ → ℕ) {base hp0 cVal tVal o0Val s0Val : ℕ}
    (h0 : wm base = 0) (h1 : wm (base + 1) = cVal) (h2 : wm (base + 2) = 0)
    (h3 : wm (base + 3) = tVal) (h4 : wm (base + 4) = 0) (h5 : wm (base + 5) = 1)
    (h6 : wm (base + 6) = hp0) (ha0 : wm hp0 = o0Val) (ha1 : wm (hp0 + 1) = s0Val) :
    SymOpMem wm base (.repeatBlock cVal false tVal [(o0Val, s0Val)]) hp0 (hp0 + 2) := by
  dsimp only [SymOpMem]
  refine ⟨rfl, h0, h1, h2, h3, h4, h5, by rw [h6], by simp [h6], fun j => ?_⟩
  fin_cases j
  exact ⟨by rw [h6]; exact ha0, by rw [h6]; exact ha1⟩

lemma symOpMem_push2_build (wm : ℕ → ℕ)
    {base hp0 cVal tVal o0Val s0Val o1Val s1Val : ℕ}
    (h0 : wm base = 0) (h1 : wm (base + 1) = cVal) (h2 : wm (base + 2) = 0)
    (h3 : wm (base + 3) = tVal) (h4 : wm (base + 4) = 0) (h5 : wm (base + 5) = 2)
    (h6 : wm (base + 6) = hp0)
    (ha0 : wm hp0 = o0Val) (ha1 : wm (hp0 + 1) = s0Val)
    (ha2 : wm (hp0 + 2) = o1Val) (ha3 : wm (hp0 + 3) = s1Val) :
    SymOpMem wm base (.repeatBlock cVal false tVal [(o0Val, s0Val), (o1Val, s1Val)])
      hp0 (hp0 + 4) := by
  dsimp only [SymOpMem]
  refine ⟨rfl, h0, h1, h2, h3, h4, h5, by rw [h6], by simp [h6], fun j => ?_⟩
  fin_cases j
  · exact ⟨by rw [h6]; exact ha0, by rw [h6]; exact ha1⟩
  · exact ⟨by rw [h6]; exact ha2, by rw [h6]; exact ha3⟩

lemma symOpMem_push3_build (wm : ℕ → ℕ)
    {base hp0 cVal tVal o0Val s0Val o1Val s1Val o2Val s2Val : ℕ}
    (h0 : wm base = 0) (h1 : wm (base + 1) = cVal) (h2 : wm (base + 2) = 0)
    (h3 : wm (base + 3) = tVal) (h4 : wm (base + 4) = 0) (h5 : wm (base + 5) = 3)
    (h6 : wm (base + 6) = hp0)
    (ha0 : wm hp0 = o0Val) (ha1 : wm (hp0 + 1) = s0Val)
    (ha2 : wm (hp0 + 2) = o1Val) (ha3 : wm (hp0 + 3) = s1Val)
    (ha4 : wm (hp0 + 4) = o2Val) (ha5 : wm (hp0 + 5) = s2Val) :
    SymOpMem wm base (.repeatBlock cVal false tVal
      [(o0Val, s0Val), (o1Val, s1Val), (o2Val, s2Val)]) hp0 (hp0 + 6) := by
  dsimp only [SymOpMem]
  refine ⟨rfl, h0, h1, h2, h3, h4, h5, by rw [h6], by simp [h6], fun j => ?_⟩
  fin_cases j
  · exact ⟨by rw [h6]; exact ha0, by rw [h6]; exact ha1⟩
  · exact ⟨by rw [h6]; exact ha2, by rw [h6]; exact ha3⟩
  · exact ⟨by rw [h6]; exact ha4, by rw [h6]; exact ha5⟩

lemma evalMemStmt_hPushOp1_symOp {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {opsPtr hpLo hp0 cVal tVal o0Val s0Val : ℕ} {preOps : List SymOp}
    {cE tE o0E s0E : HExpr} {wm om : ℕ → ℕ} {rem : ℕ}
    (hOps200 : 200 ≤ opsPtr) (hDisj : opsPtr + 7 * (preOps.length + 1) ≤ hpLo)
    (hHpLo : hpLo ≤ hp0) (hHpW : hp0 + 2 < 2 ^ w) (hOpsHalf : preOps.length < 2 ^ (w - 1))
    (hwm : ∀ a, wm a < 2 ^ w) (hOP : wm dvS1OpsPtr = opsPtr)
    (hOL : wm dvS1OpsLen = preOps.length) (hHp : wm dvHeap = hp0)
    (hPre : SymOpsMem wm opsPtr hpLo hp0 preOps)
    (hcD : cE.depth ≤ 31) (htD : tE.depth ≤ 31)
    (ho0D : o0E.depth ≤ 31) (hs0D : s0E.depth ≤ 31)
    (hcV : cE.VarsIn 32 (2 ^ w)) (htV : tE.VarsIn 32 (2 ^ w))
    (ho0V : o0E.VarsIn 32 (2 ^ w)) (hs0V : s0E.VarsIn 32 (2 ^ w))
    (hcE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * preOps.length ∨ opsPtr + 7 * preOps.length + 7 ≤ x) →
      (x < hp0 ∨ hp0 + 2 ≤ x) → wm' x = wm x) →
      cE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' cE = some cVal)
    (htE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * preOps.length ∨ opsPtr + 7 * preOps.length + 7 ≤ x) →
      (x < hp0 ∨ hp0 + 2 ≤ x) → wm' x = wm x) →
      tE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' tE = some tVal)
    (ho0E : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * preOps.length ∨ opsPtr + 7 * preOps.length + 7 ≤ x) →
      (x < hp0 ∨ hp0 + 2 ≤ x) → wm' x = wm x) →
      o0E.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' o0E = some o0Val)
    (hs0E : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * preOps.length ∨ opsPtr + 7 * preOps.length + 7 ≤ x) →
      (x < hp0 ∨ hp0 + 2 ≤ x) → wm' x = wm x) →
      s0E.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' s0E = some s0Val)
    (hcVal : cVal < 2 ^ w) (htVal : tVal < 2 ^ w)
    (hrem : pushOpHdrCost w + 250 + hExprCost w cE + hExprCost w tE +
      hExprCost w o0E + hExprCost w s0E ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hPushOp1 cE tE o0E s0E) wm om rem = some (wm', om, rem') ∧
      rem - (pushOpHdrCost w + 250 + hExprCost w cE + hExprCost w tE +
        hExprCost w o0E + hExprCost w s0E) ≤ rem' ∧
      wm' dvS1OpsLen = preOps.length + 1 ∧
      wm' dvHeap = hp0 + 2 ∧
      SymOpsMem wm' opsPtr hpLo (hp0 + 2)
        (preOps ++ [.repeatBlock cVal false tVal [(o0Val, s0Val)]]) ∧
      (∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * preOps.length ∨ opsPtr + 7 * preOps.length + 7 ≤ x) →
        (x < hp0 ∨ hp0 + 2 ≤ x) → wm' x = wm x) := by
  obtain ⟨wm', rem', hev, hrem', hol, hhp, h0, h1, h2, h3, h4, h5, h6, ha0, ha1, hfr⟩ :=
    evalMemStmt_hPushOp1 (om := om) hw hOps200 (le_trans hDisj hHpLo) hHpW hOpsHalf hwm hOP hOL hHp
      hcD htD ho0D hs0D hcV htV ho0V hs0V
      (fun wm' h => hcE wm' fun x hx hn _ _ => h x hx (fun he => hn (by simp [he])))
      (fun wm' h => htE wm' fun x hx hn hd _ => h x hx (fun he => hn (by simp [he])) hd)
      (fun wm' h => ho0E wm' fun x hx hn hd hh => h x hx hn hd (by omega))
      (fun wm' h => hs0E wm' fun x hx hn hd hh => h x hx hn hd (by omega))
      hcVal htVal hrem
  have hPre' : SymOpsMem wm' opsPtr hpLo hp0 preOps :=
    symOpsMem_frame hPre
      (fun x hx1 hx2 => hfr x (by omega)
        (not_mem_of_200 (by decide) (by omega)) (Or.inl hx2) (Or.inl (by omega)))
      (fun x hx1 hx2 => hfr x (by omega)
        (not_mem_of_200 (by decide) (by omega)) (Or.inr (by omega)) (Or.inl hx2))
  have hNew := symOpMem_push1_build wm' h0 h1 h2 h3 h4 h5 h6 ha0 ha1
  exact ⟨wm', rem', hev, hrem', hol, hhp,
    symOpsMem_snoc hPre' hNew hHpLo (by omega), hfr⟩

lemma evalMemStmt_hPushOp2_symOp {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {opsPtr hpLo hp0 cVal tVal o0Val s0Val o1Val s1Val : ℕ} {preOps : List SymOp}
    {cE tE o0E s0E o1E s1E : HExpr} {wm om : ℕ → ℕ} {rem : ℕ}
    (hOps200 : 200 ≤ opsPtr) (hDisj : opsPtr + 7 * (preOps.length + 1) ≤ hpLo)
    (hHpLo : hpLo ≤ hp0) (hHpW : hp0 + 4 < 2 ^ w) (hOpsHalf : preOps.length < 2 ^ (w - 1))
    (hwm : ∀ a, wm a < 2 ^ w) (hOP : wm dvS1OpsPtr = opsPtr)
    (hOL : wm dvS1OpsLen = preOps.length) (hHp : wm dvHeap = hp0)
    (hPre : SymOpsMem wm opsPtr hpLo hp0 preOps)
    (hcD : cE.depth ≤ 31) (htD : tE.depth ≤ 31)
    (ho0D : o0E.depth ≤ 31) (hs0D : s0E.depth ≤ 31)
    (ho1D : o1E.depth ≤ 31) (hs1D : s1E.depth ≤ 31)
    (hcV : cE.VarsIn 32 (2 ^ w)) (htV : tE.VarsIn 32 (2 ^ w))
    (ho0V : o0E.VarsIn 32 (2 ^ w)) (hs0V : s0E.VarsIn 32 (2 ^ w))
    (ho1V : o1E.VarsIn 32 (2 ^ w)) (hs1V : s1E.VarsIn 32 (2 ^ w))
    (hcE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * preOps.length ∨ opsPtr + 7 * preOps.length + 7 ≤ x) →
      (x < hp0 ∨ hp0 + 4 ≤ x) → wm' x = wm x) →
      cE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' cE = some cVal)
    (htE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * preOps.length ∨ opsPtr + 7 * preOps.length + 7 ≤ x) →
      (x < hp0 ∨ hp0 + 4 ≤ x) → wm' x = wm x) →
      tE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' tE = some tVal)
    (ho0E : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * preOps.length ∨ opsPtr + 7 * preOps.length + 7 ≤ x) →
      (x < hp0 ∨ hp0 + 4 ≤ x) → wm' x = wm x) →
      o0E.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' o0E = some o0Val)
    (hs0E : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * preOps.length ∨ opsPtr + 7 * preOps.length + 7 ≤ x) →
      (x < hp0 ∨ hp0 + 4 ≤ x) → wm' x = wm x) →
      s0E.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' s0E = some s0Val)
    (ho1E : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * preOps.length ∨ opsPtr + 7 * preOps.length + 7 ≤ x) →
      (x < hp0 ∨ hp0 + 4 ≤ x) → wm' x = wm x) →
      o1E.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' o1E = some o1Val)
    (hs1E : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * preOps.length ∨ opsPtr + 7 * preOps.length + 7 ≤ x) →
      (x < hp0 ∨ hp0 + 4 ≤ x) → wm' x = wm x) →
      s1E.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' s1E = some s1Val)
    (hcVal : cVal < 2 ^ w) (htVal : tVal < 2 ^ w)
    (hrem : pushOpHdrCost w + 550 + hExprCost w cE + hExprCost w tE +
      hExprCost w o0E + hExprCost w s0E + hExprCost w o1E + hExprCost w s1E ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hPushOp2 cE tE o0E s0E o1E s1E) wm om rem =
        some (wm', om, rem') ∧
      rem - (pushOpHdrCost w + 550 + hExprCost w cE + hExprCost w tE +
        hExprCost w o0E + hExprCost w s0E + hExprCost w o1E + hExprCost w s1E) ≤ rem' ∧
      wm' dvS1OpsLen = preOps.length + 1 ∧
      wm' dvHeap = hp0 + 4 ∧
      SymOpsMem wm' opsPtr hpLo (hp0 + 4)
        (preOps ++ [.repeatBlock cVal false tVal [(o0Val, s0Val), (o1Val, s1Val)]]) ∧
      (∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * preOps.length ∨ opsPtr + 7 * preOps.length + 7 ≤ x) →
        (x < hp0 ∨ hp0 + 4 ≤ x) → wm' x = wm x) := by
  obtain ⟨wm', rem', hev, hrem', hol, hhp, h0, h1, h2, h3, h4, h5, h6,
      ha0, ha1, ha2, ha3, hfr⟩ :=
    evalMemStmt_hPushOp2 (om := om) hw hOps200 (le_trans hDisj hHpLo) hHpW hOpsHalf hwm hOP hOL hHp
      hcD htD ho0D hs0D ho1D hs1D hcV htV ho0V hs0V ho1V hs1V
      (fun wm' h => hcE wm' fun x hx hn _ _ => h x hx (fun he => hn (by simp [he])))
      (fun wm' h => htE wm' fun x hx hn hd _ => h x hx (fun he => hn (by simp [he])) hd)
      ho0E hs0E ho1E hs1E hcVal htVal hrem
  have hPre' : SymOpsMem wm' opsPtr hpLo hp0 preOps :=
    symOpsMem_frame hPre
      (fun x hx1 hx2 => hfr x (by omega)
        (not_mem_of_200 (by decide) (by omega)) (Or.inl hx2) (Or.inl (by omega)))
      (fun x hx1 hx2 => hfr x (by omega)
        (not_mem_of_200 (by decide) (by omega)) (Or.inr (by omega)) (Or.inl hx2))
  have hNew := symOpMem_push2_build wm' h0 h1 h2 h3 h4 h5 h6 ha0 ha1 ha2 ha3
  exact ⟨wm', rem', hev, hrem', hol, hhp,
    symOpsMem_snoc hPre' hNew hHpLo (by omega), hfr⟩

lemma evalMemStmt_hPushOp3_symOp {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    {opsPtr hpLo hp0 cVal tVal o0Val s0Val o1Val s1Val o2Val s2Val : ℕ} {preOps : List SymOp}
    {cE tE o0E s0E o1E s1E o2E s2E : HExpr} {wm om : ℕ → ℕ} {rem : ℕ}
    (hOps200 : 200 ≤ opsPtr) (hDisj : opsPtr + 7 * (preOps.length + 1) ≤ hpLo)
    (hHpLo : hpLo ≤ hp0) (hHpW : hp0 + 6 < 2 ^ w) (hOpsHalf : preOps.length < 2 ^ (w - 1))
    (hwm : ∀ a, wm a < 2 ^ w) (hOP : wm dvS1OpsPtr = opsPtr)
    (hOL : wm dvS1OpsLen = preOps.length) (hHp : wm dvHeap = hp0)
    (hPre : SymOpsMem wm opsPtr hpLo hp0 preOps)
    (hcD : cE.depth ≤ 31) (htD : tE.depth ≤ 31)
    (ho0D : o0E.depth ≤ 31) (hs0D : s0E.depth ≤ 31)
    (ho1D : o1E.depth ≤ 31) (hs1D : s1E.depth ≤ 31)
    (ho2D : o2E.depth ≤ 31) (hs2D : s2E.depth ≤ 31)
    (hcV : cE.VarsIn 32 (2 ^ w)) (htV : tE.VarsIn 32 (2 ^ w))
    (ho0V : o0E.VarsIn 32 (2 ^ w)) (hs0V : s0E.VarsIn 32 (2 ^ w))
    (ho1V : o1E.VarsIn 32 (2 ^ w)) (hs1V : s1E.VarsIn 32 (2 ^ w))
    (ho2V : o2E.VarsIn 32 (2 ^ w)) (hs2V : s2E.VarsIn 32 (2 ^ w))
    (hcE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * preOps.length ∨ opsPtr + 7 * preOps.length + 7 ≤ x) →
      (x < hp0 ∨ hp0 + 6 ≤ x) → wm' x = wm x) →
      cE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' cE = some cVal)
    (htE : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * preOps.length ∨ opsPtr + 7 * preOps.length + 7 ≤ x) →
      (x < hp0 ∨ hp0 + 6 ≤ x) → wm' x = wm x) →
      tE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' tE = some tVal)
    (ho0E : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * preOps.length ∨ opsPtr + 7 * preOps.length + 7 ≤ x) →
      (x < hp0 ∨ hp0 + 6 ≤ x) → wm' x = wm x) →
      o0E.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' o0E = some o0Val)
    (hs0E : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * preOps.length ∨ opsPtr + 7 * preOps.length + 7 ≤ x) →
      (x < hp0 ∨ hp0 + 6 ≤ x) → wm' x = wm x) →
      s0E.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' s0E = some s0Val)
    (ho1E : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * preOps.length ∨ opsPtr + 7 * preOps.length + 7 ≤ x) →
      (x < hp0 ∨ hp0 + 6 ≤ x) → wm' x = wm x) →
      o1E.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' o1E = some o1Val)
    (hs1E : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * preOps.length ∨ opsPtr + 7 * preOps.length + 7 ≤ x) →
      (x < hp0 ∨ hp0 + 6 ≤ x) → wm' x = wm x) →
      s1E.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' s1E = some s1Val)
    (ho2E : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * preOps.length ∨ opsPtr + 7 * preOps.length + 7 ≤ x) →
      (x < hp0 ∨ hp0 + 6 ≤ x) → wm' x = wm x) →
      o2E.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' o2E = some o2Val)
    (hs2E : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * preOps.length ∨ opsPtr + 7 * preOps.length + 7 ≤ x) →
      (x < hp0 ∨ hp0 + 6 ≤ x) → wm' x = wm x) →
      s2E.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' s2E = some s2Val)
    (hcVal : cVal < 2 ^ w) (htVal : tVal < 2 ^ w)
    (hrem : pushOpHdrCost w + 900 + hExprCost w cE + hExprCost w tE +
      hExprCost w o0E + hExprCost w s0E + hExprCost w o1E + hExprCost w s1E +
      hExprCost w o2E + hExprCost w s2E ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hPushOp3 cE tE o0E s0E o1E s1E o2E s2E) wm om rem =
        some (wm', om, rem') ∧
      rem - (pushOpHdrCost w + 900 + hExprCost w cE + hExprCost w tE +
        hExprCost w o0E + hExprCost w s0E + hExprCost w o1E + hExprCost w s1E +
        hExprCost w o2E + hExprCost w s2E) ≤ rem' ∧
      wm' dvS1OpsLen = preOps.length + 1 ∧
      wm' dvHeap = hp0 + 6 ∧
      SymOpsMem wm' opsPtr hpLo (hp0 + 6)
        (preOps ++ [.repeatBlock cVal false tVal
          [(o0Val, s0Val), (o1Val, s1Val), (o2Val, s2Val)]]) ∧
      (∀ x, 32 ≤ x → x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * preOps.length ∨ opsPtr + 7 * preOps.length + 7 ≤ x) →
        (x < hp0 ∨ hp0 + 6 ≤ x) → wm' x = wm x) := by
  obtain ⟨wm', rem', hev, hrem', hol, hhp, h0, h1, h2, h3, h4, h5, h6,
      ha0, ha1, ha2, ha3, ha4, ha5, hfr⟩ :=
    evalMemStmt_hPushOp3 (om := om) hw hOps200 (le_trans hDisj hHpLo) hHpW hOpsHalf hwm hOP hOL hHp
      hcD htD ho0D hs0D ho1D hs1D ho2D hs2D hcV htV ho0V hs0V ho1V hs1V ho2V hs2V
      hcE htE ho0E hs0E ho1E hs1E ho2E hs2E hcVal htVal hrem
  have hPre' : SymOpsMem wm' opsPtr hpLo hp0 preOps :=
    symOpsMem_frame hPre
      (fun x hx1 hx2 => hfr x (by omega)
        (not_mem_of_200 (by decide) (by omega)) (Or.inl hx2) (Or.inl (by omega)))
      (fun x hx1 hx2 => hfr x (by omega)
        (not_mem_of_200 (by decide) (by omega)) (Or.inr (by omega)) (Or.inl hx2))
  have hNew := symOpMem_push3_build wm' h0 h1 h2 h3 h4 h5 h6 ha0 ha1 ha2 ha3 ha4 ha5
  exact ⟨wm', rem', hev, hrem', hol, hhp,
    symOpsMem_snoc hPre' hNew hHpLo (by omega), hfr⟩

/-- Emit `bitTestOps sOff eBeta bPos` where `dvTmpA = sOff`, `dvTmpB = bPos`. -/
def hEmitBitTestOps : MemStmt :=
  mSeqList
    [ hAssign dvTmpC (eShl (eC 1) (eV dvTmpB)),
      hAssign dvTmpD (eShl (eV dvTmpC) (eC 1)),
      hAssign dvTmpE (eShl (eC 1) (eSub (eSub (eV dvEBeta) (eC 1)) (eV dvTmpB))),
      hForRange dvJ dvJBnd (eC 0) (eV dvTmpE)
        (mSeqList
          [ hAssign dvTmpF (eAdd (eV dvTmpA) (eMul (eV dvJ) (eV dvTmpD))),
            hPushOp1 (eV dvTmpC) (eC 0) (eV dvTmpF) (eC 1),
            hPushOp1 (eV dvTmpC) (eC 1) (eAdd (eV dvTmpF) (eV dvTmpC)) (eC 1) ]) ]

lemma hEmitBitTestOps_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h250 : 250 ≤ 2 ^ w) :
    hEmitBitTestOps.AllSlotsLt (2 ^ w) := by
  dsimp only [hEmitBitTestOps]
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact init_assign_slots h32 h250
  · exact init_assign_slots h32 h250
  · exact init_assign_slots h32 h250
  · refine init_forRange_slots h32 h250 (hAllSlotsLt_mSeqList _ fun u hu => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact init_assign_slots h32 h250
    · exact hPushOp1_allSlotsLt w h32 (by omega) (by decide) (by decide) (by decide) (by decide)
        (init_dv h250) trivial (init_dv h250) trivial
    · exact hPushOp1_allSlotsLt w h32 (by omega) (by decide) (by decide) (by decide) (by decide)
        (init_dv h250) trivial ⟨init_dv h250, init_dv h250⟩ trivial

lemma hEmitBitTestOps_maxConst {Bnd : ℕ} (h7 : 7 < Bnd) :
    hEmitBitTestOps.maxConst < Bnd := by
  dsimp only [hEmitBitTestOps]
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · simp only [hAssign_maxConst, HExpr.maxConst]; omega
  · simp only [hAssign_maxConst, HExpr.maxConst]; omega
  · simp only [hAssign_maxConst, HExpr.maxConst]; omega
  · rw [hForRange_maxConst]
    refine max_lt (by simp [HExpr.maxConst]; omega)
      (max_lt (by simp [HExpr.maxConst]; omega) (max_lt (by omega) ?_))
    refine mSeqList_maxConst_lt _ (by omega) fun u hu => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · simp only [hAssign_maxConst, HExpr.maxConst]; omega
    · exact hPushOp1_maxConst h7 (by simp [HExpr.maxConst]; omega)
        (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
        (by simp [HExpr.maxConst]; omega)
    · exact hPushOp1_maxConst h7 (by simp [HExpr.maxConst]; omega)
        (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
        (by simp [HExpr.maxConst]; omega)

lemma hEmitBitTestOps_noStoreOut : hEmitBitTestOps.NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · refine hForRange_noStoreOut _ _ _ _ ?_
    refine MemStmt.noStoreOut_mSeqList _ fun u hu => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact hAssign_noStoreOut _ _
    · exact hPushOp1_noStoreOut _ _ _ _
    · exact hPushOp1_noStoreOut _ _ _ _

def emitBitTestCost (w eBeta bPos : ℕ) : ℕ :=
  2 ^ (eBeta - 1 - bPos) * (2 * pushOpHdrCost w + 66 * w + 1200) + 700

private lemma evalMemStmt_hEmitBitTestOps_step {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 8 ≤ w)
    {sOff bPos k opsPtr hpLo hpCur : ℕ} {curOps : List SymOp}
    {w' o' : ℕ → ℕ} {rem' : ℕ}
    (hOps250 : 250 ≤ opsPtr)
    (hEnd_ops : opsPtr + 7 * (curOps.length + 2) ≤ hpLo)
    (hHpLo : hpLo ≤ hpCur)
    (hHpW : hpCur + 4 < 2 ^ w)
    (hOpsHalf : curOps.length + 2 < 2 ^ (w - 1))
    (hstep_w : 2 ^ bPos < 2 ^ w)
    (hstride_half : 2 ^ (bPos + 1) < 2 ^ (w - 1))
    (harg2_lt : sOff + k * 2 ^ (bPos + 1) + 2 ^ bPos < 2 ^ w)
    (hw'lt : ∀ a, w' a < 2 ^ w)
    (hj : w' dvJ = k) (ha : w' dvTmpA = sOff)
    (hc : w' dvTmpC = 2 ^ bPos) (hd : w' dvTmpD = 2 ^ (bPos + 1))
    (hop : w' dvS1OpsPtr = opsPtr) (hol : w' dvS1OpsLen = curOps.length)
    (hhp : w' dvHeap = hpCur)
    (hsym : SymOpsMem w' opsPtr hpLo hpCur curOps)
    (hrem' : 2 * pushOpHdrCost w + 66 * w + 1000 ≤ rem') :
    ∃ w3 r3,
      evalMemStmt w R A u Dc (mSeqList
        [ hAssign dvTmpF (eAdd (eV dvTmpA) (eMul (eV dvJ) (eV dvTmpD))),
          hPushOp1 (eV dvTmpC) (eC 0) (eV dvTmpF) (eC 1),
          hPushOp1 (eV dvTmpC) (eC 1) (eAdd (eV dvTmpF) (eV dvTmpC)) (eC 1) ])
        w' o' rem' = some (w3, o', r3) ∧
      rem' - (2 * pushOpHdrCost w + 66 * w + 1000) ≤ r3 ∧
      w3 dvS1OpsLen = curOps.length + 2 ∧
      w3 dvHeap = hpCur + 4 ∧
      SymOpsMem w3 opsPtr hpLo (hpCur + 4)
        (curOps ++
          [ .repeatBlock (2 ^ bPos) false 0 [(sOff + k * 2 ^ (bPos + 1), 1)],
            .repeatBlock (2 ^ bPos) false 1 [(sOff + k * 2 ^ (bPos + 1) + 2 ^ bPos, 1)] ]) ∧
      (∀ x, 32 ≤ x →
        x ∉ [dvTmpF, dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * curOps.length ∨ opsPtr + 7 * (curOps.length + 2) ≤ x) →
        (x < hpCur ∨ hpCur + 4 ≤ x) → w3 x = w' x) := by
  have h256 : 256 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have harg1_lt : sOff + k * 2 ^ (bPos + 1) < 2 ^ w := by omega
  have hf_ev : evalHExpr w R A Dc w' (eAdd (eV dvTmpA) (eMul (eV dvJ) (eV dvTmpD))) =
      some (sOff + k * 2 ^ (bPos + 1)) :=
    evalHExpr_add (init_eV ha) (evalHExpr_mul (init_eV hj) (init_eV hd)
      (by omega) hstride_half) harg1_lt
  obtain ⟨w1, r1, hevA, hremA, hvF, hfrA⟩ :=
    init_assign (by omega) h256 dvTmpF o' rem' hw'lt hf_ev
      (by dsimp only [hExprCost]; linarith only [hrem'])
  dsimp only [hExprCost] at hremA
  have hw1_lt := (evalMemStmt_props w R A u Dc (by omega) rem' _ w' o' w1 o' r1 hevA hw'lt).2
  have h1_op : w1 dvS1OpsPtr = opsPtr := (hfrA dvS1OpsPtr (by decide) (by decide)).trans hop
  have h1_ol : w1 dvS1OpsLen = curOps.length :=
    (hfrA dvS1OpsLen (by decide) (by decide)).trans hol
  have h1_hp : w1 dvHeap = hpCur := (hfrA dvHeap (by decide) (by decide)).trans hhp
  have h1_pre : SymOpsMem w1 opsPtr hpLo hpCur curOps :=
    symOpsMem_frame hsym
      (fun x hx1 _ => hfrA x (by omega) (by dsimp [dvTmpF]; omega))
      (fun x hx1 _ => hfrA x (by omega) (by dsimp [dvTmpF]; omega))
  have h1_tc : w1 dvTmpC = 2 ^ bPos := (hfrA dvTmpC (by decide) (by decide)).trans hc
  obtain ⟨w2, r2, hevB, hremB, h2_ol, h2_hp, h2_sym, hfrB⟩ :=
    evalMemStmt_hPushOp1_symOp (om := o') (rem := r1)
      (cE := eV dvTmpC) (tE := eC 0) (o0E := eV dvTmpF) (s0E := eC 1)
      (by omega) (by omega) (by omega) hHpLo (by omega) (by omega)
      hw1_lt h1_op h1_ol h1_hp h1_pre
      (by decide) (by decide) (by decide) (by decide)
      (init_dv h256) trivial (init_dv h256) trivial
      (fun wm' h' => ⟨trivial, init_eV ((h' dvTmpC (by decide) (by decide)
        (Or.inl (by dsimp [dvTmpC]; omega)) (Or.inl (by dsimp [dvTmpC]; omega))).trans h1_tc)⟩)
      (fun _ _ => ⟨trivial, init_eC (by omega)⟩)
      (fun wm' h' => ⟨trivial, init_eV ((h' dvTmpF (by decide) (by decide)
        (Or.inl (by dsimp [dvTmpF]; omega)) (Or.inl (by dsimp [dvTmpF]; omega))).trans hvF)⟩)
      (fun _ _ => ⟨trivial, init_eC (by omega)⟩) hstep_w (by omega)
      (by dsimp only [hExprCost]; linarith only [hrem', hremA])
  have hremB' := Nat.sub_le_iff_le_add.mp hremB
  dsimp only [hExprCost] at hremB'
  have hw2_lt := (evalMemStmt_props w R A u Dc (by omega) r1 _ w1 o' w2 o' r2 hevB hw1_lt).2
  have h2_op : w2 dvS1OpsPtr = opsPtr :=
    (hfrB dvS1OpsPtr (by decide) (by decide) (Or.inl (by dsimp [dvS1OpsPtr]; omega))
      (Or.inl (by dsimp [dvS1OpsPtr]; omega))).trans h1_op
  have h2_tc : w2 dvTmpC = 2 ^ bPos :=
    (hfrB dvTmpC (by decide) (by decide) (Or.inl (by dsimp [dvTmpC]; omega))
      (Or.inl (by dsimp [dvTmpC]; omega))).trans h1_tc
  have h2_tf : w2 dvTmpF = sOff + k * 2 ^ (bPos + 1) :=
    (hfrB dvTmpF (by decide) (by decide) (Or.inl (by dsimp [dvTmpF]; omega))
      (Or.inl (by dsimp [dvTmpF]; omega))).trans hvF
  obtain ⟨w3, r3, hevC, hremC, h3_ol, h3_hp, h3_sym, hfrC⟩ :=
    evalMemStmt_hPushOp1_symOp (om := o') (rem := r2)
      (cE := eV dvTmpC) (tE := eC 1) (o0E := eAdd (eV dvTmpF) (eV dvTmpC)) (s0E := eC 1)
      (by omega) (by omega)
      (by rw [List.length_append, List.length_singleton]; omega)
      (by omega) (by omega)
      (by rw [List.length_append, List.length_singleton]; omega)
      hw2_lt h2_op (by rw [List.length_append, List.length_singleton]; exact h2_ol) h2_hp h2_sym
      (by decide) (by decide) (by decide) (by decide)
      (init_dv h256) trivial ⟨init_dv h256, init_dv h256⟩ trivial
      (fun wm' h' => ⟨trivial, init_eV ((h' dvTmpC (by decide) (by decide)
        (Or.inl (by dsimp [dvTmpC]; omega)) (Or.inl (by dsimp [dvTmpC]; omega))).trans h2_tc)⟩)
      (fun _ _ => ⟨trivial, init_eC (by omega)⟩)
      (fun wm' h' => ⟨⟨trivial, trivial⟩, evalHExpr_add
        (init_eV ((h' dvTmpF (by decide) (by decide)
          (Or.inl (by dsimp [dvTmpF]; omega)) (Or.inl (by dsimp [dvTmpF]; omega))).trans h2_tf))
        (init_eV ((h' dvTmpC (by decide) (by decide)
          (Or.inl (by dsimp [dvTmpC]; omega)) (Or.inl (by dsimp [dvTmpC]; omega))).trans h2_tc))
        harg2_lt⟩)
      (fun _ _ => ⟨trivial, init_eC (by omega)⟩) hstep_w (by omega)
      (by dsimp only [hExprCost]; linarith only [hrem', hremA, hremB'])
  have hremC' := Nat.sub_le_iff_le_add.mp hremC
  dsimp only [hExprCost] at hremC'
  refine ⟨w3, r3,
    hMemStmt_seq_eq (by omega) hw'lt hevA (hMemStmt_seq_eq (by omega) hw1_lt hevB hevC),
    Nat.sub_le_iff_le_add.mpr (by linarith only [hremA, hremB', hremC']),
    by rw [h3_ol, List.length_append, List.length_singleton],
    h3_hp,
    by simpa only [List.append_assoc, List.singleton_append] using h3_sym,
    fun x hx hnot hdo hdh => ?_⟩
  have hneS : x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] :=
    fun h => hnot (List.mem_cons_of_mem _ h)
  exact (hfrC x hx hneS (by rw [List.length_append, List.length_singleton]; omega)
    (by omega)).trans ((hfrB x hx hneS (by omega) (by omega)).trans
      (hfrA x hx (fun h => hnot (by simp [h]))))

lemma evalMemStmt_hEmitBitTestOps {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 8 ≤ w)
    {sOff eBeta bPos opsPtr hpLo hp0 : ℕ} {preOps : List SymOp}
    {wm om : ℕ → ℕ} {rem : ℕ}
    (hb : bPos < eBeta) (hEB_w : eBeta < w - 1)
    (hOps250 : 250 ≤ opsPtr)
    (hEnd_ops : opsPtr + 7 * (preOps.length + 2 * 2 ^ (eBeta - 1 - bPos)) ≤ hpLo)
    (hHpLo : hpLo ≤ hp0)
    (hSOff_w : sOff + 2 ^ eBeta ≤ 2 ^ w)
    (hHpW : hp0 + 4 * 2 ^ (eBeta - 1 - bPos) < 2 ^ w)
    (hOpsHalf : preOps.length + 2 * 2 ^ (eBeta - 1 - bPos) < 2 ^ (w - 1))
    (hwm : ∀ a, wm a < 2 ^ w)
    (hSOff : wm dvTmpA = sOff) (hBPos : wm dvTmpB = bPos) (hEB : wm dvEBeta = eBeta)
    (hOP : wm dvS1OpsPtr = opsPtr) (hOL : wm dvS1OpsLen = preOps.length) (hHp : wm dvHeap = hp0)
    (hPre : SymOpsMem wm opsPtr hpLo hp0 preOps)
    (hrem : emitBitTestCost w eBeta bPos ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc hEmitBitTestOps wm om rem = some (wm', om, rem') ∧
      rem - emitBitTestCost w eBeta bPos ≤ rem' ∧
      wm' dvS1OpsLen = preOps.length + (bitTestOps sOff eBeta bPos).length ∧
      wm' dvHeap = hp0 + 4 * 2 ^ (eBeta - 1 - bPos) ∧
      SymOpsMem wm' opsPtr hpLo (hp0 + 4 * 2 ^ (eBeta - 1 - bPos))
        (preOps ++ bitTestOps sOff eBeta bPos) ∧
      (∀ x, 32 ≤ x →
        x ∉ [dvTmpC, dvTmpD, dvTmpE, dvTmpF, dvJ, dvJBnd,
          dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * preOps.length ∨
          opsPtr + 7 * (preOps.length + 2 * 2 ^ (eBeta - 1 - bPos)) ≤ x) →
        (x < hp0 ∨ hp0 + 4 * 2 ^ (eBeta - 1 - bPos) ≤ x) → wm' x = wm x) := by
  have h256 : 256 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hw_lt : w < 2 ^ w := Nat.lt_two_pow_self
  have hEB_half : 2 ^ eBeta < 2 ^ (w - 1) := Nat.pow_lt_pow_right (by decide) hEB_w
  have hEB_pow_w : 2 ^ eBeta < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by omega)
  have hstep_le : 2 ^ bPos ≤ 2 ^ eBeta := Nat.pow_le_pow_right (by decide) (by omega)
  have hstep1_le : 2 ^ (bPos + 1) ≤ 2 ^ eBeta := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow_prod : 2 ^ (eBeta - 1 - bPos) * 2 ^ (bPos + 1) = 2 ^ eBeta := by
    rw [← pow_add, show eBeta - 1 - bPos + (bPos + 1) = eBeta by omega]
  have hstep_w : 2 ^ bPos < 2 ^ w := lt_of_le_of_lt hstep_le hEB_pow_w
  have hstride_half : 2 ^ (bPos + 1) < 2 ^ (w - 1) := lt_of_le_of_lt hstep1_le hEB_half
  have hstride_w : 2 ^ (bPos + 1) < 2 ^ w := lt_of_le_of_lt hstep1_le hEB_pow_w
  have hqb_le : 2 ^ (eBeta - 1 - bPos) ≤ 2 ^ eBeta :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hqb_w : 2 ^ (eBeta - 1 - bPos) < 2 ^ w := lt_of_le_of_lt hqb_le hEB_pow_w
  have hev1e : evalHExpr w R A Dc wm (eShl (eC 1) (eV dvTmpB)) = some (2 ^ bPos) := by
    rw [evalHExpr_shl (init_eC (by omega)) (init_eV hBPos) (by omega),
      Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hstep_w]
  dsimp only [emitBitTestCost] at hrem ⊢
  have hrem_lo : 700 ≤ rem := le_trans (Nat.le_add_left _ _) hrem
  obtain ⟨wm1, rem1, hev1, hrem1, hv1, hfr1⟩ :=
    init_assign (by omega) h256 dvTmpC om rem hwm hev1e
      (by dsimp only [hExprCost]; linarith only [hrem_lo])
  dsimp only [hExprCost] at hrem1
  have hwm1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm1 om rem1 hev1 hwm).2
  have hev2e : evalHExpr w R A Dc wm1 (eShl (eV dvTmpC) (eC 1)) = some (2 ^ (bPos + 1)) := by
    rw [evalHExpr_shl (init_eV hv1) (init_eC (by omega)) (by omega),
      Nat.shiftLeft_eq, pow_one, ← Nat.pow_succ, Nat.mod_eq_of_lt hstride_w]
  obtain ⟨wm2, rem2, hev2, hrem2, hv2, hfr2⟩ :=
    init_assign (by omega) h256 dvTmpD om rem1 hwm1_lt hev2e
      (by dsimp only [hExprCost]; linarith only [hrem_lo, hrem1])
  dsimp only [hExprCost] at hrem2
  have hwm2_lt := (evalMemStmt_props w R A u Dc (by omega) rem1 _ wm1 om wm2 om rem2 hev2
    hwm1_lt).2
  have h2_EB : wm2 dvEBeta = eBeta := (hfr2 dvEBeta (by decide) (by decide)).trans
    ((hfr1 dvEBeta (by decide) (by decide)).trans hEB)
  have h2_BP : wm2 dvTmpB = bPos := (hfr2 dvTmpB (by decide) (by decide)).trans
    ((hfr1 dvTmpB (by decide) (by decide)).trans hBPos)
  have hev3e : evalHExpr w R A Dc wm2
      (eShl (eC 1) (eSub (eSub (eV dvEBeta) (eC 1)) (eV dvTmpB))) =
      some (2 ^ (eBeta - 1 - bPos)) := by
    rw [evalHExpr_shl (init_eC (by omega))
        (evalHExpr_sub (evalHExpr_sub (init_eV h2_EB) (init_eC (by omega))
          (by omega) (by omega) (by omega)) (init_eV h2_BP) (by omega) (by omega) (by omega))
        (by omega),
      Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hqb_w]
  obtain ⟨wm3, rem3, hev3, hrem3, hv3, hfr3⟩ :=
    init_assign (by omega) h256 dvTmpE om rem2 hwm2_lt hev3e
      (by dsimp only [hExprCost]; linarith only [hrem_lo, hrem1, hrem2])
  dsimp only [hExprCost] at hrem3
  have hwm3_lt := (evalMemStmt_props w R A u Dc (by omega) rem2 _ wm2 om wm3 om rem3 hev3
    hwm2_lt).2
  have hkeep3 : ∀ x, 32 ≤ x → x ∉ [dvTmpC, dvTmpD, dvTmpE] → wm3 x = wm x := fun x hx hnot =>
    (hfr3 x hx (fun h => hnot (by simp [h]))).trans
      ((hfr2 x hx (fun h => hnot (by simp [h]))).trans (hfr1 x hx (fun h => hnot (by simp [h]))))
  let qBnd := 2 ^ (eBeta - 1 - bPos)
  let body := mSeqList
    [ hAssign dvTmpF (eAdd (eV dvTmpA) (eMul (eV dvJ) (eV dvTmpD))),
      hPushOp1 (eV dvTmpC) (eC 0) (eV dvTmpF) (eC 1),
      hPushOp1 (eV dvTmpC) (eC 1) (eAdd (eV dvTmpF) (eV dvTmpC)) (eC 1) ]
  let prefixOps : ℕ → List SymOp := fun k =>
    (List.range k).flatMap fun q =>
      [ .repeatBlock (2 ^ bPos) false 0 [(sOff + q * 2 ^ (bPos + 1), 1)],
        .repeatBlock (2 ^ bPos) false 1 [(sOff + q * 2 ^ (bPos + 1) + 2 ^ bPos, 1)] ]
  have hpref_len : ∀ k, (prefixOps k).length = 2 * k := fun k => by
    induction k with
    | zero => simp [prefixOps]
    | succ k ih =>
      simp only [prefixOps, List.range_succ, List.flatMap_append, List.flatMap_singleton,
        List.length_append, List.length_cons, List.length_nil] at ih ⊢
      omega
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun n w' =>
    n ≤ qBnd ∧ w' dvJBnd = qBnd ∧ w' dvJ = qBnd - n ∧
    w' dvTmpA = sOff ∧ w' dvTmpC = 2 ^ bPos ∧ w' dvTmpD = 2 ^ (bPos + 1) ∧
    w' dvS1OpsPtr = opsPtr ∧
    w' dvS1OpsLen = preOps.length + 2 * (qBnd - n) ∧
    w' dvHeap = hp0 + 4 * (qBnd - n) ∧
    SymOpsMem w' opsPtr hpLo (hp0 + 4 * (qBnd - n)) (preOps ++ prefixOps (qBnd - n)) ∧
    (∀ x, 32 ≤ x →
      x ∉ [dvTmpC, dvTmpD, dvTmpE, dvTmpF, dvJ, dvJBnd,
        dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
      (x < opsPtr + 7 * preOps.length ∨ opsPtr + 7 * (preOps.length + 2 * (qBnd - n)) ≤ x) →
      (x < hp0 ∨ hp0 + 4 * (qBnd - n) ≤ x) → w' x = wm x)
  have hInv_fr : ∀ n w1 w2, (∀ x, 32 ≤ x → w1 x = w2 x) → Inv n w1 → Inv n w2 := by
    intro n w1 w2 heq ⟨hn, hjb, hj, ha, hc, hd, hop, hol, hhp, hsym, hfr⟩
    refine ⟨hn, (heq dvJBnd (by decide)).symm.trans hjb, (heq dvJ (by decide)).symm.trans hj,
      (heq dvTmpA (by decide)).symm.trans ha, (heq dvTmpC (by decide)).symm.trans hc,
      (heq dvTmpD (by decide)).symm.trans hd, (heq dvS1OpsPtr (by decide)).symm.trans hop,
      (heq dvS1OpsLen (by decide)).symm.trans hol, (heq dvHeap (by decide)).symm.trans hhp,
      symOpsMem_frame hsym (fun x hx1 _ => (heq x (by omega)).symm)
        (fun x hx1 _ => (heq x (by omega)).symm),
      fun x hx hnot hdo hdh => (heq x hx).symm.trans (hfr x hx hnot hdo hdh)⟩
  have hInv_init : ∀ wm4, (∀ a, 32 ≤ a → wm4 a =
      Function.update (Function.update wm3 dvJ 0) dvJBnd qBnd a) → Inv (qBnd - 0) wm4 := by
    intro wm4 hw4
    rw [Nat.sub_zero]
    have h4_ge : ∀ x, 250 ≤ x → wm4 x = wm x := fun x hx => by
      rw [hw4 x (by omega), Function.update_of_ne (by dsimp [dvJBnd]; omega),
        Function.update_of_ne (by dsimp [dvJ]; omega)]
      exact hkeep3 x (by omega) (init_not_mem (B := 250) (by decide) hx)
    refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x hx hnot _ _ => ?_⟩
    · rw [hw4 dvJBnd (by decide), Function.update_self]
    · rw [hw4 dvJ (by decide), Function.update_of_ne (by decide), Function.update_self,
        Nat.sub_self]
    · rw [hw4 dvTmpA (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), hkeep3 dvTmpA (by decide) (by decide), hSOff]
    · rw [hw4 dvTmpC (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), (hfr3 dvTmpC (by decide) (by decide)).trans
        ((hfr2 dvTmpC (by decide) (by decide)).trans hv1)]
    · rw [hw4 dvTmpD (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), (hfr3 dvTmpD (by decide) (by decide)).trans hv2]
    · rw [hw4 dvS1OpsPtr (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), hkeep3 dvS1OpsPtr (by decide) (by decide), hOP]
    · rw [hw4 dvS1OpsLen (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), hkeep3 dvS1OpsLen (by decide) (by decide),
        hOL, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
    · rw [hw4 dvHeap (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), hkeep3 dvHeap (by decide) (by decide),
        hHp, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
    · rw [Nat.sub_self, Nat.mul_zero, Nat.add_zero]
      simp only [prefixOps, List.range_zero, List.flatMap_nil, List.append_nil]
      exact symOpsMem_frame hPre (fun x hx1 _ => h4_ge x (by omega))
        (fun x hx1 _ => h4_ge x (by omega))
    · rw [hw4 x hx, Function.update_of_ne (fun h => hnot (by simp [h])),
        Function.update_of_ne (fun h => hnot (by simp [h]))]
      exact hkeep3 x hx (init_not_mem_sub hnot)
  have hInv_lo : ∀ n w', Inv n w' → w' dvJBnd = qBnd ∧ w' dvJ = qBnd - n ∧
      (0 < n → w' dvJ < qBnd) := fun n w' ⟨hn, hjb, hj, _⟩ => ⟨hjb, hj, fun h0 => by omega⟩
  let stepC := 2 * pushOpHdrCost w + 66 * w + 1000
  have hStep : ∀ n w' o' rem', 0 < n → Inv n w' → (∀ a, w' a < 2 ^ w) →
      stepC ≤ rem' →
      ∃ wm' om' rm',
        evalMemStmt w R A u Dc body w' o' rem' = some (wm', om', rm') ∧
        rem' - stepC ≤ rm' ∧
        wm' dvJ = w' dvJ ∧ wm' dvJBnd = w' dvJBnd ∧
        Inv (n - 1) (Function.update wm' dvJ (w' dvJ + 1)) := by
    intro n w' o' rem' hn0 ⟨hn, hjb, hj, ha, hc, hd, hop, hol, hhp, hsym, hfr⟩ hw'lt hrem'
    let k := qBnd - n
    have hk_lt : k < qBnd := by dsimp only [k]; omega
    have hmul_le : (k + 1) * 2 ^ (bPos + 1) ≤ 2 ^ eBeta :=
      (Nat.mul_le_mul_right _ hk_lt).trans (le_of_eq hpow_prod)
    have hstep_lt1 : 2 ^ bPos < 2 ^ (bPos + 1) :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    have harg2_lt : sOff + k * 2 ^ (bPos + 1) + 2 ^ bPos < 2 ^ w := by
      rw [Nat.succ_mul] at hmul_le; omega
    have hcur_len : (preOps ++ prefixOps k).length = preOps.length + 2 * k := by
      rw [List.length_append, hpref_len]
    obtain ⟨w3, r3, h123, hr3, h3_ol, h3_hp, h3_sym, hfr_body⟩ :=
      evalMemStmt_hEmitBitTestOps_step (o' := o') (rem' := rem') hw hOps250
        (by rw [hcur_len]; dsimp only [qBnd] at hk_lt; omega)
        (by omega) (by dsimp only [qBnd] at hk_lt; omega)
        (by rw [hcur_len]; dsimp only [qBnd] at hk_lt; omega)
        hstep_w hstride_half harg2_lt hw'lt hj ha hc hd hop
        (hol.trans hcur_len.symm) hhp hsym hrem'
    have hk1 : qBnd - (n - 1) = k + 1 := by dsimp only [k]; omega
    have hkeep_body : ∀ x, 32 ≤ x →
        x ∉ [dvTmpF, dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * (preOps.length + 2 * k) ∨
          opsPtr + 7 * (preOps.length + 2 * (k + 1)) ≤ x) →
        (x < hp0 + 4 * k ∨ hp0 + 4 * (k + 1) ≤ x) → w3 x = w' x :=
      fun x hx hnot hdo hdh => hfr_body x hx hnot (by rw [hcur_len]; omega) (by omega)
    have hsc : ∀ s, 32 ≤ s → s < 250 →
        s ∉ [dvTmpF, dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] → w3 s = w' s :=
      fun s h1 h2 hn => hkeep_body s h1 hn (Or.inl (by omega)) (Or.inl (by omega))
    refine ⟨w3, o', r3, h123, hr3,
      hsc dvJ (by decide) (by decide) (by decide),
      hsc dvJBnd (by decide) (by decide) (by decide),
      by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by decide)]
      exact (hsc dvJBnd (by decide) (by decide) (by decide)).trans hjb
    · rw [Function.update_self, hj, hk1]
    · rw [Function.update_of_ne (by decide)]
      exact (hsc dvTmpA (by decide) (by decide) (by decide)).trans ha
    · rw [Function.update_of_ne (by decide)]
      exact (hsc dvTmpC (by decide) (by decide) (by decide)).trans hc
    · rw [Function.update_of_ne (by decide)]
      exact (hsc dvTmpD (by decide) (by decide) (by decide)).trans hd
    · rw [Function.update_of_ne (by decide)]
      exact (hsc dvS1OpsPtr (by decide) (by decide) (by decide)).trans hop
    · rw [Function.update_of_ne (by decide), h3_ol, hcur_len, hk1]; omega
    · rw [Function.update_of_ne (by decide), h3_hp, hk1]; ring
    · rw [hk1, show hp0 + 4 * (k + 1) = hp0 + 4 * k + 4 by ring]
      refine symOpsMem_frame ?_
        (fun x hx1 _ => Function.update_of_ne (by dsimp [dvJ]; omega) _ _)
        (fun x hx1 _ => Function.update_of_ne (by dsimp [dvJ]; omega) _ _)
      have heq_p : prefixOps (k + 1) = prefixOps k ++
          [.repeatBlock (2 ^ bPos) false 0 [(sOff + k * 2 ^ (bPos + 1), 1)],
           .repeatBlock (2 ^ bPos) false 1 [(sOff + k * 2 ^ (bPos + 1) + 2 ^ bPos, 1)]] := by
        simp [prefixOps, List.range_succ, List.flatMap_append]
      rw [heq_p, ← List.append_assoc]; exact h3_sym
    · intro x hx hnot hdo hdh
      rw [Function.update_of_ne (fun h => hnot (by simp [h]))]
      rw [hk1] at hdo hdh
      exact (hkeep_body x hx (init_not_mem_sub hnot)
        (by omega) (by omega)).trans (hfr x hx hnot (by omega) (by omega))
  have hmul_c : qBnd * (stepC + 174) ≤ qBnd * (2 * pushOpHdrCost w + 66 * w + 1200) :=
    Nat.mul_le_mul_left _ (by dsimp only [stepC]; linarith only [])
  obtain ⟨wm4, om4, rem4, hev4, hrem4, hInv4⟩ := evalMemStmt_hForRange_run (by omega) dvJ dvJBnd
    (init_dv h256) (init_dv h256) (by decide) (eC 0) (eV dvTmpE) body stepC
    (by decide) (by decide) trivial (init_dv h256) wm3 om rem3 0 qBnd hwm3_lt
    trivial (init_eC (by omega))
    (fun wm' h' => ⟨trivial, init_eV ((h' dvTmpE (by decide) (by decide)).trans hv3)⟩)
    (Nat.zero_le _) hqb_w Inv hInv_fr hInv_init hInv_lo hStep
    (by
      rw [Nat.sub_zero]
      dsimp only [qBnd] at hmul_c
      dsimp only [hExprCost, qBnd]
      linarith only [hrem, hrem1, hrem2, hrem3, hmul_c])
  have hbody_nso : body.NoStoreOut = true := by
    refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact hAssign_noStoreOut _ _
    · exact hPushOp1_noStoreOut _ _ _ _
    · exact hPushOp1_noStoreOut _ _ _ _
  have hom4 : om4 = om := evalMemStmt_hForRange_om_eq (by omega) hbody_nso hev4
  subst om4
  have hevAll := hMemStmt_seq_eq (by omega) hwm hev1
    (hMemStmt_seq_eq (by omega) hwm1_lt hev2
      (hMemStmt_seq_eq (by omega) hwm2_lt hev3 hev4))
  obtain ⟨_, _, _, _, _, _, _, hol4, hhp4, hsym4, hfr4⟩ := hInv4
  have hpref_eq : prefixOps qBnd = bitTestOps sOff eBeta bPos := rfl
  have hbt_len : (bitTestOps sOff eBeta bPos).length = 2 * qBnd := by
    rw [← hpref_eq, hpref_len]
  refine ⟨wm4, rem4, hevAll, ?_,
    by simpa [Nat.sub_zero, hbt_len] using hol4,
    by simpa [Nat.sub_zero] using hhp4,
    by simpa [Nat.sub_zero, hpref_eq] using hsym4,
    fun x hx hnot hdo hdh => by simpa [Nat.sub_zero] using hfr4 x hx hnot hdo hdh⟩
  have hrem4' := Nat.sub_le_iff_le_add.mp hrem4
  rw [Nat.sub_zero] at hrem4'
  dsimp only [hExprCost, qBnd] at hrem4'
  dsimp only [qBnd] at hmul_c
  exact Nat.sub_le_iff_le_add.mpr (by linarith only [hrem1, hrem2, hrem3, hrem4', hmul_c])

/-- Body of one `q < eBeta` stage in `hEmitXorEqOps`. -/
def hEmitXorEqStep : MemStmt :=
  mSeqList
    [ hIfZero (eV dvJ)
        (hAssign dvTmpF (eV dvTmpB))
        (hAssign dvTmpF (eAdd (eV dvTmpC) (eMul (eSub (eV dvJ) (eC 1)) (eV dvB0)))),
      hAssign dvAux0 (eAdd (eV dvTmpC) (eMul (eV dvJ) (eV dvB0))),
      hAssign dvAux1 (eAnd (eShr (eV dvTmpD) (eV dvJ)) (eC 1)),
      hIfZero (eV dvAux1)
        (mSeqList [ hAssign dvAux2 (eV dvTmpF), hAssign dvAux3 (eAdd (eV dvTmpF) (eC 1)) ])
        (mSeqList [ hAssign dvAux2 (eAdd (eV dvTmpF) (eC 1)), hAssign dvAux3 (eV dvTmpF) ]),
      hPushOp2 (eV dvTmpE) (eC 2) (eV dvAux0) (eC 1) (eV dvAux2) (eC 2),
      hPushOp2 (eV dvTmpE) (eC 2) (eAdd (eV dvAux0) (eV dvTmpE)) (eC 1) (eV dvAux3) (eC 2) ]

/-- Emit `xorEqOps eBeta mLow sOff dOff hidOff` where `dvTmpA = sOff`, `dvTmpB = dOff`,
`dvTmpC = hidOff`, `dvTmpD = mLow`. -/
def hEmitXorEqOps : MemStmt :=
  hIfZero (eV dvEBeta)
    (hPushOp2 (eC 1) (eC 2) (eV dvTmpA) (eC 1) (eV dvTmpB) (eC 1))
    (mSeqList
      [ hAssign dvTmpE (eShr (eV dvB0) (eC 1)),
        hForRange dvJ dvJBnd (eC 0) (eV dvEBeta) hEmitXorEqStep,
        hPushOp2 (eV dvB0) (eC 2) (eV dvTmpA) (eC 1)
          (eAdd (eV dvTmpC) (eMul (eSub (eV dvEBeta) (eC 1)) (eV dvB0))) (eC 1) ])

lemma hEmitXorEqStep_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h250 : 250 ≤ 2 ^ w) :
    hEmitXorEqStep.AllSlotsLt (2 ^ w) := by
  dsimp only [hEmitXorEqStep]
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact init_ifZero_slots h32 h250 (init_assign_slots h32 h250) (init_assign_slots h32 h250)
  · exact init_assign_slots h32 h250
  · exact init_assign_slots h32 h250
  · refine init_ifZero_slots h32 h250 ?_ ?_ <;>
      · refine hAllSlotsLt_mSeqList _ fun u hu => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl <;> exact init_assign_slots h32 h250
  · exact hPushOp2_allSlotsLt w h32 (by omega) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (init_dv h250) trivial (init_dv h250)
      trivial (init_dv h250) trivial
  · exact hPushOp2_allSlotsLt w h32 (by omega) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (init_dv h250) trivial
      ⟨init_dv h250, init_dv h250⟩ trivial (init_dv h250) trivial

lemma hEmitXorEqOps_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h250 : 250 ≤ 2 ^ w) :
    hEmitXorEqOps.AllSlotsLt (2 ^ w) := by
  dsimp only [hEmitXorEqOps]
  refine init_ifZero_slots h32 h250 ?_ ?_
  · exact hPushOp2_allSlotsLt w h32 (by omega) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) trivial trivial (init_dv h250) trivial (init_dv h250) trivial
  · refine hAllSlotsLt_mSeqList _ fun s hs => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact init_assign_slots h32 h250
    · exact init_forRange_slots h32 h250 (hEmitXorEqStep_allSlotsLt w h32 h250)
    · exact hPushOp2_allSlotsLt w h32 (by omega) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (init_dv h250) trivial (init_dv h250) trivial
        (init_varsIn h250 (by decide)) trivial

lemma hEmitXorEqStep_maxConst {Bnd : ℕ} (h7 : 7 < Bnd) :
    hEmitXorEqStep.maxConst < Bnd := by
  dsimp only [hEmitXorEqStep]
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [hIfZero_maxConst, hAssign_maxConst, HExpr.maxConst]; omega
  · simp only [hAssign_maxConst, HExpr.maxConst]; omega
  · simp only [hAssign_maxConst, HExpr.maxConst]; omega
  · simp only [hIfZero_maxConst, mSeqList, MemStmt.maxConst, hAssign_maxConst, HExpr.maxConst]
    omega
  · exact hPushOp2_maxConst h7 (by simp [HExpr.maxConst]; omega)
      (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
      (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
      (by simp [HExpr.maxConst]; omega)
  · exact hPushOp2_maxConst h7 (by simp [HExpr.maxConst]; omega)
      (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
      (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
      (by simp [HExpr.maxConst]; omega)

lemma hEmitXorEqOps_maxConst {Bnd : ℕ} (h7 : 7 < Bnd) :
    hEmitXorEqOps.maxConst < Bnd := by
  dsimp only [hEmitXorEqOps]
  rw [hIfZero_maxConst]
  refine max_lt (by simp [HExpr.maxConst]; omega) (max_lt ?_ ?_)
  · exact hPushOp2_maxConst h7 (by simp [HExpr.maxConst]; omega)
      (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
      (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
      (by simp [HExpr.maxConst]; omega)
  · refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · simp only [hAssign_maxConst, HExpr.maxConst]; omega
    · rw [hForRange_maxConst]
      exact max_lt (by simp [HExpr.maxConst]; omega)
        (max_lt (by simp [HExpr.maxConst]; omega)
          (max_lt (by omega) (hEmitXorEqStep_maxConst h7)))
    · exact hPushOp2_maxConst h7 (by simp [HExpr.maxConst]; omega)
        (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
        (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
        (by simp [HExpr.maxConst]; omega)

lemma hEmitXorEqStep_noStoreOut : hEmitXorEqStep.NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hIfZero_noStoreOut _ (hAssign_noStoreOut _ _) (hAssign_noStoreOut _ _)
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · refine hIfZero_noStoreOut _ ?_ ?_ <;>
      refine MemStmt.noStoreOut_mSeqList _ fun u hu => ?_ <;>
      (simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
       rcases hu with rfl | rfl <;> exact hAssign_noStoreOut _ _)
  all_goals exact hPushOp2_noStoreOut _ _ _ _ _ _

lemma hEmitXorEqOps_noStoreOut : hEmitXorEqOps.NoStoreOut = true := by
  refine hIfZero_noStoreOut _ (hPushOp2_noStoreOut _ _ _ _ _ _) ?_
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact hAssign_noStoreOut _ _
  · exact hForRange_noStoreOut _ _ _ _ hEmitXorEqStep_noStoreOut
  · exact hPushOp2_noStoreOut _ _ _ _ _ _

lemma finRange_flatMap_eq_range {α : Type*} (k : ℕ) (f : ℕ → List α) :
    (List.finRange k).flatMap (fun q => f q.val) = (List.range k).flatMap f := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.finRange_succ_last, List.range_succ, List.flatMap_append,
      List.flatMap_map, List.flatMap_singleton, Fin.val_castSucc, Fin.val_last]
    congr 1

def emitXorEqCost (w eBeta : ℕ) : ℕ :=
  eBeta * (2 * pushOpHdrCost w + 132 * w + 2700) + pushOpHdrCost w + 66 * w + 1400

lemma evalMemStmt_hEmitXorEqStep {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 8 ≤ w)
    {eBeta mLow dOff hidOff opsPtr hpLo hp0 q : ℕ} {preOps : List SymOp}
    {wm om : ℕ → ℕ} {rem : ℕ}
    (hEB1 : 1 ≤ eBeta) (hEB_w : eBeta < w - 1) (hq : q < eBeta)
    (hOps250 : 250 ≤ opsPtr) (hDisj : opsPtr + 7 * (preOps.length + 2) ≤ hpLo)
    (hHpLo : hpLo ≤ hp0) (hHpW : hp0 + 8 < 2 ^ w)
    (hOpsHalf : preOps.length + 2 < 2 ^ (w - 1))
    (hHiW : hidOff + eBeta * 2 ^ eBeta < 2 ^ w)
    (hDOffW : dOff + 2 ^ eBeta ≤ 2 ^ w)
    (hwm : ∀ a, wm a < 2 ^ w)
    (hJ : wm dvJ = q) (_hEB : wm dvEBeta = eBeta) (hB0 : wm dvB0 = 2 ^ eBeta)
    (hDB : wm dvTmpB = dOff) (hHC : wm dvTmpC = hidOff) (hMD : wm dvTmpD = mLow)
    (hHE : wm dvTmpE = 2 ^ (eBeta - 1))
    (hOP : wm dvS1OpsPtr = opsPtr) (hOL : wm dvS1OpsLen = preOps.length) (hHp : wm dvHeap = hp0)
    (hPre : SymOpsMem wm opsPtr hpLo hp0 preOps)
    (hrem : 2 * pushOpHdrCost w + 132 * w + 2500 ≤ rem) :
    let half := 2 ^ (eBeta - 1)
    let prev := if q = 0 then dOff else hidOff + (q - 1) * 2 ^ eBeta
    let cur := hidOff + q * 2 ^ eBeta
    let mq := mLow.testBit q
    let newOps : List SymOp :=
      [ .repeatBlock half false 2 [(cur, 1), (prev + if mq then 1 else 0, 2)],
        .repeatBlock half false 2 [(cur + half, 1), (prev + if mq then 0 else 1, 2)] ]
    ∃ wm' rem',
      evalMemStmt w R A u Dc hEmitXorEqStep wm om rem = some (wm', om, rem') ∧
      rem - (2 * pushOpHdrCost w + 132 * w + 2500) ≤ rem' ∧
      wm' dvS1OpsLen = preOps.length + 2 ∧
      wm' dvHeap = hp0 + 8 ∧
      SymOpsMem wm' opsPtr hpLo (hp0 + 8) (preOps ++ newOps) ∧
      (∀ x, 32 ≤ x →
        x ∉ [dvTmpF, dvAux0, dvAux1, dvAux2, dvAux3,
          dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * preOps.length ∨ opsPtr + 7 * (preOps.length + 2) ≤ x) →
        (x < hp0 ∨ hp0 + 8 ≤ x) → wm' x = wm x) := by
  intro half prev cur mq newOps
  have h256 : 256 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hw_lt : w < 2 ^ w := Nat.lt_two_pow_self
  have h2_w : 2 < 2 ^ w := by omega
  have hB0_half : 2 ^ eBeta < 2 ^ (w - 1) := Nat.pow_lt_pow_right (by decide) hEB_w
  have hB0_w : 2 ^ eBeta < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by omega)
  have hB0_ge2 : 2 ≤ 2 ^ eBeta := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hEB1)
  have hhalf_lt : half < 2 ^ eBeta := Nat.pow_lt_pow_right (by decide) (by omega)
  have hhalf_w : half < 2 ^ w := lt_trans hhalf_lt hB0_w
  have hcur_lt : cur + half < 2 ^ w := by
    have hq1 : (q + 1) * 2 ^ eBeta ≤ eBeta * 2 ^ eBeta := Nat.mul_le_mul_right _ (by omega)
    dsimp only [cur]; rw [Nat.succ_mul] at hq1; omega
  have hprev_lt : prev + 1 < 2 ^ w := by
    dsimp only [prev]
    split_ifs with h0
    · omega
    · have hq1 : (q - 1 + 1) * 2 ^ eBeta ≤ eBeta * 2 ^ eBeta :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at hq1; omega
  obtain ⟨wm1a, rem1a, hev1a, hrem1a, hwm1a_lt, hfr1a⟩ :=
    init_ifZero (by omega) h256 (hAssign dvTmpF (eV dvTmpB))
      (hAssign dvTmpF (eAdd (eV dvTmpC) (eMul (eSub (eV dvJ) (eC 1)) (eV dvB0))))
      om rem hwm (init_eV hJ) (by dsimp only [hExprCost]; omega)
  have h1a_C : wm1a dvTmpC = hidOff := (hfr1a dvTmpC (by decide)).trans hHC
  have h1a_J : wm1a dvJ = q := (hfr1a dvJ (by decide)).trans hJ
  have h1a_B0 : wm1a dvB0 = 2 ^ eBeta := (hfr1a dvB0 (by decide)).trans hB0
  have h1a_DB : wm1a dvTmpB = dOff := (hfr1a dvTmpB (by decide)).trans hDB
  obtain ⟨wm1, rem1, hev1, hrem1, hv1_F, hfr1⟩ : ∃ wm1 rem1,
      evalMemStmt w R A u Dc (hIfZero (eV dvJ) (hAssign dvTmpF (eV dvTmpB))
        (hAssign dvTmpF (eAdd (eV dvTmpC) (eMul (eSub (eV dvJ) (eC 1)) (eV dvB0)))))
        wm om rem = some (wm1, om, rem1) ∧
      rem - (66 * w + 350) ≤ rem1 ∧ wm1 dvTmpF = prev ∧
      (∀ x, 32 ≤ x → x ≠ dvTmpF → wm1 x = wm x) := by
    by_cases hq0 : q = 0
    · rw [if_pos hq0] at hev1a
      obtain ⟨w1, r1, he1, hr1, hvF, hfw1⟩ := init_assign (by omega) h256 dvTmpF om rem1a hwm1a_lt
        (init_eV h1a_DB) (by dsimp only [hExprCost] at hrem1a ⊢; omega)
      refine ⟨w1, r1, hev1a.trans he1, by dsimp only [hExprCost] at hrem1a hr1 ⊢; omega,
        by simpa [prev, hq0] using hvF, fun x hx hne => (hfw1 x hx hne).trans (hfr1a x hx)⟩
    · rw [if_neg hq0] at hev1a
      have hqm1 : hidOff + (q - 1) * 2 ^ eBeta < 2 ^ w := by
        dsimp only [prev] at hprev_lt; rw [if_neg hq0] at hprev_lt; omega
      have heAdd : evalHExpr w R A Dc wm1a
          (eAdd (eV dvTmpC) (eMul (eSub (eV dvJ) (eC 1)) (eV dvB0))) =
          some (hidOff + (q - 1) * 2 ^ eBeta) :=
        evalHExpr_add (init_eV h1a_C)
          (evalHExpr_mul (evalHExpr_sub (init_eV h1a_J) (init_eC (by omega))
            (by omega) (by omega) (by omega)) (init_eV h1a_B0) (by omega) hB0_half) hqm1
      obtain ⟨w1, r1, he1, hr1, hvF, hfw1⟩ := init_assign (by omega) h256 dvTmpF om rem1a hwm1a_lt
        heAdd (by dsimp only [hExprCost] at hrem1a ⊢; omega)
      refine ⟨w1, r1, hev1a.trans he1, by dsimp only [hExprCost] at hrem1a hr1 ⊢; omega,
        by simpa [prev, hq0] using hvF, fun x hx hne => (hfw1 x hx hne).trans (hfr1a x hx)⟩
  have hwm1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm1 om rem1 hev1 hwm).2
  have h1_C : wm1 dvTmpC = hidOff := (hfr1 dvTmpC (by decide) (by decide)).trans hHC
  have h1_J : wm1 dvJ = q := (hfr1 dvJ (by decide) (by decide)).trans hJ
  have h1_B0 : wm1 dvB0 = 2 ^ eBeta := (hfr1 dvB0 (by decide) (by decide)).trans hB0
  have he2 : evalHExpr w R A Dc wm1 (eAdd (eV dvTmpC) (eMul (eV dvJ) (eV dvB0))) = some cur :=
    evalHExpr_add (init_eV h1_C)
      (evalHExpr_mul (init_eV h1_J) (init_eV h1_B0) (by dsimp only [cur] at hcur_lt; omega)
        hB0_half) (by dsimp only [cur] at hcur_lt; omega)
  obtain ⟨wm2, rem2, hev2, hrem2, hv2_A0, hfr2⟩ :=
    init_assign (by omega) h256 dvAux0 om rem1 hwm1_lt
      he2 (by dsimp only [hExprCost]; omega)
  have hwm2_lt := (evalMemStmt_props w R A u Dc (by omega) rem1 _ wm1 om wm2 om rem2 hev2
    hwm1_lt).2
  have h2_MD : wm2 dvTmpD = mLow :=
    (hfr2 dvTmpD (by decide) (by decide)).trans ((hfr1 dvTmpD (by decide) (by decide)).trans hMD)
  have h2_J : wm2 dvJ = q := (hfr2 dvJ (by decide) (by decide)).trans h1_J
  have hbit_val : (mLow >>> q) &&& 1 = if mq then 1 else 0 := by
    rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
    have hmq : mq = decide ((mLow / 2 ^ q) % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
    by_cases hmod : (mLow / 2 ^ q) % 2 = 1
    · simp [hmq, hmod]
    · have : (mLow / 2 ^ q) % 2 = 0 := by omega
      simp [hmq, this]
  have he3 : evalHExpr w R A Dc wm2 (eAnd (eShr (eV dvTmpD) (eV dvJ)) (eC 1)) =
      some (if mq then 1 else 0) := by
    rw [← hbit_val]
    exact evalHExpr_band (evalHExpr_shr (init_eV h2_MD) (init_eV h2_J)
      (by omega) (hMD ▸ hwm dvTmpD)) (init_eC (by omega))
  obtain ⟨wm3, rem3, hev3, hrem3, hv3_A1, hfr3⟩ :=
    init_assign (by omega) h256 dvAux1 om rem2 hwm2_lt
      he3 (by dsimp only [hExprCost] at hrem2 ⊢; omega)
  have hwm3_lt := (evalMemStmt_props w R A u Dc (by omega) rem2 _ wm2 om wm3 om rem3 hev3
    hwm2_lt).2
  have hkeep3 : ∀ x, 32 ≤ x → x ∉ [dvTmpF, dvAux0, dvAux1] → wm3 x = wm x := fun x hx hnot =>
    (hfr3 x hx (fun h => hnot (by simp [h]))).trans
      ((hfr2 x hx (fun h => hnot (by simp [h]))).trans (hfr1 x hx (fun h => hnot (by simp [h]))))
  have h3_TF : wm3 dvTmpF = prev :=
    (hfr3 dvTmpF (by decide) (by decide)).trans ((hfr2 dvTmpF (by decide) (by decide)).trans hv1_F)
  obtain ⟨wm4a, rem4a, hev4a, hrem4a, hwm4a_lt, hfr4a⟩ :=
    init_ifZero (by omega) h256
      (mSeqList [ hAssign dvAux2 (eV dvTmpF), hAssign dvAux3 (eAdd (eV dvTmpF) (eC 1)) ])
      (mSeqList [ hAssign dvAux2 (eAdd (eV dvTmpF) (eC 1)), hAssign dvAux3 (eV dvTmpF) ])
      om rem3 hwm3_lt (init_eV hv3_A1) (by dsimp only [hExprCost] at hrem2 hrem3 ⊢; omega)
  have h4a_TF : wm4a dvTmpF = prev := (hfr4a dvTmpF (by decide)).trans h3_TF
  obtain ⟨wm4, rem4, hev4, hrem4, hv4_A2, hv4_A3, hfr4⟩ : ∃ wm4 rem4,
      evalMemStmt w R A u Dc (hIfZero (eV dvAux1)
        (mSeqList [ hAssign dvAux2 (eV dvTmpF), hAssign dvAux3 (eAdd (eV dvTmpF) (eC 1)) ])
        (mSeqList [ hAssign dvAux2 (eAdd (eV dvTmpF) (eC 1)), hAssign dvAux3 (eV dvTmpF) ]))
        wm3 om rem3 = some (wm4, om, rem4) ∧
      rem3 - 260 ≤ rem4 ∧
      wm4 dvAux2 = prev + (if mq then 1 else 0) ∧
      wm4 dvAux3 = prev + (if mq then 0 else 1) ∧
      (∀ x, 32 ≤ x → x ∉ [dvAux2, dvAux3] → wm4 x = wm3 x) := by
    cases hmq : mq <;>
      simp only [hmq, Bool.false_eq_true, ↓reduceIte, Nat.one_ne_zero, Nat.add_zero] at hev4a ⊢
    · obtain ⟨w4x, r4x, hex, hrx, hvA2, hfx⟩ :=
        init_assign (by omega) h256 dvAux2 om rem4a hwm4a_lt
          (init_eV h4a_TF) (by dsimp only [hExprCost] at hrem2 hrem3 hrem4a ⊢; omega)
      have hw4x_lt := (evalMemStmt_props w R A u Dc (by omega) rem4a _ wm4a om w4x om r4x hex
        hwm4a_lt).2
      have hx_TF : w4x dvTmpF = prev := (hfx dvTmpF (by decide) (by decide)).trans h4a_TF
      obtain ⟨w4y, r4y, hey, hry, hvA3, hfy⟩ := init_assign (by omega) h256 dvAux3 om r4x hw4x_lt
        (evalHExpr_add (init_eV hx_TF) (init_eC (by omega)) hprev_lt)
        (by dsimp only [hExprCost] at hrem2 hrem3 hrem4a hrx ⊢; omega)
      have hseq := hMemStmt_seq_eq (by omega) hwm4a_lt hex hey
      refine ⟨w4y, r4y, hev4a.trans hseq, by
          dsimp only [hExprCost] at hrem4a hrx hry
          exact Nat.sub_le_iff_le_add.mpr (by linarith only [hrem4a, hrx, hry]),
        (hfy dvAux2 (by decide) (by decide)).trans hvA2, hvA3, fun x hx hnot =>
          (hfy x hx (fun h => hnot (by simp [h]))).trans
            ((hfx x hx (fun h => hnot (by simp [h]))).trans (hfr4a x hx))⟩
    · obtain ⟨w4x, r4x, hex, hrx, hvA2, hfx⟩ :=
        init_assign (by omega) h256 dvAux2 om rem4a hwm4a_lt
          (evalHExpr_add (init_eV h4a_TF) (init_eC (by omega)) hprev_lt)
          (by dsimp only [hExprCost] at hrem2 hrem3 hrem4a ⊢; omega)
      have hw4x_lt := (evalMemStmt_props w R A u Dc (by omega) rem4a _ wm4a om w4x om r4x hex
        hwm4a_lt).2
      have hx_TF : w4x dvTmpF = prev := (hfx dvTmpF (by decide) (by decide)).trans h4a_TF
      obtain ⟨w4y, r4y, hey, hry, hvA3, hfy⟩ := init_assign (by omega) h256 dvAux3 om r4x hw4x_lt
        (init_eV hx_TF) (by dsimp only [hExprCost] at hrem2 hrem3 hrem4a hrx ⊢; omega)
      have hseq := hMemStmt_seq_eq (by omega) hwm4a_lt hex hey
      refine ⟨w4y, r4y, hev4a.trans hseq, by
          dsimp only [hExprCost] at hrem4a hrx hry
          exact Nat.sub_le_iff_le_add.mpr (by linarith only [hrem4a, hrx, hry]),
        (hfy dvAux2 (by decide) (by decide)).trans hvA2, hvA3, fun x hx hnot =>
          (hfy x hx (fun h => hnot (by simp [h]))).trans
            ((hfx x hx (fun h => hnot (by simp [h]))).trans (hfr4a x hx))⟩
  have hwm4_lt := (evalMemStmt_props w R A u Dc (by omega) rem3 _ wm3 om wm4 om rem4 hev4
    hwm3_lt).2
  have hkeep4 : ∀ x, 32 ≤ x → x ∉ [dvTmpF, dvAux0, dvAux1, dvAux2, dvAux3] →
      wm4 x = wm x := fun x hx hnot =>
    (hfr4 x hx (init_not_mem_sub hnot)).trans (hkeep3 x hx (init_not_mem_sub hnot))
  have h4_OP : wm4 dvS1OpsPtr = opsPtr := (hkeep4 dvS1OpsPtr (by decide) (by decide)).trans hOP
  have h4_OL : wm4 dvS1OpsLen = preOps.length := (hkeep4 dvS1OpsLen (by decide) (by decide)).trans
    hOL
  have h4_Hp : wm4 dvHeap = hp0 := (hkeep4 dvHeap (by decide) (by decide)).trans hHp
  have h4_Pre : SymOpsMem wm4 opsPtr hpLo hp0 preOps :=
    symOpsMem_frame hPre
      (fun x hx1 _ => hkeep4 x (by omega) (init_not_mem (B := 250) (by decide) (by omega)))
      (fun x hx1 _ => hkeep4 x (by omega) (init_not_mem (B := 250) (by decide) (by omega)))
  have h4_TE : wm4 dvTmpE = half := (hkeep4 dvTmpE (by decide) (by decide)).trans hHE
  have h4_A0 : wm4 dvAux0 = cur :=
    (hfr4 dvAux0 (by decide) (by decide)).trans ((hfr3 dvAux0 (by decide) (by decide)).trans hv2_A0)
  have h4_A3 : wm4 dvAux3 = prev + (if mq then 0 else 1) := hv4_A3
  obtain ⟨wm5, rem5, hev5, hrem5, h5_ol, h5_hp, h5_sym, hfr5⟩ :=
    evalMemStmt_hPushOp2_symOp (om := om) (rem := rem4)
      (cE := eV dvTmpE) (tE := eC 2) (o0E := eV dvAux0) (s0E := eC 1)
      (o1E := eV dvAux2) (s1E := eC 2)
      (by omega) (by omega) (by omega) hHpLo (by omega) (by omega)
      hwm4_lt h4_OP h4_OL h4_Hp h4_Pre
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (init_dv h256) trivial (init_dv h256) trivial (init_dv h256) trivial
      (fun m' hm' => ⟨trivial, init_eV ((hm' dvTmpE (by decide) (by decide)
        (Or.inl (by dsimp [dvTmpE]; omega)) (Or.inl (by dsimp [dvTmpE]; omega))).trans h4_TE)⟩)
      (fun _ _ => ⟨trivial, init_eC h2_w⟩)
      (fun m' hm' => ⟨trivial, init_eV ((hm' dvAux0 (by decide) (by decide)
        (Or.inl (by dsimp [dvAux0]; omega)) (Or.inl (by dsimp [dvAux0]; omega))).trans h4_A0)⟩)
      (fun _ _ => ⟨trivial, init_eC (by omega)⟩)
      (fun m' hm' => ⟨trivial, init_eV ((hm' dvAux2 (by decide) (by decide)
        (Or.inl (by dsimp [dvAux2]; omega)) (Or.inl (by dsimp [dvAux2]; omega))).trans hv4_A2)⟩)
      (fun _ _ => ⟨trivial, init_eC h2_w⟩) hhalf_w h2_w
      (by dsimp only [hExprCost] at hrem2 hrem3 ⊢; omega)
  have hwm5_lt := (evalMemStmt_props w R A u Dc (by omega) rem4 _ wm4 om wm5 om rem5 hev5
    hwm4_lt).2
  have h5_OP : wm5 dvS1OpsPtr = opsPtr := (hfr5 dvS1OpsPtr (by decide) (by decide)
    (Or.inl (by dsimp [dvS1OpsPtr]; omega)) (Or.inl (by dsimp [dvS1OpsPtr]; omega))).trans h4_OP
  have h5_TE : wm5 dvTmpE = half := (hfr5 dvTmpE (by decide) (by decide)
    (Or.inl (by dsimp [dvTmpE]; omega)) (Or.inl (by dsimp [dvTmpE]; omega))).trans h4_TE
  have h5_A0 : wm5 dvAux0 = cur := (hfr5 dvAux0 (by decide) (by decide)
    (Or.inl (by dsimp [dvAux0]; omega)) (Or.inl (by dsimp [dvAux0]; omega))).trans h4_A0
  have h5_A3 : wm5 dvAux3 = prev + (if mq then 0 else 1) := (hfr5 dvAux3 (by decide) (by decide)
    (Or.inl (by dsimp [dvAux3]; omega)) (Or.inl (by dsimp [dvAux3]; omega))).trans h4_A3
  obtain ⟨wm6, rem6, hev6, hrem6, h6_ol, h6_hp, h6_sym, hfr6⟩ :=
    evalMemStmt_hPushOp2_symOp (om := om) (rem := rem5)
      (cE := eV dvTmpE) (tE := eC 2) (o0E := eAdd (eV dvAux0) (eV dvTmpE)) (s0E := eC 1)
      (o1E := eV dvAux3) (s1E := eC 2)
      (by omega) (by omega) (by simp only [List.length_append, List.length_singleton]; omega)
      (by omega) (by omega) (by simp only [List.length_append, List.length_singleton]; omega)
      hwm5_lt h5_OP (by rw [List.length_append, List.length_singleton]; exact h5_ol) h5_hp h5_sym
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (init_dv h256) trivial ⟨init_dv h256, init_dv h256⟩ trivial (init_dv h256) trivial
      (fun m' hm' => ⟨trivial, init_eV ((hm' dvTmpE (by decide) (by decide)
        (Or.inl (by dsimp [dvTmpE]; omega)) (Or.inl (by dsimp [dvTmpE]; omega))).trans h5_TE)⟩)
      (fun _ _ => ⟨trivial, init_eC h2_w⟩)
      (fun m' hm' => ⟨⟨trivial, trivial⟩, evalHExpr_add
        (init_eV ((hm' dvAux0 (by decide) (by decide)
          (Or.inl (by dsimp [dvAux0]; omega)) (Or.inl (by dsimp [dvAux0]; omega))).trans h5_A0))
        (init_eV ((hm' dvTmpE (by decide) (by decide)
          (Or.inl (by dsimp [dvTmpE]; omega)) (Or.inl (by dsimp [dvTmpE]; omega))).trans h5_TE))
        hcur_lt⟩)
      (fun _ _ => ⟨trivial, init_eC (by omega)⟩)
      (fun m' hm' => ⟨trivial, init_eV ((hm' dvAux3 (by decide) (by decide)
        (Or.inl (by dsimp [dvAux3]; omega)) (Or.inl (by dsimp [dvAux3]; omega))).trans h5_A3)⟩)
      (fun _ _ => ⟨trivial, init_eC h2_w⟩) hhalf_w h2_w
      (by dsimp only [hExprCost] at hrem2 hrem3 hrem5 ⊢; omega)
  have h56 := hMemStmt_seq_eq (by omega) hwm4_lt hev5 hev6
  have h46 := hMemStmt_seq_eq (by omega) hwm3_lt hev4 h56
  have h36 := hMemStmt_seq_eq (by omega) hwm2_lt hev3 h46
  have h26 := hMemStmt_seq_eq (by omega) hwm1_lt hev2 h36
  have hevAll := hMemStmt_seq_eq (by omega) hwm hev1 h26
  refine ⟨wm6, rem6, hevAll,
    by dsimp only [hExprCost] at hrem2 hrem3 hrem5 hrem6
       rw [Nat.sub_le_iff_le_add] at hrem1 hrem4 hrem5 hrem6 ⊢
       linarith only [hrem1, hrem2, hrem3, hrem4, hrem5, hrem6],
    by simp only [List.length_append, List.length_singleton] at h6_ol; omega,
    by omega, by simpa [newOps, List.append_assoc, Nat.add_assoc] using h6_sym,
    fun x hx hnot hdo hdh => ?_⟩
  have hnotA : x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] := init_not_mem_sub hnot
  have hnotB : x ∉ [dvTmpF, dvAux0, dvAux1, dvAux2, dvAux3] := init_not_mem_sub hnot
  exact (hfr6 x hx hnotA (by simp only [List.length_append, List.length_singleton]; omega)
    (by omega)).trans ((hfr5 x hx hnotA (by omega) (by omega)).trans (hkeep4 x hx hnotB))

lemma evalMemStmt_hEmitXorEqOps {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 8 ≤ w)
    {eBeta mLow sOff dOff hidOff opsPtr hpLo hp0 : ℕ} {preOps : List SymOp}
    {wm om : ℕ → ℕ} {rem : ℕ}
    (hEB_w : eBeta < w - 1)
    (hOps250 : 250 ≤ opsPtr)
    (hEnd_ops : opsPtr + 7 * (preOps.length + (if eBeta = 0 then 1 else 2 * eBeta + 1)) ≤ hpLo)
    (hHpLo : hpLo ≤ hp0)
    (_hSOffW : sOff + 2 ^ eBeta ≤ 2 ^ w) (hDOffW : dOff + 2 ^ eBeta ≤ 2 ^ w)
    (hHiW : hidOff + eBeta * 2 ^ eBeta < 2 ^ w)
    (hHpW : hp0 + (if eBeta = 0 then 4 else 8 * eBeta + 4) < 2 ^ w)
    (hOpsHalf : preOps.length + (if eBeta = 0 then 1 else 2 * eBeta + 1) < 2 ^ (w - 1))
    (hwm : ∀ a, wm a < 2 ^ w)
    (hEB : wm dvEBeta = eBeta) (hB0 : wm dvB0 = 2 ^ eBeta)
    (hSA : wm dvTmpA = sOff) (hDB : wm dvTmpB = dOff) (hHC : wm dvTmpC = hidOff)
    (hMD : wm dvTmpD = mLow)
    (hOP : wm dvS1OpsPtr = opsPtr) (hOL : wm dvS1OpsLen = preOps.length) (hHp : wm dvHeap = hp0)
    (hPre : SymOpsMem wm opsPtr hpLo hp0 preOps)
    (hrem : emitXorEqCost w eBeta ≤ rem) :
    let hpDelta := if eBeta = 0 then 4 else 8 * eBeta + 4
    ∃ wm' rem',
      evalMemStmt w R A u Dc hEmitXorEqOps wm om rem = some (wm', om, rem') ∧
      rem - emitXorEqCost w eBeta ≤ rem' ∧
      wm' dvS1OpsLen = preOps.length + (xorEqOps eBeta mLow sOff dOff hidOff).length ∧
      wm' dvHeap = hp0 + hpDelta ∧
      SymOpsMem wm' opsPtr hpLo (hp0 + hpDelta)
        (preOps ++ xorEqOps eBeta mLow sOff dOff hidOff) ∧
      (∀ x, 32 ≤ x →
        x ∉ [dvTmpE, dvTmpF, dvAux0, dvAux1, dvAux2, dvAux3, dvJ, dvJBnd,
          dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * preOps.length ∨
          opsPtr + 7 * (preOps.length + (if eBeta = 0 then 1 else 2 * eBeta + 1)) ≤ x) →
        (x < hp0 ∨ hp0 + hpDelta ≤ x) → wm' x = wm x) := by
  intro hpDelta
  have h256 : 256 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hw_lt : w < 2 ^ w := Nat.lt_two_pow_self
  have h2_w : 2 < 2 ^ w := by omega
  have hB0_half : 2 ^ eBeta < 2 ^ (w - 1) := Nat.pow_lt_pow_right (by decide) hEB_w
  have hB0_w : 2 ^ eBeta < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨wm0, rem0, hev0, hrem0, hwm0_lt, hfr0⟩ :=
    init_ifZero (by omega) h256
      (hPushOp2 (eC 1) (eC 2) (eV dvTmpA) (eC 1) (eV dvTmpB) (eC 1))
      (mSeqList
        [ hAssign dvTmpE (eShr (eV dvB0) (eC 1)),
          hForRange dvJ dvJBnd (eC 0) (eV dvEBeta) hEmitXorEqStep,
          hPushOp2 (eV dvB0) (eC 2) (eV dvTmpA) (eC 1)
            (eAdd (eV dvTmpC) (eMul (eSub (eV dvEBeta) (eC 1)) (eV dvB0))) (eC 1) ])
      om rem hwm (init_eV hEB) (by dsimp only [hExprCost, emitXorEqCost] at hrem ⊢; omega)
  have h0_OP : wm0 dvS1OpsPtr = opsPtr := (hfr0 dvS1OpsPtr (by decide)).trans hOP
  have h0_OL : wm0 dvS1OpsLen = preOps.length := (hfr0 dvS1OpsLen (by decide)).trans hOL
  have h0_Hp : wm0 dvHeap = hp0 := (hfr0 dvHeap (by decide)).trans hHp
  have h0_SA : wm0 dvTmpA = sOff := (hfr0 dvTmpA (by decide)).trans hSA
  have h0_DB : wm0 dvTmpB = dOff := (hfr0 dvTmpB (by decide)).trans hDB
  have h0_Pre : SymOpsMem wm0 opsPtr hpLo hp0 preOps :=
    symOpsMem_frame hPre (fun x hx1 _ => hfr0 x (by omega)) (fun x hx1 _ => hfr0 x (by omega))
  by_cases hEB0 : eBeta = 0
  · subst hEB0
    simp only [↓reduceIte] at hev0 hEnd_ops hHpW hOpsHalf
    obtain ⟨wm1, rem1, hev1, hrem1, hol1, hhp1, hsym1, hfr1⟩ :=
      evalMemStmt_hPushOp2_symOp (om := om) (rem := rem0)
        (cE := eC 1) (tE := eC 2) (o0E := eV dvTmpA) (s0E := eC 1)
        (o1E := eV dvTmpB) (s1E := eC 1)
        (by omega) (by omega) hEnd_ops hHpLo hHpW (by omega)
        hwm0_lt h0_OP h0_OL h0_Hp h0_Pre
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        trivial trivial (init_dv h256) trivial (init_dv h256) trivial
        (fun _ _ => ⟨trivial, init_eC (by omega)⟩)
        (fun _ _ => ⟨trivial, init_eC h2_w⟩)
        (fun m' hm' => ⟨trivial, init_eV ((hm' dvTmpA (by decide) (by decide)
          (Or.inl (by dsimp [dvTmpA]; omega)) (Or.inl (by dsimp [dvTmpA]; omega))).trans h0_SA)⟩)
        (fun _ _ => ⟨trivial, init_eC (by omega)⟩)
        (fun m' hm' => ⟨trivial, init_eV ((hm' dvTmpB (by decide) (by decide)
          (Or.inl (by dsimp [dvTmpB]; omega)) (Or.inl (by dsimp [dvTmpB]; omega))).trans h0_DB)⟩)
        (fun _ _ => ⟨trivial, init_eC (by omega)⟩) (by omega) h2_w
        (by dsimp only [hExprCost, emitXorEqCost] at hrem hrem0 ⊢; omega)
    have hxor0 : xorEqOps 0 mLow sOff dOff hidOff =
        [.repeatBlock 1 false 2 [(sOff, 1), (dOff, 1)]] := by simp [xorEqOps]
    refine ⟨wm1, rem1, hev0.trans hev1,
      by simp only [hExprCost, emitXorEqCost, Nat.zero_mul, Nat.zero_add] at hrem0 hrem1 ⊢
         rw [Nat.sub_le_iff_le_add] at hrem1 ⊢
         linarith only [hrem0, hrem1],
      by rw [hxor0, hol1]; simp, hhp1, by rw [hxor0]; exact hsym1, fun x hx hnot hdo hdh => ?_⟩
    have hnotA : x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] := init_not_mem_sub hnot
    simp only [hpDelta, ↓reduceIte] at hdo hdh
    exact (hfr1 x hx hnotA (by omega) (by omega)).trans (hfr0 x hx)
  · have hEB1 : 1 ≤ eBeta := Nat.pos_of_ne_zero hEB0
    simp only [if_neg hEB0] at hev0 hEnd_ops hHpW hOpsHalf
    have h0_EB : wm0 dvEBeta = eBeta := (hfr0 dvEBeta (by decide)).trans hEB
    have h0_B0 : wm0 dvB0 = 2 ^ eBeta := (hfr0 dvB0 (by decide)).trans hB0
    have heShr : evalHExpr w R A Dc wm0 (eShr (eV dvB0) (eC 1)) = some (2 ^ (eBeta - 1)) := by
      rw [evalHExpr_shr (init_eV h0_B0) (init_eC (by omega)) (by omega) hB0_w,
        Nat.shiftRight_eq_div_pow, pow_one, show 2 ^ eBeta = 2 ^ (eBeta - 1) * 2 by
          rw [← pow_succ, show eBeta - 1 + 1 = eBeta by omega],
        Nat.mul_div_cancel _ (by omega)]
    obtain ⟨wm1, rem1, hev1, hrem1, hv1_TE, hfr1⟩ :=
      init_assign (by omega) h256 dvTmpE om rem0 hwm0_lt
        heShr (by dsimp only [hExprCost, emitXorEqCost] at hrem hrem0 ⊢; omega)
    have hwm1_lt := (evalMemStmt_props w R A u Dc (by omega) rem0 _ wm0 om wm1 om rem1 hev1
      hwm0_lt).2
    let stageOps : ℕ → List SymOp := fun k =>
      (List.range k).flatMap fun q =>
        let half := 2 ^ (eBeta - 1)
        let prev := if q = 0 then dOff else hidOff + (q - 1) * 2 ^ eBeta
        let cur := hidOff + q * 2 ^ eBeta
        let mq := mLow.testBit q
        [ .repeatBlock half false 2 [(cur, 1), (prev + if mq then 1 else 0, 2)],
          .repeatBlock half false 2 [(cur + half, 1), (prev + if mq then 0 else 1, 2)] ]
    have hst_len : ∀ k, (stageOps k).length = 2 * k := fun k => by
      induction k with
      | zero => simp [stageOps]
      | succ k ih =>
        simp only [stageOps, List.range_succ, List.flatMap_append, List.flatMap_singleton,
          List.length_append, List.length_cons, List.length_nil] at ih ⊢
        omega
    let Inv : ℕ → (ℕ → ℕ) → Prop := fun n w' =>
      n ≤ eBeta ∧ w' dvJBnd = eBeta ∧ w' dvJ = eBeta - n ∧
      w' dvEBeta = eBeta ∧ w' dvB0 = 2 ^ eBeta ∧
      w' dvTmpA = sOff ∧ w' dvTmpB = dOff ∧ w' dvTmpC = hidOff ∧ w' dvTmpD = mLow ∧
      w' dvTmpE = 2 ^ (eBeta - 1) ∧ w' dvS1OpsPtr = opsPtr ∧
      w' dvS1OpsLen = preOps.length + 2 * (eBeta - n) ∧
      w' dvHeap = hp0 + 8 * (eBeta - n) ∧
      SymOpsMem w' opsPtr hpLo (hp0 + 8 * (eBeta - n)) (preOps ++ stageOps (eBeta - n)) ∧
      (∀ x, 32 ≤ x →
        x ∉ [dvTmpE, dvTmpF, dvAux0, dvAux1, dvAux2, dvAux3, dvJ, dvJBnd,
          dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] →
        (x < opsPtr + 7 * preOps.length ∨ opsPtr + 7 * (preOps.length + 2 * (eBeta - n)) ≤ x) →
        (x < hp0 ∨ hp0 + 8 * (eBeta - n) ≤ x) → w' x = wm x)
    have hInv_fr : ∀ n w1 w2, (∀ x, 32 ≤ x → w1 x = w2 x) → Inv n w1 → Inv n w2 := by
      intro n w1 w2 heq ⟨hn, hjb, hj, heb, hb0, ha, hb, hc, hd, he, hop, hol, hhp, hsym, hfr⟩
      refine ⟨hn, (heq dvJBnd (by decide)).symm.trans hjb, (heq dvJ (by decide)).symm.trans hj,
        (heq dvEBeta (by decide)).symm.trans heb, (heq dvB0 (by decide)).symm.trans hb0,
        (heq dvTmpA (by decide)).symm.trans ha, (heq dvTmpB (by decide)).symm.trans hb,
        (heq dvTmpC (by decide)).symm.trans hc, (heq dvTmpD (by decide)).symm.trans hd,
        (heq dvTmpE (by decide)).symm.trans he, (heq dvS1OpsPtr (by decide)).symm.trans hop,
        (heq dvS1OpsLen (by decide)).symm.trans hol, (heq dvHeap (by decide)).symm.trans hhp,
        symOpsMem_frame hsym (fun x hx1 _ => (heq x (by omega)).symm)
          (fun x hx1 _ => (heq x (by omega)).symm),
        fun x hx hnot hdo hdh => (heq x hx).symm.trans (hfr x hx hnot hdo hdh)⟩
    have hInv_init : ∀ w2, (∀ a, 32 ≤ a → w2 a =
        Function.update (Function.update wm1 dvJ 0) dvJBnd eBeta a) →
        Inv (eBeta - 0) w2 := by
      intro w2 hw2
      rw [Nat.sub_zero]
      have h1k : ∀ x, 32 ≤ x → x ≠ dvTmpE → wm1 x = wm x := fun x hx hne =>
        (hfr1 x hx hne).trans (hfr0 x hx)
      have h2_ge : ∀ x, 250 ≤ x → w2 x = wm x := fun x hx => by
        rw [hw2 x (by omega), Function.update_of_ne (by dsimp [dvJBnd]; omega),
          Function.update_of_ne (by dsimp [dvJ]; omega)]
        exact h1k x (by omega) (by dsimp [dvTmpE]; omega)
      refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hw2 dvJBnd (by decide), Function.update_self]
      · rw [hw2 dvJ (by decide), Function.update_of_ne (by decide), Function.update_self,
          Nat.sub_self]
      · rw [hw2 dvEBeta (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), h1k dvEBeta (by decide) (by decide), hEB]
      · rw [hw2 dvB0 (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), h1k dvB0 (by decide) (by decide), hB0]
      · rw [hw2 dvTmpA (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), h1k dvTmpA (by decide) (by decide), hSA]
      · rw [hw2 dvTmpB (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), h1k dvTmpB (by decide) (by decide), hDB]
      · rw [hw2 dvTmpC (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), h1k dvTmpC (by decide) (by decide), hHC]
      · rw [hw2 dvTmpD (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), h1k dvTmpD (by decide) (by decide), hMD]
      · rw [hw2 dvTmpE (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), hv1_TE]
      · rw [hw2 dvS1OpsPtr (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), h1k dvS1OpsPtr (by decide) (by decide), hOP]
      · rw [hw2 dvS1OpsLen (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), h1k dvS1OpsLen (by decide) (by decide), hOL,
          Nat.sub_self, Nat.mul_zero, Nat.add_zero]
      · rw [hw2 dvHeap (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), h1k dvHeap (by decide) (by decide), hHp,
          Nat.sub_self, Nat.mul_zero, Nat.add_zero]
      · rw [Nat.sub_self, Nat.mul_zero, Nat.add_zero]
        simp only [stageOps, List.range_zero, List.flatMap_nil, List.append_nil]
        exact symOpsMem_frame hPre (fun x hx1 _ => h2_ge x (by omega))
          (fun x hx1 _ => h2_ge x (by omega))
      · intro x hx hnot _ _
        rw [hw2 x hx, Function.update_of_ne (fun h => hnot (by simp [h])),
          Function.update_of_ne (fun h => hnot (by simp [h]))]
        exact h1k x hx (fun h => hnot (by simp [h]))
    have hInv_lo : ∀ n w', Inv n w' → w' dvJBnd = eBeta ∧ w' dvJ = eBeta - n ∧
        (0 < n → w' dvJ < eBeta) := fun n w' ⟨_, hjb, hj, _⟩ => ⟨hjb, hj, fun h0 => by omega⟩
    let stepC := 2 * pushOpHdrCost w + 132 * w + 2500
    have hStep : ∀ n w' o' rem', 0 < n → Inv n w' → (∀ a, w' a < 2 ^ w) →
        stepC ≤ rem' →
        ∃ wm' om' rm',
          evalMemStmt w R A u Dc hEmitXorEqStep w' o' rem' = some (wm', om', rm') ∧
          rem' - stepC ≤ rm' ∧
          wm' dvJ = w' dvJ ∧ wm' dvJBnd = w' dvJBnd ∧
          Inv (n - 1) (Function.update wm' dvJ (w' dvJ + 1)) := by
      intro n w' o' rem' hn0 ⟨hn, hjb, hj, heb, hb0, ha, hb, hc, hd, he, hop, hol, hhp, hsym,
          hfr⟩ hw'lt hrem'
      let k := eBeta - n
      have hk_lt : k < eBeta := by dsimp only [k]; omega
      obtain ⟨w3, r3, he3, hr3, h3_ol, h3_hp, h3_sym, hfr3⟩ :=
        evalMemStmt_hEmitXorEqStep (om := o') hw hEB1 hEB_w hk_lt hOps250
          (by rw [List.length_append, hst_len]; omega) (by omega) (by omega)
          (by rw [List.length_append, hst_len]; omega) hHiW hDOffW hw'lt hj heb hb0 hb hc hd he
          hop (by rw [List.length_append, hst_len]; exact hol) hhp hsym hrem'
      have hk1 : eBeta - (n - 1) = k + 1 := by dsimp only [k]; omega
      have hsc : ∀ s, 32 ≤ s → s < 250 →
          s ∉ [dvTmpF, dvAux0, dvAux1, dvAux2, dvAux3,
            dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] → w3 s = w' s :=
        fun s h1 h2 hns => hfr3 s h1 hns (Or.inl (by omega)) (Or.inl (by omega))
      refine ⟨w3, o', r3, he3, hr3,
        hsc dvJ (by decide) (by decide) (by decide),
        hsc dvJBnd (by decide) (by decide) (by decide),
        by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Function.update_of_ne (by decide)]
        exact (hsc dvJBnd (by decide) (by decide) (by decide)).trans hjb
      · rw [Function.update_self, hj, hk1]
      · rw [Function.update_of_ne (by decide)]
        exact (hsc dvEBeta (by decide) (by decide) (by decide)).trans heb
      · rw [Function.update_of_ne (by decide)]
        exact (hsc dvB0 (by decide) (by decide) (by decide)).trans hb0
      · rw [Function.update_of_ne (by decide)]
        exact (hsc dvTmpA (by decide) (by decide) (by decide)).trans ha
      · rw [Function.update_of_ne (by decide)]
        exact (hsc dvTmpB (by decide) (by decide) (by decide)).trans hb
      · rw [Function.update_of_ne (by decide)]
        exact (hsc dvTmpC (by decide) (by decide) (by decide)).trans hc
      · rw [Function.update_of_ne (by decide)]
        exact (hsc dvTmpD (by decide) (by decide) (by decide)).trans hd
      · rw [Function.update_of_ne (by decide)]
        exact (hsc dvTmpE (by decide) (by decide) (by decide)).trans he
      · rw [Function.update_of_ne (by decide)]
        exact (hsc dvS1OpsPtr (by decide) (by decide) (by decide)).trans hop
      · rw [Function.update_of_ne (by decide), h3_ol, List.length_append, hst_len, hk1]; omega
      · rw [Function.update_of_ne (by decide), h3_hp, hk1]; ring
      · rw [hk1, show hp0 + 8 * (k + 1) = hp0 + 8 * k + 8 by ring]
        refine symOpsMem_frame ?_
          (fun x hx1 _ => Function.update_of_ne (by dsimp [dvJ]; omega) _ _)
          (fun x hx1 _ => Function.update_of_ne (by dsimp [dvJ]; omega) _ _)
        have hst1 : stageOps (k + 1) = stageOps k ++
            [ .repeatBlock (2 ^ (eBeta - 1)) false 2
                [(hidOff + k * 2 ^ eBeta, 1),
                 ((if k = 0 then dOff else hidOff + (k - 1) * 2 ^ eBeta) +
                  if mLow.testBit k then 1 else 0, 2)],
              .repeatBlock (2 ^ (eBeta - 1)) false 2
                [(hidOff + k * 2 ^ eBeta + 2 ^ (eBeta - 1), 1),
                 ((if k = 0 then dOff else hidOff + (k - 1) * 2 ^ eBeta) +
                  if mLow.testBit k then 0 else 1, 2)] ] := by
          simp [stageOps, List.range_succ, List.flatMap_append]
        rw [hst1, ← List.append_assoc]
        exact h3_sym
      · intro x hx hnot hdo' hdh'
        rw [Function.update_of_ne (fun h => hnot (by simp [h]))]
        rw [hk1] at hdo' hdh'
        have hnot3 : x ∉ [dvTmpF, dvAux0, dvAux1, dvAux2, dvAux3,
            dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] := init_not_mem_sub hnot
        exact (hfr3 x hx hnot3 (by rw [List.length_append, hst_len]; omega)
          (by omega)).trans (hfr x hx hnot (by omega) (by omega))
    have hmul_c : eBeta * (stepC + 174) ≤ eBeta * (2 * pushOpHdrCost w + 132 * w + 2700) :=
      Nat.mul_le_mul_left _ (by dsimp only [stepC]; omega)
    have h1_EB : wm1 dvEBeta = eBeta := (hfr1 dvEBeta (by decide) (by decide)).trans h0_EB
    obtain ⟨wm2, om2, rem2, hev2, hrem2, hInv2⟩ := evalMemStmt_hForRange_run (by omega) dvJ dvJBnd
      (init_dv h256) (init_dv h256) (by decide) (eC 0) (eV dvEBeta) hEmitXorEqStep stepC
      (by decide) (by decide) trivial (init_dv h256) wm1 om rem1 0 eBeta hwm1_lt
      trivial (init_eC (by omega))
      (fun wm' h' => ⟨trivial, init_eV ((h' dvEBeta (by decide) (by decide)).trans h1_EB)⟩)
      (Nat.zero_le _) (by omega) Inv hInv_fr hInv_init hInv_lo hStep
      (by
        rw [Nat.sub_zero]
        dsimp only [hExprCost, emitXorEqCost] at hrem hrem0 hrem1 ⊢; omega)
    have hom2 : om2 = om := evalMemStmt_hForRange_om_eq (by omega) hEmitXorEqStep_noStoreOut hev2
    subst om2
    have hwm2_lt := (evalMemStmt_props w R A u Dc (by omega) rem1 _ wm1 om wm2 om rem2 hev2
      hwm1_lt).2
    obtain ⟨_, _, _, h2_EB, h2_B0, h2_SA, _, h2_HC, _, _, h2_OP, h2_OL, h2_Hp, h2_Sym, h2_Fr⟩ :=
      hInv2
    rw [Nat.sub_zero] at h2_OL h2_Hp h2_Sym h2_Fr hrem2
    have hcur_last : hidOff + (eBeta - 1) * 2 ^ eBeta < 2 ^ w := by
      have hmul : (eBeta - 1 + 1) * 2 ^ eBeta = eBeta * 2 ^ eBeta := by
        rw [Nat.sub_add_cancel hEB1]
      rw [Nat.succ_mul] at hmul; omega
    obtain ⟨wm3, rem3, hev3, hrem3, hol3, hhp3, hsym3, hfr3⟩ :=
      evalMemStmt_hPushOp2_symOp (om := om) (rem := rem2)
        (cE := eV dvB0) (tE := eC 2) (o0E := eV dvTmpA) (s0E := eC 1)
        (o1E := eAdd (eV dvTmpC) (eMul (eSub (eV dvEBeta) (eC 1)) (eV dvB0))) (s1E := eC 1)
        (by omega) (by omega)
        (by rw [List.length_append, hst_len]; omega)
        (by omega) (by omega) (by rw [List.length_append, hst_len]; omega)
        hwm2_lt h2_OP (by rw [List.length_append, hst_len]; exact h2_OL) h2_Hp h2_Sym
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (init_dv h256) trivial (init_dv h256) trivial
        (init_varsIn h256 (by decide)) trivial
        (fun m' hm' => ⟨trivial, init_eV ((hm' dvB0 (by decide) (by decide)
          (Or.inl (by dsimp [dvB0]; omega)) (Or.inl (by dsimp [dvB0]; omega))).trans h2_B0)⟩)
        (fun _ _ => ⟨trivial, init_eC h2_w⟩)
        (fun m' hm' => ⟨trivial, init_eV ((hm' dvTmpA (by decide) (by decide)
          (Or.inl (by dsimp [dvTmpA]; omega)) (Or.inl (by dsimp [dvTmpA]; omega))).trans h2_SA)⟩)
        (fun _ _ => ⟨trivial, init_eC (by omega)⟩)
        (fun m' hm' => ⟨init_loadsGe (by decide), evalHExpr_add
          (init_eV ((hm' dvTmpC (by decide) (by decide)
            (Or.inl (by dsimp [dvTmpC]; omega)) (Or.inl (by dsimp [dvTmpC]; omega))).trans h2_HC))
          (evalHExpr_mul
            (evalHExpr_sub
              (init_eV ((hm' dvEBeta (by decide) (by decide)
                (Or.inl (by dsimp [dvEBeta]; omega))
                (Or.inl (by dsimp [dvEBeta]; omega))).trans h2_EB))
              (init_eC (by omega)) (by omega) (by omega) hEB1)
            (init_eV ((hm' dvB0 (by decide) (by decide)
              (Or.inl (by dsimp [dvB0]; omega)) (Or.inl (by dsimp [dvB0]; omega))).trans h2_B0))
            (by omega) hB0_half)
          hcur_last⟩)
        (fun _ _ => ⟨trivial, init_eC (by omega)⟩) hB0_w h2_w
        (by dsimp only [hExprCost, emitXorEqCost] at hrem hrem0 hrem1 hrem2 ⊢; omega)
    have h13 := hMemStmt_seq_eq (by omega) hwm0_lt hev1
      (hMemStmt_seq_eq (by omega) hwm1_lt hev2 hev3)
    have hxor_eq : xorEqOps eBeta mLow sOff dOff hidOff = stageOps eBeta ++
        [.repeatBlock (2 ^ eBeta) false 2
          [(sOff, 1), (hidOff + (eBeta - 1) * 2 ^ eBeta, 1)]] := by
      dsimp only [xorEqOps]
      rw [if_neg hEB0]
      congr 1
      exact finRange_flatMap_eq_range eBeta fun q =>
        [ SymOp.repeatBlock (2 ^ (eBeta - 1)) false 2
            [(hidOff + q * 2 ^ eBeta, 1),
             ((if q = 0 then dOff else hidOff + (q - 1) * 2 ^ eBeta) +
              if mLow.testBit q then 1 else 0, 2)],
          SymOp.repeatBlock (2 ^ (eBeta - 1)) false 2
            [(hidOff + q * 2 ^ eBeta + 2 ^ (eBeta - 1), 1),
             ((if q = 0 then dOff else hidOff + (q - 1) * 2 ^ eBeta) +
              if mLow.testBit q then 0 else 1, 2)] ]
    have hhpD : hpDelta = 8 * eBeta + 4 := if_neg hEB0
    refine ⟨wm3, rem3, hev0.trans h13,
      by dsimp only [hExprCost, emitXorEqCost] at hrem hrem0 hrem1 hrem2 hrem3 ⊢; omega,
      by rw [hxor_eq, hol3]; simp only [List.length_append, List.length_singleton, hst_len]; omega,
      by rw [hhp3, hhpD]; ring,
      by rw [hxor_eq, ← List.append_assoc, hhpD, ← Nat.add_assoc]; exact hsym3,
      fun x hx hnot hdo hdh => ?_⟩
    have hnotA : x ∉ [dvTmp7, dvTmp8, dvAcc2, dvS1OpsLen, dvHeap] := init_not_mem_sub hnot
    rw [if_neg hEB0] at hdo; rw [hhpD] at hdh
    exact (hfr3 x hx hnotA (by rw [List.length_append, hst_len]; omega) (by omega)).trans
      (h2_Fr x hx hnot (by omega) (by omega))

/-- Constructive equivalence `Fin (2 * numGates + 1) ≃ WireConsumer n numGates` matching
`allWireConsumers n numGates`. -/
def consFinEquiv (n numGates : ℕ) : Fin (2 * numGates + 1) ≃ WireConsumer n numGates where
  toFun c :=
    if h1 : c.val < numGates then .gateIn1 ⟨c.val, h1⟩
    else if h2 : c.val < 2 * numGates then .gateIn2 ⟨c.val - numGates, by omega⟩
    else .circOut
  invFun
    | .gateIn1 g => ⟨g.val, by omega⟩
    | .gateIn2 g => ⟨numGates + g.val, by omega⟩
    | .circOut => ⟨2 * numGates, by omega⟩
  left_inv c := by
    ext; dsimp only
    by_cases h1 : c.val < numGates
    · rw [dif_pos h1]
    · rw [dif_neg h1]
      by_cases h2 : c.val < 2 * numGates
      · rw [dif_pos h2]; dsimp only; omega
      · rw [dif_neg h2]; dsimp only; omega
  right_inv c := by
    cases c with
    | gateIn1 g => simp [g.isLt]
    | gateIn2 g =>
      dsimp only
      rw [dif_neg (by omega), dif_pos (by omega)]
      simp
    | circOut =>
      dsimp only
      rw [dif_neg (by omega), dif_neg (by omega)]

lemma allWireConsumers_length (n numGates : ℕ) :
    (allWireConsumers n numGates).length = 2 * numGates + 1 := by
  simp [allWireConsumers]; omega

lemma allWireConsumers_getElem {n numGates : ℕ} (c : Fin (2 * numGates + 1)) :
    (allWireConsumers n numGates)[c.val]'(by rw [allWireConsumers_length]; exact c.isLt) =
      consFinEquiv n numGates c := by
  rcases c with ⟨cv, hcv⟩
  simp only [allWireConsumers, consFinEquiv, Equiv.coe_fn_mk]
  by_cases h1 : cv < numGates
  · rw [dif_pos h1, List.getElem_append_left (by simp; omega),
      List.getElem_append_left (by simp; omega)]
    simp
  · rw [dif_neg h1]
    by_cases h2 : cv < 2 * numGates
    · rw [dif_pos h2, List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by simp; omega)]
      simp
    · rw [dif_neg h2, List.getElem_append_right (by simp; omega)]
      have hcv2 : cv = 2 * numGates := by omega
      subst hcv2; simp

lemma siteFinEquiv_symm_chain {n numGates : ℕ} (c : Fin (2 * numGates + 1)) :
    ((siteFinEquiv n numGates).symm (.chainSite (consFinEquiv n numGates c))).val =
      n + numGates + c.val := by
  rcases c with ⟨cv, hcv⟩
  simp only [consFinEquiv, siteFinEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  by_cases h1 : cv < numGates
  · rw [dif_pos h1]
  · rw [dif_neg h1]
    by_cases h2 : cv < 2 * numGates
    · rw [dif_pos h2]; dsimp only; omega
    · rw [dif_neg h2]; dsimp only; omega

lemma finVecEquiv_natToVec_val {L x : ℕ} (hx : x < 2 ^ L) :
    (finVecEquiv L (natToVec L x)).val = x := by
  change ((finVecEquiv L) ((finVecEquiv L).symm ⟨x, hx⟩)).val = x
  rw [Equiv.apply_symm_apply]

lemma diagMaskList_getD_eq {L m : ℕ} (_hL : 1 ≤ L) (hm : m < 2 * L - 1) :
    (diagMaskList L).getD m 0 =
      if m < L then 2 ^ m else 2 ^ (m - L + 2) - 1 := by
  dsimp only [diagMaskList]
  rw [List.getD_eq_getElem?_getD]
  by_cases hml : m < L
  · rw [if_pos hml, List.getElem?_append_left (by simp [hml]),
      List.getElem?_eq_getElem (by simp [hml])]
    simp
  · rw [if_neg hml, List.getElem?_append_right (by simp; omega)]
    simp only [List.length_map, List.length_range]
    have htl : m - L < ((List.range L).tail.map (fun j => 2 ^ (j + 1) - 1)).length := by
      simp; omega
    rw [List.getElem?_eq_getElem htl]
    simp only [Option.getD_some, List.getElem_map, List.getElem_tail, List.getElem_range]

lemma traceBitSlotInfo_eq_body {w A u L k : ℕ}
    (h : 0 < w ∧ 0 < L ∧ (4 + A) * w ≤ k ∧
      k < (4 + A) * w + 4 * L * u * (31 + 5 * Compression.bitonicLayerCount L) * w) :
    let rowWords := 31 + 5 * Compression.bitonicLayerCount L
    let hdrBits := (4 + A) * w
    let pos := k - hdrBits
    let wp := pos / w
    let b := pos % w
    let d := wp % rowWords
    let slot := (wp / rowWords) % (4 * L)
    let j := (wp / rowWords) / (4 * L)
    have hwp : wp < 4 * L * u * rowWords :=
      (Nat.div_lt_iff_lt_mul h.1).mpr (by dsimp only [pos, hdrBits, rowWords] at *; omega)
    have hj : j < u := (Nat.div_lt_iff_lt_mul (by omega : 0 < 4 * L)).mpr
      ((Nat.div_lt_iff_lt_mul (by omega : 0 < rowWords)).mpr
        (by rw [show u * (4 * L) * rowWords = 4 * L * u * rowWords by ring]; exact hwp))
    traceBitSlotInfo w A u L k =
      if slot = 0 then some (.local0 ⟨j, hj⟩ ⟨d, Nat.mod_lt _ (by omega)⟩ ⟨b, Nat.mod_lt _ h.1⟩)
      else if slot = 1 then
        some (.local1 ⟨j, hj⟩ ⟨d, Nat.mod_lt _ (by omega)⟩ ⟨b, Nat.mod_lt _ h.1⟩)
      else
        let m := (slot - 2) / 2
        if hm : m < 2 * L - 1 then
          if slot % 2 = 0 then
            some (.commSend ⟨j, hj⟩ ⟨m, hm⟩ ⟨d, Nat.mod_lt _ (by omega)⟩
              ⟨b, Nat.mod_lt _ h.1⟩)
          else
            some (.commRecv ⟨j, hj⟩ ⟨m, hm⟩ ⟨d, Nat.mod_lt _ (by omega)⟩
              ⟨b, Nat.mod_lt _ h.1⟩)
        else none := by
  unfold traceBitSlotInfo
  exact dif_pos h

lemma traceBitSlotInfo_eq_none {w A u L k : ℕ}
    (h : ¬ (0 < w ∧ 0 < L ∧ (4 + A) * w ≤ k ∧
      k < (4 + A) * w + 4 * L * u * (31 + 5 * Compression.bitonicLayerCount L) * w)) :
    traceBitSlotInfo w A u L k = none := by
  unfold traceBitSlotInfo
  exact dif_neg h

/-- Sub-statement decoding `commSend`/`commRecv` when `dvAcc1 = slot ≥ 2`, `dvTmp2 = hdrBits`,
`dvTmp6 = b`, `dvTmp7 = d`, `dvAcc2 = j`, `dvWUMaskPtr = rw`, `dvJobOutPtr = 2 ^ eHigh`. -/
def hDecodeTraceComm : MemStmt :=
  mSeqList [
    hAssign dvTmp4 (eDiv (eSub (eV dvAcc1) (eC 2)) (eC 2)),
    hIfZero (eUlt (eV dvTmp4) (eSub (eMul (eC 2) (eV dvL)) (eC 1))) .nop (mSeqList [
      hIfZero (eUlt (eV dvTmp4) (eV dvL))
        (hAssign dvTmp3
          (eSub (eShl (eC 1) (eAdd (eSub (eV dvTmp4) (eV dvL)) (eC 2))) (eC 1)))
        (hAssign dvTmp3 (eShl (eC 1) (eV dvTmp4))),
      hAssign dvP2 (eMod (eV dvTmp3) (eV dvB0)),
      hAssign dvP1 (eMod (eDiv (eV dvTmp3) (eV dvB0)) (eV dvJobOutPtr)),
      hAssign dvTmp4 (eMod (eDiv (eV dvTmp3) (eV dvR)) (eV dvU)),
      hAssign dvTmp4 (eXor (eV dvAcc2) (eV dvTmp4)),
      hIfZero (eMod (eV dvAcc1) (eC 2))
        (mSeqList [
          hAssign dvP3 (eC 3),
          hAssign dvAcc1 (eAdd (eV dvAcc1) (eC 1))
        ])
        (mSeqList [
          hAssign dvP3 (eC 4),
          hAssign dvAcc1 (eSub (eV dvAcc1) (eC 1))
        ]),
      hAssign dvTmp5 (eAdd (eMul (eV dvTmp4) (eMul (eC 4) (eV dvL))) (eV dvAcc1)),
      hAssign dvP0 (eAdd (eV dvTmp2)
        (eAdd (eMul (eAdd (eMul (eV dvTmp5) (eV dvWUMaskPtr)) (eV dvTmp7)) (eV dvW))
          (eV dvTmp6)))
    ])
  ]

/-- Decode `traceBitSlotInfo` for `k = dvTmp1` (`dvP3 ∈ {0..4}`, `dvP0 = mateK`, `dvP1 = mHigh`,
`dvP2 = mLow`). Modifies only `[dvTmp2..dvTmp8, dvAcc1, dvAcc2, dvP0..dvP3]`. -/
def hDecodeTracePin : MemStmt :=
  mSeqList [
    hAssign dvP3 (eC 0),
    hAssign dvP0 (eC 0),
    hAssign dvP1 (eC 0),
    hAssign dvP2 (eC 0),
    hAssign dvTmp2 (eMul (eAdd (eC 4) (eV dvA)) (eV dvW)),
    hAssign dvTmp3 (eMul (eMul (eMul (eMul (eC 4) (eV dvL)) (eV dvU))
      (eV dvWUMaskPtr)) (eV dvW)),
    hIfZero (eUlt (eV dvTmp1) (eV dvTmp2))
      (hIfZero (eUlt (eV dvTmp1) (eAdd (eV dvTmp2) (eV dvTmp3))) .nop (mSeqList [
        hAssign dvTmp4 (eSub (eV dvTmp1) (eV dvTmp2)),
        hAssign dvTmp5 (eDiv (eV dvTmp4) (eV dvW)),
        hAssign dvTmp6 (eMod (eV dvTmp4) (eV dvW)),
        hAssign dvTmp7 (eMod (eV dvTmp5) (eV dvWUMaskPtr)),
        hAssign dvTmp8 (eDiv (eV dvTmp5) (eV dvWUMaskPtr)),
        hAssign dvAcc1 (eMod (eV dvTmp8) (eMul (eC 4) (eV dvL))),
        hAssign dvAcc2 (eDiv (eV dvTmp8) (eMul (eC 4) (eV dvL))),
        hIfZero (eV dvAcc1)
          (mSeqList [
            hAssign dvP3 (eC 1),
            hAssign dvP0 (eAdd (eV dvTmp1) (eMul (eV dvWUMaskPtr) (eV dvW)))
          ])
          (hIfZero (eSub (eV dvAcc1) (eC 1))
            (mSeqList [
              hAssign dvP3 (eC 2),
              hAssign dvP0 (eSub (eV dvTmp1) (eMul (eV dvWUMaskPtr) (eV dvW)))
            ])
            hDecodeTraceComm)
      ]))
      .nop
  ]

lemma hDecodeTraceComm_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h270 : 270 ≤ 2 ^ w) :
    hDecodeTraceComm.AllSlotsLt (2 ^ w) := by
  dsimp only [hDecodeTraceComm]
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact init_assign_slots h32 h270
  · refine init_ifZero_slots h32 h270 trivial (hAllSlotsLt_mSeqList _ fun s' hs' => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact init_ifZero_slots h32 h270 (init_assign_slots h32 h270) (init_assign_slots h32 h270)
    · exact init_assign_slots h32 h270
    · exact init_assign_slots h32 h270
    · exact init_assign_slots h32 h270
    · exact init_assign_slots h32 h270
    · refine init_ifZero_slots h32 h270 ?_ ?_ <;>
        · refine hAllSlotsLt_mSeqList _ fun u hu => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl <;> exact init_assign_slots h32 h270
    · exact init_assign_slots h32 h270
    · exact init_assign_slots h32 h270

lemma hDecodeTracePin_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h270 : 270 ≤ 2 ^ w) :
    hDecodeTracePin.AllSlotsLt (2 ^ w) := by
  dsimp only [hDecodeTracePin]
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact init_assign_slots h32 h270
  · exact init_assign_slots h32 h270
  · exact init_assign_slots h32 h270
  · exact init_assign_slots h32 h270
  · exact init_assign_slots h32 h270
  · exact init_assign_slots h32 h270
  · refine init_ifZero_slots h32 h270 (init_ifZero_slots h32 h270 trivial ?_) trivial
    refine hAllSlotsLt_mSeqList _ fun u hu => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact init_assign_slots h32 h270
    · exact init_assign_slots h32 h270
    · exact init_assign_slots h32 h270
    · exact init_assign_slots h32 h270
    · exact init_assign_slots h32 h270
    · exact init_assign_slots h32 h270
    · exact init_assign_slots h32 h270
    · refine init_ifZero_slots h32 h270 ?_
        (init_ifZero_slots h32 h270 ?_ (hDecodeTraceComm_allSlotsLt w h32 h270)) <;>
        · refine hAllSlotsLt_mSeqList _ fun v hv => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl <;> exact init_assign_slots h32 h270

lemma hDecodeTraceComm_maxConst {Bnd : ℕ} (h4 : 4 < Bnd) :
    hDecodeTraceComm.maxConst < Bnd := by
  simp only [hDecodeTraceComm, mSeqList, MemStmt.maxConst, hAssign_maxConst, hIfZero_maxConst,
    HExpr.maxConst]
  omega

lemma hDecodeTracePin_maxConst {Bnd : ℕ} (h4 : 4 < Bnd) :
    hDecodeTracePin.maxConst < Bnd := by
  have hc := hDecodeTraceComm_maxConst h4
  simp only [hDecodeTracePin, mSeqList, MemStmt.maxConst, hAssign_maxConst, hIfZero_maxConst,
    HExpr.maxConst]
  omega

lemma hDecodeTraceComm_noStoreOut : hDecodeTraceComm.NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  rcases List.mem_cons.mp hs with rfl | hs
  · exact hAssign_noStoreOut _ _
  · rw [List.mem_singleton.mp hs]
    refine hIfZero_noStoreOut _ rfl (MemStmt.noStoreOut_mSeqList _ fun s' hs' => ?_)
    repeat' rcases List.mem_cons.mp hs' with rfl | hs'
    all_goals try exact absurd hs' List.not_mem_nil
    · exact hIfZero_noStoreOut _ (hAssign_noStoreOut _ _) (hAssign_noStoreOut _ _)
    · exact hAssign_noStoreOut _ _
    · exact hAssign_noStoreOut _ _
    · exact hAssign_noStoreOut _ _
    · exact hAssign_noStoreOut _ _
    · exact hIfZero_noStoreOut _
        (MemStmt.noStoreOut_mSeqList _ fun u hu => by
          rcases List.mem_cons.mp hu with rfl | hu <;>
            [exact hAssign_noStoreOut _ _;
             (rw [List.mem_singleton.mp hu]; exact hAssign_noStoreOut _ _)])
        (MemStmt.noStoreOut_mSeqList _ fun u hu => by
          rcases List.mem_cons.mp hu with rfl | hu <;>
            [exact hAssign_noStoreOut _ _;
             (rw [List.mem_singleton.mp hu]; exact hAssign_noStoreOut _ _)])
    · exact hAssign_noStoreOut _ _
    · exact hAssign_noStoreOut _ _

lemma hDecodeTracePin_noStoreOut : hDecodeTracePin.NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  repeat' rcases List.mem_cons.mp hs with rfl | hs
  all_goals try exact absurd hs List.not_mem_nil
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · refine hIfZero_noStoreOut _ ?_ rfl
    refine hIfZero_noStoreOut _ rfl (MemStmt.noStoreOut_mSeqList _ fun u hu => ?_)
    repeat' rcases List.mem_cons.mp hu with rfl | hu
    all_goals try exact absurd hu List.not_mem_nil
    · exact hAssign_noStoreOut _ _
    · exact hAssign_noStoreOut _ _
    · exact hAssign_noStoreOut _ _
    · exact hAssign_noStoreOut _ _
    · exact hAssign_noStoreOut _ _
    · exact hAssign_noStoreOut _ _
    · exact hAssign_noStoreOut _ _
    · refine hIfZero_noStoreOut _
        (MemStmt.noStoreOut_mSeqList _ fun v hv => by
          rcases List.mem_cons.mp hv with rfl | hv <;>
            [exact hAssign_noStoreOut _ _;
             (rw [List.mem_singleton.mp hv]; exact hAssign_noStoreOut _ _)])
        (hIfZero_noStoreOut _
          (MemStmt.noStoreOut_mSeqList _ fun v hv => by
            rcases List.mem_cons.mp hv with rfl | hv <;>
              [exact hAssign_noStoreOut _ _;
               (rw [List.mem_singleton.mp hv]; exact hAssign_noStoreOut _ _)])
          hDecodeTraceComm_noStoreOut)

def decodeTraceCost (w : ℕ) : ℕ := 3500 * w + 4000

lemma evalMemStmt_hDecodeTraceMask {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 12 ≤ w)
    {L m : ℕ} (hL : 1 ≤ L) (hLw : L < w - 1) (h2Lw : 2 ^ L < 2 ^ (w - 1))
    (hm : m < 2 * L - 1) {wm om : ℕ → ℕ} {rem : ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (hL_m : wm dvL = L) (hT4 : wm dvTmp4 = m) (hrem : 450 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (hIfZero (eUlt (eV dvTmp4) (eV dvL))
          (hAssign dvTmp3
            (eSub (eShl (eC 1) (eAdd (eSub (eV dvTmp4) (eV dvL)) (eC 2))) (eC 1)))
          (hAssign dvTmp3 (eShl (eC 1) (eV dvTmp4))))
        wm om rem = some (wm', om, rem') ∧
      rem - 450 ≤ rem' ∧
      wm' dvTmp3 = (diagMaskList L).getD m 0 ∧
      (∀ x, 32 ≤ x → x ≠ dvTmp3 → wm' x = wm x) := by
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hL_lt_2L : L < 2 ^ L := Nat.lt_two_pow_self
  have hpow : 2 ^ (w - 1) * 2 = 2 ^ w := by rw [← Nat.pow_succ]; congr 1; omega
  set mask := (diagMaskList L).getD m 0
  have hmask_lt : mask < 2 ^ L := by
    dsimp only [mask]; rw [diagMaskList_getD_eq hL hm]
    split_ifs with hml
    · exact Nat.pow_lt_pow_right (by decide) hml
    · have := Nat.pow_le_pow_right (n := 2) (by decide) (show m - L + 2 ≤ L by omega)
      have := Nat.two_pow_pos (m - L + 2)
      omega
  have hmask_w : mask < 2 ^ w := by omega
  have he_ml : evalHExpr w R A Dc wm (eUlt (eV dvTmp4) (eV dvL)) =
      some (if m < L then 1 else 0) :=
    evalHExpr_ult (init_eV hT4) (init_eV hL_m)
  obtain ⟨wm1, rem1, hev1, hrem1, hwm1_lt, hfr1⟩ :=
    init_ifZero (by omega) h2_12
      (hAssign dvTmp3 (eSub (eShl (eC 1) (eAdd (eSub (eV dvTmp4) (eV dvL)) (eC 2))) (eC 1)))
      (hAssign dvTmp3 (eShl (eC 1) (eV dvTmp4)))
      om rem hwm he_ml (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem1
  have h1T4 : wm1 dvTmp4 = m := (hfr1 dvTmp4 (by decide)).trans hT4
  have h1L : wm1 dvL = L := (hfr1 dvL (by decide)).trans hL_m
  by_cases hml : m < L
  · rw [if_pos hml, if_neg (by decide)] at hev1
    have hm_eq : mask = 2 ^ m := by
      dsimp only [mask]; rw [diagMaskList_getD_eq hL hm, if_pos hml]
    have he_shl : evalHExpr w R A Dc wm1 (eShl (eC 1) (eV dvTmp4)) = some mask := by
      rw [evalHExpr_shl (init_eC (by omega)) (init_eV h1T4) (by omega),
        Nat.shiftLeft_eq, Nat.one_mul, ← hm_eq, Nat.mod_eq_of_lt hmask_w]
    obtain ⟨wm2, rem2, hev2, hrem2, hv2, hfr2⟩ :=
      init_assign (by omega) h2_12 dvTmp3 om rem1 hwm1_lt he_shl
        (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hrem2
    exact ⟨wm2, rem2, hev1.trans hev2,
      Nat.sub_le_iff_le_add.mpr (by linarith only [hrem1, hrem2]), hv2,
      fun x hx hne => (hfr2 x hx hne).trans (hfr1 x hx)⟩
  · rw [if_neg hml, if_pos rfl] at hev1
    have hm_eq : mask = 2 ^ (m - L + 2) - 1 := by
      dsimp only [mask]; rw [diagMaskList_getD_eq hL hm, if_neg hml]
    have he_pow : 2 ^ (m - L + 2) < 2 ^ w :=
      lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (show m - L + 2 ≤ L by omega)) (by omega)
    have he_val : evalHExpr w R A Dc wm1
        (eSub (eShl (eC 1) (eAdd (eSub (eV dvTmp4) (eV dvL)) (eC 2))) (eC 1)) =
        some mask := by
      have hsub1 := evalHExpr_sub (w := w) (R := R) (A := A) (Dc := Dc)
        (init_eV h1T4) (init_eV h1L) (by omega) (by omega) (by omega)
      have hadd2 := evalHExpr_add hsub1 (init_eC (c := 2) (by omega)) (by omega)
      have hshl : evalHExpr w R A Dc wm1
          (eShl (eC 1) (eAdd (eSub (eV dvTmp4) (eV dvL)) (eC 2))) =
          some (2 ^ (m - L + 2)) := by
        rw [evalHExpr_shl (init_eC (by omega)) hadd2 (by omega),
          Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt he_pow]
      rw [hm_eq]
      exact evalHExpr_sub hshl (init_eC (by omega)) he_pow (by omega) Nat.one_le_two_pow
    obtain ⟨wm2, rem2, hev2, hrem2, hv2, hfr2⟩ :=
      init_assign (by omega) h2_12 dvTmp3 om rem1 hwm1_lt he_val
        (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hrem2
    exact ⟨wm2, rem2, hev1.trans hev2,
      Nat.sub_le_iff_le_add.mpr (by linarith only [hrem1, hrem2]), hv2,
      fun x hx hne => (hfr2 x hx hne).trans (hfr1 x hx)⟩

lemma evalMemStmt_hDecodeTraceComm {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 12 ≤ w)
    {eBeta eHigh eu L j slot d b : ℕ}
    (hL : 1 ≤ L) (hLw : L < w - 1) (h2Lw : 2 ^ L < 2 ^ (w - 1))
    (hE : eBeta + eHigh + eu = L) (hR : R = 2 ^ (eBeta + eHigh)) (hu : u = 2 ^ eu)
    (hj : j < u) (hslot2 : 2 ≤ slot) (hslotL : slot < 4 * L)
    (hd : d < 31 + 5 * Compression.bitonicLayerCount L) (hb : b < w)
    (hTrW : (4 + A) * w + 4 * L * u * (31 + 5 * Compression.bitonicLayerCount L) * w <
      2 ^ (w - 1))
    {wm om : ℕ → ℕ} {rem : ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (hW : wm dvW = w) (hL_m : wm dvL = L) (hB0_m : wm dvB0 = 2 ^ eBeta)
    (hR_m : wm dvR = R) (hU_m : wm dvU = u) (hJob_m : wm dvJobOutPtr = 2 ^ eHigh)
    (hRW : wm dvWUMaskPtr = 31 + 5 * Compression.bitonicLayerCount L)
    (hHdr : wm dvTmp2 = (4 + A) * w) (hB : wm dvTmp6 = b) (hD : wm dvTmp7 = d)
    (hSl : wm dvAcc1 = slot) (hJ : wm dvAcc2 = j) (hrem : 1200 * w + 2400 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc hDecodeTraceComm wm om rem = some (wm', om, rem') ∧
      rem - (1200 * w + 2400) ≤ rem' ∧
      (∀ x, 32 ≤ x →
        x ∉ [dvTmp3, dvTmp4, dvTmp5, dvAcc1, dvP0, dvP1, dvP2, dvP3] → wm' x = wm x) ∧
      (let m := (slot - 2) / 2
       if m < 2 * L - 1 then
         let mask := (diagMaskList L).getD m 0
         let mLow := mask % 2 ^ eBeta
         let mHigh := (mask / 2 ^ eBeta) % 2 ^ eHigh
         let mJ := (mask / R) % u
         let j' := j ^^^ mJ
         let slot' := if slot % 2 = 0 then slot + 1 else slot - 1
         wm' dvP3 = (if slot % 2 = 0 then 3 else 4) ∧
         wm' dvP2 = mLow ∧
         wm' dvP1 = mHigh ∧
         wm' dvP0 = traceInputBitIdx w A u L j' slot' d b
       else wm' dvP3 = wm dvP3 ∧ wm' dvP2 = wm dvP2 ∧ wm' dvP1 = wm dvP1 ∧
         wm' dvP0 = wm dvP0) := by
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ (w - 1) * 2 = 2 ^ w := by rw [← Nat.pow_succ]; congr 1; omega
  set rowW := 31 + 5 * Compression.bitonicLayerCount L
  set hdrBits := (4 + A) * w
  have hu_pos : 0 < u := by rw [hu]; exact Nat.two_pow_pos _
  have hR_pos : 0 < R := by rw [hR]; exact Nat.two_pow_pos _
  have hrow_pos : 0 < rowW := by dsimp only [rowW]; omega
  have hw_half : w < 2 ^ (w - 1) := by
    have := Nat.le_mul_of_pos_left w (show 0 < 4 + A by omega); omega
  have h4L_half : 4 * L < 2 ^ (w - 1) := by
    have h1 : 4 * L ≤ 4 * L * u := Nat.le_mul_of_pos_right _ hu_pos
    have h2 : 4 * L * u ≤ 4 * L * u * rowW := Nat.le_mul_of_pos_right _ hrow_pos
    have h3 : 4 * L * u * rowW ≤ 4 * L * u * rowW * w := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hrow_half : rowW < 2 ^ (w - 1) := by
    have h1 : rowW ≤ 4 * L * u * rowW :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) hu_pos)
    have h2 : 4 * L * u * rowW ≤ 4 * L * u * rowW * w := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hR_half : R < 2 ^ (w - 1) := by
    rw [hR]; exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) h2Lw
  have hb0_half : 2 ^ eBeta < 2 ^ (w - 1) :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) h2Lw
  have heh_half : 2 ^ eHigh < 2 ^ (w - 1) :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) h2Lw
  have hu_half : u < 2 ^ (w - 1) := by
    rw [hu]; exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) h2Lw
  have hm_eq : evalHExpr w R A Dc wm (eDiv (eSub (eV dvAcc1) (eC 2)) (eC 2)) =
      some ((slot - 2) / 2) :=
    evalHExpr_div (evalHExpr_sub (init_eV hSl) (init_eC (by omega))
      (by omega) (by omega) hslot2) (init_eC (by omega)) (by omega) (by decide) (by omega)
  obtain ⟨wm1, rem1, hev1, hrem1, hv1, hfr1⟩ :=
    init_assign (by omega) h2_12 dvTmp4 om rem hwm hm_eq (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem1
  have hwm1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm1 om rem1 hev1 hwm).2
  set m := (slot - 2) / 2
  have h1L : wm1 dvL = L := (hfr1 dvL (by decide) (by decide)).trans hL_m
  have he_ult : evalHExpr w R A Dc wm1 (eUlt (eV dvTmp4) (eSub (eMul (eC 2) (eV dvL)) (eC 1))) =
      some (if m < 2 * L - 1 then 1 else 0) :=
    evalHExpr_ult (init_eV hv1) (evalHExpr_sub
      (evalHExpr_mul (init_eC (by omega)) (init_eV h1L) (by omega) (by omega))
      (init_eC (by omega)) (by omega) (by omega) (by omega))
  let commBody : MemStmt := mSeqList [
    hIfZero (eUlt (eV dvTmp4) (eV dvL))
      (hAssign dvTmp3
        (eSub (eShl (eC 1) (eAdd (eSub (eV dvTmp4) (eV dvL)) (eC 2))) (eC 1)))
      (hAssign dvTmp3 (eShl (eC 1) (eV dvTmp4))),
    hAssign dvP2 (eMod (eV dvTmp3) (eV dvB0)),
    hAssign dvP1 (eMod (eDiv (eV dvTmp3) (eV dvB0)) (eV dvJobOutPtr)),
    hAssign dvTmp4 (eMod (eDiv (eV dvTmp3) (eV dvR)) (eV dvU)),
    hAssign dvTmp4 (eXor (eV dvAcc2) (eV dvTmp4)),
    hIfZero (eMod (eV dvAcc1) (eC 2))
      (mSeqList [hAssign dvP3 (eC 3), hAssign dvAcc1 (eAdd (eV dvAcc1) (eC 1))])
      (mSeqList [hAssign dvP3 (eC 4), hAssign dvAcc1 (eSub (eV dvAcc1) (eC 1))]),
    hAssign dvTmp5 (eAdd (eMul (eV dvTmp4) (eMul (eC 4) (eV dvL))) (eV dvAcc1)),
    hAssign dvP0 (eAdd (eV dvTmp2)
      (eAdd (eMul (eAdd (eMul (eV dvTmp5) (eV dvWUMaskPtr)) (eV dvTmp7)) (eV dvW))
        (eV dvTmp6))) ]
  obtain ⟨wm2, rem2, hev2, hrem2, hwm2_lt, hfr2⟩ :=
    init_ifZero (by omega) h2_12 .nop commBody om rem1 hwm1_lt he_ult
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem2
  by_cases hm : m < 2 * L - 1
  · rw [if_pos hm, if_neg (by decide)] at hev2
    have hkeep2 : ∀ x, 32 ≤ x → x ≠ dvTmp4 → wm2 x = wm x := fun x hx hne =>
      (hfr2 x hx).trans (hfr1 x hx hne)
    obtain ⟨wm4, rem4, hev4, hrem4, hv4, hfr4⟩ :=
      evalMemStmt_hDecodeTraceMask (om := om) (rem := rem2) hw hL hLw h2Lw hm
        hwm2_lt ((hkeep2 dvL (by decide) (by decide)).trans hL_m)
        ((hfr2 dvTmp4 (by decide)).trans hv1) (by omega)
    have hwm4_lt := (evalMemStmt_props w R A u Dc (by omega) rem2 _ wm2 om wm4 om rem4 hev4
      hwm2_lt).2
    have hkeep4 : ∀ x, 32 ≤ x → x ∉ [dvTmp3, dvTmp4] → wm4 x = wm x := fun x hx hnot =>
      (hfr4 x hx (fun h => hnot (by simp [h]))).trans
        (hkeep2 x hx (fun h => hnot (by simp [h])))
    set mask := (diagMaskList L).getD m 0
    have hmask_lt : mask < 2 ^ L := by
      dsimp only [mask]; rw [diagMaskList_getD_eq hL hm]
      split_ifs with hml
      · exact Nat.pow_lt_pow_right (by decide) hml
      · have := Nat.pow_le_pow_right (n := 2) (by decide) (show m - L + 2 ≤ L by omega)
        have := Nat.two_pow_pos (m - L + 2)
        omega
    have hmask_half : mask < 2 ^ (w - 1) := lt_trans hmask_lt h2Lw
    set mLow := mask % 2 ^ eBeta
    set mHigh := (mask / 2 ^ eBeta) % 2 ^ eHigh
    set mJ := (mask / R) % u
    obtain ⟨wm5, rem5, hev5, hrem5, hv5, hfr5⟩ :=
      init_assign (by omega) h2_12 dvP2 om rem4 hwm4_lt
        (evalHExpr_mod (init_eV hv4)
          (init_eV ((hkeep4 dvB0 (by decide) (by decide)).trans hB0_m))
          hmask_half (Nat.two_pow_pos _) (by omega))
        (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hrem5
    have hwm5_lt := (evalMemStmt_props w R A u Dc (by omega) rem4 _ wm4 om wm5 om rem5 hev5
      hwm4_lt).2
    have hkeep5 : ∀ x, 32 ≤ x → x ∉ [dvTmp3, dvTmp4, dvP2] → wm5 x = wm x := fun x hx hn =>
      (hfr5 x hx (fun h => hn (by simp [h]))).trans (hkeep4 x hx (init_not_mem_sub hn))
    have h5_T3 : wm5 dvTmp3 = mask := (hfr5 dvTmp3 (by decide) (by decide)).trans hv4
    obtain ⟨wm6, rem6, hev6, hrem6, hv6, hfr6⟩ :=
      init_assign (by omega) h2_12 dvP1 om rem5 hwm5_lt
        (evalHExpr_mod
          (evalHExpr_div (init_eV h5_T3)
            (init_eV ((hkeep5 dvB0 (by decide) (by decide)).trans hB0_m))
            hmask_half (Nat.two_pow_pos _) (by omega))
          (init_eV ((hkeep5 dvJobOutPtr (by decide) (by decide)).trans hJob_m))
          (lt_of_le_of_lt (Nat.div_le_self _ _) hmask_half) (Nat.two_pow_pos _) (by omega))
        (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hrem6
    have hwm6_lt := (evalMemStmt_props w R A u Dc (by omega) rem5 _ wm5 om wm6 om rem6 hev6
      hwm5_lt).2
    have hkeep6 : ∀ x, 32 ≤ x → x ∉ [dvTmp3, dvTmp4, dvP1, dvP2] → wm6 x = wm x :=
      fun x hx hn => (hfr6 x hx (fun h => hn (by simp [h]))).trans
        (hkeep5 x hx (init_not_mem_sub hn))
    have h6_T3 : wm6 dvTmp3 = mask := (hfr6 dvTmp3 (by decide) (by decide)).trans h5_T3
    obtain ⟨wm7, rem7, hev7, hrem7, hv7, hfr7⟩ :=
      init_assign (by omega) h2_12 dvTmp4 om rem6 hwm6_lt
        (evalHExpr_mod
          (evalHExpr_div (init_eV h6_T3)
            (init_eV ((hkeep6 dvR (by decide) (by decide)).trans hR_m))
            hmask_half hR_pos (by omega))
          (init_eV ((hkeep6 dvU (by decide) (by decide)).trans hU_m))
          (lt_of_le_of_lt (Nat.div_le_self _ _) hmask_half) hu_pos (by omega))
        (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hrem7
    have hwm7_lt := (evalMemStmt_props w R A u Dc (by omega) rem6 _ wm6 om wm7 om rem7 hev7
      hwm6_lt).2
    have hkeep7 : ∀ x, 32 ≤ x → x ∉ [dvTmp3, dvTmp4, dvP1, dvP2] → wm7 x = wm x :=
      fun x hx hn => (hfr7 x hx (fun h => hn (by simp [h]))).trans (hkeep6 x hx hn)
    obtain ⟨wm8, rem8, hev8, hrem8, hv8, hfr8⟩ :=
      init_assign (by omega) h2_12 dvTmp4 om rem7 hwm7_lt
        (evalHExpr_xor (init_eV ((hkeep7 dvAcc2 (by decide) (by decide)).trans hJ)) (init_eV hv7))
        (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hrem8
    have hwm8_lt := (evalMemStmt_props w R A u Dc (by omega) rem7 _ wm7 om wm8 om rem8 hev8
      hwm7_lt).2
    have hkeep8 : ∀ x, 32 ≤ x → x ∉ [dvTmp3, dvTmp4, dvP1, dvP2] → wm8 x = wm x :=
      fun x hx hn => (hfr8 x hx (fun h => hn (by simp [h]))).trans (hkeep7 x hx hn)
    have h8_Acc1 : wm8 dvAcc1 = slot := (hkeep8 dvAcc1 (by decide) (by decide)).trans hSl
    have he_par : evalHExpr w R A Dc wm8 (eMod (eV dvAcc1) (eC 2)) = some (slot % 2) :=
      evalHExpr_mod (init_eV h8_Acc1) (init_eC (by omega)) (by omega) (by decide) (by omega)
    obtain ⟨wm9, rem9, hev9, hrem9, hwm9_lt, hfr9⟩ :=
      init_ifZero (by omega) h2_12
        (mSeqList [hAssign dvP3 (eC 3), hAssign dvAcc1 (eAdd (eV dvAcc1) (eC 1))])
        (mSeqList [hAssign dvP3 (eC 4), hAssign dvAcc1 (eSub (eV dvAcc1) (eC 1))])
        om rem8 hwm8_lt he_par (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hrem9
    set slot' := if slot % 2 = 0 then slot + 1 else slot - 1
    obtain ⟨wm10, rem10, hev10, hrem10, hv10_p3, hv10_a1, hfr10⟩ : ∃ wm10 rem10,
        evalMemStmt w R A u Dc
          (hIfZero (eMod (eV dvAcc1) (eC 2))
            (mSeqList [hAssign dvP3 (eC 3), hAssign dvAcc1 (eAdd (eV dvAcc1) (eC 1))])
            (mSeqList [hAssign dvP3 (eC 4), hAssign dvAcc1 (eSub (eV dvAcc1) (eC 1))]))
          wm8 om rem8 = some (wm10, om, rem10) ∧
        rem9 - 150 ≤ rem10 ∧
        wm10 dvP3 = (if slot % 2 = 0 then 3 else 4) ∧
        wm10 dvAcc1 = slot' ∧
        (∀ x, 32 ≤ x → x ∉ [dvP3, dvAcc1] → wm10 x = wm8 x) := by
      by_cases hpar : slot % 2 = 0
      · rw [if_pos hpar] at hev9
        obtain ⟨wma, rema, heva, hrema, hva, hfra⟩ :=
          init_assign (by omega) h2_12 dvP3 om rem9 hwm9_lt (init_eC (c := 3) (by omega))
            (by dsimp only [hExprCost]; omega)
        dsimp only [hExprCost] at hrema
        have hwa_lt := (evalMemStmt_props w R A u Dc (by omega) rem9 _ wm9 om wma om rema heva
          hwm9_lt).2
        have ha_a1 : wma dvAcc1 = slot := (hfra dvAcc1 (by decide) (by decide)).trans
          ((hfr9 dvAcc1 (by decide)).trans h8_Acc1)
        obtain ⟨wmb, remb, hevb, hremb, hvb, hfrb⟩ :=
          init_assign (by omega) h2_12 dvAcc1 om rema hwa_lt
            (evalHExpr_add (init_eV ha_a1) (init_eC (c := 1) (by omega)) (by omega))
            (by dsimp only [hExprCost]; omega)
        dsimp only [hExprCost] at hremb
        exact ⟨wmb, remb, hev9.trans (hMemStmt_seq_eq (by omega) hwm9_lt heva hevb), by omega,
          by rw [if_pos hpar]; exact (hfrb dvP3 (by decide) (by decide)).trans hva,
          by dsimp only [slot']; rw [if_pos hpar]; exact hvb,
          fun x hx hne => (hfrb x hx (fun h => hne (by simp [h]))).trans
            ((hfra x hx (fun h => hne (by simp [h]))).trans (hfr9 x hx))⟩
      · rw [if_neg hpar] at hev9
        obtain ⟨wma, rema, heva, hrema, hva, hfra⟩ :=
          init_assign (by omega) h2_12 dvP3 om rem9 hwm9_lt (init_eC (c := 4) (by omega))
            (by dsimp only [hExprCost]; omega)
        dsimp only [hExprCost] at hrema
        have hwa_lt := (evalMemStmt_props w R A u Dc (by omega) rem9 _ wm9 om wma om rema heva
          hwm9_lt).2
        have ha_a1 : wma dvAcc1 = slot := (hfra dvAcc1 (by decide) (by decide)).trans
          ((hfr9 dvAcc1 (by decide)).trans h8_Acc1)
        obtain ⟨wmb, remb, hevb, hremb, hvb, hfrb⟩ :=
          init_assign (by omega) h2_12 dvAcc1 om rema hwa_lt
            (evalHExpr_sub (init_eV ha_a1) (init_eC (c := 1) (by omega))
              (by omega) (by omega) (by omega))
            (by dsimp only [hExprCost]; omega)
        dsimp only [hExprCost] at hremb
        exact ⟨wmb, remb, hev9.trans (hMemStmt_seq_eq (by omega) hwm9_lt heva hevb), by omega,
          by rw [if_neg hpar]; exact (hfrb dvP3 (by decide) (by decide)).trans hva,
          by dsimp only [slot']; rw [if_neg hpar]; exact hvb,
          fun x hx hne => (hfrb x hx (fun h => hne (by simp [h]))).trans
            ((hfra x hx (fun h => hne (by simp [h]))).trans (hfr9 x hx))⟩
    have hwm10_lt := (evalMemStmt_props w R A u Dc (by omega) rem8 _ wm8 om wm10 om rem10 hev10
      hwm8_lt).2
    have hkeep10 : ∀ x, 32 ≤ x → x ∉ [dvTmp3, dvTmp4, dvAcc1, dvP1, dvP2, dvP3] →
        wm10 x = wm x := fun x hx hn =>
      (hfr10 x hx (init_not_mem_sub hn)).trans (hkeep8 x hx (init_not_mem_sub hn))
    set j' := j ^^^ mJ
    have hj'_lt : j' < u := by
      rw [hu]
      exact Nat.xor_lt_two_pow (hu ▸ hj) (by
        dsimp only [mJ]; rw [hu]; exact Nat.mod_lt _ (Nat.two_pow_pos _))
    have hslot'_lt : slot' < 4 * L := by
      dsimp only [slot', m] at hm ⊢; split_ifs <;> omega
    have hidx_lt : hdrBits + ((j' * (4 * L) + slot') * rowW + d) * w + b < 2 ^ (w - 1) :=
      traceInputBitIdx_lt hL (le_of_lt hTrW) hj'_lt hslot'_lt hd hb
    have hidx1 : j' * (4 * L) + slot' ≤ (j' * (4 * L) + slot') * rowW :=
      Nat.le_mul_of_pos_right _ hrow_pos
    have hidx2 : (j' * (4 * L) + slot') * rowW + d ≤ ((j' * (4 * L) + slot') * rowW + d) * w :=
      Nat.le_mul_of_pos_right _ (by omega)
    have h10_T4 : wm10 dvTmp4 = j' := (hfr10 dvTmp4 (by decide) (by decide)).trans hv8
    have h10_L : wm10 dvL = L := (hkeep10 dvL (by decide) (by decide)).trans hL_m
    obtain ⟨wm11, rem11, hev11, hrem11, hv11, hfr11⟩ :=
      init_assign (by omega) h2_12 dvTmp5 om rem10 hwm10_lt
        (evalHExpr_add
          (evalHExpr_mul (init_eV h10_T4)
            (evalHExpr_mul (init_eC (c := 4) (by omega)) (init_eV h10_L) (by omega) (by omega))
            (by omega) h4L_half)
          (init_eV hv10_a1) (by omega))
        (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hrem11
    have hwm11_lt := (evalMemStmt_props w R A u Dc (by omega) rem10 _ wm10 om wm11 om rem11 hev11
      hwm10_lt).2
    have hkeep11 : ∀ x, 32 ≤ x →
        x ∉ [dvTmp3, dvTmp4, dvTmp5, dvAcc1, dvP1, dvP2, dvP3] → wm11 x = wm x :=
      fun x hx hn => (hfr11 x hx (fun h => hn (by simp [h]))).trans
        (hkeep10 x hx (init_not_mem_sub hn))
    have h11_T2 : wm11 dvTmp2 = hdrBits := (hkeep11 dvTmp2 (by decide) (by decide)).trans hHdr
    have h11_RW : wm11 dvWUMaskPtr = rowW := (hkeep11 dvWUMaskPtr (by decide) (by decide)).trans hRW
    have h11_T7 : wm11 dvTmp7 = d := (hkeep11 dvTmp7 (by decide) (by decide)).trans hD
    have h11_W : wm11 dvW = w := (hkeep11 dvW (by decide) (by decide)).trans hW
    have h11_T6 : wm11 dvTmp6 = b := (hkeep11 dvTmp6 (by decide) (by decide)).trans hB
    obtain ⟨wm12, rem12, hev12, hrem12, hv12, hfr12⟩ :=
      init_assign (by omega) h2_12 dvP0 om rem11 hwm11_lt
        (evalHExpr_add (init_eV h11_T2)
          (evalHExpr_add
            (evalHExpr_mul
              (evalHExpr_add
                (evalHExpr_mul (init_eV hv11) (init_eV h11_RW) (by omega) hrow_half)
                (init_eV h11_T7) (by omega))
              (init_eV h11_W) (by omega) hw_half)
            (init_eV h11_T6) (by omega))
          (by omega))
        (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hrem12
    have h_tail : evalMemStmt w R A u Dc commBody wm2 om rem2 = some (wm12, om, rem12) :=
      hMemStmt_seq_eq (by omega) hwm2_lt hev4
        (hMemStmt_seq_eq (by omega) hwm4_lt hev5
          (hMemStmt_seq_eq (by omega) hwm5_lt hev6
            (hMemStmt_seq_eq (by omega) hwm6_lt hev7
              (hMemStmt_seq_eq (by omega) hwm7_lt hev8
                (hMemStmt_seq_eq (by omega) hwm8_lt hev10
                  (hMemStmt_seq_eq (by omega) hwm10_lt hev11 hev12))))))
    have hkeep12 : ∀ x, 32 ≤ x →
        x ∉ [dvTmp3, dvTmp4, dvTmp5, dvAcc1, dvP0, dvP1, dvP2, dvP3] → wm12 x = wm x :=
      fun x hx hn => (hfr12 x hx (fun h => hn (by simp [h]))).trans
        (hkeep11 x hx (init_not_mem_sub hn))
    refine ⟨wm12, rem12, hMemStmt_seq_eq (by omega) hwm hev1 (hev2.trans h_tail),
      Nat.sub_le_iff_le_add.mpr (by
        have hrem4' := Nat.sub_le_iff_le_add.mp hrem4
        have hrem10' := Nat.sub_le_iff_le_add.mp hrem10
        linarith only [hw, hrem1, hrem2, hrem4', hrem5, hrem6, hrem7, hrem8, hrem9,
          hrem10', hrem11, hrem12]), hkeep12, ?_⟩
    dsimp only; rw [if_pos hm]
    refine ⟨(hfr12 dvP3 (by decide) (by decide)).trans
        ((hfr11 dvP3 (by decide) (by decide)).trans hv10_p3),
      (hfr12 dvP2 (by decide) (by decide)).trans ((hfr11 dvP2 (by decide) (by decide)).trans
        ((hfr10 dvP2 (by decide) (by decide)).trans ((hfr8 dvP2 (by decide) (by decide)).trans
          ((hfr7 dvP2 (by decide) (by decide)).trans ((hfr6 dvP2 (by decide) (by decide)).trans
            hv5))))),
      (hfr12 dvP1 (by decide) (by decide)).trans ((hfr11 dvP1 (by decide) (by decide)).trans
        ((hfr10 dvP1 (by decide) (by decide)).trans ((hfr8 dvP1 (by decide) (by decide)).trans
          ((hfr7 dvP1 (by decide) (by decide)).trans hv6)))), ?_⟩
    rw [hv12]; unfold traceInputBitIdx; dsimp only [hdrBits, rowW]; ring
  · rw [if_neg hm, if_pos rfl] at hev2
    have hnop : evalMemStmt w R A u Dc .nop wm2 om rem2 = some (wm2, om, rem2) := by
      simp [evalMemStmt]
    refine ⟨wm2, rem2, hMemStmt_seq_eq (by omega) hwm hev1 (hev2.trans hnop),
      by omega, fun x hx hnot => (hfr2 x hx).trans (hfr1 x hx (fun h => hnot (by simp [h]))), ?_⟩
    dsimp only; rw [if_neg hm]
    exact ⟨(hfr2 dvP3 (by decide)).trans (hfr1 dvP3 (by decide) (by decide)),
      (hfr2 dvP2 (by decide)).trans (hfr1 dvP2 (by decide) (by decide)),
      (hfr2 dvP1 (by decide)).trans (hfr1 dvP1 (by decide) (by decide)),
      (hfr2 dvP0 (by decide)).trans (hfr1 dvP0 (by decide) (by decide))⟩

lemma trace_k_decomp {w A u L k : ℕ} (_hw : 0 < w)
    (hk1 : (4 + A) * w ≤ k) :
    let rw := 31 + 5 * Compression.bitonicLayerCount L
    let pos := k - (4 + A) * w
    let wp := pos / w
    let b := pos % w
    let d := wp % rw
    let slot := (wp / rw) % (4 * L)
    let j := (wp / rw) / (4 * L)
    k = traceInputBitIdx w A u L j slot d b := by
  intro rowW pos wp b d slot j
  unfold traceInputBitIdx
  have h1 : j * (4 * L) + slot = wp / rowW := by
    dsimp only [j, slot]; rw [Nat.mul_comm, Nat.div_add_mod]
  have h2 : (j * (4 * L) + slot) * rowW + d = wp := by
    rw [h1]; dsimp only [d]; rw [Nat.mul_comm, Nat.div_add_mod]
  have h3 : ((j * (4 * L) + slot) * rowW + d) * w + b = pos := by
    rw [h2]; dsimp only [b, wp]; rw [Nat.mul_comm, Nat.div_add_mod]
  dsimp only [rowW] at h3
  rw [Nat.add_assoc, h3]; dsimp only [pos]; omega

private lemma evalMemStmt_hDecodeTracePin_branch {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 12 ≤ w)
    {eBeta eHigh eu L k : ℕ}
    (hL : 1 ≤ L) (hLw : L < w - 1) (h2Lw : 2 ^ L < 2 ^ (w - 1))
    (hE : eBeta + eHigh + eu = L) (hR : R = 2 ^ (eBeta + eHigh)) (hu : u = 2 ^ eu)
    (hTrW : (4 + A) * w + 4 * L * u * (31 + 5 * Compression.bitonicLayerCount L) * w <
      2 ^ (w - 1))
    (hcond : 0 < w ∧ 0 < L ∧ (4 + A) * w ≤ k ∧
      k < (4 + A) * w + 4 * L * u * (31 + 5 * Compression.bitonicLayerCount L) * w)
    {wm om : ℕ → ℕ} {rem : ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (hK : wm dvTmp1 = k) (hW : wm dvW = w) (hL_m : wm dvL = L)
    (hB0_m : wm dvB0 = 2 ^ eBeta) (hR_m : wm dvR = R) (hU_m : wm dvU = u)
    (hJob_m : wm dvJobOutPtr = 2 ^ eHigh)
    (hRW : wm dvWUMaskPtr = 31 + 5 * Compression.bitonicLayerCount L)
    (hHdr : wm dvTmp2 = (4 + A) * w)
    (hP1 : wm dvP1 = 0) (hP3 : wm dvP3 = 0)
    (hB : wm dvTmp6 = (k - (4 + A) * w) % w)
    (hD : wm dvTmp7 = ((k - (4 + A) * w) / w) % (31 + 5 * Compression.bitonicLayerCount L))
    (hSl : wm dvAcc1 =
      (((k - (4 + A) * w) / w) / (31 + 5 * Compression.bitonicLayerCount L)) % (4 * L))
    (hJ : wm dvAcc2 =
      (((k - (4 + A) * w) / w) / (31 + 5 * Compression.bitonicLayerCount L)) / (4 * L))
    (hrem : 1200 * w + 2600 ≤ rem) :
    ∃ wmF remF,
      evalMemStmt w R A u Dc
        (hIfZero (eV dvAcc1)
          (mSeqList [
            hAssign dvP3 (eC 1),
            hAssign dvP0 (eAdd (eV dvTmp1) (eMul (eV dvWUMaskPtr) (eV dvW)))
          ])
          (hIfZero (eSub (eV dvAcc1) (eC 1))
            (mSeqList [
              hAssign dvP3 (eC 2),
              hAssign dvP0 (eSub (eV dvTmp1) (eMul (eV dvWUMaskPtr) (eV dvW)))
            ])
            hDecodeTraceComm)) wm om rem = some (wmF, om, remF) ∧
      rem - (1200 * w + 2600) ≤ remF ∧
      (∀ x, 32 ≤ x →
        x ∉ [dvTmp3, dvTmp4, dvTmp5, dvAcc1, dvP0, dvP1, dvP2, dvP3] → wmF x = wm x) ∧
      (match traceBitSlotInfo w A u L k with
       | none => wmF dvP3 = 0
       | some (.local0 j0 d0 b0) => wmF dvP3 = 1 ∧ wmF dvP1 = 0 ∧
           wmF dvP0 = traceInputBitIdx w A u L j0.val 1 d0.val b0.val
       | some (.local1 j0 d0 b0) => wmF dvP3 = 2 ∧
           wmF dvP0 = traceInputBitIdx w A u L j0.val 0 d0.val b0.val
       | some (.commSend j0 m0 d0 b0) =>
           let mask := (diagMaskList L).getD m0.val 0
           let mJ := (mask / R) % u
           wmF dvP3 = 3 ∧
           wmF dvP2 = mask % 2 ^ eBeta ∧
           wmF dvP1 = (mask / 2 ^ eBeta) % 2 ^ eHigh ∧
           wmF dvP0 = traceInputBitIdx w A u L (j0.val ^^^ mJ) (3 + 2 * m0.val) d0.val b0.val
       | some (.commRecv j0 m0 d0 b0) =>
           let mask := (diagMaskList L).getD m0.val 0
           let mJ := (mask / R) % u
           wmF dvP3 = 4 ∧
           wmF dvP2 = mask % 2 ^ eBeta ∧
           wmF dvP1 = (mask / 2 ^ eBeta) % 2 ^ eHigh ∧
           wmF dvP0 =
             traceInputBitIdx w A u L (j0.val ^^^ mJ) (2 + 2 * m0.val) d0.val b0.val) := by
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ (w - 1) * 2 = 2 ^ w := by rw [← Nat.pow_succ]; congr 1; omega
  set rowW := 31 + 5 * Compression.bitonicLayerCount L
  set hdrBits := (4 + A) * w
  set pos := k - hdrBits
  set wp := pos / w
  set b := pos % w
  set d := wp % rowW
  set slot := (wp / rowW) % (4 * L)
  set j := (wp / rowW) / (4 * L)
  have hw_half : w < 2 ^ (w - 1) := by
    have := Nat.le_mul_of_pos_left w (show 0 < 4 + A by omega); omega
  have hwp_lt : wp < 4 * L * u * rowW := (Nat.div_lt_iff_lt_mul hcond.1).mpr (by omega)
  have hj_lt : j < u := (Nat.div_lt_iff_lt_mul (by omega : 0 < 4 * L)).mpr
    ((Nat.div_lt_iff_lt_mul (by omega : 0 < rowW)).mpr
      (by rw [show u * (4 * L) * rowW = 4 * L * u * rowW by ring]; exact hwp_lt))
  have hd_lt : d < rowW := Nat.mod_lt _ (by omega)
  have hb_lt : b < w := Nat.mod_lt _ hcond.1
  have hslot_lt : slot < 4 * L := Nat.mod_lt _ (by omega)
  have hslot_w : slot < 2 ^ w := hSl ▸ hwm dvAcc1
  have hk_de : k = traceInputBitIdx w A u L j slot d b :=
    trace_k_decomp (u := u) (L := L) hcond.1 hcond.2.2.1
  obtain ⟨wmB, remB, hevB, hremB, hB_lt, hfrB⟩ :=
    init_ifZero (by omega) h2_12
      (mSeqList [
        hAssign dvP3 (eC 1),
        hAssign dvP0 (eAdd (eV dvTmp1) (eMul (eV dvWUMaskPtr) (eV dvW))) ])
      (hIfZero (eSub (eV dvAcc1) (eC 1))
        (mSeqList [
          hAssign dvP3 (eC 2),
          hAssign dvP0 (eSub (eV dvTmp1) (eMul (eV dvWUMaskPtr) (eV dvW))) ])
        hDecodeTraceComm)
      om rem hwm (init_eV hSl) (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hremB
  have htb : traceBitSlotInfo w A u L k =
      if slot = 0 then some (.local0 ⟨j, hj_lt⟩ ⟨d, hd_lt⟩ ⟨b, hb_lt⟩)
      else if slot = 1 then some (.local1 ⟨j, hj_lt⟩ ⟨d, hd_lt⟩ ⟨b, hb_lt⟩)
      else
        if hm : (slot - 2) / 2 < 2 * L - 1 then
          if slot % 2 = 0 then
            some (.commSend ⟨j, hj_lt⟩ ⟨(slot - 2) / 2, hm⟩ ⟨d, hd_lt⟩ ⟨b, hb_lt⟩)
          else
            some (.commRecv ⟨j, hj_lt⟩ ⟨(slot - 2) / 2, hm⟩ ⟨d, hd_lt⟩ ⟨b, hb_lt⟩)
        else none := traceBitSlotInfo_eq_body hcond
  rw [htb]
  by_cases hs0 : slot = 0
  · rw [if_pos hs0] at hevB ⊢
    obtain ⟨wma, rema, heva, hrema, hva, hfra⟩ :=
      init_assign (by omega) h2_12 dvP3 om remB hB_lt (init_eC (c := 1) (by omega))
        (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hrema
    have hwa_lt := (evalMemStmt_props w R A u Dc (by omega) remB _ wmB om wma om rema heva hB_lt).2
    have ha_k : wma dvTmp1 = k :=
      (hfra dvTmp1 (by decide) (by decide)).trans ((hfrB dvTmp1 (by decide)).trans hK)
    have ha_rw : wma dvWUMaskPtr = rowW :=
      (hfra dvWUMaskPtr (by decide) (by decide)).trans ((hfrB dvWUMaskPtr (by decide)).trans hRW)
    have ha_w : wma dvW = w :=
      (hfra dvW (by decide) (by decide)).trans ((hfrB dvW (by decide)).trans hW)
    have hnext : k + rowW * w = traceInputBitIdx w A u L j 1 d b := by
      rw [hk_de, hs0]; unfold traceInputBitIdx; dsimp only [rowW]; ring
    have hadd_lt : k + rowW * w < 2 ^ w := by
      have := traceInputBitIdx_lt hL (le_of_lt hTrW) hj_lt (show 1 < 4 * L by omega) hd_lt hb_lt
      omega
    obtain ⟨wmb, remb, hevb, hremb, hvb, hfrb⟩ :=
      init_assign (by omega) h2_12 dvP0 om rema hwa_lt
        (evalHExpr_add (init_eV ha_k)
          (evalHExpr_mul (init_eV ha_rw) (init_eV ha_w) (by omega) hw_half) hadd_lt)
        (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hremb
    exact ⟨wmb, remb, hevB.trans (hMemStmt_seq_eq (by omega) hB_lt heva hevb), by omega,
      fun x hx hn => (hfrb x hx (fun h => hn (by simp [h]))).trans
        ((hfra x hx (fun h => hn (by simp [h]))).trans (hfrB x hx)),
      (hfrb dvP3 (by decide) (by decide)).trans hva,
      (hfrb dvP1 (by decide) (by decide)).trans
        ((hfra dvP1 (by decide) (by decide)).trans ((hfrB dvP1 (by decide)).trans hP1)),
      hvb.trans hnext⟩
  · rw [if_neg hs0] at hevB
    have hB_a1 : wmB dvAcc1 = slot := (hfrB dvAcc1 (by decide)).trans hSl
    have he_s1 : evalHExpr w R A Dc wmB (eSub (eV dvAcc1) (eC 1)) = some (slot - 1) :=
      evalHExpr_sub (init_eV hB_a1) (init_eC (by omega)) hslot_w (by omega) (by omega)
    obtain ⟨wmC, remC, hevC, hremC, hC_lt, hfrC⟩ :=
      init_ifZero (by omega) h2_12
        (mSeqList [
          hAssign dvP3 (eC 2),
          hAssign dvP0 (eSub (eV dvTmp1) (eMul (eV dvWUMaskPtr) (eV dvW))) ])
        hDecodeTraceComm om remB hB_lt he_s1 (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hremC
    have hC_fr : ∀ x, 32 ≤ x → wmC x = wm x := fun x hx => (hfrC x hx).trans (hfrB x hx)
    by_cases hs1 : slot = 1
    · rw [if_pos (by omega)] at hevC
      rw [if_neg hs0, if_pos hs1]
      obtain ⟨wma, rema, heva, hrema, hva, hfra⟩ :=
        init_assign (by omega) h2_12 dvP3 om remC hC_lt (init_eC (c := 2) (by omega))
          (by dsimp only [hExprCost]; omega)
      dsimp only [hExprCost] at hrema
      have hwa_lt := (evalMemStmt_props w R A u Dc (by omega) remC _ wmC om wma om rema heva
        hC_lt).2
      have ha_k : wma dvTmp1 = k :=
        (hfra dvTmp1 (by decide) (by decide)).trans ((hC_fr dvTmp1 (by decide)).trans hK)
      have ha_rw : wma dvWUMaskPtr = rowW :=
        (hfra dvWUMaskPtr (by decide) (by decide)).trans ((hC_fr dvWUMaskPtr (by decide)).trans hRW)
      have ha_w : wma dvW = w :=
        (hfra dvW (by decide) (by decide)).trans ((hC_fr dvW (by decide)).trans hW)
      have hprev : k = traceInputBitIdx w A u L j 0 d b + rowW * w := by
        rw [hk_de, hs1]; unfold traceInputBitIdx; dsimp only [rowW]; ring
      obtain ⟨wmb, remb, hevb, hremb, hvb, hfrb⟩ :=
        init_assign (by omega) h2_12 dvP0 om rema hwa_lt
          (evalHExpr_sub (init_eV ha_k)
            (evalHExpr_mul (init_eV ha_rw) (init_eV ha_w) (by omega) hw_half)
            (by omega) (by omega) (by omega))
          (by dsimp only [hExprCost]; omega)
      dsimp only [hExprCost] at hremb
      exact ⟨wmb, remb, hevB.trans (hevC.trans (hMemStmt_seq_eq (by omega) hC_lt heva hevb)),
        by omega,
        fun x hx hn => (hfrb x hx (fun h => hn (by simp [h]))).trans
          ((hfra x hx (fun h => hn (by simp [h]))).trans (hC_fr x hx)),
        (hfrb dvP3 (by decide) (by decide)).trans hva,
        by dsimp only; rw [hvb, hprev, Nat.add_sub_cancel]⟩
    · rw [if_neg (by omega)] at hevC
      obtain ⟨wmD, remD, hevD, hremD, hD_fr, hD_sp⟩ :=
        evalMemStmt_hDecodeTraceComm (om := om) (rem := remC) hw hL hLw h2Lw hE hR hu
          hj_lt (by omega) hslot_lt hd_lt hb_lt hTrW hC_lt
          ((hC_fr dvW (by decide)).trans hW)
          ((hC_fr dvL (by decide)).trans hL_m)
          ((hC_fr dvB0 (by decide)).trans hB0_m)
          ((hC_fr dvR (by decide)).trans hR_m)
          ((hC_fr dvU (by decide)).trans hU_m)
          ((hC_fr dvJobOutPtr (by decide)).trans hJob_m)
          ((hC_fr dvWUMaskPtr (by decide)).trans hRW)
          ((hC_fr dvTmp2 (by decide)).trans hHdr)
          ((hC_fr dvTmp6 (by decide)).trans hB)
          ((hC_fr dvTmp7 (by decide)).trans hD)
          ((hC_fr dvAcc1 (by decide)).trans hSl)
          ((hC_fr dvAcc2 (by decide)).trans hJ)
          (by omega)
      refine ⟨wmD, remD, hevB.trans (hevC.trans hevD),
        Nat.sub_le_iff_le_add.mpr (by
          have hremD' := Nat.sub_le_iff_le_add.mp hremD
          linarith only [hremB, hremC, hremD']),
        fun x hx hn => (hD_fr x hx hn).trans (hC_fr x hx), ?_⟩
      rw [if_neg hs0, if_neg hs1]
      dsimp only at hD_sp
      by_cases hm : (slot - 2) / 2 < 2 * L - 1
      · rw [dif_pos hm]; rw [if_pos hm] at hD_sp
        by_cases hpar : slot % 2 = 0
        · rw [if_pos hpar]
          simp only [if_pos hpar] at hD_sp
          rw [show slot + 1 = 3 + 2 * ((slot - 2) / 2) by omega] at hD_sp
          exact hD_sp
        · rw [if_neg hpar]
          simp only [if_neg hpar] at hD_sp
          rw [show slot - 1 = 2 + 2 * ((slot - 2) / 2) by omega] at hD_sp
          exact hD_sp
      · rw [dif_neg hm]; rw [if_neg hm] at hD_sp
        exact hD_sp.1.trans ((hC_fr dvP3 (by decide)).trans hP3)

lemma evalMemStmt_hDecodeTracePin {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 12 ≤ w)
    {eBeta eHigh eu L k : ℕ}
    (hL : 1 ≤ L) (hLw : L < w - 1) (h2Lw : 2 ^ L < 2 ^ (w - 1))
    (hE : eBeta + eHigh + eu = L) (hR : R = 2 ^ (eBeta + eHigh)) (hu : u = 2 ^ eu)
    (hk : k < 2 ^ (w - 1))
    (hTrW : (4 + A) * w + 4 * L * u * (31 + 5 * Compression.bitonicLayerCount L) * w <
      2 ^ (w - 1))
    {wm om : ℕ → ℕ} {rem : ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (hK : wm dvTmp1 = k) (hW : wm dvW = w) (hA : wm dvA = A) (hL_m : wm dvL = L)
    (hB0_m : wm dvB0 = 2 ^ eBeta) (hR_m : wm dvR = R) (hU_m : wm dvU = u)
    (hJob_m : wm dvJobOutPtr = 2 ^ eHigh)
    (hRW : wm dvWUMaskPtr = 31 + 5 * Compression.bitonicLayerCount L)
    (hrem : decodeTraceCost w ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc hDecodeTracePin wm om rem = some (wm', om, rem') ∧
      rem - decodeTraceCost w ≤ rem' ∧
      (∀ x, 32 ≤ x →
        x ∉ [dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8, dvAcc1, dvAcc2,
          dvP0, dvP1, dvP2, dvP3] → wm' x = wm x) ∧
      (match traceBitSlotInfo w A u L k with
       | none => wm' dvP3 = 0
       | some (.local0 j d b) => wm' dvP3 = 1 ∧ wm' dvP1 = 0 ∧
           wm' dvP0 = traceInputBitIdx w A u L j.val 1 d.val b.val
       | some (.local1 j d b) => wm' dvP3 = 2 ∧
           wm' dvP0 = traceInputBitIdx w A u L j.val 0 d.val b.val
       | some (.commSend j m d b) =>
           let mask := (diagMaskList L).getD m.val 0
           let mJ := (mask / R) % u
           wm' dvP3 = 3 ∧
           wm' dvP2 = mask % 2 ^ eBeta ∧
           wm' dvP1 = (mask / 2 ^ eBeta) % 2 ^ eHigh ∧
           wm' dvP0 = traceInputBitIdx w A u L (j.val ^^^ mJ) (3 + 2 * m.val) d.val b.val
       | some (.commRecv j m d b) =>
           let mask := (diagMaskList L).getD m.val 0
           let mJ := (mask / R) % u
           wm' dvP3 = 4 ∧
           wm' dvP2 = mask % 2 ^ eBeta ∧
           wm' dvP1 = (mask / 2 ^ eBeta) % 2 ^ eHigh ∧
           wm' dvP0 = traceInputBitIdx w A u L (j.val ^^^ mJ) (2 + 2 * m.val) d.val b.val) := by
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ (w - 1) * 2 = 2 ^ w := by rw [← Nat.pow_succ]; congr 1; omega
  dsimp only [decodeTraceCost] at hrem ⊢
  set rowW := 31 + 5 * Compression.bitonicLayerCount L
  set hdrBits := (4 + A) * w
  set traceBits := 4 * L * u * rowW * w
  have hu_pos : 0 < u := by rw [hu]; exact Nat.two_pow_pos _
  have hrow_pos : 0 < rowW := by dsimp only [rowW]; omega
  have hw_half : w < 2 ^ (w - 1) := by
    have := Nat.le_mul_of_pos_left w (show 0 < 4 + A by omega); omega
  have h4A_half : 4 + A < 2 ^ (w - 1) := by
    have := Nat.le_mul_of_pos_right (4 + A) (show 0 < w by omega); omega
  have h4Lur_half : 4 * L * u * rowW < 2 ^ (w - 1) := by
    have := Nat.le_mul_of_pos_right (4 * L * u * rowW) (show 0 < w by omega); omega
  have h4Lu_half : 4 * L * u < 2 ^ (w - 1) := by
    have := Nat.le_mul_of_pos_right (4 * L * u) hrow_pos; omega
  have h4L_half : 4 * L < 2 ^ (w - 1) := by
    have := Nat.le_mul_of_pos_right (4 * L) hu_pos; omega
  have hrow_half : rowW < 2 ^ (w - 1) := by
    have := Nat.le_mul_of_pos_left rowW (Nat.mul_pos (show 0 < 4 * L by omega) hu_pos); omega
  have hu_half : u < 2 ^ (w - 1) := by
    rw [hu]; exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) h2Lw
  obtain ⟨wm0, rem0, hev0, hrem0, h0_p3, hfr0⟩ :=
    init_assign (by omega) h2_12 dvP3 om rem hwm (init_eC (c := 0) (by omega))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem0
  have h0_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm0 om rem0 hev0 hwm).2
  obtain ⟨wm1, rem1, hev1, hrem1, _, hfr1⟩ :=
    init_assign (by omega) h2_12 dvP0 om rem0 h0_lt (init_eC (c := 0) (by omega))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem1
  have h1_lt := (evalMemStmt_props w R A u Dc (by omega) rem0 _ wm0 om wm1 om rem1 hev1 h0_lt).2
  obtain ⟨wm2, rem2, hev2, hrem2, h2_p1, hfr2⟩ :=
    init_assign (by omega) h2_12 dvP1 om rem1 h1_lt (init_eC (c := 0) (by omega))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem2
  have h2_lt := (evalMemStmt_props w R A u Dc (by omega) rem1 _ wm1 om wm2 om rem2 hev2 h1_lt).2
  obtain ⟨wm3, rem3, hev3, hrem3, _, hfr3⟩ :=
    init_assign (by omega) h2_12 dvP2 om rem2 h2_lt (init_eC (c := 0) (by omega))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem3
  have h3_lt := (evalMemStmt_props w R A u Dc (by omega) rem2 _ wm2 om wm3 om rem3 hev3 h2_lt).2
  have hkeep3 : ∀ x, 32 ≤ x → x ∉ [dvP0, dvP1, dvP2, dvP3] → wm3 x = wm x := fun x hx hn =>
    (hfr3 x hx (fun h => hn (by simp [h]))).trans ((hfr2 x hx (fun h => hn (by simp [h]))).trans
      ((hfr1 x hx (fun h => hn (by simp [h]))).trans (hfr0 x hx (fun h => hn (by simp [h])))))
  obtain ⟨wm4, rem4, hev4, hrem4, h4_t2, hfr4⟩ :=
    init_assign (by omega) h2_12 dvTmp2 om rem3 h3_lt
      (evalHExpr_mul
        (evalHExpr_add (init_eC (c := 4) (by omega))
          (init_eV ((hkeep3 dvA (by decide) (by decide)).trans hA)) (by omega))
        (init_eV ((hkeep3 dvW (by decide) (by decide)).trans hW)) (by omega) hw_half)
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem4
  have h4_lt := (evalMemStmt_props w R A u Dc (by omega) rem3 _ wm3 om wm4 om rem4 hev4 h3_lt).2
  have hkeep4 : ∀ x, 32 ≤ x → x ∉ [dvTmp2, dvP0, dvP1, dvP2, dvP3] → wm4 x = wm x :=
    fun x hx hn => (hfr4 x hx (fun h => hn (by simp [h]))).trans
      (hkeep3 x hx (init_not_mem_sub hn))
  obtain ⟨wm5, rem5, hev5, hrem5, h5_t3, hfr5⟩ :=
    init_assign (by omega) h2_12 dvTmp3 om rem4 h4_lt
      (evalHExpr_mul
        (evalHExpr_mul
          (evalHExpr_mul
            (evalHExpr_mul (init_eC (c := 4) (by omega))
              (init_eV ((hkeep4 dvL (by decide) (by decide)).trans hL_m)) (by omega) (by omega))
            (init_eV ((hkeep4 dvU (by decide) (by decide)).trans hU_m)) (by omega) hu_half)
          (init_eV ((hkeep4 dvWUMaskPtr (by decide) (by decide)).trans hRW)) (by omega) hrow_half)
        (init_eV ((hkeep4 dvW (by decide) (by decide)).trans hW)) (by omega) hw_half)
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem5
  have h5_lt := (evalMemStmt_props w R A u Dc (by omega) rem4 _ wm4 om wm5 om rem5 hev5 h4_lt).2
  have hkeep5 : ∀ x, 32 ≤ x → x ∉ [dvTmp2, dvTmp3, dvP0, dvP1, dvP2, dvP3] → wm5 x = wm x :=
    fun x hx hn => (hfr5 x hx (fun h => hn (by simp [h]))).trans
      (hkeep4 x hx (init_not_mem_sub hn))
  have h5_p3 : wm5 dvP3 = 0 := (hfr5 dvP3 (by decide) (by decide)).trans
    ((hfr4 dvP3 (by decide) (by decide)).trans ((hfr3 dvP3 (by decide) (by decide)).trans
      ((hfr2 dvP3 (by decide) (by decide)).trans ((hfr1 dvP3 (by decide) (by decide)).trans
        h0_p3))))
  have h5_p1 : wm5 dvP1 = 0 := (hfr5 dvP1 (by decide) (by decide)).trans
    ((hfr4 dvP1 (by decide) (by decide)).trans ((hfr3 dvP1 (by decide) (by decide)).trans h2_p1))
  have h5_T2 : wm5 dvTmp2 = hdrBits := (hfr5 dvTmp2 (by decide) (by decide)).trans h4_t2
  let innerBody : MemStmt := mSeqList [
    hAssign dvTmp4 (eSub (eV dvTmp1) (eV dvTmp2)),
    hAssign dvTmp5 (eDiv (eV dvTmp4) (eV dvW)),
    hAssign dvTmp6 (eMod (eV dvTmp4) (eV dvW)),
    hAssign dvTmp7 (eMod (eV dvTmp5) (eV dvWUMaskPtr)),
    hAssign dvTmp8 (eDiv (eV dvTmp5) (eV dvWUMaskPtr)),
    hAssign dvAcc1 (eMod (eV dvTmp8) (eMul (eC 4) (eV dvL))),
    hAssign dvAcc2 (eDiv (eV dvTmp8) (eMul (eC 4) (eV dvL))),
    hIfZero (eV dvAcc1)
      (mSeqList [
        hAssign dvP3 (eC 1),
        hAssign dvP0 (eAdd (eV dvTmp1) (eMul (eV dvWUMaskPtr) (eV dvW))) ])
      (hIfZero (eSub (eV dvAcc1) (eC 1))
        (mSeqList [
          hAssign dvP3 (eC 2),
          hAssign dvP0 (eSub (eV dvTmp1) (eMul (eV dvWUMaskPtr) (eV dvW))) ])
        hDecodeTraceComm) ]
  let outerIf : MemStmt :=
    hIfZero (eUlt (eV dvTmp1) (eV dvTmp2))
      (hIfZero (eUlt (eV dvTmp1) (eAdd (eV dvTmp2) (eV dvTmp3))) .nop innerBody) .nop
  have hwrap : ∀ {wf rf}, evalMemStmt w R A u Dc outerIf wm5 om rem5 = some (wf, om, rf) →
      evalMemStmt w R A u Dc hDecodeTracePin wm om rem = some (wf, om, rf) := fun ht =>
    hMemStmt_seq_eq (by omega) hwm hev0
      (hMemStmt_seq_eq (by omega) h0_lt hev1
        (hMemStmt_seq_eq (by omega) h1_lt hev2
          (hMemStmt_seq_eq (by omega) h2_lt hev3
            (hMemStmt_seq_eq (by omega) h3_lt hev4
              (hMemStmt_seq_eq (by omega) h4_lt hev5 ht)))))
  have he_ult1 : evalHExpr w R A Dc wm5 (eUlt (eV dvTmp1) (eV dvTmp2)) =
      some (if k < hdrBits then 1 else 0) :=
    evalHExpr_ult (init_eV ((hkeep5 dvTmp1 (by decide) (by decide)).trans hK)) (init_eV h5_T2)
  obtain ⟨wm6, rem6, hev6, hrem6, h6_lt, hfr6⟩ :=
    init_ifZero (by omega) h2_12
      (hIfZero (eUlt (eV dvTmp1) (eAdd (eV dvTmp2) (eV dvTmp3))) .nop innerBody) .nop
      om rem5 h5_lt he_ult1 (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem6
  have hkeep6 : ∀ x, 32 ≤ x → x ∉ [dvTmp2, dvTmp3, dvP0, dvP1, dvP2, dvP3] → wm6 x = wm x :=
    fun x hx hn => (hfr6 x hx).trans (hkeep5 x hx hn)
  by_cases hkh : k < hdrBits
  · rw [if_pos hkh, if_neg (by decide)] at hev6
    have hnop : evalMemStmt w R A u Dc .nop wm6 om rem6 = some (wm6, om, rem6) := by
      simp [evalMemStmt]
    rw [traceBitSlotInfo_eq_none (by intro h; omega)]
    exact ⟨wm6, rem6, hwrap (hev6.trans hnop), by omega,
      fun x hx hn => hkeep6 x hx (init_not_mem_sub hn),
      (hfr6 dvP3 (by decide)).trans h5_p3⟩
  · rw [if_neg hkh, if_pos rfl] at hev6
    have h6_T2 : wm6 dvTmp2 = hdrBits := (hfr6 dvTmp2 (by decide)).trans h5_T2
    have h6_T3 : wm6 dvTmp3 = traceBits := (hfr6 dvTmp3 (by decide)).trans h5_t3
    have he_ult2 : evalHExpr w R A Dc wm6 (eUlt (eV dvTmp1) (eAdd (eV dvTmp2) (eV dvTmp3))) =
        some (if k < hdrBits + traceBits then 1 else 0) :=
      evalHExpr_ult (init_eV ((hkeep6 dvTmp1 (by decide) (by decide)).trans hK))
        (evalHExpr_add (init_eV h6_T2) (init_eV h6_T3) (by omega))
    obtain ⟨wm7, rem7, hev7, hrem7, h7_lt, hfr7⟩ :=
      init_ifZero (by omega) h2_12 .nop innerBody om rem6 h6_lt he_ult2
        (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hrem7
    have hkeep7 : ∀ x, 32 ≤ x → x ∉ [dvTmp2, dvTmp3, dvP0, dvP1, dvP2, dvP3] → wm7 x = wm x :=
      fun x hx hn => (hfr7 x hx).trans (hkeep6 x hx hn)
    by_cases hkht : k < hdrBits + traceBits
    · rw [if_pos hkht, if_neg (by decide)] at hev7
      have hcond : 0 < w ∧ 0 < L ∧ hdrBits ≤ k ∧ k < hdrBits + traceBits :=
        ⟨by omega, hL, by omega, hkht⟩
      set pos := k - hdrBits
      set wp := pos / w
      set slotJ := wp / rowW
      have hpos_half : pos < 2 ^ (w - 1) := by omega
      have hwp_half : wp < 2 ^ (w - 1) := lt_of_le_of_lt (Nat.div_le_self _ _) hpos_half
      have hsj_half : slotJ < 2 ^ (w - 1) := lt_of_le_of_lt (Nat.div_le_self _ _) hwp_half
      obtain ⟨wm8, rem8, hev8, hrem8, hv8, hfr8⟩ :=
        init_assign (by omega) h2_12 dvTmp4 om rem7 h7_lt
          (evalHExpr_sub (init_eV ((hkeep7 dvTmp1 (by decide) (by decide)).trans hK))
            (init_eV ((hfr7 dvTmp2 (by decide)).trans h6_T2)) (by omega) (by omega) (by omega))
          (by dsimp only [hExprCost]; omega)
      dsimp only [hExprCost] at hrem8
      have h8_lt := (evalMemStmt_props w R A u Dc (by omega) rem7 _ wm7 om wm8 om rem8 hev8
        h7_lt).2
      have h8_W : wm8 dvW = w := (hfr8 dvW (by decide) (by decide)).trans
        ((hkeep7 dvW (by decide) (by decide)).trans hW)
      obtain ⟨wm9, rem9, hev9, hrem9, hv9, hfr9⟩ :=
        init_assign (by omega) h2_12 dvTmp5 om rem8 h8_lt
          (evalHExpr_div (init_eV hv8) (init_eV h8_W) hpos_half (by omega) (by omega))
          (by dsimp only [hExprCost]; omega)
      dsimp only [hExprCost] at hrem9
      have h9_lt := (evalMemStmt_props w R A u Dc (by omega) rem8 _ wm8 om wm9 om rem9 hev9
        h8_lt).2
      obtain ⟨wm10, rem10, hev10, hrem10, hv10, hfr10⟩ :=
        init_assign (by omega) h2_12 dvTmp6 om rem9 h9_lt
          (evalHExpr_mod (init_eV ((hfr9 dvTmp4 (by decide) (by decide)).trans hv8))
            (init_eV ((hfr9 dvW (by decide) (by decide)).trans h8_W))
            hpos_half (by omega) (by omega))
          (by dsimp only [hExprCost]; omega)
      dsimp only [hExprCost] at hrem10
      have h10_lt := (evalMemStmt_props w R A u Dc (by omega) rem9 _ wm9 om wm10 om rem10 hev10
        h9_lt).2
      have h10_7 : ∀ x, 32 ≤ x → x ∉ [dvTmp4, dvTmp5, dvTmp6] → wm10 x = wm7 x := fun x hx hn =>
        (hfr10 x hx (fun h => hn (by simp [h]))).trans
          ((hfr9 x hx (fun h => hn (by simp [h]))).trans (hfr8 x hx (fun h => hn (by simp [h]))))
      have h10_T5 : wm10 dvTmp5 = wp := (hfr10 dvTmp5 (by decide) (by decide)).trans hv9
      have h10_RW : wm10 dvWUMaskPtr = rowW :=
        (h10_7 dvWUMaskPtr (by decide) (by decide)).trans
          ((hkeep7 dvWUMaskPtr (by decide) (by decide)).trans hRW)
      obtain ⟨wm11, rem11, hev11, hrem11, hv11, hfr11⟩ :=
        init_assign (by omega) h2_12 dvTmp7 om rem10 h10_lt
          (evalHExpr_mod (init_eV h10_T5) (init_eV h10_RW) hwp_half hrow_pos (by omega))
          (by dsimp only [hExprCost]; omega)
      dsimp only [hExprCost] at hrem11
      have h11_lt := (evalMemStmt_props w R A u Dc (by omega) rem10 _ wm10 om wm11 om rem11 hev11
        h10_lt).2
      obtain ⟨wm12, rem12, hev12, hrem12, hv12, hfr12⟩ :=
        init_assign (by omega) h2_12 dvTmp8 om rem11 h11_lt
          (evalHExpr_div (init_eV ((hfr11 dvTmp5 (by decide) (by decide)).trans h10_T5))
            (init_eV ((hfr11 dvWUMaskPtr (by decide) (by decide)).trans h10_RW))
            hwp_half hrow_pos (by omega))
          (by dsimp only [hExprCost]; omega)
      dsimp only [hExprCost] at hrem12
      have h12_lt := (evalMemStmt_props w R A u Dc (by omega) rem11 _ wm11 om wm12 om rem12 hev12
        h11_lt).2
      have h12_7 : ∀ x, 32 ≤ x → x ∉ [dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8] →
          wm12 x = wm7 x := fun x hx hn =>
        (hfr12 x hx (fun h => hn (by simp [h]))).trans
          ((hfr11 x hx (fun h => hn (by simp [h]))).trans (h10_7 x hx (init_not_mem_sub hn)))
      have h12_L : wm12 dvL = L := (h12_7 dvL (by decide) (by decide)).trans
        ((hkeep7 dvL (by decide) (by decide)).trans hL_m)
      obtain ⟨wm13, rem13, hev13, hrem13, hv13, hfr13⟩ :=
        init_assign (by omega) h2_12 dvAcc1 om rem12 h12_lt
          (evalHExpr_mod (init_eV hv12)
            (evalHExpr_mul (init_eC (c := 4) (by omega)) (init_eV h12_L) (by omega) (by omega))
            hsj_half (by omega) (by omega))
          (by dsimp only [hExprCost]; omega)
      dsimp only [hExprCost] at hrem13
      have h13_lt := (evalMemStmt_props w R A u Dc (by omega) rem12 _ wm12 om wm13 om rem13 hev13
        h12_lt).2
      obtain ⟨wm14, rem14, hev14, hrem14, hv14, hfr14⟩ :=
        init_assign (by omega) h2_12 dvAcc2 om rem13 h13_lt
          (evalHExpr_div (init_eV ((hfr13 dvTmp8 (by decide) (by decide)).trans hv12))
            (evalHExpr_mul (init_eC (c := 4) (by omega))
              (init_eV ((hfr13 dvL (by decide) (by decide)).trans h12_L)) (by omega) (by omega))
            hsj_half (by omega) (by omega))
          (by dsimp only [hExprCost]; omega)
      dsimp only [hExprCost] at hrem14
      have h14_lt := (evalMemStmt_props w R A u Dc (by omega) rem13 _ wm13 om wm14 om rem14 hev14
        h13_lt).2
      have h14_7 : ∀ x, 32 ≤ x →
          x ∉ [dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8, dvAcc1, dvAcc2] → wm14 x = wm7 x :=
        fun x hx hn => (hfr14 x hx (fun h => hn (by simp [h]))).trans
          ((hfr13 x hx (fun h => hn (by simp [h]))).trans (h12_7 x hx (init_not_mem_sub hn)))
      have h14_0 : ∀ x, 32 ≤ x →
          x ∉ [dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8, dvAcc1, dvAcc2,
            dvP0, dvP1, dvP2, dvP3] → wm14 x = wm x := fun x hx hn =>
        (h14_7 x hx (init_not_mem_sub hn)).trans (hkeep7 x hx (init_not_mem_sub hn))
      obtain ⟨wmF, remF, hevF, hremF, hF_fr, hF_spec⟩ :=
        evalMemStmt_hDecodeTracePin_branch (om := om) (rem := rem14) hw hL hLw h2Lw hE hR hu
          hTrW hcond h14_lt
          ((h14_0 dvTmp1 (by decide) (by decide)).trans hK)
          ((h14_0 dvW (by decide) (by decide)).trans hW)
          ((h14_0 dvL (by decide) (by decide)).trans hL_m)
          ((h14_0 dvB0 (by decide) (by decide)).trans hB0_m)
          ((h14_0 dvR (by decide) (by decide)).trans hR_m)
          ((h14_0 dvU (by decide) (by decide)).trans hU_m)
          ((h14_0 dvJobOutPtr (by decide) (by decide)).trans hJob_m)
          ((h14_0 dvWUMaskPtr (by decide) (by decide)).trans hRW)
          ((h14_7 dvTmp2 (by decide) (by decide)).trans ((hfr7 dvTmp2 (by decide)).trans h6_T2))
          ((h14_7 dvP1 (by decide) (by decide)).trans
            ((hfr7 dvP1 (by decide)).trans ((hfr6 dvP1 (by decide)).trans h5_p1)))
          ((h14_7 dvP3 (by decide) (by decide)).trans
            ((hfr7 dvP3 (by decide)).trans ((hfr6 dvP3 (by decide)).trans h5_p3)))
          ((hfr14 dvTmp6 (by decide) (by decide)).trans
            ((hfr13 dvTmp6 (by decide) (by decide)).trans
              ((hfr12 dvTmp6 (by decide) (by decide)).trans
                ((hfr11 dvTmp6 (by decide) (by decide)).trans hv10))))
          ((hfr14 dvTmp7 (by decide) (by decide)).trans
            ((hfr13 dvTmp7 (by decide) (by decide)).trans
              ((hfr12 dvTmp7 (by decide) (by decide)).trans hv11)))
          ((hfr14 dvAcc1 (by decide) (by decide)).trans hv13)
          hv14 (by omega)
      have hbody_all : evalMemStmt w R A u Dc innerBody wm7 om rem7 = some (wmF, om, remF) :=
        hMemStmt_seq_eq (by omega) h7_lt hev8
          (hMemStmt_seq_eq (by omega) h8_lt hev9
            (hMemStmt_seq_eq (by omega) h9_lt hev10
              (hMemStmt_seq_eq (by omega) h10_lt hev11
                (hMemStmt_seq_eq (by omega) h11_lt hev12
                  (hMemStmt_seq_eq (by omega) h12_lt hev13
                    (hMemStmt_seq_eq (by omega) h13_lt hev14 hevF))))))
      exact ⟨wmF, remF, hwrap (hev6.trans (hev7.trans hbody_all)),
        Nat.sub_le_iff_le_add.mpr (by
          have hremF' := Nat.sub_le_iff_le_add.mp hremF
          linarith only [hw, hrem0, hrem1, hrem2, hrem3, hrem4, hrem5, hrem6, hrem7,
            hrem8, hrem9, hrem10, hrem11, hrem12, hrem13, hrem14, hremF']),
        fun x hx hn => (hF_fr x hx (init_not_mem_sub hn)).trans (h14_0 x hx hn), hF_spec⟩
    · rw [if_neg hkht, if_pos rfl] at hev7
      have hnop : evalMemStmt w R A u Dc .nop wm7 om rem7 = some (wm7, om, rem7) := by
        simp [evalMemStmt]
      rw [traceBitSlotInfo_eq_none (fun h => hkht h.2.2.2)]
      exact ⟨wm7, rem7, hwrap (hev6.trans (hev7.trans hnop)), by omega,
        fun x hx hn => hkeep7 x hx (init_not_mem_sub hn),
        (hfr7 dvP3 (by decide)).trans ((hfr6 dvP3 (by decide)).trans h5_p3)⟩

/-- Precomputed circuit consumer-chain and site-degree tables inside `workMem`. -/
structure CircuitInfoMemOK {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) (hpLo : ℕ) (wm : ℕ → ℕ) : Prop where
  hpLo_le : hpLo ≤ wm dvWUCnt
  wuCnt_ptr : wm dvWUCnt + 3 * (n + C.numGates) = wm dvArcPtr
  arc_ptr : wm dvArcPtr + 4 * (2 * C.numGates + 1) = wm dvTermSPtr
  termS_ptr : wm dvTermSPtr + 2 * (n + 3 * C.numGates + 2) ≤ wm dvHeap
  rowWords_eq : wm dvWUMaskPtr = 31 + 5 * Compression.bitonicLayerCount L
  eHigh_eq : wm dvWUOffPtr = eHigh
  twoPowEHigh_eq : wm dvJobOutPtr = 2 ^ eHigh
  numSites_eq : wm dvTermBase = n + 3 * C.numGates + 2
  wuCnt_eq : ∀ k : Fin (n + C.numGates), wm (wm dvWUCnt + k.val) = (wireUses C k).length
  wuHead_eq : ∀ k : Fin (n + C.numGates),
    wm (wm dvWUCnt + (n + C.numGates) + k.val) =
      if h : wireUses C k ≠ [] then
        ((consFinEquiv n C.numGates).symm ((wireUses C k).head h)).val
      else 2 * C.numGates + 1
  cWire_eq : ∀ c : Fin (2 * C.numGates + 1),
    wm (wm dvArcPtr + c.val) = (consumerWire C (consFinEquiv n C.numGates c)).val
  cIdx_eq : ∀ c : Fin (2 * C.numGates + 1),
    wm (wm dvArcPtr + (2 * C.numGates + 1) + c.val) =
      consumerChainIdx C (consFinEquiv n C.numGates c)
  cPrev_eq : ∀ c : Fin (2 * C.numGates + 1),
    let kw := consumerWire C (consFinEquiv n C.numGates c)
    let idx := consumerChainIdx C (consFinEquiv n C.numGates c)
    wm (wm dvArcPtr + 2 * (2 * C.numGates + 1) + c.val) =
      if _h0 : idx = 0 then 2 * C.numGates + 1
      else ((consFinEquiv n C.numGates).symm
        ((wireUses C kw)[idx - 1]'(by
          dsimp only [kw, idx]
          have := consumerChainIdx_lt C (consFinEquiv n C.numGates c); omega))).val
  cNext_eq : ∀ c : Fin (2 * C.numGates + 1),
    let kw := consumerWire C (consFinEquiv n C.numGates c)
    let idx := consumerChainIdx C (consFinEquiv n C.numGates c)
    wm (wm dvArcPtr + 3 * (2 * C.numGates + 1) + c.val) =
      if hc : idx + 1 < (wireUses C kw).length then
        ((consFinEquiv n C.numGates).symm ((wireUses C kw)[idx + 1]'hc)).val
      else 2 * C.numGates + 1
  siteDOut_eq : ∀ s : Fin (n + 3 * C.numGates + 2),
    wm (wm dvTermSPtr + s.val) =
      (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
        (siteFinEquiv n C.numGates s)).length
  siteDIn_eq : ∀ s : Fin (n + 3 * C.numGates + 2),
    wm (wm dvTermSPtr + (n + 3 * C.numGates + 2) + s.val) =
      (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
        (siteFinEquiv n C.numGates s)).length

lemma circuitInfoMemOK_frame {n eBeta eHigh eu w A L : ℕ} {hL : 1 ≤ L}
    {hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n}
    {C : ModelTransfer.B2Circuit n} {hpLo : ℕ} {wm wm' : ℕ → ℕ}
    (hCI : CircuitInfoMemOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C hpLo wm)
    (hHp : wm dvHeap ≤ wm' dvHeap)
    (hSc : wm' dvWUCnt = wm dvWUCnt ∧ wm' dvArcPtr = wm dvArcPtr ∧
      wm' dvTermSPtr = wm dvTermSPtr ∧ wm' dvWUMaskPtr = wm dvWUMaskPtr ∧
      wm' dvWUOffPtr = wm dvWUOffPtr ∧ wm' dvJobOutPtr = wm dvJobOutPtr ∧
      wm' dvTermBase = wm dvTermBase)
    (hMem : ∀ x, wm dvWUCnt ≤ x → x < wm dvTermSPtr + 2 * (n + 3 * C.numGates + 2) →
      wm' x = wm x) :
    CircuitInfoMemOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C hpLo wm' where
  hpLo_le := by rw [hSc.1]; exact hCI.hpLo_le
  wuCnt_ptr := by rw [hSc.1, hSc.2.1]; exact hCI.wuCnt_ptr
  arc_ptr := by rw [hSc.2.1, hSc.2.2.1]; exact hCI.arc_ptr
  termS_ptr := by rw [hSc.2.2.1]; exact le_trans hCI.termS_ptr hHp
  rowWords_eq := hSc.2.2.2.1.trans hCI.rowWords_eq
  eHigh_eq := hSc.2.2.2.2.1.trans hCI.eHigh_eq
  twoPowEHigh_eq := hSc.2.2.2.2.2.1.trans hCI.twoPowEHigh_eq
  numSites_eq := hSc.2.2.2.2.2.2.trans hCI.numSites_eq
  wuCnt_eq k := by
    rw [hSc.1, hMem _ (by omega) (by have := k.isLt; linarith [hCI.wuCnt_ptr, hCI.arc_ptr])]
    exact hCI.wuCnt_eq k
  wuHead_eq k := by
    rw [hSc.1, hMem _ (by omega) (by have := k.isLt; linarith [hCI.wuCnt_ptr, hCI.arc_ptr])]
    exact hCI.wuHead_eq k
  cWire_eq c := by
    rw [hSc.2.1, hMem _ (by linarith [hCI.wuCnt_ptr])
      (by have := c.isLt; linarith [hCI.arc_ptr])]
    exact hCI.cWire_eq c
  cIdx_eq c := by
    rw [hSc.2.1, hMem _ (by linarith [hCI.wuCnt_ptr])
      (by have := c.isLt; linarith [hCI.arc_ptr])]
    exact hCI.cIdx_eq c
  cPrev_eq c := by
    rw [hSc.2.1, hMem _ (by linarith [hCI.wuCnt_ptr])
      (by have := c.isLt; linarith [hCI.arc_ptr])]
    exact hCI.cPrev_eq c
  cNext_eq c := by
    rw [hSc.2.1, hMem _ (by linarith [hCI.wuCnt_ptr])
      (by have := c.isLt; linarith [hCI.arc_ptr])]
    exact hCI.cNext_eq c
  siteDOut_eq s := by
    rw [hSc.2.2.1, hMem _ (by linarith [hCI.wuCnt_ptr, hCI.arc_ptr])
      (by have := s.isLt; omega)]
    exact hCI.siteDOut_eq s
  siteDIn_eq s := by
    rw [hSc.2.2.1, hMem _ (by linarith [hCI.wuCnt_ptr, hCI.arc_ptr])
      (by have := s.isLt; omega)]
    exact hCI.siteDIn_eq s

/-- Initialize `wuCnt := 0`, `wuHead := sent`, `wuLast := sent` for `i < dvTmpA`. -/
def hCIInitWires : MemStmt :=
  hForRange dvI dvIBnd (eC 0) (eV dvTmpA) (mSeqList [
    hStore (eAdd (eV dvWUCnt) (eV dvI)) (eC 0),
    hStore (eAdd (eAdd (eV dvWUCnt) (eV dvTmpA)) (eV dvI)) (eV dvTmpB),
    hStore (eAdd (eAdd (eV dvWUCnt) (eMul (eC 2) (eV dvTmpA))) (eV dvI)) (eV dvTmpB)
  ])

/-- Scan consumers `0 .. dvTmpB - 1` building `cWire`, `cIdx`, `cPrev`, `cNext`, `wuCnt`,
`wuHead`, `wuLast`. -/
def hCIScanCons : MemStmt :=
  hForRange dvI dvIBnd (eC 0) (eV dvTmpB) (mSeqList [
    hIfZero (eUlt (eV dvI) (eV dvNumGates))
      (hIfZero (eUlt (eV dvI) (eMul (eC 2) (eV dvNumGates)))
        (hAssign dvTmpC (eV dvOutWire))
        (hAssign dvTmpC (eDescr (eAdd (eV dvCircDc0)
          (eAdd (eC 4) (eMul (eC 6) (eSub (eV dvI) (eV dvNumGates))))))))
      (hAssign dvTmpC (eDescr (eAdd (eV dvCircDc0) (eAdd (eC 3) (eMul (eC 6) (eV dvI)))))),
    hStore (eAdd (eV dvArcPtr) (eV dvI)) (eV dvTmpC),
    hAssign dvTmpD (eLoad (eAdd (eV dvWUCnt) (eV dvTmpC))),
    hAssign dvTmpE (eLoad (eAdd (eAdd (eV dvWUCnt) (eMul (eC 2) (eV dvTmpA))) (eV dvTmpC))),
    hStore (eAdd (eAdd (eV dvArcPtr) (eV dvTmpB)) (eV dvI)) (eV dvTmpD),
    hStore (eAdd (eAdd (eV dvArcPtr) (eMul (eC 2) (eV dvTmpB))) (eV dvI)) (eV dvTmpE),
    hStore (eAdd (eAdd (eV dvArcPtr) (eMul (eC 3) (eV dvTmpB))) (eV dvI)) (eV dvTmpB),
    hIfZero (eV dvTmpD)
      (hStore (eAdd (eAdd (eV dvWUCnt) (eV dvTmpA)) (eV dvTmpC)) (eV dvI))
      (hStore (eAdd (eAdd (eV dvArcPtr) (eMul (eC 3) (eV dvTmpB))) (eV dvTmpE)) (eV dvI)),
    hStore (eAdd (eAdd (eV dvWUCnt) (eMul (eC 2) (eV dvTmpA))) (eV dvTmpC)) (eV dvI),
    hStore (eAdd (eV dvWUCnt) (eV dvTmpC)) (eAdd (eV dvTmpD) (eC 1))
  ])

/-- Fill per-site outgoing and incoming real degrees `siteDOut` and `siteDIn`. -/
def hCIFillSiteDeg : MemStmt :=
  hForRange dvI dvIBnd (eC 0) (eV dvTermBase) (mSeqList [
    hAssign dvTmpC (eC 0),
    hAssign dvTmpD (eC 0),
    hIfZero (eUlt (eV dvI) (eV dvN))
      (hIfZero (eUlt (eV dvI) (eV dvTmpA))
        (hIfZero (eUlt (eV dvI) (eAdd (eV dvTmpA) (eV dvTmpB)))
          (hAssign dvTmpD (eC 1))
          (mSeqList [
            hAssign dvTmpE (eSub (eV dvI) (eV dvTmpA)),
            hAssign dvTmpF (eLoad (eAdd (eAdd (eV dvArcPtr) (eMul (eC 3) (eV dvTmpB)))
              (eV dvTmpE))),
            hIfZero (eXor (eV dvTmpF) (eV dvTmpB))
              (hAssign dvTmpC (eC 1)) (hAssign dvTmpC (eC 2)),
            hAssign dvTmpD (eC 1)
          ]))
        (mSeqList [
          hAssign dvTmpE (eLoad (eAdd (eV dvWUCnt) (eV dvI))),
          hIfZero (eV dvTmpE) (hAssign dvTmpC (eC 0)) (hAssign dvTmpC (eC 1)),
          hAssign dvTmpD (eC 2)
        ]))
      (mSeqList [
        hAssign dvTmp1 (eV dvI),
        hDecodeTracePin,
        hAssign dvTmpE (eLoad (eAdd (eV dvWUCnt) (eV dvI))),
        hIfZero (eV dvTmpE) (hAssign dvTmpC (eC 0)) (hAssign dvTmpC (eC 1)),
        hAssign dvTmpC (eAdd (eV dvTmpC) (eMod (eV dvP3) (eC 2))),
        hIfZero (eV dvP3) (hAssign dvTmpD (eC 0))
          (hAssign dvTmpD (eSub (eC 1) (eMod (eV dvP3) (eC 2))))
      ]),
    hStore (eAdd (eV dvTermSPtr) (eV dvI)) (eV dvTmpC),
    hStore (eAdd (eAdd (eV dvTermSPtr) (eV dvTermBase)) (eV dvI)) (eV dvTmpD)
  ])

/-- Build all circuit consumer-chain and site-degree tables starting at `dvHeap`. -/
def hBuildCircuitInfo : MemStmt :=
  mSeqList [
    hAssign dvWUMaskPtr (eAdd (eC 31) (eMul (eC 5)
      (eDiv (eMul (eV dvL) (eAdd (eV dvL) (eC 1))) (eC 2)))),
    hAssign dvWUOffPtr (eSub (eSub (eV dvL) (eV dvEu)) (eV dvEBeta)),
    hAssign dvJobOutPtr (eDiv (eV dvR) (eV dvB0)),
    hAssign dvTermBase (eAdd (eV dvN) (eAdd (eMul (eC 3) (eV dvNumGates)) (eC 2))),
    hAssign dvTmpA (eAdd (eV dvN) (eV dvNumGates)),
    hAssign dvTmpB (eAdd (eMul (eC 2) (eV dvNumGates)) (eC 1)),
    hAssign dvWUCnt (eV dvHeap),
    hAssign dvArcPtr (eAdd (eV dvHeap) (eMul (eC 3) (eV dvTmpA))),
    hAssign dvTermSPtr (eAdd (eV dvArcPtr) (eMul (eC 4) (eV dvTmpB))),
    hAssign dvHeap (eAdd (eV dvTermSPtr) (eMul (eC 2) (eV dvTermBase))),
    hCIInitWires,
    hCIScanCons,
    hCIFillSiteDeg
  ]

lemma hCIInitWires_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h270 : 270 ≤ 2 ^ w) :
    hCIInitWires.AllSlotsLt (2 ^ w) := by
  refine init_forRange_slots h32 h270 (hAllSlotsLt_mSeqList _ fun s hs => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> exact init_store_slots h32 h270

lemma hCIScanCons_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h270 : 270 ≤ 2 ^ w) :
    hCIScanCons.AllSlotsLt (2 ^ w) := by
  refine init_forRange_slots h32 h270 (hAllSlotsLt_mSeqList _ fun s hs => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact init_ifZero_slots h32 h270
      (init_ifZero_slots h32 h270 (init_assign_slots h32 h270) (init_assign_slots h32 h270))
      (init_assign_slots h32 h270)
  · exact init_store_slots h32 h270
  · exact init_assign_slots h32 h270
  · exact init_assign_slots h32 h270
  · exact init_store_slots h32 h270
  · exact init_store_slots h32 h270
  · exact init_store_slots h32 h270
  · exact init_ifZero_slots h32 h270 (init_store_slots h32 h270) (init_store_slots h32 h270)
  · exact init_store_slots h32 h270
  · exact init_store_slots h32 h270

lemma hCIFillSiteDeg_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (_h260 : 260 ≤ 2 ^ w)
    (h270 : 270 ≤ 2 ^ w) : hCIFillSiteDeg.AllSlotsLt (2 ^ w) := by
  refine init_forRange_slots h32 h270 (hAllSlotsLt_mSeqList _ fun s hs => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact init_assign_slots h32 h270
  · exact init_assign_slots h32 h270
  · refine init_ifZero_slots h32 h270
      (init_ifZero_slots h32 h270
        (init_ifZero_slots h32 h270 (init_assign_slots h32 h270) ?_) ?_) ?_
    · refine hAllSlotsLt_mSeqList _ fun u hu => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact init_assign_slots h32 h270
      · exact init_assign_slots h32 h270
      · exact init_ifZero_slots h32 h270 (init_assign_slots h32 h270) (init_assign_slots h32 h270)
      · exact init_assign_slots h32 h270
    · refine hAllSlotsLt_mSeqList _ fun u hu => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl
      · exact init_assign_slots h32 h270
      · exact init_ifZero_slots h32 h270 (init_assign_slots h32 h270) (init_assign_slots h32 h270)
      · exact init_assign_slots h32 h270
    · refine hAllSlotsLt_mSeqList _ fun u hu => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · exact init_assign_slots h32 h270
      · exact hDecodeTracePin_allSlotsLt w h32 h270
      · exact init_assign_slots h32 h270
      · exact init_ifZero_slots h32 h270 (init_assign_slots h32 h270) (init_assign_slots h32 h270)
      · exact init_assign_slots h32 h270
      · exact init_ifZero_slots h32 h270 (init_assign_slots h32 h270) (init_assign_slots h32 h270)
  · exact init_store_slots h32 h270
  · exact init_store_slots h32 h270

lemma hBuildCircuitInfo_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h270 : 270 ≤ 2 ^ w) :
    hBuildCircuitInfo.AllSlotsLt (2 ^ w) := by
  dsimp only [hBuildCircuitInfo]
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact init_assign_slots h32 h270
    | exact hCIInitWires_allSlotsLt w h32 h270
    | exact hCIScanCons_allSlotsLt w h32 h270
    | exact hCIFillSiteDeg_allSlotsLt w h32 (by omega) h270

lemma hBuildCircuitInfo_maxConst {Bnd : ℕ} (h32 : 32 ≤ Bnd) :
    hBuildCircuitInfo.maxConst < Bnd := by
  have h1 : hCIInitWires.maxConst < Bnd := by
    simp only [hCIInitWires, hForRange_maxConst, mSeqList, MemStmt.maxConst, hStore_maxConst,
      HExpr.maxConst]
    omega
  have h2 : hCIScanCons.maxConst < Bnd := by
    simp only [hCIScanCons, hForRange_maxConst, mSeqList, MemStmt.maxConst, hIfZero_maxConst,
      hAssign_maxConst, hStore_maxConst, HExpr.maxConst]
    omega
  have h3 : hCIFillSiteDeg.maxConst < Bnd := by
    have hdt := hDecodeTracePin_maxConst (Bnd := Bnd) (by omega)
    simp only [hCIFillSiteDeg, hForRange_maxConst, mSeqList, MemStmt.maxConst, hIfZero_maxConst,
      hAssign_maxConst, hStore_maxConst, HExpr.maxConst]
    omega
  simp only [hBuildCircuitInfo, mSeqList, MemStmt.maxConst, hAssign_maxConst, HExpr.maxConst]
  omega

lemma hBuildCircuitInfo_noStoreOut : hBuildCircuitInfo.NoStoreOut = true := by
  have h1 : hCIInitWires.NoStoreOut = true :=
    hForRange_noStoreOut _ _ _ _ (MemStmt.noStoreOut_mSeqList _ fun s hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> exact hStore_noStoreOut _ _)
  have h2 : hCIScanCons.NoStoreOut = true :=
    hForRange_noStoreOut _ _ _ _ (MemStmt.noStoreOut_mSeqList _ fun s hs => by
      repeat' rcases List.mem_cons.mp hs with rfl | hs
      all_goals try exact absurd hs List.not_mem_nil
      · exact hIfZero_noStoreOut _ (hIfZero_noStoreOut _ (hAssign_noStoreOut _ _)
          (hAssign_noStoreOut _ _)) (hAssign_noStoreOut _ _)
      · exact hStore_noStoreOut _ _
      · exact hAssign_noStoreOut _ _
      · exact hAssign_noStoreOut _ _
      · exact hStore_noStoreOut _ _
      · exact hStore_noStoreOut _ _
      · exact hStore_noStoreOut _ _
      · exact hIfZero_noStoreOut _ (hStore_noStoreOut _ _) (hStore_noStoreOut _ _)
      · exact hStore_noStoreOut _ _
      · exact hStore_noStoreOut _ _)
  have h3 : hCIFillSiteDeg.NoStoreOut = true :=
    hForRange_noStoreOut _ _ _ _ (MemStmt.noStoreOut_mSeqList _ fun s hs => by
      repeat' rcases List.mem_cons.mp hs with rfl | hs
      all_goals try exact absurd hs List.not_mem_nil
      · exact hAssign_noStoreOut _ _
      · exact hAssign_noStoreOut _ _
      · refine hIfZero_noStoreOut _ (hIfZero_noStoreOut _ (hIfZero_noStoreOut _
            (hAssign_noStoreOut _ _) ?_) ?_) ?_
        · exact MemStmt.noStoreOut_mSeqList _ fun u hu => by
            repeat' rcases List.mem_cons.mp hu with rfl | hu
            all_goals try exact absurd hu List.not_mem_nil
            · exact hAssign_noStoreOut _ _
            · exact hAssign_noStoreOut _ _
            · exact hIfZero_noStoreOut _ (hAssign_noStoreOut _ _) (hAssign_noStoreOut _ _)
            · exact hAssign_noStoreOut _ _
        · exact MemStmt.noStoreOut_mSeqList _ fun u hu => by
            repeat' rcases List.mem_cons.mp hu with rfl | hu
            all_goals try exact absurd hu List.not_mem_nil
            · exact hAssign_noStoreOut _ _
            · exact hIfZero_noStoreOut _ (hAssign_noStoreOut _ _) (hAssign_noStoreOut _ _)
            · exact hAssign_noStoreOut _ _
        · exact MemStmt.noStoreOut_mSeqList _ fun u hu => by
            repeat' rcases List.mem_cons.mp hu with rfl | hu
            all_goals try exact absurd hu List.not_mem_nil
            · exact hAssign_noStoreOut _ _
            · exact hDecodeTracePin_noStoreOut
            · exact hAssign_noStoreOut _ _
            · exact hIfZero_noStoreOut _ (hAssign_noStoreOut _ _) (hAssign_noStoreOut _ _)
            · exact hAssign_noStoreOut _ _
            · exact hIfZero_noStoreOut _ (hAssign_noStoreOut _ _) (hAssign_noStoreOut _ _)
      · exact hStore_noStoreOut _ _
      · exact hStore_noStoreOut _ _)
  dsimp only [hBuildCircuitInfo]
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact h1
  · exact h2
  · exact h3

def buildCircuitInfoCost (n numGates w : ℕ) : ℕ :=
  (n + 3 * numGates + 2) * (decodeTraceCost w + 900 * w + 6000) + 2000 * w + 6000

lemma evalMemStmt_hCIInitWires {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 12 ≤ w)
    {wuCntP numWires numCons : ℕ} (h300 : 300 ≤ wuCntP)
    (hBound : wuCntP + 3 * numWires < 2 ^ (w - 1))
    (_hNC : numCons < 2 ^ w)
    {wm om : ℕ → ℕ} {rem : ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (hWU : wm dvWUCnt = wuCntP) (hTA : wm dvTmpA = numWires) (hTB : wm dvTmpB = numCons)
    (hrem : numWires * (66 * w + 900) + 200 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc hCIInitWires wm om rem = some (wm', om, rem') ∧
      rem - (numWires * (66 * w + 900) + 200) ≤ rem' ∧
      (∀ k < numWires, wm' (wuCntP + k) = 0 ∧
        wm' (wuCntP + numWires + k) = numCons ∧
        wm' (wuCntP + 2 * numWires + k) = numCons) ∧
      (∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd] →
        (x < wuCntP ∨ wuCntP + 3 * numWires ≤ x) → wm' x = wm x) := by
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ (w - 1) * 2 = 2 ^ w := by rw [← Nat.pow_succ]; congr 1; omega
  let body : MemStmt := mSeqList [
    hStore (eAdd (eV dvWUCnt) (eV dvI)) (eC 0),
    hStore (eAdd (eAdd (eV dvWUCnt) (eV dvTmpA)) (eV dvI)) (eV dvTmpB),
    hStore (eAdd (eAdd (eV dvWUCnt) (eMul (eC 2) (eV dvTmpA))) (eV dvI)) (eV dvTmpB) ]
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun m w' =>
    m ≤ numWires ∧ w' dvIBnd = numWires ∧ w' dvI = numWires - m ∧
    w' dvWUCnt = wuCntP ∧ w' dvTmpA = numWires ∧ w' dvTmpB = numCons ∧
    (∀ k < numWires - m, w' (wuCntP + k) = 0 ∧
      w' (wuCntP + numWires + k) = numCons ∧
      w' (wuCntP + 2 * numWires + k) = numCons) ∧
    (∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd] →
      (x < wuCntP ∨ wuCntP + 3 * numWires ≤ x) → w' x = wm x)
  let stepC := 66 * w + 700
  have hStep : ∀ m w' o' r', 0 < m → Inv m w' → (∀ a, w' a < 2 ^ w) → stepC ≤ r' →
      ∃ w1 o1 r1,
        evalMemStmt w R A u Dc body w' o' r' = some (w1, o1, r1) ∧
        r' - stepC ≤ r1 ∧ w1 dvI = w' dvI ∧ w1 dvIBnd = w' dvIBnd ∧
        Inv (m - 1) (Function.update w1 dvI (w' dvI + 1)) := by
    intro m w' o' r' hm ⟨hmle, hbnd, hi, hwu, hta, htb, hdone, hoth⟩ hw'lt hr'
    set j := numWires - m
    have hj_lt : j < numWires := by omega
    obtain ⟨w1, r1, e1, hr1, hv1, fr1⟩ :=
      init_store (by omega) h2_12 o' r' hw'lt
        (evalHExpr_add (init_eV hwu) (init_eV hi) (by omega))
        (init_eC (c := 0) (by omega))
        (by dsimp only [hExprCost, stepC] at hr' ⊢; omega)
    dsimp only [hExprCost] at hr1
    have hw1_lt := (evalMemStmt_props w R A u Dc (by omega) r' _ w' o' w1 o' r1 e1 hw'lt).2
    have hsc1 : ∀ x, 32 ≤ x → x < 300 → w1 x = w' x := fun x h1 h2 => fr1 x h1 (by omega)
    obtain ⟨w2, r2, e2, hr2, hv2, fr2⟩ :=
      init_store (by omega) h2_12 o' r1 hw1_lt
        (evalHExpr_add
          (evalHExpr_add
            (init_eV ((hsc1 dvWUCnt (by decide) (by decide)).trans hwu))
            (init_eV ((hsc1 dvTmpA (by decide) (by decide)).trans hta)) (by omega))
          (init_eV ((hsc1 dvI (by decide) (by decide)).trans hi)) (by omega))
        (init_eV ((hsc1 dvTmpB (by decide) (by decide)).trans htb))
        (by dsimp only [hExprCost, stepC] at hr' ⊢; omega)
    dsimp only [hExprCost] at hr2
    have hw2_lt := (evalMemStmt_props w R A u Dc (by omega) r1 _ w1 o' w2 o' r2 e2 hw1_lt).2
    have hsc2 : ∀ x, 32 ≤ x → x < 300 → w2 x = w' x := fun x h1 h2 =>
      (fr2 x h1 (by omega)).trans (hsc1 x h1 h2)
    obtain ⟨w3, r3, e3, hr3, hv3, fr3⟩ :=
      init_store (by omega) h2_12 o' r2 hw2_lt
        (evalHExpr_add
          (evalHExpr_add
            (init_eV ((hsc2 dvWUCnt (by decide) (by decide)).trans hwu))
            (evalHExpr_mul (init_eC (c := 2) (by omega))
              (init_eV ((hsc2 dvTmpA (by decide) (by decide)).trans hta)) (by omega) (by omega))
            (by omega))
          (init_eV ((hsc2 dvI (by decide) (by decide)).trans hi)) (by omega))
        (init_eV ((hsc2 dvTmpB (by decide) (by decide)).trans htb))
        (by dsimp only [hExprCost, stepC] at hr' ⊢; omega)
    dsimp only [hExprCost] at hr3
    have hsc3 : ∀ x, 32 ≤ x → x < 300 → w3 x = w' x := fun x h1 h2 =>
      (fr3 x h1 (by omega)).trans (hsc2 x h1 h2)
    refine ⟨w3, o', r3,
      hMemStmt_seq_eq (by omega) hw'lt e1 (hMemStmt_seq_eq (by omega) hw1_lt e2 e3),
      by dsimp only [stepC]; omega,
      hsc3 dvI (by decide) (by decide), hsc3 dvIBnd (by decide) (by decide),
      by omega,
      by rw [Function.update_of_ne (by decide), hsc3 dvIBnd (by decide) (by decide), hbnd],
      by rw [Function.update_self, hi]; omega,
      by rw [Function.update_of_ne (by decide), hsc3 dvWUCnt (by decide) (by decide), hwu],
      by rw [Function.update_of_ne (by decide), hsc3 dvTmpA (by decide) (by decide), hta],
      by rw [Function.update_of_ne (by decide), hsc3 dvTmpB (by decide) (by decide), htb],
      fun k hk => ?_, fun x hx hnot hrng => ?_⟩
    · rw [Function.update_of_ne (by dsimp [dvI]; omega),
        Function.update_of_ne (by dsimp [dvI]; omega),
        Function.update_of_ne (by dsimp [dvI]; omega)]
      by_cases hkj : k = j
      · subst hkj
        exact ⟨(fr3 _ (by omega) (by omega)).trans ((fr2 _ (by omega) (by omega)).trans hv1),
          (fr3 _ (by omega) (by omega)).trans hv2, hv3⟩
      · have hold := hdone k (by omega)
        exact ⟨(fr3 _ (by omega) (by omega)).trans ((fr2 _ (by omega) (by omega)).trans
            ((fr1 _ (by omega) (by omega)).trans hold.1)),
          (fr3 _ (by omega) (by omega)).trans ((fr2 _ (by omega) (by omega)).trans
            ((fr1 _ (by omega) (by omega)).trans hold.2.1)),
          (fr3 _ (by omega) (by omega)).trans ((fr2 _ (by omega) (by omega)).trans
            ((fr1 _ (by omega) (by omega)).trans hold.2.2))⟩
    · rw [Function.update_of_ne (fun h => hnot (by simp [h]))]
      exact (fr3 x hx (by omega)).trans ((fr2 x hx (by omega)).trans
        ((fr1 x hx (by omega)).trans (hoth x hx hnot hrng)))
  have hmul_c : numWires * (stepC + 174) ≤ numWires * (66 * w + 900) :=
    Nat.mul_le_mul_left _ (by dsimp only [stepC]; omega)
  obtain ⟨wm', om', rem', hev, hrem', hIF⟩ :=
    evalMemStmt_hForRange_run (by omega) dvI dvIBnd (init_dv h2_12) (init_dv h2_12)
      (by decide) (eC 0) (eV dvTmpA) body stepC (by decide) (by decide) trivial
      (init_dv h2_12) wm om rem 0 numWires hwm trivial (init_eC (by omega))
      (fun w1 h1 => ⟨trivial, init_eV ((h1 dvTmpA (by decide) (by decide)).trans hTA)⟩)
      (Nat.zero_le _) (by omega) Inv
      (fun m w1 w2 heq ⟨hm, a, b, d, e, f, g, h⟩ => ⟨hm, (heq _ (by decide)).symm.trans a,
        (heq _ (by decide)).symm.trans b, (heq _ (by decide)).symm.trans d,
        (heq _ (by decide)).symm.trans e, (heq _ (by decide)).symm.trans f,
        fun k hk => ⟨(heq _ (by omega)).symm.trans (g k hk).1,
          (heq _ (by omega)).symm.trans (g k hk).2.1,
          (heq _ (by omega)).symm.trans (g k hk).2.2⟩,
        fun x hx hn hr => (heq x hx).symm.trans (h x hx hn hr)⟩)
      (fun w2 heq => ⟨by omega,
        by rw [heq _ (by decide), Function.update_self],
        by rw [heq _ (by decide), Function.update_of_ne (by decide), Function.update_self]; omega,
        by rw [heq _ (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), hWU],
        by rw [heq _ (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), hTA],
        by rw [heq _ (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), hTB],
        fun k hk => by omega,
        fun x hx hn _ => by
          rw [heq x hx, Function.update_of_ne (fun h => hn (by simp [h])),
            Function.update_of_ne (fun h => hn (by simp [h]))]⟩)
      (fun m w' ⟨hm, hb, hi, _⟩ => ⟨hb, hi, fun h0 => by omega⟩)
      hStep (by rw [Nat.sub_zero]; dsimp only [hExprCost]; omega)
  have hom' : om' = om := evalMemStmt_hForRange_om_eq (by omega)
    (MemStmt.noStoreOut_mSeqList _ fun s hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> exact hStore_noStoreOut _ _) hev
  subst hom'
  rcases hIF with ⟨_, _, _, _, _, _, hdone, hoth⟩
  rw [Nat.sub_zero] at hdone hrem'
  dsimp only [hExprCost] at hrem'
  exact ⟨wm', rem', hev, by omega, hdone, hoth⟩

lemma evalMemStmt_hCIScanCons_wire {w R A u n : ℕ} {Dc : ℕ → ℕ} (hw : 12 ≤ w)
    (C : ModelTransfer.B2Circuit n) {circDc0 i : ℕ} (hi : i < 2 * C.numGates + 1)
    (hCW_w : n + C.numGates < 2 ^ (w - 1))
    (hCDc_ra : circDc0 + (3 + 6 * C.numGates) ≤ R * A)
    (hCDc_w : circDc0 + (3 + 6 * C.numGates) < 2 ^ (w - 1))
    (hDcC : ∀ m (hm : m < 3 + 6 * C.numGates),
      Dc (circDc0 + m) = (dcCircuitWords C)[m]'(by rw [dcCircuitWords_length]; exact hm))
    {wm om : ℕ → ℕ} {rem : ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (hNG : wm dvNumGates = C.numGates) (hOW : wm dvOutWire = C.out.val)
    (hDc0 : wm dvCircDc0 = circDc0) (hI : wm dvI = i) (hrem : 300 * w + 400 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (hIfZero (eUlt (eV dvI) (eV dvNumGates))
          (hIfZero (eUlt (eV dvI) (eMul (eC 2) (eV dvNumGates)))
            (hAssign dvTmpC (eV dvOutWire))
            (hAssign dvTmpC (eDescr (eAdd (eV dvCircDc0)
              (eAdd (eC 4) (eMul (eC 6) (eSub (eV dvI) (eV dvNumGates))))))))
          (hAssign dvTmpC (eDescr (eAdd (eV dvCircDc0) (eAdd (eC 3) (eMul (eC 6) (eV dvI)))))))
        wm om rem = some (wm', om, rem') ∧
      rem - (300 * w + 400) ≤ rem' ∧
      wm' dvTmpC = (consumerWire C (consFinEquiv n C.numGates ⟨i, hi⟩)).val ∧
      (∀ x, 32 ≤ x → x ≠ dvTmpC → wm' x = wm x) := by
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ (w - 1) * 2 = 2 ^ w := by rw [← Nat.pow_succ]; congr 1; omega
  have he1 : evalHExpr w R A Dc wm (eUlt (eV dvI) (eV dvNumGates)) =
      some (if i < C.numGates then 1 else 0) :=
    evalHExpr_ult (init_eV hI) (init_eV hNG)
  obtain ⟨wm1, rem1, hev1, hrem1, hwm1_lt, hfr1⟩ :=
    init_ifZero (by omega) h2_12
      (hIfZero (eUlt (eV dvI) (eMul (eC 2) (eV dvNumGates)))
        (hAssign dvTmpC (eV dvOutWire))
        (hAssign dvTmpC (eDescr (eAdd (eV dvCircDc0)
          (eAdd (eC 4) (eMul (eC 6) (eSub (eV dvI) (eV dvNumGates))))))))
      (hAssign dvTmpC (eDescr (eAdd (eV dvCircDc0) (eAdd (eC 3) (eMul (eC 6) (eV dvI))))))
      om rem hwm he1 (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem1
  by_cases hi1 : i < C.numGates
  · rw [if_pos hi1, if_neg (by decide)] at hev1
    have hdc_lt : Dc (circDc0 + (3 + 6 * i)) < 2 ^ w := by
      rw [hDcC _ (by omega), (dcCircuitWords_gate C ⟨i, hi1⟩).1]
      have := (C.gates ⟨i, hi1⟩).in1.isLt; omega
    have he_idx : evalHExpr w R A Dc wm1
        (eAdd (eV dvCircDc0) (eAdd (eC 3) (eMul (eC 6) (eV dvI)))) =
        some (circDc0 + (3 + 6 * i)) :=
      evalHExpr_add (init_eV ((hfr1 dvCircDc0 (by decide)).trans hDc0))
        (evalHExpr_add (init_eC (by omega))
          (evalHExpr_mul (init_eC (by omega)) (init_eV ((hfr1 dvI (by decide)).trans hI))
            (by omega) (by omega)) (by omega)) (by omega)
    obtain ⟨wm2, rem2, hev2, hrem2, hv2, hfr2⟩ :=
      init_assign (by omega) h2_12 dvTmpC om rem1 hwm1_lt
        (evalHExpr_descr he_idx (by omega) hdc_lt) (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hrem2
    refine ⟨wm2, rem2, hev1.trans hev2, by omega, ?_,
      fun x hx hne => (hfr2 x hx hne).trans (hfr1 x hx)⟩
    rw [hv2, hDcC _ (by omega), (dcCircuitWords_gate C ⟨i, hi1⟩).1]
    simp only [consFinEquiv, Equiv.coe_fn_mk, dif_pos hi1]; rfl
  · rw [if_neg hi1, if_pos rfl] at hev1
    have h1_I : wm1 dvI = i := (hfr1 dvI (by decide)).trans hI
    have h1_NG : wm1 dvNumGates = C.numGates := (hfr1 dvNumGates (by decide)).trans hNG
    have he2 : evalHExpr w R A Dc wm1 (eUlt (eV dvI) (eMul (eC 2) (eV dvNumGates))) =
        some (if i < 2 * C.numGates then 1 else 0) :=
      evalHExpr_ult (init_eV h1_I)
        (evalHExpr_mul (init_eC (by omega)) (init_eV h1_NG) (by omega) (by omega))
    obtain ⟨wm2, rem2, hev2, hrem2, hwm2_lt, hfr2⟩ :=
      init_ifZero (by omega) h2_12
        (hAssign dvTmpC (eV dvOutWire))
        (hAssign dvTmpC (eDescr (eAdd (eV dvCircDc0)
          (eAdd (eC 4) (eMul (eC 6) (eSub (eV dvI) (eV dvNumGates)))))))
        om rem1 hwm1_lt he2 (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hrem2
    by_cases hi2 : i < 2 * C.numGates
    · rw [if_pos hi2, if_neg (by decide)] at hev2
      have h4 : 4 + 6 * (i - C.numGates) = 3 + 6 * (i - C.numGates) + 1 := by omega
      have hdc_lt : Dc (circDc0 + (4 + 6 * (i - C.numGates))) < 2 ^ w := by
        rw [h4, hDcC _ (by omega), (dcCircuitWords_gate C ⟨i - C.numGates, by omega⟩).2.1]
        have := (C.gates ⟨i - C.numGates, by omega⟩).in2.isLt; omega
      have he_idx : evalHExpr w R A Dc wm2 (eAdd (eV dvCircDc0)
          (eAdd (eC 4) (eMul (eC 6) (eSub (eV dvI) (eV dvNumGates))))) =
          some (circDc0 + (4 + 6 * (i - C.numGates))) :=
        evalHExpr_add
          (init_eV ((hfr2 dvCircDc0 (by decide)).trans ((hfr1 dvCircDc0 (by decide)).trans hDc0)))
          (evalHExpr_add (init_eC (by omega))
            (evalHExpr_mul (init_eC (by omega))
              (evalHExpr_sub (init_eV ((hfr2 dvI (by decide)).trans h1_I))
                (init_eV ((hfr2 dvNumGates (by decide)).trans h1_NG))
                (by omega) (by omega) (by omega))
              (by omega) (by omega)) (by omega)) (by omega)
      obtain ⟨wm3, rem3, hev3, hrem3, hv3, hfr3⟩ :=
        init_assign (by omega) h2_12 dvTmpC om rem2 hwm2_lt
          (evalHExpr_descr he_idx (by omega) hdc_lt) (by dsimp only [hExprCost]; omega)
      dsimp only [hExprCost] at hrem3
      refine ⟨wm3, rem3, hev1.trans (hev2.trans hev3), by omega, ?_,
        fun x hx hne => (hfr3 x hx hne).trans ((hfr2 x hx).trans (hfr1 x hx))⟩
      rw [hv3, h4, hDcC _ (by omega), (dcCircuitWords_gate C ⟨i - C.numGates, by omega⟩).2.1]
      simp only [consFinEquiv, Equiv.coe_fn_mk, dif_neg hi1, dif_pos hi2]; rfl
    · rw [if_neg hi2, if_pos rfl] at hev2
      have h2_OW : wm2 dvOutWire = C.out.val :=
        (hfr2 dvOutWire (by decide)).trans ((hfr1 dvOutWire (by decide)).trans hOW)
      obtain ⟨wm3, rem3, hev3, hrem3, hv3, hfr3⟩ :=
        init_assign (by omega) h2_12 dvTmpC om rem2 hwm2_lt (init_eV h2_OW)
          (by dsimp only [hExprCost]; omega)
      dsimp only [hExprCost] at hrem3
      refine ⟨wm3, rem3, hev1.trans (hev2.trans hev3), by omega, ?_,
        fun x hx hne => (hfr3 x hx hne).trans ((hfr2 x hx).trans (hfr1 x hx))⟩
      rw [hv3]; simp only [consFinEquiv, Equiv.coe_fn_mk, dif_neg hi1, dif_neg hi2]; rfl

lemma finRange_take_succ {m j : ℕ} (hj : j < m) :
    (List.finRange m).take (j + 1) = (List.finRange m).take j ++ [⟨j, hj⟩] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hj)]
  simp

lemma finRange_filter_map_wireUses {n : ℕ} (C : ModelTransfer.B2Circuit n)
    (k : Fin (n + C.numGates)) :
    ((List.finRange (2 * C.numGates + 1)).filter
      (fun c => decide (consumerWire C (consFinEquiv n C.numGates c) = k))).map
      (consFinEquiv n C.numGates) = wireUses C k := by
  dsimp only [wireUses]
  have hall : (List.finRange (2 * C.numGates + 1)).map (consFinEquiv n C.numGates) =
      allWireConsumers n C.numGates := by
    apply List.ext_getElem
    · simp [allWireConsumers_length]
    · intro i hi1 _
      rw [List.getElem_map, List.getElem_finRange]
      exact (allWireConsumers_getElem ⟨i, by simpa using hi1⟩).symm
  rw [← hall, List.filter_map]
  rfl

private lemma evalMemStmt_hCIScanCons_tail {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 12 ≤ w)
    {wuCntP arcP numWires numCons j kwv cnt prev : ℕ}
    (h300 : 300 ≤ wuCntP) (hPtr : wuCntP + 3 * numWires = arcP)
    (hBound : arcP + 4 * numCons < 2 ^ (w - 1))
    (hj : j < numCons) (hkw_lt : kwv < numWires) (hcnt_lt : cnt < numCons)
    (hprev_lt : cnt ≠ 0 → prev < j)
    {w4 om : ℕ → ℕ} {r4 : ℕ} (hw4_lt : ∀ a, w4 a < 2 ^ w)
    (h4_wu : w4 dvWUCnt = wuCntP) (h4_ap : w4 dvArcPtr = arcP)
    (h4_ta : w4 dvTmpA = numWires) (h4_tb : w4 dvTmpB = numCons)
    (h4_i : w4 dvI = j) (h4_tc : w4 dvTmpC = kwv)
    (h4_td : w4 dvTmpD = cnt) (hv4 : w4 dvTmpE = prev)
    (hr4 : 264 * w + 1700 ≤ r4) :
    ∃ w10 r10,
      evalMemStmt w R A u Dc (mSeqList [
        hStore (eAdd (eAdd (eV dvArcPtr) (eV dvTmpB)) (eV dvI)) (eV dvTmpD),
        hStore (eAdd (eAdd (eV dvArcPtr) (eMul (eC 2) (eV dvTmpB))) (eV dvI)) (eV dvTmpE),
        hStore (eAdd (eAdd (eV dvArcPtr) (eMul (eC 3) (eV dvTmpB))) (eV dvI)) (eV dvTmpB),
        hIfZero (eV dvTmpD)
          (hStore (eAdd (eAdd (eV dvWUCnt) (eV dvTmpA)) (eV dvTmpC)) (eV dvI))
          (hStore (eAdd (eAdd (eV dvArcPtr) (eMul (eC 3) (eV dvTmpB))) (eV dvTmpE)) (eV dvI)),
        hStore (eAdd (eAdd (eV dvWUCnt) (eMul (eC 2) (eV dvTmpA))) (eV dvTmpC)) (eV dvI),
        hStore (eAdd (eV dvWUCnt) (eV dvTmpC)) (eAdd (eV dvTmpD) (eC 1))
      ]) w4 om r4 = some (w10, om, r10) ∧
      r4 ≤ r10 + (264 * w + 1700) ∧
      w10 (arcP + numCons + j) = cnt ∧
      w10 (arcP + 2 * numCons + j) = prev ∧
      w10 (arcP + 3 * numCons + j) = numCons ∧
      w10 (wuCntP + kwv) = cnt + 1 ∧
      w10 (wuCntP + 2 * numWires + kwv) = j ∧
      (cnt = 0 → w10 (wuCntP + numWires + kwv) = j) ∧
      (cnt ≠ 0 → w10 (arcP + 3 * numCons + prev) = j) ∧
      (∀ x, 32 ≤ x → x ≠ arcP + numCons + j → x ≠ arcP + 2 * numCons + j →
        x ≠ arcP + 3 * numCons + j → x ≠ wuCntP + kwv → x ≠ wuCntP + 2 * numWires + kwv →
        (cnt = 0 → x ≠ wuCntP + numWires + kwv) →
        (cnt ≠ 0 → x ≠ arcP + 3 * numCons + prev) → w10 x = w4 x) := by
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ (w - 1) * 2 = 2 ^ w := by rw [← Nat.pow_succ]; congr 1; omega
  obtain ⟨w5, r5, e5, hr5, hv5, fr5⟩ :=
    init_store (by omega) h2_12 om r4 hw4_lt
      (evalHExpr_add (evalHExpr_add (init_eV h4_ap) (init_eV h4_tb) (by omega))
        (init_eV h4_i) (by omega)) (init_eV h4_td)
      (by dsimp only [hExprCost]; linarith only [hr4])
  dsimp only [hExprCost] at hr5
  have hw5_lt := (evalMemStmt_props w R A u Dc (by omega) r4 _ w4 om w5 om r5 e5 hw4_lt).2
  have hsc5 : ∀ x, 32 ≤ x → x < 300 → w5 x = w4 x := fun x h1 h2 => fr5 x h1 (by omega)
  obtain ⟨w6, r6, e6, hr6, hv6, fr6⟩ :=
    init_store (by omega) h2_12 om r5 hw5_lt
      (evalHExpr_add
        (evalHExpr_add (init_eV ((hsc5 dvArcPtr (by decide) (by decide)).trans h4_ap))
          (evalHExpr_mul (init_eC (c := 2) (by omega))
            (init_eV ((hsc5 dvTmpB (by decide) (by decide)).trans h4_tb)) (by omega) (by omega))
          (by omega))
        (init_eV ((hsc5 dvI (by decide) (by decide)).trans h4_i)) (by omega))
      (init_eV ((hsc5 dvTmpE (by decide) (by decide)).trans hv4))
      (by dsimp only [hExprCost]; linarith only [hr4, hr5])
  dsimp only [hExprCost] at hr6
  have hw6_lt := (evalMemStmt_props w R A u Dc (by omega) r5 _ w5 om w6 om r6 e6 hw5_lt).2
  have hsc6 : ∀ x, 32 ≤ x → x < 300 → w6 x = w4 x := fun x h1 h2 =>
    (fr6 x h1 (by omega)).trans (hsc5 x h1 h2)
  obtain ⟨w7, r7, e7, hr7, hv7, fr7⟩ :=
    init_store (by omega) h2_12 om r6 hw6_lt
      (evalHExpr_add
        (evalHExpr_add (init_eV ((hsc6 dvArcPtr (by decide) (by decide)).trans h4_ap))
          (evalHExpr_mul (init_eC (c := 3) (by omega))
            (init_eV ((hsc6 dvTmpB (by decide) (by decide)).trans h4_tb)) (by omega) (by omega))
          (by omega))
        (init_eV ((hsc6 dvI (by decide) (by decide)).trans h4_i)) (by omega))
      (init_eV ((hsc6 dvTmpB (by decide) (by decide)).trans h4_tb))
      (by dsimp only [hExprCost]; linarith only [hr4, hr5, hr6])
  dsimp only [hExprCost] at hr7
  have hw7_lt := (evalMemStmt_props w R A u Dc (by omega) r6 _ w6 om w7 om r7 e7 hw6_lt).2
  have hsc7 : ∀ x, 32 ≤ x → x < 300 → w7 x = w4 x := fun x h1 h2 =>
    (fr7 x h1 (by omega)).trans (hsc6 x h1 h2)
  let s8t := hStore (eAdd (eAdd (eV dvWUCnt) (eV dvTmpA)) (eV dvTmpC)) (eV dvI)
  let s8e := hStore (eAdd (eAdd (eV dvArcPtr) (eMul (eC 3) (eV dvTmpB))) (eV dvTmpE)) (eV dvI)
  obtain ⟨w7a, r7a, e7a, hr7a, hw7a_lt, fr7a⟩ :=
    init_ifZero (by omega) h2_12 s8t s8e om r7 hw7_lt
      (init_eV ((hsc7 dvTmpD (by decide) (by decide)).trans h4_td))
      (by dsimp only [hExprCost]; linarith only [hr4, hr5, hr6, hr7])
  dsimp only [hExprCost] at hr7a
  have hsc7a : ∀ x, 32 ≤ x → x < 300 → w7a x = w4 x := fun x h1 h2 =>
    (fr7a x h1).trans (hsc7 x h1 h2)
  obtain ⟨w8, r8, e8, hr8, h8_0, h8_1, fr8⟩ : ∃ w8 r8,
      evalMemStmt w R A u Dc (hIfZero (eV dvTmpD) s8t s8e) w7 om r7 = some (w8, om, r8) ∧
      r7 ≤ r8 + (66 * w + 360) ∧
      (cnt = 0 → w8 (wuCntP + numWires + kwv) = j) ∧
      (cnt ≠ 0 → w8 (arcP + 3 * numCons + prev) = j) ∧
      (∀ a, 32 ≤ a → (cnt = 0 → a ≠ wuCntP + numWires + kwv) →
        (cnt ≠ 0 → a ≠ arcP + 3 * numCons + prev) → w8 a = w7 a) := by
    by_cases hc0 : cnt = 0
    · rw [if_pos hc0] at e7a
      obtain ⟨w8, r8, e8, hr8, hv8, fr8⟩ :=
        init_store (by omega) h2_12 om r7a hw7a_lt
          (evalHExpr_add
            (evalHExpr_add (init_eV ((hsc7a dvWUCnt (by decide) (by decide)).trans h4_wu))
              (init_eV ((hsc7a dvTmpA (by decide) (by decide)).trans h4_ta)) (by omega))
            (init_eV ((hsc7a dvTmpC (by decide) (by decide)).trans h4_tc)) (by omega))
          (init_eV ((hsc7a dvI (by decide) (by decide)).trans h4_i))
          (by dsimp only [hExprCost]; linarith only [hr4, hr5, hr6, hr7, hr7a])
      dsimp only [hExprCost] at hr8
      exact ⟨w8, r8, e7a.trans e8, by linarith only [hr7a, hr8],
        fun _ => hv8, fun h => absurd hc0 h,
        fun a ha h0 _ => (fr8 a ha (h0 hc0)).trans (fr7a a ha)⟩
    · rw [if_neg hc0] at e7a
      have hpj := hprev_lt hc0
      obtain ⟨w8, r8, e8, hr8, hv8, fr8⟩ :=
        init_store (by omega) h2_12 om r7a hw7a_lt
          (evalHExpr_add
            (evalHExpr_add (init_eV ((hsc7a dvArcPtr (by decide) (by decide)).trans h4_ap))
              (evalHExpr_mul (init_eC (c := 3) (by omega))
                (init_eV ((hsc7a dvTmpB (by decide) (by decide)).trans h4_tb))
                (by omega) (by omega)) (by omega))
            (init_eV ((hsc7a dvTmpE (by decide) (by decide)).trans hv4)) (by omega))
          (init_eV ((hsc7a dvI (by decide) (by decide)).trans h4_i))
          (by dsimp only [hExprCost]; linarith only [hr4, hr5, hr6, hr7, hr7a])
      dsimp only [hExprCost] at hr8
      exact ⟨w8, r8, e7a.trans e8, by linarith only [hr7a, hr8],
        fun h => absurd h hc0, fun _ => hv8,
        fun a ha _ h1 => (fr8 a ha (h1 hc0)).trans (fr7a a ha)⟩
  have hw8_lt := (evalMemStmt_props w R A u Dc (by omega) r7 _ w7 om w8 om r8 e8 hw7_lt).2
  have hsc8 : ∀ x, 32 ≤ x → x < 300 → w8 x = w4 x := fun x h1 h2 =>
    (fr8 x h1 (fun _ => by omega) (fun _ => by omega)).trans (hsc7 x h1 h2)
  obtain ⟨w9, r9, e9, hr9, hv9, fr9⟩ :=
    init_store (by omega) h2_12 om r8 hw8_lt
      (evalHExpr_add
        (evalHExpr_add (init_eV ((hsc8 dvWUCnt (by decide) (by decide)).trans h4_wu))
          (evalHExpr_mul (init_eC (c := 2) (by omega))
            (init_eV ((hsc8 dvTmpA (by decide) (by decide)).trans h4_ta)) (by omega) (by omega))
          (by omega))
        (init_eV ((hsc8 dvTmpC (by decide) (by decide)).trans h4_tc)) (by omega))
      (init_eV ((hsc8 dvI (by decide) (by decide)).trans h4_i))
      (by dsimp only [hExprCost]; linarith only [hr4, hr5, hr6, hr7, hr8])
  dsimp only [hExprCost] at hr9
  have hw9_lt := (evalMemStmt_props w R A u Dc (by omega) r8 _ w8 om w9 om r9 e9 hw8_lt).2
  have hsc9 : ∀ x, 32 ≤ x → x < 300 → w9 x = w4 x := fun x h1 h2 =>
    (fr9 x h1 (by omega)).trans (hsc8 x h1 h2)
  obtain ⟨w10, r10, e10, hr10, hv10, fr10⟩ :=
    init_store (by omega) h2_12 om r9 hw9_lt
      (evalHExpr_add (init_eV ((hsc9 dvWUCnt (by decide) (by decide)).trans h4_wu))
        (init_eV ((hsc9 dvTmpC (by decide) (by decide)).trans h4_tc)) (by omega))
      (evalHExpr_add (init_eV ((hsc9 dvTmpD (by decide) (by decide)).trans h4_td))
        (init_eC (c := 1) (by omega)) (by omega))
      (by dsimp only [hExprCost]; linarith only [hr4, hr5, hr6, hr7, hr8, hr9])
  dsimp only [hExprCost] at hr10
  have hev := hMemStmt_seq_eq (by omega) hw4_lt e5
    (hMemStmt_seq_eq (by omega) hw5_lt e6
      (hMemStmt_seq_eq (by omega) hw6_lt e7
        (hMemStmt_seq_eq (by omega) hw7_lt e8
          (hMemStmt_seq_eq (by omega) hw8_lt e9 e10))))
  have h10_8 : ∀ a, 32 ≤ a → a ≠ wuCntP + kwv → a ≠ wuCntP + 2 * numWires + kwv →
      w10 a = w8 a := fun a ha h1 h2 => (fr10 a ha h1).trans (fr9 a ha h2)
  refine ⟨w10, r10, hev, by linarith only [hr5, hr6, hr7, hr8, hr9, hr10],
    ?_, ?_, ?_, hv10, (fr10 _ (by omega) (by omega)).trans hv9,
    fun hc0 => (h10_8 _ (by omega) (by omega) (by omega)).trans (h8_0 hc0),
    fun hc0 => (h10_8 _ (by omega) (by omega) (by omega)).trans (h8_1 hc0),
    fun x hx h2 h3 h4 h5 h6 h7 h8 =>
      (h10_8 x hx h5 h6).trans ((fr8 x hx h7 h8).trans ((fr7 x hx h4).trans
        ((fr6 x hx h3).trans (fr5 x hx h2))))⟩
  · exact (h10_8 _ (by omega) (by omega) (by omega)).trans
      ((fr8 _ (by omega) (fun _ => by omega) (fun _ => by omega)).trans
        ((fr7 _ (by omega) (by omega)).trans ((fr6 _ (by omega) (by omega)).trans hv5)))
  · exact (h10_8 _ (by omega) (by omega) (by omega)).trans
      ((fr8 _ (by omega) (fun _ => by omega) (fun _ => by omega)).trans
        ((fr7 _ (by omega) (by omega)).trans hv6))
  · exact (h10_8 _ (by omega) (by omega) (by omega)).trans
      ((fr8 _ (by omega) (fun _ => by omega) (fun hc0 => by have := hprev_lt hc0; omega)).trans hv7)

private lemma evalMemStmt_hCIScanCons_body {w R A u n : ℕ} {Dc : ℕ → ℕ} (hw : 12 ≤ w)
    (C : ModelTransfer.B2Circuit n) {circDc0 wuCntP arcP j cnt prev : ℕ}
    (h300 : 300 ≤ wuCntP)
    (hPtr : wuCntP + 3 * (n + C.numGates) = arcP)
    (hBound : arcP + 4 * (2 * C.numGates + 1) < 2 ^ (w - 1))
    (hCW_w : n + C.numGates < 2 ^ (w - 1))
    (hCDc_ra : circDc0 + (3 + 6 * C.numGates) ≤ R * A)
    (hCDc_w : circDc0 + (3 + 6 * C.numGates) < 2 ^ (w - 1))
    (hDcC : ∀ m (hm : m < 3 + 6 * C.numGates),
      Dc (circDc0 + m) = (dcCircuitWords C)[m]'(by rw [dcCircuitWords_length]; exact hm))
    (hj : j < 2 * C.numGates + 1) (hcnt_lt : cnt < 2 * C.numGates + 1)
    (hprev_lt : cnt ≠ 0 → prev < j)
    {wm om : ℕ → ℕ} {rem : ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (hNG : wm dvNumGates = C.numGates) (hOW : wm dvOutWire = C.out.val)
    (hDc0 : wm dvCircDc0 = circDc0)
    (hWU : wm dvWUCnt = wuCntP) (hAP : wm dvArcPtr = arcP)
    (hTA : wm dvTmpA = n + C.numGates) (hTB : wm dvTmpB = 2 * C.numGates + 1)
    (hI : wm dvI = j)
    (hCnt : wm (wuCntP + (consumerWire C (consFinEquiv n C.numGates ⟨j, hj⟩)).val) = cnt)
    (hLast : wm (wuCntP + 2 * (n + C.numGates) +
      (consumerWire C (consFinEquiv n C.numGates ⟨j, hj⟩)).val) = prev)
    (hrem : 630 * w + 2800 ≤ rem) :
    let numWires := n + C.numGates
    let numCons := 2 * C.numGates + 1
    let kwv := (consumerWire C (consFinEquiv n C.numGates ⟨j, hj⟩)).val
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mSeqList [
        hIfZero (eUlt (eV dvI) (eV dvNumGates))
          (hIfZero (eUlt (eV dvI) (eMul (eC 2) (eV dvNumGates)))
            (hAssign dvTmpC (eV dvOutWire))
            (hAssign dvTmpC (eDescr (eAdd (eV dvCircDc0)
              (eAdd (eC 4) (eMul (eC 6) (eSub (eV dvI) (eV dvNumGates))))))))
          (hAssign dvTmpC (eDescr (eAdd (eV dvCircDc0) (eAdd (eC 3) (eMul (eC 6) (eV dvI)))))),
        hStore (eAdd (eV dvArcPtr) (eV dvI)) (eV dvTmpC),
        hAssign dvTmpD (eLoad (eAdd (eV dvWUCnt) (eV dvTmpC))),
        hAssign dvTmpE (eLoad (eAdd (eAdd (eV dvWUCnt) (eMul (eC 2) (eV dvTmpA))) (eV dvTmpC))),
        hStore (eAdd (eAdd (eV dvArcPtr) (eV dvTmpB)) (eV dvI)) (eV dvTmpD),
        hStore (eAdd (eAdd (eV dvArcPtr) (eMul (eC 2) (eV dvTmpB))) (eV dvI)) (eV dvTmpE),
        hStore (eAdd (eAdd (eV dvArcPtr) (eMul (eC 3) (eV dvTmpB))) (eV dvI)) (eV dvTmpB),
        hIfZero (eV dvTmpD)
          (hStore (eAdd (eAdd (eV dvWUCnt) (eV dvTmpA)) (eV dvTmpC)) (eV dvI))
          (hStore (eAdd (eAdd (eV dvArcPtr) (eMul (eC 3) (eV dvTmpB))) (eV dvTmpE)) (eV dvI)),
        hStore (eAdd (eAdd (eV dvWUCnt) (eMul (eC 2) (eV dvTmpA))) (eV dvTmpC)) (eV dvI),
        hStore (eAdd (eV dvWUCnt) (eV dvTmpC)) (eAdd (eV dvTmpD) (eC 1))
      ]) wm om rem = some (wm', om, rem') ∧
      rem - (630 * w + 2800) ≤ rem' ∧
      wm' (arcP + j) = kwv ∧
      wm' (arcP + numCons + j) = cnt ∧
      wm' (arcP + 2 * numCons + j) = prev ∧
      wm' (arcP + 3 * numCons + j) = numCons ∧
      wm' (wuCntP + kwv) = cnt + 1 ∧
      wm' (wuCntP + 2 * numWires + kwv) = j ∧
      (cnt = 0 → wm' (wuCntP + numWires + kwv) = j) ∧
      (cnt ≠ 0 → wm' (arcP + 3 * numCons + prev) = j) ∧
      (∀ x, 32 ≤ x → x ∉ [dvTmpC, dvTmpD, dvTmpE] →
        x ≠ arcP + j → x ≠ arcP + numCons + j → x ≠ arcP + 2 * numCons + j →
        x ≠ arcP + 3 * numCons + j → x ≠ wuCntP + kwv → x ≠ wuCntP + 2 * numWires + kwv →
        (cnt = 0 → x ≠ wuCntP + numWires + kwv) →
        (cnt ≠ 0 → x ≠ arcP + 3 * numCons + prev) → wm' x = wm x) := by
  intro numWires numCons kwv
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ (w - 1) * 2 = 2 ^ w := by rw [← Nat.pow_succ]; congr 1; omega
  have hkw_lt : kwv < numWires := (consumerWire C (consFinEquiv n C.numGates ⟨j, hj⟩)).isLt
  obtain ⟨w1, r1, e1, hr1, hv1, fr1⟩ :=
    evalMemStmt_hCIScanCons_wire (om := om) (rem := rem) hw C hj hCW_w hCDc_ra hCDc_w hDcC
      hwm hNG hOW hDc0 hI (by omega)
  have hw1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om w1 om r1 e1 hwm).2
  have h1_ap : w1 dvArcPtr = arcP := (fr1 dvArcPtr (by decide) (by decide)).trans hAP
  have h1_i : w1 dvI = j := (fr1 dvI (by decide) (by decide)).trans hI
  have h1_wu : w1 dvWUCnt = wuCntP := (fr1 dvWUCnt (by decide) (by decide)).trans hWU
  have h1_ta : w1 dvTmpA = numWires := (fr1 dvTmpA (by decide) (by decide)).trans hTA
  have h1_tb : w1 dvTmpB = numCons := (fr1 dvTmpB (by decide) (by decide)).trans hTB
  obtain ⟨w2, r2, e2, hr2, hv2, fr2⟩ :=
    init_store (by omega) h2_12 om r1 hw1_lt
      (evalHExpr_add (init_eV h1_ap) (init_eV h1_i) (by omega)) (init_eV hv1)
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr2
  have hw2_lt := (evalMemStmt_props w R A u Dc (by omega) r1 _ w1 om w2 om r2 e2 hw1_lt).2
  have hsc2 : ∀ x, 32 ≤ x → x < 300 → w2 x = w1 x := fun x h1 h2 => fr2 x h1 (by omega)
  have h2_wu : w2 dvWUCnt = wuCntP := (hsc2 dvWUCnt (by decide) (by decide)).trans h1_wu
  have h2_tc : w2 dvTmpC = kwv := (hsc2 dvTmpC (by decide) (by decide)).trans hv1
  have h2_cnt : w2 (wuCntP + kwv) = cnt :=
    (fr2 _ (by omega) (by omega)).trans ((fr1 _ (by omega) (by dsimp [dvTmpC]; omega)).trans hCnt)
  have h2_last : w2 (wuCntP + 2 * numWires + kwv) = prev :=
    (fr2 _ (by omega) (by omega)).trans ((fr1 _ (by omega) (by dsimp [dvTmpC]; omega)).trans hLast)
  obtain ⟨w3, r3, e3, hr3, hv3, fr3⟩ :=
    init_assign_load (by omega) h2_12 dvTmpD om r2 hw2_lt
      (evalHExpr_add (init_eV h2_wu) (init_eV h2_tc) (by omega)) (by omega) h2_cnt
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr3
  have hw3_lt := (evalMemStmt_props w R A u Dc (by omega) r2 _ w2 om w3 om r3 e3 hw2_lt).2
  obtain ⟨w4, r4, e4, hr4, hv4, fr4⟩ :=
    init_assign_load (by omega) h2_12 dvTmpE om r3 hw3_lt
      (evalHExpr_add
        (evalHExpr_add (init_eV ((fr3 dvWUCnt (by decide) (by decide)).trans h2_wu))
          (evalHExpr_mul (init_eC (c := 2) (by omega))
            (init_eV ((fr3 dvTmpA (by decide) (by decide)).trans
              ((hsc2 dvTmpA (by decide) (by decide)).trans h1_ta)))
            (by omega) (by omega)) (by omega))
        (init_eV ((fr3 dvTmpC (by decide) (by decide)).trans h2_tc)) (by omega))
      (by omega) ((fr3 _ (by omega) (by dsimp [dvTmpD]; omega)).trans h2_last)
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr4
  have hw4_lt := (evalMemStmt_props w R A u Dc (by omega) r3 _ w3 om w4 om r4 e4 hw3_lt).2
  have hk4 : ∀ x, 32 ≤ x → x ∉ [dvTmpD, dvTmpE] → w4 x = w2 x := fun x hx hn =>
    (fr4 x hx (fun h => hn (by simp [h]))).trans (fr3 x hx (fun h => hn (by simp [h])))
  have h4_ap : w4 dvArcPtr = arcP :=
    (hk4 dvArcPtr (by decide) (by decide)).trans ((hsc2 dvArcPtr (by decide) (by decide)).trans
      h1_ap)
  have h4_tb : w4 dvTmpB = numCons :=
    (hk4 dvTmpB (by decide) (by decide)).trans ((hsc2 dvTmpB (by decide) (by decide)).trans h1_tb)
  have h4_ta : w4 dvTmpA = numWires :=
    (hk4 dvTmpA (by decide) (by decide)).trans ((hsc2 dvTmpA (by decide) (by decide)).trans h1_ta)
  have h4_wu : w4 dvWUCnt = wuCntP := (hk4 dvWUCnt (by decide) (by decide)).trans h2_wu
  have h4_tc : w4 dvTmpC = kwv := (hk4 dvTmpC (by decide) (by decide)).trans h2_tc
  have h4_i : w4 dvI = j :=
    (hk4 dvI (by decide) (by decide)).trans ((hsc2 dvI (by decide) (by decide)).trans h1_i)
  have h4_td : w4 dvTmpD = cnt := (fr4 dvTmpD (by decide) (by decide)).trans hv3
  have hr1' := Nat.sub_le_iff_le_add.mp hr1
  obtain ⟨w10, r10, etail, hrtail, ha1, ha2, ha3, hwc, hwl, hwh, hwp, frtail⟩ :=
    evalMemStmt_hCIScanCons_tail (om := om) (r4 := r4) hw h300 hPtr hBound hj hkw_lt
      hcnt_lt hprev_lt hw4_lt h4_wu h4_ap h4_ta h4_tb h4_i h4_tc h4_td hv4
      (by linarith only [hrem, hr1', hr2, hr3, hr4])
  have hev := hMemStmt_seq_eq (by omega) hwm e1
    (hMemStmt_seq_eq (by omega) hw1_lt e2
      (hMemStmt_seq_eq (by omega) hw2_lt e3
        (hMemStmt_seq_eq (by omega) hw3_lt e4 etail)))
  refine ⟨w10, r10, hev,
    Nat.sub_le_iff_le_add.mpr (by linarith only [hr1', hr2, hr3, hr4, hrtail]),
    ?_, ha1, ha2, ha3, hwc, hwl, hwh, hwp,
    fun x hx hn h1 h2 h3 h4 h5 h6 h7 h8 =>
      (frtail x hx h2 h3 h4 h5 h6 h7 h8).trans
        ((hk4 x hx (init_not_mem_sub hn)).trans
          ((fr2 x hx h1).trans (fr1 x hx (fun h => hn (by simp [h])))))⟩
  exact (frtail _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun _ => by omega) (fun _ => by omega)).trans
    ((hk4 _ (by omega) (init_not_mem (B := 300) (by decide) (by omega))).trans hv2)

lemma evalMemStmt_hCIScanCons {w R A u n : ℕ} {Dc : ℕ → ℕ} (hw : 12 ≤ w)
    (C : ModelTransfer.B2Circuit n) {circDc0 wuCntP arcP : ℕ}
    (h300 : 300 ≤ wuCntP)
    (hPtr : wuCntP + 3 * (n + C.numGates) = arcP)
    (hBound : arcP + 4 * (2 * C.numGates + 1) < 2 ^ (w - 1))
    (hCW_w : n + C.numGates < 2 ^ (w - 1))
    (hCDc_ra : circDc0 + (3 + 6 * C.numGates) ≤ R * A)
    (hCDc_w : circDc0 + (3 + 6 * C.numGates) < 2 ^ (w - 1))
    (hDcC : ∀ m (hm : m < 3 + 6 * C.numGates),
      Dc (circDc0 + m) = (dcCircuitWords C)[m]'(by rw [dcCircuitWords_length]; exact hm))
    {wm om : ℕ → ℕ} {rem : ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (hNG : wm dvNumGates = C.numGates) (hOW : wm dvOutWire = C.out.val)
    (hDc0 : wm dvCircDc0 = circDc0)
    (hWU : wm dvWUCnt = wuCntP) (hAP : wm dvArcPtr = arcP)
    (hTA : wm dvTmpA = n + C.numGates) (hTB : wm dvTmpB = 2 * C.numGates + 1)
    (hInit : ∀ k < n + C.numGates, wm (wuCntP + k) = 0 ∧
      wm (wuCntP + (n + C.numGates) + k) = 2 * C.numGates + 1 ∧
      wm (wuCntP + 2 * (n + C.numGates) + k) = 2 * C.numGates + 1)
    (hrem : (2 * C.numGates + 1) * (630 * w + 3000) + 200 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc hCIScanCons wm om rem = some (wm', om, rem') ∧
      rem - ((2 * C.numGates + 1) * (630 * w + 3000) + 200) ≤ rem' ∧
      (∀ k : Fin (n + C.numGates),
        wm' (wuCntP + k.val) = (wireUses C k).length ∧
        wm' (wuCntP + (n + C.numGates) + k.val) =
          if h : wireUses C k ≠ [] then
            ((consFinEquiv n C.numGates).symm ((wireUses C k).head h)).val
          else 2 * C.numGates + 1) ∧
      (∀ c : Fin (2 * C.numGates + 1),
        let kw := consumerWire C (consFinEquiv n C.numGates c)
        let idx := consumerChainIdx C (consFinEquiv n C.numGates c)
        wm' (arcP + c.val) = kw.val ∧
        wm' (arcP + (2 * C.numGates + 1) + c.val) = idx ∧
        wm' (arcP + 2 * (2 * C.numGates + 1) + c.val) =
          (if _h0 : idx = 0 then 2 * C.numGates + 1
           else ((consFinEquiv n C.numGates).symm
             ((wireUses C kw)[idx - 1]'(by
               dsimp only [kw, idx]
               have := consumerChainIdx_lt C (consFinEquiv n C.numGates c); omega))).val) ∧
        wm' (arcP + 3 * (2 * C.numGates + 1) + c.val) =
          if hc : idx + 1 < (wireUses C kw).length then
            ((consFinEquiv n C.numGates).symm ((wireUses C kw)[idx + 1]'hc)).val
          else 2 * C.numGates + 1) ∧
      (∀ x, 32 ≤ x →
        x ∉ [dvI, dvIBnd, dvTmpC, dvTmpD, dvE, dvTmpE] →
        (x < wuCntP ∨ arcP + 4 * (2 * C.numGates + 1) ≤ x) → wm' x = wm x) := by
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ (w - 1) * 2 = 2 ^ w := by rw [← Nat.pow_succ]; congr 1; omega
  set numWires := n + C.numGates
  set numCons := 2 * C.numGates + 1
  let prefUses : Fin numWires → ℕ → List (Fin numCons) := fun k j =>
    ((List.finRange numCons).take j).filter
      (fun c => decide (consumerWire C (consFinEquiv n C.numGates c) = k))
  have hpu_nodup : ∀ k j, (prefUses k j).Nodup := fun k j =>
    (List.nodup_finRange numCons).take.filter _
  have hpu_mem : ∀ k j c, c ∈ prefUses k j ↔
      c.val < j ∧ consumerWire C (consFinEquiv n C.numGates c) = k := by
    intro k j c
    simp only [prefUses, List.mem_filter, List.mem_take_iff_getElem, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨t, ht, hget⟩, rfl⟩
      have htv : t = c.val := by
        have := congrArg Fin.val hget; simpa using this
      have := lt_of_lt_of_le ht (Nat.min_le_left _ _)
      exact ⟨by omega, rfl⟩
    · rintro ⟨hcj, rfl⟩
      exact ⟨⟨c.val, by simp [hcj, c.isLt], by simp⟩, rfl⟩
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun m w' =>
    m ≤ numCons ∧ w' dvIBnd = numCons ∧ w' dvI = numCons - m ∧
    w' dvNumGates = C.numGates ∧ w' dvOutWire = C.out.val ∧ w' dvCircDc0 = circDc0 ∧
    w' dvWUCnt = wuCntP ∧ w' dvArcPtr = arcP ∧ w' dvTmpA = numWires ∧ w' dvTmpB = numCons ∧
    (∀ k : Fin numWires,
      w' (wuCntP + k.val) = (prefUses k (numCons - m)).length ∧
      w' (wuCntP + numWires + k.val) =
        (if h : prefUses k (numCons - m) ≠ [] then
          ((prefUses k (numCons - m)).head h).val else numCons) ∧
      w' (wuCntP + 2 * numWires + k.val) =
        if h : prefUses k (numCons - m) ≠ [] then
          ((prefUses k (numCons - m)).getLast h).val else numCons) ∧
    (∀ c : Fin numCons, c.val < numCons - m →
      let kw := consumerWire C (consFinEquiv n C.numGates c)
      let pu := prefUses kw (numCons - m)
      let idx := pu.idxOf c
      w' (arcP + c.val) = kw.val ∧
      w' (arcP + numCons + c.val) = idx ∧
      w' (arcP + 2 * numCons + c.val) =
        (if idx = 0 then numCons else (pu.getD (idx - 1) c).val) ∧
      w' (arcP + 3 * numCons + c.val) =
        if idx + 1 < pu.length then (pu.getD (idx + 1) c).val else numCons) ∧
    (∀ x, 32 ≤ x →
      x ∉ [dvI, dvIBnd, dvTmpC, dvTmpD, dvE, dvTmpE] →
      (x < wuCntP ∨ arcP + 4 * numCons ≤ x) → w' x = wm x)
  let body : MemStmt := mSeqList [
    hIfZero (eUlt (eV dvI) (eV dvNumGates))
      (hIfZero (eUlt (eV dvI) (eMul (eC 2) (eV dvNumGates)))
        (hAssign dvTmpC (eV dvOutWire))
        (hAssign dvTmpC (eDescr (eAdd (eV dvCircDc0)
          (eAdd (eC 4) (eMul (eC 6) (eSub (eV dvI) (eV dvNumGates))))))))
      (hAssign dvTmpC (eDescr (eAdd (eV dvCircDc0) (eAdd (eC 3) (eMul (eC 6) (eV dvI)))))),
    hStore (eAdd (eV dvArcPtr) (eV dvI)) (eV dvTmpC),
    hAssign dvTmpD (eLoad (eAdd (eV dvWUCnt) (eV dvTmpC))),
    hAssign dvTmpE (eLoad (eAdd (eAdd (eV dvWUCnt) (eMul (eC 2) (eV dvTmpA))) (eV dvTmpC))),
    hStore (eAdd (eAdd (eV dvArcPtr) (eV dvTmpB)) (eV dvI)) (eV dvTmpD),
    hStore (eAdd (eAdd (eV dvArcPtr) (eMul (eC 2) (eV dvTmpB))) (eV dvI)) (eV dvTmpE),
    hStore (eAdd (eAdd (eV dvArcPtr) (eMul (eC 3) (eV dvTmpB))) (eV dvI)) (eV dvTmpB),
    hIfZero (eV dvTmpD)
      (hStore (eAdd (eAdd (eV dvWUCnt) (eV dvTmpA)) (eV dvTmpC)) (eV dvI))
      (hStore (eAdd (eAdd (eV dvArcPtr) (eMul (eC 3) (eV dvTmpB))) (eV dvTmpE)) (eV dvI)),
    hStore (eAdd (eAdd (eV dvWUCnt) (eMul (eC 2) (eV dvTmpA))) (eV dvTmpC)) (eV dvI),
    hStore (eAdd (eV dvWUCnt) (eV dvTmpC)) (eAdd (eV dvTmpD) (eC 1)) ]
  let stepC := 630 * w + 2800
  have hStep : ∀ m w' o' r', 0 < m → Inv m w' → (∀ a, w' a < 2 ^ w) → stepC ≤ r' →
      ∃ w1 o1 r1,
        evalMemStmt w R A u Dc body w' o' r' = some (w1, o1, r1) ∧
        r' - stepC ≤ r1 ∧ w1 dvI = w' dvI ∧ w1 dvIBnd = w' dvIBnd ∧
        Inv (m - 1) (Function.update w1 dvI (w' dvI + 1)) := by
    intro m w' o' r' hm ⟨hmle, hbnd, hi, hng, how, hdc0, hwu, hap, hta, htb,
      hWires, hArcs, hOth⟩ hw'lt hr'
    set j := numCons - m
    have hj_lt : j < numCons := by omega
    have hj1 : numCons - (m - 1) = j + 1 := by omega
    let cf : Fin numCons := ⟨j, hj_lt⟩
    let kw := consumerWire C (consFinEquiv n C.numGates cf)
    have hkw_lt : kw.val < numWires := kw.isLt
    set cnt := (prefUses kw j).length
    set prev := if h : prefUses kw j ≠ [] then ((prefUses kw j).getLast h).val else numCons
    have hcnt_lt : cnt < numCons := by
      have : (prefUses kw j).length ≤ ((List.finRange numCons).take j).length :=
        List.length_filter_le _ _
      simp only [List.length_take, List.length_finRange] at this; omega
    have hprev_lt : cnt ≠ 0 → prev < j := fun hc => by
      dsimp only [prev]
      have hne : prefUses kw j ≠ [] := fun he => hc (by simp [cnt, he])
      rw [dif_pos hne]
      exact ((hpu_mem kw j _).mp (List.getLast_mem hne)).1
    obtain ⟨w10, r10, hev, hr10, ha0, ha1, ha2, ha3, hw_cnt, hw_last, hw_hd, hw_pn, hpres⟩ :=
      evalMemStmt_hCIScanCons_body (om := o') (rem := r') hw C h300 hPtr hBound hCW_w
        hCDc_ra hCDc_w hDcC hj_lt hcnt_lt hprev_lt hw'lt hng how hdc0 hwu hap hta htb hi
        (hWires kw).1 (hWires kw).2.2 hr'
    have hsc : ∀ s, 32 ≤ s → s < 300 → s ∉ [dvTmpC, dvTmpD, dvTmpE] → w10 s = w' s :=
      fun s h1 h2 hn => hpres s h1 hn (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (fun _ => by omega) (fun _ => by omega)
    have hhp : ∀ a, 300 ≤ a →
        a ≠ arcP + j → a ≠ arcP + numCons + j → a ≠ arcP + 2 * numCons + j →
        a ≠ arcP + 3 * numCons + j → a ≠ wuCntP + kw.val →
        a ≠ wuCntP + 2 * numWires + kw.val →
        (cnt = 0 → a ≠ wuCntP + numWires + kw.val) →
        (cnt ≠ 0 → a ≠ arcP + 3 * numCons + prev) → w10 a = w' a :=
      fun a ha => hpres a (by omega) (init_not_mem (B := 300) (by decide) ha)
    have hpu_step : ∀ k : Fin numWires, prefUses k (j + 1) =
        if k = kw then prefUses kw j ++ [cf] else prefUses k j := by
      intro k
      dsimp only [prefUses]
      rw [finRange_take_succ hj_lt, List.filter_append]
      split_ifs with hkk
      · subst hkk; simp [kw, cf]
      · simp [kw, cf, Ne.symm hkk]
    refine ⟨w10, o', r10, hev, hr10,
      hsc dvI (by decide) (by decide) (by decide),
      hsc dvIBnd (by decide) (by decide) (by decide),
      by omega,
      by rw [Function.update_of_ne (by decide), hsc dvIBnd (by decide) (by decide) (by decide),
          hbnd],
      by rw [Function.update_self, hi, hj1],
      by rw [Function.update_of_ne (by decide),
          hsc dvNumGates (by decide) (by decide) (by decide), hng],
      by rw [Function.update_of_ne (by decide),
          hsc dvOutWire (by decide) (by decide) (by decide), how],
      by rw [Function.update_of_ne (by decide),
          hsc dvCircDc0 (by decide) (by decide) (by decide), hdc0],
      by rw [Function.update_of_ne (by decide),
          hsc dvWUCnt (by decide) (by decide) (by decide), hwu],
      by rw [Function.update_of_ne (by decide),
          hsc dvArcPtr (by decide) (by decide) (by decide), hap],
      by rw [Function.update_of_ne (by decide),
          hsc dvTmpA (by decide) (by decide) (by decide), hta],
      by rw [Function.update_of_ne (by decide),
          hsc dvTmpB (by decide) (by decide) (by decide), htb],
      fun k => ?_, fun c hc => ?_, fun x hx hnot hrng => ?_⟩
    · rw [Function.update_of_ne (by dsimp [dvI]; omega),
        Function.update_of_ne (by dsimp [dvI]; omega),
        Function.update_of_ne (by dsimp [dvI]; omega), hj1, hpu_step k]
      by_cases hkk : k = kw
      · subst hkk; rw [if_pos rfl]
        have hne' : prefUses kw j ++ [cf] ≠ [] := by simp
        refine ⟨by rw [List.length_append, List.length_singleton]; exact hw_cnt, ?_, ?_⟩
        · rw [dif_pos hne']
          by_cases hc0 : cnt = 0
          · have he : prefUses kw j = [] := List.eq_nil_of_length_eq_zero hc0
            rw [hw_hd hc0]; simp [he, cf]
          · have hne : prefUses kw j ≠ [] := fun h => hc0 (by simp [cnt, h])
            rw [List.head_append_left hne,
              hhp _ (by omega) (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) (fun h => absurd h hc0) (fun _ => by omega),
              (hWires kw).2.1, dif_pos hne]
        · rw [dif_pos hne', hw_last]; simp [cf]
      · rw [if_neg hkk]
        have hkv_ne : k.val ≠ kw.val := fun h => hkk (Fin.ext h)
        have hk_lt : k.val < numWires := k.isLt
        exact ⟨(hhp _ (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (fun _ => by omega) (fun _ => by omega)).trans (hWires k).1,
          (hhp _ (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (fun _ => by omega) (fun _ => by omega)).trans (hWires k).2.1,
          (hhp _ (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (fun _ => by omega) (fun _ => by omega)).trans (hWires k).2.2⟩
    · dsimp only
      rw [Function.update_of_ne (by dsimp [dvI]; omega),
        Function.update_of_ne (by dsimp [dvI]; omega),
        Function.update_of_ne (by dsimp [dvI]; omega),
        Function.update_of_ne (by dsimp [dvI]; omega)]
      rw [hj1] at hc ⊢
      set kc := consumerWire C (consFinEquiv n C.numGates c)
      rw [hpu_step kc]
      by_cases hkc : kc = kw
      · rw [if_pos hkc]
        by_cases hcj : c.val = j
        · have hcf : c = cf := Fin.ext hcj
          subst hcf
          have hcmem : cf ∉ prefUses kw j := fun h => by
            have := ((hpu_mem kw j cf).mp h).1; dsimp [cf] at this; omega
          have hidx_eq : (prefUses kw j ++ [cf]).idxOf cf = cnt := by
            rw [List.idxOf_append, if_neg hcmem, List.idxOf_cons_self, Nat.zero_add]
          refine ⟨by rw [hkc]; exact ha0, by rw [hidx_eq]; exact ha1, ?_, ?_⟩
          · rw [hidx_eq, show cf.val = j from rfl, ha2]
            dsimp only [prev]
            by_cases hc0 : cnt = 0
            · have he : prefUses kw j = [] := List.eq_nil_of_length_eq_zero hc0
              simp [hc0, he]
            · have hne : prefUses kw j ≠ [] := fun h => hc0 (by simp [cnt, h])
              rw [if_neg hc0, dif_pos hne, List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by dsimp only [cnt] at hc0 ⊢; omega),
                List.getElem?_eq_getElem (by dsimp only [cnt] at hc0 ⊢; omega),
                Option.getD_some, List.getLast_eq_getElem]
          · rw [hidx_eq, show cf.val = j from rfl, ha3]
            simp [cnt, numCons]
        · have hclt : c.val < j := by omega
          have hold := hArcs c hclt
          dsimp only at hold
          have hcmem : c ∈ prefUses kw j := (hpu_mem kw j c).mpr ⟨hclt, hkc⟩
          have hidx_eq : (prefUses kw j ++ [cf]).idxOf c = (prefUses kw j).idxOf c := by
            rw [List.idxOf_append, if_pos hcmem]
          have hidx_lt : (prefUses kw j).idxOf c < cnt := List.idxOf_lt_length_iff.mpr hcmem
          have hpu_kc : prefUses kc j = prefUses kw j := congrArg (prefUses · j) hkc
          refine ⟨(hhp _ (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (fun _ => by omega) (fun _ => by omega)).trans hold.1,
            ?_, ?_, ?_⟩
          · rw [hidx_eq, ← hpu_kc]
            exact (hhp _ (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (fun _ => by omega) (fun _ => by omega)).trans hold.2.1
          · rw [hidx_eq, (hhp _ (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (fun _ => by omega) (fun _ => by omega)).trans hold.2.2.1,
              hpu_kc]
            by_cases h0 : (prefUses kw j).idxOf c = 0
            · simp [h0]
            · rw [if_neg h0, if_neg h0, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by dsimp only [cnt] at hidx_lt; omega)]
          · rw [hidx_eq]
            by_cases hlast : (prefUses kw j).idxOf c + 1 = cnt
            · have hc0 : cnt ≠ 0 := by omega
              have hne : prefUses kw j ≠ [] := fun he => hc0 (by simp [cnt, he])
              have hc_eq_prev : c.val = prev := by
                dsimp only [prev]; rw [dif_pos hne, List.getLast_eq_getElem]
                have hget := List.getElem_idxOf hidx_lt
                have hidx_l : (prefUses kw j).idxOf c = (prefUses kw j).length - 1 := by
                  dsimp only [cnt] at hlast; omega
                have := congrArg Fin.val hget
                simp only [hidx_l] at this; exact this.symm
              rw [hc_eq_prev, hw_pn hc0, if_pos (by simp [cnt, hlast]),
                List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by dsimp only [cnt] at hlast; omega)]
              simp [hlast, cnt, cf]
            · have hnotp : c.val ≠ prev := fun h => by
                have hne : prefUses kw j ≠ [] := fun he => by simp [cnt, he] at hidx_lt
                dsimp only [prev] at h; rw [dif_pos hne, List.getLast_eq_getElem] at h
                have hget_eq : c = (prefUses kw j)[(prefUses kw j).length - 1]'(by
                    have := List.length_pos_of_ne_nil hne; omega) := Fin.ext h
                have hidx1 : (prefUses kw j).idxOf c = (prefUses kw j).length - 1 := by
                  rw [hget_eq]; exact (hpu_nodup kw j).idxOf_getElem _ _
                dsimp only [cnt] at hlast hidx_lt; omega
              rw [(hhp _ (by omega) (by omega) (by omega) (by omega) (by omega)
                  (by omega) (by omega) (fun _ => by omega) (fun _ => by omega)).trans
                  hold.2.2.2, hpu_kc]
              have hlt1 : (prefUses kw j).idxOf c + 1 < (prefUses kw j).length := by
                dsimp only [cnt] at hlast hidx_lt; omega
              rw [if_pos hlt1, if_pos (by simp; omega),
                List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_append_left hlt1]
      · rw [if_neg hkc]
        have hclt : c.val < j := by
          by_contra h
          have hcf : c = cf := Fin.ext (by dsimp only [cf]; omega)
          exact hkc (by simp [kc, kw, hcf])
        have hold := hArcs c hclt
        have hne_prev : cnt ≠ 0 → c.val ≠ prev := fun hc0 h => by
          have hne : prefUses kw j ≠ [] := fun he => hc0 (by simp [cnt, he])
          dsimp only [prev] at h; rw [dif_pos hne] at h
          have hkw := ((hpu_mem kw j _).mp (List.getLast_mem hne)).2
          rw [show (prefUses kw j).getLast hne = c from Fin.ext h.symm] at hkw
          exact hkc hkw
        exact ⟨(hhp _ (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (fun _ => by omega) (fun _ => by omega)).trans hold.1,
          (hhp _ (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (fun _ => by omega) (fun _ => by omega)).trans hold.2.1,
          (hhp _ (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (fun _ => by omega) (fun _ => by omega)).trans hold.2.2.1,
          (hhp _ (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (fun _ => by omega)
            (fun hc0 => by have := hne_prev hc0; omega)).trans hold.2.2.2⟩
    · rw [Function.update_of_ne (fun h => hnot (by simp [h]))]
      exact (hpres x hx (init_not_mem_sub hnot) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (fun _ => by omega)
        (fun hc0 => by have := hprev_lt hc0; omega)).trans (hOth x hx hnot hrng)
  have hmul_c : numCons * (stepC + 174) ≤ numCons * (630 * w + 3000) :=
    Nat.mul_le_mul_left _ (by dsimp only [stepC]; omega)
  obtain ⟨wm', om', rem', hev, hrem', hIF⟩ :=
    evalMemStmt_hForRange_run (by omega) dvI dvIBnd (init_dv h2_12) (init_dv h2_12)
      (by decide) (eC 0) (eV dvTmpB) body stepC (by decide) (by decide) trivial
      (init_dv h2_12) wm om rem 0 numCons hwm trivial (init_eC (by omega))
      (fun w1 h1 => ⟨trivial, init_eV ((h1 dvTmpB (by decide) (by decide)).trans hTB)⟩)
      (Nat.zero_le _) (by omega) Inv
      (fun m w1 w2 heq ⟨hm, a, b, d, e, f, g, h, i, j, k, l, o⟩ =>
        ⟨hm, (heq _ (by decide)).symm.trans a, (heq _ (by decide)).symm.trans b,
         (heq _ (by decide)).symm.trans d, (heq _ (by decide)).symm.trans e,
         (heq _ (by decide)).symm.trans f, (heq _ (by decide)).symm.trans g,
         (heq _ (by decide)).symm.trans h, (heq _ (by decide)).symm.trans i,
         (heq _ (by decide)).symm.trans j,
         fun x => ⟨(heq _ (by omega)).symm.trans (k x).1,
           (heq _ (by omega)).symm.trans (k x).2.1, (heq _ (by omega)).symm.trans (k x).2.2⟩,
         fun c1 hc1 => ⟨(heq _ (by omega)).symm.trans (l c1 hc1).1,
           (heq _ (by omega)).symm.trans (l c1 hc1).2.1,
           (heq _ (by omega)).symm.trans (l c1 hc1).2.2.1,
           (heq _ (by omega)).symm.trans (l c1 hc1).2.2.2⟩,
         fun x hx hn hr => (heq x hx).symm.trans (o x hx hn hr)⟩)
      (fun w2 heq => ⟨by omega,
        by rw [heq _ (by decide), Function.update_self],
        by rw [heq _ (by decide), Function.update_of_ne (by decide), Function.update_self]; omega,
        by rw [heq _ (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), hNG],
        by rw [heq _ (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), hOW],
        by rw [heq _ (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), hDc0],
        by rw [heq _ (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), hWU],
        by rw [heq _ (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), hAP],
        by rw [heq _ (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), hTA],
        by rw [heq _ (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), hTB],
        fun k => by
          have h0 := hInit k.val k.isLt
          have hpe : prefUses k 0 = [] := by simp [prefUses]
          simp only [Nat.sub_zero, Nat.sub_self, hpe, List.length_nil, ne_eq,
            not_true_eq_false, ↓reduceDIte]
          rw [heq _ (by omega), Function.update_of_ne (by dsimp [dvIBnd]; omega),
            Function.update_of_ne (by dsimp [dvI]; omega),
            heq _ (by omega), Function.update_of_ne (by dsimp [dvIBnd]; omega),
            Function.update_of_ne (by dsimp [dvI]; omega),
            heq _ (by omega), Function.update_of_ne (by dsimp [dvIBnd]; omega),
            Function.update_of_ne (by dsimp [dvI]; omega)]
          exact h0,
        fun c hc => by omega,
        fun x hx hn _ => by
          rw [heq x hx, Function.update_of_ne (fun h => hn (by simp [h])),
            Function.update_of_ne (fun h => hn (by simp [h]))]⟩)
      (fun m w' ⟨hm, hb, hi, _⟩ => ⟨hb, hi, fun h0 => by omega⟩)
      hStep (by rw [Nat.sub_zero]; dsimp only [hExprCost]; omega)
  have hom' : om' = om := evalMemStmt_hForRange_om_eq (by omega)
    (MemStmt.noStoreOut_mSeqList _ fun s hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hIfZero_noStoreOut _ (hIfZero_noStoreOut _ (hAssign_noStoreOut _ _)
          (hAssign_noStoreOut _ _)) (hAssign_noStoreOut _ _)
      · exact hStore_noStoreOut _ _
      · exact hAssign_noStoreOut _ _
      · exact hAssign_noStoreOut _ _
      · exact hStore_noStoreOut _ _
      · exact hStore_noStoreOut _ _
      · exact hStore_noStoreOut _ _
      · exact hIfZero_noStoreOut _ (hStore_noStoreOut _ _) (hStore_noStoreOut _ _)
      · exact hStore_noStoreOut _ _
      · exact hStore_noStoreOut _ _) hev
  subst hom'
  rcases hIF with ⟨_, _, _, _, _, _, _, _, _, _, hWires, hArcs, hOth⟩
  rw [Nat.sub_zero] at hWires hArcs hrem'
  dsimp only [hExprCost] at hrem'
  have hpu_full : ∀ k : Fin numWires,
      (prefUses k numCons).map (consFinEquiv n C.numGates) = wireUses C k := fun k => by
    dsimp only [prefUses]
    rw [List.take_of_length_le (by simp)]
    exact finRange_filter_map_wireUses C k
  refine ⟨wm', rem', hev,
    Nat.sub_le_iff_le_add.mpr (by
      have h' := Nat.sub_le_iff_le_add.mp hrem'
      dsimp only [numCons] at hmul_c h'
      linarith only [h', hmul_c]),
    fun k => ?_, fun c => ?_, hOth⟩
  · have hk := hWires k
    have hmap := hpu_full k
    have hlen : (prefUses k numCons).length = (wireUses C k).length := by
      rw [← hmap, List.length_map]
    refine ⟨hk.1.trans hlen, ?_⟩
    rw [hk.2.1]
    by_cases hne : prefUses k numCons = []
    · have hne' : wireUses C k = [] := by rw [← hmap, hne]; rfl
      simp [hne, hne', numCons]
    · have hne' : wireUses C k ≠ [] := fun h => hne (List.map_eq_nil_iff.mp (hmap.trans h))
      rw [dif_pos hne, dif_pos hne']
      have hh : (wireUses C k).head hne' =
          consFinEquiv n C.numGates ((prefUses k numCons).head hne) := by
        simp_rw [← hmap]; exact List.head_map _
      rw [hh, Equiv.symm_apply_apply]
  · have hc := hArcs c c.isLt
    dsimp only at hc ⊢
    set kw := consumerWire C (consFinEquiv n C.numGates c)
    have hmap := hpu_full kw
    have hcmem : c ∈ prefUses kw numCons := (hpu_mem kw numCons c).mpr ⟨c.isLt, rfl⟩
    have hidx_lt : (prefUses kw numCons).idxOf c < (prefUses kw numCons).length :=
      List.idxOf_lt_length_iff.mpr hcmem
    have hidx : (prefUses kw numCons).idxOf c =
        consumerChainIdx C (consFinEquiv n C.numGates c) := by
      dsimp only [consumerChainIdx]
      rw [← hmap, init_idxOf_map (consFinEquiv n C.numGates).injective]
    have hlen : (prefUses kw numCons).length = (wireUses C kw).length := by
      rw [← hmap, List.length_map]
    refine ⟨hc.1, hc.2.1.trans hidx, ?_, ?_⟩
    · rw [hc.2.2.1]
      by_cases h0 : (prefUses kw numCons).idxOf c = 0
      · rw [if_pos h0, dif_pos (hidx.symm.trans h0)]
      · rw [if_neg h0, dif_neg (fun h => h0 (hidx.trans h)),
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        have hg : (wireUses C kw)[consumerChainIdx C (consFinEquiv n C.numGates c) - 1]'
            (by omega) =
            consFinEquiv n C.numGates ((prefUses kw numCons)[(prefUses kw numCons).idxOf c - 1]'
              (by omega)) := by
          simp_rw [← hmap, ← hidx]; exact List.getElem_map _
        rw [hg, Equiv.symm_apply_apply]
    · rw [hc.2.2.2]
      by_cases hlt : (prefUses kw numCons).idxOf c + 1 < (prefUses kw numCons).length
      · have hlt' : consumerChainIdx C (consFinEquiv n C.numGates c) + 1 <
            (wireUses C kw).length := by omega
        rw [if_pos hlt, dif_pos hlt', List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some]
        have hg : (wireUses C kw)[consumerChainIdx C (consFinEquiv n C.numGates c) + 1]'hlt' =
            consFinEquiv n C.numGates ((prefUses kw numCons)[(prefUses kw numCons).idxOf c + 1]'
              hlt) := by
          simp_rw [← hmap, ← hidx]; exact List.getElem_map _
        rw [hg, Equiv.symm_apply_apply]
      · rw [if_neg hlt, dif_neg (fun h => hlt (by rw [hidx, hlen]; exact h))]

lemma trace_inPin_dirs {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) (k : Fin n) :
    let cov1 := baseArcIncidentCover (eBeta := eBeta) (eHigh := eHigh) (eu := eu) (w := w)
      (A := A) (L := L) C (.inPin k) 1
    let srcHit := match cov1 with
      | some e => if baseArcSrc hL hfit C e = .inPin k then 1 else 0
      | none => 0
    let dstHit := match cov1 with
      | some e => if baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C e = .inPin k
          then 1 else 0
      | none => 0
    srcHit = (match traceBitSlotInfo w A (2 ^ eu) L k.val with
      | some (.local0 _ _ _) => 1
      | some (.commSend _ _ _ _) => 1
      | _ => 0) ∧
    dstHit = (match traceBitSlotInfo w A (2 ^ eu) L k.val with
      | some (.local1 _ _ _) => 1
      | some (.commRecv _ _ _ _) => 1
      | _ => 0) := by
  dsimp only [baseArcIncidentCover]
  set rowW := 31 + 5 * Compression.bitonicLayerCount L
  set hdrBits := (4 + A) * w
  set traceBits := 4 * L * 2 ^ eu * rowW * w
  by_cases hcond : 0 < w ∧ 0 < L ∧ hdrBits ≤ k.val ∧ k.val < hdrBits + traceBits
  · have hw0 : 0 < w := hcond.1
    set pos := k.val - hdrBits
    set wp := pos / w
    set b := pos % w
    set d := wp % rowW
    set slot := (wp / rowW) % (4 * L)
    set j := (wp / rowW) / (4 * L)
    have hk_eq : k.val = traceInputBitIdx w A (2 ^ eu) L j slot d b :=
      trace_k_decomp (u := 2 ^ eu) (L := L) hw0 hcond.2.2.1
    have hwp_lt : wp < 4 * L * 2 ^ eu * rowW :=
      (Nat.div_lt_iff_lt_mul hw0).mpr (by dsimp only [pos, traceBits] at *; omega)
    have hj_lt : j < 2 ^ eu := (Nat.div_lt_iff_lt_mul (by omega : 0 < 4 * L)).mpr
      ((Nat.div_lt_iff_lt_mul (by omega : 0 < rowW)).mpr
        (by rw [show 2 ^ eu * (4 * L) * rowW = 4 * L * 2 ^ eu * rowW by ring]; exact hwp_lt))
    have hd_lt : d < rowW := Nat.mod_lt _ (by omega)
    have hb_lt : b < w := Nat.mod_lt _ hw0
    have htb : traceBitSlotInfo w A (2 ^ eu) L k.val =
        if slot = 0 then some (.local0 ⟨j, hj_lt⟩ ⟨d, hd_lt⟩ ⟨b, hb_lt⟩)
        else if slot = 1 then some (.local1 ⟨j, hj_lt⟩ ⟨d, hd_lt⟩ ⟨b, hb_lt⟩)
        else
          if hm : (slot - 2) / 2 < 2 * L - 1 then
            if slot % 2 = 0 then
              some (.commSend ⟨j, hj_lt⟩ ⟨(slot - 2) / 2, hm⟩ ⟨d, hd_lt⟩ ⟨b, hb_lt⟩)
            else
              some (.commRecv ⟨j, hj_lt⟩ ⟨(slot - 2) / 2, hm⟩ ⟨d, hd_lt⟩ ⟨b, hb_lt⟩)
          else none := traceBitSlotInfo_eq_body hcond
    rw [htb]
    by_cases hs0 : slot = 0
    · rw [if_pos hs0]
      let e : BaseCircuitArc n C.numGates eu w L C :=
        .localTrace ⟨j, hj_lt⟩ ⟨d, hd_lt⟩ ⟨b, hb_lt⟩
      have hsrc : baseArcSrc hL hfit C e = .inPin k := by
        dsimp only [e, baseArcSrc]
        exact congrArg CircuitSite.inPin (Fin.ext (by dsimp only; rw [← hs0]; exact hk_eq.symm))
      have hdst : baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C e ≠ .inPin k :=
        fun h => baseArc_loopless (eBeta := eBeta) (eHigh := eHigh) hL hfit C e
          (h.trans hsrc.symm)
      exact ⟨if_pos hsrc, if_neg hdst⟩
    · rw [if_neg hs0]
      by_cases hs1 : slot = 1
      · rw [if_pos hs1]
        let e : BaseCircuitArc n C.numGates eu w L C :=
          .localTrace ⟨j, hj_lt⟩ ⟨d, hd_lt⟩ ⟨b, hb_lt⟩
        have hdst : baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C e = .inPin k := by
          dsimp only [e, baseArcDst]
          exact congrArg CircuitSite.inPin (Fin.ext (by dsimp only; rw [← hs1]; exact hk_eq.symm))
        have hsrc : baseArcSrc hL hfit C e ≠ .inPin k :=
          fun h => baseArc_loopless (eBeta := eBeta) (eHigh := eHigh) hL hfit C e
            (hdst.trans h.symm)
        exact ⟨if_neg hsrc, if_pos hdst⟩
      · rw [if_neg hs1]
        by_cases hm : (slot - 2) / 2 < 2 * L - 1
        · rw [dif_pos hm]
          by_cases hpar : slot % 2 = 0
          · rw [if_pos hpar]
            let e : BaseCircuitArc n C.numGates eu w L C :=
              .commTrace ⟨j, hj_lt⟩ ⟨(slot - 2) / 2, hm⟩ ⟨d, hd_lt⟩ ⟨b, hb_lt⟩
            have hsrc : baseArcSrc hL hfit C e = .inPin k := by
              dsimp only [e, baseArcSrc]
              exact congrArg CircuitSite.inPin (Fin.ext (by
                dsimp only; rw [show 2 + 2 * ((slot - 2) / 2) = slot by omega]
                exact hk_eq.symm))
            have hdst : baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C e ≠ .inPin k :=
              fun h => baseArc_loopless (eBeta := eBeta) (eHigh := eHigh) hL hfit C e
                (h.trans hsrc.symm)
            exact ⟨if_pos hsrc, if_neg hdst⟩
          · rw [if_neg hpar]
            set mJ := ((diagMaskList L).getD ((slot - 2) / 2) 0 / 2 ^ (eBeta + eHigh)) % 2 ^ eu
            have hjx : j ^^^ mJ < 2 ^ eu :=
              Nat.xor_lt_two_pow hj_lt (Nat.mod_lt _ (Nat.two_pow_pos _))
            let e : BaseCircuitArc n C.numGates eu w L C :=
              .commTrace ⟨j ^^^ mJ, hjx⟩ ⟨(slot - 2) / 2, hm⟩ ⟨d, hd_lt⟩ ⟨b, hb_lt⟩
            have hdst : baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C e = .inPin k := by
              dsimp only [e, baseArcDst]
              refine congrArg CircuitSite.inPin (Fin.ext ?_)
              dsimp only
              change traceInputBitIdx w A (2 ^ eu) L ((j ^^^ mJ) ^^^ mJ)
                (3 + 2 * ((slot - 2) / 2)) d b = k.val
              rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero,
                show 3 + 2 * ((slot - 2) / 2) = slot by omega]
              exact hk_eq.symm
            have hsrc : baseArcSrc hL hfit C e ≠ .inPin k :=
              fun h => baseArc_loopless (eBeta := eBeta) (eHigh := eHigh) hL hfit C e
                (hdst.trans h.symm)
            exact ⟨if_neg hsrc, if_pos hdst⟩
        · rw [dif_neg hm]; exact ⟨rfl, rfl⟩
  · rw [traceBitSlotInfo_eq_none hcond]; exact ⟨rfl, rfl⟩

private lemma init_filterMap_cons_len {α β : Type*} (f : α → Option β) (x : α) (xs : List α) :
    ((x :: xs).filterMap f).length =
      (match f x with | some _ => 1 | none => 0) + (xs.filterMap f).length := by
  rw [List.filterMap_cons]
  cases f x with
  | none => simp
  | some b => simp [Nat.add_comm]

lemma baseArcOutIn_inPin_len {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) (k : Fin n) :
    (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.inPin k)).length =
      (if (wireUses C ⟨k.val, by omega⟩).length = 0 then 0 else 1) +
        (match traceBitSlotInfo w A (2 ^ eu) L k.val with
         | some (.local0 _ _ _) => 1
         | some (.commSend _ _ _ _) => 1
         | _ => 0) ∧
    (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.inPin k)).length =
      match traceBitSlotInfo w A (2 ^ eu) L k.val with
      | some (.local1 _ _ _) => 1
      | some (.commRecv _ _ _ _) => 1
      | _ => 0 := by
  have htr := trace_inPin_dirs (eBeta := eBeta) (eHigh := eHigh) hL hfit C k
  dsimp only at htr
  dsimp only [baseArcOutList, baseArcInList]
  have hfin3 : List.finRange 3 = [0, 1, 2] := by decide
  rw [hfin3]
  simp only [init_filterMap_cons_len, List.filterMap_nil, List.length_nil, Nat.add_zero]
  have h0o : (match baseArcIncidentCover (eBeta := eBeta) (eHigh := eHigh) (eu := eu) (w := w)
        (A := A) (L := L) C (.inPin k) 0 with
      | some e => if baseArcSrc hL hfit C e = .inPin k then 1 else 0
      | none => 0) = if (wireUses C ⟨k.val, by omega⟩).length = 0 then 0 else 1 := by
    dsimp only [baseArcIncidentCover]
    by_cases h : wireUses C ⟨k.val, by omega⟩ = []
    · simp [h]
    · have hl : (wireUses C ⟨k.val, by omega⟩).length ≠ 0 :=
        Nat.ne_of_gt (List.length_pos_of_ne_nil h)
      simp [h, hl, baseArcSrc, wireSourceSite]
  have h0i : (match baseArcIncidentCover (eBeta := eBeta) (eHigh := eHigh) (eu := eu) (w := w)
        (A := A) (L := L) C (.inPin k) 0 with
      | some e => if baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C e = .inPin k
          then 1 else 0
      | none => 0) = 0 := by
    dsimp only [baseArcIncidentCover]
    by_cases h : wireUses C ⟨k.val, by omega⟩ = [] <;> simp [h, baseArcDst]
  have h2 : baseArcIncidentCover (eBeta := eBeta) (eHigh := eHigh) (eu := eu) (w := w)
      (A := A) (L := L) C (.inPin k) 2 = none := rfl
  rw [h2]; dsimp only; rw [Nat.add_zero, Nat.add_zero]
  refine ⟨congrArg₂ (· + ·) ?_ ?_, (congrArg₂ (· + ·) ?_ ?_).trans (Nat.zero_add _)⟩
  · refine Eq.trans ?_ h0o
    cases baseArcIncidentCover (eBeta := eBeta) (eHigh := eHigh) (eu := eu) (w := w)
        (A := A) (L := L) C (.inPin k) 0 with
    | none => rfl
    | some e => by_cases h : baseArcSrc hL hfit C e = .inPin k <;> simp [h]
  · refine Eq.trans ?_ htr.1
    cases baseArcIncidentCover (eBeta := eBeta) (eHigh := eHigh) (eu := eu) (w := w)
        (A := A) (L := L) C (.inPin k) 1 with
    | none => rfl
    | some e => by_cases h : baseArcSrc hL hfit C e = .inPin k <;> simp [h]
  · refine Eq.trans ?_ h0i
    cases baseArcIncidentCover (eBeta := eBeta) (eHigh := eHigh) (eu := eu) (w := w)
        (A := A) (L := L) C (.inPin k) 0 with
    | none => rfl
    | some e =>
      by_cases h : baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C e = .inPin k <;> simp [h]
  · refine Eq.trans ?_ htr.2
    cases baseArcIncidentCover (eBeta := eBeta) (eHigh := eHigh) (eu := eu) (w := w)
        (A := A) (L := L) C (.inPin k) 1 with
    | none => rfl
    | some e =>
      by_cases h : baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C e = .inPin k <;> simp [h]

lemma baseArcOutIn_gateSite_len {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) (g : Fin C.numGates) :
    (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.gateSite g)).length =
      (if (wireUses C ⟨n + g.val, by omega⟩).length = 0 then 0 else 1) ∧
    (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.gateSite g)).length = 2 := by
  dsimp only [baseArcOutList, baseArcInList]
  have hfin3 : List.finRange 3 = [0, 1, 2] := by decide
  rw [hfin3]
  simp only [init_filterMap_cons_len, List.filterMap_nil, List.length_nil, Nat.add_zero,
    baseArcIncidentCover]
  by_cases h : wireUses C ⟨n + g.val, by omega⟩ = []
  · simp [h, baseArcSrc, baseArcDst, consumerTargetSite]
  · have hl : (wireUses C ⟨n + g.val, by omega⟩).length ≠ 0 :=
      Nat.ne_of_gt (List.length_pos_of_ne_nil h)
    simp [h, hl, baseArcSrc, baseArcDst, wireSourceSite, consumerTargetSite]

lemma baseArcOutIn_chainSite_len {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) (c : WireConsumer n C.numGates) :
    (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.chainSite c)).length =
      (if consumerChainIdx C c + 1 < (wireUses C (consumerWire C c)).length then 2 else 1) ∧
    (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.chainSite c)).length = 1 := by
  set kw := consumerWire C c
  set idx := consumerChainIdx C c
  have hmem : c ∈ wireUses C kw := (mem_wireUses_iff C kw c).mpr rfl
  have hne : wireUses C kw ≠ [] := List.ne_nil_of_mem hmem
  have hidx_lt : idx < (wireUses C kw).length := consumerChainIdx_lt C c
  have h0_split : ∃ e0 : BaseCircuitArc n C.numGates eu w L C,
      baseArcIncidentCover (eBeta := eBeta) (eHigh := eHigh) (eu := eu) (w := w)
        (A := A) (L := L) C (.chainSite c) 0 = some e0 ∧
      baseArcSrc hL hfit C e0 ≠ .chainSite c ∧
      baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C e0 = .chainSite c := by
    dsimp only [baseArcIncidentCover]
    by_cases h0 : idx = 0
    · rw [dif_pos h0, dif_pos hne]
      refine ⟨.src ⟨kw, hne⟩, rfl, ?_, ?_⟩
      · dsimp only [baseArcSrc, wireSourceSite]; split_ifs <;> intro h <;> cases h
      · have hhd : (wireUses C kw).head hne = c := by
          rw [List.head_eq_getElem]
          have hget : (wireUses C kw)[idx]'hidx_lt = c :=
            List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmem)
          simp only [h0] at hget; exact hget
        dsimp only [baseArcDst]; rw [hhd]
    · rw [dif_neg h0]
      set cPrev := (wireUses C kw)[idx - 1]'(by omega)
      have hpmem : cPrev ∈ wireUses C kw := List.getElem_mem _
      have hpwire : consumerWire C cPrev = kw := (mem_wireUses_iff C kw cPrev).mp hpmem
      have hpidx : consumerChainIdx C cPrev = idx - 1 := by
        dsimp only [consumerChainIdx]; rw [hpwire]
        exact (wireUses_nodup C kw).idxOf_getElem (idx - 1) (by omega)
      have hplt : consumerChainIdx C cPrev + 1 < (wireUses C (consumerWire C cPrev)).length := by
        rw [hpwire, hpidx]; omega
      rw [dif_pos hplt]
      refine ⟨.chain ⟨cPrev, hplt⟩, rfl, ?_, ?_⟩
      · intro h
        have hce : cPrev = c := by injection h
        have : consumerChainIdx C cPrev = idx := congrArg (consumerChainIdx C) hce
        rw [hpidx] at this; omega
      · dsimp only [baseArcDst]
        have heq : (wireUses C (consumerWire C cPrev))[consumerChainIdx C cPrev + 1]'hplt = c := by
          simp_rw [hpwire, hpidx, show idx - 1 + 1 = idx by omega]
          exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmem)
        rw [heq]
  rcases h0_split with ⟨e0, he0, hs0, hd0⟩
  dsimp only [baseArcOutList, baseArcInList]
  have hfin3 : List.finRange 3 = [0, 1, 2] := by decide
  rw [hfin3]
  simp only [init_filterMap_cons_len, List.filterMap_nil, List.length_nil, Nat.add_zero,
    he0, hs0, hd0]
  dsimp only [baseArcIncidentCover]
  have h2d : baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.tap c) ≠ .chainSite c := by
    cases c <;> simp [baseArcDst, consumerTargetSite]
  have h2s : baseArcSrc hL hfit C (.tap c) = .chainSite c := rfl
  by_cases hc : idx + 1 < (wireUses C kw).length
  · rw [dif_pos hc, if_pos hc]
    have h1s : baseArcSrc hL hfit C (.chain ⟨c, hc⟩) = .chainSite c := rfl
    have h1d : baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.chain ⟨c, hc⟩) ≠
        .chainSite c := fun h =>
      baseArc_loopless (eBeta := eBeta) (eHigh := eHigh) hL hfit C _ (h.trans h1s.symm)
    simp [h1s, h1d, h2s, h2d]
  · rw [dif_neg hc, if_neg hc]
    simp [h2s, h2d]

lemma baseArcOutIn_outSite_len {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) :
    (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C .outSite).length = 0 ∧
    (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C .outSite).length = 1 := by
  dsimp only [baseArcOutList, baseArcInList]
  have hfin3 : List.finRange 3 = [0, 1, 2] := by decide
  rw [hfin3]
  simp [baseArcIncidentCover, baseArcSrc, baseArcDst, consumerTargetSite]

private lemma init_ifZero_cnt {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 12 ≤ w)
    {wm om : ℕ → ℕ} {rem v : ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (hv : wm dvTmpE = v) (hrem : 100 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (hIfZero (eV dvTmpE) (hAssign dvTmpC (eC 0)) (hAssign dvTmpC (eC 1)))
        wm om rem = some (wm', om, rem') ∧
      rem - 100 ≤ rem' ∧
      wm' dvTmpC = (if v = 0 then 0 else 1) ∧
      (∀ x, 32 ≤ x → x ≠ dvTmpC → wm' x = wm x) := by
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  obtain ⟨wt, rt, et, hrt, hwt_lt, frt⟩ :=
    init_ifZero (by omega) h2_12 (hAssign dvTmpC (eC 0)) (hAssign dvTmpC (eC 1))
      om rem hwm (init_eV hv) (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrt
  by_cases hz : v = 0
  · rw [if_pos hz] at et ⊢
    obtain ⟨wb, rb, eb, hrb, hvb, frb⟩ :=
      init_assign (by omega) h2_12 dvTmpC om rt hwt_lt (init_eC (c := 0) (by omega))
        (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hrb
    exact ⟨wb, rb, et.trans eb, by omega, hvb, fun x hx hne => (frb x hx hne).trans (frt x hx)⟩
  · rw [if_neg hz] at et ⊢
    obtain ⟨wb, rb, eb, hrb, hvb, frb⟩ :=
      init_assign (by omega) h2_12 dvTmpC om rt hwt_lt (init_eC (c := 1) (by omega))
        (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hrb
    exact ⟨wb, rb, et.trans eb, by omega, hvb, fun x hx hne => (frb x hx hne).trans (frt x hx)⟩

private lemma evalMemStmt_hCIFillSiteDeg_inPin {w R A u n eBeta eHigh eu L : ℕ}
    {Dc : ℕ → ℕ} (hw : 12 ≤ w) (hL : 1 ≤ L) (hLw : L < w - 1)
    (h2Lw : 2 ^ L < 2 ^ (w - 1))
    (hE : eBeta + eHigh + eu = L) (hR : R = 2 ^ (eBeta + eHigh)) (hu : u = 2 ^ eu)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) {wuCntP s : ℕ}
    (h300 : 300 ≤ wuCntP) (hWUB : wuCntP + n < 2 ^ (w - 1))
    (hTrW : (4 + A) * w + 4 * L * u * (31 + 5 * Compression.bitonicLayerCount L) * w <
      2 ^ (w - 1))
    (hs_n : s < n)
    {wm om : ℕ → ℕ} {rem : ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (hA : wm dvA = A) (hL_m : wm dvL = L) (hW : wm dvW = w)
    (hB0_m : wm dvB0 = 2 ^ eBeta) (hR_m : wm dvR = R) (hU_m : wm dvU = u)
    (hJob_m : wm dvJobOutPtr = 2 ^ eHigh)
    (hRW : wm dvWUMaskPtr = 31 + 5 * Compression.bitonicLayerCount L)
    (hWU : wm dvWUCnt = wuCntP) (hI : wm dvI = s)
    (hCnt : wm (wuCntP + s) = (wireUses C ⟨s, by omega⟩).length)
    (hrem : decodeTraceCost w + 200 * w + 900 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mSeqList [
        hAssign dvTmp1 (eV dvI),
        hDecodeTracePin,
        hAssign dvTmpE (eLoad (eAdd (eV dvWUCnt) (eV dvI))),
        hIfZero (eV dvTmpE) (hAssign dvTmpC (eC 0)) (hAssign dvTmpC (eC 1)),
        hAssign dvTmpC (eAdd (eV dvTmpC) (eMod (eV dvP3) (eC 2))),
        hIfZero (eV dvP3) (hAssign dvTmpD (eC 0))
          (hAssign dvTmpD (eSub (eC 1) (eMod (eV dvP3) (eC 2))))
      ]) wm om rem = some (wm', om, rem') ∧
      rem - (decodeTraceCost w + 200 * w + 900) ≤ rem' ∧
      wm' dvTmpC = (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
        (.inPin ⟨s, hs_n⟩)).length ∧
      wm' dvTmpD = (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
        (.inPin ⟨s, hs_n⟩)).length ∧
      (∀ x, 32 ≤ x →
        x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8, dvAcc1, dvAcc2,
          dvP0, dvP1, dvP2, dvP3, dvTmpC, dvTmpD, dvTmpE] → wm' x = wm x) := by
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ (w - 1) * 2 = 2 ^ w := by rw [← Nat.pow_succ]; congr 1; omega
  have hlen := baseArcOutIn_inPin_len (eBeta := eBeta) (eHigh := eHigh) hL hfit C ⟨s, hs_n⟩
  obtain ⟨wa, ra, ea, hra, hva, fra⟩ :=
    init_assign (by omega) h2_12 dvTmp1 om rem hwm (init_eV hI)
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hra
  have hwa_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wa om ra ea hwm).2
  obtain ⟨wb, rb, eb, hrb, frb, hspb⟩ :=
    evalMemStmt_hDecodeTracePin (om := om) (rem := ra) (k := s) hw hL hLw h2Lw hE hR hu
      (by omega) hTrW hwa_lt hva
      ((fra dvW (by decide) (by decide)).trans hW)
      ((fra dvA (by decide) (by decide)).trans hA)
      ((fra dvL (by decide) (by decide)).trans hL_m)
      ((fra dvB0 (by decide) (by decide)).trans hB0_m)
      ((fra dvR (by decide) (by decide)).trans hR_m)
      ((fra dvU (by decide) (by decide)).trans hU_m)
      ((fra dvJobOutPtr (by decide) (by decide)).trans hJob_m)
      ((fra dvWUMaskPtr (by decide) (by decide)).trans hRW) (by omega)
  have hwb_lt := (evalMemStmt_props w R A u Dc (by omega) ra _ wa om wb om rb eb hwa_lt).2
  have hkb : ∀ x, 32 ≤ x →
      x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8, dvAcc1, dvAcc2,
        dvP0, dvP1, dvP2, dvP3] → wb x = wm x := fun x hx hn =>
    (frb x hx (init_not_mem_sub hn)).trans (fra x hx (fun h => hn (by simp [h])))
  have hcnt_s : wb (wuCntP + s) = (wireUses C ⟨s, by omega⟩).length :=
    (hkb _ (by omega) (init_not_mem (B := 300) (by decide) (by omega))).trans hCnt
  obtain ⟨wc, rc, ec, hrc, hvc, frc⟩ :=
    init_assign_load (by omega) h2_12 dvTmpE om rb hwb_lt
      (evalHExpr_add (init_eV ((hkb dvWUCnt (by decide) (by decide)).trans hWU))
        (init_eV ((hkb dvI (by decide) (by decide)).trans hI)) (by omega))
      (by omega) hcnt_s (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrc
  have hwc_lt := (evalMemStmt_props w R A u Dc (by omega) rb _ wb om wc om rc ec hwb_lt).2
  obtain ⟨wd, rd, ed, hrd, hvd, frd⟩ :=
    init_ifZero_cnt (om := om) (rem := rc) hw hwc_lt hvc (by omega)
  have hwd_lt := (evalMemStmt_props w R A u Dc (by omega) rc _ wc om wd om rd ed hwc_lt).2
  have hd_p3 : wd dvP3 = wb dvP3 :=
    (frd dvP3 (by decide) (by decide)).trans (frc dvP3 (by decide) (by decide))
  rw [hu] at hspb
  have hp3_le4 : wb dvP3 ≤ 4 := by
    cases htb : traceBitSlotInfo w A (2 ^ eu) L s with
    | none => rw [htb] at hspb; omega
    | some kind => cases kind <;> rw [htb] at hspb <;> dsimp only at hspb <;> omega
  obtain ⟨we, re, ee, hre, hve, fre⟩ :=
    init_assign (by omega) h2_12 dvTmpC om rd hwd_lt
      (evalHExpr_add (init_eV hvd)
        (evalHExpr_mod (init_eV hd_p3) (init_eC (c := 2) (by omega))
          (by omega) (by decide) (by omega))
        (by split_ifs <;> omega))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hre
  have hwe_lt := (evalMemStmt_props w R A u Dc (by omega) rd _ wd om we om re ee hwd_lt).2
  have he_p3 : we dvP3 = wb dvP3 := (fre dvP3 (by decide) (by decide)).trans hd_p3
  obtain ⟨wt, rt, et, hrt, hwt_lt, frt⟩ :=
    init_ifZero (by omega) h2_12 (hAssign dvTmpD (eC 0))
      (hAssign dvTmpD (eSub (eC 1) (eMod (eV dvP3) (eC 2))))
      om re hwe_lt (init_eV he_p3) (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrt
  obtain ⟨wf, rf, ef, hrf, hvf, frf⟩ : ∃ wf rf,
      evalMemStmt w R A u Dc
        (hIfZero (eV dvP3) (hAssign dvTmpD (eC 0))
          (hAssign dvTmpD (eSub (eC 1) (eMod (eV dvP3) (eC 2)))))
        we om re = some (wf, om, rf) ∧ re - (96 * w + 260) ≤ rf ∧
      wf dvTmpD = (if wb dvP3 = 0 then 0 else 1 - wb dvP3 % 2) ∧
      (∀ x, 32 ≤ x → x ≠ dvTmpD → wf x = we x) := by
    by_cases hpz : wb dvP3 = 0
    · rw [if_pos hpz] at et ⊢
      obtain ⟨wx, rx, ex, hrx, hvx, frx⟩ :=
        init_assign (by omega) h2_12 dvTmpD om rt hwt_lt (init_eC (c := 0) (by omega))
          (by dsimp only [hExprCost]; omega)
      dsimp only [hExprCost] at hrx
      exact ⟨wx, rx, et.trans ex, by omega, hvx, fun x hx hn => (frx x hx hn).trans (frt x hx)⟩
    · rw [if_neg hpz] at et ⊢
      obtain ⟨wx, rx, ex, hrx, hvx, frx⟩ :=
        init_assign (by omega) h2_12 dvTmpD om rt hwt_lt
          (evalHExpr_sub (init_eC (c := 1) (by omega))
            (evalHExpr_mod (init_eV ((frt dvP3 (by decide)).trans he_p3))
              (init_eC (c := 2) (by omega)) (by omega) (by decide) (by omega))
            (by omega) (by omega) (by omega))
          (by dsimp only [hExprCost]; omega)
      dsimp only [hExprCost] at hrx
      exact ⟨wx, rx, et.trans ex, by omega, hvx, fun x hx hn => (frx x hx hn).trans (frt x hx)⟩
  have hmods : wb dvP3 % 2 = (match traceBitSlotInfo w A (2 ^ eu) L s with
        | some (.local0 _ _ _) => 1
        | some (.commSend _ _ _ _) => 1
        | _ => 0) ∧
      (if wb dvP3 = 0 then 0 else 1 - wb dvP3 % 2) =
        (match traceBitSlotInfo w A (2 ^ eu) L s with
         | some (.local1 _ _ _) => 1
         | some (.commRecv _ _ _ _) => 1
         | _ => 0) := by
    cases htb : traceBitSlotInfo w A (2 ^ eu) L s with
    | none => rw [htb] at hspb; simp [hspb]
    | some kind => cases kind <;> rw [htb] at hspb <;> dsimp only at hspb <;> simp [hspb.1]
  have hev := hMemStmt_seq_eq (by omega) hwm ea
    (hMemStmt_seq_eq (by omega) hwa_lt eb
      (hMemStmt_seq_eq (by omega) hwb_lt ec
        (hMemStmt_seq_eq (by omega) hwc_lt ed
          (hMemStmt_seq_eq (by omega) hwd_lt ee ef))))
  exact ⟨wf, rf, hev,
    Nat.sub_le_iff_le_add.mpr (by
      have hrb' := Nat.sub_le_iff_le_add.mp hrb
      have hrd' := Nat.sub_le_iff_le_add.mp hrd
      have hrf' := Nat.sub_le_iff_le_add.mp hrf
      linarith only [hra, hrb', hrc, hrd', hre, hrf']),
    by rw [frf dvTmpC (by decide) (by decide), hve, hmods.1, hlen.1]
       dsimp only
       cases traceBitSlotInfo w A (2 ^ eu) L s with
       | none => rfl
       | some kind => cases kind <;> rfl,
    by rw [hvf, hmods.2, hlen.2]
       dsimp only
       cases traceBitSlotInfo w A (2 ^ eu) L s with
       | none => rfl
       | some kind => cases kind <;> rfl,
    fun x hx hn => (frf x hx (fun h => hn (by simp [h]))).trans
      ((fre x hx (fun h => hn (by simp [h]))).trans
        ((frd x hx (fun h => hn (by simp [h]))).trans
          ((frc x hx (fun h => hn (by simp [h]))).trans (hkb x hx (init_not_mem_sub hn)))))⟩

lemma evalMemStmt_hCIFillSiteDeg_step {w R A u n eBeta eHigh eu L : ℕ}
    {Dc : ℕ → ℕ} (hw : 12 ≤ w) (hL : 1 ≤ L) (hLw : L < w - 1)
    (h2Lw : 2 ^ L < 2 ^ (w - 1))
    (hE : eBeta + eHigh + eu = L) (hR : R = 2 ^ (eBeta + eHigh)) (hu : u = 2 ^ eu)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) {wuCntP arcP termSP s : ℕ}
    (h300 : 300 ≤ wuCntP) (hPtr1 : wuCntP + 3 * (n + C.numGates) = arcP)
    (hPtr2 : arcP + 4 * (2 * C.numGates + 1) = termSP)
    (hBound : termSP + 2 * (n + 3 * C.numGates + 2) < 2 ^ (w - 1))
    (hTrW : (4 + A) * w + 4 * L * u * (31 + 5 * Compression.bitonicLayerCount L) * w <
      2 ^ (w - 1))
    (hs : s < n + 3 * C.numGates + 2)
    {wm om : ℕ → ℕ} {rem : ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (hN : wm dvN = n) (hA : wm dvA = A) (hL_m : wm dvL = L) (hW : wm dvW = w)
    (hB0_m : wm dvB0 = 2 ^ eBeta) (hR_m : wm dvR = R) (hU_m : wm dvU = u)
    (hJob_m : wm dvJobOutPtr = 2 ^ eHigh)
    (hRW : wm dvWUMaskPtr = 31 + 5 * Compression.bitonicLayerCount L)
    (hTB : wm dvTermBase = n + 3 * C.numGates + 2) (hTSP : wm dvTermSPtr = termSP)
    (hWU : wm dvWUCnt = wuCntP) (hAP : wm dvArcPtr = arcP)
    (hTA : wm dvTmpA = n + C.numGates) (hTmpB : wm dvTmpB = 2 * C.numGates + 1)
    (hI : wm dvI = s)
    (hWUCnt : ∀ k : Fin (n + C.numGates), wm (wuCntP + k.val) = (wireUses C k).length)
    (hCNext : ∀ c : Fin (2 * C.numGates + 1),
      let kw := consumerWire C (consFinEquiv n C.numGates c)
      let idx := consumerChainIdx C (consFinEquiv n C.numGates c)
      wm (arcP + 3 * (2 * C.numGates + 1) + c.val) =
        if hc : idx + 1 < (wireUses C kw).length then
          ((consFinEquiv n C.numGates).symm ((wireUses C kw)[idx + 1]'hc)).val
        else 2 * C.numGates + 1)
    (hrem : decodeTraceCost w + 200 * w + 1600 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mSeqList [
        hAssign dvTmpC (eC 0),
        hAssign dvTmpD (eC 0),
        hIfZero (eUlt (eV dvI) (eV dvN))
          (hIfZero (eUlt (eV dvI) (eV dvTmpA))
            (hIfZero (eUlt (eV dvI) (eAdd (eV dvTmpA) (eV dvTmpB)))
              (hAssign dvTmpD (eC 1))
              (mSeqList [
                hAssign dvTmpE (eSub (eV dvI) (eV dvTmpA)),
                hAssign dvTmpF (eLoad (eAdd (eAdd (eV dvArcPtr) (eMul (eC 3) (eV dvTmpB)))
                  (eV dvTmpE))),
                hIfZero (eXor (eV dvTmpF) (eV dvTmpB))
                  (hAssign dvTmpC (eC 1)) (hAssign dvTmpC (eC 2)),
                hAssign dvTmpD (eC 1)
              ]))
            (mSeqList [
              hAssign dvTmpE (eLoad (eAdd (eV dvWUCnt) (eV dvI))),
              hIfZero (eV dvTmpE) (hAssign dvTmpC (eC 0)) (hAssign dvTmpC (eC 1)),
              hAssign dvTmpD (eC 2)
            ]))
          (mSeqList [
            hAssign dvTmp1 (eV dvI),
            hDecodeTracePin,
            hAssign dvTmpE (eLoad (eAdd (eV dvWUCnt) (eV dvI))),
            hIfZero (eV dvTmpE) (hAssign dvTmpC (eC 0)) (hAssign dvTmpC (eC 1)),
            hAssign dvTmpC (eAdd (eV dvTmpC) (eMod (eV dvP3) (eC 2))),
            hIfZero (eV dvP3) (hAssign dvTmpD (eC 0))
              (hAssign dvTmpD (eSub (eC 1) (eMod (eV dvP3) (eC 2))))
          ]),
        hStore (eAdd (eV dvTermSPtr) (eV dvI)) (eV dvTmpC),
        hStore (eAdd (eAdd (eV dvTermSPtr) (eV dvTermBase)) (eV dvI)) (eV dvTmpD)
      ]) wm om rem = some (wm', om, rem') ∧
      rem - (decodeTraceCost w + 200 * w + 1600) ≤ rem' ∧
      wm' (termSP + s) =
        (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
          (siteFinEquiv n C.numGates ⟨s, hs⟩)).length ∧
      wm' (termSP + (n + 3 * C.numGates + 2) + s) =
        (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
          (siteFinEquiv n C.numGates ⟨s, hs⟩)).length ∧
      (∀ x, 32 ≤ x →
        x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8, dvAcc1, dvAcc2,
          dvP0, dvP1, dvP2, dvP3, dvTmpC, dvTmpD, dvTmpE, dvTmpF] →
        x ≠ termSP + s → x ≠ termSP + (n + 3 * C.numGates + 2) + s → wm' x = wm x) := by
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ (w - 1) * 2 = 2 ^ w := by rw [← Nat.pow_succ]; congr 1; omega
  set numWires := n + C.numGates
  set numCons := 2 * C.numGates + 1
  set numSites := n + 3 * C.numGates + 2
  let sChain : MemStmt := mSeqList [
    hAssign dvTmpE (eSub (eV dvI) (eV dvTmpA)),
    hAssign dvTmpF (eLoad (eAdd (eAdd (eV dvArcPtr) (eMul (eC 3) (eV dvTmpB))) (eV dvTmpE))),
    hIfZero (eXor (eV dvTmpF) (eV dvTmpB)) (hAssign dvTmpC (eC 1)) (hAssign dvTmpC (eC 2)),
    hAssign dvTmpD (eC 1) ]
  let sGate : MemStmt := mSeqList [
    hAssign dvTmpE (eLoad (eAdd (eV dvWUCnt) (eV dvI))),
    hIfZero (eV dvTmpE) (hAssign dvTmpC (eC 0)) (hAssign dvTmpC (eC 1)),
    hAssign dvTmpD (eC 2) ]
  let sIn : MemStmt := mSeqList [
    hAssign dvTmp1 (eV dvI),
    hDecodeTracePin,
    hAssign dvTmpE (eLoad (eAdd (eV dvWUCnt) (eV dvI))),
    hIfZero (eV dvTmpE) (hAssign dvTmpC (eC 0)) (hAssign dvTmpC (eC 1)),
    hAssign dvTmpC (eAdd (eV dvTmpC) (eMod (eV dvP3) (eC 2))),
    hIfZero (eV dvP3) (hAssign dvTmpD (eC 0))
      (hAssign dvTmpD (eSub (eC 1) (eMod (eV dvP3) (eC 2)))) ]
  let sElse : MemStmt :=
    hIfZero (eUlt (eV dvI) (eV dvTmpA))
      (hIfZero (eUlt (eV dvI) (eAdd (eV dvTmpA) (eV dvTmpB)))
        (hAssign dvTmpD (eC 1)) sChain) sGate
  obtain ⟨w1, r1, e1, hr1, hv1, fr1⟩ :=
    init_assign (by omega) h2_12 dvTmpC om rem hwm (init_eC (c := 0) (by omega))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr1
  have hw1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om w1 om r1 e1 hwm).2
  obtain ⟨w2, r2, e2, hr2, _, fr2⟩ :=
    init_assign (by omega) h2_12 dvTmpD om r1 hw1_lt (init_eC (c := 0) (by omega))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr2
  have hw2_lt := (evalMemStmt_props w R A u Dc (by omega) r1 _ w1 om w2 om r2 e2 hw1_lt).2
  have hkeep2 : ∀ x, 32 ≤ x → x ∉ [dvTmpC, dvTmpD] → w2 x = wm x := fun x hx hn =>
    (fr2 x hx (fun h => hn (by simp [h]))).trans (fr1 x hx (fun h => hn (by simp [h])))
  obtain ⟨w2a, r2a, e2a, hr2a, hw2a_lt, fr2a⟩ :=
    init_ifZero (by omega) h2_12 sElse sIn om r2 hw2_lt
      (evalHExpr_ult (init_eV ((hkeep2 dvI (by decide) (by decide)).trans hI))
        (init_eV ((hkeep2 dvN (by decide) (by decide)).trans hN)))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr2a
  have hkeep2a : ∀ x, 32 ≤ x → x ∉ [dvTmpC, dvTmpD] → w2a x = wm x := fun x hx hn =>
    (fr2a x hx).trans (hkeep2 x hx hn)
  obtain ⟨w3, r3, e3, hr3, h3_tc, h3_td, hkeep3⟩ : ∃ w3 r3,
      evalMemStmt w R A u Dc (hIfZero (eUlt (eV dvI) (eV dvN)) sElse sIn) w2 om r2 =
        some (w3, om, r3) ∧
      r2 - (decodeTraceCost w + 200 * w + 1100) ≤ r3 ∧
      w3 dvTmpC = (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
        (siteFinEquiv n C.numGates ⟨s, hs⟩)).length ∧
      w3 dvTmpD = (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
        (siteFinEquiv n C.numGates ⟨s, hs⟩)).length ∧
      (∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8,
        dvAcc1, dvAcc2, dvP0, dvP1, dvP2, dvP3, dvTmpC, dvTmpD, dvTmpE, dvTmpF] →
        w3 x = wm x) := by
    by_cases hs_n : s < n
    · rw [if_pos hs_n, if_neg (by decide)] at e2a
      have hsite : siteFinEquiv n C.numGates ⟨s, hs⟩ = .inPin ⟨s, hs_n⟩ := by
        simp only [siteFinEquiv, Equiv.coe_fn_mk, dif_pos hs_n]
      rw [hsite]
      obtain ⟨wf, rf, ef, hrf, htc, htd, frf⟩ :=
        evalMemStmt_hCIFillSiteDeg_inPin (om := om) (rem := r2a) hw hL hLw h2Lw hE hR hu hfit C
          h300 (by omega) hTrW hs_n hw2a_lt
          ((hkeep2a dvA (by decide) (by decide)).trans hA)
          ((hkeep2a dvL (by decide) (by decide)).trans hL_m)
          ((hkeep2a dvW (by decide) (by decide)).trans hW)
          ((hkeep2a dvB0 (by decide) (by decide)).trans hB0_m)
          ((hkeep2a dvR (by decide) (by decide)).trans hR_m)
          ((hkeep2a dvU (by decide) (by decide)).trans hU_m)
          ((hkeep2a dvJobOutPtr (by decide) (by decide)).trans hJob_m)
          ((hkeep2a dvWUMaskPtr (by decide) (by decide)).trans hRW)
          ((hkeep2a dvWUCnt (by decide) (by decide)).trans hWU)
          ((hkeep2a dvI (by decide) (by decide)).trans hI)
          ((hkeep2a _ (by omega) (init_not_mem (B := 300) (by decide) (by omega))).trans
            (hWUCnt ⟨s, by omega⟩))
          (by omega)
      exact ⟨wf, rf, e2a.trans ef,
        Nat.sub_le_iff_le_add.mpr (by
          have hrf' := Nat.sub_le_iff_le_add.mp hrf
          linarith only [hr2a, hrf']),
        htc, htd, fun x hx hn =>
        (frf x hx (init_not_mem_sub hn)).trans (hkeep2a x hx (init_not_mem_sub hn))⟩
    · rw [if_neg hs_n, if_pos rfl] at e2a
      obtain ⟨w2b, r2b, e2b, hr2b, hw2b_lt, fr2b⟩ :=
        init_ifZero (by omega) h2_12
          (hIfZero (eUlt (eV dvI) (eAdd (eV dvTmpA) (eV dvTmpB)))
            (hAssign dvTmpD (eC 1)) sChain) sGate
          om r2a hw2a_lt
          (evalHExpr_ult (init_eV ((hkeep2a dvI (by decide) (by decide)).trans hI))
            (init_eV ((hkeep2a dvTmpA (by decide) (by decide)).trans hTA)))
          (by dsimp only [hExprCost]; omega)
      dsimp only [hExprCost] at hr2b
      have hkeep2b : ∀ x, 32 ≤ x → x ∉ [dvTmpC, dvTmpD] → w2b x = wm x := fun x hx hn =>
        (fr2b x hx).trans (hkeep2a x hx hn)
      by_cases hs_nw : s < numWires
      · rw [if_pos hs_nw, if_neg (by decide)] at e2b
        set g : Fin C.numGates := ⟨s - n, by omega⟩
        have hlen := baseArcOutIn_gateSite_len (eBeta := eBeta) (eHigh := eHigh) hL hfit C g
        have hsite : siteFinEquiv n C.numGates ⟨s, hs⟩ = .gateSite g := by
          simp only [siteFinEquiv, Equiv.coe_fn_mk, dif_neg hs_n,
            dif_pos (show s < n + C.numGates from hs_nw), g]
        rw [hsite, hlen.1, hlen.2]
        have hcnt_s : w2b (wuCntP + s) = (wireUses C ⟨n + g.val, by omega⟩).length := by
          have hf : (⟨s, hs_nw⟩ : Fin (n + C.numGates)) = ⟨n + g.val, by omega⟩ :=
            Fin.ext (by dsimp only [g]; omega)
          rw [← hf]
          exact (hkeep2b _ (by omega) (init_not_mem (B := 300) (by decide) (by omega))).trans
            (hWUCnt ⟨s, hs_nw⟩)
        obtain ⟨w3a, r3a, e3a, hr3a, hv3a, fr3a⟩ :=
          init_assign_load (by omega) h2_12 dvTmpE om r2b hw2b_lt
            (evalHExpr_add (init_eV ((hkeep2b dvWUCnt (by decide) (by decide)).trans hWU))
              (init_eV ((hkeep2b dvI (by decide) (by decide)).trans hI)) (by omega))
            (by omega) hcnt_s (by dsimp only [hExprCost]; omega)
        dsimp only [hExprCost] at hr3a
        have hw3a_lt := (evalMemStmt_props w R A u Dc (by omega) r2b _ w2b om w3a om r3a e3a
          hw2b_lt).2
        obtain ⟨w3b, r3b, e3b, hr3b, hv3b, fr3b⟩ :=
          init_ifZero_cnt (om := om) (rem := r3a) hw hw3a_lt hv3a (by omega)
        have hw3b_lt := (evalMemStmt_props w R A u Dc (by omega) r3a _ w3a om w3b om r3b e3b
          hw3a_lt).2
        obtain ⟨w3c, r3c, e3c, hr3c, hv3c, fr3c⟩ :=
          init_assign (by omega) h2_12 dvTmpD om r3b hw3b_lt (init_eC (c := 2) (by omega))
            (by dsimp only [hExprCost]; omega)
        dsimp only [hExprCost] at hr3c
        exact ⟨w3c, r3c, e2a.trans (e2b.trans (hMemStmt_seq_eq (by omega) hw2b_lt e3a
            (hMemStmt_seq_eq (by omega) hw3a_lt e3b e3c))), by omega,
          (fr3c dvTmpC (by decide) (by decide)).trans hv3b, hv3c,
          fun x hx hn => (fr3c x hx (fun h => hn (by simp [h]))).trans
            ((fr3b x hx (fun h => hn (by simp [h]))).trans
              ((fr3a x hx (fun h => hn (by simp [h]))).trans
                (hkeep2b x hx (init_not_mem_sub hn))))⟩
      · rw [if_neg hs_nw, if_pos rfl] at e2b
        obtain ⟨w2c, r2c, e2c, hr2c, hw2c_lt, fr2c⟩ :=
          init_ifZero (by omega) h2_12 (hAssign dvTmpD (eC 1)) sChain om r2b hw2b_lt
            (evalHExpr_ult (init_eV ((hkeep2b dvI (by decide) (by decide)).trans hI))
              (evalHExpr_add (init_eV ((hkeep2b dvTmpA (by decide) (by decide)).trans hTA))
                (init_eV ((hkeep2b dvTmpB (by decide) (by decide)).trans hTmpB)) (by omega)))
            (by dsimp only [hExprCost]; omega)
        dsimp only [hExprCost] at hr2c
        have hkeep2c : ∀ x, 32 ≤ x → x ∉ [dvTmpC, dvTmpD] → w2c x = wm x := fun x hx hn =>
          (fr2c x hx).trans (hkeep2b x hx hn)
        by_cases hs_ch : s < numWires + numCons
        · rw [if_pos hs_ch, if_neg (by decide)] at e2c
          set cf : Fin numCons := ⟨s - numWires, by omega⟩
          set c := consFinEquiv n C.numGates cf
          have hlen := baseArcOutIn_chainSite_len (eBeta := eBeta) (eHigh := eHigh) hL hfit C c
          have hsite : siteFinEquiv n C.numGates ⟨s, hs⟩ = .chainSite c := by
            have h1 := siteFinEquiv_symm_chain (n := n) cf
            have h2 : (siteFinEquiv n C.numGates).symm (.chainSite c) = ⟨s, hs⟩ :=
              Fin.ext (by dsimp only [c, cf] at h1 ⊢; omega)
            rw [← h2, Equiv.apply_symm_apply]
          rw [hsite, hlen.1, hlen.2]
          obtain ⟨w3a, r3a, e3a, hr3a, hv3a, fr3a⟩ :=
            init_assign (by omega) h2_12 dvTmpE om r2c hw2c_lt
              (evalHExpr_sub (init_eV ((hkeep2c dvI (by decide) (by decide)).trans hI))
                (init_eV ((hkeep2c dvTmpA (by decide) (by decide)).trans hTA))
                (by omega) (by omega) (by omega))
              (by dsimp only [hExprCost]; omega)
          dsimp only [hExprCost] at hr3a
          have hw3a_lt := (evalMemStmt_props w R A u Dc (by omega) r2c _ w2c om w3a om r3a e3a
            hw2c_lt).2
          have hk3a : ∀ x, 32 ≤ x → x ∉ [dvTmpC, dvTmpD, dvTmpE] → w3a x = wm x := fun x hx hn =>
            (fr3a x hx (fun h => hn (by simp [h]))).trans (hkeep2c x hx (init_not_mem_sub hn))
          have hnxt_eq : w3a (arcP + 3 * numCons + (s - numWires)) =
              wm (arcP + 3 * numCons + cf.val) :=
            hk3a _ (by omega) (init_not_mem (B := 300) (by decide) (by omega))
          obtain ⟨w3b, r3b, e3b, hr3b, hv3b, fr3b⟩ :=
            init_assign_load (by omega) h2_12 dvTmpF om r3a hw3a_lt
              (evalHExpr_add
                (evalHExpr_add (init_eV ((hk3a dvArcPtr (by decide) (by decide)).trans hAP))
                  (evalHExpr_mul (init_eC (c := 3) (by omega))
                    (init_eV ((hk3a dvTmpB (by decide) (by decide)).trans hTmpB))
                    (by omega) (by omega)) (by omega))
                (init_eV hv3a) (by omega))
              (by omega) hnxt_eq (by dsimp only [hExprCost]; omega)
          dsimp only [hExprCost] at hr3b
          have hw3b_lt := (evalMemStmt_props w R A u Dc (by omega) r3a _ w3a om w3b om r3b e3b
            hw3a_lt).2
          have h3b_tb : w3b dvTmpB = numCons := (fr3b dvTmpB (by decide) (by decide)).trans
            ((hk3a dvTmpB (by decide) (by decide)).trans hTmpB)
          obtain ⟨wt, rt, et, hrt, hwt_lt, frt⟩ :=
            init_ifZero (by omega) h2_12 (hAssign dvTmpC (eC 1)) (hAssign dvTmpC (eC 2))
              om r3b hw3b_lt (evalHExpr_xor (init_eV hv3b) (init_eV h3b_tb))
              (by dsimp only [hExprCost]; omega)
          dsimp only [hExprCost] at hrt
          have hhc_iff : (wm (arcP + 3 * numCons + cf.val) ^^^ numCons = 0) ↔
              ¬ (consumerChainIdx C c + 1 < (wireUses C (consumerWire C c)).length) := by
            have hxz : ∀ a b : ℕ, a ^^^ b = 0 ↔ a = b := fun a b =>
              ⟨fun h => by
                have := congrArg (· ^^^ b) h
                simpa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] using this,
               fun h => h ▸ Nat.xor_self a⟩
            rw [hxz, hCNext cf]
            dsimp only [c]
            split_ifs with hlt
            · exact ⟨fun h => absurd h (Nat.ne_of_lt (Fin.isLt _)), fun hn => absurd hlt hn⟩
            · exact ⟨fun _ => hlt, fun _ => rfl⟩
          obtain ⟨w3c, r3c, e3c, hr3c, hv3c, fr3c⟩ : ∃ w3c r3c,
              evalMemStmt w R A u Dc
                (hIfZero (eXor (eV dvTmpF) (eV dvTmpB))
                  (hAssign dvTmpC (eC 1)) (hAssign dvTmpC (eC 2)))
                w3b om r3b = some (w3c, om, r3c) ∧ r3b - 160 ≤ r3c ∧
              w3c dvTmpC = (if consumerChainIdx C c + 1 <
                (wireUses C (consumerWire C c)).length then 2 else 1) ∧
              (∀ x, 32 ≤ x → x ≠ dvTmpC → w3c x = w3b x) := by
            by_cases hlt : consumerChainIdx C c + 1 < (wireUses C (consumerWire C c)).length
            · rw [if_neg (fun h => hhc_iff.mp h hlt)] at et
              rw [if_pos hlt]
              obtain ⟨wb, rb, eb, hrb, hvb, frb⟩ :=
                init_assign (by omega) h2_12 dvTmpC om rt hwt_lt (init_eC (c := 2) (by omega))
                  (by dsimp only [hExprCost]; omega)
              dsimp only [hExprCost] at hrb
              exact ⟨wb, rb, et.trans eb, by omega, hvb,
                fun x hx hn => (frb x hx hn).trans (frt x hx)⟩
            · rw [if_pos (hhc_iff.mpr hlt)] at et
              rw [if_neg hlt]
              obtain ⟨wb, rb, eb, hrb, hvb, frb⟩ :=
                init_assign (by omega) h2_12 dvTmpC om rt hwt_lt (init_eC (c := 1) (by omega))
                  (by dsimp only [hExprCost]; omega)
              dsimp only [hExprCost] at hrb
              exact ⟨wb, rb, et.trans eb, by omega, hvb,
                fun x hx hn => (frb x hx hn).trans (frt x hx)⟩
          have hw3c_lt := (evalMemStmt_props w R A u Dc (by omega) r3b _ w3b om w3c om r3c e3c
            hw3b_lt).2
          obtain ⟨w3d, r3d, e3d, hr3d, hv3d, fr3d⟩ :=
            init_assign (by omega) h2_12 dvTmpD om r3c hw3c_lt (init_eC (c := 1) (by omega))
              (by dsimp only [hExprCost]; omega)
          dsimp only [hExprCost] at hr3d
          exact ⟨w3d, r3d, e2a.trans (e2b.trans (e2c.trans
              (hMemStmt_seq_eq (by omega) hw2c_lt e3a
                (hMemStmt_seq_eq (by omega) hw3a_lt e3b
                  (hMemStmt_seq_eq (by omega) hw3b_lt e3c e3d))))),
            by omega, (fr3d dvTmpC (by decide) (by decide)).trans hv3c, hv3d,
            fun x hx hn => (fr3d x hx (fun h => hn (by simp [h]))).trans
              ((fr3c x hx (fun h => hn (by simp [h]))).trans
                ((fr3b x hx (fun h => hn (by simp [h]))).trans
                  (hk3a x hx (init_not_mem_sub hn))))⟩
        · rw [if_neg hs_ch, if_pos rfl] at e2c
          have hlen := baseArcOutIn_outSite_len (eBeta := eBeta) (eHigh := eHigh) hL hfit C
          have hsite : siteFinEquiv n C.numGates ⟨s, hs⟩ = .outSite := by
            have h2 : (siteFinEquiv n C.numGates).symm .outSite = ⟨s, hs⟩ :=
              Fin.ext (by simp only [siteFinEquiv, Equiv.coe_fn_symm_mk]; omega)
            rw [← h2, Equiv.apply_symm_apply]
          rw [hsite, hlen.1, hlen.2]
          obtain ⟨w3a, r3a, e3a, hr3a, hv3a, fr3a⟩ :=
            init_assign (by omega) h2_12 dvTmpD om r2c hw2c_lt (init_eC (c := 1) (by omega))
              (by dsimp only [hExprCost]; omega)
          dsimp only [hExprCost] at hr3a
          exact ⟨w3a, r3a, e2a.trans (e2b.trans (e2c.trans e3a)), by omega,
            (fr3a dvTmpC (by decide) (by decide)).trans
              ((fr2c dvTmpC (by decide)).trans ((fr2b dvTmpC (by decide)).trans
                ((fr2a dvTmpC (by decide)).trans ((fr2 dvTmpC (by decide) (by decide)).trans
                  hv1)))),
            hv3a, fun x hx hn => (fr3a x hx (fun h => hn (by simp [h]))).trans
              (hkeep2c x hx (init_not_mem_sub hn))⟩
  have hw3_lt := (evalMemStmt_props w R A u Dc (by omega) r2 _ w2 om w3 om r3 e3 hw2_lt).2
  have h3_tsp : w3 dvTermSPtr = termSP := (hkeep3 dvTermSPtr (by decide) (by decide)).trans hTSP
  have h3_tb : w3 dvTermBase = numSites := (hkeep3 dvTermBase (by decide) (by decide)).trans hTB
  have h3_i : w3 dvI = s := (hkeep3 dvI (by decide) (by decide)).trans hI
  obtain ⟨w4, r4, e4, hr4, hv4, fr4⟩ :=
    init_store (by omega) h2_12 om r3 hw3_lt
      (evalHExpr_add (init_eV h3_tsp) (init_eV h3_i) (by omega)) (init_eV h3_tc)
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr4
  have hw4_lt := (evalMemStmt_props w R A u Dc (by omega) r3 _ w3 om w4 om r4 e4 hw3_lt).2
  have hsc4 : ∀ x, 32 ≤ x → x < 300 → w4 x = w3 x := fun x h1 h2 => fr4 x h1 (by omega)
  obtain ⟨w5, r5, e5, hr5, hv5, fr5⟩ :=
    init_store (by omega) h2_12 om r4 hw4_lt
      (evalHExpr_add
        (evalHExpr_add (init_eV ((hsc4 dvTermSPtr (by decide) (by decide)).trans h3_tsp))
          (init_eV ((hsc4 dvTermBase (by decide) (by decide)).trans h3_tb)) (by omega))
        (init_eV ((hsc4 dvI (by decide) (by decide)).trans h3_i)) (by omega))
      (init_eV ((hsc4 dvTmpD (by decide) (by decide)).trans h3_td))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr5
  exact ⟨w5, r5,
    hMemStmt_seq_eq (by omega) hwm e1
      (hMemStmt_seq_eq (by omega) hw1_lt e2
        (hMemStmt_seq_eq (by omega) hw2_lt e3
          (hMemStmt_seq_eq (by omega) hw3_lt e4 e5))),
    Nat.sub_le_iff_le_add.mpr (by
      have hr3' := Nat.sub_le_iff_le_add.mp hr3
      linarith only [hr1, hr2, hr3', hr4, hr5]),
    (fr5 _ (by omega) (by omega)).trans hv4, hv5,
    fun x hx hn h1 h2 => (fr5 x hx h2).trans ((fr4 x hx h1).trans (hkeep3 x hx hn))⟩

lemma evalMemStmt_hCIFillSiteDeg {w R A u n eBeta eHigh eu L : ℕ}
    {Dc : ℕ → ℕ} (hw : 12 ≤ w) (hL : 1 ≤ L) (hLw : L < w - 1)
    (h2Lw : 2 ^ L < 2 ^ (w - 1))
    (hE : eBeta + eHigh + eu = L) (hR : R = 2 ^ (eBeta + eHigh)) (hu : u = 2 ^ eu)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) {wuCntP arcP termSP : ℕ}
    (h300 : 300 ≤ wuCntP) (hPtr1 : wuCntP + 3 * (n + C.numGates) = arcP)
    (hPtr2 : arcP + 4 * (2 * C.numGates + 1) = termSP)
    (hBound : termSP + 2 * (n + 3 * C.numGates + 2) < 2 ^ (w - 1))
    (hTrW : (4 + A) * w + 4 * L * u * (31 + 5 * Compression.bitonicLayerCount L) * w <
      2 ^ (w - 1))
    {wm om : ℕ → ℕ} {rem : ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (hN : wm dvN = n) (hA : wm dvA = A) (hL_m : wm dvL = L) (hW : wm dvW = w)
    (hB0_m : wm dvB0 = 2 ^ eBeta) (hR_m : wm dvR = R) (hU_m : wm dvU = u)
    (hJob_m : wm dvJobOutPtr = 2 ^ eHigh)
    (hRW : wm dvWUMaskPtr = 31 + 5 * Compression.bitonicLayerCount L)
    (hTB : wm dvTermBase = n + 3 * C.numGates + 2) (hTSP : wm dvTermSPtr = termSP)
    (hWU : wm dvWUCnt = wuCntP) (hAP : wm dvArcPtr = arcP)
    (hTA : wm dvTmpA = n + C.numGates) (hTmpB : wm dvTmpB = 2 * C.numGates + 1)
    (hWUCnt : ∀ k : Fin (n + C.numGates), wm (wuCntP + k.val) = (wireUses C k).length)
    (hCNext : ∀ c : Fin (2 * C.numGates + 1),
      let kw := consumerWire C (consFinEquiv n C.numGates c)
      let idx := consumerChainIdx C (consFinEquiv n C.numGates c)
      wm (arcP + 3 * (2 * C.numGates + 1) + c.val) =
        if hc : idx + 1 < (wireUses C kw).length then
          ((consFinEquiv n C.numGates).symm ((wireUses C kw)[idx + 1]'hc)).val
        else 2 * C.numGates + 1)
    (hrem : (n + 3 * C.numGates + 2) * (decodeTraceCost w + 200 * w + 2000) + 200 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc hCIFillSiteDeg wm om rem = some (wm', om, rem') ∧
      rem - ((n + 3 * C.numGates + 2) * (decodeTraceCost w + 200 * w + 2000) + 200) ≤ rem' ∧
      (∀ s : Fin (n + 3 * C.numGates + 2),
        wm' (termSP + s.val) =
          (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
            (siteFinEquiv n C.numGates s)).length ∧
        wm' (termSP + (n + 3 * C.numGates + 2) + s.val) =
          (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
            (siteFinEquiv n C.numGates s)).length) ∧
      (∀ x, 32 ≤ x →
        x ∉ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8,
          dvAcc1, dvAcc2, dvP0, dvP1, dvP2, dvP3, dvTmpC, dvTmpD, dvTmpE, dvTmpF] →
        (x < termSP ∨ termSP + 2 * (n + 3 * C.numGates + 2) ≤ x) → wm' x = wm x) := by
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ (w - 1) * 2 = 2 ^ w := by rw [← Nat.pow_succ]; congr 1; omega
  set numSites := n + 3 * C.numGates + 2
  let body : MemStmt := mSeqList [
    hAssign dvTmpC (eC 0),
    hAssign dvTmpD (eC 0),
    hIfZero (eUlt (eV dvI) (eV dvN))
      (hIfZero (eUlt (eV dvI) (eV dvTmpA))
        (hIfZero (eUlt (eV dvI) (eAdd (eV dvTmpA) (eV dvTmpB)))
          (hAssign dvTmpD (eC 1))
          (mSeqList [
            hAssign dvTmpE (eSub (eV dvI) (eV dvTmpA)),
            hAssign dvTmpF (eLoad (eAdd (eAdd (eV dvArcPtr) (eMul (eC 3) (eV dvTmpB)))
              (eV dvTmpE))),
            hIfZero (eXor (eV dvTmpF) (eV dvTmpB))
              (hAssign dvTmpC (eC 1)) (hAssign dvTmpC (eC 2)),
            hAssign dvTmpD (eC 1) ]))
        (mSeqList [
          hAssign dvTmpE (eLoad (eAdd (eV dvWUCnt) (eV dvI))),
          hIfZero (eV dvTmpE) (hAssign dvTmpC (eC 0)) (hAssign dvTmpC (eC 1)),
          hAssign dvTmpD (eC 2) ]))
      (mSeqList [
        hAssign dvTmp1 (eV dvI),
        hDecodeTracePin,
        hAssign dvTmpE (eLoad (eAdd (eV dvWUCnt) (eV dvI))),
        hIfZero (eV dvTmpE) (hAssign dvTmpC (eC 0)) (hAssign dvTmpC (eC 1)),
        hAssign dvTmpC (eAdd (eV dvTmpC) (eMod (eV dvP3) (eC 2))),
        hIfZero (eV dvP3) (hAssign dvTmpD (eC 0))
          (hAssign dvTmpD (eSub (eC 1) (eMod (eV dvP3) (eC 2)))) ]),
    hStore (eAdd (eV dvTermSPtr) (eV dvI)) (eV dvTmpC),
    hStore (eAdd (eAdd (eV dvTermSPtr) (eV dvTermBase)) (eV dvI)) (eV dvTmpD) ]
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun m w' =>
    m ≤ numSites ∧ w' dvIBnd = numSites ∧ w' dvI = numSites - m ∧
    (∀ s : Fin numSites, s.val < numSites - m →
      w' (termSP + s.val) =
        (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
          (siteFinEquiv n C.numGates s)).length ∧
      w' (termSP + numSites + s.val) =
        (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
          (siteFinEquiv n C.numGates s)).length) ∧
    (∀ x, 32 ≤ x →
      x ∉ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8,
        dvAcc1, dvAcc2, dvP0, dvP1, dvP2, dvP3, dvTmpC, dvTmpD, dvTmpE, dvTmpF] →
      (x < termSP ∨ termSP + 2 * numSites ≤ x) → w' x = wm x)
  let stepC := decodeTraceCost w + 200 * w + 1600
  have hStep : ∀ m w' o' r', 0 < m → Inv m w' → (∀ a, w' a < 2 ^ w) → stepC ≤ r' →
      ∃ w1 o1 r1,
        evalMemStmt w R A u Dc body w' o' r' = some (w1, o1, r1) ∧
        r' - stepC ≤ r1 ∧ w1 dvI = w' dvI ∧ w1 dvIBnd = w' dvIBnd ∧
        Inv (m - 1) (Function.update w1 dvI (w' dvI + 1)) := by
    intro m w' o' r' hm ⟨hmle, hbnd, hi, hDone, hOth⟩ hw'lt hr'
    set s := numSites - m
    have hs_lt : s < numSites := by omega
    have hs1 : numSites - (m - 1) = s + 1 := by omega
    have hsc : ∀ x, 32 ≤ x → x < 300 →
        x ∉ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8,
          dvAcc1, dvAcc2, dvP0, dvP1, dvP2, dvP3, dvTmpC, dvTmpD, dvTmpE, dvTmpF] →
        w' x = wm x := fun x h1 h2 hn => hOth x h1 hn (Or.inl (by omega))
    obtain ⟨w1, r1, e1, hr1, hv1_o, hv1_i, fr1⟩ :=
      evalMemStmt_hCIFillSiteDeg_step (om := o') (rem := r') hw hL hLw h2Lw hE hR hu hfit C
        h300 hPtr1 hPtr2 hBound hTrW hs_lt hw'lt
        ((hsc dvN (by decide) (by decide) (by decide)).trans hN)
        ((hsc dvA (by decide) (by decide) (by decide)).trans hA)
        ((hsc dvL (by decide) (by decide) (by decide)).trans hL_m)
        ((hsc dvW (by decide) (by decide) (by decide)).trans hW)
        ((hsc dvB0 (by decide) (by decide) (by decide)).trans hB0_m)
        ((hsc dvR (by decide) (by decide) (by decide)).trans hR_m)
        ((hsc dvU (by decide) (by decide) (by decide)).trans hU_m)
        ((hsc dvJobOutPtr (by decide) (by decide) (by decide)).trans hJob_m)
        ((hsc dvWUMaskPtr (by decide) (by decide) (by decide)).trans hRW)
        ((hsc dvTermBase (by decide) (by decide) (by decide)).trans hTB)
        ((hsc dvTermSPtr (by decide) (by decide) (by decide)).trans hTSP)
        ((hsc dvWUCnt (by decide) (by decide) (by decide)).trans hWU)
        ((hsc dvArcPtr (by decide) (by decide) (by decide)).trans hAP)
        ((hsc dvTmpA (by decide) (by decide) (by decide)).trans hTA)
        ((hsc dvTmpB (by decide) (by decide) (by decide)).trans hTmpB)
        hi
        (fun k => (hOth _ (by omega) (init_not_mem (B := 300) (by decide) (by omega))
          (Or.inl (by have := k.isLt; omega))).trans (hWUCnt k))
        (fun c => (hOth _ (by omega) (init_not_mem (B := 300) (by decide) (by omega))
          (Or.inl (by have := c.isLt; omega))).trans (hCNext c))
        hr'
    have h1_i : w1 dvI = w' dvI :=
      fr1 dvI (by decide) (by decide) (by dsimp [dvI]; omega) (by dsimp [dvI]; omega)
    have h1_b : w1 dvIBnd = w' dvIBnd :=
      fr1 dvIBnd (by decide) (by decide) (by dsimp [dvIBnd]; omega) (by dsimp [dvIBnd]; omega)
    refine ⟨w1, o', r1, e1, hr1, h1_i, h1_b, by omega,
      by rw [Function.update_of_ne (by decide), h1_b, hbnd],
      by rw [Function.update_self, hi, hs1],
      fun s' hs' => ?_, fun x hx hn hrng => ?_⟩
    · rw [Function.update_of_ne (by dsimp [dvI]; omega),
        Function.update_of_ne (by dsimp [dvI]; omega)]
      by_cases hss : s'.val = s
      · have heq : s' = ⟨s, hs_lt⟩ := Fin.ext hss
        subst heq; exact ⟨hv1_o, hv1_i⟩
      · have hold := hDone s' (by omega)
        have hnm : ∀ a, 300 ≤ a → a ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7,
            dvTmp8, dvAcc1, dvAcc2, dvP0, dvP1, dvP2, dvP3, dvTmpC, dvTmpD, dvTmpE, dvTmpF] :=
          fun a ha => init_not_mem (B := 300) (by decide) ha
        exact ⟨(fr1 _ (by omega) (hnm _ (by omega)) (by omega) (by omega)).trans hold.1,
          (fr1 _ (by omega) (hnm _ (by omega)) (by omega) (by omega)).trans hold.2⟩
    · rw [Function.update_of_ne (fun h => hn (by simp [h]))]
      exact (fr1 x hx (init_not_mem_sub hn) (by omega) (by omega)).trans (hOth x hx hn hrng)
  have hmul_c : numSites * (stepC + 174) ≤ numSites * (decodeTraceCost w + 200 * w + 2000) :=
    Nat.mul_le_mul_left _ (by dsimp only [stepC]; omega)
  obtain ⟨wm', om', rem', hev, hrem', hIF⟩ :=
    evalMemStmt_hForRange_run (by omega) dvI dvIBnd (init_dv h2_12) (init_dv h2_12)
      (by decide) (eC 0) (eV dvTermBase) body stepC (by decide) (by decide) trivial
      (init_dv h2_12) wm om rem 0 numSites hwm trivial (init_eC (by omega))
      (fun w1 h1 => ⟨trivial, init_eV ((h1 dvTermBase (by decide) (by decide)).trans hTB)⟩)
      (Nat.zero_le _) (by omega) Inv
      (fun m w1 w2 heq ⟨hm, a, b, d, e⟩ => ⟨hm, (heq _ (by decide)).symm.trans a,
        (heq _ (by decide)).symm.trans b,
        fun s hs => ⟨(heq _ (by omega)).symm.trans (d s hs).1,
          (heq _ (by omega)).symm.trans (d s hs).2⟩,
        fun x hx hn hr => (heq x hx).symm.trans (e x hx hn hr)⟩)
      (fun w2 heq => ⟨by omega,
        by rw [heq _ (by decide), Function.update_self],
        by rw [heq _ (by decide), Function.update_of_ne (by decide), Function.update_self]; omega,
        fun s hs => by omega,
        fun x hx hn _ => by
          rw [heq x hx, Function.update_of_ne (fun h => hn (by simp [h])),
            Function.update_of_ne (fun h => hn (by simp [h]))]⟩)
      (fun m w' ⟨hm, hb, hi, _⟩ => ⟨hb, hi, fun h0 => by omega⟩)
      hStep (by rw [Nat.sub_zero]; dsimp only [hExprCost]; omega)
  have hom' : om' = om := evalMemStmt_hForRange_om_eq (by omega)
    (MemStmt.noStoreOut_mSeqList _ fun s hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl
      · exact hAssign_noStoreOut _ _
      · exact hAssign_noStoreOut _ _
      · refine hIfZero_noStoreOut _ (hIfZero_noStoreOut _ (hIfZero_noStoreOut _
          (hAssign_noStoreOut _ _) ?_) ?_) ?_
        · refine MemStmt.noStoreOut_mSeqList _ fun t ht => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl | rfl
          · exact hAssign_noStoreOut _ _
          · exact hAssign_noStoreOut _ _
          · exact hIfZero_noStoreOut _ (hAssign_noStoreOut _ _) (hAssign_noStoreOut _ _)
          · exact hAssign_noStoreOut _ _
        · refine MemStmt.noStoreOut_mSeqList _ fun t ht => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl
          · exact hAssign_noStoreOut _ _
          · exact hIfZero_noStoreOut _ (hAssign_noStoreOut _ _) (hAssign_noStoreOut _ _)
          · exact hAssign_noStoreOut _ _
        · refine MemStmt.noStoreOut_mSeqList _ fun t ht => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hAssign_noStoreOut _ _
          · exact hDecodeTracePin_noStoreOut
          · exact hAssign_noStoreOut _ _
          · exact hIfZero_noStoreOut _ (hAssign_noStoreOut _ _) (hAssign_noStoreOut _ _)
          · exact hAssign_noStoreOut _ _
          · exact hIfZero_noStoreOut _ (hAssign_noStoreOut _ _) (hAssign_noStoreOut _ _)
      · exact hStore_noStoreOut _ _
      · exact hStore_noStoreOut _ _) hev
  subst hom'
  rcases hIF with ⟨_, _, _, hDone, hOth⟩
  rw [Nat.sub_zero] at hDone hrem'
  dsimp only [hExprCost] at hrem'
  exact ⟨wm', rem', hev,
    Nat.sub_le_iff_le_add.mpr (by
      have h' := Nat.sub_le_iff_le_add.mp hrem'
      dsimp only [numSites] at hmul_c h'
      linarith only [h', hmul_c]),
    fun s => hDone s s.isLt, hOth⟩

private lemma evalMemStmt_hBuildCircuitInfo_hdr {w R A u n ng eBeta eHigh eu L hp0 : ℕ}
    {Dc : ℕ → ℕ} (hw : 12 ≤ w) (hL : 1 ≤ L)
    (h2Lw : 2 ^ L < 2 ^ (w - 1))
    (hE : eBeta + eHigh + eu = L) (hR : R = 2 ^ (eBeta + eHigh)) (hu : u = 2 ^ eu)
    (hHpEnd : hp0 + 5 * n + 17 * ng + 8 < 2 ^ (w - 1))
    (hTrW : (4 + A) * w + 4 * L * u * (31 + 5 * Compression.bitonicLayerCount L) * w <
      2 ^ (w - 1))
    {wm om : ℕ → ℕ} {rem : ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (hN : wm dvN = n) (hNG : wm dvNumGates = ng)
    (hEB : wm dvEBeta = eBeta) (hEu : wm dvEu = eu)
    (hL_m : wm dvL = L) (hB0_m : wm dvB0 = 2 ^ eBeta)
    (hR_m : wm dvR = R) (hHp : wm dvHeap = hp0)
    (hrem : 1000 * w + 3000 ≤ rem) :
    let numWires := n + ng
    let numCons := 2 * ng + 1
    let numSites := n + 3 * ng + 2
    let arcP := hp0 + 3 * numWires
    let termSP := arcP + 4 * numCons
    ∃ w10 r10,
      (∀ wf rf,
        evalMemStmt w R A u Dc (mSeqList [hCIInitWires, hCIScanCons, hCIFillSiteDeg])
          w10 om r10 = some (wf, om, rf) →
        evalMemStmt w R A u Dc hBuildCircuitInfo wm om rem = some (wf, om, rf)) ∧
      (∀ a, w10 a < 2 ^ w) ∧
      rem - (1000 * w + 3000) ≤ r10 ∧
      w10 dvWUMaskPtr = 31 + 5 * Compression.bitonicLayerCount L ∧
      w10 dvWUOffPtr = eHigh ∧
      w10 dvJobOutPtr = 2 ^ eHigh ∧
      w10 dvTermBase = numSites ∧
      w10 dvTmpA = numWires ∧
      w10 dvTmpB = numCons ∧
      w10 dvWUCnt = hp0 ∧
      w10 dvArcPtr = arcP ∧
      w10 dvTermSPtr = termSP ∧
      w10 dvHeap = termSP + 2 * numSites ∧
      (∀ x, 32 ≤ x →
        x ∉ [dvWUMaskPtr, dvWUOffPtr, dvJobOutPtr, dvTermBase, dvTmpA, dvTmpB, dvWUCnt, dvArcPtr,
          dvTermSPtr, dvHeap] → w10 x = wm x) := by
  intro numWires numCons numSites arcP termSP
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ (w - 1) * 2 = 2 ^ w := by rw [← Nat.pow_succ]; congr 1; omega
  set rowW := 31 + 5 * Compression.bitonicLayerCount L
  have hbit : Compression.bitonicLayerCount L = L * (L + 1) / 2 := rfl
  have hrw_half : rowW < 2 ^ (w - 1) := by
    have hu_pos : 0 < u := by rw [hu]; exact Nat.two_pow_pos _
    have h1 : rowW ≤ 4 * L * u * rowW :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) hu_pos)
    have h2 : 4 * L * u * rowW ≤ 4 * L * u * rowW * w := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hLL1_half : L * (L + 1) < 2 ^ (w - 1) := by
    have : L * (L + 1) ≤ rowW := by dsimp only [rowW]; rw [hbit]; omega
    omega
  have hL1_half : L + 1 < 2 ^ (w - 1) :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hL) hLL1_half
  have hR_half : R < 2 ^ (w - 1) := by
    rw [hR]; exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) h2Lw
  have hb0_half : 2 ^ eBeta < 2 ^ (w - 1) :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) h2Lw
  have hdiv_r : R / 2 ^ eBeta = 2 ^ eHigh := by
    rw [hR, pow_add]; exact Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)
  have hEnd_eq : termSP + 2 * numSites = hp0 + 5 * n + 17 * ng + 8 := by
    dsimp only [termSP, arcP, numWires, numCons, numSites]; ring
  obtain ⟨w1, r1, e1, hr1, hv1, fr1⟩ :=
    init_assign (by omega) h2_12 dvWUMaskPtr om rem hwm
      (evalHExpr_add (init_eC (c := 31) (by omega))
        (evalHExpr_mul (init_eC (c := 5) (by omega))
          (evalHExpr_div
            (evalHExpr_mul (init_eV hL_m)
              (evalHExpr_add (init_eV hL_m) (init_eC (c := 1) (by omega)) (by omega))
              (by omega) hL1_half)
            (init_eC (c := 2) (by omega)) hLL1_half (by decide) (by omega))
          (by dsimp only [rowW] at hrw_half; rw [hbit] at hrw_half; omega)
          (by omega))
        (by dsimp only [rowW] at hrw_half; rw [hbit] at hrw_half; omega))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr1
  have hw1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om w1 om r1 e1 hwm).2
  obtain ⟨w2, r2, e2, hr2, hv2, fr2⟩ :=
    init_assign (by omega) h2_12 dvWUOffPtr om r1 hw1_lt
      (evalHExpr_sub
        (evalHExpr_sub (init_eV ((fr1 dvL (by decide) (by decide)).trans hL_m))
          (init_eV ((fr1 dvEu (by decide) (by decide)).trans hEu))
          (by omega) (by omega) (by omega))
        (init_eV ((fr1 dvEBeta (by decide) (by decide)).trans hEB))
        (by omega) (by omega) (by omega))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr2
  have hw2_lt := (evalMemStmt_props w R A u Dc (by omega) r1 _ w1 om w2 om r2 e2 hw1_lt).2
  have hk2 : ∀ x, 32 ≤ x → x ∉ [dvWUMaskPtr, dvWUOffPtr] → w2 x = wm x := fun x hx hn =>
    (fr2 x hx (fun h => hn (by simp [h]))).trans (fr1 x hx (fun h => hn (by simp [h])))
  obtain ⟨w3, r3, e3, hr3, hv3, fr3⟩ :=
    init_assign (by omega) h2_12 dvJobOutPtr om r2 hw2_lt
      (evalHExpr_div (init_eV ((hk2 dvR (by decide) (by decide)).trans hR_m))
        (init_eV ((hk2 dvB0 (by decide) (by decide)).trans hB0_m))
        hR_half (Nat.two_pow_pos _) (by omega))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr3
  have hw3_lt := (evalMemStmt_props w R A u Dc (by omega) r2 _ w2 om w3 om r3 e3 hw2_lt).2
  have hk3 : ∀ x, 32 ≤ x → x ∉ [dvWUMaskPtr, dvWUOffPtr, dvJobOutPtr] → w3 x = wm x :=
    fun x hx hn => (fr3 x hx (fun h => hn (by simp [h]))).trans (hk2 x hx (init_not_mem_sub hn))
  obtain ⟨w4, r4, e4, hr4, hv4, fr4⟩ :=
    init_assign (by omega) h2_12 dvTermBase om r3 hw3_lt
      (evalHExpr_add (init_eV ((hk3 dvN (by decide) (by decide)).trans hN))
        (evalHExpr_add
          (evalHExpr_mul (init_eC (c := 3) (by omega))
            (init_eV ((hk3 dvNumGates (by decide) (by decide)).trans hNG))
            (by omega) (by omega))
          (init_eC (c := 2) (by omega)) (by omega)) (by omega))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr4
  have hw4_lt := (evalMemStmt_props w R A u Dc (by omega) r3 _ w3 om w4 om r4 e4 hw3_lt).2
  have hk4 : ∀ x, 32 ≤ x → x ∉ [dvWUMaskPtr, dvWUOffPtr, dvJobOutPtr, dvTermBase] →
      w4 x = wm x := fun x hx hn =>
    (fr4 x hx (fun h => hn (by simp [h]))).trans (hk3 x hx (init_not_mem_sub hn))
  obtain ⟨w5, r5, e5, hr5, hv5, fr5⟩ :=
    init_assign (by omega) h2_12 dvTmpA om r4 hw4_lt
      (evalHExpr_add (init_eV ((hk4 dvN (by decide) (by decide)).trans hN))
        (init_eV ((hk4 dvNumGates (by decide) (by decide)).trans hNG)) (by omega))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr5
  have hw5_lt := (evalMemStmt_props w R A u Dc (by omega) r4 _ w4 om w5 om r5 e5 hw4_lt).2
  obtain ⟨w6, r6, e6, hr6, hv6, fr6⟩ :=
    init_assign (by omega) h2_12 dvTmpB om r5 hw5_lt
      (evalHExpr_add
        (evalHExpr_mul (init_eC (c := 2) (by omega))
          (init_eV ((fr5 dvNumGates (by decide) (by decide)).trans
            ((hk4 dvNumGates (by decide) (by decide)).trans hNG)))
          (by omega) (by omega))
        (init_eC (c := 1) (by omega)) (by omega))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr6
  have hw6_lt := (evalMemStmt_props w R A u Dc (by omega) r5 _ w5 om w6 om r6 e6 hw5_lt).2
  have hk6 : ∀ x, 32 ≤ x →
      x ∉ [dvWUMaskPtr, dvWUOffPtr, dvJobOutPtr, dvTermBase, dvTmpA, dvTmpB] → w6 x = wm x :=
    fun x hx hn => (fr6 x hx (fun h => hn (by simp [h]))).trans
      ((fr5 x hx (fun h => hn (by simp [h]))).trans (hk4 x hx (init_not_mem_sub hn)))
  obtain ⟨w7, r7, e7, hr7, hv7, fr7⟩ :=
    init_assign (by omega) h2_12 dvWUCnt om r6 hw6_lt
      (init_eV ((hk6 dvHeap (by decide) (by decide)).trans hHp))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr7
  have hw7_lt := (evalMemStmt_props w R A u Dc (by omega) r6 _ w6 om w7 om r7 e7 hw6_lt).2
  have h7_TA : w7 dvTmpA = numWires := (fr7 dvTmpA (by decide) (by decide)).trans
    ((fr6 dvTmpA (by decide) (by decide)).trans hv5)
  obtain ⟨w8, r8, e8, hr8, hv8, fr8⟩ :=
    init_assign (by omega) h2_12 dvArcPtr om r7 hw7_lt
      (evalHExpr_add
        (init_eV ((fr7 dvHeap (by decide) (by decide)).trans
          ((hk6 dvHeap (by decide) (by decide)).trans hHp)))
        (evalHExpr_mul (init_eC (c := 3) (by omega)) (init_eV h7_TA) (by omega) (by omega))
        (by omega))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr8
  have hw8_lt := (evalMemStmt_props w R A u Dc (by omega) r7 _ w7 om w8 om r8 e8 hw7_lt).2
  have h8_TB : w8 dvTmpB = numCons := (fr8 dvTmpB (by decide) (by decide)).trans
    ((fr7 dvTmpB (by decide) (by decide)).trans hv6)
  obtain ⟨w9, r9, e9, hr9, hv9, fr9⟩ :=
    init_assign (by omega) h2_12 dvTermSPtr om r8 hw8_lt
      (evalHExpr_add (init_eV hv8)
        (evalHExpr_mul (init_eC (c := 4) (by omega)) (init_eV h8_TB) (by omega) (by omega))
        (by omega))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr9
  have hw9_lt := (evalMemStmt_props w R A u Dc (by omega) r8 _ w8 om w9 om r9 e9 hw8_lt).2
  have h9_4 : ∀ x, 32 ≤ x → x ∉ [dvTmpA, dvTmpB, dvWUCnt, dvArcPtr, dvTermSPtr] →
      w9 x = w4 x := fun x hx hn =>
    (fr9 x hx (fun h => hn (by simp [h]))).trans ((fr8 x hx (fun h => hn (by simp [h]))).trans
      ((fr7 x hx (fun h => hn (by simp [h]))).trans ((fr6 x hx (fun h => hn (by simp [h]))).trans
        (fr5 x hx (fun h => hn (by simp [h]))))))
  have h9_tbase : w9 dvTermBase = numSites := by
    rw [h9_4 dvTermBase (by decide) (by decide), hv4]; dsimp only [numSites]; omega
  obtain ⟨w10, r10, e10, hr10, hv10, fr10⟩ :=
    init_assign (by omega) h2_12 dvHeap om r9 hw9_lt
      (evalHExpr_add (init_eV hv9)
        (evalHExpr_mul (init_eC (c := 2) (by omega)) (init_eV h9_tbase) (by omega) (by omega))
        (by omega))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr10
  have hw10_lt := (evalMemStmt_props w R A u Dc (by omega) r9 _ w9 om w10 om r10 e10 hw9_lt).2
  have h10_4 : ∀ x, 32 ≤ x → x ∉ [dvTmpA, dvTmpB, dvWUCnt, dvArcPtr, dvTermSPtr, dvHeap] →
      w10 x = w4 x := fun x hx hn =>
    (fr10 x hx (fun h => hn (by simp [h]))).trans (h9_4 x hx (init_not_mem_sub hn))
  refine ⟨w10, r10, fun wf rf htail => ?_, hw10_lt, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hv10, fun x hx hn => (h10_4 x hx (init_not_mem_sub hn)).trans
      (hk4 x hx (init_not_mem_sub hn))⟩
  · exact hMemStmt_seq_eq (by omega) hwm e1
      (hMemStmt_seq_eq (by omega) hw1_lt e2
        (hMemStmt_seq_eq (by omega) hw2_lt e3
          (hMemStmt_seq_eq (by omega) hw3_lt e4
            (hMemStmt_seq_eq (by omega) hw4_lt e5
              (hMemStmt_seq_eq (by omega) hw5_lt e6
                (hMemStmt_seq_eq (by omega) hw6_lt e7
                  (hMemStmt_seq_eq (by omega) hw7_lt e8
                    (hMemStmt_seq_eq (by omega) hw8_lt e9
                      (hMemStmt_seq_eq (by omega) hw9_lt e10 htail)))))))))
  · exact (h10_4 dvWUMaskPtr (by decide) (by decide)).trans
      ((fr4 dvWUMaskPtr (by decide) (by decide)).trans
        ((fr3 dvWUMaskPtr (by decide) (by decide)).trans
          ((fr2 dvWUMaskPtr (by decide) (by decide)).trans hv1)))
  · rw [h10_4 dvWUOffPtr (by decide) (by decide), fr4 dvWUOffPtr (by decide) (by decide),
      fr3 dvWUOffPtr (by decide) (by decide), hv2]; omega
  · rw [h10_4 dvJobOutPtr (by decide) (by decide), fr4 dvJobOutPtr (by decide) (by decide),
      hv3, hdiv_r]
  · exact (fr10 dvTermBase (by decide) (by decide)).trans h9_tbase
  · exact (fr10 dvTmpA (by decide) (by decide)).trans ((fr9 dvTmpA (by decide) (by decide)).trans
      ((fr8 dvTmpA (by decide) (by decide)).trans h7_TA))
  · exact (fr10 dvTmpB (by decide) (by decide)).trans
      ((fr9 dvTmpB (by decide) (by decide)).trans h8_TB)
  · exact (fr10 dvWUCnt (by decide) (by decide)).trans
      ((fr9 dvWUCnt (by decide) (by decide)).trans ((fr8 dvWUCnt (by decide) (by decide)).trans
        hv7))
  · exact (fr10 dvArcPtr (by decide) (by decide)).trans
      ((fr9 dvArcPtr (by decide) (by decide)).trans hv8)
  · exact (fr10 dvTermSPtr (by decide) (by decide)).trans hv9

private lemma init_bci_cost (n ng w : ℕ) :
    (1000 * w + 3000) + ((n + ng) * (66 * w + 900) + 200) +
      ((2 * ng + 1) * (630 * w + 3000) + 200) +
      ((n + 3 * ng + 2) * (decodeTraceCost w + 200 * w + 2000) + 200) ≤
      buildCircuitInfoCost n ng w := by
  have hc1 : (n + ng) * (66 * w + 900) ≤ (n + 3 * ng + 2) * (66 * w + 900) :=
    Nat.mul_le_mul_right _ (by omega)
  have hc2 : (2 * ng + 1) * (630 * w + 3000) ≤ (n + 3 * ng + 2) * (630 * w + 3000) :=
    Nat.mul_le_mul_right _ (by omega)
  have hc3 : (n + 3 * ng + 2) * (66 * w + 900) + (n + 3 * ng + 2) * (630 * w + 3000) +
      (n + 3 * ng + 2) * (decodeTraceCost w + 200 * w + 2000) ≤
      (n + 3 * ng + 2) * (decodeTraceCost w + 900 * w + 6000) := by
    rw [← Nat.mul_add, ← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by linarith only [])
  dsimp only [buildCircuitInfoCost]
  linarith only [hc1, hc2, hc3]

private lemma init_bci_sub13 {x : ℕ}
    (hn : x ∉ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8,
      dvAcc1, dvAcc2, dvP0, dvP1, dvP2, dvP3, dvTmpC, dvTmpD, dvE, dvTmpE, dvTmpF]) :
    x ∉ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8,
      dvAcc1, dvAcc2, dvP0, dvP1, dvP2, dvP3, dvTmpC, dvTmpD, dvTmpE, dvTmpF] ∧
    x ∉ [dvI, dvIBnd, dvTmpC, dvTmpD, dvE, dvTmpE] :=
  ⟨init_not_mem_sub hn, init_not_mem_sub hn⟩

private lemma init_bci_sub_a {x : ℕ}
    (hn : x ∉ [dvWUMaskPtr, dvWUOffPtr, dvJobOutPtr, dvTermBase, dvWUCnt, dvArcPtr, dvTermSPtr,
      dvHeap, dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8,
      dvAcc1, dvAcc2, dvP0, dvP1, dvP2, dvP3, dvTmpA, dvTmpB, dvTmpC, dvTmpD, dvE,
      dvTmpE, dvTmpF]) :
    x ∉ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8,
      dvAcc1, dvAcc2, dvP0, dvP1, dvP2, dvP3, dvTmpC, dvTmpD, dvTmpE, dvTmpF] :=
  init_not_mem_sub hn

private lemma init_bci_sub_b {x : ℕ}
    (hn : x ∉ [dvWUMaskPtr, dvWUOffPtr, dvJobOutPtr, dvTermBase, dvWUCnt, dvArcPtr, dvTermSPtr,
      dvHeap, dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8,
      dvAcc1, dvAcc2, dvP0, dvP1, dvP2, dvP3, dvTmpA, dvTmpB, dvTmpC, dvTmpD, dvE,
      dvTmpE, dvTmpF]) :
    x ∉ [dvI, dvIBnd, dvTmpC, dvTmpD, dvE, dvTmpE] ∧
    x ∉ [dvI, dvIBnd] ∧
    x ∉ [dvWUMaskPtr, dvWUOffPtr, dvJobOutPtr, dvTermBase, dvTmpA, dvTmpB, dvWUCnt, dvArcPtr,
      dvTermSPtr, dvHeap] :=
  ⟨init_not_mem_sub hn, init_not_mem_sub hn, init_not_mem_sub hn⟩

private lemma init_bci_lt300 : ∀ y ∈ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6,
    dvTmp7, dvTmp8, dvAcc1, dvAcc2, dvP0, dvP1, dvP2, dvP3, dvTmpC, dvTmpD, dvTmpE, dvTmpF],
    y < 300 := by decide

lemma evalMemStmt_hBuildCircuitInfo {w R A u n eBeta eHigh eu L : ℕ}
    {Dc : ℕ → ℕ} (hw : 12 ≤ w) (hL : 1 ≤ L) (hLw : L < w - 1)
    (h2Lw : 2 ^ L < 2 ^ (w - 1))
    (hE : eBeta + eHigh + eu = L) (hR : R = 2 ^ (eBeta + eHigh)) (hu : u = 2 ^ eu)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) {circDc0 hp0 : ℕ}
    (h300 : 300 ≤ hp0)
    (hHpEnd : hp0 + 5 * n + 17 * C.numGates + 8 < 2 ^ (w - 1))
    (hCDc_ra : circDc0 + (3 + 6 * C.numGates) ≤ R * A)
    (hCDc_w : circDc0 + (3 + 6 * C.numGates) < 2 ^ (w - 1))
    (hDcC : ∀ m (hm : m < 3 + 6 * C.numGates),
      Dc (circDc0 + m) = (dcCircuitWords C)[m]'(by rw [dcCircuitWords_length]; exact hm))
    (hTrW : (4 + A) * w + 4 * L * u * (31 + 5 * Compression.bitonicLayerCount L) * w <
      2 ^ (w - 1))
    {wm om : ℕ → ℕ} {rem : ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (hN : wm dvN = n) (hNG : wm dvNumGates = C.numGates) (hOW : wm dvOutWire = C.out.val)
    (hEB : wm dvEBeta = eBeta) (hEu : wm dvEu = eu) (hA : wm dvA = A)
    (hL_m : wm dvL = L) (hW : wm dvW = w) (hB0_m : wm dvB0 = 2 ^ eBeta)
    (hR_m : wm dvR = R) (hU_m : wm dvU = u) (hDc0 : wm dvCircDc0 = circDc0)
    (hHp : wm dvHeap = hp0)
    (hrem : buildCircuitInfoCost n C.numGates w ≤ rem) :
    let hpEnd := hp0 + 5 * n + 17 * C.numGates + 8
    ∃ wm' rem',
      evalMemStmt w R A u Dc hBuildCircuitInfo wm om rem = some (wm', om, rem') ∧
      rem - buildCircuitInfoCost n C.numGates w ≤ rem' ∧
      wm' dvHeap = hpEnd ∧
      CircuitInfoMemOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C hp0 wm' ∧
      (∀ x, 32 ≤ x →
        x ∉ [dvWUMaskPtr, dvWUOffPtr, dvJobOutPtr, dvTermBase, dvWUCnt, dvArcPtr, dvTermSPtr,
          dvHeap, dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8,
          dvAcc1, dvAcc2, dvP0, dvP1, dvP2, dvP3, dvTmpA, dvTmpB, dvTmpC, dvTmpD, dvE,
          dvTmpE, dvTmpF] →
        (x < hp0 ∨ hpEnd ≤ x) → wm' x = wm x) := by
  intro hpEnd
  have hpow : 2 ^ (w - 1) * 2 = 2 ^ w := by rw [← Nat.pow_succ]; congr 1; omega
  set numWires := n + C.numGates
  set numCons := 2 * C.numGates + 1
  set numSites := n + 3 * C.numGates + 2
  set arcP := hp0 + 3 * numWires
  set termSP := arcP + 4 * numCons
  have hEnd_eq : hpEnd = termSP + 2 * numSites := by
    dsimp only [hpEnd, termSP, arcP, numWires, numCons, numSites]; ring
  have hw1 : 1 ≤ w := by linarith only [hw]
  have hcost_sum := init_bci_cost n C.numGates w
  have hcs := le_trans hcost_sum hrem
  have hcs3 : (1000 * w + 3000) + ((n + C.numGates) * (66 * w + 900) + 200) +
      ((2 * C.numGates + 1) * (630 * w + 3000) + 200) ≤ rem :=
    le_trans (Nat.le_add_right _ _) hcs
  have hcs2 : (1000 * w + 3000) + ((n + C.numGates) * (66 * w + 900) + 200) ≤ rem :=
    le_trans (Nat.le_add_right _ _) hcs3
  have hcs1 : 1000 * w + 3000 ≤ rem := le_trans (Nat.le_add_right _ _) hcs2
  obtain ⟨w10, r10, hwrap, hw10_lt, hr10, h10_rw, h10_eh, h10_job, h10_tbase, h10_ta, h10_tb,
      h10_wu, h10_ap, h10_tsp, h10_hp, hkeep10⟩ :=
    evalMemStmt_hBuildCircuitInfo_hdr (om := om) (rem := rem) hw hL h2Lw hE hR hu hHpEnd hTrW
      hwm hN hNG hEB hEu hL_m hB0_m hR_m hHp hcs1
  have hr10' := Nat.sub_le_iff_le_add.mp hr10; clear hr10
  obtain ⟨w11, r11, e11, hr11, h11_init, fr11⟩ :=
    evalMemStmt_hCIInitWires (om := om) (rem := r10) hw h300
      (by linarith only [hHpEnd]) (by linarith only [hHpEnd, hpow])
      hw10_lt h10_wu h10_ta h10_tb (by linarith only [hcs2, hr10'])
  have hr11' := Nat.sub_le_iff_le_add.mp hr11; clear hr11
  have hw11_lt := (evalMemStmt_props w R A u Dc hw1 r10 _ w10 om w11 om r11 e11 hw10_lt).2
  have h11_sc : ∀ x, 32 ≤ x → x < 300 → x ∉ [dvI, dvIBnd] → w11 x = w10 x :=
    fun x h1 h2 hn => fr11 x h1 hn (Or.inl (lt_of_lt_of_le h2 h300))
  obtain ⟨w12, r12, e12, hr12, h12_wires, h12_arcs, fr12⟩ :=
    evalMemStmt_hCIScanCons (om := om) (rem := r11) hw C h300 rfl
      (by linarith only [hHpEnd]) (by linarith only [hHpEnd])
      hCDc_ra hCDc_w hDcC hw11_lt
      ((h11_sc dvNumGates (by decide) (by decide) (by decide)).trans
        ((hkeep10 dvNumGates (by decide) (by decide)).trans hNG))
      ((h11_sc dvOutWire (by decide) (by decide) (by decide)).trans
        ((hkeep10 dvOutWire (by decide) (by decide)).trans hOW))
      ((h11_sc dvCircDc0 (by decide) (by decide) (by decide)).trans
        ((hkeep10 dvCircDc0 (by decide) (by decide)).trans hDc0))
      ((h11_sc dvWUCnt (by decide) (by decide) (by decide)).trans h10_wu)
      ((h11_sc dvArcPtr (by decide) (by decide) (by decide)).trans h10_ap)
      ((h11_sc dvTmpA (by decide) (by decide) (by decide)).trans h10_ta)
      ((h11_sc dvTmpB (by decide) (by decide) (by decide)).trans h10_tb)
      h11_init (by linarith only [hcs3, hr10', hr11'])
  have hr12' := Nat.sub_le_iff_le_add.mp hr12; clear hr12
  have hw12_lt := (evalMemStmt_props w R A u Dc hw1 r11 _ w11 om w12 om r12 e12 hw11_lt).2
  have h12_10 : ∀ x, 32 ≤ x → x < 300 →
      x ∉ [dvI, dvIBnd, dvTmpC, dvTmpD, dvE, dvTmpE] → w12 x = w10 x := fun x h1 h2 hn =>
    (fr12 x h1 hn (Or.inl (lt_of_lt_of_le h2 h300))).trans
      (h11_sc x h1 h2 (init_not_mem_sub hn))
  obtain ⟨w13, r13, e13, hr13, h13_sites, fr13⟩ :=
    evalMemStmt_hCIFillSiteDeg (om := om) (rem := r12) hw hL hLw h2Lw hE hR hu hfit C
      h300 rfl rfl (by linarith only [hHpEnd]) hTrW hw12_lt
      ((h12_10 dvN (by decide) (by decide) (by decide)).trans
        ((hkeep10 dvN (by decide) (by decide)).trans hN))
      ((h12_10 dvA (by decide) (by decide) (by decide)).trans
        ((hkeep10 dvA (by decide) (by decide)).trans hA))
      ((h12_10 dvL (by decide) (by decide) (by decide)).trans
        ((hkeep10 dvL (by decide) (by decide)).trans hL_m))
      ((h12_10 dvW (by decide) (by decide) (by decide)).trans
        ((hkeep10 dvW (by decide) (by decide)).trans hW))
      ((h12_10 dvB0 (by decide) (by decide) (by decide)).trans
        ((hkeep10 dvB0 (by decide) (by decide)).trans hB0_m))
      ((h12_10 dvR (by decide) (by decide) (by decide)).trans
        ((hkeep10 dvR (by decide) (by decide)).trans hR_m))
      ((h12_10 dvU (by decide) (by decide) (by decide)).trans
        ((hkeep10 dvU (by decide) (by decide)).trans hU_m))
      ((h12_10 dvJobOutPtr (by decide) (by decide) (by decide)).trans h10_job)
      ((h12_10 dvWUMaskPtr (by decide) (by decide) (by decide)).trans h10_rw)
      ((h12_10 dvTermBase (by decide) (by decide) (by decide)).trans h10_tbase)
      ((h12_10 dvTermSPtr (by decide) (by decide) (by decide)).trans h10_tsp)
      ((h12_10 dvWUCnt (by decide) (by decide) (by decide)).trans h10_wu)
      ((h12_10 dvArcPtr (by decide) (by decide) (by decide)).trans h10_ap)
      ((h12_10 dvTmpA (by decide) (by decide) (by decide)).trans h10_ta)
      ((h12_10 dvTmpB (by decide) (by decide) (by decide)).trans h10_tb)
      (fun k => (h12_wires k).1) (fun c => (h12_arcs c).2.2.2)
      (by linarith only [hrem, hcost_sum, hr10', hr11', hr12'])
  have hr13' := Nat.sub_le_iff_le_add.mp hr13; clear hr13
  have h300_ap : 300 ≤ arcP := le_trans h300 (Nat.le_add_right _ _)
  have h300_ts : 300 ≤ termSP := le_trans h300_ap (Nat.le_add_right _ _)
  have h13_10 : ∀ x, 32 ≤ x → x < 300 →
      x ∉ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8,
        dvAcc1, dvAcc2, dvP0, dvP1, dvP2, dvP3, dvTmpC, dvTmpD, dvE, dvTmpE, dvTmpF] →
      w13 x = w10 x := fun x h1 h2 hn =>
    (fr13 x h1 (init_bci_sub13 hn).1 (Or.inl (lt_of_lt_of_le h2 h300_ts))).trans
      (h12_10 x h1 h2 (init_bci_sub13 hn).2)
  have h13_hp : ∀ a, 300 ≤ a → a < termSP → w13 a = w12 a := fun a h1 h2 =>
    fr13 a (le_trans (by decide) h1) (init_not_mem init_bci_lt300 h1) (Or.inl h2)
  have h13_wu : w13 dvWUCnt = hp0 :=
    (h13_10 dvWUCnt (by decide) (by decide) (by decide)).trans h10_wu
  have h13_ap : w13 dvArcPtr = arcP :=
    (h13_10 dvArcPtr (by decide) (by decide) (by decide)).trans h10_ap
  have h13_tsp : w13 dvTermSPtr = termSP :=
    (h13_10 dvTermSPtr (by decide) (by decide) (by decide)).trans h10_tsp
  have h13_heap : w13 dvHeap = termSP + 2 * numSites :=
    (h13_10 dvHeap (by decide) (by decide) (by decide)).trans h10_hp
  have hev_all := hwrap w13 r13
    (hMemStmt_seq_eq hw1 hw10_lt e11 (hMemStmt_seq_eq hw1 hw11_lt e12 e13))
  refine ⟨w13, r13, hev_all,
    Nat.sub_le_iff_le_add.mpr (by linarith only [hcost_sum, hr10', hr11', hr12', hr13']),
    h13_heap.trans hEnd_eq.symm, ?_, fun x hx hn hrng => ?_⟩
  · exact
      { hpLo_le := by rw [h13_wu]
        wuCnt_ptr := by rw [h13_wu, h13_ap]
        arc_ptr := by rw [h13_ap, h13_tsp]
        termS_ptr := by rw [h13_tsp, h13_heap]
        rowWords_eq := (h13_10 dvWUMaskPtr (by decide) (by decide) (by decide)).trans h10_rw
        eHigh_eq := (h13_10 dvWUOffPtr (by decide) (by decide) (by decide)).trans h10_eh
        twoPowEHigh_eq := (h13_10 dvJobOutPtr (by decide) (by decide) (by decide)).trans h10_job
        numSites_eq := (h13_10 dvTermBase (by decide) (by decide) (by decide)).trans h10_tbase
        wuCnt_eq := fun k => by
          rw [h13_wu, h13_hp _ (by linarith only [h300])
            (by dsimp only [termSP, arcP, numWires]; linarith only [k.isLt])]
          exact (h12_wires k).1
        wuHead_eq := fun k => by
          rw [h13_wu, h13_hp _ (by linarith only [h300])
            (by dsimp only [termSP, arcP, numWires]; linarith only [k.isLt])]
          exact (h12_wires k).2
        cWire_eq := fun c => by
          rw [h13_ap, h13_hp _ (by linarith only [h300_ap])
            (by dsimp only [termSP, numCons]; linarith only [c.isLt])]
          exact (h12_arcs c).1
        cIdx_eq := fun c => by
          rw [h13_ap, h13_hp _ (by linarith only [h300_ap])
            (by dsimp only [termSP, numCons]; linarith only [c.isLt])]
          exact (h12_arcs c).2.1
        cPrev_eq := fun c => by
          rw [h13_ap, h13_hp _ (by linarith only [h300_ap])
            (by dsimp only [termSP, numCons]; linarith only [c.isLt])]
          exact (h12_arcs c).2.2.1
        cNext_eq := fun c => by
          rw [h13_ap, h13_hp _ (by linarith only [h300_ap])
            (by dsimp only [termSP, numCons]; linarith only [c.isLt])]
          exact (h12_arcs c).2.2.2
        siteDOut_eq := fun s => by rw [h13_tsp]; exact (h13_sites s).1
        siteDIn_eq := fun s => by rw [h13_tsp]; exact (h13_sites s).2 }
  · have hsb := init_bci_sub_b hn
    have hhp_ts : hp0 ≤ termSP := le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    have hts_end : termSP ≤ hpEnd := hEnd_eq ▸ Nat.le_add_right _ _
    have hap_end : arcP ≤ hpEnd := le_trans (Nat.le_add_right _ _) hts_end
    exact (fr13 x hx (init_bci_sub_a hn)
      (hrng.imp (fun h => lt_of_lt_of_le h hhp_ts) (fun h => hEnd_eq ▸ h))).trans
      ((fr12 x hx hsb.1 (hrng.imp id (fun h => le_trans hts_end h))).trans
        ((fr11 x hx hsb.2.1 (hrng.imp id (fun h => le_trans hap_end h))).trans
          (hkeep10 x hx hsb.2.2)))

lemma baseArc64_outArc_spec {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) (v : CircuitSite n C.numGates × Fin 2)
    (h : Fin 64) :
    let G0w := pairedInitGraphWith eBeta eHigh eu w A L hL hfit C
    let a := (baseArc64OutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C v)[h.val]'(by
      rw [baseArc64OutList_length]; exact h.isLt)
    G0w.dst (v, h) = baseArc64Dst (eBeta := eBeta) (eHigh := eHigh) (hL := hL) (hfit := hfit)
      (C := C) a.1 ∧
    G0w.inSlot (v, h) = baseArc64InNum hL hfit C
      (baseArc64Dst (eBeta := eBeta) (eHigh := eHigh) (hL := hL) (hfit := hfit) (C := C) a.1)
      ⟨a.1, rfl⟩ ∧
    G0w.displ (v, h) = baseArc64Displ a.1 := by
  exact ⟨rfl, rfl, rfl⟩

lemma baseArc64InNum_idx {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) (v : CircuitSite n C.numGates × Fin 2)
    (a : BaseArc64 eBeta eHigh eu w A L hL hfit C)
    (ha : baseArc64Dst (eBeta := eBeta) (eHigh := eHigh) (hL := hL) (hfit := hfit) (C := C) a =
      v) :
    (baseArc64InNum (eBeta := eBeta) (eHigh := eHigh) hL hfit C v ⟨a, ha⟩).val =
      (baseArc64InList (eBeta := eBeta) (eHigh := eHigh) hL hfit C v).idxOf ⟨a, ha⟩ := by
  set l := baseArc64InList (eBeta := eBeta) (eHigh := eHigh) hL hfit C v
  set k := baseArc64InNum (eBeta := eBeta) (eHigh := eHigh) hL hfit C v ⟨a, ha⟩
  have hlt : k.val < l.length := by
    dsimp only [l]; rw [baseArc64InList_length]; exact k.isLt
  have hget : l[k.val]'hlt = ⟨a, ha⟩ :=
    (baseArc64InNum (eBeta := eBeta) (eHigh := eHigh) hL hfit C v).symm_apply_apply ⟨a, ha⟩
  exact ((baseArc64InList_nodup (eBeta := eBeta) (eHigh := eHigh) hL hfit C v).idxOf_getElem
    k.val hlt).symm.trans (congrArg (fun x => l.idxOf x) hget)

lemma baseArc64InNum_real {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) (site : CircuitSite n C.numGates)
    (e : BaseCircuitArc n C.numGates eu w L C)
    (he : baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C e = site) :
    (baseArc64InNum (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 0)
      ⟨.real e, Prod.ext he rfl⟩).val =
      (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).idxOf ⟨e, he⟩ ∧
    (baseArc64InNum (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 1)
      ⟨.mirrorOut e, Prod.ext he rfl⟩).val =
      (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).idxOf ⟨e, he⟩ := by
  set inL := baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site
  have hmem : ⟨e, he⟩ ∈ inL := baseArcInList_mem hL hfit C site ⟨e, he⟩
  set idx := inL.idxOf ⟨e, he⟩
  have hidx_lt : idx < inL.length := List.idxOf_lt_length_iff.mpr hmem
  have hget : inL[idx]'hidx_lt = ⟨e, he⟩ := List.getElem_idxOf hidx_lt
  have hidx_lt' : idx <
      (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).length := hidx_lt
  have hdeg := baseArcSiteDeg_le_three (eBeta := eBeta) (eHigh := eHigh) hL hfit C site
  rw [← baseArcOutIn_length_add (eBeta := eBeta) (eHigh := eHigh) hL hfit C site] at hdeg
  have hlen0 : idx <
      (baseArc64InList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 0)).length := by
    rw [baseArc64InList_length]; omega
  have hlen1 : idx <
      (baseArc64InList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 1)).length := by
    rw [baseArc64InList_length]; omega
  have hg0 : (baseArc64InList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 0))[idx]'hlen0 =
      ⟨.real e, Prod.ext he rfl⟩ := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hlen0]
    dsimp only [baseArc64InList]
    rw [List.getElem?_append_left (by simp only [List.length_append, List.length_map]; omega),
      List.getElem?_append_left (by simp only [List.length_map]; exact hidx_lt),
      List.getElem?_map, List.getElem?_eq_getElem hidx_lt, hget]
    rfl
  have hg1 : (baseArc64InList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 1))[idx]'hlen1 =
      ⟨.mirrorOut e, Prod.ext he rfl⟩ := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hlen1]
    dsimp only [baseArc64InList]
    rw [List.getElem?_append_left (by simp only [List.length_append, List.length_map]; omega),
      List.getElem?_append_left (by simp only [List.length_map]; exact hidx_lt),
      List.getElem?_map, List.getElem?_eq_getElem hidx_lt, hget]
    rfl
  refine ⟨(baseArc64InNum_idx (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 0)
      (.real e) (Prod.ext he rfl)).trans ?_,
    (baseArc64InNum_idx (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 1)
      (.mirrorOut e) (Prod.ext he rfl)).trans ?_⟩
  · exact (congrArg (fun x =>
      (baseArc64InList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 0)).idxOf x)
      hg0).symm.trans ((baseArc64InList_nodup (eBeta := eBeta) (eHigh := eHigh)
        hL hfit C (site, 0)).idxOf_getElem idx hlen0)
  · exact (congrArg (fun x =>
      (baseArc64InList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 1)).idxOf x)
      hg1).symm.trans ((baseArc64InList_nodup (eBeta := eBeta) (eHigh := eHigh)
        hL hfit C (site, 1)).idxOf_getElem idx hlen1)

lemma baseArc64InNum_shadow {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) (site : CircuitSite n C.numGates)
    (e : BaseCircuitArc n C.numGates eu w L C)
    (he : baseArcSrc hL hfit C e = site) :
    let dIn := (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).length
    let outIdx := (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).idxOf ⟨e, he⟩
    (baseArc64InNum (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 0)
      ⟨.shadow e, Prod.ext he rfl⟩).val = dIn + outIdx ∧
    (baseArc64InNum (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 1)
      ⟨.mirrorIn e, Prod.ext he rfl⟩).val = dIn + outIdx := by
  intro dIn outIdx
  set outL := baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site
  have hmem : ⟨e, he⟩ ∈ outL := baseArcOutList_mem hL hfit C site ⟨e, he⟩
  have hidx_lt : outIdx < outL.length := List.idxOf_lt_length_iff.mpr hmem
  have hget : outL[outIdx]'hidx_lt = ⟨e, he⟩ := List.getElem_idxOf hidx_lt
  have hidx_lt' : outIdx <
      (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).length := hidx_lt
  have hdeg := baseArcSiteDeg_le_three (eBeta := eBeta) (eHigh := eHigh) hL hfit C site
  rw [← baseArcOutIn_length_add (eBeta := eBeta) (eHigh := eHigh) hL hfit C site] at hdeg
  have hlen0 : dIn + outIdx <
      (baseArc64InList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 0)).length := by
    rw [baseArc64InList_length]; omega
  have hlen1 : dIn + outIdx <
      (baseArc64InList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 1)).length := by
    rw [baseArc64InList_length]; omega
  have hsub : dIn + outIdx -
      (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).length = outIdx := by
    dsimp only [dIn]; omega
  have hg0 : (baseArc64InList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 0))[dIn + outIdx]'
      hlen0 = ⟨.shadow e, Prod.ext he rfl⟩ := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hlen0]
    dsimp only [baseArc64InList]
    rw [List.getElem?_append_left (by simp only [List.length_append, List.length_map]; omega),
      List.getElem?_append_right (by simp only [List.length_map]; omega),
      List.length_map, hsub, List.getElem?_map, List.getElem?_eq_getElem hidx_lt, hget]
    rfl
  have hg1 : (baseArc64InList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 1))[dIn + outIdx]'
      hlen1 = ⟨.mirrorIn e, Prod.ext he rfl⟩ := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hlen1]
    dsimp only [baseArc64InList]
    rw [List.getElem?_append_left (by simp only [List.length_append, List.length_map]; omega),
      List.getElem?_append_right (by simp only [List.length_map]; omega),
      List.length_map, hsub, List.getElem?_map, List.getElem?_eq_getElem hidx_lt, hget]
    rfl
  refine ⟨(baseArc64InNum_idx (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 0)
      (.shadow e) (Prod.ext he rfl)).trans ?_,
    (baseArc64InNum_idx (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 1)
      (.mirrorIn e) (Prod.ext he rfl)).trans ?_⟩
  · exact (congrArg (fun x =>
      (baseArc64InList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 0)).idxOf x)
      hg0).symm.trans ((baseArc64InList_nodup (eBeta := eBeta) (eHigh := eHigh)
        hL hfit C (site, 0)).idxOf_getElem (dIn + outIdx) hlen0)
  · exact (congrArg (fun x =>
      (baseArc64InList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 1)).idxOf x)
      hg1).symm.trans ((baseArc64InList_nodup (eBeta := eBeta) (eHigh := eHigh)
        hL hfit C (site, 1)).idxOf_getElem (dIn + outIdx) hlen1)

lemma baseArc64InNum_bridge {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) (site : CircuitSite n C.numGates)
    (r : Fin (64 - baseArcSiteDeg (eBeta := eBeta) (eHigh := eHigh) hL hfit C site)) :
    let dOut := (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).length
    let dIn := (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).length
    (baseArc64InNum (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 1)
      ⟨.bridge01 site r, rfl⟩).val = dIn + dOut + r.val ∧
    (baseArc64InNum (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 0)
      ⟨.bridge10 site r, rfl⟩).val = dIn + dOut + r.val := by
  intro dOut dIn
  have hdeg : baseArcSiteDeg (eBeta := eBeta) (eHigh := eHigh) hL hfit C site = dOut + dIn :=
    (baseArcOutIn_length_add (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).symm
  have hlen1 : dIn + dOut + r.val <
      (baseArc64InList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 1)).length := by
    rw [baseArc64InList_length]; have := r.isLt; omega
  have hlen0 : dIn + dOut + r.val <
      (baseArc64InList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 0)).length := by
    rw [baseArc64InList_length]; have := r.isLt; omega
  have hsub : dIn + dOut + r.val -
      ((baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).length +
        (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).length) = r.val := by
    dsimp only [dIn, dOut]; omega
  have hg1 : (baseArc64InList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 1))[
      dIn + dOut + r.val]'hlen1 = ⟨.bridge01 site r, rfl⟩ := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hlen1]
    dsimp only [baseArc64InList]
    rw [List.getElem?_append_right (by simp only [List.length_append, List.length_map]; omega),
      List.length_append, List.length_map, List.length_map, hsub,
      List.getElem?_map,
      List.getElem?_eq_getElem (by rw [List.length_finRange]; exact r.isLt),
      List.getElem_finRange]
    rfl
  have hg0 : (baseArc64InList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 0))[
      dIn + dOut + r.val]'hlen0 = ⟨.bridge10 site r, rfl⟩ := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hlen0]
    dsimp only [baseArc64InList]
    rw [List.getElem?_append_right (by simp only [List.length_append, List.length_map]; omega),
      List.length_append, List.length_map, List.length_map, hsub,
      List.getElem?_map,
      List.getElem?_eq_getElem (by rw [List.length_finRange]; exact r.isLt),
      List.getElem_finRange]
    rfl
  refine ⟨(baseArc64InNum_idx (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 1)
      (.bridge01 site r) rfl).trans ?_,
    (baseArc64InNum_idx (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 0)
      (.bridge10 site r) rfl).trans ?_⟩
  · exact (congrArg (fun x =>
      (baseArc64InList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 1)).idxOf x)
      hg1).symm.trans ((baseArc64InList_nodup (eBeta := eBeta) (eHigh := eHigh)
        hL hfit C (site, 1)).idxOf_getElem (dIn + dOut + r.val) hlen1)
  · exact (congrArg (fun x =>
      (baseArc64InList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 0)).idxOf x)
      hg0).symm.trans ((baseArc64InList_nodup (eBeta := eBeta) (eHigh := eHigh)
        hL hfit C (site, 0)).idxOf_getElem (dIn + dOut + r.val) hlen0)

end MemStmtDiag

end Superlinear.CompressionBridge
