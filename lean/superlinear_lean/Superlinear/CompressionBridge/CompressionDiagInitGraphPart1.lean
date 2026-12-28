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

public import Superlinear.CompressionBridge.CompressionDiagInit

/-!
# Compression-to-Diag Initial Graph Fill and Widths (`§4B.2c.3b`, Part 2a)
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

section MemStmtDiag

private lemma ig_dv {B w s : ℕ} (h : B ≤ 2 ^ w) (h1 : 32 ≤ s := by decide)
    (h2 : s < B := by decide) : (eV s).VarsIn 32 (2 ^ w) :=
  ⟨h1, Nat.lt_of_lt_of_le h2 h⟩

private lemma ig_not_mem {B : ℕ} {xs : List ℕ} {x : ℕ}
    (hxs : ∀ y ∈ xs, y < B) (hx : B ≤ x) : x ∉ xs :=
  fun hm => by have := hxs x hm; omega

private lemma ig_not_mem_sub {xs ys : List ℕ} {x : ℕ}
    (hx : x ∉ ys) (hsub : ∀ y ∈ xs, y ∈ ys := by decide) : x ∉ xs :=
  fun h => hx (hsub x h)

private lemma ig_lt300 {s B : ℕ} (hB : 300 ≤ B) (hs : s < 300 := by decide) : s < B :=
  Nat.lt_of_lt_of_le hs hB

private lemma ig_ne300 {s x : ℕ} (hx : 300 ≤ x) (hs : s < 300 := by decide) : x ≠ s :=
  Nat.ne_of_gt (Nat.lt_of_lt_of_le hs hx)

private lemma ig_ne300' {s x : ℕ} (hx : 300 ≤ x) (hs : s < 300 := by decide) : s ≠ x :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le hs hx)

private lemma ig_not_mem_ge300 {s g k0 k1 : ℕ} (hg : 300 ≤ g) (hs : s < 300 := by decide) :
    s ∉ [g + k0, g + k0 + 1, g + k0 + 2, g + k1 + 3, g + k1 + 4, g + k1 + 5,
      g + k1, g + k1 + 1, g + k1 + 2, g + k0 + 3, g + k0 + 4, g + k0 + 5] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

private lemma ig_eV {w R A : ℕ} {Dc : ℕ → ℕ} {wm : ℕ → ℕ} {s v : ℕ} (h : wm s = v) :
    evalHExpr w R A Dc wm (eV s) = some v := by
  rw [evalHExpr, h]

private lemma ig_eC {w R A : ℕ} {Dc : ℕ → ℕ} {wm : ℕ → ℕ} {c : ℕ} (hc : c < 2 ^ w) :
    evalHExpr w R A Dc wm (eC c) = some c :=
  evalHExpr_const hc

private def igVarsInB (lo hi : ℕ) : HExpr → Bool
  | .const _ => true
  | .var s => decide (lo ≤ s ∧ s < hi)
  | .bin _ e₁ e₂ => igVarsInB lo hi e₁ && igVarsInB lo hi e₂
  | .load e => igVarsInB lo hi e
  | .descr e => igVarsInB lo hi e

private lemma ig_varsIn {B w : ℕ} (hB : B ≤ 2 ^ w) {e : HExpr}
    (h : igVarsInB 32 B e = true) : e.VarsIn 32 (2 ^ w) := by
  induction e with
  | const _ => exact trivial
  | var _ =>
    simp only [igVarsInB, decide_eq_true_eq] at h
    exact ⟨h.1, Nat.lt_of_lt_of_le h.2 hB⟩
  | bin _ _ _ ih1 ih2 =>
    simp only [igVarsInB, Bool.and_eq_true] at h
    exact ⟨ih1 h.1, ih2 h.2⟩
  | load _ ih => exact ih h
  | descr _ ih => exact ih h

private def igNoLoadB : HExpr → Bool
  | .const _ | .var _ => true
  | .bin _ e₁ e₂ => igNoLoadB e₁ && igNoLoadB e₂
  | .load _ => false
  | .descr e => igNoLoadB e

private lemma ig_loadsGe {lo w R A : ℕ} {Dc wm : ℕ → ℕ} {e : HExpr}
    (h : igNoLoadB e = true) : e.LoadsGe lo w R A Dc wm := by
  induction e with
  | const _ => exact trivial
  | var _ => exact trivial
  | bin _ _ _ ih1 ih2 =>
    simp only [igNoLoadB, Bool.and_eq_true] at h
    exact ⟨ih1 h.1, ih2 h.2⟩
  | load _ _ => simp [igNoLoadB] at h
  | descr _ ih => exact ih h

private lemma ig_assign_slots {B w dst : ℕ} {e : HExpr}
    (h32 : 32 ≤ 2 ^ w) (hB : B ≤ 2 ^ w)
    (hdst : dst < B := by decide) (hsp : e.depth ≤ 32 := by decide)
    (hv : igVarsInB 32 B e = true := by decide) :
    (hAssign dst e).AllSlotsLt (2 ^ w) :=
  hAssign_allSlotsLt w dst e (Nat.lt_of_lt_of_le hdst hB) h32 hsp (ig_varsIn hB hv)

private lemma ig_store_slots {B w : ℕ} {a v : HExpr}
    (h32 : 32 ≤ 2 ^ w) (hB : B ≤ 2 ^ w)
    (h1 : a.depth ≤ 32 := by decide) (h2 : 1 + v.depth ≤ 32 := by decide)
    (hv1 : igVarsInB 32 B a = true := by decide)
    (hv2 : igVarsInB 32 B v = true := by decide) :
    (hStore a v).AllSlotsLt (2 ^ w) :=
  hStore_allSlotsLt w a v h32 h1 h2 (ig_varsIn hB hv1) (ig_varsIn hB hv2)

private lemma ig_ifZero_slots {B w : ℕ} {e : HExpr} {s1 s2 : MemStmt}
    (h32 : 32 ≤ 2 ^ w) (hB : B ≤ 2 ^ w)
    (ht : s1.AllSlotsLt (2 ^ w)) (he : s2.AllSlotsLt (2 ^ w))
    (hsp : e.depth ≤ 32 := by decide)
    (hv : igVarsInB 32 B e = true := by decide) :
    (hIfZero e s1 s2).AllSlotsLt (2 ^ w) :=
  hIfZero_allSlotsLt w e s1 s2 h32 hsp (ig_varsIn hB hv) ht he

private lemma ig_forRange_slots {B w idx bnd : ℕ} {lo hi : HExpr} {s : MemStmt}
    (h32 : 32 ≤ 2 ^ w) (hB : B ≤ 2 ^ w) (hs : s.AllSlotsLt (2 ^ w))
    (hi1 : 32 ≤ idx := by decide) (hi2 : idx < B := by decide)
    (hb : bnd < B := by decide) (hlo : lo.depth ≤ 32 := by decide)
    (hhi : hi.depth ≤ 32 := by decide)
    (hv1 : igVarsInB 32 B lo = true := by decide)
    (hv2 : igVarsInB 32 B hi = true := by decide) :
    (hForRange idx bnd lo hi s).AllSlotsLt (2 ^ w) :=
  hForRange_allSlotsLt w idx bnd lo hi s h32 ⟨hi1, Nat.lt_of_lt_of_le hi2 hB⟩
    (Nat.lt_of_lt_of_le hb hB) hlo hhi (ig_varsIn hB hv1) (ig_varsIn hB hv2) hs

private lemma ig_mc_assign {Bnd dst : ℕ} {e : HExpr} (h65 : 65 ≤ Bnd)
    (he : e.maxConst ≤ 64 := by decide) : (hAssign dst e).maxConst < Bnd := by
  rw [hAssign_maxConst]; omega

private lemma ig_mc_store {Bnd : ℕ} {a v : HExpr} (h65 : 65 ≤ Bnd)
    (ha : a.maxConst ≤ 64 := by decide) (hv : v.maxConst ≤ 64 := by decide) :
    (hStore a v).maxConst < Bnd := by
  rw [hStore_maxConst]; omega

private lemma ig_mc_ifZero {Bnd : ℕ} {e : HExpr} {s1 s2 : MemStmt} (h65 : 65 ≤ Bnd)
    (h1 : s1.maxConst < Bnd) (h2 : s2.maxConst < Bnd)
    (he : e.maxConst ≤ 64 := by decide) : (hIfZero e s1 s2).maxConst < Bnd := by
  rw [hIfZero_maxConst]; omega

private lemma ig_mc_forRange {Bnd idx bnd : ℕ} {lo hi : HExpr} {s : MemStmt} (h65 : 65 ≤ Bnd)
    (hs : s.maxConst < Bnd) (hlo : lo.maxConst ≤ 64 := by decide)
    (hhi : hi.maxConst ≤ 64 := by decide) :
    (hForRange idx bnd lo hi s).maxConst < Bnd := by
  rw [hForRange_maxConst]; omega

private lemma ig_mc_nop {Bnd : ℕ} (h65 : 65 ≤ Bnd) : MemStmt.nop.maxConst < Bnd := by
  dsimp only [MemStmt.maxConst]; omega

private lemma ig_assign {B w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (hB : B ≤ 2 ^ w)
    (dst : ℕ) {e : HExpr} {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hev : evalHExpr w R A Dc wm e = some val)
    (hrem : hExprCost w e + 24 ≤ rem)
    (hl : igNoLoadB e = true := by decide)
    (hsp : e.depth ≤ 32 := by decide)
    (hv : igVarsInB 32 B e = true := by decide) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst e) wm om rem = some (wm', om, rem') ∧
      rem ≤ rem' + (hExprCost w e + 24) ∧
      (∀ a, wm' a < 2 ^ w) ∧
      wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) := by
  obtain ⟨wm', rem', h1, h2, h3, h4⟩ :=
    evalMemStmt_hAssign hw hsp (ig_varsIn hB hv) hwm (ig_loadsGe hl) hev hrem
  exact ⟨wm', rem', h1, Nat.sub_le_iff_le_add.mp h2,
    (evalMemStmt_props w R A u Dc hw rem _ wm om wm' om rem' h1 hwm).2, h3, h4⟩

private lemma ig_assign_load {B w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (hB : B ≤ 2 ^ w)
    (dst : ℕ) {addrE : HExpr} {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {addr val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (ha : evalHExpr w R A Dc wm addrE = some addr)
    (ha32 : 32 ≤ addr) (hval : wm addr = val)
    (hrem : hExprCost w (eLoad addrE) + 24 ≤ rem)
    (hl : igNoLoadB addrE = true := by decide)
    (hsp : (eLoad addrE).depth ≤ 32 := by decide)
    (hv : igVarsInB 32 B (eLoad addrE) = true := by decide) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eLoad addrE)) wm om rem = some (wm', om, rem') ∧
      rem ≤ rem' + (hExprCost w (eLoad addrE) + 24) ∧
      (∀ a, wm' a < 2 ^ w) ∧
      wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) := by
  obtain ⟨wm', rem', h1, h2, h3, h4⟩ :=
    evalMemStmt_hAssign hw hsp (ig_varsIn hB hv) hwm ⟨ig_loadsGe hl, addr, ha, ha32⟩
      (by rw [evalHExpr_load ha, hval]) hrem
  exact ⟨wm', rem', h1, Nat.sub_le_iff_le_add.mp h2,
    (evalMemStmt_props w R A u Dc hw rem _ wm om wm' om rem' h1 hwm).2, h3, h4⟩

private lemma ig_store {B w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (hB : B ≤ 2 ^ w)
    {addrE valE : HExpr} {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {addr val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w)
    (he1 : evalHExpr w R A Dc wm addrE = some addr)
    (he2 : evalHExpr w R A Dc wm valE = some val)
    (hrem : hExprCost w addrE + hExprCost w valE + 30 ≤ rem)
    (hl1 : igNoLoadB addrE = true := by decide)
    (hl2 : igNoLoadB valE = true := by decide)
    (h1 : addrE.depth ≤ 32 := by decide) (h2 : 1 + valE.depth ≤ 32 := by decide)
    (hv1 : igVarsInB 32 B addrE = true := by decide)
    (hv2 : igVarsInB 32 B valE = true := by decide) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hStore addrE valE) wm om rem = some (wm', om, rem') ∧
      rem ≤ rem' + (hExprCost w addrE + hExprCost w valE + 30) ∧
      (∀ a, wm' a < 2 ^ w) ∧
      wm' addr = val ∧
      (∀ a, 32 ≤ a → a ≠ addr → wm' a = wm a) := by
  obtain ⟨wm', rem', e1, e2, e3, e4⟩ :=
    evalMemStmt_hStore hw h1 h2 (ig_varsIn hB hv1) (ig_varsIn hB hv2) hwm
      (ig_loadsGe hl1) (ig_loadsGe hl2) he1 he2 hrem
  exact ⟨wm', rem', e1, Nat.sub_le_iff_le_add.mp e2,
    (evalMemStmt_props w R A u Dc hw rem _ wm om wm' om rem' e1 hwm).2, e3, e4⟩

private lemma ig_ifZero {B w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (hB : B ≤ 2 ^ w)
    {e : HExpr} (sThen sElse : MemStmt) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hev : evalHExpr w R A Dc wm e = some val)
    (hrem24 : hExprCost w e + 24 ≤ rem)
    (hl : igNoLoadB e = true := by decide)
    (hd : e.depth ≤ 32 := by decide)
    (hv : igVarsInB 32 B e = true := by decide) :
    ∃ wm1 rem1,
      evalMemStmt w R A u Dc (hIfZero e sThen sElse) wm om rem =
        evalMemStmt w R A u Dc (if val = 0 then sThen else sElse) wm1 om rem1 ∧
      rem ≤ rem1 + (hExprCost w e + 24) ∧
      (∀ a, wm1 a < 2 ^ w) ∧
      (∀ a, 32 ≤ a → wm1 a = wm a) := by
  obtain ⟨wm1, rem1, e1, e2, e3, e4⟩ :=
    hRun_hIfZero hw hd (ig_varsIn hB hv) hwm (ig_loadsGe hl) hev hrem24
  exact ⟨wm1, rem1, e1, Nat.sub_le_iff_le_add.mp e2, e3, e4⟩

private lemma ig_nop {w R A u : ℕ} {Dc : ℕ → ℕ} (wm om : ℕ → ℕ) (rem : ℕ) :
    evalMemStmt w R A u Dc .nop wm om rem = some (wm, om, rem) := by
  simp [evalMemStmt]

private lemma ig_filterMap_cons {α β : Type*} (f : α → Option β) (x : α) (xs : List α) :
    (x :: xs).filterMap f = (f x).toList ++ xs.filterMap f := by
  rw [List.filterMap_cons]; cases f x <;> rfl

private lemma ig_site_chain_symm {n ng : ℕ} (c : WireConsumer n ng) :
    ((siteFinEquiv n ng).symm (.chainSite c)).val =
      n + ng + ((consFinEquiv n ng).symm c).val := by
  have h := siteFinEquiv_symm_chain (n := n) ((consFinEquiv n ng).symm c)
  rwa [Equiv.apply_symm_apply] at h

private lemma ig_xor_eq_zero {a b : ℕ} : a ^^^ b = 0 ↔ a = b :=
  ⟨fun h => by
    have := congrArg (· ^^^ b) h
    simpa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] using this,
   fun h => h ▸ Nat.xor_self a⟩

private lemma ig_ifZero_xor01 {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 12 ≤ w)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {v b : ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (hv : wm dvTmp2 = v) (hb : wm dvTmpB = b) (hrem : 160 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (hIfZero (eXor (eV dvTmp2) (eV dvTmpB)) (hAssign dvTmp2 (eC 0)) (hAssign dvTmp2 (eC 1)))
        wm om rem = some (wm', om, rem') ∧
      rem ≤ rem' + 160 ∧
      (∀ a, wm' a < 2 ^ w) ∧
      wm' dvTmp2 = (if v = b then 0 else 1) ∧
      (∀ x, 32 ≤ x → x ≠ dvTmp2 → wm' x = wm x) := by
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  obtain ⟨wt, rt, et, hrt, hwt_lt, frt⟩ :=
    ig_ifZero R A u Dc (by omega) h2_12 (hAssign dvTmp2 (eC 0)) (hAssign dvTmp2 (eC 1))
      om rem hwm (evalHExpr_xor (ig_eV hv) (ig_eV hb)) (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrt
  by_cases hvb : v = b
  · rw [if_pos (ig_xor_eq_zero.mpr hvb)] at et
    rw [if_pos hvb]
    obtain ⟨wb, rb, eb, hrb, hwb_lt, hval, frb⟩ :=
      ig_assign R A u Dc (by omega) h2_12 dvTmp2 om rt hwt_lt (ig_eC (c := 0) (by omega))
        (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hrb
    exact ⟨wb, rb, et.trans eb, by linarith only [hrt, hrb], hwb_lt, hval,
      fun x hx hn => (frb x hx hn).trans (frt x hx)⟩
  · rw [if_neg (fun h => hvb (ig_xor_eq_zero.mp h))] at et
    rw [if_neg hvb]
    obtain ⟨wb, rb, eb, hrb, hwb_lt, hval, frb⟩ :=
      ig_assign R A u Dc (by omega) h2_12 dvTmp2 om rt hwt_lt (ig_eC (c := 1) (by omega))
        (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hrb
    exact ⟨wb, rb, et.trans eb, by linarith only [hrt, hrb], hwb_lt, hval,
      fun x hx hn => (frb x hx hn).trans (frt x hx)⟩

private lemma ig_ifZero_t2_01 {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 12 ≤ w)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {v : ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (hv : wm dvTmp2 = v) (hrem : 100 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (hIfZero (eV dvTmp2) (hAssign dvTmp2 (eC 0)) (hAssign dvTmp2 (eC 1)))
        wm om rem = some (wm', om, rem') ∧
      rem ≤ rem' + 100 ∧
      (∀ a, wm' a < 2 ^ w) ∧
      wm' dvTmp2 = (if v = 0 then 0 else 1) ∧
      (∀ x, 32 ≤ x → x ≠ dvTmp2 → wm' x = wm x) := by
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  obtain ⟨wt, rt, et, hrt, hwt_lt, frt⟩ :=
    ig_ifZero R A u Dc (by omega) h2_12 (hAssign dvTmp2 (eC 0)) (hAssign dvTmp2 (eC 1))
      om rem hwm (ig_eV hv) (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrt
  by_cases hz : v = 0
  · rw [if_pos hz] at et ⊢
    obtain ⟨wb, rb, eb, hrb, hwb_lt, hval, frb⟩ :=
      ig_assign R A u Dc (by omega) h2_12 dvTmp2 om rt hwt_lt (ig_eC (c := 0) (by omega))
        (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hrb
    exact ⟨wb, rb, et.trans eb, by linarith only [hrt, hrb], hwb_lt, hval,
      fun x hx hn => (frb x hx hn).trans (frt x hx)⟩
  · rw [if_neg hz] at et ⊢
    obtain ⟨wb, rb, eb, hrb, hwb_lt, hval, frb⟩ :=
      ig_assign R A u Dc (by omega) h2_12 dvTmp2 om rt hwt_lt (ig_eC (c := 1) (by omega))
        (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hrb
    exact ⟨wb, rb, et.trans eb, by linarith only [hrt, hrb], hwb_lt, hval,
      fun x hx hn => (frb x hx hn).trans (frt x hx)⟩

private lemma ig_ci_frame {n eBeta eHigh eu w A L : ℕ} {hL : 1 ≤ L}
    {hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n}
    {C : ModelTransfer.B2Circuit n} {hp0 bnd : ℕ} {wm wm' : ℕ → ℕ} {cl : List ℕ}
    (hCI : CircuitInfoMemOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C hp0 wm) (h300 : 300 ≤ hp0)
    (hCI_lt : wm dvTermSPtr + 2 * (n + 3 * C.numGates + 2) ≤ bnd)
    (hfr : ∀ x, 32 ≤ x → x ∉ cl → x < bnd → wm' x = wm x)
    (hcl300 : ∀ y ∈ cl, y < 300 := by decide)
    (hdisj : ∀ y ∈ [dvHeap, dvWUCnt, dvArcPtr, dvTermSPtr, dvWUMaskPtr, dvWUOffPtr,
      dvJobOutPtr, dvTermBase], y ∉ cl := by decide) :
    CircuitInfoMemOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C hp0 wm' ∧
      wm' dvTermSPtr + 2 * (n + 3 * C.numGates + 2) ≤ bnd := by
  have hwu300 : 300 ≤ wm dvWUCnt := le_trans h300 hCI.hpLo_le
  have hbnd300 : 300 ≤ bnd := by
    have := hCI.wuCnt_ptr; have := hCI.arc_ptr; omega
  have hsc : ∀ s, 32 ≤ s → s < 300 → s ∉ cl → wm' s = wm s :=
    fun s h1 h2 hn => hfr s h1 hn (by omega)
  have htsp : wm' dvTermSPtr = wm dvTermSPtr :=
    hsc dvTermSPtr (by decide) (by decide) (hdisj _ (by decide))
  refine ⟨circuitInfoMemOK_frame hCI
    (by rw [hsc dvHeap (by decide) (by decide) (hdisj _ (by decide))])
    ⟨hsc dvWUCnt (by decide) (by decide) (hdisj _ (by decide)),
     hsc dvArcPtr (by decide) (by decide) (hdisj _ (by decide)),
     htsp,
     hsc dvWUMaskPtr (by decide) (by decide) (hdisj _ (by decide)),
     hsc dvWUOffPtr (by decide) (by decide) (hdisj _ (by decide)),
     hsc dvJobOutPtr (by decide) (by decide) (hdisj _ (by decide)),
     hsc dvTermBase (by decide) (by decide) (hdisj _ (by decide))⟩
    (fun x hx1 hx2 => hfr x (by omega) (ig_not_mem hcl300 (by omega)) (by omega)),
    by rw [htsp]; exact hCI_lt⟩

/-- Write `(dvAux0, dvAux1) -> (dvAux2, dvAux3)` with displacement `dvAux4` into `dvCurGraph`
for both the outgoing slots (`+0..+2`) and incoming slots (`+3..+5`). Uses only `dvTmpC`. -/
def hWriteGraphArc : MemStmt :=
  mSeqList [
    hAssign dvTmpC (eAdd (eV dvCurGraph) (eMul (eC 6) (eAdd (eMul (eC 64) (eV dvAux0))
      (eV dvAux1)))),
    hStore (eV dvTmpC) (eV dvAux2),
    hStore (eAdd (eV dvTmpC) (eC 1)) (eV dvAux3),
    hStore (eAdd (eV dvTmpC) (eC 2)) (eV dvAux4),
    hAssign dvTmpC (eAdd (eV dvCurGraph) (eMul (eC 6) (eAdd (eMul (eC 64) (eV dvAux2))
      (eV dvAux3)))),
    hStore (eAdd (eV dvTmpC) (eC 3)) (eV dvAux0),
    hStore (eAdd (eV dvTmpC) (eC 4)) (eV dvAux1),
    hStore (eAdd (eV dvTmpC) (eC 5)) (eV dvAux4)
  ]

/-- Write both side `0` (`displE`) and side `1` (`0`) of a site-to-site base arc. -/
def hWriteGraphMirrorPair (sSrcE outHE sDstE inHE displE : HExpr) : MemStmt :=
  mSeqList [
    hAssign dvAux0 (eMul (eC 2) sSrcE),
    hAssign dvAux1 outHE,
    hAssign dvAux2 (eMul (eC 2) sDstE),
    hAssign dvAux3 inHE,
    hAssign dvAux4 displE,
    hWriteGraphArc,
    hAssign dvAux0 (eAdd (eV dvAux0) (eC 1)),
    hAssign dvAux2 (eAdd (eV dvAux2) (eC 1)),
    hAssign dvAux4 (eC 0),
    hWriteGraphArc
  ]

/-- Emit all `64` outgoing (and matching incoming) base arcs for site `dvI`. -/
def hFillInitSite : MemStmt :=
  mSeqList [
    hAssign dvTmpE (eC 0),
    hAssign dvTmpF (eLoad (eAdd (eV dvTermSPtr) (eV dvI))),
    hIfZero (eUlt (eV dvI) (eV dvN))
      (hIfZero (eUlt (eV dvI) (eV dvTmpA))
        (hIfZero (eUlt (eV dvI) (eAdd (eV dvTmpA) (eV dvTmpB)))
          (mSeqList [
            hAssign dvTmpD (eSub (eV dvTmpB) (eC 1)),
            hAssign dvTmp2 (eLoad (eAdd (eAdd (eV dvArcPtr) (eMul (eC 3) (eV dvTmpB)))
              (eV dvTmpD))),
            hIfZero (eXor (eV dvTmp2) (eV dvTmpB)) (hAssign dvTmp2 (eC 0))
              (hAssign dvTmp2 (eC 1)),
            hAssign dvTmpD (eLoad (eAdd (eAdd (eV dvTermSPtr) (eV dvTermBase))
              (eSub (eV dvI) (eC 1)))),
            hWriteGraphMirrorPair (eV dvI) (eV dvTmpF) (eSub (eV dvI) (eC 1))
              (eAdd (eV dvTmpD) (eV dvTmp2)) (eC 0),
            hAssign dvTmpF (eAdd (eV dvTmpF) (eC 1))
          ])
          (mSeqList [
            hAssign dvTmpD (eSub (eV dvI) (eV dvTmpA)),
            hAssign dvTmp2 (eLoad (eAdd (eAdd (eV dvArcPtr) (eV dvTmpB)) (eV dvTmpD))),
            hIfZero (eV dvTmp2)
              (hAssign dvTmp2 (eLoad (eAdd (eV dvArcPtr) (eV dvTmpD))))
              (mSeqList [
                hAssign dvTmp2 (eLoad (eAdd (eAdd (eV dvArcPtr) (eMul (eC 2) (eV dvTmpB)))
                  (eV dvTmpD))),
                hAssign dvTmp2 (eAdd (eV dvTmpA) (eV dvTmp2))
              ]),
            hAssign dvTmp3 (eLoad (eAdd (eAdd (eV dvTermSPtr) (eV dvTermBase)) (eV dvTmp2))),
            hWriteGraphMirrorPair (eV dvI) (eV dvTmpF) (eV dvTmp2) (eV dvTmp3) (eC 0),
            hAssign dvTmpF (eAdd (eV dvTmpF) (eC 1)),
            hAssign dvTmp2 (eLoad (eAdd (eAdd (eV dvArcPtr) (eMul (eC 3) (eV dvTmpB)))
              (eV dvTmpD))),
            hIfZero (eXor (eV dvTmp2) (eV dvTmpB)) .nop (mSeqList [
              hWriteGraphMirrorPair (eV dvI) (eV dvTmpE) (eAdd (eV dvTmpA) (eV dvTmp2))
                (eC 0) (eC 0),
              hAssign dvTmpE (eAdd (eV dvTmpE) (eC 1))
            ]),
            hIfZero (eUlt (eV dvTmpD) (eV dvNumGates))
              (hIfZero (eUlt (eV dvTmpD) (eMul (eC 2) (eV dvNumGates)))
                (mSeqList [
                  hAssign dvTmp2 (eSub (eV dvTermBase) (eC 1)),
                  hAssign dvTmp3 (eC 0)
                ])
                (mSeqList [
                  hAssign dvTmp2 (eAdd (eV dvN) (eSub (eV dvTmpD) (eV dvNumGates))),
                  hAssign dvTmp3 (eC 1)
                ]))
              (mSeqList [
                hAssign dvTmp2 (eAdd (eV dvN) (eV dvTmpD)),
                hAssign dvTmp3 (eC 0)
              ]),
            hWriteGraphMirrorPair (eV dvI) (eV dvTmpE) (eV dvTmp2) (eV dvTmp3) (eC 0),
            hAssign dvTmpE (eAdd (eV dvTmpE) (eC 1))
          ]))
        (mSeqList [
          hAssign dvTmp2 (eLoad (eAdd (eV dvWUCnt) (eV dvI))),
          hIfZero (eV dvTmp2) .nop (mSeqList [
            hAssign dvTmpD (eLoad (eAdd (eAdd (eV dvWUCnt) (eV dvTmpA)) (eV dvI))),
            hWriteGraphMirrorPair (eV dvI) (eV dvTmpE) (eAdd (eV dvTmpA) (eV dvTmpD))
              (eC 0) (eC 0),
            hAssign dvTmpE (eAdd (eV dvTmpE) (eC 1))
          ]),
          hAssign dvTmpD (eSub (eV dvI) (eV dvN)),
          hAssign dvTmp2 (eLoad (eAdd (eAdd (eV dvArcPtr) (eMul (eC 3) (eV dvTmpB)))
            (eV dvTmpD))),
          hIfZero (eXor (eV dvTmp2) (eV dvTmpB)) (hAssign dvTmp2 (eC 0))
            (hAssign dvTmp2 (eC 1)),
          hAssign dvTmp3 (eLoad (eAdd (eAdd (eV dvTermSPtr) (eV dvTermBase))
            (eAdd (eV dvI) (eV dvNumGates)))),
          hWriteGraphMirrorPair (eV dvI) (eV dvTmpF) (eAdd (eV dvI) (eV dvNumGates))
            (eAdd (eV dvTmp3) (eV dvTmp2)) (eC 0),
          hAssign dvTmpF (eAdd (eV dvTmpF) (eC 1)),
          hAssign dvTmpD (eAdd (eSub (eV dvI) (eV dvN)) (eV dvNumGates)),
          hAssign dvTmp2 (eLoad (eAdd (eAdd (eV dvArcPtr) (eMul (eC 3) (eV dvTmpB)))
            (eV dvTmpD))),
          hIfZero (eXor (eV dvTmp2) (eV dvTmpB)) (hAssign dvTmp2 (eC 0))
            (hAssign dvTmp2 (eC 1)),
          hAssign dvTmp3 (eLoad (eAdd (eAdd (eV dvTermSPtr) (eV dvTermBase))
            (eAdd (eV dvI) (eMul (eC 2) (eV dvNumGates))))),
          hWriteGraphMirrorPair (eV dvI) (eV dvTmpF)
            (eAdd (eV dvI) (eMul (eC 2) (eV dvNumGates))) (eAdd (eV dvTmp3) (eV dvTmp2)) (eC 0),
          hAssign dvTmpF (eAdd (eV dvTmpF) (eC 1))
        ]))
      (mSeqList [
        hAssign dvTmp2 (eLoad (eAdd (eV dvWUCnt) (eV dvI))),
        hIfZero (eV dvTmp2) .nop (mSeqList [
          hAssign dvTmpD (eLoad (eAdd (eAdd (eV dvWUCnt) (eV dvTmpA)) (eV dvI))),
          hWriteGraphMirrorPair (eV dvI) (eV dvTmpE) (eAdd (eV dvTmpA) (eV dvTmpD))
            (eC 0) (eC 0),
          hAssign dvTmpE (eAdd (eV dvTmpE) (eC 1))
        ]),
        hAssign dvTmp1 (eV dvI),
        hDecodeTracePin,
        hIfZero (eMod (eV dvP3) (eC 2))
          (hIfZero (eV dvP3) .nop (mSeqList [
            hAssign dvTmp2 (eLoad (eAdd (eV dvWUCnt) (eV dvP0))),
            hIfZero (eV dvTmp2) (hAssign dvTmp2 (eC 0)) (hAssign dvTmp2 (eC 1)),
            hAssign dvTmp3 (eLoad (eAdd (eAdd (eV dvTermSPtr) (eV dvTermBase)) (eV dvP0))),
            hWriteGraphMirrorPair (eV dvI) (eV dvTmpF) (eV dvP0) (eAdd (eV dvTmp3) (eV dvTmp2))
              (eC 0),
            hAssign dvTmpF (eAdd (eV dvTmpF) (eC 1))
          ]))
          (mSeqList [
            hWriteGraphMirrorPair (eV dvI) (eV dvTmpE) (eV dvP0) (eC 0) (eV dvP1),
            hAssign dvTmpE (eAdd (eV dvTmpE) (eC 1))
          ])
      ]),
    hForRange dvJ dvJBnd (eV dvTmpF) (eC 64) (mSeqList [
      hAssign dvAux0 (eMul (eC 2) (eV dvI)),
      hAssign dvAux1 (eV dvJ),
      hAssign dvAux2 (eAdd (eMul (eC 2) (eV dvI)) (eC 1)),
      hAssign dvAux3 (eV dvJ),
      hAssign dvAux4 (eC 0),
      hWriteGraphArc,
      hAssign dvAux0 (eAdd (eMul (eC 2) (eV dvI)) (eC 1)),
      hAssign dvAux2 (eMul (eC 2) (eV dvI)),
      hWriteGraphArc
    ])
  ]

/-- Build the initial `64`-regular base graph in `workMem` at `dvCurGraph`. -/
def hFillInitGraph : MemStmt :=
  mSeqList [
    hAssign dvCurNX (eMul (eC 2) (eV dvTermBase)),
    hAssign dvCurD (eC 64),
    hAssign dvCurL (eV dvWUOffPtr),
    hAssign dvCurNumPos (eMul (eV dvCurNX) (eV dvJobOutPtr)),
    hAssign dvCurGraph (eV dvHeap),
    hAssign dvHeap (eAdd (eV dvHeap) (eMul (eC 6) (eMul (eC 64) (eV dvCurNX)))),
    hAssign dvTmpA (eAdd (eV dvN) (eV dvNumGates)),
    hAssign dvTmpB (eAdd (eMul (eC 2) (eV dvNumGates)) (eC 1)),
    hForRange dvI dvIBnd (eC 0) (eV dvTermBase) hFillInitSite
  ]

/-- Fill `dvCurWidths` for `pairedInitWidthsWith`. -/
def hFillInitWidths : MemStmt :=
  mSeqList [
    hAssign dvCurWidths (eV dvHeap),
    hAssign dvHeap (eAdd (eV dvHeap) (eMul (eC 64) (eV dvCurNumPos))),
    hForRange dvI dvIBnd (eC 0) (eV dvCurNX) (mSeqList [
      hIfZero (eMod (eV dvI) (eC 2))
        (hAssign dvTmpD (eLoad (eAdd (eV dvTermSPtr) (eDiv (eV dvI) (eC 2)))))
        (hAssign dvTmpD (eC 0)),
      hForRange dvJ dvJBnd (eC 0) (eV dvJobOutPtr) (mSeqList [
        hAssign dvTmpC (eAdd (eV dvCurWidths) (eMul (eC 64)
          (eAdd (eMul (eV dvI) (eV dvJobOutPtr)) (eV dvJ)))),
        hForRange dvE dvEBnd (eC 0) (eC 64) (
          hIfZero (eUlt (eV dvE) (eV dvTmpD))
            (hStore (eAdd (eV dvTmpC) (eV dvE)) (eC 0))
            (hStore (eAdd (eV dvTmpC) (eV dvE)) (eV dvB0))
        )
      ])
    ])
  ]

def fillInitGraphCost (n numGates w : ℕ) : ℕ :=
  (n + 3 * numGates + 2) * (decodeTraceCost w + 60000 * w + 400000) + 2000 * w + 4000

def fillInitWidthsCost (n numGates twoPowEHigh w : ℕ) : ℕ :=
  (n + 3 * numGates + 2) * 2 * (twoPowEHigh * (64 * 500 + 800 * w + 1500) + 500 * w + 1500) +
    600 * w + 1000

lemma hWriteGraphArc_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h260 : 260 ≤ 2 ^ w) :
    hWriteGraphArc.AllSlotsLt (2 ^ w) := by
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ig_assign_slots h32 h260
  · exact ig_store_slots h32 h260
  · exact ig_store_slots h32 h260
  · exact ig_store_slots h32 h260
  · exact ig_assign_slots h32 h260
  · exact ig_store_slots h32 h260
  · exact ig_store_slots h32 h260
  · exact ig_store_slots h32 h260

lemma hWriteGraphMirrorPair_allSlotsLt (w : ℕ) (sSrcE outHE sDstE inHE displE : HExpr)
    (h32 : 32 ≤ 2 ^ w) (h260 : 260 ≤ 2 ^ w)
    (hd : max sSrcE.depth (max outHE.depth (max sDstE.depth
      (max inHE.depth displE.depth))) ≤ 28)
    (hv : sSrcE.VarsIn 32 (2 ^ w) ∧ outHE.VarsIn 32 (2 ^ w) ∧ sDstE.VarsIn 32 (2 ^ w) ∧
      inHE.VarsIn 32 (2 ^ w) ∧ displE.VarsIn 32 (2 ^ w)) :
    (hWriteGraphMirrorPair sSrcE outHE sDstE inHE displE).AllSlotsLt (2 ^ w) := by
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hAssign_allSlotsLt w dvAux0 _ (by dsimp [dvAux0]; omega) h32
      (by dsimp only [HExpr.depth]; omega) ⟨trivial, hv.1⟩
  · exact hAssign_allSlotsLt w dvAux1 _ (by dsimp [dvAux1]; omega) h32 (by omega) hv.2.1
  · exact hAssign_allSlotsLt w dvAux2 _ (by dsimp [dvAux2]; omega) h32
      (by dsimp only [HExpr.depth]; omega) ⟨trivial, hv.2.2.1⟩
  · exact hAssign_allSlotsLt w dvAux3 _ (by dsimp [dvAux3]; omega) h32 (by omega) hv.2.2.2.1
  · exact hAssign_allSlotsLt w dvAux4 _ (by dsimp [dvAux4]; omega) h32 (by omega) hv.2.2.2.2
  · exact hWriteGraphArc_allSlotsLt w h32 h260
  · exact ig_assign_slots h32 h260
  · exact ig_assign_slots h32 h260
  · exact ig_assign_slots h32 h260
  · exact hWriteGraphArc_allSlotsLt w h32 h260

private lemma ig_mp_slots {w : ℕ} {a b c d e : HExpr} (h32 : 32 ≤ 2 ^ w) (h270 : 270 ≤ 2 ^ w)
    (hd : max a.depth (max b.depth (max c.depth (max d.depth e.depth))) ≤ 28 := by decide)
    (ha : igVarsInB 32 270 a = true := by decide)
    (hb : igVarsInB 32 270 b = true := by decide)
    (hc : igVarsInB 32 270 c = true := by decide)
    (hdv : igVarsInB 32 270 d = true := by decide)
    (he : igVarsInB 32 270 e = true := by decide) :
    (hWriteGraphMirrorPair a b c d e).AllSlotsLt (2 ^ w) :=
  hWriteGraphMirrorPair_allSlotsLt w a b c d e h32 (by omega) hd
    ⟨ig_varsIn h270 ha, ig_varsIn h270 hb, ig_varsIn h270 hc,
      ig_varsIn h270 hdv, ig_varsIn h270 he⟩

private lemma ig_srcIf_slots {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h270 : 270 ≤ 2 ^ w) :
    (hIfZero (eV dvTmp2) .nop (mSeqList [
      hAssign dvTmpD (eLoad (eAdd (eAdd (eV dvWUCnt) (eV dvTmpA)) (eV dvI))),
      hWriteGraphMirrorPair (eV dvI) (eV dvTmpE) (eAdd (eV dvTmpA) (eV dvTmpD)) (eC 0) (eC 0),
      hAssign dvTmpE (eAdd (eV dvTmpE) (eC 1)) ])).AllSlotsLt (2 ^ w) := by
  refine ig_ifZero_slots h32 h270 trivial (hAllSlotsLt_mSeqList _ fun v hv => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact ig_assign_slots h32 h270
  · exact ig_mp_slots h32 h270
  · exact ig_assign_slots h32 h270

lemma hFillInitSite_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h270 : 270 ≤ 2 ^ w) :
    hFillInitSite.AllSlotsLt (2 ^ w) := by
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact ig_assign_slots h32 h270
  · exact ig_assign_slots h32 h270
  · refine ig_ifZero_slots h32 h270
      (ig_ifZero_slots h32 h270 (ig_ifZero_slots h32 h270 ?_ ?_) ?_) ?_
    · refine hAllSlotsLt_mSeqList _ fun u hu => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ig_assign_slots h32 h270
      · exact ig_assign_slots h32 h270
      · exact ig_ifZero_slots h32 h270 (ig_assign_slots h32 h270) (ig_assign_slots h32 h270)
      · exact ig_assign_slots h32 h270
      · exact ig_mp_slots h32 h270
      · exact ig_assign_slots h32 h270
    · refine hAllSlotsLt_mSeqList _ fun u hu => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ig_assign_slots h32 h270
      · exact ig_assign_slots h32 h270
      · refine ig_ifZero_slots h32 h270 (ig_assign_slots h32 h270)
          (hAllSlotsLt_mSeqList _ fun v hv => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl <;> exact ig_assign_slots h32 h270
      · exact ig_assign_slots h32 h270
      · exact ig_mp_slots h32 h270
      · exact ig_assign_slots h32 h270
      · exact ig_assign_slots h32 h270
      · refine ig_ifZero_slots h32 h270 trivial (hAllSlotsLt_mSeqList _ fun v hv => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact ig_mp_slots h32 h270
        · exact ig_assign_slots h32 h270
      · refine ig_ifZero_slots h32 h270 (ig_ifZero_slots h32 h270 ?_ ?_) ?_ <;>
          (refine hAllSlotsLt_mSeqList _ fun v hv => ?_
           simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
           rcases hv with rfl | rfl <;> exact ig_assign_slots h32 h270)
      · exact ig_mp_slots h32 h270
      · exact ig_assign_slots h32 h270
    · refine hAllSlotsLt_mSeqList _ fun u hu => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl
      · exact ig_assign_slots h32 h270
      · exact ig_srcIf_slots h32 h270
      · exact ig_assign_slots h32 h270
      · exact ig_assign_slots h32 h270
      · exact ig_ifZero_slots h32 h270 (ig_assign_slots h32 h270) (ig_assign_slots h32 h270)
      · exact ig_assign_slots h32 h270
      · exact ig_mp_slots h32 h270
      · exact ig_assign_slots h32 h270
      · exact ig_assign_slots h32 h270
      · exact ig_assign_slots h32 h270
      · exact ig_ifZero_slots h32 h270 (ig_assign_slots h32 h270) (ig_assign_slots h32 h270)
      · exact ig_assign_slots h32 h270
      · exact ig_mp_slots h32 h270
      · exact ig_assign_slots h32 h270
    · refine hAllSlotsLt_mSeqList _ fun u hu => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl
      · exact ig_assign_slots h32 h270
      · exact ig_srcIf_slots h32 h270
      · exact ig_assign_slots h32 h270
      · exact hDecodeTracePin_allSlotsLt w h32 h270
      · refine ig_ifZero_slots h32 h270 (ig_ifZero_slots h32 h270 trivial ?_) ?_
        · refine hAllSlotsLt_mSeqList _ fun v hv => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl
          · exact ig_assign_slots h32 h270
          · exact ig_ifZero_slots h32 h270 (ig_assign_slots h32 h270) (ig_assign_slots h32 h270)
          · exact ig_assign_slots h32 h270
          · exact ig_mp_slots h32 h270
          · exact ig_assign_slots h32 h270
        · refine hAllSlotsLt_mSeqList _ fun v hv => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · exact ig_mp_slots h32 h270
          · exact ig_assign_slots h32 h270
  · refine ig_forRange_slots h32 h270 (hAllSlotsLt_mSeqList _ fun u hu => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ig_assign_slots h32 h270
    · exact ig_assign_slots h32 h270
    · exact ig_assign_slots h32 h270
    · exact ig_assign_slots h32 h270
    · exact ig_assign_slots h32 h270
    · exact hWriteGraphArc_allSlotsLt w h32 (by omega)
    · exact ig_assign_slots h32 h270
    · exact ig_assign_slots h32 h270
    · exact hWriteGraphArc_allSlotsLt w h32 (by omega)

lemma hFillInitGraph_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h270 : 270 ≤ 2 ^ w) :
    hFillInitGraph.AllSlotsLt (2 ^ w) := by
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ig_assign_slots h32 h270
  · exact ig_assign_slots h32 h270
  · exact ig_assign_slots h32 h270
  · exact ig_assign_slots h32 h270
  · exact ig_assign_slots h32 h270
  · exact ig_assign_slots h32 h270
  · exact ig_assign_slots h32 h270
  · exact ig_assign_slots h32 h270
  · exact ig_forRange_slots h32 h270 (hFillInitSite_allSlotsLt w h32 h270)

lemma hFillInitWidths_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h270 : 270 ≤ 2 ^ w) :
    hFillInitWidths.AllSlotsLt (2 ^ w) := by
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact ig_assign_slots h32 h270
  · exact ig_assign_slots h32 h270
  · refine ig_forRange_slots h32 h270 (hAllSlotsLt_mSeqList _ fun u hu => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact ig_ifZero_slots h32 h270 (ig_assign_slots h32 h270) (ig_assign_slots h32 h270)
    · refine ig_forRange_slots h32 h270 (hAllSlotsLt_mSeqList _ fun v hv => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact ig_assign_slots h32 h270
      · exact ig_forRange_slots h32 h270
          (ig_ifZero_slots h32 h270 (ig_store_slots h32 h270) (ig_store_slots h32 h270))

lemma hWriteGraphArc_maxConst {Bnd : ℕ} (h65 : 65 ≤ Bnd) :
    hWriteGraphArc.maxConst < Bnd := by
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ig_mc_assign h65
  · exact ig_mc_store h65
  · exact ig_mc_store h65
  · exact ig_mc_store h65
  · exact ig_mc_assign h65
  · exact ig_mc_store h65
  · exact ig_mc_store h65
  · exact ig_mc_store h65

lemma hWriteGraphMirrorPair_maxConst {Bnd : ℕ} (h65 : 65 ≤ Bnd)
    {sSrcE outHE sDstE inHE displE : HExpr}
    (hs : max sSrcE.maxConst (max outHE.maxConst (max sDstE.maxConst
      (max inHE.maxConst displE.maxConst))) < Bnd) :
    (hWriteGraphMirrorPair sSrcE outHE sDstE inHE displE).maxConst < Bnd := by
  refine mSeqList_maxConst_lt _ (by omega) fun s hm => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [hAssign_maxConst, HExpr.maxConst]; omega
  · rw [hAssign_maxConst]; omega
  · simp only [hAssign_maxConst, HExpr.maxConst]; omega
  · rw [hAssign_maxConst]; omega
  · rw [hAssign_maxConst]; omega
  · exact hWriteGraphArc_maxConst h65
  · exact ig_mc_assign h65
  · exact ig_mc_assign h65
  · exact ig_mc_assign h65
  · exact hWriteGraphArc_maxConst h65

private lemma ig_mc_mp {Bnd : ℕ} {a b c d e : HExpr} (h65 : 65 ≤ Bnd)
    (h : max a.maxConst (max b.maxConst (max c.maxConst
      (max d.maxConst e.maxConst))) ≤ 64 := by decide) :
    (hWriteGraphMirrorPair a b c d e).maxConst < Bnd :=
  hWriteGraphMirrorPair_maxConst h65 (by omega)

private lemma ig_srcIf_mc {Bnd : ℕ} (h65 : 65 ≤ Bnd) :
    (hIfZero (eV dvTmp2) .nop (mSeqList [
      hAssign dvTmpD (eLoad (eAdd (eAdd (eV dvWUCnt) (eV dvTmpA)) (eV dvI))),
      hWriteGraphMirrorPair (eV dvI) (eV dvTmpE) (eAdd (eV dvTmpA) (eV dvTmpD)) (eC 0) (eC 0),
      hAssign dvTmpE (eAdd (eV dvTmpE) (eC 1)) ])).maxConst < Bnd := by
  refine ig_mc_ifZero h65 (ig_mc_nop h65) (mSeqList_maxConst_lt _ (by omega) fun v hv => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact ig_mc_assign h65
  · exact ig_mc_mp h65
  · exact ig_mc_assign h65

private lemma hFillInitSite_maxConst {Bnd : ℕ} (h65 : 65 ≤ Bnd) :
    hFillInitSite.maxConst < Bnd := by
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact ig_mc_assign h65
  · exact ig_mc_assign h65
  · refine ig_mc_ifZero h65 (ig_mc_ifZero h65 (ig_mc_ifZero h65 ?_ ?_) ?_) ?_
    · refine mSeqList_maxConst_lt _ (by omega) fun u hu => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ig_mc_assign h65
      · exact ig_mc_assign h65
      · exact ig_mc_ifZero h65 (ig_mc_assign h65) (ig_mc_assign h65)
      · exact ig_mc_assign h65
      · exact ig_mc_mp h65
      · exact ig_mc_assign h65
    · refine mSeqList_maxConst_lt _ (by omega) fun u hu => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ig_mc_assign h65
      · exact ig_mc_assign h65
      · refine ig_mc_ifZero h65 (ig_mc_assign h65)
          (mSeqList_maxConst_lt _ (by omega) fun v hv => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl <;> exact ig_mc_assign h65
      · exact ig_mc_assign h65
      · exact ig_mc_mp h65
      · exact ig_mc_assign h65
      · exact ig_mc_assign h65
      · refine ig_mc_ifZero h65 (ig_mc_nop h65)
          (mSeqList_maxConst_lt _ (by omega) fun v hv => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact ig_mc_mp h65
        · exact ig_mc_assign h65
      · refine ig_mc_ifZero h65 (ig_mc_ifZero h65 ?_ ?_) ?_ <;>
          (refine mSeqList_maxConst_lt _ (by omega) fun v hv => ?_
           simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
           rcases hv with rfl | rfl <;> exact ig_mc_assign h65)
      · exact ig_mc_mp h65
      · exact ig_mc_assign h65
    · refine mSeqList_maxConst_lt _ (by omega) fun u hu => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl
      · exact ig_mc_assign h65
      · exact ig_srcIf_mc h65
      · exact ig_mc_assign h65
      · exact ig_mc_assign h65
      · exact ig_mc_ifZero h65 (ig_mc_assign h65) (ig_mc_assign h65)
      · exact ig_mc_assign h65
      · exact ig_mc_mp h65
      · exact ig_mc_assign h65
      · exact ig_mc_assign h65
      · exact ig_mc_assign h65
      · exact ig_mc_ifZero h65 (ig_mc_assign h65) (ig_mc_assign h65)
      · exact ig_mc_assign h65
      · exact ig_mc_mp h65
      · exact ig_mc_assign h65
    · refine mSeqList_maxConst_lt _ (by omega) fun u hu => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl
      · exact ig_mc_assign h65
      · exact ig_srcIf_mc h65
      · exact ig_mc_assign h65
      · exact hDecodeTracePin_maxConst (by omega)
      · refine ig_mc_ifZero h65 (ig_mc_ifZero h65 (ig_mc_nop h65) ?_) ?_
        · refine mSeqList_maxConst_lt _ (by omega) fun v hv => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl
          · exact ig_mc_assign h65
          · exact ig_mc_ifZero h65 (ig_mc_assign h65) (ig_mc_assign h65)
          · exact ig_mc_assign h65
          · exact ig_mc_mp h65
          · exact ig_mc_assign h65
        · refine mSeqList_maxConst_lt _ (by omega) fun v hv => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · exact ig_mc_mp h65
          · exact ig_mc_assign h65
  · refine ig_mc_forRange h65 (mSeqList_maxConst_lt _ (by omega) fun u hu => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ig_mc_assign h65
    · exact ig_mc_assign h65
    · exact ig_mc_assign h65
    · exact ig_mc_assign h65
    · exact ig_mc_assign h65
    · exact hWriteGraphArc_maxConst h65
    · exact ig_mc_assign h65
    · exact ig_mc_assign h65
    · exact hWriteGraphArc_maxConst h65

lemma hFillInitGraph_maxConst {Bnd : ℕ} (h65 : 65 ≤ Bnd) :
    hFillInitGraph.maxConst < Bnd := by
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ig_mc_assign h65
  · exact ig_mc_assign h65
  · exact ig_mc_assign h65
  · exact ig_mc_assign h65
  · exact ig_mc_assign h65
  · exact ig_mc_assign h65
  · exact ig_mc_assign h65
  · exact ig_mc_assign h65
  · exact ig_mc_forRange h65 (hFillInitSite_maxConst h65)

lemma hFillInitWidths_maxConst {Bnd : ℕ} (h65 : 65 ≤ Bnd) :
    hFillInitWidths.maxConst < Bnd := by
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact ig_mc_assign h65
  · exact ig_mc_assign h65
  · refine ig_mc_forRange h65 (mSeqList_maxConst_lt _ (by omega) fun u hu => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact ig_mc_ifZero h65 (ig_mc_assign h65) (ig_mc_assign h65)
    · refine ig_mc_forRange h65 (mSeqList_maxConst_lt _ (by omega) fun v hv => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact ig_mc_assign h65
      · exact ig_mc_forRange h65 (ig_mc_ifZero h65 (ig_mc_store h65) (ig_mc_store h65))

lemma hWriteGraphArc_noStoreOut : hWriteGraphArc.NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hAssign_noStoreOut _ _
  · exact hStore_noStoreOut _ _
  · exact hStore_noStoreOut _ _
  · exact hStore_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hStore_noStoreOut _ _
  · exact hStore_noStoreOut _ _
  · exact hStore_noStoreOut _ _

lemma hWriteGraphMirrorPair_noStoreOut (a b c d e : HExpr) :
    (hWriteGraphMirrorPair a b c d e).NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hWriteGraphArc_noStoreOut
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hWriteGraphArc_noStoreOut

private lemma ig_srcIf_nso :
    (hIfZero (eV dvTmp2) .nop (mSeqList [
      hAssign dvTmpD (eLoad (eAdd (eAdd (eV dvWUCnt) (eV dvTmpA)) (eV dvI))),
      hWriteGraphMirrorPair (eV dvI) (eV dvTmpE) (eAdd (eV dvTmpA) (eV dvTmpD)) (eC 0) (eC 0),
      hAssign dvTmpE (eAdd (eV dvTmpE) (eC 1)) ])).NoStoreOut = true := by
  refine hIfZero_noStoreOut _ rfl (MemStmt.noStoreOut_mSeqList _ fun v hv => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact hAssign_noStoreOut _ _
  · exact hWriteGraphMirrorPair_noStoreOut _ _ _ _ _
  · exact hAssign_noStoreOut _ _

private lemma ig_bridgeBody_nso :
    (mSeqList [
      hAssign dvAux0 (eMul (eC 2) (eV dvI)),
      hAssign dvAux1 (eV dvJ),
      hAssign dvAux2 (eAdd (eMul (eC 2) (eV dvI)) (eC 1)),
      hAssign dvAux3 (eV dvJ),
      hAssign dvAux4 (eC 0),
      hWriteGraphArc,
      hAssign dvAux0 (eAdd (eMul (eC 2) (eV dvI)) (eC 1)),
      hAssign dvAux2 (eMul (eC 2) (eV dvI)),
      hWriteGraphArc ]).NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun u hu => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hWriteGraphArc_noStoreOut
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hWriteGraphArc_noStoreOut

lemma hFillInitSite_noStoreOut : hFillInitSite.NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · refine hIfZero_noStoreOut _ (hIfZero_noStoreOut _ (hIfZero_noStoreOut _ ?_ ?_) ?_) ?_
    · refine MemStmt.noStoreOut_mSeqList _ fun u hu => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hAssign_noStoreOut _ _
      · exact hAssign_noStoreOut _ _
      · exact hIfZero_noStoreOut _ (hAssign_noStoreOut _ _) (hAssign_noStoreOut _ _)
      · exact hAssign_noStoreOut _ _
      · exact hWriteGraphMirrorPair_noStoreOut _ _ _ _ _
      · exact hAssign_noStoreOut _ _
    · refine MemStmt.noStoreOut_mSeqList _ fun u hu => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hAssign_noStoreOut _ _
      · exact hAssign_noStoreOut _ _
      · refine hIfZero_noStoreOut _ (hAssign_noStoreOut _ _)
          (MemStmt.noStoreOut_mSeqList _ fun v hv => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl <;> exact hAssign_noStoreOut _ _
      · exact hAssign_noStoreOut _ _
      · exact hWriteGraphMirrorPair_noStoreOut _ _ _ _ _
      · exact hAssign_noStoreOut _ _
      · exact hAssign_noStoreOut _ _
      · refine hIfZero_noStoreOut _ rfl (MemStmt.noStoreOut_mSeqList _ fun v hv => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact hWriteGraphMirrorPair_noStoreOut _ _ _ _ _
        · exact hAssign_noStoreOut _ _
      · refine hIfZero_noStoreOut _ (hIfZero_noStoreOut _ ?_ ?_) ?_ <;>
          (refine MemStmt.noStoreOut_mSeqList _ fun v hv => ?_
           simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
           rcases hv with rfl | rfl <;> exact hAssign_noStoreOut _ _)
      · exact hWriteGraphMirrorPair_noStoreOut _ _ _ _ _
      · exact hAssign_noStoreOut _ _
    · refine MemStmt.noStoreOut_mSeqList _ fun u hu => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl
      · exact hAssign_noStoreOut _ _
      · exact ig_srcIf_nso
      · exact hAssign_noStoreOut _ _
      · exact hAssign_noStoreOut _ _
      · exact hIfZero_noStoreOut _ (hAssign_noStoreOut _ _) (hAssign_noStoreOut _ _)
      · exact hAssign_noStoreOut _ _
      · exact hWriteGraphMirrorPair_noStoreOut _ _ _ _ _
      · exact hAssign_noStoreOut _ _
      · exact hAssign_noStoreOut _ _
      · exact hAssign_noStoreOut _ _
      · exact hIfZero_noStoreOut _ (hAssign_noStoreOut _ _) (hAssign_noStoreOut _ _)
      · exact hAssign_noStoreOut _ _
      · exact hWriteGraphMirrorPair_noStoreOut _ _ _ _ _
      · exact hAssign_noStoreOut _ _
    · refine MemStmt.noStoreOut_mSeqList _ fun u hu => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl
      · exact hAssign_noStoreOut _ _
      · exact ig_srcIf_nso
      · exact hAssign_noStoreOut _ _
      · exact hDecodeTracePin_noStoreOut
      · refine hIfZero_noStoreOut _ (hIfZero_noStoreOut _ rfl ?_) ?_
        · refine MemStmt.noStoreOut_mSeqList _ fun v hv => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl
          · exact hAssign_noStoreOut _ _
          · exact hIfZero_noStoreOut _ (hAssign_noStoreOut _ _) (hAssign_noStoreOut _ _)
          · exact hAssign_noStoreOut _ _
          · exact hWriteGraphMirrorPair_noStoreOut _ _ _ _ _
          · exact hAssign_noStoreOut _ _
        · refine MemStmt.noStoreOut_mSeqList _ fun v hv => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · exact hWriteGraphMirrorPair_noStoreOut _ _ _ _ _
          · exact hAssign_noStoreOut _ _
  · exact hForRange_noStoreOut _ _ _ _ ig_bridgeBody_nso

lemma hFillInitGraph_noStoreOut : hFillInitGraph.NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hForRange_noStoreOut _ _ _ _ hFillInitSite_noStoreOut

private lemma ig_widthsIBody_nso :
    (mSeqList [
      hIfZero (eMod (eV dvI) (eC 2))
        (hAssign dvTmpD (eLoad (eAdd (eV dvTermSPtr) (eDiv (eV dvI) (eC 2)))))
        (hAssign dvTmpD (eC 0)),
      hForRange dvJ dvJBnd (eC 0) (eV dvJobOutPtr) (mSeqList [
        hAssign dvTmpC (eAdd (eV dvCurWidths) (eMul (eC 64)
          (eAdd (eMul (eV dvI) (eV dvJobOutPtr)) (eV dvJ)))),
        hForRange dvE dvEBnd (eC 0) (eC 64) (
          hIfZero (eUlt (eV dvE) (eV dvTmpD))
            (hStore (eAdd (eV dvTmpC) (eV dvE)) (eC 0))
            (hStore (eAdd (eV dvTmpC) (eV dvE)) (eV dvB0))) ]) ]).NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun u hu => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl
  · exact hIfZero_noStoreOut _ (hAssign_noStoreOut _ _) (hAssign_noStoreOut _ _)
  · refine hForRange_noStoreOut _ _ _ _ (MemStmt.noStoreOut_mSeqList _ fun v hv => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact hAssign_noStoreOut _ _
    · exact hForRange_noStoreOut _ _ _ _
        (hIfZero_noStoreOut _ (hStore_noStoreOut _ _) (hStore_noStoreOut _ _))

lemma hFillInitWidths_noStoreOut : hFillInitWidths.NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hForRange_noStoreOut _ _ _ _ ig_widthsIBody_nso

def writeGraphArcCost (w : ℕ) : ℕ := 300 * w + 1800

def writeMirrorPairCost (w : ℕ) (a b c d e : HExpr) : ℕ :=
  800 * w + 4200 + hExprCost w a + hExprCost w b + hExprCost w c + hExprCost w d + hExprCost w e

lemma evalMemStmt_hWriteGraphArc {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 8 ≤ w)
    {graphP cur0 cur1 cur2 cur3 cur4 : ℕ}
    (h300 : 300 ≤ graphP) (_h1Lt : cur1 < 64) (_h3Lt : cur3 < 64)
    (hB0 : graphP + 6 * (64 * cur0 + cur1) + 5 < 2 ^ w)
    (hB2 : graphP + 6 * (64 * cur2 + cur3) + 5 < 2 ^ w)
    {wm om : ℕ → ℕ} {rem : ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (hCur : wm dvCurGraph = graphP) (h0 : wm dvAux0 = cur0) (h1 : wm dvAux1 = cur1)
    (h2 : wm dvAux2 = cur2) (h3 : wm dvAux3 = cur3) (h4 : wm dvAux4 = cur4)
    (hrem : writeGraphArcCost w ≤ rem) :
    let aOut := graphP + 6 * (64 * cur0 + cur1)
    let aIn := graphP + 6 * (64 * cur2 + cur3)
    ∃ wm' rem',
      evalMemStmt w R A u Dc hWriteGraphArc wm om rem = some (wm', om, rem') ∧
      rem - writeGraphArcCost w ≤ rem' ∧
      wm' aOut = cur2 ∧ wm' (aOut + 1) = cur3 ∧ wm' (aOut + 2) = cur4 ∧
      wm' (aIn + 3) = cur0 ∧ wm' (aIn + 4) = cur1 ∧ wm' (aIn + 5) = cur4 ∧
      (∀ x, 32 ≤ x → x ≠ dvTmpC →
        x ∉ [aOut, aOut + 1, aOut + 2, aIn + 3, aIn + 4, aIn + 5] → wm' x = wm x) := by
  intro aOut aIn
  dsimp only [writeGraphArcCost] at hrem ⊢
  have h2_8 : 256 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ (w - 1) * 2 = 2 ^ w := by rw [← Nat.pow_succ]; congr 1; omega
  obtain ⟨w1, r1, e1, hr1, hw1_lt, hv1, fr1⟩ :=
    ig_assign R A u Dc (by omega) h2_8 dvTmpC om rem hwm
      (evalHExpr_add (ig_eV hCur)
        (evalHExpr_mul (ig_eC (c := 6) (by omega))
          (evalHExpr_add
            (evalHExpr_mul (ig_eC (c := 64) (by omega)) (ig_eV h0) (by omega) (by omega))
            (ig_eV h1) (by omega))
          (by omega) (by omega)) (by omega))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr1
  obtain ⟨w2, r2, e2, hr2, hw2_lt, hv2, fr2⟩ :=
    ig_store R A u Dc (by omega) h2_8 om r1 hw1_lt (ig_eV hv1)
      (ig_eV ((fr1 dvAux2 (by decide) (by decide)).trans h2))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr2
  have hsc2 : ∀ s, 32 ≤ s → s < 300 → w2 s = w1 s := fun s a b => fr2 s a (by omega)
  obtain ⟨w3, r3, e3, hr3, hw3_lt, hv3, fr3⟩ :=
    ig_store R A u Dc (by omega) h2_8 om r2 hw2_lt
      (evalHExpr_add (ig_eV ((hsc2 dvTmpC (by decide) (by decide)).trans hv1))
        (ig_eC (c := 1) (by omega)) (by omega))
      (ig_eV ((hsc2 dvAux3 (by decide) (by decide)).trans
        ((fr1 dvAux3 (by decide) (by decide)).trans h3)))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr3
  have hsc3 : ∀ s, 32 ≤ s → s < 300 → w3 s = w1 s := fun s a b =>
    (fr3 s a (by omega)).trans (hsc2 s a b)
  obtain ⟨w4, r4, e4, hr4, hw4_lt, hv4, fr4⟩ :=
    ig_store R A u Dc (by omega) h2_8 om r3 hw3_lt
      (evalHExpr_add (ig_eV ((hsc3 dvTmpC (by decide) (by decide)).trans hv1))
        (ig_eC (c := 2) (by omega)) (by omega))
      (ig_eV ((hsc3 dvAux4 (by decide) (by decide)).trans
        ((fr1 dvAux4 (by decide) (by decide)).trans h4)))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr4
  have hsc4 : ∀ s, 32 ≤ s → s < 300 → s ≠ dvTmpC → w4 s = wm s := fun s a b hn =>
    (fr4 s a (by omega)).trans ((hsc3 s a b).trans (fr1 s a hn))
  obtain ⟨w5, r5, e5, hr5, hw5_lt, hv5, fr5⟩ :=
    ig_assign R A u Dc (by omega) h2_8 dvTmpC om r4 hw4_lt
      (evalHExpr_add
        (ig_eV ((hsc4 dvCurGraph (by decide) (by decide) (by decide)).trans hCur))
        (evalHExpr_mul (ig_eC (c := 6) (by omega))
          (evalHExpr_add
            (evalHExpr_mul (ig_eC (c := 64) (by omega))
              (ig_eV ((hsc4 dvAux2 (by decide) (by decide) (by decide)).trans h2))
              (by omega) (by omega))
            (ig_eV ((hsc4 dvAux3 (by decide) (by decide) (by decide)).trans h3)) (by omega))
          (by omega) (by omega)) (by omega))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr5
  have hsc5 : ∀ s, 32 ≤ s → s < 300 → s ≠ dvTmpC → w5 s = wm s := fun s a b hn =>
    (fr5 s a hn).trans (hsc4 s a b hn)
  obtain ⟨w6, r6, e6, hr6, hw6_lt, hv6, fr6⟩ :=
    ig_store R A u Dc (by omega) h2_8 om r5 hw5_lt
      (evalHExpr_add (ig_eV hv5) (ig_eC (c := 3) (by omega)) (by omega))
      (ig_eV ((hsc5 dvAux0 (by decide) (by decide) (by decide)).trans h0))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr6
  have hsc6 : ∀ s, 32 ≤ s → s < 300 → w6 s = w5 s := fun s a b => fr6 s a (by omega)
  obtain ⟨w7, r7, e7, hr7, hw7_lt, hv7, fr7⟩ :=
    ig_store R A u Dc (by omega) h2_8 om r6 hw6_lt
      (evalHExpr_add (ig_eV ((hsc6 dvTmpC (by decide) (by decide)).trans hv5))
        (ig_eC (c := 4) (by omega)) (by omega))
      (ig_eV ((hsc6 dvAux1 (by decide) (by decide)).trans
        ((hsc5 dvAux1 (by decide) (by decide) (by decide)).trans h1)))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr7
  have hsc7 : ∀ s, 32 ≤ s → s < 300 → w7 s = w5 s := fun s a b =>
    (fr7 s a (by omega)).trans (hsc6 s a b)
  obtain ⟨w8, r8, e8, hr8, _, hv8, fr8⟩ :=
    ig_store R A u Dc (by omega) h2_8 om r7 hw7_lt
      (evalHExpr_add (ig_eV ((hsc7 dvTmpC (by decide) (by decide)).trans hv5))
        (ig_eC (c := 5) (by omega)) (by omega))
      (ig_eV ((hsc7 dvAux4 (by decide) (by decide)).trans
        ((hsc5 dvAux4 (by decide) (by decide) (by decide)).trans h4)))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr8
  have h8_4 : ∀ x, 32 ≤ x → x ≠ dvTmpC → x ≠ aIn + 3 → x ≠ aIn + 4 → x ≠ aIn + 5 →
      w8 x = w4 x := fun x hx htc h3' h4' h5' =>
    (fr8 x hx h5').trans ((fr7 x hx h4').trans ((fr6 x hx h3').trans (fr5 x hx htc)))
  have hev := hMemStmt_seq_eq (by omega) hwm e1
    (hMemStmt_seq_eq (by omega) hw1_lt e2
      (hMemStmt_seq_eq (by omega) hw2_lt e3
        (hMemStmt_seq_eq (by omega) hw3_lt e4
          (hMemStmt_seq_eq (by omega) hw4_lt e5
            (hMemStmt_seq_eq (by omega) hw5_lt e6
              (hMemStmt_seq_eq (by omega) hw6_lt e7 e8))))))
  refine ⟨w8, r8, hev,
    Nat.sub_le_iff_le_add.mpr (by linarith only [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8]),
    (h8_4 aOut (by omega) (by dsimp [dvTmpC]; omega) (by omega) (by omega) (by omega)).trans
      ((fr4 _ (by omega) (by omega)).trans ((fr3 _ (by omega) (by omega)).trans hv2)),
    (h8_4 (aOut + 1) (by omega) (by dsimp [dvTmpC]; omega) (by omega) (by omega) (by omega)).trans
      ((fr4 _ (by omega) (by omega)).trans hv3),
    (h8_4 (aOut + 2) (by omega) (by dsimp [dvTmpC]; omega) (by omega) (by omega) (by omega)).trans
      hv4,
    (fr8 _ (by omega) (by omega)).trans ((fr7 _ (by omega) (by omega)).trans hv6),
    (fr8 _ (by omega) (by omega)).trans hv7, hv8,
    fun x hx htc hm => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  exact (h8_4 x hx htc (by omega) (by omega) (by omega)).trans
    ((fr4 x hx (by omega)).trans ((fr3 x hx (by omega)).trans
      ((fr2 x hx (by omega)).trans (fr1 x hx htc))))

lemma evalMemStmt_hWriteGraphMirrorPair {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 8 ≤ w)
    {graphP sSrc outH sDst inH displ : ℕ}
    (h300 : 300 ≤ graphP) (hOutH : outH < 64) (hInH : inH < 64)
    (_hDisplW : displ < 2 ^ w)
    (hBSrc : graphP + 6 * (64 * (2 * sSrc + 1) + outH) + 5 < 2 ^ w)
    (hBDst : graphP + 6 * (64 * (2 * sDst + 1) + inH) + 5 < 2 ^ w)
    {sSrcE outHE sDstE inHE displE : HExpr} {wm om : ℕ → ℕ} {rem : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hCur : wm dvCurGraph = graphP)
    (hD0 : sSrcE.depth ≤ 31) (hD1 : outHE.depth ≤ 31) (hD2 : sDstE.depth ≤ 31)
    (hD3 : inHE.depth ≤ 31) (hD4 : displE.depth ≤ 31)
    (hV0 : sSrcE.VarsIn 32 (2 ^ w)) (hV1 : outHE.VarsIn 32 (2 ^ w))
    (hV2 : sDstE.VarsIn 32 (2 ^ w)) (hV3 : inHE.VarsIn 32 (2 ^ w))
    (hV4 : displE.VarsIn 32 (2 ^ w))
    (hE0 : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvAux0, dvAux1, dvAux2, dvAux3, dvAux4, dvTmpC] →
      wm' x = wm x) → sSrcE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' sSrcE = some sSrc)
    (hE1 : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvAux0, dvAux1, dvAux2, dvAux3, dvAux4, dvTmpC] →
      wm' x = wm x) → outHE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' outHE = some outH)
    (hE2 : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvAux0, dvAux1, dvAux2, dvAux3, dvAux4, dvTmpC] →
      wm' x = wm x) → sDstE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' sDstE = some sDst)
    (hE3 : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvAux0, dvAux1, dvAux2, dvAux3, dvAux4, dvTmpC] →
      wm' x = wm x) → inHE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' inHE = some inH)
    (hE4 : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvAux0, dvAux1, dvAux2, dvAux3, dvAux4, dvTmpC] →
      wm' x = wm x) → displE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' displE = some displ)
    (hrem : writeMirrorPairCost w sSrcE outHE sDstE inHE displE ≤ rem) :
    let a0 := graphP + 6 * (64 * (2 * sSrc) + outH)
    let b0 := graphP + 6 * (64 * (2 * sDst) + inH)
    let a1 := graphP + 6 * (64 * (2 * sSrc + 1) + outH)
    let b1 := graphP + 6 * (64 * (2 * sDst + 1) + inH)
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hWriteGraphMirrorPair sSrcE outHE sDstE inHE displE) wm om rem =
        some (wm', om, rem') ∧
      rem - writeMirrorPairCost w sSrcE outHE sDstE inHE displE ≤ rem' ∧
      wm' a0 = 2 * sDst ∧ wm' (a0 + 1) = inH ∧ wm' (a0 + 2) = displ ∧
      wm' (b0 + 3) = 2 * sSrc ∧ wm' (b0 + 4) = outH ∧ wm' (b0 + 5) = displ ∧
      wm' a1 = 2 * sDst + 1 ∧ wm' (a1 + 1) = inH ∧ wm' (a1 + 2) = 0 ∧
      wm' (b1 + 3) = 2 * sSrc + 1 ∧ wm' (b1 + 4) = outH ∧ wm' (b1 + 5) = 0 ∧
      (∀ x, 32 ≤ x → x ∉ [dvAux0, dvAux1, dvAux2, dvAux3, dvAux4, dvTmpC] →
        x ∉ [a0, a0 + 1, a0 + 2, b0 + 3, b0 + 4, b0 + 5,
          a1, a1 + 1, a1 + 2, b1 + 3, b1 + 4, b1 + 5] → wm' x = wm x) := by
  intro a0 b0 a1 b1
  dsimp only [writeMirrorPairCost] at hrem ⊢
  have h2_8 : 256 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ (w - 1) * 2 = 2 ^ w := by rw [← Nat.pow_succ]; congr 1; omega
  have hs0 := hE0 wm fun _ _ _ => rfl
  obtain ⟨w1, r1, e1, hr1, hv1, fr1⟩ :=
    evalMemStmt_hAssign (dst := dvAux0) (e := eMul (eC 2) sSrcE) (om := om) (rem := rem)
      (by omega) (by dsimp only [HExpr.depth]; omega) ⟨trivial, hV0⟩ hwm ⟨trivial, hs0.1⟩
      (evalHExpr_mul (ig_eC (by omega)) hs0.2 (by omega) (by omega))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr1; rw [Nat.sub_le_iff_le_add] at hr1
  have hw1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om w1 om r1 e1 hwm).2
  have hk1 : ∀ x, 32 ≤ x → x ∉ [dvAux0, dvAux1, dvAux2, dvAux3, dvAux4, dvTmpC] → w1 x = wm x :=
    fun x hx hn => fr1 x hx (fun h => hn (by simp [h]))
  have hs1 := hE1 w1 hk1
  obtain ⟨w2, r2, e2, hr2, hv2, fr2⟩ :=
    evalMemStmt_hAssign (dst := dvAux1) (e := outHE) (om := om) (rem := r1)
      (by omega) (by omega) hV1 hw1_lt hs1.1 hs1.2 (by omega)
  rw [Nat.sub_le_iff_le_add] at hr2
  have hw2_lt := (evalMemStmt_props w R A u Dc (by omega) r1 _ w1 om w2 om r2 e2 hw1_lt).2
  have hk2 : ∀ x, 32 ≤ x → x ∉ [dvAux0, dvAux1, dvAux2, dvAux3, dvAux4, dvTmpC] → w2 x = wm x :=
    fun x hx hn => (fr2 x hx (fun h => hn (by simp [h]))).trans (hk1 x hx hn)
  have hs2 := hE2 w2 hk2
  obtain ⟨w3, r3, e3, hr3, hv3, fr3⟩ :=
    evalMemStmt_hAssign (dst := dvAux2) (e := eMul (eC 2) sDstE) (om := om) (rem := r2)
      (by omega) (by dsimp only [HExpr.depth]; omega) ⟨trivial, hV2⟩ hw2_lt ⟨trivial, hs2.1⟩
      (evalHExpr_mul (ig_eC (by omega)) hs2.2 (by omega) (by omega))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr3; rw [Nat.sub_le_iff_le_add] at hr3
  have hw3_lt := (evalMemStmt_props w R A u Dc (by omega) r2 _ w2 om w3 om r3 e3 hw2_lt).2
  have hk3 : ∀ x, 32 ≤ x → x ∉ [dvAux0, dvAux1, dvAux2, dvAux3, dvAux4, dvTmpC] → w3 x = wm x :=
    fun x hx hn => (fr3 x hx (fun h => hn (by simp [h]))).trans (hk2 x hx hn)
  have hs3 := hE3 w3 hk3
  obtain ⟨w4, r4, e4, hr4, hv4, fr4⟩ :=
    evalMemStmt_hAssign (dst := dvAux3) (e := inHE) (om := om) (rem := r3)
      (by omega) (by omega) hV3 hw3_lt hs3.1 hs3.2 (by omega)
  rw [Nat.sub_le_iff_le_add] at hr4
  have hw4_lt := (evalMemStmt_props w R A u Dc (by omega) r3 _ w3 om w4 om r4 e4 hw3_lt).2
  have hk4 : ∀ x, 32 ≤ x → x ∉ [dvAux0, dvAux1, dvAux2, dvAux3, dvAux4, dvTmpC] → w4 x = wm x :=
    fun x hx hn => (fr4 x hx (fun h => hn (by simp [h]))).trans (hk3 x hx hn)
  have hs4 := hE4 w4 hk4
  obtain ⟨w5, r5, e5, hr5, hv5, fr5⟩ :=
    evalMemStmt_hAssign (dst := dvAux4) (e := displE) (om := om) (rem := r4)
      (by omega) (by omega) hV4 hw4_lt hs4.1 hs4.2 (by omega)
  rw [Nat.sub_le_iff_le_add] at hr5
  have hw5_lt := (evalMemStmt_props w R A u Dc (by omega) r4 _ w4 om w5 om r5 e5 hw4_lt).2
  have hk5 : ∀ x, 32 ≤ x → x ∉ [dvAux0, dvAux1, dvAux2, dvAux3, dvAux4, dvTmpC] → w5 x = wm x :=
    fun x hx hn => (fr5 x hx (fun h => hn (by simp [h]))).trans (hk4 x hx hn)
  have h5_a0 : w5 dvAux0 = 2 * sSrc := (fr5 dvAux0 (by decide) (by decide)).trans
    ((fr4 dvAux0 (by decide) (by decide)).trans ((fr3 dvAux0 (by decide) (by decide)).trans
      ((fr2 dvAux0 (by decide) (by decide)).trans hv1)))
  have h5_a1 : w5 dvAux1 = outH := (fr5 dvAux1 (by decide) (by decide)).trans
    ((fr4 dvAux1 (by decide) (by decide)).trans ((fr3 dvAux1 (by decide) (by decide)).trans hv2))
  have h5_a2 : w5 dvAux2 = 2 * sDst := (fr5 dvAux2 (by decide) (by decide)).trans
    ((fr4 dvAux2 (by decide) (by decide)).trans hv3)
  have h5_a3 : w5 dvAux3 = inH := (fr5 dvAux3 (by decide) (by decide)).trans hv4
  obtain ⟨w6, r6, e6, hr6, h6a0, h6a1, h6a2, h6b3, h6b4, h6b5, fr6⟩ :=
    evalMemStmt_hWriteGraphArc (R := R) (A := A) (u := u) (Dc := Dc)
      (om := om) (rem := r5) hw h300 hOutH hInH (by omega) (by omega)
      hw5_lt ((hk5 dvCurGraph (by decide) (by decide)).trans hCur) h5_a0 h5_a1 h5_a2 h5_a3 hv5
      (by dsimp only [writeGraphArcCost]; omega)
  dsimp only [writeGraphArcCost] at hr6; rw [Nat.sub_le_iff_le_add] at hr6
  have hw6_lt := (evalMemStmt_props w R A u Dc (by omega) r5 _ w5 om w6 om r6 e6 hw5_lt).2
  have hsc6 : ∀ s, 32 ≤ s → s < 300 → s ≠ dvTmpC → w6 s = w5 s := fun s a b hn =>
    fr6 s a hn (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  obtain ⟨w7, r7, e7, hr7, hw7_lt, hv7, fr7⟩ :=
    ig_assign R A u Dc (by omega) h2_8 dvAux0 om r6 hw6_lt
      (evalHExpr_add (ig_eV ((hsc6 dvAux0 (by decide) (by decide) (by decide)).trans h5_a0))
        (ig_eC (c := 1) (by omega)) (by omega))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr7
  obtain ⟨w8, r8, e8, hr8, hw8_lt, hv8, fr8⟩ :=
    ig_assign R A u Dc (by omega) h2_8 dvAux2 om r7 hw7_lt
      (evalHExpr_add
        (ig_eV ((fr7 dvAux2 (by decide) (by decide)).trans
          ((hsc6 dvAux2 (by decide) (by decide) (by decide)).trans h5_a2)))
        (ig_eC (c := 1) (by omega)) (by omega))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr8
  obtain ⟨w9, r9, e9, hr9, hw9_lt, hv9, fr9⟩ :=
    ig_assign R A u Dc (by omega) h2_8 dvAux4 om r8 hw8_lt (ig_eC (c := 0) (by omega))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr9
  have hk79 : ∀ x, 32 ≤ x → x ∉ [dvAux0, dvAux2, dvAux4] → w9 x = w6 x := fun x hx hn =>
    (fr9 x hx (fun h => hn (by simp [h]))).trans
      ((fr8 x hx (fun h => hn (by simp [h]))).trans (fr7 x hx (fun h => hn (by simp [h]))))
  obtain ⟨w10, r10, e10, hr10, h10a0, h10a1, h10a2, h10b3, h10b4, h10b5, fr10⟩ :=
    evalMemStmt_hWriteGraphArc (R := R) (A := A) (u := u) (Dc := Dc)
      (om := om) (rem := r9) hw h300 hOutH hInH hBSrc hBDst hw9_lt
      ((hk79 dvCurGraph (by decide) (by decide)).trans
        ((hsc6 dvCurGraph (by decide) (by decide) (by decide)).trans
          ((hk5 dvCurGraph (by decide) (by decide)).trans hCur)))
      ((fr9 dvAux0 (by decide) (by decide)).trans ((fr8 dvAux0 (by decide) (by decide)).trans hv7))
      ((hk79 dvAux1 (by decide) (by decide)).trans
        ((hsc6 dvAux1 (by decide) (by decide) (by decide)).trans h5_a1))
      ((fr9 dvAux2 (by decide) (by decide)).trans hv8)
      ((hk79 dvAux3 (by decide) (by decide)).trans
        ((hsc6 dvAux3 (by decide) (by decide) (by decide)).trans h5_a3))
      hv9 (by dsimp only [writeGraphArcCost]; omega)
  dsimp only [writeGraphArcCost] at hr10; rw [Nat.sub_le_iff_le_add] at hr10
  have hev := hMemStmt_seq_eq (by omega) hwm e1
    (hMemStmt_seq_eq (by omega) hw1_lt e2
      (hMemStmt_seq_eq (by omega) hw2_lt e3
        (hMemStmt_seq_eq (by omega) hw3_lt e4
          (hMemStmt_seq_eq (by omega) hw4_lt e5
            (hMemStmt_seq_eq (by omega) hw5_lt e6
              (hMemStmt_seq_eq (by omega) hw6_lt e7
                (hMemStmt_seq_eq (by omega) hw7_lt e8
                  (hMemStmt_seq_eq (by omega) hw8_lt e9 e10))))))))
  have h10_6 : ∀ x, x ∈ [a0, a0 + 1, a0 + 2, b0 + 3, b0 + 4, b0 + 5] → w10 x = w6 x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    have hx300 : 300 ≤ x := by dsimp only [a0, b0] at hx; omega
    exact (fr10 x (by omega) (by dsimp [dvTmpC]; omega) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      dsimp only [a0, b0] at hx; omega)).trans
      (hk79 x (by omega) (ig_not_mem (B := 300) (by decide) hx300))
  refine ⟨w10, r10, hev,
    Nat.sub_le_iff_le_add.mpr
      (by linarith only [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10]),
    (h10_6 a0 (by simp)).trans h6a0, (h10_6 (a0 + 1) (by simp)).trans h6a1,
    (h10_6 (a0 + 2) (by simp)).trans h6a2, (h10_6 (b0 + 3) (by simp)).trans h6b3,
    (h10_6 (b0 + 4) (by simp)).trans h6b4, (h10_6 (b0 + 5) (by simp)).trans h6b5,
    h10a0, h10a1, h10a2, h10b3, h10b4, h10b5, fun x hx hn hm => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  exact (fr10 x hx (fun h => hn (by simp [h])) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)).trans
    ((hk79 x hx (ig_not_mem_sub hn)).trans
      ((fr6 x hx (fun h => hn (by simp [h])) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)).trans (hk5 x hx hn)))

def Arc64WrittenOK {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) (graphP : ℕ) (wm : ℕ → ℕ)
    (site : CircuitSite n C.numGates) (side : Fin 2) (h : Fin 64) : Prop :=
  let G0w := pairedInitGraphWith eBeta eHigh eu w A L hL hfit C
  let v : CircuitSite n C.numGates × Fin 2 := (site, side)
  let ix := ((baseXEquiv n C.numGates).symm v).val
  let dstV := G0w.dst (v, h)
  let dstIx := ((baseXEquiv n C.numGates).symm dstV).val
  let inH := G0w.inSlot (v, h)
  let dVal := (finVecEquiv eHigh (G0w.displ (v, h))).val
  let outE := graphP + 6 * (64 * ix + h.val)
  let inE := graphP + 6 * (64 * dstIx + inH.val)
  wm outE = dstIx ∧ wm (outE + 1) = inH.val ∧ wm (outE + 2) = dVal ∧
  wm (inE + 3) = ix ∧ wm (inE + 4) = h.val ∧ wm (inE + 5) = dVal

lemma arc64WrittenOK_frame {n eBeta eHigh eu w A L : ℕ} {hL : 1 ≤ L}
    {hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n}
    {C : ModelTransfer.B2Circuit n} {graphP : ℕ} {wm wm' : ℕ → ℕ}
    {site : CircuitSite n C.numGates} {side : Fin 2} {h : Fin 64}
    (hA : Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm site side h)
    (hEq : ∀ r < 3,
      wm' (graphP + 6 * (64 * ((baseXEquiv n C.numGates).symm (site, side)).val + h.val) + r) =
        wm (graphP + 6 * (64 * ((baseXEquiv n C.numGates).symm (site, side)).val + h.val) + r) ∧
      wm' (graphP + 6 * (64 * ((baseXEquiv n C.numGates).symm
          ((pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).dst ((site, side), h))).val +
          ((pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).inSlot ((site, side), h)).val) +
          (3 + r)) =
        wm (graphP + 6 * (64 * ((baseXEquiv n C.numGates).symm
          ((pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).dst ((site, side), h))).val +
          ((pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).inSlot ((site, side), h)).val) +
          (3 + r))) :
    Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm' site side h := by
  dsimp only [Arc64WrittenOK] at hA ⊢
  exact ⟨(hEq 0 (by decide)).1.trans hA.1, (hEq 1 (by decide)).1.trans hA.2.1,
    (hEq 2 (by decide)).1.trans hA.2.2.1, (hEq 0 (by decide)).2.trans hA.2.2.2.1,
    (hEq 1 (by decide)).2.trans hA.2.2.2.2.1, (hEq 2 (by decide)).2.trans hA.2.2.2.2.2⟩

private lemma ig_arc_frame_ge {n eBeta eHigh eu w A L : ℕ} {hL : 1 ≤ L}
    {hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n}
    {C : ModelTransfer.B2Circuit n} {graphP : ℕ} {wm wm' : ℕ → ℕ}
    {site : CircuitSite n C.numGates} {side : Fin 2} {h : Fin 64}
    (hA : Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm site side h)
    (hEq : ∀ x, graphP ≤ x → wm' x = wm x) :
    Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm' site side h :=
  arc64WrittenOK_frame hA fun _ _ => ⟨hEq _ (by omega), hEq _ (by omega)⟩

private lemma ig_arc_frame_sc {n eBeta eHigh eu w A L : ℕ} {hL : 1 ≤ L}
    {hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n}
    {C : ModelTransfer.B2Circuit n} {graphP : ℕ} {wm wm' : ℕ → ℕ} {cl : List ℕ}
    {site : CircuitSite n C.numGates} {side : Fin 2} {h : Fin 64}
    (h300 : 300 ≤ graphP)
    (hA : Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm site side h)
    (hEq : ∀ x, 32 ≤ x → x ∉ cl → wm' x = wm x)
    (hcl : ∀ y ∈ cl, y < 300 := by decide) :
    Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm' site side h :=
  ig_arc_frame_ge hA fun x hx => hEq x (by omega) (ig_not_mem hcl (by omega))

private lemma ig_arc_frame_one {n eBeta eHigh eu w A L : ℕ} {hL : 1 ≤ L}
    {hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n}
    {C : ModelTransfer.B2Circuit n} {graphP s : ℕ} {wm wm' : ℕ → ℕ}
    {site : CircuitSite n C.numGates} {side : Fin 2} {h : Fin 64}
    (h300 : 300 ≤ graphP)
    (hA : Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm site side h)
    (hEq : ∀ x, 32 ≤ x → x ≠ s → wm' x = wm x)
    (hs : s < 300 := by decide) :
    Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm' site side h :=
  ig_arc_frame_ge hA fun x hx => hEq x (by omega) (by omega)

lemma baseXEquiv_symm_val {n ng : ℕ} (site : CircuitSite n ng) (side : Fin 2) :
    ((baseXEquiv n ng).symm (site, side)).val =
      2 * ((siteFinEquiv n ng).symm site).val + side.val := by
  simp only [baseXEquiv, Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.refl_symm,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_refl, id_eq, canonFinMulEquiv,
    Equiv.coe_fn_symm_mk]
  ring

lemma finVecEquiv_zero_val (L : ℕ) : (finVecEquiv L 0).val = 0 := by
  have h := finVecEquiv_add (L := L) 0 0
  simpa [Nat.xor_self] using h

private lemma ig_not_mem12_out {g p0 q0 p1 q1 p2 r : ℕ}
    (hr : r < 3) (h0 : p0 ≠ p2) (h1 : p1 ≠ p2) :
    g + 6 * p2 + r ∉ [g + 6 * p0, g + 6 * p0 + 1, g + 6 * p0 + 2,
      g + 6 * q0 + 3, g + 6 * q0 + 4, g + 6 * q0 + 5,
      g + 6 * p1, g + 6 * p1 + 1, g + 6 * p1 + 2,
      g + 6 * q1 + 3, g + 6 * q1 + 4, g + 6 * q1 + 5] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

private lemma ig_not_mem12_in {g p0 q0 p1 q1 q2 r : ℕ}
    (hr : r < 3) (h0 : q0 ≠ q2) (h1 : q1 ≠ q2) :
    g + 6 * q2 + (3 + r) ∉ [g + 6 * p0, g + 6 * p0 + 1, g + 6 * p0 + 2,
      g + 6 * q0 + 3, g + 6 * q0 + 4, g + 6 * q0 + 5,
      g + 6 * p1, g + 6 * p1 + 1, g + 6 * p1 + 2,
      g + 6 * q1 + 3, g + 6 * q1 + 4, g + 6 * q1 + 5] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

lemma arc64_pair2_disjoint_frame {n eBeta eHigh eu w A L : ℕ} {hL : 1 ≤ L}
    {hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n}
    {C : ModelTransfer.B2Circuit n} {graphP : ℕ} {wm wm' : ℕ → ℕ}
    {s₀ : CircuitSite n C.numGates} {h₀ : Fin 64}
    {s₂ : CircuitSite n C.numGates} {sd₂ : Fin 2} {h₂ : Fin 64}
    (hNe : s₂ ≠ s₀ ∨ h₂ ≠ h₀)
    (hPres : ∀ x, graphP ≤ x →
      let G0w := pairedInitGraphWith eBeta eHigh eu w A L hL hfit C
      let a0 := graphP + 6 * (64 * ((baseXEquiv n C.numGates).symm (s₀, 0)).val + h₀.val)
      let b0 := graphP + 6 * (64 * ((baseXEquiv n C.numGates).symm
        (G0w.dst ((s₀, 0), h₀))).val + (G0w.inSlot ((s₀, 0), h₀)).val)
      let a1 := graphP + 6 * (64 * ((baseXEquiv n C.numGates).symm (s₀, 1)).val + h₀.val)
      let b1 := graphP + 6 * (64 * ((baseXEquiv n C.numGates).symm
        (G0w.dst ((s₀, 1), h₀))).val + (G0w.inSlot ((s₀, 1), h₀)).val)
      x ∉ [a0, a0 + 1, a0 + 2, b0 + 3, b0 + 4, b0 + 5,
        a1, a1 + 1, a1 + 2, b1 + 3, b1 + 4, b1 + 5] → wm' x = wm x)
    (hA : Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm s₂ sd₂ h₂) :
    Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm' s₂ sd₂ h₂ := by
  let G0w := pairedInitGraphWith eBeta eHigh eu w A L hL hfit C
  have hDisj : ∀ sd₁ : Fin 2,
      (64 * ((baseXEquiv n C.numGates).symm (s₀, sd₁)).val + h₀.val ≠
        64 * ((baseXEquiv n C.numGates).symm (s₂, sd₂)).val + h₂.val) ∧
      (64 * ((baseXEquiv n C.numGates).symm (G0w.dst ((s₀, sd₁), h₀))).val +
          (G0w.inSlot ((s₀, sd₁), h₀)).val ≠
        64 * ((baseXEquiv n C.numGates).symm (G0w.dst ((s₂, sd₂), h₂))).val +
          (G0w.inSlot ((s₂, sd₂), h₂)).val) := fun sd₁ => by
    have hne : ((s₀, sd₁), h₀) ≠ ((s₂, sd₂), h₂) := fun heq => by
      rcases hNe with h | h
      · exact h (congrArg (·.1.1) heq).symm
      · exact h (congrArg (·.2) heq).symm
    refine ⟨fun heq => ?_, fun heq => ?_⟩
    · have hhi : h₀ = h₂ := Fin.ext (by have := h₀.isLt; have := h₂.isLt; omega)
      have hv : ((baseXEquiv n C.numGates).symm (s₀, sd₁)).val =
          ((baseXEquiv n C.numGates).symm (s₂, sd₂)).val := by
        have := h₀.isLt; have := h₂.isLt; omega
      exact hne (Prod.ext ((baseXEquiv n C.numGates).symm.injective (Fin.ext hv)) hhi)
    · have h1 : (G0w.inSlot ((s₀, sd₁), h₀)).val < 64 := (G0w.inSlot ((s₀, sd₁), h₀)).isLt
      have h2 : (G0w.inSlot ((s₂, sd₂), h₂)).val < 64 := (G0w.inSlot ((s₂, sd₂), h₂)).isLt
      have hhi : G0w.inSlot ((s₀, sd₁), h₀) = G0w.inSlot ((s₂, sd₂), h₂) :=
        Fin.ext (by omega)
      have hv : ((baseXEquiv n C.numGates).symm (G0w.dst ((s₀, sd₁), h₀))).val =
          ((baseXEquiv n C.numGates).symm (G0w.dst ((s₂, sd₂), h₂))).val := by omega
      have hdst := (baseXEquiv n C.numGates).symm.injective (Fin.ext hv)
      exact hne (G0w.inBij.injective (Prod.ext hdst hhi))
  have d0 := hDisj 0
  have d1 := hDisj 1
  refine arc64WrittenOK_frame hA fun r hr =>
    ⟨hPres _ (by omega) (ig_not_mem12_out hr d0.1 d1.1),
     hPres _ (by omega) (ig_not_mem12_in hr d0.2 d1.2)⟩

lemma mirrorPair_arc64WrittenOK {n eBeta eHigh eu w A L : ℕ} {hL : 1 ≤ L}
    {hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n}
    (C : ModelTransfer.B2Circuit n) {graphP : ℕ} {wm : ℕ → ℕ}
    (site : CircuitSite n C.numGates) (hOut : Fin 64)
    (hSpec : ∀ side : Fin 2,
      let G0w := pairedInitGraphWith eBeta eHigh eu w A L hL hfit C
      let ix := ((baseXEquiv n C.numGates).symm (site, side)).val
      let dstIx := ((baseXEquiv n C.numGates).symm (G0w.dst ((site, side), hOut))).val
      let inH := (G0w.inSlot ((site, side), hOut)).val
      let dVal := (finVecEquiv eHigh (G0w.displ ((site, side), hOut))).val
      let outE := graphP + 6 * (64 * ix + hOut.val)
      let inE := graphP + 6 * (64 * dstIx + inH)
      wm outE = dstIx ∧ wm (outE + 1) = inH ∧ wm (outE + 2) = dVal ∧
      wm (inE + 3) = ix ∧ wm (inE + 4) = hOut.val ∧ wm (inE + 5) = dVal) :
    ∀ side : Fin 2, Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm
      site side hOut := fun side => hSpec side

lemma chainSite_outList_eq {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) (c : WireConsumer n C.numGates) :
    baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.chainSite c) =
      if hc : consumerChainIdx C c + 1 < (wireUses C (consumerWire C c)).length then
        [⟨.chain ⟨c, hc⟩, rfl⟩, ⟨.tap c, rfl⟩]
      else [⟨.tap c, rfl⟩] := by
  set kw := consumerWire C c
  set idx := consumerChainIdx C c
  have hmem : c ∈ wireUses C kw := (mem_wireUses_iff C kw c).mpr rfl
  have hne : wireUses C kw ≠ [] := List.ne_nil_of_mem hmem
  have hidx_lt : idx < (wireUses C kw).length := consumerChainIdx_lt C c
  have h0_out : ∃ e0, baseArcIncidentCover (eBeta := eBeta) (eHigh := eHigh) (eu := eu) (w := w)
        (A := A) (L := L) C (.chainSite c) 0 = some e0 ∧
        baseArcSrc hL hfit C e0 ≠ .chainSite c := by
    dsimp only [baseArcIncidentCover]
    by_cases h0 : idx = 0
    · refine ⟨.src ⟨kw, hne⟩, by rw [dif_pos h0, dif_pos hne], ?_⟩
      dsimp only [baseArcSrc, wireSourceSite]; split_ifs <;> intro h <;> cases h
    · set cp := (wireUses C kw)[idx - 1]'(by omega)
      have hpwire : consumerWire C cp = kw := (mem_wireUses_iff C kw cp).mp (List.getElem_mem _)
      have hpidx : consumerChainIdx C cp = idx - 1 := by
        dsimp only [consumerChainIdx]; rw [hpwire]
        exact (wireUses_nodup C kw).idxOf_getElem (idx - 1) (by omega)
      have hplt : consumerChainIdx C cp + 1 < (wireUses C (consumerWire C cp)).length := by
        rw [hpwire, hpidx]; omega
      refine ⟨.chain ⟨cp, hplt⟩, by rw [dif_neg h0, dif_pos hplt], fun h => ?_⟩
      have hce : cp = c := by injection h
      have := congrArg (consumerChainIdx C) hce; rw [hpidx] at this; omega
  rcases h0_out with ⟨e0, hcov0, hns0⟩
  dsimp only [baseArcOutList]
  rw [show List.finRange 3 = [0, 1, 2] by decide]
  simp only [ig_filterMap_cons, List.filterMap_nil, List.append_nil]
  rw [hcov0]; dsimp only
  rw [dif_neg hns0, Option.toList_none, List.nil_append]
  dsimp only [baseArcIncidentCover]
  have hstap : baseArcSrc hL hfit C (.tap c) = .chainSite c := rfl
  by_cases hc : idx + 1 < (wireUses C kw).length
  · have hsch : baseArcSrc hL hfit C (.chain ⟨c, hc⟩) = .chainSite c := rfl
    rw [dif_pos hc, dif_pos hc]; dsimp only; rw [dif_pos hsch, dif_pos hstap]; rfl
  · rw [dif_neg hc, dif_neg hc]; dsimp only; rw [dif_pos hstap]; rfl

lemma chainSite_tap_idxOf {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) (c : WireConsumer n C.numGates) :
    (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.chainSite c)).idxOf
        ⟨.tap c, rfl⟩ =
      if consumerChainIdx C c + 1 < (wireUses C (consumerWire C c)).length then 1 else 0 := by
  rw [chainSite_outList_eq]
  by_cases hc : consumerChainIdx C c + 1 < (wireUses C (consumerWire C c)).length
  · rw [dif_pos hc, if_pos hc, List.idxOf_cons_ne _ (by intro h; cases h), List.idxOf_cons_self]
  · rw [dif_neg hc, if_neg hc, List.idxOf_cons_self]

lemma gateSite_inList_eq {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) (g : Fin C.numGates) :
    baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.gateSite g) =
      [⟨.tap (.gateIn1 g), rfl⟩, ⟨.tap (.gateIn2 g), rfl⟩] := by
  dsimp only [baseArcInList]
  rw [show List.finRange 3 = [0, 1, 2] by decide]
  simp only [ig_filterMap_cons, List.filterMap_nil, List.append_nil, baseArcIncidentCover]
  by_cases h : wireUses C ⟨n + g.val, by omega⟩ = [] <;>
    (simp [h, baseArcDst, consumerTargetSite]; rfl)

private lemma ig_wireSource_outList_zero {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) (kw : Fin (n + C.numGates)) (hne : wireUses C kw ≠ []) :
    (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (wireSourceSite C kw)).idxOf
      ⟨.src ⟨kw, hne⟩, rfl⟩ = 0 := by
  have h0 : baseArcIncidentCover (eBeta := eBeta) (eHigh := eHigh) (eu := eu) (w := w)
      (A := A) (L := L) C (wireSourceSite C kw) 0 = some (.src ⟨kw, hne⟩) := by
    dsimp only [wireSourceSite]
    by_cases hk : kw.val < n
    · rw [dif_pos hk]; dsimp only [baseArcIncidentCover]
      have hkeq : (⟨kw.val, by omega⟩ : Fin (n + C.numGates)) = kw := Fin.ext rfl
      simp only [hkeq, dif_pos hne]
    · rw [dif_neg hk]; dsimp only [baseArcIncidentCover]
      have hkeq : (⟨n + (kw.val - n), by omega⟩ : Fin (n + C.numGates)) = kw :=
        Fin.ext (by dsimp only; omega)
      simp only [hkeq, dif_pos hne]
  dsimp only [baseArcOutList]
  rw [show List.finRange 3 = [0, 1, 2] by decide, ig_filterMap_cons, h0]
  dsimp only
  have hs : baseArcSrc hL hfit C (.src ⟨kw, hne⟩) = wireSourceSite C kw := rfl
  rw [dif_pos hs, Option.toList_some, List.singleton_append, List.idxOf_cons_self]

lemma chainSite_inList_eq {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) (c : WireConsumer n C.numGates) :
    let kw := consumerWire C c
    let idx := consumerChainIdx C c
    ∃ (e0 : BaseCircuitArc n C.numGates eu w L C)
      (hd0 : baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C e0 = .chainSite c),
      baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.chainSite c) = [⟨e0, hd0⟩] ∧
      (if _h0 : idx = 0 then
        ∃ hs0 : baseArcSrc hL hfit C e0 = wireSourceSite C kw,
          (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (wireSourceSite C kw)).idxOf
            ⟨e0, hs0⟩ = 0
      else
        let cp := (wireUses C kw)[idx - 1]'(by
          dsimp only [kw, idx]; have := consumerChainIdx_lt C c; omega)
        ∃ hs0 : baseArcSrc hL hfit C e0 = .chainSite cp,
          (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.chainSite cp)).idxOf
            ⟨e0, hs0⟩ = 0) := by
  intro kw idx
  have hmem : c ∈ wireUses C kw := (mem_wireUses_iff C kw c).mpr rfl
  have hne : wireUses C kw ≠ [] := List.ne_nil_of_mem hmem
  have hidx_lt : idx < (wireUses C kw).length := consumerChainIdx_lt C c
  have h2d : baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.tap c) ≠ .chainSite c := by
    cases c <;> simp [baseArcDst, consumerTargetSite]
  have hcov_in : ∀ (e0 : BaseCircuitArc n C.numGates eu w L C)
      (hd0 : baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C e0 = .chainSite c),
      baseArcIncidentCover (eBeta := eBeta) (eHigh := eHigh) (eu := eu) (w := w)
        (A := A) (L := L) C (.chainSite c) 0 = some e0 →
      baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.chainSite c) = [⟨e0, hd0⟩] := by
    intro e0 hd0 hcov0
    dsimp only [baseArcInList]
    rw [show List.finRange 3 = [0, 1, 2] by decide]
    simp only [ig_filterMap_cons, List.filterMap_nil, List.append_nil]
    rw [hcov0]; dsimp only [baseArcIncidentCover]
    by_cases hc : idx + 1 < (wireUses C kw).length
    · have hne_c : baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.chain ⟨c, hc⟩) ≠
          .chainSite c := fun h => baseArc_loopless hL hfit C _ h
      rw [dif_pos hc]; dsimp only; rw [dif_pos hd0, dif_neg hne_c, dif_neg h2d]; rfl
    · rw [dif_neg hc]; dsimp only; rw [dif_pos hd0, dif_neg h2d]; rfl
  by_cases h0 : idx = 0
  · have hd0 : baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.src ⟨kw, hne⟩) =
        .chainSite c := by
      have hhd : (wireUses C kw).head hne = c := by
        rw [List.head_eq_getElem]
        have hg : (wireUses C kw)[idx]'hidx_lt = c :=
          List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmem)
        simp only [h0] at hg; exact hg
      dsimp only [baseArcDst]; rw [hhd]
    refine ⟨.src ⟨kw, hne⟩, hd0, ?_, ?_⟩
    · exact hcov_in _ hd0 (by dsimp only [baseArcIncidentCover]; rw [dif_pos h0, dif_pos hne])
    · rw [dif_pos h0]
      exact ⟨rfl, ig_wireSource_outList_zero hL hfit C kw hne⟩
  · set cp := (wireUses C kw)[idx - 1]'(by omega)
    have hpwire : consumerWire C cp = kw := (mem_wireUses_iff C kw cp).mp (List.getElem_mem _)
    have hpidx : consumerChainIdx C cp = idx - 1 := by
      dsimp only [consumerChainIdx]; rw [hpwire]
      exact (wireUses_nodup C kw).idxOf_getElem (idx - 1) (by omega)
    have hplt : consumerChainIdx C cp + 1 < (wireUses C (consumerWire C cp)).length := by
      rw [hpwire, hpidx]; omega
    have hd0 : baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.chain ⟨cp, hplt⟩) =
        .chainSite c := by
      dsimp only [baseArcDst]
      have heq : (wireUses C (consumerWire C cp))[consumerChainIdx C cp + 1]'hplt = c := by
        simp_rw [hpwire, hpidx, show idx - 1 + 1 = idx by omega]
        exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmem)
      rw [heq]
    refine ⟨.chain ⟨cp, hplt⟩, hd0, ?_, ?_⟩
    · exact hcov_in _ hd0 (by dsimp only [baseArcIncidentCover]; rw [dif_neg h0, dif_pos hplt])
    · rw [dif_neg h0]
      refine ⟨rfl, ?_⟩
      rw [chainSite_outList_eq, dif_pos hplt, List.idxOf_cons_self]

def fillInitSiteClobbers : List ℕ :=
  [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8, dvAcc1, dvAcc2,
    dvP0, dvP1, dvP2, dvP3, dvTmpC, dvTmpD, dvTmpE, dvTmpF,
    dvAux0, dvAux1, dvAux2, dvAux3, dvAux4, dvJ, dvJBnd]

lemma baseArc64InNum_val_eq_of_val_eq {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n)
    {a₁ a₂ : BaseArc64 eBeta eHigh eu w A L hL hfit C} (h : a₁ = a₂)
    {v₁ v₂ : CircuitSite n C.numGates × Fin 2}
    (hv₁ : baseArc64Dst (eBeta := eBeta) (eHigh := eHigh) (hL := hL) (hfit := hfit)
      (C := C) a₁ = v₁)
    (hv₂ : baseArc64Dst (eBeta := eBeta) (eHigh := eHigh) (hL := hL) (hfit := hfit)
      (C := C) a₂ = v₂) :
    (baseArc64InNum (eBeta := eBeta) (eHigh := eHigh) hL hfit C v₁ ⟨a₁, hv₁⟩).val =
      (baseArc64InNum (eBeta := eBeta) (eHigh := eHigh) hL hfit C v₂ ⟨a₂, hv₂⟩).val := by
  subst h; obtain rfl : v₁ = v₂ := hv₁.symm.trans hv₂; rfl

lemma baseArc64_real_spec64 {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) (site sDst : CircuitSite n C.numGates)
    (e : BaseCircuitArc n C.numGates eu w L C)
    (hs : baseArcSrc hL hfit C e = site)
    (hd : baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C e = sDst)
    (hOut : Fin 64)
    (hGet : (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site)[hOut.val]? =
      some ⟨e, hs⟩) :
    let G0w := pairedInitGraphWith eBeta eHigh eu w A L hL hfit C
    let inH := (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C sDst).idxOf ⟨e, hd⟩
    ∀ side : Fin 2,
      G0w.dst ((site, side), hOut) = (sDst, side) ∧
      (G0w.inSlot ((site, side), hOut)).val = inH ∧
      (finVecEquiv eHigh (G0w.displ ((site, side), hOut))).val =
        if side = 0 then (finVecEquiv eHigh (baseArcDispl (eBeta := eBeta) C e)).val else 0 := by
  intro G0w inH side
  have hlt : hOut.val < (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).length :=
    by by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hGet; cases hGet
  rcases baseArc64_outArc_spec (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, side) hOut with
    ⟨hD, hI, hDisp⟩
  dsimp only [G0w]
  rw [hD, hI, hDisp]
  by_cases hsd : side = 0
  · subst side
    have hlen : hOut.val <
        (baseArc64OutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 0)).length := by
      rw [baseArc64OutList_length]; exact hOut.isLt
    have ha : (baseArc64OutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 0))[
        hOut.val]'hlen = ⟨.real e, Prod.ext hs rfl⟩ := by
      apply Option.some.inj; rw [← List.getElem?_eq_getElem hlen]
      dsimp only [baseArc64OutList]
      rw [List.getElem?_append_left (by simp only [List.length_append, List.length_map]; omega),
        List.getElem?_append_left (by simp only [List.length_map]; exact hlt),
        List.getElem?_map, hGet]; rfl
    have ha' : ((baseArc64OutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 0))[
        hOut.val]'hlen).1 = .real e := congrArg Subtype.val ha
    have hd64 : baseArc64Dst (eBeta := eBeta) (eHigh := eHigh) (hL := hL) (hfit := hfit)
        (C := C) (.real e) = (sDst, 0) := by
      change (baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C e, (0 : Fin 2)) = (sDst, 0)
      rw [hd]
    exact ⟨by rw [ha']; exact hd64,
      (baseArc64InNum_val_eq_of_val_eq hL hfit C ha' rfl hd64).trans
        (baseArc64InNum_real (eBeta := eBeta) (eHigh := eHigh) hL hfit C sDst e hd).1,
      by rw [ha', if_pos rfl]; rfl⟩
  · have hsd1 : side = 1 := Fin.ext (by
      have hne0 : side.val ≠ 0 := fun h => hsd (Fin.ext h)
      have hlt2 := side.isLt; change side.val = 1; omega)
    subst side
    have hlen : hOut.val <
        (baseArc64OutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 1)).length := by
      rw [baseArc64OutList_length]; exact hOut.isLt
    have ha : (baseArc64OutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 1))[
        hOut.val]'hlen = ⟨.mirrorOut e, Prod.ext hs rfl⟩ := by
      apply Option.some.inj; rw [← List.getElem?_eq_getElem hlen]
      dsimp only [baseArc64OutList]
      rw [List.getElem?_append_left (by simp only [List.length_append, List.length_map]; omega),
        List.getElem?_append_left (by simp only [List.length_map]; exact hlt),
        List.getElem?_map, hGet]; rfl
    have ha' : ((baseArc64OutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 1))[
        hOut.val]'hlen).1 = .mirrorOut e := congrArg Subtype.val ha
    have hd64 : baseArc64Dst (eBeta := eBeta) (eHigh := eHigh) (hL := hL) (hfit := hfit)
        (C := C) (.mirrorOut e) = (sDst, 1) := by
      change (baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C e, (1 : Fin 2)) = (sDst, 1)
      rw [hd]
    exact ⟨by rw [ha']; exact hd64,
      (baseArc64InNum_val_eq_of_val_eq hL hfit C ha' rfl hd64).trans
        (baseArc64InNum_real (eBeta := eBeta) (eHigh := eHigh) hL hfit C sDst e hd).2,
      by rw [ha', if_neg (by decide)]; simp [baseArc64Displ, finVecEquiv_zero_val]⟩

lemma baseArc64_shadow_spec64 {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) (site sDst : CircuitSite n C.numGates)
    (e : BaseCircuitArc n C.numGates eu w L C)
    (hs : baseArcSrc hL hfit C e = sDst)
    (hd : baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C e = site)
    (idx : ℕ) (hOut : Fin 64)
    (hOutEq : hOut.val = (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).length +
      idx)
    (hGet : (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site)[idx]? =
      some ⟨e, hd⟩) :
    let G0w := pairedInitGraphWith eBeta eHigh eu w A L hL hfit C
    let inH := (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C sDst).length +
      (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C sDst).idxOf ⟨e, hs⟩
    ∀ side : Fin 2,
      G0w.dst ((site, side), hOut) = (sDst, side) ∧
      (G0w.inSlot ((site, side), hOut)).val = inH ∧
      (finVecEquiv eHigh (G0w.displ ((site, side), hOut))).val = 0 := by
  intro G0w inH side
  have hlt : idx < (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).length :=
    by by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hGet; cases hGet
  have hsub : hOut.val -
      (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).length = idx := by omega
  rcases baseArc64_outArc_spec (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, side) hOut with
    ⟨hD, hI, hDisp⟩
  dsimp only [G0w]
  rw [hD, hI, hDisp]
  by_cases hsd : side = 0
  · subst side
    have hlen : hOut.val <
        (baseArc64OutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 0)).length := by
      rw [baseArc64OutList_length]; exact hOut.isLt
    have ha : (baseArc64OutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 0))[
        hOut.val]'hlen = ⟨.shadow e, Prod.ext hd rfl⟩ := by
      apply Option.some.inj; rw [← List.getElem?_eq_getElem hlen]
      dsimp only [baseArc64OutList]
      rw [List.getElem?_append_left (by simp only [List.length_append, List.length_map]; omega),
        List.getElem?_append_right (by simp only [List.length_map]; omega),
        List.length_map, hsub, List.getElem?_map, hGet]; rfl
    have ha' : ((baseArc64OutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 0))[
        hOut.val]'hlen).1 = .shadow e := congrArg Subtype.val ha
    have hd64 : baseArc64Dst (eBeta := eBeta) (eHigh := eHigh) (hL := hL) (hfit := hfit)
        (C := C) (.shadow e) = (sDst, 0) := by
      change (baseArcSrc hL hfit C e, (0 : Fin 2)) = (sDst, 0)
      rw [hs]
    exact ⟨by rw [ha']; exact hd64,
      (baseArc64InNum_val_eq_of_val_eq hL hfit C ha' rfl hd64).trans
        (baseArc64InNum_shadow (eBeta := eBeta) (eHigh := eHigh) hL hfit C sDst e hs).1,
      by rw [ha']; simp [baseArc64Displ, finVecEquiv_zero_val]⟩
  · have hsd1 : side = 1 := Fin.ext (by
      have hne0 : side.val ≠ 0 := fun h => hsd (Fin.ext h)
      have hlt2 := side.isLt; change side.val = 1; omega)
    subst side
    have hlen : hOut.val <
        (baseArc64OutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 1)).length := by
      rw [baseArc64OutList_length]; exact hOut.isLt
    have ha : (baseArc64OutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 1))[
        hOut.val]'hlen = ⟨.mirrorIn e, Prod.ext hd rfl⟩ := by
      apply Option.some.inj; rw [← List.getElem?_eq_getElem hlen]
      dsimp only [baseArc64OutList]
      rw [List.getElem?_append_left (by simp only [List.length_append, List.length_map]; omega),
        List.getElem?_append_right (by simp only [List.length_map]; omega),
        List.length_map, hsub, List.getElem?_map, hGet]; rfl
    have ha' : ((baseArc64OutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 1))[
        hOut.val]'hlen).1 = .mirrorIn e := congrArg Subtype.val ha
    have hd64 : baseArc64Dst (eBeta := eBeta) (eHigh := eHigh) (hL := hL) (hfit := hfit)
        (C := C) (.mirrorIn e) = (sDst, 1) := by
      change (baseArcSrc hL hfit C e, (1 : Fin 2)) = (sDst, 1)
      rw [hs]
    exact ⟨by rw [ha']; exact hd64,
      (baseArc64InNum_val_eq_of_val_eq hL hfit C ha' rfl hd64).trans
        (baseArc64InNum_shadow (eBeta := eBeta) (eHigh := eHigh) hL hfit C sDst e hs).2,
      by rw [ha']; simp [baseArc64Displ, finVecEquiv_zero_val]⟩

lemma evalMemStmt_mirrorPair_arc64 {w R A u n eBeta eHigh eu L : ℕ}
    {Dc : ℕ → ℕ} (hw : 8 ≤ w) (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n)
    {graphP : ℕ} (h300 : 300 ≤ graphP)
    (hGrW : graphP + 6 * (64 * (2 * (n + 3 * C.numGates + 2))) < 2 ^ w)
    (site sDst : CircuitSite n C.numGates) (hOut inH : Fin 64) (displVal : ℕ)
    (hDisplW : displVal < 2 ^ w)
    (hSpec64 : ∀ side : Fin 2,
      let G0w := pairedInitGraphWith eBeta eHigh eu w A L hL hfit C
      G0w.dst ((site, side), hOut) = (sDst, side) ∧
      (G0w.inSlot ((site, side), hOut)).val = inH.val ∧
      (finVecEquiv eHigh (G0w.displ ((site, side), hOut))).val =
        if side = 0 then displVal else 0)
    {sSrcE outHE sDstE inHE displE : HExpr} {wm om : ℕ → ℕ} {rem : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hCur : wm dvCurGraph = graphP)
    (hD0 : sSrcE.depth ≤ 31) (hD1 : outHE.depth ≤ 31) (hD2 : sDstE.depth ≤ 31)
    (hD3 : inHE.depth ≤ 31) (hD4 : displE.depth ≤ 31)
    (hV0 : sSrcE.VarsIn 32 (2 ^ w)) (hV1 : outHE.VarsIn 32 (2 ^ w))
    (hV2 : sDstE.VarsIn 32 (2 ^ w)) (hV3 : inHE.VarsIn 32 (2 ^ w))
    (hV4 : displE.VarsIn 32 (2 ^ w))
    (hE0 : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvAux0, dvAux1, dvAux2, dvAux3, dvAux4, dvTmpC] →
      wm' x = wm x) → sSrcE.LoadsGe 32 w R A Dc wm' ∧
      evalHExpr w R A Dc wm' sSrcE = some ((siteFinEquiv n C.numGates).symm site).val)
    (hE1 : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvAux0, dvAux1, dvAux2, dvAux3, dvAux4, dvTmpC] →
      wm' x = wm x) → outHE.LoadsGe 32 w R A Dc wm' ∧
      evalHExpr w R A Dc wm' outHE = some hOut.val)
    (hE2 : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvAux0, dvAux1, dvAux2, dvAux3, dvAux4, dvTmpC] →
      wm' x = wm x) → sDstE.LoadsGe 32 w R A Dc wm' ∧
      evalHExpr w R A Dc wm' sDstE = some ((siteFinEquiv n C.numGates).symm sDst).val)
    (hE3 : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvAux0, dvAux1, dvAux2, dvAux3, dvAux4, dvTmpC] →
      wm' x = wm x) → inHE.LoadsGe 32 w R A Dc wm' ∧
      evalHExpr w R A Dc wm' inHE = some inH.val)
    (hE4 : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvAux0, dvAux1, dvAux2, dvAux3, dvAux4, dvTmpC] →
      wm' x = wm x) → displE.LoadsGe 32 w R A Dc wm' ∧
      evalHExpr w R A Dc wm' displE = some displVal)
    (hrem : writeMirrorPairCost w sSrcE outHE sDstE inHE displE ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hWriteGraphMirrorPair sSrcE outHE sDstE inHE displE) wm om rem =
        some (wm', om, rem') ∧
      rem - writeMirrorPairCost w sSrcE outHE sDstE inHE displE ≤ rem' ∧
      (∀ side : Fin 2, Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm'
        site side hOut) ∧
      (∀ s' : CircuitSite n C.numGates, ∀ sd' : Fin 2, ∀ h' : Fin 64,
        (s' ≠ site ∨ h' ≠ hOut) →
        Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm s' sd' h' →
        Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm' s' sd' h') ∧
      (∀ x, 32 ≤ x → x ∉ [dvAux0, dvAux1, dvAux2, dvAux3, dvAux4, dvTmpC] →
        (x < graphP ∨ graphP + 6 * (64 * (2 * (n + 3 * C.numGates + 2))) ≤ x) →
        wm' x = wm x) := by
  have hsSrc_lt := ((siteFinEquiv n C.numGates).symm site).isLt
  have hsDst_lt := ((siteFinEquiv n C.numGates).symm sDst).isLt
  have ho_lt := hOut.isLt
  have hi_lt := inH.isLt
  obtain ⟨w', r', e', hr', a0, a1, a2, b3, b4, b5, c0, c1, c2, d3, d4, d5, fr'⟩ :=
    evalMemStmt_hWriteGraphMirrorPair (om := om) (rem := rem) hw h300 ho_lt hi_lt hDisplW
      (by omega) (by omega) hwm hCur hD0 hD1 hD2 hD3 hD4 hV0 hV1 hV2 hV3 hV4
      hE0 hE1 hE2 hE3 hE4 hrem
  refine ⟨w', r', e', hr', ?_, ?_, fun x hx hn hgr => fr' x hx hn (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)⟩
  · refine mirrorPair_arc64WrittenOK C site hOut fun side => ?_
    rcases hSpec64 side with ⟨hd, hi, hdp⟩
    dsimp only
    rw [hd, hi, hdp, baseXEquiv_symm_val, baseXEquiv_symm_val]
    fin_cases side
    · simpa using And.intro a0 ⟨a1, a2, b3, b4, b5⟩
    · simpa using And.intro c0 ⟨c1, c2, d3, d4, d5⟩
  · intro s' sd' h' hsne hA
    refine arc64_pair2_disjoint_frame (s₀ := site) (h₀ := hOut) hsne (fun x hgx hx => ?_) hA
    rcases hSpec64 0 with ⟨hd0, hi0, _⟩
    rcases hSpec64 1 with ⟨hd1, hi1, _⟩
    rw [hd0, hi0, hd1, hi1, baseXEquiv_symm_val, baseXEquiv_symm_val, baseXEquiv_symm_val,
      baseXEquiv_symm_val] at hx
    exact fr' x (by omega) (ig_not_mem (B := 300) (by decide) (by omega))
      (by simpa [Fin.val_zero, Fin.val_one, Nat.add_zero] using hx)

private lemma ig_mp_arc64 {w n eBeta eHigh eu L : ℕ}
    (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 12 ≤ w) (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n)
    {graphP : ℕ} (h300 : 300 ≤ graphP)
    (hGrW : graphP + 6 * (64 * (2 * (n + 3 * C.numGates + 2))) < 2 ^ w)
    (site sDst : CircuitSite n C.numGates) (hOut inH : Fin 64) (displVal : ℕ)
    (hDisplW : displVal < 2 ^ w)
    (hSpec64 : ∀ side : Fin 2,
      let G0w := pairedInitGraphWith eBeta eHigh eu w A L hL hfit C
      G0w.dst ((site, side), hOut) = (sDst, side) ∧
      (G0w.inSlot ((site, side), hOut)).val = inH.val ∧
      (finVecEquiv eHigh (G0w.displ ((site, side), hOut))).val =
        if side = 0 then displVal else 0)
    (sSrcE outHE sDstE inHE displE : HExpr) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ)
    (hwm : ∀ a, wm a < 2 ^ w) (hCur : wm dvCurGraph = graphP)
    (hE0 : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvAux0, dvAux1, dvAux2, dvAux3, dvAux4, dvTmpC] →
      wm' x = wm x) →
      evalHExpr w R A Dc wm' sSrcE = some ((siteFinEquiv n C.numGates).symm site).val)
    (hE1 : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvAux0, dvAux1, dvAux2, dvAux3, dvAux4, dvTmpC] →
      wm' x = wm x) → evalHExpr w R A Dc wm' outHE = some hOut.val)
    (hE2 : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvAux0, dvAux1, dvAux2, dvAux3, dvAux4, dvTmpC] →
      wm' x = wm x) →
      evalHExpr w R A Dc wm' sDstE = some ((siteFinEquiv n C.numGates).symm sDst).val)
    (hE3 : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvAux0, dvAux1, dvAux2, dvAux3, dvAux4, dvTmpC] →
      wm' x = wm x) → evalHExpr w R A Dc wm' inHE = some inH.val)
    (hE4 : ∀ wm', (∀ x, 32 ≤ x → x ∉ [dvAux0, dvAux1, dvAux2, dvAux3, dvAux4, dvTmpC] →
      wm' x = wm x) → evalHExpr w R A Dc wm' displE = some displVal)
    (hrem : writeMirrorPairCost w sSrcE outHE sDstE inHE displE ≤ rem)
    (hD : sSrcE.depth ≤ 31 ∧ outHE.depth ≤ 31 ∧ sDstE.depth ≤ 31 ∧ inHE.depth ≤ 31 ∧
      displE.depth ≤ 31 := by decide)
    (hV : igVarsInB 32 300 sSrcE = true ∧ igVarsInB 32 300 outHE = true ∧
      igVarsInB 32 300 sDstE = true ∧ igVarsInB 32 300 inHE = true ∧
      igVarsInB 32 300 displE = true := by decide)
    (hNL : igNoLoadB sSrcE = true ∧ igNoLoadB outHE = true ∧ igNoLoadB sDstE = true ∧
      igNoLoadB inHE = true ∧ igNoLoadB displE = true := by decide) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hWriteGraphMirrorPair sSrcE outHE sDstE inHE displE) wm om rem =
        some (wm', om, rem') ∧
      rem ≤ rem' + writeMirrorPairCost w sSrcE outHE sDstE inHE displE ∧
      (∀ a, wm' a < 2 ^ w) ∧
      (∀ side : Fin 2, Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm'
        site side hOut) ∧
      (∀ s' : CircuitSite n C.numGates, ∀ sd' : Fin 2, ∀ h' : Fin 64,
        (s' ≠ site ∨ h' ≠ hOut) →
        Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm s' sd' h' →
        Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm' s' sd' h') ∧
      (∀ x, 32 ≤ x → x ∉ [dvAux0, dvAux1, dvAux2, dvAux3, dvAux4, dvTmpC] →
        (x < graphP ∨ graphP + 6 * (64 * (2 * (n + 3 * C.numGates + 2))) ≤ x) →
        wm' x = wm x) := by
  have h300w : 300 ≤ 2 ^ w := le_trans (by decide)
    (le_trans (by decide : 4096 ≤ 2 ^ 12) (Nat.pow_le_pow_right (by decide) hw))
  obtain ⟨wm', rem', hev, hr, hok, hpr, hfr⟩ :=
    evalMemStmt_mirrorPair_arc64 (R := R) (A := A) (u := u) (Dc := Dc)
      (om := om) (rem := rem) (by omega) hL hfit C h300 hGrW
      site sDst hOut inH displVal hDisplW hSpec64 hwm hCur
      hD.1 hD.2.1 hD.2.2.1 hD.2.2.2.1 hD.2.2.2.2
      (ig_varsIn h300w hV.1) (ig_varsIn h300w hV.2.1) (ig_varsIn h300w hV.2.2.1)
      (ig_varsIn h300w hV.2.2.2.1) (ig_varsIn h300w hV.2.2.2.2)
      (fun m hm => ⟨ig_loadsGe hNL.1, hE0 m hm⟩)
      (fun m hm => ⟨ig_loadsGe hNL.2.1, hE1 m hm⟩)
      (fun m hm => ⟨ig_loadsGe hNL.2.2.1, hE2 m hm⟩)
      (fun m hm => ⟨ig_loadsGe hNL.2.2.2.1, hE3 m hm⟩)
      (fun m hm => ⟨ig_loadsGe hNL.2.2.2.2, hE4 m hm⟩) hrem
  exact ⟨wm', rem', hev, Nat.sub_le_iff_le_add.mp hr,
    (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm' om rem' hev hwm).2, hok, hpr, hfr⟩

lemma evalMemStmt_hFillInitSite_outSite {w R A u n eBeta eHigh eu L : ℕ}
    {Dc : ℕ → ℕ} (hw : 12 ≤ w) (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) {hp0 graphP : ℕ} {wm om : ℕ → ℕ} {rem : ℕ}
    (hCI : CircuitInfoMemOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C hp0 wm) (h300 : 300 ≤ hp0)
    (hCI_lt : wm dvTermSPtr + 2 * (n + 3 * C.numGates + 2) ≤ graphP)
    (hGrW : graphP + 6 * (64 * (2 * (n + 3 * C.numGates + 2))) < 2 ^ w)
    (hwm : ∀ a, wm a < 2 ^ w) (hCur : wm dvCurGraph = graphP)
    (hI : wm dvI = n + 3 * C.numGates + 1) (hTB : wm dvTmpB = 2 * C.numGates + 1)
    (hTE : wm dvTmpE = 0) (hTF : wm dvTmpF = 0)
    (hrem : writeMirrorPairCost w (eV dvI) (eV dvTmpF) (eSub (eV dvI) (eC 1))
        (eAdd (eV dvTmpD) (eV dvTmp2)) (eC 0) + 100 * w + 1000 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mSeqList [
        hAssign dvTmpD (eSub (eV dvTmpB) (eC 1)),
        hAssign dvTmp2 (eLoad (eAdd (eAdd (eV dvArcPtr) (eMul (eC 3) (eV dvTmpB)))
          (eV dvTmpD))),
        hIfZero (eXor (eV dvTmp2) (eV dvTmpB)) (hAssign dvTmp2 (eC 0))
          (hAssign dvTmp2 (eC 1)),
        hAssign dvTmpD (eLoad (eAdd (eAdd (eV dvTermSPtr) (eV dvTermBase))
          (eSub (eV dvI) (eC 1)))),
        hWriteGraphMirrorPair (eV dvI) (eV dvTmpF) (eSub (eV dvI) (eC 1))
          (eAdd (eV dvTmpD) (eV dvTmp2)) (eC 0),
        hAssign dvTmpF (eAdd (eV dvTmpF) (eC 1))
      ]) wm om rem = some (wm', om, rem') ∧
      rem - (writeMirrorPairCost w (eV dvI) (eV dvTmpF) (eSub (eV dvI) (eC 1))
        (eAdd (eV dvTmpD) (eV dvTmp2)) (eC 0) + 100 * w + 1000) ≤ rem' ∧
      wm' dvTmpE = 0 ∧ wm' dvTmpF = 1 ∧
      (∀ side : Fin 2, Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm'
        .outSite side 0) ∧
      (∀ s' : CircuitSite n C.numGates, ∀ sd' : Fin 2, ∀ h' : Fin 64,
        (s' ≠ .outSite ∨ h' ≠ 0) →
        Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm s' sd' h' →
        Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm' s' sd' h') ∧
      (∀ x, 32 ≤ x → x ∉ fillInitSiteClobbers →
        (x < graphP ∨ graphP + 6 * (64 * (2 * (n + 3 * C.numGates + 2))) ≤ x) →
        wm' x = wm x) := by
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ (w - 1) * 2 = 2 ^ w := by rw [← Nat.pow_succ]; congr 1; omega
  have hwu := hCI.hpLo_le; have hwp := hCI.wuCnt_ptr; have hap := hCI.arc_ptr
  have hg300 : 300 ≤ graphP := by omega
  set numSites := n + 3 * C.numGates + 2
  set numCons := 2 * C.numGates + 1
  set cOut : Fin numCons := ⟨2 * C.numGates, by omega⟩
  have hcons_eq : consFinEquiv n C.numGates cOut = .circOut := by
    simp only [consFinEquiv, Equiv.coe_fn_mk, cOut, dif_neg (by omega : ¬ 2 * C.numGates <
      C.numGates), dif_neg (Nat.lt_irrefl _)]
  obtain ⟨w1, r1, e1, hr1, hw1_lt, hv1, fr1⟩ :=
    ig_assign R A u Dc (by omega) h2_12 dvTmpD om rem hwm
      (evalHExpr_sub (ig_eV hTB) (ig_eC (c := 1) (by omega)) (by omega) (by omega) (by omega))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr1
  have h1_td : w1 dvTmpD = 2 * C.numGates := by rw [hv1]; dsimp only [numCons]; omega
  obtain ⟨w2, r2, e2, hr2, hw2_lt, hv2, fr2⟩ :=
    ig_assign_load R A u Dc (by omega) h2_12 dvTmp2 om r1 hw1_lt
      (evalHExpr_add
        (evalHExpr_add (ig_eV (fr1 dvArcPtr (by decide) (by decide)))
          (evalHExpr_mul (ig_eC (c := 3) (by omega))
            (ig_eV ((fr1 dvTmpB (by decide) (by decide)).trans hTB))
            (by omega) (by omega)) (by omega))
        (ig_eV h1_td) (by omega))
      (by omega) (fr1 _ (by omega) (ig_ne300 (by omega)))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr2
  obtain ⟨w3, r3, e3, hr3, hw3_lt, hv3, fr3⟩ :=
    ig_ifZero_xor01 R A u Dc hw om r2 hw2_lt hv2
      ((fr2 dvTmpB (by decide) (by decide)).trans ((fr1 dvTmpB (by decide) (by decide)).trans hTB))
      (by omega)
  set hasNext := consumerChainIdx C .circOut + 1 < (wireUses C (consumerWire C .circOut)).length
  have h3_t2 : w3 dvTmp2 = if hasNext then 1 else 0 := by
    rw [hv3]
    have hcn := hCI.cNext_eq cOut
    dsimp only at hcn; rw [hcons_eq] at hcn
    change (if wm (wm dvArcPtr + 3 * numCons + cOut.val) = numCons then 0 else 1) = _
    rw [hcn]
    by_cases hn : hasNext
    · rw [dif_pos hn, if_pos hn, if_neg (Nat.ne_of_lt (Fin.isLt _))]
    · rw [dif_neg hn, if_neg hn, if_pos rfl]
  have hk3 : ∀ x, 32 ≤ x → x ∉ [dvTmpD, dvTmp2] → w3 x = wm x := fun x hx hn =>
    (fr3 x hx (fun h => hn (by simp [h]))).trans
      ((fr2 x hx (fun h => hn (by simp [h]))).trans (fr1 x hx (fun h => hn (by simp [h]))))
  set sPrev : Fin numSites := ⟨n + 3 * C.numGates, by omega⟩
  have hsPrev_symm : (siteFinEquiv n C.numGates).symm (.chainSite .circOut) = sPrev := rfl
  have hsPrev_eq : siteFinEquiv n C.numGates sPrev = .chainSite .circOut := by
    rw [← hsPrev_symm, Equiv.apply_symm_apply]
  have hdIn_mem : w3 (wm dvTermSPtr + numSites + (n + 3 * C.numGates + 1 - 1)) =
      (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.chainSite .circOut)).length := by
    rw [show n + 3 * C.numGates + 1 - 1 = sPrev.val from rfl,
      hk3 _ (by omega) (ig_not_mem (B := 300) (by decide) (by omega))]
    have := hCI.siteDIn_eq sPrev; rwa [hsPrev_eq] at this
  obtain ⟨w4, r4, e4, hr4, hw4_lt, hv4, fr4⟩ :=
    ig_assign_load R A u Dc (by omega) h2_12 dvTmpD om r3 hw3_lt
      (evalHExpr_add
        (evalHExpr_add (ig_eV (hk3 dvTermSPtr (by decide) (by decide)))
          (ig_eV ((hk3 dvTermBase (by decide) (by decide)).trans hCI.numSites_eq)) (by omega))
        (evalHExpr_sub (ig_eV ((hk3 dvI (by decide) (by decide)).trans hI))
          (ig_eC (c := 1) (by omega)) (by omega) (by omega) (by omega)) (by omega))
      (by omega) hdIn_mem (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr4
  have hk4 : ∀ x, 32 ≤ x → x ∉ [dvTmpD, dvTmp2] → w4 x = wm x := fun x hx hn =>
    (fr4 x hx (fun h => hn (by simp [h]))).trans (hk3 x hx hn)
  have h4_t2 : w4 dvTmp2 = if hasNext then 1 else 0 :=
    (fr4 dvTmp2 (by decide) (by decide)).trans h3_t2
  have hdIn1 := (baseArcOutIn_chainSite_len (eBeta := eBeta) (eHigh := eHigh) hL hfit C .circOut).2
  set inHVal := (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
    (.chainSite .circOut)).length + (if hasNext then 1 else 0)
  have hinH_lt : inHVal < 64 := by dsimp only [inHVal]; rw [hdIn1]; split_ifs <;> omega
  have hout_inL : (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C .outSite)[0]? =
      some ⟨.tap .circOut, rfl⟩ := by
    dsimp only [baseArcInList]
    rw [show List.finRange 3 = [0, 1, 2] by decide]
    simp [baseArcIncidentCover, baseArcDst, consumerTargetSite]; rfl
  have hSpec := baseArc64_shadow_spec64 (eBeta := eBeta) (eHigh := eHigh) hL hfit C .outSite
    (.chainSite .circOut) (.tap .circOut)
    rfl rfl 0 0 (by simp [(baseArcOutIn_outSite_len hL hfit C).1]) hout_inL
  have hSpec' : ∀ side : Fin 2,
      (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).dst ((.outSite, side), (0 : Fin 64)) =
        (.chainSite .circOut, side) ∧
      ((pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).inSlot
        ((.outSite, side), (0 : Fin 64))).val = inHVal ∧
      (finVecEquiv eHigh ((pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).displ
        ((.outSite, side), (0 : Fin 64)))).val = if side = 0 then 0 else 0 := fun side => by
    rcases hSpec side with ⟨a, b, c_⟩
    exact ⟨a, by rw [b, chainSite_tap_idxOf], by rw [c_]; split_ifs <;> rfl⟩
  obtain ⟨w5, r5, e5, hr5, hw5_lt, h5_ok, h5_pr, fr5⟩ :=
    ig_mp_arc64 R A u Dc hw hL hfit C hg300 hGrW .outSite (.chainSite .circOut) 0
      ⟨inHVal, hinH_lt⟩ 0
      (by omega) hSpec' (eV dvI) (eV dvTmpF) (eSub (eV dvI) (eC 1))
      (eAdd (eV dvTmpD) (eV dvTmp2)) (eC 0) om r4 hw4_lt
      ((hk4 dvCurGraph (by decide) (by decide)).trans hCur)
      (fun m hm => ig_eV ((hm dvI (by decide) (by decide)).trans
        ((hk4 dvI (by decide) (by decide)).trans hI)))
      (fun m hm => ig_eV ((hm dvTmpF (by decide) (by decide)).trans
        ((hk4 dvTmpF (by decide) (by decide)).trans hTF)))
      (fun m hm => evalHExpr_sub
        (ig_eV ((hm dvI (by decide) (by decide)).trans
          ((hk4 dvI (by decide) (by decide)).trans hI)))
        (ig_eC (c := 1) (by omega)) (by omega) (by omega) (by omega))
      (fun m hm => evalHExpr_add
        (ig_eV ((hm dvTmpD (by decide) (by decide)).trans hv4))
        (ig_eV ((hm dvTmp2 (by decide) (by decide)).trans h4_t2)) (by omega))
      (fun _ _ => ig_eC (by omega)) (by omega)
  have h5_tf : w5 dvTmpF = 0 :=
    (fr5 dvTmpF (by decide) (by decide) (Or.inl (ig_lt300 hg300))).trans
      ((hk4 dvTmpF (by decide) (by decide)).trans hTF)
  obtain ⟨w6, r6, e6, hr6, _, hv6, fr6⟩ :=
    ig_assign R A u Dc (by omega) h2_12 dvTmpF om r5 hw5_lt
      (evalHExpr_add (ig_eV h5_tf) (ig_eC (c := 1) (by omega)) (by omega))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr6
  have hev := hMemStmt_seq_eq (by omega) hwm e1
    (hMemStmt_seq_eq (by omega) hw1_lt e2
      (hMemStmt_seq_eq (by omega) hw2_lt e3
        (hMemStmt_seq_eq (by omega) hw3_lt e4
          (hMemStmt_seq_eq (by omega) hw4_lt e5 e6))))
  refine ⟨w6, r6, hev,
    Nat.sub_le_iff_le_add.mpr (by linarith only [hr1, hr2, hr3, hr4, hr5, hr6]),
    (fr6 dvTmpE (by decide) (by decide)).trans
      ((fr5 dvTmpE (by decide) (by decide) (Or.inl (ig_lt300 hg300))).trans
        ((hk4 dvTmpE (by decide) (by decide)).trans hTE)),
    hv6,
    fun sd => ig_arc_frame_one hg300 (h5_ok sd) fr6,
    fun s' sd' h' hne hA => ig_arc_frame_one hg300
      (h5_pr s' sd' h' hne (ig_arc_frame_sc hg300 hA hk4)) fr6,
    fun x hx hn hg => (fr6 x hx (fun h => hn (by simp [fillInitSiteClobbers, h]))).trans
      ((fr5 x hx (ig_not_mem_sub hn) hg).trans (hk4 x hx (ig_not_mem_sub hn)))⟩

lemma inPin_lists_of_traceSlot {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) (k : Fin n) :
    let srcP : List { e : BaseCircuitArc n C.numGates eu w L C //
        baseArcSrc hL hfit C e = .inPin k } :=
      if hwu : wireUses C ⟨k.val, by omega⟩ ≠ [] then
        [⟨.src ⟨⟨k.val, by omega⟩, hwu⟩, by simp [baseArcSrc, wireSourceSite]⟩]
      else []
    let outL := baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.inPin k)
    let inL := baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.inPin k)
    match traceBitSlotInfo w A (2 ^ eu) L k.val with
    | none => outL = srcP ∧ inL = []
    | some (.local0 j d b) =>
        ∃ hS : baseArcSrc hL hfit C (.localTrace j d b) = .inPin k,
          outL = srcP ++ [⟨.localTrace j d b, hS⟩] ∧ inL = []
    | some (.local1 j d b) =>
        ∃ hD : baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.localTrace j d b) =
            .inPin k,
          outL = srcP ∧ inL = [⟨.localTrace j d b, hD⟩]
    | some (.commSend j m d b) =>
        ∃ hS : baseArcSrc hL hfit C (.commTrace j m d b) = .inPin k,
          outL = srcP ++ [⟨.commTrace j m d b, hS⟩] ∧ inL = []
    | some (.commRecv j m d b) =>
        let mask := (diagMaskList L).getD m.val 0
        let mJ := (mask / 2 ^ (eBeta + eHigh)) % 2 ^ eu
        let j' : Fin (2 ^ eu) :=
          ⟨j.val ^^^ mJ, Nat.xor_lt_two_pow j.isLt (Nat.mod_lt _ (Nat.two_pow_pos _))⟩
        ∃ hD : baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.commTrace j' m d b) =
            .inPin k,
          outL = srcP ∧ inL = [⟨.commTrace j' m d b, hD⟩] := by
  intro srcP outL inL
  have hout_raw : outL = srcP ++ Option.toList (match baseArcIncidentCover
      (eBeta := eBeta) (eHigh := eHigh) (eu := eu) (w := w) (A := A) (L := L) C (.inPin k) 1 with
      | some e => if h : baseArcSrc hL hfit C e = .inPin k then some ⟨e, h⟩ else none
      | none => none) := by
    dsimp only [outL, baseArcOutList]
    rw [show List.finRange 3 = [0, 1, 2] by decide]
    simp only [ig_filterMap_cons, List.filterMap_nil, List.append_nil]
    have h2 : baseArcIncidentCover (eBeta := eBeta) (eHigh := eHigh) (eu := eu) (w := w)
        (A := A) (L := L) C (.inPin k) 2 = none := rfl
    rw [h2]; simp only [Option.toList_none, List.append_nil]
    congr 1; dsimp only [srcP, baseArcIncidentCover]
    by_cases h : wireUses C ⟨k.val, by omega⟩ = [] <;> simp [h, baseArcSrc, wireSourceSite]
  have hin_raw : inL = Option.toList (match baseArcIncidentCover
      (eBeta := eBeta) (eHigh := eHigh) (eu := eu) (w := w) (A := A) (L := L) C (.inPin k) 1 with
      | some e => if h : baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C e = .inPin k
          then some ⟨e, h⟩ else none
      | none => none) := by
    dsimp only [inL, baseArcInList]
    rw [show List.finRange 3 = [0, 1, 2] by decide]
    simp only [ig_filterMap_cons, List.filterMap_nil, List.append_nil]
    have h2 : baseArcIncidentCover (eBeta := eBeta) (eHigh := eHigh) (eu := eu) (w := w)
        (A := A) (L := L) C (.inPin k) 2 = none := rfl
    have h0 : baseArcIncidentCover (eBeta := eBeta) (eHigh := eHigh) (eu := eu) (w := w)
          (A := A) (L := L) C (.inPin k) 0 = none ∨
        ∃ e0, baseArcIncidentCover (eBeta := eBeta) (eHigh := eHigh) (eu := eu) (w := w)
          (A := A) (L := L) C (.inPin k) 0 = some e0 ∧
          baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C e0 ≠ .inPin k := by
      dsimp only [baseArcIncidentCover]
      by_cases h : wireUses C ⟨k.val, by omega⟩ = []
      · left; exact dif_neg (fun hn => hn h)
      · right; exact ⟨.src ⟨⟨k.val, by omega⟩, h⟩, dif_pos h, by intro he; cases he⟩
    rcases h0 with h0 | ⟨e0, h0, hne0⟩
    · rw [h0, h2]; simp only [Option.toList_none, List.append_nil, List.nil_append]
      apply congrArg Option.toList
      cases baseArcIncidentCover (eBeta := eBeta) (eHigh := eHigh) (eu := eu) (w := w)
        (A := A) (L := L) C (.inPin k) 1 with
      | none => rfl
      | some _ => dsimp only
    · rw [h0, h2]; dsimp only; rw [dif_neg hne0]
      simp only [Option.toList_none, List.append_nil, List.nil_append]
      apply congrArg Option.toList
      cases baseArcIncidentCover (eBeta := eBeta) (eHigh := eHigh) (eu := eu) (w := w)
        (A := A) (L := L) C (.inPin k) 1 with
      | none => rfl
      | some _ => dsimp only
  dsimp only [baseArcIncidentCover] at hout_raw hin_raw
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
    rw [htb] at hout_raw hin_raw ⊢
    by_cases hs0 : slot = 0
    · rw [if_pos hs0] at hout_raw hin_raw ⊢
      let e : BaseCircuitArc n C.numGates eu w L C :=
        .localTrace ⟨j, hj_lt⟩ ⟨d, hd_lt⟩ ⟨b, hb_lt⟩
      have hS : baseArcSrc hL hfit C e = .inPin k :=
        congrArg CircuitSite.inPin (Fin.ext (by dsimp only; rw [← hs0]; exact hk_eq.symm))
      have hD : baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C e ≠ .inPin k :=
        fun h => baseArc_loopless hL hfit C e (h.trans hS.symm)
      exact ⟨hS, by simpa [e, hS] using hout_raw, by simpa [e, hD] using hin_raw⟩
    · rw [if_neg hs0] at hout_raw hin_raw ⊢
      by_cases hs1 : slot = 1
      · rw [if_pos hs1] at hout_raw hin_raw ⊢
        let e : BaseCircuitArc n C.numGates eu w L C :=
          .localTrace ⟨j, hj_lt⟩ ⟨d, hd_lt⟩ ⟨b, hb_lt⟩
        have hD : baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C e = .inPin k :=
          congrArg CircuitSite.inPin (Fin.ext (by dsimp only; rw [← hs1]; exact hk_eq.symm))
        have hS : baseArcSrc hL hfit C e ≠ .inPin k :=
          fun h => baseArc_loopless hL hfit C e (hD.trans h.symm)
        exact ⟨hD, by simpa [e, hS] using hout_raw, by simpa [e, hD] using hin_raw⟩
      · rw [if_neg hs1] at hout_raw hin_raw ⊢
        by_cases hm : (slot - 2) / 2 < 2 * L - 1
        · rw [dif_pos hm] at hout_raw hin_raw ⊢
          by_cases hpar : slot % 2 = 0
          · rw [if_pos hpar] at hout_raw hin_raw ⊢
            let e : BaseCircuitArc n C.numGates eu w L C :=
              .commTrace ⟨j, hj_lt⟩ ⟨(slot - 2) / 2, hm⟩ ⟨d, hd_lt⟩ ⟨b, hb_lt⟩
            have hS : baseArcSrc hL hfit C e = .inPin k :=
              congrArg CircuitSite.inPin (Fin.ext (by
                dsimp only; rw [show 2 + 2 * ((slot - 2) / 2) = slot by omega]; exact hk_eq.symm))
            have hD : baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C e ≠ .inPin k :=
              fun h => baseArc_loopless hL hfit C e (h.trans hS.symm)
            exact ⟨hS, by simpa [e, hS] using hout_raw, by simpa [e, hD] using hin_raw⟩
          · rw [if_neg hpar] at hout_raw hin_raw ⊢
            set mJ := ((diagMaskList L).getD ((slot - 2) / 2) 0 / 2 ^ (eBeta + eHigh)) % 2 ^ eu
            have hjx : j ^^^ mJ < 2 ^ eu :=
              Nat.xor_lt_two_pow hj_lt (Nat.mod_lt _ (Nat.two_pow_pos _))
            let e : BaseCircuitArc n C.numGates eu w L C :=
              .commTrace ⟨j ^^^ mJ, hjx⟩ ⟨(slot - 2) / 2, hm⟩ ⟨d, hd_lt⟩ ⟨b, hb_lt⟩
            have hD : baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C e = .inPin k := by
              refine congrArg CircuitSite.inPin (Fin.ext ?_)
              change traceInputBitIdx w A (2 ^ eu) L ((j ^^^ mJ) ^^^ mJ)
                (3 + 2 * ((slot - 2) / 2)) d b = k.val
              rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero,
                show 3 + 2 * ((slot - 2) / 2) = slot by omega]
              exact hk_eq.symm
            have hS : baseArcSrc hL hfit C e ≠ .inPin k :=
              fun h => baseArc_loopless hL hfit C e (hD.trans h.symm)
            refine ⟨hD, ?_, ?_⟩
            · change outL = srcP ++ Option.toList (if h : baseArcSrc hL hfit C e = .inPin k
                then some ⟨e, h⟩ else none) at hout_raw
              rw [dif_neg hS, Option.toList_none, List.append_nil] at hout_raw
              exact hout_raw
            · change inL = Option.toList (if h :
                  baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C e = .inPin k
                then some ⟨e, h⟩ else none) at hin_raw
              rw [dif_pos hD, Option.toList_some] at hin_raw
              exact hin_raw
        · rw [dif_neg hm] at hout_raw hin_raw ⊢
          exact ⟨by simpa using hout_raw, by simpa using hin_raw⟩
  · rw [traceBitSlotInfo_eq_none hcond] at hout_raw hin_raw ⊢
    exact ⟨by simpa using hout_raw, by simpa using hin_raw⟩

private lemma ig_chainSite_tapDst {w R A u n eBeta eHigh eu L : ℕ}
    {Dc : ℕ → ℕ} (hw : 12 ≤ w) (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) {cIdx : ℕ} (hcIdx : cIdx < 2 * C.numGates + 1)
    (hNS_half : n + 3 * C.numGates + 2 < 2 ^ (w - 1))
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) (hwm : ∀ a, wm a < 2 ^ w)
    (hTD : wm dvTmpD = cIdx) (hN : wm dvN = n) (hNG : wm dvNumGates = C.numGates)
    (hTB : wm dvTermBase = n + 3 * C.numGates + 2) (hrem : 66 * w + 600 ≤ rem) :
    let c := consFinEquiv n C.numGates ⟨cIdx, hcIdx⟩
    let sTapDst := consumerTargetSite C c
    let inTap := (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C sTapDst).idxOf
      ⟨.tap c, rfl⟩
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (hIfZero (eUlt (eV dvTmpD) (eV dvNumGates))
          (hIfZero (eUlt (eV dvTmpD) (eMul (eC 2) (eV dvNumGates)))
            (mSeqList [hAssign dvTmp2 (eSub (eV dvTermBase) (eC 1)), hAssign dvTmp3 (eC 0)])
            (mSeqList [hAssign dvTmp2 (eAdd (eV dvN) (eSub (eV dvTmpD) (eV dvNumGates))),
              hAssign dvTmp3 (eC 1)]))
          (mSeqList [hAssign dvTmp2 (eAdd (eV dvN) (eV dvTmpD)), hAssign dvTmp3 (eC 0)]))
        wm om rem = some (wm', om, rem') ∧
      rem ≤ rem' + (66 * w + 600) ∧
      (∀ a, wm' a < 2 ^ w) ∧
      wm' dvTmp2 = ((siteFinEquiv n C.numGates).symm sTapDst).val ∧
      wm' dvTmp3 = inTap ∧ inTap < 64 ∧
      (∀ x, 32 ≤ x → x ∉ [dvTmp2, dvTmp3] → wm' x = wm x) := by
  intro c sTapDst inTap
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ (w - 1) * 2 = 2 ^ w := by rw [← Nat.pow_succ]; congr 1; omega
  obtain ⟨wt, rt, et, hrt, hwt_lt, frt⟩ :=
    ig_ifZero R A u Dc (by omega) h2_12
      (hIfZero (eUlt (eV dvTmpD) (eMul (eC 2) (eV dvNumGates)))
        (mSeqList [hAssign dvTmp2 (eSub (eV dvTermBase) (eC 1)), hAssign dvTmp3 (eC 0)])
        (mSeqList [hAssign dvTmp2 (eAdd (eV dvN) (eSub (eV dvTmpD) (eV dvNumGates))),
          hAssign dvTmp3 (eC 1)]))
      (mSeqList [hAssign dvTmp2 (eAdd (eV dvN) (eV dvTmpD)), hAssign dvTmp3 (eC 0)])
      om rem hwm (evalHExpr_ult (ig_eV hTD) (ig_eV hNG)) (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrt
  by_cases hc1 : cIdx < C.numGates
  · rw [if_pos hc1, if_neg (by decide)] at et
    obtain ⟨wa, ra, ea, hra, hwa_lt, hva, fra⟩ :=
      ig_assign R A u Dc (by omega) h2_12 dvTmp2 om rt hwt_lt
        (evalHExpr_add (ig_eV ((frt dvN (by decide)).trans hN))
          (ig_eV ((frt dvTmpD (by decide)).trans hTD)) (by omega))
        (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hra
    obtain ⟨wb, rb, eb, hrb, hwb_lt, hvb, frb⟩ :=
      ig_assign R A u Dc (by omega) h2_12 dvTmp3 om ra hwa_lt (ig_eC (c := 0) (by omega))
        (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hrb
    have hce : c = .gateIn1 ⟨cIdx, hc1⟩ := by
      simp only [c, consFinEquiv, Equiv.coe_fn_mk, dif_pos hc1]
    have hin0 : inTap = 0 := by
      let f : WireConsumer n C.numGates → ℕ := fun x =>
        (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
          (consumerTargetSite C x)).idxOf ⟨.tap x, rfl⟩
      change f c = 0; rw [hce]
      have hidx : (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
          (.gateSite ⟨cIdx, hc1⟩)).idxOf ⟨.tap (.gateIn1 ⟨cIdx, hc1⟩), rfl⟩ = 0 := by
        rw [gateSite_inList_eq, List.idxOf_cons_self]
      exact hidx
    refine ⟨wb, rb, et.trans (hMemStmt_seq_eq (by omega) hwt_lt ea eb),
      by linarith only [hrt, hra, hrb], hwb_lt, ?_, hvb.trans hin0.symm, by omega,
      fun x hx hn => (frb x hx (fun h => hn (by simp [h]))).trans
        ((fra x hx (fun h => hn (by simp [h]))).trans (frt x hx))⟩
    rw [frb dvTmp2 (by decide) (by decide), hva]; dsimp only [sTapDst]; rw [hce]; rfl
  · rw [if_neg hc1, if_pos rfl] at et
    obtain ⟨wt2, rt2, et2, hrt2, hwt2_lt, frt2⟩ :=
      ig_ifZero R A u Dc (by omega) h2_12
        (mSeqList [hAssign dvTmp2 (eSub (eV dvTermBase) (eC 1)), hAssign dvTmp3 (eC 0)])
        (mSeqList [hAssign dvTmp2 (eAdd (eV dvN) (eSub (eV dvTmpD) (eV dvNumGates))),
          hAssign dvTmp3 (eC 1)])
        om rt hwt_lt
        (evalHExpr_ult (ig_eV ((frt dvTmpD (by decide)).trans hTD))
          (evalHExpr_mul (ig_eC (c := 2) (by omega))
            (ig_eV ((frt dvNumGates (by decide)).trans hNG)) (by omega) (by omega)))
        (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hrt2
    have hft : ∀ x, 32 ≤ x → wt2 x = wm x := fun x hx => (frt2 x hx).trans (frt x hx)
    by_cases hc2 : cIdx < 2 * C.numGates
    · rw [if_pos hc2, if_neg (by decide)] at et2
      obtain ⟨wa, ra, ea, hra, hwa_lt, hva, fra⟩ :=
        ig_assign R A u Dc (by omega) h2_12 dvTmp2 om rt2 hwt2_lt
          (evalHExpr_add (ig_eV ((hft dvN (by decide)).trans hN))
            (evalHExpr_sub (ig_eV ((hft dvTmpD (by decide)).trans hTD))
              (ig_eV ((hft dvNumGates (by decide)).trans hNG))
              (by omega) (by omega) (by omega)) (by omega))
          (by dsimp only [hExprCost]; omega)
      dsimp only [hExprCost] at hra
      obtain ⟨wb, rb, eb, hrb, hwb_lt, hvb, frb⟩ :=
        ig_assign R A u Dc (by omega) h2_12 dvTmp3 om ra hwa_lt (ig_eC (c := 1) (by omega))
          (by dsimp only [hExprCost]; omega)
      dsimp only [hExprCost] at hrb
      have hce : c = .gateIn2 ⟨cIdx - C.numGates, by omega⟩ := by
        simp only [c, consFinEquiv, Equiv.coe_fn_mk, dif_neg hc1, dif_pos hc2]
      have hin1 : inTap = 1 := by
        let f : WireConsumer n C.numGates → ℕ := fun x =>
          (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
            (consumerTargetSite C x)).idxOf ⟨.tap x, rfl⟩
        change f c = 1; rw [hce]
        have hidx : (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
            (.gateSite ⟨cIdx - C.numGates, by omega⟩)).idxOf
            ⟨.tap (.gateIn2 ⟨cIdx - C.numGates, by omega⟩), rfl⟩ = 1 := by
          rw [gateSite_inList_eq,
            List.idxOf_cons_ne _ (by intro h; have := congrArg Subtype.val h; cases this),
            List.idxOf_cons_self]
        exact hidx
      refine ⟨wb, rb, et.trans (et2.trans (hMemStmt_seq_eq (by omega) hwt2_lt ea eb)),
        by linarith only [hrt, hrt2, hra, hrb], hwb_lt, ?_, hvb.trans hin1.symm, by omega,
        fun x hx hn => (frb x hx (fun h => hn (by simp [h]))).trans
          ((fra x hx (fun h => hn (by simp [h]))).trans (hft x hx))⟩
      rw [frb dvTmp2 (by decide) (by decide), hva]; dsimp only [sTapDst]; rw [hce]; rfl
    · rw [if_neg hc2, if_pos rfl] at et2
      obtain ⟨wa, ra, ea, hra, hwa_lt, hva, fra⟩ :=
        ig_assign R A u Dc (by omega) h2_12 dvTmp2 om rt2 hwt2_lt
          (evalHExpr_sub (ig_eV ((hft dvTermBase (by decide)).trans hTB))
            (ig_eC (c := 1) (by omega)) (by omega) (by omega) (by omega))
          (by dsimp only [hExprCost]; omega)
      dsimp only [hExprCost] at hra
      obtain ⟨wb, rb, eb, hrb, hwb_lt, hvb, frb⟩ :=
        ig_assign R A u Dc (by omega) h2_12 dvTmp3 om ra hwa_lt (ig_eC (c := 0) (by omega))
          (by dsimp only [hExprCost]; omega)
      dsimp only [hExprCost] at hrb
      have hce : c = .circOut := by
        simp only [c, consFinEquiv, Equiv.coe_fn_mk, dif_neg hc1, dif_neg hc2]
      have hin0 : inTap = 0 := by
        let f : WireConsumer n C.numGates → ℕ := fun x =>
          (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
            (consumerTargetSite C x)).idxOf ⟨.tap x, rfl⟩
        change f c = 0; rw [hce]
        have hl := (baseArcOutIn_outSite_len (eBeta := eBeta) (eHigh := eHigh) hL hfit C).2
        have hm := List.idxOf_lt_length_iff.mpr (baseArcInList_mem (eBeta := eBeta)
          (eHigh := eHigh) hL hfit C .outSite ⟨.tap .circOut, rfl⟩)
        have hidx : (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C .outSite).idxOf
            ⟨.tap .circOut, rfl⟩ = 0 := by omega
        exact hidx
      refine ⟨wb, rb, et.trans (et2.trans (hMemStmt_seq_eq (by omega) hwt2_lt ea eb)),
        by linarith only [hrt, hrt2, hra, hrb], hwb_lt, ?_, hvb.trans hin0.symm, by omega,
        fun x hx hn => (frb x hx (fun h => hn (by simp [h]))).trans
          ((fra x hx (fun h => hn (by simp [h]))).trans (hft x hx))⟩
      rw [frb dvTmp2 (by decide) (by decide), hva]; dsimp only [sTapDst]; rw [hce]; rfl

private lemma ig_chainSite_prev {w R A u n eBeta eHigh eu L : ℕ}
    {Dc : ℕ → ℕ} (hw : 12 ≤ w) (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) {hp0 graphP cIdx : ℕ} {wm : ℕ → ℕ}
    (hCI : CircuitInfoMemOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C hp0 wm) (h300 : 300 ≤ hp0)
    (hCI_lt : wm dvTermSPtr + 2 * (n + 3 * C.numGates + 2) ≤ graphP)
    (hGrW : graphP + 6 * (64 * (2 * (n + 3 * C.numGates + 2))) < 2 ^ w)
    (hcIdx : cIdx < 2 * C.numGates + 1)
    (om : ℕ → ℕ) (rem : ℕ) (hwm : ∀ a, wm a < 2 ^ w)
    (hTD : wm dvTmpD = cIdx) (hTA : wm dvTmpA = n + C.numGates)
    (hTB : wm dvTmpB = 2 * C.numGates + 1)
    (hT2 : wm dvTmp2 = consumerChainIdx C (consFinEquiv n C.numGates ⟨cIdx, hcIdx⟩))
    (hrem : 66 * w + 500 ≤ rem) :
    let c := consFinEquiv n C.numGates ⟨cIdx, hcIdx⟩
    ∃ (e0 : BaseCircuitArc n C.numGates eu w L C)
      (hd0 : baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C e0 = .chainSite c)
      (wm' : ℕ → ℕ) (rem' : ℕ),
      baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.chainSite c) = [⟨e0, hd0⟩] ∧
      (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
        (baseArcSrc hL hfit C e0)).idxOf ⟨e0, rfl⟩ = 0 ∧
      evalMemStmt w R A u Dc
        (hIfZero (eV dvTmp2)
          (hAssign dvTmp2 (eLoad (eAdd (eV dvArcPtr) (eV dvTmpD))))
          (mSeqList [
            hAssign dvTmp2 (eLoad (eAdd (eAdd (eV dvArcPtr) (eMul (eC 2) (eV dvTmpB)))
              (eV dvTmpD))),
            hAssign dvTmp2 (eAdd (eV dvTmpA) (eV dvTmp2)) ]))
        wm om rem = some (wm', om, rem') ∧
      rem ≤ rem' + (66 * w + 500) ∧
      (∀ a, wm' a < 2 ^ w) ∧
      wm' dvTmp2 = ((siteFinEquiv n C.numGates).symm (baseArcSrc hL hfit C e0)).val ∧
      (∀ x, 32 ≤ x → x ≠ dvTmp2 → wm' x = wm x) := by
  intro c
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ (w - 1) * 2 = 2 ^ w := by rw [← Nat.pow_succ]; congr 1; omega
  have hwu := hCI.hpLo_le; have hwp := hCI.wuCnt_ptr; have hap := hCI.arc_ptr
  set cFin : Fin (2 * C.numGates + 1) := ⟨cIdx, hcIdx⟩
  obtain ⟨e0, hd0, hinL, hsrc⟩ :=
    chainSite_inList_eq (eBeta := eBeta) (eHigh := eHigh) hL hfit C c
  obtain ⟨wt, rt, et, hrt, hwt_lt, frt⟩ :=
    ig_ifZero R A u Dc (by omega) h2_12
      (hAssign dvTmp2 (eLoad (eAdd (eV dvArcPtr) (eV dvTmpD))))
      (mSeqList [
        hAssign dvTmp2 (eLoad (eAdd (eAdd (eV dvArcPtr) (eMul (eC 2) (eV dvTmpB))) (eV dvTmpD))),
        hAssign dvTmp2 (eAdd (eV dvTmpA) (eV dvTmp2)) ])
      om rem hwm (ig_eV hT2) (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrt
  by_cases hz : consumerChainIdx C c = 0
  · rw [if_pos hz] at et; rw [dif_pos hz] at hsrc
    rcases hsrc with ⟨hs0, hidx0⟩
    obtain ⟨wb, rb, eb, hrb, hwb_lt, hvb, frb⟩ :=
      ig_assign_load R A u Dc (by omega) h2_12 dvTmp2 om rt hwt_lt
        (evalHExpr_add (ig_eV (frt dvArcPtr (by decide)))
          (ig_eV ((frt dvTmpD (by decide)).trans hTD)) (by omega))
        (by omega) ((frt _ (by omega)).trans (hCI.cWire_eq cFin))
        (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hrb
    have hidx0' : (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
        (baseArcSrc hL hfit C e0)).idxOf ⟨e0, rfl⟩ = 0 := by
      have hc : ∀ {s1 s2 : CircuitSite n C.numGates} (_ : s1 = s2)
          (h1 : baseArcSrc hL hfit C e0 = s1) (h2 : baseArcSrc hL hfit C e0 = s2),
          (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C s1).idxOf ⟨e0, h1⟩ =
            (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C s2).idxOf ⟨e0, h2⟩ := by
        rintro _ _ rfl _ _; rfl
      exact (hc hs0 rfl hs0).trans hidx0
    refine ⟨e0, hd0, wb, rb, hinL, hidx0', et.trans eb, by linarith only [hrt, hrb],
      hwb_lt, ?_, fun x hx hn => (frb x hx hn).trans (frt x hx)⟩
    rw [hvb, hs0]
    set kw := consumerWire C c
    dsimp only [wireSourceSite]
    by_cases hk : kw.val < n
    · rw [dif_pos hk]; rfl
    · rw [dif_neg hk]; simp only [siteFinEquiv, Equiv.coe_fn_symm_mk]; omega
  · rw [if_neg hz] at et; rw [dif_neg hz] at hsrc
    dsimp only at hsrc
    rcases hsrc with ⟨hs0, hidx0⟩
    set cp := (wireUses C (consumerWire C c))[consumerChainIdx C c - 1]'(by
      have := consumerChainIdx_lt C c; omega)
    have hcp : wm (wm dvArcPtr + 2 * (2 * C.numGates + 1) + cIdx) =
        ((consFinEquiv n C.numGates).symm cp).val := by
      have h := hCI.cPrev_eq cFin; dsimp only at h; rwa [dif_neg hz] at h
    obtain ⟨wa, ra, ea, hra, hwa_lt, hva, fra⟩ :=
      ig_assign_load R A u Dc (by omega) h2_12 dvTmp2 om rt hwt_lt
        (evalHExpr_add
          (evalHExpr_add (ig_eV (frt dvArcPtr (by decide)))
            (evalHExpr_mul (ig_eC (c := 2) (by omega))
              (ig_eV ((frt dvTmpB (by decide)).trans hTB)) (by omega) (by omega)) (by omega))
          (ig_eV ((frt dvTmpD (by decide)).trans hTD)) (by omega))
        (by omega) ((frt _ (by omega)).trans hcp)
        (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hra
    have hcp_lt := ((consFinEquiv n C.numGates).symm cp).isLt
    obtain ⟨wb, rb, eb, hrb, hwb_lt, hvb, frb⟩ :=
      ig_assign R A u Dc (by omega) h2_12 dvTmp2 om ra hwa_lt
        (evalHExpr_add
          (ig_eV ((fra dvTmpA (by decide) (by decide)).trans ((frt dvTmpA (by decide)).trans hTA)))
          (ig_eV hva) (by omega))
        (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hrb
    have hidx0' : (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
        (baseArcSrc hL hfit C e0)).idxOf ⟨e0, rfl⟩ = 0 := by
      have hc : ∀ {s1 s2 : CircuitSite n C.numGates} (_ : s1 = s2)
          (h1 : baseArcSrc hL hfit C e0 = s1) (h2 : baseArcSrc hL hfit C e0 = s2),
          (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C s1).idxOf ⟨e0, h1⟩ =
            (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C s2).idxOf ⟨e0, h2⟩ := by
        rintro _ _ rfl _ _; rfl
      exact (hc hs0 rfl hs0).trans hidx0
    refine ⟨e0, hd0, wb, rb, hinL, hidx0',
      et.trans (hMemStmt_seq_eq (by omega) hwt_lt ea eb),
      by linarith only [hrt, hra, hrb], hwb_lt, ?_,
      fun x hx hn => (frb x hx hn).trans ((fra x hx hn).trans (frt x hx))⟩
    rw [hvb, hs0, ig_site_chain_symm]

lemma evalMemStmt_hFillInitSite_chainSite {w R A u n eBeta eHigh eu L : ℕ}
    {Dc : ℕ → ℕ} (hw : 12 ≤ w) (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) {hp0 graphP : ℕ} {wm om : ℕ → ℕ} {rem : ℕ}
    (hCI : CircuitInfoMemOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C hp0 wm) (h300 : 300 ≤ hp0)
    (hCI_lt : wm dvTermSPtr + 2 * (n + 3 * C.numGates + 2) ≤ graphP)
    (hGrW : graphP + 6 * (64 * (2 * (n + 3 * C.numGates + 2))) < 2 ^ w)
    (hwm : ∀ a, wm a < 2 ^ w) (hCur : wm dvCurGraph = graphP)
    {cIdx : ℕ} (hcIdx : cIdx < 2 * C.numGates + 1)
    (hI : wm dvI = n + C.numGates + cIdx) (hN : wm dvN = n)
    (hNG : wm dvNumGates = C.numGates) (hTA : wm dvTmpA = n + C.numGates)
    (hTB : wm dvTmpB = 2 * C.numGates + 1) (hTE : wm dvTmpE = 0)
    (hTF : wm dvTmpF = (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
      (.chainSite (consFinEquiv n C.numGates ⟨cIdx, hcIdx⟩))).length)
    (hrem : 2700 * w + 16500 ≤ rem) :
    let c := consFinEquiv n C.numGates ⟨cIdx, hcIdx⟩
    let dOut := (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.chainSite c)).length
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mSeqList [
        hAssign dvTmpD (eSub (eV dvI) (eV dvTmpA)),
        hAssign dvTmp2 (eLoad (eAdd (eAdd (eV dvArcPtr) (eV dvTmpB)) (eV dvTmpD))),
        hIfZero (eV dvTmp2)
          (hAssign dvTmp2 (eLoad (eAdd (eV dvArcPtr) (eV dvTmpD))))
          (mSeqList [
            hAssign dvTmp2 (eLoad (eAdd (eAdd (eV dvArcPtr) (eMul (eC 2) (eV dvTmpB)))
              (eV dvTmpD))),
            hAssign dvTmp2 (eAdd (eV dvTmpA) (eV dvTmp2))
          ]),
        hAssign dvTmp3 (eLoad (eAdd (eAdd (eV dvTermSPtr) (eV dvTermBase)) (eV dvTmp2))),
        hWriteGraphMirrorPair (eV dvI) (eV dvTmpF) (eV dvTmp2) (eV dvTmp3) (eC 0),
        hAssign dvTmpF (eAdd (eV dvTmpF) (eC 1)),
        hAssign dvTmp2 (eLoad (eAdd (eAdd (eV dvArcPtr) (eMul (eC 3) (eV dvTmpB))) (eV dvTmpD))),
        hIfZero (eXor (eV dvTmp2) (eV dvTmpB)) .nop (mSeqList [
          hWriteGraphMirrorPair (eV dvI) (eV dvTmpE) (eAdd (eV dvTmpA) (eV dvTmp2))
            (eC 0) (eC 0),
          hAssign dvTmpE (eAdd (eV dvTmpE) (eC 1))
        ]),
        hIfZero (eUlt (eV dvTmpD) (eV dvNumGates))
          (hIfZero (eUlt (eV dvTmpD) (eMul (eC 2) (eV dvNumGates)))
            (mSeqList [
              hAssign dvTmp2 (eSub (eV dvTermBase) (eC 1)),
              hAssign dvTmp3 (eC 0)
            ])
            (mSeqList [
              hAssign dvTmp2 (eAdd (eV dvN) (eSub (eV dvTmpD) (eV dvNumGates))),
              hAssign dvTmp3 (eC 1)
            ]))
          (mSeqList [
            hAssign dvTmp2 (eAdd (eV dvN) (eV dvTmpD)),
            hAssign dvTmp3 (eC 0)
          ]),
        hWriteGraphMirrorPair (eV dvI) (eV dvTmpE) (eV dvTmp2) (eV dvTmp3) (eC 0),
        hAssign dvTmpE (eAdd (eV dvTmpE) (eC 1))
      ]) wm om rem = some (wm', om, rem') ∧
      rem - (2700 * w + 16500) ≤ rem' ∧
      wm' dvTmpE = dOut ∧ wm' dvTmpF = dOut + 1 ∧
      (∀ h : Fin 64, h.val < dOut + 1 → ∀ side : Fin 2,
        Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm'
          (.chainSite c) side h) ∧
      (∀ s' : CircuitSite n C.numGates, ∀ sd' : Fin 2, ∀ h' : Fin 64,
        (s' ≠ .chainSite c ∨ dOut + 1 ≤ h'.val) →
        Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm s' sd' h' →
        Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm' s' sd' h') ∧
      (∀ x, 32 ≤ x → x ∉ fillInitSiteClobbers →
        (x < graphP ∨ graphP + 6 * (64 * (2 * (n + 3 * C.numGates + 2))) ≤ x) →
        wm' x = wm x) := by
  intro c dOut
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ (w - 1) * 2 = 2 ^ w := by rw [← Nat.pow_succ]; congr 1; omega
  have hwu := hCI.hpLo_le; have hwp := hCI.wuCnt_ptr; have hap := hCI.arc_ptr
  have hg300 : 300 ≤ graphP := by omega
  set numSites := n + 3 * C.numGates + 2
  set numCons := 2 * C.numGates + 1
  set cFin : Fin numCons := ⟨cIdx, hcIdx⟩
  have hc_site : ((siteFinEquiv n C.numGates).symm (.chainSite c)).val = n + C.numGates + cIdx :=
    siteFinEquiv_symm_chain cFin
  set hasNext := consumerChainIdx C c + 1 < (wireUses C (consumerWire C c)).length
  have hdOut_val : dOut = if hasNext then 2 else 1 :=
    (baseArcOutIn_chainSite_len (eBeta := eBeta) (eHigh := eHigh) hL hfit C c).1
  obtain ⟨w1, r1, e1, hr1, hw1_lt, hv1, fr1⟩ :=
    ig_assign R A u Dc (by omega) h2_12 dvTmpD om rem hwm
      (evalHExpr_sub (ig_eV hI) (ig_eV hTA) (by omega) (by omega) (by omega))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr1
  have h1_td : w1 dvTmpD = cIdx := by rw [hv1]; omega
  obtain ⟨w2, r2, e2, hr2, hw2_lt, hv2, fr2⟩ :=
    ig_assign_load R A u Dc (by omega) h2_12 dvTmp2 om r1 hw1_lt
      (evalHExpr_add
        (evalHExpr_add (ig_eV (fr1 dvArcPtr (by decide) (by decide)))
          (ig_eV ((fr1 dvTmpB (by decide) (by decide)).trans hTB)) (by omega))
        (ig_eV h1_td) (by omega))
      (by omega) ((fr1 _ (by omega) (ig_ne300 (by omega))).trans (hCI.cIdx_eq cFin))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr2
  have hk2 : ∀ x, 32 ≤ x → x ∉ [dvTmpD, dvTmp2] → w2 x = wm x := fun x hx hn =>
    (fr2 x hx (fun h => hn (by simp [h]))).trans (fr1 x hx (fun h => hn (by simp [h])))
  obtain ⟨hCI2, hCI2_lt⟩ := ig_ci_frame hCI h300 hCI_lt (fun x hx hn _ => hk2 x hx hn)
  obtain ⟨e0, hd0, w3, r3, hinL_eq, hOutIdx0, e3, hr3, hw3_lt, hv3, fr3⟩ :=
    ig_chainSite_prev (R := R) (A := A) (u := u) (Dc := Dc)
      hw hL hfit C hCI2 h300 hCI2_lt hGrW hcIdx om r2 hw2_lt
      ((fr2 dvTmpD (by decide) (by decide)).trans h1_td)
      ((hk2 dvTmpA (by decide) (by decide)).trans hTA)
      ((hk2 dvTmpB (by decide) (by decide)).trans hTB) hv2 (by omega)
  have hk3 : ∀ x, 32 ≤ x → x ∉ [dvTmpD, dvTmp2] → w3 x = wm x := fun x hx hn =>
    (fr3 x hx (fun h => hn (by simp [h]))).trans (hk2 x hx hn)
  set sPrev := baseArcSrc hL hfit C e0
  set sPrevF := (siteFinEquiv n C.numGates).symm sPrev
  have hdIn_prev : w3 (wm dvTermSPtr + numSites + sPrevF.val) =
      (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C sPrev).length := by
    rw [hk3 _ (by omega) (ig_not_mem (B := 300) (by decide) (by omega))]
    have := hCI.siteDIn_eq sPrevF; rwa [Equiv.apply_symm_apply] at this
  obtain ⟨w4, r4, e4, hr4, hw4_lt, hv4, fr4⟩ :=
    ig_assign_load R A u Dc (by omega) h2_12 dvTmp3 om r3 hw3_lt
      (evalHExpr_add
        (evalHExpr_add (ig_eV (hk3 dvTermSPtr (by decide) (by decide)))
          (ig_eV ((hk3 dvTermBase (by decide) (by decide)).trans hCI.numSites_eq)) (by omega))
        (ig_eV hv3) (by have := sPrevF.isLt; omega))
      (by omega) hdIn_prev (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr4
  have hk4 : ∀ x, 32 ≤ x → x ∉ [dvTmpD, dvTmp2, dvTmp3] → w4 x = wm x := fun x hx hn =>
    (fr4 x hx (fun h => hn (by simp [h]))).trans (hk3 x hx (ig_not_mem_sub hn))
  have hdIn_lt : (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C sPrev).length < 64 := by
    have := baseArcSiteDeg_le_three (eBeta := eBeta) (eHigh := eHigh) hL hfit C sPrev
    rw [← baseArcOutIn_length_add (eBeta := eBeta) (eHigh := eHigh) hL hfit C sPrev] at this
    omega
  set hOut0 : Fin 64 := ⟨dOut, by rw [hdOut_val]; split_ifs <;> omega⟩
  set inH0 : Fin 64 := ⟨_, hdIn_lt⟩
  have hSpec0 := baseArc64_shadow_spec64 (eBeta := eBeta) (eHigh := eHigh) hL hfit C
    (.chainSite c) sPrev e0 rfl hd0 0 hOut0
    (by simp [hOut0, dOut]) (by rw [hinL_eq]; rfl)
  obtain ⟨w5, r5, e5, hr5, hw5_lt, h5_ok, h5_pr, fr5⟩ :=
    ig_mp_arc64 R A u Dc hw hL hfit C hg300 hGrW (.chainSite c) sPrev hOut0 inH0 0 (by omega)
      (fun sd => by
        rcases hSpec0 sd with ⟨a, b, c_⟩
        exact ⟨a, by rw [b, hOutIdx0, Nat.add_zero], by rw [c_]; split_ifs <;> rfl⟩)
      (eV dvI) (eV dvTmpF) (eV dvTmp2) (eV dvTmp3) (eC 0) om r4 hw4_lt
      ((hk4 dvCurGraph (by decide) (by decide)).trans hCur)
      (fun m hm => ig_eV ((hm dvI (by decide) (by decide)).trans
        ((hk4 dvI (by decide) (by decide)).trans (hI.trans hc_site.symm))))
      (fun m hm => ig_eV ((hm dvTmpF (by decide) (by decide)).trans
        ((hk4 dvTmpF (by decide) (by decide)).trans hTF)))
      (fun m hm => ig_eV ((hm dvTmp2 (by decide) (by decide)).trans
        ((fr4 dvTmp2 (by decide) (by decide)).trans hv3)))
      (fun m hm => ig_eV ((hm dvTmp3 (by decide) (by decide)).trans hv4))
      (fun _ _ => ig_eC (by omega))
      (by dsimp only [writeMirrorPairCost, hExprCost]; omega)
  dsimp only [writeMirrorPairCost, hExprCost] at hr5
  have h5_tf : w5 dvTmpF = dOut :=
    (fr5 dvTmpF (by decide) (by decide) (Or.inl (ig_lt300 hg300))).trans
      ((hk4 dvTmpF (by decide) (by decide)).trans hTF)
  obtain ⟨w6, r6, e6, hr6, hw6_lt, hv6, fr6⟩ :=
    ig_assign R A u Dc (by omega) h2_12 dvTmpF om r5 hw5_lt
      (evalHExpr_add (ig_eV h5_tf) (ig_eC (c := 1) (by omega))
        (by have := hOut0.isLt; dsimp only [hOut0] at this; omega))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr6
  have hk6 : ∀ x, 32 ≤ x → x ∉ [dvTmpD, dvTmp2, dvTmp3, dvAux0, dvAux1, dvAux2, dvAux3,
      dvAux4, dvTmpC, dvTmpF] → (x < graphP ∨ graphP + 6 * (64 * (2 * numSites)) ≤ x) →
      w6 x = wm x := fun x hx hn hg =>
    (fr6 x hx (fun h => hn (by simp [h]))).trans
      ((fr5 x hx (ig_not_mem_sub hn) hg).trans (hk4 x hx (ig_not_mem_sub hn)))
  have h6_td : w6 dvTmpD = cIdx := (fr6 dvTmpD (by decide) (by decide)).trans
    ((fr5 dvTmpD (by decide) (by decide) (Or.inl (ig_lt300 hg300))).trans
      ((fr4 dvTmpD (by decide) (by decide)).trans ((fr3 dvTmpD (by decide) (by decide)).trans
        ((fr2 dvTmpD (by decide) (by decide)).trans h1_td))))
  have h6_sc : ∀ s, 32 ≤ s → s < 300 → s ∉ [dvTmpD, dvTmp2, dvTmp3, dvAux0, dvAux1, dvAux2,
      dvAux3, dvAux4, dvTmpC, dvTmpF] → w6 s = wm s :=
    fun s a b hn => hk6 s a hn (Or.inl (by omega))
  obtain ⟨w7, r7, e7, hr7, hw7_lt, hv7, fr7⟩ :=
    ig_assign_load R A u Dc (by omega) h2_12 dvTmp2 om r6 hw6_lt
      (evalHExpr_add
        (evalHExpr_add (ig_eV (h6_sc dvArcPtr (by decide) (by decide) (by decide)))
          (evalHExpr_mul (ig_eC (c := 3) (by omega))
            (ig_eV ((h6_sc dvTmpB (by decide) (by decide) (by decide)).trans hTB))
            (by omega) (by omega)) (by omega))
        (ig_eV h6_td) (by omega))
      (by omega)
      (hk6 _ (by omega) (ig_not_mem (B := 300) (by decide) (by omega)) (Or.inl (by omega)))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr7
  have h7_tb : w7 dvTmpB = numCons := (fr7 dvTmpB (by decide) (by decide)).trans
    ((h6_sc dvTmpB (by decide) (by decide) (by decide)).trans hTB)
  have h7_ta : w7 dvTmpA = n + C.numGates := (fr7 dvTmpA (by decide) (by decide)).trans
    ((h6_sc dvTmpA (by decide) (by decide) (by decide)).trans hTA)
  have h7_i : w7 dvI = n + C.numGates + cIdx := (fr7 dvI (by decide) (by decide)).trans
    ((h6_sc dvI (by decide) (by decide) (by decide)).trans hI)
  have h7_te : w7 dvTmpE = 0 := (fr7 dvTmpE (by decide) (by decide)).trans
    ((h6_sc dvTmpE (by decide) (by decide) (by decide)).trans hTE)
  have h7_cg : w7 dvCurGraph = graphP := (fr7 dvCurGraph (by decide) (by decide)).trans
    ((h6_sc dvCurGraph (by decide) (by decide) (by decide)).trans hCur)
  let s8e : MemStmt := mSeqList [
    hWriteGraphMirrorPair (eV dvI) (eV dvTmpE) (eAdd (eV dvTmpA) (eV dvTmp2)) (eC 0) (eC 0),
    hAssign dvTmpE (eAdd (eV dvTmpE) (eC 1)) ]
  obtain ⟨wt2, rt2, et2, hrt2, hwt2_lt, frt2⟩ :=
    ig_ifZero R A u Dc (by omega) h2_12 .nop s8e om r7 hw7_lt
      (evalHExpr_xor (ig_eV hv7) (ig_eV h7_tb)) (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrt2
  obtain ⟨w8, r8, e8, hr8, hw8_lt, hv8_te, h8_0, h8_pr, fr8⟩ : ∃ w8 r8,
      evalMemStmt w R A u Dc (hIfZero (eXor (eV dvTmp2) (eV dvTmpB)) .nop s8e) w7 om r7 =
        some (w8, om, r8) ∧
      r7 ≤ r8 + (800 * w + 4700) ∧ (∀ a, w8 a < 2 ^ w) ∧
      w8 dvTmpE = (if hasNext then 1 else 0) ∧
      (hasNext → ∀ side : Fin 2, Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C
        graphP w8 (.chainSite c) side 0) ∧
      (∀ s' sd' h', (s' ≠ .chainSite c ∨ h' ≠ 0) →
        Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP w7 s' sd' h' →
        Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP w8 s' sd' h') ∧
      (∀ x, 32 ≤ x → x ∉ [dvAux0, dvAux1, dvAux2, dvAux3, dvAux4, dvTmpC, dvTmpE] →
        (x < graphP ∨ graphP + 6 * (64 * (2 * numSites)) ≤ x) → w8 x = w7 x) := by
    have hcn := hCI.cNext_eq cFin; dsimp only at hcn
    by_cases hn : hasNext
    · set cNext := (wireUses C (consumerWire C c))[consumerChainIdx C c + 1]'hn
      have hcn_v : wm (wm dvArcPtr + 3 * numCons + cIdx) =
          ((consFinEquiv n C.numGates).symm cNext).val := by
        change wm (wm dvArcPtr + 3 * numCons + cFin.val) = _; rw [hcn, dif_pos hn]
      have hcn_lt := ((consFinEquiv n C.numGates).symm cNext).isLt
      rw [if_neg (fun h => by have := ig_xor_eq_zero.mp h; omega)] at et2
      have hin0 : (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
          (.chainSite cNext)).idxOf ⟨.chain ⟨c, hn⟩, rfl⟩ = 0 := by
        have hl := (baseArcOutIn_chainSite_len (eBeta := eBeta) (eHigh := eHigh)
          hL hfit C cNext).2
        have hm := List.idxOf_lt_length_iff.mpr (baseArcInList_mem (eBeta := eBeta)
          (eHigh := eHigh) hL hfit C (.chainSite cNext) ⟨.chain ⟨c, hn⟩, rfl⟩)
        omega
      have hSpec1 := baseArc64_real_spec64 (eBeta := eBeta) (eHigh := eHigh) hL hfit C
        (.chainSite c) (.chainSite cNext)
        (.chain ⟨c, hn⟩) rfl rfl 0 (by rw [chainSite_outList_eq, dif_pos hn]; rfl)
      obtain ⟨w8a, r8a, e8a, hr8a, hw8a_lt, ok8a, pr8a, fr8a⟩ :=
        ig_mp_arc64 R A u Dc hw hL hfit C hg300 hGrW (.chainSite c) (.chainSite cNext) 0 0 0
          (by omega)
          (fun sd => by
            rcases hSpec1 sd with ⟨a, b, c_⟩
            exact ⟨a, b.trans hin0, by
              rw [c_]; split_ifs <;> simp [baseArcDispl, finVecEquiv_zero_val]⟩)
          (eV dvI) (eV dvTmpE) (eAdd (eV dvTmpA) (eV dvTmp2)) (eC 0) (eC 0) om rt2 hwt2_lt
          ((frt2 dvCurGraph (by decide)).trans h7_cg)
          (fun m hm => ig_eV ((hm dvI (by decide) (by decide)).trans
            ((frt2 dvI (by decide)).trans (h7_i.trans hc_site.symm))))
          (fun m hm => ig_eV ((hm dvTmpE (by decide) (by decide)).trans
            ((frt2 dvTmpE (by decide)).trans h7_te)))
          (fun m hm => by
            rw [ig_site_chain_symm]
            exact evalHExpr_add
              (ig_eV ((hm dvTmpA (by decide) (by decide)).trans
                ((frt2 dvTmpA (by decide)).trans h7_ta)))
              (ig_eV ((hm dvTmp2 (by decide) (by decide)).trans
                ((frt2 dvTmp2 (by decide)).trans (hv7.trans hcn_v)))) (by omega))
          (fun _ _ => ig_eC (by omega)) (fun _ _ => ig_eC (by omega))
          (by dsimp only [writeMirrorPairCost, hExprCost]; omega)
      dsimp only [writeMirrorPairCost, hExprCost] at hr8a
      have h8a_te : w8a dvTmpE = 0 :=
        (fr8a dvTmpE (by decide) (by decide) (Or.inl (ig_lt300 hg300))).trans
          ((frt2 dvTmpE (by decide)).trans h7_te)
      obtain ⟨w8b, r8b, e8b, hr8b, hw8b_lt, hv8b, fr8b⟩ :=
        ig_assign R A u Dc (by omega) h2_12 dvTmpE om r8a hw8a_lt
          (evalHExpr_add (ig_eV h8a_te) (ig_eC (c := 1) (by omega)) (by omega))
          (by dsimp only [hExprCost]; omega)
      dsimp only [hExprCost] at hr8b
      exact ⟨w8b, r8b, et2.trans (hMemStmt_seq_eq (by omega) hwt2_lt e8a e8b),
        by linarith only [hrt2, hr8a, hr8b], hw8b_lt, by rw [hv8b, if_pos hn],
        fun _ sd => ig_arc_frame_one hg300 (ok8a sd) fr8b,
        fun s' sd' h' hne hA => ig_arc_frame_one hg300
          (pr8a s' sd' h' hne (ig_arc_frame_ge hA fun x hx => frt2 x (by omega))) fr8b,
        fun x hx hcl hg => (fr8b x hx (fun h => hcl (by simp [h]))).trans
          ((fr8a x hx (ig_not_mem_sub hcl) hg).trans (frt2 x hx))⟩
    · have hcn_v : wm (wm dvArcPtr + 3 * numCons + cIdx) = numCons := by
        change wm (wm dvArcPtr + 3 * numCons + cFin.val) = _; rw [hcn, dif_neg hn]
      rw [if_pos (ig_xor_eq_zero.mpr hcn_v)] at et2
      exact ⟨wt2, rt2, et2.trans (ig_nop wt2 om rt2), by linarith only [hrt2], hwt2_lt,
        by rw [frt2 dvTmpE (by decide), h7_te, if_neg hn], fun h => absurd h hn,
        fun _ _ _ _ hA => ig_arc_frame_ge hA fun x hx => frt2 x (by omega),
        fun x hx _ _ => frt2 x hx⟩
  have hk8 : ∀ x, 32 ≤ x → x ∉ [dvTmpD, dvTmp2, dvTmp3, dvAux0, dvAux1, dvAux2, dvAux3,
      dvAux4, dvTmpC, dvTmpE, dvTmpF] → (x < graphP ∨ graphP + 6 * (64 * (2 * numSites)) ≤ x) →
      w8 x = wm x := fun x hx hn hg =>
    (fr8 x hx (ig_not_mem_sub hn) hg).trans
      ((fr7 x hx (fun h => hn (by simp [h]))).trans (hk6 x hx (ig_not_mem_sub hn) hg))
  have h8_sc : ∀ s, 32 ≤ s → s < 300 → s ∉ [dvTmpD, dvTmp2, dvTmp3, dvAux0, dvAux1, dvAux2,
      dvAux3, dvAux4, dvTmpC, dvTmpE, dvTmpF] → w8 s = wm s :=
    fun s a b hn => hk8 s a hn (Or.inl (by omega))
  have h8_td : w8 dvTmpD = cIdx :=
    (fr8 dvTmpD (by decide) (by decide) (Or.inl (ig_lt300 hg300))).trans
      ((fr7 dvTmpD (by decide) (by decide)).trans h6_td)
  obtain ⟨w9, r9, e9, hr9, hw9_lt, hv9_t2, hv9_t3, hinTap_lt, fr9⟩ :=
    ig_chainSite_tapDst (R := R) (A := A) (u := u) (Dc := Dc)
      (eBeta := eBeta) (eHigh := eHigh) hw hL hfit C hcIdx (by omega)
      om r8 hw8_lt h8_td
      ((h8_sc dvN (by decide) (by decide) (by decide)).trans hN)
      ((h8_sc dvNumGates (by decide) (by decide) (by decide)).trans hNG)
      ((h8_sc dvTermBase (by decide) (by decide) (by decide)).trans hCI.numSites_eq) (by omega)
  set sTapDst := consumerTargetSite C c
  set hOutTap : Fin 64 := ⟨if hasNext then 1 else 0, by split_ifs <;> omega⟩
  set inHTap : Fin 64 := ⟨_, hinTap_lt⟩
  have hSpecT := baseArc64_real_spec64 (eBeta := eBeta) (eHigh := eHigh) hL hfit C
    (.chainSite c) sTapDst (.tap c) rfl rfl hOutTap
    (by
      rw [chainSite_outList_eq]; dsimp only [hOutTap]
      by_cases hn : hasNext
      · rw [dif_pos hn, if_pos hn]; rfl
      · rw [dif_neg hn, if_neg hn]; rfl)
  obtain ⟨w10, r10, e10, hr10, hw10_lt, h10_ok, h10_pr, fr10⟩ :=
    ig_mp_arc64 R A u Dc hw hL hfit C hg300 hGrW (.chainSite c) sTapDst hOutTap inHTap 0
      (by omega)
      (fun sd => by
        rcases hSpecT sd with ⟨a, b, c_⟩
        exact ⟨a, b, by rw [c_]; split_ifs <;> simp [baseArcDispl, finVecEquiv_zero_val]⟩)
      (eV dvI) (eV dvTmpE) (eV dvTmp2) (eV dvTmp3) (eC 0) om r9 hw9_lt
      ((fr9 dvCurGraph (by decide) (by decide)).trans
        ((h8_sc dvCurGraph (by decide) (by decide) (by decide)).trans hCur))
      (fun m hm => ig_eV ((hm dvI (by decide) (by decide)).trans
        ((fr9 dvI (by decide) (by decide)).trans
          ((h8_sc dvI (by decide) (by decide) (by decide)).trans (hI.trans hc_site.symm)))))
      (fun m hm => ig_eV ((hm dvTmpE (by decide) (by decide)).trans
        ((fr9 dvTmpE (by decide) (by decide)).trans hv8_te)))
      (fun m hm => ig_eV ((hm dvTmp2 (by decide) (by decide)).trans hv9_t2))
      (fun m hm => ig_eV ((hm dvTmp3 (by decide) (by decide)).trans hv9_t3))
      (fun _ _ => ig_eC (by omega))
      (by dsimp only [writeMirrorPairCost, hExprCost]; omega)
  dsimp only [writeMirrorPairCost, hExprCost] at hr10
  have h10_te : w10 dvTmpE = if hasNext then 1 else 0 :=
    (fr10 dvTmpE (by decide) (by decide) (Or.inl (ig_lt300 hg300))).trans
      ((fr9 dvTmpE (by decide) (by decide)).trans hv8_te)
  obtain ⟨w11, r11, e11, hr11, _, hv11, fr11⟩ :=
    ig_assign R A u Dc (by omega) h2_12 dvTmpE om r10 hw10_lt
      (evalHExpr_add (ig_eV h10_te) (ig_eC (c := 1) (by omega)) (by split_ifs <;> omega))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr11
  have hev := hMemStmt_seq_eq (by omega) hwm e1
    (hMemStmt_seq_eq (by omega) hw1_lt e2
      (hMemStmt_seq_eq (by omega) hw2_lt e3
        (hMemStmt_seq_eq (by omega) hw3_lt e4
          (hMemStmt_seq_eq (by omega) hw4_lt e5
            (hMemStmt_seq_eq (by omega) hw5_lt e6
              (hMemStmt_seq_eq (by omega) hw6_lt e7
                (hMemStmt_seq_eq (by omega) hw7_lt e8
                  (hMemStmt_seq_eq (by omega) hw8_lt e9
                    (hMemStmt_seq_eq (by omega) hw9_lt e10 e11)))))))))
  have hpr8_11 : ∀ s' sd' h', (s' ≠ .chainSite c ∨ h' ≠ hOutTap) →
      Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP w8 s' sd' h' →
      Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP w11 s' sd' h' :=
    fun s' sd' h' hne hA =>
    ig_arc_frame_one hg300 (h10_pr s' sd' h' hne (ig_arc_frame_sc hg300 hA fr9)) fr11
  refine ⟨w11, r11, hev,
    Nat.sub_le_iff_le_add.mpr
      (by linarith only [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11]),
    by rw [hv11, hdOut_val]; split_ifs <;> omega,
    (fr11 dvTmpF (by decide) (by decide)).trans
      ((fr10 dvTmpF (by decide) (by decide) (Or.inl (ig_lt300 hg300))).trans
        ((fr9 dvTmpF (by decide) (by decide)).trans
          ((fr8 dvTmpF (by decide) (by decide) (Or.inl (ig_lt300 hg300))).trans
            ((fr7 dvTmpF (by decide) (by decide)).trans hv6)))),
    fun h hlt sd => ?_, fun s' sd' h' hne hA => ?_, fun x hx hcl hg => ?_⟩
  · by_cases hn : hasNext
    · have hd2 : dOut = 2 := by rw [hdOut_val, if_pos hn]
      rcases (show h.val = 0 ∨ h.val = 1 ∨ h.val = 2 by omega) with hv | hv | hv
      · rw [show h = 0 from Fin.ext hv]
        exact hpr8_11 _ _ _ (Or.inr (Fin.ne_of_val_ne (by simp [hOutTap, hn]))) (h8_0 hn sd)
      · rw [show h = hOutTap from Fin.ext (by simp [hOutTap, hn, hv])]
        exact ig_arc_frame_one hg300 (h10_ok sd) fr11
      · rw [show h = hOut0 from Fin.ext (by simp [hOut0, hd2, hv])]
        exact hpr8_11 _ _ _ (Or.inr (Fin.ne_of_val_ne (by simp [hOut0, hOutTap, hd2, hn])))
          (h8_pr _ _ _ (Or.inr (Fin.ne_of_val_ne (by simp [hOut0, hd2])))
            (ig_arc_frame_one hg300 (ig_arc_frame_one hg300 (h5_ok sd) fr6) fr7))
    · have hd1 : dOut = 1 := by rw [hdOut_val, if_neg hn]
      rcases (show h.val = 0 ∨ h.val = 1 by omega) with hv | hv
      · rw [show h = hOutTap from Fin.ext (by simp [hOutTap, hn, hv])]
        exact ig_arc_frame_one hg300 (h10_ok sd) fr11
      · rw [show h = hOut0 from Fin.ext (by simp [hOut0, hd1, hv])]
        exact hpr8_11 _ _ _ (Or.inr (Fin.ne_of_val_ne (by simp [hOut0, hOutTap, hd1, hn])))
          (h8_pr _ _ _ (Or.inr (Fin.ne_of_val_ne (by simp [hOut0, hd1])))
            (ig_arc_frame_one hg300 (ig_arc_frame_one hg300 (h5_ok sd) fr6) fr7))
  · have h5A := h5_pr s' sd' h' (hne.imp_right fun h => Fin.ne_of_val_ne (by
      dsimp only [hOut0]; omega)) (ig_arc_frame_sc hg300 hA hk4)
    have h7A := ig_arc_frame_one hg300 (ig_arc_frame_one hg300 h5A fr6) fr7
    have h8A := h8_pr s' sd' h' (hne.imp_right fun h => Fin.ne_of_val_ne (by
      change h'.val ≠ 0; omega)) h7A
    exact hpr8_11 s' sd' h' (hne.imp_right fun h => Fin.ne_of_val_ne (by
      dsimp only [hOutTap]; rw [hdOut_val] at h; split_ifs at h ⊢ <;> omega)) h8A
  · exact (fr11 x hx (fun h => hcl (by simp [fillInitSiteClobbers, h]))).trans
      ((fr10 x hx (ig_not_mem_sub hcl) hg).trans
        ((fr9 x hx (ig_not_mem_sub hcl)).trans (hk8 x hx (ig_not_mem_sub hcl) hg)))

lemma evalMemStmt_gateSite_tap {w R A u n eBeta eHigh eu L : ℕ}
    {Dc : ℕ → ℕ} (hw : 12 ≤ w) (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) {hp0 graphP : ℕ} {wm om : ℕ → ℕ} {rem : ℕ}
    (hCI : CircuitInfoMemOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C hp0 wm) (h300 : 300 ≤ hp0)
    (hCI_lt : wm dvTermSPtr + 2 * (n + 3 * C.numGates + 2) ≤ graphP)
    (hGrW : graphP + 6 * (64 * (2 * (n + 3 * C.numGates + 2))) < 2 ^ w)
    (hwm : ∀ a, wm a < 2 ^ w) (hCur : wm dvCurGraph = graphP)
    (g : Fin C.numGates) (c : WireConsumer n C.numGates)
    (tapIdx : ℕ) (hTap : baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.gateSite g) =
      [⟨.tap (.gateIn1 g), rfl⟩, ⟨.tap (.gateIn2 g), rfl⟩])
    (hc_eq : (c = .gateIn1 g ∧ tapIdx = 0) ∨ (c = .gateIn2 g ∧ tapIdx = 1))
    (hI : wm dvI = n + g.val) (_hNG : wm dvNumGates = C.numGates)
    (hTD : wm dvTmpD = ((consFinEquiv n C.numGates).symm c).val)
    (hTB : wm dvTmpB = 2 * C.numGates + 1)
    {fVal : ℕ} (hf_eq : fVal = (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
      (.gateSite g)).length + tapIdx) (hTF : wm dvTmpF = fVal)
    (dstE : HExpr) (hD_d : dstE.depth ≤ 31) (hD_v : dstE.VarsIn 32 (2 ^ w))
    (hD_ev : ∀ w', (∀ x, 32 ≤ x →
        x ∉ [dvTmp2, dvTmp3, dvAux0, dvAux1, dvAux2, dvAux3, dvAux4, dvTmpC] → w' x = wm x) →
      dstE.LoadsGe 32 w R A Dc w' ∧
      evalHExpr w R A Dc w' dstE = some ((siteFinEquiv n C.numGates).symm (.chainSite c)).val)
    (hrem : 900 * w + 5500 + 2 * hExprCost w dstE ≤ rem) :
    let hOut : Fin 64 := ⟨fVal, by
      have := (baseArcOutIn_gateSite_len (eBeta := eBeta) (eHigh := eHigh) hL hfit C g).1
      rcases hc_eq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (split_ifs at this <;> omega)⟩
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mSeqList [
        hAssign dvTmp2 (eLoad (eAdd (eAdd (eV dvArcPtr) (eMul (eC 3) (eV dvTmpB)))
          (eV dvTmpD))),
        hIfZero (eXor (eV dvTmp2) (eV dvTmpB)) (hAssign dvTmp2 (eC 0))
          (hAssign dvTmp2 (eC 1)),
        hAssign dvTmp3 (eLoad (eAdd (eAdd (eV dvTermSPtr) (eV dvTermBase)) dstE)),
        hWriteGraphMirrorPair (eV dvI) (eV dvTmpF) dstE (eAdd (eV dvTmp3) (eV dvTmp2)) (eC 0),
        hAssign dvTmpF (eAdd (eV dvTmpF) (eC 1))
      ]) wm om rem = some (wm', om, rem') ∧
      rem - (900 * w + 5500 + 2 * hExprCost w dstE) ≤ rem' ∧
      wm' dvTmpF = fVal + 1 ∧
      (∀ side : Fin 2, Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm'
        (.gateSite g) side hOut) ∧
      (∀ s' : CircuitSite n C.numGates, ∀ sd' : Fin 2, ∀ h' : Fin 64,
        (s' ≠ .gateSite g ∨ h' ≠ hOut) →
        Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm s' sd' h' →
        Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm' s' sd' h') ∧
      (∀ x, 32 ≤ x → x ∉ [dvTmp2, dvTmp3, dvAux0, dvAux1, dvAux2, dvAux3, dvAux4, dvTmpC,
          dvTmpF] →
        (x < graphP ∨ graphP + 6 * (64 * (2 * (n + 3 * C.numGates + 2))) ≤ x) →
        wm' x = wm x) := by
  intro hOut
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ (w - 1) * 2 = 2 ^ w := by rw [← Nat.pow_succ]; congr 1; omega
  have hwu := hCI.hpLo_le; have hwp := hCI.wuCnt_ptr; have hap := hCI.arc_ptr
  have hg300 : 300 ≤ graphP := by omega
  set numSites := n + 3 * C.numGates + 2
  set numCons := 2 * C.numGates + 1
  set cFin := (consFinEquiv n C.numGates).symm c
  have hcc : consFinEquiv n C.numGates cFin = c := Equiv.apply_symm_apply _ c
  obtain ⟨w1, r1, e1, hr1, hw1_lt, hv1, fr1⟩ :=
    ig_assign_load R A u Dc (by omega) h2_12 dvTmp2 om rem hwm
      (evalHExpr_add
        (evalHExpr_add (ig_eV (s := dvArcPtr) rfl)
          (evalHExpr_mul (ig_eC (c := 3) (by omega)) (ig_eV hTB) (by omega) (by omega))
          (by omega))
        (ig_eV hTD) (by have := cFin.isLt; omega))
      (by omega) rfl (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr1
  obtain ⟨w2, r2, e2, hr2, hw2_lt, hv2, fr2⟩ :=
    ig_ifZero_xor01 R A u Dc hw om r1 hw1_lt hv1 ((fr1 dvTmpB (by decide) (by decide)).trans hTB)
      (by omega)
  set hasNext := consumerChainIdx C c + 1 < (wireUses C (consumerWire C c)).length
  have h2_t2 : w2 dvTmp2 = if hasNext then 1 else 0 := by
    rw [hv2]
    have hcn := hCI.cNext_eq cFin; dsimp only at hcn; rw [hcc] at hcn
    rw [hcn]
    by_cases hn : hasNext
    · rw [dif_pos hn, if_pos hn, if_neg (Nat.ne_of_lt (Fin.isLt _))]
    · rw [dif_neg hn, if_neg hn, if_pos rfl]
  have hk2 : ∀ x, 32 ≤ x → x ≠ dvTmp2 → w2 x = wm x := fun x hx hn =>
    (fr2 x hx hn).trans (fr1 x hx hn)
  have hd_w2 := hD_ev w2 fun x hx hn => hk2 x hx (fun h => hn (by simp [h]))
  set dstS := (siteFinEquiv n C.numGates).symm (.chainSite c)
  have ha3 : evalHExpr w R A Dc w2 (eAdd (eAdd (eV dvTermSPtr) (eV dvTermBase)) dstE) =
      some (wm dvTermSPtr + numSites + dstS.val) :=
    evalHExpr_add
      (evalHExpr_add (ig_eV (hk2 dvTermSPtr (by decide) (by decide)))
        (ig_eV ((hk2 dvTermBase (by decide) (by decide)).trans hCI.numSites_eq)) (by omega))
      hd_w2.2 (by have := dstS.isLt; omega)
  obtain ⟨w3, r3, e3, hr3, hv3, fr3⟩ :=
    evalMemStmt_hAssign (dst := dvTmp3)
      (e := eLoad (eAdd (eAdd (eV dvTermSPtr) (eV dvTermBase)) dstE)) (om := om) (rem := r2)
      (by omega) (by dsimp only [HExpr.depth]; omega)
      ⟨⟨ig_dv h2_12, ig_dv h2_12⟩, hD_v⟩ hw2_lt
      ⟨⟨⟨trivial, trivial⟩, hd_w2.1⟩, _, ha3, by omega⟩
      (evalHExpr_load ha3) (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr3; rw [Nat.sub_le_iff_le_add] at hr3
  have hw3_lt := (evalMemStmt_props w R A u Dc (by omega) r2 _ w2 om w3 om r3 e3 hw2_lt).2
  have h3_dIn : w3 dvTmp3 =
      (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.chainSite c)).length := by
    rw [hv3, hk2 _ (by omega) (by exact ig_ne300 (by omega))]
    have := hCI.siteDIn_eq dstS; rwa [Equiv.apply_symm_apply] at this
  have h3_t2 : w3 dvTmp2 = if hasNext then 1 else 0 :=
    (fr3 dvTmp2 (by decide) (by decide)).trans h2_t2
  have hk3 : ∀ x, 32 ≤ x → x ∉ [dvTmp2, dvTmp3] → w3 x = wm x := fun x hx hn =>
    (fr3 x hx (fun h => hn (by simp [h]))).trans (hk2 x hx (fun h => hn (by simp [h])))
  set inHVal := (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.chainSite c)).length +
    (if hasNext then 1 else 0)
  have hinH_lt : inHVal < 64 := by
    have := (baseArcOutIn_chainSite_len (eBeta := eBeta) (eHigh := eHigh) hL hfit C c).2
    dsimp only [inHVal]; rw [this]; split_ifs <;> omega
  have hd_tap : baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.tap c) = .gateSite g := by
    rcases hc_eq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  have he_get : (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.gateSite g))[
      tapIdx]? = some ⟨.tap c, hd_tap⟩ := by
    rw [hTap]; rcases hc_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hSpec := baseArc64_shadow_spec64 (eBeta := eBeta) (eHigh := eHigh) hL hfit C
    (.gateSite g) (.chainSite c) (.tap c) rfl
    hd_tap tapIdx hOut hf_eq he_get
  obtain ⟨w4, r4, e4, hr4, h4_ok, h4_pr, fr4⟩ :=
    evalMemStmt_mirrorPair_arc64 (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r3)
      (sSrcE := eV dvI) (outHE := eV dvTmpF) (sDstE := dstE)
      (inHE := eAdd (eV dvTmp3) (eV dvTmp2)) (displE := eC 0)
      (by omega) hL hfit C hg300 hGrW (.gateSite g) (.chainSite c) hOut ⟨inHVal, hinH_lt⟩ 0
      (by omega)
      (fun sd => by
        rcases hSpec sd with ⟨a, b, c_⟩
        exact ⟨a, by rw [b, chainSite_tap_idxOf], by rw [c_]; split_ifs <;> rfl⟩)
      hw3_lt ((hk3 dvCurGraph (by decide) (by decide)).trans hCur)
      (by decide) (by decide) hD_d (by decide) (by decide)
      (ig_dv h2_12) (ig_dv h2_12) hD_v ⟨ig_dv h2_12, ig_dv h2_12⟩ trivial
      (fun m hm => ⟨trivial, ig_eV ((hm dvI (by decide) (by decide)).trans
        ((hk3 dvI (by decide) (by decide)).trans hI))⟩)
      (fun m hm => ⟨trivial, ig_eV ((hm dvTmpF (by decide) (by decide)).trans
        ((hk3 dvTmpF (by decide) (by decide)).trans hTF))⟩)
      (fun m hm => hD_ev m fun x hx hn =>
        (hm x hx (ig_not_mem_sub hn)).trans (hk3 x hx (ig_not_mem_sub hn)))
      (fun m hm => ⟨⟨trivial, trivial⟩, evalHExpr_add
        (ig_eV ((hm dvTmp3 (by decide) (by decide)).trans h3_dIn))
        (ig_eV ((hm dvTmp2 (by decide) (by decide)).trans h3_t2)) (by omega)⟩)
      (fun _ _ => ⟨trivial, ig_eC (by omega)⟩)
      (by dsimp only [writeMirrorPairCost, hExprCost]; omega)
  dsimp only [writeMirrorPairCost, hExprCost] at hr4; rw [Nat.sub_le_iff_le_add] at hr4
  have hw4_lt := (evalMemStmt_props w R A u Dc (by omega) r3 _ w3 om w4 om r4 e4 hw3_lt).2
  have h4_tf : w4 dvTmpF = fVal :=
    (fr4 dvTmpF (by decide) (by decide) (Or.inl (ig_lt300 hg300))).trans
      ((hk3 dvTmpF (by decide) (by decide)).trans hTF)
  obtain ⟨w5, r5, e5, hr5, _, hv5, fr5⟩ :=
    ig_assign R A u Dc (by omega) h2_12 dvTmpF om r4 hw4_lt
      (evalHExpr_add (ig_eV h4_tf) (ig_eC (c := 1) (by omega))
        (by have := hOut.isLt; dsimp only [hOut] at this; omega))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr5
  exact ⟨w5, r5,
    hMemStmt_seq_eq (by omega) hwm e1 (hMemStmt_seq_eq (by omega) hw1_lt e2
      (hMemStmt_seq_eq (by omega) hw2_lt e3 (hMemStmt_seq_eq (by omega) hw3_lt e4 e5))),
    Nat.sub_le_iff_le_add.mpr (by linarith only [hr1, hr2, hr3, hr4, hr5]),
    hv5,
    fun sd => ig_arc_frame_one hg300 (h4_ok sd) fr5,
    fun s' sd' h' hne hA => ig_arc_frame_one hg300
      (h4_pr s' sd' h' hne (ig_arc_frame_sc hg300 hA hk3)) fr5,
    fun x hx hn hg => (fr5 x hx (fun h => hn (by simp [h]))).trans
      ((fr4 x hx (ig_not_mem_sub hn) hg).trans (hk3 x hx (ig_not_mem_sub hn)))⟩

lemma evalMemStmt_fillInitSite_srcWire {w R A u n eBeta eHigh eu L : ℕ}
    {Dc : ℕ → ℕ} (hw : 12 ≤ w) (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) {hp0 graphP : ℕ} {wm om : ℕ → ℕ} {rem : ℕ}
    (hCI : CircuitInfoMemOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C hp0 wm) (h300 : 300 ≤ hp0)
    (hCI_lt : wm dvTermSPtr + 2 * (n + 3 * C.numGates + 2) ≤ graphP)
    (hGrW : graphP + 6 * (64 * (2 * (n + 3 * C.numGates + 2))) < 2 ^ w)
    (hwm : ∀ a, wm a < 2 ^ w) (hCur : wm dvCurGraph = graphP)
    (k : Fin (n + C.numGates))
    (hGetSrc : ∀ hwu : wireUses C k ≠ [],
      (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (wireSourceSite C k))[0]? =
        some ⟨.src ⟨k, hwu⟩, rfl⟩)
    (hI : wm dvI = k.val) (hTA : wm dvTmpA = n + C.numGates) (hTE : wm dvTmpE = 0)
    (hrem : 900 * w + 5200 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mSeqList [
        hAssign dvTmp2 (eLoad (eAdd (eV dvWUCnt) (eV dvI))),
        hIfZero (eV dvTmp2) .nop (mSeqList [
          hAssign dvTmpD (eLoad (eAdd (eAdd (eV dvWUCnt) (eV dvTmpA)) (eV dvI))),
          hWriteGraphMirrorPair (eV dvI) (eV dvTmpE) (eAdd (eV dvTmpA) (eV dvTmpD))
            (eC 0) (eC 0),
          hAssign dvTmpE (eAdd (eV dvTmpE) (eC 1))
        ])
      ]) wm om rem = some (wm', om, rem') ∧
      rem - (900 * w + 5200) ≤ rem' ∧
      wm' dvTmpE = (if (wireUses C k).length = 0 then 0 else 1) ∧
      (wireUses C k ≠ [] → ∀ side : Fin 2,
        Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm'
          (wireSourceSite C k) side 0) ∧
      (∀ s' : CircuitSite n C.numGates, ∀ sd' : Fin 2, ∀ h' : Fin 64,
        (s' ≠ wireSourceSite C k ∨ (wireUses C k).length = 0 ∨ h' ≠ 0) →
        Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm s' sd' h' →
        Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm' s' sd' h') ∧
      (∀ x, 32 ≤ x → x ∉ [dvTmp2, dvTmpD, dvTmpE, dvAux0, dvAux1, dvAux2, dvAux3, dvAux4,
          dvTmpC] →
        (x < graphP ∨ graphP + 6 * (64 * (2 * (n + 3 * C.numGates + 2))) ≤ x) →
        wm' x = wm x) := by
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hwu0 := hCI.hpLo_le; have hwp := hCI.wuCnt_ptr; have hap := hCI.arc_ptr
  have hg300 : 300 ≤ graphP := by omega
  have hsSrc_eq : ((siteFinEquiv n C.numGates).symm (wireSourceSite C k)).val = k.val := by
    dsimp only [wireSourceSite]
    by_cases hkn : k.val < n
    · rw [dif_pos hkn]; rfl
    · rw [dif_neg hkn]; simp only [siteFinEquiv, Equiv.coe_fn_symm_mk]; omega
  obtain ⟨w1, r1, e1, hr1, hw1_lt, hv1, fr1⟩ :=
    ig_assign_load R A u Dc (by omega) h2_12 dvTmp2 om rem hwm
      (evalHExpr_add (ig_eV (s := dvWUCnt) rfl) (ig_eV hI) (by have := k.isLt; omega))
      (by omega) (hCI.wuCnt_eq k) (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr1
  obtain ⟨wt, rt, et, hrt, hwt_lt, frt⟩ :=
    ig_ifZero R A u Dc (by omega) h2_12 .nop
      (mSeqList [
        hAssign dvTmpD (eLoad (eAdd (eAdd (eV dvWUCnt) (eV dvTmpA)) (eV dvI))),
        hWriteGraphMirrorPair (eV dvI) (eV dvTmpE) (eAdd (eV dvTmpA) (eV dvTmpD)) (eC 0) (eC 0),
        hAssign dvTmpE (eAdd (eV dvTmpE) (eC 1)) ])
      om r1 hw1_lt (ig_eV hv1) (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrt
  have hkt : ∀ x, 32 ≤ x → x ≠ dvTmp2 → wt x = wm x := fun x hx hn =>
    (frt x hx).trans (fr1 x hx hn)
  by_cases hlen0 : (wireUses C k).length = 0
  · rw [if_pos hlen0] at et ⊢
    exact ⟨wt, rt, hMemStmt_seq_eq (by omega) hwm e1 (et.trans (ig_nop wt om rt)),
      Nat.sub_le_iff_le_add.mpr (by linarith only [hr1, hrt]),
      (hkt dvTmpE (by decide) (by decide)).trans hTE,
      fun hwu => absurd (List.length_pos_of_ne_nil hwu) (by omega),
      fun _ _ _ _ hA => ig_arc_frame_one hg300 hA hkt,
      fun x hx hn _ => hkt x hx (fun h => hn (by simp [h]))⟩
  · have hwu : wireUses C k ≠ [] := fun h => hlen0 (by simp [h])
    rw [if_neg hlen0] at et ⊢
    set cHead := (wireUses C k).head hwu
    have hhd : wm (wm dvWUCnt + (n + C.numGates) + k.val) =
        ((consFinEquiv n C.numGates).symm cHead).val := by
      have h := hCI.wuHead_eq k; rwa [dif_pos hwu] at h
    obtain ⟨w2, r2, e2, hr2, hw2_lt, hv2, fr2⟩ :=
      ig_assign_load R A u Dc (by omega) h2_12 dvTmpD om rt hwt_lt
        (evalHExpr_add
          (evalHExpr_add (ig_eV (hkt dvWUCnt (by decide) (by decide)))
            (ig_eV ((hkt dvTmpA (by decide) (by decide)).trans hTA)) (by omega))
          (ig_eV ((hkt dvI (by decide) (by decide)).trans hI)) (by have := k.isLt; omega))
        (by omega) ((hkt _ (by omega) (ig_ne300 (by omega))).trans hhd)
        (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hr2
    have hk2 : ∀ x, 32 ≤ x → x ∉ [dvTmp2, dvTmpD] → w2 x = wm x := fun x hx hn =>
      (fr2 x hx (fun h => hn (by simp [h]))).trans (hkt x hx (fun h => hn (by simp [h])))
    have hin0 : (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
        (.chainSite cHead)).idxOf ⟨.src ⟨k, hwu⟩, rfl⟩ = 0 := by
      have hl := (baseArcOutIn_chainSite_len (eBeta := eBeta) (eHigh := eHigh) hL hfit C cHead).2
      have hm := List.idxOf_lt_length_iff.mpr (baseArcInList_mem (eBeta := eBeta)
        (eHigh := eHigh) hL hfit C (.chainSite cHead) ⟨.src ⟨k, hwu⟩, rfl⟩)
      omega
    have hSpec := baseArc64_real_spec64 (eBeta := eBeta) (eHigh := eHigh) hL hfit C
      (wireSourceSite C k) (.chainSite cHead)
      (.src ⟨k, hwu⟩) rfl rfl 0 (hGetSrc hwu)
    obtain ⟨w3, r3, e3, hr3, hw3_lt, h3_ok, h3_pr, fr3⟩ :=
      ig_mp_arc64 R A u Dc hw hL hfit C hg300 hGrW (wireSourceSite C k) (.chainSite cHead) 0 0 0
        (by omega)
        (fun sd => by
          rcases hSpec sd with ⟨a, b, c_⟩
          exact ⟨a, b.trans hin0, by
            rw [c_]; split_ifs <;> simp [baseArcDispl, finVecEquiv_zero_val]⟩)
        (eV dvI) (eV dvTmpE) (eAdd (eV dvTmpA) (eV dvTmpD)) (eC 0) (eC 0) om r2 hw2_lt
        ((hk2 dvCurGraph (by decide) (by decide)).trans hCur)
        (fun m hm => ig_eV ((hm dvI (by decide) (by decide)).trans
          ((hk2 dvI (by decide) (by decide)).trans (hI.trans hsSrc_eq.symm))))
        (fun m hm => ig_eV ((hm dvTmpE (by decide) (by decide)).trans
          ((hk2 dvTmpE (by decide) (by decide)).trans hTE)))
        (fun m hm => by
          rw [ig_site_chain_symm]
          exact evalHExpr_add
            (ig_eV ((hm dvTmpA (by decide) (by decide)).trans
              ((hk2 dvTmpA (by decide) (by decide)).trans hTA)))
            (ig_eV ((hm dvTmpD (by decide) (by decide)).trans hv2))
            (by have := ((consFinEquiv n C.numGates).symm cHead).isLt; omega))
        (fun _ _ => ig_eC (by omega)) (fun _ _ => ig_eC (by omega))
        (by dsimp only [writeMirrorPairCost, hExprCost]; omega)
    dsimp only [writeMirrorPairCost, hExprCost] at hr3
    have h3_te : w3 dvTmpE = 0 :=
      (fr3 dvTmpE (by decide) (by decide) (Or.inl (ig_lt300 hg300))).trans
        ((hk2 dvTmpE (by decide) (by decide)).trans hTE)
    obtain ⟨w4, r4, e4, hr4, _, hv4, fr4⟩ :=
      ig_assign R A u Dc (by omega) h2_12 dvTmpE om r3 hw3_lt
        (evalHExpr_add (ig_eV h3_te) (ig_eC (c := 1) (by omega)) (by omega))
        (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hr4
    exact ⟨w4, r4,
      hMemStmt_seq_eq (by omega) hwm e1 (et.trans
        (hMemStmt_seq_eq (by omega) hwt_lt e2 (hMemStmt_seq_eq (by omega) hw2_lt e3 e4))),
      Nat.sub_le_iff_le_add.mpr (by linarith only [hr1, hrt, hr2, hr3, hr4]),
      hv4,
      fun _ sd => ig_arc_frame_one hg300 (h3_ok sd) fr4,
      fun s' sd' h' hsne hA => ig_arc_frame_one hg300
        (h3_pr s' sd' h' (by
          rcases hsne with h | h | h
          · exact Or.inl h
          · exact absurd h hlen0
          · exact Or.inr h) (ig_arc_frame_sc hg300 hA hk2)) fr4,
      fun x hx hn hg => (fr4 x hx (fun h => hn (by simp [h]))).trans
        ((fr3 x hx (ig_not_mem_sub hn) hg).trans (hk2 x hx (ig_not_mem_sub hn)))⟩

lemma gateSite_outList_eq {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) (g : Fin C.numGates) :
    baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.gateSite g) =
      if hwu : wireUses C ⟨n + g.val, by omega⟩ ≠ [] then
        [⟨.src ⟨⟨n + g.val, by omega⟩, hwu⟩, by simp [baseArcSrc, wireSourceSite]⟩]
      else [] := by
  dsimp only [baseArcOutList]
  rw [show List.finRange 3 = [0, 1, 2] by decide]
  simp only [ig_filterMap_cons, List.filterMap_nil, List.append_nil, baseArcIncidentCover]
  by_cases hwu : wireUses C ⟨n + g.val, by omega⟩ = [] <;>
    (simp [hwu, baseArcSrc, wireSourceSite]; rfl)

private lemma ig_wireSource_getSrc {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) (k : Fin (n + C.numGates)) (hwu : wireUses C k ≠ []) :
    (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (wireSourceSite C k))[0]? =
      some ⟨.src ⟨k, hwu⟩, rfl⟩ := by
  have hmem := baseArcOutList_mem (eBeta := eBeta) (eHigh := eHigh) hL hfit C
    (wireSourceSite C k) ⟨.src ⟨k, hwu⟩, rfl⟩
  have hlt := List.idxOf_lt_length_iff.mpr hmem
  have h0 := ig_wireSource_outList_zero (eBeta := eBeta) (eHigh := eHigh) hL hfit C k hwu
  have hget := List.getElem_idxOf hlt
  rw [← h0, List.getElem?_eq_getElem hlt, hget]

lemma hSeqApp_eval {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w) :
    ∀ (xs ys : List MemStmt) (_ : xs ≠ []) (_ : ys ≠ [])
      {wm0 om0 wm1 om1 wm2 om2 : ℕ → ℕ} {rem0 rem1 rem2 : ℕ},
      (∀ a, wm0 a < 2 ^ w) →
      evalMemStmt w R A u Dc (mSeqList xs) wm0 om0 rem0 = some (wm1, om1, rem1) →
      evalMemStmt w R A u Dc (mSeqList ys) wm1 om1 rem1 = some (wm2, om2, rem2) →
      evalMemStmt w R A u Dc (mSeqList (xs ++ ys)) wm0 om0 rem0 = some (wm2, om2, rem2)
  | [], _, hxs, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd rfl hxs
  | [x], ys, _, hys, _, _, _, _, _, _, _, _, _, hwm0, h1, h2 => by
    have hcons : mSeqList ([x] ++ ys) = MemStmt.seq x (mSeqList ys) := by
      cases ys with | nil => exact absurd rfl hys | cons _ _ => rfl
    rw [hcons]; exact hMemStmt_seq_eq hw hwm0 h1 h2
  | x :: x2 :: xs', ys, _, hys, wm0, om0, _, _, _, _, rem0, _, _, hwm0, h1, h2 => by
    change evalMemStmt w R A u Dc (MemStmt.seq x (mSeqList (x2 :: xs'))) wm0 om0 rem0 = _ at h1
    change evalMemStmt w R A u Dc (MemStmt.seq x (mSeqList ((x2 :: xs') ++ ys))) wm0 om0 rem0 = _
    rw [evalMemStmt] at h1
    cases hsx : evalMemStmt w R A u Dc x wm0 om0 rem0 with
    | none => rw [hsx] at h1; cases h1
    | some st =>
      rcases st with ⟨wmx, omx, remx⟩; rw [hsx] at h1
      have hwx := (evalMemStmt_props w R A u Dc hw rem0 _ wm0 om0 wmx omx remx hsx hwm0).2
      dsimp only at h1
      by_cases hle : remx ≤ rem0
      · rw [dif_pos hle] at h1
        exact hMemStmt_seq_eq hw hwm0 hsx
          (hSeqApp_eval hw (x2 :: xs') ys (List.cons_ne_nil _ _) hys hwx h1 h2)
      · rw [dif_neg hle] at h1; cases h1

lemma evalMemStmt_hFillInitSite_gateSite {w R A u n eBeta eHigh eu L : ℕ}
    {Dc : ℕ → ℕ} (hw : 12 ≤ w) (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) {hp0 graphP : ℕ} {wm om : ℕ → ℕ} {rem : ℕ}
    (hCI : CircuitInfoMemOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C hp0 wm) (h300 : 300 ≤ hp0)
    (hCI_lt : wm dvTermSPtr + 2 * (n + 3 * C.numGates + 2) ≤ graphP)
    (hGrW : graphP + 6 * (64 * (2 * (n + 3 * C.numGates + 2))) < 2 ^ w)
    (hwm : ∀ a, wm a < 2 ^ w) (hCur : wm dvCurGraph = graphP)
    (g : Fin C.numGates)
    (hI : wm dvI = n + g.val) (hN : wm dvN = n) (hNG : wm dvNumGates = C.numGates)
    (hTA : wm dvTmpA = n + C.numGates) (hTB : wm dvTmpB = 2 * C.numGates + 1)
    (hTE : wm dvTmpE = 0)
    (hTF : wm dvTmpF = (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
      (.gateSite g)).length)
    (hrem : 3000 * w + 18000 ≤ rem) :
    let dOut := (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.gateSite g)).length
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mSeqList [
        hAssign dvTmp2 (eLoad (eAdd (eV dvWUCnt) (eV dvI))),
        hIfZero (eV dvTmp2) .nop (mSeqList [
          hAssign dvTmpD (eLoad (eAdd (eAdd (eV dvWUCnt) (eV dvTmpA)) (eV dvI))),
          hWriteGraphMirrorPair (eV dvI) (eV dvTmpE) (eAdd (eV dvTmpA) (eV dvTmpD))
            (eC 0) (eC 0),
          hAssign dvTmpE (eAdd (eV dvTmpE) (eC 1))
        ]),
        hAssign dvTmpD (eSub (eV dvI) (eV dvN)),
        hAssign dvTmp2 (eLoad (eAdd (eAdd (eV dvArcPtr) (eMul (eC 3) (eV dvTmpB))) (eV dvTmpD))),
        hIfZero (eXor (eV dvTmp2) (eV dvTmpB)) (hAssign dvTmp2 (eC 0))
          (hAssign dvTmp2 (eC 1)),
        hAssign dvTmp3 (eLoad (eAdd (eAdd (eV dvTermSPtr) (eV dvTermBase))
          (eAdd (eV dvI) (eV dvNumGates)))),
        hWriteGraphMirrorPair (eV dvI) (eV dvTmpF) (eAdd (eV dvI) (eV dvNumGates))
          (eAdd (eV dvTmp3) (eV dvTmp2)) (eC 0),
        hAssign dvTmpF (eAdd (eV dvTmpF) (eC 1)),
        hAssign dvTmpD (eAdd (eSub (eV dvI) (eV dvN)) (eV dvNumGates)),
        hAssign dvTmp2 (eLoad (eAdd (eAdd (eV dvArcPtr) (eMul (eC 3) (eV dvTmpB))) (eV dvTmpD))),
        hIfZero (eXor (eV dvTmp2) (eV dvTmpB)) (hAssign dvTmp2 (eC 0))
          (hAssign dvTmp2 (eC 1)),
        hAssign dvTmp3 (eLoad (eAdd (eAdd (eV dvTermSPtr) (eV dvTermBase))
          (eAdd (eV dvI) (eMul (eC 2) (eV dvNumGates))))),
        hWriteGraphMirrorPair (eV dvI) (eV dvTmpF)
          (eAdd (eV dvI) (eMul (eC 2) (eV dvNumGates))) (eAdd (eV dvTmp3) (eV dvTmp2)) (eC 0),
        hAssign dvTmpF (eAdd (eV dvTmpF) (eC 1))
      ]) wm om rem = some (wm', om, rem') ∧
      rem - (3000 * w + 18000) ≤ rem' ∧
      wm' dvTmpE = dOut ∧ wm' dvTmpF = dOut + 2 ∧
      (∀ h : Fin 64, h.val < dOut + 2 → ∀ side : Fin 2,
        Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm'
          (.gateSite g) side h) ∧
      (∀ s' : CircuitSite n C.numGates, ∀ sd' : Fin 2, ∀ h' : Fin 64,
        (s' ≠ .gateSite g ∨ dOut + 2 ≤ h'.val) →
        Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm s' sd' h' →
        Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm' s' sd' h') ∧
      (∀ x, 32 ≤ x → x ∉ fillInitSiteClobbers →
        (x < graphP ∨ graphP + 6 * (64 * (2 * (n + 3 * C.numGates + 2))) ≤ x) →
        wm' x = wm x) := by
  intro dOut
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ (w - 1) * 2 = 2 ^ w := by rw [← Nat.pow_succ]; congr 1; omega
  have hg300 : 300 ≤ graphP := by
    have := hCI.hpLo_le; have := hCI.wuCnt_ptr; have := hCI.arc_ptr; omega
  set k : Fin (n + C.numGates) := ⟨n + g.val, by omega⟩
  have hws : wireSourceSite C k = .gateSite g := by
    dsimp only [wireSourceSite, k]; rw [dif_neg (by omega)]
    exact congrArg CircuitSite.gateSite (Fin.ext (by dsimp only; omega))
  have hdOut_eq : dOut = if (wireUses C k).length = 0 then 0 else 1 :=
    (baseArcOutIn_gateSite_len (eBeta := eBeta) (eHigh := eHigh) hL hfit C g).1
  obtain ⟨w1, r1, e1, hr1, hv1_te, h1_src, h1_pr, fr1⟩ :=
    evalMemStmt_fillInitSite_srcWire (om := om) (rem := rem) hw hL hfit C hCI h300 hCI_lt hGrW
      hwm hCur k (ig_wireSource_getSrc hL hfit C k) hI hTA hTE (by omega)
  rw [Nat.sub_le_iff_le_add] at hr1
  have hw1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om w1 om r1 e1 hwm).2
  have h1_sc : ∀ s, 32 ≤ s → s < 300 → s ∉ [dvTmp2, dvTmpD, dvTmpE, dvAux0, dvAux1, dvAux2,
      dvAux3, dvAux4, dvTmpC] → w1 s = wm s := fun s a b hn => fr1 s a hn (Or.inl (by omega))
  obtain ⟨hCI1, hCI1_lt⟩ := ig_ci_frame hCI h300 hCI_lt (fun x hx hn hl => fr1 x hx hn (Or.inl hl))
  have h1_i : w1 dvI = n + g.val := (h1_sc dvI (by decide) (by decide) (by decide)).trans hI
  have h1_n : w1 dvN = n := (h1_sc dvN (by decide) (by decide) (by decide)).trans hN
  obtain ⟨w2, r2, e2, hr2, hw2_lt, hv2, fr2⟩ :=
    ig_assign R A u Dc (by omega) h2_12 dvTmpD om r1 hw1_lt
      (evalHExpr_sub (ig_eV h1_i) (ig_eV h1_n) (by have := g.isLt; omega) (by omega) (by omega))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr2
  obtain ⟨hCI2, hCI2_lt⟩ := ig_ci_frame (cl := [dvTmpD]) hCI1 h300 hCI1_lt
    (fun x hx hn _ => fr2 x hx (fun h => hn (by simp [h])))
  have h2_i : w2 dvI = n + g.val := (fr2 dvI (by decide) (by decide)).trans h1_i
  have h2_ng : w2 dvNumGates = C.numGates := (fr2 dvNumGates (by decide) (by decide)).trans
    ((h1_sc dvNumGates (by decide) (by decide) (by decide)).trans hNG)
  have h2_tb : w2 dvTmpB = 2 * C.numGates + 1 := (fr2 dvTmpB (by decide) (by decide)).trans
    ((h1_sc dvTmpB (by decide) (by decide) (by decide)).trans hTB)
  have h2_cg : w2 dvCurGraph = graphP := (fr2 dvCurGraph (by decide) (by decide)).trans
    ((h1_sc dvCurGraph (by decide) (by decide) (by decide)).trans hCur)
  have h2_td : w2 dvTmpD = ((consFinEquiv n C.numGates).symm (.gateIn1 g)).val := by
    rw [hv2]; change n + g.val - n = g.val; omega
  have hTap := gateSite_inList_eq (eBeta := eBeta) (eHigh := eHigh) hL hfit C g
  obtain ⟨w3, r3, e3, hr3, hv3_tf, h3_ok, h3_pr, fr3⟩ :=
    evalMemStmt_gateSite_tap (R := R) (A := A) (u := u) (Dc := Dc)
      (om := om) (rem := r2) hw hL hfit C hCI2 h300 hCI2_lt hGrW
      hw2_lt h2_cg g (.gateIn1 g) 0 hTap (Or.inl ⟨rfl, rfl⟩) h2_i h2_ng h2_td h2_tb
      (Nat.add_zero _).symm
      ((fr2 dvTmpF (by decide) (by decide)).trans
        ((h1_sc dvTmpF (by decide) (by decide) (by decide)).trans hTF))
      (eAdd (eV dvI) (eV dvNumGates)) (by decide) ⟨ig_dv h2_12, ig_dv h2_12⟩
      (fun m hm => ⟨⟨trivial, trivial⟩, by
        rw [show ((siteFinEquiv n C.numGates).symm (.chainSite (.gateIn1 g))).val =
          (n + g.val) + C.numGates by
            simp only [siteFinEquiv, Equiv.coe_fn_symm_mk]; omega]
        exact evalHExpr_add (ig_eV ((hm dvI (by decide) (by decide)).trans h2_i))
          (ig_eV ((hm dvNumGates (by decide) (by decide)).trans h2_ng))
          (by have := g.isLt; omega)⟩)
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr3; rw [Nat.sub_le_iff_le_add] at hr3
  have hw3_lt := (evalMemStmt_props w R A u Dc (by omega) r2 _ w2 om w3 om r3 e3 hw2_lt).2
  have h3_sc : ∀ s, 32 ≤ s → s < 300 → s ∉ [dvTmp2, dvTmp3, dvAux0, dvAux1, dvAux2, dvAux3,
      dvAux4, dvTmpC, dvTmpF] → w3 s = w2 s := fun s a b hn => fr3 s a hn (Or.inl (by omega))
  obtain ⟨hCI3, hCI3_lt⟩ := ig_ci_frame hCI2 h300 hCI2_lt
    (fun x hx hn hl => fr3 x hx hn (Or.inl hl))
  have h3_i : w3 dvI = n + g.val := (h3_sc dvI (by decide) (by decide) (by decide)).trans h2_i
  have h3_n : w3 dvN = n := (h3_sc dvN (by decide) (by decide) (by decide)).trans
    ((fr2 dvN (by decide) (by decide)).trans h1_n)
  have h3_ng : w3 dvNumGates = C.numGates :=
    (h3_sc dvNumGates (by decide) (by decide) (by decide)).trans h2_ng
  obtain ⟨w4, r4, e4, hr4, hw4_lt, hv4, fr4⟩ :=
    ig_assign R A u Dc (by omega) h2_12 dvTmpD om r3 hw3_lt
      (evalHExpr_add
        (evalHExpr_sub (ig_eV h3_i) (ig_eV h3_n) (by have := g.isLt; omega) (by omega) (by omega))
        (ig_eV h3_ng) (by have := g.isLt; omega))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr4
  obtain ⟨hCI4, hCI4_lt⟩ := ig_ci_frame (cl := [dvTmpD]) hCI3 h300 hCI3_lt
    (fun x hx hn _ => fr4 x hx (fun h => hn (by simp [h])))
  have h4_i : w4 dvI = n + g.val := (fr4 dvI (by decide) (by decide)).trans h3_i
  have h4_ng : w4 dvNumGates = C.numGates := (fr4 dvNumGates (by decide) (by decide)).trans h3_ng
  have h4_td : w4 dvTmpD = ((consFinEquiv n C.numGates).symm (.gateIn2 g)).val := by
    rw [hv4]; change n + g.val - n + C.numGates = C.numGates + g.val; omega
  obtain ⟨w5, r5, e5, hr5, hv5_tf, h5_ok, h5_pr, fr5⟩ :=
    evalMemStmt_gateSite_tap (R := R) (A := A) (u := u) (Dc := Dc)
      (om := om) (rem := r4) hw hL hfit C hCI4 h300 hCI4_lt hGrW
      hw4_lt ((fr4 dvCurGraph (by decide) (by decide)).trans
        ((h3_sc dvCurGraph (by decide) (by decide) (by decide)).trans h2_cg))
      g (.gateIn2 g) 1 hTap (Or.inr ⟨rfl, rfl⟩) h4_i h4_ng h4_td
      ((fr4 dvTmpB (by decide) (by decide)).trans
        ((h3_sc dvTmpB (by decide) (by decide) (by decide)).trans h2_tb))
      rfl ((fr4 dvTmpF (by decide) (by decide)).trans hv3_tf)
      (eAdd (eV dvI) (eMul (eC 2) (eV dvNumGates))) (by decide)
      ⟨ig_dv h2_12, ⟨trivial, ig_dv h2_12⟩⟩
      (fun m hm => ⟨⟨trivial, ⟨trivial, trivial⟩⟩, by
        rw [show ((siteFinEquiv n C.numGates).symm (.chainSite (.gateIn2 g))).val =
          (n + g.val) + 2 * C.numGates by
            simp only [siteFinEquiv, Equiv.coe_fn_symm_mk]; omega]
        exact evalHExpr_add (ig_eV ((hm dvI (by decide) (by decide)).trans h4_i))
          (evalHExpr_mul (ig_eC (c := 2) (by omega))
            (ig_eV ((hm dvNumGates (by decide) (by decide)).trans h4_ng))
            (by omega) (by omega))
          (by have := g.isLt; omega)⟩)
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr5; rw [Nat.sub_le_iff_le_add] at hr5
  have h45 := hMemStmt_seq_eq (by omega) hw3_lt e4 e5
  have h345 := hSeqApp_eval (by omega) [_, _, _, _, _] [_, _, _, _, _, _]
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hw2_lt e3 h45
  have h2345 := hMemStmt_seq_eq (by omega) hw1_lt e2 h345
  have hev := hSeqApp_eval (by omega) [_, _] [_, _, _, _, _, _, _, _, _, _, _, _]
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hwm e1 h2345
  have h5_te : w5 dvTmpE = dOut :=
    (fr5 dvTmpE (by decide) (by decide) (Or.inl (ig_lt300 hg300))).trans
      ((fr4 dvTmpE (by decide) (by decide)).trans
        ((h3_sc dvTmpE (by decide) (by decide) (by decide)).trans
          ((fr2 dvTmpE (by decide) (by decide)).trans (hv1_te.trans hdOut_eq.symm))))
  refine ⟨w5, r5, hev,
    Nat.sub_le_iff_le_add.mpr (by linarith only [hr1, hr2, hr3, hr4, hr5]),
    h5_te, hv5_tf, fun h hlt sd => ?_, fun s' sd' h' hne hA => ?_, fun x hx hn hg => ?_⟩
  · by_cases hv1 : h.val = dOut + 1
    · rw [show h = ⟨dOut + 1, by omega⟩ from Fin.ext hv1]; exact h5_ok sd
    · refine h5_pr _ _ _ (Or.inr (Fin.ne_of_val_ne hv1)) ?_
      refine ig_arc_frame_one hg300 ?_ fr4
      by_cases hv0 : h.val = dOut
      · rw [show h = ⟨dOut, by omega⟩ from Fin.ext hv0]; exact h3_ok sd
      · refine h3_pr _ _ _ (Or.inr (Fin.ne_of_val_ne hv0)) ?_
        refine ig_arc_frame_one hg300 ?_ fr2
        have hwu : wireUses C k ≠ [] := fun hnil => by
          rw [hdOut_eq, if_pos (by simp [hnil])] at hlt hv0 hv1; omega
        have hd1 : dOut = 1 := by
          rw [hdOut_eq, if_neg (Nat.ne_of_gt (List.length_pos_of_ne_nil hwu))]
        rw [show h = 0 from Fin.ext (by omega)]
        exact hws ▸ h1_src hwu sd
  · have h1A := h1_pr s' sd' h' (by
      rw [hws]; rcases hne with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Fin.ne_of_val_ne (by change h'.val ≠ 0; omega)))) hA
    have h3A := h3_pr s' sd' h' (hne.imp_right fun h => Fin.ne_of_val_ne (by dsimp only; omega))
      (ig_arc_frame_one hg300 h1A fr2)
    exact h5_pr s' sd' h' (hne.imp_right fun h => Fin.ne_of_val_ne (by dsimp only; omega))
      (ig_arc_frame_one hg300 h3A fr4)
  · exact (fr5 x hx (ig_not_mem_sub hn) hg).trans
      ((fr4 x hx (fun h => hn (by simp [fillInitSiteClobbers, h]))).trans
        ((fr3 x hx (ig_not_mem_sub hn) hg).trans
          ((fr2 x hx (fun h => hn (by simp [fillInitSiteClobbers, h]))).trans
            (fr1 x hx (ig_not_mem_sub hn) hg))))

private lemma ig_inPin_send {w R A u n eBeta eHigh eu L : ℕ}
    {Dc : ℕ → ℕ} (hw : 12 ≤ w) (hL : 1 ≤ L) (h2Lw : 2 ^ L < 2 ^ (w - 1))
    (hE : eBeta + eHigh + eu = L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) {graphP : ℕ}
    (hg300 : 300 ≤ graphP)
    (hGrW : graphP + 6 * (64 * (2 * (n + 3 * C.numGates + 2))) < 2 ^ w)
    (k kDst : Fin n) (e : BaseCircuitArc n C.numGates eu w L C)
    (hS : baseArcSrc hL hfit C e = .inPin k)
    (hD : baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C e = .inPin kDst)
    (hOut : Fin 64)
    (hGet : (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.inPin k))[hOut.val]? =
      some ⟨e, hS⟩)
    (hin_dst : (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.inPin kDst)).length =
      1)
    {wt : ℕ → ℕ} (om : ℕ → ℕ) (rt : ℕ) (hwt_lt : ∀ a, wt a < 2 ^ w)
    (ht_cg : wt dvCurGraph = graphP) (ht_i : wt dvI = k.val)
    (ht_te : wt dvTmpE = hOut.val) (hp0 : wt dvP0 = kDst.val)
    (hp1 : wt dvP1 = (finVecEquiv eHigh (baseArcDispl (eBeta := eBeta) C e)).val)
    (hrem : 800 * w + 4500 ≤ rt) :
    ∃ w5 r5,
      evalMemStmt w R A u Dc (mSeqList [
        hWriteGraphMirrorPair (eV dvI) (eV dvTmpE) (eV dvP0) (eC 0) (eV dvP1),
        hAssign dvTmpE (eAdd (eV dvTmpE) (eC 1))
      ]) wt om rt = some (w5, om, r5) ∧
      rt ≤ r5 + (800 * w + 4500) ∧
      w5 dvTmpE = hOut.val + 1 ∧
      (∀ side : Fin 2,
        Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP w5 (.inPin k) side hOut) ∧
      (∀ s' : CircuitSite n C.numGates, ∀ sd' : Fin 2, ∀ h' : Fin 64,
        (s' ≠ .inPin k ∨ h' ≠ hOut) →
        Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wt s' sd' h' →
        Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP w5 s' sd' h') ∧
      (∀ x, 32 ≤ x → x ∉ [dvTmpE, dvAux0, dvAux1, dvAux2, dvAux3, dvAux4, dvTmpC] →
        (x < graphP ∨ graphP + 6 * (64 * (2 * (n + 3 * C.numGates + 2))) ≤ x) →
        w5 x = wt x) := by
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ (w - 1) * 2 = 2 ^ w := by rw [← Nat.pow_succ]; congr 1; omega
  have hin_idx0 : (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
      (.inPin kDst)).idxOf ⟨e, hD⟩ = 0 := by
    have := List.idxOf_lt_length_iff.mpr (baseArcInList_mem (eBeta := eBeta) (eHigh := eHigh)
      hL hfit C (.inPin kDst) ⟨e, hD⟩)
    omega
  have hSpec := baseArc64_real_spec64 (eBeta := eBeta) (eHigh := eHigh) hL hfit C
    (.inPin k) (.inPin kDst) e hS hD hOut hGet
  have hSpec' : ∀ side : Fin 2,
      let G0w := pairedInitGraphWith eBeta eHigh eu w A L hL hfit C
      G0w.dst ((.inPin k, side), hOut) = (.inPin kDst, side) ∧
      (G0w.inSlot ((.inPin k, side), hOut)).val = (0 : Fin 64).val ∧
      (finVecEquiv eHigh (G0w.displ ((.inPin k, side), hOut))).val =
        if side = 0 then (finVecEquiv eHigh (baseArcDispl (eBeta := eBeta) C e)).val else 0 :=
    fun side => by
      rcases hSpec side with ⟨a, b, c_⟩
      exact ⟨a, b.trans hin_idx0, c_⟩
  have hdp_w : (finVecEquiv eHigh (baseArcDispl (eBeta := eBeta) C e)).val < 2 ^ w :=
    lt_trans (finVecEquiv eHigh _).isLt (by
      have := Nat.pow_le_pow_right (n := 2) (by decide) (show eHigh ≤ L by omega)
      omega)
  obtain ⟨w4, r4, e4, hr4, hw4_lt, h4_ok, h4_pres, fr4⟩ :=
    ig_mp_arc64 R A u Dc hw hL hfit C hg300 hGrW (.inPin k) (.inPin kDst) hOut 0 _ hdp_w hSpec'
      (eV dvI) (eV dvTmpE) (eV dvP0) (eC 0) (eV dvP1) om rt hwt_lt ht_cg
      (fun m hm => ig_eV ((hm dvI (by decide) (by decide)).trans ht_i))
      (fun m hm => ig_eV ((hm dvTmpE (by decide) (by decide)).trans ht_te))
      (fun m hm => ig_eV ((hm dvP0 (by decide) (by decide)).trans hp0))
      (fun _ _ => ig_eC (c := 0) (by omega))
      (fun m hm => ig_eV ((hm dvP1 (by decide) (by decide)).trans hp1))
      (by dsimp only [writeMirrorPairCost, hExprCost]; linarith only [hrem])
  dsimp only [writeMirrorPairCost, hExprCost] at hr4
  have h4_te : w4 dvTmpE = hOut.val :=
    (fr4 dvTmpE (by decide) (by decide) (Or.inl (ig_lt300 hg300))).trans ht_te
  obtain ⟨w5, r5, e5, hr5, _, hv5, fr5⟩ :=
    ig_assign R A u Dc (by omega) h2_12 dvTmpE om r4 hw4_lt
      (evalHExpr_add (ig_eV h4_te) (ig_eC (c := 1) (by omega)) (by have := hOut.isLt; omega))
      (by dsimp only [hExprCost]; linarith only [hrem, hr4])
  dsimp only [hExprCost] at hr5
  exact ⟨w5, r5, hMemStmt_seq_eq (by omega) hwt_lt e4 e5,
    by linarith only [hr4, hr5], hv5,
    fun side => ig_arc_frame_one hg300 (h4_ok side) fr5,
    fun s' sd' h' hne hA => ig_arc_frame_one hg300 (h4_pres s' sd' h' hne hA) fr5,
    fun x hx hn hg => (fr5 x hx (fun h => hn (by simp [h]))).trans
      (fr4 x hx (ig_not_mem_sub hn) hg)⟩

private lemma ig_inPin_recv {w R A u n eBeta eHigh eu L : ℕ}
    {Dc : ℕ → ℕ} (hw : 12 ≤ w) (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) {hp0 graphP : ℕ} {wt : ℕ → ℕ} (om : ℕ → ℕ) (rt : ℕ)
    (hCI : CircuitInfoMemOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C hp0 wt)
    (h300 : 300 ≤ hp0)
    (hCI_lt : wt dvTermSPtr + 2 * (n + 3 * C.numGates + 2) ≤ graphP)
    (hGrW : graphP + 6 * (64 * (2 * (n + 3 * C.numGates + 2))) < 2 ^ w)
    (k kSrc : Fin n) (e : BaseCircuitArc n C.numGates eu w L C)
    (hS : baseArcSrc hL hfit C e = .inPin kSrc)
    (hD : baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C e = .inPin k)
    (hNonSrc : ∀ p, e ≠ .src p)
    (hin_k : baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.inPin k) = [⟨e, hD⟩])
    (ho_src : baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.inPin kSrc) =
      (if hwu : wireUses C ⟨kSrc.val, by omega⟩ ≠ [] then
        [⟨.src ⟨⟨kSrc.val, by omega⟩, hwu⟩, by simp [baseArcSrc, wireSourceSite]⟩]
       else []) ++ [⟨e, hS⟩])
    (hwt_lt : ∀ a, wt a < 2 ^ w)
    (ht_cg : wt dvCurGraph = graphP) (ht_i : wt dvI = k.val)
    (ht_tf : wt dvTmpF = (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
      (.inPin k)).length)
    (hp0 : wt dvP0 = kSrc.val)
    (hrem : 800 * w + 5100 ≤ rt) :
    let dOut := (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.inPin k)).length
    ∃ w8 r8, ∃ hdLt : dOut < 64,
      evalMemStmt w R A u Dc (mSeqList [
        hAssign dvTmp2 (eLoad (eAdd (eV dvWUCnt) (eV dvP0))),
        hIfZero (eV dvTmp2) (hAssign dvTmp2 (eC 0)) (hAssign dvTmp2 (eC 1)),
        hAssign dvTmp3 (eLoad (eAdd (eAdd (eV dvTermSPtr) (eV dvTermBase)) (eV dvP0))),
        hWriteGraphMirrorPair (eV dvI) (eV dvTmpF) (eV dvP0) (eAdd (eV dvTmp3) (eV dvTmp2))
          (eC 0),
        hAssign dvTmpF (eAdd (eV dvTmpF) (eC 1))
      ]) wt om rt = some (w8, om, r8) ∧
      rt ≤ r8 + (800 * w + 5100) ∧
      w8 dvTmpF = dOut + 1 ∧
      (∀ side : Fin 2, Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP w8
        (.inPin k) side ⟨dOut, hdLt⟩) ∧
      (∀ s' : CircuitSite n C.numGates, ∀ sd' : Fin 2, ∀ h' : Fin 64,
        (s' ≠ .inPin k ∨ h' ≠ ⟨dOut, hdLt⟩) →
        Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wt s' sd' h' →
        Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP w8 s' sd' h') ∧
      (∀ x, 32 ≤ x →
        x ∉ [dvTmp2, dvTmp3, dvTmpF, dvAux0, dvAux1, dvAux2, dvAux3, dvAux4, dvTmpC] →
        (x < graphP ∨ graphP + 6 * (64 * (2 * (n + 3 * C.numGates + 2))) ≤ x) →
        w8 x = wt x) := by
  intro dOut
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hwu0 := hCI.hpLo_le; have hwp := hCI.wuCnt_ptr; have hap := hCI.arc_ptr
  have hg300 : 300 ≤ graphP := by omega
  set numSites := n + 3 * C.numGates + 2
  set kSrcFin : Fin (n + C.numGates) := ⟨kSrc.val, by omega⟩
  obtain ⟨w4, r4, e4, hr4, hw4_lt, hv4, fr4⟩ :=
    ig_assign_load R A u Dc (by omega) h2_12 dvTmp2 om rt hwt_lt
      (evalHExpr_add (ig_eV (s := dvWUCnt) rfl) (ig_eV hp0) (by have := kSrc.isLt; omega))
      (by omega) (hCI.wuCnt_eq kSrcFin)
      (by dsimp only [hExprCost]; linarith only [hrem])
  dsimp only [hExprCost] at hr4
  obtain ⟨w5, r5, e5, hr5, hw5_lt, hv5, fr5⟩ :=
    ig_ifZero_t2_01 R A u Dc hw om r4 hw4_lt hv4 (by linarith only [hrem, hr4])
  have hk5 : ∀ x, 32 ≤ x → x ≠ dvTmp2 → w5 x = wt x :=
    fun x hx hn => (fr5 x hx hn).trans (fr4 x hx hn)
  set kSrcS : Fin numSites := (siteFinEquiv n C.numGates).symm (.inPin kSrc)
  set dInSrc := (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.inPin kSrc)).length
  have hdin_mem : w5 (wt dvTermSPtr + numSites + kSrc.val) = dInSrc := by
    refine (hk5 _ (by omega) (ig_ne300 (by omega))).trans ?_
    have h := hCI.siteDIn_eq kSrcS
    rwa [Equiv.apply_symm_apply] at h
  obtain ⟨w6, r6, e6, hr6, hw6_lt, hv6, fr6⟩ :=
    ig_assign_load R A u Dc (by omega) h2_12 dvTmp3 om r5 hw5_lt
      (evalHExpr_add
        (evalHExpr_add (ig_eV (hk5 dvTermSPtr (by decide) (by decide)))
          (ig_eV ((hk5 dvTermBase (by decide) (by decide)).trans hCI.numSites_eq)) (by omega))
        (ig_eV ((hk5 dvP0 (by decide) (by decide)).trans hp0)) (by have := kSrc.isLt; omega))
      (by omega) hdin_mem (by dsimp only [hExprCost]; linarith only [hrem, hr4, hr5])
  dsimp only [hExprCost] at hr6
  have hk6 : ∀ x, 32 ≤ x → x ∉ [dvTmp2, dvTmp3] → w6 x = wt x := fun x hx hn =>
    (fr6 x hx (fun h => hn (by simp [h]))).trans (hk5 x hx (fun h => hn (by simp [h])))
  have h6_t2 : w6 dvTmp2 = if (wireUses C kSrcFin).length = 0 then 0 else 1 :=
    (fr6 dvTmp2 (by decide) (by decide)).trans hv5
  have hdOut_lt : dOut < 64 := by
    have h := baseArcSiteDeg_le_three (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.inPin k)
    rw [← baseArcOutIn_length_add (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.inPin k)] at h
    dsimp only [dOut]; omega
  set hOut : Fin 64 := ⟨dOut, hdOut_lt⟩
  have houtIdx_src : (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
      (.inPin kSrc)).idxOf ⟨e, hS⟩ = if (wireUses C kSrcFin).length = 0 then 0 else 1 := by
    rw [ho_src]
    by_cases hwu : wireUses C kSrcFin = []
    · have hl : (wireUses C kSrcFin).length = 0 := by simp [hwu]
      rw [dif_neg (fun h => h hwu), if_pos hl, List.nil_append, List.idxOf_cons_self]
    · have hl : (wireUses C kSrcFin).length ≠ 0 := fun h => hwu (List.eq_nil_of_length_eq_zero h)
      rw [dif_pos hwu, if_neg hl, List.idxOf_append,
        if_neg (by rw [List.mem_singleton]; exact fun heq => hNonSrc _ (congrArg Subtype.val heq)),
        List.idxOf_cons_self, List.length_singleton]
  set inHVal := dInSrc + (if (wireUses C kSrcFin).length = 0 then 0 else 1)
  have hinH_lt : inHVal < 64 := by
    have h := baseArcSiteDeg_le_three (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.inPin kSrc)
    rw [← baseArcOutIn_length_add (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.inPin kSrc)] at h
    dsimp only [inHVal, dInSrc]; split_ifs <;> omega
  set inHF : Fin 64 := ⟨inHVal, hinH_lt⟩
  have hSpec := baseArc64_shadow_spec64 (eBeta := eBeta) (eHigh := eHigh) hL hfit C
    (.inPin k) (.inPin kSrc) e hS hD 0 hOut (Nat.add_zero _).symm (by rw [hin_k]; rfl)
  have hSpec' : ∀ side : Fin 2,
      let G0w := pairedInitGraphWith eBeta eHigh eu w A L hL hfit C
      G0w.dst ((.inPin k, side), hOut) = (.inPin kSrc, side) ∧
      (G0w.inSlot ((.inPin k, side), hOut)).val = inHF.val ∧
      (finVecEquiv eHigh (G0w.displ ((.inPin k, side), hOut))).val =
        if side = 0 then 0 else 0 := fun side => by
    rcases hSpec side with ⟨a, b, c_⟩
    exact ⟨a, by dsimp only [inHF, inHVal, dInSrc]; rw [b, houtIdx_src],
      by rw [c_]; split_ifs <;> rfl⟩
  have h6_i : w6 dvI = k.val := (hk6 dvI (by decide) (by decide)).trans ht_i
  have h6_tf : w6 dvTmpF = dOut := (hk6 dvTmpF (by decide) (by decide)).trans ht_tf
  have h6_p0 : w6 dvP0 = kSrc.val := (hk6 dvP0 (by decide) (by decide)).trans hp0
  have h6_cg : w6 dvCurGraph = graphP := (hk6 dvCurGraph (by decide) (by decide)).trans ht_cg
  obtain ⟨w7, r7, e7, hr7, hw7_lt, h7_ok, h7_pres, fr7⟩ :=
    ig_mp_arc64 R A u Dc hw hL hfit C hg300 hGrW (.inPin k) (.inPin kSrc) hOut inHF 0 (by omega)
      hSpec'
      (eV dvI) (eV dvTmpF) (eV dvP0) (eAdd (eV dvTmp3) (eV dvTmp2)) (eC 0)
      om r6 hw6_lt h6_cg
      (fun m hm => ig_eV ((hm dvI (by decide) (by decide)).trans h6_i))
      (fun m hm => ig_eV ((hm dvTmpF (by decide) (by decide)).trans h6_tf))
      (fun m hm => ig_eV ((hm dvP0 (by decide) (by decide)).trans h6_p0))
      (fun m hm => evalHExpr_add
        (ig_eV ((hm dvTmp3 (by decide) (by decide)).trans hv6))
        (ig_eV ((hm dvTmp2 (by decide) (by decide)).trans h6_t2))
        (by dsimp only [inHVal] at hinH_lt; omega))
      (fun _ _ => ig_eC (c := 0) (by omega))
      (by dsimp only [writeMirrorPairCost, hExprCost]; linarith only [hrem, hr4, hr5, hr6])
  dsimp only [writeMirrorPairCost, hExprCost] at hr7
  have h7_tf : w7 dvTmpF = dOut :=
    (fr7 dvTmpF (by decide) (by decide) (Or.inl (ig_lt300 hg300))).trans h6_tf
  obtain ⟨w8, r8, e8, hr8, _, hv8, fr8⟩ :=
    ig_assign R A u Dc (by omega) h2_12 dvTmpF om r7 hw7_lt
      (evalHExpr_add (ig_eV h7_tf) (ig_eC (c := 1) (by omega)) (by omega))
      (by dsimp only [hExprCost]; linarith only [hrem, hr4, hr5, hr6, hr7])
  dsimp only [hExprCost] at hr8
  refine ⟨w8, r8, hdOut_lt,
    hMemStmt_seq_eq (by omega) hwt_lt e4
      (hMemStmt_seq_eq (by omega) hw4_lt e5
        (hMemStmt_seq_eq (by omega) hw5_lt e6
          (hMemStmt_seq_eq (by omega) hw6_lt e7 e8))),
    by linarith only [hr4, hr5, hr6, hr7, hr8], hv8,
    fun side => ig_arc_frame_one hg300 (h7_ok side) fr8,
    fun s' sd' h' hne hA => ig_arc_frame_one hg300
      (h7_pres s' sd' h' hne (ig_arc_frame_sc hg300 hA hk6)) fr8,
    fun x hx hn hg => (fr8 x hx (fun h => hn (by simp [h]))).trans
      ((fr7 x hx (ig_not_mem_sub hn) hg).trans (hk6 x hx (ig_not_mem_sub hn)))⟩

lemma evalMemStmt_hFillInitSite_inPin {w R A u n eBeta eHigh eu L : ℕ}
    {Dc : ℕ → ℕ} (hw : 12 ≤ w) (hL : 1 ≤ L) (hLw : L < w - 1) (h2Lw : 2 ^ L < 2 ^ (w - 1))
    (hE : eBeta + eHigh + eu = L) (hR : R = 2 ^ (eBeta + eHigh)) (hu : u = 2 ^ eu)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) {hp0 graphP : ℕ} {wm om : ℕ → ℕ} {rem : ℕ}
    (hCI : CircuitInfoMemOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C hp0 wm)
    (h300 : 300 ≤ hp0)
    (hCI_lt : wm dvTermSPtr + 2 * (n + 3 * C.numGates + 2) ≤ graphP)
    (hGrW : graphP + 6 * (64 * (2 * (n + 3 * C.numGates + 2))) < 2 ^ w)
    (hTrW : (4 + A) * w + 4 * L * u * (31 + 5 * Compression.bitonicLayerCount L) * w <
      2 ^ (w - 1))
    (hwm : ∀ a, wm a < 2 ^ w) (hCur : wm dvCurGraph = graphP)
    (k : Fin n) (hI : wm dvI = k.val)
    (hW : wm dvW = w) (hA : wm dvA = A) (hL_m : wm dvL = L) (hB0_m : wm dvB0 = 2 ^ eBeta)
    (hR_m : wm dvR = R) (hU_m : wm dvU = u)
    (hTA : wm dvTmpA = n + C.numGates) (hTE : wm dvTmpE = 0)
    (hTF : wm dvTmpF = (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
      (.inPin k)).length)
    (hrem : decodeTraceCost w + 2500 * w + 14000 ≤ rem) :
    let dOut := (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.inPin k)).length
    let dIn := (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.inPin k)).length
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mSeqList [
        hAssign dvTmp2 (eLoad (eAdd (eV dvWUCnt) (eV dvI))),
        hIfZero (eV dvTmp2) .nop (mSeqList [
          hAssign dvTmpD (eLoad (eAdd (eAdd (eV dvWUCnt) (eV dvTmpA)) (eV dvI))),
          hWriteGraphMirrorPair (eV dvI) (eV dvTmpE) (eAdd (eV dvTmpA) (eV dvTmpD))
            (eC 0) (eC 0),
          hAssign dvTmpE (eAdd (eV dvTmpE) (eC 1))
        ]),
        hAssign dvTmp1 (eV dvI),
        hDecodeTracePin,
        hIfZero (eMod (eV dvP3) (eC 2))
          (hIfZero (eV dvP3) .nop (mSeqList [
            hAssign dvTmp2 (eLoad (eAdd (eV dvWUCnt) (eV dvP0))),
            hIfZero (eV dvTmp2) (hAssign dvTmp2 (eC 0)) (hAssign dvTmp2 (eC 1)),
            hAssign dvTmp3 (eLoad (eAdd (eAdd (eV dvTermSPtr) (eV dvTermBase)) (eV dvP0))),
            hWriteGraphMirrorPair (eV dvI) (eV dvTmpF) (eV dvP0) (eAdd (eV dvTmp3) (eV dvTmp2))
              (eC 0),
            hAssign dvTmpF (eAdd (eV dvTmpF) (eC 1))
          ]))
          (mSeqList [
            hWriteGraphMirrorPair (eV dvI) (eV dvTmpE) (eV dvP0) (eC 0) (eV dvP1),
            hAssign dvTmpE (eAdd (eV dvTmpE) (eC 1))
          ])
      ]) wm om rem = some (wm', om, rem') ∧
      rem - (decodeTraceCost w + 2500 * w + 14000) ≤ rem' ∧
      wm' dvTmpE = dOut ∧ wm' dvTmpF = dOut + dIn ∧
      (∀ h : Fin 64, h.val < dOut + dIn → ∀ side : Fin 2,
        Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm' (.inPin k) side h) ∧
      (∀ s' : CircuitSite n C.numGates, ∀ sd' : Fin 2, ∀ h' : Fin 64,
        (s' ≠ .inPin k ∨ dOut + dIn ≤ h'.val) →
        Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm s' sd' h' →
        Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm' s' sd' h') ∧
      (∀ x, 32 ≤ x → x ∉ fillInitSiteClobbers →
        (x < graphP ∨ graphP + 6 * (64 * (2 * (n + 3 * C.numGates + 2))) ≤ x) →
        wm' x = wm x) := by
  intro dOut dIn
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ (w - 1) * 2 = 2 ^ w := by rw [← Nat.pow_succ]; congr 1; omega
  have hg300 : 300 ≤ graphP := by
    have := hCI.hpLo_le; have := hCI.wuCnt_ptr; have := hCI.arc_ptr; omega
  set numSites := n + 3 * C.numGates + 2
  set kFin : Fin (n + C.numGates) := ⟨k.val, by omega⟩
  have hws : wireSourceSite C kFin = .inPin k := by
    dsimp only [wireSourceSite, kFin]; rw [dif_pos k.isLt]
  set srcP : List { e : BaseCircuitArc n C.numGates eu w L C //
      baseArcSrc hL hfit C e = .inPin k } :=
    if hwu : wireUses C ⟨k.val, by omega⟩ ≠ [] then
      [⟨.src ⟨⟨k.val, by omega⟩, hwu⟩, by simp [baseArcSrc, wireSourceSite]⟩]
    else []
  have hsrcP_len : srcP.length = if (wireUses C kFin).length = 0 then 0 else 1 := by
    dsimp only [srcP, kFin]
    by_cases hwu : wireUses C ⟨k.val, by omega⟩ = []
    · simp [hwu]
    · have hl : (wireUses C ⟨k.val, by omega⟩).length ≠ 0 :=
        fun h => hwu (List.eq_nil_of_length_eq_zero h)
      simp [hwu, hl]
  let s0 : MemStmt := hAssign dvTmp2 (eLoad (eAdd (eV dvWUCnt) (eV dvI)))
  let s1 : MemStmt := hIfZero (eV dvTmp2) .nop (mSeqList [
    hAssign dvTmpD (eLoad (eAdd (eAdd (eV dvWUCnt) (eV dvTmpA)) (eV dvI))),
    hWriteGraphMirrorPair (eV dvI) (eV dvTmpE) (eAdd (eV dvTmpA) (eV dvTmpD)) (eC 0) (eC 0),
    hAssign dvTmpE (eAdd (eV dvTmpE) (eC 1)) ])
  let sRecv : MemStmt := mSeqList [
    hAssign dvTmp2 (eLoad (eAdd (eV dvWUCnt) (eV dvP0))),
    hIfZero (eV dvTmp2) (hAssign dvTmp2 (eC 0)) (hAssign dvTmp2 (eC 1)),
    hAssign dvTmp3 (eLoad (eAdd (eAdd (eV dvTermSPtr) (eV dvTermBase)) (eV dvP0))),
    hWriteGraphMirrorPair (eV dvI) (eV dvTmpF) (eV dvP0) (eAdd (eV dvTmp3) (eV dvTmp2)) (eC 0),
    hAssign dvTmpF (eAdd (eV dvTmpF) (eC 1)) ]
  let sSend : MemStmt := mSeqList [
    hWriteGraphMirrorPair (eV dvI) (eV dvTmpE) (eV dvP0) (eC 0) (eV dvP1),
    hAssign dvTmpE (eAdd (eV dvTmpE) (eC 1)) ]
  let s4 : MemStmt := hIfZero (eMod (eV dvP3) (eC 2)) (hIfZero (eV dvP3) .nop sRecv) sSend
  obtain ⟨w1, r1, e1, hr1, hv1_te, h1_src, h1_pres, fr1⟩ :=
    evalMemStmt_fillInitSite_srcWire (om := om) (rem := rem) hw hL hfit C hCI h300 hCI_lt hGrW
      hwm hCur kFin (ig_wireSource_getSrc hL hfit C kFin) hI hTA hTE (by linarith only [hrem])
  have hr1' := Nat.sub_le_iff_le_add.mp hr1; clear hr1
  have hw1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om w1 om r1 e1 hwm).2
  have h1_i : w1 dvI = k.val :=
    (fr1 dvI (by decide) (by decide) (Or.inl (ig_lt300 hg300))).trans hI
  obtain ⟨w2, r2, e2, hr2, hw2_lt, hv2, fr2⟩ :=
    ig_assign R A u Dc (by omega) h2_12 dvTmp1 om r1 hw1_lt (ig_eV h1_i)
      (by dsimp only [hExprCost]; linarith only [hrem, hr1'])
  dsimp only [hExprCost] at hr2
  have hk2 : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmpD, dvTmpE, dvAux0, dvAux1, dvAux2, dvAux3,
      dvAux4, dvTmpC] → (x < graphP ∨ graphP + 6 * (64 * (2 * numSites)) ≤ x) → w2 x = wm x :=
    fun x hx hn hg => (fr2 x hx (fun h => hn (by simp [h]))).trans (fr1 x hx (ig_not_mem_sub hn) hg)
  have hsc2 : ∀ x, 32 ≤ x → x < 300 → x ∉ [dvTmp1, dvTmp2, dvTmpD, dvTmpE, dvAux0, dvAux1,
      dvAux2, dvAux3, dvAux4, dvTmpC] → w2 x = wm x :=
    fun x h1 h2 hn => hk2 x h1 hn (Or.inl (by omega))
  obtain ⟨w3, r3, e3, hr3, fr3, h3_sp⟩ :=
    evalMemStmt_hDecodeTracePin (R := R) (A := A) (u := u) (Dc := Dc)
      (om := om) (rem := r2) (k := k.val) hw hL hLw h2Lw
      hE hR hu (by have := k.isLt; omega) hTrW hw2_lt hv2
      ((hsc2 dvW (by decide) (by decide) (by decide)).trans hW)
      ((hsc2 dvA (by decide) (by decide) (by decide)).trans hA)
      ((hsc2 dvL (by decide) (by decide) (by decide)).trans hL_m)
      ((hsc2 dvB0 (by decide) (by decide) (by decide)).trans hB0_m)
      ((hsc2 dvR (by decide) (by decide) (by decide)).trans hR_m)
      ((hsc2 dvU (by decide) (by decide) (by decide)).trans hU_m)
      ((hsc2 dvJobOutPtr (by decide) (by decide) (by decide)).trans hCI.twoPowEHigh_eq)
      ((hsc2 dvWUMaskPtr (by decide) (by decide) (by decide)).trans hCI.rowWords_eq)
      (by linarith only [hrem, hr1', hr2])
  have hr3' := Nat.sub_le_iff_le_add.mp hr3; clear hr3
  have hw3_lt := (evalMemStmt_props w R A u Dc (by omega) r2 _ w2 om w3 om r3 e3 hw2_lt).2
  have hk3 : ∀ x, 32 ≤ x → x ∉ fillInitSiteClobbers →
      (x < graphP ∨ graphP + 6 * (64 * (2 * numSites)) ≤ x) → w3 x = wm x := fun x hx hn hg =>
    (fr3 x hx (ig_not_mem_sub hn)).trans (hk2 x hx (ig_not_mem_sub hn) hg)
  have h3_te : w3 dvTmpE = srcP.length :=
    (fr3 dvTmpE (by decide) (by decide)).trans
      ((fr2 dvTmpE (by decide) (by decide)).trans (hv1_te.trans hsrcP_len.symm))
  have h3_tf : w3 dvTmpF = dOut :=
    (fr3 dvTmpF (by decide) (by decide)).trans
      ((fr2 dvTmpF (by decide) (by decide)).trans
        ((fr1 dvTmpF (by decide) (by decide) (Or.inl (ig_lt300 hg300))).trans hTF))
  rw [hu] at h3_sp
  have hp3_le4 : w3 dvP3 ≤ 4 := by
    cases ht : traceBitSlotInfo w A (2 ^ eu) L k.val with
    | none => rw [ht] at h3_sp; omega
    | some kind => cases kind <;> rw [ht] at h3_sp <;> dsimp only at h3_sp <;> omega
  obtain ⟨wt, rt, et, hrt, hwt_lt, frt⟩ :=
    ig_ifZero R A u Dc (by omega) h2_12 (hIfZero (eV dvP3) .nop sRecv) sSend om r3 hw3_lt
      (evalHExpr_mod (ig_eV (s := dvP3) rfl) (ig_eC (c := 2) (by omega)) (by omega) (by decide)
        (by omega))
      (by dsimp only [hExprCost]; linarith only [hrem, hr1', hr2, hr3'])
  dsimp only [hExprCost] at hrt
  have hkt : ∀ x, 32 ≤ x → x ∉ fillInitSiteClobbers →
      (x < graphP ∨ graphP + 6 * (64 * (2 * numSites)) ≤ x) → wt x = wm x :=
    fun x hx hn hg => (frt x hx).trans (hk3 x hx hn hg)
  have h1t_ge : ∀ x, graphP ≤ x → wt x = w1 x := fun x hx =>
    (frt x (by omega)).trans
      ((fr3 x (by omega) (ig_not_mem (B := 300) (by decide) (by omega))).trans
        (fr2 x (by omega) (ig_ne300 (le_trans hg300 hx))))
  have hpres_t : ∀ s' sd' h',
      (s' ≠ .inPin k ∨ (wireUses C kFin).length = 0 ∨ h' ≠ 0) →
      Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm s' sd' h' →
      Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wt s' sd' h' :=
    fun s' sd' h' hne hA =>
      ig_arc_frame_ge (h1_pres s' sd' h' (by rw [hws]; exact hne) hA) h1t_ge
  have hsrc_t : ∀ hwu : wireUses C kFin ≠ [], ∀ side : Fin 2,
      Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wt (.inPin k) side 0 :=
    fun hwu side => ig_arc_frame_ge (by have h := h1_src hwu side; rwa [hws] at h) h1t_ge
  have ht_te : wt dvTmpE = srcP.length := (frt dvTmpE (by decide)).trans h3_te
  have ht_tf : wt dvTmpF = dOut := (frt dvTmpF (by decide)).trans h3_tf
  have ht_i : wt dvI = k.val :=
    (hkt dvI (by decide) (by decide) (Or.inl (ig_lt300 hg300))).trans hI
  have ht_cg : wt dvCurGraph = graphP :=
    (hkt dvCurGraph (by decide) (by decide) (Or.inl (ig_lt300 hg300))).trans hCur
  have hwrap : ∀ {wf rf}, evalMemStmt w R A u Dc s4 w3 om r3 = some (wf, om, rf) →
      evalMemStmt w R A u Dc (mSeqList [s0, s1, hAssign dvTmp1 (eV dvI), hDecodeTracePin, s4])
        wm om rem = some (wf, om, rf) := fun he4 =>
    hSeqApp_eval (by omega) [s0, s1] [hAssign dvTmp1 (eV dvI), hDecodeTracePin, s4]
      (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hwm e1
      (hMemStmt_seq_eq (by omega) hw1_lt e2 (hMemStmt_seq_eq (by omega) hw2_lt e3 he4))
  have hsrc_of_lt : ∀ h : Fin 64, h.val < srcP.length → h = 0 ∧ wireUses C kFin ≠ [] := by
    intro h hh
    rw [hsrcP_len] at hh
    by_cases hw0 : (wireUses C kFin).length = 0
    · rw [if_pos hw0] at hh; omega
    · rw [if_neg hw0] at hh
      exact ⟨Fin.ext (by change h.val = 0; omega),
        List.ne_nil_of_length_pos (Nat.pos_of_ne_zero hw0)⟩
  have hne_src : ∀ {s' : CircuitSite n C.numGates} {h' : Fin 64},
      (s' ≠ .inPin k ∨ srcP.length ≤ h'.val) →
      (s' ≠ .inPin k ∨ (wireUses C kFin).length = 0 ∨ h' ≠ 0) := by
    rintro s' h' (hs | hh)
    · exact Or.inl hs
    · right; by_cases hw0 : (wireUses C kFin).length = 0
      · exact Or.inl hw0
      · right; intro h0; subst h0; rw [hsrcP_len, if_neg hw0] at hh; change 1 ≤ 0 at hh; omega
  have hRunSend : ∀ (e : BaseCircuitArc n C.numGates eu w L C) (kDst : Fin n)
      (hS : baseArcSrc hL hfit C e = .inPin k)
      (hD : baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C e = .inPin kDst),
      baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.inPin k) =
        srcP ++ [⟨e, hS⟩] →
      baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.inPin k) = [] →
      (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.inPin kDst)).length = 1 →
      w3 dvP3 % 2 ≠ 0 → w3 dvP0 = kDst.val →
      w3 dvP1 = (finVecEquiv eHigh (baseArcDispl (eBeta := eBeta) C e)).val →
      ∃ wm' rem',
        evalMemStmt w R A u Dc (mSeqList [s0, s1, hAssign dvTmp1 (eV dvI), hDecodeTracePin, s4])
          wm om rem = some (wm', om, rem') ∧
        rem - (decodeTraceCost w + 2500 * w + 14000) ≤ rem' ∧
        wm' dvTmpE = dOut ∧ wm' dvTmpF = dOut + dIn ∧
        (∀ h : Fin 64, h.val < dOut + dIn → ∀ side : Fin 2,
          Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm'
            (.inPin k) side h) ∧
        (∀ s' : CircuitSite n C.numGates, ∀ sd' : Fin 2, ∀ h' : Fin 64,
          (s' ≠ .inPin k ∨ dOut + dIn ≤ h'.val) →
          Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm s' sd' h' →
          Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm' s' sd' h') ∧
        (∀ x, 32 ≤ x → x ∉ fillInitSiteClobbers →
          (x < graphP ∨ graphP + 6 * (64 * (2 * numSites)) ≤ x) → wm' x = wm x) := by
    intro e kDst hS hD ho_eq hi_eq hin_dst hmod hp0 hp1
    have hdO : dOut = srcP.length + 1 := by
      dsimp only [dOut]; rw [ho_eq, List.length_append, List.length_singleton]
    have hdI : dIn = 0 := by dsimp only [dIn]; rw [hi_eq]; rfl
    have hOut_lt : srcP.length < 64 := by rw [hsrcP_len]; split_ifs <;> omega
    let hOut : Fin 64 := ⟨srcP.length, hOut_lt⟩
    have hGet : (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
        (.inPin k))[hOut.val]? = some ⟨e, hS⟩ := by
      rw [ho_eq, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
    obtain ⟨w5, r5, e5, hr5, hv5, h5_ok, h5_pr, fr5⟩ :=
      ig_inPin_send (R := R) (A := A) (u := u) (Dc := Dc)
        hw hL h2Lw hE hfit C hg300 hGrW k kDst e hS hD hOut hGet hin_dst
        om rt hwt_lt ht_cg ht_i ht_te
        ((frt dvP0 (by decide)).trans hp0) ((frt dvP1 (by decide)).trans hp1)
        (by linarith only [hrem, hr1', hr2, hr3', hrt])
    have et' := et; rw [if_neg hmod] at et'
    refine ⟨w5, r5, hwrap (et'.trans e5),
      Nat.sub_le_iff_le_add.mpr (by linarith only [hr1', hr2, hr3', hrt, hr5]),
      hv5.trans hdO.symm,
      (fr5 dvTmpF (by decide) (by decide) (Or.inl (ig_lt300 hg300))).trans
        (by rw [ht_tf, hdI, Nat.add_zero]),
      fun h hh side => ?_, fun s' sd' h' hne hA => ?_,
      fun x hx hn hg => (fr5 x hx (ig_not_mem_sub hn) hg).trans (hkt x hx hn hg)⟩
    · by_cases heq : h.val = srcP.length
      · have : h = hOut := Fin.ext heq; subst this; exact h5_ok side
      · rcases hsrc_of_lt h (by omega) with ⟨rfl, hwu⟩
        exact h5_pr _ _ _ (Or.inr (fun h0 => heq (congrArg Fin.val h0))) (hsrc_t hwu side)
    · exact h5_pr s' sd' h' (hne.imp_right fun hh h0 => by
        have := congrArg Fin.val h0; dsimp only [hOut] at this; omega)
        (hpres_t s' sd' h' (hne_src (hne.imp_right fun hh => by omega)) hA)
  have hRunRecv : ∀ (e : BaseCircuitArc n C.numGates eu w L C) (kSrc : Fin n)
      (hS : baseArcSrc hL hfit C e = .inPin kSrc)
      (hD : baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C e = .inPin k),
      (∀ p, e ≠ .src p) →
      baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.inPin k) = srcP →
      baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.inPin k) = [⟨e, hD⟩] →
      baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.inPin kSrc) =
        (if hwu : wireUses C ⟨kSrc.val, by omega⟩ ≠ [] then
          [⟨.src ⟨⟨kSrc.val, by omega⟩, hwu⟩, by simp [baseArcSrc, wireSourceSite]⟩]
         else []) ++ [⟨e, hS⟩] →
      w3 dvP3 % 2 = 0 → w3 dvP3 ≠ 0 → w3 dvP0 = kSrc.val →
      ∃ wm' rem',
        evalMemStmt w R A u Dc (mSeqList [s0, s1, hAssign dvTmp1 (eV dvI), hDecodeTracePin, s4])
          wm om rem = some (wm', om, rem') ∧
        rem - (decodeTraceCost w + 2500 * w + 14000) ≤ rem' ∧
        wm' dvTmpE = dOut ∧ wm' dvTmpF = dOut + dIn ∧
        (∀ h : Fin 64, h.val < dOut + dIn → ∀ side : Fin 2,
          Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm'
            (.inPin k) side h) ∧
        (∀ s' : CircuitSite n C.numGates, ∀ sd' : Fin 2, ∀ h' : Fin 64,
          (s' ≠ .inPin k ∨ dOut + dIn ≤ h'.val) →
          Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm s' sd' h' →
          Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm' s' sd' h') ∧
        (∀ x, 32 ≤ x → x ∉ fillInitSiteClobbers →
          (x < graphP ∨ graphP + 6 * (64 * (2 * numSites)) ≤ x) → wm' x = wm x) := by
    intro e kSrc hS hD hNS ho_eq hi_eq ho_src hmod hnz hp0
    have hdO : dOut = srcP.length := by dsimp only [dOut]; rw [ho_eq]
    have hdI : dIn = 1 := by dsimp only [dIn]; rw [hi_eq]; rfl
    have et' := et; rw [if_pos hmod] at et'
    obtain ⟨wt2, rt2, et2, hrt2, hwt2_lt, frt2⟩ :=
      ig_ifZero R A u Dc (by omega) h2_12 .nop sRecv om rt hwt_lt
        (ig_eV (frt dvP3 (by decide)))
        (by dsimp only [hExprCost]; linarith only [hrem, hr1', hr2, hr3', hrt])
    dsimp only [hExprCost] at hrt2
    rw [if_neg hnz] at et2
    obtain ⟨hCIt2, hCIt2_lt⟩ := ig_ci_frame (cl := fillInitSiteClobbers) hCI h300 hCI_lt
      (fun x hx hn hlt => (frt2 x hx).trans (hkt x hx hn (Or.inl hlt)))
    obtain ⟨w8, r8, hdLt, e8, hr8, hv8, h8_ok, h8_pr, fr8⟩ :=
      ig_inPin_recv (R := R) (A := A) (u := u) (Dc := Dc)
        hw hL hfit C om rt2 hCIt2 h300 hCIt2_lt hGrW k kSrc e hS hD hNS hi_eq ho_src
        hwt2_lt ((frt2 dvCurGraph (by decide)).trans ht_cg)
        ((frt2 dvI (by decide)).trans ht_i) ((frt2 dvTmpF (by decide)).trans ht_tf)
        ((frt2 dvP0 (by decide)).trans ((frt dvP0 (by decide)).trans hp0))
        (by linarith only [hrem, hr1', hr2, hr3', hrt, hrt2])
    refine ⟨w8, r8, hwrap (et'.trans (et2.trans e8)),
      Nat.sub_le_iff_le_add.mpr (by linarith only [hr1', hr2, hr3', hrt, hrt2, hr8]),
      (fr8 dvTmpE (by decide) (by decide) (Or.inl (ig_lt300 hg300))).trans
        ((frt2 dvTmpE (by decide)).trans (ht_te.trans hdO.symm)),
      by rw [hv8, hdI],
      fun h hh side => ?_, fun s' sd' h' hne hA => ?_,
      fun x hx hn hg => (fr8 x hx (ig_not_mem_sub hn) hg).trans
        ((frt2 x hx).trans (hkt x hx hn hg))⟩
    · by_cases heq : h.val = dOut
      · have : h = ⟨dOut, hdLt⟩ := Fin.ext heq; subst this; exact h8_ok side
      · rcases hsrc_of_lt h (by omega) with ⟨rfl, hwu⟩
        exact h8_pr _ _ _ (Or.inr (fun h0 => heq (congrArg Fin.val h0)))
          (ig_arc_frame_ge (hsrc_t hwu side) fun x hx => frt2 x (by omega))
    · exact h8_pr s' sd' h' (hne.imp_right fun hh h0 => by
        have := congrArg Fin.val h0; dsimp only at this; omega)
        (ig_arc_frame_ge (hpres_t s' sd' h' (hne_src (hne.imp_right fun hh => by omega)) hA)
          fun x hx => frt2 x (by omega))
  have hlo := inPin_lists_of_traceSlot (eBeta := eBeta) (eHigh := eHigh) hL hfit C k
  dsimp only at hlo
  cases htb : traceBitSlotInfo w A (2 ^ eu) L k.val with
  | none =>
    rw [htb] at h3_sp hlo
    have hdO : dOut = srcP.length := by dsimp only [dOut]; rw [hlo.1]
    have hdI : dIn = 0 := by dsimp only [dIn]; rw [hlo.2]; rfl
    rw [if_pos (by rw [h3_sp])] at et
    obtain ⟨wt2, rt2, et2, hrt2, _, frt2⟩ :=
      ig_ifZero R A u Dc (by omega) h2_12 .nop sRecv om rt hwt_lt
        (ig_eV ((frt dvP3 (by decide)).trans h3_sp))
        (by dsimp only [hExprCost]; linarith only [hrem, hr1', hr2, hr3', hrt])
    dsimp only [hExprCost] at hrt2
    rw [if_pos rfl] at et2
    refine ⟨wt2, rt2, hwrap (et.trans (et2.trans (ig_nop wt2 om rt2))),
      Nat.sub_le_iff_le_add.mpr (by linarith only [hr1', hr2, hr3', hrt, hrt2]),
      (frt2 dvTmpE (by decide)).trans (ht_te.trans hdO.symm),
      by rw [frt2 dvTmpF (by decide), ht_tf, hdI, Nat.add_zero],
      fun h hh side => ?_,
      fun s' sd' h' hne hA => ig_arc_frame_ge
        (hpres_t s' sd' h' (hne_src (hne.imp_right fun hh => by omega)) hA)
        (fun x hx => frt2 x (by omega)),
      fun x hx hn hg => (frt2 x hx).trans (hkt x hx hn hg)⟩
    rcases hsrc_of_lt h (by omega) with ⟨rfl, hwu⟩
    exact ig_arc_frame_ge (hsrc_t hwu side) fun x hx => frt2 x (by omega)
  | some kind =>
    cases kind with
    | local0 j d b =>
      rw [htb] at h3_sp hlo; dsimp only at h3_sp hlo
      rcases hlo with ⟨hS, ho_eq, hi_eq⟩
      set kDstVal := traceInputBitIdx w A (2 ^ eu) L j.val 1 d.val b.val
      have hkDst_lt : kDstVal < n := traceInputBitIdx_lt hL hfit j.isLt (by omega) d.isLt b.isLt
      set kDst : Fin n := ⟨kDstVal, hkDst_lt⟩
      have htb_dst : traceBitSlotInfo w A (2 ^ eu) L kDst.val = some (.local1 j d b) := by
        simpa [kDst, kDstVal] using
          traceBitSlotInfo_traceInputBitIdx (w := w) (A := A) (u := 2 ^ eu)
            (by omega) hL j 1 (by omega) d b
      have hlo_dst := inPin_lists_of_traceSlot (eBeta := eBeta) (eHigh := eHigh) hL hfit C kDst
      dsimp only at hlo_dst; rw [htb_dst] at hlo_dst
      rcases hlo_dst with ⟨hD, _, hin_dst⟩
      exact hRunSend (.localTrace j d b) kDst hS hD ho_eq hi_eq (by rw [hin_dst]; rfl)
        (by rw [h3_sp.1]; decide) h3_sp.2.2
        (by rw [h3_sp.2.1]; simp [baseArcDispl, finVecEquiv_zero_val])
    | commSend j m d b =>
      rw [htb] at h3_sp hlo; dsimp only at h3_sp hlo
      rcases hlo with ⟨hS, ho_eq, hi_eq⟩
      set mask := (diagMaskList L).getD m.val 0
      set mJ := (mask / R) % 2 ^ eu
      set j' : Fin (2 ^ eu) :=
        ⟨j.val ^^^ mJ, Nat.xor_lt_two_pow j.isLt (Nat.mod_lt _ (Nat.two_pow_pos _))⟩
      set kDstVal := traceInputBitIdx w A (2 ^ eu) L j'.val (3 + 2 * m.val) d.val b.val
      have hkDst_lt : kDstVal < n :=
        traceInputBitIdx_lt hL hfit j'.isLt (by have := m.isLt; omega) d.isLt b.isLt
      set kDst : Fin n := ⟨kDstVal, hkDst_lt⟩
      have htb_dst : traceBitSlotInfo w A (2 ^ eu) L kDst.val = some (.commRecv j' m d b) := by
        have htr := traceBitSlotInfo_traceInputBitIdx (w := w) (A := A) (u := 2 ^ eu)
          (by omega) hL j' (3 + 2 * m.val) (by have := m.isLt; omega) d b
        have hs0 : 3 + 2 * m.val ≠ 0 := by omega
        have hs1 : 3 + 2 * m.val ≠ 1 := by omega
        have hm1 : (3 + 2 * m.val - 2) / 2 = m.val := by omega
        have hm2 : (3 + 2 * m.val) % 2 ≠ 0 := by omega
        simpa [kDst, kDstVal, hs0, hs1, hm1, hm2, m.isLt] using htr
      have hlo_dst := inPin_lists_of_traceSlot (eBeta := eBeta) (eHigh := eHigh) hL hfit C kDst
      dsimp only at hlo_dst; rw [htb_dst] at hlo_dst; dsimp only at hlo_dst
      rcases hlo_dst with ⟨hD', _, hin_dst⟩
      have hj'_eq : (⟨j'.val ^^^ ((mask / 2 ^ (eBeta + eHigh)) % 2 ^ eu),
          Nat.xor_lt_two_pow j'.isLt (Nat.mod_lt _ (Nat.two_pow_pos _))⟩ : Fin (2 ^ eu)) = j := by
        apply Fin.ext; dsimp only [j', mJ]; rw [← hR, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      have hD : baseArcDst (eBeta := eBeta) (eHigh := eHigh) hL hfit C (.commTrace j m d b) =
          .inPin kDst := by rwa [hj'_eq] at hD'
      exact hRunSend (.commTrace j m d b) kDst hS hD ho_eq hi_eq (by rw [hin_dst]; rfl)
        (by rw [h3_sp.1]; decide) h3_sp.2.2.2
        (by rw [h3_sp.2.2.1]; dsimp only [baseArcDispl]
            exact (finVecEquiv_natToVec_val (Nat.mod_lt _ (Nat.two_pow_pos _))).symm)
    | local1 j d b =>
      rw [htb] at h3_sp hlo; dsimp only at h3_sp hlo
      rcases hlo with ⟨hD, ho_eq, hi_eq⟩
      set kSrcVal := traceInputBitIdx w A (2 ^ eu) L j.val 0 d.val b.val
      have hkSrc_lt : kSrcVal < n := traceInputBitIdx_lt hL hfit j.isLt (by omega) d.isLt b.isLt
      set kSrc : Fin n := ⟨kSrcVal, hkSrc_lt⟩
      have htb_src : traceBitSlotInfo w A (2 ^ eu) L kSrc.val = some (.local0 j d b) := by
        simpa [kSrc, kSrcVal] using
          traceBitSlotInfo_traceInputBitIdx (w := w) (A := A) (u := 2 ^ eu)
            (by omega) hL j 0 (by omega) d b
      have hlo_src := inPin_lists_of_traceSlot (eBeta := eBeta) (eHigh := eHigh) hL hfit C kSrc
      dsimp only at hlo_src; rw [htb_src] at hlo_src
      rcases hlo_src with ⟨hS, ho_src, _⟩
      exact hRunRecv (.localTrace j d b) kSrc hS hD (fun _ h => by cases h) ho_eq hi_eq ho_src
        (by rw [h3_sp.1]) (by rw [h3_sp.1]; decide) h3_sp.2
    | commRecv j m d b =>
      rw [htb] at h3_sp hlo; dsimp only at h3_sp hlo
      rcases hlo with ⟨hD, ho_eq, hi_eq⟩
      set mask := (diagMaskList L).getD m.val 0
      set mJ := (mask / 2 ^ (eBeta + eHigh)) % 2 ^ eu
      set j' : Fin (2 ^ eu) :=
        ⟨j.val ^^^ mJ, Nat.xor_lt_two_pow j.isLt (Nat.mod_lt _ (Nat.two_pow_pos _))⟩
      set kSrcVal := traceInputBitIdx w A (2 ^ eu) L j'.val (2 + 2 * m.val) d.val b.val
      have hkSrc_lt : kSrcVal < n :=
        traceInputBitIdx_lt hL hfit j'.isLt (by have := m.isLt; omega) d.isLt b.isLt
      set kSrc : Fin n := ⟨kSrcVal, hkSrc_lt⟩
      have htb_src : traceBitSlotInfo w A (2 ^ eu) L kSrc.val = some (.commSend j' m d b) := by
        have htr := traceBitSlotInfo_traceInputBitIdx (w := w) (A := A) (u := 2 ^ eu)
          (by omega) hL j' (2 + 2 * m.val) (by have := m.isLt; omega) d b
        have hs0 : 2 + 2 * m.val ≠ 0 := by omega
        have hs1 : 2 + 2 * m.val ≠ 1 := by omega
        have hm1 : (2 + 2 * m.val - 2) / 2 = m.val := by omega
        have hm2 : (2 + 2 * m.val) % 2 = 0 := by omega
        simpa [kSrc, kSrcVal, hs0, hs1, hm1, hm2, m.isLt] using htr
      have hlo_src := inPin_lists_of_traceSlot (eBeta := eBeta) (eHigh := eHigh) hL hfit C kSrc
      dsimp only at hlo_src; rw [htb_src] at hlo_src
      rcases hlo_src with ⟨hS, ho_src, _⟩
      exact hRunRecv (.commTrace j' m d b) kSrc hS hD (fun _ h => by cases h) ho_eq hi_eq ho_src
        (by rw [h3_sp.1]) (by rw [h3_sp.1]; decide) (by rw [h3_sp.2.2.2, hR])

private lemma ig_bridge_lt300_6 {x g k0 k1 : ℕ} (hx : x < 300) (hg : 300 ≤ g) :
    x ∉ [g + k0, g + k0 + 1, g + k0 + 2, g + k1 + 3, g + k1 + 4, g + k1 + 5] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

private lemma ig_bridge_disj6 {g s j : ℕ} (_hj : j < 64) :
    let a0 := g + 6 * (64 * (2 * s) + j)
    let a1 := g + 6 * (64 * (2 * s + 1) + j)
    let xs := [a1, a1 + 1, a1 + 2, a0 + 3, a0 + 4, a0 + 5]
    a0 ∉ xs ∧ a0 + 1 ∉ xs ∧ a0 + 2 ∉ xs ∧ a1 + 3 ∉ xs ∧ a1 + 4 ∉ xs ∧ a1 + 5 ∉ xs := by
  dsimp only
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

private lemma ig_bridge_sub6 {x a0 a1 : ℕ}
    (h : x ∉ [a0, a0 + 1, a0 + 2, a1 + 3, a1 + 4, a1 + 5,
      a1, a1 + 1, a1 + 2, a0 + 3, a0 + 4, a0 + 5]) :
    x ∉ [a0, a0 + 1, a0 + 2, a1 + 3, a1 + 4, a1 + 5] ∧
    x ∉ [a1, a1 + 1, a1 + 2, a0 + 3, a0 + 4, a0 + 5] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  omega

private lemma ig_bridge_out12 {x g ns s j : ℕ} (hs : s < ns) (hj : j < 64)
    (hg : x < g ∨ g + 6 * (64 * (2 * ns)) ≤ x) :
    x ∉ [g + 6 * (64 * (2 * s) + j), g + 6 * (64 * (2 * s) + j) + 1,
      g + 6 * (64 * (2 * s) + j) + 2, g + 6 * (64 * (2 * s + 1) + j) + 3,
      g + 6 * (64 * (2 * s + 1) + j) + 4, g + 6 * (64 * (2 * s + 1) + j) + 5,
      g + 6 * (64 * (2 * s + 1) + j), g + 6 * (64 * (2 * s + 1) + j) + 1,
      g + 6 * (64 * (2 * s + 1) + j) + 2, g + 6 * (64 * (2 * s) + j) + 3,
      g + 6 * (64 * (2 * s) + j) + 4, g + 6 * (64 * (2 * s) + j) + 5] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

private lemma ig_bridge_bounds {g ns s j H W : ℕ} (hs : s < ns) (hj : j < 64)
    (hGr : g + 6 * (64 * (2 * ns)) < W) (hpow : H * 2 = W) (hW : 4096 ≤ W) :
    0 < W ∧ 1 < W ∧ 2 < W ∧ 2 * s < W ∧ s < H ∧ 2 * s + 1 < W ∧
    g + 6 * (64 * (2 * s) + j) + 5 < W ∧ g + 6 * (64 * (2 * s + 1) + j) + 5 < W := by
  omega

private lemma ig_bridge_step_pre {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 12 ≤ w)
    {graphP numSites s j : ℕ} (h300 : 300 ≤ graphP) (hs : s < numSites) (hj : j < 64)
    (hGrW : graphP + 6 * (64 * (2 * numSites)) < 2 ^ w)
    {w' : ℕ → ℕ} (om' : ℕ → ℕ) (rem' : ℕ) (hwm' : ∀ a, w' a < 2 ^ w)
    (h_cg : w' dvCurGraph = graphP) (h_i : w' dvI = s) (h_j : w' dvJ = j)
    (hrem' : writeGraphArcCost w + 132 * w + 500 ≤ rem') :
    let a0 := graphP + 6 * (64 * (2 * s) + j)
    let a1 := graphP + 6 * (64 * (2 * s + 1) + j)
    ∃ w6 r6,
      evalMemStmt w R A u Dc (mSeqList [
        hAssign dvAux0 (eMul (eC 2) (eV dvI)),
        hAssign dvAux1 (eV dvJ),
        hAssign dvAux2 (eAdd (eMul (eC 2) (eV dvI)) (eC 1)),
        hAssign dvAux3 (eV dvJ),
        hAssign dvAux4 (eC 0),
        hWriteGraphArc
      ]) w' om' rem' = some (w6, om', r6) ∧
      rem' ≤ r6 + (writeGraphArcCost w + 132 * w + 500) ∧
      (∀ a, w6 a < 2 ^ w) ∧
      w6 dvI = s ∧ w6 dvAux1 = j ∧ w6 dvAux3 = j ∧ w6 dvAux4 = 0 ∧ w6 dvCurGraph = graphP ∧
      (w6 a0 = 2 * s + 1 ∧ w6 (a0 + 1) = j ∧ w6 (a0 + 2) = 0 ∧
        w6 (a1 + 3) = 2 * s ∧ w6 (a1 + 4) = j ∧ w6 (a1 + 5) = 0) ∧
      (∀ x, 32 ≤ x → x ∉ [dvAux0, dvAux1, dvAux2, dvAux3, dvAux4, dvTmpC] →
        x ∉ [a0, a0 + 1, a0 + 2, a1 + 3, a1 + 4, a1 + 5] → w6 x = w' x) := by
  intro a0 a1
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have hw8 : 8 ≤ w := le_trans (by decide) hw
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ (w - 1) * 2 = 2 ^ w := by rw [← Nat.pow_succ]; congr 1; omega
  have hwga : 0 ≤ writeGraphArcCost w := Nat.zero_le _
  rcases ig_bridge_bounds hs hj hGrW hpow h2_12 with
    ⟨h0w, h1w, h2w, h2sw, hsh, h2s1w, hB0, hB1⟩
  obtain ⟨w1, r1, e1, hr1, hw1_lt, hv1, fr1⟩ :=
    ig_assign R A u Dc hw1 h2_12 dvAux0 om' rem' hwm'
      (evalHExpr_mul (ig_eC (c := 2) h2w) (ig_eV h_i) h2sw hsh)
      (by dsimp only [hExprCost]; linarith only [hrem', hwga])
  dsimp only [hExprCost] at hr1
  obtain ⟨w2, r2, e2, hr2, hw2_lt, hv2, fr2⟩ :=
    ig_assign R A u Dc hw1 h2_12 dvAux1 om' r1 hw1_lt
      (ig_eV ((fr1 dvJ (by decide) (by decide)).trans h_j))
      (by dsimp only [hExprCost]; linarith only [hrem', hwga, hr1])
  dsimp only [hExprCost] at hr2
  have h2_i : w2 dvI = s :=
    (fr2 dvI (by decide) (by decide)).trans ((fr1 dvI (by decide) (by decide)).trans h_i)
  obtain ⟨w3, r3, e3, hr3, hw3_lt, hv3, fr3⟩ :=
    ig_assign R A u Dc hw1 h2_12 dvAux2 om' r2 hw2_lt
      (evalHExpr_add (evalHExpr_mul (ig_eC (c := 2) h2w) (ig_eV h2_i) h2sw hsh)
        (ig_eC (c := 1) h1w) h2s1w)
      (by dsimp only [hExprCost]; linarith only [hrem', hwga, hr1, hr2])
  dsimp only [hExprCost] at hr3
  have h3_j : w3 dvJ = j := (fr3 dvJ (by decide) (by decide)).trans
    ((fr2 dvJ (by decide) (by decide)).trans ((fr1 dvJ (by decide) (by decide)).trans h_j))
  obtain ⟨w4, r4, e4, hr4, hw4_lt, hv4, fr4⟩ :=
    ig_assign R A u Dc hw1 h2_12 dvAux3 om' r3 hw3_lt (ig_eV h3_j)
      (by dsimp only [hExprCost]; linarith only [hrem', hwga, hr1, hr2, hr3])
  dsimp only [hExprCost] at hr4
  obtain ⟨w5, r5, e5, hr5, hw5_lt, hv5, fr5⟩ :=
    ig_assign R A u Dc hw1 h2_12 dvAux4 om' r4 hw4_lt (ig_eC (c := 0) h0w)
      (by dsimp only [hExprCost]; linarith only [hrem', hwga, hr1, hr2, hr3, hr4])
  dsimp only [hExprCost] at hr5
  have hk5 : ∀ x, 32 ≤ x → x ∉ [dvAux0, dvAux1, dvAux2, dvAux3, dvAux4] → w5 x = w' x :=
    fun x hx hn => (fr5 x hx (fun h => hn (by simp [h]))).trans
      ((fr4 x hx (fun h => hn (by simp [h]))).trans
        ((fr3 x hx (fun h => hn (by simp [h]))).trans
          ((fr2 x hx (fun h => hn (by simp [h]))).trans (fr1 x hx (fun h => hn (by simp [h]))))))
  have h5_0 : w5 dvAux0 = 2 * s := (fr5 dvAux0 (by decide) (by decide)).trans
    ((fr4 dvAux0 (by decide) (by decide)).trans ((fr3 dvAux0 (by decide) (by decide)).trans
      ((fr2 dvAux0 (by decide) (by decide)).trans hv1)))
  have h5_1 : w5 dvAux1 = j := (fr5 dvAux1 (by decide) (by decide)).trans
    ((fr4 dvAux1 (by decide) (by decide)).trans ((fr3 dvAux1 (by decide) (by decide)).trans hv2))
  have h5_2 : w5 dvAux2 = 2 * s + 1 := (fr5 dvAux2 (by decide) (by decide)).trans
    ((fr4 dvAux2 (by decide) (by decide)).trans hv3)
  have h5_3 : w5 dvAux3 = j := (fr5 dvAux3 (by decide) (by decide)).trans hv4
  have h5_cg : w5 dvCurGraph = graphP := (hk5 dvCurGraph (by decide) (by decide)).trans h_cg
  obtain ⟨w6, r6, e6, hr6, s6a0, s6a1, s6a2, s6b3, s6b4, s6b5, fr6⟩ :=
    evalMemStmt_hWriteGraphArc (R := R) (A := A) (u := u) (Dc := Dc)
      (om := om') (rem := r5) hw8 h300 hj hj hB0 hB1 hw5_lt h5_cg h5_0 h5_1 h5_2 h5_3 hv5
      (by linarith only [hrem', hr1, hr2, hr3, hr4, hr5])
  have hr6' := Nat.sub_le_iff_le_add.mp hr6
  have hw6_lt := (evalMemStmt_props w R A u Dc hw1 r5 _ w5 om' w6 om' r6 e6 hw5_lt).2
  have hsc6 : ∀ x, 32 ≤ x → x < 300 → x ≠ dvTmpC → w6 x = w5 x := fun x h1 h2 hne =>
    fr6 x h1 hne (ig_bridge_lt300_6 h2 h300)
  exact ⟨w6, r6,
    hMemStmt_seq_eq hw1 hwm' e1 (hMemStmt_seq_eq hw1 hw1_lt e2
      (hMemStmt_seq_eq hw1 hw2_lt e3 (hMemStmt_seq_eq hw1 hw3_lt e4
        (hMemStmt_seq_eq hw1 hw4_lt e5 e6)))),
    by linarith only [hr1, hr2, hr3, hr4, hr5, hr6'],
    hw6_lt,
    (hsc6 dvI (by decide) (by decide) (by decide)).trans
      ((hk5 dvI (by decide) (by decide)).trans h_i),
    (hsc6 dvAux1 (by decide) (by decide) (by decide)).trans h5_1,
    (hsc6 dvAux3 (by decide) (by decide) (by decide)).trans h5_3,
    (hsc6 dvAux4 (by decide) (by decide) (by decide)).trans hv5,
    (hsc6 dvCurGraph (by decide) (by decide) (by decide)).trans h5_cg,
    ⟨s6a0, s6a1, s6a2, s6b3, s6b4, s6b5⟩,
    fun x hx hcl hna => (fr6 x hx (fun h => hcl (by simp [h])) hna).trans
      (hk5 x hx (ig_not_mem_sub hcl))⟩

private lemma ig_bridge_step {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 12 ≤ w)
    {graphP numSites s j : ℕ} (h300 : 300 ≤ graphP) (hs : s < numSites) (hj : j < 64)
    (hGrW : graphP + 6 * (64 * (2 * numSites)) < 2 ^ w)
    {w' : ℕ → ℕ} (om' : ℕ → ℕ) (rem' : ℕ) (hwm' : ∀ a, w' a < 2 ^ w)
    (h_cg : w' dvCurGraph = graphP) (h_i : w' dvI = s) (h_j : w' dvJ = j)
    (hrem' : 864 * w + 4500 ≤ rem') :
    let a0 := graphP + 6 * (64 * (2 * s) + j)
    let a1 := graphP + 6 * (64 * (2 * s + 1) + j)
    ∃ w9 r9,
      evalMemStmt w R A u Dc (mSeqList [
        hAssign dvAux0 (eMul (eC 2) (eV dvI)),
        hAssign dvAux1 (eV dvJ),
        hAssign dvAux2 (eAdd (eMul (eC 2) (eV dvI)) (eC 1)),
        hAssign dvAux3 (eV dvJ),
        hAssign dvAux4 (eC 0),
        hWriteGraphArc,
        hAssign dvAux0 (eAdd (eMul (eC 2) (eV dvI)) (eC 1)),
        hAssign dvAux2 (eMul (eC 2) (eV dvI)),
        hWriteGraphArc
      ]) w' om' rem' = some (w9, om', r9) ∧
      rem' - (864 * w + 4500) ≤ r9 ∧
      (w9 a0 = 2 * s + 1 ∧ w9 (a0 + 1) = j ∧ w9 (a0 + 2) = 0 ∧
        w9 (a1 + 3) = 2 * s ∧ w9 (a1 + 4) = j ∧ w9 (a1 + 5) = 0) ∧
      (w9 a1 = 2 * s ∧ w9 (a1 + 1) = j ∧ w9 (a1 + 2) = 0 ∧
        w9 (a0 + 3) = 2 * s + 1 ∧ w9 (a0 + 4) = j ∧ w9 (a0 + 5) = 0) ∧
      (∀ x, 32 ≤ x → x ∉ [dvAux0, dvAux1, dvAux2, dvAux3, dvAux4, dvTmpC] →
        x ∉ [a0, a0 + 1, a0 + 2, a1 + 3, a1 + 4, a1 + 5,
          a1, a1 + 1, a1 + 2, a0 + 3, a0 + 4, a0 + 5] → w9 x = w' x) := by
  intro a0 a1
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have hw8 : 8 ≤ w := le_trans (by decide) hw
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ (w - 1) * 2 = 2 ^ w := by rw [← Nat.pow_succ]; congr 1; omega
  rcases ig_bridge_bounds hs hj hGrW hpow h2_12 with
    ⟨_, h1w, h2w, h2sw, hsh, h2s1w, hB0, hB1⟩
  obtain ⟨w6, r6, ePre, hr6, hw6_lt, h6_i, h6_1, h6_3, h6_4, h6_cg,
      ⟨s6a0, s6a1, s6a2, s6b3, s6b4, s6b5⟩, fr6⟩ :=
    ig_bridge_step_pre R A u Dc hw h300 hs hj hGrW om' rem' hwm' h_cg h_i h_j
      (by dsimp only [writeGraphArcCost]; linarith only [hrem'])
  dsimp only [writeGraphArcCost] at hr6
  obtain ⟨w7, r7, e7, hr7, hw7_lt, hv7, fr7⟩ :=
    ig_assign R A u Dc hw1 h2_12 dvAux0 om' r6 hw6_lt
      (evalHExpr_add (evalHExpr_mul (ig_eC (c := 2) h2w) (ig_eV h6_i) h2sw hsh)
        (ig_eC (c := 1) h1w) h2s1w)
      (by dsimp only [hExprCost]; linarith only [hrem', hr6])
  dsimp only [hExprCost] at hr7
  obtain ⟨w8, r8, e8, hr8, hw8_lt, hv8, fr8⟩ :=
    ig_assign R A u Dc hw1 h2_12 dvAux2 om' r7 hw7_lt
      (evalHExpr_mul (ig_eC (c := 2) h2w)
        (ig_eV ((fr7 dvI (by decide) (by decide)).trans h6_i)) h2sw hsh)
      (by dsimp only [hExprCost]; linarith only [hrem', hr6, hr7])
  dsimp only [hExprCost] at hr8
  have hk78 : ∀ x, 32 ≤ x → x ∉ [dvAux0, dvAux2] → w8 x = w6 x := fun x hx hn =>
    (fr8 x hx (fun h => hn (by simp [h]))).trans (fr7 x hx (fun h => hn (by simp [h])))
  obtain ⟨w9, r9, e9, hr9, s9a0, s9a1, s9a2, s9b3, s9b4, s9b5, fr9⟩ :=
    evalMemStmt_hWriteGraphArc (R := R) (A := A) (u := u) (Dc := Dc)
      (om := om') (rem := r8) hw8 h300 hj hj hB1 hB0 hw8_lt
      ((hk78 dvCurGraph (by decide) (by decide)).trans h6_cg)
      ((fr8 dvAux0 (by decide) (by decide)).trans hv7)
      ((hk78 dvAux1 (by decide) (by decide)).trans h6_1)
      hv8
      ((hk78 dvAux3 (by decide) (by decide)).trans h6_3)
      ((hk78 dvAux4 (by decide) (by decide)).trans h6_4)
      (by dsimp only [writeGraphArcCost]; linarith only [hrem', hr6, hr7, hr8])
  have hr9' := Nat.sub_le_iff_le_add.mp hr9
  dsimp only [writeGraphArcCost] at hr9'
  have h96 : ∀ x, 300 ≤ x → x ∉ [a1, a1 + 1, a1 + 2, a0 + 3, a0 + 4, a0 + 5] → w9 x = w6 x :=
    fun x hx hn => (fr9 x (le_trans (by decide) hx) (ig_ne300 hx) hn).trans
      (hk78 x (le_trans (by decide) hx) (ig_not_mem (B := 300) (by decide) hx))
  have ha0_3 : 300 ≤ a0 := le_trans h300 (Nat.le_add_right _ _)
  have ha1_3 : 300 ≤ a1 := le_trans h300 (Nat.le_add_right _ _)
  rcases ig_bridge_disj6 (g := graphP) (s := s) hj with ⟨d0, d1, d2, d3, d4, d5⟩
  refine ⟨w9, r9,
    hSeqApp_eval hw1
      [hAssign dvAux0 (eMul (eC 2) (eV dvI)), hAssign dvAux1 (eV dvJ),
        hAssign dvAux2 (eAdd (eMul (eC 2) (eV dvI)) (eC 1)), hAssign dvAux3 (eV dvJ),
        hAssign dvAux4 (eC 0), hWriteGraphArc]
      [hAssign dvAux0 (eAdd (eMul (eC 2) (eV dvI)) (eC 1)),
        hAssign dvAux2 (eMul (eC 2) (eV dvI)), hWriteGraphArc]
      (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hwm' ePre
      (hMemStmt_seq_eq hw1 hw6_lt e7 (hMemStmt_seq_eq hw1 hw7_lt e8 e9)),
    Nat.sub_le_iff_le_add.mpr (by linarith only [hr6, hr7, hr8, hr9']),
    ⟨(h96 a0 ha0_3 d0).trans s6a0,
     (h96 (a0 + 1) (le_trans ha0_3 (Nat.le_add_right _ _)) d1).trans s6a1,
     (h96 (a0 + 2) (le_trans ha0_3 (Nat.le_add_right _ _)) d2).trans s6a2,
     (h96 (a1 + 3) (le_trans ha1_3 (Nat.le_add_right _ _)) d3).trans s6b3,
     (h96 (a1 + 4) (le_trans ha1_3 (Nat.le_add_right _ _)) d4).trans s6b4,
     (h96 (a1 + 5) (le_trans ha1_3 (Nat.le_add_right _ _)) d5).trans s6b5⟩,
    ⟨s9a0, s9a1, s9a2, s9b3, s9b4, s9b5⟩,
    fun x hx hcl hna => ?_⟩
  rcases ig_bridge_sub6 hna with ⟨hna6, hna9⟩
  exact (fr9 x hx (fun h => hcl (by simp [h])) hna9).trans
    ((hk78 x hx (ig_not_mem_sub hcl)).trans (fr6 x hx hcl hna6))

private lemma ig_bridge_arc_spec {n eBeta eHigh eu w A L : ℕ} (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) (site : CircuitSite n C.numGates) {deg : ℕ}
    (hdeg : deg = (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).length +
      (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).length)
    (jF : Fin 64) (hge : deg ≤ jF.val) :
    let G0w := pairedInitGraphWith eBeta eHigh eu w A L hL hfit C
    G0w.dst ((site, 0), jF) = (site, 1) ∧
    G0w.dst ((site, 1), jF) = (site, 0) ∧
    (G0w.inSlot ((site, 0), jF)).val = jF.val ∧
    (G0w.inSlot ((site, 1), jF)).val = jF.val ∧
    (finVecEquiv eHigh (G0w.displ ((site, 0), jF))).val = 0 ∧
    (finVecEquiv eHigh (G0w.displ ((site, 1), jF))).val = 0 := by
  intro G0w
  have hdeg_eq : baseArcSiteDeg (eBeta := eBeta) (eHigh := eHigh) hL hfit C site = deg :=
    (baseArcOutIn_length_add (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).symm.trans hdeg.symm
  set br : Fin (64 - baseArcSiteDeg (eBeta := eBeta) (eHigh := eHigh) hL hfit C site) :=
    ⟨jF.val - deg, by have := jF.isLt; omega⟩
  have hsub : jF.val - ((baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).length +
      (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).length) = br.val := by
    rw [← hdeg]
  have hlen0 : jF.val <
      (baseArc64OutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 0)).length := by
    rw [baseArc64OutList_length]; exact jF.isLt
  have hlen1 : jF.val <
      (baseArc64OutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 1)).length := by
    rw [baseArc64OutList_length]; exact jF.isLt
  have ha0 : ((baseArc64OutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 0))[
      jF.val]'hlen0).1 = .bridge01 site br := by
    have hg : (baseArc64OutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 0))[
        jF.val]'hlen0 = ⟨.bridge01 site br, rfl⟩ := by
      apply Option.some.inj; rw [← List.getElem?_eq_getElem hlen0]
      dsimp only [baseArc64OutList]
      rw [List.getElem?_append_right (by
          simp only [List.length_append, List.length_map]; rw [← hdeg]; exact hge),
        List.length_append, List.length_map, List.length_map, hsub,
        List.getElem?_map,
        List.getElem?_eq_getElem (by rw [List.length_finRange]; exact br.isLt),
        List.getElem_finRange]; rfl
    exact congrArg Subtype.val hg
  have ha1 : ((baseArc64OutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 1))[
      jF.val]'hlen1).1 = .bridge10 site br := by
    have hg : (baseArc64OutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 1))[
        jF.val]'hlen1 = ⟨.bridge10 site br, rfl⟩ := by
      apply Option.some.inj; rw [← List.getElem?_eq_getElem hlen1]
      dsimp only [baseArc64OutList]
      rw [List.getElem?_append_right (by
          simp only [List.length_append, List.length_map]; rw [← hdeg]; exact hge),
        List.length_append, List.length_map, List.length_map, hsub,
        List.getElem?_map,
        List.getElem?_eq_getElem (by rw [List.length_finRange]; exact br.isLt),
        List.getElem_finRange]; rfl
    exact congrArg Subtype.val hg
  have hspec0 := baseArc64_outArc_spec (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 0) jF
  have hspec1 := baseArc64_outArc_spec (eBeta := eBeta) (eHigh := eHigh) hL hfit C (site, 1) jF
  refine ⟨hspec0.1.trans (by rw [ha0]; rfl), hspec1.1.trans (by rw [ha1]; rfl), ?_, ?_, ?_, ?_⟩
  · refine (congrArg Fin.val hspec0.2.1).trans
      ((baseArc64InNum_val_eq_of_val_eq hL hfit C ha0 rfl rfl).trans
        ((baseArc64InNum_bridge (eBeta := eBeta) (eHigh := eHigh) hL hfit C site br).1.trans ?_))
    dsimp only [br]; omega
  · refine (congrArg Fin.val hspec1.2.1).trans
      ((baseArc64InNum_val_eq_of_val_eq hL hfit C ha1 rfl rfl).trans
        ((baseArc64InNum_bridge (eBeta := eBeta) (eHigh := eHigh) hL hfit C site br).2.trans ?_))
    dsimp only [br]; omega
  · rw [show G0w.displ ((site, 0), jF) = 0 from hspec0.2.2.trans (by rw [ha0]; rfl)]
    exact finVecEquiv_zero_val eHigh
  · rw [show G0w.displ ((site, 1), jF) = 0 from hspec1.2.2.trans (by rw [ha1]; rfl)]
    exact finVecEquiv_zero_val eHigh

lemma evalMemStmt_hFillInitSite_bridge {w R A u n eBeta eHigh eu L : ℕ}
    {Dc : ℕ → ℕ} (hw : 12 ≤ w) (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) {graphP s : ℕ}
    (h300 : 300 ≤ graphP) (hs : s < n + 3 * C.numGates + 2)
    (hGrW : graphP + 6 * (64 * (2 * (n + 3 * C.numGates + 2))) < 2 ^ w)
    {wm om : ℕ → ℕ} {rem : ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (hCur : wm dvCurGraph = graphP) (hI : wm dvI = s)
    {deg : ℕ}
    (hdeg : deg = (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
        (siteFinEquiv n C.numGates ⟨s, hs⟩)).length +
      (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
        (siteFinEquiv n C.numGates ⟨s, hs⟩)).length)
    (hTF : wm dvTmpF = deg)
    (hPrev : ∀ h : Fin 64, h.val < deg → ∀ side : Fin 2,
      Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm
        (siteFinEquiv n C.numGates ⟨s, hs⟩) side h)
    (hrem : 56000 * w + 300000 ≤ rem) :
    let site := siteFinEquiv n C.numGates ⟨s, hs⟩
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hForRange dvJ dvJBnd (eV dvTmpF) (eC 64) (mSeqList [
        hAssign dvAux0 (eMul (eC 2) (eV dvI)),
        hAssign dvAux1 (eV dvJ),
        hAssign dvAux2 (eAdd (eMul (eC 2) (eV dvI)) (eC 1)),
        hAssign dvAux3 (eV dvJ),
        hAssign dvAux4 (eC 0),
        hWriteGraphArc,
        hAssign dvAux0 (eAdd (eMul (eC 2) (eV dvI)) (eC 1)),
        hAssign dvAux2 (eMul (eC 2) (eV dvI)),
        hWriteGraphArc
      ])) wm om rem = some (wm', om, rem') ∧
      rem - (56000 * w + 300000) ≤ rem' ∧
      (∀ h : Fin 64, ∀ side : Fin 2,
        Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm' site side h) ∧
      (∀ s' : CircuitSite n C.numGates, ∀ sd' : Fin 2, ∀ h' : Fin 64,
        s' ≠ site →
        Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm s' sd' h' →
        Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm' s' sd' h') ∧
      (∀ x, 32 ≤ x → x ∉ [dvAux0, dvAux1, dvAux2, dvAux3, dvAux4, dvTmpC, dvJ, dvJBnd] →
        (x < graphP ∨ graphP + 6 * (64 * (2 * (n + 3 * C.numGates + 2))) ≤ x) →
        wm' x = wm x) := by
  intro site
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  set numSites := n + 3 * C.numGates + 2
  have hdeg_eq : baseArcSiteDeg (eBeta := eBeta) (eHigh := eHigh) hL hfit C site = deg :=
    (baseArcOutIn_length_add (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).symm.trans hdeg.symm
  have hdeg_le : deg ≤ 64 := by
    have := baseArcSiteDeg_le_three (eBeta := eBeta) (eHigh := eHigh) hL hfit C site
    omega
  have hs_symm : ((siteFinEquiv n C.numGates).symm site).val = s := by
    dsimp only [site]; rw [Equiv.symm_apply_apply]
  let bBody : MemStmt := mSeqList [
    hAssign dvAux0 (eMul (eC 2) (eV dvI)),
    hAssign dvAux1 (eV dvJ),
    hAssign dvAux2 (eAdd (eMul (eC 2) (eV dvI)) (eC 1)),
    hAssign dvAux3 (eV dvJ),
    hAssign dvAux4 (eC 0),
    hWriteGraphArc,
    hAssign dvAux0 (eAdd (eMul (eC 2) (eV dvI)) (eC 1)),
    hAssign dvAux2 (eMul (eC 2) (eV dvI)),
    hWriteGraphArc ]
  let stepC := 864 * w + 4500
  let InvB : ℕ → (ℕ → ℕ) → Prop := fun m w' =>
    m ≤ 64 - deg ∧ w' dvJBnd = 64 ∧ w' dvJ = 64 - m ∧
    (∀ h : Fin 64, h.val < 64 - m → ∀ side : Fin 2,
      Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP w' site side h) ∧
    (∀ s' : CircuitSite n C.numGates, ∀ sd' : Fin 2, ∀ h' : Fin 64,
      s' ≠ site →
      Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm s' sd' h' →
      Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP w' s' sd' h') ∧
    (∀ x, 32 ≤ x → x ∉ [dvAux0, dvAux1, dvAux2, dvAux3, dvAux4, dvTmpC, dvJ, dvJBnd] →
      (x < graphP ∨ graphP + 6 * (64 * (2 * numSites)) ≤ x) → w' x = wm x)
  have hmul_c : (64 - deg) * (stepC + 174) ≤ 64 * (864 * w + 4674) := by
    refine le_trans (Nat.mul_le_mul_right _ (by omega))
      (Nat.mul_le_mul_left _ (by dsimp only [stepC]; linarith only []))
  obtain ⟨wm', om', rem', hev, hrem', hIF⟩ :=
    evalMemStmt_hForRange_run (R := R) (A := A) (u := u) (Dc := Dc)
      (by omega) dvJ dvJBnd (ig_dv h2_12) (ig_dv h2_12) (by decide)
      (eV dvTmpF) (eC 64) bBody stepC (by decide) (by decide) (ig_dv h2_12) trivial
      wm om rem deg 64 hwm trivial (ig_eV hTF)
      (fun _ _ => ⟨trivial, ig_eC (c := 64) (by omega)⟩) hdeg_le (by omega) InvB
      (fun m w1 w2 heq ⟨hm, hb, hj, hok, hpr, hfr⟩ =>
        ⟨hm, (heq _ (by decide)).symm.trans hb, (heq _ (by decide)).symm.trans hj,
         fun h hh sd => ig_arc_frame_ge (hok h hh sd) fun x hx => (heq x (by omega)).symm,
         fun s' sd' h' hsne hA =>
           ig_arc_frame_ge (hpr s' sd' h' hsne hA) fun x hx => (heq x (by omega)).symm,
         fun x hx hn hg => (heq x hx).symm.trans (hfr x hx hn hg)⟩)
      (fun w2 heq2 =>
        have hge : ∀ x, graphP ≤ x → w2 x = wm x := fun x hx => by
          rw [heq2 x (by omega),
            Function.update_of_ne (by exact ig_ne300 (le_trans h300 hx)),
            Function.update_of_ne (by exact ig_ne300 (le_trans h300 hx))]
        ⟨le_rfl,
         by rw [heq2 dvJBnd (by decide), Function.update_self],
         by rw [heq2 dvJ (by decide), Function.update_of_ne (by decide), Function.update_self]
            omega,
         fun h hh sd => ig_arc_frame_ge (hPrev h (by omega) sd) hge,
         fun s' sd' h' _ hA => ig_arc_frame_ge hA hge,
         fun x hx hn _ => by
           rw [heq2 x hx, Function.update_of_ne (fun h => hn (by simp [h])),
             Function.update_of_ne (fun h => hn (by simp [h]))]⟩)
      (fun m w' ⟨_, hb, hj, _⟩ => ⟨hb, hj, fun h0 => by omega⟩)
      (fun m w' om' rem' hm ⟨hmle, hb, hj, hok, hpr, hfr⟩ hwm' hrem' => by
        set j := 64 - m
        have hj_lt : j < 64 := by omega
        have hge : deg ≤ j := by omega
        have h_i : w' dvI = s :=
          (hfr dvI (by decide) (by decide) (Or.inl (ig_lt300 h300))).trans hI
        have h_cg : w' dvCurGraph = graphP :=
          (hfr dvCurGraph (by decide) (by decide) (Or.inl (ig_lt300 h300))).trans
            hCur
        obtain ⟨w9, r9, hev9, hr9, hs6, hs9, fr9⟩ :=
          ig_bridge_step (R := R) (A := A) (u := u) (Dc := Dc)
            hw h300 hs hj_lt hGrW om' rem' hwm' h_cg h_i hj hrem'
        have h9_j : w9 dvJ = w' dvJ := fr9 dvJ (by decide) (by decide) (ig_not_mem_ge300 h300)
        have h9_jb : w9 dvJBnd = w' dvJBnd :=
          fr9 dvJBnd (by decide) (by decide) (ig_not_mem_ge300 h300)
        set jF : Fin 64 := ⟨j, hj_lt⟩
        set G0w := pairedInitGraphWith eBeta eHigh eu w A L hL hfit C
        rcases ig_bridge_arc_spec (eBeta := eBeta) (eHigh := eHigh) hL hfit C site hdeg jF hge with
          ⟨hdst0, hdst1, hin0, hin1, hdp0, hdp1⟩
        have h9_pres_all : ∀ x, graphP ≤ x →
            let a0 := graphP + 6 * (64 * ((baseXEquiv n C.numGates).symm (site, 0)).val + jF.val)
            let b0 := graphP + 6 * (64 * ((baseXEquiv n C.numGates).symm
              (G0w.dst ((site, 0), jF))).val + (G0w.inSlot ((site, 0), jF)).val)
            let a1 := graphP + 6 * (64 * ((baseXEquiv n C.numGates).symm (site, 1)).val + jF.val)
            let b1 := graphP + 6 * (64 * ((baseXEquiv n C.numGates).symm
              (G0w.dst ((site, 1), jF))).val + (G0w.inSlot ((site, 1), jF)).val)
            x ∉ [a0, a0 + 1, a0 + 2, b0 + 3, b0 + 4, b0 + 5,
              a1, a1 + 1, a1 + 2, b1 + 3, b1 + 4, b1 + 5] → w9 x = w' x := by
          intro x hgx a0 b0 a1 b1 hx
          dsimp only [a0, b0, a1, b1] at hx
          rw [hdst0, hdst1, hin0, hin1, baseXEquiv_symm_val, baseXEquiv_symm_val, hs_symm] at hx
          exact fr9 x (le_trans (by decide) (le_trans h300 hgx))
            (ig_not_mem (B := 300) (by decide) (le_trans h300 hgx)) hx
        have hupd : ∀ x, graphP ≤ x → Function.update w9 dvJ (w' dvJ + 1) x = w9 x :=
          fun x hx => Function.update_of_ne (ig_ne300 (le_trans h300 hx)) _ _
        have hj_ok : ∀ sd : Fin 2,
            Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP w9 site sd jF := by
          refine mirrorPair_arc64WrittenOK C site jF fun sd => ?_
          by_cases hsd : sd = 0
          · subst sd; dsimp only
            rw [hdst0, hin0, hdp0, baseXEquiv_symm_val, baseXEquiv_symm_val, hs_symm]
            exact hs6
          · have hsd1 : sd = 1 := Fin.ext (by
              have hne0 : sd.val ≠ 0 := fun h => hsd (Fin.ext h)
              have hlt2 := sd.isLt; change sd.val = 1; omega)
            subst sd; dsimp only
            rw [hdst1, hin1, hdp1, baseXEquiv_symm_val, baseXEquiv_symm_val, hs_symm]
            exact hs9
        refine ⟨w9, om', r9, hev9, hr9, h9_j, h9_jb, by omega,
          by rw [Function.update_of_ne (by decide), h9_jb, hb],
          by rw [Function.update_self, hj]; omega,
          fun h hh sd => ?_, fun s' sd' h' hsne hA => ?_, fun x hx hn hg => ?_⟩
        · by_cases hhj : h = jF
          · subst hhj; exact ig_arc_frame_ge (hj_ok sd) hupd
          · have hlt' : h.val < j := by
              have : h.val ≠ j := fun he => hhj (Fin.ext he); omega
            exact ig_arc_frame_ge (arc64_pair2_disjoint_frame (s₀ := site) (h₀ := jF)
              (Or.inr hhj) h9_pres_all (hok h hlt' sd)) hupd
        · exact ig_arc_frame_ge (arc64_pair2_disjoint_frame (s₀ := site) (h₀ := jF)
            (Or.inl hsne) h9_pres_all (hpr s' sd' h' hsne hA)) hupd
        · rw [Function.update_of_ne (fun h => hn (by simp [h]))]
          exact (fr9 x hx (ig_not_mem_sub hn)
            (ig_bridge_out12 hs hj_lt hg)).trans (hfr x hx hn hg))
      (by dsimp only [hExprCost]; linarith only [hrem, hmul_c])
  have hom' : om' = om := evalMemStmt_hForRange_om_eq (by omega) ig_bridgeBody_nso hev
  subst om'
  have hrem'' := Nat.sub_le_iff_le_add.mp hrem'
  dsimp only [hExprCost] at hrem''
  exact ⟨wm', rem', hev,
    Nat.sub_le_iff_le_add.mpr (by linarith only [hrem'', hmul_c]),
    fun h side => hIF.2.2.2.1 h (by have := h.isLt; omega) side,
    hIF.2.2.2.2.1, hIF.2.2.2.2.2⟩

lemma evalMemStmt_hFillInitSite {w R A u n eBeta eHigh eu L : ℕ}
    {Dc : ℕ → ℕ} (hw : 12 ≤ w) (hL : 1 ≤ L) (hLw : L < w - 1) (h2Lw : 2 ^ L < 2 ^ (w - 1))
    (hE : eBeta + eHigh + eu = L) (hR : R = 2 ^ (eBeta + eHigh)) (hu : u = 2 ^ eu)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) {hp0 graphP s : ℕ} {wm om : ℕ → ℕ} {rem : ℕ}
    (hCI : CircuitInfoMemOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C hp0 wm)
    (h300 : 300 ≤ hp0) (hs : s < n + 3 * C.numGates + 2)
    (hCI_lt : wm dvTermSPtr + 2 * (n + 3 * C.numGates + 2) ≤ graphP)
    (hGrW : graphP + 6 * (64 * (2 * (n + 3 * C.numGates + 2))) < 2 ^ w)
    (hTrW : (4 + A) * w + 4 * L * u * (31 + 5 * Compression.bitonicLayerCount L) * w <
      2 ^ (w - 1))
    (hwm : ∀ a, wm a < 2 ^ w)
    (hCur : wm dvCurGraph = graphP) (hI : wm dvI = s)
    (hN : wm dvN = n) (hNG : wm dvNumGates = C.numGates)
    (hW : wm dvW = w) (hA : wm dvA = A) (hL_m : wm dvL = L) (hB0_m : wm dvB0 = 2 ^ eBeta)
    (hR_m : wm dvR = R) (hU_m : wm dvU = u)
    (hTA : wm dvTmpA = n + C.numGates) (hTB : wm dvTmpB = 2 * C.numGates + 1)
    (hrem : decodeTraceCost w + 59500 * w + 330000 ≤ rem) :
    let site := siteFinEquiv n C.numGates ⟨s, hs⟩
    ∃ wm' rem',
      evalMemStmt w R A u Dc hFillInitSite wm om rem = some (wm', om, rem') ∧
      rem - (decodeTraceCost w + 59500 * w + 330000) ≤ rem' ∧
      (∀ h : Fin 64, ∀ side : Fin 2,
        Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm' site side h) ∧
      (∀ s' : CircuitSite n C.numGates, ∀ sd' : Fin 2, ∀ h' : Fin 64,
        s' ≠ site →
        Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm s' sd' h' →
        Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP wm' s' sd' h') ∧
      (∀ x, 32 ≤ x → x ∉ fillInitSiteClobbers →
        (x < graphP ∨ graphP + 6 * (64 * (2 * (n + 3 * C.numGates + 2))) ≤ x) →
        wm' x = wm x) := by
  intro site
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hwu0 := hCI.hpLo_le; have hwp := hCI.wuCnt_ptr; have hap := hCI.arc_ptr
  have hg300 : 300 ≤ graphP := by omega
  set numSites := n + 3 * C.numGates + 2
  set dOut := (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).length
  set dIn := (baseArcInList (eBeta := eBeta) (eHigh := eHigh) hL hfit C site).length
  obtain ⟨w1, r1, e1, hr1, hw1_lt, hv1, fr1⟩ :=
    ig_assign R A u Dc (by omega) h2_12 dvTmpE om rem hwm (ig_eC (c := 0) (by omega))
      (by dsimp only [hExprCost]; linarith only [hrem])
  dsimp only [hExprCost] at hr1
  obtain ⟨w2, r2, e2, hr2, hw2_lt, hv2, fr2⟩ :=
    ig_assign_load R A u Dc (by omega) h2_12 dvTmpF om r1 hw1_lt
      (evalHExpr_add (ig_eV (fr1 dvTermSPtr (by decide) (by decide)))
        (ig_eV ((fr1 dvI (by decide) (by decide)).trans hI)) (by omega))
      (by omega) ((fr1 _ (by omega) (ig_ne300 (by omega))).trans (hCI.siteDOut_eq ⟨s, hs⟩))
      (by dsimp only [hExprCost]; linarith only [hrem, hr1])
  dsimp only [hExprCost] at hr2
  have hk2 : ∀ x, 32 ≤ x → x ∉ [dvTmpE, dvTmpF] → w2 x = wm x := fun x hx hn =>
    (fr2 x hx (fun h => hn (by simp [h]))).trans (fr1 x hx (fun h => hn (by simp [h])))
  obtain ⟨hCI2, hCI2_lt⟩ := ig_ci_frame (cl := [dvTmpE, dvTmpF]) hCI h300 hCI_lt
    (fun x hx hn _ => hk2 x hx hn)
  have h2_i : w2 dvI = s := (hk2 dvI (by decide) (by decide)).trans hI
  have h2_n : w2 dvN = n := (hk2 dvN (by decide) (by decide)).trans hN
  have h2_ng : w2 dvNumGates = C.numGates := (hk2 dvNumGates (by decide) (by decide)).trans hNG
  have h2_ta : w2 dvTmpA = n + C.numGates := (hk2 dvTmpA (by decide) (by decide)).trans hTA
  have h2_tb : w2 dvTmpB = 2 * C.numGates + 1 := (hk2 dvTmpB (by decide) (by decide)).trans hTB
  have h2_te : w2 dvTmpE = 0 := (fr2 dvTmpE (by decide) (by decide)).trans hv1
  have h2_cg : w2 dvCurGraph = graphP := (hk2 dvCurGraph (by decide) (by decide)).trans hCur
  let sOut : MemStmt := mSeqList [
    hAssign dvTmpD (eSub (eV dvTmpB) (eC 1)),
    hAssign dvTmp2 (eLoad (eAdd (eAdd (eV dvArcPtr) (eMul (eC 3) (eV dvTmpB))) (eV dvTmpD))),
    hIfZero (eXor (eV dvTmp2) (eV dvTmpB)) (hAssign dvTmp2 (eC 0)) (hAssign dvTmp2 (eC 1)),
    hAssign dvTmpD (eLoad (eAdd (eAdd (eV dvTermSPtr) (eV dvTermBase)) (eSub (eV dvI) (eC 1)))),
    hWriteGraphMirrorPair (eV dvI) (eV dvTmpF) (eSub (eV dvI) (eC 1))
      (eAdd (eV dvTmpD) (eV dvTmp2)) (eC 0),
    hAssign dvTmpF (eAdd (eV dvTmpF) (eC 1)) ]
  let sChain : MemStmt := mSeqList [
    hAssign dvTmpD (eSub (eV dvI) (eV dvTmpA)),
    hAssign dvTmp2 (eLoad (eAdd (eAdd (eV dvArcPtr) (eV dvTmpB)) (eV dvTmpD))),
    hIfZero (eV dvTmp2)
      (hAssign dvTmp2 (eLoad (eAdd (eV dvArcPtr) (eV dvTmpD))))
      (mSeqList [
        hAssign dvTmp2 (eLoad (eAdd (eAdd (eV dvArcPtr) (eMul (eC 2) (eV dvTmpB))) (eV dvTmpD))),
        hAssign dvTmp2 (eAdd (eV dvTmpA) (eV dvTmp2)) ]),
    hAssign dvTmp3 (eLoad (eAdd (eAdd (eV dvTermSPtr) (eV dvTermBase)) (eV dvTmp2))),
    hWriteGraphMirrorPair (eV dvI) (eV dvTmpF) (eV dvTmp2) (eV dvTmp3) (eC 0),
    hAssign dvTmpF (eAdd (eV dvTmpF) (eC 1)),
    hAssign dvTmp2 (eLoad (eAdd (eAdd (eV dvArcPtr) (eMul (eC 3) (eV dvTmpB))) (eV dvTmpD))),
    hIfZero (eXor (eV dvTmp2) (eV dvTmpB)) .nop (mSeqList [
      hWriteGraphMirrorPair (eV dvI) (eV dvTmpE) (eAdd (eV dvTmpA) (eV dvTmp2)) (eC 0) (eC 0),
      hAssign dvTmpE (eAdd (eV dvTmpE) (eC 1)) ]),
    hIfZero (eUlt (eV dvTmpD) (eV dvNumGates))
      (hIfZero (eUlt (eV dvTmpD) (eMul (eC 2) (eV dvNumGates)))
        (mSeqList [hAssign dvTmp2 (eSub (eV dvTermBase) (eC 1)), hAssign dvTmp3 (eC 0)])
        (mSeqList [hAssign dvTmp2 (eAdd (eV dvN) (eSub (eV dvTmpD) (eV dvNumGates))),
          hAssign dvTmp3 (eC 1)]))
      (mSeqList [hAssign dvTmp2 (eAdd (eV dvN) (eV dvTmpD)), hAssign dvTmp3 (eC 0)]),
    hWriteGraphMirrorPair (eV dvI) (eV dvTmpE) (eV dvTmp2) (eV dvTmp3) (eC 0),
    hAssign dvTmpE (eAdd (eV dvTmpE) (eC 1)) ]
  let sGate : MemStmt := mSeqList [
    hAssign dvTmp2 (eLoad (eAdd (eV dvWUCnt) (eV dvI))),
    hIfZero (eV dvTmp2) .nop (mSeqList [
      hAssign dvTmpD (eLoad (eAdd (eAdd (eV dvWUCnt) (eV dvTmpA)) (eV dvI))),
      hWriteGraphMirrorPair (eV dvI) (eV dvTmpE) (eAdd (eV dvTmpA) (eV dvTmpD)) (eC 0) (eC 0),
      hAssign dvTmpE (eAdd (eV dvTmpE) (eC 1)) ]),
    hAssign dvTmpD (eSub (eV dvI) (eV dvN)),
    hAssign dvTmp2 (eLoad (eAdd (eAdd (eV dvArcPtr) (eMul (eC 3) (eV dvTmpB))) (eV dvTmpD))),
    hIfZero (eXor (eV dvTmp2) (eV dvTmpB)) (hAssign dvTmp2 (eC 0)) (hAssign dvTmp2 (eC 1)),
    hAssign dvTmp3 (eLoad (eAdd (eAdd (eV dvTermSPtr) (eV dvTermBase))
      (eAdd (eV dvI) (eV dvNumGates)))),
    hWriteGraphMirrorPair (eV dvI) (eV dvTmpF) (eAdd (eV dvI) (eV dvNumGates))
      (eAdd (eV dvTmp3) (eV dvTmp2)) (eC 0),
    hAssign dvTmpF (eAdd (eV dvTmpF) (eC 1)),
    hAssign dvTmpD (eAdd (eSub (eV dvI) (eV dvN)) (eV dvNumGates)),
    hAssign dvTmp2 (eLoad (eAdd (eAdd (eV dvArcPtr) (eMul (eC 3) (eV dvTmpB))) (eV dvTmpD))),
    hIfZero (eXor (eV dvTmp2) (eV dvTmpB)) (hAssign dvTmp2 (eC 0)) (hAssign dvTmp2 (eC 1)),
    hAssign dvTmp3 (eLoad (eAdd (eAdd (eV dvTermSPtr) (eV dvTermBase))
      (eAdd (eV dvI) (eMul (eC 2) (eV dvNumGates))))),
    hWriteGraphMirrorPair (eV dvI) (eV dvTmpF)
      (eAdd (eV dvI) (eMul (eC 2) (eV dvNumGates))) (eAdd (eV dvTmp3) (eV dvTmp2)) (eC 0),
    hAssign dvTmpF (eAdd (eV dvTmpF) (eC 1)) ]
  let sIn : MemStmt := mSeqList [
    hAssign dvTmp2 (eLoad (eAdd (eV dvWUCnt) (eV dvI))),
    hIfZero (eV dvTmp2) .nop (mSeqList [
      hAssign dvTmpD (eLoad (eAdd (eAdd (eV dvWUCnt) (eV dvTmpA)) (eV dvI))),
      hWriteGraphMirrorPair (eV dvI) (eV dvTmpE) (eAdd (eV dvTmpA) (eV dvTmpD)) (eC 0) (eC 0),
      hAssign dvTmpE (eAdd (eV dvTmpE) (eC 1)) ]),
    hAssign dvTmp1 (eV dvI),
    hDecodeTracePin,
    hIfZero (eMod (eV dvP3) (eC 2))
      (hIfZero (eV dvP3) .nop (mSeqList [
        hAssign dvTmp2 (eLoad (eAdd (eV dvWUCnt) (eV dvP0))),
        hIfZero (eV dvTmp2) (hAssign dvTmp2 (eC 0)) (hAssign dvTmp2 (eC 1)),
        hAssign dvTmp3 (eLoad (eAdd (eAdd (eV dvTermSPtr) (eV dvTermBase)) (eV dvP0))),
        hWriteGraphMirrorPair (eV dvI) (eV dvTmpF) (eV dvP0) (eAdd (eV dvTmp3) (eV dvTmp2))
          (eC 0),
        hAssign dvTmpF (eAdd (eV dvTmpF) (eC 1)) ]))
      (mSeqList [
        hWriteGraphMirrorPair (eV dvI) (eV dvTmpE) (eV dvP0) (eC 0) (eV dvP1),
        hAssign dvTmpE (eAdd (eV dvTmpE) (eC 1)) ]) ]
  let sElse2 : MemStmt := hIfZero (eUlt (eV dvI) (eAdd (eV dvTmpA) (eV dvTmpB))) sOut sChain
  let sElse1 : MemStmt := hIfZero (eUlt (eV dvI) (eV dvTmpA)) sElse2 sGate
  obtain ⟨wt, rt, et, hrt, hwt_lt, frt⟩ :=
    ig_ifZero R A u Dc (by omega) h2_12 sElse1 sIn om r2 hw2_lt
      (evalHExpr_ult (ig_eV h2_i) (ig_eV h2_n))
      (by dsimp only [hExprCost]; linarith only [hrem, hr1, hr2])
  dsimp only [hExprCost] at hrt
  obtain ⟨hCIt, hCIt_lt⟩ := ig_ci_frame (cl := []) hCI2 h300 hCI2_lt (fun x hx _ _ => frt x hx)
  obtain ⟨w3, r3, e3, hr3, hv3_tf, h3_ok, h3_pres, fr3⟩ : ∃ w3 r3,
      evalMemStmt w R A u Dc (hIfZero (eUlt (eV dvI) (eV dvN)) sElse1 sIn) w2 om r2 =
        some (w3, om, r3) ∧
      r2 ≤ r3 + (decodeTraceCost w + 3200 * w + 25000) ∧
      w3 dvTmpF = dOut + dIn ∧
      (∀ h : Fin 64, h.val < dOut + dIn → ∀ side : Fin 2,
        Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP w3 site side h) ∧
      (∀ s' : CircuitSite n C.numGates, ∀ sd' : Fin 2, ∀ h' : Fin 64,
        s' ≠ site →
        Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP w2 s' sd' h' →
        Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP w3 s' sd' h') ∧
      (∀ x, 32 ≤ x → x ∉ fillInitSiteClobbers →
        (x < graphP ∨ graphP + 6 * (64 * (2 * numSites)) ≤ x) → w3 x = w2 x) := by
    by_cases hsn : s < n
    · rw [if_pos hsn, if_neg (by decide)] at et
      have hsite : site = .inPin ⟨s, hsn⟩ := by
        have h : (siteFinEquiv n C.numGates).symm (.inPin ⟨s, hsn⟩) = ⟨s, hs⟩ := Fin.ext rfl
        dsimp only [site]; rw [← h, Equiv.apply_symm_apply]
      obtain ⟨wb, rb, eb, hrb, _, hbtf, hbok, hbpr, hbfr⟩ :=
        evalMemStmt_hFillInitSite_inPin (R := R) (A := A) (u := u) (Dc := Dc)
          (om := om) (rem := rt) hw hL hLw h2Lw hE hR hu hfit C
          hCIt h300 hCIt_lt hGrW hTrW hwt_lt
          ((frt dvCurGraph (by decide)).trans h2_cg) ⟨s, hsn⟩ ((frt dvI (by decide)).trans h2_i)
          ((frt dvW (by decide)).trans ((hk2 dvW (by decide) (by decide)).trans hW))
          ((frt dvA (by decide)).trans ((hk2 dvA (by decide) (by decide)).trans hA))
          ((frt dvL (by decide)).trans ((hk2 dvL (by decide) (by decide)).trans hL_m))
          ((frt dvB0 (by decide)).trans ((hk2 dvB0 (by decide) (by decide)).trans hB0_m))
          ((frt dvR (by decide)).trans ((hk2 dvR (by decide) (by decide)).trans hR_m))
          ((frt dvU (by decide)).trans ((hk2 dvU (by decide) (by decide)).trans hU_m))
          ((frt dvTmpA (by decide)).trans h2_ta) ((frt dvTmpE (by decide)).trans h2_te)
          ((frt dvTmpF (by decide)).trans (hv2.trans (by rw [← hsite])))
          (by linarith only [hrem, hr1, hr2, hrt])
      have hrb' := Nat.sub_le_iff_le_add.mp hrb
      refine ⟨wb, rb, et.trans eb, by linarith only [hrt, hrb'],
        by dsimp only [dOut, dIn]; rw [hsite]; exact hbtf,
        fun h hh sd => by
          dsimp only [dOut, dIn] at hh; rw [hsite] at hh ⊢; exact hbok h hh sd,
        fun s' sd' h' hne hA => hbpr s' sd' h' (Or.inl (hsite ▸ hne))
          (ig_arc_frame_ge hA fun x hx => frt x (by omega)),
        fun x hx hcl hg => (hbfr x hx hcl hg).trans (frt x hx)⟩
    · rw [if_neg hsn, if_pos rfl] at et
      obtain ⟨wt2, rt2, et2, hrt2, hwt2_lt, frt2⟩ :=
        ig_ifZero R A u Dc (by omega) h2_12 sElse2 sGate om rt hwt_lt
          (evalHExpr_ult (ig_eV ((frt dvI (by decide)).trans h2_i))
            (ig_eV ((frt dvTmpA (by decide)).trans h2_ta)))
          (by dsimp only [hExprCost]; linarith only [hrem, hr1, hr2, hrt])
      dsimp only [hExprCost] at hrt2
      have hft2 : ∀ x, 32 ≤ x → wt2 x = w2 x := fun x hx => (frt2 x hx).trans (frt x hx)
      obtain ⟨hCIt2, hCIt2_lt⟩ := ig_ci_frame (cl := []) hCIt h300 hCIt_lt
        (fun x hx _ _ => frt2 x hx)
      by_cases hsa : s < n + C.numGates
      · rw [if_pos hsa, if_neg (by decide)] at et2
        set g : Fin C.numGates := ⟨s - n, by omega⟩
        have hsite : site = .gateSite g := by
          have h : (siteFinEquiv n C.numGates).symm (.gateSite g) = ⟨s, hs⟩ :=
            Fin.ext (by simp only [siteFinEquiv, Equiv.coe_fn_symm_mk, g]; omega)
          dsimp only [site]; rw [← h, Equiv.apply_symm_apply]
        have hdi : dIn = 2 := by
          dsimp only [dIn]; rw [hsite]
          exact (baseArcOutIn_gateSite_len (eBeta := eBeta) (eHigh := eHigh) hL hfit C g).2
        obtain ⟨wb, rb, eb, hrb, _, hbtf, hbok, hbpr, hbfr⟩ :=
          evalMemStmt_hFillInitSite_gateSite (R := R) (A := A) (u := u) (Dc := Dc)
            (om := om) (rem := rt2) hw hL hfit C
            hCIt2 h300 hCIt2_lt hGrW hwt2_lt
            ((hft2 dvCurGraph (by decide)).trans h2_cg) g
            (by rw [hft2 dvI (by decide), h2_i]; dsimp only [g]; omega)
            ((hft2 dvN (by decide)).trans h2_n) ((hft2 dvNumGates (by decide)).trans h2_ng)
            ((hft2 dvTmpA (by decide)).trans h2_ta) ((hft2 dvTmpB (by decide)).trans h2_tb)
            ((hft2 dvTmpE (by decide)).trans h2_te)
            ((hft2 dvTmpF (by decide)).trans (hv2.trans (by rw [← hsite])))
            (by linarith only [hrem, hr1, hr2, hrt, hrt2])
        have hrb' := Nat.sub_le_iff_le_add.mp hrb
        refine ⟨wb, rb, et.trans (et2.trans eb), by linarith only [hrt, hrt2, hrb'],
          by rw [hdi]; dsimp only [dOut]; rw [hsite]; exact hbtf,
          fun h hh sd => by
            rw [hdi] at hh; dsimp only [dOut] at hh; rw [hsite] at hh ⊢; exact hbok h hh sd,
          fun s' sd' h' hne hA => hbpr s' sd' h' (Or.inl (hsite ▸ hne))
            (ig_arc_frame_ge hA fun x hx => hft2 x (by omega)),
          fun x hx hcl hg => (hbfr x hx hcl hg).trans (hft2 x hx)⟩
      · rw [if_neg hsa, if_pos rfl] at et2
        obtain ⟨wt3, rt3, et3, hrt3, hwt3_lt, frt3⟩ :=
          ig_ifZero R A u Dc (by omega) h2_12 sOut sChain om rt2 hwt2_lt
            (evalHExpr_ult (ig_eV ((hft2 dvI (by decide)).trans h2_i))
              (evalHExpr_add (ig_eV ((hft2 dvTmpA (by decide)).trans h2_ta))
                (ig_eV ((hft2 dvTmpB (by decide)).trans h2_tb)) (by omega)))
            (by dsimp only [hExprCost]; linarith only [hrem, hr1, hr2, hrt, hrt2])
        dsimp only [hExprCost] at hrt3
        have hft3 : ∀ x, 32 ≤ x → wt3 x = w2 x := fun x hx => (frt3 x hx).trans (hft2 x hx)
        obtain ⟨hCIt3, hCIt3_lt⟩ := ig_ci_frame (cl := []) hCIt2 h300 hCIt2_lt
          (fun x hx _ _ => frt3 x hx)
        by_cases hsc : s < n + C.numGates + (2 * C.numGates + 1)
        · rw [if_pos hsc, if_neg (by decide)] at et3
          set cIdx := s - (n + C.numGates)
          have hcIdx : cIdx < 2 * C.numGates + 1 := by omega
          set c := consFinEquiv n C.numGates ⟨cIdx, hcIdx⟩
          have hsite : site = .chainSite c := by
            have h1 := siteFinEquiv_symm_chain (n := n) (⟨cIdx, hcIdx⟩ : Fin (2 * C.numGates + 1))
            have h2 : (siteFinEquiv n C.numGates).symm (.chainSite c) = ⟨s, hs⟩ :=
              Fin.ext (by dsimp only [c, cIdx] at h1 ⊢; omega)
            dsimp only [site]; rw [← h2, Equiv.apply_symm_apply]
          have hdi : dIn = 1 := by
            dsimp only [dIn]; rw [hsite]
            exact (baseArcOutIn_chainSite_len (eBeta := eBeta) (eHigh := eHigh) hL hfit C c).2
          obtain ⟨wb, rb, eb, hrb, _, hbtf, hbok, hbpr, hbfr⟩ :=
            evalMemStmt_hFillInitSite_chainSite (R := R) (A := A) (u := u) (Dc := Dc)
              (om := om) (rem := rt3) hw hL hfit C
              hCIt3 h300 hCIt3_lt hGrW hwt3_lt
              ((hft3 dvCurGraph (by decide)).trans h2_cg) hcIdx
              (by rw [hft3 dvI (by decide), h2_i]; dsimp only [cIdx]; omega)
              ((hft3 dvN (by decide)).trans h2_n) ((hft3 dvNumGates (by decide)).trans h2_ng)
              ((hft3 dvTmpA (by decide)).trans h2_ta) ((hft3 dvTmpB (by decide)).trans h2_tb)
              ((hft3 dvTmpE (by decide)).trans h2_te)
              ((hft3 dvTmpF (by decide)).trans (hv2.trans (by rw [← hsite])))
              (by linarith only [hrem, hr1, hr2, hrt, hrt2, hrt3])
          have hrb' := Nat.sub_le_iff_le_add.mp hrb
          refine ⟨wb, rb, et.trans (et2.trans (et3.trans eb)),
            by linarith only [hrt, hrt2, hrt3, hrb'],
            by rw [hdi]; dsimp only [dOut]; rw [hsite]; exact hbtf,
            fun h hh sd => by
              rw [hdi] at hh; dsimp only [dOut] at hh; rw [hsite] at hh ⊢; exact hbok h hh sd,
            fun s' sd' h' hne hA => hbpr s' sd' h' (Or.inl (hsite ▸ hne))
              (ig_arc_frame_ge hA fun x hx => hft3 x (by omega)),
            fun x hx hcl hg => (hbfr x hx hcl hg).trans (hft3 x hx)⟩
        · rw [if_neg hsc, if_pos rfl] at et3
          have hs_out : s = n + 3 * C.numGates + 1 := by omega
          have hsite : site = .outSite := by
            have h2 : (siteFinEquiv n C.numGates).symm .outSite = ⟨s, hs⟩ :=
              Fin.ext (by simp only [siteFinEquiv, Equiv.coe_fn_symm_mk]; omega)
            dsimp only [site]; rw [← h2, Equiv.apply_symm_apply]
          have hd0 : dOut = 0 := by
            dsimp only [dOut]; rw [hsite]
            exact (baseArcOutIn_outSite_len (eBeta := eBeta) (eHigh := eHigh) hL hfit C).1
          have hdi : dIn = 1 := by
            dsimp only [dIn]; rw [hsite]
            exact (baseArcOutIn_outSite_len (eBeta := eBeta) (eHigh := eHigh) hL hfit C).2
          obtain ⟨wb, rb, eb, hrb, _, hbtf, hbok, hbpr, hbfr⟩ :=
            evalMemStmt_hFillInitSite_outSite (R := R) (A := A) (u := u) (Dc := Dc)
              (om := om) (rem := rt3) hw hL hfit C
              hCIt3 h300 hCIt3_lt hGrW hwt3_lt
              ((hft3 dvCurGraph (by decide)).trans h2_cg)
              ((hft3 dvI (by decide)).trans (h2_i.trans hs_out))
              ((hft3 dvTmpB (by decide)).trans h2_tb)
              ((hft3 dvTmpE (by decide)).trans h2_te)
              ((hft3 dvTmpF (by decide)).trans (hv2.trans hd0))
              (by dsimp only [writeMirrorPairCost, hExprCost]
                  linarith only [hrem, hr1, hr2, hrt, hrt2, hrt3])
          have hrb' := Nat.sub_le_iff_le_add.mp hrb
          dsimp only [writeMirrorPairCost, hExprCost] at hrb'
          refine ⟨wb, rb, et.trans (et2.trans (et3.trans eb)),
            by linarith only [hrt, hrt2, hrt3, hrb'],
            by rw [hbtf, hd0, hdi],
            fun h hh sd => by
              have h0 : h = 0 := Fin.ext (by change h.val = 0; omega)
              rw [hsite, h0]; exact hbok sd,
            fun s' sd' h' hne hA => hbpr s' sd' h' (Or.inl (hsite ▸ hne))
              (ig_arc_frame_ge hA fun x hx => hft3 x (by omega)),
            fun x hx hcl hg => (hbfr x hx hcl hg).trans (hft3 x hx)⟩
  have hw3_lt := (evalMemStmt_props w R A u Dc (by omega) r2 _ w2 om w3 om r3 e3 hw2_lt).2
  have h3_cg : w3 dvCurGraph = graphP :=
    (fr3 dvCurGraph (by decide) (by decide) (Or.inl (ig_lt300 hg300))).trans h2_cg
  have h3_i : w3 dvI = s :=
    (fr3 dvI (by decide) (by decide) (Or.inl (ig_lt300 hg300))).trans h2_i
  obtain ⟨w4, r4, e4, hr4, h4_ok, h4_pres, fr4⟩ :=
    evalMemStmt_hFillInitSite_bridge (R := R) (A := A) (u := u) (Dc := Dc)
      (om := om) (rem := r3) hw hL hfit C hg300 hs hGrW
      hw3_lt h3_cg h3_i rfl hv3_tf h3_ok (by linarith only [hrem, hr1, hr2, hr3])
  have hr4' := Nat.sub_le_iff_le_add.mp hr4
  exact ⟨w4, r4,
    hMemStmt_seq_eq (by omega) hwm e1
      (hMemStmt_seq_eq (by omega) hw1_lt e2 (hMemStmt_seq_eq (by omega) hw2_lt e3 e4)),
    Nat.sub_le_iff_le_add.mpr (by linarith only [hr1, hr2, hr3, hr4']),
    h4_ok,
    fun s' sd' h' hsne hA => h4_pres s' sd' h' hsne
      (h3_pres s' sd' h' hsne (ig_arc_frame_sc hg300 hA hk2)),
    fun x hx hcl hg => (fr4 x hx (ig_not_mem_sub hcl) hg).trans
      ((fr3 x hx hcl hg).trans (hk2 x hx (ig_not_mem_sub hcl)))⟩

private lemma ig_hdr_bounds {g ns H W : ℕ} (h : g + 6 * (64 * (2 * ns)) < H)
    (hp : H * 2 = W) (hW : 4096 ≤ W) :
    6 < W ∧ 64 < W ∧ 2 * ns < H ∧ 64 * (2 * ns) < H ∧ 64 * (2 * ns) < W ∧
    6 * (64 * (2 * ns)) < W ∧ g + 6 * (64 * (2 * ns)) < W := by
  omega

private lemma ig_fillInitGraph_hdr {w R A u n ng eHigh graphP : ℕ} {Dc : ℕ → ℕ}
    (hw : 12 ≤ w) (h2eh_half : 2 ^ eHigh < 2 ^ (w - 1))
    (hGrW : graphP + 6 * (64 * (2 * (n + 3 * ng + 2))) < 2 ^ (w - 1))
    (hNumPosW : 2 * (n + 3 * ng + 2) * 2 ^ eHigh < 2 ^ w)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) (hwm : ∀ a, wm a < 2 ^ w)
    (hTB : wm dvTermBase = n + 3 * ng + 2) (hEH : wm dvWUOffPtr = eHigh)
    (hJob : wm dvJobOutPtr = 2 ^ eHigh) (hHp : wm dvHeap = graphP)
    (hN : wm dvN = n) (hNG : wm dvNumGates = ng)
    (hrem : 1000 * w + 2000 ≤ rem) :
    let numSites := n + 3 * ng + 2
    ∃ w8 r8,
      (∀ wf rf,
        evalMemStmt w R A u Dc (hForRange dvI dvIBnd (eC 0) (eV dvTermBase) hFillInitSite)
          w8 om r8 = some (wf, om, rf) →
        evalMemStmt w R A u Dc hFillInitGraph wm om rem = some (wf, om, rf)) ∧
      (∀ a, w8 a < 2 ^ w) ∧
      rem ≤ r8 + (1000 * w + 2000) ∧
      w8 dvCurNX = 2 * numSites ∧ w8 dvCurD = 64 ∧ w8 dvCurL = eHigh ∧
      w8 dvCurNumPos = 2 * numSites * 2 ^ eHigh ∧ w8 dvCurGraph = graphP ∧
      w8 dvHeap = graphP + 6 * (64 * (2 * numSites)) ∧
      w8 dvTmpA = n + ng ∧ w8 dvTmpB = 2 * ng + 1 ∧
      (∀ x, 32 ≤ x →
        x ∉ [dvCurNX, dvCurD, dvCurL, dvCurNumPos, dvCurGraph, dvHeap, dvTmpA, dvTmpB] →
        w8 x = wm x) := by
  intro numSites
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ (w - 1) * 2 = 2 ^ w := by rw [← Nat.pow_succ]; congr 1; omega
  obtain ⟨w1, r1, e1, hr1, hw1_lt, hv1, fr1⟩ :=
    ig_assign R A u Dc (by omega) h2_12 dvCurNX om rem hwm
      (evalHExpr_mul (ig_eC (c := 2) (by omega)) (ig_eV hTB) (by omega) (by omega))
      (by dsimp only [hExprCost]; linarith only [hrem])
  dsimp only [hExprCost] at hr1
  obtain ⟨w2, r2, e2, hr2, hw2_lt, hv2, fr2⟩ :=
    ig_assign R A u Dc (by omega) h2_12 dvCurD om r1 hw1_lt (ig_eC (c := 64) (by omega))
      (by dsimp only [hExprCost]; linarith only [hrem, hr1])
  dsimp only [hExprCost] at hr2
  obtain ⟨w3, r3, e3, hr3, hw3_lt, hv3, fr3⟩ :=
    ig_assign R A u Dc (by omega) h2_12 dvCurL om r2 hw2_lt
      (ig_eV ((fr2 dvWUOffPtr (by decide) (by decide)).trans
        ((fr1 dvWUOffPtr (by decide) (by decide)).trans hEH)))
      (by dsimp only [hExprCost]; linarith only [hrem, hr1, hr2])
  dsimp only [hExprCost] at hr3
  have hk3 : ∀ x, 32 ≤ x → x ∉ [dvCurNX, dvCurD, dvCurL] → w3 x = wm x := fun x hx hn =>
    (fr3 x hx (fun h => hn (by simp [h]))).trans
      ((fr2 x hx (fun h => hn (by simp [h]))).trans (fr1 x hx (fun h => hn (by simp [h]))))
  have h3_nx : w3 dvCurNX = 2 * numSites :=
    (fr3 dvCurNX (by decide) (by decide)).trans ((fr2 dvCurNX (by decide) (by decide)).trans hv1)
  obtain ⟨w4, r4, e4, hr4, hw4_lt, hv4, fr4⟩ :=
    ig_assign R A u Dc (by omega) h2_12 dvCurNumPos om r3 hw3_lt
      (evalHExpr_mul (ig_eV h3_nx)
        (ig_eV ((hk3 dvJobOutPtr (by decide) (by decide)).trans hJob)) hNumPosW h2eh_half)
      (by dsimp only [hExprCost]; linarith only [hrem, hr1, hr2, hr3])
  dsimp only [hExprCost] at hr4
  have hk4 : ∀ x, 32 ≤ x → x ∉ [dvCurNX, dvCurD, dvCurL, dvCurNumPos] → w4 x = wm x :=
    fun x hx hn => (fr4 x hx (fun h => hn (by simp [h]))).trans (hk3 x hx (ig_not_mem_sub hn))
  have h4_hp : w4 dvHeap = graphP := (hk4 dvHeap (by decide) (by decide)).trans hHp
  obtain ⟨w5, r5, e5, hr5, hw5_lt, hv5, fr5⟩ :=
    ig_assign R A u Dc (by omega) h2_12 dvCurGraph om r4 hw4_lt (ig_eV h4_hp)
      (by dsimp only [hExprCost]; linarith only [hrem, hr1, hr2, hr3, hr4])
  dsimp only [hExprCost] at hr5
  have h5_nx : w5 dvCurNX = 2 * numSites :=
    (fr5 dvCurNX (by decide) (by decide)).trans ((fr4 dvCurNX (by decide) (by decide)).trans h3_nx)
  rcases ig_hdr_bounds (ns := numSites) hGrW hpow h2_12 with
    ⟨h6w, h64w, h2ns_h, h64_h, h64_w, h6_64_w, hGr_w⟩
  obtain ⟨w6, r6, e6, hr6, hw6_lt, hv6, fr6⟩ :=
    ig_assign R A u Dc (le_trans (by decide) hw) h2_12 dvHeap om r5 hw5_lt
      (evalHExpr_add (ig_eV ((fr5 dvHeap (by decide) (by decide)).trans h4_hp))
        (evalHExpr_mul (ig_eC (c := 6) h6w)
          (evalHExpr_mul (ig_eC (c := 64) h64w) (ig_eV h5_nx) h64_w h2ns_h)
          h6_64_w h64_h) hGr_w)
      (by dsimp only [hExprCost]; linarith only [hrem, hr1, hr2, hr3, hr4, hr5])
  dsimp only [hExprCost] at hr6
  have hk6 : ∀ x, 32 ≤ x → x ∉ [dvCurNX, dvCurD, dvCurL, dvCurNumPos, dvCurGraph, dvHeap] →
      w6 x = wm x := fun x hx hn =>
    (fr6 x hx (fun h => hn (by simp [h]))).trans
      ((fr5 x hx (fun h => hn (by simp [h]))).trans (hk4 x hx (ig_not_mem_sub hn)))
  have h6_ng : w6 dvNumGates = ng := (hk6 dvNumGates (by decide) (by decide)).trans hNG
  obtain ⟨w7, r7, e7, hr7, hw7_lt, hv7, fr7⟩ :=
    ig_assign R A u Dc (by omega) h2_12 dvTmpA om r6 hw6_lt
      (evalHExpr_add (ig_eV ((hk6 dvN (by decide) (by decide)).trans hN)) (ig_eV h6_ng) (by omega))
      (by dsimp only [hExprCost]; linarith only [hrem, hr1, hr2, hr3, hr4, hr5, hr6])
  dsimp only [hExprCost] at hr7
  obtain ⟨w8, r8, e8, hr8, hw8_lt, hv8, fr8⟩ :=
    ig_assign R A u Dc (by omega) h2_12 dvTmpB om r7 hw7_lt
      (evalHExpr_add
        (evalHExpr_mul (ig_eC (c := 2) (by omega))
          (ig_eV ((fr7 dvNumGates (by decide) (by decide)).trans h6_ng)) (by omega) (by omega))
        (ig_eC (c := 1) (by omega)) (by omega))
      (by dsimp only [hExprCost]; linarith only [hrem, hr1, hr2, hr3, hr4, hr5, hr6, hr7])
  dsimp only [hExprCost] at hr8
  have h86 : ∀ x, 32 ≤ x → x ∉ [dvTmpA, dvTmpB] → w8 x = w6 x := fun x hx hn =>
    (fr8 x hx (fun h => hn (by simp [h]))).trans (fr7 x hx (fun h => hn (by simp [h])))
  have h85 : ∀ x, 32 ≤ x → x ∉ [dvHeap, dvTmpA, dvTmpB] → w8 x = w5 x := fun x hx hn =>
    (h86 x hx (ig_not_mem_sub hn)).trans (fr6 x hx (fun h => hn (by simp [h])))
  have h84 : ∀ x, 32 ≤ x → x ∉ [dvCurGraph, dvHeap, dvTmpA, dvTmpB] → w8 x = w4 x :=
    fun x hx hn => (h85 x hx (ig_not_mem_sub hn)).trans (fr5 x hx (fun h => hn (by simp [h])))
  have h83 : ∀ x, 32 ≤ x → x ∉ [dvCurNumPos, dvCurGraph, dvHeap, dvTmpA, dvTmpB] → w8 x = w3 x :=
    fun x hx hn => (h84 x hx (ig_not_mem_sub hn)).trans (fr4 x hx (fun h => hn (by simp [h])))
  refine ⟨w8, r8, fun wf rf ht =>
      hMemStmt_seq_eq (by omega) hwm e1
        (hMemStmt_seq_eq (by omega) hw1_lt e2
          (hMemStmt_seq_eq (by omega) hw2_lt e3
            (hMemStmt_seq_eq (by omega) hw3_lt e4
              (hMemStmt_seq_eq (by omega) hw4_lt e5
                (hMemStmt_seq_eq (by omega) hw5_lt e6
                  (hMemStmt_seq_eq (by omega) hw6_lt e7
                    (hMemStmt_seq_eq (by omega) hw7_lt e8 ht))))))),
    hw8_lt, by linarith only [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8],
    (h85 dvCurNX (by decide) (by decide)).trans h5_nx,
    (h83 dvCurD (by decide) (by decide)).trans ((fr3 dvCurD (by decide) (by decide)).trans hv2),
    (h83 dvCurL (by decide) (by decide)).trans hv3,
    (h84 dvCurNumPos (by decide) (by decide)).trans hv4,
    (h85 dvCurGraph (by decide) (by decide)).trans hv5,
    (h86 dvHeap (by decide) (by decide)).trans hv6,
    (fr8 dvTmpA (by decide) (by decide)).trans hv7,
    hv8,
    fun x hx hn => (h86 x hx (ig_not_mem_sub hn)).trans (hk6 x hx (ig_not_mem_sub hn))⟩

lemma evalMemStmt_hFillInitGraph {w R A u n eBeta eHigh eu L : ℕ}
    {Dc : ℕ → ℕ} (hw : 12 ≤ w) (hL : 1 ≤ L) (hLw : L < w - 1) (h2Lw : 2 ^ L < 2 ^ (w - 1))
    (hE : eBeta + eHigh + eu = L) (hR : R = 2 ^ (eBeta + eHigh)) (hu : u = 2 ^ eu)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) {hp0 graphP : ℕ} {wm om : ℕ → ℕ} {rem : ℕ}
    (hCI : CircuitInfoMemOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C hp0 wm)
    (h300 : 300 ≤ hp0)
    (hCI_lt : wm dvTermSPtr + 2 * (n + 3 * C.numGates + 2) ≤ graphP)
    (hGrW : graphP + 6 * (64 * (2 * (n + 3 * C.numGates + 2))) < 2 ^ (w - 1))
    (hNumPosW : 2 * (n + 3 * C.numGates + 2) * 2 ^ eHigh < 2 ^ w)
    (hTrW : (4 + A) * w + 4 * L * u * (31 + 5 * Compression.bitonicLayerCount L) * w <
      2 ^ (w - 1))
    (hwm : ∀ a, wm a < 2 ^ w)
    (hHp : wm dvHeap = graphP) (hN : wm dvN = n) (hNG : wm dvNumGates = C.numGates)
    (hW : wm dvW = w) (hA : wm dvA = A) (hL_m : wm dvL = L) (hB0_m : wm dvB0 = 2 ^ eBeta)
    (hR_m : wm dvR = R) (hU_m : wm dvU = u)
    (hrem : fillInitGraphCost n C.numGates w ≤ rem) :
    let cf := pairedInitCanonCfgWith eBeta eHigh eu w A L hL hfit C
    let graphEnd := graphP + 6 * (cf.nX * 64)
    ∃ wm' rem',
      evalMemStmt w R A u Dc hFillInitGraph wm om rem = some (wm', om, rem') ∧
      rem - fillInitGraphCost n C.numGates w ≤ rem' ∧
      wm' dvCurNX = cf.nX ∧ wm' dvCurD = 64 ∧ wm' dvCurL = eHigh ∧
      wm' dvCurNumPos = cf.nX * 2 ^ eHigh ∧ wm' dvCurGraph = graphP ∧ wm' dvHeap = graphEnd ∧
      (∀ (ix : Fin cf.nX) (h : Fin 64),
        let x := cf.eX ix
        let entry := graphP + 6 * (ix.val * 64 + h.val)
        let inA := cf.G.inBase x h
        wm' entry = (cf.eX.symm (cf.G.dst (x, h))).val ∧
        wm' (entry + 1) = (cf.G.inSlot (x, h)).val ∧
        wm' (entry + 2) = (finVecEquiv eHigh (cf.G.displ (x, h))).val ∧
        wm' (entry + 3) = (cf.eX.symm inA.1).val ∧
        wm' (entry + 4) = inA.2.val ∧
        wm' (entry + 5) = (finVecEquiv eHigh (cf.G.displ inA)).val) ∧
      (∀ x, 32 ≤ x →
        x ∉ [dvCurNX, dvCurD, dvCurL, dvCurNumPos, dvCurGraph, dvHeap, dvTmpA, dvTmpB, dvI,
          dvIBnd] ++ fillInitSiteClobbers →
        (x < graphP ∨ graphEnd ≤ x) → wm' x = wm x) := by
  intro cf graphEnd
  dsimp only [fillInitGraphCost] at hrem ⊢
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ (w - 1) * 2 = 2 ^ w := by rw [← Nat.pow_succ]; congr 1; omega
  have hwu0 := hCI.hpLo_le; have hwp := hCI.wuCnt_ptr; have hap := hCI.arc_ptr
  have hg300 : 300 ≤ graphP := by omega
  set numSites := n + 3 * C.numGates + 2
  have hcf_nX : cf.nX = 2 * numSites := Nat.mul_comm _ _
  have hGrEnd_eq : graphEnd = graphP + 6 * (64 * (2 * numSites)) := by
    dsimp only [graphEnd]; rw [hcf_nX]; ring
  have hGrW' : graphP + 6 * (64 * (2 * numSites)) < 2 ^ w := by omega
  have h2eh_half : 2 ^ eHigh < 2 ^ (w - 1) :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) h2Lw
  have hrem_lo : 2000 * w + 4000 ≤ rem := by
    rw [Nat.add_assoc] at hrem; exact le_trans (Nat.le_add_left _ _) hrem
  obtain ⟨w8, r8, hwrap, hw8_lt, hr8, h8_nx, h8_d, h8_l, h8_np, h8_cg, h8_hp, h8_ta, h8_tb',
      hk8⟩ :=
    ig_fillInitGraph_hdr (R := R) (A := A) (u := u) (Dc := Dc)
      hw h2eh_half hGrW hNumPosW om rem hwm hCI.numSites_eq hCI.eHigh_eq
      hCI.twoPowEHigh_eq hHp hN hNG (by linarith only [hrem_lo])
  have h8_tbase : w8 dvTermBase = numSites :=
    (hk8 dvTermBase (by decide) (by decide)).trans hCI.numSites_eq
  have hCI8 : CircuitInfoMemOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C hp0 w8 :=
    circuitInfoMemOK_frame hCI (by rw [h8_hp, hHp]; omega)
      ⟨hk8 dvWUCnt (by decide) (by decide), hk8 dvArcPtr (by decide) (by decide),
       hk8 dvTermSPtr (by decide) (by decide), hk8 dvWUMaskPtr (by decide) (by decide),
       hk8 dvWUOffPtr (by decide) (by decide), hk8 dvJobOutPtr (by decide) (by decide),
       hk8 dvTermBase (by decide) (by decide)⟩
      (fun x hx _ => hk8 x (by omega) (ig_not_mem (B := 300) (by decide) (by omega)))
  have hCI8_lt : w8 dvTermSPtr + 2 * numSites ≤ graphP := by
    rw [hk8 dvTermSPtr (by decide) (by decide)]; exact hCI_lt
  let loopExcl : List ℕ := [dvI, dvIBnd] ++ fillInitSiteClobbers
  let stepC := decodeTraceCost w + 59500 * w + 330000
  have hmul_c : numSites * (stepC + 174) ≤
      numSites * (decodeTraceCost w + 60000 * w + 400000) :=
    Nat.mul_le_mul_left _ (by dsimp only [stepC]; linarith only [])
  let InvG : ℕ → (ℕ → ℕ) → Prop := fun m w' =>
    m ≤ numSites ∧ w' dvIBnd = numSites ∧ w' dvI = numSites - m ∧
    (∀ s : Fin numSites, s.val < numSites - m → ∀ sd h,
      Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP w'
        (siteFinEquiv n C.numGates s) sd h) ∧
    (∀ x, 32 ≤ x → x ∉ loopExcl → (x < graphP ∨ graphEnd ≤ x) → w' x = w8 x)
  obtain ⟨w9, om9, r9, e9, hr9, hIF⟩ :=
    evalMemStmt_hForRange_run (R := R) (A := A) (u := u) (Dc := Dc)
      (by omega) dvI dvIBnd (ig_dv h2_12) (ig_dv h2_12) (by decide)
      (eC 0) (eV dvTermBase) hFillInitSite stepC (by decide) (by decide) trivial (ig_dv h2_12)
      w8 om r8 0 numSites hw8_lt trivial (ig_eC (c := 0) (by omega))
      (fun wm1 hfr1 => ⟨trivial, ig_eV ((hfr1 dvTermBase (by decide) (by decide)).trans h8_tbase)⟩)
      (Nat.zero_le _) (by omega) InvG
      (fun m w1' w2' heq ⟨hm, hb, hi, hok, hfr⟩ =>
        ⟨hm, (heq _ (by decide)).symm.trans hb, (heq _ (by decide)).symm.trans hi,
         fun s hs sd h => ig_arc_frame_ge (hok s hs sd h) fun x hx => (heq x (by omega)).symm,
         fun x hx hn hg => (heq x hx).symm.trans (hfr x hx hn hg)⟩)
      (fun w2' heq2 => ⟨by omega,
        by rw [heq2 dvIBnd (by decide), Function.update_self],
        by rw [heq2 dvI (by decide), Function.update_of_ne (by decide), Function.update_self]
           omega,
        fun _ hs => by omega,
        fun x hx hn _ => by
          rw [heq2 x hx, Function.update_of_ne (fun h => hn (by simp [loopExcl, h])),
            Function.update_of_ne (fun h => hn (by simp [loopExcl, h]))]⟩)
      (fun m w' ⟨_, hb, hi, _⟩ => ⟨hb, hi, fun h0 => by omega⟩)
      (fun m w' om' rem' hm ⟨hmle, hb, hi, hok, hfr⟩ hwm' hrem' => by
        have hs : numSites - m < numSites := by omega
        have hsc' : ∀ x, 32 ≤ x → x < 300 → x ∉ loopExcl → w' x = w8 x :=
          fun x h1 h2 hn => hfr x h1 hn (Or.inl (by omega))
        obtain ⟨hCI', hCI'_lt⟩ := ig_ci_frame (cl := loopExcl) hCI8 h300 hCI8_lt
          (fun x hx hn hlt => hfr x hx hn (Or.inl hlt))
        obtain ⟨wS, rS, eS, hrS, hSok, hSpr, hSfr⟩ :=
          evalMemStmt_hFillInitSite (R := R) (A := A) (u := u) (Dc := Dc)
            (om := om') (rem := rem') hw hL hLw h2Lw hE hR hu hfit C
            hCI' h300 hs hCI'_lt hGrW' hTrW hwm'
            ((hsc' dvCurGraph (by decide) (by decide) (by decide)).trans h8_cg) hi
            ((hsc' dvN (by decide) (by decide) (by decide)).trans
              ((hk8 dvN (by decide) (by decide)).trans hN))
            ((hsc' dvNumGates (by decide) (by decide) (by decide)).trans
              ((hk8 dvNumGates (by decide) (by decide)).trans hNG))
            ((hsc' dvW (by decide) (by decide) (by decide)).trans
              ((hk8 dvW (by decide) (by decide)).trans hW))
            ((hsc' dvA (by decide) (by decide) (by decide)).trans
              ((hk8 dvA (by decide) (by decide)).trans hA))
            ((hsc' dvL (by decide) (by decide) (by decide)).trans
              ((hk8 dvL (by decide) (by decide)).trans hL_m))
            ((hsc' dvB0 (by decide) (by decide) (by decide)).trans
              ((hk8 dvB0 (by decide) (by decide)).trans hB0_m))
            ((hsc' dvR (by decide) (by decide) (by decide)).trans
              ((hk8 dvR (by decide) (by decide)).trans hR_m))
            ((hsc' dvU (by decide) (by decide) (by decide)).trans
              ((hk8 dvU (by decide) (by decide)).trans hU_m))
            ((hsc' dvTmpA (by decide) (by decide) (by decide)).trans h8_ta)
            ((hsc' dvTmpB (by decide) (by decide) (by decide)).trans h8_tb') hrem'
        have hS_i : wS dvI = w' dvI :=
          hSfr dvI (by decide) (by decide) (Or.inl (ig_lt300 hg300))
        have hS_ib : wS dvIBnd = w' dvIBnd :=
          hSfr dvIBnd (by decide) (by decide) (Or.inl (ig_lt300 hg300))
        have hupd : ∀ x, graphP ≤ x → Function.update wS dvI (w' dvI + 1) x = wS x :=
          fun x hx => Function.update_of_ne (ig_ne300 (le_trans hg300 hx)) _ _
        refine ⟨wS, om', rS, eS, hrS, hS_i, hS_ib, by omega,
          by rw [Function.update_of_ne (by decide), hS_ib, hb],
          by rw [Function.update_self, hi]; omega,
          fun s hs' sd h => ?_, fun x hx hn hg => ?_⟩
        · by_cases hcur : s.val = numSites - m
          · have heq : s = ⟨numSites - m, hs⟩ := Fin.ext hcur
            rw [heq]; exact ig_arc_frame_ge (hSok h sd) hupd
          · have hsne : siteFinEquiv n C.numGates s ≠
                siteFinEquiv n C.numGates ⟨numSites - m, hs⟩ :=
              fun heq => hcur (congrArg Fin.val ((siteFinEquiv n C.numGates).injective heq))
            exact ig_arc_frame_ge (hSpr _ sd h hsne (hok s (by omega) sd h)) hupd
        · rw [Function.update_of_ne (fun h => hn (by simp [loopExcl, h]))]
          exact (hSfr x hx (ig_not_mem_sub hn) (by rw [← hGrEnd_eq]; exact hg)).trans
            (hfr x hx hn hg))
      (by rw [Nat.sub_zero]; dsimp only [hExprCost]; linarith only [hrem, hr8, hmul_c])
  have hom9 : om9 = om := evalMemStmt_hForRange_om_eq (by omega) hFillInitSite_noStoreOut e9
  subst om9
  have hr9' := Nat.sub_le_iff_le_add.mp hr9
  rw [Nat.sub_zero] at hr9'
  dsimp only [hExprCost] at hr9'
  have h9_sc : ∀ x, 32 ≤ x → x < 300 → x ∉ loopExcl → w9 x = w8 x :=
    fun x h1 h2 hn => hIF.2.2.2.2 x h1 hn (Or.inl (by omega))
  have h9_all : ∀ s : Fin numSites, ∀ sd h,
      Arc64WrittenOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C graphP w9
        (siteFinEquiv n C.numGates s) sd h :=
    fun s sd h => hIF.2.2.2.1 s (by have := s.isLt; omega) sd h
  refine ⟨w9, r9, hwrap w9 r9 e9,
    Nat.sub_le_iff_le_add.mpr (by linarith only [hr8, hr9', hmul_c]),
    (h9_sc dvCurNX (by decide) (by decide) (by decide)).trans (h8_nx.trans hcf_nX.symm),
    (h9_sc dvCurD (by decide) (by decide) (by decide)).trans h8_d,
    (h9_sc dvCurL (by decide) (by decide) (by decide)).trans h8_l,
    (h9_sc dvCurNumPos (by decide) (by decide) (by decide)).trans
      (h8_np.trans (by rw [hcf_nX])),
    (h9_sc dvCurGraph (by decide) (by decide) (by decide)).trans h8_cg,
    (h9_sc dvHeap (by decide) (by decide) (by decide)).trans (h8_hp.trans hGrEnd_eq.symm),
    fun ix h => ?_,
    fun x hx hn hg => (hIF.2.2.2.2 x hx (ig_not_mem_sub hn) hg).trans
      (hk8 x hx (ig_not_mem_sub hn))⟩
  set x : CircuitSite n C.numGates × Fin 2 := cf.eX ix
  have hxx : ((baseXEquiv n C.numGates).symm x).val = ix.val :=
    congrArg Fin.val (cf.eX.symm_apply_apply ix)
  have hOutW := h9_all ((siteFinEquiv n C.numGates).symm x.1) x.2 h
  rw [Equiv.apply_symm_apply] at hOutW
  dsimp only [Arc64WrittenOK] at hOutW
  rw [show (x.1, x.2) = x from rfl, hxx, Nat.mul_comm 64 ix.val] at hOutW
  set inA := cf.G.inBase x h
  have hInW := h9_all ((siteFinEquiv n C.numGates).symm inA.1.1) inA.1.2 inA.2
  rw [Equiv.apply_symm_apply] at hInW
  dsimp only [Arc64WrittenOK] at hInW
  have hdst_in : (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).dst
      ((inA.1.1, inA.1.2), inA.2) = x := cf.G.dst_inBase x h
  have hsl_in : (pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).inSlot
      ((inA.1.1, inA.1.2), inA.2) = h := cf.G.inSlot_inBase x h
  rw [hdst_in, hsl_in, hxx, Nat.mul_comm 64 ix.val] at hInW
  exact ⟨hOutW.1, hOutW.2.1, hOutW.2.2.1, hInW.2.2.2.1, hInW.2.2.2.2.1, hInW.2.2.2.2.2⟩

private lemma ig_fillInitWidths_row {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 12 ≤ w)
    {rowBase dLim b0 : ℕ} (h300 : 300 ≤ rowBase) (hEnd : rowBase + 64 < 2 ^ w)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) (hwm : ∀ a, wm a < 2 ^ w)
    (hTC : wm dvTmpC = rowBase) (hTD : wm dvTmpD = dLim) (hB0 : wm dvB0 = b0)
    (hrem : 64 * 500 + 200 ≤ rem) :
    ∃ wm' om' rem',
      evalMemStmt w R A u Dc (hForRange dvE dvEBnd (eC 0) (eC 64) (
        hIfZero (eUlt (eV dvE) (eV dvTmpD))
          (hStore (eAdd (eV dvTmpC) (eV dvE)) (eC 0))
          (hStore (eAdd (eV dvTmpC) (eV dvE)) (eV dvB0)))) wm om rem = some (wm', om', rem') ∧
      rem ≤ rem' + (64 * 500 + 200) ∧
      (∀ h : Fin 64, wm' (rowBase + h.val) = if h.val < dLim then b0 else 0) ∧
      (∀ x, 32 ≤ x → x ∉ [dvE, dvEBnd] → (x < rowBase ∨ rowBase + 64 ≤ x) → wm' x = wm x) := by
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  let s0 := hStore (eAdd (eV dvTmpC) (eV dvE)) (eC 0)
  let s1 := hStore (eAdd (eV dvTmpC) (eV dvE)) (eV dvB0)
  let InvE : ℕ → (ℕ → ℕ) → Prop := fun mE wE =>
    mE ≤ 64 ∧ wE dvEBnd = 64 ∧ wE dvE = 64 - mE ∧
    (∀ h : Fin 64, h.val < 64 - mE → wE (rowBase + h.val) = if h.val < dLim then b0 else 0) ∧
    (∀ x, 32 ≤ x → x ∉ [dvE, dvEBnd] → (x < rowBase ∨ rowBase + 64 ≤ x) → wE x = wm x)
  obtain ⟨wm', om', rem', hev, hr, hIF⟩ :=
    evalMemStmt_hForRange_run (R := R) (A := A) (u := u) (Dc := Dc)
      (by omega) dvE dvEBnd (ig_dv h2_12) (ig_dv h2_12) (by decide)
      (eC 0) (eC 64) (hIfZero (eUlt (eV dvE) (eV dvTmpD)) s0 s1) 300
      (by decide) (by decide) trivial trivial wm om rem 0 64 hwm
      trivial (ig_eC (c := 0) (by omega))
      (fun _ _ => ⟨trivial, ig_eC (c := 64) (by omega)⟩) (Nat.zero_le _) (by omega) InvE
      (fun mE w1 w2 heq ⟨hm, hb, he, hok, hfr⟩ =>
        ⟨hm, (heq _ (by decide)).symm.trans hb, (heq _ (by decide)).symm.trans he,
         fun h hh => (heq _ (by omega)).symm.trans (hok h hh),
         fun x hx hn hr => (heq x hx).symm.trans (hfr x hx hn hr)⟩)
      (fun w2 heq2 => ⟨by omega,
        by rw [heq2 dvEBnd (by decide), Function.update_self],
        by rw [heq2 dvE (by decide), Function.update_of_ne (by decide), Function.update_self],
        fun _ hh => by omega,
        fun x hx hn _ => by
          rw [heq2 x hx, Function.update_of_ne (fun h => hn (by simp [h])),
            Function.update_of_ne (fun h => hn (by simp [h]))]⟩)
      (fun mE wE ⟨_, hb, he, _⟩ => ⟨hb, he, fun h0 => by omega⟩)
      (fun mE wE omE remE hmE ⟨hmle, hb, he, hok, hfr⟩ hwmE hremE => by
        set e := 64 - mE
        have he_lt : e < 64 := by omega
        have hE_tc : wE dvTmpC = rowBase :=
          (hfr dvTmpC (by decide) (by decide) (Or.inl (ig_lt300 h300))).trans hTC
        have hE_td : wE dvTmpD = dLim :=
          (hfr dvTmpD (by decide) (by decide) (Or.inl (ig_lt300 h300))).trans hTD
        have hE_b0 : wE dvB0 = b0 :=
          (hfr dvB0 (by decide) (by decide) (Or.inl (ig_lt300 h300))).trans hB0
        obtain ⟨wt, rt, et, hrt, hwt_lt, frt⟩ :=
          ig_ifZero R A u Dc (by omega) h2_12 s0 s1 omE remE hwmE
            (evalHExpr_ult (ig_eV he) (ig_eV hE_td))
            (by dsimp only [hExprCost]; linarith only [hremE])
        dsimp only [hExprCost] at hrt
        obtain ⟨wE1, rE1, eE1, hrE1, hvE1, frE1⟩ : ∃ wE1 rE1,
            evalMemStmt w R A u Dc (hIfZero (eUlt (eV dvE) (eV dvTmpD)) s0 s1) wE omE remE =
              some (wE1, omE, rE1) ∧
            remE - 300 ≤ rE1 ∧
            wE1 (rowBase + e) = (if e < dLim then b0 else 0) ∧
            (∀ x, 32 ≤ x → x ≠ rowBase + e → wE1 x = wE x) := by
          by_cases hlt : e < dLim
          · rw [if_pos hlt, if_neg (by decide)] at et
            obtain ⟨wb, rb, eb, hrb, _, hvb, frb⟩ :=
              ig_store R A u Dc (by omega) h2_12 omE rt hwt_lt
                (evalHExpr_add (ig_eV ((frt dvTmpC (by decide)).trans hE_tc))
                  (ig_eV ((frt dvE (by decide)).trans he)) (by omega))
                (ig_eV ((frt dvB0 (by decide)).trans hE_b0))
                (by dsimp only [hExprCost]; linarith only [hremE, hrt])
            dsimp only [hExprCost] at hrb
            exact ⟨wb, rb, et.trans eb,
              Nat.sub_le_iff_le_add.mpr (by linarith only [hrt, hrb]),
              by rw [hvb, if_pos hlt], fun x hx hn => (frb x hx hn).trans (frt x hx)⟩
          · rw [if_neg hlt, if_pos rfl] at et
            obtain ⟨wb, rb, eb, hrb, _, hvb, frb⟩ :=
              ig_store R A u Dc (by omega) h2_12 omE rt hwt_lt
                (evalHExpr_add (ig_eV ((frt dvTmpC (by decide)).trans hE_tc))
                  (ig_eV ((frt dvE (by decide)).trans he)) (by omega))
                (ig_eC (c := 0) (by omega))
                (by dsimp only [hExprCost]; linarith only [hremE, hrt])
            dsimp only [hExprCost] at hrb
            exact ⟨wb, rb, et.trans eb,
              Nat.sub_le_iff_le_add.mpr (by linarith only [hrt, hrb]),
              by rw [hvb, if_neg hlt], fun x hx hn => (frb x hx hn).trans (frt x hx)⟩
        have h1_e : wE1 dvE = wE dvE :=
          frE1 dvE (by decide) (ig_ne300' (le_trans h300 (Nat.le_add_right _ _)))
        have h1_eb : wE1 dvEBnd = wE dvEBnd :=
          frE1 dvEBnd (by decide) (ig_ne300' (le_trans h300 (Nat.le_add_right _ _)))
        refine ⟨wE1, omE, rE1, eE1, hrE1, h1_e, h1_eb, by omega,
          by rw [Function.update_of_ne (by decide), h1_eb, hb],
          by rw [Function.update_self, he]; omega,
          fun h hh => ?_, fun x hx hn hr => ?_⟩
        · rw [Function.update_of_ne (by exact ig_ne300 (le_trans h300 (Nat.le_add_right _ _)))]
          by_cases hhe : h.val = e
          · rw [hhe]; exact hvE1
          · rw [frE1 _ (by omega) (by omega)]; exact hok h (by omega)
        · rw [Function.update_of_ne (fun h => hn (by simp [h]))]
          exact (frE1 x hx (by omega)).trans (hfr x hx hn hr))
      (by dsimp only [hExprCost]; linarith only [hrem])
  have hr' := Nat.sub_le_iff_le_add.mp hr
  dsimp only [hExprCost] at hr'
  exact ⟨wm', om', rem', hev, by linarith only [hr'],
    fun h => hIF.2.2.2.1 h (by have := h.isLt; omega), hIF.2.2.2.2⟩

private lemma ig_fillInitWidths_ix {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 12 ≤ w)
    {widthsP i nX tpEH dLim b0 : ℕ} (h300 : 300 ≤ widthsP)
    (hi : i < nX) (htp_half : tpEH < 2 ^ (w - 1))
    (hWdEnd : widthsP + 64 * (nX * tpEH) < 2 ^ (w - 1))
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) (hwm : ∀ a, wm a < 2 ^ w)
    (hCW : wm dvCurWidths = widthsP) (hJob : wm dvJobOutPtr = tpEH)
    (hI : wm dvI = i) (hTD : wm dvTmpD = dLim) (hB0 : wm dvB0 = b0)
    (hrem : tpEH * (64 * 500 + 800 * w + 1500) + 200 ≤ rem) :
    ∃ wm' om' rem',
      evalMemStmt w R A u Dc (hForRange dvJ dvJBnd (eC 0) (eV dvJobOutPtr) (mSeqList [
        hAssign dvTmpC (eAdd (eV dvCurWidths) (eMul (eC 64)
          (eAdd (eMul (eV dvI) (eV dvJobOutPtr)) (eV dvJ)))),
        hForRange dvE dvEBnd (eC 0) (eC 64) (
          hIfZero (eUlt (eV dvE) (eV dvTmpD))
            (hStore (eAdd (eV dvTmpC) (eV dvE)) (eC 0))
            (hStore (eAdd (eV dvTmpC) (eV dvE)) (eV dvB0)))
      ])) wm om rem = some (wm', om', rem') ∧
      rem ≤ rem' + (tpEH * (64 * 500 + 800 * w + 1500) + 200) ∧
      (∀ (ig : Fin tpEH) (h : Fin 64),
        wm' (widthsP + (i * tpEH + ig.val) * 64 + h.val) = if h.val < dLim then b0 else 0) ∧
      (∀ x, 32 ≤ x → x ∉ [dvJ, dvJBnd, dvE, dvEBnd, dvTmpC] →
        (x < widthsP + 64 * (i * tpEH) ∨ widthsP + 64 * ((i + 1) * tpEH) ≤ x) →
        wm' x = wm x) := by
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ (w - 1) * 2 = 2 ^ w := by rw [← Nat.pow_succ]; congr 1; omega
  have hi1_le : (i + 1) * tpEH ≤ nX * tpEH := Nat.mul_le_mul_right tpEH hi
  let stepJ := 64 * 500 + 800 * w + 1300
  have hmul_j : tpEH * (stepJ + 174) ≤ tpEH * (64 * 500 + 800 * w + 1500) :=
    Nat.mul_le_mul_left _ (by dsimp only [stepJ]; linarith only [])
  let jBody : MemStmt := mSeqList [
    hAssign dvTmpC (eAdd (eV dvCurWidths) (eMul (eC 64)
      (eAdd (eMul (eV dvI) (eV dvJobOutPtr)) (eV dvJ)))),
    hForRange dvE dvEBnd (eC 0) (eC 64) (
      hIfZero (eUlt (eV dvE) (eV dvTmpD))
        (hStore (eAdd (eV dvTmpC) (eV dvE)) (eC 0))
        (hStore (eAdd (eV dvTmpC) (eV dvE)) (eV dvB0))) ]
  let InvJ : ℕ → (ℕ → ℕ) → Prop := fun mJ wJ =>
    mJ ≤ tpEH ∧ wJ dvJBnd = tpEH ∧ wJ dvJ = tpEH - mJ ∧
    (∀ (ig : Fin tpEH) (h : Fin 64), ig.val < tpEH - mJ →
      wJ (widthsP + (i * tpEH + ig.val) * 64 + h.val) = if h.val < dLim then b0 else 0) ∧
    (∀ x, 32 ≤ x → x ∉ [dvJ, dvJBnd, dvE, dvEBnd, dvTmpC] →
      (x < widthsP + 64 * (i * tpEH) ∨ widthsP + 64 * ((i + 1) * tpEH) ≤ x) → wJ x = wm x)
  obtain ⟨wm', om', rem', hev, hr, hIF⟩ :=
    evalMemStmt_hForRange_run (R := R) (A := A) (u := u) (Dc := Dc)
      (by omega) dvJ dvJBnd (ig_dv h2_12) (ig_dv h2_12) (by decide)
      (eC 0) (eV dvJobOutPtr) jBody stepJ (by decide) (by decide) trivial (ig_dv h2_12)
      wm om rem 0 tpEH hwm trivial (ig_eC (c := 0) (by omega))
      (fun wm1 hfr1 => ⟨trivial, ig_eV ((hfr1 dvJobOutPtr (by decide) (by decide)).trans hJob)⟩)
      (Nat.zero_le _) (by omega) InvJ
      (fun mJ w1 w2 heq ⟨hm, hb, hj, hok, hfr⟩ =>
        ⟨hm, (heq _ (by decide)).symm.trans hb, (heq _ (by decide)).symm.trans hj,
         fun ig h hh => (heq _ (by omega)).symm.trans (hok ig h hh),
         fun x hx hn hr => (heq x hx).symm.trans (hfr x hx hn hr)⟩)
      (fun w2 heq2 => ⟨by omega,
        by rw [heq2 dvJBnd (by decide), Function.update_self],
        by rw [heq2 dvJ (by decide), Function.update_of_ne (by decide), Function.update_self]
           omega,
        fun _ _ hh => by omega,
        fun x hx hn _ => by
          rw [heq2 x hx, Function.update_of_ne (fun h => hn (by simp [h])),
            Function.update_of_ne (fun h => hn (by simp [h]))]⟩)
      (fun mJ wJ ⟨_, hb, hj, _⟩ => ⟨hb, hj, fun h0 => by omega⟩)
      (fun mJ wJ omJ remJ hmJ ⟨hmle, hb, hj, hok, hfr⟩ hwmJ hremJ => by
        set j := tpEH - mJ
        have hj_lt : j < tpEH := by omega
        have hij_lt : i * tpEH + j + 1 ≤ (i + 1) * tpEH := by
          rw [Nat.succ_mul]; omega
        have hscJ : ∀ x, 32 ≤ x → x < 300 → x ∉ [dvJ, dvJBnd, dvE, dvEBnd, dvTmpC] →
            wJ x = wm x := fun x h1 h2 hn => hfr x h1 hn (Or.inl (by omega))
        set rowBase := widthsP + 64 * (i * tpEH + j)
        obtain ⟨wj1, rj1, ej1, hrj1, hwj1_lt, hvj1, frj1⟩ :=
          ig_assign R A u Dc (by omega) h2_12 dvTmpC omJ remJ hwmJ
            (evalHExpr_add (ig_eV ((hscJ dvCurWidths (by decide) (by decide) (by decide)).trans
                hCW))
              (evalHExpr_mul (ig_eC (c := 64) (by omega))
                (evalHExpr_add
                  (evalHExpr_mul
                    (ig_eV ((hscJ dvI (by decide) (by decide) (by decide)).trans hI))
                    (ig_eV ((hscJ dvJobOutPtr (by decide) (by decide) (by decide)).trans hJob))
                    (by omega) htp_half)
                  (ig_eV hj) (by omega))
                (by omega) (by omega)) (by omega))
            (by dsimp only [hExprCost]; dsimp only [stepJ] at hremJ; linarith only [hremJ])
        dsimp only [hExprCost] at hrj1
        obtain ⟨wj2, omj2, rj2, ej2, hrj2, hrow_ok, frj2⟩ :=
          ig_fillInitWidths_row (R := R) (A := A) (u := u) (Dc := Dc)
            hw (le_trans h300 (Nat.le_add_right _ _)) (by omega)
            omJ rj1 hwj1_lt hvj1
            ((frj1 dvTmpD (by decide) (by decide)).trans
              ((hscJ dvTmpD (by decide) (by decide) (by decide)).trans hTD))
            ((frj1 dvB0 (by decide) (by decide)).trans
              ((hscJ dvB0 (by decide) (by decide) (by decide)).trans hB0))
            (by dsimp only [stepJ] at hremJ; linarith only [hremJ, hrj1])
        have hkE : ∀ x, 32 ≤ x → x ∉ [dvE, dvEBnd, dvTmpC] →
            (x < rowBase ∨ rowBase + 64 ≤ x) → wj2 x = wJ x := fun x hx hn hr =>
          (frj2 x hx (ig_not_mem_sub hn) hr).trans (frj1 x hx (fun h => hn (by simp [h])))
        have h2_j : wj2 dvJ = wJ dvJ :=
          hkE dvJ (by decide) (by decide)
            (Or.inl (ig_lt300 (le_trans h300 (Nat.le_add_right _ _))))
        have h2_jb : wj2 dvJBnd = wJ dvJBnd :=
          hkE dvJBnd (by decide) (by decide)
            (Or.inl (ig_lt300 (le_trans h300 (Nat.le_add_right _ _))))
        refine ⟨wj2, omj2, rj2, hMemStmt_seq_eq (by omega) hwmJ ej1 ej2,
          Nat.sub_le_iff_le_add.mpr (by dsimp only [stepJ]; linarith only [hrj1, hrj2]),
          h2_j, h2_jb, by omega,
          by rw [Function.update_of_ne (by decide), h2_jb, hb],
          by rw [Function.update_self, hj]; omega,
          fun ig h hh => ?_, fun x hx hn hr => ?_⟩
        · rw [Function.update_of_ne (by exact ig_ne300 (by omega))]
          by_cases hig : ig.val = j
          · rw [hig, show widthsP + (i * tpEH + j) * 64 + h.val = rowBase + h.val by
              dsimp only [rowBase]; ring]
            exact hrow_ok h
          · rw [hkE _ (by omega) (ig_not_mem (B := 300) (by decide) (by omega))
              (Or.inl (by dsimp only [rowBase]; have := h.isLt; omega))]
            exact hok ig h (by omega)
        · rw [Function.update_of_ne (fun h => hn (by simp [h]))]
          exact (hkE x hx (ig_not_mem_sub hn) (by dsimp only [rowBase]; omega)).trans
            (hfr x hx hn hr))
      (by rw [Nat.sub_zero]; dsimp only [hExprCost]; linarith only [hrem, hmul_j])
  have hr' := Nat.sub_le_iff_le_add.mp hr
  rw [Nat.sub_zero] at hr'
  dsimp only [hExprCost] at hr'
  exact ⟨wm', om', rem', hev, by linarith only [hr', hmul_j],
    fun ig h => hIF.2.2.2.1 ig h (by have := ig.isLt; omega), hIF.2.2.2.2⟩

lemma evalMemStmt_hFillInitWidths {w R A u n eBeta eHigh eu L : ℕ}
    {Dc : ℕ → ℕ} (hw : 12 ≤ w) (hL : 1 ≤ L) (h2Lw : 2 ^ L < 2 ^ (w - 1))
    (hE : eBeta + eHigh + eu = L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) {hp0 widthsP : ℕ} {wm om : ℕ → ℕ} {rem : ℕ}
    (hCI : CircuitInfoMemOK (eBeta := eBeta) (eHigh := eHigh) hL hfit C hp0 wm)
    (h300 : 300 ≤ hp0) (hCI_lt : wm dvTermSPtr + 2 * (n + 3 * C.numGates + 2) ≤ widthsP)
    (hWdEnd : widthsP + 64 * (2 * (n + 3 * C.numGates + 2) * 2 ^ eHigh) < 2 ^ (w - 1))
    (hwm : ∀ a, wm a < 2 ^ w)
    (hHp : wm dvHeap = widthsP) (hB0 : wm dvB0 = 2 ^ eBeta)
    (hNX : wm dvCurNX = 2 * (n + 3 * C.numGates + 2))
    (hNP : wm dvCurNumPos = 2 * (n + 3 * C.numGates + 2) * 2 ^ eHigh)
    (hrem : fillInitWidthsCost n C.numGates (2 ^ eHigh) w ≤ rem) :
    let cf := pairedInitCanonCfgWith eBeta eHigh eu w A L hL hfit C
    let widthsEnd := widthsP + 64 * (cf.nX * 2 ^ eHigh)
    ∃ wm' rem',
      evalMemStmt w R A u Dc hFillInitWidths wm om rem = some (wm', om, rem') ∧
      rem - fillInitWidthsCost n C.numGates (2 ^ eHigh) w ≤ rem' ∧
      wm' dvCurWidths = widthsP ∧ wm' dvHeap = widthsEnd ∧
      (∀ (ix : Fin cf.nX) (ig : Fin (2 ^ eHigh)) (h : Fin 64),
        let posIdx := ix.val * 2 ^ eHigh + ig.val
        let g := (finVecEquiv eHigh).symm ig
        wm' (widthsP + posIdx * 64 + h.val) =
          pairedInitWidthsWith eBeta eHigh eu w A L hL hfit C ((cf.eX ix, h), g)) ∧
      (∀ x, 32 ≤ x →
        x ∉ [dvCurWidths, dvHeap, dvI, dvIBnd, dvJ, dvJBnd, dvE, dvEBnd, dvTmpC, dvTmpD] →
        (x < widthsP ∨ widthsEnd ≤ x) → wm' x = wm x) := by
  intro cf widthsEnd
  dsimp only [fillInitWidthsCost] at hrem ⊢
  have h2_12 : 4096 ≤ 2 ^ w := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hpow : 2 ^ (w - 1) * 2 = 2 ^ w := by rw [← Nat.pow_succ]; congr 1; omega
  have hwu0 := hCI.hpLo_le; have hwp := hCI.wuCnt_ptr; have hap := hCI.arc_ptr
  have hw300 : 300 ≤ widthsP := by omega
  set numSites := n + 3 * C.numGates + 2
  set nX := 2 * numSites
  set tpEH := 2 ^ eHigh
  have hcf_nX : cf.nX = nX := Nat.mul_comm _ _
  have hWdEnd_eq : widthsEnd = widthsP + 64 * (nX * tpEH) := by
    dsimp only [widthsEnd, tpEH]; rw [hcf_nX]
  have h2_eh : tpEH < 2 ^ (w - 1) :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) h2Lw
  have htp_pos : 1 ≤ tpEH := Nat.one_le_two_pow
  have hnx_le_np : nX ≤ nX * tpEH := Nat.le_mul_of_pos_right nX htp_pos
  have hWdEnd' : widthsP + 64 * (nX * tpEH) < 2 ^ (w - 1) := hWdEnd
  have hrem_lo : 600 * w + 1000 ≤ rem := by
    rw [Nat.add_assoc] at hrem; exact le_trans (Nat.le_add_left _ _) hrem
  obtain ⟨w1, r1, e1, hr1, hw1_lt, hv1, fr1⟩ :=
    ig_assign R A u Dc (by omega) h2_12 dvCurWidths om rem hwm (ig_eV hHp)
      (by dsimp only [hExprCost]; linarith only [hrem_lo])
  dsimp only [hExprCost] at hr1
  obtain ⟨w2, r2, e2, hr2, hw2_lt, hv2, fr2⟩ :=
    ig_assign R A u Dc (by omega) h2_12 dvHeap om r1 hw1_lt
      (evalHExpr_add (ig_eV ((fr1 dvHeap (by decide) (by decide)).trans hHp))
        (evalHExpr_mul (ig_eC (c := 64) (by omega))
          (ig_eV ((fr1 dvCurNumPos (by decide) (by decide)).trans hNP))
          (by omega) (by omega)) (by omega))
      (by dsimp only [hExprCost]; linarith only [hrem_lo, hr1])
  dsimp only [hExprCost] at hr2
  have hk2 : ∀ x, 32 ≤ x → x ∉ [dvCurWidths, dvHeap] → w2 x = wm x := fun x hx hn =>
    (fr2 x hx (fun h => hn (by simp [h]))).trans (fr1 x hx (fun h => hn (by simp [h])))
  have h2_cw : w2 dvCurWidths = widthsP := (fr2 dvCurWidths (by decide) (by decide)).trans hv1
  have h2_nx : w2 dvCurNX = nX := (hk2 dvCurNX (by decide) (by decide)).trans hNX
  let stepI := tpEH * (64 * 500 + 800 * w + 1500) + 500 * w + 1200
  have hmul_i : nX * (stepI + 174) ≤
      numSites * 2 * (tpEH * (64 * 500 + 800 * w + 1500) + 500 * w + 1500) := by
    rw [show nX = numSites * 2 from Nat.mul_comm _ _]
    exact Nat.mul_le_mul_left _ (by dsimp only [stepI]; linarith only [])
  have hmul_i' : nX * (stepI + 174) ≤
      numSites * 2 * (2 ^ eHigh * (64 * 500 + 800 * w + 1500) + 500 * w + 1500) := hmul_i
  let loopExclW : List ℕ := [dvI, dvIBnd, dvJ, dvJBnd, dvE, dvEBnd, dvTmpC, dvTmpD]
  let iBody : MemStmt := mSeqList [
    hIfZero (eMod (eV dvI) (eC 2))
      (hAssign dvTmpD (eLoad (eAdd (eV dvTermSPtr) (eDiv (eV dvI) (eC 2)))))
      (hAssign dvTmpD (eC 0)),
    hForRange dvJ dvJBnd (eC 0) (eV dvJobOutPtr) (mSeqList [
      hAssign dvTmpC (eAdd (eV dvCurWidths) (eMul (eC 64)
        (eAdd (eMul (eV dvI) (eV dvJobOutPtr)) (eV dvJ)))),
      hForRange dvE dvEBnd (eC 0) (eC 64) (
        hIfZero (eUlt (eV dvE) (eV dvTmpD))
          (hStore (eAdd (eV dvTmpC) (eV dvE)) (eC 0))
          (hStore (eAdd (eV dvTmpC) (eV dvE)) (eV dvB0))) ]) ]
  let InvI : ℕ → (ℕ → ℕ) → Prop := fun m w' =>
    m ≤ nX ∧ w' dvIBnd = nX ∧ w' dvI = nX - m ∧
    (∀ (ix : Fin cf.nX) (ig : Fin tpEH) (h : Fin 64), ix.val < nX - m →
      w' (widthsP + (ix.val * tpEH + ig.val) * 64 + h.val) =
        pairedInitWidthsWith eBeta eHigh eu w A L hL hfit C
          ((cf.eX ix, h), (finVecEquiv eHigh).symm ig)) ∧
    (∀ x, 32 ≤ x → x ∉ loopExclW → (x < widthsP ∨ widthsEnd ≤ x) → w' x = w2 x)
  obtain ⟨w3, om3, r3, e3, hr3, hIF⟩ :=
    evalMemStmt_hForRange_run (R := R) (A := A) (u := u) (Dc := Dc)
      (by omega) dvI dvIBnd (ig_dv h2_12) (ig_dv h2_12) (by decide)
      (eC 0) (eV dvCurNX) iBody stepI (by decide) (by decide) trivial (ig_dv h2_12)
      w2 om r2 0 nX hw2_lt trivial (ig_eC (c := 0) (by omega))
      (fun wm1 hfr1 => ⟨trivial, ig_eV ((hfr1 dvCurNX (by decide) (by decide)).trans h2_nx)⟩)
      (Nat.zero_le _) (by omega) InvI
      (fun m w1' w2' heq ⟨hm, hb, hi, hok, hfr⟩ =>
        ⟨hm, (heq _ (by decide)).symm.trans hb, (heq _ (by decide)).symm.trans hi,
         fun ix ig h hh => (heq _ (by omega)).symm.trans (hok ix ig h hh),
         fun x hx hn hg => (heq x hx).symm.trans (hfr x hx hn hg)⟩)
      (fun w2' heq2 => ⟨by omega,
        by rw [heq2 dvIBnd (by decide), Function.update_self],
        by rw [heq2 dvI (by decide), Function.update_of_ne (by decide), Function.update_self]
           omega,
        fun _ _ _ hh => by omega,
        fun x hx hn _ => by
          rw [heq2 x hx, Function.update_of_ne (fun h => hn (by simp [loopExclW, h])),
            Function.update_of_ne (fun h => hn (by simp [loopExclW, h]))]⟩)
      (fun m w' ⟨_, hb, hi, _⟩ => ⟨hb, hi, fun h0 => by omega⟩)
      (fun m w' om' rem' hm ⟨hmle, hb, hi, hok, hfr⟩ hwm' hrem' => by
        set i := nX - m
        have hi_lt : i < nX := by omega
        have hsi_lt : i / 2 < numSites := by omega
        set siteF : Fin numSites := ⟨i / 2, hsi_lt⟩
        set sideF : Fin 2 := ⟨i % 2, Nat.mod_lt _ (by decide)⟩
        set dOut := (baseArcOutList (eBeta := eBeta) (eHigh := eHigh) hL hfit C
          (siteFinEquiv n C.numGates siteF)).length
        have hsc' : ∀ x, 32 ≤ x → x < 300 → x ∉ loopExclW → w' x = w2 x :=
          fun x h1 h2 hn => hfr x h1 hn (Or.inl (by omega))
        have hrem'_lo : 500 * w + 1200 ≤ rem' := by
          dsimp only [stepI] at hrem'; rw [Nat.add_assoc] at hrem'
          exact le_trans (Nat.le_add_left _ _) hrem'
        let sLd := hAssign dvTmpD (eLoad (eAdd (eV dvTermSPtr) (eDiv (eV dvI) (eC 2))))
        obtain ⟨wt, rt, et, hrt, hwt_lt, frt⟩ :=
          ig_ifZero R A u Dc (by omega) h2_12 sLd (hAssign dvTmpD (eC 0)) om' rem' hwm'
            (evalHExpr_mod (ig_eV hi) (ig_eC (c := 2) (by omega)) (by omega) (by decide)
              (by omega))
            (by dsimp only [hExprCost]; linarith only [hrem'_lo])
        dsimp only [hExprCost] at hrt
        obtain ⟨wa, ra, ea, hra, hwa_lt, hva_td, fra⟩ : ∃ wa ra,
            evalMemStmt w R A u Dc (hIfZero (eMod (eV dvI) (eC 2)) sLd (hAssign dvTmpD (eC 0)))
              w' om' rem' = some (wa, om', ra) ∧
            rem' ≤ ra + (500 * w + 1000) ∧
            (∀ a, wa a < 2 ^ w) ∧
            wa dvTmpD = (if i % 2 = 0 then dOut else 0) ∧
            (∀ x, 32 ≤ x → x ≠ dvTmpD → wa x = w' x) := by
          by_cases hm2 : i % 2 = 0
          · rw [if_pos hm2] at et ⊢
            have ht_tsp : wt dvTermSPtr = wm dvTermSPtr :=
              (frt dvTermSPtr (by decide)).trans
                ((hsc' dvTermSPtr (by decide) (by decide) (by decide)).trans
                  (hk2 dvTermSPtr (by decide) (by decide)))
            have hmem_d : wt (wm dvTermSPtr + i / 2) = dOut :=
              (frt _ (by omega)).trans
                ((hfr _ (by omega) (ig_not_mem (B := 300) (by decide) (by omega))
                  (Or.inl (by omega))).trans
                  ((hk2 _ (by omega) (ig_not_mem (B := 300) (by decide) (by omega))).trans
                    (hCI.siteDOut_eq siteF)))
            obtain ⟨wb, rb, eb, hrb, hwb_lt, hvb, frb⟩ :=
              ig_assign_load R A u Dc (by omega) h2_12 dvTmpD om' rt hwt_lt
                (evalHExpr_add (ig_eV ht_tsp)
                  (evalHExpr_div (ig_eV ((frt dvI (by decide)).trans hi))
                    (ig_eC (c := 2) (by omega)) (by omega) (by decide) (by omega)) (by omega))
                (by omega) hmem_d
                (by dsimp only [hExprCost]; linarith only [hrem'_lo, hrt])
            dsimp only [hExprCost] at hrb
            exact ⟨wb, rb, et.trans eb, by linarith only [hrt, hrb], hwb_lt, hvb,
              fun x hx hn => (frb x hx hn).trans (frt x hx)⟩
          · rw [if_neg hm2] at et ⊢
            obtain ⟨wb, rb, eb, hrb, hwb_lt, hvb, frb⟩ :=
              ig_assign R A u Dc (by omega) h2_12 dvTmpD om' rt hwt_lt (ig_eC (c := 0) (by omega))
                (by dsimp only [hExprCost]; linarith only [hrem'_lo, hrt])
            dsimp only [hExprCost] at hrb
            exact ⟨wb, rb, et.trans eb, by linarith only [hrt, hrb], hwb_lt, hvb,
              fun x hx hn => (frb x hx hn).trans (frt x hx)⟩
        obtain ⟨wb, omb, rb, eb, hrb, hix_ok, frb⟩ :=
          ig_fillInitWidths_ix (R := R) (A := A) (u := u) (Dc := Dc)
            hw hw300 hi_lt h2_eh hWdEnd' om' ra hwa_lt
            ((fra dvCurWidths (by decide) (by decide)).trans
              ((hsc' dvCurWidths (by decide) (by decide) (by decide)).trans h2_cw))
            ((fra dvJobOutPtr (by decide) (by decide)).trans
              ((hsc' dvJobOutPtr (by decide) (by decide) (by decide)).trans
                ((hk2 dvJobOutPtr (by decide) (by decide)).trans hCI.twoPowEHigh_eq)))
            ((fra dvI (by decide) (by decide)).trans hi) hva_td
            ((fra dvB0 (by decide) (by decide)).trans
              ((hsc' dvB0 (by decide) (by decide) (by decide)).trans
                ((hk2 dvB0 (by decide) (by decide)).trans hB0)))
            (by dsimp only [stepI] at hrem'; linarith only [hrem', hra])
        have hb_i : wb dvI = w' dvI :=
          (frb dvI (by decide) (by decide)
            (Or.inl (ig_lt300 (le_trans hw300 (Nat.le_add_right _ _))))).trans
            (fra dvI (by decide) (by decide))
        have hb_ib : wb dvIBnd = w' dvIBnd :=
          (frb dvIBnd (by decide) (by decide)
            (Or.inl (ig_lt300 (le_trans hw300 (Nat.le_add_right _ _))))).trans
            (fra dvIBnd (by decide) (by decide))
        refine ⟨wb, omb, rb, hMemStmt_seq_eq (by omega) hwm' ea eb,
          Nat.sub_le_iff_le_add.mpr (by dsimp only [stepI]; linarith only [hra, hrb]),
          hb_i, hb_ib, by omega,
          by rw [Function.update_of_ne (by decide), hb_ib, hb],
          by rw [Function.update_self, hi]; omega,
          fun ix ig h hh => ?_, fun x hx hn hg => ?_⟩
        · rw [Function.update_of_ne (by exact ig_ne300 (by omega))]
          by_cases hxi : ix.val = i
          · rw [hxi, hix_ok ig h]
            have hxe : cf.eX ix = (siteFinEquiv n C.numGates siteF, sideF) := by
              have hix_eq : ix = ⟨i, by rw [hcf_nX]; exact hi_lt⟩ := Fin.ext hxi
              rw [hix_eq]; rfl
            rw [hxe]
            have hout := pairedInitWidthsWith_out_val (eBeta := eBeta) (eHigh := eHigh) hL hfit C
              (siteFinEquiv n C.numGates siteF) sideF ((finVecEquiv eHigh).symm ig) h
            dsimp only at hout
            change _ = pairedInitWidthsWith eBeta eHigh eu w A L hL hfit C
              ((pairedInitGraphWith eBeta eHigh eu w A L hL hfit C).outArc
                ((siteFinEquiv n C.numGates siteF, sideF), (finVecEquiv eHigh).symm ig) h)
            rw [hout]
            by_cases hm2 : i % 2 = 0
            · have hs0 : sideF = 0 := Fin.ext hm2
              simp [hm2, hs0, dOut]
            · have hs0 : sideF ≠ 0 := fun heq => hm2 (congrArg Fin.val heq)
              simp [hm2, hs0]
          · have hlt_i : ix.val < i := by omega
            have hmul : (ix.val + 1) * tpEH ≤ i * tpEH := Nat.mul_le_mul_right tpEH hlt_i
            rw [Nat.succ_mul] at hmul
            rw [frb _ (by omega) (ig_not_mem (B := 300) (by decide) (by omega))
                (Or.inl (by have := ig.isLt; have := h.isLt; omega)),
              fra _ (by omega) (by exact ig_ne300 (by omega))]
            exact hok ix ig h hlt_i
        · rw [Function.update_of_ne (fun h => hn (by simp [loopExclW, h]))]
          have hi1 : (i + 1) * tpEH ≤ nX * tpEH := Nat.mul_le_mul_right tpEH hi_lt
          exact (frb x hx (ig_not_mem_sub hn) (by rw [hWdEnd_eq] at hg; omega)).trans
            ((fra x hx (fun h => hn (by simp [loopExclW, h]))).trans (hfr x hx hn hg)))
      (by rw [Nat.sub_zero]; dsimp only [hExprCost]; linarith only [hrem, hr1, hr2, hmul_i])
  have hom3 : om3 = om := evalMemStmt_hForRange_om_eq (by omega) ig_widthsIBody_nso e3
  subst om3
  have hr3' := Nat.sub_le_iff_le_add.mp hr3
  rw [Nat.sub_zero] at hr3'
  dsimp only [hExprCost] at hr3'
  have h3_sc : ∀ x, 32 ≤ x → x < 300 → x ∉ loopExclW → w3 x = w2 x :=
    fun x h1 h2 hn => hIF.2.2.2.2 x h1 hn (Or.inl (by omega))
  exact ⟨w3, r3,
    hMemStmt_seq_eq (by omega) hwm e1 (hMemStmt_seq_eq (by omega) hw1_lt e2 e3),
    Nat.sub_le_iff_le_add.mpr (by linarith only [hr1, hr2, hr3', hmul_i']),
    (h3_sc dvCurWidths (by decide) (by decide) (by decide)).trans h2_cw,
    (h3_sc dvHeap (by decide) (by decide) (by decide)).trans (hv2.trans hWdEnd_eq.symm),
    fun ix ig h => hIF.2.2.2.1 ix ig h
      (by rw [Nat.sub_zero]; exact lt_of_lt_of_eq ix.isLt hcf_nX),
    fun x hx hn hg => (hIF.2.2.2.2 x hx (ig_not_mem_sub hn) hg).trans
      (hk2 x hx (ig_not_mem_sub hn))⟩

end MemStmtDiag

end Superlinear.CompressionBridge
