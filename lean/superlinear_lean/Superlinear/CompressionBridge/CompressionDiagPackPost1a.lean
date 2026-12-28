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
public import Superlinear.CompressionBridge.CompressionDiagPackColor

/-!
# Compression-to-Diag `canonPack` Post-Substitution Builders (Part 1a)

Shared `MemStmt` micro-lemmas, plus builders and soundness proofs for:
1. `hBuildPackLayout`: computes `canonChooseLayout` from `FGMem` of `canonPackS5` via
   `canonSurvScoreNat` and stores `0`/`1` into `dvLayoutL`.
2. `hBuildPackSt7Params`: builds `zOutHdrPtr`, `zInHdrPtr`, `zArcInPtr`, and padding lists for
   `hBuildPadZero` on `canonPackSt7`.

`hBuildPackSt6Params` lives in `CompressionDiagPackPost1.lean`, which re-exports this module.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

section MemStmtDiag

/-! ### §0: Shared Micro-Lemmas for `AllSlotsLt`, `maxConst`, `NoStoreOut`, and Execution -/

/-- Boolean check that every variable slot of an `HExpr` lies in `[32, 300)`. -/
def packPost1_varsInB : HExpr → Bool
  | .const _ => true
  | .var s => decide (32 ≤ s ∧ s < 300)
  | .bin _ e1 e2 => packPost1_varsInB e1 && packPost1_varsInB e2
  | .load e => packPost1_varsInB e
  | .descr e => packPost1_varsInB e

lemma packPost1_vi {w : ℕ} (h300 : 300 ≤ 2 ^ w) :
    ∀ {e : HExpr}, packPost1_varsInB e = true → e.VarsIn 32 (2 ^ w)
  | .const _, _ => trivial
  | .var _, h => by
    simp only [packPost1_varsInB, decide_eq_true_eq] at h
    exact ⟨h.1, lt_of_lt_of_le h.2 h300⟩
  | .bin _ _ _, h => by
    simp only [packPost1_varsInB, Bool.and_eq_true] at h
    exact ⟨packPost1_vi h300 h.1, packPost1_vi h300 h.2⟩
  | .load e, h => packPost1_vi (e := e) h300 h
  | .descr e, h => packPost1_vi (e := e) h300 h

lemma packPost1_assign_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w)
    {dst : ℕ} {e : HExpr} (hd : dst < 300) (hsp : e.depth ≤ 32) (hv : packPost1_varsInB e = true) :
    (hAssign dst e).AllSlotsLt (2 ^ w) :=
  hAssign_allSlotsLt w dst e (lt_of_lt_of_le hd h300) h32 hsp (packPost1_vi h300 hv)

lemma packPost1_store_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w)
    {a v : HExpr} (h1 : a.depth ≤ 32) (h2 : 1 + v.depth ≤ 32)
    (hva : packPost1_varsInB a = true) (hvv : packPost1_varsInB v = true) :
    (hStore a v).AllSlotsLt (2 ^ w) :=
  hStore_allSlotsLt w a v h32 h1 h2 (packPost1_vi h300 hva) (packPost1_vi h300 hvv)

lemma packPost1_for_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w)
    {idx bnd : ℕ} {lo hi : HExpr} {body : MemStmt}
    (hi1 : 32 ≤ idx ∧ idx < 300) (hb : bnd < 300)
    (dlo : lo.depth ≤ 32) (dhi : hi.depth ≤ 32)
    (vlo : packPost1_varsInB lo = true) (vhi : packPost1_varsInB hi = true)
    (hB : body.AllSlotsLt (2 ^ w)) :
    (hForRange idx bnd lo hi body).AllSlotsLt (2 ^ w) :=
  hForRange_allSlotsLt w idx bnd lo hi body h32 ⟨hi1.1, lt_of_lt_of_le hi1.2 h300⟩
    (lt_of_lt_of_le hb h300) dlo dhi (packPost1_vi h300 vlo) (packPost1_vi h300 vhi) hB

lemma packPost1_if_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w)
    {e : HExpr} {s1 s2 : MemStmt} (de : e.depth ≤ 32) (ve : packPost1_varsInB e = true)
    (h1 : s1.AllSlotsLt (2 ^ w)) (h2 : s2.AllSlotsLt (2 ^ w)) :
    (hIfZero e s1 s2).AllSlotsLt (2 ^ w) :=
  hIfZero_allSlotsLt w e s1 s2 h32 de (packPost1_vi h300 ve) h1 h2

lemma packPost1_seq_slt {B : ℕ} {s1 s2 : MemStmt}
    (h1 : s1.AllSlotsLt B) (h2 : s2.AllSlotsLt B) : (MemStmt.seq s1 s2).AllSlotsLt B :=
  ⟨h1, h2⟩

lemma packPost1_nop_slt {B : ℕ} : (MemStmt.nop).AllSlotsLt B := trivial

lemma packPost1_assign_mc {Bnd K dst : ℕ} {e : HExpr} (hK : K < Bnd) (he : e.maxConst ≤ K) :
    (hAssign dst e).maxConst < Bnd := by
  rw [hAssign_maxConst]; exact lt_of_le_of_lt he hK

lemma packPost1_assign_mc_lt {Bnd dst : ℕ} {e : HExpr} (he : e.maxConst < Bnd) :
    (hAssign dst e).maxConst < Bnd := by
  rw [hAssign_maxConst]; exact he

lemma packPost1_store_mc {Bnd K : ℕ} {a v : HExpr} (hK : K < Bnd)
    (ha : a.maxConst ≤ K) (hv : v.maxConst ≤ K) : (hStore a v).maxConst < Bnd := by
  rw [hStore_maxConst]; exact max_lt (lt_of_le_of_lt ha hK) (lt_of_le_of_lt hv hK)

lemma packPost1_for_mc_lt {Bnd idx bnd : ℕ} {lo hi : HExpr} {body : MemStmt}
    (h1 : 1 < Bnd) (hlo : lo.maxConst < Bnd) (hhi : hi.maxConst < Bnd)
    (hB : body.maxConst < Bnd) : (hForRange idx bnd lo hi body).maxConst < Bnd := by
  rw [hForRange_maxConst]
  exact max_lt hlo (max_lt hhi (max_lt h1 hB))

lemma packPost1_if_mc {Bnd K : ℕ} {e : HExpr} {s1 s2 : MemStmt} (hK : K < Bnd)
    (he : e.maxConst ≤ K) (h1 : s1.maxConst < Bnd) (h2 : s2.maxConst < Bnd) :
    (hIfZero e s1 s2).maxConst < Bnd := by
  rw [hIfZero_maxConst]; exact max_lt (lt_of_le_of_lt he hK) (max_lt h1 h2)

lemma packPost1_seq_mc {Bnd : ℕ} {s1 s2 : MemStmt}
    (h1 : s1.maxConst < Bnd) (h2 : s2.maxConst < Bnd) : (MemStmt.seq s1 s2).maxConst < Bnd :=
  max_lt h1 h2

lemma packPost1_nop_mc {Bnd : ℕ} (h0 : 0 < Bnd) : (MemStmt.nop).maxConst < Bnd := h0

lemma packPost1_seq_nso {s1 s2 : MemStmt}
    (h1 : s1.NoStoreOut = true) (h2 : s2.NoStoreOut = true) :
    (MemStmt.seq s1 s2).NoStoreOut = true := by
  simp [MemStmt.NoStoreOut, h1, h2]

lemma packPost1_512 {w : ℕ} (hw : 9 ≤ w) : 512 ≤ 2 ^ w :=
  le_trans (by decide : 512 ≤ 2 ^ 9) (Nat.pow_le_pow_right (by decide) hw)

lemma packPost1_256_half {w : ℕ} (hw : 9 ≤ w) : 256 ≤ 2 ^ (w - 1) :=
  le_trans (by decide : 256 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega))

lemma packPost1_two_pow_eq {w : ℕ} (hw : 9 ≤ w) : 2 ^ w = 2 * 2 ^ (w - 1) := by
  calc 2 ^ w = 2 ^ ((w - 1) + 1) := by congr 1; omega
    _ = 2 * 2 ^ (w - 1) := pow_succ' 2 (w - 1)

lemma packPost1_not_mem_300 {l : List ℕ} (hl : ∀ y ∈ l, y < 300) {x : ℕ} (hx : 300 ≤ x) :
    x ∉ l := fun h => Nat.not_lt_of_ge hx (hl x h)

lemma packPost1_not_mem_sub {l1 l2 : List ℕ} (hsub : ∀ y ∈ l1, y ∈ l2) {x : ℕ}
    (hx : x ∉ l2) : x ∉ l1 := fun h => hx (hsub x h)

lemma packPost1_ne_of_not_mem {l : List ℕ} {d x : ℕ} (hd : d ∈ l) (hx : x ∉ l) : x ≠ d :=
  fun h => hx (h ▸ hd)

lemma packPost1_ne_300 {s x : ℕ} (hs : s < 300) (hx : 300 ≤ x) : s ≠ x :=
  Nat.ne_of_lt (lt_of_lt_of_le hs hx)

lemma packPost1_ne_300' {s x : ℕ} (hs : s < 300) (hx : 300 ≤ x) : x ≠ s :=
  Nat.ne_of_gt (lt_of_lt_of_le hs hx)

lemma packPost1_ge32 {x : ℕ} (hx : 300 ≤ x) : 32 ≤ x := le_trans (by decide) hx

lemma packPost1_rem_step {r0 r1 a b : ℕ} (h0 : a + b ≤ r0) (h1 : r0 - a ≤ r1) : b ≤ r1 := by
  omega

lemma packPost1_rem_trans {r0 r1 r2 a b : ℕ} (h1 : r0 - a ≤ r1) (h2 : r1 - b ≤ r2) :
    r0 - (a + b) ≤ r2 := by omega

lemma packPost1_rem_mono {r0 r1 a b : ℕ} (h : r0 - a ≤ r1) (hab : a ≤ b) : r0 - b ≤ r1 := by
  omega

lemma packPost1_lin_le (w : ℕ) {a1 b1 a2 b2 : ℕ} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    a1 * w + b1 ≤ a2 * w + b2 :=
  Nat.add_le_add (Nat.mul_le_mul_right w ha) hb

lemma packPost1_succ_mul_le {a A B : ℕ} (ha : a < A) : a * B + B ≤ A * B := by
  rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right B ha

lemma packPost1_ev_var {w R A : ℕ} {Dc wm : ℕ → ℕ} {s v : ℕ} (h : wm s = v) :
    evalHExpr w R A Dc wm (eV s) = some v := by
  rw [← h]; exact evalHExpr_var s

lemma packPost1_a_c {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (dst c rem : ℕ) (hwm : ∀ a, wm a < 2 ^ w) (hc : c < 2 ^ w) (hrem : 50 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eC c)) wm om rem = some (wm', om, rem') ∧
      rem - 50 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = c ∧
      (∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ := hDoAssign (dst := dst) (e := eC c)
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem)
    (by omega) (by simp [HExpr.depth]) trivial hwm trivial (evalHExpr_const hc)
    (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, hw', hv, hf⟩

lemma packPost1_a_v {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s rem : ℕ) {v : ℕ} (hs : 32 ≤ s ∧ s < 300) (hwm : ∀ a, wm a < 2 ^ w)
    (hv0 : wm s = v) (hrem : 50 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eV s)) wm om rem = some (wm', om, rem') ∧
      rem - 50 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = v ∧
      (∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have h512 := packPost1_512 hw
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ := hDoAssign (dst := dst) (e := eV s)
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem)
    (by omega) (by simp [HExpr.depth]) ⟨hs.1, by omega⟩ hwm trivial (packPost1_ev_var hv0)
    (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, hw', hv, hf⟩

lemma packPost1_a_add_c {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s c rem : ℕ) {a : ℕ} (hs : 32 ≤ s ∧ s < 300) (hwm : ∀ x, wm x < 2 ^ w)
    (ha : wm s = a) (hlt : a + c < 2 ^ w) (hrem : 120 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eAdd (eV s) (eC c))) wm om rem =
        some (wm', om, rem') ∧
      rem - 120 ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧ wm' dst = a + c ∧
      (∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have h512 := packPost1_512 hw
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ := hDoAssign (dst := dst) (e := eAdd (eV s) (eC c))
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem)
    (by omega) (by simp [HExpr.depth]) ⟨⟨hs.1, by omega⟩, trivial⟩ hwm ⟨trivial, trivial⟩
    (evalHExpr_add (packPost1_ev_var ha) (evalHExpr_const (by omega)) hlt)
    (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, hw', hv, hf⟩

lemma packPost1_a_add_v {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s1 s2 rem : ℕ) {a b : ℕ} (hs1 : 32 ≤ s1 ∧ s1 < 300) (hs2 : 32 ≤ s2 ∧ s2 < 300)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s1 = a) (hb : wm s2 = b) (hlt : a + b < 2 ^ w)
    (hrem : 120 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eAdd (eV s1) (eV s2))) wm om rem =
        some (wm', om, rem') ∧
      rem - 120 ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧ wm' dst = a + b ∧
      (∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have h512 := packPost1_512 hw
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ := hDoAssign (dst := dst) (e := eAdd (eV s1) (eV s2))
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem)
    (by omega) (by simp [HExpr.depth]) ⟨⟨hs1.1, by omega⟩, ⟨hs2.1, by omega⟩⟩ hwm
    ⟨trivial, trivial⟩ (evalHExpr_add (packPost1_ev_var ha) (packPost1_ev_var hb) hlt)
    (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, hw', hv, hf⟩

lemma packPost1_a_sub_c {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s c rem : ℕ) {a : ℕ} (hs : 32 ≤ s ∧ s < 300) (hwm : ∀ x, wm x < 2 ^ w)
    (ha : wm s = a) (hle : c ≤ a) (hrem : 120 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eSub (eV s) (eC c))) wm om rem =
        some (wm', om, rem') ∧
      rem - 120 ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧ wm' dst = a - c ∧
      (∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have h512 := packPost1_512 hw
  have ha_w : a < 2 ^ w := ha ▸ hwm s
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ := hDoAssign (dst := dst) (e := eSub (eV s) (eC c))
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem)
    (by omega) (by simp [HExpr.depth]) ⟨⟨hs.1, by omega⟩, trivial⟩ hwm ⟨trivial, trivial⟩
    (evalHExpr_sub (packPost1_ev_var ha) (evalHExpr_const (by omega)) ha_w (by omega) hle)
    (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, hw', hv, hf⟩

lemma packPost1_a_sub_v {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s1 s2 rem : ℕ) {a b : ℕ} (hs1 : 32 ≤ s1 ∧ s1 < 300) (hs2 : 32 ≤ s2 ∧ s2 < 300)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s1 = a) (hb : wm s2 = b) (hle : b ≤ a)
    (hrem : 120 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eSub (eV s1) (eV s2))) wm om rem =
        some (wm', om, rem') ∧
      rem - 120 ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧ wm' dst = a - b ∧
      (∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have h512 := packPost1_512 hw
  have ha_w : a < 2 ^ w := ha ▸ hwm s1
  have hb_w : b < 2 ^ w := hb ▸ hwm s2
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ := hDoAssign (dst := dst) (e := eSub (eV s1) (eV s2))
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem)
    (by omega) (by simp [HExpr.depth]) ⟨⟨hs1.1, by omega⟩, ⟨hs2.1, by omega⟩⟩ hwm
    ⟨trivial, trivial⟩ (evalHExpr_sub (packPost1_ev_var ha) (packPost1_ev_var hb) ha_w hb_w hle)
    (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, hw', hv, hf⟩

lemma packPost1_a_mul_c {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s c rem : ℕ) {a : ℕ} (hs : 32 ≤ s ∧ s < 300) (hwm : ∀ x, wm x < 2 ^ w)
    (ha : wm s = a) (hc_h : c < 2 ^ (w - 1)) (hlt : a * c < 2 ^ w)
    (hrem : 66 * w + 150 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eMul (eV s) (eC c))) wm om rem =
        some (wm', om, rem') ∧
      rem - (66 * w + 150) ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧ wm' dst = a * c ∧
      (∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have h512 := packPost1_512 hw
  have hpe := packPost1_two_pow_eq hw
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ := hDoAssign (dst := dst) (e := eMul (eV s) (eC c))
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem)
    (by omega) (by simp [HExpr.depth]) ⟨⟨hs.1, by omega⟩, trivial⟩ hwm ⟨trivial, trivial⟩
    (evalHExpr_mul (packPost1_ev_var ha) (evalHExpr_const (by omega)) hlt hc_h)
    (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, hw', hv, hf⟩

lemma packPost1_a_mul_v {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s1 s2 rem : ℕ) {a b : ℕ} (hs1 : 32 ≤ s1 ∧ s1 < 300) (hs2 : 32 ≤ s2 ∧ s2 < 300)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s1 = a) (hb : wm s2 = b)
    (hb_h : b < 2 ^ (w - 1)) (hlt : a * b < 2 ^ w) (hrem : 66 * w + 150 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eMul (eV s1) (eV s2))) wm om rem =
        some (wm', om, rem') ∧
      rem - (66 * w + 150) ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧ wm' dst = a * b ∧
      (∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have h512 := packPost1_512 hw
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ := hDoAssign (dst := dst) (e := eMul (eV s1) (eV s2))
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem)
    (by omega) (by simp [HExpr.depth]) ⟨⟨hs1.1, by omega⟩, ⟨hs2.1, by omega⟩⟩ hwm
    ⟨trivial, trivial⟩ (evalHExpr_mul (packPost1_ev_var ha) (packPost1_ev_var hb) hlt hb_h)
    (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, hw', hv, hf⟩

lemma packPost1_a_shl_c {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s c rem : ℕ) {a : ℕ} (hs : 32 ≤ s ∧ s < 300) (hwm : ∀ x, wm x < 2 ^ w)
    (ha : wm s = a) (hc : c < w) (hlt : a * 2 ^ c < 2 ^ w) (hrem : 120 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eShl (eV s) (eC c))) wm om rem =
        some (wm', om, rem') ∧
      rem - 120 ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧ wm' dst = a * 2 ^ c ∧
      (∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have h512 := packPost1_512 hw
  have hc_w : c < 2 ^ w := lt_trans hc Nat.lt_two_pow_self
  have hev : evalHExpr w R A Dc wm (eShl (eV s) (eC c)) = some (a * 2 ^ c) := by
    rw [evalHExpr_shl (packPost1_ev_var ha) (evalHExpr_const hc_w) hc, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt hlt]
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ := hDoAssign (dst := dst) (e := eShl (eV s) (eC c))
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem)
    (by omega) (by simp [HExpr.depth]) ⟨⟨hs.1, by omega⟩, trivial⟩ hwm ⟨trivial, trivial⟩
    hev (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, hw', hv, hf⟩

lemma packPost1_a_shl_v {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s1 s2 rem : ℕ) {a b : ℕ} (hs1 : 32 ≤ s1 ∧ s1 < 300) (hs2 : 32 ≤ s2 ∧ s2 < 300)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s1 = a) (hb : wm s2 = b)
    (hb_w : b < w) (hlt : a * 2 ^ b < 2 ^ w) (hrem : 120 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eShl (eV s1) (eV s2))) wm om rem =
        some (wm', om, rem') ∧
      rem - 120 ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧ wm' dst = a * 2 ^ b ∧
      (∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have h512 := packPost1_512 hw
  have hev : evalHExpr w R A Dc wm (eShl (eV s1) (eV s2)) = some (a * 2 ^ b) := by
    rw [evalHExpr_shl (packPost1_ev_var ha) (packPost1_ev_var hb) hb_w, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt hlt]
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ := hDoAssign (dst := dst) (e := eShl (eV s1) (eV s2))
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem)
    (by omega) (by simp [HExpr.depth]) ⟨⟨hs1.1, by omega⟩, ⟨hs2.1, by omega⟩⟩ hwm
    ⟨trivial, trivial⟩ hev (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, hw', hv, hf⟩

lemma packPost1_a_shr_c {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s c rem : ℕ) {a : ℕ} (hs : 32 ≤ s ∧ s < 300) (hwm : ∀ x, wm x < 2 ^ w)
    (ha : wm s = a) (hc : c < w) (hrem : 120 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eShr (eV s) (eC c))) wm om rem =
        some (wm', om, rem') ∧
      rem - 120 ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧ wm' dst = a >>> c ∧
      (∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have h512 := packPost1_512 hw
  have hc_w : c < 2 ^ w := lt_trans hc Nat.lt_two_pow_self
  have ha_w : a < 2 ^ w := ha ▸ hwm s
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ := hDoAssign (dst := dst) (e := eShr (eV s) (eC c))
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem)
    (by omega) (by simp [HExpr.depth]) ⟨⟨hs.1, by omega⟩, trivial⟩ hwm ⟨trivial, trivial⟩
    (evalHExpr_shr (packPost1_ev_var ha) (evalHExpr_const hc_w) hc ha_w)
    (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, hw', hv, hf⟩

lemma packPost1_a_and_c {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s c rem : ℕ) {a : ℕ} (hs : 32 ≤ s ∧ s < 300) (hwm : ∀ x, wm x < 2 ^ w)
    (ha : wm s = a) (hc : c < 2 ^ w) (hrem : 120 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eAnd (eV s) (eC c))) wm om rem =
        some (wm', om, rem') ∧
      rem - 120 ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧ wm' dst = a &&& c ∧
      (∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have h512 := packPost1_512 hw
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ := hDoAssign (dst := dst) (e := eAnd (eV s) (eC c))
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem)
    (by omega) (by simp [HExpr.depth]) ⟨⟨hs.1, by omega⟩, trivial⟩ hwm ⟨trivial, trivial⟩
    (evalHExpr_band (packPost1_ev_var ha) (evalHExpr_const hc))
    (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, hw', hv, hf⟩

lemma packPost1_a_and_v {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s1 s2 rem : ℕ) {a b : ℕ} (hs1 : 32 ≤ s1 ∧ s1 < 300) (hs2 : 32 ≤ s2 ∧ s2 < 300)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s1 = a) (hb : wm s2 = b) (hrem : 120 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eAnd (eV s1) (eV s2))) wm om rem =
        some (wm', om, rem') ∧
      rem - 120 ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧ wm' dst = a &&& b ∧
      (∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have h512 := packPost1_512 hw
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ := hDoAssign (dst := dst) (e := eAnd (eV s1) (eV s2))
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem)
    (by omega) (by simp [HExpr.depth]) ⟨⟨hs1.1, by omega⟩, ⟨hs2.1, by omega⟩⟩ hwm
    ⟨trivial, trivial⟩ (evalHExpr_band (packPost1_ev_var ha) (packPost1_ev_var hb))
    (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, hw', hv, hf⟩

lemma packPost1_a_xor_c {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s c rem : ℕ) {a : ℕ} (hs : 32 ≤ s ∧ s < 300) (hwm : ∀ x, wm x < 2 ^ w)
    (ha : wm s = a) (hc : c < 2 ^ w) (hrem : 120 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eXor (eV s) (eC c))) wm om rem =
        some (wm', om, rem') ∧
      rem - 120 ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧ wm' dst = a ^^^ c ∧
      (∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have h512 := packPost1_512 hw
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ := hDoAssign (dst := dst) (e := eXor (eV s) (eC c))
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem)
    (by omega) (by simp [HExpr.depth]) ⟨⟨hs.1, by omega⟩, trivial⟩ hwm ⟨trivial, trivial⟩
    (evalHExpr_xor (packPost1_ev_var ha) (evalHExpr_const hc))
    (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, hw', hv, hf⟩

lemma packPost1_a_xor_v {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s1 s2 rem : ℕ) {a b : ℕ} (hs1 : 32 ≤ s1 ∧ s1 < 300) (hs2 : 32 ≤ s2 ∧ s2 < 300)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s1 = a) (hb : wm s2 = b) (hrem : 120 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eXor (eV s1) (eV s2))) wm om rem =
        some (wm', om, rem') ∧
      rem - 120 ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧ wm' dst = a ^^^ b ∧
      (∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have h512 := packPost1_512 hw
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ := hDoAssign (dst := dst) (e := eXor (eV s1) (eV s2))
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem)
    (by omega) (by simp [HExpr.depth]) ⟨⟨hs1.1, by omega⟩, ⟨hs2.1, by omega⟩⟩ hwm
    ⟨trivial, trivial⟩ (evalHExpr_xor (packPost1_ev_var ha) (packPost1_ev_var hb))
    (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, hw', hv, hf⟩

lemma packPost1_a_ult_v {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s1 s2 rem : ℕ) {a b : ℕ} (hs1 : 32 ≤ s1 ∧ s1 < 300) (hs2 : 32 ≤ s2 ∧ s2 < 300)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s1 = a) (hb : wm s2 = b) (hrem : 120 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eUlt (eV s1) (eV s2))) wm om rem =
        some (wm', om, rem') ∧
      rem - 120 ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧ wm' dst = (if a < b then 1 else 0) ∧
      (∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have h512 := packPost1_512 hw
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ := hDoAssign (dst := dst) (e := eUlt (eV s1) (eV s2))
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem)
    (by omega) (by simp [HExpr.depth]) ⟨⟨hs1.1, by omega⟩, ⟨hs2.1, by omega⟩⟩ hwm
    ⟨trivial, trivial⟩ (evalHExpr_ult (packPost1_ev_var ha) (packPost1_ev_var hb))
    (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, hw', hv, hf⟩

lemma packPost1_a_load_v {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s rem : ℕ) {a v : ℕ} (hs : 32 ≤ s ∧ s < 300) (hwm : ∀ x, wm x < 2 ^ w)
    (ha : wm s = a) (ha32 : 32 ≤ a) (hm : wm a = v) (hrem : 80 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eLoad (eV s))) wm om rem = some (wm', om, rem') ∧
      rem - 80 ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧ wm' dst = v ∧
      (∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have h512 := packPost1_512 hw
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ := hDoAssign (dst := dst) (val := v) (e := eLoad (eV s))
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem)
    (by omega) (by simp [HExpr.depth]) ⟨hs.1, by omega⟩ hwm ⟨trivial, a, packPost1_ev_var ha, ha32⟩
    (by rw [← hm]; exact evalHExpr_load (packPost1_ev_var ha)) (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, hw', hv, hf⟩

lemma packPost1_a_load_add_c {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s c rem : ℕ) {a v : ℕ} (hs : 32 ≤ s ∧ s < 300) (hwm : ∀ x, wm x < 2 ^ w)
    (ha : wm s = a) (ha32 : 32 ≤ a) (hlt : a + c < 2 ^ w) (hm : wm (a + c) = v)
    (hrem : 140 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eLoad (eAdd (eV s) (eC c)))) wm om rem =
        some (wm', om, rem') ∧
      rem - 140 ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧ wm' dst = v ∧
      (∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have h512 := packPost1_512 hw
  have hea : evalHExpr w R A Dc wm (eAdd (eV s) (eC c)) = some (a + c) :=
    evalHExpr_add (packPost1_ev_var ha) (evalHExpr_const (by omega)) hlt
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ := hDoAssign (dst := dst) (val := v)
    (e := eLoad (eAdd (eV s) (eC c))) (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem)
    (by omega) (by simp [HExpr.depth]) ⟨⟨hs.1, by omega⟩, trivial⟩ hwm
    ⟨⟨trivial, trivial⟩, a + c, hea, by omega⟩
    (by rw [← hm]; exact evalHExpr_load hea) (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, hw', hv, hf⟩

lemma packPost1_a_load_add_v {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s1 s2 rem : ℕ) {a b v : ℕ} (hs1 : 32 ≤ s1 ∧ s1 < 300) (hs2 : 32 ≤ s2 ∧ s2 < 300)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s1 = a) (hb : wm s2 = b)
    (ha32 : 32 ≤ a) (hlt : a + b < 2 ^ w) (hm : wm (a + b) = v) (hrem : 150 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eLoad (eAdd (eV s1) (eV s2)))) wm om rem =
        some (wm', om, rem') ∧
      rem - 150 ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧ wm' dst = v ∧
      (∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have h512 := packPost1_512 hw
  have hea : evalHExpr w R A Dc wm (eAdd (eV s1) (eV s2)) = some (a + b) :=
    evalHExpr_add (packPost1_ev_var ha) (packPost1_ev_var hb) hlt
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ := hDoAssign (dst := dst) (val := v)
    (e := eLoad (eAdd (eV s1) (eV s2))) (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) (rem := rem) (by omega) (by simp [HExpr.depth])
    ⟨⟨hs1.1, by omega⟩, ⟨hs2.1, by omega⟩⟩ hwm ⟨⟨trivial, trivial⟩, a + b, hea, by omega⟩
    (by rw [← hm]; exact evalHExpr_load hea) (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, hw', hv, hf⟩

lemma packPost1_s_v_v {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (p s rem : ℕ) {a v : ℕ} (hp : 32 ≤ p ∧ p < 300) (hs : 32 ≤ s ∧ s < 300)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm p = a) (hv0 : wm s = v) (hrem : 80 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hStore (eV p) (eV s)) wm om rem = some (wm', om, rem') ∧
      rem - 80 ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧ wm' a = v ∧
      (∀ x, 32 ≤ x → x ≠ a → wm' x = wm x) := by
  have h512 := packPost1_512 hw
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ := hDoStore (addrE := eV p) (valE := eV s)
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem)
    (by omega) (by simp [HExpr.depth]) (by simp [HExpr.depth])
    ⟨hp.1, by omega⟩ ⟨hs.1, by omega⟩ hwm trivial trivial
    (packPost1_ev_var ha) (packPost1_ev_var hv0)
    (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, hw', hv, hf⟩

lemma packPost1_s_add_c_v {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (p c s rem : ℕ) {a v : ℕ} (hp : 32 ≤ p ∧ p < 300) (hs : 32 ≤ s ∧ s < 300)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm p = a) (hlt : a + c < 2 ^ w) (hv0 : wm s = v)
    (hrem : 140 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hStore (eAdd (eV p) (eC c)) (eV s)) wm om rem =
        some (wm', om, rem') ∧
      rem - 140 ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧ wm' (a + c) = v ∧
      (∀ x, 32 ≤ x → x ≠ a + c → wm' x = wm x) := by
  have h512 := packPost1_512 hw
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ := hDoStore (addrE := eAdd (eV p) (eC c)) (valE := eV s)
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem)
    (by omega) (by simp [HExpr.depth]) (by simp [HExpr.depth])
    ⟨⟨hp.1, by omega⟩, trivial⟩ ⟨hs.1, by omega⟩ hwm ⟨trivial, trivial⟩ trivial
    (evalHExpr_add (packPost1_ev_var ha) (evalHExpr_const (by omega)) hlt) (packPost1_ev_var hv0)
    (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, hw', hv, hf⟩

lemma packPost1_s_add_c_c {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (p c v rem : ℕ) {a : ℕ} (hp : 32 ≤ p ∧ p < 300) (hwm : ∀ x, wm x < 2 ^ w)
    (ha : wm p = a) (hlt : a + c < 2 ^ w) (hv_w : v < 2 ^ w) (hrem : 140 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hStore (eAdd (eV p) (eC c)) (eC v)) wm om rem =
        some (wm', om, rem') ∧
      rem - 140 ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧ wm' (a + c) = v ∧
      (∀ x, 32 ≤ x → x ≠ a + c → wm' x = wm x) := by
  have h512 := packPost1_512 hw
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ := hDoStore (addrE := eAdd (eV p) (eC c)) (valE := eC v)
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem)
    (by omega) (by simp [HExpr.depth]) (by simp [HExpr.depth])
    ⟨⟨hp.1, by omega⟩, trivial⟩ trivial hwm ⟨trivial, trivial⟩ trivial
    (evalHExpr_add (packPost1_ev_var ha) (evalHExpr_const (by omega)) hlt) (evalHExpr_const hv_w)
    (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, hw', hv, hf⟩

lemma packPost1_s_add_v_v {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (p q s rem : ℕ) {a b v : ℕ} (hp : 32 ≤ p ∧ p < 300) (hq : 32 ≤ q ∧ q < 300)
    (hs : 32 ≤ s ∧ s < 300) (hwm : ∀ x, wm x < 2 ^ w) (ha : wm p = a) (hb : wm q = b)
    (hlt : a + b < 2 ^ w) (hv0 : wm s = v) (hrem : 150 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hStore (eAdd (eV p) (eV q)) (eV s)) wm om rem =
        some (wm', om, rem') ∧
      rem - 150 ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧ wm' (a + b) = v ∧
      (∀ x, 32 ≤ x → x ≠ a + b → wm' x = wm x) := by
  have h512 := packPost1_512 hw
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ := hDoStore (addrE := eAdd (eV p) (eV q)) (valE := eV s)
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem)
    (by omega) (by simp [HExpr.depth]) (by simp [HExpr.depth])
    ⟨⟨hp.1, by omega⟩, ⟨hq.1, by omega⟩⟩ ⟨hs.1, by omega⟩ hwm ⟨trivial, trivial⟩ trivial
    (evalHExpr_add (packPost1_ev_var ha) (packPost1_ev_var hb) hlt) (packPost1_ev_var hv0)
    (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, hw', hv, hf⟩

lemma packPost1_if_v {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (s : ℕ) (sT sE : MemStmt) (rem : ℕ) {val : ℕ} (hs : 32 ≤ s ∧ s < 300)
    (hwm : ∀ x, wm x < 2 ^ w) (hv : wm s = val) (hrem : 50 ≤ rem) :
    ∃ wm1 rem1,
      evalMemStmt w R A u Dc (hIfZero (eV s) sT sE) wm om rem =
        evalMemStmt w R A u Dc (if val = 0 then sT else sE) wm1 om rem1 ∧
      rem - 50 ≤ rem1 ∧ (∀ x, wm1 x < 2 ^ w) ∧ (∀ x, 32 ≤ x → wm1 x = wm x) := by
  have h512 := packPost1_512 hw
  obtain ⟨wm1, rem1, he, hr, hw1, hf1⟩ := hRun_hIfZero (R := R) (A := A) (u := u) (Dc := Dc)
    (e := eV s) (sThen := sT) (sElse := sE) (om := om) (rem := rem) (by omega)
    (by simp [HExpr.depth]) ⟨hs.1, by omega⟩ hwm trivial (packPost1_ev_var hv)
    (by dsimp only [hExprCost]; omega)
  exact ⟨wm1, rem1, he, by dsimp only [hExprCost] at hr; omega, hw1, hf1⟩

/-- Forward-indexed `hForRange` wrapper over `[lo, hi)` preserving `om` and word bounds. -/
lemma packPost1_for_fwd {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (idx bnd : ℕ) (hidx : 32 ≤ idx ∧ idx < 300) (hbnd : 32 ≤ bnd ∧ bnd < 300) (hne : idx ≠ bnd)
    (loE hiE : HExpr) (body : MemStmt) (stepCost : ℕ)
    (hnso : body.NoStoreOut = true)
    (hlo_d : loE.depth ≤ 32) (hhi_d : hiE.depth ≤ 32)
    (hlo_v : loE.VarsIn 32 (2 ^ w)) (hhi_v : hiE.VarsIn 32 (2 ^ w))
    (hlo_c : hExprCost w loE ≤ 24) (hhi_c : hExprCost w hiE ≤ 24)
    {wm om : ℕ → ℕ} {rem lo hi : ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (hlo_l : loE.LoadsGe 32 w R A Dc wm) (hlo_ev : evalHExpr w R A Dc wm loE = some lo)
    (hhi_ev : ∀ wm1, (∀ a, 32 ≤ a → a ≠ idx → wm1 a = wm a) →
      hiE.LoadsGe 32 w R A Dc wm1 ∧ evalHExpr w R A Dc wm1 hiE = some hi)
    (hle : lo ≤ hi) (hhi_w : hi < 2 ^ w)
    (Inv : ℕ → (ℕ → ℕ) → Prop)
    (hInv_fr : ∀ k wm1 wm2, (∀ a, 32 ≤ a → a ≠ idx → a ≠ bnd → wm1 a = wm2 a) →
      Inv k wm1 → Inv k wm2)
    (hInv0 : Inv lo wm)
    (hStep : ∀ k, lo ≤ k → k < hi → ∀ wm' om' rem',
      wm' idx = k → Inv k wm' → (∀ a, wm' a < 2 ^ w) → stepCost ≤ rem' →
      ∃ wm1 rem1,
        evalMemStmt w R A u Dc body wm' om' rem' = some (wm1, om', rem1) ∧
        rem' - stepCost ≤ rem1 ∧ wm1 idx = k ∧ wm1 bnd = wm' bnd ∧ Inv (k + 1) wm1)
    (hrem : 150 + (hi - lo) * (stepCost + 174) ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hForRange idx bnd loE hiE body) wm om rem = some (wm', om, rem') ∧
      rem - (150 + (hi - lo) * (stepCost + 174)) ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧ Inv hi wm' := by
  have h512 := packPost1_512 hw
  let Inv' : ℕ → (ℕ → ℕ) → Prop := fun n wm' =>
    n ≤ hi - lo ∧ wm' idx = hi - n ∧ wm' bnd = hi ∧ Inv (hi - n) wm'
  obtain ⟨wm', om', rem', hev, hr, hIF⟩ := evalMemStmt_hForRange (R := R) (A := A) (u := u)
    (Dc := Dc) (om := om) (rem := rem) (by omega) idx bnd ⟨hidx.1, by omega⟩ ⟨hbnd.1, by omega⟩
    hne loE hiE body stepCost
    hlo_d hhi_d hlo_v hhi_v hwm hlo_l hlo_ev hhi_ev hle Inv'
    (fun n w1 w2 hfr ⟨hn, hi1, hb1, hI⟩ =>
      ⟨hn, (hfr idx hidx.1).symm.trans hi1, (hfr bnd hbnd.1).symm.trans hb1,
        hInv_fr (hi - n) w1 w2 (fun a ha _ _ => hfr a ha) hI⟩)
    (fun w2 h2 => by
      have hsub : hi - (hi - lo) = lo := by omega
      refine ⟨le_rfl, ?_, ?_, ?_⟩
      · rw [h2 idx hidx.1, Function.update_of_ne hne, Function.update_self, hsub]
      · rw [h2 bnd hbnd.1, Function.update_self]
      · rw [hsub]
        refine hInv_fr lo wm w2 (fun a ha h1 h2' => ?_) hInv0
        rw [h2 a ha, Function.update_of_ne h2', Function.update_of_ne h1])
    (fun n w' ⟨hn, hi1, hb1, _⟩ => ⟨hb1 ▸ hhi_w, by omega, by omega⟩)
    (fun n w' o' r' hn_pos ⟨hn, hi1, hb1, hI⟩ hw' hr' => by
      obtain ⟨w1, r1, he1, hr1, hwi, hwb, hI1⟩ :=
        hStep (hi - n) (by omega) (by omega) w' o' r' hi1 hI hw' hr'
      have hsub : hi - (n - 1) = hi - n + 1 := by omega
      refine ⟨w1, o', r1, he1, hr1, hwi.trans hi1.symm, hwb, by omega, ?_, ?_, ?_⟩
      · rw [Function.update_self, hi1, hsub]
      · rw [Function.update_of_ne hne.symm, hwb, hb1]
      · rw [hsub]
        exact hInv_fr (hi - n + 1) w1 _ (fun a _ h1 _ => (Function.update_of_ne h1 _ _).symm) hI1)
    (by omega)
  have hom : om' = om := evalMemStmt_hForRange_om_eq (by omega) hnso hev
  rw [hom] at hev
  have hwm' := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm' om rem' hev hwm).2
  exact ⟨wm', rem', hev, by omega, hwm', by simpa using hIF.2.2.2⟩

lemma packPost1_for0_v {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (idx bnd hiS : ℕ) (hidx : 32 ≤ idx ∧ idx < 300) (hbnd : 32 ≤ bnd ∧ bnd < 300)
    (hhiS : 32 ≤ hiS ∧ hiS < 300) (hne : idx ≠ bnd) (hneS : hiS ≠ idx)
    (body : MemStmt) (stepCost rem : ℕ) (hnso : body.NoStoreOut = true)
    {wm om : ℕ → ℕ} {hi : ℕ} (hwm : ∀ a, wm a < 2 ^ w) (hhi : wm hiS = hi)
    (Inv : ℕ → (ℕ → ℕ) → Prop)
    (hInv_fr : ∀ k wm1 wm2, (∀ a, 32 ≤ a → a ≠ idx → a ≠ bnd → wm1 a = wm2 a) →
      Inv k wm1 → Inv k wm2)
    (hInv0 : Inv 0 wm)
    (hStep : ∀ k, k < hi → ∀ wm' om' rem',
      wm' idx = k → Inv k wm' → (∀ a, wm' a < 2 ^ w) → stepCost ≤ rem' →
      ∃ wm1 rem1,
        evalMemStmt w R A u Dc body wm' om' rem' = some (wm1, om', rem1) ∧
        rem' - stepCost ≤ rem1 ∧ wm1 idx = k ∧ wm1 bnd = wm' bnd ∧ Inv (k + 1) wm1)
    (hrem : 150 + hi * (stepCost + 174) ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hForRange idx bnd (eC 0) (eV hiS) body) wm om rem =
        some (wm', om, rem') ∧
      rem - (150 + hi * (stepCost + 174)) ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧ Inv hi wm' := by
  have h512 := packPost1_512 hw
  obtain ⟨wm', rem', hev, hr, hwm', hI⟩ := packPost1_for_fwd (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) (rem := rem) hw idx bnd hidx hbnd hne (eC 0) (eV hiS) body stepCost hnso
    (by simp [HExpr.depth]) (by simp [HExpr.depth]) trivial ⟨hhiS.1, by omega⟩
    (by dsimp only [hExprCost]; omega) (by dsimp only [hExprCost]; omega)
    hwm trivial (evalHExpr_const (Nat.two_pow_pos w))
    (fun w1 hf1 => ⟨trivial, packPost1_ev_var ((hf1 hiS hhiS.1 hneS).trans hhi)⟩)
    (Nat.zero_le hi) (hhi ▸ hwm hiS) Inv hInv_fr hInv0
    (fun k _ hk => hStep k hk) (by simpa using hrem)
  exact ⟨wm', rem', hev, by simpa using hr, hwm', hI⟩

lemma packPost1_for0_c {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (idx bnd hi : ℕ) (hidx : 32 ≤ idx ∧ idx < 300) (hbnd : 32 ≤ bnd ∧ bnd < 300)
    (hne : idx ≠ bnd) (body : MemStmt) (stepCost rem : ℕ) (hnso : body.NoStoreOut = true)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w) (hhi_w : hi < 2 ^ w)
    (Inv : ℕ → (ℕ → ℕ) → Prop)
    (hInv_fr : ∀ k wm1 wm2, (∀ a, 32 ≤ a → a ≠ idx → a ≠ bnd → wm1 a = wm2 a) →
      Inv k wm1 → Inv k wm2)
    (hInv0 : Inv 0 wm)
    (hStep : ∀ k, k < hi → ∀ wm' om' rem',
      wm' idx = k → Inv k wm' → (∀ a, wm' a < 2 ^ w) → stepCost ≤ rem' →
      ∃ wm1 rem1,
        evalMemStmt w R A u Dc body wm' om' rem' = some (wm1, om', rem1) ∧
        rem' - stepCost ≤ rem1 ∧ wm1 idx = k ∧ wm1 bnd = wm' bnd ∧ Inv (k + 1) wm1)
    (hrem : 150 + hi * (stepCost + 174) ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hForRange idx bnd (eC 0) (eC hi) body) wm om rem =
        some (wm', om, rem') ∧
      rem - (150 + hi * (stepCost + 174)) ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧ Inv hi wm' := by
  obtain ⟨wm', rem', hev, hr, hwm', hI⟩ := packPost1_for_fwd (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) (rem := rem) hw idx bnd hidx hbnd hne (eC 0) (eC hi) body stepCost hnso
    (by simp [HExpr.depth]) (by simp [HExpr.depth]) trivial trivial
    (by dsimp only [hExprCost]; omega) (by dsimp only [hExprCost]; omega)
    hwm trivial (evalHExpr_const (Nat.two_pow_pos w))
    (fun _ _ => ⟨trivial, evalHExpr_const hhi_w⟩)
    (Nat.zero_le hi) hhi_w Inv hInv_fr hInv0
    (fun k _ hk => hStep k hk) (by simpa using hrem)
  exact ⟨wm', rem', hev, by simpa using hr, hwm', hI⟩

lemma packPost1_for_vc {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (idx bnd loS hi : ℕ) (hidx : 32 ≤ idx ∧ idx < 300) (hbnd : 32 ≤ bnd ∧ bnd < 300)
    (hloS : 32 ≤ loS ∧ loS < 300) (hne : idx ≠ bnd)
    (body : MemStmt) (stepCost rem : ℕ) (hnso : body.NoStoreOut = true)
    {wm om : ℕ → ℕ} {lo : ℕ} (hwm : ∀ a, wm a < 2 ^ w) (hlo : wm loS = lo)
    (hle : lo ≤ hi) (hhi_w : hi < 2 ^ w)
    (Inv : ℕ → (ℕ → ℕ) → Prop)
    (hInv_fr : ∀ k wm1 wm2, (∀ a, 32 ≤ a → a ≠ idx → a ≠ bnd → wm1 a = wm2 a) →
      Inv k wm1 → Inv k wm2)
    (hInv0 : Inv lo wm)
    (hStep : ∀ k, lo ≤ k → k < hi → ∀ wm' om' rem',
      wm' idx = k → Inv k wm' → (∀ a, wm' a < 2 ^ w) → stepCost ≤ rem' →
      ∃ wm1 rem1,
        evalMemStmt w R A u Dc body wm' om' rem' = some (wm1, om', rem1) ∧
        rem' - stepCost ≤ rem1 ∧ wm1 idx = k ∧ wm1 bnd = wm' bnd ∧ Inv (k + 1) wm1)
    (hrem : 150 + (hi - lo) * (stepCost + 174) ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hForRange idx bnd (eV loS) (eC hi) body) wm om rem =
        some (wm', om, rem') ∧
      rem - (150 + (hi - lo) * (stepCost + 174)) ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧ Inv hi wm' := by
  have h512 := packPost1_512 hw
  exact packPost1_for_fwd (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem)
    hw idx bnd hidx hbnd hne (eV loS) (eC hi) body stepCost hnso
    (by simp [HExpr.depth]) (by simp [HExpr.depth]) ⟨hloS.1, by omega⟩ trivial
    (by dsimp only [hExprCost]; omega) (by dsimp only [hExprCost]; omega)
    hwm trivial (packPost1_ev_var hlo) (fun _ _ => ⟨trivial, evalHExpr_const hhi_w⟩)
    hle hhi_w Inv hInv_fr hInv0 hStep hrem

/-! ### §1: `hBuildPackLayout` (`canonChooseLayout` from `canonPackS5` `FGMem`) -/

private lemma pp1_six_card_E : Fintype.card six_site_net.E = 8 := by
  change Fintype.card (Fin 8) = 8
  exact Fintype.card_fin 8

private lemma pp1_eIdx_six_lt (t : Fin 8) : (eIdx six_site_net t).val < 8 :=
  (eIdx six_site_net t).isLt.trans_eq pp1_six_card_E

private lemma pp1_qInv_bounds (t : Fin 8) : 5 ≤ sixSiteQInvNum t ∧ sixSiteQInvNum t ≤ 20 := by
  fin_cases t <;> decide

/-- Adds `wd ^ 2 * sixSiteQInvNum t` (loaded from `dvTmp1 + 3 * eIdx t + 2`) into `accSlot`. -/
noncomputable def packLayoutAccumTerm (accSlot : ℕ) (t : Fin 8) : MemStmt :=
  mSeqList [
    hAssign dvTmp2 (eLoad (eAdd (eV dvTmp1) (eC (3 * (eIdx six_site_net t).val + 2)))),
    hAssign dvTmp2 (eMul (eV dvTmp2) (eV dvTmp2)),
    hAssign dvTmp2 (eMul (eV dvTmp2) (eC (sixSiteQInvNum t))),
    hAssign accSlot (eAdd (eV accSlot) (eV dvTmp2))
  ]

/-- Accumulates four surviving-edge score terms into `accSlot`. -/
noncomputable def packLayoutAccum4 (accSlot : ℕ) (t0 t1 t2 t3 : Fin 8) : MemStmt :=
  mSeqList [
    packLayoutAccumTerm accSlot t0,
    packLayoutAccumTerm accSlot t1,
    packLayoutAccumTerm accSlot t2,
    packLayoutAccumTerm accSlot t3
  ]

/-- Single-piece loop body of `hBuildPackLayout`. -/
noncomputable def packLayoutBody : MemStmt :=
  mSeqList [
    packLayoutAccum4 dvScoreT 0 2 4 7,
    packLayoutAccum4 dvScoreF 1 3 5 6,
    hAssign dvTmp1 (eAdd (eV dvTmp1) (eC 24))
  ]

/-- Computes `canonChooseLayout` from `FGMem` of `canonPackS5` at `dvCurFg` and writes
`if canonChooseLayout then 1 else 0` into `dvLayoutL` (uses zero heap). -/
noncomputable def hBuildPackLayout (_m : ℕ) : MemStmt :=
  mSeqList [
    hAssign dvTmp3 (eLoad (eAdd (eV dvCurFg) (eC 1))),
    hAssign dvTmp3 (eShr (eV dvTmp3) (eC 3)),
    hAssign dvTmp1 (eLoad (eAdd (eV dvCurFg) (eC 3))),
    hAssign dvScoreT (eC 0),
    hAssign dvScoreF (eC 0),
    hForRange dvI dvIBnd (eC 0) (eV dvTmp3) packLayoutBody,
    hAssign dvLayoutL (eUlt (eV dvScoreT) (eV dvScoreF))
  ]

/-- Scalar slots clobbered by `hBuildPackLayout`. -/
def packLayoutClobs : List ℕ :=
  [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvScoreT, dvScoreF, dvLayoutL]

/-- Heap words allocated by `hBuildPackLayout` (zero). -/
def packLayoutHeapSz : ℕ := 0

/-- Fuel upper bound for `hBuildPackLayout`. -/
def packLayoutCost (m nX L'' w : ℕ) : ℕ :=
  nX * 2 ^ L'' * (2 ^ m * lanePackJ (2 ^ m) * lanePackQ (2 ^ m) * (1200 * w + 5000)) + 1000

lemma packLayoutClobs_bounds : ∀ x ∈ packLayoutClobs, 32 ≤ x ∧ x < 300 := by decide

lemma packLayoutClobs_disjoint :
    ∀ x ∈ packLayoutClobs,
      ¬ ((32 ≤ x ∧ x ≤ 49) ∨ (50 ≤ x ∧ x ≤ 60) ∨ (63 ≤ x ∧ x ≤ 75) ∨
        x = 164 ∨ (200 ≤ x ∧ x ≤ 211) ∨ x = 218 ∨ x = 265 ∨
        (270 ≤ x ∧ x ≤ 273) ∨ x = 276) := by decide

private lemma pp1_accumTerm_slt {w accSlot : ℕ} (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w)
    (hacc : 32 ≤ accSlot ∧ accSlot < 300) (t : Fin 8) :
    (packLayoutAccumTerm accSlot t).AllSlotsLt (2 ^ w) := by
  dsimp only [packLayoutAccumTerm, mSeqList]
  refine packPost1_seq_slt (packPost1_assign_slt h32 h300 (by decide) (by simp [HExpr.depth])
    (by simp [packPost1_varsInB, dvTmp1])) ?_
  refine packPost1_seq_slt (packPost1_assign_slt h32 h300 (by decide) (by decide) (by decide)) ?_
  refine packPost1_seq_slt (packPost1_assign_slt h32 h300 (by decide) (by simp [HExpr.depth])
    (by simp [packPost1_varsInB, dvTmp2])) ?_
  exact packPost1_assign_slt h32 h300 hacc.2 (by simp [HExpr.depth])
    (by simp [packPost1_varsInB, hacc, dvTmp2])

private lemma pp1_accumTerm_mc {Bnd accSlot : ℕ} (h24 : 24 < Bnd) (t : Fin 8) :
    (packLayoutAccumTerm accSlot t).maxConst < Bnd := by
  have ht := pp1_eIdx_six_lt t
  have hq := (pp1_qInv_bounds t).2
  dsimp only [packLayoutAccumTerm, mSeqList]
  refine packPost1_seq_mc (packPost1_assign_mc_lt (by simp only [HExpr.maxConst]; omega)) ?_
  refine packPost1_seq_mc (packPost1_assign_mc_lt (by simp only [HExpr.maxConst]; omega)) ?_
  refine packPost1_seq_mc (packPost1_assign_mc_lt (by simp only [HExpr.maxConst]; omega)) ?_
  exact packPost1_assign_mc_lt (by simp only [HExpr.maxConst]; omega)

private lemma pp1_accumTerm_nso (accSlot : ℕ) (t : Fin 8) :
    (packLayoutAccumTerm accSlot t).NoStoreOut = true :=
  packPost1_seq_nso (hAssign_noStoreOut _ _) (packPost1_seq_nso (hAssign_noStoreOut _ _)
    (packPost1_seq_nso (hAssign_noStoreOut _ _) (hAssign_noStoreOut _ _)))

private lemma pp1_accum4_slt {w accSlot : ℕ} (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w)
    (hacc : 32 ≤ accSlot ∧ accSlot < 300) (t0 t1 t2 t3 : Fin 8) :
    (packLayoutAccum4 accSlot t0 t1 t2 t3).AllSlotsLt (2 ^ w) :=
  packPost1_seq_slt (pp1_accumTerm_slt h32 h300 hacc t0)
    (packPost1_seq_slt (pp1_accumTerm_slt h32 h300 hacc t1)
      (packPost1_seq_slt (pp1_accumTerm_slt h32 h300 hacc t2)
        (pp1_accumTerm_slt h32 h300 hacc t3)))

private lemma pp1_accum4_mc {Bnd accSlot : ℕ} (h24 : 24 < Bnd) (t0 t1 t2 t3 : Fin 8) :
    (packLayoutAccum4 accSlot t0 t1 t2 t3).maxConst < Bnd :=
  packPost1_seq_mc (pp1_accumTerm_mc h24 t0) (packPost1_seq_mc (pp1_accumTerm_mc h24 t1)
    (packPost1_seq_mc (pp1_accumTerm_mc h24 t2) (pp1_accumTerm_mc h24 t3)))

private lemma pp1_accum4_nso (accSlot : ℕ) (t0 t1 t2 t3 : Fin 8) :
    (packLayoutAccum4 accSlot t0 t1 t2 t3).NoStoreOut = true :=
  packPost1_seq_nso (pp1_accumTerm_nso _ _) (packPost1_seq_nso (pp1_accumTerm_nso _ _)
    (packPost1_seq_nso (pp1_accumTerm_nso _ _) (pp1_accumTerm_nso _ _)))

private lemma pp1_layoutBody_nso : packLayoutBody.NoStoreOut = true :=
  packPost1_seq_nso (pp1_accum4_nso _ _ _ _ _)
    (packPost1_seq_nso (pp1_accum4_nso _ _ _ _ _) (hAssign_noStoreOut _ _))

lemma hBuildPackLayout_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w) (m : ℕ) :
    (hBuildPackLayout m).AllSlotsLt (2 ^ w) := by
  have hB : packLayoutBody.AllSlotsLt (2 ^ w) :=
    packPost1_seq_slt (pp1_accum4_slt h32 h300 (by decide) 0 2 4 7)
      (packPost1_seq_slt (pp1_accum4_slt h32 h300 (by decide) 1 3 5 6)
        (packPost1_assign_slt h32 h300 (by decide) (by decide) (by decide)))
  dsimp only [hBuildPackLayout, mSeqList]
  repeat' first
    | with_reducible apply packPost1_seq_slt
    | (with_reducible apply packPost1_assign_slt h32 h300) <;> decide
    | (with_reducible apply packPost1_for_slt h32 h300)
        ; decide; decide; decide; decide; decide; decide
    | with_reducible exact hB

lemma hBuildPackLayout_maxConst {Bnd : ℕ} (m : ℕ) (h24 : 24 < Bnd) :
    (hBuildPackLayout m).maxConst < Bnd := by
  have hB : packLayoutBody.maxConst < Bnd :=
    packPost1_seq_mc (pp1_accum4_mc h24 0 2 4 7)
      (packPost1_seq_mc (pp1_accum4_mc h24 1 3 5 6)
        (packPost1_assign_mc h24 (by decide)))
  dsimp only [hBuildPackLayout, mSeqList]
  refine packPost1_seq_mc (packPost1_assign_mc h24 (by decide)) ?_
  refine packPost1_seq_mc (packPost1_assign_mc h24 (by decide)) ?_
  refine packPost1_seq_mc (packPost1_assign_mc h24 (by decide)) ?_
  refine packPost1_seq_mc (packPost1_assign_mc h24 (by decide)) ?_
  refine packPost1_seq_mc (packPost1_assign_mc h24 (by decide)) ?_
  refine packPost1_seq_mc (packPost1_for_mc_lt (by omega)
    (by simp only [HExpr.maxConst]; omega) (by simp only [HExpr.maxConst]; omega) hB) ?_
  exact packPost1_assign_mc h24 (by decide)

lemma hBuildPackLayout_noStoreOut (m : ℕ) : (hBuildPackLayout m).NoStoreOut = true := by
  dsimp only [hBuildPackLayout, mSeqList]
  exact packPost1_seq_nso (hAssign_noStoreOut _ _) (packPost1_seq_nso (hAssign_noStoreOut _ _)
    (packPost1_seq_nso (hAssign_noStoreOut _ _) (packPost1_seq_nso (hAssign_noStoreOut _ _)
      (packPost1_seq_nso (hAssign_noStoreOut _ _)
        (packPost1_seq_nso (hForRange_noStoreOut _ _ _ _ pp1_layoutBody_nso)
          (hAssign_noStoreOut _ _))))))

private lemma pp1_eval_accumTerm {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (accSlot : ℕ) (hacc : 32 ≤ accSlot ∧ accSlot < 300) (hne2 : accSlot ≠ dvTmp2)
    (t : Fin 8) (rem : ℕ) {base acc wd : ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hbase : wm dvTmp1 = base) (hb300 : 300 ≤ base) (hb24 : base + 24 < 2 ^ w)
    (haccV : wm accSlot = acc)
    (hwd : wm (base + (3 * (eIdx six_site_net t).val + 2)) = wd)
    (hsum : acc + wd ^ 2 * sixSiteQInvNum t < 2 ^ w)
    (hrem : 132 * w + 560 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (packLayoutAccumTerm accSlot t) wm om rem = some (wm', om, rem') ∧
      rem - (132 * w + 560) ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧
      wm' accSlot = acc + wd ^ 2 * sixSiteQInvNum t ∧
      (∀ x, 32 ≤ x → x ≠ dvTmp2 → x ≠ accSlot → wm' x = wm x) := by
  have ht := pp1_eIdx_six_lt t
  obtain ⟨hq5, hq20⟩ := pp1_qInv_bounds t
  have h256 := packPost1_256_half hw
  have hpe := packPost1_two_pow_eq hw
  have hterm : wd * wd * sixSiteQInvNum t < 2 ^ w := by
    rw [← sq]; omega
  have hsq_le : 5 * (wd * wd) ≤ wd * wd * sixSiteQInvNum t := by
    rw [Nat.mul_comm 5]; exact Nat.mul_le_mul_left (wd * wd) hq5
  have hsq_w : wd * wd < 2 ^ w := by omega
  have hwd_h : wd < 2 ^ (w - 1) := by
    rcases Nat.eq_zero_or_pos wd with rfl | hpos
    · omega
    · have h1 : wd ≤ wd * wd := Nat.le_mul_self wd
      omega
  obtain ⟨w1, r1, e1, hr1, hw1, hv1, hf1⟩ := packPost1_a_load_add_c (R := R) (A := A) (u := u)
    (Dc := Dc)
    (om := om) hw dvTmp2 dvTmp1 (3 * (eIdx six_site_net t).val + 2) rem (by decide) hwm hbase
    (by omega) (by omega) hwd (by omega)
  obtain ⟨w2, r2, e2, hr2, hw2, hv2, hf2⟩ := packPost1_a_mul_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvTmp2 dvTmp2 dvTmp2 r1 (by decide) (by decide) hw1 hv1 hv1 hwd_h hsq_w
    (by omega)
  obtain ⟨w3, r3, e3, hr3, hw3, hv3, hf3⟩ := packPost1_a_mul_c (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvTmp2 dvTmp2 (sixSiteQInvNum t) r2 (by decide) hw2 hv2 (by omega) hterm
    (by omega)
  have hacc3 : w3 accSlot = acc :=
    (hf3 accSlot hacc.1 hne2).trans ((hf2 accSlot hacc.1 hne2).trans
      ((hf1 accSlot hacc.1 hne2).trans haccV))
  obtain ⟨w4, r4, e4, hr4, hw4, hv4, hf4⟩ := packPost1_a_add_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw accSlot accSlot dvTmp2 r3 hacc (by decide) hw3 hacc3 hv3
    (by rw [← sq]; exact hsum) (by omega)
  refine ⟨w4, r4, hMemStmt_seq_eq (by omega) hwm e1 (hMemStmt_seq_eq (by omega) hw1 e2
    (hMemStmt_seq_eq (by omega) hw2 e3 e4)), by omega, hw4, by rw [sq]; exact hv4,
    fun x hx h2 ha => (hf4 x hx ha).trans ((hf3 x hx h2).trans
      ((hf2 x hx h2).trans (hf1 x hx h2)))⟩

private lemma pp1_eval_accum4 {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (accSlot : ℕ) (hacc : 32 ≤ accSlot ∧ accSlot < 300)
    (hne1 : accSlot ≠ dvTmp1) (hne2 : accSlot ≠ dvTmp2)
    (t0 t1 t2 t3 : Fin 8) (wd : Fin 8 → ℕ) (rem : ℕ) {base acc : ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hbase : wm dvTmp1 = base) (hb300 : 300 ≤ base) (hb24 : base + 24 < 2 ^ w)
    (haccV : wm accSlot = acc)
    (hwd : ∀ t : Fin 8, wm (base + (3 * (eIdx six_site_net t).val + 2)) = wd t)
    (hsum : acc + (wd t0 ^ 2 * sixSiteQInvNum t0 + wd t1 ^ 2 * sixSiteQInvNum t1 +
      wd t2 ^ 2 * sixSiteQInvNum t2 + wd t3 ^ 2 * sixSiteQInvNum t3) < 2 ^ w)
    (hrem : 528 * w + 2240 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (packLayoutAccum4 accSlot t0 t1 t2 t3) wm om rem =
        some (wm', om, rem') ∧
      rem - (528 * w + 2240) ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧
      wm' accSlot = acc + (wd t0 ^ 2 * sixSiteQInvNum t0 + wd t1 ^ 2 * sixSiteQInvNum t1 +
        wd t2 ^ 2 * sixSiteQInvNum t2 + wd t3 ^ 2 * sixSiteQInvNum t3) ∧
      (∀ x, 32 ≤ x → x ≠ dvTmp2 → x ≠ accSlot → wm' x = wm x) := by
  have hkeep : ∀ {wa wb : ℕ → ℕ},
      (∀ x, 32 ≤ x → x ≠ dvTmp2 → x ≠ accSlot → wb x = wa x) →
      wb dvTmp1 = wa dvTmp1 ∧
      ∀ t : Fin 8, wb (base + (3 * (eIdx six_site_net t).val + 2)) =
        wa (base + (3 * (eIdx six_site_net t).val + 2)) := fun hf =>
    ⟨hf dvTmp1 (by decide) (by decide) hne1.symm, fun t =>
      hf _ (by omega) (packPost1_ne_300' (by decide) (by omega))
        (packPost1_ne_300' hacc.2 (by omega))⟩
  obtain ⟨w1, r1, e1, hr1, hw1, hv1, hf1⟩ := pp1_eval_accumTerm (R := R) (A := A) (u := u)
    (Dc := Dc) (om := om) hw accSlot hacc hne2 t0 rem hwm hbase hb300 hb24 haccV (hwd t0)
    (by omega) (by omega)
  have hk1 := hkeep hf1
  obtain ⟨w2, r2, e2, hr2, hw2, hv2, hf2⟩ := pp1_eval_accumTerm (R := R) (A := A) (u := u)
    (Dc := Dc) (om := om) hw accSlot hacc hne2 t1 r1 hw1 (hk1.1.trans hbase) hb300 hb24 hv1
    ((hk1.2 t1).trans (hwd t1)) (by omega) (by omega)
  have hk2 := hkeep hf2
  obtain ⟨w3, r3, e3, hr3, hw3, hv3, hf3⟩ := pp1_eval_accumTerm (R := R) (A := A) (u := u)
    (Dc := Dc) (om := om) hw accSlot hacc hne2 t2 r2 hw2 (hk2.1.trans (hk1.1.trans hbase)) hb300
    hb24 hv2 ((hk2.2 t2).trans ((hk1.2 t2).trans (hwd t2))) (by omega) (by omega)
  have hk3 := hkeep hf3
  obtain ⟨w4, r4, e4, hr4, hw4, hv4, hf4⟩ := pp1_eval_accumTerm (R := R) (A := A) (u := u)
    (Dc := Dc) (om := om) hw accSlot hacc hne2 t3 r3 hw3
    (hk3.1.trans (hk2.1.trans (hk1.1.trans hbase))) hb300 hb24 hv3
    ((hk3.2 t3).trans ((hk2.2 t3).trans ((hk1.2 t3).trans (hwd t3)))) (by omega) (by omega)
  have hrem_out : rem - (528 * w + 2240) ≤ r4 :=
    packPost1_rem_mono
      (packPost1_rem_trans (packPost1_rem_trans (packPost1_rem_trans hr1 hr2) hr3) hr4)
      (le_of_eq (by ring))
  have hv_out : w4 accSlot = acc + (wd t0 ^ 2 * sixSiteQInvNum t0 +
      wd t1 ^ 2 * sixSiteQInvNum t1 + wd t2 ^ 2 * sixSiteQInvNum t2 +
      wd t3 ^ 2 * sixSiteQInvNum t3) := by
    rw [hv4]; ring
  refine ⟨w4, r4, hMemStmt_seq_eq (by omega) hwm e1 (hMemStmt_seq_eq (by omega) hw1 e2
    (hMemStmt_seq_eq (by omega) hw2 e3 e4)), hrem_out, hw4, hv_out,
    fun x hx h2 ha => (hf4 x hx h2 ha).trans ((hf3 x hx h2 ha).trans
      ((hf2 x hx h2 ha).trans (hf1 x hx h2 ha)))⟩

private lemma pp1_sum_surv_true (f : Fin 8 → ℕ) :
    (∑ t : Fin 8, if t ∈ survSet true then f t else 0) = f 0 + f 2 + f 4 + f 7 := by
  simp only [Fin.sum_univ_eight, survSet_true_iff]
  simp [add_assoc]

private lemma pp1_sum_surv_false (f : Fin 8 → ℕ) :
    (∑ t : Fin 8, if t ∈ survSet false then f t else 0) = f 1 + f 3 + f 5 + f 6 := by
  simp only [Fin.sum_univ_eight, survSet_false_iff]
  simp [add_assoc]

private lemma pp1_range_sum_le {n k : ℕ} (hk : k ≤ n) (g : ℕ → ℕ) :
    ∑ i ∈ Finset.range k, g i ≤ ∑ i ∈ Finset.range n, g i :=
  Finset.sum_le_sum_of_subset (Finset.range_mono hk)

private lemma pp1_fgMem_b_symm {wm : ℕ → ℕ} {fgPtr numV numA hpLo hpHi : ℕ}
    {sh : FGShape} {S : CanonSlots sh} {cV : Fin numV ≃ sh.Pos} {cA : Fin numA ≃ sh.Arc}
    (hFG : FGMem wm fgPtr S cV cA hpLo hpHi) (e : sh.Arc) :
    wm (wm (fgPtr + 3) + 3 * (cA.symm e).val + 2) = sh.b e := by
  have h := (hFG.2.2.2.2.2.2.2 (cA.symm e)).2.2
  rw [cA.apply_symm_apply] at h
  exact h

/-- Soundness of `hBuildPackLayout`: sets `dvLayoutL` to `if canonChooseLayout ... then 1 else 0`,
leaves `dvHeap` and `om` untouched, and preserves all slots `≥ 32` outside `packLayoutClobs`. -/
lemma evalMemStmt_hBuildPackLayout {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (cf : CanonCfg) {m L'' : ℕ} (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'')
    (S : LaneState cf.G) {C₀ : ℝ} {Csym : ℕ} {lib₆ : List TermCircuit}
    (Rs : (a : Fin 2 → ℕ) → SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib₆ [])
    (ι : CanonPackIdx (canonPackSetup cf.G hd hL cf.eX)
      (fun a => (Rs a).toOuterWireRealization) S)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (fgPtr hpLo hp0 : ℕ) (h300 : 300 ≤ hpLo) (hhp0_w : hp0 < 2 ^ w)
    (hFgSlot : wm dvCurFg = fgPtr)
    (hFG : FGMem wm fgPtr (canonPackS5 (canonPackSetup cf.G hd hL cf.eX) Rs S ι)
      (packPhase1PosEquiv (canonPackSetup cf.G hd hL cf.eX) cf.eX)
      (substArcEquiv (N := six_site_net)
        (packNonDemEquiv (canonPackSetup cf.G hd hL cf.eX)
          (fun a => (Rs a).toOuterWireRealization) S)
        (packPieceEquiv (canonPackSetup cf.G hd hL cf.eX) cf.eX))
      hpLo hp0)
    (hScore_w :
      canonSurvScoreNat (canonPackSetup cf.G hd hL cf.eX)
        (fun a => (Rs a).toOuterWireRealization) S ι true < 2 ^ w ∧
      canonSurvScoreNat (canonPackSetup cf.G hd hL cf.eX)
        (fun a => (Rs a).toOuterWireRealization) S ι false < 2 ^ w)
    {rem : ℕ} (hrem : packLayoutCost m cf.nX L'' w ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hBuildPackLayout m) wm om rem = some (wm', om, rem') ∧
      rem - packLayoutCost m cf.nX L'' w ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      wm' dvLayoutL =
        (if canonChooseLayout (canonPackSetup cf.G hd hL cf.eX)
          (fun a => (Rs a).toOuterWireRealization) S ι then 1 else 0) ∧
      wm' dvHeap = wm dvHeap ∧
      (∀ x, 32 ≤ x → x ∉ packLayoutClobs → wm' x = wm x) := by
  let P := canonPackSetup cf.G hd hL cf.eX
  let Rz := fun a => (Rs a).toOuterWireRealization
  let cΓ := packPieceEquiv P cf.eX
  let cND := packNonDemEquiv P Rz S
  let cA5 := substArcEquiv (N := six_site_net) cND cΓ
  let numΓ := cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m)
  have hnumΓ_eq : numΓ = cf.nX * 2 ^ L'' * (2 ^ m * lanePackJ (2 ^ m) * lanePackQ (2 ^ m)) := by
    dsimp only [numΓ, P]
    rw [canonPackSetup_m, canonPackSetup_L', hd]
    ring
  have hFG_b := pp1_fgMem_b_symm hFG
  rcases hFG with ⟨_, hf_na, hf_lo, hf_r0, hf_r1, hf_r2, _, _⟩
  let aTbl := wm (fgPtr + 3)
  have hna_eq : 0 + numΓ * Fintype.card six_site_net.E = numΓ * 8 := by
    rw [Nat.zero_add, pp1_six_card_E]
  have hf_na' : wm (fgPtr + 1) = numΓ * 8 := hf_na.trans hna_eq
  have ha_end : aTbl + 24 * numΓ ≤ hp0 := by
    rw [hna_eq] at hf_r2; omega
  have ha300 : 300 ≤ aTbl := by omega
  have hfg300 : 300 ≤ fgPtr := by omega
  have hfg_w : fgPtr + 3 < 2 ^ w := by omega
  have hwd_mem : ∀ (i : Fin numΓ) (t : Fin 8),
      wm (aTbl + 24 * i.val + (3 * (eIdx six_site_net t).val + 2)) =
        (ι (cΓ i)).1.1 + (ι (cΓ i)).1.2 t := by
    intro i t
    let aIdx := cA5.symm (Sum.inr ⟨cΓ i, t⟩)
    have hval : aIdx.val = i.val * 8 + (eIdx six_site_net t).val :=
      (substArcEquiv_symm_inr (N := six_site_net) cND cΓ (cΓ i) t).trans
        (by
          rw [cΓ.symm_apply_apply, Nat.zero_add]
          exact congrArg (· + (eIdx six_site_net t).val) (congrArg (i.val * ·) pp1_six_card_E))
    have haddr : aTbl + 3 * aIdx.val + 2 =
        aTbl + 24 * i.val + (3 * (eIdx six_site_net t).val + 2) := by
      rw [hval]; ring
    rw [← haddr]
    exact hFG_b (Sum.inr ⟨cΓ i, t⟩)
  let pieceTerm : Bool → ℕ → ℕ := fun ℓ k =>
    if hk : k < numΓ then
      ∑ t : Fin 8, if t ∈ survSet ℓ then
        ((ι (cΓ ⟨k, hk⟩)).1.1 + (ι (cΓ ⟨k, hk⟩)).1.2 t) ^ 2 * sixSiteQInvNum t else 0
    else 0
  have htot : ∀ ℓ : Bool, ∑ k ∈ Finset.range numΓ, pieceTerm ℓ k =
      canonSurvScoreNat P Rz S ι ℓ := by
    intro ℓ
    rw [← Fin.sum_univ_eq_sum_range (pieceTerm ℓ) numΓ]
    unfold canonSurvScoreNat
    refine (Fintype.sum_equiv cΓ _ _ fun i => ?_)
    dsimp only [pieceTerm]
    rw [dif_pos i.isLt]
  have hcost_bound : 1000 + numΓ * (1056 * w + 4600 + 174) ≤ packLayoutCost m cf.nX L'' w := by
    have h1 : 1056 * w + 4600 + 174 ≤ 1200 * w + 5000 := by omega
    calc 1000 + numΓ * (1056 * w + 4600 + 174)
        ≤ 1000 + numΓ * (1200 * w + 5000) := Nat.add_le_add_left (Nat.mul_le_mul_left _ h1) _
      _ = packLayoutCost m cf.nX L'' w := by
        dsimp only [packLayoutCost]; rw [hnumΓ_eq]; ring
  have hrem0 : 1000 + numΓ * (1056 * w + 4600 + 174) ≤ rem := le_trans hcost_bound hrem
  obtain ⟨w1, r1, e1, hr1, hw1, hv1, hf1⟩ := packPost1_a_load_add_c (R := R) (A := A) (u := u)
    (Dc := Dc)
    (om := om) hw dvTmp3 dvCurFg 1 rem (by decide) hwm hFgSlot (by omega) (by omega) hf_na'
    (by omega)
  obtain ⟨w2, r2, e2, hr2, hw2, hv2, hf2⟩ := packPost1_a_shr_c (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvTmp3 dvTmp3 3 r1 (by decide) hw1 hv1 (by omega) (by omega)
  have hv2' : w2 dvTmp3 = numΓ := by
    rw [hv2, Nat.shiftRight_eq_div_pow]
    exact Nat.mul_div_cancel numΓ (by decide : 0 < 2 ^ 3)
  have hfg2 : w2 dvCurFg = fgPtr :=
    (hf2 dvCurFg (by decide) (by decide)).trans
      ((hf1 dvCurFg (by decide) (by decide)).trans hFgSlot)
  have ha2 : w2 (fgPtr + 3) = aTbl :=
    (hf2 _ (by omega) (packPost1_ne_300' (by decide) (by omega))).trans
      (hf1 _ (by omega) (packPost1_ne_300' (by decide) (by omega)))
  obtain ⟨w3, r3, e3, hr3, hw3, hv3, hf3⟩ := packPost1_a_load_add_c (R := R) (A := A) (u := u)
    (Dc := Dc)
    (om := om) hw dvTmp1 dvCurFg 3 r2 (by decide) hw2 hfg2 (by omega) hfg_w ha2 (by omega)
  obtain ⟨w4, r4, e4, hr4, hw4, hv4, hf4⟩ := packPost1_a_c (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvScoreT 0 r3 hw3 (Nat.two_pow_pos w) (by omega)
  obtain ⟨w5, r5, e5, hr5, hw5, hv5, hf5⟩ := packPost1_a_c (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvScoreF 0 r4 hw4 (Nat.two_pow_pos w) (by omega)
  let initClobs : List ℕ := [dvTmp1, dvTmp3, dvScoreT, dvScoreF]
  have hfr05 : ∀ x, 32 ≤ x → x ∉ initClobs → w5 x = wm x := fun x hx hn =>
    (hf5 x hx (packPost1_ne_of_not_mem (by decide) hn)).trans
      ((hf4 x hx (packPost1_ne_of_not_mem (by decide) hn)).trans
        ((hf3 x hx (packPost1_ne_of_not_mem (by decide) hn)).trans
          ((hf2 x hx (packPost1_ne_of_not_mem (by decide) hn)).trans
            (hf1 x hx (packPost1_ne_of_not_mem (by decide) hn)))))
  have ht3_5 : w5 dvTmp3 = numΓ :=
    (hf5 _ (by decide) (by decide)).trans ((hf4 _ (by decide) (by decide)).trans
      ((hf3 _ (by decide) (by decide)).trans hv2'))
  have ht1_5 : w5 dvTmp1 = aTbl :=
    (hf5 _ (by decide) (by decide)).trans ((hf4 _ (by decide) (by decide)).trans hv3)
  have hsT_5 : w5 dvScoreT = 0 := (hf5 _ (by decide) (by decide)).trans hv4
  let loopClobs : List ℕ := [dvI, dvIBnd, dvTmp1, dvTmp2, dvScoreT, dvScoreF]
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun k wk =>
    wk dvTmp1 = aTbl + 24 * k ∧
    wk dvScoreT = ∑ j ∈ Finset.range k, pieceTerm true j ∧
    wk dvScoreF = ∑ j ∈ Finset.range k, pieceTerm false j ∧
    (∀ x, 32 ≤ x → x ∉ loopClobs → wk x = w5 x)
  have hrem_r5 : 150 + numΓ * (1056 * w + 4600 + 174) + 120 ≤ r5 := by
    have s1 := Nat.sub_le_iff_le_add.mp hr1
    have s2 := Nat.sub_le_iff_le_add.mp hr2
    have s3 := Nat.sub_le_iff_le_add.mp hr3
    have s4 := Nat.sub_le_iff_le_add.mp hr4
    have s5 := Nat.sub_le_iff_le_add.mp hr5
    have hsum : 150 + numΓ * (1056 * w + 4600 + 174) + 120 + 500 ≤
        1000 + numΓ * (1056 * w + 4600 + 174) := by
      have : 150 + 120 + 500 ≤ 1000 := by decide
      calc 150 + numΓ * (1056 * w + 4600 + 174) + 120 + 500
          = (150 + 120 + 500) + numΓ * (1056 * w + 4600 + 174) := by ring
        _ ≤ 1000 + numΓ * (1056 * w + 4600 + 174) := Nat.add_le_add_right this _
    have hr : rem ≤ r5 + 500 := by
      calc rem ≤ r1 + 140 := s1
        _ ≤ r2 + 120 + 140 := Nat.add_le_add_right s2 _
        _ ≤ r3 + 140 + 120 + 140 := Nat.add_le_add_right (Nat.add_le_add_right s3 _) _
        _ ≤ r4 + 50 + 140 + 120 + 140 :=
          Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right s4 _) _) _
        _ ≤ r5 + 50 + 50 + 140 + 120 + 140 := Nat.add_le_add_right
          (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right s5 _) _) _) _
        _ = r5 + 500 := by ring
    exact Nat.le_of_add_le_add_right (le_trans (le_trans hsum hrem0) hr)
  obtain ⟨w6, r6, e6, hr6, hw6, hI6⟩ := packPost1_for0_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvI dvIBnd dvTmp3 (by decide) (by decide) (by decide) (by decide) (by decide)
    packLayoutBody (1056 * w + 4600) r5 pp1_layoutBody_nso hw5 ht3_5 Inv
    (fun k wa wb hfr ⟨h1, h2, h3, h4⟩ =>
      ⟨(hfr dvTmp1 (by decide) (by decide) (by decide)).symm.trans h1,
       (hfr dvScoreT (by decide) (by decide) (by decide)).symm.trans h2,
       (hfr dvScoreF (by decide) (by decide) (by decide)).symm.trans h3,
       fun x hx hn => (hfr x hx (packPost1_ne_of_not_mem (by decide) hn)
         (packPost1_ne_of_not_mem (by decide) hn)).symm.trans (h4 x hx hn)⟩)
    ⟨by simpa using ht1_5, by simpa using hsT_5, by simpa using hv5, fun _ _ _ => rfl⟩
    (fun k hk wk ok rk hki ⟨h1, h2, h3, h4⟩ hwk hrk => by
      let i : Fin numΓ := ⟨k, hk⟩
      let wd : Fin 8 → ℕ := fun t => (ι (cΓ i)).1.1 + (ι (cΓ i)).1.2 t
      have hbk_end : aTbl + 24 * k + 24 < 2 ^ w := by
        have : 24 * (k + 1) ≤ 24 * numΓ := Nat.mul_le_mul_left 24 hk
        omega
      have hwd_k : ∀ t : Fin 8,
          wk (aTbl + 24 * k + (3 * (eIdx six_site_net t).val + 2)) = wd t := fun t => by
        have hge : 300 ≤ aTbl + 24 * k + (3 * (eIdx six_site_net t).val + 2) := by omega
        exact (h4 _ (packPost1_ge32 hge) (packPost1_not_mem_300 (by decide) hge)).trans
          ((hfr05 _ (packPost1_ge32 hge)
            (packPost1_not_mem_300 (by decide) hge)).trans (hwd_mem i t))
      have hptT : pieceTerm true k =
          wd 0 ^ 2 * sixSiteQInvNum 0 + wd 2 ^ 2 * sixSiteQInvNum 2 +
          wd 4 ^ 2 * sixSiteQInvNum 4 + wd 7 ^ 2 * sixSiteQInvNum 7 := by
        dsimp only [pieceTerm]; rw [dif_pos hk]
        exact pp1_sum_surv_true (fun t => wd t ^ 2 * sixSiteQInvNum t)
      have hptF : pieceTerm false k =
          wd 1 ^ 2 * sixSiteQInvNum 1 + wd 3 ^ 2 * sixSiteQInvNum 3 +
          wd 5 ^ 2 * sixSiteQInvNum 5 + wd 6 ^ 2 * sixSiteQInvNum 6 := by
        dsimp only [pieceTerm]; rw [dif_pos hk]
        exact pp1_sum_surv_false (fun t => wd t ^ 2 * sixSiteQInvNum t)
      have hleT : (∑ j ∈ Finset.range k, pieceTerm true j) + pieceTerm true k < 2 ^ w := by
        rw [← Finset.sum_range_succ]
        exact lt_of_le_of_lt ((pp1_range_sum_le hk _).trans_eq (htot true)) hScore_w.1
      have hleF : (∑ j ∈ Finset.range k, pieceTerm false j) + pieceTerm false k < 2 ^ w := by
        rw [← Finset.sum_range_succ]
        exact lt_of_le_of_lt ((pp1_range_sum_le hk _).trans_eq (htot false)) hScore_w.2
      have hrk1 : 528 * w + 2240 ≤ rk := le_trans (by
        clear hrk; exact Nat.add_le_add (Nat.mul_le_mul_right w (by decide)) (by decide)) hrk
      obtain ⟨wa, ra, ea, hra, hwa, hva, hfa⟩ := pp1_eval_accum4 (R := R) (A := A) (u := u)
        (Dc := Dc) (om := ok) hw dvScoreT (by decide) (by decide) (by decide) 0 2 4 7 wd rk hwk
        h1 (le_trans ha300 (Nat.le_add_right _ _)) hbk_end h2 hwd_k
        (by rw [← hptT]; exact hleT) hrk1
      have h1a : wa dvTmp1 = aTbl + 24 * k := (hfa _ (by decide) (by decide) (by decide)).trans h1
      have h3a : wa dvScoreF = ∑ j ∈ Finset.range k, pieceTerm false j :=
        (hfa _ (by decide) (by decide) (by decide)).trans h3
      have hwd_a : ∀ t : Fin 8,
          wa (aTbl + 24 * k + (3 * (eIdx six_site_net t).val + 2)) = wd t := fun t => by
        have hge : 300 ≤ aTbl + 24 * k + (3 * (eIdx six_site_net t).val + 2) :=
          le_trans ha300 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
        exact (hfa _ (packPost1_ge32 hge) (packPost1_ne_300' (by decide) hge)
          (packPost1_ne_300' (by decide) hge)).trans (hwd_k t)
      have hra1 : 528 * w + 2240 + 120 ≤ ra :=
        packPost1_rem_step (le_trans (le_of_eq (by ring :
          (528 * w + 2240) + (528 * w + 2240 + 120) = 1056 * w + 4600)) hrk) hra
      obtain ⟨wb, rb, eb, hrb, hwb, hvb, hfb⟩ := pp1_eval_accum4 (R := R) (A := A) (u := u)
        (Dc := Dc) (om := ok) hw dvScoreF (by decide) (by decide) (by decide) 1 3 5 6 wd ra hwa
        h1a (le_trans ha300 (Nat.le_add_right _ _)) hbk_end h3a hwd_a
        (by rw [← hptF]; exact hleF) (le_trans (Nat.le_add_right _ _) hra1)
      have h1b : wb dvTmp1 = aTbl + 24 * k := (hfb _ (by decide) (by decide) (by decide)).trans h1a
      have hrb1 : 120 ≤ rb :=
        Nat.le_of_add_le_add_right (le_trans (by rw [Nat.add_comm]; exact hra1)
          (Nat.sub_le_iff_le_add.mp hrb))
      obtain ⟨wc, rc, ec, hrc, _, hvc, hfc⟩ := packPost1_a_add_c (R := R) (A := A) (u := u)
        (Dc := Dc)
        (om := ok) hw dvTmp1 dvTmp1 24 rb (by decide) hwb h1b hbk_end hrb1
      have hrc_out : rk - (1056 * w + 4600) ≤ rc := by
        apply Nat.sub_le_iff_le_add.mpr
        have s1 := Nat.sub_le_iff_le_add.mp hra
        have s2 := Nat.sub_le_iff_le_add.mp hrb
        have s3 := Nat.sub_le_iff_le_add.mp hrc
        calc rk ≤ ra + (528 * w + 2240) := s1
          _ ≤ (rb + (528 * w + 2240)) + (528 * w + 2240) := Nat.add_le_add_right s2 _
          _ ≤ ((rc + 120) + (528 * w + 2240)) + (528 * w + 2240) :=
            Nat.add_le_add_right (Nat.add_le_add_right s3 _) _
          _ = rc + (1056 * w + 4600) := by ring
      have hw1' : 1 ≤ w := le_trans (by decide) hw
      refine ⟨wc, rc, hMemStmt_seq_eq hw1' hwk ea (hMemStmt_seq_eq hw1' hwa eb ec),
        hrc_out,
        (hfc _ (by decide) (by decide)).trans ((hfb _ (by decide) (by decide) (by decide)).trans
          ((hfa _ (by decide) (by decide) (by decide)).trans hki)),
        (hfc _ (by decide) (by decide)).trans ((hfb _ (by decide) (by decide) (by decide)).trans
          (hfa _ (by decide) (by decide) (by decide))),
        by rw [hvc]; ring,
        by rw [hfc _ (by decide) (by decide), hfb _ (by decide) (by decide) (by decide),
            hva, ← hptT, Finset.sum_range_succ],
        by rw [hfc _ (by decide) (by decide), hvb, ← hptF, Finset.sum_range_succ],
        fun x hx hn =>
          (hfc x hx (packPost1_ne_of_not_mem (by decide) hn)).trans
            ((hfb x hx (packPost1_ne_of_not_mem (by decide) hn)
              (packPost1_ne_of_not_mem (by decide) hn)).trans
              ((hfa x hx (packPost1_ne_of_not_mem (by decide) hn)
                (packPost1_ne_of_not_mem (by decide) hn)).trans (h4 x hx hn)))⟩)
    (le_trans (Nat.le_add_right _ _) hrem_r5)
  have hsT6 : w6 dvScoreT = canonSurvScoreNat P Rz S ι true := hI6.2.1.trans (htot true)
  have hsF6 : w6 dvScoreF = canonSurvScoreNat P Rz S ι false := hI6.2.2.1.trans (htot false)
  have hr6_120 : 120 ≤ r6 :=
    Nat.le_of_add_le_add_right (le_trans (by rw [Nat.add_comm]; exact hrem_r5)
      (Nat.sub_le_iff_le_add.mp hr6))
  obtain ⟨w7, r7, e7, hr7, hw7, hv7, hf7⟩ := packPost1_a_ult_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvLayoutL dvScoreT dvScoreF r6 (by decide) (by decide) hw6 hsT6 hsF6 hr6_120
  have hfr : ∀ x, 32 ≤ x → x ∉ packLayoutClobs → w7 x = wm x := fun x hx hn =>
    (hf7 x hx (packPost1_ne_of_not_mem (by decide) hn)).trans
      ((hI6.2.2.2 x hx (packPost1_not_mem_sub (by decide) hn)).trans
        (hfr05 x hx (packPost1_not_mem_sub (by decide) hn)))
  have hchoose : (if canonSurvScoreNat P Rz S ι true < canonSurvScoreNat P Rz S ι false
      then 1 else 0) = (if canonChooseLayout P Rz S ι then 1 else 0) := by
    rw [canonChooseLayout_eq_decide_nat P (canonPackSetup_phiGood cf.G hd hL cf.eX) Rz S ι]
    simp
  have hw1' : 1 ≤ w := le_trans (by decide) hw
  have hseq := hMemStmt_seq_eq hw1' hwm e1
    (hMemStmt_seq_eq hw1' hw1 e2
      (hMemStmt_seq_eq hw1' hw2 e3
        (hMemStmt_seq_eq hw1' hw3 e4
          (hMemStmt_seq_eq hw1' hw4 e5
            (hMemStmt_seq_eq hw1' hw5 e6 e7)))))
  have hrem_fin : rem - packLayoutCost m cf.nX L'' w ≤ r7 := by
    apply Nat.sub_le_iff_le_add.mpr
    have s1 := Nat.sub_le_iff_le_add.mp hr1
    have s2 := Nat.sub_le_iff_le_add.mp hr2
    have s3 := Nat.sub_le_iff_le_add.mp hr3
    have s4 := Nat.sub_le_iff_le_add.mp hr4
    have s5 := Nat.sub_le_iff_le_add.mp hr5
    have s6 := Nat.sub_le_iff_le_add.mp hr6
    have s7 := Nat.sub_le_iff_le_add.mp hr7
    have hr : rem ≤ r7 + (770 + numΓ * (1056 * w + 4600 + 174)) := by
      have h05 : rem ≤ r5 + 500 := by
        calc rem ≤ r1 + 140 := s1
          _ ≤ r2 + 260 := Nat.add_le_add_right s2 140
          _ ≤ r3 + 400 := Nat.add_le_add_right s3 260
          _ ≤ r4 + 450 := Nat.add_le_add_right s4 400
          _ ≤ r5 + 500 := Nat.add_le_add_right s5 450
      calc rem ≤ r5 + 500 := h05
        _ ≤ (r6 + (150 + numΓ * (1056 * w + 4600 + 174))) + 500 := Nat.add_le_add_right s6 _
        _ ≤ ((r7 + 120) + (150 + numΓ * (1056 * w + 4600 + 174))) + 500 :=
          Nat.add_le_add_right (Nat.add_le_add_right s7 _) _
        _ = r7 + (770 + numΓ * (1056 * w + 4600 + 174)) := by ring
    exact le_trans hr (Nat.add_le_add_left
      (le_trans (Nat.add_le_add_right (by decide : 770 ≤ 1000) _) hcost_bound) r7)
  exact ⟨w7, r7, hseq, hrem_fin, hw7, hv7.trans hchoose,
    hfr dvHeap (by decide) (by decide), hfr⟩

/-! ### §2: `hBuildPackSt7Params` (Padding-Arc Parameters for `canonPackSt7`) -/

lemma packPost1_mul_add_lt {a b A B : ℕ} (ha : a < A) (hb : b < B) : a * B + b < A * B := by
  have h1 : (a + 1) * B ≤ A * B := Nat.mul_le_mul_right B ha
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

private lemma pp1_mul_add_inj {a1 b1 a2 b2 B : ℕ} (hb1 : b1 < B) (hb2 : b2 < B)
    (h : a1 * B + b1 = a2 * B + b2) : a1 = a2 ∧ b1 = b2 := by
  have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hb1
  have hm := congrArg (· % B) h
  rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at hm
  have hd := congrArg (· / B) h
  rw [Nat.mul_comm a1 B, Nat.mul_comm a2 B, Nat.mul_add_div hB, Nat.mul_add_div hB,
    Nat.div_eq_of_lt hb1, Nat.div_eq_of_lt hb2, Nat.add_zero, Nat.add_zero] at hd
  exact ⟨hd, hm⟩

private lemma pp1_xor_one (n : ℕ) : n ^^^ 1 = if n % 2 = 0 then n + 1 else n - 1 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor]
  cases k with
  | zero =>
    simp only [Nat.testBit_zero]
    by_cases h : n % 2 = 0
    · rw [if_pos h]; simp [h, Nat.add_mod]
    · rw [if_neg h]
      have h1 : n % 2 = 1 := by omega
      have h2 : (n - 1) % 2 = 0 := by omega
      simp [h1, h2]
  | succ k' =>
    rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    have h1 : (1 : ℕ) / 2 = 0 := rfl
    rw [h1, Nat.zero_testBit, Bool.xor_false]
    congr 1
    split_ifs <;> omega

private lemma pp1_even_add_xor_one {a b : ℕ} (ha : a % 2 = 0) :
    (a + b) ^^^ 1 = a + (b ^^^ 1) := by
  rw [pp1_xor_one, pp1_xor_one]
  split_ifs <;> omega

private lemma pp1_xor_one_lt {n B : ℕ} (hB : B % 2 = 0) (hn : n < B) : n ^^^ 1 < B := by
  rw [pp1_xor_one]
  split_ifs <;> omega

private lemma pp1_J_even (m : ℕ) : lanePackJ (2 ^ m) % 2 = 0 := by
  have h12 := packColor_twelve_lt_lanePackJ m
  have hlog : 1 ≤ Nat.log 2 (lanePackJ (2 ^ m)) := Nat.log_pos (by decide) (by omega)
  rw [packColor_lanePackJ_eq_pow]
  have heq : 2 ^ Nat.log 2 (lanePackJ (2 ^ m)) =
      2 * 2 ^ (Nat.log 2 (lanePackJ (2 ^ m)) - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hlog]
  rw [heq, Nat.mul_mod_right]

private lemma pp1_J_lt_dPrime (m : ℕ) : lanePackJ (2 ^ m) < lanePackDPrime m := by
  have hd : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have htb : lanePackTagBound (2 ^ m) < 2 ^ (3 * m + 4) := by
    have h1 : lanePackTagBound (2 ^ m) =
        2 * (2 ^ m) ^ 3 + 6 * (2 ^ m) ^ 2 + 4 * 2 ^ m := by
      unfold lanePackTagBound; ring
    have h2 : (2 : ℕ) ^ (3 * m + 4) = 16 * (2 ^ m) ^ 3 := by
      rw [pow_add, pow_mul']; ring
    rw [h1, h2]
    nlinarith [sq_nonneg (2 ^ m)]
  have hJ : lanePackJ (2 ^ m) ≤ 16 * (2 ^ m) ^ 3 := by
    have := lanePackJ_least (2 ^ m) (3 * m + 4) htb
    rwa [show (2 : ℕ) ^ (3 * m + 4) = 16 * (2 ^ m) ^ 3 by rw [pow_add, pow_mul']; ring] at this
  have hD : 3968 * (2 ^ m) ^ 3 ≤ lanePackDPrime m := by
    have := lanePackDPrime_ge m
    rw [lanePackBigK_eq] at this
    nlinarith
  have hd3 : 1 ≤ (2 ^ m) ^ 3 := Nat.one_le_pow 3 _ hd
  omega

lemma packPost1_packBits_lt_J (m : ℕ) : lanePackBits m < lanePackJ (2 ^ m) := by
  have hd : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hgt := lanePackJ_gt (2 ^ m)
  have htb : lanePackTagBound (2 ^ m) =
      2 * (2 ^ m) ^ 3 + 6 * (2 ^ m) ^ 2 + 4 * 2 ^ m := by
    unfold lanePackTagBound; ring
  have h2m : 2 * (2 * m + 2) < lanePackJ (2 ^ m) := by
    have hlt : 2 * m + 2 < 2 ^ (2 * m + 2) := Nat.lt_two_pow_self
    have h4 : (2 : ℕ) ^ (2 * m + 2) = 4 * (2 ^ m) ^ 2 := by rw [pow_add, pow_mul']; ring
    nlinarith [sq_nonneg (2 ^ m)]
  have hlog : 2 * Nat.log 2 (lanePackJ (2 ^ m)) ≤ lanePackJ (2 ^ m) := by
    set k := Nat.log 2 (lanePackJ (2 ^ m))
    have hJ : lanePackJ (2 ^ m) = 2 ^ k := packColor_lanePackJ_eq_pow (2 ^ m)
    rw [hJ]
    have aux : ∀ n : ℕ, 2 * n ≤ 2 ^ n := by
      intro n
      induction n with
      | zero => decide
      | succ n ih =>
        cases n with
        | zero => decide
        | succ n' => rw [pow_succ']; omega
    exact aux k
  unfold lanePackBits
  omega

lemma packPost1_two_pow_L_eq {L m L'' : ℕ} (hL : L = lanePackBits m + L'') :
    2 ^ L = 2 ^ (2 * m + 2) * lanePackJ (2 ^ m) * 2 ^ L'' := by
  rw [hL, lanePackBits, pow_add, pow_add, ← packColor_lanePackJ_eq_pow,
    show m + 2 + m = 2 * m + 2 by omega]

private lemma pp1_tagShift_idx {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (v : P.NewBase) :
    ((canonPackedNewBaseEquiv P eX).symm (canonTagShift P v)).val =
      ((canonPackedNewBaseEquiv P eX).symm v).val ^^^ 1 := by
  rw [canonTagShift_newBase_idx, canonPackedNewBaseEquiv_symm_val]
  have hev : ((eX.symm v.1).val * lanePackJ (2 ^ P.m)) % 2 = 0 := by
    rw [Nat.mul_mod, pp1_J_even P.m, Nat.mul_zero, Nat.zero_mod]
  exact (pp1_even_add_xor_one hev).symm

/-- Closed-form `lPar m e` as exact `ℕ` division. -/
def packSt7LPar (m : ℕ) (e : Fin 8) : ℕ :=
  (sixSiteQNum e * lanePackDPrime m) / (93 * (lanePackBigK (2 ^ m) * 2 ^ m))

/-- Closed-form `P.padCount ℓ` depending only on `m` and `ℓ`. -/
def packSt7PadCount (m : ℕ) (ℓ : Bool) : ℕ :=
  lanePackDPrime m - 2 ^ m * lanePackQ (2 ^ m) *
    (if ℓ then packSt7LPar m 0 + packSt7LPar m 2 + packSt7LPar m 4 + packSt7LPar m 7
     else packSt7LPar m 1 + packSt7LPar m 3 + packSt7LPar m 5 + packSt7LPar m 6)

private lemma pp1_padCount_eq {G : LaneBaseGraph} {m L'' nX : ℕ} (hd : G.d = 2 ^ m)
    (hL : G.L = lanePackBits m + L'') (eX : Fin nX ≃ G.X) (ℓ : Bool) :
    (canonPackSetup G hd hL eX).padCount ℓ = packSt7PadCount m ℓ := by
  rw [canonPack_padCount_eq, canonPackSetup_m, hd]
  simp only [packSt7PadCount, packSt7LPar, lPar_eq_natDiv]

private lemma pp1_padCount_le (m : ℕ) (ℓ : Bool) :
    packSt7PadCount m ℓ ≤ lanePackDPrime m := Nat.sub_le _ _

/-- Empty-graph branch (`nX = 0`) of `hBuildPackSt7Params`. -/
def packSt7Zero : MemStmt :=
  mSeqList [
    hAssign dvP2 (eC 0),
    hAssign dvWorkA (eV dvHeap),
    hAssign dvWorkB (eV dvHeap),
    hAssign dvWorkC (eV dvHeap),
    hAssign dvTmpD (eC 0)
  ]

/-- Dimension setup of `hBuildPackSt7Params` (`pc, L'', G2, nB, numV, numZ`). -/
def packSt7InitA (m : ℕ) : MemStmt :=
  mSeqList [
    hIfZero (eV dvLayoutL)
      (hAssign dvTmp1 (eC (packSt7PadCount m false)))
      (hAssign dvTmp1 (eC (packSt7PadCount m true))),
    hAssign dvTmp2 (eSub (eV dvCurL) (eC (lanePackBits m))),
    hAssign dvTmp3 (eC 1),
    hAssign dvTmp3 (eShl (eV dvTmp3) (eV dvTmp2)),
    hAssign dvTmp4 (eShl (eV dvCurNX) (eC (Nat.log 2 (lanePackJ (2 ^ m))))),
    hAssign dvP2 (eShl (eV dvTmp4) (eV dvTmp2)),
    hAssign dvTmpD (eMul (eV dvP2) (eV dvTmp1))
  ]

/-- Heap-slice allocation of `hBuildPackSt7Params`. -/
def packSt7InitB : MemStmt :=
  mSeqList [
    hAssign dvWorkA (eV dvHeap),
    hAssign dvScore0 (eAdd (eV dvP2) (eV dvP2)),
    hAssign dvWorkB (eAdd (eV dvWorkA) (eV dvScore0)),
    hAssign dvWorkC (eAdd (eV dvWorkB) (eV dvScore0)),
    hAssign dvScore0 (eMul (eV dvTmpD) (eC 3)),
    hAssign dvTmp5 (eAdd (eV dvWorkC) (eV dvScore0)),
    hAssign dvHeap (eAdd (eV dvTmp5) (eV dvTmpD))
  ]

/-- Writes header pair `(ptrS, dvTmp1)` at `hdrS + 2 * dvTmp7`. -/
def packSt7WriteHdr (hdrS ptrS : ℕ) : MemStmt :=
  mSeqList [
    hAssign dvScore0 (eAdd (eV dvTmp7) (eV dvTmp7)),
    hAssign dvScore0 (eAdd (eV hdrS) (eV dvScore0)),
    hStore (eV dvScore0) (eV ptrS),
    hStore (eAdd (eV dvScore0) (eC 1)) (eV dvTmp1)
  ]

/-- Computes `k, k', outP, inP` for `(v = dvI, v' = dvTmp6, g = dvJ)`. -/
def packSt7GPrep : MemStmt :=
  mSeqList [
    hAssign dvTmp7 (eShl (eV dvI) (eV dvTmp2)),
    hAssign dvTmp7 (eAdd (eV dvTmp7) (eV dvJ)),
    hAssign dvTmp8 (eShl (eV dvTmp6) (eV dvTmp2)),
    hAssign dvTmp8 (eAdd (eV dvTmp8) (eV dvJ)),
    hAssign dvAcc1 (eMul (eV dvTmp7) (eV dvTmp1)),
    hAssign dvAcc1 (eAdd (eV dvTmp5) (eV dvAcc1)),
    hAssign dvAcc2 (eMul (eV dvTmp8) (eV dvTmp1)),
    hAssign dvAcc2 (eAdd (eV dvTmp5) (eV dvAcc2))
  ]

/-- Innermost padding-index loop body (`n = dvQ`) of `hBuildPackSt7Params`. -/
def packSt7NBody : MemStmt :=
  mSeqList [
    hStore (eAdd (eV dvAcc1) (eV dvQ)) (eV dvAcc2),
    hAssign dvScore0 (eMul (eV dvAcc2) (eC 3)),
    hAssign dvScore0 (eAdd (eV dvWorkC) (eV dvScore0)),
    hStore (eV dvScore0) (eV dvTmp7),
    hStore (eAdd (eV dvScore0) (eC 1)) (eV dvTmp8),
    hStore (eAdd (eV dvScore0) (eC 2)) (eC 0),
    hAssign dvAcc2 (eAdd (eV dvAcc2) (eV dvTmp3))
  ]

/-- Remaining-lane loop body (`g = dvJ`) of `hBuildPackSt7Params`. -/
def packSt7GBody : MemStmt :=
  mSeqList [
    packSt7GPrep,
    packSt7WriteHdr dvWorkA dvAcc1,
    packSt7WriteHdr dvWorkB dvAcc2,
    hAssign dvAcc2 (eAdd (eV dvScore1) (eV dvJ)),
    hForRange dvQ dvQBnd (eC 0) (eV dvTmp1) packSt7NBody
  ]

/-- Base-vertex loop body (`v = dvI`) of `hBuildPackSt7Params`. -/
def packSt7VBody : MemStmt :=
  mSeqList [
    hAssign dvTmp6 (eXor (eV dvI) (eC 1)),
    hAssign dvScore1 (eMul (eV dvI) (eV dvTmp1)),
    hAssign dvScore1 (eShl (eV dvScore1) (eV dvTmp2)),
    hForRange dvJ dvJBnd (eC 0) (eV dvTmp3) packSt7GBody
  ]

/-- Builds `zOutHdrPtr` (`dvWorkA`), `zInHdrPtr` (`dvWorkB`), `zArcInPtr` (`dvWorkC`),
`numV` (`dvP2`), `numZ` (`dvTmpD`), and padding lists in `[hp0, dvHeap)` for `canonPackSt7`. -/
def hBuildPackSt7Params (m : ℕ) : MemStmt :=
  hIfZero (eV dvCurNX)
    packSt7Zero
    (mSeqList [
      packSt7InitA m,
      packSt7InitB,
      hForRange dvI dvIBnd (eC 0) (eV dvTmp4) packSt7VBody
    ])

/-- Scalar slots clobbered by `hBuildPackSt7Params`. -/
def packSt7Clobs : List ℕ :=
  [dvHeap, dvI, dvIBnd, dvJ, dvJBnd, dvQ, dvQBnd,
    dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8,
    dvAcc1, dvAcc2, dvScore0, dvScore1, dvTmpD, dvP2, dvWorkA, dvWorkB, dvWorkC]

/-- Heap upper bound for `hBuildPackSt7Params` (independent of `ℓ`). -/
def packSt7HeapSz (m nX L'' : ℕ) : ℕ :=
  4 * (nX * lanePackJ (2 ^ m) * 2 ^ L'') * (1 + lanePackDPrime m)

/-- Fuel upper bound for `hBuildPackSt7Params` (independent of `ℓ`). -/
def packSt7Cost (m nX L'' w : ℕ) : ℕ :=
  nX * 2 ^ L'' * (lanePackJ (2 ^ m) * ((1 + lanePackDPrime m) * (250 * w + 4000))) +
    200 * w + 2500

lemma packSt7Clobs_bounds : ∀ x ∈ packSt7Clobs, 32 ≤ x ∧ x < 300 := by decide

lemma packSt7Clobs_disjoint :
    ∀ x ∈ packSt7Clobs,
      ¬ ((32 ≤ x ∧ x ≤ 48) ∨ (50 ≤ x ∧ x ≤ 60) ∨ (63 ≤ x ∧ x ≤ 75) ∨
        x = 164 ∨ (200 ≤ x ∧ x ≤ 211) ∨ (218 ≤ x ∧ x ≤ 219) ∨ x = 265 ∨
        (270 ≤ x ∧ x ≤ 273) ∨ x = 276) := by decide

private lemma pp1_st7NBody_nso : packSt7NBody.NoStoreOut = true := by
  dsimp only [packSt7NBody, mSeqList]
  repeat' first
    | with_reducible apply packPost1_seq_nso
    | exact hAssign_noStoreOut _ _
    | exact hStore_noStoreOut _ _

private lemma pp1_st7GBody_nso : packSt7GBody.NoStoreOut = true := by
  dsimp only [packSt7GBody, packSt7GPrep, packSt7WriteHdr, mSeqList]
  repeat' first
    | with_reducible apply packPost1_seq_nso
    | exact hAssign_noStoreOut _ _
    | exact hStore_noStoreOut _ _
    | exact hForRange_noStoreOut _ _ _ _ pp1_st7NBody_nso

private lemma pp1_st7VBody_nso : packSt7VBody.NoStoreOut = true := by
  dsimp only [packSt7VBody, mSeqList]
  exact packPost1_seq_nso (hAssign_noStoreOut _ _) (packPost1_seq_nso (hAssign_noStoreOut _ _)
    (packPost1_seq_nso (hAssign_noStoreOut _ _) (hForRange_noStoreOut _ _ _ _ pp1_st7GBody_nso)))

lemma hBuildPackSt7Params_noStoreOut (m : ℕ) : (hBuildPackSt7Params m).NoStoreOut = true := by
  dsimp only [hBuildPackSt7Params, packSt7Zero, packSt7InitA, packSt7InitB, mSeqList]
  repeat' first
    | with_reducible apply packPost1_seq_nso
    | with_reducible apply hIfZero_noStoreOut
    | exact hAssign_noStoreOut _ _
    | exact hForRange_noStoreOut _ _ _ _ pp1_st7VBody_nso

private lemma pp1_st7InitA_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w) (m : ℕ) :
    (packSt7InitA m).AllSlotsLt (2 ^ w) := by
  dsimp only [packSt7InitA, mSeqList]
  refine packPost1_seq_slt (packPost1_if_slt h32 h300 (by decide) (by decide)
    (packPost1_assign_slt h32 h300 (by decide) (by simp [HExpr.depth]) rfl)
    (packPost1_assign_slt h32 h300 (by decide) (by simp [HExpr.depth]) rfl)) ?_
  refine packPost1_seq_slt (packPost1_assign_slt h32 h300 (by decide) (by simp [HExpr.depth])
    (by simp [packPost1_varsInB, dvCurL])) ?_
  refine packPost1_seq_slt (packPost1_assign_slt h32 h300 (by decide) (by decide) (by decide)) ?_
  refine packPost1_seq_slt (packPost1_assign_slt h32 h300 (by decide) (by decide) (by decide)) ?_
  refine packPost1_seq_slt (packPost1_assign_slt h32 h300 (by decide) (by simp [HExpr.depth])
    (by simp [packPost1_varsInB, dvCurNX])) ?_
  refine packPost1_seq_slt (packPost1_assign_slt h32 h300 (by decide) (by decide) (by decide)) ?_
  exact packPost1_assign_slt h32 h300 (by decide) (by decide) (by decide)

lemma hBuildPackSt7Params_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w) (m : ℕ) :
    (hBuildPackSt7Params m).AllSlotsLt (2 ^ w) := by
  have hA := pp1_st7InitA_slt h32 h300 m
  dsimp only [hBuildPackSt7Params, packSt7Zero, packSt7InitB, packSt7VBody, packSt7GBody,
    packSt7GPrep, packSt7WriteHdr, packSt7NBody, mSeqList]
  repeat' first
    | with_reducible apply packPost1_seq_slt
    | (with_reducible apply packPost1_assign_slt h32 h300) <;> decide
    | (with_reducible apply packPost1_store_slt h32 h300) <;> decide
    | (with_reducible apply packPost1_if_slt h32 h300); decide; decide
    | (with_reducible apply packPost1_for_slt h32 h300)
        ; decide; decide; decide; decide; decide; decide
    | with_reducible exact hA

lemma hBuildPackSt7Params_maxConst {Bnd : ℕ} (m : ℕ) (hD : lanePackDPrime m < Bnd) :
    (hBuildPackSt7Params m).maxConst < Bnd := by
  have hJ : lanePackJ (2 ^ m) < Bnd := lt_trans (pp1_J_lt_dPrime m) hD
  have h12 : 12 < Bnd := lt_trans (packColor_twelve_lt_lanePackJ m) hJ
  have h3 : 3 < Bnd := by omega
  have h1 : 1 < Bnd := by omega
  have h0 : 0 < Bnd := by omega
  have hPB : lanePackBits m < Bnd := lt_trans (packPost1_packBits_lt_J m) hJ
  have hLog : Nat.log 2 (lanePackJ (2 ^ m)) < Bnd := by
    have : Nat.log 2 (lanePackJ (2 ^ m)) ≤ lanePackBits m := by unfold lanePackBits; omega
    omega
  have hpcF : packSt7PadCount m false < Bnd := lt_of_le_of_lt (pp1_padCount_le m false) hD
  have hpcT : packSt7PadCount m true < Bnd := lt_of_le_of_lt (pp1_padCount_le m true) hD
  have hA : (packSt7InitA m).maxConst < Bnd := by
    dsimp only [packSt7InitA, mSeqList]
    refine packPost1_seq_mc (packPost1_if_mc h3 (by decide)
      (packPost1_assign_mc_lt hpcF) (packPost1_assign_mc_lt hpcT)) ?_
    refine packPost1_seq_mc (packPost1_assign_mc_lt (by simp only [HExpr.maxConst]; omega)) ?_
    refine packPost1_seq_mc (packPost1_assign_mc h3 (by decide)) ?_
    refine packPost1_seq_mc (packPost1_assign_mc h3 (by decide)) ?_
    refine packPost1_seq_mc (packPost1_assign_mc_lt (by simp only [HExpr.maxConst]; omega)) ?_
    refine packPost1_seq_mc (packPost1_assign_mc h3 (by decide)) ?_
    exact packPost1_assign_mc h3 (by decide)
  dsimp only [hBuildPackSt7Params, packSt7Zero, packSt7InitB, packSt7VBody, packSt7GBody,
    packSt7GPrep, packSt7WriteHdr, packSt7NBody, mSeqList]
  repeat' first
    | with_reducible apply packPost1_seq_mc
    | (with_reducible apply packPost1_assign_mc h3); decide
    | (with_reducible apply packPost1_store_mc h3) <;> decide
    | (with_reducible apply packPost1_if_mc h3); decide
    | (with_reducible apply packPost1_for_mc_lt h1); exact h0; exact h0
    | with_reducible exact hA

private lemma pp1_eval_st7Zero {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (hp0 rem : ℕ) (hwm : ∀ x, wm x < 2 ^ w) (hHp : wm dvHeap = hp0) (hrem : 250 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc packSt7Zero wm om rem = some (wm', om, rem') ∧
      rem - 250 ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧
      wm' dvP2 = 0 ∧ wm' dvWorkA = hp0 ∧ wm' dvWorkB = hp0 ∧ wm' dvWorkC = hp0 ∧
      wm' dvTmpD = 0 ∧
      (∀ x, 32 ≤ x → x ∉ ([dvP2, dvWorkA, dvWorkB, dvWorkC, dvTmpD] : List ℕ) →
        wm' x = wm x) := by
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  obtain ⟨w1, r1, e1, hr1, hm1, hv1, hf1⟩ := packPost1_a_c (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvP2 0 rem hwm (Nat.two_pow_pos w) (by omega)
  have hh1 : w1 dvHeap = hp0 := (hf1 _ (by decide) (by decide)).trans hHp
  obtain ⟨w2, r2, e2, hr2, hm2, hv2, hf2⟩ := packPost1_a_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvWorkA dvHeap r1 (by decide) hm1 hh1 (by omega)
  have hh2 : w2 dvHeap = hp0 := (hf2 _ (by decide) (by decide)).trans hh1
  obtain ⟨w3, r3, e3, hr3, hm3, hv3, hf3⟩ := packPost1_a_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvWorkB dvHeap r2 (by decide) hm2 hh2 (by omega)
  have hh3 : w3 dvHeap = hp0 := (hf3 _ (by decide) (by decide)).trans hh2
  obtain ⟨w4, r4, e4, hr4, hm4, hv4, hf4⟩ := packPost1_a_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvWorkC dvHeap r3 (by decide) hm3 hh3 (by omega)
  obtain ⟨w5, r5, e5, hr5, hm5, hv5, hf5⟩ := packPost1_a_c (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvTmpD 0 r4 hm4 (Nat.two_pow_pos w) (by omega)
  refine ⟨w5, r5, hMemStmt_seq_eq hw1 hwm e1 (hMemStmt_seq_eq hw1 hm1 e2
    (hMemStmt_seq_eq hw1 hm2 e3 (hMemStmt_seq_eq hw1 hm3 e4 e5))), by omega, hm5,
    (hf5 _ (by decide) (by decide)).trans ((hf4 _ (by decide) (by decide)).trans
      ((hf3 _ (by decide) (by decide)).trans ((hf2 _ (by decide) (by decide)).trans hv1))),
    (hf5 _ (by decide) (by decide)).trans ((hf4 _ (by decide) (by decide)).trans
      ((hf3 _ (by decide) (by decide)).trans hv2)),
    (hf5 _ (by decide) (by decide)).trans ((hf4 _ (by decide) (by decide)).trans hv3),
    (hf5 _ (by decide) (by decide)).trans hv4, hv5,
    fun x hx hn => (hf5 x hx (packPost1_ne_of_not_mem (by decide) hn)).trans
      ((hf4 x hx (packPost1_ne_of_not_mem (by decide) hn)).trans
        ((hf3 x hx (packPost1_ne_of_not_mem (by decide) hn)).trans
          ((hf2 x hx (packPost1_ne_of_not_mem (by decide) hn)).trans
            (hf1 x hx (packPost1_ne_of_not_mem (by decide) hn)))))⟩

private lemma pp1_eval_st7InitA {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (m nX L'' : ℕ) (ℓ : Bool) (rem : ℕ) (hwm : ∀ x, wm x < 2 ^ w)
    (hNX : wm dvCurNX = nX) (hL : wm dvCurL = lanePackBits m + L'')
    (hLay : wm dvLayoutL = if ℓ then 1 else 0)
    (hL''_w : L'' < w) (hLog_w : Nat.log 2 (lanePackJ (2 ^ m)) < w)
    (hpc_h : packSt7PadCount m ℓ < 2 ^ (w - 1))
    (hV_w : nX * lanePackJ (2 ^ m) * 2 ^ L'' < 2 ^ w)
    (hZ_w : nX * lanePackJ (2 ^ m) * 2 ^ L'' * packSt7PadCount m ℓ < 2 ^ w)
    (hrem : 66 * w + 780 ≤ rem) :
    let pc := packSt7PadCount m ℓ
    let nB := nX * lanePackJ (2 ^ m)
    let G2 := 2 ^ L''
    ∃ wm' rem',
      evalMemStmt w R A u Dc (packSt7InitA m) wm om rem = some (wm', om, rem') ∧
      rem - (66 * w + 780) ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧
      wm' dvTmp1 = pc ∧ wm' dvTmp2 = L'' ∧ wm' dvTmp3 = G2 ∧
      wm' dvTmp4 = nB ∧ wm' dvP2 = nB * G2 ∧ wm' dvTmpD = nB * G2 * pc ∧
      (∀ x, 32 ≤ x → x ∉ ([dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvP2, dvTmpD] : List ℕ) →
        wm' x = wm x) := by
  intro pc nB G2
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have hpe := packPost1_two_pow_eq hw
  have hpc_w : pc < 2 ^ w := by omega
  have hG2_w : 1 * 2 ^ L'' < 2 ^ w := by
    rw [Nat.one_mul]; exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hL''_w
  have hnB_w : nX * 2 ^ Nat.log 2 (lanePackJ (2 ^ m)) < 2 ^ w := by
    rw [← packColor_lanePackJ_eq_pow]
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos L'')) hV_w
  obtain ⟨w0, r0, e0, hr0, hm0, hf0⟩ := packPost1_if_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om)
    hw dvLayoutL (hAssign dvTmp1 (eC (packSt7PadCount m false)))
    (hAssign dvTmp1 (eC (packSt7PadCount m true))) rem (by decide) hwm hLay (by omega)
  have hbr : (if (if ℓ then 1 else 0) = 0 then hAssign dvTmp1 (eC (packSt7PadCount m false))
      else hAssign dvTmp1 (eC (packSt7PadCount m true))) = hAssign dvTmp1 (eC pc) := by
    cases ℓ <;> rfl
  rw [hbr] at e0
  obtain ⟨w1, r1, e1', hr1, hm1, hv1, hf1'⟩ := packPost1_a_c (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvTmp1 pc r0 hm0 hpc_w (by omega)
  have e1 := e0.trans e1'
  have hf1 : ∀ x, 32 ≤ x → x ≠ dvTmp1 → w1 x = wm x := fun x hx hn =>
    (hf1' x hx hn).trans (hf0 x hx)
  obtain ⟨w2, r2, e2, hr2, hm2, hv2, hf2⟩ := packPost1_a_sub_c (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvTmp2 dvCurL (lanePackBits m) r1 (by decide) hm1
    ((hf1 _ (by decide) (by decide)).trans hL) (Nat.le_add_right _ _) (by omega)
  have hv2' : w2 dvTmp2 = L'' := hv2.trans (Nat.add_sub_cancel_left _ _)
  obtain ⟨w3, r3, e3, hr3, hm3, hv3, hf3⟩ := packPost1_a_c (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvTmp3 1 r2 hm2 (Nat.one_lt_two_pow (by omega)) (by omega)
  obtain ⟨w4, r4, e4, hr4, hm4, hv4, hf4⟩ := packPost1_a_shl_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvTmp3 dvTmp3 dvTmp2 r3 (by decide) (by decide) hm3 hv3
    ((hf3 _ (by decide) (by decide)).trans hv2') hL''_w hG2_w (by omega)
  have hv4' : w4 dvTmp3 = G2 := hv4.trans (Nat.one_mul _)
  have hNX4 : w4 dvCurNX = nX :=
    (hf4 _ (by decide) (by decide)).trans ((hf3 _ (by decide) (by decide)).trans
      ((hf2 _ (by decide) (by decide)).trans ((hf1 _ (by decide) (by decide)).trans hNX)))
  obtain ⟨w5, r5, e5, hr5, hm5, hv5, hf5⟩ := packPost1_a_shl_c (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvTmp4 dvCurNX (Nat.log 2 (lanePackJ (2 ^ m))) r4 (by decide) hm4 hNX4
    hLog_w hnB_w (by omega)
  have hv5' : w5 dvTmp4 = nB := by rw [hv5, ← packColor_lanePackJ_eq_pow]
  have ht2_5 : w5 dvTmp2 = L'' :=
    (hf5 _ (by decide) (by decide)).trans ((hf4 _ (by decide) (by decide)).trans
      ((hf3 _ (by decide) (by decide)).trans hv2'))
  obtain ⟨w6, r6, e6, hr6, hm6, hv6, hf6⟩ := packPost1_a_shl_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvP2 dvTmp4 dvTmp2 r5 (by decide) (by decide) hm5 hv5' ht2_5 hL''_w hV_w
    (by omega)
  have ht1_6 : w6 dvTmp1 = pc :=
    (hf6 _ (by decide) (by decide)).trans ((hf5 _ (by decide) (by decide)).trans
      ((hf4 _ (by decide) (by decide)).trans ((hf3 _ (by decide) (by decide)).trans
        ((hf2 _ (by decide) (by decide)).trans hv1))))
  obtain ⟨w7, r7, e7, hr7, hm7, hv7, hf7⟩ := packPost1_a_mul_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvTmpD dvP2 dvTmp1 r6 (by decide) (by decide) hm6 hv6 ht1_6 hpc_h hZ_w
    (by omega)
  have hseq := hMemStmt_seq_eq hw1 hwm e1 (hMemStmt_seq_eq hw1 hm1 e2
    (hMemStmt_seq_eq hw1 hm2 e3 (hMemStmt_seq_eq hw1 hm3 e4
      (hMemStmt_seq_eq hw1 hm4 e5 (hMemStmt_seq_eq hw1 hm5 e6 e7)))))
  refine ⟨w7, r7, hseq, by omega, hm7,
    (hf7 _ (by decide) (by decide)).trans ht1_6,
    (hf7 _ (by decide) (by decide)).trans ((hf6 _ (by decide) (by decide)).trans ht2_5),
    (hf7 _ (by decide) (by decide)).trans ((hf6 _ (by decide) (by decide)).trans
      ((hf5 _ (by decide) (by decide)).trans hv4')),
    (hf7 _ (by decide) (by decide)).trans ((hf6 _ (by decide) (by decide)).trans hv5'),
    (hf7 _ (by decide) (by decide)).trans hv6, hv7,
    fun x hx hn => (hf7 x hx (packPost1_ne_of_not_mem (by decide) hn)).trans
      ((hf6 x hx (packPost1_ne_of_not_mem (by decide) hn)).trans
        ((hf5 x hx (packPost1_ne_of_not_mem (by decide) hn)).trans
          ((hf4 x hx (packPost1_ne_of_not_mem (by decide) hn)).trans
            ((hf3 x hx (packPost1_ne_of_not_mem (by decide) hn)).trans
              ((hf2 x hx (packPost1_ne_of_not_mem (by decide) hn)).trans
                (hf1 x hx (packPost1_ne_of_not_mem (by decide) hn)))))))⟩

private lemma pp1_eval_st7InitB {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (hp0 numV numZ rem : ℕ) (hwm : ∀ x, wm x < 2 ^ w)
    (hHp : wm dvHeap = hp0) (hV : wm dvP2 = numV) (hZ : wm dvTmpD = numZ)
    (hEnd : hp0 + 4 * numV + 4 * numZ < 2 ^ w) (hrem : 66 * w + 800 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc packSt7InitB wm om rem = some (wm', om, rem') ∧
      rem - (66 * w + 800) ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧
      wm' dvWorkA = hp0 ∧ wm' dvWorkB = hp0 + 2 * numV ∧
      wm' dvWorkC = hp0 + 4 * numV ∧ wm' dvTmp5 = hp0 + 4 * numV + 3 * numZ ∧
      wm' dvHeap = hp0 + 4 * numV + 4 * numZ ∧
      (∀ x, 32 ≤ x → x ∉ ([dvWorkA, dvWorkB, dvWorkC, dvTmp5, dvScore0, dvHeap] : List ℕ) →
        wm' x = wm x) := by
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have h256 := packPost1_256_half hw
  obtain ⟨w1, r1, e1, hr1, hm1, hv1, hf1⟩ := packPost1_a_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvWorkA dvHeap rem (by decide) hwm hHp (by omega)
  have hV1 : w1 dvP2 = numV := (hf1 _ (by decide) (by decide)).trans hV
  obtain ⟨w2, r2, e2, hr2, hm2, hv2, hf2⟩ := packPost1_a_add_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvScore0 dvP2 dvP2 r1 (by decide) (by decide) hm1 hV1 hV1 (by omega) (by omega)
  obtain ⟨w3, r3, e3, hr3, hm3, hv3, hf3⟩ := packPost1_a_add_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvWorkB dvWorkA dvScore0 r2 (by decide) (by decide) hm2
    ((hf2 _ (by decide) (by decide)).trans hv1) hv2 (by omega) (by omega)
  obtain ⟨w4, r4, e4, hr4, hm4, hv4, hf4⟩ := packPost1_a_add_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvWorkC dvWorkB dvScore0 r3 (by decide) (by decide) hm3 hv3
    ((hf3 _ (by decide) (by decide)).trans hv2) (by omega) (by omega)
  have hZ4 : w4 dvTmpD = numZ :=
    (hf4 _ (by decide) (by decide)).trans ((hf3 _ (by decide) (by decide)).trans
      ((hf2 _ (by decide) (by decide)).trans ((hf1 _ (by decide) (by decide)).trans hZ)))
  obtain ⟨w5, r5, e5, hr5, hm5, hv5, hf5⟩ := packPost1_a_mul_c (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvScore0 dvTmpD 3 r4 (by decide) hm4 hZ4 (by omega) (by omega) (by omega)
  obtain ⟨w6, r6, e6, hr6, hm6, hv6, hf6⟩ := packPost1_a_add_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvTmp5 dvWorkC dvScore0 r5 (by decide) (by decide) hm5
    ((hf5 _ (by decide) (by decide)).trans hv4) hv5 (by omega) (by omega)
  have hZ6 : w6 dvTmpD = numZ :=
    (hf6 _ (by decide) (by decide)).trans ((hf5 _ (by decide) (by decide)).trans hZ4)
  obtain ⟨w7, r7, e7, hr7, hm7, hv7, hf7⟩ := packPost1_a_add_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvHeap dvTmp5 dvTmpD r6 (by decide) (by decide) hm6 hv6 hZ6 (by omega) (by omega)
  have hseq := hMemStmt_seq_eq hw1 hwm e1 (hMemStmt_seq_eq hw1 hm1 e2
    (hMemStmt_seq_eq hw1 hm2 e3 (hMemStmt_seq_eq hw1 hm3 e4
      (hMemStmt_seq_eq hw1 hm4 e5 (hMemStmt_seq_eq hw1 hm5 e6 e7)))))
  refine ⟨w7, r7, hseq, by omega, hm7,
    (hf7 _ (by decide) (by decide)).trans ((hf6 _ (by decide) (by decide)).trans
      ((hf5 _ (by decide) (by decide)).trans ((hf4 _ (by decide) (by decide)).trans
        ((hf3 _ (by decide) (by decide)).trans ((hf2 _ (by decide) (by decide)).trans hv1))))),
    by have := (hf7 dvWorkB (by decide) (by decide)).trans
         ((hf6 _ (by decide) (by decide)).trans ((hf5 _ (by decide) (by decide)).trans
           ((hf4 _ (by decide) (by decide)).trans hv3))); omega,
    by have := (hf7 dvWorkC (by decide) (by decide)).trans
         ((hf6 _ (by decide) (by decide)).trans ((hf5 _ (by decide) (by decide)).trans hv4))
       omega,
    by have := (hf7 dvTmp5 (by decide) (by decide)).trans hv6; omega,
    by omega,
    fun x hx hn => (hf7 x hx (packPost1_ne_of_not_mem (by decide) hn)).trans
      ((hf6 x hx (packPost1_ne_of_not_mem (by decide) hn)).trans
        ((hf5 x hx (packPost1_ne_of_not_mem (by decide) hn)).trans
          ((hf4 x hx (packPost1_ne_of_not_mem (by decide) hn)).trans
            ((hf3 x hx (packPost1_ne_of_not_mem (by decide) hn)).trans
              ((hf2 x hx (packPost1_ne_of_not_mem (by decide) hn)).trans
                (hf1 x hx (packPost1_ne_of_not_mem (by decide) hn)))))))⟩

private lemma pp1_eval_st7WriteHdr {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (hdrS ptrS : ℕ) (hhS : 32 ≤ hdrS ∧ hdrS < 300) (hpS : 32 ≤ ptrS ∧ ptrS < 300)
    (hnh : hdrS ≠ dvScore0) (hnp : ptrS ≠ dvScore0)
    (hdr k ptr pc rem : ℕ) (hwm : ∀ x, wm x < 2 ^ w)
    (hh : wm hdrS = hdr) (hk : wm dvTmp7 = k) (hp : wm ptrS = ptr) (hpc : wm dvTmp1 = pc)
    (h300 : 300 ≤ hdr) (hlt : hdr + 2 * k + 1 < 2 ^ w) (hrem : 460 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (packSt7WriteHdr hdrS ptrS) wm om rem = some (wm', om, rem') ∧
      rem - 460 ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧
      wm' (hdr + 2 * k) = ptr ∧ wm' (hdr + 2 * k + 1) = pc ∧
      (∀ x, 32 ≤ x → x ≠ dvScore0 → (x < hdr + 2 * k ∨ hdr + 2 * k + 2 ≤ x) → wm' x = wm x) := by
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  obtain ⟨w1, r1, e1, hr1, hm1, hv1, hf1⟩ := packPost1_a_add_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvScore0 dvTmp7 dvTmp7 rem (by decide) (by decide) hwm hk hk (by omega) (by omega)
  obtain ⟨w2, r2, e2, hr2, hm2, hv2, hf2⟩ := packPost1_a_add_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvScore0 hdrS dvScore0 r1 hhS (by decide) hm1
    ((hf1 _ hhS.1 hnh).trans hh) hv1 (by omega) (by omega)
  have hv2' : w2 dvScore0 = hdr + 2 * k := by omega
  have hp2 : w2 ptrS = ptr := (hf2 _ hpS.1 hnp).trans ((hf1 _ hpS.1 hnp).trans hp)
  obtain ⟨w3, r3, e3, hr3, hm3, hv3, hf3⟩ := packPost1_s_v_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvScore0 ptrS r2 (by decide) hpS hm2 hv2' hp2 (by omega)
  have hs3 : w3 dvScore0 = hdr + 2 * k :=
    (hf3 _ (by decide) (packPost1_ne_300 (by decide) (by omega))).trans hv2'
  have hpc3 : w3 dvTmp1 = pc :=
    (hf3 _ (by decide) (packPost1_ne_300 (by decide) (by omega))).trans
      ((hf2 _ (by decide) (by decide)).trans ((hf1 _ (by decide) (by decide)).trans hpc))
  obtain ⟨w4, r4, e4, hr4, hm4, hv4, hf4⟩ := packPost1_s_add_c_v (R := R) (A := A) (u := u)
    (Dc := Dc)
    (om := om) hw dvScore0 1 dvTmp1 r3 (by decide) (by decide) hm3 hs3 hlt hpc3 (by omega)
  refine ⟨w4, r4, hMemStmt_seq_eq hw1 hwm e1 (hMemStmt_seq_eq hw1 hm1 e2
    (hMemStmt_seq_eq hw1 hm2 e3 e4)), by omega, hm4,
    (hf4 _ (by omega) (by omega)).trans hv3, hv4,
    fun x hx hns hrg => (hf4 x hx (by omega)).trans ((hf3 x hx (by omega)).trans
      ((hf2 x hx hns).trans (hf1 x hx hns)))⟩

private lemma pp1_eval_st7GPrep {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (v v' g L'' pc zOD rem : ℕ) (hwm : ∀ x, wm x < 2 ^ w)
    (hv : wm dvI = v) (hv' : wm dvTmp6 = v') (hg : wm dvJ = g)
    (hL : wm dvTmp2 = L'') (hpc : wm dvTmp1 = pc) (hzOD : wm dvTmp5 = zOD)
    (hL_w : L'' < w) (hpc_h : pc < 2 ^ (w - 1))
    (hk_w : v * 2 ^ L'' + g < 2 ^ w) (hk'_w : v' * 2 ^ L'' + g < 2 ^ w)
    (ho_w : zOD + (v * 2 ^ L'' + g) * pc < 2 ^ w)
    (hi_w : zOD + (v' * 2 ^ L'' + g) * pc < 2 ^ w)
    (hrem : 132 * w + 1020 ≤ rem) :
    let k := v * 2 ^ L'' + g
    let k' := v' * 2 ^ L'' + g
    ∃ wm' rem',
      evalMemStmt w R A u Dc packSt7GPrep wm om rem = some (wm', om, rem') ∧
      rem - (132 * w + 1020) ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧
      wm' dvTmp7 = k ∧ wm' dvTmp8 = k' ∧
      wm' dvAcc1 = zOD + k * pc ∧ wm' dvAcc2 = zOD + k' * pc ∧
      (∀ x, 32 ≤ x → x ∉ ([dvTmp7, dvTmp8, dvAcc1, dvAcc2] : List ℕ) → wm' x = wm x) := by
  intro k k'
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  obtain ⟨w1, r1, e1, hr1, hm1, hv1, hf1⟩ := packPost1_a_shl_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvTmp7 dvI dvTmp2 rem (by decide) (by decide) hwm hv hL hL_w (by omega) (by omega)
  obtain ⟨w2, r2, e2, hr2, hm2, hv2, hf2⟩ := packPost1_a_add_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvTmp7 dvTmp7 dvJ r1 (by decide) (by decide) hm1 hv1
    ((hf1 _ (by decide) (by decide)).trans hg) hk_w (by omega)
  have hf02 : ∀ x, 32 ≤ x → x ≠ dvTmp7 → w2 x = wm x := fun x hx h =>
    (hf2 x hx h).trans (hf1 x hx h)
  obtain ⟨w3, r3, e3, hr3, hm3, hv3, hf3⟩ := packPost1_a_shl_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvTmp8 dvTmp6 dvTmp2 r2 (by decide) (by decide) hm2
    ((hf02 _ (by decide) (by decide)).trans hv') ((hf02 _ (by decide) (by decide)).trans hL)
    hL_w (by omega) (by omega)
  obtain ⟨w4, r4, e4, hr4, hm4, hv4, hf4⟩ := packPost1_a_add_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvTmp8 dvTmp8 dvJ r3 (by decide) (by decide) hm3 hv3
    ((hf3 _ (by decide) (by decide)).trans ((hf02 _ (by decide) (by decide)).trans hg))
    hk'_w (by omega)
  have hf04 : ∀ x, 32 ≤ x → x ≠ dvTmp7 → x ≠ dvTmp8 → w4 x = wm x := fun x hx h7 h8 =>
    (hf4 x hx h8).trans ((hf3 x hx h8).trans (hf02 x hx h7))
  have hk4 : w4 dvTmp7 = v * 2 ^ L'' + g :=
    (hf4 _ (by decide) (by decide)).trans ((hf3 _ (by decide) (by decide)).trans hv2)
  obtain ⟨w5, r5, e5, hr5, hm5, hv5, hf5⟩ := packPost1_a_mul_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvAcc1 dvTmp7 dvTmp1 r4 (by decide) (by decide) hm4 hk4
    ((hf04 _ (by decide) (by decide) (by decide)).trans hpc) hpc_h (by omega) (by omega)
  have hzOD5 : w5 dvTmp5 = zOD := (hf5 _ (by decide) (by decide)).trans
    ((hf04 _ (by decide) (by decide) (by decide)).trans hzOD)
  obtain ⟨w6, r6, e6, hr6, hm6, hv6, hf6⟩ := packPost1_a_add_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvAcc1 dvTmp5 dvAcc1 r5 (by decide) (by decide) hm5 hzOD5 hv5 ho_w (by omega)
  have hf46 : ∀ x, 32 ≤ x → x ≠ dvAcc1 → w6 x = w4 x := fun x hx h =>
    (hf6 x hx h).trans (hf5 x hx h)
  have hpc6 : w6 dvTmp1 = pc := (hf46 _ (by decide) (by decide)).trans
    ((hf04 _ (by decide) (by decide) (by decide)).trans hpc)
  obtain ⟨w7, r7, e7, hr7, hm7, hv7, hf7⟩ := packPost1_a_mul_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvAcc2 dvTmp8 dvTmp1 r6 (by decide) (by decide) hm6
    ((hf46 _ (by decide) (by decide)).trans hv4) hpc6 hpc_h (by omega) (by omega)
  obtain ⟨w8, r8, e8, hr8, hm8, hv8, hf8⟩ := packPost1_a_add_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvAcc2 dvTmp5 dvAcc2 r7 (by decide) (by decide) hm7
    ((hf7 _ (by decide) (by decide)).trans ((hf46 _ (by decide) (by decide)).trans
      ((hf04 _ (by decide) (by decide) (by decide)).trans hzOD)))
    hv7 hi_w (by omega)
  have hf68 : ∀ x, 32 ≤ x → x ≠ dvAcc2 → w8 x = w6 x := fun x hx h =>
    (hf8 x hx h).trans (hf7 x hx h)
  have hseq := hMemStmt_seq_eq hw1 hwm e1 (hMemStmt_seq_eq hw1 hm1 e2
    (hMemStmt_seq_eq hw1 hm2 e3 (hMemStmt_seq_eq hw1 hm3 e4
      (hMemStmt_seq_eq hw1 hm4 e5 (hMemStmt_seq_eq hw1 hm5 e6
        (hMemStmt_seq_eq hw1 hm6 e7 e8))))))
  refine ⟨w8, r8, hseq, by omega, hm8,
    (hf68 _ (by decide) (by decide)).trans ((hf46 _ (by decide) (by decide)).trans hk4),
    (hf68 _ (by decide) (by decide)).trans ((hf46 _ (by decide) (by decide)).trans hv4),
    (hf68 _ (by decide) (by decide)).trans hv6, hv8,
    fun x hx hn => (hf68 x hx (packPost1_ne_of_not_mem (by decide) hn)).trans
      ((hf46 x hx (packPost1_ne_of_not_mem (by decide) hn)).trans
        (hf04 x hx (packPost1_ne_of_not_mem (by decide) hn)
          (packPost1_ne_of_not_mem (by decide) hn)))⟩

private lemma pp1_eval_st7NBody {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (outP zAI k k' G2 n z rem : ℕ) (hwm : ∀ x, wm x < 2 ^ w)
    (ho : wm dvAcc1 = outP) (hz : wm dvAcc2 = z) (hn : wm dvQ = n)
    (hAI : wm dvWorkC = zAI) (hk : wm dvTmp7 = k) (hk' : wm dvTmp8 = k') (hG : wm dvTmp3 = G2)
    (hAI300 : 300 ≤ zAI) (hdisj : zAI + 3 * z + 3 ≤ outP)
    (ho_w : outP + n < 2 ^ w) (hzG_w : z + G2 < 2 ^ w) (hrem : 66 * w + 900 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc packSt7NBody wm om rem = some (wm', om, rem') ∧
      rem - (66 * w + 900) ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧
      wm' dvAcc2 = z + G2 ∧ wm' (outP + n) = z ∧
      wm' (zAI + 3 * z) = k ∧ wm' (zAI + 3 * z + 1) = k' ∧ wm' (zAI + 3 * z + 2) = 0 ∧
      (∀ x, 32 ≤ x → x ≠ dvAcc2 → x ≠ dvScore0 → x ≠ outP + n →
        (x < zAI + 3 * z ∨ zAI + 3 * z + 3 ≤ x) → wm' x = wm x) := by
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have h256 := packPost1_256_half hw
  have ho300 : 300 ≤ outP + n := by omega
  have ha300 : 300 ≤ zAI + 3 * z := by omega
  obtain ⟨w1, r1, e1, hr1, hm1, hv1, hf1⟩ := packPost1_s_add_v_v (R := R) (A := A) (u := u)
    (Dc := Dc)
    (om := om) hw dvAcc1 dvQ dvAcc2 rem (by decide) (by decide) (by decide) hwm ho hn ho_w hz
    (by omega)
  have hz1 : w1 dvAcc2 = z := (hf1 _ (by decide) (packPost1_ne_300 (by decide) ho300)).trans hz
  obtain ⟨w2, r2, e2, hr2, hm2, hv2, hf2⟩ := packPost1_a_mul_c (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvScore0 dvAcc2 3 r1 (by decide) hm1 hz1 (by omega) (by omega) (by omega)
  have hAI2 : w2 dvWorkC = zAI := (hf2 _ (by decide) (by decide)).trans
    ((hf1 _ (by decide) (packPost1_ne_300 (by decide) ho300)).trans hAI)
  obtain ⟨w3, r3, e3, hr3, hm3, hv3, hf3⟩ := packPost1_a_add_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvScore0 dvWorkC dvScore0 r2 (by decide) (by decide) hm2 hAI2 hv2
    (by omega) (by omega)
  have hv3' : w3 dvScore0 = zAI + 3 * z := by omega
  have hreg3 : ∀ s, 32 ≤ s → s < 300 → s ≠ dvScore0 → w3 s = wm s := fun s h1 h2 hs =>
    (hf3 s h1 hs).trans ((hf2 s h1 hs).trans (hf1 s h1 (packPost1_ne_300 h2 ho300)))
  obtain ⟨w4, r4, e4, hr4, hm4, hv4, hf4⟩ := packPost1_s_v_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvScore0 dvTmp7 r3 (by decide) (by decide) hm3 hv3'
    ((hreg3 _ (by decide) (by decide) (by decide)).trans hk) (by omega)
  obtain ⟨w5, r5, e5, hr5, hm5, hv5, hf5⟩ := packPost1_s_add_c_v (R := R) (A := A) (u := u)
    (Dc := Dc)
    (om := om) hw dvScore0 1 dvTmp8 r4 (by decide) (by decide) hm4
    ((hf4 _ (by decide) (packPost1_ne_300 (by decide) ha300)).trans hv3') (by omega)
    ((hf4 _ (by decide) (packPost1_ne_300 (by decide) ha300)).trans
      ((hreg3 _ (by decide) (by decide) (by decide)).trans hk')) (by omega)
  obtain ⟨w6, r6, e6, hr6, hm6, hv6, hf6⟩ := packPost1_s_add_c_c (R := R) (A := A) (u := u)
    (Dc := Dc)
    (om := om) hw dvScore0 2 0 r5 (by decide) hm5
    ((hf5 _ (by decide) (packPost1_ne_300 (by decide) (by omega))).trans
      ((hf4 _ (by decide) (packPost1_ne_300 (by decide) ha300)).trans hv3'))
    (by omega) (Nat.two_pow_pos w) (by omega)
  have hf36 : ∀ x, 32 ≤ x → (x < zAI + 3 * z ∨ zAI + 3 * z + 3 ≤ x) → w6 x = w3 x :=
    fun x hx hrg => (hf6 x hx (by omega)).trans ((hf5 x hx (by omega)).trans (hf4 x hx (by omega)))
  have hz6 : w6 dvAcc2 = z := (hf36 _ (by decide) (Or.inl (by dsimp [dvAcc2]; omega))).trans
    ((hreg3 _ (by decide) (by decide) (by decide)).trans hz)
  have hG6 : w6 dvTmp3 = G2 := (hf36 _ (by decide) (Or.inl (by dsimp [dvTmp3]; omega))).trans
    ((hreg3 _ (by decide) (by decide) (by decide)).trans hG)
  obtain ⟨w7, r7, e7, hr7, hm7, hv7, hf7⟩ := packPost1_a_add_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvAcc2 dvAcc2 dvTmp3 r6 (by decide) (by decide) hm6 hz6 hG6 hzG_w (by omega)
  have hseq := hMemStmt_seq_eq hw1 hwm e1 (hMemStmt_seq_eq hw1 hm1 e2
    (hMemStmt_seq_eq hw1 hm2 e3 (hMemStmt_seq_eq hw1 hm3 e4
      (hMemStmt_seq_eq hw1 hm4 e5 (hMemStmt_seq_eq hw1 hm5 e6 e7)))))
  refine ⟨w7, r7, hseq, by omega, hm7, hv7,
    (hf7 _ (by omega) (packPost1_ne_300' (by decide) ho300)).trans
      ((hf36 _ (by omega) (Or.inr (by omega))).trans
        ((hf3 _ (by omega) (packPost1_ne_300' (by decide) ho300)).trans
          ((hf2 _ (by omega) (packPost1_ne_300' (by decide) ho300)).trans hv1))),
    (hf7 _ (by omega) (packPost1_ne_300' (by decide) ha300)).trans
      ((hf6 _ (by omega) (by omega)).trans ((hf5 _ (by omega) (by omega)).trans hv4)),
    (hf7 _ (by omega) (packPost1_ne_300' (by decide) (by omega))).trans
      ((hf6 _ (by omega) (by omega)).trans hv5),
    (hf7 _ (by omega) (packPost1_ne_300' (by decide) (by omega))).trans hv6,
    fun x hx ha hs hno hrg => (hf7 x hx ha).trans ((hf36 x hx hrg).trans
      ((hf3 x hx hs).trans ((hf2 x hx hs).trans (hf1 x hx hno))))⟩

private lemma pp1_eval_st7NLoop {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (outP zAI k k' G2 pc v g rem : ℕ) (hwm : ∀ x, wm x < 2 ^ w)
    (ho : wm dvAcc1 = outP) (hz0 : wm dvAcc2 = v * pc * G2 + g)
    (hpc : wm dvTmp1 = pc) (hAI : wm dvWorkC = zAI)
    (hk : wm dvTmp7 = k) (hk' : wm dvTmp8 = k') (hG : wm dvTmp3 = G2)
    (hG_pos : 0 < G2) (hAI300 : 300 ≤ zAI) (ho300 : 300 ≤ outP)
    (hdisj : ∀ n < pc, zAI + 3 * ((v * pc + n) * G2 + g) + 3 ≤ outP)
    (ho_w : outP + pc < 2 ^ w) (hzEnd_w : (v * pc + pc) * G2 + g < 2 ^ w)
    (hrem : 150 + pc * (66 * w + 1074) ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hForRange dvQ dvQBnd (eC 0) (eV dvTmp1) packSt7NBody) wm om rem =
        some (wm', om, rem') ∧
      rem - (150 + pc * (66 * w + 1074)) ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧
      (∀ n < pc, wm' (outP + n) = (v * pc + n) * G2 + g) ∧
      (∀ n < pc, let z := (v * pc + n) * G2 + g
        wm' (zAI + 3 * z) = k ∧ wm' (zAI + 3 * z + 1) = k' ∧ wm' (zAI + 3 * z + 2) = 0) ∧
      (∀ x, 32 ≤ x → x ∉ ([dvQ, dvQBnd, dvAcc2, dvScore0] : List ℕ) →
        (x < outP ∨ outP + pc ≤ x) →
        (∀ n < pc, x < zAI + 3 * ((v * pc + n) * G2 + g) ∨
          zAI + 3 * ((v * pc + n) * G2 + g) + 3 ≤ x) →
        wm' x = wm x) := by
  let cl : List ℕ := [dvQ, dvQBnd, dvAcc2, dvScore0]
  let zf : ℕ → ℕ := fun n => (v * pc + n) * G2 + g
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun t wt =>
    wt dvAcc2 = zf t ∧
    (∀ n < t, wt (outP + n) = zf n) ∧
    (∀ n < t, wt (zAI + 3 * zf n) = k ∧ wt (zAI + 3 * zf n + 1) = k' ∧
      wt (zAI + 3 * zf n + 2) = 0) ∧
    (∀ x, 32 ≤ x → x ∉ cl → (x < outP ∨ outP + pc ≤ x) →
      (∀ n < pc, x < zAI + 3 * zf n ∨ zAI + 3 * zf n + 3 ≤ x) → wt x = wm x)
  have hreg : ∀ {wt : ℕ → ℕ},
      (∀ x, 32 ≤ x → x ∉ cl → (x < outP ∨ outP + pc ≤ x) →
        (∀ n < pc, x < zAI + 3 * zf n ∨ zAI + 3 * zf n + 3 ≤ x) → wt x = wm x) →
      ∀ s, 32 ≤ s → s < 300 → s ∉ cl → wt s = wm s := fun hf s h1 h2 hn =>
    hf s h1 hn (Or.inl (lt_of_lt_of_le h2 ho300))
      (fun n _ => Or.inl (lt_of_lt_of_le h2 (le_trans hAI300 (Nat.le_add_right _ _))))
  obtain ⟨wm', rem', hev, hr, hwm', hI⟩ := packPost1_for0_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvQ dvQBnd dvTmp1 (by decide) (by decide) (by decide) (by decide) (by decide)
    packSt7NBody (66 * w + 900) rem pp1_st7NBody_nso hwm hpc Inv
    (fun t wa wb hfr ⟨h1, h2, h3, h4⟩ => by
      have hhi : ∀ x, 300 ≤ x → wb x = wa x := fun x hx =>
        (hfr x (packPost1_ge32 hx) (packPost1_ne_300' (by decide) hx)
            (packPost1_ne_300' (by decide) hx)).symm
      refine ⟨(hfr _ (by decide) (by decide) (by decide)).symm.trans h1,
        fun n hn => (hhi _ (by omega)).trans (h2 n hn),
        fun n hn => ⟨(hhi _ (by omega)).trans (h3 n hn).1,
          (hhi _ (by omega)).trans (h3 n hn).2.1, (hhi _ (by omega)).trans (h3 n hn).2.2⟩,
        fun x hx hnc hro hra => (hfr x hx (packPost1_ne_of_not_mem (by decide) hnc)
          (packPost1_ne_of_not_mem (by decide) hnc)).symm.trans (h4 x hx hnc hro hra)⟩)
    ⟨by simpa [zf] using hz0, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ _ => rfl⟩
    (fun t ht wt ot rt hqt ⟨h1, h2, h3, h4⟩ hwt hrt => by
      have hzf_succ : zf t + G2 = zf (t + 1) := by dsimp only [zf]; ring
      have hzf_w : zf t + G2 < 2 ^ w := by
        rw [hzf_succ]
        have hm : (v * pc + (t + 1)) * G2 ≤ (v * pc + pc) * G2 :=
          Nat.mul_le_mul_right G2 (Nat.add_le_add_left ht _)
        exact lt_of_le_of_lt (Nat.add_le_add_right hm g) hzEnd_w
      have hdt : zAI + 3 * zf t + 3 ≤ outP := hdisj t ht
      obtain ⟨w1, r1, e1, hr1, _, hvz, hvo, hva0, hva1, hva2, hf1⟩ :=
        pp1_eval_st7NBody (R := R) (A := A) (u := u) (Dc := Dc) (om := ot) hw outP zAI k k' G2 t
          (zf t) rt hwt ((hreg h4 _ (by decide) (by decide) (by decide)).trans ho) h1 hqt
          ((hreg h4 _ (by decide) (by decide) (by decide)).trans hAI)
          ((hreg h4 _ (by decide) (by decide) (by decide)).trans hk)
          ((hreg h4 _ (by decide) (by decide) (by decide)).trans hk')
          ((hreg h4 _ (by decide) (by decide) (by decide)).trans hG)
          hAI300 hdt (by omega) hzf_w hrt
      have hkeepS : ∀ s, 32 ≤ s → s < 300 → s ≠ dvAcc2 → s ≠ dvScore0 → w1 s = wt s :=
        fun s hs1 hs2 ha hs => hf1 s hs1 ha hs (packPost1_ne_300 hs2 (by omega))
          (Or.inl (lt_of_lt_of_le hs2 (by omega)))
      refine ⟨w1, r1, e1, hr1,
        (hkeepS _ (by decide) (by decide) (by decide) (by decide)).trans hqt,
        hkeepS _ (by decide) (by decide) (by decide) (by decide),
        hvz.trans hzf_succ, ?_, ?_, ?_⟩
      · intro n hn
        rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
        · have hge : 300 ≤ outP + n := by omega
          exact (hf1 _ (packPost1_ge32 hge) (packPost1_ne_300' (by decide) hge)
            (packPost1_ne_300' (by decide) hge) (by omega) (Or.inr (by omega))).trans (h2 n hlt)
        · exact hvo
      · intro n hn
        rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
        · have hzlt : zf n < zf t := by
            dsimp only [zf]
            exact Nat.add_lt_add_right
              (Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left hlt _) hG_pos) g
          have hka : ∀ d < 3, w1 (zAI + 3 * zf n + d) = wt (zAI + 3 * zf n + d) := fun d hd =>
            hf1 _ (by omega) (packPost1_ne_300' (by decide) (by omega))
              (packPost1_ne_300' (by decide) (by omega)) (by omega) (Or.inl (by omega))
          exact ⟨(hka 0 (by decide)).trans (h3 n hlt).1,
            (hka 1 (by decide)).trans (h3 n hlt).2.1, (hka 2 (by decide)).trans (h3 n hlt).2.2⟩
        · exact ⟨hva0, hva1, hva2⟩
      · intro x hx hnc hro hra
        exact (hf1 x hx (packPost1_ne_of_not_mem (by decide) hnc)
          (packPost1_ne_of_not_mem (by decide) hnc) (by omega)
          (hra t ht)).trans (h4 x hx hnc hro hra))
    (by simpa only [show 66 * w + 900 + 174 = 66 * w + 1074 by ring] using hrem)
  exact ⟨wm', rem', hev, by simpa only [show 66 * w + 900 + 174 = 66 * w + 1074 by ring] using hr,
    hwm', hI.2.1, hI.2.2.1, hI.2.2.2⟩

private def pp1_st7CellOK (wm : ℕ → ℕ) (hp0 numV numZ G2 pc v g : ℕ) : Prop :=
  let zOH := hp0
  let zIH := hp0 + 2 * numV
  let zAI := hp0 + 4 * numV
  let zOD := hp0 + 4 * numV + 3 * numZ
  let k := v * G2 + g
  let k' := (v ^^^ 1) * G2 + g
  wm (zOH + 2 * k) = zOD + k * pc ∧
  wm (zOH + 2 * k + 1) = pc ∧
  wm (zIH + 2 * k) = zOD + k' * pc ∧
  wm (zIH + 2 * k + 1) = pc ∧
  (∀ n < pc, wm (zOD + k * pc + n) = (v * pc + n) * G2 + g) ∧
  (∀ n < pc, let z := (v * pc + n) * G2 + g
    wm (zAI + 3 * z) = k ∧ wm (zAI + 3 * z + 1) = k' ∧ wm (zAI + 3 * z + 2) = 0)

private def pp1_st7OutsideCell (hp0 numV numZ G2 pc v g x : ℕ) : Prop :=
  let k := v * G2 + g
  let zIH := hp0 + 2 * numV
  let zAI := hp0 + 4 * numV
  let zOD := hp0 + 4 * numV + 3 * numZ
  (x < hp0 + 2 * k ∨ hp0 + 2 * k + 2 ≤ x) ∧
  (x < zIH + 2 * k ∨ zIH + 2 * k + 2 ≤ x) ∧
  (x < zOD + k * pc ∨ zOD + k * pc + pc ≤ x) ∧
  (∀ n < pc, x < zAI + 3 * ((v * pc + n) * G2 + g) ∨
    zAI + 3 * ((v * pc + n) * G2 + g) + 3 ≤ x)

private lemma pp1_st7CellOK_preserve_set {wm wm' : ℕ → ℕ} {hp0 nB G2 pc v0 g0 : ℕ}
    (Q : ℕ → ℕ → Prop) (h300 : 300 ≤ hp0) (hv0 : v0 < nB) (hg0 : g0 < G2)
    (hQ : ∀ v g, Q v g → v < nB ∧ g < G2 ∧ (v0 ≠ v ∨ g0 ≠ g))
    (hfr : ∀ x, 300 ≤ x →
      (∀ v g, Q v g → pp1_st7OutsideCell hp0 (nB * G2) (nB * G2 * pc) G2 pc v g x) →
      wm' x = wm x)
    (hOK : pp1_st7CellOK wm hp0 (nB * G2) (nB * G2 * pc) G2 pc v0 g0) :
    pp1_st7CellOK wm' hp0 (nB * G2) (nB * G2 * pc) G2 pc v0 g0 := by
  have hk0 : v0 * G2 + g0 < nB * G2 := packPost1_mul_add_lt hv0 hg0
  have hzlt : ∀ v1 g1 n, v1 < nB → g1 < G2 → n < pc →
      (v1 * pc + n) * G2 + g1 < nB * G2 * pc := fun v1 g1 n hv1 hg1 hn =>
    (packPost1_mul_add_lt (packPost1_mul_add_lt hv1 hn) hg1).trans_eq (by ring)
  have hkne : ∀ v g, Q v g → v0 * G2 + g0 ≠ v * G2 + g := fun v g hq heq => by
    obtain ⟨_, hg, hne⟩ := hQ v g hq
    obtain ⟨a, b⟩ := pp1_mul_add_inj hg0 hg heq
    exact hne.elim (· a) (· b)
  have hoh : ∀ d < 2, wm' (hp0 + 2 * (v0 * G2 + g0) + d) =
      wm (hp0 + 2 * (v0 * G2 + g0) + d) := fun d hd =>
    hfr _ (by omega) fun v g hq => by
      have := hkne v g hq
      dsimp only [pp1_st7OutsideCell]
      exact ⟨by omega, Or.inl (by omega), Or.inl (by omega), fun _ _ => Or.inl (by omega)⟩
  have hih : ∀ d < 2, wm' (hp0 + 2 * (nB * G2) + 2 * (v0 * G2 + g0) + d) =
      wm (hp0 + 2 * (nB * G2) + 2 * (v0 * G2 + g0) + d) := fun d hd =>
    hfr _ (by omega) fun v g hq => by
      obtain ⟨hv, hg, _⟩ := hQ v g hq
      have hk : v * G2 + g < nB * G2 := packPost1_mul_add_lt hv hg
      have := hkne v g hq
      dsimp only [pp1_st7OutsideCell]
      exact ⟨Or.inr (by omega), by omega, Or.inl (by omega), fun _ _ => Or.inl (by omega)⟩
  rcases hOK with ⟨c1, c2, c3, c4, c5, c6⟩
  refine ⟨(hoh 0 (by decide)).trans c1, (hoh 1 (by decide)).trans c2,
    (hih 0 (by decide)).trans c3, (hih 1 (by decide)).trans c4, ?_, ?_⟩
  · intro n hn
    refine (hfr _ (by omega) fun v g hq => ?_).trans (c5 n hn)
    obtain ⟨hv, hg, _⟩ := hQ v g hq
    have hk : v * G2 + g < nB * G2 := packPost1_mul_add_lt hv hg
    have hdisj : (v0 * G2 + g0) * pc + n < (v * G2 + g) * pc ∨
        (v * G2 + g) * pc + pc ≤ (v0 * G2 + g0) * pc + n := by
      rcases lt_or_gt_of_ne (hkne v g hq) with hlt | hgt
      · left; have := packPost1_succ_mul_le (B := pc) hlt; omega
      · right; have := packPost1_succ_mul_le (B := pc) hgt; omega
    dsimp only [pp1_st7OutsideCell]
    exact ⟨Or.inr (by omega), Or.inr (by omega), by omega,
      fun n' hn' => Or.inr (by have := hzlt v g n' hv hg hn'; omega)⟩
  · intro n hn
    have hz0 := hzlt v0 g0 n hv0 hg0 hn
    have hai : ∀ d < 3,
        wm' (hp0 + 4 * (nB * G2) + 3 * ((v0 * pc + n) * G2 + g0) + d) =
          wm (hp0 + 4 * (nB * G2) + 3 * ((v0 * pc + n) * G2 + g0) + d) := fun d hd =>
      hfr _ (by omega) fun v g hq => by
        obtain ⟨hv, hg, hne⟩ := hQ v g hq
        have hk : v * G2 + g < nB * G2 := packPost1_mul_add_lt hv hg
        dsimp only [pp1_st7OutsideCell]
        refine ⟨Or.inr (by omega), Or.inr (by omega), Or.inl (by omega), fun n' hn' => ?_⟩
        have hzne : (v0 * pc + n) * G2 + g0 ≠ (v * pc + n') * G2 + g := fun heq => by
          obtain ⟨h1, hg_eq⟩ := pp1_mul_add_inj hg0 hg heq
          obtain ⟨hv_eq, _⟩ := pp1_mul_add_inj hn hn' h1
          exact hne.elim (· hv_eq) (· hg_eq)
        omega
    exact ⟨(hai 0 (by decide)).trans (c6 n hn).1,
      (hai 1 (by decide)).trans (c6 n hn).2.1, (hai 2 (by decide)).trans (c6 n hn).2.2⟩

private lemma pp1_st7OutsideCell_of_heap {hp0 nB G2 pc v g x : ℕ}
    (hv : v < nB) (hg : g < G2)
    (hrg : x < hp0 ∨ hp0 + 4 * (nB * G2) + 4 * (nB * G2 * pc) ≤ x) :
    pp1_st7OutsideCell hp0 (nB * G2) (nB * G2 * pc) G2 pc v g x := by
  have hk : v * G2 + g < nB * G2 := packPost1_mul_add_lt hv hg
  have hkp : (v * G2 + g) * pc + pc ≤ nB * G2 * pc := packPost1_succ_mul_le hk
  dsimp only [pp1_st7OutsideCell]
  refine ⟨by omega, by omega, by omega, fun n hn => ?_⟩
  have hz : (v * pc + n) * G2 + g < nB * G2 * pc :=
    (packPost1_mul_add_lt (packPost1_mul_add_lt hv hn) hg).trans_eq (by ring)
  omega

private def pp1_st7GClobs : List ℕ :=
  [dvQ, dvQBnd, dvTmp7, dvTmp8, dvAcc1, dvAcc2, dvScore0]

private lemma pp1_eval_st7GBody {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (hp0 nB L'' pc v g rem : ℕ) (hwm : ∀ x, wm x < 2 ^ w)
    (h300 : 300 ≤ hp0) (hnB_ev : nB % 2 = 0) (hv : v < nB) (hg : g < 2 ^ L'')
    (hL_w : L'' < w) (hpc_h : pc < 2 ^ (w - 1))
    (hEnd : hp0 + 4 * (nB * 2 ^ L'') + 4 * (nB * 2 ^ L'' * pc) < 2 ^ w)
    (hs_pc : wm dvTmp1 = pc) (hs_L : wm dvTmp2 = L'') (hs_G : wm dvTmp3 = 2 ^ L'')
    (hs_OD : wm dvTmp5 = hp0 + 4 * (nB * 2 ^ L'') + 3 * (nB * 2 ^ L'' * pc))
    (hs_v : wm dvI = v) (hs_v' : wm dvTmp6 = v ^^^ 1) (hs_g : wm dvJ = g)
    (hs_s1 : wm dvScore1 = v * pc * 2 ^ L'')
    (hs_OH : wm dvWorkA = hp0) (hs_IH : wm dvWorkB = hp0 + 2 * (nB * 2 ^ L''))
    (hs_AI : wm dvWorkC = hp0 + 4 * (nB * 2 ^ L''))
    (hrem : 132 * w + 2210 + pc * (66 * w + 1074) ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc packSt7GBody wm om rem = some (wm', om, rem') ∧
      rem - (132 * w + 2210 + pc * (66 * w + 1074)) ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧
      pp1_st7CellOK wm' hp0 (nB * 2 ^ L'') (nB * 2 ^ L'' * pc) (2 ^ L'') pc v g ∧
      (∀ x, 32 ≤ x → x ∉ pp1_st7GClobs →
        pp1_st7OutsideCell hp0 (nB * 2 ^ L'') (nB * 2 ^ L'' * pc) (2 ^ L'') pc v g x →
        wm' x = wm x) := by
  set G2 := 2 ^ L''
  set numV := nB * G2
  set numZ := numV * pc
  let zIH := hp0 + 2 * numV
  let zAI := hp0 + 4 * numV
  let zOD := hp0 + 4 * numV + 3 * numZ
  let k := v * G2 + g
  let k' := (v ^^^ 1) * G2 + g
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have hv' : v ^^^ 1 < nB := pp1_xor_one_lt hnB_ev hv
  have hk : k < numV := packPost1_mul_add_lt hv hg
  have hk' : k' < numV := packPost1_mul_add_lt hv' hg
  have hkp : k * pc + pc ≤ numZ := packPost1_succ_mul_le hk
  have hk'p : k' * pc + pc ≤ numZ := packPost1_succ_mul_le hk'
  have hG_le : G2 ≤ numV := Nat.le_mul_of_pos_left G2 (lt_of_le_of_lt (Nat.zero_le _) hv)
  have hzEnd_w : (v * pc + pc) * G2 + g < 2 ^ w := by
    have h1 : (v * pc + pc) * G2 ≤ nB * pc * G2 :=
      Nat.mul_le_mul_right G2 (packPost1_succ_mul_le hv)
    have h2 : nB * pc * G2 = numZ := by dsimp only [numZ, numV]; ring
    omega
  have hz_disj : ∀ n < pc, zAI + 3 * ((v * pc + n) * G2 + g) + 3 ≤ zOD + k * pc := fun n hn => by
    have h1 : (v * pc + n) * G2 + g < numZ :=
      (packPost1_mul_add_lt (packPost1_mul_add_lt hv hn) hg).trans_eq
        (by dsimp only [numZ, numV]; ring)
    omega
  have hk_w : k < 2 ^ w := by omega
  have hk'_w : k' < 2 ^ w := by omega
  have ho_w : zOD + k * pc < 2 ^ w := by omega
  have hi_w : zOD + k' * pc < 2 ^ w := by omega
  obtain ⟨w1, r1, e1, hr1, hm1, hk1, hk'1, ho1, hi1, hf1⟩ :=
    pp1_eval_st7GPrep (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw v (v ^^^ 1) g L'' pc zOD
      rem hwm hs_v hs_v' hs_g hs_L hs_pc hs_OD hL_w hpc_h hk_w hk'_w ho_w hi_w (by omega)
  obtain ⟨w2, r2, e2, hr2, hm2, hoh0, hoh1, hf2⟩ :=
    pp1_eval_st7WriteHdr (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvWorkA dvAcc1
      (by decide) (by decide) (by decide) (by decide) hp0 k (zOD + k * pc) pc r1 hm1
      ((hf1 _ (by decide) (by decide)).trans hs_OH) hk1 ho1
      ((hf1 _ (by decide) (by decide)).trans hs_pc) h300 (by omega) (by omega)
  have hreg2 : ∀ s, 32 ≤ s → s < 300 → s ≠ dvScore0 → w2 s = w1 s := fun s h1 h2 hs =>
    hf2 s h1 hs (Or.inl (lt_of_lt_of_le h2 (by omega)))
  obtain ⟨w3, r3, e3, hr3, hm3, hih0, hih1, hf3⟩ :=
    pp1_eval_st7WriteHdr (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvWorkB dvAcc2
      (by decide) (by decide) (by decide) (by decide) zIH k (zOD + k' * pc) pc r2 hm2
      ((hreg2 _ (by decide) (by decide) (by decide)).trans
        ((hf1 _ (by decide) (by decide)).trans hs_IH))
      ((hreg2 _ (by decide) (by decide) (by decide)).trans hk1)
      ((hreg2 _ (by decide) (by decide) (by decide)).trans hi1)
      ((hreg2 _ (by decide) (by decide) (by decide)).trans
        ((hf1 _ (by decide) (by decide)).trans hs_pc))
      (by omega) (by omega) (by omega)
  have hreg3 : ∀ s, 32 ≤ s → s < 300 → s ≠ dvScore0 → w3 s = w1 s := fun s h1 h2 hs =>
    (hf3 s h1 hs (Or.inl (lt_of_lt_of_le h2 (by omega)))).trans (hreg2 s h1 h2 hs)
  have hz0_w : v * pc * G2 + g < 2 ^ w := by
    have : v * pc * G2 ≤ (v * pc + pc) * G2 :=
      Nat.mul_le_mul_right G2 (Nat.le_add_right _ _)
    omega
  obtain ⟨w4, r4, e4, hr4, hm4, hz4, hf4⟩ := packPost1_a_add_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvAcc2 dvScore1 dvJ r3 (by decide) (by decide) hm3
    ((hreg3 _ (by decide) (by decide) (by decide)).trans
      ((hf1 _ (by decide) (by decide)).trans hs_s1))
    ((hreg3 _ (by decide) (by decide) (by decide)).trans
      ((hf1 _ (by decide) (by decide)).trans hs_g))
    hz0_w (by omega)
  have hreg4 : ∀ s, 32 ≤ s → s < 300 → s ≠ dvScore0 → s ≠ dvAcc2 → w4 s = w1 s :=
    fun s h1 h2 hs ha => (hf4 s h1 ha).trans (hreg3 s h1 h2 hs)
  have hr4_need : 150 + pc * (66 * w + 1074) ≤ r4 := by
    have h04 := packPost1_rem_trans (packPost1_rem_trans (packPost1_rem_trans hr1 hr2) hr3) hr4
    exact packPost1_rem_step (by
      have heq : (132 * w + 1020 + 460 + 460 + 120) + (150 + pc * (66 * w + 1074)) =
          132 * w + 2210 + pc * (66 * w + 1074) := by ring
      exact le_trans (le_of_eq heq) hrem) h04
  obtain ⟨w5, r5, e5, hr5, hm5, hout5, hai5, hf5⟩ :=
    pp1_eval_st7NLoop (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw (zOD + k * pc) zAI k k'
      G2 pc v g r4 hm4
      ((hreg4 _ (by decide) (by decide) (by decide) (by decide)).trans ho1) hz4
      ((hreg4 _ (by decide) (by decide) (by decide) (by decide)).trans
        ((hf1 _ (by decide) (by decide)).trans hs_pc))
      ((hreg4 _ (by decide) (by decide) (by decide) (by decide)).trans
        ((hf1 _ (by decide) (by decide)).trans hs_AI))
      ((hreg4 _ (by decide) (by decide) (by decide) (by decide)).trans hk1)
      ((hreg4 _ (by decide) (by decide) (by decide) (by decide)).trans hk'1)
      ((hreg4 _ (by decide) (by decide) (by decide) (by decide)).trans
        ((hf1 _ (by decide) (by decide)).trans hs_G))
      (Nat.two_pow_pos L'') (by omega) (by omega) hz_disj (by omega) hzEnd_w hr4_need
  have hlow5 : ∀ x, 300 ≤ x → x < zAI → w5 x = w3 x := fun x hx hlt =>
    (hf5 x (packPost1_ge32 hx) (packPost1_not_mem_300 (by decide) hx) (Or.inl (by omega))
      (fun _ _ => Or.inl (by omega))).trans
        (hf4 x (packPost1_ge32 hx) (packPost1_ne_300' (by decide) hx))
  have hrem_out : rem - (132 * w + 2210 + pc * (66 * w + 1074)) ≤ r5 := by
    have h05 := packPost1_rem_trans (packPost1_rem_trans
      (packPost1_rem_trans (packPost1_rem_trans hr1 hr2) hr3) hr4) hr5
    exact packPost1_rem_mono h05 (by
      have : 132 * w + 1020 + 460 + 460 + 120 + (150 + pc * (66 * w + 1074)) =
          132 * w + 2210 + pc * (66 * w + 1074) := by ring
      exact le_of_eq this)
  have hseq := hMemStmt_seq_eq hw1 hwm e1 (hMemStmt_seq_eq hw1 hm1 e2
    (hMemStmt_seq_eq hw1 hm2 e3 (hMemStmt_seq_eq hw1 hm3 e4 e5)))
  refine ⟨w5, r5, hseq, hrem_out, hm5,
    ⟨(hlow5 _ (by omega) (by omega)).trans
        ((hf3 _ (by omega) (packPost1_ne_300' (by decide) (by omega))
          (Or.inl (by omega))).trans hoh0),
     (hlow5 _ (by omega) (by omega)).trans
        ((hf3 _ (by omega) (packPost1_ne_300' (by decide) (by omega))
          (Or.inl (by omega))).trans hoh1),
     (hlow5 _ (by omega) (by omega)).trans hih0,
     (hlow5 _ (by omega) (by omega)).trans hih1,
     hout5, hai5⟩,
    fun x hx hnc ⟨o1, o2, o3, o4⟩ =>
      (hf5 x hx (packPost1_not_mem_sub (by decide) hnc) o3 o4).trans
        ((hf4 x hx (packPost1_ne_of_not_mem (by decide) hnc)).trans
          ((hf3 x hx (packPost1_ne_of_not_mem (by decide) hnc) o2).trans
            ((hf2 x hx (packPost1_ne_of_not_mem (by decide) hnc) o1).trans
              (hf1 x hx (packPost1_not_mem_sub (by decide) hnc)))))⟩

private def pp1_st7VClobs : List ℕ :=
  [dvJ, dvJBnd, dvTmp6, dvScore1] ++ pp1_st7GClobs

private lemma pp1_eval_st7VBody {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (hp0 nB L'' pc v rem : ℕ) (hwm : ∀ x, wm x < 2 ^ w)
    (h300 : 300 ≤ hp0) (hnB_ev : nB % 2 = 0) (hv : v < nB)
    (hL_w : L'' < w) (hpc_h : pc < 2 ^ (w - 1))
    (hEnd : hp0 + 4 * (nB * 2 ^ L'') + 4 * (nB * 2 ^ L'' * pc) < 2 ^ w)
    (hs_pc : wm dvTmp1 = pc) (hs_L : wm dvTmp2 = L'') (hs_G : wm dvTmp3 = 2 ^ L'')
    (hs_OD : wm dvTmp5 = hp0 + 4 * (nB * 2 ^ L'') + 3 * (nB * 2 ^ L'' * pc))
    (hs_v : wm dvI = v)
    (hs_OH : wm dvWorkA = hp0) (hs_IH : wm dvWorkB = hp0 + 2 * (nB * 2 ^ L''))
    (hs_AI : wm dvWorkC = hp0 + 4 * (nB * 2 ^ L''))
    (hrem : 66 * w + 540 + 2 ^ L'' * (132 * w + 2384 + pc * (66 * w + 1074)) ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc packSt7VBody wm om rem = some (wm', om, rem') ∧
      rem - (66 * w + 540 + 2 ^ L'' * (132 * w + 2384 + pc * (66 * w + 1074))) ≤ rem' ∧
      (∀ x, wm' x < 2 ^ w) ∧
      (∀ g < 2 ^ L'',
        pp1_st7CellOK wm' hp0 (nB * 2 ^ L'') (nB * 2 ^ L'' * pc) (2 ^ L'') pc v g) ∧
      (∀ x, 32 ≤ x → x ∉ pp1_st7VClobs →
        (∀ g < 2 ^ L'',
          pp1_st7OutsideCell hp0 (nB * 2 ^ L'') (nB * 2 ^ L'' * pc) (2 ^ L'') pc v g x) →
        wm' x = wm x) := by
  set G2 := 2 ^ L''
  let gStep := 132 * w + 2210 + pc * (66 * w + 1074)
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have hvpcG_w : v * pc * G2 < 2 ^ w := by
    have h1 : v * pc * G2 ≤ nB * pc * G2 :=
      Nat.mul_le_mul_right G2 (Nat.mul_le_mul_right pc (Nat.le_of_lt hv))
    have h2 : nB * pc * G2 = nB * G2 * pc := by ring
    omega
  have hvpc_w : v * pc < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos L'')) hvpcG_w
  obtain ⟨w1, r1, e1, hr1, hm1, hv1, hf1⟩ := packPost1_a_xor_c (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvTmp6 dvI 1 rem (by decide) hwm hs_v (Nat.one_lt_two_pow (by omega)) (by omega)
  obtain ⟨w2, r2, e2, hr2, hm2, hv2, hf2⟩ := packPost1_a_mul_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvScore1 dvI dvTmp1 r1 (by decide) (by decide) hm1
    ((hf1 _ (by decide) (by decide)).trans hs_v)
    ((hf1 _ (by decide) (by decide)).trans hs_pc) hpc_h hvpc_w (by omega)
  obtain ⟨w3, r3, e3, hr3, hm3, hv3, hf3⟩ := packPost1_a_shl_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvScore1 dvScore1 dvTmp2 r2 (by decide) (by decide) hm2 hv2
    ((hf2 _ (by decide) (by decide)).trans ((hf1 _ (by decide) (by decide)).trans hs_L))
    hL_w hvpcG_w (by omega)
  have hf03 : ∀ x, 32 ≤ x → x ≠ dvTmp6 → x ≠ dvScore1 → w3 x = wm x := fun x hx h6 hs =>
    (hf3 x hx hs).trans ((hf2 x hx hs).trans (hf1 x hx h6))
  let lCl : List ℕ := [dvJ, dvJBnd] ++ pp1_st7GClobs
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun t wt =>
    (∀ g < t, pp1_st7CellOK wt hp0 (nB * G2) (nB * G2 * pc) G2 pc v g) ∧
    (∀ x, 32 ≤ x → x ∉ lCl →
      (∀ g < G2, pp1_st7OutsideCell hp0 (nB * G2) (nB * G2 * pc) G2 pc v g x) → wt x = w3 x)
  have hstep_eq : gStep + 174 = 132 * w + 2384 + pc * (66 * w + 1074) := by
    dsimp only [gStep]; ring
  have hr3_need : 150 + G2 * (gStep + 174) ≤ r3 := by
    have h03 := packPost1_rem_trans (packPost1_rem_trans hr1 hr2) hr3
    refine packPost1_rem_step ?_ h03
    rw [hstep_eq]
    have : 120 + (66 * w + 150) + 120 + (150 + G2 * (132 * w + 2384 + pc * (66 * w + 1074))) =
        66 * w + 540 + G2 * (132 * w + 2384 + pc * (66 * w + 1074)) := by ring
    exact le_trans (le_of_eq this) hrem
  obtain ⟨w4, r4, e4, hr4, hm4, hI4⟩ := packPost1_for0_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw dvJ dvJBnd dvTmp3 (by decide) (by decide) (by decide) (by decide) (by decide)
    packSt7GBody gStep r3 pp1_st7GBody_nso hm3
    ((hf03 _ (by decide) (by decide) (by decide)).trans hs_G) Inv
    (fun t wa wb hfr ⟨h1, h2⟩ => by
      have hhi : ∀ x, 300 ≤ x → wb x = wa x := fun x hx =>
        (hfr x (packPost1_ge32 hx) (packPost1_ne_300' (by decide) hx)
            (packPost1_ne_300' (by decide) hx)).symm
      refine ⟨fun g hg => ?_, fun x hx hnc ho =>
        (hfr x hx (packPost1_ne_of_not_mem (by decide) hnc)
          (packPost1_ne_of_not_mem (by decide) hnc)).symm.trans (h2 x hx hnc ho)⟩
      rcases h1 g hg with ⟨c1, c2, c3, c4, c5, c6⟩
      exact ⟨(hhi _ (by omega)).trans c1, (hhi _ (by omega)).trans c2,
        (hhi _ (by omega)).trans c3, (hhi _ (by omega)).trans c4,
        fun n hn => (hhi _ (by omega)).trans (c5 n hn),
        fun n hn => ⟨(hhi _ (by omega)).trans (c6 n hn).1,
          (hhi _ (by omega)).trans (c6 n hn).2.1, (hhi _ (by omega)).trans (c6 n hn).2.2⟩⟩)
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
    (fun g hg wt ot rt hgj ⟨h1, h2⟩ hwt hrt => by
      have hreg : ∀ s, 32 ≤ s → s < 300 → s ∉ lCl → wt s = w3 s := fun s hs1 hs2 hnc =>
        h2 s hs1 hnc fun g' hg' =>
          pp1_st7OutsideCell_of_heap hv hg' (Or.inl (lt_of_lt_of_le hs2 h300))
      have hreg0 : ∀ s, 32 ≤ s → s < 300 → s ∉ pp1_st7VClobs → wt s = wm s := fun s hs1 hs2 hnc =>
        (hreg s hs1 hs2 (packPost1_not_mem_sub (by decide) hnc)).trans
          (hf03 s hs1 (packPost1_ne_of_not_mem (by decide) hnc)
            (packPost1_ne_of_not_mem (by decide) hnc))
      have hv6_t : wt dvTmp6 = v ^^^ 1 :=
        (hreg _ (by decide) (by decide) (by decide)).trans
          ((hf3 _ (by decide) (by decide)).trans ((hf2 _ (by decide) (by decide)).trans hv1))
      have hs1_t : wt dvScore1 = v * pc * G2 :=
        (hreg _ (by decide) (by decide) (by decide)).trans hv3
      obtain ⟨wg, rg, eg, hrg, _, hok, hfg⟩ :=
        pp1_eval_st7GBody (R := R) (A := A) (u := u) (Dc := Dc) (om := ot) hw hp0 nB L'' pc v g
          rt hwt h300 hnB_ev hv hg hL_w hpc_h hEnd
          ((hreg0 _ (by decide) (by decide) (by decide)).trans hs_pc)
          ((hreg0 _ (by decide) (by decide) (by decide)).trans hs_L)
          ((hreg0 _ (by decide) (by decide) (by decide)).trans hs_G)
          ((hreg0 _ (by decide) (by decide) (by decide)).trans hs_OD)
          ((hreg0 _ (by decide) (by decide) (by decide)).trans hs_v)
          hv6_t hgj hs1_t
          ((hreg0 _ (by decide) (by decide) (by decide)).trans hs_OH)
          ((hreg0 _ (by decide) (by decide) (by decide)).trans hs_IH)
          ((hreg0 _ (by decide) (by decide) (by decide)).trans hs_AI) hrt
      have hkeepS : ∀ s, 32 ≤ s → s < 300 → s ∉ pp1_st7GClobs → wg s = wt s :=
        fun s hs1 hs2 hnc => hfg s hs1 hnc
          (pp1_st7OutsideCell_of_heap hv hg (Or.inl (lt_of_lt_of_le hs2 h300)))
      refine ⟨wg, rg, eg, hrg,
        (hkeepS _ (by decide) (by decide) (by decide)).trans hgj,
        hkeepS _ (by decide) (by decide) (by decide), ?_, ?_⟩
      · intro g0 hg0
        rcases Nat.lt_succ_iff_lt_or_eq.mp hg0 with hlt | rfl
        · exact pp1_st7CellOK_preserve_set (fun v' g' => v' = v ∧ g' = g) h300 hv
            (lt_trans hlt hg)
            (fun v' g' ⟨hv', hg'⟩ => by
              subst hv'; subst hg'; exact ⟨hv, hg, Or.inr (Nat.ne_of_lt hlt)⟩)
            (fun x hx ho => hfg x (packPost1_ge32 hx) (packPost1_not_mem_300 (by decide) hx)
              (ho v g ⟨rfl, rfl⟩)) (h1 g0 hlt)
        · exact hok
      · intro x hx hnc ho
        exact (hfg x hx (packPost1_not_mem_sub (by decide) hnc) (ho g hg)).trans (h2 x hx hnc ho))
    hr3_need
  have hrem_out : rem - (66 * w + 540 + G2 * (132 * w + 2384 + pc * (66 * w + 1074))) ≤ r4 := by
    have h04 := packPost1_rem_trans (packPost1_rem_trans (packPost1_rem_trans hr1 hr2) hr3) hr4
    refine packPost1_rem_mono h04 (le_of_eq ?_)
    rw [hstep_eq]; ring
  exact ⟨w4, r4, hMemStmt_seq_eq hw1 hwm e1 (hMemStmt_seq_eq hw1 hm1 e2
    (hMemStmt_seq_eq hw1 hm2 e3 e4)), hrem_out, hm4, hI4.1,
    fun x hx hnc ho => (hI4.2 x hx (packPost1_not_mem_sub (by decide) hnc) ho).trans
      (hf03 x hx (packPost1_ne_of_not_mem (by decide) hnc)
        (packPost1_ne_of_not_mem (by decide) hnc))⟩

private lemma pp1_st7_cost_le (m nX L'' pc w : ℕ) (hpc : pc ≤ lanePackDPrime m) :
    50 + (66 * w + 780) + (66 * w + 800) +
      (150 + nX * lanePackJ (2 ^ m) *
        (66 * w + 540 + 2 ^ L'' * (132 * w + 2384 + pc * (66 * w + 1074)) + 174)) ≤
      packSt7Cost m nX L'' w := by
  set G2 := 2 ^ L''
  set d' := lanePackDPrime m
  have hG1 : 1 ≤ G2 := Nat.one_le_two_pow
  have hinner : 132 * w + 2384 + pc * (66 * w + 1074) ≤
      132 * w + 2384 + d' * (250 * w + 4000) := by
    refine Nat.add_le_add_left (Nat.mul_le_mul hpc ?_) _
    omega
  have hv : 66 * w + 540 + G2 * (132 * w + 2384 + pc * (66 * w + 1074)) + 174 ≤
      G2 * ((1 + d') * (250 * w + 4000)) := by
    have h1 : 66 * w + 714 ≤ G2 * (66 * w + 714) := Nat.le_mul_of_pos_left _ hG1
    calc 66 * w + 540 + G2 * (132 * w + 2384 + pc * (66 * w + 1074)) + 174
        = (66 * w + 714) + G2 * (132 * w + 2384 + pc * (66 * w + 1074)) := by ring
      _ ≤ G2 * (66 * w + 714) + G2 * (132 * w + 2384 + d' * (250 * w + 4000)) :=
        Nat.add_le_add h1 (Nat.mul_le_mul_left G2 hinner)
      _ = G2 * ((198 * w + 3098) + d' * (250 * w + 4000)) := by ring
      _ ≤ G2 * ((250 * w + 4000) + d' * (250 * w + 4000)) :=
        Nat.mul_le_mul_left G2 (Nat.add_le_add_right (by omega) _)
      _ = G2 * ((1 + d') * (250 * w + 4000)) := by ring
  have hmul := Nat.mul_le_mul_left (nX * lanePackJ (2 ^ m)) hv
  have hhead : 50 + (66 * w + 780) + (66 * w + 800) + 150 ≤ 200 * w + 2500 :=
    le_trans (le_of_eq (by ring : 50 + (66 * w + 780) + (66 * w + 800) + 150 = 132 * w + 1780))
      (packPost1_lin_le w (by decide) (by decide))
  calc 50 + (66 * w + 780) + (66 * w + 800) +
        (150 + nX * lanePackJ (2 ^ m) *
          (66 * w + 540 + G2 * (132 * w + 2384 + pc * (66 * w + 1074)) + 174))
      = nX * lanePackJ (2 ^ m) *
          (66 * w + 540 + G2 * (132 * w + 2384 + pc * (66 * w + 1074)) + 174) +
        (50 + (66 * w + 780) + (66 * w + 800) + 150) := by ring
    _ ≤ nX * lanePackJ (2 ^ m) * (G2 * ((1 + d') * (250 * w + 4000))) + (200 * w + 2500) :=
      Nat.add_le_add hmul hhead
    _ = packSt7Cost m nX L'' w := by dsimp only [packSt7Cost, G2, d']; ring

/-- Soundness of `hBuildPackSt7Params`: builds the `hBuildPadZero` parameter arrays for
`canonPackSt7` under `packNewPosEquiv` and `packPadZEquiv`. -/
lemma evalMemStmt_hBuildPackSt7Params {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (cf : CanonCfg) {m L'' : ℕ} (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'')
    (ℓ : Bool) {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (hp0 : ℕ) (h300 : 300 ≤ hp0) (hEnd_w : hp0 + packSt7HeapSz m cf.nX L'' < 2 ^ w)
    (hNX : wm dvCurNX = cf.nX) (hLSlot : wm dvCurL = cf.G.L)
    (hLay : wm dvLayoutL = if ℓ then 1 else 0) (hHp : wm dvHeap = hp0)
    {rem : ℕ} (hrem : packSt7Cost m cf.nX L'' w ≤ rem) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let numV := cf.nX * lanePackJ (2 ^ P.m) * 2 ^ P.L'
    let numZ := cf.nX * lanePackJ (2 ^ P.m) * P.padCount ℓ * 2 ^ P.L'
    let cV6 := packNewPosEquiv P cf.eX
    let cZ := packPadZEquiv P cf.eX ℓ
    ∃ (wm' : ℕ → ℕ) (rem' : ℕ) (zOutListPtrs zInListPtrs : Fin numV → ℕ),
      evalMemStmt w R A u Dc (hBuildPackSt7Params m) wm om rem = some (wm', om, rem') ∧
      rem - packSt7Cost m cf.nX L'' w ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      hp0 ≤ wm' dvHeap ∧ wm' dvHeap ≤ hp0 + packSt7HeapSz m cf.nX L'' ∧
      wm' dvP2 = numV ∧ wm' dvTmpD = numZ ∧
      300 ≤ wm' dvWorkA ∧ wm' dvWorkA + 2 * numV ≤ wm' dvHeap ∧
      300 ≤ wm' dvWorkB ∧ wm' dvWorkB + 2 * numV ≤ wm' dvHeap ∧
      300 ≤ wm' dvWorkC ∧ wm' dvWorkC + 3 * numZ ≤ wm' dvHeap ∧
      (∀ k : Fin numV, wm' (wm' dvWorkA + 2 * k.val) = zOutListPtrs k ∧
        wm' (wm' dvWorkA + 2 * k.val + 1) = (canonPackPadOutList P ℓ (cV6 k)).length) ∧
      (∀ k : Fin numV, 0 < (canonPackPadOutList P ℓ (cV6 k)).length →
        300 ≤ zOutListPtrs k ∧
        zOutListPtrs k + (canonPackPadOutList P ℓ (cV6 k)).length ≤ wm' dvHeap ∧
        ∀ j : Fin (canonPackPadOutList P ℓ (cV6 k)).length,
          wm' (zOutListPtrs k + j.val) =
            (cZ.symm ((canonPackPadOutList P ℓ (cV6 k))[j.val]'j.isLt).1).val) ∧
      (∀ k : Fin numV, wm' (wm' dvWorkB + 2 * k.val) = zInListPtrs k ∧
        wm' (wm' dvWorkB + 2 * k.val + 1) = (canonPackPadInList P ℓ (cV6 k)).length) ∧
      (∀ k : Fin numV, 0 < (canonPackPadInList P ℓ (cV6 k)).length →
        300 ≤ zInListPtrs k ∧
        zInListPtrs k + (canonPackPadInList P ℓ (cV6 k)).length ≤ wm' dvHeap ∧
        ∀ j : Fin (canonPackPadInList P ℓ (cV6 k)).length,
          wm' (zInListPtrs k + j.val) =
            (cZ.symm ((canonPackPadInList P ℓ (cV6 k))[j.val]'j.isLt).1).val) ∧
      (∀ z : Fin numZ,
        wm' (wm' dvWorkC + 3 * z.val) = (cV6.symm ((cZ z).1.1, (cZ z).2)).val ∧
        wm' (wm' dvWorkC + 3 * z.val + 1) =
          (cV6.symm (canonTagShift P (cZ z).1.1, (cZ z).2)).val ∧
        wm' (wm' dvWorkC + 3 * z.val + 2) = 0) ∧
      (∀ x, 32 ≤ x → x ∉ packSt7Clobs → (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro P numV numZ cV6 cZ
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have hcost_ge : 300 ≤ packSt7Cost m cf.nX L'' w := by dsimp only [packSt7Cost]; omega
  obtain ⟨w0, r0, e0, hr0, hm0, hf0⟩ := packPost1_if_v (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om)
    hw dvCurNX packSt7Zero
    (mSeqList [packSt7InitA m, packSt7InitB,
      hForRange dvI dvIBnd (eC 0) (eV dvTmp4) packSt7VBody])
    rem (by decide) hwm hNX (by omega)
  by_cases hnX0 : cf.nX = 0
  · rw [if_pos hnX0] at e0
    obtain ⟨w1, r1, e1, hr1, hm1, hvP2, hvA, hvB, hvC, hvD, hf1⟩ :=
      pp1_eval_st7Zero (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw hp0 r0 hm0
        ((hf0 _ (by decide)).trans hHp) (by omega)
    have hV0 : numV = 0 := by dsimp only [numV]; simp [hnX0]
    have hZ0 : numZ = 0 := by dsimp only [numZ]; simp [hnX0]
    have hHp1 : w1 dvHeap = hp0 :=
      (hf1 _ (by decide) (by decide)).trans ((hf0 _ (by decide)).trans hHp)
    refine ⟨w1, r1, fun _ => hp0, fun _ => hp0, e0.trans e1,
      packPost1_rem_mono (packPost1_rem_trans hr0 hr1) hcost_ge, hm1,
      by omega, by omega, hvP2.trans hV0.symm, hvD.trans hZ0.symm,
      by omega, by omega, by omega, by omega, by omega, by omega,
      fun k => absurd k.isLt (by omega), fun k => absurd k.isLt (by omega),
      fun k => absurd k.isLt (by omega), fun k => absurd k.isLt (by omega),
      fun z => absurd z.isLt (by omega),
      fun x hx hn _ => (hf1 x hx (packPost1_not_mem_sub (by decide) hn)).trans (hf0 x hx)⟩
  · rw [if_neg hnX0] at e0
    have hnX_pos : 1 ≤ cf.nX := Nat.pos_of_ne_zero hnX0
    let J := lanePackJ (2 ^ m)
    let nB := cf.nX * J
    let G2 := 2 ^ L''
    let pc := packSt7PadCount m ℓ
    have hpc_eq : P.padCount ℓ = pc := pp1_padCount_eq hd hL cf.eX ℓ
    have hpc_le : pc ≤ lanePackDPrime m := pp1_padCount_le m ℓ
    have hJ_pos : 1 ≤ J := le_trans (by decide) (Nat.le_of_lt (packColor_twelve_lt_lanePackJ m))
    have hG_pos : 1 ≤ G2 := Nat.one_le_two_pow
    have hV_eq : numV = nB * G2 := rfl
    have hZ_eq : numZ = nB * G2 * pc := by
      dsimp only [numZ, nB, J, G2]
      rw [hpc_eq, show P.m = m from rfl, show P.L' = L'' from rfl]; ring
    have hV_ge_G : G2 ≤ nB * G2 := Nat.le_mul_of_pos_left G2 (Nat.mul_pos hnX_pos hJ_pos)
    have hV_ge_J : J ≤ nB * G2 :=
      le_trans (Nat.le_mul_of_pos_left J hnX_pos) (Nat.le_mul_of_pos_right nB hG_pos)
    have hV_pos : 1 ≤ nB * G2 := le_trans hG_pos hV_ge_G
    have hsz_le : 4 * (nB * G2) + 4 * (nB * G2 * pc) ≤ packSt7HeapSz m cf.nX L'' := by
      dsimp only [packSt7HeapSz]
      calc 4 * (nB * G2) + 4 * (nB * G2 * pc)
          = 4 * (nB * G2) * (1 + pc) := by ring
        _ ≤ 4 * (nB * G2) * (1 + lanePackDPrime m) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_left hpc_le 1)
    have hEnd : hp0 + 4 * (nB * G2) + 4 * (nB * G2 * pc) < 2 ^ w :=
      lt_of_le_of_lt (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hsz_le hp0) hEnd_w
    have hV_w : nB * G2 < 2 ^ w := by omega
    have hZ_w : nB * G2 * pc < 2 ^ w := by omega
    have hL''_w : L'' < w :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt hV_ge_G hV_w)
    have hLog_w : Nat.log 2 J < w := by
      refine (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp ?_
      rw [← packColor_lanePackJ_eq_pow]; exact lt_of_le_of_lt hV_ge_J hV_w
    have hpc_h : pc < 2 ^ (w - 1) := by
      have hpe := packPost1_two_pow_eq hw
      have h1 : pc ≤ nB * G2 * pc := Nat.le_mul_of_pos_left pc hV_pos
      omega
    have hcost_le := pp1_st7_cost_le m cf.nX L'' pc w hpc_le
    let vStep := 66 * w + 540 + G2 * (132 * w + 2384 + pc * (66 * w + 1074))
    have hrem_tot : 50 + (66 * w + 780) + (66 * w + 800) + (150 + nB * (vStep + 174)) ≤ rem :=
      le_trans hcost_le hrem
    have hr0_need : (66 * w + 780) + ((66 * w + 800) + (150 + nB * (vStep + 174))) ≤ r0 :=
      packPost1_rem_step (le_trans (le_of_eq (by ring)) hrem_tot) hr0
    obtain ⟨w1, r1, e1, hr1, hm1, ha_pc, ha_L, ha_G, ha_nB, ha_V, ha_Z, hf1⟩ :=
      pp1_eval_st7InitA (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw m cf.nX L'' ℓ r0 hm0
        ((hf0 _ (by decide)).trans hNX) ((hf0 _ (by decide)).trans (hLSlot.trans hL))
        ((hf0 _ (by decide)).trans hLay) hL''_w hLog_w hpc_h hV_w hZ_w
        (le_trans (Nat.le_add_right _ _) hr0_need)
    have hr1_need : (66 * w + 800) + (150 + nB * (vStep + 174)) ≤ r1 :=
      packPost1_rem_step hr0_need hr1
    obtain ⟨w2, r2, e2, hr2, hm2, hb_OH, hb_IH, hb_AI, hb_OD, hb_Hp, hf2⟩ :=
      pp1_eval_st7InitB (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw hp0 (nB * G2)
        (nB * G2 * pc) r1 hm1
        ((hf1 _ (by decide) (by decide)).trans ((hf0 _ (by decide)).trans hHp))
        ha_V ha_Z hEnd (le_trans (Nat.le_add_right _ _) hr1_need)
    have hr2_need : 150 + nB * (vStep + 174) ≤ r2 := packPost1_rem_step hr1_need hr2
    have hnB_ev : nB % 2 = 0 := by
      dsimp only [nB, J]; rw [Nat.mul_mod, pp1_J_even m, Nat.mul_zero, Nat.zero_mod]
    let hpInit := hp0 + 4 * (nB * G2) + 4 * (nB * G2 * pc)
    let oCl : List ℕ := [dvI, dvIBnd] ++ pp1_st7VClobs
    let Inv : ℕ → (ℕ → ℕ) → Prop := fun t wt =>
      (∀ v < t, ∀ g < G2, pp1_st7CellOK wt hp0 (nB * G2) (nB * G2 * pc) G2 pc v g) ∧
      (∀ x, 32 ≤ x → x ∉ oCl → (x < hp0 ∨ hpInit ≤ x) → wt x = w2 x)
    obtain ⟨w3, r3, e3, hr3, hm3, hI3⟩ := packPost1_for0_v (R := R) (A := A) (u := u) (Dc := Dc)
      (om := om) hw dvI dvIBnd dvTmp4 (by decide) (by decide) (by decide) (by decide) (by decide)
      packSt7VBody vStep r2 pp1_st7VBody_nso hm2 ((hf2 _ (by decide) (by decide)).trans ha_nB) Inv
      (fun t wa wb hfr ⟨h1, h2⟩ => by
        have hhi : ∀ x, 300 ≤ x → wb x = wa x := fun x hx =>
          (hfr x (packPost1_ge32 hx) (packPost1_ne_300' (by decide) hx)
            (packPost1_ne_300' (by decide) hx)).symm
        refine ⟨fun v hv g hg => ?_, fun x hx hnc hrg =>
          (hfr x hx (packPost1_ne_of_not_mem (by decide) hnc)
            (packPost1_ne_of_not_mem (by decide) hnc)).symm.trans (h2 x hx hnc hrg)⟩
        rcases h1 v hv g hg with ⟨c1, c2, c3, c4, c5, c6⟩
        exact ⟨(hhi _ (le_trans h300 (Nat.le_add_right _ _))).trans c1,
          (hhi _ (le_trans h300 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))).trans c2,
          (hhi _ (le_trans h300 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))).trans c3,
          (hhi _ (le_trans h300 (le_trans (Nat.le_add_right _ _)
            (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))).trans c4,
          fun n hn => (hhi _ (le_trans h300 (le_trans (Nat.le_add_right _ _)
            (le_trans (Nat.le_add_right _ _)
              (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))))).trans (c5 n hn),
          fun n hn => by
            have hz3 : 300 ≤ hp0 + 4 * (nB * G2) + 3 * ((v * pc + n) * G2 + g) :=
              le_trans h300 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
            exact ⟨(hhi _ hz3).trans (c6 n hn).1,
              (hhi _ (le_trans hz3 (Nat.le_add_right _ _))).trans (c6 n hn).2.1,
              (hhi _ (le_trans hz3 (Nat.le_add_right _ _))).trans (c6 n hn).2.2⟩⟩)
      ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
      (fun v hv wt ot rt hvi ⟨h1, h2⟩ hwt hrt => by
        have hreg : ∀ s, 32 ≤ s → s < 300 → s ∉ oCl → wt s = w2 s := fun s hs1 hs2 hnc =>
          h2 s hs1 hnc (Or.inl (lt_of_lt_of_le hs2 h300))
        obtain ⟨wv, rv, ev, hrv, _, hok, hfv⟩ :=
          pp1_eval_st7VBody (R := R) (A := A) (u := u) (Dc := Dc) (om := ot) hw hp0 nB L'' pc v
            rt hwt h300 hnB_ev hv hL''_w hpc_h hEnd
            ((hreg _ (by decide) (by decide) (by decide)).trans
              ((hf2 _ (by decide) (by decide)).trans ha_pc))
            ((hreg _ (by decide) (by decide) (by decide)).trans
              ((hf2 _ (by decide) (by decide)).trans ha_L))
            ((hreg _ (by decide) (by decide) (by decide)).trans
              ((hf2 _ (by decide) (by decide)).trans ha_G))
            ((hreg _ (by decide) (by decide) (by decide)).trans hb_OD)
            hvi
            ((hreg _ (by decide) (by decide) (by decide)).trans hb_OH)
            ((hreg _ (by decide) (by decide) (by decide)).trans hb_IH)
            ((hreg _ (by decide) (by decide) (by decide)).trans hb_AI) hrt
        have hkeepS : ∀ s, 32 ≤ s → s < 300 → s ∉ pp1_st7VClobs → wv s = wt s :=
          fun s hs1 hs2 hnc => hfv s hs1 hnc fun g hg =>
            pp1_st7OutsideCell_of_heap hv hg (Or.inl (lt_of_lt_of_le hs2 h300))
        refine ⟨wv, rv, ev, hrv,
          (hkeepS _ (by decide) (by decide) (by decide)).trans hvi,
          hkeepS _ (by decide) (by decide) (by decide), ?_, ?_⟩
        · intro v0 hv0 g0 hg0
          rcases Nat.lt_succ_iff_lt_or_eq.mp hv0 with hlt | rfl
          · exact pp1_st7CellOK_preserve_set (fun v' g' => v' = v ∧ g' < G2) h300
              (lt_trans hlt hv) hg0
              (fun v' g' ⟨hv', hg'⟩ => by
                subst hv'; exact ⟨hv, hg', Or.inl (Nat.ne_of_lt hlt)⟩)
              (fun x hx ho => hfv x (packPost1_ge32 hx) (packPost1_not_mem_300 (by decide) hx)
                (fun g hg => ho v g ⟨rfl, hg⟩)) (h1 v0 hlt g0 hg0)
          · exact hok g0 hg0
        · intro x hx hnc hrg
          exact (hfv x hx (packPost1_not_mem_sub (by decide) hnc)
            (fun g hg => pp1_st7OutsideCell_of_heap hv hg hrg)).trans (h2 x hx hnc hrg))
      hr2_need
    have hreg3 : ∀ s, 32 ≤ s → s < 300 → s ∉ oCl → w3 s = w2 s := fun s hs1 hs2 hnc =>
      hI3.2 s hs1 hnc (Or.inl (lt_of_lt_of_le hs2 h300))
    have hOH3 : w3 dvWorkA = hp0 := (hreg3 _ (by decide) (by decide) (by decide)).trans hb_OH
    have hIH3 : w3 dvWorkB = hp0 + 2 * (nB * G2) :=
      (hreg3 _ (by decide) (by decide) (by decide)).trans hb_IH
    have hAI3 : w3 dvWorkC = hp0 + 4 * (nB * G2) :=
      (hreg3 _ (by decide) (by decide) (by decide)).trans hb_AI
    have hHp3 : w3 dvHeap = hpInit := (hreg3 _ (by decide) (by decide) (by decide)).trans hb_Hp
    have hP2_3 : w3 dvP2 = numV :=
      (hreg3 _ (by decide) (by decide) (by decide)).trans
        ((hf2 _ (by decide) (by decide)).trans ha_V)
    have hTD_3 : w3 dvTmpD = numZ :=
      ((hreg3 _ (by decide) (by decide) (by decide)).trans
        ((hf2 _ (by decide) (by decide)).trans ha_Z)).trans hZ_eq.symm
    let zOD := hp0 + 4 * (nB * G2) + 3 * (nB * G2 * pc)
    let zOutP : Fin numV → ℕ := fun k => zOD + k.val * pc
    let zInP : Fin numV → ℕ := fun k => zOD + (((k.val / G2) ^^^ 1) * G2 + k.val % G2) * pc
    have hdecomp : ∀ k : Fin numV,
        let p := cV6 k
        let v := ((canonPackedNewBaseEquiv P cf.eX).symm p.1).val
        let g := (finVecEquiv L'' p.2).val
        v < nB ∧ g < G2 ∧ k.val = v * G2 + g ∧ k.val / G2 = v ∧ k.val % G2 = g := fun k => by
      let p := cV6 k
      let vf := (canonPackedNewBaseEquiv P cf.eX).symm p.1
      let gf := finVecEquiv L'' p.2
      have hkv : k.val = vf.val * G2 + gf.val := by
        have h1 : (cV6.symm p).val = k.val := congrArg Fin.val (cV6.symm_apply_apply k)
        exact h1.symm
      refine ⟨vf.isLt, gf.isLt, hkv, ?_, ?_⟩
      · rw [hkv, Nat.mul_comm, Nat.mul_add_div hG_pos, Nat.div_eq_of_lt gf.isLt, Nat.add_zero]
      · rw [hkv, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt gf.isLt]
    have hrem_out : rem - packSt7Cost m cf.nX L'' w ≤ r3 :=
      packPost1_rem_mono
        (packPost1_rem_trans (packPost1_rem_trans (packPost1_rem_trans hr0 hr1) hr2) hr3) hcost_le
    have hseq := e0.trans (hMemStmt_seq_eq hw1 hm0 e1 (hMemStmt_seq_eq hw1 hm1 e2 e3))
    refine ⟨w3, r3, zOutP, zInP, hseq, hrem_out, hm3,
      by rw [hHp3]; exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _),
      by rw [hHp3]; dsimp only [hpInit]; rw [Nat.add_assoc]; exact Nat.add_le_add_left hsz_le hp0,
      hP2_3, hTD_3,
      by rw [hOH3]; exact h300,
      by rw [hOH3, hHp3, hV_eq]; dsimp only [hpInit]
         exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide)) hp0)
           (Nat.le_add_right _ _),
      by rw [hIH3]; exact le_trans h300 (Nat.le_add_right _ _),
      by rw [hIH3, hHp3, hV_eq]; dsimp only [hpInit]
         exact le_trans (le_of_eq (by ring : hp0 + 2 * (nB * G2) + 2 * (nB * G2) =
           hp0 + 4 * (nB * G2))) (Nat.le_add_right _ _),
      by rw [hAI3]; exact le_trans h300 (Nat.le_add_right _ _),
      by rw [hAI3, hHp3, hZ_eq]; dsimp only [hpInit]
         exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide)) _,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      obtain ⟨hv, hg, hkv, _, _⟩ := hdecomp k
      have hc := hI3.1 _ hv _ hg
      rw [hOH3, pack_padOutList_length, hpc_eq]
      exact ⟨by dsimp only [zOutP, zOD]; rw [hkv]; exact hc.1, by rw [hkv]; exact hc.2.1⟩
    · intro k _
      obtain ⟨hv, hg, hkv, _, _⟩ := hdecomp k
      have hc := hI3.1 _ hv _ hg
      have hkp : k.val * pc + pc ≤ nB * G2 * pc := packPost1_succ_mul_le (k.isLt.trans_eq hV_eq)
      refine ⟨le_trans h300 (le_trans (Nat.le_add_right _ _)
          (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))),
        by rw [pack_padOutList_length, hpc_eq, hHp3]; dsimp only [zOutP, zOD, hpInit]
           calc hp0 + 4 * (nB * G2) + 3 * (nB * G2 * pc) + k.val * pc + pc
               = hp0 + 4 * (nB * G2) + (3 * (nB * G2 * pc) + (k.val * pc + pc)) := by ring
             _ ≤ hp0 + 4 * (nB * G2) + (3 * (nB * G2 * pc) + nB * G2 * pc) :=
               Nat.add_le_add_left (Nat.add_le_add_left hkp _) _
             _ = hp0 + 4 * (nB * G2) + 4 * (nB * G2 * pc) := by ring,
        fun j => ?_⟩
      have hj : j.val < pc := j.isLt.trans_eq ((pack_padOutList_length P ℓ (cV6 k)).trans hpc_eq)
      rw [pack_padOutList_getElem_val]
      dsimp only [zOutP, zOD]
      rw [hkv]
      exact (hc.2.2.2.2.1 j.val hj).trans
        (congrArg (fun x => (((canonPackedNewBaseEquiv P cf.eX).symm (cV6 k).1).val * x +
          j.val) * G2 + (finVecEquiv L'' (cV6 k).2).val) hpc_eq.symm)
    · intro k
      obtain ⟨hv, hg, hkv, hkd, hkm⟩ := hdecomp k
      have hc := hI3.1 _ hv _ hg
      rw [hIH3, pack_padInList_length, hpc_eq]
      exact ⟨by dsimp only [zInP, zOD]; rw [hkd, hkm, hkv]; exact hc.2.2.1,
        by rw [hkv]; exact hc.2.2.2.1⟩
    · intro k _
      obtain ⟨hv, hg, _, hkd, hkm⟩ := hdecomp k
      have hv' := pp1_xor_one_lt hnB_ev hv
      have hc' := hI3.1 _ hv' _ hg
      have hk' : (((canonPackedNewBaseEquiv P cf.eX).symm (cV6 k).1).val ^^^ 1) * G2 +
          (finVecEquiv L'' (cV6 k).2).val < nB * G2 := packPost1_mul_add_lt hv' hg
      have hk'p : ((((canonPackedNewBaseEquiv P cf.eX).symm (cV6 k).1).val ^^^ 1) * G2 +
          (finVecEquiv L'' (cV6 k).2).val) * pc + pc ≤ nB * G2 * pc := packPost1_succ_mul_le hk'
      refine ⟨le_trans h300 (le_trans (Nat.le_add_right _ _)
          (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))),
        by rw [pack_padInList_length, hpc_eq, hHp3]; dsimp only [zInP, zOD, hpInit]
           rw [hkd, hkm]
           calc hp0 + 4 * (nB * G2) + 3 * (nB * G2 * pc) + _ * pc + pc
               = hp0 + 4 * (nB * G2) + (3 * (nB * G2 * pc) + (_ * pc + pc)) := by ring
             _ ≤ hp0 + 4 * (nB * G2) + (3 * (nB * G2 * pc) + nB * G2 * pc) :=
               Nat.add_le_add_left (Nat.add_le_add_left hk'p _) _
             _ = hp0 + 4 * (nB * G2) + 4 * (nB * G2 * pc) := by ring,
        fun j => ?_⟩
      have hj : j.val < pc := j.isLt.trans_eq ((pack_padInList_length P ℓ (cV6 k)).trans hpc_eq)
      rw [pack_padInList_getElem_val]
      have hts : (cf.eX.symm (cV6 k).1.1).val * lanePackJ (2 ^ P.m) +
          (((canonTagEquiv P.m).symm (cV6 k).1.2).val ^^^ 1) =
          ((canonPackedNewBaseEquiv P cf.eX).symm (cV6 k).1).val ^^^ 1 :=
        (canonTagShift_newBase_idx P cf.eX (cV6 k).1).symm.trans
          (pp1_tagShift_idx P cf.eX (cV6 k).1)
      rw [hts]
      dsimp only [zInP, zOD]
      rw [hkd, hkm]
      exact (hc'.2.2.2.2.1 j.val hj).trans
        (congrArg (fun x => ((((canonPackedNewBaseEquiv P cf.eX).symm (cV6 k).1).val ^^^ 1) * x +
          j.val) * G2 + (finVecEquiv L'' (cV6 k).2).val) hpc_eq.symm)
    · intro z
      let zz := cZ z
      let vf := (canonPackedNewBaseEquiv P cf.eX).symm zz.1.1
      let gf := finVecEquiv L'' zz.2
      have hn : zz.1.2.val < pc := zz.1.2.isLt.trans_eq hpc_eq
      have hzv : z.val = (vf.val * pc + zz.1.2.val) * G2 + gf.val := by
        have h1 : (cZ.symm zz).val = z.val := congrArg Fin.val (cZ.symm_apply_apply z)
        rw [← h1, packPadZEquiv_symm_val]
        exact congrArg (fun x => (vf.val * x + zz.1.2.val) * G2 + gf.val) hpc_eq
      have hc := (hI3.1 vf.val vf.isLt gf.val gf.isLt).2.2.2.2.2 zz.1.2.val hn
      obtain ⟨hep1, hep2⟩ := pack_padArc_endpoints_val P cf.eX ℓ zz
      have hts : (cf.eX.symm zz.1.1.1).val * lanePackJ (2 ^ P.m) +
          (((canonTagEquiv P.m).symm zz.1.1.2).val ^^^ 1) = vf.val ^^^ 1 :=
        (canonTagShift_newBase_idx P cf.eX zz.1.1).symm.trans
          (pp1_tagShift_idx P cf.eX zz.1.1)
      rw [hAI3, hzv, hep1, hep2, hts]
      exact hc
    · intro x hx hnc hrg
      rw [hHp3] at hrg
      exact (hI3.2 x hx (packPost1_not_mem_sub (by decide) hnc) hrg).trans
        ((hf2 x hx (packPost1_not_mem_sub (by decide) hnc)).trans
          ((hf1 x hx (packPost1_not_mem_sub (by decide) hnc)).trans (hf0 x hx)))

end MemStmtDiag

end Superlinear.CompressionBridge
