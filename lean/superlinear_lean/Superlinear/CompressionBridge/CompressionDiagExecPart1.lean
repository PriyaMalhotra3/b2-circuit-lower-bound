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

public import Superlinear.CompressionBridge.CompressionDiagExecDefs

/-!
# Compression-to-Diag Generic `hExecFlatStep` Engine (`§4B.3a`)
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

section MemStmtDiag

/-! ##### Private micro-lemmas for `AllSlotsLt`, `maxConst`, and single-statement execution -/

private def epVarsInB : HExpr → Bool
  | .const _ => true
  | .var s => decide (32 ≤ s ∧ s < 260)
  | .bin _ e1 e2 => epVarsInB e1 && epVarsInB e2
  | .load e => epVarsInB e
  | .descr e => epVarsInB e

private lemma ep_vi {w : ℕ} (h260 : 260 ≤ 2 ^ w) :
    ∀ {e : HExpr}, epVarsInB e = true → e.VarsIn 32 (2 ^ w)
  | .const _, _ => trivial
  | .var _, h => by
    simp only [epVarsInB, decide_eq_true_eq] at h
    exact ⟨h.1, lt_of_lt_of_le h.2 h260⟩
  | .bin _ _ _, h => by
    simp only [epVarsInB, Bool.and_eq_true] at h
    exact ⟨ep_vi h260 h.1, ep_vi h260 h.2⟩
  | .load e, h => ep_vi (e := e) h260 h
  | .descr e, h => ep_vi (e := e) h260 h

private lemma ep_assign_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h260 : 260 ≤ 2 ^ w)
    {dst : ℕ} {e : HExpr} (hd : dst < 260) (hsp : e.depth ≤ 32) (hv : epVarsInB e = true) :
    (hAssign dst e).AllSlotsLt (2 ^ w) :=
  hAssign_allSlotsLt w dst e (lt_of_lt_of_le hd h260) h32 hsp (ep_vi h260 hv)

private lemma ep_store_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h260 : 260 ≤ 2 ^ w)
    {a v : HExpr} (h1 : a.depth ≤ 32) (h2 : 1 + v.depth ≤ 32)
    (hva : epVarsInB a = true) (hvv : epVarsInB v = true) :
    (hStore a v).AllSlotsLt (2 ^ w) :=
  hStore_allSlotsLt w a v h32 h1 h2 (ep_vi h260 hva) (ep_vi h260 hvv)

private lemma ep_not_mem_300 {l : List ℕ} (hl : ∀ y ∈ l, y < 300) {x : ℕ} (hx : 300 ≤ x) :
    x ∉ l := fun h => by have := hl x h; omega

private lemma ep_not_mem_sub {l1 l2 : List ℕ} (hsub : ∀ y ∈ l1, y ∈ l2) {x : ℕ}
    (hx : x ∉ l2) : x ∉ l1 := fun h => hx (hsub x h)

private lemma ep_ne_of_not_mem {l : List ℕ} {d x : ℕ} (hd : d ∈ l) (hx : x ∉ l) : x ≠ d :=
  fun h => hx (h ▸ hd)

private lemma ep_512 {w : ℕ} (hw : 9 ≤ w) : 512 ≤ 2 ^ w :=
  le_trans (by decide : 512 ≤ 2 ^ 9) (Nat.pow_le_pow_right (by decide) hw)

private lemma ep_256_half {w : ℕ} (hw : 9 ≤ w) : 256 ≤ 2 ^ (w - 1) :=
  le_trans (by decide : 256 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega))

private lemma ep_ev_var {w R A : ℕ} {Dc wm : ℕ → ℕ} {s v : ℕ} (h : wm s = v) :
    evalHExpr w R A Dc wm (eV s) = some v := by
  rw [← h]; exact evalHExpr_var s

private lemma ep_ev_add_c {w R A : ℕ} {Dc wm : ℕ → ℕ} {s a c : ℕ}
    (hs : wm s = a) (hlt : a + c < 2 ^ w) :
    evalHExpr w R A Dc wm (eAdd (eV s) (eC c)) = some (a + c) :=
  evalHExpr_add (ep_ev_var hs) (evalHExpr_const (by omega)) hlt

private lemma ep_ev_add_mul {w R A : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    {s1 s2 a i c : ℕ} (h1 : wm s1 = a) (h2 : wm s2 = i)
    (hc : c < 256) (hlt : a + c * i < 2 ^ w) :
    evalHExpr w R A Dc wm (eAdd (eV s1) (eMul (eV s2) (eC c))) = some (a + c * i) := by
  have h512 := ep_512 hw
  have hhalf := ep_256_half hw
  have hm : evalHExpr w R A Dc wm (eMul (eV s2) (eC c)) = some (c * i) := by
    rw [Nat.mul_comm c i]
    exact evalHExpr_mul (ep_ev_var h2) (evalHExpr_const (by omega))
      (by rw [Nat.mul_comm]; omega) (by omega)
  exact evalHExpr_add (ep_ev_var h1) hm hlt

private lemma ep_a_const {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (dst c rem : ℕ) (hwm : ∀ a, wm a < 2 ^ w) (hc : c < 2 ^ w) (hrem : 50 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eC c)) wm om rem = some (wm', om, rem') ∧
      rem - 50 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = c ∧
      (∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ := hDoAssign (dst := dst) (e := eC c)
    (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) (rem := rem) (by omega) (by simp [HExpr.depth]) trivial hwm trivial
    (evalHExpr_const hc) (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, hw', hv, hf⟩

private lemma ep_a_var {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s rem : ℕ) {v : ℕ} (hs : 32 ≤ s ∧ s < 260) (hwm : ∀ a, wm a < 2 ^ w)
    (hv0 : wm s = v) (hrem : 50 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eV s)) wm om rem = some (wm', om, rem') ∧
      rem - 50 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = v ∧
      (∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have h512 := ep_512 hw
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ := hDoAssign (dst := dst) (e := eV s)
    (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) (rem := rem) (by omega) (by simp [HExpr.depth]) ⟨hs.1, by omega⟩ hwm trivial
    (ep_ev_var hv0) (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, hw', hv, hf⟩

private lemma ep_a_add_c {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s c rem : ℕ) {a : ℕ} (hs : 32 ≤ s ∧ s < 260) (hwm : ∀ x, wm x < 2 ^ w)
    (ha : wm s = a) (hlt : a + c < 2 ^ w) (hrem : 120 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eAdd (eV s) (eC c))) wm om rem =
        some (wm', om, rem') ∧
      rem - 120 ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧ wm' dst = a + c ∧
      (∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have h512 := ep_512 hw
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ := hDoAssign (dst := dst)
    (e := eAdd (eV s) (eC c))
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem) (by omega)
    (by simp [HExpr.depth]) ⟨⟨hs.1, by omega⟩, trivial⟩ hwm ⟨trivial, trivial⟩
    (ep_ev_add_c ha hlt) (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, hw', hv, hf⟩

private lemma ep_a_add_v {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s1 s2 rem : ℕ) {a b : ℕ} (hs1 : 32 ≤ s1 ∧ s1 < 260) (hs2 : 32 ≤ s2 ∧ s2 < 260)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s1 = a) (hb : wm s2 = b) (hlt : a + b < 2 ^ w)
    (hrem : 120 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eAdd (eV s1) (eV s2))) wm om rem =
        some (wm', om, rem') ∧
      rem - 120 ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧ wm' dst = a + b ∧
      (∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have h512 := ep_512 hw
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ := hDoAssign (dst := dst)
    (e := eAdd (eV s1) (eV s2))
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem) (by omega)
    (by simp [HExpr.depth]) ⟨⟨hs1.1, by omega⟩, ⟨hs2.1, by omega⟩⟩ hwm ⟨trivial, trivial⟩
    (evalHExpr_add (ep_ev_var ha) (ep_ev_var hb) hlt) (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, hw', hv, hf⟩

private lemma ep_a_add_mul {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s1 s2 c rem : ℕ) {a i : ℕ} (hs1 : 32 ≤ s1 ∧ s1 < 260) (hs2 : 32 ≤ s2 ∧ s2 < 260)
    (hc : c < 256) (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s1 = a) (hi : wm s2 = i)
    (hlt : a + c * i < 2 ^ w) (hrem : 66 * w + 204 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eAdd (eV s1) (eMul (eV s2) (eC c)))) wm om rem =
        some (wm', om, rem') ∧
      rem - (66 * w + 204) ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧ wm' dst = a + c * i ∧
      (∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have h512 := ep_512 hw
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ := hDoAssign (dst := dst)
    (e := eAdd (eV s1) (eMul (eV s2) (eC c)))
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem) (by omega)
    (by simp [HExpr.depth]) ⟨⟨hs1.1, by omega⟩, ⟨⟨hs2.1, by omega⟩, trivial⟩⟩ hwm
    ⟨trivial, ⟨trivial, trivial⟩⟩ (ep_ev_add_mul hw ha hi hc hlt)
    (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, hw', hv, hf⟩

private lemma ep_a_load_v {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s rem : ℕ) {a v : ℕ} (hs : 32 ≤ s ∧ s < 260) (hwm : ∀ x, wm x < 2 ^ w)
    (ha : wm s = a) (ha32 : 32 ≤ a) (hm : wm a = v) (hrem : 80 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eLoad (eV s))) wm om rem = some (wm', om, rem') ∧
      rem - 80 ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧ wm' dst = v ∧
      (∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have h512 := ep_512 hw
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ := hDoAssign (dst := dst) (val := v)
    (e := eLoad (eV s))
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem) (by omega) (by simp [HExpr.depth])
    ⟨hs.1, by omega⟩ hwm ⟨trivial, a, ep_ev_var ha, ha32⟩
    (by rw [← hm]; exact evalHExpr_load (ep_ev_var ha)) (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, hw', hv, hf⟩

private lemma ep_a_load_add {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s c rem : ℕ) {a v : ℕ} (hs : 32 ≤ s ∧ s < 260) (hwm : ∀ x, wm x < 2 ^ w)
    (ha : wm s = a) (ha32 : 32 ≤ a) (hlt : a + c < 2 ^ w) (hm : wm (a + c) = v)
    (hrem : 140 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eLoad (eAdd (eV s) (eC c)))) wm om rem =
        some (wm', om, rem') ∧
      rem - 140 ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧ wm' dst = v ∧
      (∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have h512 := ep_512 hw
  have hea := ep_ev_add_c (w := w) (R := R) (A := A) (Dc := Dc) ha hlt
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ := hDoAssign (dst := dst) (val := v)
    (e := eLoad (eAdd (eV s) (eC c)))
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem) (by omega)
    (by simp [HExpr.depth]) ⟨⟨hs.1, by omega⟩, trivial⟩ hwm
    ⟨⟨trivial, trivial⟩, a + c, hea, by omega⟩
    (by rw [← hm]; exact evalHExpr_load hea) (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, hw', hv, hf⟩

private lemma ep_s_v_c {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (p c rem : ℕ) {a : ℕ} (hp : 32 ≤ p ∧ p < 260) (hwm : ∀ x, wm x < 2 ^ w)
    (ha : wm p = a) (hc : c < 2 ^ w) (hrem : 80 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hStore (eV p) (eC c)) wm om rem = some (wm', om, rem') ∧
      rem - 80 ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧ wm' a = c ∧
      (∀ x, 32 ≤ x → x ≠ a → wm' x = wm x) := by
  have h512 := ep_512 hw
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ := hDoStore (addrE := eV p) (valE := eC c)
    (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) (rem := rem) (by omega) (by simp [HExpr.depth]) (by simp [HExpr.depth])
    ⟨hp.1, by omega⟩ trivial hwm trivial trivial (ep_ev_var ha) (evalHExpr_const hc)
    (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, hw', hv, hf⟩

private lemma ep_s_v_v {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (p s rem : ℕ) {a v : ℕ} (hp : 32 ≤ p ∧ p < 260) (hs : 32 ≤ s ∧ s < 260)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm p = a) (hv0 : wm s = v) (hrem : 80 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hStore (eV p) (eV s)) wm om rem = some (wm', om, rem') ∧
      rem - 80 ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧ wm' a = v ∧
      (∀ x, 32 ≤ x → x ≠ a → wm' x = wm x) := by
  have h512 := ep_512 hw
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ := hDoStore (addrE := eV p) (valE := eV s)
    (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) (rem := rem) (by omega) (by simp [HExpr.depth]) (by simp [HExpr.depth])
    ⟨hp.1, by omega⟩ ⟨hs.1, by omega⟩ hwm trivial trivial (ep_ev_var ha) (ep_ev_var hv0)
    (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, hw', hv, hf⟩

private lemma ep_s_add_c {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (p c v rem : ℕ) {a : ℕ} (hp : 32 ≤ p ∧ p < 260) (hwm : ∀ x, wm x < 2 ^ w)
    (ha : wm p = a) (hlt : a + c < 2 ^ w) (hv_w : v < 2 ^ w) (hrem : 140 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hStore (eAdd (eV p) (eC c)) (eC v)) wm om rem =
        some (wm', om, rem') ∧
      rem - 140 ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧ wm' (a + c) = v ∧
      (∀ x, 32 ≤ x → x ≠ a + c → wm' x = wm x) := by
  have h512 := ep_512 hw
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ := hDoStore (addrE := eAdd (eV p) (eC c))
    (valE := eC v)
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem) (by omega) (by simp [HExpr.depth])
    (by simp [HExpr.depth]) ⟨⟨hp.1, by omega⟩, trivial⟩ trivial hwm ⟨trivial, trivial⟩ trivial
    (ep_ev_add_c ha hlt) (evalHExpr_const hv_w) (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, hw', hv, hf⟩

private lemma ep_s_add_v {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (p c s rem : ℕ) {a v : ℕ} (hp : 32 ≤ p ∧ p < 260) (hs : 32 ≤ s ∧ s < 260)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm p = a) (hlt : a + c < 2 ^ w) (hv0 : wm s = v)
    (hrem : 140 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hStore (eAdd (eV p) (eC c)) (eV s)) wm om rem =
        some (wm', om, rem') ∧
      rem - 140 ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧ wm' (a + c) = v ∧
      (∀ x, 32 ≤ x → x ≠ a + c → wm' x = wm x) := by
  have h512 := ep_512 hw
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ := hDoStore (addrE := eAdd (eV p) (eC c))
    (valE := eV s)
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem) (by omega) (by simp [HExpr.depth])
    (by simp [HExpr.depth]) ⟨⟨hp.1, by omega⟩, trivial⟩ ⟨hs.1, by omega⟩ hwm
    ⟨trivial, trivial⟩ trivial (ep_ev_add_c ha hlt) (ep_ev_var hv0)
    (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, hw', hv, hf⟩

private lemma ep_s_add_e {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (p c : ℕ) (e : HExpr) (rem : ℕ) {a v : ℕ} (hp : 32 ≤ p ∧ p < 260)
    (hd : e.depth ≤ 31) (hve : e.VarsIn 32 (2 ^ w)) (hwm : ∀ x, wm x < 2 ^ w)
    (ha : wm p = a) (hlt : a + c < 2 ^ w) (hle : e.LoadsGe 32 w R A Dc wm)
    (hev : evalHExpr w R A Dc wm e = some v) (hrem : 120 + hExprCost w e ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hStore (eAdd (eV p) (eC c)) e) wm om rem =
        some (wm', om, rem') ∧
      rem - (120 + hExprCost w e) ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧ wm' (a + c) = v ∧
      (∀ x, 32 ≤ x → x ≠ a + c → wm' x = wm x) := by
  have h512 := ep_512 hw
  obtain ⟨wm', rem', he, hr, hw', hv, hf⟩ := hDoStore (addrE := eAdd (eV p) (eC c))
    (valE := e)
    (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) (rem := rem) (by omega) (by simp [HExpr.depth]) (by omega)
    ⟨⟨hp.1, by omega⟩, trivial⟩ hve hwm ⟨trivial, trivial⟩ hle (ep_ev_add_c ha hlt) hev
    (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, hw', hv, hf⟩

private lemma ep_sub_le {a b c : ℕ} (h : a - b ≤ c) : a ≤ c + b :=
  Nat.sub_le_iff_le_add.mp h

private lemma ep_sub_of_le {a b c : ℕ} (h : a ≤ c + b) : a - b ≤ c :=
  Nat.sub_le_iff_le_add.mpr h

private lemma ep_ne_300 {s x : ℕ} (hs : s < 300) (hx : 300 ≤ x) : s ≠ x := by omega

private lemma ep_lt_300 {s x : ℕ} (hs : s < 300) (hx : 300 ≤ x) : s < x := by omega

private lemma ep_32_of_300 {x : ℕ} (hx : 300 ≤ x) : 32 ≤ x := by omega

private lemma ep_lt_add_l {a b c : ℕ} (h : a + b < c) : a < c := by omega

private lemma ep_lt_add_r {a b c : ℕ} (h : a + b < c) : b < c := by omega

private lemma ep_lt_add4 {a b c d m : ℕ} (h : a + b + c + d < m) : b + c + d < m := by omega

private lemma ep_le_add_l {a b c : ℕ} (h : a + b ≤ c) : a ≤ c := by omega

private lemma ep_rem_step {r0 r1 a b : ℕ} (h0 : a + b ≤ r0) (h1 : r0 - a ≤ r1) : b ≤ r1 := by omega

private lemma ep_lin_le (w : ℕ) {a1 b1 a2 b2 : ℕ} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    a1 * w + b1 ≤ a2 * w + b2 :=
  Nat.add_le_add (Nat.mul_le_mul_right w ha) hb

private lemma ep_idx_lt {p k i n d m : ℕ} (hi : i < n) (hd : d < k) (h : p + k * n ≤ m) :
    p + k * i + d < m := by
  have h1 : k * (i + 1) ≤ k * n := Nat.mul_le_mul_left k hi
  rw [Nat.mul_add, Nat.mul_one] at h1
  omega

private lemma ep_assoc7 {a b c d e f g r : ℕ}
    (h : a + b + c + d + e + f + g ≤ r) :
    a + (b + (c + (d + (e + (f + g))))) ≤ r := by omega

private lemma ep_sub7 {r0 r1 r2 r3 r4 r5 r6 r7 a b c d e f g tot : ℕ}
    (ht : a + b + c + d + e + f + g ≤ tot)
    (h1 : r0 - a ≤ r1) (h2 : r1 - b ≤ r2) (h3 : r2 - c ≤ r3) (h4 : r3 - d ≤ r4)
    (h5 : r4 - e ≤ r5) (h6 : r5 - f ≤ r6) (h7 : r6 - g ≤ r7) :
    r0 - tot ≤ r7 := by omega

private lemma ep_mul_lt_of_add {p k n c m : ℕ} (hk : 1 ≤ k) (h : p + k * n + c < m) :
    n < m := by
  have : n ≤ k * n := Nat.le_mul_of_pos_left n hk
  omega

private lemma ep_mul_lt_of_le {p k n b m : ℕ} (hk : 1 ≤ k) (h1 : p + k * n ≤ b) (h2 : b < m) :
    n < m := by
  have : n ≤ k * n := Nat.le_mul_of_pos_left n hk
  omega

private lemma ep_seq {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {s1 s2 : MemStmt} {w0 w1 w2 om : ℕ → ℕ} {r0 r1 r2 : ℕ}
    (hw0 : ∀ x, w0 x < 2 ^ w)
    (h1 : evalMemStmt w R A u Dc s1 w0 om r0 = some (w1, om, r1))
    (h2 : evalMemStmt w R A u Dc s2 w1 om r1 = some (w2, om, r2)) :
    evalMemStmt w R A u Dc (.seq s1 s2) w0 om r0 = some (w2, om, r2) :=
  hMemStmt_seq_eq (by omega) hw0 h1 h2

private lemma ep_mSeq_cons {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {s : MemStmt} {ss : List MemStmt} {w0 w1 w2 om : ℕ → ℕ} {r0 r1 r2 : ℕ}
    (hw0 : ∀ x, w0 x < 2 ^ w)
    (h1 : evalMemStmt w R A u Dc s w0 om r0 = some (w1, om, r1))
    (h2 : evalMemStmt w R A u Dc (mSeqList ss) w1 om r1 = some (w2, om, r2)) :
    evalMemStmt w R A u Dc (mSeqList (s :: ss)) w0 om r0 = some (w2, om, r2) :=
  hMemStmt_mSeqList_cons (by omega) s ss w0 om w1 om w2 om r0 r1 r2 hw0 h1 h2

private lemma ep_mSeq_app {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {xs ys : List MemStmt} (hxs : xs ≠ []) (hys : ys ≠ [])
    {w0 w1 w2 om : ℕ → ℕ} {r0 r1 r2 : ℕ} (hw0 : ∀ x, w0 x < 2 ^ w)
    (h1 : evalMemStmt w R A u Dc (mSeqList xs) w0 om r0 = some (w1, om, r1))
    (h2 : evalMemStmt w R A u Dc (mSeqList ys) w1 om r1 = some (w2, om, r2)) :
    evalMemStmt w R A u Dc (mSeqList (xs ++ ys)) w0 om r0 = some (w2, om, r2) :=
  evalMemStmt_mSeqList_append (by omega) xs ys hxs hys w0 om w1 om w2 om r0 r1 r2 hw0 h1 h2

private lemma ep_store_op7 {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (p sCnt sArgs : ℕ) (cktE nArgsE : HExpr) (rem : ℕ)
    {a cnt ckt nArgs argsP : ℕ}
    (hp : 32 ≤ p ∧ p < 260) (hCnt : 32 ≤ sCnt ∧ sCnt < 260)
    (hArgs : 32 ≤ sArgs ∧ sArgs < 260)
    (hdC : cktE.depth ≤ 31) (hvC : cktE.VarsIn 32 (2 ^ w))
    (hdN : nArgsE.depth ≤ 31) (hvN : nArgsE.VarsIn 32 (2 ^ w))
    (hwm : ∀ x, wm x < 2 ^ w) (ha300 : 300 ≤ a) (ha_w : a + 6 < 2 ^ w)
    (ha : wm p = a) (hvc : wm sCnt = cnt) (hva : wm sArgs = argsP)
    (hCkt : ∀ w', (∀ x, 32 ≤ x → (x < a ∨ a + 7 ≤ x) → w' x = wm x) →
      cktE.LoadsGe 32 w R A Dc w' ∧ evalHExpr w R A Dc w' cktE = some ckt)
    (hNArgs : ∀ w', (∀ x, 32 ≤ x → (x < a ∨ a + 7 ≤ x) → w' x = wm x) →
      nArgsE.LoadsGe 32 w R A Dc w' ∧ evalHExpr w R A Dc w' nArgsE = some nArgs)
    (hrem : 880 + hExprCost w cktE + hExprCost w nArgsE ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mSeqList [
        hStore (eV p) (eC 0),
        hStore (eAdd (eV p) (eC 1)) (eV sCnt),
        hStore (eAdd (eV p) (eC 2)) (eC 0),
        hStore (eAdd (eV p) (eC 3)) cktE,
        hStore (eAdd (eV p) (eC 4)) (eC 0),
        hStore (eAdd (eV p) (eC 5)) nArgsE,
        hStore (eAdd (eV p) (eC 6)) (eV sArgs)]) wm om rem = some (wm', om, rem') ∧
      rem - (880 + hExprCost w cktE + hExprCost w nArgsE) ≤ rem' ∧
      (∀ x, wm' x < 2 ^ w) ∧
      wm' a = 0 ∧ wm' (a + 1) = cnt ∧ wm' (a + 2) = 0 ∧ wm' (a + 3) = ckt ∧
      wm' (a + 4) = 0 ∧ wm' (a + 5) = nArgs ∧ wm' (a + 6) = argsP ∧
      (∀ x, 32 ≤ x → (x < a ∨ a + 7 ≤ x) → wm' x = wm x) := by
  have h512 := ep_512 hw
  obtain ⟨w1, r1, e1, hr1, hw1, v1, f1⟩ := ep_s_v_c
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw p 0 rem hp hwm ha
    (by omega) (by omega)
  obtain ⟨w2, r2, e2, hr2, hw2, v2, f2⟩ := ep_s_add_v
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw p 1 sCnt r1 hp hCnt hw1
    ((f1 p hp.1 (by omega)).trans ha) (by omega) ((f1 sCnt hCnt.1 (by omega)).trans hvc) (by omega)
  obtain ⟨w3, r3, e3, hr3, hw3, v3, f3⟩ := ep_s_add_c
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw p 2 0 r2 hp hw2
    ((f2 p hp.1 (by omega)).trans ((f1 p hp.1 (by omega)).trans ha)) (by omega) (by omega)
    (by omega)
  have hk3 : ∀ x, 32 ≤ x → (x < a ∨ a + 7 ≤ x) → w3 x = wm x := fun x hx hrg =>
    (f3 x hx (by omega)).trans ((f2 x hx (by omega)).trans (f1 x hx (by omega)))
  obtain ⟨hlC, heC⟩ := hCkt w3 hk3
  obtain ⟨w4, r4, e4, hr4, hw4, v4, f4⟩ := ep_s_add_e
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw p 3 cktE r3 hp hdC hvC hw3
    ((hk3 p hp.1 (Or.inl (by omega))).trans ha) (by omega) hlC heC (by omega)
  obtain ⟨w5, r5, e5, hr5, hw5, v5, f5⟩ := ep_s_add_c
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw p 4 0 r4 hp hw4
    ((f4 p hp.1 (by omega)).trans ((hk3 p hp.1 (Or.inl (by omega))).trans ha))
    (by omega) (by omega) (by omega)
  have hk5 : ∀ x, 32 ≤ x → (x < a ∨ a + 7 ≤ x) → w5 x = wm x := fun x hx hrg =>
    (f5 x hx (by omega)).trans ((f4 x hx (by omega)).trans (hk3 x hx hrg))
  obtain ⟨hlN, heN⟩ := hNArgs w5 hk5
  obtain ⟨w6, r6, e6, hr6, hw6, v6, f6⟩ := ep_s_add_e
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw p 5 nArgsE r5 hp hdN hvN hw5
    ((hk5 p hp.1 (Or.inl (by omega))).trans ha) (by omega) hlN heN (by omega)
  obtain ⟨w7, r7, e7, hr7, hw7, v7, f7⟩ := ep_s_add_v
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw p 6 sArgs r6 hp hArgs hw6
    ((f6 p hp.1 (by omega)).trans ((hk5 p hp.1 (Or.inl (by omega))).trans ha)) (by omega)
    ((f6 sArgs hArgs.1 (by omega)).trans ((hk5 sArgs hArgs.1 (Or.inl (by omega))).trans hva))
    (by omega)
  have hev := ep_seq hw hwm e1 (ep_seq hw hw1 e2 (ep_seq hw hw2 e3
    (ep_seq hw hw3 e4 (ep_seq hw hw4 e5 (ep_seq hw hw5 e6 e7)))))
  refine ⟨w7, r7, hev, by omega, hw7, ?_, ?_, ?_, ?_, ?_, ?_, v7, fun x hx hrg =>
    (f7 x hx (by omega)).trans ((f6 x hx (by omega)).trans (hk5 x hx hrg))⟩
  · exact (f7 _ (by omega) (by omega)).trans ((f6 _ (by omega) (by omega)).trans
      ((f5 _ (by omega) (by omega)).trans ((f4 _ (by omega) (by omega)).trans
      ((f3 _ (by omega) (by omega)).trans ((f2 _ (by omega) (by omega)).trans v1)))))
  · exact (f7 _ (by omega) (by omega)).trans ((f6 _ (by omega) (by omega)).trans
      ((f5 _ (by omega) (by omega)).trans ((f4 _ (by omega) (by omega)).trans
      ((f3 _ (by omega) (by omega)).trans v2))))
  · exact (f7 _ (by omega) (by omega)).trans ((f6 _ (by omega) (by omega)).trans
      ((f5 _ (by omega) (by omega)).trans ((f4 _ (by omega) (by omega)).trans v3)))
  · exact (f7 _ (by omega) (by omega)).trans ((f6 _ (by omega) (by omega)).trans
      ((f5 _ (by omega) (by omega)).trans v4))
  · exact (f7 _ (by omega) (by omega)).trans ((f6 _ (by omega) (by omega)).trans v5)
  · exact (f7 _ (by omega) (by omega)).trans v6

private lemma ep_symOpsMem_singleton {wm : ℕ → ℕ} {p lo hi : ℕ} {op : SymOp}
    (h : SymOpMem wm p op lo hi) : SymOpsMem wm p lo hi [op] := by
  intro k
  have hk0 : k.val = 0 := Nat.lt_one_iff.mp k.isLt
  simpa [hk0] using h

private lemma ep_take_succ {α : Type*} (l : List α) {q : ℕ} (hq : q < l.length) :
    l.take (q + 1) = l.take q ++ [l[q]'hq] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hq]; rfl

private lemma ep_take_map_sum_le {α : Type*} (f : α → ℕ) (l : List α) (q : ℕ) :
    ((l.take q).map f).sum ≤ (l.map f).sum := by
  have h : l = l.take q ++ l.drop q := (List.take_append_drop q l).symm
  conv_rhs => rw [h, List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

private lemma ep_finPrefixTake_le {m : ℕ} (f : Fin m → ℕ) (q : ℕ) :
    finPrefixTake f q ≤ ∑ j : Fin m, f j := by
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs <;> omega

private lemma ep_finPrefixTake_eq_off {m : ℕ} (f : Fin m → ℕ) (i : Fin m) :
    finPrefixTake f i.val = finPrefixOff f i :=
  (finPrefixOff_eq_sum_lt f i.val i.isLt).symm

private lemma ep_sum_flatMap {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]

private lemma ep_sum_map_const {α : Type*} (l : List α) (c : ℕ) :
    (l.map fun _ => c).sum = c * l.length := by
  induction l with
  | nil => simp
  | cons _ t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

/-! ##### `hCloneOpsRange` -/

/-- Clone `dvOpCnt` ops starting at `dvOpPtr` into `dvNewOpPtr`, shifting arg wire offsets by
`dvWireOff` and allocating fresh `args` pairs on `dvHeap`. -/
def hCloneOpsRange : MemStmt :=
  mSeqList [
    hForRange dvQ dvQBnd (eC 0) (eV dvOpCnt) (mSeqList [
      hAssign dvOpX (eAdd (eV dvOpPtr) (eMul (eV dvQ) (eC 7))),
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
        hStore (eAdd (eV dvTmp3) (eC 1)) (eLoad (eAdd (eV dvTmp2) (eC 1)))
      ]),
      hAssign dvTmp2 (eAdd (eV dvNewOpPtr) (eMul (eV dvQ) (eC 7))),
      hStore (eV dvTmp2) (eC 0),
      hStore (eAdd (eV dvTmp2) (eC 1)) (eV dvTmp1),
      hStore (eAdd (eV dvTmp2) (eC 2)) (eC 0),
      hStore (eAdd (eV dvTmp2) (eC 3)) (eV dvOpCkt),
      hStore (eAdd (eV dvTmp2) (eC 4)) (eC 0),
      hStore (eAdd (eV dvTmp2) (eC 5)) (eV dvOpNArgs),
      hStore (eAdd (eV dvTmp2) (eC 6)) (eV dvNewArgs)
    ]),
    hAssign dvNewOpPtr (eAdd (eV dvNewOpPtr) (eMul (eV dvOpCnt) (eC 7)))
  ]

lemma hCloneOpsRange_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h260 : 260 ≤ 2 ^ w) :
    hCloneOpsRange.AllSlotsLt (2 ^ w) := by
  dsimp only [hCloneOpsRange]
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · refine hForRange_allSlotsLt w dvQ dvQBnd _ _ _ h32 (by dsimp [dvQ]; omega)
      (by dsimp [dvQBnd]; omega) (by decide) (by decide) trivial
      (ep_vi h260 (by decide)) ?_
    refine hAllSlotsLt_mSeqList _ fun t ht => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl
    all_goals first
      | exact ep_assign_slt h32 h260 (by decide) (by decide) (by decide)
      | exact ep_store_slt h32 h260 (by decide) (by decide) (by decide) (by decide)
      | skip
    refine hForRange_allSlotsLt w dvE dvEBnd _ _ _ h32 (by dsimp [dvE]; omega)
      (by dsimp [dvEBnd]; omega) (by decide) (by decide) trivial
      (ep_vi h260 (by decide)) ?_
    refine hAllSlotsLt_mSeqList _ fun u hu => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    all_goals first
      | exact ep_assign_slt h32 h260 (by decide) (by decide) (by decide)
      | exact ep_store_slt h32 h260 (by decide) (by decide) (by decide) (by decide)
  · exact ep_assign_slt h32 h260 (by decide) (by decide) (by decide)

lemma hCloneOpsRange_maxConst {Bnd : ℕ} (h8 : 8 ≤ Bnd) :
    hCloneOpsRange.maxConst < Bnd := by
  dsimp only [hCloneOpsRange]
  simp only [mSeqList, MemStmt.maxConst, hForRange_maxConst, hAssign_maxConst, hStore_maxConst,
    HExpr.maxConst, max_lt_iff]
  repeat' (first | constructor | omega)

lemma hCloneOpsRange_noStoreOut : hCloneOpsRange.NoStoreOut = true := by
  dsimp only [hCloneOpsRange]
  simp only [mSeqList, MemStmt.NoStoreOut, Bool.and_eq_true, hAssign_noStoreOut, and_true]
  refine hForRange_noStoreOut _ _ _ _ ?_
  simp only [MemStmt.NoStoreOut, Bool.and_eq_true, hAssign_noStoreOut, hStore_noStoreOut,
    true_and, and_true]
  refine hForRange_noStoreOut _ _ _ _ ?_
  simp only [MemStmt.NoStoreOut, Bool.and_eq_true, hAssign_noStoreOut, hStore_noStoreOut,
    and_self]

def cloneOpStepCost (maxArgs w : ℕ) : ℕ :=
  200 * w + 2800 + maxArgs * (140 * w + 1000)

def cloneOpsRangeClobbers : List ℕ :=
  [dvQ, dvQBnd, dvE, dvEBnd, dvOpX, dvOpCkt, dvOpNArgs, dvOpArgs, dvNewArgs, dvTmp1, dvTmp2,
    dvTmp3, dvNewOpPtr, dvHeap]

lemma evalMemStmt_hCloneArgsLoop {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (srcArgs newArgs nArgs wireOff : ℕ) (args : List (ℕ × ℕ))
    (hlen : args.length = nArgs) (h32 : 300 ≤ srcArgs) (h32n : 300 ≤ newArgs)
    (hEnd : newArgs + 2 * nArgs < 2 ^ w) (hSrcEnd : srcArgs + 2 * nArgs < 2 ^ w)
    (hDisj : srcArgs + 2 * nArgs ≤ newArgs ∨ newArgs + 2 * nArgs ≤ srcArgs)
    {wm om : ℕ → ℕ}
    (hMem : ∀ j : Fin nArgs,
      wm (srcArgs + 2 * j.val) = (args[j.val]'(hlen ▸ j.isLt)).1 ∧
      wm (srcArgs + 2 * j.val + 1) = (args[j.val]'(hlen ▸ j.isLt)).2)
    (hWire : ∀ j : Fin nArgs, (args[j.val]'(hlen ▸ j.isLt)).1 + wireOff < 2 ^ w)
    (hwm : ∀ a, wm a < 2 ^ w)
    (hSA : wm dvOpArgs = srcArgs) (hNA : wm dvNewArgs = newArgs)
    (hNC : wm dvOpNArgs = nArgs) (hWO : wm dvWireOff = wireOff)
    {rem : ℕ} (hrem : 200 + nArgs * (140 * w + 1000) ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hForRange dvE dvEBnd (eC 0) (eV dvOpNArgs) (mSeqList [
        hAssign dvTmp2 (eAdd (eV dvOpArgs) (eMul (eV dvE) (eC 2))),
        hAssign dvTmp3 (eAdd (eV dvNewArgs) (eMul (eV dvE) (eC 2))),
        hStore (eV dvTmp3) (eAdd (eLoad (eV dvTmp2)) (eV dvWireOff)),
        hStore (eAdd (eV dvTmp3) (eC 1)) (eLoad (eAdd (eV dvTmp2) (eC 1)))
      ])) wm om rem = some (wm', om, rem') ∧
      rem - (200 + nArgs * (140 * w + 1000)) ≤ rem' ∧
      (∀ j : Fin nArgs,
        wm' (newArgs + 2 * j.val) = (args[j.val]'(hlen ▸ j.isLt)).1 + wireOff ∧
        wm' (newArgs + 2 * j.val + 1) = (args[j.val]'(hlen ▸ j.isLt)).2) ∧
      (∀ x, 32 ≤ x → x ∉ [dvE, dvEBnd, dvTmp2, dvTmp3] →
        (x < newArgs ∨ newArgs + 2 * nArgs ≤ x) → wm' x = wm x) := by
  have h512 := ep_512 hw
  let body := mSeqList [
    hAssign dvTmp2 (eAdd (eV dvOpArgs) (eMul (eV dvE) (eC 2))),
    hAssign dvTmp3 (eAdd (eV dvNewArgs) (eMul (eV dvE) (eC 2))),
    hStore (eV dvTmp3) (eAdd (eLoad (eV dvTmp2)) (eV dvWireOff)),
    hStore (eAdd (eV dvTmp3) (eC 1)) (eLoad (eAdd (eV dvTmp2) (eC 1)))
  ]
  let clobs : List ℕ := [dvE, dvEBnd, dvTmp2, dvTmp3]
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun n wm' =>
    n ≤ nArgs ∧ wm' dvEBnd = nArgs ∧ wm' dvE = nArgs - n ∧
    (∀ j : Fin (nArgs - n),
      wm' (newArgs + 2 * j.val) =
        (args[j.val]'(by rw [hlen]; exact lt_of_lt_of_le j.isLt (Nat.sub_le _ _))).1 + wireOff ∧
      wm' (newArgs + 2 * j.val + 1) =
        (args[j.val]'(by rw [hlen]; exact lt_of_lt_of_le j.isLt (Nat.sub_le _ _))).2) ∧
    (∀ x, 32 ≤ x → x ∉ clobs → (x < newArgs ∨ newArgs + 2 * (nArgs - n) ≤ x) → wm' x = wm x)
  have hfr : ∀ n w1 w2, (∀ x, 32 ≤ x → w1 x = w2 x) → Inv n w1 → Inv n w2 := by
    intro n w1 w2 heq ⟨hn, hb, he, hj, ho⟩
    refine ⟨hn, (heq dvEBnd (by decide)).symm.trans hb, (heq dvE (by decide)).symm.trans he,
      fun j => ⟨(heq _ (by omega)).symm.trans (hj j).1, (heq _ (by omega)).symm.trans (hj j).2⟩,
      fun x hx hnot hrg => (heq x hx).symm.trans (ho x hx hnot hrg)⟩
  have hinit : ∀ w2, (∀ x, 32 ≤ x → w2 x =
      Function.update (Function.update wm dvE 0) dvEBnd nArgs x) → Inv (nArgs - 0) w2 := by
    intro w2 h2
    refine ⟨Nat.sub_le _ _, ?_, ?_, fun j => by have := j.isLt; omega, fun x hx hnot _ => ?_⟩
    · rw [h2 dvEBnd (by decide), Function.update_self]
    · rw [h2 dvE (by decide), Function.update_of_ne (by decide), Function.update_self]; omega
    · rw [h2 x hx, Function.update_of_ne (ep_ne_of_not_mem (by decide) hnot),
        Function.update_of_ne (ep_ne_of_not_mem (by decide) hnot)]
  have hlo : ∀ n wm', Inv n wm' → wm' dvEBnd = nArgs ∧ wm' dvE = nArgs - n ∧
      (0 < n → wm' dvE < nArgs) := fun _ _ ⟨_, hb, he, _⟩ => ⟨hb, he, fun _ => by omega⟩
  have hstep : ∀ n wm' om' rem', 0 < n → Inv n wm' → (∀ a, wm' a < 2 ^ w) →
      140 * w + 820 ≤ rem' →
      ∃ wm1 om1 rem1,
        evalMemStmt w R A u Dc body wm' om' rem' = some (wm1, om1, rem1) ∧
        rem' - (140 * w + 820) ≤ rem1 ∧
        wm1 dvE = wm' dvE ∧ wm1 dvEBnd = wm' dvEBnd ∧
        Inv (n - 1) (Function.update wm1 dvE (wm' dvE + 1)) := by
    intro n wm' om' rem' hn_pos ⟨hn_le, hwb, hwe, hj_prev, hkeep⟩ hwm' hrem'
    let e := nArgs - n
    have he_lt : e < nArgs := by omega
    have hrg_src : ∀ d < 2,
        srcArgs + 2 * e + d < newArgs ∨ newArgs + 2 * e ≤ srcArgs + 2 * e + d := fun d _ => by
      rcases hDisj with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
    have hm_oa : wm' dvOpArgs = srcArgs :=
      (hkeep _ (by decide) (by decide) (Or.inl (by dsimp [dvOpArgs]; omega))).trans hSA
    have hm_na : wm' dvNewArgs = newArgs :=
      (hkeep _ (by decide) (by decide) (Or.inl (by dsimp [dvNewArgs]; omega))).trans hNA
    have hm_wo : wm' dvWireOff = wireOff :=
      (hkeep _ (by decide) (by decide) (Or.inl (by dsimp [dvWireOff]; omega))).trans hWO
    have hm_s0 : wm' (srcArgs + 2 * e) = (args[e]'(hlen ▸ he_lt)).1 :=
      (hkeep _ (by omega) (ep_not_mem_300 (by decide) (by omega))
        (hrg_src 0 (by decide))).trans (hMem ⟨e, he_lt⟩).1
    have hm_s1 : wm' (srcArgs + 2 * e + 1) = (args[e]'(hlen ▸ he_lt)).2 :=
      (hkeep _ (by omega) (ep_not_mem_300 (by decide) (by omega))
        (hrg_src 1 (by decide))).trans (hMem ⟨e, he_lt⟩).2
    obtain ⟨w1, r1, e1, hr1, hw1, v1, f1⟩ := ep_a_add_mul
      (R := R) (A := A) (u := u) (Dc := Dc) (om := om') hw dvTmp2 dvOpArgs dvE 2
      rem' (by decide) (by decide) (by decide) hwm' hm_oa hwe (by omega) (by omega)
    obtain ⟨w2, r2, e2, hr2, hw2, v2, f2⟩ := ep_a_add_mul
      (R := R) (A := A) (u := u) (Dc := Dc) (om := om') hw dvTmp3 dvNewArgs dvE 2
      r1 (by decide) (by decide) (by decide) hw1
      ((f1 _ (by decide) (by decide)).trans hm_na)
      ((f1 _ (by decide) (by decide)).trans hwe) (by omega) (by omega)
    have h2_t2 : w2 dvTmp2 = srcArgs + 2 * e := (f2 _ (by decide) (by decide)).trans v1
    have h2_wo : w2 dvWireOff = wireOff :=
      (f2 _ (by decide) (by decide)).trans ((f1 _ (by decide) (by decide)).trans hm_wo)
    have h2_s0 : w2 (srcArgs + 2 * e) = (args[e]'(hlen ▸ he_lt)).1 :=
      (f2 _ (by omega) (by dsimp [dvTmp3]; omega)).trans
        ((f1 _ (by omega) (by dsimp [dvTmp2]; omega)).trans hm_s0)
    have h2_s1 : w2 (srcArgs + 2 * e + 1) = (args[e]'(hlen ▸ he_lt)).2 :=
      (f2 _ (by omega) (by dsimp [dvTmp3]; omega)).trans
        ((f1 _ (by omega) (by dsimp [dvTmp2]; omega)).trans hm_s1)
    have hev_v0 : evalHExpr w R A Dc w2 (eAdd (eLoad (eV dvTmp2)) (eV dvWireOff)) =
        some ((args[e]'(hlen ▸ he_lt)).1 + wireOff) :=
      evalHExpr_add (by rw [← h2_s0]; exact evalHExpr_load (ep_ev_var h2_t2))
        (ep_ev_var h2_wo) (hWire ⟨e, he_lt⟩)
    obtain ⟨w3, r3, e3, hr3, hw3, v3, f3⟩ := hDoStore (addrE := eV dvTmp3)
      (valE := eAdd (eLoad (eV dvTmp2)) (eV dvWireOff))
      (R := R) (A := A) (u := u) (Dc := Dc) (om := om') (rem := r2) (by omega)
      (by decide) (by decide) (ep_vi (by omega) (by decide)) (ep_vi (by omega) (by decide))
      hw2 trivial ⟨⟨trivial, srcArgs + 2 * e, ep_ev_var h2_t2, by omega⟩, trivial⟩
      (ep_ev_var v2) hev_v0 (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hr3
    have h3_t3 : w3 dvTmp3 = newArgs + 2 * e :=
      (f3 _ (by decide) (by dsimp [dvTmp3]; omega)).trans v2
    have h3_t2 : w3 dvTmp2 = srcArgs + 2 * e :=
      (f3 _ (by decide) (by dsimp [dvTmp2]; omega)).trans h2_t2
    have h3_s1 : w3 (srcArgs + 2 * e + 1) = (args[e]'(hlen ▸ he_lt)).2 :=
      (f3 _ (by omega) (by rcases hDisj with h | h <;> omega)).trans h2_s1
    have hea1 : evalHExpr w R A Dc w3 (eAdd (eV dvTmp2) (eC 1)) = some (srcArgs + 2 * e + 1) :=
      ep_ev_add_c h3_t2 (by omega)
    obtain ⟨w4, r4, e4, hr4, _, v4, f4⟩ := ep_s_add_e
      (R := R) (A := A) (u := u) (Dc := Dc) (om := om')
      (v := (args[e]'(hlen ▸ he_lt)).2) hw dvTmp3 1
      (eLoad (eAdd (eV dvTmp2) (eC 1))) r3 (by decide) (by decide)
      (ep_vi (by omega) (by decide)) hw3 h3_t3 (by omega)
      ⟨⟨trivial, trivial⟩, srcArgs + 2 * e + 1, hea1, by omega⟩
      (by rw [← h3_s1]; exact evalHExpr_load hea1) (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hr4
    have hk4 : ∀ x, 32 ≤ x → x ∉ [dvTmp2, dvTmp3] →
        x ≠ newArgs + 2 * e → x ≠ newArgs + 2 * e + 1 → w4 x = wm' x := fun x hx hnt h0 h1 =>
      (f4 x hx h1).trans ((f3 x hx h0).trans
        ((f2 x hx (ep_ne_of_not_mem (by decide) hnt)).trans
          (f1 x hx (ep_ne_of_not_mem (by decide) hnt))))
    have hev_all := ep_seq hw hwm' e1 (ep_seq hw hw1 e2 (ep_seq hw hw2 e3 e4))
    have hE4 : w4 dvE = wm' dvE :=
      hk4 _ (by decide) (by decide) (by dsimp [dvE]; omega) (by dsimp [dvE]; omega)
    have hB4 : w4 dvEBnd = wm' dvEBnd :=
      hk4 _ (by decide) (by decide) (by dsimp [dvEBnd]; omega) (by dsimp [dvEBnd]; omega)
    refine ⟨w4, om', r4, hev_all, by omega, hE4, hB4, by omega, ?_, ?_, fun j => ?_,
      fun x hx hnot hrg => ?_⟩
    · rw [Function.update_of_ne (by decide), hB4, hwb]
    · rw [Function.update_self, hwe]; omega
    · rw [Function.update_of_ne (by dsimp [dvE]; omega),
        Function.update_of_ne (by dsimp [dvE]; omega)]
      by_cases hjlt : j.val < e
      · exact ⟨(hk4 _ (by omega) (ep_not_mem_300 (by decide) (by omega))
            (by omega) (by omega)).trans (hj_prev ⟨j.val, hjlt⟩).1,
          (hk4 _ (by omega) (ep_not_mem_300 (by decide) (by omega))
            (by omega) (by omega)).trans (hj_prev ⟨j.val, hjlt⟩).2⟩
      · have hjeq : j.val = e := by have := j.isLt; dsimp only [e] at *; omega
        have hw40 := (f4 (newArgs + 2 * e) (by omega) (by omega)).trans v3
        simp only [hjeq, hw40, v4, and_self]
    · rw [Function.update_of_ne (ep_ne_of_not_mem (by decide) hnot)]
      exact (hk4 x hx (ep_not_mem_sub (by decide) hnot)
        (by rcases hrg with h | h <;> omega) (by rcases hrg with h | h <;> omega)).trans
        (hkeep x hx hnot (by rcases hrg with h | h <;> omega))
  have hmul_le : nArgs * (140 * w + 820 + 174) ≤ nArgs * (140 * w + 1000) :=
    Nat.mul_le_mul_left _ (by omega)
  obtain ⟨wm', om', rem', hev, hrem', hI0⟩ := evalMemStmt_hForRange_run (by omega) dvE dvEBnd
    (by dsimp [dvE]; omega) (by dsimp [dvEBnd]; omega) (by decide) (eC 0) (eV dvOpNArgs) body
    (140 * w + 820) (by decide) (by decide) trivial (ep_vi (by omega) (by decide))
    wm om rem 0 nArgs hwm trivial (evalHExpr_const (by omega))
    (fun w1 h1 => ⟨trivial, ep_ev_var ((h1 _ (by decide) (by decide)).trans hNC)⟩)
    (Nat.zero_le _) (by omega) Inv hfr hinit hlo hstep
    (by dsimp only [hExprCost]; rw [Nat.sub_zero]; omega)
  have hom_eq : om' = om := evalMemStmt_hForRange_om_eq (by omega) (by
    dsimp only [body, mSeqList]
    simp only [MemStmt.NoStoreOut, Bool.and_eq_true, hAssign_noStoreOut, hStore_noStoreOut,
      and_self]) hev
  rw [hom_eq] at hev
  refine ⟨wm', rem', hev, by dsimp only [hExprCost] at hrem'; rw [Nat.sub_zero] at hrem'; omega,
    fun j => hI0.2.2.2.1 ⟨j.val, by rw [Nat.sub_zero]; exact j.isLt⟩,
    fun x hx hnot hrg => hI0.2.2.2.2 x hx hnot (by rwa [Nat.sub_zero])⟩

private def epClonePreClobs : List ℕ :=
  [dvOpX, dvTmp1, dvOpCkt, dvOpNArgs, dvOpArgs, dvNewArgs, dvHeap]

private lemma ep_clone_pre7 {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    {srcPtr q cnt ckt nArgs argsP hpCur rem : ℕ}
    (hwm : ∀ x, wm x < 2 ^ w) (h300 : 300 ≤ srcPtr) (hsrc_w : srcPtr + 7 * q + 6 < 2 ^ w)
    (hhp_w : hpCur + 2 * nArgs < 2 ^ w)
    (hSP : wm dvOpPtr = srcPtr) (hQ : wm dvQ = q) (hHp : wm dvHeap = hpCur)
    (hm1 : wm (srcPtr + 7 * q + 1) = cnt) (hm3 : wm (srcPtr + 7 * q + 3) = ckt)
    (hm5 : wm (srcPtr + 7 * q + 5) = nArgs) (hm6 : wm (srcPtr + 7 * q + 6) = argsP)
    (hrem : 132 * w + 1018 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mSeqList [
        hAssign dvOpX (eAdd (eV dvOpPtr) (eMul (eV dvQ) (eC 7))),
        hAssign dvTmp1 (eLoad (eAdd (eV dvOpX) (eC 1))),
        hAssign dvOpCkt (eLoad (eAdd (eV dvOpX) (eC 3))),
        hAssign dvOpNArgs (eLoad (eAdd (eV dvOpX) (eC 5))),
        hAssign dvOpArgs (eLoad (eAdd (eV dvOpX) (eC 6))),
        hAssign dvNewArgs (eV dvHeap),
        hAssign dvHeap (eAdd (eV dvHeap) (eMul (eV dvOpNArgs) (eC 2)))]) wm om rem =
        some (wm', om, rem') ∧
      rem - (132 * w + 1018) ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧
      wm' dvTmp1 = cnt ∧ wm' dvOpCkt = ckt ∧ wm' dvOpNArgs = nArgs ∧
      wm' dvOpArgs = argsP ∧ wm' dvNewArgs = hpCur ∧ wm' dvHeap = hpCur + 2 * nArgs ∧
      (∀ x, 32 ≤ x → x ∉ epClonePreClobs → wm' x = wm x) := by
  obtain ⟨w1, r1, e1, hr1, hw1, v1, f1⟩ := ep_a_add_mul
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvOpX dvOpPtr dvQ 7 rem
    (by decide) (by decide) (by decide) hwm hSP hQ (by omega) (by omega)
  obtain ⟨w2, r2, e2, hr2, hw2, v2, f2⟩ := ep_a_load_add
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvTmp1 dvOpX 1 r1
    (by decide) hw1 v1 (by omega) (by omega)
    ((f1 _ (by omega) (by dsimp [dvOpX]; omega)).trans hm1) (by omega)
  have h2_x : w2 dvOpX = srcPtr + 7 * q := (f2 _ (by decide) (by decide)).trans v1
  obtain ⟨w3, r3, e3, hr3, hw3, v3, f3⟩ := ep_a_load_add
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvOpCkt dvOpX 3 r2
    (by decide) hw2 h2_x (by omega) (by omega)
    ((f2 _ (by omega) (by dsimp [dvTmp1]; omega)).trans
      ((f1 _ (by omega) (by dsimp [dvOpX]; omega)).trans hm3)) (by omega)
  have h3_x : w3 dvOpX = srcPtr + 7 * q := (f3 _ (by decide) (by decide)).trans h2_x
  obtain ⟨w4, r4, e4, hr4, hw4, v4, f4⟩ := ep_a_load_add
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvOpNArgs dvOpX 5 r3
    (by decide) hw3 h3_x (by omega) (by omega)
    ((f3 _ (by omega) (by dsimp [dvOpCkt]; omega)).trans
      ((f2 _ (by omega) (by dsimp [dvTmp1]; omega)).trans
        ((f1 _ (by omega) (by dsimp [dvOpX]; omega)).trans hm5))) (by omega)
  have h4_x : w4 dvOpX = srcPtr + 7 * q := (f4 _ (by decide) (by decide)).trans h3_x
  have hk4 : ∀ x, 32 ≤ x → x ∉ [dvOpX, dvTmp1, dvOpCkt, dvOpNArgs] → w4 x = wm x :=
    fun x hx hnt =>
      (f4 x hx (ep_ne_of_not_mem (by decide) hnt)).trans
        ((f3 x hx (ep_ne_of_not_mem (by decide) hnt)).trans
          ((f2 x hx (ep_ne_of_not_mem (by decide) hnt)).trans
            (f1 x hx (ep_ne_of_not_mem (by decide) hnt))))
  obtain ⟨w5, r5, e5, hr5, hw5, v5, f5⟩ := ep_a_load_add
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvOpArgs dvOpX 6 r4
    (by decide) hw4 h4_x (by omega) (by omega)
    ((hk4 _ (by omega) (ep_not_mem_300 (by decide) (by omega))).trans hm6) (by omega)
  have h5_hp : w5 dvHeap = hpCur :=
    (f5 _ (by decide) (by decide)).trans ((hk4 _ (by decide) (by decide)).trans hHp)
  obtain ⟨w6, r6, e6, hr6, hw6, v6, f6⟩ := ep_a_var
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvNewArgs dvHeap r5
    (by decide) hw5 h5_hp (by omega)
  obtain ⟨w7, r7, e7, hr7, hw7, v7, f7⟩ := ep_a_add_mul
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvHeap dvHeap dvOpNArgs 2 r6
    (by decide) (by decide) (by decide) hw6
    ((f6 _ (by decide) (by decide)).trans h5_hp)
    ((f6 _ (by decide) (by decide)).trans ((f5 _ (by decide) (by decide)).trans v4))
    hhp_w (by omega)
  have hev := ep_seq hw hwm e1 (ep_seq hw hw1 e2 (ep_seq hw hw2 e3
    (ep_seq hw hw3 e4 (ep_seq hw hw4 e5 (ep_seq hw hw5 e6 e7)))))
  refine ⟨w7, r7, hev, by omega, hw7, ?_, ?_, ?_, ?_, ?_, v7, fun x hx hnt => ?_⟩
  · exact (f7 _ (by decide) (by decide)).trans ((f6 _ (by decide) (by decide)).trans
      ((f5 _ (by decide) (by decide)).trans ((f4 _ (by decide) (by decide)).trans
      ((f3 _ (by decide) (by decide)).trans v2))))
  · exact (f7 _ (by decide) (by decide)).trans ((f6 _ (by decide) (by decide)).trans
      ((f5 _ (by decide) (by decide)).trans ((f4 _ (by decide) (by decide)).trans v3)))
  · exact (f7 _ (by decide) (by decide)).trans ((f6 _ (by decide) (by decide)).trans
      ((f5 _ (by decide) (by decide)).trans v4))
  · exact (f7 _ (by decide) (by decide)).trans ((f6 _ (by decide) (by decide)).trans v5)
  · exact (f7 _ (by decide) (by decide)).trans v6
  · exact (f7 x hx (ep_ne_of_not_mem (by decide) hnt)).trans
      ((f6 x hx (ep_ne_of_not_mem (by decide) hnt)).trans
        ((f5 x hx (ep_ne_of_not_mem (by decide) hnt)).trans
          (hk4 x hx (ep_not_mem_sub (by decide) hnt))))

private lemma ep_cloneOpsRange_fresh {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (srcPtr srcHpHi dstPtr cnt wireOff hpLo hpStart maxArgs : ℕ) (ops : List SymOp)
    (hlen : ops.length = cnt) (hargs : ∀ op ∈ ops, op.argsLen ≤ maxArgs)
    (hSrcLo : hpLo ≤ srcPtr) (hSrcHi : srcPtr + 7 * cnt ≤ srcHpHi)
    (hSrcDst : srcHpHi ≤ dstPtr) (hDstHi : dstPtr + 7 * cnt ≤ hpStart)
    {wm om : ℕ → ℕ}
    (hOpsMem : SymOpsMem wm srcPtr hpLo srcHpHi ops)
    (hWire : ∀ op ∈ ops, ∀ j : Fin op.argsLen,
      (match op with
       | .repeatBlock _ _ _ as => (as[j.val]'(by simpa [SymOp.argsLen] using j.isLt)).1 + wireOff
       | .s1Repeat _ _ _ _ _ => 0) < 2 ^ w)
    (hHpEnd : hpStart + 2 * (ops.map (·.argsLen)).sum < 2 ^ w)
    (hwm : ∀ a, wm a < 2 ^ w)
    (hSP : wm dvOpPtr = srcPtr) (hSC : wm dvOpCnt = cnt)
    (hDP : wm dvNewOpPtr = dstPtr) (hWO : wm dvWireOff = wireOff) (hHp : wm dvHeap = hpStart)
    (hLo32 : 300 ≤ hpLo)
    {rem : ℕ} (hrem : 70 * w + 400 + cnt * (cloneOpStepCost maxArgs w + 200) ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc hCloneOpsRange wm om rem = some (wm', om, rem') ∧
      rem - (70 * w + 400 + cnt * (cloneOpStepCost maxArgs w + 200)) ≤ rem' ∧
      wm' dvNewOpPtr = dstPtr + 7 * cnt ∧
      hpStart ≤ wm' dvHeap ∧ wm' dvHeap ≤ hpStart + 2 * (ops.map (·.argsLen)).sum ∧
      SymOpsMem wm' dstPtr hpStart (wm' dvHeap) (ops.map (shiftSymOp wireOff 0)) ∧
      (∀ x, 32 ≤ x → x ∉ cloneOpsRangeClobbers →
        (x < dstPtr ∨ dstPtr + 7 * cnt ≤ x) →
        (x < hpStart ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  have h512 := ep_512 hw
  let preL : List MemStmt := [
    hAssign dvOpX (eAdd (eV dvOpPtr) (eMul (eV dvQ) (eC 7))),
    hAssign dvTmp1 (eLoad (eAdd (eV dvOpX) (eC 1))),
    hAssign dvOpCkt (eLoad (eAdd (eV dvOpX) (eC 3))),
    hAssign dvOpNArgs (eLoad (eAdd (eV dvOpX) (eC 5))),
    hAssign dvOpArgs (eLoad (eAdd (eV dvOpX) (eC 6))),
    hAssign dvNewArgs (eV dvHeap),
    hAssign dvHeap (eAdd (eV dvHeap) (eMul (eV dvOpNArgs) (eC 2)))]
  let argsLoop : MemStmt := hForRange dvE dvEBnd (eC 0) (eV dvOpNArgs) (mSeqList [
    hAssign dvTmp2 (eAdd (eV dvOpArgs) (eMul (eV dvE) (eC 2))),
    hAssign dvTmp3 (eAdd (eV dvNewArgs) (eMul (eV dvE) (eC 2))),
    hStore (eV dvTmp3) (eAdd (eLoad (eV dvTmp2)) (eV dvWireOff)),
    hStore (eAdd (eV dvTmp3) (eC 1)) (eLoad (eAdd (eV dvTmp2) (eC 1)))])
  let stL : List MemStmt := [
    hStore (eV dvTmp2) (eC 0),
    hStore (eAdd (eV dvTmp2) (eC 1)) (eV dvTmp1),
    hStore (eAdd (eV dvTmp2) (eC 2)) (eC 0),
    hStore (eAdd (eV dvTmp2) (eC 3)) (eV dvOpCkt),
    hStore (eAdd (eV dvTmp2) (eC 4)) (eC 0),
    hStore (eAdd (eV dvTmp2) (eC 5)) (eV dvOpNArgs),
    hStore (eAdd (eV dvTmp2) (eC 6)) (eV dvNewArgs)]
  let body := mSeqList (preL ++ (argsLoop ::
    hAssign dvTmp2 (eAdd (eV dvNewOpPtr) (eMul (eV dvQ) (eC 7))) :: stL))
  let clobQ : List ℕ :=
    [dvQ, dvQBnd, dvE, dvEBnd, dvOpX, dvOpCkt, dvOpNArgs, dvOpArgs, dvNewArgs, dvTmp1, dvTmp2,
      dvTmp3, dvHeap]
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun n wm' =>
    n ≤ cnt ∧ wm' dvQBnd = cnt ∧ wm' dvQ = cnt - n ∧
    hpStart ≤ wm' dvHeap ∧
    wm' dvHeap ≤ hpStart + 2 * ((ops.take (cnt - n)).map (·.argsLen)).sum ∧
    SymOpsMem wm' dstPtr hpStart (wm' dvHeap) ((ops.take (cnt - n)).map (shiftSymOp wireOff 0)) ∧
    (∀ x, 32 ≤ x → x ∉ clobQ →
      (x < dstPtr ∨ dstPtr + 7 * (cnt - n) ≤ x) →
      (x < hpStart ∨ wm' dvHeap ≤ x) → wm' x = wm x)
  have hfr : ∀ n w1 w2, (∀ x, 32 ≤ x → w1 x = w2 x) → Inv n w1 → Inv n w2 := by
    intro n w1 w2 heq ⟨hn, hb, hq, hlo, hhi, hs, hoth⟩
    have hhp : w2 dvHeap = w1 dvHeap := (heq dvHeap (by decide)).symm
    refine ⟨hn, (heq dvQBnd (by decide)).symm.trans hb, (heq dvQ (by decide)).symm.trans hq,
      hhp ▸ hlo, hhp ▸ hhi, ?_,
      fun x hx hnot hr1 hr2 => (heq x hx).symm.trans (hoth x hx hnot hr1 (hhp ▸ hr2))⟩
    rw [hhp]
    exact symOpsMem_frame hs (fun x _ _ => (heq x (by omega)).symm)
      (fun x _ _ => (heq x (by omega)).symm)
  have hinit : ∀ w2, (∀ x, 32 ≤ x → w2 x =
      Function.update (Function.update wm dvQ 0) dvQBnd cnt x) → Inv (cnt - 0) w2 := by
    intro w2 h2
    have hhp2 : w2 dvHeap = hpStart := by
      rw [h2 dvHeap (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), hHp]
    refine ⟨Nat.sub_le _ _, ?_, ?_, hhp2 ▸ le_rfl, by simp [hhp2], ?_, fun x hx hnot _ _ => ?_⟩
    · rw [h2 dvQBnd (by decide), Function.update_self]
    · rw [h2 dvQ (by decide), Function.update_of_ne (by decide), Function.update_self]; omega
    · rw [Nat.sub_zero, Nat.sub_self, List.take_zero, List.map_nil]
      exact symOpsMem_nil _ _ _ _
    · rw [h2 x hx, Function.update_of_ne (ep_ne_of_not_mem (by decide) hnot),
        Function.update_of_ne (ep_ne_of_not_mem (by decide) hnot)]
  have hlo : ∀ n wm', Inv n wm' → wm' dvQBnd = cnt ∧ wm' dvQ = cnt - n ∧
      (0 < n → wm' dvQ < cnt) := fun _ _ ⟨_, hb, hq, _⟩ => ⟨hb, hq, fun _ => by omega⟩
  have hstep : ∀ n wm' om' rem', 0 < n → Inv n wm' → (∀ a, wm' a < 2 ^ w) →
      cloneOpStepCost maxArgs w ≤ rem' →
      ∃ wm1 om1 rem1,
        evalMemStmt w R A u Dc body wm' om' rem' = some (wm1, om1, rem1) ∧
        rem' - cloneOpStepCost maxArgs w ≤ rem1 ∧
        wm1 dvQ = wm' dvQ ∧ wm1 dvQBnd = wm' dvQBnd ∧
        Inv (n - 1) (Function.update wm1 dvQ (wm' dvQ + 1)) := by
    intro n wm' om' rem' hn_pos ⟨hn_le, hwb, hwq, hhp_lo, hhp_hi, hsym_prev, hkeep⟩ hwm' hrem'
    let q := cnt - n
    have hq_lt : q < cnt := by omega
    change wm' dvQ = q at hwq
    change wm' dvHeap ≤ hpStart + 2 * ((ops.take q).map (·.argsLen)).sum at hhp_hi
    have hq_ops : q < ops.length := hlen ▸ hq_lt
    have hop_mem : SymOpMem wm (srcPtr + 7 * q) (ops[q]'hq_ops) hpLo srcHpHi :=
      hOpsMem ⟨q, hq_ops⟩
    cases hop : ops[q]'hq_ops with
    | s1Repeat _ _ _ _ _ => rw [hop] at hop_mem; exact False.elim hop_mem
    | repeatBlock count isXor cktIdx args =>
      rw [hop] at hop_mem
      rcases hop_mem with ⟨rfl, _, m1, _, m3, _, m5, ha_lo, ha_hi, ha_eq⟩
      have hnargs_le : args.length ≤ maxArgs := by
        have h := hargs (ops[q]'hq_ops) (List.getElem_mem hq_ops)
        simpa [hop, SymOp.argsLen] using h
      have htake_sum : ((ops.take (q + 1)).map (·.argsLen)).sum =
          ((ops.take q).map (·.argsLen)).sum + args.length := by
        rw [ep_take_succ ops hq_ops, List.map_append, List.sum_append, hop]
        simp [SymOp.argsLen]
      have hsum_le := ep_take_map_sum_le (·.argsLen) ops (q + 1)
      let hpCur := wm' dvHeap
      have hhp_next : hpCur + 2 * args.length < 2 ^ w := by dsimp only [hpCur]; omega
      have hlow : ∀ x, hpLo ≤ x → x < srcHpHi → wm' x = wm x := fun x hx1 hx2 =>
        hkeep x (by omega) (ep_not_mem_300 (by decide) (by omega))
          (Or.inl (by omega)) (Or.inl (by omega))
      have hsp' : wm' dvOpPtr = srcPtr :=
        (hkeep _ (by decide) (by decide) (Or.inl (by dsimp [dvOpPtr]; omega))
          (Or.inl (by dsimp [dvOpPtr]; omega))).trans hSP
      have hdp' : wm' dvNewOpPtr = dstPtr :=
        (hkeep _ (by decide) (by decide) (Or.inl (by dsimp [dvNewOpPtr]; omega))
          (Or.inl (by dsimp [dvNewOpPtr]; omega))).trans hDP
      have hwo' : wm' dvWireOff = wireOff :=
        (hkeep _ (by decide) (by decide) (Or.inl (by dsimp [dvWireOff]; omega))
          (Or.inl (by dsimp [dvWireOff]; omega))).trans hWO
      have hcost_args : args.length * (140 * w + 1000) ≤ maxArgs * (140 * w + 1000) :=
        Nat.mul_le_mul_right _ hnargs_le
      dsimp only [cloneOpStepCost] at hrem'
      obtain ⟨w1, r1, e1, hr1, hw1, h1_c, h1_k, h1_n, h1_a, h1_na, h1_hp, f1⟩ :=
        ep_clone_pre7
        (R := R) (A := A) (u := u) (Dc := Dc)
        (om := om') (rem := rem') hw hwm' (by omega) (by omega) hhp_next hsp' hwq rfl
          ((hlow _ (by omega) (by omega)).trans m1) ((hlow _ (by omega) (by omega)).trans m3)
          ((hlow _ (by omega) (by omega)).trans m5) (hlow _ (by omega) (by omega))
          (le_trans (ep_lin_le w (by decide) (by decide)) (ep_le_add_l hrem'))
      have hWire' : ∀ j : Fin args.length, (args[j.val]'j.isLt).1 + wireOff < 2 ^ w := fun j => by
        have hw0 := hWire (ops[q]'hq_ops) (List.getElem_mem hq_ops)
        rw [hop] at hw0
        exact hw0 j
      obtain ⟨w2, r2, e2, hr2, h2_args, f2⟩ := evalMemStmt_hCloneArgsLoop
        (R := R) (A := A) (u := u) (Dc := Dc) (om := om') (rem := r1) hw
        (wm (srcPtr + 7 * q + 6)) hpCur args.length wireOff args rfl
        (by omega) (by omega) hhp_next (by omega) (Or.inl (by omega))
        (fun j => ⟨(f1 _ (by omega) (ep_not_mem_300 (by decide) (by omega))).trans
            ((hlow _ (by omega) (by omega)).trans (ha_eq j).1),
          (f1 _ (by omega) (ep_not_mem_300 (by decide) (by omega))).trans
            ((hlow _ (by omega) (by omega)).trans (ha_eq j).2)⟩)
        hWire' hw1 h1_a h1_na h1_n ((f1 _ (by decide) (by decide)).trans hwo') (by omega)
      have hw2 := (evalMemStmt_props w R A u Dc (by omega) r1 _ w1 om' w2 om' r2 e2 hw1).2
      have h2_reg : ∀ s, 32 ≤ s → s < 260 → s ∉ [dvE, dvEBnd, dvTmp2, dvTmp3] →
          w2 s = w1 s := fun s hs1 hs2 hnt => f2 s hs1 hnt (Or.inl (by omega))
      obtain ⟨w3, r3, e3, hr3, hw3, v3, f3⟩ := ep_a_add_mul
        (R := R) (A := A) (u := u) (Dc := Dc) (om := om') hw dvTmp2 dvNewOpPtr dvQ 7
        r2 (by decide) (by decide) (by decide) hw2
        ((h2_reg _ (by decide) (by decide) (by decide)).trans
          ((f1 _ (by decide) (by decide)).trans hdp'))
        ((h2_reg _ (by decide) (by decide) (by decide)).trans
          ((f1 _ (by decide) (by decide)).trans hwq)) (by omega) (by omega)
      have h3_c : w3 dvTmp1 = count := (f3 _ (by decide) (by decide)).trans
        ((h2_reg _ (by decide) (by decide) (by decide)).trans h1_c)
      have h3_k : w3 dvOpCkt = cktIdx := (f3 _ (by decide) (by decide)).trans
        ((h2_reg _ (by decide) (by decide) (by decide)).trans h1_k)
      have h3_n : w3 dvOpNArgs = args.length := (f3 _ (by decide) (by decide)).trans
        ((h2_reg _ (by decide) (by decide) (by decide)).trans h1_n)
      have h3_na : w3 dvNewArgs = hpCur := (f3 _ (by decide) (by decide)).trans
        ((h2_reg _ (by decide) (by decide) (by decide)).trans h1_na)
      obtain ⟨w4, r4, e4, hr4, _, s0, s1, s2, s3, s4, s5, s6, f4⟩ :=
        ep_store_op7
        (R := R) (A := A) (u := u) (Dc := Dc)
        (om := om') hw dvTmp2 dvTmp1 dvNewArgs (eV dvOpCkt) (eV dvOpNArgs) r3
          (by decide) (by decide) (by decide) (by decide) (ep_vi (by omega) (by decide))
          (by decide) (ep_vi (by omega) (by decide)) hw3 (by omega) (by omega) v3 h3_c h3_na
          (fun w' hk => ⟨trivial, ep_ev_var
            ((hk _ (by decide) (Or.inl (by dsimp [dvOpCkt]; omega))).trans h3_k)⟩)
          (fun w' hk => ⟨trivial, ep_ev_var
            ((hk _ (by decide) (Or.inl (by dsimp [dvOpNArgs]; omega))).trans h3_n)⟩)
          (by dsimp only [hExprCost]; omega)
      dsimp only [hExprCost] at hr4
      have hev_tail := ep_mSeq_cons hw hw1 e2 (ep_mSeq_cons hw hw2 e3 e4)
      have hev_all : evalMemStmt w R A u Dc body wm' om' rem' = some (w4, om', r4) :=
        ep_mSeq_app hw (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hwm' e1 hev_tail
      let bodyClobs : List ℕ :=
        [dvE, dvEBnd, dvOpX, dvOpCkt, dvOpNArgs, dvOpArgs, dvNewArgs, dvTmp1, dvTmp2,
          dvTmp3, dvHeap]
      have hk4 : ∀ x, 32 ≤ x → x ∉ bodyClobs →
          (x < dstPtr + 7 * q ∨ dstPtr + 7 * q + 7 ≤ x) →
          (x < hpCur ∨ hpCur + 2 * args.length ≤ x) → w4 x = wm' x :=
        fun x hx hnt hrD hrH =>
          (f4 x hx hrD).trans ((f3 x hx (ep_ne_of_not_mem (by decide) hnt)).trans
            ((f2 x hx (ep_not_mem_sub (by decide) hnt) hrH).trans
              (f1 x hx (ep_not_mem_sub (by decide) hnt))))
      have h4_hp : w4 dvHeap = hpCur + 2 * args.length :=
        (f4 _ (by decide) (Or.inl (by dsimp [dvHeap]; omega))).trans
          ((f3 _ (by decide) (by decide)).trans
            ((h2_reg _ (by decide) (by decide) (by decide)).trans h1_hp))
      have h4_q : w4 dvQ = wm' dvQ := hk4 _ (by decide) (by decide)
        (Or.inl (by dsimp [dvQ]; omega)) (Or.inl (by dsimp [dvQ]; omega))
      have h4_qb : w4 dvQBnd = wm' dvQBnd := hk4 _ (by decide) (by decide)
        (Or.inl (by dsimp [dvQBnd]; omega)) (Or.inl (by dsimp [dvQBnd]; omega))
      have hq1 : cnt - (n - 1) = q + 1 := by dsimp only [q]; omega
      have hcur_op : SymOpMem w4 (dstPtr + 7 * q)
          (shiftSymOp wireOff 0 (.repeatBlock count false cktIdx args))
          hpStart (hpCur + 2 * args.length) := by
        dsimp only [shiftSymOp, SymOpMem]
        refine ⟨rfl, s0, s1, s2, by simpa using s3, s4, by simpa using s5,
          by rw [s6]; exact hhp_lo, by rw [s6, List.length_map], fun j => ?_⟩
        rw [s6]
        have hj : j.val < args.length := by simpa using j.isLt
        have ha0 := (f4 (hpCur + 2 * j.val) (by omega) (Or.inr (by omega))).trans
          ((f3 _ (by omega) (by dsimp [dvTmp2]; omega)).trans (h2_args ⟨j.val, hj⟩).1)
        have ha1 := (f4 (hpCur + 2 * j.val + 1) (by omega) (Or.inr (by omega))).trans
          ((f3 _ (by omega) (by dsimp [dvTmp2]; omega)).trans (h2_args ⟨j.val, hj⟩).2)
        simp only [List.getElem_map, ha0, ha1, and_self]
      have hprev_len : ((ops.take q).map (shiftSymOp wireOff 0)).length = q := by
        rw [List.length_map, List.length_take_of_le hq_ops.le]
      have hprev4 : SymOpsMem w4 dstPtr hpStart (hpCur + 2 * args.length)
          ((ops.take q).map (shiftSymOp wireOff 0)) :=
        symOpsMem_mono le_rfl (Nat.le_add_right _ _)
          (symOpsMem_frame hsym_prev
            (fun x hx1 hx2 => hk4 x (by omega) (ep_not_mem_300 (by decide) (by omega))
              (Or.inl (by rw [hprev_len] at hx2; omega)) (Or.inl (by rw [hprev_len] at hx2; omega)))
            (fun x hx1 hx2 => hk4 x (by omega) (ep_not_mem_300 (by decide) (by omega))
              (Or.inr (by omega)) (Or.inl hx2)))
      have hsym4 : SymOpsMem w4 dstPtr hpStart (hpCur + 2 * args.length)
          ((ops.take (q + 1)).map (shiftSymOp wireOff 0)) := by
        rw [ep_take_succ ops hq_ops, List.map_append, List.map_singleton, hop]
        exact symOpsMem_append_eq hprev4 (by
          rw [hprev_len]; exact ep_symOpsMem_singleton hcur_op)
      refine ⟨w4, om', r4, hev_all, by dsimp only [cloneOpStepCost]; omega, h4_q, h4_qb,
        by omega, ?_, ?_, ?_, ?_, ?_, fun x hx hnot hrD hrH => ?_⟩
      · rw [Function.update_of_ne (by decide), h4_qb, hwb]
      · rw [Function.update_self, hwq, hq1]
      · rw [Function.update_of_ne (by decide), h4_hp]; omega
      · rw [Function.update_of_ne (by decide), h4_hp, hq1, htake_sum]; dsimp only [hpCur]; omega
      · rw [Function.update_of_ne (by decide), h4_hp, hq1]
        exact symOpsMem_frame hsym4
          (fun x _ _ => Function.update_of_ne (by dsimp [dvQ]; omega) _ _)
          (fun x _ _ => Function.update_of_ne (by dsimp [dvQ]; omega) _ _)
      · rw [Function.update_of_ne (by decide), h4_hp] at hrH
        rw [hq1] at hrD
        rw [Function.update_of_ne (ep_ne_of_not_mem (by decide) hnot)]
        exact (hk4 x hx (ep_not_mem_sub (by decide) hnot)
          (by rcases hrD with h | h <;> omega) (by rcases hrH with h | h <;> omega)).trans
          (hkeep x hx hnot (by rcases hrD with h | h <;> omega)
            (by rcases hrH with h | h <;> omega))
  have hmul_le : cnt * (cloneOpStepCost maxArgs w + 174) ≤
      cnt * (cloneOpStepCost maxArgs w + 200) := Nat.mul_le_mul_left _ (by omega)
  obtain ⟨wL, omL, rL, eL, hrL, hI0⟩ := evalMemStmt_hForRange_run (by omega) dvQ dvQBnd
    (by dsimp [dvQ]; omega) (by dsimp [dvQBnd]; omega) (by decide) (eC 0) (eV dvOpCnt) body
    (cloneOpStepCost maxArgs w) (by decide) (by decide) trivial (ep_vi (by omega) (by decide))
    wm om rem 0 cnt hwm trivial (evalHExpr_const (by omega))
    (fun w1 h1 => ⟨trivial, ep_ev_var ((h1 _ (by decide) (by decide)).trans hSC)⟩)
    (Nat.zero_le _) (by omega) Inv hfr hinit hlo hstep
    (by dsimp only [hExprCost]; rw [Nat.sub_zero]; omega)
  have homL : omL = om := evalMemStmt_hForRange_om_eq (by omega) (by
    dsimp only [body, preL, argsLoop, stL, List.cons_append, List.nil_append, mSeqList]
    simp only [MemStmt.NoStoreOut, Bool.and_eq_true, hAssign_noStoreOut, hStore_noStoreOut,
      true_and, and_true]
    refine hForRange_noStoreOut _ _ _ _ ?_
    simp only [MemStmt.NoStoreOut, Bool.and_eq_true, hAssign_noStoreOut, hStore_noStoreOut,
      and_self]) eL
  rw [homL] at eL
  dsimp only [hExprCost] at hrL; rw [Nat.sub_zero] at hrL
  have hwL := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wL om rL eL hwm).2
  rcases hI0 with ⟨_, _, _, hL_lo, hL_hi, hL_sym, hL_keep⟩
  rw [Nat.sub_zero] at hL_hi hL_sym hL_keep
  have htake_all : ops.take cnt = ops := by rw [← hlen, List.take_length]
  rw [htake_all] at hL_hi hL_sym
  have hL_dp : wL dvNewOpPtr = dstPtr :=
    (hL_keep _ (by decide) (by decide) (Or.inl (by dsimp [dvNewOpPtr]; omega))
      (Or.inl (by dsimp [dvNewOpPtr]; omega))).trans hDP
  have hL_sc : wL dvOpCnt = cnt :=
    (hL_keep _ (by decide) (by decide) (Or.inl (by dsimp [dvOpCnt]; omega))
      (Or.inl (by dsimp [dvOpCnt]; omega))).trans hSC
  obtain ⟨wF, rF, eF, hrF, _, vF, fF⟩ := ep_a_add_mul
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvNewOpPtr dvNewOpPtr dvOpCnt
    7 rL (by decide) (by decide) (by decide) hwL hL_dp hL_sc (by omega) (by omega)
  have hF_hp : wF dvHeap = wL dvHeap := fF _ (by decide) (by decide)
  refine ⟨wF, rF, ep_seq hw hwm eL eF, by omega, vF, hF_hp ▸ hL_lo, hF_hp ▸ hL_hi, ?_,
    fun x hx hnot hrD hrH => ?_⟩
  · rw [hF_hp]
    exact symOpsMem_frame hL_sym
      (fun x _ _ => fF x (by omega) (by dsimp [dvNewOpPtr]; omega))
      (fun x _ _ => fF x (by omega) (by dsimp [dvNewOpPtr]; omega))
  · rw [hF_hp] at hrH
    exact (fF x hx (ep_ne_of_not_mem (by decide) hnot)).trans
      (hL_keep x hx (ep_not_mem_sub (by decide) hnot) hrD hrH)

lemma evalMemStmt_hCloneOpsRange {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (srcPtr srcHpHi dstPtr cnt wireOff hpLo hpStart maxArgs : ℕ) (ops : List SymOp)
    (hlen : ops.length = cnt) (hargs : ∀ op ∈ ops, op.argsLen ≤ maxArgs)
    (_hArgs_half : maxArgs < 2 ^ (w - 1))
    (hSrcLo : hpLo ≤ srcPtr) (hSrcHi : srcPtr + 7 * cnt ≤ srcHpHi)
    (hSrcDst : srcHpHi ≤ dstPtr)
    (_hDstLo : hpLo ≤ dstPtr) (hDstHi : dstPtr + 7 * cnt ≤ hpStart)
    {wm om : ℕ → ℕ}
    (hOpsMem : SymOpsMem wm srcPtr hpLo srcHpHi ops)
    (hWire : ∀ op ∈ ops, ∀ j : Fin op.argsLen,
      (match op with
       | .repeatBlock _ _ _ as => (as[j.val]'(by simpa [SymOp.argsLen] using j.isLt)).1 + wireOff
       | .s1Repeat _ _ _ _ _ => 0) < 2 ^ w)
    (hHpEnd : hpStart + 2 * (ops.map (·.argsLen)).sum < 2 ^ w)
    (hwm : ∀ a, wm a < 2 ^ w)
    (hSP : wm dvOpPtr = srcPtr) (hSC : wm dvOpCnt = cnt)
    (hDP : wm dvNewOpPtr = dstPtr) (hWO : wm dvWireOff = wireOff) (hHp : wm dvHeap = hpStart)
    (hLo32 : 300 ≤ hpLo)
    {rem : ℕ} (hrem : 70 * w + 400 + cnt * (cloneOpStepCost maxArgs w + 200) ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc hCloneOpsRange wm om rem = some (wm', om, rem') ∧
      rem - (70 * w + 400 + cnt * (cloneOpStepCost maxArgs w + 200)) ≤ rem' ∧
      wm' dvNewOpPtr = dstPtr + 7 * cnt ∧
      hpStart ≤ wm' dvHeap ∧ wm' dvHeap ≤ hpStart + 2 * (ops.map (·.argsLen)).sum ∧
      SymOpsMem wm' dstPtr hpLo (wm' dvHeap) (ops.map (shiftSymOp wireOff 0)) ∧
      (∀ x, 32 ≤ x → x ∉ cloneOpsRangeClobbers →
        (x < dstPtr ∨ dstPtr + 7 * cnt ≤ x) →
        (x < hpStart ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  obtain ⟨wm', rem', he, hr, hdp, hlo, hhi, hsym, hf⟩ := ep_cloneOpsRange_fresh
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw
    srcPtr srcHpHi dstPtr cnt wireOff hpLo hpStart maxArgs ops hlen hargs hSrcLo hSrcHi hSrcDst
    hDstHi hOpsMem hWire hHpEnd hwm hSP hSC hDP hWO hHp hLo32 hrem
  exact ⟨wm', rem', he, hr, hdp, hlo, hhi, symOpsMem_mono (by omega) le_rfl hsym, hf⟩

private lemma ep_if_clone {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (srcPtr srcHpHi dstPtr wireOff hpLo hpStart maxArgs : ℕ) (ops : List SymOp)
    (hargs : ∀ op ∈ ops, op.argsLen ≤ maxArgs)
    (hSrcDst : srcHpHi ≤ dstPtr) (hDstHi : dstPtr + 7 * ops.length ≤ hpStart)
    {wm om : ℕ → ℕ}
    (hOpsPos : 0 < ops.length → hpLo ≤ srcPtr ∧ srcPtr + 7 * ops.length ≤ srcHpHi ∧
      SymOpsMem wm srcPtr hpLo srcHpHi ops)
    (hWire : ∀ op ∈ ops, ∀ j : Fin op.argsLen,
      (match op with
       | .repeatBlock _ _ _ as => (as[j.val]'(by simpa [SymOp.argsLen] using j.isLt)).1 + wireOff
       | .s1Repeat _ _ _ _ _ => 0) < 2 ^ w)
    (hHpEnd : hpStart + 2 * (ops.map (·.argsLen)).sum < 2 ^ w)
    (hwm : ∀ a, wm a < 2 ^ w)
    (hSP : wm dvOpPtr = srcPtr) (hSC : wm dvOpCnt = ops.length)
    (hDP : wm dvNewOpPtr = dstPtr) (hWO : wm dvWireOff = wireOff) (hHp : wm dvHeap = hpStart)
    (hLo32 : 300 ≤ hpLo)
    {rem : ℕ} (hrem : 70 * w + 450 + ops.length * (cloneOpStepCost maxArgs w + 200) ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hIfZero (eV dvOpCnt) .nop hCloneOpsRange) wm om rem =
        some (wm', om, rem') ∧
      rem - (70 * w + 450 + ops.length * (cloneOpStepCost maxArgs w + 200)) ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      wm' dvNewOpPtr = dstPtr + 7 * ops.length ∧
      hpStart ≤ wm' dvHeap ∧ wm' dvHeap ≤ hpStart + 2 * (ops.map (·.argsLen)).sum ∧
      SymOpsMem wm' dstPtr hpStart (wm' dvHeap) (ops.map (shiftSymOp wireOff 0)) ∧
      (∀ x, 32 ≤ x → x ∉ cloneOpsRangeClobbers →
        (x < dstPtr ∨ dstPtr + 7 * ops.length ≤ x) →
        (x < hpStart ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  have h512 := ep_512 hw
  obtain ⟨w0, r0, he_if, hr0, hw0, f0⟩ := hRun_hIfZero (w := w) (R := R) (A := A) (u := u)
    (Dc := Dc) (e := eV dvOpCnt) (sThen := .nop) (sElse := hCloneOpsRange)
    (wm := wm) (om := om) (rem := rem) (val := ops.length) (by omega)
    (by decide) (ep_vi (by omega) (by decide)) hwm trivial (ep_ev_var hSC)
    (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr0
  by_cases hz : ops.length = 0
  · have hnil : ops = [] := List.length_eq_zero_iff.mp hz
    rw [if_pos hz] at he_if
    have h0_hp : w0 dvHeap = hpStart := (f0 _ (by decide)).trans hHp
    refine ⟨w0, r0, by rw [he_if, evalMemStmt], by omega, hw0,
      by rw [hz, Nat.mul_zero, Nat.add_zero]; exact (f0 _ (by decide)).trans hDP,
      h0_hp ▸ le_rfl, by simp [hnil, h0_hp],
      by rw [hnil, List.map_nil]; exact symOpsMem_nil _ _ _ _,
      fun x hx _ _ _ => f0 x hx⟩
  · rw [if_neg hz] at he_if
    obtain ⟨hSL, hSH, hOM⟩ := hOpsPos (Nat.pos_of_ne_zero hz)
    have hOM0 : SymOpsMem w0 srcPtr hpLo srcHpHi ops :=
      symOpsMem_frame hOM (fun x _ _ => f0 x (by omega)) (fun x _ _ => f0 x (by omega))
    obtain ⟨w1, r1, e1, hr1, hdp, hlo, hhi, hsym, f1⟩ := ep_cloneOpsRange_fresh
      (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r0) hw
      srcPtr srcHpHi dstPtr ops.length wireOff hpLo hpStart maxArgs ops rfl hargs hSL hSH hSrcDst
      hDstHi hOM0 hWire hHpEnd hw0 ((f0 _ (by decide)).trans hSP) ((f0 _ (by decide)).trans hSC)
      ((f0 _ (by decide)).trans hDP) ((f0 _ (by decide)).trans hWO) ((f0 _ (by decide)).trans hHp)
      hLo32 (by omega)
    have hw1 := (evalMemStmt_props w R A u Dc (by omega) r0 _ w0 om w1 om r1 e1 hw0).2
    exact ⟨w1, r1, he_if.trans e1, by omega, hw1, hdp, hlo, hhi, hsym,
      fun x hx hnt hrD hrH => (f1 x hx hnt hrD hrH).trans (f0 x hx)⟩

/-! ##### Variable-cost `hForRange` runner -/

lemma evalMemStmt_whileLt_forRange_sum {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w)
    (idxVar boundVar : ℕ) (hidx : 32 ≤ idxVar ∧ idxVar < 2 ^ w) (_hne : idxVar ≠ boundVar)
    (sBody : MemStmt) (stepCost : ℕ → ℕ) (hi lo : ℕ) (_hle_lh : lo ≤ hi)
    (Inv : ℕ → (ℕ → ℕ) → Prop)
    (hInv_frame : ∀ n wm₁ wm₂, (∀ a, 32 ≤ a → wm₁ a = wm₂ a) → Inv n wm₁ → Inv n wm₂)
    (hInv_lo : ∀ n wm, Inv n wm → wm boundVar = hi ∧ wm idxVar = hi - n ∧
      (0 < n → wm idxVar < hi))
    (hhi_w : hi < 2 ^ w)
    (hStep : ∀ n wm om rem, 0 < n → n ≤ hi - lo → Inv n wm → (∀ a, wm a < 2 ^ w) →
      stepCost (hi - n) ≤ rem →
      ∃ wm1 om1 rem1,
        evalMemStmt w R A u Dc sBody wm om rem = some (wm1, om1, rem1) ∧
        rem - stepCost (hi - n) ≤ rem1 ∧
        wm1 idxVar = wm idxVar ∧ wm1 boundVar = wm boundVar ∧
        Inv (n - 1) (Function.update wm1 idxVar (wm idxVar + 1))) :
    ∀ (n : ℕ) (_hn : n ≤ hi - lo) (wm om : ℕ → ℕ) (rem : ℕ),
      Inv n wm → (∀ a, wm a < 2 ^ w) →
      (∑ k : Fin n, (stepCost (hi - n + k.val) + 174)) + 36 ≤ rem →
      ∃ wm' om' rem',
        evalMemStmt w R A u Dc (.whileLt idxVar boundVar
          (.seq sBody (hAssign idxVar (.bin .add (.var idxVar) (.const 1))))) wm om rem =
          some (wm', om', rem') ∧
        rem - ((∑ k : Fin n, (stepCost (hi - n + k.val) + 174)) + 36) ≤ rem' ∧
        Inv 0 wm' := by
  intro n
  induction n with
  | zero =>
    intro _ wm om rem hI _ hrem
    obtain ⟨hb, hi0, _⟩ := hInv_lo 0 wm hI
    rw [evalMemStmt, dif_neg (by omega), if_neg (by omega)]
    exact ⟨wm, om, rem - 36, rfl, by omega, hI⟩
  | succ n ih =>
    intro hn wm om rem hI hwm hrem
    obtain ⟨hb, _, hlt_hi⟩ := hInv_lo (n + 1) wm hI
    have hlt : wm idxVar < wm boundVar := by rw [hb]; exact hlt_hi (Nat.succ_pos n)
    have hidx1_lt : wm idxVar + 1 < 2 ^ w := by rw [hb] at hlt; omega
    have hsum_rec :
        (∑ k : Fin (n + 1), (stepCost (hi - (n + 1) + k.val) + 174)) =
          (stepCost (hi - (n + 1)) + 174) +
            (∑ k : Fin n, (stepCost (hi - n + k.val) + 174)) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show hi - (n + 1) + (k.val + 1) = hi - n + k.val by omega]
    obtain ⟨wm1, om1, rem1, hev1, hrem1, hi1, _, hInext⟩ :=
      hStep (n + 1) wm om (rem - 36) (Nat.succ_pos n) hn hI hwm (by omega)
    have hwm1_lt := (evalMemStmt_props w R A u Dc hw (rem - 36) sBody wm om wm1 om1 rem1 hev1
      hwm).2
    have heinc : evalHExpr w R A Dc wm1 (.bin .add (.var idxVar) (.const 1)) =
        some (wm idxVar + 1) := by
      have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
      simp [evalHExpr, hi1, evalMemBinOp, ramWordMask, Nat.mod_eq_of_lt h1,
        Nat.mod_eq_of_lt hidx1_lt]
    obtain ⟨wm2, rem2, hev2, hrem2, hval2, hfr2⟩ :=
      evalMemStmt_hAssign (dst := idxVar) (e := .bin .add (.var idxVar) (.const 1))
        (R := R) (A := A) (u := u) (Dc := Dc)
        (om := om1) (rem := rem1) hw (by simp [HExpr.depth]) ⟨hidx, trivial⟩ hwm1_lt
        ⟨trivial, trivial⟩ heinc (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hrem2
    have hI2 : Inv n wm2 := by
      refine hInv_frame n (Function.update wm1 idxVar (wm idxVar + 1)) wm2 (fun a ha => ?_) hInext
      by_cases hia : a = idxVar
      · subst hia; rw [Function.update_self, hval2]
      · rw [Function.update_of_ne hia, hfr2 a ha hia]
    have hwm2_lt :=
      (evalMemStmt_props w R A u Dc hw rem1 _ wm1 om1 wm2 om1 rem2 hev2 hwm1_lt).2
    have hseq := hMemStmt_seq_eq hw hwm hev1 hev2
    have hrem2_le : rem2 ≤ rem - 36 :=
      (evalMemStmt_props w R A u Dc hw (rem - 36) _ wm om wm2 om1 rem2 hseq hwm).1
    obtain ⟨wm', om', rem', hevRec, hremRec, hIF⟩ :=
      ih (Nat.le_of_succ_le hn) wm2 om1 (rem2 - 30) hI2 hwm2_lt (by omega)
    rw [evalMemStmt, dif_neg (by omega), if_pos hlt, hseq]
    dsimp only
    rw [dif_neg (by omega), hevRec]
    exact ⟨wm', om', rem', rfl, by omega, hIF⟩

lemma evalMemStmt_hForRange_run_sum {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w)
    (idxVar boundVar : ℕ) (hidx : 32 ≤ idxVar ∧ idxVar < 2 ^ w)
    (_hbnd : 32 ≤ boundVar ∧ boundVar < 2 ^ w) (hne : idxVar ≠ boundVar)
    (loE hiE : HExpr) (sBody : MemStmt) (stepCost : ℕ → ℕ)
    (hlo_d : loE.depth ≤ 32) (hhi_d : hiE.depth ≤ 32)
    (hlo_v : loE.VarsIn 32 (2 ^ w)) (hhi_v : hiE.VarsIn 32 (2 ^ w))
    (wm om : ℕ → ℕ) (rem lo hi : ℕ)
    (hwm : ∀ a, wm a < 2 ^ w)
    (hlo_l : loE.LoadsGe 32 w R A Dc wm) (hlo_ev : evalHExpr w R A Dc wm loE = some lo)
    (hhi_ev1 : ∀ wm1, (∀ a, 32 ≤ a → a ≠ idxVar → wm1 a = wm a) →
      hiE.LoadsGe 32 w R A Dc wm1 ∧ evalHExpr w R A Dc wm1 hiE = some hi)
    (hle_lh : lo ≤ hi) (hhi_w : hi < 2 ^ w)
    (Inv : ℕ → (ℕ → ℕ) → Prop)
    (hInv_frame : ∀ n wm₁ wm₂, (∀ a, 32 ≤ a → wm₁ a = wm₂ a) → Inv n wm₁ → Inv n wm₂)
    (hInv_init : ∀ wm2, (∀ a, 32 ≤ a → wm2 a =
        Function.update (Function.update wm idxVar lo) boundVar hi a) →
      Inv (hi - lo) wm2)
    (hInv_lo : ∀ n wm', Inv n wm' → wm' boundVar = hi ∧ wm' idxVar = hi - n ∧
      (0 < n → wm' idxVar < hi))
    (hStep : ∀ n wm' om' rem', 0 < n → n ≤ hi - lo → Inv n wm' → (∀ a, wm' a < 2 ^ w) →
      stepCost (hi - n) ≤ rem' →
      ∃ wm1 om1 rem1,
        evalMemStmt w R A u Dc sBody wm' om' rem' = some (wm1, om1, rem1) ∧
        rem' - stepCost (hi - n) ≤ rem1 ∧
        wm1 idxVar = wm' idxVar ∧ wm1 boundVar = wm' boundVar ∧
        Inv (n - 1) (Function.update wm1 idxVar (wm' idxVar + 1)))
    (hrem : (hExprCost w loE + 24) + (hExprCost w hiE + 24) +
      ((∑ k : Fin (hi - lo), (stepCost (lo + k.val) + 174)) + 36) ≤ rem) :
    ∃ wm' om' rem',
      evalMemStmt w R A u Dc (hForRange idxVar boundVar loE hiE sBody) wm om rem =
        some (wm', om', rem') ∧
      rem - ((hExprCost w loE + 24) + (hExprCost w hiE + 24) +
        ((∑ k : Fin (hi - lo), (stepCost (lo + k.val) + 174)) + 36)) ≤ rem' ∧
      Inv 0 wm' := by
  obtain ⟨wm1, rem1, hev1, hrem1, hv1, hfr1⟩ :=
    evalMemStmt_hAssign (dst := idxVar) (e := loE)
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem)
      hw hlo_d hlo_v hwm hlo_l hlo_ev (by omega)
  have hwm1_lt := (evalMemStmt_props w R A u Dc hw rem _ wm om wm1 om rem1 hev1 hwm).2
  obtain ⟨hhi_l, hhi_ev⟩ := hhi_ev1 wm1 hfr1
  obtain ⟨wm2, rem2, hev2, hrem2, hv2, hfr2⟩ :=
    evalMemStmt_hAssign (dst := boundVar) (e := hiE)
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem1)
      hw hhi_d hhi_v hwm1_lt hhi_l hhi_ev (by omega)
  have hwm2_lt := (evalMemStmt_props w R A u Dc hw rem1 _ wm1 om wm2 om rem2 hev2 hwm1_lt).2
  have hI0 : Inv (hi - lo) wm2 := by
    refine hInv_init wm2 fun a ha => ?_
    by_cases hba : a = boundVar
    · subst hba; rw [Function.update_self, hv2]
    · rw [Function.update_of_ne hba, hfr2 a ha hba]
      by_cases hia : a = idxVar
      · subst hia; rw [Function.update_self, hv1]
      · rw [Function.update_of_ne hia, hfr1 a ha hia]
  have hsub_eq : hi - (hi - lo) = lo := by omega
  have hsum_eq : (∑ k : Fin (hi - lo), (stepCost (hi - (hi - lo) + k.val) + 174)) =
      ∑ k : Fin (hi - lo), (stepCost (lo + k.val) + 174) := by rw [hsub_eq]
  obtain ⟨wm', om', rem', hevW, hremW, hIF⟩ :=
    evalMemStmt_whileLt_forRange_sum hw idxVar boundVar hidx hne sBody stepCost hi lo hle_lh Inv
      hInv_frame hInv_lo hhi_w hStep (hi - lo) le_rfl wm2 om rem2 hI0 hwm2_lt
      (by rw [hsum_eq]; omega)
  rw [hsum_eq] at hremW
  exact ⟨wm', om', rem', hMemStmt_seq_eq hw hwm hev1 (hMemStmt_seq_eq hw hwm1_lt hev2 hevW),
    by omega, hIF⟩

/-! ##### `hEmitEqBlockOp` -/

def hEmitEqBlockOp (libEqE : HExpr) : MemStmt :=
  mSeqList [
    hAssign dvTmp4 (eSub (eC 1) (eUlt (eV dvTmp7) (eC 1))),
    hStore (eV dvHeap) (eV dvTmp5),
    hStore (eAdd (eV dvHeap) (eC 1)) (eV dvTmp4),
    hStore (eAdd (eV dvHeap) (eC 2)) (eV dvTmp6),
    hStore (eAdd (eV dvHeap) (eC 3)) (eV dvTmp4),
    hStore (eV dvNewOpPtr) (eC 0),
    hStore (eAdd (eV dvNewOpPtr) (eC 1)) (eV dvTmp7),
    hStore (eAdd (eV dvNewOpPtr) (eC 2)) (eC 0),
    hStore (eAdd (eV dvNewOpPtr) (eC 3)) libEqE,
    hStore (eAdd (eV dvNewOpPtr) (eC 4)) (eC 0),
    hStore (eAdd (eV dvNewOpPtr) (eC 5)) (eC 2),
    hStore (eAdd (eV dvNewOpPtr) (eC 6)) (eV dvHeap),
    hAssign dvHeap (eAdd (eV dvHeap) (eC 4)),
    hAssign dvNewOpPtr (eAdd (eV dvNewOpPtr) (eC 7))
  ]

lemma hEmitEqBlockOp_allSlotsLt (w : ℕ) (libEqE : HExpr) (h32 : 32 ≤ 2 ^ w)
    (h260 : 260 ≤ 2 ^ w) (hd : libEqE.depth ≤ 31) (hv : libEqE.VarsIn 32 (2 ^ w)) :
    (hEmitEqBlockOp libEqE).AllSlotsLt (2 ^ w) := by
  dsimp only [hEmitEqBlockOp]
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
  all_goals first
    | exact ep_assign_slt h32 h260 (by decide) (by decide) (by decide)
    | exact ep_store_slt h32 h260 (by decide) (by decide) (by decide) (by decide)
    | exact hStore_allSlotsLt w _ _ h32 (by decide) (by omega) (ep_vi h260 (by decide)) hv

lemma hEmitEqBlockOp_maxConst {Bnd : ℕ} (libEqE : HExpr)
    (h8 : 8 ≤ Bnd) (hl : libEqE.maxConst < Bnd) :
    (hEmitEqBlockOp libEqE).maxConst < Bnd := by
  dsimp only [hEmitEqBlockOp]
  simp only [mSeqList, MemStmt.maxConst, hAssign_maxConst, hStore_maxConst, HExpr.maxConst,
    max_lt_iff]
  repeat' (first | constructor | omega)

lemma hEmitEqBlockOp_noStoreOut (libEqE : HExpr) :
    (hEmitEqBlockOp libEqE).NoStoreOut = true := by
  dsimp only [hEmitEqBlockOp, mSeqList]
  simp only [MemStmt.NoStoreOut, Bool.and_eq_true, hAssign_noStoreOut, hStore_noStoreOut, and_self]

def emitEqBlockOpCost (w : ℕ) (libEqE : HExpr) : ℕ :=
  1900 + hExprCost w libEqE

def emitEqBlockClobbers : List ℕ :=
  [dvTmp4, dvHeap, dvNewOpPtr]

private lemma ep_emit_args5 {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (dstOff srcOff len hpCur rem : ℕ)
    (h32_hp : 300 ≤ hpCur) (hHpEnd : hpCur + 4 < 2 ^ w)
    (hwm : ∀ a, wm a < 2 ^ w)
    (hD5 : wm dvTmp5 = dstOff) (hD6 : wm dvTmp6 = srcOff) (hD7 : wm dvTmp7 = len)
    (hHp : wm dvHeap = hpCur) (hrem : 700 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mSeqList [
        hAssign dvTmp4 (eSub (eC 1) (eUlt (eV dvTmp7) (eC 1))),
        hStore (eV dvHeap) (eV dvTmp5),
        hStore (eAdd (eV dvHeap) (eC 1)) (eV dvTmp4),
        hStore (eAdd (eV dvHeap) (eC 2)) (eV dvTmp6),
        hStore (eAdd (eV dvHeap) (eC 3)) (eV dvTmp4)]) wm om rem = some (wm', om, rem') ∧
      rem - 700 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧
      wm' hpCur = dstOff ∧ wm' (hpCur + 1) = min len 1 ∧
      wm' (hpCur + 2) = srcOff ∧ wm' (hpCur + 3) = min len 1 ∧
      (∀ x, 32 ≤ x → x ≠ dvTmp4 → (x < hpCur ∨ hpCur + 4 ≤ x) → wm' x = wm x) := by
  have h512 := ep_512 hw
  have he_str : evalHExpr w R A Dc wm (eSub (eC 1) (eUlt (eV dvTmp7) (eC 1))) =
      some (min len 1) := by
    have he1 : evalHExpr w R A Dc wm (eC 1) = some 1 := evalHExpr_const (by omega)
    have heu := evalHExpr_ult (ep_ev_var (w := w) (R := R) (A := A) (Dc := Dc) hD7) he1
    refine (evalHExpr_sub he1 heu (by omega) (by split_ifs <;> omega)
      (by split_ifs <;> omega)).trans ?_
    congr 1; split_ifs <;> omega
  obtain ⟨w1, r1, e1, hr1, hw1, v1, f1⟩ := hDoAssign (dst := dvTmp4)
    (e := eSub (eC 1) (eUlt (eV dvTmp7) (eC 1)))
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem) (by omega)
    (by decide) (ep_vi (by omega) (by decide)) hwm ⟨trivial, ⟨trivial, trivial⟩⟩ he_str
    (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr1
  have h1_hp : w1 dvHeap = hpCur := (f1 _ (by decide) (by decide)).trans hHp
  obtain ⟨w2, r2, e2, hr2, hw2, v2, f2⟩ := ep_s_v_v
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvHeap dvTmp5 r1
    (by decide) (by decide) hw1 h1_hp ((f1 _ (by decide) (by decide)).trans hD5) (by omega)
  obtain ⟨w3, r3, e3, hr3, hw3, v3, f3⟩ := ep_s_add_v
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvHeap 1 dvTmp4 r2
    (by decide) (by decide) hw2 ((f2 _ (by decide) (ep_ne_300 (by decide) h32_hp)).trans h1_hp)
    (by omega) ((f2 _ (by decide) (ep_ne_300 (by decide) h32_hp)).trans v1) (by omega)
  have h3_hp : w3 dvHeap = hpCur :=
    (f3 _ (by decide) (ep_ne_300 (by decide) (by omega))).trans
      ((f2 _ (by decide) (ep_ne_300 (by decide) h32_hp)).trans h1_hp)
  obtain ⟨w4, r4, e4, hr4, hw4, v4, f4⟩ := ep_s_add_v
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvHeap 2 dvTmp6 r3
    (by decide) (by decide) hw3 h3_hp (by omega)
    ((f3 _ (by decide) (ep_ne_300 (by decide) (by omega))).trans
      ((f2 _ (by decide) (ep_ne_300 (by decide) h32_hp)).trans
        ((f1 _ (by decide) (by decide)).trans hD6))) (by omega)
  obtain ⟨w5, r5, e5, hr5, hw5, v5, f5⟩ := ep_s_add_v
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvHeap 3 dvTmp4 r4
    (by decide) (by decide) hw4
    ((f4 _ (by decide) (ep_ne_300 (by decide) (by omega))).trans h3_hp)
    (by omega) ((f4 _ (by decide) (ep_ne_300 (by decide) (by omega))).trans
      ((f3 _ (by decide) (ep_ne_300 (by decide) (by omega))).trans
        ((f2 _ (by decide) (ep_ne_300 (by decide) h32_hp)).trans v1))) (by omega)
  refine ⟨w5, r5, ep_seq hw hwm e1 (ep_seq hw hw1 e2 (ep_seq hw hw2 e3 (ep_seq hw hw3 e4 e5))),
    by omega, hw5,
    (f5 _ (by omega) (by omega)).trans ((f4 _ (by omega) (by omega)).trans
      ((f3 _ (by omega) (by omega)).trans v2)),
    (f5 _ (by omega) (by omega)).trans ((f4 _ (by omega) (by omega)).trans v3),
    (f5 _ (by omega) (by omega)).trans v4, v5,
    fun x hx hne hrg =>
      (f5 x hx (by omega)).trans ((f4 x hx (by omega)).trans
        ((f3 x hx (by omega)).trans ((f2 x hx (by omega)).trans (f1 x hx hne))))⟩

private lemma ep_eqBlock_symOpMem {wm : ℕ → ℕ} {opAddr hpLo hpCur libEq dstOff srcOff len : ℕ}
    (hLoHp : hpLo ≤ hpCur)
    (s0 : wm opAddr = 0) (s1 : wm (opAddr + 1) = len) (s2 : wm (opAddr + 2) = 0)
    (s3 : wm (opAddr + 3) = libEq) (s4 : wm (opAddr + 4) = 0) (s5 : wm (opAddr + 5) = 2)
    (s6 : wm (opAddr + 6) = hpCur)
    (a0 : wm hpCur = dstOff) (a1 : wm (hpCur + 1) = min len 1)
    (a2 : wm (hpCur + 2) = srcOff) (a3 : wm (hpCur + 3) = min len 1) :
    SymOpMem wm opAddr (eqBlockOp libEq dstOff srcOff len) hpLo (hpCur + 4) := by
  refine ⟨rfl, s0, s1, s2, s3, s4, s5, by rw [s6]; exact hLoHp, by rw [s6]; simp, fun j => ?_⟩
  rw [s6]
  rcases j with ⟨_ | _ | k, hj⟩
  · exact ⟨a0, a1⟩
  · exact ⟨a2, a3⟩
  · simp at hj

lemma evalMemStmt_hEmitEqBlockOp {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (libEqE : HExpr) (libEq dstOff srcOff len opAddr hpLo hpCur : ℕ)
    (hdEq : libEqE.depth ≤ 31) (hvEq : libEqE.VarsIn 32 (2 ^ w))
    (h32_op : 300 ≤ opAddr) (h32_hp : 300 ≤ hpCur)
    (hOpEnd : opAddr + 7 < 2 ^ w) (hHpEnd : hpCur + 4 < 2 ^ w)
    (hDisj : opAddr + 7 ≤ hpCur ∨ hpCur + 4 ≤ opAddr)
    (hLoHp : hpLo ≤ hpCur)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (hD5 : wm dvTmp5 = dstOff) (hD6 : wm dvTmp6 = srcOff) (hD7 : wm dvTmp7 = len)
    (hOp : wm dvNewOpPtr = opAddr) (hHp : wm dvHeap = hpCur)
    (hLibEq : ∀ wm', (∀ x, 32 ≤ x → x ≠ dvTmp4 →
        (x < opAddr ∨ opAddr + 7 ≤ x) → (x < hpCur ∨ hpCur + 4 ≤ x) → wm' x = wm x) →
      libEqE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' libEqE = some libEq)
    {rem : ℕ} (hrem : emitEqBlockOpCost w libEqE ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hEmitEqBlockOp libEqE) wm om rem = some (wm', om, rem') ∧
      rem - emitEqBlockOpCost w libEqE ≤ rem' ∧
      wm' dvNewOpPtr = opAddr + 7 ∧
      wm' dvHeap = hpCur + 4 ∧
      SymOpMem wm' opAddr (eqBlockOp libEq dstOff srcOff len) hpLo (hpCur + 4) ∧
      (∀ x, 32 ≤ x → x ∉ emitEqBlockClobbers →
        (x < opAddr ∨ opAddr + 7 ≤ x) → (x < hpCur ∨ hpCur + 4 ≤ x) → wm' x = wm x) := by
  have h512 := ep_512 hw
  dsimp only [emitEqBlockOpCost] at hrem
  obtain ⟨w5, r5, e5, hr5, hw5, a0, a1, a2, a3, hk5⟩ := ep_emit_args5
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dstOff srcOff len hpCur rem
    h32_hp hHpEnd hwm hD5 hD6 hD7 hHp (by linarith only [hrem])
  have hr5' := ep_sub_le hr5
  obtain ⟨w6, r6, e6, hr6, hw6, s0, s1, s2, s3, s4, s5, s6, f6⟩ :=
    ep_store_op7 (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvNewOpPtr dvTmp7 dvHeap
      libEqE (eC 2) r5 (by decide) (by decide) (by decide) hdEq hvEq (by decide) trivial
      hw5 h32_op (by omega)
      ((hk5 _ (by decide) (by decide) (Or.inl (ep_lt_300 (by decide) h32_hp))).trans hOp)
      ((hk5 _ (by decide) (by decide) (Or.inl (ep_lt_300 (by decide) h32_hp))).trans hD7)
      ((hk5 _ (by decide) (by decide) (Or.inl (ep_lt_300 (by decide) h32_hp))).trans hHp)
      (fun w' hk => hLibEq w' fun x hx hne hrO hrH => (hk x hx hrO).trans (hk5 x hx hne hrH))
      (fun _ _ => ⟨trivial, evalHExpr_const (by omega)⟩)
      (by dsimp only [hExprCost]; linarith only [hrem, hr5'])
  dsimp only [hExprCost] at hr6
  have hr6' := ep_sub_le hr6
  obtain ⟨w7, r7, e7, hr7, hw7, v7, f7⟩ := ep_a_add_c
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvHeap dvHeap 4 r6
    (by decide) hw6 ((f6 _ (by decide) (Or.inl (ep_lt_300 (by decide) h32_op))).trans
      ((hk5 _ (by decide) (by decide) (Or.inl (ep_lt_300 (by decide) h32_hp))).trans hHp))
    hHpEnd (by linarith only [hrem, hr5', hr6'])
  have hr7' := ep_sub_le hr7
  obtain ⟨w8, r8, e8, hr8, _, v8, f8⟩ := ep_a_add_c
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvNewOpPtr dvNewOpPtr 7 r7
    (by decide) hw7 ((f7 _ (by decide) (by decide)).trans
      ((f6 _ (by decide) (Or.inl (ep_lt_300 (by decide) h32_op))).trans
        ((hk5 _ (by decide) (by decide) (Or.inl (ep_lt_300 (by decide) h32_hp))).trans hOp)))
    hOpEnd (by linarith only [hrem, hr5', hr6', hr7'])
  have hr8' := ep_sub_le hr8
  have hev_post : evalMemStmt w R A u Dc (mSeqList [
      hAssign dvHeap (eAdd (eV dvHeap) (eC 4)),
      hAssign dvNewOpPtr (eAdd (eV dvNewOpPtr) (eC 7))]) w6 om r6 = some (w8, om, r8) :=
    ep_seq hw hw6 e7 e8
  have hev_68 := ep_mSeq_app hw (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hw5 e6 hev_post
  dsimp only [List.cons_append, List.nil_append] at hev_68
  have hev_58 := ep_mSeq_app hw (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hwm e5 hev_68
  dsimp only [List.cons_append, List.nil_append] at hev_58
  have h86 : ∀ x, 300 ≤ x → w8 x = w6 x := fun x hx =>
    (f8 x (by omega) (ep_ne_300 (by decide) hx).symm).trans
      (f7 x (by omega) (ep_ne_300 (by decide) hx).symm)
  have h85_hp : ∀ d < 4, w8 (hpCur + d) = w5 (hpCur + d) := fun d _ =>
    (h86 _ (by omega)).trans (f6 _ (by omega) (by rcases hDisj with h | h <;> omega))
  refine ⟨w8, r8, hev_58,
    ep_sub_of_le (by dsimp only [emitEqBlockOpCost]; linarith only [hr5', hr6', hr7', hr8']),
    v8, (f8 _ (by decide) (by decide)).trans v7,
    ep_eqBlock_symOpMem hLoHp
      ((h86 _ h32_op).trans s0) ((h86 _ (by omega)).trans s1) ((h86 _ (by omega)).trans s2)
      ((h86 _ (by omega)).trans s3) ((h86 _ (by omega)).trans s4) ((h86 _ (by omega)).trans s5)
      ((h86 _ (by omega)).trans s6)
      ((h85_hp 0 (by decide)).trans a0) ((h85_hp 1 (by decide)).trans a1)
      ((h85_hp 2 (by decide)).trans a2) ((h85_hp 3 (by decide)).trans a3),
    fun x hx hnt hrO hrH =>
      (f8 x hx (ep_ne_of_not_mem (by decide) hnt)).trans
        ((f7 x hx (ep_ne_of_not_mem (by decide) hnt)).trans
          ((f6 x hx hrO).trans (hk5 x hx (ep_ne_of_not_mem (by decide) hnt) hrH)))⟩

lemma applyFlatStep_ops_argsLen_sum {sh sh' : FGShape} {D : LocalData sh sh'}
    {S : CanonSlots sh} {S' : CanonSlots sh'} {lib : List TermCircuit} {libEq : ℕ}
    (St : FlatStep D S S' lib libEq)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib []) {F : sh.Factors} (C : CanonSymFactors S F lib)
    (w : sh'.Pos) :
    (((applyFlatStep St heqLib hLibOK C).p w).ops.map (·.argsLen)).sum =
      ((St.pK w).ops.map (·.argsLen)).sum +
        ∑ i : Fin (St.children w).length,
          (2 * (St.copies w i).length +
            ((C.p ((St.children w)[i]'i.isLt).1).ops.map (·.argsLen)).sum) := by
  dsimp only [applyFlatStep]
  rw [List.map_append, List.sum_append, List.map_flatMap, ep_sum_flatMap, ← Fin.sum_univ_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [List.map_append, List.sum_append, List.map_map, List.map_map]
  congr 1
  · exact ep_sum_map_const (St.copies w i) 2
  · congr 1; exact List.map_congr_left fun op _ => shiftSymOp_argsLen _ 0 op

/-! ##### `hFlatPass1` -/

def hFlatPass1 : MemStmt :=
  hForRange dvI dvIBnd (eC 0) (eV dvChCnt) (mSeqList [
    hAssign dvAux1 (eAdd (eV dvChArrPtr) (eMul (eV dvI) (eC 3))),
    hAssign dvChildV (eLoad (eV dvAux1)),
    hAssign dvCopLen (eLoad (eAdd (eV dvAux1) (eC 2))),
    hAssign dvAux2 (eAdd (eV dvP0) (eMul (eV dvChildV) (eC 4))),
    hAssign dvTmpE (eAdd (eAdd (eV dvTmpE) (eV dvCopLen)) (eLoad (eAdd (eV dvAux2) (eC 3))))
  ])

lemma hFlatPass1_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h260 : 260 ≤ 2 ^ w) :
    hFlatPass1.AllSlotsLt (2 ^ w) := by
  dsimp only [hFlatPass1]
  refine hForRange_allSlotsLt w dvI dvIBnd _ _ _ h32 (by dsimp [dvI]; omega)
    (by dsimp [dvIBnd]; omega) (by decide) (by decide) trivial (ep_vi h260 (by decide)) ?_
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  all_goals exact ep_assign_slt h32 h260 (by decide) (by decide) (by decide)

lemma hFlatPass1_maxConst {Bnd : ℕ} (h5 : 5 ≤ Bnd) :
    hFlatPass1.maxConst < Bnd := by
  dsimp only [hFlatPass1]
  simp only [hForRange_maxConst, mSeqList, MemStmt.maxConst, hAssign_maxConst, HExpr.maxConst,
    max_lt_iff]
  repeat' (first | constructor | omega)

lemma hFlatPass1_noStoreOut : hFlatPass1.NoStoreOut = true := by
  dsimp only [hFlatPass1]
  refine hForRange_noStoreOut _ _ _ _ ?_
  simp only [mSeqList, MemStmt.NoStoreOut, Bool.and_eq_true, hAssign_noStoreOut, and_self]

def flatPass1Clobs : List ℕ :=
  [dvI, dvIBnd, dvAux1, dvChildV, dvCopLen, dvAux2, dvTmpE]

def flatPass1StepCost (w : ℕ) : ℕ := 140 * w + 950

lemma evalMemStmt_hFlatPass1 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (srcOpsPtr chArrPtr nCh numV pKOpsLen totNextOps : ℕ)
    (childIdx : Fin nCh → Fin numV) (childCpLen : Fin nCh → ℕ) (childOpsLen : Fin numV → ℕ)
    (hTot : pKOpsLen + ∑ i : Fin nCh, (childCpLen i + childOpsLen (childIdx i)) = totNextOps)
    (hCh_w : nCh < 2 ^ w) (hTot_w : totNextOps < 2 ^ w)
    (hChArr_lo : 0 < nCh → 300 ≤ chArrPtr ∧ chArrPtr + 3 * nCh < 2 ^ w)
    (hSrc_lo : 300 ≤ srcOpsPtr) (hSrc_end : srcOpsPtr + 4 * numV < 2 ^ w)
    {wm om : ℕ → ℕ}
    (hChMem : ∀ i : Fin nCh,
      wm (chArrPtr + 3 * i.val) = (childIdx i).val ∧
      wm (chArrPtr + 3 * i.val + 2) = childCpLen i)
    (hSrcMem : ∀ v : Fin numV, wm (srcOpsPtr + 4 * v.val + 3) = childOpsLen v)
    (hwm : ∀ a, wm a < 2 ^ w)
    (hP0 : wm dvP0 = srcOpsPtr) (hCA : wm dvChArrPtr = chArrPtr)
    (hCC : wm dvChCnt = nCh) (hTE : wm dvTmpE = pKOpsLen)
    {rem : ℕ} (hrem : 160 + nCh * (flatPass1StepCost w + 174) ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc hFlatPass1 wm om rem = some (wm', om, rem') ∧
      rem - (160 + nCh * (flatPass1StepCost w + 174)) ≤ rem' ∧
      wm' dvTmpE = totNextOps ∧
      (∀ x, 32 ≤ x → x ∉ flatPass1Clobs → wm' x = wm x) := by
  have h512 := ep_512 hw
  let terms : Fin nCh → ℕ := fun i => childCpLen i + childOpsLen (childIdx i)
  let body := mSeqList [
    hAssign dvAux1 (eAdd (eV dvChArrPtr) (eMul (eV dvI) (eC 3))),
    hAssign dvChildV (eLoad (eV dvAux1)),
    hAssign dvCopLen (eLoad (eAdd (eV dvAux1) (eC 2))),
    hAssign dvAux2 (eAdd (eV dvP0) (eMul (eV dvChildV) (eC 4))),
    hAssign dvTmpE (eAdd (eAdd (eV dvTmpE) (eV dvCopLen)) (eLoad (eAdd (eV dvAux2) (eC 3))))]
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun n wm' =>
    n ≤ nCh ∧ wm' dvIBnd = nCh ∧ wm' dvI = nCh - n ∧
    wm' dvTmpE = pKOpsLen + finPrefixTake terms (nCh - n) ∧
    (∀ x, 32 ≤ x → x ∉ flatPass1Clobs → wm' x = wm x)
  have hfr : ∀ n w1 w2, (∀ x, 32 ≤ x → w1 x = w2 x) → Inv n w1 → Inv n w2 :=
    fun _ _ _ heq ⟨hn, hb, hi, ht, hk⟩ =>
      ⟨hn, (heq _ (by decide)).symm.trans hb, (heq _ (by decide)).symm.trans hi,
        (heq _ (by decide)).symm.trans ht, fun x hx hnt => (heq x hx).symm.trans (hk x hx hnt)⟩
  have hinit : ∀ w2, (∀ x, 32 ≤ x → w2 x =
      Function.update (Function.update wm dvI 0) dvIBnd nCh x) → Inv (nCh - 0) w2 := by
    intro w2 h2
    refine ⟨Nat.sub_le _ _, ?_, ?_, ?_, fun x hx hnt => ?_⟩
    · rw [h2 _ (by decide), Function.update_self]
    · rw [h2 _ (by decide), Function.update_of_ne (by decide), Function.update_self]; omega
    · rw [h2 _ (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        hTE, Nat.sub_zero, Nat.sub_self, finPrefixTake_zero, Nat.add_zero]
    · rw [h2 x hx, Function.update_of_ne (ep_ne_of_not_mem (by decide) hnt),
        Function.update_of_ne (ep_ne_of_not_mem (by decide) hnt)]
  have hlo : ∀ n wm', Inv n wm' → wm' dvIBnd = nCh ∧ wm' dvI = nCh - n ∧
      (0 < n → wm' dvI < nCh) := fun _ _ ⟨_, hb, hi, _⟩ => ⟨hb, hi, fun _ => by omega⟩
  have hstep : ∀ n wm' om' rem', 0 < n → Inv n wm' → (∀ a, wm' a < 2 ^ w) →
      flatPass1StepCost w ≤ rem' →
      ∃ wm1 om1 rem1,
        evalMemStmt w R A u Dc body wm' om' rem' = some (wm1, om1, rem1) ∧
        rem' - flatPass1StepCost w ≤ rem1 ∧
        wm1 dvI = wm' dvI ∧ wm1 dvIBnd = wm' dvIBnd ∧
        Inv (n - 1) (Function.update wm1 dvI (wm' dvI + 1)) := by
    intro n wm' om' rem' hn_pos ⟨hn_le, hwb, hwi, hwte, hkeep⟩ hwm' hrem'
    dsimp only [flatPass1StepCost] at hrem'
    let q := nCh - n
    have hq : q < nCh := by omega
    obtain ⟨hca_lo, hca_hi⟩ := hChArr_lo (by omega)
    let iF : Fin nCh := ⟨q, hq⟩
    have hv_lt : (childIdx iF).val < numV := (childIdx iF).isLt
    have hpref_succ := finPrefixTake_succ terms hq
    have hpref_le := ep_finPrefixTake_le terms (q + 1)
    have hTot' : pKOpsLen + ∑ i : Fin nCh, terms i = totNextOps := hTot
    have hsum_eq : ∑ i : Fin nCh, terms i = totNextOps - pKOpsLen := by omega
    have hmem_hi : ∀ x, 300 ≤ x → wm' x = wm x := fun x hx =>
      hkeep x (by omega) (ep_not_mem_300 (by decide) hx)
    obtain ⟨w1, r1, e1, hr1, hw1, v1, f1⟩ := ep_a_add_mul
      (R := R) (A := A) (u := u) (Dc := Dc) (om := om') hw dvAux1 dvChArrPtr dvI 3
      rem' (by decide) (by decide) (by decide) hwm'
      ((hkeep _ (by decide) (by decide)).trans hCA) hwi (by omega) (by omega)
    obtain ⟨w2, r2, e2, hr2, hw2, v2, f2⟩ := ep_a_load_v
      (R := R) (A := A) (u := u) (Dc := Dc) (om := om') hw dvChildV dvAux1 r1
      (by decide) hw1 v1 (by omega)
      ((f1 _ (by omega) (by dsimp [dvAux1]; omega)).trans
        ((hmem_hi _ (by omega)).trans (hChMem iF).1)) (by omega)
    obtain ⟨w3, r3, e3, hr3, hw3, v3, f3⟩ := ep_a_load_add
      (R := R) (A := A) (u := u) (Dc := Dc) (om := om') hw dvCopLen dvAux1 2 r2
      (by decide) hw2 ((f2 _ (by decide) (by decide)).trans v1) (by omega) (by omega)
      ((f2 _ (by omega) (by dsimp [dvChildV]; omega)).trans
        ((f1 _ (by omega) (by dsimp [dvAux1]; omega)).trans
          ((hmem_hi _ (by omega)).trans (hChMem iF).2))) (by omega)
    obtain ⟨w4, r4, e4, hr4, hw4, v4, f4⟩ := ep_a_add_mul
      (R := R) (A := A) (u := u) (Dc := Dc) (om := om') hw dvAux2 dvP0 dvChildV 4 r3
      (by decide) (by decide) (by decide) hw3
      ((f3 _ (by decide) (by decide)).trans ((f2 _ (by decide) (by decide)).trans
        ((f1 _ (by decide) (by decide)).trans ((hkeep _ (by decide) (by decide)).trans hP0))))
      ((f3 _ (by decide) (by decide)).trans v2) (by omega) (by omega)
    have hk4 : ∀ x, 32 ≤ x → x ∉ [dvAux1, dvChildV, dvCopLen, dvAux2] → w4 x = wm' x :=
      fun x hx hnt =>
        (f4 x hx (ep_ne_of_not_mem (by decide) hnt)).trans
          ((f3 x hx (ep_ne_of_not_mem (by decide) hnt)).trans
            ((f2 x hx (ep_ne_of_not_mem (by decide) hnt)).trans
              (f1 x hx (ep_ne_of_not_mem (by decide) hnt))))
    have h4_te : w4 dvTmpE = pKOpsLen + finPrefixTake terms q :=
      (hk4 _ (by decide) (by decide)).trans hwte
    have h4_cl : w4 dvCopLen = childCpLen iF := (f4 _ (by decide) (by decide)).trans v3
    have h4_ol : w4 (srcOpsPtr + 4 * (childIdx iF).val + 3) = childOpsLen (childIdx iF) :=
      (hk4 _ (by omega) (ep_not_mem_300 (by decide) (by omega))).trans
        ((hmem_hi _ (by omega)).trans (hSrcMem (childIdx iF)))
    have hnext_lt : pKOpsLen + finPrefixTake terms q + childCpLen iF +
        childOpsLen (childIdx iF) < 2 ^ w := by
      have ht_eq : terms ⟨q, hq⟩ = childCpLen iF + childOpsLen (childIdx iF) := rfl
      rw [ht_eq] at hpref_succ; omega
    have hea : evalHExpr w R A Dc w4 (eAdd (eV dvAux2) (eC 3)) =
        some (srcOpsPtr + 4 * (childIdx iF).val + 3) := ep_ev_add_c v4 (by omega)
    have hev5 : evalHExpr w R A Dc w4
        (eAdd (eAdd (eV dvTmpE) (eV dvCopLen)) (eLoad (eAdd (eV dvAux2) (eC 3)))) =
        some (pKOpsLen + finPrefixTake terms q + childCpLen iF + childOpsLen (childIdx iF)) :=
      evalHExpr_add (evalHExpr_add (ep_ev_var h4_te) (ep_ev_var h4_cl) (by omega))
        (by rw [← h4_ol]; exact evalHExpr_load hea) hnext_lt
    obtain ⟨w5, r5, e5, hr5, _, v5, f5⟩ := hDoAssign (dst := dvTmpE)
      (e := eAdd (eAdd (eV dvTmpE) (eV dvCopLen)) (eLoad (eAdd (eV dvAux2) (eC 3))))
      (R := R) (A := A) (u := u) (Dc := Dc)
      (om := om') (rem := r4) (by omega) (by decide) (ep_vi (by omega) (by decide)) hw4
      ⟨⟨trivial, trivial⟩, ⟨⟨trivial, trivial⟩, _, hea, by omega⟩⟩ hev5
      (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hr5
    have hk5 : ∀ x, 32 ≤ x → x ∉ [dvAux1, dvChildV, dvCopLen, dvAux2, dvTmpE] → w5 x = wm' x :=
      fun x hx hnt => (f5 x hx (ep_ne_of_not_mem (by decide) hnt)).trans
        (hk4 x hx (ep_not_mem_sub (by decide) hnt))
    have h5_i : w5 dvI = wm' dvI := hk5 _ (by decide) (by decide)
    have h5_b : w5 dvIBnd = wm' dvIBnd := hk5 _ (by decide) (by decide)
    have hq1 : nCh - (n - 1) = q + 1 := by dsimp only [q]; omega
    refine ⟨w5, om', r5, ep_seq hw hwm' e1 (ep_seq hw hw1 e2 (ep_seq hw hw2 e3
      (ep_seq hw hw3 e4 e5))),
      ep_sub_of_le (by
        have a1 := ep_sub_le hr1; have a2 := ep_sub_le hr2; have a3 := ep_sub_le hr3
        have a4 := ep_sub_le hr4; have a5 := ep_sub_le hr5
        dsimp only [flatPass1StepCost]; linarith only [a1, a2, a3, a4, a5]),
      h5_i, h5_b,
      by omega, ?_, ?_, ?_, fun x hx hnt => ?_⟩
    · rw [Function.update_of_ne (by decide), h5_b, hwb]
    · rw [Function.update_self, hwi, hq1]
    · rw [Function.update_of_ne (by decide), v5, hq1, hpref_succ]
      dsimp only [terms, iF]; omega
    · rw [Function.update_of_ne (ep_ne_of_not_mem (by decide) hnt)]
      exact (hk5 x hx (ep_not_mem_sub (by decide) hnt)).trans (hkeep x hx hnt)
  obtain ⟨wm', om', rem', hev, hrem', hI0⟩ := evalMemStmt_hForRange_run (by omega) dvI dvIBnd
    (by dsimp [dvI]; omega) (by dsimp [dvIBnd]; omega) (by decide) (eC 0) (eV dvChCnt) body
    (flatPass1StepCost w) (by decide) (by decide) trivial (ep_vi (by omega) (by decide))
    wm om rem 0 nCh hwm trivial (evalHExpr_const (by omega))
    (fun w1 h1 => ⟨trivial, ep_ev_var ((h1 _ (by decide) (by decide)).trans hCC)⟩)
    (Nat.zero_le _) hCh_w Inv hfr hinit hlo hstep
    (by dsimp only [hExprCost]; rw [Nat.sub_zero]; omega)
  have hom : om' = om := evalMemStmt_hForRange_om_eq (by omega) (by
    dsimp only [body, mSeqList]
    simp only [MemStmt.NoStoreOut, Bool.and_eq_true, hAssign_noStoreOut, and_self]) hev
  rw [hom] at hev
  dsimp only [hExprCost] at hrem'; rw [Nat.sub_zero] at hrem'
  have hte := hI0.2.2.2.1
  rw [Nat.sub_zero, finPrefixTake_full] at hte
  exact ⟨wm', rem', hev, by omega, hte.trans hTot, hI0.2.2.2.2⟩

/-! ##### `hFlatCopyLoop` -/

def hFlatCopyLoop (libEqE : HExpr) : MemStmt :=
  hForRange dvJ dvJBnd (eC 0) (eV dvCopLen) (mSeqList [
    hAssign dvTmpD (eAdd (eV dvCopPtr) (eMul (eV dvJ) (eC 3))),
    hAssign dvTmp5 (eAdd (eV dvChildBase) (eLoad (eV dvTmpD))),
    hAssign dvTmp6 (eLoad (eAdd (eV dvTmpD) (eC 1))),
    hAssign dvTmp7 (eLoad (eAdd (eV dvTmpD) (eC 2))),
    hEmitEqBlockOp libEqE
  ])

lemma hFlatCopyLoop_allSlotsLt (w : ℕ) (libEqE : HExpr) (h32 : 32 ≤ 2 ^ w)
    (h260 : 260 ≤ 2 ^ w) (hd : libEqE.depth ≤ 31) (hv : libEqE.VarsIn 32 (2 ^ w)) :
    (hFlatCopyLoop libEqE).AllSlotsLt (2 ^ w) := by
  dsimp only [hFlatCopyLoop]
  refine hForRange_allSlotsLt w dvJ dvJBnd _ _ _ h32 (by dsimp [dvJ]; omega)
    (by dsimp [dvJBnd]; omega) (by decide) (by decide) trivial (ep_vi h260 (by decide)) ?_
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact ep_assign_slt h32 h260 (by decide) (by decide) (by decide)
    | exact hEmitEqBlockOp_allSlotsLt w libEqE h32 h260 hd hv

lemma hFlatCopyLoop_maxConst {Bnd : ℕ} (libEqE : HExpr)
    (h8 : 8 ≤ Bnd) (hl : libEqE.maxConst < Bnd) :
    (hFlatCopyLoop libEqE).maxConst < Bnd := by
  have hmc := hEmitEqBlockOp_maxConst libEqE h8 hl
  dsimp only [hFlatCopyLoop]
  simp only [hForRange_maxConst, mSeqList, MemStmt.maxConst, hAssign_maxConst, HExpr.maxConst,
    max_lt_iff]
  repeat' (first | constructor | omega)

lemma hFlatCopyLoop_noStoreOut (libEqE : HExpr) :
    (hFlatCopyLoop libEqE).NoStoreOut = true := by
  dsimp only [hFlatCopyLoop]
  refine hForRange_noStoreOut _ _ _ _ ?_
  simp only [mSeqList, MemStmt.NoStoreOut, Bool.and_eq_true, hAssign_noStoreOut,
    hEmitEqBlockOp_noStoreOut, and_self]

def flatCopyClobs : List ℕ :=
  [dvJ, dvJBnd, dvTmpD, dvTmp5, dvTmp6, dvTmp7] ++ emitEqBlockClobbers

def flatCopyStepCost (w : ℕ) (libEqE : HExpr) : ℕ :=
  emitEqBlockOpCost w libEqE + 66 * w + 750

lemma evalMemStmt_hFlatCopyLoop {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (libEqE : HExpr) (libEq cpPtr cpLen childBase dstOpPtr hpLo hpCur : ℕ)
    (cps : List (ℕ × ℕ × ℕ)) (hlen : cps.length = cpLen)
    (hdEq : libEqE.depth ≤ 31) (hvEq : libEqE.VarsIn 32 (2 ^ w))
    (_h32_lo : 300 ≤ hpLo) (h32_op : 300 ≤ dstOpPtr)
    (hLoHp : hpLo ≤ hpCur) (hOpHp : dstOpPtr + 7 * cpLen ≤ hpCur)
    (hCpDisj : 0 < cpLen → cpPtr + 3 * cpLen ≤ dstOpPtr)
    (h32_cp : 0 < cpLen → 300 ≤ cpPtr ∧ cpPtr + 3 * cpLen < 2 ^ w)
    (hHpEnd : hpCur + 4 * cpLen < 2 ^ w)
    (_hCb : childBase < 2 ^ w)
    (hWire : ∀ r ∈ cps, childBase + r.1 < 2 ^ w ∧ r.2.1 < 2 ^ w ∧ r.2.2 < 2 ^ w)
    {wm om : ℕ → ℕ}
    (hCpMem : ∀ j : Fin cpLen,
      let r := cps[j.val]'(hlen ▸ j.isLt)
      wm (cpPtr + 3 * j.val) = r.1 ∧ wm (cpPtr + 3 * j.val + 1) = r.2.1 ∧
      wm (cpPtr + 3 * j.val + 2) = r.2.2)
    (hwm : ∀ a, wm a < 2 ^ w)
    (hCP : wm dvCopPtr = cpPtr) (hCL : wm dvCopLen = cpLen) (hCB : wm dvChildBase = childBase)
    (hOP : wm dvNewOpPtr = dstOpPtr) (hHp : wm dvHeap = hpCur)
    (hLibEq : ∀ wm', (∀ x, 32 ≤ x → x ∉ flatCopyClobs →
        (x < dstOpPtr ∨ dstOpPtr + 7 * cpLen ≤ x) →
        (x < hpCur ∨ hpCur + 4 * cpLen ≤ x) → wm' x = wm x) →
      libEqE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' libEqE = some libEq)
    {rem : ℕ} (hrem : 160 + cpLen * (flatCopyStepCost w libEqE + 174) ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hFlatCopyLoop libEqE) wm om rem = some (wm', om, rem') ∧
      rem - (160 + cpLen * (flatCopyStepCost w libEqE + 174)) ≤ rem' ∧
      wm' dvNewOpPtr = dstOpPtr + 7 * cpLen ∧
      wm' dvHeap = hpCur + 4 * cpLen ∧
      SymOpsMem wm' dstOpPtr hpLo (hpCur + 4 * cpLen)
        (cps.map fun r => eqBlockOp libEq (childBase + r.1) r.2.1 r.2.2) ∧
      (∀ x, 32 ≤ x → x ∉ flatCopyClobs →
        (x < dstOpPtr ∨ dstOpPtr + 7 * cpLen ≤ x) →
        (x < hpCur ∨ hpCur + 4 * cpLen ≤ x) → wm' x = wm x) := by
  have h512 := ep_512 hw
  let mkOp : ℕ × ℕ × ℕ → SymOp := fun r => eqBlockOp libEq (childBase + r.1) r.2.1 r.2.2
  let body := mSeqList [
    hAssign dvTmpD (eAdd (eV dvCopPtr) (eMul (eV dvJ) (eC 3))),
    hAssign dvTmp5 (eAdd (eV dvChildBase) (eLoad (eV dvTmpD))),
    hAssign dvTmp6 (eLoad (eAdd (eV dvTmpD) (eC 1))),
    hAssign dvTmp7 (eLoad (eAdd (eV dvTmpD) (eC 2))),
    hEmitEqBlockOp libEqE]
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun n wm' =>
    n ≤ cpLen ∧ wm' dvJBnd = cpLen ∧ wm' dvJ = cpLen - n ∧
    wm' dvNewOpPtr = dstOpPtr + 7 * (cpLen - n) ∧
    wm' dvHeap = hpCur + 4 * (cpLen - n) ∧
    SymOpsMem wm' dstOpPtr hpCur (hpCur + 4 * (cpLen - n)) ((cps.take (cpLen - n)).map mkOp) ∧
    (∀ x, 32 ≤ x → x ∉ flatCopyClobs →
      (x < dstOpPtr ∨ dstOpPtr + 7 * (cpLen - n) ≤ x) →
      (x < hpCur ∨ hpCur + 4 * (cpLen - n) ≤ x) → wm' x = wm x)
  have hfr : ∀ n w1 w2, (∀ x, 32 ≤ x → w1 x = w2 x) → Inv n w1 → Inv n w2 := by
    intro _ _ _ heq ⟨hn, hb, hj, hop, hhp, hs, hk⟩
    exact ⟨hn, (heq _ (by decide)).symm.trans hb, (heq _ (by decide)).symm.trans hj,
      (heq _ (by decide)).symm.trans hop, (heq _ (by decide)).symm.trans hhp,
      symOpsMem_frame hs (fun x _ _ => (heq x (by omega)).symm)
        (fun x _ _ => (heq x (by omega)).symm),
      fun x hx hnt hrO hrH => (heq x hx).symm.trans (hk x hx hnt hrO hrH)⟩
  have hinit : ∀ w2, (∀ x, 32 ≤ x → w2 x =
      Function.update (Function.update wm dvJ 0) dvJBnd cpLen x) → Inv (cpLen - 0) w2 := by
    intro w2 h2
    refine ⟨Nat.sub_le _ _, ?_, ?_, ?_, ?_, ?_, fun x hx hnt _ _ => ?_⟩
    · rw [h2 _ (by decide), Function.update_self]
    · rw [h2 _ (by decide), Function.update_of_ne (by decide), Function.update_self]; omega
    · rw [h2 _ (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        hOP]; omega
    · rw [h2 _ (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        hHp]; omega
    · rw [Nat.sub_zero, Nat.sub_self, List.take_zero, List.map_nil]; exact symOpsMem_nil _ _ _ _
    · rw [h2 x hx, Function.update_of_ne (ep_ne_of_not_mem (by decide) hnt),
        Function.update_of_ne (ep_ne_of_not_mem (by decide) hnt)]
  have hlo : ∀ n wm', Inv n wm' → wm' dvJBnd = cpLen ∧ wm' dvJ = cpLen - n ∧
      (0 < n → wm' dvJ < cpLen) := fun _ _ ⟨_, hb, hj, _⟩ => ⟨hb, hj, fun _ => by omega⟩
  have hstep : ∀ n wm' om' rem', 0 < n → Inv n wm' → (∀ a, wm' a < 2 ^ w) →
      flatCopyStepCost w libEqE ≤ rem' →
      ∃ wm1 om1 rem1,
        evalMemStmt w R A u Dc body wm' om' rem' = some (wm1, om1, rem1) ∧
        rem' - flatCopyStepCost w libEqE ≤ rem1 ∧
        wm1 dvJ = wm' dvJ ∧ wm1 dvJBnd = wm' dvJBnd ∧
        Inv (n - 1) (Function.update wm1 dvJ (wm' dvJ + 1)) := by
    intro n wm' om' rem' hn_pos ⟨hn_le, hwb, hwj, hwop, hwhp, hsym, hkeep⟩ hwm' hrem'
    dsimp only [flatCopyStepCost] at hrem'
    let q := cpLen - n
    have hq : q < cpLen := by omega
    have hq_c : q < cps.length := hlen ▸ hq
    obtain ⟨hcp_lo, hcp_hi⟩ := h32_cp (by omega)
    have hcp_d := hCpDisj (by omega)
    let r := cps[q]'hq_c
    have hwr := hWire r (List.getElem_mem hq_c)
    obtain ⟨cm0, cm1, cm2⟩ := hCpMem ⟨q, hq⟩
    have hcp_eq : ∀ d < 3, wm' (cpPtr + 3 * q + d) = wm (cpPtr + 3 * q + d) := fun d _ =>
      hkeep _ (by omega) (ep_not_mem_300 (by decide) (by omega))
        (Or.inl (by omega)) (Or.inl (by omega))
    have hcp' : wm' dvCopPtr = cpPtr := (hkeep _ (by decide) (by decide)
      (Or.inl (by dsimp [dvCopPtr]; omega)) (Or.inl (by dsimp [dvCopPtr]; omega))).trans hCP
    have hcb' : wm' dvChildBase = childBase := (hkeep _ (by decide) (by decide)
      (Or.inl (by dsimp [dvChildBase]; omega)) (Or.inl (by dsimp [dvChildBase]; omega))).trans hCB
    obtain ⟨w1, r1, e1, hr1, hw1, v1, f1⟩ := ep_a_add_mul
      (R := R) (A := A) (u := u) (Dc := Dc) (om := om') hw dvTmpD dvCopPtr dvJ 3
      rem' (by decide) (by decide) (by decide) hwm' hcp' hwj (by omega) (by omega)
    have h1_m0 : w1 (cpPtr + 3 * q) = r.1 :=
      (f1 _ (by omega) (by dsimp [dvTmpD]; omega)).trans ((hcp_eq 0 (by decide)).trans cm0)
    have h1_cb : w1 dvChildBase = childBase := (f1 _ (by decide) (by decide)).trans hcb'
    obtain ⟨w2, r2, e2, hr2, hw2, v2, f2⟩ := hDoAssign (dst := dvTmp5)
      (e := eAdd (eV dvChildBase) (eLoad (eV dvTmpD)))
      (R := R) (A := A) (u := u) (Dc := Dc) (om := om') (rem := r1) (by omega)
      (by decide) (ep_vi (by omega) (by decide)) hw1
      ⟨trivial, ⟨trivial, cpPtr + 3 * q, ep_ev_var v1, by omega⟩⟩
      (evalHExpr_add (ep_ev_var h1_cb) (by rw [← h1_m0]; exact evalHExpr_load (ep_ev_var v1))
        hwr.1) (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hr2
    have h2_d : w2 dvTmpD = cpPtr + 3 * q := (f2 _ (by decide) (by decide)).trans v1
    obtain ⟨w3, r3, e3, hr3, hw3, v3, f3⟩ := ep_a_load_add
      (R := R) (A := A) (u := u) (Dc := Dc) (om := om') hw dvTmp6 dvTmpD 1 r2
      (by decide) hw2 h2_d (by omega) (by omega)
      ((f2 _ (by omega) (by dsimp [dvTmp5]; omega)).trans
        ((f1 _ (by omega) (by dsimp [dvTmpD]; omega)).trans
          ((hcp_eq 1 (by decide)).trans cm1))) (by omega)
    obtain ⟨w4, r4, e4, hr4, hw4, v4, f4⟩ := ep_a_load_add
      (R := R) (A := A) (u := u) (Dc := Dc) (om := om') hw dvTmp7 dvTmpD 2 r3
      (by decide) hw3 ((f3 _ (by decide) (by decide)).trans h2_d) (by omega) (by omega)
      ((f3 _ (by omega) (by dsimp [dvTmp6]; omega)).trans
        ((f2 _ (by omega) (by dsimp [dvTmp5]; omega)).trans
          ((f1 _ (by omega) (by dsimp [dvTmpD]; omega)).trans
            ((hcp_eq 2 (by decide)).trans cm2)))) (by omega)
    have hk4 : ∀ x, 32 ≤ x → x ∉ [dvTmpD, dvTmp5, dvTmp6, dvTmp7] → w4 x = wm' x :=
      fun x hx hnt =>
        (f4 x hx (ep_ne_of_not_mem (by decide) hnt)).trans
          ((f3 x hx (ep_ne_of_not_mem (by decide) hnt)).trans
            ((f2 x hx (ep_ne_of_not_mem (by decide) hnt)).trans
              (f1 x hx (ep_ne_of_not_mem (by decide) hnt))))
    obtain ⟨w5, r5, e5, hr5, h5_op, h5_hp, h5_sym, f5⟩ :=
      evalMemStmt_hEmitEqBlockOp
      (R := R) (A := A) (u := u) (Dc := Dc)
      (om := om') (rem := r4) hw libEqE libEq (childBase + r.1) r.2.1 r.2.2
        (dstOpPtr + 7 * q) hpCur (hpCur + 4 * q) hdEq hvEq (by omega) (by omega)
        (by omega) (by omega) (Or.inl (by omega)) (by omega) hw4
        ((f4 _ (by decide) (by decide)).trans ((f3 _ (by decide) (by decide)).trans v2))
        ((f4 _ (by decide) (by decide)).trans v3) v4
        ((hk4 _ (by decide) (by decide)).trans hwop)
        ((hk4 _ (by decide) (by decide)).trans hwhp)
        (fun w' hk => hLibEq w' fun x hx hnt hrO hrH =>
          (hk x hx (ep_ne_of_not_mem (by decide) hnt)
            (by rcases hrO with h | h <;> omega) (by rcases hrH with h | h <;> omega)).trans
            ((hk4 x hx (ep_not_mem_sub (by decide) hnt)).trans
              (hkeep x hx hnt (by rcases hrO with h | h <;> omega)
                (by rcases hrH with h | h <;> omega))))
        (by omega)
    let bClobs : List ℕ := [dvTmpD, dvTmp5, dvTmp6, dvTmp7] ++ emitEqBlockClobbers
    have hk5 : ∀ x, 32 ≤ x → x ∉ bClobs →
        (x < dstOpPtr + 7 * q ∨ dstOpPtr + 7 * q + 7 ≤ x) →
        (x < hpCur + 4 * q ∨ hpCur + 4 * q + 4 ≤ x) → w5 x = wm' x :=
      fun x hx hnt hrO hrH =>
        (f5 x hx (ep_not_mem_sub (by decide) hnt) hrO hrH).trans
          (hk4 x hx (ep_not_mem_sub (by decide) hnt))
    have h5_j : w5 dvJ = wm' dvJ := hk5 _ (by decide) (by decide)
      (Or.inl (by dsimp [dvJ]; omega)) (Or.inl (by dsimp [dvJ]; omega))
    have h5_jb : w5 dvJBnd = wm' dvJBnd := hk5 _ (by decide) (by decide)
      (Or.inl (by dsimp [dvJBnd]; omega)) (Or.inl (by dsimp [dvJBnd]; omega))
    have hq1 : cpLen - (n - 1) = q + 1 := by dsimp only [q]; omega
    have hplen : ((cps.take q).map mkOp).length = q := by
      rw [List.length_map, List.length_take_of_le hq_c.le]
    have hprev5 : SymOpsMem w5 dstOpPtr hpCur (hpCur + 4 * (q + 1)) ((cps.take q).map mkOp) :=
      symOpsMem_mono le_rfl (by omega)
        (symOpsMem_frame hsym
          (fun x _ hx2 => hk5 x (by omega) (ep_not_mem_300 (by decide) (by omega))
            (Or.inl (by rw [hplen] at hx2; omega)) (Or.inl (by rw [hplen] at hx2; omega)))
          (fun x _ hx2 => hk5 x (by omega) (ep_not_mem_300 (by decide) (by omega))
            (Or.inr (by omega)) (Or.inl hx2)))
    have hsym5 : SymOpsMem w5 dstOpPtr hpCur (hpCur + 4 * (q + 1))
        ((cps.take (q + 1)).map mkOp) := by
      rw [ep_take_succ cps hq_c, List.map_append, List.map_singleton]
      refine symOpsMem_append_eq hprev5 ?_
      rw [hplen, show hpCur + 4 * (q + 1) = hpCur + 4 * q + 4 by omega]
      exact ep_symOpsMem_singleton h5_sym
    refine ⟨w5, om', r5, ep_seq hw hwm' e1 (ep_seq hw hw1 e2 (ep_seq hw hw2 e3
      (ep_seq hw hw3 e4 e5))), by dsimp only [flatCopyStepCost]; omega, h5_j, h5_jb,
      by omega, ?_, ?_, ?_, ?_, ?_, fun x hx hnt hrO hrH => ?_⟩
    · rw [Function.update_of_ne (by decide), h5_jb, hwb]
    · rw [Function.update_self, hwj, hq1]
    · rw [Function.update_of_ne (by decide), h5_op, hq1]; omega
    · rw [Function.update_of_ne (by decide), h5_hp, hq1]; omega
    · rw [hq1]
      exact symOpsMem_frame hsym5
        (fun x _ _ => Function.update_of_ne (by dsimp [dvJ]; omega) _ _)
        (fun x _ _ => Function.update_of_ne (by dsimp [dvJ]; omega) _ _)
    · rw [hq1] at hrO hrH
      rw [Function.update_of_ne (ep_ne_of_not_mem (by decide) hnt)]
      exact (hk5 x hx (ep_not_mem_sub (by decide) hnt)
        (by rcases hrO with h | h <;> omega) (by rcases hrH with h | h <;> omega)).trans
        (hkeep x hx hnt (by rcases hrO with h | h <;> omega) (by rcases hrH with h | h <;> omega))
  obtain ⟨wm', om', rem', hev, hrem', hI0⟩ := evalMemStmt_hForRange_run (by omega) dvJ dvJBnd
    (by dsimp [dvJ]; omega) (by dsimp [dvJBnd]; omega) (by decide) (eC 0) (eV dvCopLen) body
    (flatCopyStepCost w libEqE) (by decide) (by decide) trivial (ep_vi (by omega) (by decide))
    wm om rem 0 cpLen hwm trivial (evalHExpr_const (by omega))
    (fun w1 h1 => ⟨trivial, ep_ev_var ((h1 _ (by decide) (by decide)).trans hCL)⟩)
    (Nat.zero_le _) (by omega) Inv hfr hinit hlo hstep
    (by dsimp only [hExprCost]; rw [Nat.sub_zero]; omega)
  have hom : om' = om := evalMemStmt_hForRange_om_eq (by omega) (by
    dsimp only [body, mSeqList]
    simp only [MemStmt.NoStoreOut, Bool.and_eq_true, hAssign_noStoreOut,
      hEmitEqBlockOp_noStoreOut, and_self]) hev
  rw [hom] at hev
  dsimp only [hExprCost] at hrem'; rw [Nat.sub_zero] at hrem'
  rcases hI0 with ⟨_, _, _, hop, hhp, hs, hk⟩
  rw [Nat.sub_zero] at hop hhp hs hk
  rw [show cps.take cpLen = cps by rw [← hlen, List.take_length]] at hs
  exact ⟨wm', rem', hev, by omega, hop, hhp, symOpsMem_mono hLoHp le_rfl hs, hk⟩

lemma list_take_finRange_flatMap_succ {m : ℕ} {α : Type*} (f : Fin m → List α)
    {q : ℕ} (hq : q < m) :
    ((List.finRange m).take (q + 1)).flatMap f =
      ((List.finRange m).take q).flatMap f ++ f ⟨q, hq⟩ := by
  have hlen : q < (List.finRange m).length := by simp [hq]
  rw [ep_take_succ (List.finRange m) hlen, List.flatMap_append]
  simp

/-! ##### `hFlatPass2` -/

def hFlatPass2 (libEqE : HExpr) : MemStmt :=
  hForRange dvI dvIBnd (eC 0) (eV dvChCnt) (mSeqList [
    hAssign dvAux1 (eAdd (eV dvChArrPtr) (eMul (eV dvI) (eC 3))),
    hAssign dvChildV (eLoad (eV dvAux1)),
    hAssign dvCopPtr (eLoad (eAdd (eV dvAux1) (eC 1))),
    hAssign dvCopLen (eLoad (eAdd (eV dvAux1) (eC 2))),
    hAssign dvAux2 (eAdd (eV dvP0) (eMul (eV dvChildV) (eC 4))),
    hAssign dvChildBase (eAdd (eV dvTmpC) (eV dvHidSum)),
    hFlatCopyLoop libEqE,
    hAssign dvOpPtr (eLoad (eAdd (eV dvAux2) (eC 2))),
    hAssign dvOpCnt (eLoad (eAdd (eV dvAux2) (eC 3))),
    hAssign dvWireOff (eV dvChildBase),
    hIfZero (eV dvOpCnt) .nop hCloneOpsRange,
    hAssign dvHidSum (eAdd (eV dvHidSum)
      (eAdd (eLoad (eV dvAux2)) (eLoad (eAdd (eV dvAux2) (eC 1)))))
  ])

lemma hFlatPass2_allSlotsLt (w : ℕ) (libEqE : HExpr) (h32 : 32 ≤ 2 ^ w)
    (h260 : 260 ≤ 2 ^ w) (hd : libEqE.depth ≤ 31) (hv : libEqE.VarsIn 32 (2 ^ w)) :
    (hFlatPass2 libEqE).AllSlotsLt (2 ^ w) := by
  dsimp only [hFlatPass2]
  refine hForRange_allSlotsLt w dvI dvIBnd _ _ _ h32 (by dsimp [dvI]; omega)
    (by dsimp [dvIBnd]; omega) (by decide) (by decide) trivial (ep_vi h260 (by decide)) ?_
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact ep_assign_slt h32 h260 (by decide) (by decide) (by decide)
    | exact hFlatCopyLoop_allSlotsLt w libEqE h32 h260 hd hv
    | exact hIfZero_allSlotsLt w _ .nop hCloneOpsRange h32 (by decide)
        (ep_vi h260 (by decide)) trivial (hCloneOpsRange_allSlotsLt w h32 h260)

lemma hFlatPass2_maxConst {Bnd : ℕ} (libEqE : HExpr)
    (h8 : 8 ≤ Bnd) (hl : libEqE.maxConst < Bnd) :
    (hFlatPass2 libEqE).maxConst < Bnd := by
  have h1 := hFlatCopyLoop_maxConst libEqE h8 hl
  have h2 := hCloneOpsRange_maxConst (Bnd := Bnd) h8
  dsimp only [hFlatPass2]
  simp only [hForRange_maxConst, mSeqList, MemStmt.maxConst, hAssign_maxConst, hIfZero_maxConst,
    HExpr.maxConst, max_lt_iff]
  repeat' (first | constructor | omega)

lemma hFlatPass2_noStoreOut (libEqE : HExpr) :
    (hFlatPass2 libEqE).NoStoreOut = true := by
  dsimp only [hFlatPass2]
  refine hForRange_noStoreOut _ _ _ _ ?_
  simp only [mSeqList, MemStmt.NoStoreOut, Bool.and_eq_true, hAssign_noStoreOut,
    hFlatCopyLoop_noStoreOut, true_and, and_true]
  exact hIfZero_noStoreOut _ rfl hCloneOpsRange_noStoreOut

def flatPass2Clobs : List ℕ :=
  [dvI, dvIBnd, dvAux1, dvChildV, dvCopPtr, dvCopLen, dvAux2, dvChildBase, dvOpPtr, dvOpCnt,
    dvWireOff, dvHidSum] ++ flatCopyClobs ++ cloneOpsRangeClobbers

def flatPass2StepCost (maxArgs w : ℕ) (libEqE : HExpr) (cpLen childOpsLen : ℕ) : ℕ :=
  (220 * w + 2300) + cpLen * (flatCopyStepCost w libEqE + 200) +
    childOpsLen * (cloneOpStepCost maxArgs w + 200)

private def epPass2PreClobs : List ℕ :=
  [dvAux1, dvChildV, dvCopPtr, dvCopLen, dvAux2, dvChildBase]

private lemma ep_pass2_pre6 {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    {chArrPtr srcOpsPtr q vIdx cpPtr cpLen base0 hid rem : ℕ}
    (hwm : ∀ x, wm x < 2 ^ w) (hca300 : 300 ≤ chArrPtr) (hca_w : chArrPtr + 3 * q + 2 < 2 ^ w)
    (hsrc_w : srcOpsPtr + 4 * vIdx < 2 ^ w) (hcb_w : base0 + hid < 2 ^ w)
    (hCA : wm dvChArrPtr = chArrPtr) (hI : wm dvI = q) (hP0 : wm dvP0 = srcOpsPtr)
    (hTC : wm dvTmpC = base0) (hHS : wm dvHidSum = hid)
    (hm0 : wm (chArrPtr + 3 * q) = vIdx) (hm1 : wm (chArrPtr + 3 * q + 1) = cpPtr)
    (hm2 : wm (chArrPtr + 3 * q + 2) = cpLen) (hrem : 132 * w + 888 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mSeqList [
        hAssign dvAux1 (eAdd (eV dvChArrPtr) (eMul (eV dvI) (eC 3))),
        hAssign dvChildV (eLoad (eV dvAux1)),
        hAssign dvCopPtr (eLoad (eAdd (eV dvAux1) (eC 1))),
        hAssign dvCopLen (eLoad (eAdd (eV dvAux1) (eC 2))),
        hAssign dvAux2 (eAdd (eV dvP0) (eMul (eV dvChildV) (eC 4))),
        hAssign dvChildBase (eAdd (eV dvTmpC) (eV dvHidSum))]) wm om rem =
        some (wm', om, rem') ∧
      rem - (132 * w + 888) ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧
      wm' dvCopPtr = cpPtr ∧ wm' dvCopLen = cpLen ∧
      wm' dvAux2 = srcOpsPtr + 4 * vIdx ∧ wm' dvChildBase = base0 + hid ∧
      (∀ x, 32 ≤ x → x ∉ epPass2PreClobs → wm' x = wm x) := by
  obtain ⟨w1, r1, e1, hr1, hw1, v1, f1⟩ := ep_a_add_mul
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvAux1 dvChArrPtr dvI 3 rem
    (by decide) (by decide) (by decide) hwm hCA hI (by omega) (by omega)
  obtain ⟨w2, r2, e2, hr2, hw2, v2, f2⟩ := ep_a_load_v
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvChildV dvAux1 r1
    (by decide) hw1 v1 (by omega)
    ((f1 _ (by omega) (by dsimp [dvAux1]; omega)).trans hm0) (by omega)
  have h2_a1 : w2 dvAux1 = chArrPtr + 3 * q := (f2 _ (by decide) (by decide)).trans v1
  obtain ⟨w3, r3, e3, hr3, hw3, v3, f3⟩ := ep_a_load_add
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvCopPtr dvAux1 1 r2
    (by decide) hw2 h2_a1 (by omega) (by omega)
    ((f2 _ (by omega) (by dsimp [dvChildV]; omega)).trans
      ((f1 _ (by omega) (by dsimp [dvAux1]; omega)).trans hm1)) (by omega)
  obtain ⟨w4, r4, e4, hr4, hw4, v4, f4⟩ := ep_a_load_add
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvCopLen dvAux1 2 r3
    (by decide) hw3 ((f3 _ (by decide) (by decide)).trans h2_a1) (by omega) (by omega)
    ((f3 _ (by omega) (by dsimp [dvCopPtr]; omega)).trans
      ((f2 _ (by omega) (by dsimp [dvChildV]; omega)).trans
        ((f1 _ (by omega) (by dsimp [dvAux1]; omega)).trans hm2))) (by omega)
  have hk4 : ∀ x, 32 ≤ x → x ∉ [dvAux1, dvChildV, dvCopPtr, dvCopLen] → w4 x = wm x :=
    fun x hx hnt =>
      (f4 x hx (ep_ne_of_not_mem (by decide) hnt)).trans
        ((f3 x hx (ep_ne_of_not_mem (by decide) hnt)).trans
          ((f2 x hx (ep_ne_of_not_mem (by decide) hnt)).trans
            (f1 x hx (ep_ne_of_not_mem (by decide) hnt))))
  obtain ⟨w5, r5, e5, hr5, hw5, v5, f5⟩ := ep_a_add_mul
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvAux2 dvP0 dvChildV 4 r4
    (by decide) (by decide) (by decide) hw4 ((hk4 _ (by decide) (by decide)).trans hP0)
    ((f4 _ (by decide) (by decide)).trans ((f3 _ (by decide) (by decide)).trans v2))
    hsrc_w (by omega)
  obtain ⟨w6, r6, e6, hr6, hw6, v6, f6⟩ := ep_a_add_v
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvChildBase dvTmpC dvHidSum r5
    (by decide) (by decide) hw5
    ((f5 _ (by decide) (by decide)).trans ((hk4 _ (by decide) (by decide)).trans hTC))
    ((f5 _ (by decide) (by decide)).trans ((hk4 _ (by decide) (by decide)).trans hHS))
    hcb_w (by omega)
  refine ⟨w6, r6, ep_seq hw hwm e1 (ep_seq hw hw1 e2 (ep_seq hw hw2 e3
      (ep_seq hw hw3 e4 (ep_seq hw hw4 e5 e6)))), by omega, hw6,
    (f6 _ (by decide) (by decide)).trans ((f5 _ (by decide) (by decide)).trans
      ((f4 _ (by decide) (by decide)).trans v3)),
    (f6 _ (by decide) (by decide)).trans ((f5 _ (by decide) (by decide)).trans v4),
    (f6 _ (by decide) (by decide)).trans v5, v6, fun x hx hnt =>
      (f6 x hx (ep_ne_of_not_mem (by decide) hnt)).trans
        ((f5 x hx (ep_ne_of_not_mem (by decide) hnt)).trans
          (hk4 x hx (ep_not_mem_sub (by decide) hnt)))⟩

private lemma ep_wire_of_wf {p : SymbolicTermProg} (hwf : p.WellFormed)
    (htrie : p.trie = []) {off w : ℕ} (hlt : off + (p.numIn + p.numHid) < 2 ^ w) :
    ∀ op ∈ p.ops, ∀ j : Fin op.argsLen,
      (match op with
       | .repeatBlock _ _ _ as => (as[j.val]'(by simpa [SymOp.argsLen] using j.isLt)).1 + off
       | .s1Repeat _ _ _ _ _ => 0) < 2 ^ w := by
  intro op hop j
  have ho := hwf.2.2 op hop
  cases op with
  | s1Repeat _ _ _ _ _ =>
    rw [htrie] at ho; exact False.elim (Nat.not_lt_zero _ ho.1)
  | repeatBlock _ _ _ as =>
    have hj : j.val < as.length := by simpa [SymOp.argsLen] using j.isLt
    have ha := (ho.2.2 (as[j.val]'hj) (List.getElem_mem hj)).1
    dsimp only; omega

private def epPass2BodyClobs : List ℕ :=
  [dvAux1, dvChildV, dvCopPtr, dvCopLen, dvAux2, dvChildBase, dvOpPtr, dvOpCnt,
    dvWireOff, dvHidSum] ++ flatCopyClobs ++ cloneOpsRangeClobbers

private lemma ep_pass2_cost_split (w maxArgs : ℕ) (libEqE : HExpr) (nCp nOp : ℕ) :
    (132 * w + 888) + (160 + nCp * (flatCopyStepCost w libEqE + 174)) + 140 + 140 + 50 +
      (70 * w + 450 + nOp * (cloneOpStepCost maxArgs w + 200)) + 300 ≤
    flatPass2StepCost maxArgs w libEqE nCp nOp := by
  dsimp only [flatPass2StepCost]
  have hcp : nCp * (flatCopyStepCost w libEqE + 174) ≤
      nCp * (flatCopyStepCost w libEqE + 200) := Nat.mul_le_mul_left _ (by omega)
  omega

private lemma ep_pass2_iter {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    (libEqE : HExpr) (libEq : ℕ)
    (srcOpsPtr chArrPtr q nCh numV vIdx cpPtr vIn vHid vOpsP
      base0 hid curOp hpLo srcHpHi baseOpPtr hp0 curHp maxArgs rem : ℕ)
    (cps : List (ℕ × ℕ × ℕ)) (cOps : List SymOp)
    (hdEq : libEqE.depth ≤ 31) (hvEq : libEqE.VarsIn 32 (2 ^ w))
    (hArgs : ∀ op ∈ cOps, op.argsLen ≤ maxArgs)
    (h32_lo : 300 ≤ hpLo) (hLoSrc : hpLo ≤ srcHpHi) (hSrcBase : srcHpHi ≤ baseOpPtr)
    (h32_src : 300 ≤ srcOpsPtr) (hSrcEnd : srcOpsPtr + 4 * numV ≤ baseOpPtr)
    (hBaseCur : baseOpPtr ≤ curOp)
    (hOpEnd : curOp + 7 * cps.length + 7 * cOps.length ≤ hp0)
    (hHp0Cur : hp0 ≤ curHp)
    (hHpEnd : curHp + 4 * cps.length + 2 * (cOps.map (·.argsLen)).sum < 2 ^ w)
    (hq : q < nCh) (hvIdx : vIdx < numV)
    (hca_lo : hpLo ≤ chArrPtr) (hca_hi : chArrPtr + 3 * nCh ≤ srcHpHi)
    (hcb_end : base0 + hid + (vIn + vHid) < 2 ^ w)
    (hWireCp : ∀ r ∈ cps, base0 + hid + r.1 < 2 ^ w ∧ r.2.1 < 2 ^ w ∧ r.2.2 < 2 ^ w)
    (hWireOp : ∀ op ∈ cOps, ∀ j : Fin op.argsLen,
      (match op with
       | .repeatBlock _ _ _ as =>
         (as[j.val]'(by simpa [SymOp.argsLen] using j.isLt)).1 + (base0 + hid)
       | .s1Repeat _ _ _ _ _ => 0) < 2 ^ w)
    (hwm : ∀ a, wm a < 2 ^ w)
    (hP0 : wm dvP0 = srcOpsPtr) (hCA : wm dvChArrPtr = chArrPtr) (hI : wm dvI = q)
    (hTC : wm dvTmpC = base0) (hHS : wm dvHidSum = hid)
    (hOP : wm dvNewOpPtr = curOp) (hHp : wm dvHeap = curHp)
    (hcm0 : wm (chArrPtr + 3 * q) = vIdx) (hcm1 : wm (chArrPtr + 3 * q + 1) = cpPtr)
    (hcm2 : wm (chArrPtr + 3 * q + 2) = cps.length)
    (hcp_mem : 0 < cps.length → hpLo ≤ cpPtr ∧ cpPtr + 3 * cps.length ≤ srcHpHi ∧
      ∀ j : Fin cps.length,
        wm (cpPtr + 3 * j.val) = (cps[j.val]'j.isLt).1 ∧
        wm (cpPtr + 3 * j.val + 1) = (cps[j.val]'j.isLt).2.1 ∧
        wm (cpPtr + 3 * j.val + 2) = (cps[j.val]'j.isLt).2.2)
    (ho0 : wm (srcOpsPtr + 4 * vIdx) = vIn) (ho1 : wm (srcOpsPtr + 4 * vIdx + 1) = vHid)
    (ho2 : wm (srcOpsPtr + 4 * vIdx + 2) = vOpsP)
    (ho3 : wm (srcOpsPtr + 4 * vIdx + 3) = cOps.length)
    (ho_lo : hpLo ≤ vOpsP) (ho_hi : vOpsP + 7 * cOps.length ≤ srcHpHi)
    (ho_sym : SymOpsMem wm vOpsP hpLo srcHpHi cOps)
    (hLibEq : ∀ w', (∀ x, 32 ≤ x → x ∉ flatPass2Clobs →
        (x < baseOpPtr ∨ hp0 ≤ x) → (x < curHp ∨ 2 ^ w ≤ x) → w' x = wm x) →
      libEqE.LoadsGe 32 w R A Dc w' ∧ evalHExpr w R A Dc w' libEqE = some libEq)
    (hrem : flatPass2StepCost maxArgs w libEqE cps.length cOps.length ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mSeqList (
        [hAssign dvAux1 (eAdd (eV dvChArrPtr) (eMul (eV dvI) (eC 3))),
         hAssign dvChildV (eLoad (eV dvAux1)),
         hAssign dvCopPtr (eLoad (eAdd (eV dvAux1) (eC 1))),
         hAssign dvCopLen (eLoad (eAdd (eV dvAux1) (eC 2))),
         hAssign dvAux2 (eAdd (eV dvP0) (eMul (eV dvChildV) (eC 4))),
         hAssign dvChildBase (eAdd (eV dvTmpC) (eV dvHidSum))] ++
        [hFlatCopyLoop libEqE,
         hAssign dvOpPtr (eLoad (eAdd (eV dvAux2) (eC 2))),
         hAssign dvOpCnt (eLoad (eAdd (eV dvAux2) (eC 3))),
         hAssign dvWireOff (eV dvChildBase),
         hIfZero (eV dvOpCnt) .nop hCloneOpsRange,
         hAssign dvHidSum (eAdd (eV dvHidSum)
           (eAdd (eLoad (eV dvAux2)) (eLoad (eAdd (eV dvAux2) (eC 1)))))])) wm om rem =
        some (wm', om, rem') ∧
      rem - flatPass2StepCost maxArgs w libEqE cps.length cOps.length ≤ rem' ∧
      wm' dvNewOpPtr = curOp + 7 * cps.length + 7 * cOps.length ∧
      wm' dvHidSum = hid + (vIn + vHid) ∧
      curHp + 4 * cps.length ≤ wm' dvHeap ∧
      wm' dvHeap ≤ curHp + 4 * cps.length + 2 * (cOps.map (·.argsLen)).sum ∧
      SymOpsMem wm' curOp hp0 (wm' dvHeap)
        (cps.map (fun r => eqBlockOp libEq (base0 + hid + r.1) r.2.1 r.2.2) ++
          cOps.map (shiftSymOp (base0 + hid) 0)) ∧
      (∀ x, 32 ≤ x → x ∉ epPass2BodyClobs →
        (x < curOp ∨ curOp + 7 * cps.length + 7 * cOps.length ≤ x) →
        (x < curHp ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  have hcs := ep_pass2_cost_split w maxArgs libEqE cps.length cOps.length
  have hR0 := ep_assoc7 (le_trans hcs hrem)
  have h300_base : 300 ≤ baseOpPtr := le_trans h32_lo (le_trans hLoSrc hSrcBase)
  have h300_op : 300 ≤ curOp := le_trans h300_base hBaseCur
  have h300_hp0 : 300 ≤ hp0 := le_trans h300_op (ep_le_add_l (ep_le_add_l hOpEnd))
  have h300_hp : 300 ≤ curHp := le_trans h300_hp0 hHp0Cur
  have hbase_hp : baseOpPtr ≤ curHp :=
    le_trans hBaseCur (le_trans (ep_le_add_l (ep_le_add_l hOpEnd)) hHp0Cur)
  have hbase_w : baseOpPtr < 2 ^ w :=
    lt_of_le_of_lt hbase_hp (ep_lt_add_l (ep_lt_add_l hHpEnd))
  obtain ⟨w1, r1, e1, hr1, hw1, h1_cp, h1_cl, h1_a2, h1_cb, f1⟩ :=
    ep_pass2_pre6 (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem) hw hwm
      (le_trans h32_lo hca_lo) (by omega) (by omega) (by omega)
      hCA hI hP0 hTC hHS hcm0 hcm1 hcm2 (ep_le_add_l hR0)
  have hR1 := ep_rem_step hR0 hr1
  have h1_low : ∀ x, 300 ≤ x → x < baseOpPtr → w1 x = wm x := fun x hx1 _ =>
    f1 x (ep_32_of_300 hx1) (ep_not_mem_300 (by decide) hx1)
  obtain ⟨w2, r2, e2, hr2, h2_op, h2_hp, h2_sym, f2⟩ :=
    evalMemStmt_hFlatCopyLoop (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r1)
      hw libEqE libEq cpPtr cps.length (base0 + hid) curOp hp0 curHp cps rfl hdEq hvEq
      h300_hp0 h300_op hHp0Cur (by omega)
      (fun hp => le_trans (hcp_mem hp).2.1 (le_trans hSrcBase hBaseCur))
      (fun hp => ⟨le_trans h32_lo (hcp_mem hp).1,
        lt_of_le_of_lt (le_trans (hcp_mem hp).2.1 hSrcBase) hbase_w⟩)
      (by omega) (by omega) hWireCp
      (fun j => by
        obtain ⟨ha, hb, hjm⟩ := hcp_mem (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)
        have ha3 := le_trans h32_lo ha
        have hbb := le_trans hb hSrcBase
        exact ⟨(h1_low _ (le_trans ha3 (Nat.le_add_right _ _))
            (ep_idx_lt j.isLt (by decide : 0 < 3) hbb)).trans (hjm j).1,
          (h1_low _ (le_trans ha3 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
            (ep_idx_lt j.isLt (by decide : 1 < 3) hbb)).trans (hjm j).2.1,
          (h1_low _ (le_trans ha3 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
            (ep_idx_lt j.isLt (by decide : 2 < 3) hbb)).trans (hjm j).2.2⟩)
      hw1 h1_cp h1_cl h1_cb
      ((f1 _ (by decide) (by decide)).trans hOP)
      ((f1 _ (by decide) (by decide)).trans hHp)
      (fun w' hk => hLibEq w' fun x hx hnt hrO hrH =>
        (hk x hx (ep_not_mem_sub (by decide) hnt)
          (by rcases hrO with h | h <;> omega)
          (by rcases hrH with h | h <;> omega)).trans
          (f1 x hx (ep_not_mem_sub (by decide) hnt)))
      (ep_le_add_l hR1)
  have hR2 := ep_rem_step hR1 hr2
  have hw2 := (evalMemStmt_props w R A u Dc (by omega) r1 _ w1 om w2 om r2 e2 hw1).2
  have h2_low : ∀ x, 300 ≤ x → x < baseOpPtr → w2 x = wm x := fun x hx1 hx2 =>
    (f2 x (ep_32_of_300 hx1) (ep_not_mem_300 (by decide) hx1)
      (Or.inl (lt_of_lt_of_le hx2 hBaseCur))
      (Or.inl (lt_of_lt_of_le hx2 (by omega)))).trans (h1_low x hx1 hx2)
  have h2_a2 : w2 dvAux2 = srcOpsPtr + 4 * vIdx :=
    (f2 _ (by decide) (by decide) (Or.inl (ep_lt_300 (by decide) h300_op))
      (Or.inl (ep_lt_300 (by decide) h300_hp))).trans h1_a2
  have h2_cb : w2 dvChildBase = base0 + hid :=
    (f2 _ (by decide) (by decide) (Or.inl (ep_lt_300 (by decide) h300_op))
      (Or.inl (ep_lt_300 (by decide) h300_hp))).trans h1_cb
  have hvr300 : 300 ≤ srcOpsPtr + 4 * vIdx := le_trans h32_src (Nat.le_add_right _ _)
  have hvr2_300 : 300 ≤ srcOpsPtr + 4 * vIdx + 2 := le_trans hvr300 (Nat.le_add_right _ _)
  have hvr3_300 : 300 ≤ srcOpsPtr + 4 * vIdx + 3 := le_trans hvr300 (Nat.le_add_right _ _)
  have hvr2_b : srcOpsPtr + 4 * vIdx + 2 < baseOpPtr :=
    ep_idx_lt hvIdx (by decide : 2 < 4) hSrcEnd
  have hvr3_b : srcOpsPtr + 4 * vIdx + 3 < baseOpPtr :=
    ep_idx_lt hvIdx (by decide : 3 < 4) hSrcEnd
  obtain ⟨w3, r3, e3, hr3, hw3, v3, f3⟩ := ep_a_load_add
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvOpPtr dvAux2 2 r2
    (by decide) hw2 h2_a2 (ep_32_of_300 hvr300) (lt_trans hvr2_b hbase_w)
    ((h2_low _ hvr2_300 hvr2_b).trans ho2) (ep_le_add_l hR2)
  have hR3 := ep_rem_step hR2 hr3
  obtain ⟨w4, r4, e4, hr4, hw4, v4, f4⟩ := ep_a_load_add
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvOpCnt dvAux2 3 r3
    (by decide) hw3 ((f3 _ (by decide) (by decide)).trans h2_a2)
    (ep_32_of_300 hvr300) (lt_trans hvr3_b hbase_w)
    ((f3 _ (ep_32_of_300 hvr3_300) (ep_ne_300 (by decide) hvr3_300).symm).trans
      ((h2_low _ hvr3_300 hvr3_b).trans ho3)) (ep_le_add_l hR3)
  have hR4 := ep_rem_step hR3 hr4
  obtain ⟨w5, r5, e5, hr5, hw5, v5, f5⟩ := ep_a_var
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvWireOff dvChildBase r4
    (by decide) hw4 ((f4 _ (by decide) (by decide)).trans
      ((f3 _ (by decide) (by decide)).trans h2_cb)) (ep_le_add_l hR4)
  have hR5 := ep_rem_step hR4 hr5
  have hk52 : ∀ x, 32 ≤ x → x ∉ [dvOpPtr, dvOpCnt, dvWireOff] → w5 x = w2 x :=
    fun x hx hnt => (f5 x hx (ep_ne_of_not_mem (by decide) hnt)).trans
      ((f4 x hx (ep_ne_of_not_mem (by decide) hnt)).trans
        (f3 x hx (ep_ne_of_not_mem (by decide) hnt)))
  have h5_low : ∀ x, 300 ≤ x → x < baseOpPtr → w5 x = wm x := fun x hx1 hx2 =>
    (hk52 x (ep_32_of_300 hx1) (ep_not_mem_300 (by decide) hx1)).trans (h2_low x hx1 hx2)
  obtain ⟨w6, r6, e6, hr6, hw6, h6_op, h6_lo, h6_hi, h6_sym, f6⟩ :=
    ep_if_clone (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r5)
      hw vOpsP srcHpHi (curOp + 7 * cps.length) (base0 + hid)
      hpLo (curHp + 4 * cps.length) maxArgs cOps hArgs
      (le_trans (le_trans hSrcBase hBaseCur) (Nat.le_add_right _ _))
      (le_trans (le_trans hOpEnd hHp0Cur) (Nat.le_add_right _ _))
      (fun _ => ⟨ho_lo, ho_hi, symOpsMem_frame ho_sym
        (fun x hx1 hx2 => h5_low x (le_trans (le_trans h32_lo ho_lo) hx1)
          (lt_of_lt_of_le (lt_of_lt_of_le hx2 ho_hi) hSrcBase))
        (fun x hx1 hx2 => h5_low x (le_trans h32_lo hx1) (lt_of_lt_of_le hx2 hSrcBase))⟩)
      hWireOp hHpEnd hw5
      ((f5 _ (by decide) (by decide)).trans ((f4 _ (by decide) (by decide)).trans v3))
      ((f5 _ (by decide) (by decide)).trans v4)
      ((hk52 _ (by decide) (by decide)).trans h2_op) v5
      ((hk52 _ (by decide) (by decide)).trans h2_hp) h32_lo (ep_le_add_l hR5)
  have hR6 := ep_rem_step hR5 hr6
  have h300_op2 : 300 ≤ curOp + 7 * cps.length := le_trans h300_op (Nat.le_add_right _ _)
  have h300_hp2 : 300 ≤ curHp + 4 * cps.length := le_trans h300_hp (Nat.le_add_right _ _)
  have h6_a2 : w6 dvAux2 = srcOpsPtr + 4 * vIdx :=
    (f6 _ (by decide) (by decide) (Or.inl (ep_lt_300 (by decide) h300_op2))
      (Or.inl (ep_lt_300 (by decide) h300_hp2))).trans
      ((hk52 _ (by decide) (by decide)).trans h2_a2)
  have h6_hs : w6 dvHidSum = hid :=
    (f6 _ (by decide) (by decide) (Or.inl (ep_lt_300 (by decide) h300_op2))
      (Or.inl (ep_lt_300 (by decide) h300_hp2))).trans
      ((hk52 _ (by decide) (by decide)).trans
        ((f2 _ (by decide) (by decide) (Or.inl (ep_lt_300 (by decide) h300_op))
          (Or.inl (ep_lt_300 (by decide) h300_hp))).trans
          ((f1 _ (by decide) (by decide)).trans hHS)))
  have h6_low : ∀ x, 300 ≤ x → x < baseOpPtr → w6 x = wm x := fun x hx1 hx2 =>
    (f6 x (ep_32_of_300 hx1) (ep_not_mem_300 (by decide) hx1)
      (Or.inl (lt_of_lt_of_le hx2 (le_trans hBaseCur (Nat.le_add_right _ _))))
      (Or.inl (lt_of_lt_of_le hx2 (by omega)))).trans (h5_low x hx1 hx2)
  have h6_m0 : w6 (srcOpsPtr + 4 * vIdx) = vIn :=
    (h6_low _ hvr300 (by omega)).trans ho0
  have h6_m1 : w6 (srcOpsPtr + 4 * vIdx + 1) = vHid :=
    (h6_low _ (le_trans hvr300 (Nat.le_add_right _ _)) (by omega)).trans ho1
  have hea1 : evalHExpr w R A Dc w6 (eAdd (eV dvAux2) (eC 1)) =
      some (srcOpsPtr + 4 * vIdx + 1) := ep_ev_add_c h6_a2 (by omega)
  have hel0 : evalHExpr w R A Dc w6 (eLoad (eV dvAux2)) = some vIn := by
    rw [← h6_m0]; exact evalHExpr_load (ep_ev_var h6_a2)
  have hel1 : evalHExpr w R A Dc w6 (eLoad (eAdd (eV dvAux2) (eC 1))) = some vHid := by
    rw [← h6_m1]; exact evalHExpr_load hea1
  have hev7 : evalHExpr w R A Dc w6
      (eAdd (eV dvHidSum) (eAdd (eLoad (eV dvAux2)) (eLoad (eAdd (eV dvAux2) (eC 1))))) =
      some (hid + (vIn + vHid)) :=
    evalHExpr_add (ep_ev_var h6_hs) (evalHExpr_add hel0 hel1 (by omega)) (by omega)
  obtain ⟨w7, r7, e7, hr7, _, v7, f7⟩ := hDoAssign (dst := dvHidSum)
    (e := eAdd (eV dvHidSum) (eAdd (eLoad (eV dvAux2)) (eLoad (eAdd (eV dvAux2) (eC 1)))))
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r6)
    (by omega) (by decide) (ep_vi (le_trans (by decide) (ep_512 hw)) (by decide)) hw6
    ⟨trivial, ⟨⟨trivial, _, ep_ev_var h6_a2, ep_32_of_300 hvr300⟩,
      ⟨⟨trivial, trivial⟩, _, hea1, ep_32_of_300 (le_trans hvr300 (Nat.le_add_right _ _))⟩⟩⟩
    hev7 (by dsimp only [hExprCost]; exact le_trans (by decide) hR6)
  dsimp only [hExprCost] at hr7
  have hr7' : r6 - 300 ≤ r7 := le_trans (Nat.sub_le_sub_left (by decide) r6) hr7
  have hev_tail : evalMemStmt w R A u Dc (mSeqList [
      hFlatCopyLoop libEqE,
      hAssign dvOpPtr (eLoad (eAdd (eV dvAux2) (eC 2))),
      hAssign dvOpCnt (eLoad (eAdd (eV dvAux2) (eC 3))),
      hAssign dvWireOff (eV dvChildBase),
      hIfZero (eV dvOpCnt) .nop hCloneOpsRange,
      hAssign dvHidSum (eAdd (eV dvHidSum)
        (eAdd (eLoad (eV dvAux2)) (eLoad (eAdd (eV dvAux2) (eC 1)))))]) w1 om r1 =
      some (w7, om, r7) :=
    ep_seq hw hw1 e2 (ep_seq hw hw2 e3 (ep_seq hw hw3 e4
      (ep_seq hw hw4 e5 (ep_seq hw hw5 e6 e7))))
  have hev_all := ep_mSeq_app hw (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hwm e1 hev_tail
  have h7_hp : w7 dvHeap = w6 dvHeap := f7 _ (by decide) (by decide)
  have h7_op : w7 dvNewOpPtr = curOp + 7 * cps.length + 7 * cOps.length :=
    (f7 _ (by decide) (by decide)).trans h6_op
  have hsym_cp7 : SymOpsMem w7 curOp hp0 (w7 dvHeap)
      (cps.map fun r => eqBlockOp libEq (base0 + hid + r.1) r.2.1 r.2.2) :=
    symOpsMem_mono le_rfl (by rw [h7_hp]; exact h6_lo)
      (symOpsMem_frame h2_sym
        (fun x hx1 hx2 => by
          rw [List.length_map] at hx2
          have hx3 := le_trans h300_op hx1
          exact (f7 x (ep_32_of_300 hx3) (ep_ne_300 (by decide) hx3).symm).trans
            ((f6 x (ep_32_of_300 hx3) (ep_not_mem_300 (by decide) hx3)
              (Or.inl hx2) (Or.inl (by omega))).trans
              (hk52 x (ep_32_of_300 hx3) (ep_not_mem_300 (by decide) hx3))))
        (fun x hx1 hx2 => by
          have hx3 := le_trans h300_hp0 hx1
          exact (f7 x (ep_32_of_300 hx3) (ep_ne_300 (by decide) hx3).symm).trans
            ((f6 x (ep_32_of_300 hx3) (ep_not_mem_300 (by decide) hx3)
              (Or.inr (le_trans hOpEnd hx1)) (Or.inl hx2)).trans
              (hk52 x (ep_32_of_300 hx3) (ep_not_mem_300 (by decide) hx3)))))
  have hsym_ch7 : SymOpsMem w7 (curOp + 7 * cps.length) hp0 (w7 dvHeap)
      (cOps.map (shiftSymOp (base0 + hid) 0)) := by
    rw [h7_hp]
    exact symOpsMem_mono (le_trans hHp0Cur (Nat.le_add_right _ _)) le_rfl
      (symOpsMem_frame h6_sym
        (fun x hx1 _ =>
          have hx3 := le_trans h300_op2 hx1
          f7 x (ep_32_of_300 hx3) (ep_ne_300 (by decide) hx3).symm)
        (fun x hx1 _ =>
          have hx3 := le_trans h300_hp2 hx1
          f7 x (ep_32_of_300 hx3) (ep_ne_300 (by decide) hx3).symm))
  refine ⟨w7, r7, hev_all, ep_sub7 hcs hr1 hr2 hr3 hr4 hr5 hr6 hr7', h7_op, v7,
    h7_hp ▸ h6_lo, h7_hp ▸ h6_hi,
    symOpsMem_append_eq hsym_cp7 (by rw [List.length_map]; exact hsym_ch7),
    fun x hx hnt hrO hrH => ?_⟩
  rw [h7_hp] at hrH
  exact (f7 x hx (ep_ne_of_not_mem (by decide) hnt)).trans
    ((f6 x hx (ep_not_mem_sub (by decide) hnt)
      (by rcases hrO with h | h <;> omega) (by rcases hrH with h | h <;> omega)).trans
      ((hk52 x hx (ep_not_mem_sub (by decide) hnt)).trans
        ((f2 x hx (ep_not_mem_sub (by decide) hnt)
          (by rcases hrO with h | h <;> omega) (by rcases hrH with h | h <;> omega)).trans
          (f1 x hx (ep_not_mem_sub (by decide) hnt)))))

private lemma ep_flatPass2_fresh {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (libEqE : HExpr) (libEq : ℕ)
    {sh sh' : FGShape} {D : LocalData sh sh'} {S : CanonSlots sh} {S' : CanonSlots sh'}
    {lib : List TermCircuit} {F : sh.Factors} (C : CanonSymFactors S F lib)
    (St : FlatStep D S S' lib libEq) (vOut : sh'.Pos)
    (numV : ℕ) (oldCV : Fin numV ≃ sh.Pos)
    (srcOpsPtr chArrPtr baseOpPtr hpLo srcHpHi hp0 maxArgs base0 : ℕ)
    (hdEq : libEqE.depth ≤ 31) (hvEq : libEqE.VarsIn 32 (2 ^ w))
    (hArgs : ∀ i : Fin (St.children vOut).length,
      ∀ op ∈ (C.p ((St.children vOut)[i]'i.isLt).1).ops, op.argsLen ≤ maxArgs)
    (h32_lo : 300 ≤ hpLo) (hLoSrcHp : hpLo ≤ srcHpHi) (hSrcHpBase : srcHpHi ≤ baseOpPtr)
    (h32_src : 300 ≤ srcOpsPtr) (hSrcEnd : srcOpsPtr + 4 * numV ≤ baseOpPtr)
    {wm om : ℕ → ℕ}
    (hOpsArr : OpsArrMem wm srcOpsPtr numV oldCV C hpLo srcHpHi)
    (hChPos : 0 < (St.children vOut).length →
      hpLo ≤ chArrPtr ∧ chArrPtr + 3 * (St.children vOut).length ≤ srcHpHi)
    (hChMem : ∀ i : Fin (St.children vOut).length,
      let c := chArrPtr + 3 * i.val
      let cp := St.copies vOut i
      wm c = (oldCV.symm ((St.children vOut)[i]'i.isLt).1).val ∧
      (0 < cp.length → hpLo ≤ wm (c + 1) ∧ wm (c + 1) + 3 * cp.length ≤ srcHpHi ∧
        ∀ j : Fin cp.length,
          let r := cp[j.val]'j.isLt
          let p := wm (c + 1) + 3 * j.val
          wm p = r.1 ∧ wm (p + 1) = r.2.1 ∧ wm (p + 2) = r.2.2) ∧
      wm (c + 2) = cp.length)
    (hBase0 : S'.nBits vOut + St.τ vOut + (St.pK vOut).numHid = base0)
    (hWires : base0 + ∑ i : Fin (St.children vOut).length,
      ((C.p ((St.children vOut)[i]'i.isLt).1).numIn +
        (C.p ((St.children vOut)[i]'i.isLt).1).numHid) < 2 ^ w)
    (hCh_w : (St.children vOut).length < 2 ^ w)
    (hBaseHp : baseOpPtr + 7 * (((List.finRange (St.children vOut).length).flatMap fun i =>
      (St.copies vOut i).map
        (fun r => eqBlockOp libEq (base0 + finPrefixOff (fun k : Fin (St.children vOut).length =>
          (C.p ((St.children vOut)[k]'k.isLt).1).numIn +
          (C.p ((St.children vOut)[k]'k.isLt).1).numHid) i + r.1) r.2.1 r.2.2) ++
      (C.p ((St.children vOut)[i]'i.isLt).1).ops.map
        (shiftSymOp (base0 + finPrefixOff (fun k : Fin (St.children vOut).length =>
          (C.p ((St.children vOut)[k]'k.isLt).1).numIn +
          (C.p ((St.children vOut)[k]'k.isLt).1).numHid) i) 0))).length ≤ hp0)
    (hHpEnd : hp0 + 2 * ((((List.finRange (St.children vOut).length).flatMap fun i =>
      (St.copies vOut i).map
        (fun r => eqBlockOp libEq (base0 + finPrefixOff (fun k : Fin (St.children vOut).length =>
          (C.p ((St.children vOut)[k]'k.isLt).1).numIn +
          (C.p ((St.children vOut)[k]'k.isLt).1).numHid) i + r.1) r.2.1 r.2.2) ++
      (C.p ((St.children vOut)[i]'i.isLt).1).ops.map
        (shiftSymOp (base0 + finPrefixOff (fun k : Fin (St.children vOut).length =>
          (C.p ((St.children vOut)[k]'k.isLt).1).numIn +
          (C.p ((St.children vOut)[k]'k.isLt).1).numHid) i) 0))).map (·.argsLen)).sum < 2 ^ w)
    (hwm : ∀ a, wm a < 2 ^ w)
    (hP0 : wm dvP0 = srcOpsPtr) (hCA : wm dvChArrPtr = chArrPtr)
    (hCC : wm dvChCnt = (St.children vOut).length) (hTC : wm dvTmpC = base0)
    (hHS : wm dvHidSum = 0) (hOP : wm dvNewOpPtr = baseOpPtr) (hHp : wm dvHeap = hp0)
    (hLibEq : ∀ wm', (∀ x, 32 ≤ x → x ∉ flatPass2Clobs →
        (x < baseOpPtr ∨ hp0 ≤ x) → (x < hp0 ∨ 2 ^ w ≤ x) → wm' x = wm x) →
      libEqE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' libEqE = some libEq)
    {rem : ℕ} (hrem : 160 + (∑ i : Fin (St.children vOut).length,
      (flatPass2StepCost maxArgs w libEqE (St.copies vOut i).length
        (C.p ((St.children vOut)[i]'i.isLt).1).ops.length + 174)) ≤ rem) :
    let ch := St.children vOut
    let nCh := ch.length
    let childTot : Fin nCh → ℕ := fun i =>
      (C.p ((ch[i]'i.isLt).1)).numIn + (C.p ((ch[i]'i.isLt).1)).numHid
    let subOps : List SymOp := (List.finRange nCh).flatMap fun i =>
      (St.copies vOut i).map
        (fun r => eqBlockOp libEq (base0 + finPrefixOff childTot i + r.1) r.2.1 r.2.2) ++
      (C.p ((ch[i]'i.isLt).1)).ops.map (shiftSymOp (base0 + finPrefixOff childTot i) 0)
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hFlatPass2 libEqE) wm om rem = some (wm', om, rem') ∧
      rem - (160 + ∑ i : Fin nCh, (flatPass2StepCost maxArgs w libEqE (St.copies vOut i).length
        (C.p ((ch[i]'i.isLt).1)).ops.length + 174)) ≤ rem' ∧
      wm' dvNewOpPtr = baseOpPtr + 7 * subOps.length ∧
      wm' dvHidSum = ∑ i : Fin nCh, childTot i ∧
      hp0 ≤ wm' dvHeap ∧ wm' dvHeap ≤ hp0 + 2 * (subOps.map (·.argsLen)).sum ∧
      SymOpsMem wm' baseOpPtr hp0 (wm' dvHeap) subOps ∧
      (∀ x, 32 ≤ x → x ∉ flatPass2Clobs →
        (x < baseOpPtr ∨ baseOpPtr + 7 * subOps.length ≤ x) →
        (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro ch nCh childTot subOps
  have h512 := ep_512 hw
  let item : Fin nCh → List SymOp := fun i =>
    (St.copies vOut i).map
      (fun r => eqBlockOp libEq (base0 + finPrefixOff childTot i + r.1) r.2.1 r.2.2) ++
    (C.p ((ch[i]'i.isLt).1)).ops.map (shiftSymOp (base0 + finPrefixOff childTot i) 0)
  let prefOps : ℕ → List SymOp := fun q => ((List.finRange nCh).take q).flatMap item
  have hpref_le_len : ∀ q, (prefOps q).length ≤ subOps.length := fun q => by
    have h : List.finRange nCh = (List.finRange nCh).take q ++ (List.finRange nCh).drop q :=
      (List.take_append_drop q _).symm
    change (prefOps q).length ≤ ((List.finRange nCh).flatMap item).length
    conv_rhs => rw [h, List.flatMap_append, List.length_append]
    exact Nat.le_add_right _ _
  have hpref_le_args : ∀ q, ((prefOps q).map (·.argsLen)).sum ≤ (subOps.map (·.argsLen)).sum :=
    fun q => by
      have h : List.finRange nCh = (List.finRange nCh).take q ++ (List.finRange nCh).drop q :=
        (List.take_append_drop q _).symm
      change _ ≤ (((List.finRange nCh).flatMap item).map (·.argsLen)).sum
      conv_rhs => rw [h, List.flatMap_append, List.map_append, List.sum_append]
      exact Nat.le_add_right _ _
  let preL : List MemStmt := [
    hAssign dvAux1 (eAdd (eV dvChArrPtr) (eMul (eV dvI) (eC 3))),
    hAssign dvChildV (eLoad (eV dvAux1)),
    hAssign dvCopPtr (eLoad (eAdd (eV dvAux1) (eC 1))),
    hAssign dvCopLen (eLoad (eAdd (eV dvAux1) (eC 2))),
    hAssign dvAux2 (eAdd (eV dvP0) (eMul (eV dvChildV) (eC 4))),
    hAssign dvChildBase (eAdd (eV dvTmpC) (eV dvHidSum))]
  let body := mSeqList (preL ++ [
    hFlatCopyLoop libEqE,
    hAssign dvOpPtr (eLoad (eAdd (eV dvAux2) (eC 2))),
    hAssign dvOpCnt (eLoad (eAdd (eV dvAux2) (eC 3))),
    hAssign dvWireOff (eV dvChildBase),
    hIfZero (eV dvOpCnt) .nop hCloneOpsRange,
    hAssign dvHidSum (eAdd (eV dvHidSum)
      (eAdd (eLoad (eV dvAux2)) (eLoad (eAdd (eV dvAux2) (eC 1)))))])
  let stepC : ℕ → ℕ := fun q =>
    if hq : q < nCh then
      flatPass2StepCost maxArgs w libEqE (St.copies vOut ⟨q, hq⟩).length
        (C.p ((ch[q]'hq).1)).ops.length
    else 0
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun n wm' =>
    n ≤ nCh ∧ wm' dvIBnd = nCh ∧ wm' dvI = nCh - n ∧
    wm' dvNewOpPtr = baseOpPtr + 7 * (prefOps (nCh - n)).length ∧
    wm' dvHidSum = finPrefixTake childTot (nCh - n) ∧
    hp0 ≤ wm' dvHeap ∧ wm' dvHeap ≤ hp0 + 2 * ((prefOps (nCh - n)).map (·.argsLen)).sum ∧
    SymOpsMem wm' baseOpPtr hp0 (wm' dvHeap) (prefOps (nCh - n)) ∧
    (∀ x, 32 ≤ x → x ∉ flatPass2Clobs →
      (x < baseOpPtr ∨ baseOpPtr + 7 * (prefOps (nCh - n)).length ≤ x) →
      (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x)
  have hfr : ∀ n w1 w2, (∀ x, 32 ≤ x → w1 x = w2 x) → Inv n w1 → Inv n w2 := by
    intro _ w1 w2 heq ⟨hn, hb, hi, hop, hhs, hlo, hhi, hs, hk⟩
    have hhp : w2 dvHeap = w1 dvHeap := (heq _ (by decide)).symm
    refine ⟨hn, (heq _ (by decide)).symm.trans hb, (heq _ (by decide)).symm.trans hi,
      (heq _ (by decide)).symm.trans hop, (heq _ (by decide)).symm.trans hhs,
      hhp ▸ hlo, hhp ▸ hhi, ?_,
      fun x hx hnt hrO hrH => (heq x hx).symm.trans (hk x hx hnt hrO (hhp ▸ hrH))⟩
    rw [hhp]
    exact symOpsMem_frame hs (fun x _ _ => (heq x (by omega)).symm)
      (fun x _ _ => (heq x (by omega)).symm)
  have hinit : ∀ w2, (∀ x, 32 ≤ x → w2 x =
      Function.update (Function.update wm dvI 0) dvIBnd nCh x) → Inv (nCh - 0) w2 := by
    intro w2 h2
    have hhp2 : w2 dvHeap = hp0 := by
      rw [h2 _ (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), hHp]
    refine ⟨Nat.sub_le _ _, ?_, ?_, ?_, ?_, hhp2 ▸ le_rfl, by simp [hhp2, prefOps], ?_,
      fun x hx hnt _ _ => ?_⟩
    · rw [h2 _ (by decide), Function.update_self]
    · rw [h2 _ (by decide), Function.update_of_ne (by decide), Function.update_self]; omega
    · rw [h2 _ (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        hOP]; simp [prefOps]
    · rw [h2 _ (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        hHS, Nat.sub_zero, Nat.sub_self, finPrefixTake_zero]
    · simp only [Nat.sub_zero, Nat.sub_self, prefOps, List.take_zero, List.flatMap_nil]
      exact symOpsMem_nil _ _ _ _
    · rw [h2 x hx, Function.update_of_ne (ep_ne_of_not_mem (by decide) hnt),
        Function.update_of_ne (ep_ne_of_not_mem (by decide) hnt)]
  have hlo : ∀ n wm', Inv n wm' → wm' dvIBnd = nCh ∧ wm' dvI = nCh - n ∧
      (0 < n → wm' dvI < nCh) := fun _ _ ⟨_, hb, hi, _⟩ => ⟨hb, hi, fun _ => by omega⟩
  have hstep : ∀ n wm' om' rem', 0 < n → n ≤ nCh - 0 → Inv n wm' → (∀ a, wm' a < 2 ^ w) →
      stepC (nCh - n) ≤ rem' →
      ∃ wm1 om1 rem1,
        evalMemStmt w R A u Dc body wm' om' rem' = some (wm1, om1, rem1) ∧
        rem' - stepC (nCh - n) ≤ rem1 ∧
        wm1 dvI = wm' dvI ∧ wm1 dvIBnd = wm' dvIBnd ∧
        Inv (n - 1) (Function.update wm1 dvI (wm' dvI + 1)) := by
    intro n wm' om' rem' hn_pos _ ⟨hn_le, hwb, hwi, hwop, hwhs, hhp_lo, hhp_hi, hsym, hkeep⟩
      hwm' hrem'
    let q := nCh - n
    have hq : q < nCh := by omega
    change wm' dvI = q at hwi
    change wm' dvNewOpPtr = baseOpPtr + 7 * (prefOps q).length at hwop
    change wm' dvHidSum = finPrefixTake childTot q at hwhs
    change wm' dvHeap ≤ hp0 + 2 * ((prefOps q).map (·.argsLen)).sum at hhp_hi
    let iF : Fin nCh := ⟨q, hq⟩
    let v := (ch[q]'hq).1
    let vIdx := oldCV.symm v
    have hv_eq : oldCV vIdx = v := oldCV.apply_symm_apply v
    let cps := St.copies vOut iF
    let cOps := (C.p v).ops
    have hsc_eq : stepC (nCh - n) =
        flatPass2StepCost maxArgs w libEqE cps.length cOps.length := dif_pos hq
    rw [hsc_eq] at hrem' ⊢
    change ∀ x, 32 ≤ x → x ∉ flatPass2Clobs →
      (x < baseOpPtr ∨ baseOpPtr + 7 * (prefOps q).length ≤ x) →
      (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x at hkeep
    obtain ⟨hca_lo, hca_hi⟩ := hChPos (Nat.lt_of_le_of_lt (Nat.zero_le _) hq)
    change chArrPtr + 3 * nCh ≤ srcHpHi at hca_hi
    obtain ⟨hcm0, hcm1, hcm2⟩ := hChMem iF
    have hops_v := hOpsArr vIdx
    dsimp only at hops_v
    rw [hv_eq] at hops_v
    rcases hops_v with ⟨ho0, ho1, ho2_lo, ho2_hi, ho_sym, ho3⟩
    have hpref_eq : prefOps (q + 1) = prefOps q ++ item iF :=
      list_take_finRange_flatMap_succ item hq
    have hitem_len : (item iF).length = cps.length + cOps.length := by
      simp [item, cps, cOps, v, iF]
    have hitem_args : ((item iF).map (·.argsLen)).sum =
        2 * cps.length + (cOps.map (·.argsLen)).sum := by
      dsimp only [item]
      rw [List.map_append, List.sum_append, List.map_map, List.map_map]
      congr 1
      · exact ep_sum_map_const cps 2
      · congr 1; exact List.map_congr_left fun op _ => shiftSymOp_argsLen _ 0 op
    have hplen1 : (prefOps (q + 1)).length = (prefOps q).length + cps.length + cOps.length := by
      rw [hpref_eq, List.length_append, hitem_len, Nat.add_assoc]
    have hpargs1 : ((prefOps (q + 1)).map (·.argsLen)).sum =
        ((prefOps q).map (·.argsLen)).sum + 2 * cps.length + (cOps.map (·.argsLen)).sum := by
      rw [hpref_eq, List.map_append, List.sum_append, hitem_args, Nat.add_assoc]
    have hlen_bd : (prefOps (q + 1)).length ≤ subOps.length := hpref_le_len (q + 1)
    have hargs_bd : ((prefOps (q + 1)).map (·.argsLen)).sum ≤ (subOps.map (·.argsLen)).sum :=
      hpref_le_args (q + 1)
    have hBaseHp' : baseOpPtr + 7 * subOps.length ≤ hp0 := hBaseHp
    have hHpEnd' : hp0 + 2 * (subOps.map (·.argsLen)).sum < 2 ^ w := hHpEnd
    have hft_succ := finPrefixTake_succ childTot hq
    have hft_le := ep_finPrefixTake_le childTot (q + 1)
    have hft_off : finPrefixTake childTot q = finPrefixOff childTot iF :=
      ep_finPrefixTake_eq_off childTot iF
    have hct_eq : childTot iF = (C.p v).numIn + (C.p v).numHid := rfl
    have hft_succ' : finPrefixTake childTot (q + 1) =
        finPrefixTake childTot q + ((C.p v).numIn + (C.p v).numHid) := hft_succ
    have hWires' : base0 + ∑ i : Fin nCh, childTot i < 2 ^ w := hWires
    have hcb_end : base0 + finPrefixTake childTot q + ((C.p v).numIn + (C.p v).numHid) < 2 ^ w :=
      lt_of_le_of_lt (by rw [Nat.add_assoc, ← hft_succ']; exact Nat.add_le_add_left hft_le _)
        hWires'
    let curOp := baseOpPtr + 7 * (prefOps q).length
    let curHp := wm' dvHeap
    let cpPtr := wm (chArrPtr + 3 * q + 1)
    let vOpsP := wm (srcOpsPtr + 4 * vIdx.val + 2)
    have hvIdx_lt : vIdx.val < numV := vIdx.isLt
    have h300_base : 300 ≤ baseOpPtr := le_trans h32_lo (le_trans hLoSrcHp hSrcHpBase)
    have h300_op : 300 ≤ curOp := le_trans h300_base (Nat.le_add_right _ _)
    have h300_hp0 : 300 ≤ hp0 := le_trans h300_base (ep_le_add_l hBaseHp')
    have h300_hp : 300 ≤ curHp := le_trans h300_hp0 hhp_lo
    have hOpEnd : curOp + 7 * cps.length + 7 * cOps.length ≤ hp0 := by
      have : curOp + 7 * cps.length + 7 * cOps.length =
          baseOpPtr + 7 * (prefOps (q + 1)).length := by
        dsimp only [curOp]; rw [hplen1]; ring
      rw [this]; exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 7 hlen_bd) _) hBaseHp'
    have hHpStep : curHp + 4 * cps.length + 2 * (cOps.map (·.argsLen)).sum < 2 ^ w := by
      have h1 : curHp + 4 * cps.length + 2 * (cOps.map (·.argsLen)).sum ≤
          hp0 + 2 * ((prefOps (q + 1)).map (·.argsLen)).sum := by
        have hle : curHp ≤ hp0 + 2 * ((prefOps q).map (·.argsLen)).sum := hhp_hi
        have heq : hp0 + 2 * ((prefOps (q + 1)).map (·.argsLen)).sum =
            hp0 + 2 * ((prefOps q).map (·.argsLen)).sum + 4 * cps.length +
              2 * (cOps.map (·.argsLen)).sum := by rw [hpargs1]; ring
        rw [heq]
        exact Nat.add_le_add_right (Nat.add_le_add_right hle _) _
      exact lt_of_le_of_lt (le_trans h1
        (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hargs_bd) _)) hHpEnd'
    have hlow : ∀ x, 300 ≤ x → x < baseOpPtr → wm' x = wm x := fun x hx1 hx2 =>
      hkeep x (ep_32_of_300 hx1) (ep_not_mem_300 (by decide) hx1) (Or.inl hx2)
        (Or.inl (lt_of_lt_of_le hx2 (ep_le_add_l hBaseHp')))
    have hreg : ∀ s, 32 ≤ s → s < 300 → s ∉ flatPass2Clobs → wm' s = wm s :=
      fun s hs1 hs2 hnt => hkeep s hs1 hnt (Or.inl (ep_lt_300 hs2 h300_base))
        (Or.inl (ep_lt_300 hs2 h300_hp0))
    have hca_b : chArrPtr + 3 * nCh ≤ baseOpPtr := le_trans hca_hi hSrcHpBase
    have hca300 : 300 ≤ chArrPtr := le_trans h32_lo hca_lo
    have hcm1' : 0 < cps.length → hpLo ≤ cpPtr ∧ cpPtr + 3 * cps.length ≤ srcHpHi ∧
        ∀ j : Fin cps.length,
          wm (cpPtr + 3 * j.val) = (cps[j.val]'j.isLt).1 ∧
          wm (cpPtr + 3 * j.val + 1) = (cps[j.val]'j.isLt).2.1 ∧
          wm (cpPtr + 3 * j.val + 2) = (cps[j.val]'j.isLt).2.2 := hcm1
    have hWireCp : ∀ r ∈ cps, base0 + finPrefixTake childTot q + r.1 < 2 ^ w ∧
        r.2.1 < 2 ^ w ∧ r.2.2 < 2 ^ w := by
      intro r hr
      have hbd : r.1 + r.2.2 ≤ S.nBits v ∧ r.2.1 + r.2.2 ≤ S'.nBits vOut + St.τ vOut :=
        St.copies_bd vOut iF r hr
      have hni : (C.p v).numIn = S.nBits v := C.numIn v
      have hb0_lt : S'.nBits vOut + St.τ vOut < 2 ^ w :=
        lt_of_le_of_lt (ep_le_add_l hBase0.le) (ep_lt_add_l hWires')
      have hr2_lt : r.2.1 + r.2.2 < 2 ^ w := lt_of_le_of_lt hbd.2 hb0_lt
      have hr1_le : r.1 ≤ (C.p v).numIn + (C.p v).numHid :=
        le_trans (ep_le_add_l (hni ▸ hbd.1)) (Nat.le_add_right _ _)
      exact ⟨lt_of_le_of_lt (Nat.add_le_add_left hr1_le _) hcb_end,
        ep_lt_add_l hr2_lt, ep_lt_add_r hr2_lt⟩
    obtain ⟨w7, r7, hev_all, hr7, h7_op, h7_hs, h7_lo, h7_hi, hsym_it, hk7⟩ :=
      ep_pass2_iter (R := R) (A := A) (u := u) (Dc := Dc) (om := om') hw libEqE libEq
        srcOpsPtr chArrPtr q nCh numV vIdx.val cpPtr (C.p v).numIn (C.p v).numHid vOpsP
        base0 (finPrefixTake childTot q) curOp hpLo srcHpHi baseOpPtr hp0 curHp maxArgs rem'
        cps cOps hdEq hvEq (hArgs iF) h32_lo hLoSrcHp hSrcHpBase h32_src hSrcEnd
        (Nat.le_add_right _ _) hOpEnd hhp_lo hHpStep hq hvIdx_lt hca_lo hca_hi hcb_end
        hWireCp (ep_wire_of_wf (C.wf v) (C.trie_eq v) hcb_end) hwm'
        ((hreg _ (by decide) (by decide) (by decide)).trans hP0)
        ((hreg _ (by decide) (by decide) (by decide)).trans hCA) hwi
        ((hreg _ (by decide) (by decide) (by decide)).trans hTC) hwhs hwop rfl
        ((hlow _ (le_trans hca300 (Nat.le_add_right _ _))
          (ep_idx_lt hq (by decide : 0 < 3) hca_b)).trans hcm0)
        (hlow _ (le_trans hca300 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
          (ep_idx_lt hq (by decide : 1 < 3) hca_b))
        ((hlow _ (le_trans hca300 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
          (ep_idx_lt hq (by decide : 2 < 3) hca_b)).trans hcm2)
        (fun hp => by
          obtain ⟨ha, hb, hjm⟩ := hcm1' hp
          have ha3 := le_trans h32_lo ha
          have hbb := le_trans hb hSrcHpBase
          exact ⟨ha, hb, fun j =>
            ⟨(hlow _ (le_trans ha3 (Nat.le_add_right _ _))
                (ep_idx_lt j.isLt (by decide : 0 < 3) hbb)).trans (hjm j).1,
              (hlow _ (le_trans ha3 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
                (ep_idx_lt j.isLt (by decide : 1 < 3) hbb)).trans (hjm j).2.1,
              (hlow _ (le_trans ha3 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
                (ep_idx_lt j.isLt (by decide : 2 < 3) hbb)).trans (hjm j).2.2⟩⟩)
        ((hlow _ (le_trans h32_src (Nat.le_add_right _ _))
          (ep_idx_lt hvIdx_lt (by decide : 0 < 4) hSrcEnd)).trans ho0)
        ((hlow _ (le_trans h32_src (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
          (ep_idx_lt hvIdx_lt (by decide : 1 < 4) hSrcEnd)).trans ho1)
        (hlow _ (le_trans h32_src (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
          (ep_idx_lt hvIdx_lt (by decide : 2 < 4) hSrcEnd))
        ((hlow _ (le_trans h32_src (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
          (ep_idx_lt hvIdx_lt (by decide : 3 < 4) hSrcEnd)).trans ho3)
        ho2_lo ho2_hi
        (symOpsMem_frame ho_sym
          (fun x hx1 hx2 => hlow x (le_trans (le_trans h32_lo ho2_lo) hx1)
            (lt_of_lt_of_le (lt_of_lt_of_le hx2 ho2_hi) hSrcHpBase))
          (fun x hx1 hx2 => hlow x (le_trans h32_lo hx1) (lt_of_lt_of_le hx2 hSrcHpBase)))
        (fun w' hk => hLibEq w' fun x hx hnt hrO hrH =>
          (hk x hx hnt hrO
            (hrH.imp (fun h => lt_of_lt_of_le h hhp_lo) id)).trans
            (hkeep x hx hnt
              (hrO.imp id (fun h => le_trans (ep_le_add_l (ep_le_add_l hOpEnd)) h))
              (hrH.imp id (fun h => le_trans
                (Nat.le_of_lt (ep_lt_add_l (ep_lt_add_l hHpStep))) h))))
        hrem'
    have h7_i : w7 dvI = wm' dvI := hk7 _ (by decide) (by decide)
      (Or.inl (ep_lt_300 (by decide) h300_op)) (Or.inl (ep_lt_300 (by decide) h300_hp))
    have h7_ib : w7 dvIBnd = wm' dvIBnd := hk7 _ (by decide) (by decide)
      (Or.inl (ep_lt_300 (by decide) h300_op)) (Or.inl (ep_lt_300 (by decide) h300_hp))
    have hcur_le7 : curHp ≤ w7 dvHeap := ep_le_add_l h7_lo
    have hsym_prev7 : SymOpsMem w7 baseOpPtr hp0 (w7 dvHeap) (prefOps q) :=
      symOpsMem_mono le_rfl hcur_le7
        (symOpsMem_frame hsym
          (fun x hx1 hx2 =>
            have hx3 := le_trans h300_base hx1
            hk7 x (ep_32_of_300 hx3) (ep_not_mem_300 (by decide) hx3) (Or.inl hx2)
              (Or.inl (lt_of_lt_of_le hx2 (le_trans (ep_le_add_l (ep_le_add_l hOpEnd)) hhp_lo))))
          (fun x hx1 hx2 =>
            have hx3 := le_trans h300_hp0 hx1
            hk7 x (ep_32_of_300 hx3) (ep_not_mem_300 (by decide) hx3)
              (Or.inr (le_trans hOpEnd hx1)) (Or.inl hx2)))
    have hsym_item7 : SymOpsMem w7 curOp hp0 (w7 dvHeap) (item iF) := by
      dsimp only [item]; rw [← hft_off]; exact hsym_it
    have hsym7 : SymOpsMem w7 baseOpPtr hp0 (w7 dvHeap) (prefOps (q + 1)) := by
      rw [hpref_eq]; exact symOpsMem_append_eq hsym_prev7 hsym_item7
    have hq1 : nCh - (n - 1) = q + 1 := by dsimp only [q]; omega
    have hop_eq : curOp + 7 * cps.length + 7 * cOps.length =
        baseOpPtr + 7 * (prefOps (q + 1)).length := by
      dsimp only [curOp]; rw [hplen1]; ring
    refine ⟨w7, om', r7, hev_all, hr7, h7_i, h7_ib,
      le_trans (Nat.sub_le _ _) hn_le, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x hx hnt hrO hrH => ?_⟩
    · rw [Function.update_of_ne (by decide), h7_ib, hwb]
    · rw [Function.update_self, hwi, hq1]
    · rw [Function.update_of_ne (by decide), h7_op, hq1, hop_eq]
    · rw [Function.update_of_ne (by decide), h7_hs, hq1, hft_succ, hct_eq]
    · rw [Function.update_of_ne (by decide)]; exact le_trans hhp_lo hcur_le7
    · rw [Function.update_of_ne (by decide), hq1]
      have heq : hp0 + 2 * ((prefOps (q + 1)).map (·.argsLen)).sum =
          hp0 + 2 * ((prefOps q).map (·.argsLen)).sum + 4 * cps.length +
            2 * (cOps.map (·.argsLen)).sum := by rw [hpargs1]; ring
      rw [heq]
      exact le_trans h7_hi (Nat.add_le_add_right (Nat.add_le_add_right hhp_hi _) _)
    · rw [Function.update_of_ne (by decide), hq1]
      exact symOpsMem_frame hsym7
        (fun x hx1 _ => Function.update_of_ne
          (ep_ne_300 (by decide) (le_trans h300_base hx1)).symm _ _)
        (fun x hx1 _ => Function.update_of_ne
          (ep_ne_300 (by decide) (le_trans h300_hp0 hx1)).symm _ _)
    · rw [Function.update_of_ne (by decide)] at hrH
      rw [hq1, ← hop_eq] at hrO
      rw [Function.update_of_ne (ep_ne_of_not_mem (by decide) hnt)]
      exact (hk7 x hx (ep_not_mem_sub (by decide) hnt)
        (hrO.imp (fun h => lt_of_lt_of_le h (Nat.le_add_right _ _)) id)
        (hrH.imp (fun h => lt_of_lt_of_le h hhp_lo) id)).trans
        (hkeep x hx hnt
          (hrO.imp id (fun h => le_trans (le_trans (Nat.le_add_right _ _)
            (Nat.le_add_right _ _)) h))
          (hrH.imp id (fun h => le_trans hcur_le7 h)))
  have hsum_sc : (∑ k : Fin (nCh - 0), (stepC (0 + k.val) + 174)) =
      ∑ i : Fin nCh, (flatPass2StepCost maxArgs w libEqE (St.copies vOut i).length
        (C.p ((ch[i]'i.isLt).1)).ops.length + 174) := by
    refine Fintype.sum_equiv (finCongr (Nat.sub_zero nCh)) _ _ fun k => ?_
    have hk : k.val < nCh := by have := k.isLt; omega
    simp only [Nat.zero_add, stepC, dif_pos hk]
    rfl
  obtain ⟨wm', om', rem', hev, hrem', hI0⟩ := evalMemStmt_hForRange_run_sum (by omega) dvI dvIBnd
    (by dsimp [dvI]; omega) (by dsimp [dvIBnd]; omega) (by decide) (eC 0) (eV dvChCnt) body
    stepC (by decide) (by decide) trivial (ep_vi (by omega) (by decide))
    wm om rem 0 nCh hwm trivial (evalHExpr_const (by omega))
    (fun w1 h1 => ⟨trivial, ep_ev_var ((h1 _ (by decide) (by decide)).trans hCC)⟩)
    (Nat.zero_le _) hCh_w Inv hfr hinit hlo hstep
    (by
      have hrem_c : 160 + ∑ i : Fin nCh, (flatPass2StepCost maxArgs w libEqE
        (St.copies vOut i).length (C.p ((ch[i]'i.isLt).1)).ops.length + 174) ≤ rem := hrem
      dsimp only [hExprCost]; rw [hsum_sc]; omega)
  have hom : om' = om := evalMemStmt_hForRange_om_eq (by omega) (by
    dsimp only [body, preL, List.cons_append, List.nil_append, mSeqList]
    simp only [MemStmt.NoStoreOut, Bool.and_eq_true, hAssign_noStoreOut,
      hFlatCopyLoop_noStoreOut, true_and, and_true]
    exact hIfZero_noStoreOut _ rfl hCloneOpsRange_noStoreOut) hev
  rw [hom] at hev
  dsimp only [hExprCost] at hrem'; rw [hsum_sc] at hrem'
  rcases hI0 with ⟨_, _, _, hop, hhs, hlo', hhi', hs, hk⟩
  rw [Nat.sub_zero] at hop hhs hhi' hs hk
  have hfull : prefOps nCh = subOps := by
    dsimp only [prefOps, subOps]
    rw [List.take_of_length_le (by simp)]
  rw [hfull] at hop hhi' hs hk
  rw [finPrefixTake_full] at hhs
  exact ⟨wm', rem', hev,
    ep_sub_of_le (by
      have a := ep_sub_le hrem'
      change rem ≤ rem' + (160 + ∑ i : Fin nCh, (flatPass2StepCost maxArgs w libEqE
        (St.copies vOut i).length (C.p ((ch[i]'i.isLt).1)).ops.length + 174))
      omega),
    hop, hhs, hlo', hhi', hs, hk⟩

lemma evalMemStmt_hFlatPass2 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (libEqE : HExpr) (libEq : ℕ)
    {sh sh' : FGShape} {D : LocalData sh sh'} {S : CanonSlots sh} {S' : CanonSlots sh'}
    {lib : List TermCircuit} {F : sh.Factors} (C : CanonSymFactors S F lib)
    (St : FlatStep D S S' lib libEq) (vOut : sh'.Pos)
    (numV : ℕ) (oldCV : Fin numV ≃ sh.Pos)
    (srcOpsPtr chArrPtr baseOpPtr hpLo srcHpHi hp0 maxArgs base0 : ℕ)
    (hdEq : libEqE.depth ≤ 31) (hvEq : libEqE.VarsIn 32 (2 ^ w))
    (hArgs : ∀ i : Fin (St.children vOut).length,
      ∀ op ∈ (C.p ((St.children vOut)[i]'i.isLt).1).ops, op.argsLen ≤ maxArgs)
    (_hArgs_half : maxArgs < 2 ^ (w - 1))
    (h32_lo : 300 ≤ hpLo) (hLoSrcHp : hpLo ≤ srcHpHi) (hSrcHpBase : srcHpHi ≤ baseOpPtr)
    (h32_src : 300 ≤ srcOpsPtr) (hSrcEnd : srcOpsPtr + 4 * numV ≤ baseOpPtr)
    {wm om : ℕ → ℕ}
    (hOpsArr : OpsArrMem wm srcOpsPtr numV oldCV C hpLo srcHpHi)
    (hChPos : 0 < (St.children vOut).length →
      hpLo ≤ chArrPtr ∧ chArrPtr + 3 * (St.children vOut).length ≤ srcHpHi)
    (hChMem : ∀ i : Fin (St.children vOut).length,
      let c := chArrPtr + 3 * i.val
      let cp := St.copies vOut i
      wm c = (oldCV.symm ((St.children vOut)[i]'i.isLt).1).val ∧
      (0 < cp.length → hpLo ≤ wm (c + 1) ∧ wm (c + 1) + 3 * cp.length ≤ srcHpHi ∧
        ∀ j : Fin cp.length,
          let r := cp[j.val]'j.isLt
          let p := wm (c + 1) + 3 * j.val
          wm p = r.1 ∧ wm (p + 1) = r.2.1 ∧ wm (p + 2) = r.2.2) ∧
      wm (c + 2) = cp.length)
    (hBase0 : S'.nBits vOut + St.τ vOut + (St.pK vOut).numHid = base0)
    (hWires : base0 + ∑ i : Fin (St.children vOut).length,
      ((C.p ((St.children vOut)[i]'i.isLt).1).numIn +
        (C.p ((St.children vOut)[i]'i.isLt).1).numHid) < 2 ^ w)
    (hCh_w : (St.children vOut).length < 2 ^ w)
    (hBaseHp : baseOpPtr + 7 * (((List.finRange (St.children vOut).length).flatMap fun i =>
      (St.copies vOut i).map
        (fun r => eqBlockOp libEq (base0 + finPrefixOff (fun k : Fin (St.children vOut).length =>
          (C.p ((St.children vOut)[k]'k.isLt).1).numIn +
          (C.p ((St.children vOut)[k]'k.isLt).1).numHid) i + r.1) r.2.1 r.2.2) ++
      (C.p ((St.children vOut)[i]'i.isLt).1).ops.map
        (shiftSymOp (base0 + finPrefixOff (fun k : Fin (St.children vOut).length =>
          (C.p ((St.children vOut)[k]'k.isLt).1).numIn +
          (C.p ((St.children vOut)[k]'k.isLt).1).numHid) i) 0))).length ≤ hp0)
    (hHpEnd : hp0 + 2 * ((((List.finRange (St.children vOut).length).flatMap fun i =>
      (St.copies vOut i).map
        (fun r => eqBlockOp libEq (base0 + finPrefixOff (fun k : Fin (St.children vOut).length =>
          (C.p ((St.children vOut)[k]'k.isLt).1).numIn +
          (C.p ((St.children vOut)[k]'k.isLt).1).numHid) i + r.1) r.2.1 r.2.2) ++
      (C.p ((St.children vOut)[i]'i.isLt).1).ops.map
        (shiftSymOp (base0 + finPrefixOff (fun k : Fin (St.children vOut).length =>
          (C.p ((St.children vOut)[k]'k.isLt).1).numIn +
          (C.p ((St.children vOut)[k]'k.isLt).1).numHid) i) 0))).map (·.argsLen)).sum < 2 ^ w)
    (hwm : ∀ a, wm a < 2 ^ w)
    (hP0 : wm dvP0 = srcOpsPtr) (hCA : wm dvChArrPtr = chArrPtr)
    (hCC : wm dvChCnt = (St.children vOut).length) (hTC : wm dvTmpC = base0)
    (hHS : wm dvHidSum = 0) (hOP : wm dvNewOpPtr = baseOpPtr) (hHp : wm dvHeap = hp0)
    (hLibEq : ∀ wm', (∀ x, 32 ≤ x → x ∉ flatPass2Clobs →
        (x < baseOpPtr ∨ hp0 ≤ x) → (x < hp0 ∨ 2 ^ w ≤ x) → wm' x = wm x) →
      libEqE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' libEqE = some libEq)
    {rem : ℕ} (hrem : 160 + (∑ i : Fin (St.children vOut).length,
      (flatPass2StepCost maxArgs w libEqE (St.copies vOut i).length
        (C.p ((St.children vOut)[i]'i.isLt).1).ops.length + 174)) ≤ rem) :
    let ch := St.children vOut
    let nCh := ch.length
    let childTot : Fin nCh → ℕ := fun i =>
      (C.p ((ch[i]'i.isLt).1)).numIn + (C.p ((ch[i]'i.isLt).1)).numHid
    let subOps : List SymOp := (List.finRange nCh).flatMap fun i =>
      (St.copies vOut i).map
        (fun r => eqBlockOp libEq (base0 + finPrefixOff childTot i + r.1) r.2.1 r.2.2) ++
      (C.p ((ch[i]'i.isLt).1)).ops.map (shiftSymOp (base0 + finPrefixOff childTot i) 0)
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hFlatPass2 libEqE) wm om rem = some (wm', om, rem') ∧
      rem - (160 + ∑ i : Fin nCh, (flatPass2StepCost maxArgs w libEqE (St.copies vOut i).length
        (C.p ((ch[i]'i.isLt).1)).ops.length + 174)) ≤ rem' ∧
      wm' dvNewOpPtr = baseOpPtr + 7 * subOps.length ∧
      wm' dvHidSum = ∑ i : Fin nCh, childTot i ∧
      hp0 ≤ wm' dvHeap ∧ wm' dvHeap ≤ hp0 + 2 * (subOps.map (·.argsLen)).sum ∧
      SymOpsMem wm' baseOpPtr hpLo (wm' dvHeap) subOps ∧
      (∀ x, 32 ≤ x → x ∉ flatPass2Clobs →
        (x < baseOpPtr ∨ baseOpPtr + 7 * subOps.length ≤ x) →
        (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  obtain ⟨wm', rem', he, hr, hop, hhs, hlo, hhi, hs, hk⟩ := ep_flatPass2_fresh
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw
    libEqE libEq C St vOut numV oldCV srcOpsPtr chArrPtr baseOpPtr hpLo srcHpHi hp0 maxArgs base0
    hdEq hvEq hArgs h32_lo hLoSrcHp hSrcHpBase h32_src hSrcEnd hOpsArr hChPos hChMem hBase0 hWires
    hCh_w hBaseHp hHpEnd hwm hP0 hCA hCC hTC hHS hOP hHp hLibEq hrem
  exact ⟨wm', rem', he, hr, hop, hhs, hlo, hhi, symOpsMem_mono (by omega) le_rfl hs, hk⟩

/-! ##### `hExecFlatStepBody` and `hExecFlatStep` -/

def hExecFlatStepBody (libEqE : HExpr) : MemStmt :=
  mSeqList [
    hAssign dvTmpA (eAdd (eV dvP1) (eMul (eV dvV) (eC 7))),
    hAssign dvTmpB (eLoad (eV dvTmpA)),
    hAssign dvAux3 (eAdd (eLoad (eAdd (eV dvTmpA) (eC 1))) (eLoad (eAdd (eV dvTmpA) (eC 2)))),
    hAssign dvTmpC (eAdd (eV dvTmpB) (eV dvAux3)),
    hAssign dvTmpF (eLoad (eAdd (eV dvTmpA) (eC 3))),
    hAssign dvAux4 (eLoad (eAdd (eV dvTmpA) (eC 4))),
    hAssign dvChCnt (eLoad (eAdd (eV dvTmpA) (eC 5))),
    hAssign dvChArrPtr (eLoad (eAdd (eV dvTmpA) (eC 6))),
    hAssign dvTmpE (eV dvAux4),
    hFlatPass1,
    hAssign dvOpsDst (eV dvHeap),
    hAssign dvNewOpPtr (eV dvHeap),
    hAssign dvHeap (eAdd (eV dvHeap) (eMul (eV dvTmpE) (eC 7))),
    hAssign dvOpPtr (eV dvTmpF),
    hAssign dvOpCnt (eV dvAux4),
    hAssign dvWireOff (eC 0),
    hIfZero (eV dvOpCnt) .nop hCloneOpsRange,
    hAssign dvHidSum (eC 0),
    hFlatPass2 libEqE,
    hAssign dvAux0 (eAdd (eV dvP3) (eMul (eV dvV) (eC 4))),
    hStore (eV dvAux0) (eV dvTmpB),
    hStore (eAdd (eV dvAux0) (eC 1)) (eAdd (eV dvAux3) (eV dvHidSum)),
    hStore (eAdd (eV dvAux0) (eC 2)) (eV dvOpsDst),
    hStore (eAdd (eV dvAux0) (eC 3)) (eV dvTmpE)
  ]

def hExecFlatStep (libEqE : HExpr) : MemStmt :=
  hForRange dvV dvVBnd (eC 0) (eV dvP2) (hExecFlatStepBody libEqE)

lemma hExecFlatStepBody_allSlotsLt (w : ℕ) (libEqE : HExpr) (h32 : 32 ≤ 2 ^ w)
    (h260 : 260 ≤ 2 ^ w) (hd : libEqE.depth ≤ 31) (hv : libEqE.VarsIn 32 (2 ^ w)) :
    (hExecFlatStepBody libEqE).AllSlotsLt (2 ^ w) := by
  dsimp only [hExecFlatStepBody]
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact ep_assign_slt h32 h260 (by decide) (by decide) (by decide)
    | exact ep_store_slt h32 h260 (by decide) (by decide) (by decide) (by decide)
    | exact hFlatPass1_allSlotsLt w h32 h260
    | exact hFlatPass2_allSlotsLt w libEqE h32 h260 hd hv
    | exact hIfZero_allSlotsLt w _ .nop hCloneOpsRange h32 (by decide)
        (ep_vi h260 (by decide)) trivial (hCloneOpsRange_allSlotsLt w h32 h260)

lemma hExecFlatStep_allSlotsLt (w : ℕ) (libEqE : HExpr) (h32 : 32 ≤ 2 ^ w)
    (h260 : 260 ≤ 2 ^ w) (hd : libEqE.depth ≤ 31) (hv : libEqE.VarsIn 32 (2 ^ w)) :
    (hExecFlatStep libEqE).AllSlotsLt (2 ^ w) :=
  hForRange_allSlotsLt w dvV dvVBnd _ _ _ h32 (by dsimp [dvV]; omega) (by dsimp [dvVBnd]; omega)
    (by decide) (by decide) trivial (ep_vi h260 (by decide))
    (hExecFlatStepBody_allSlotsLt w libEqE h32 h260 hd hv)

lemma hExecFlatStep_maxConst {Bnd : ℕ} (libEqE : HExpr)
    (h8 : 8 ≤ Bnd) (hl : libEqE.maxConst < Bnd) :
    (hExecFlatStep libEqE).maxConst < Bnd := by
  have h1 := hFlatPass1_maxConst (Bnd := Bnd) (by omega)
  have h2 := hCloneOpsRange_maxConst (Bnd := Bnd) h8
  have h3 := hFlatPass2_maxConst libEqE h8 hl
  dsimp only [hExecFlatStep, hExecFlatStepBody]
  simp only [hForRange_maxConst, mSeqList, MemStmt.maxConst, hAssign_maxConst, hStore_maxConst,
    hIfZero_maxConst, HExpr.maxConst, max_lt_iff]
  repeat' (first | constructor | omega)

lemma hExecFlatStepBody_noStoreOut (libEqE : HExpr) :
    (hExecFlatStepBody libEqE).NoStoreOut = true := by
  dsimp only [hExecFlatStepBody, mSeqList]
  simp only [MemStmt.NoStoreOut, Bool.and_eq_true, hAssign_noStoreOut, hStore_noStoreOut,
    hFlatPass1_noStoreOut, hFlatPass2_noStoreOut, true_and, and_true]
  exact hIfZero_noStoreOut _ rfl hCloneOpsRange_noStoreOut

lemma hExecFlatStep_noStoreOut (libEqE : HExpr) :
    (hExecFlatStep libEqE).NoStoreOut = true :=
  hForRange_noStoreOut _ _ _ _ (hExecFlatStepBody_noStoreOut libEqE)

private def epBodyClobs : List ℕ :=
  [dvTmpA, dvTmpB, dvAux3, dvTmpC, dvTmpF, dvAux4, dvChCnt, dvChArrPtr, dvTmpE,
    dvOpsDst, dvNewOpPtr, dvHeap, dvOpPtr, dvOpCnt, dvWireOff, dvHidSum, dvAux0] ++
    flatPass1Clobs ++ flatPass2Clobs

def execFlatStepClobs : List ℕ :=
  [dvV, dvVBnd, dvTmpA, dvTmpB, dvAux3, dvTmpC, dvTmpF, dvAux4, dvChCnt, dvChArrPtr, dvTmpE,
    dvOpsDst, dvNewOpPtr, dvHeap, dvOpPtr, dvOpCnt, dvWireOff, dvHidSum, dvAux0] ++
    flatPass1Clobs ++ flatPass2Clobs

def execFlatVertexCost (maxArgs w : ℕ) (libEqE : HExpr)
    (nCh nextOpsLen : ℕ) : ℕ :=
  (280 * w + 3600) + nCh * (360 * w + 3700) +
    nextOpsLen * (cloneOpStepCost maxArgs w + flatCopyStepCost w libEqE + 200)

def execFlatStepCost (numW sumCh sumNextOps maxArgs w : ℕ) (libEqE : HExpr) : ℕ :=
  180 + numW * (280 * w + 3774) + sumCh * (360 * w + 3700) +
    sumNextOps * (cloneOpStepCost maxArgs w + flatCopyStepCost w libEqE + 200)

private def epBodyPreClobs : List ℕ :=
  [dvTmpA, dvTmpB, dvAux3, dvTmpC, dvTmpF, dvAux4, dvChCnt, dvChArrPtr, dvTmpE]

private lemma ep_body_pre9 {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    {descPtr vi nIn tau pkH pkP pkL nCh chP rem : ℕ}
    (hwm : ∀ x, wm x < 2 ^ w) (hd300 : 300 ≤ descPtr) (hd_w : descPtr + 7 * vi + 6 < 2 ^ w)
    (hb_w : nIn + (tau + pkH) < 2 ^ w)
    (hP1 : wm dvP1 = descPtr) (hV : wm dvV = vi)
    (m0 : wm (descPtr + 7 * vi) = nIn) (m1 : wm (descPtr + 7 * vi + 1) = tau)
    (m2 : wm (descPtr + 7 * vi + 2) = pkH) (m3 : wm (descPtr + 7 * vi + 3) = pkP)
    (m4 : wm (descPtr + 7 * vi + 4) = pkL) (m5 : wm (descPtr + 7 * vi + 5) = nCh)
    (m6 : wm (descPtr + 7 * vi + 6) = chP) (hrem : 66 * w + 1320 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mSeqList [
        hAssign dvTmpA (eAdd (eV dvP1) (eMul (eV dvV) (eC 7))),
        hAssign dvTmpB (eLoad (eV dvTmpA)),
        hAssign dvAux3 (eAdd (eLoad (eAdd (eV dvTmpA) (eC 1))) (eLoad (eAdd (eV dvTmpA) (eC 2)))),
        hAssign dvTmpC (eAdd (eV dvTmpB) (eV dvAux3)),
        hAssign dvTmpF (eLoad (eAdd (eV dvTmpA) (eC 3))),
        hAssign dvAux4 (eLoad (eAdd (eV dvTmpA) (eC 4))),
        hAssign dvChCnt (eLoad (eAdd (eV dvTmpA) (eC 5))),
        hAssign dvChArrPtr (eLoad (eAdd (eV dvTmpA) (eC 6))),
        hAssign dvTmpE (eV dvAux4)]) wm om rem = some (wm', om, rem') ∧
      rem - (66 * w + 1320) ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧
      wm' dvTmpB = nIn ∧ wm' dvAux3 = tau + pkH ∧ wm' dvTmpC = nIn + (tau + pkH) ∧
      wm' dvTmpF = pkP ∧ wm' dvAux4 = pkL ∧ wm' dvChCnt = nCh ∧
      wm' dvChArrPtr = chP ∧ wm' dvTmpE = pkL ∧
      (∀ x, 32 ≤ x → x ∉ epBodyPreClobs → wm' x = wm x) := by
  have h512 := ep_512 hw
  let d := descPtr + 7 * vi
  obtain ⟨w1, r1, e1, hr1, hw1, v1, f1⟩ := ep_a_add_mul
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvTmpA dvP1 dvV 7 rem
    (by decide) (by decide) (by decide) hwm hP1 hV (by omega) (by omega)
  obtain ⟨w2, r2, e2, hr2, hw2, v2, f2⟩ := ep_a_load_v
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvTmpB dvTmpA r1
    (by decide) hw1 v1 (by omega) ((f1 _ (by omega) (by dsimp [dvTmpA]; omega)).trans m0)
    (by omega)
  have h2_a : w2 dvTmpA = d := (f2 _ (by decide) (by decide)).trans v1
  have h2_m1 : w2 (d + 1) = tau := (f2 _ (by dsimp only [d]; omega)
    (by dsimp [dvTmpB, d]; omega)).trans ((f1 _ (by dsimp only [d]; omega)
    (by dsimp [dvTmpA, d]; omega)).trans m1)
  have h2_m2 : w2 (d + 2) = pkH := (f2 _ (by dsimp only [d]; omega)
    (by dsimp [dvTmpB, d]; omega)).trans ((f1 _ (by dsimp only [d]; omega)
    (by dsimp [dvTmpA, d]; omega)).trans m2)
  have hea1 : evalHExpr w R A Dc w2 (eAdd (eV dvTmpA) (eC 1)) = some (d + 1) :=
    ep_ev_add_c h2_a (by dsimp only [d]; omega)
  have hea2 : evalHExpr w R A Dc w2 (eAdd (eV dvTmpA) (eC 2)) = some (d + 2) :=
    ep_ev_add_c h2_a (by dsimp only [d]; omega)
  have hel1 : evalHExpr w R A Dc w2 (eLoad (eAdd (eV dvTmpA) (eC 1))) = some tau := by
    rw [← h2_m1]; exact evalHExpr_load hea1
  have hel2 : evalHExpr w R A Dc w2 (eLoad (eAdd (eV dvTmpA) (eC 2))) = some pkH := by
    rw [← h2_m2]; exact evalHExpr_load hea2
  obtain ⟨w3, r3, e3, hr3, hw3, v3, f3⟩ := hDoAssign (dst := dvAux3)
    (e := eAdd (eLoad (eAdd (eV dvTmpA) (eC 1))) (eLoad (eAdd (eV dvTmpA) (eC 2))))
    (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) (rem := r2) (by omega) (by decide) (ep_vi (by omega) (by decide)) hw2
    ⟨⟨⟨trivial, trivial⟩, d + 1, hea1, by dsimp only [d]; omega⟩,
      ⟨⟨trivial, trivial⟩, d + 2, hea2, by dsimp only [d]; omega⟩⟩
    (evalHExpr_add hel1 hel2 (by omega))
    (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr3
  obtain ⟨w4, r4, e4, hr4, hw4, v4, f4⟩ := ep_a_add_v
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvTmpC dvTmpB dvAux3 r3
    (by decide) (by decide) hw3 ((f3 _ (by decide) (by decide)).trans v2) v3 hb_w (by omega)
  have hk4 : ∀ x, 32 ≤ x → x ∉ [dvTmpA, dvTmpB, dvAux3, dvTmpC] → w4 x = wm x :=
    fun x hx hnt => (f4 x hx (ep_ne_of_not_mem (by decide) hnt)).trans
      ((f3 x hx (ep_ne_of_not_mem (by decide) hnt)).trans
        ((f2 x hx (ep_ne_of_not_mem (by decide) hnt)).trans
          (f1 x hx (ep_ne_of_not_mem (by decide) hnt))))
  have h4_a : w4 dvTmpA = d := (f4 _ (by decide) (by decide)).trans
    ((f3 _ (by decide) (by decide)).trans h2_a)
  obtain ⟨w5, r5, e5, hr5, hw5, v5, f5⟩ := ep_a_load_add
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvTmpF dvTmpA 3 r4
    (by decide) hw4 h4_a (by dsimp only [d]; omega) (by dsimp only [d]; omega)
    ((hk4 _ (by dsimp only [d]; omega)
      (ep_not_mem_300 (by decide) (by dsimp only [d]; omega))).trans
      m3) (by omega)
  obtain ⟨w6, r6, e6, hr6, hw6, v6, f6⟩ := ep_a_load_add
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvAux4 dvTmpA 4 r5
    (by decide) hw5 ((f5 _ (by decide) (by decide)).trans h4_a)
    (by dsimp only [d]; omega) (by dsimp only [d]; omega)
    ((f5 _ (by dsimp only [d]; omega) (by dsimp [dvTmpF, d]; omega)).trans
      ((hk4 _ (by dsimp only [d]; omega)
        (ep_not_mem_300 (by decide) (by dsimp only [d]; omega))).trans m4)) (by omega)
  have h6_a : w6 dvTmpA = d := (f6 _ (by decide) (by decide)).trans
    ((f5 _ (by decide) (by decide)).trans h4_a)
  obtain ⟨w7, r7, e7, hr7, hw7, v7, f7⟩ := ep_a_load_add
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvChCnt dvTmpA 5 r6
    (by decide) hw6 h6_a (by dsimp only [d]; omega) (by dsimp only [d]; omega)
    ((f6 _ (by dsimp only [d]; omega) (by dsimp [dvAux4, d]; omega)).trans
      ((f5 _ (by dsimp only [d]; omega) (by dsimp [dvTmpF, d]; omega)).trans
        ((hk4 _ (by dsimp only [d]; omega)
          (ep_not_mem_300 (by decide) (by dsimp only [d]; omega))).trans m5))) (by omega)
  obtain ⟨w8, r8, e8, hr8, hw8, v8, f8⟩ := ep_a_load_add
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvChArrPtr dvTmpA 6 r7
    (by decide) hw7 ((f7 _ (by decide) (by decide)).trans h6_a)
    (by dsimp only [d]; omega) (by dsimp only [d]; omega)
    ((f7 _ (by dsimp only [d]; omega) (by dsimp [dvChCnt, d]; omega)).trans
      ((f6 _ (by dsimp only [d]; omega) (by dsimp [dvAux4, d]; omega)).trans
        ((f5 _ (by dsimp only [d]; omega) (by dsimp [dvTmpF, d]; omega)).trans
          ((hk4 _ (by dsimp only [d]; omega)
            (ep_not_mem_300 (by decide) (by dsimp only [d]; omega))).trans m6)))) (by omega)
  obtain ⟨w9, r9, e9, hr9, hw9, v9, f9⟩ := ep_a_var
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvTmpE dvAux4 r8
    (by decide) hw8 ((f8 _ (by decide) (by decide)).trans
      ((f7 _ (by decide) (by decide)).trans v6)) (by omega)
  have hk94 : ∀ x, 32 ≤ x → x ∉ [dvTmpF, dvAux4, dvChCnt, dvChArrPtr, dvTmpE] → w9 x = w4 x :=
    fun x hx hnt => (f9 x hx (ep_ne_of_not_mem (by decide) hnt)).trans
      ((f8 x hx (ep_ne_of_not_mem (by decide) hnt)).trans
        ((f7 x hx (ep_ne_of_not_mem (by decide) hnt)).trans
          ((f6 x hx (ep_ne_of_not_mem (by decide) hnt)).trans
            (f5 x hx (ep_ne_of_not_mem (by decide) hnt)))))
  refine ⟨w9, r9, ep_seq hw hwm e1 (ep_seq hw hw1 e2 (ep_seq hw hw2 e3 (ep_seq hw hw3 e4
      (ep_seq hw hw4 e5 (ep_seq hw hw5 e6 (ep_seq hw hw6 e7 (ep_seq hw hw7 e8 e9))))))),
    ep_sub_of_le (by
      have a1 := ep_sub_le hr1; have a2 := ep_sub_le hr2; have a3 := ep_sub_le hr3
      have a4 := ep_sub_le hr4; have a5 := ep_sub_le hr5; have a6 := ep_sub_le hr6
      have a7 := ep_sub_le hr7; have a8 := ep_sub_le hr8; have a9 := ep_sub_le hr9
      linarith only [a1, a2, a3, a4, a5, a6, a7, a8, a9]),
    hw9,
    (hk94 _ (by decide) (by decide)).trans ((f4 _ (by decide) (by decide)).trans
      ((f3 _ (by decide) (by decide)).trans v2)),
    (hk94 _ (by decide) (by decide)).trans ((f4 _ (by decide) (by decide)).trans v3),
    (hk94 _ (by decide) (by decide)).trans v4,
    (f9 _ (by decide) (by decide)).trans ((f8 _ (by decide) (by decide)).trans
      ((f7 _ (by decide) (by decide)).trans ((f6 _ (by decide) (by decide)).trans v5))),
    (f9 _ (by decide) (by decide)).trans ((f8 _ (by decide) (by decide)).trans
      ((f7 _ (by decide) (by decide)).trans v6)),
    (f9 _ (by decide) (by decide)).trans ((f8 _ (by decide) (by decide)).trans v7),
    (f9 _ (by decide) (by decide)).trans v8, v9,
    fun x hx hnt => (hk94 x hx (ep_not_mem_sub (by decide) hnt)).trans
      (hk4 x hx (ep_not_mem_sub (by decide) hnt))⟩

private def epBodyMidClobs : List ℕ :=
  [dvOpsDst, dvNewOpPtr, dvHeap, dvOpPtr, dvOpCnt, dvWireOff]

private lemma ep_body_mid6 {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    {hpCur totOps pkP pkL rem : ℕ}
    (hwm : ∀ x, wm x < 2 ^ w) (hhp_w : hpCur + 7 * totOps < 2 ^ w)
    (hHp : wm dvHeap = hpCur) (hTE : wm dvTmpE = totOps)
    (hTF : wm dvTmpF = pkP) (hA4 : wm dvAux4 = pkL) (hrem : 66 * w + 454 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mSeqList [
        hAssign dvOpsDst (eV dvHeap),
        hAssign dvNewOpPtr (eV dvHeap),
        hAssign dvHeap (eAdd (eV dvHeap) (eMul (eV dvTmpE) (eC 7))),
        hAssign dvOpPtr (eV dvTmpF),
        hAssign dvOpCnt (eV dvAux4),
        hAssign dvWireOff (eC 0)]) wm om rem = some (wm', om, rem') ∧
      rem - (66 * w + 454) ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧
      wm' dvOpsDst = hpCur ∧ wm' dvNewOpPtr = hpCur ∧ wm' dvHeap = hpCur + 7 * totOps ∧
      wm' dvOpPtr = pkP ∧ wm' dvOpCnt = pkL ∧ wm' dvWireOff = 0 ∧
      (∀ x, 32 ≤ x → x ∉ epBodyMidClobs → wm' x = wm x) := by
  have h512 := ep_512 hw
  obtain ⟨w1, r1, e1, hr1, hw1, v1, f1⟩ := ep_a_var
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvOpsDst dvHeap rem
    (by decide) hwm hHp (by omega)
  obtain ⟨w2, r2, e2, hr2, hw2, v2, f2⟩ := ep_a_var
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvNewOpPtr dvHeap r1
    (by decide) hw1 ((f1 _ (by decide) (by decide)).trans hHp) (by omega)
  obtain ⟨w3, r3, e3, hr3, hw3, v3, f3⟩ := ep_a_add_mul
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvHeap dvHeap dvTmpE 7 r2
    (by decide) (by decide) (by decide) hw2
    ((f2 _ (by decide) (by decide)).trans ((f1 _ (by decide) (by decide)).trans hHp))
    ((f2 _ (by decide) (by decide)).trans ((f1 _ (by decide) (by decide)).trans hTE))
    hhp_w (by omega)
  have hk3 : ∀ x, 32 ≤ x → x ∉ [dvOpsDst, dvNewOpPtr, dvHeap] → w3 x = wm x := fun x hx hnt =>
    (f3 x hx (ep_ne_of_not_mem (by decide) hnt)).trans
      ((f2 x hx (ep_ne_of_not_mem (by decide) hnt)).trans
        (f1 x hx (ep_ne_of_not_mem (by decide) hnt)))
  obtain ⟨w4, r4, e4, hr4, hw4, v4, f4⟩ := ep_a_var
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvOpPtr dvTmpF r3
    (by decide) hw3 ((hk3 _ (by decide) (by decide)).trans hTF) (by omega)
  obtain ⟨w5, r5, e5, hr5, hw5, v5, f5⟩ := ep_a_var
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvOpCnt dvAux4 r4
    (by decide) hw4 ((f4 _ (by decide) (by decide)).trans
      ((hk3 _ (by decide) (by decide)).trans hA4)) (by omega)
  obtain ⟨w6, r6, e6, hr6, hw6, v6, f6⟩ := ep_a_const
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvWireOff 0 r5
    hw5 (by omega) (by omega)
  have hk63 : ∀ x, 32 ≤ x → x ∉ [dvOpPtr, dvOpCnt, dvWireOff] → w6 x = w3 x := fun x hx hnt =>
    (f6 x hx (ep_ne_of_not_mem (by decide) hnt)).trans
      ((f5 x hx (ep_ne_of_not_mem (by decide) hnt)).trans
        (f4 x hx (ep_ne_of_not_mem (by decide) hnt)))
  refine ⟨w6, r6, ep_seq hw hwm e1 (ep_seq hw hw1 e2 (ep_seq hw hw2 e3
      (ep_seq hw hw3 e4 (ep_seq hw hw4 e5 e6)))), by omega, hw6,
    (hk63 _ (by decide) (by decide)).trans ((f3 _ (by decide) (by decide)).trans
      ((f2 _ (by decide) (by decide)).trans v1)),
    (hk63 _ (by decide) (by decide)).trans ((f3 _ (by decide) (by decide)).trans v2),
    (hk63 _ (by decide) (by decide)).trans v3,
    (f6 _ (by decide) (by decide)).trans ((f5 _ (by decide) (by decide)).trans v4),
    (f6 _ (by decide) (by decide)).trans v5, v6,
    fun x hx hnt => (hk63 x hx (ep_not_mem_sub (by decide) hnt)).trans
      (hk3 x hx (ep_not_mem_sub (by decide) hnt))⟩

private lemma ep_body_post5 {w R A u : ℕ} {Dc wm om : ℕ → ℕ} (hw : 9 ≤ w)
    {dstOpsPtr vi nIn a3 hs opsDst totOps rem : ℕ}
    (hwm : ∀ x, wm x < 2 ^ w) (h300 : 300 ≤ dstOpsPtr) (hrow_w : dstOpsPtr + 4 * vi + 3 < 2 ^ w)
    (hhid_w : a3 + hs < 2 ^ w)
    (hP3 : wm dvP3 = dstOpsPtr) (hV : wm dvV = vi) (hTB : wm dvTmpB = nIn)
    (hA3 : wm dvAux3 = a3) (hHS : wm dvHidSum = hs) (hOD : wm dvOpsDst = opsDst)
    (hTE : wm dvTmpE = totOps) (hrem : 66 * w + 780 ≤ rem) :
    let row := dstOpsPtr + 4 * vi
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mSeqList [
        hAssign dvAux0 (eAdd (eV dvP3) (eMul (eV dvV) (eC 4))),
        hStore (eV dvAux0) (eV dvTmpB),
        hStore (eAdd (eV dvAux0) (eC 1)) (eAdd (eV dvAux3) (eV dvHidSum)),
        hStore (eAdd (eV dvAux0) (eC 2)) (eV dvOpsDst),
        hStore (eAdd (eV dvAux0) (eC 3)) (eV dvTmpE)]) wm om rem = some (wm', om, rem') ∧
      rem - (66 * w + 780) ≤ rem' ∧
      wm' row = nIn ∧ wm' (row + 1) = a3 + hs ∧ wm' (row + 2) = opsDst ∧
      wm' (row + 3) = totOps ∧
      (∀ x, 32 ≤ x → x ≠ dvAux0 → (x < row ∨ row + 4 ≤ x) → wm' x = wm x) := by
  intro row
  have h512 := ep_512 hw
  obtain ⟨w1, r1, e1, hr1, hw1, v1, f1⟩ := ep_a_add_mul
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvAux0 dvP3 dvV 4 rem
    (by decide) (by decide) (by decide) hwm hP3 hV (by omega) (by omega)
  obtain ⟨w2, r2, e2, hr2, hw2, v2, f2⟩ := ep_s_v_v
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvAux0 dvTmpB r1
    (by decide) (by decide) hw1 v1 ((f1 _ (by decide) (by decide)).trans hTB) (by omega)
  have h2_a0 : w2 dvAux0 = row := (f2 _ (by decide) (by dsimp [dvAux0, row]; omega)).trans v1
  have h2_a3 : w2 dvAux3 = a3 := (f2 _ (by decide) (by dsimp [dvAux3, row]; omega)).trans
    ((f1 _ (by decide) (by decide)).trans hA3)
  have h2_hs : w2 dvHidSum = hs := (f2 _ (by decide) (by dsimp [dvHidSum, row]; omega)).trans
    ((f1 _ (by decide) (by decide)).trans hHS)
  obtain ⟨w3, r3, e3, hr3, hw3, v3, f3⟩ := ep_s_add_e
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvAux0 1
    (eAdd (eV dvAux3) (eV dvHidSum)) r2 (by decide) (by decide) (ep_vi (by omega) (by decide))
    hw2 h2_a0 (by dsimp only [row]; omega) ⟨trivial, trivial⟩
    (evalHExpr_add (ep_ev_var h2_a3) (ep_ev_var h2_hs) hhid_w)
    (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr3
  have h3_a0 : w3 dvAux0 = row := (f3 _ (by decide) (by dsimp [dvAux0, row]; omega)).trans h2_a0
  obtain ⟨w4, r4, e4, hr4, hw4, v4, f4⟩ := ep_s_add_v
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvAux0 2 dvOpsDst r3
    (by decide) (by decide) hw3 h3_a0 (by dsimp only [row]; omega)
    ((f3 _ (by decide) (by dsimp [dvOpsDst, row]; omega)).trans
      ((f2 _ (by decide) (by dsimp [dvOpsDst, row]; omega)).trans
        ((f1 _ (by decide) (by decide)).trans hOD))) (by omega)
  obtain ⟨w5, r5, e5, hr5, _, v5, f5⟩ := ep_s_add_v
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvAux0 3 dvTmpE r4
    (by decide) (by decide) hw4 ((f4 _ (by decide) (by dsimp [dvAux0, row]; omega)).trans h3_a0)
    (by dsimp only [row]; omega)
    ((f4 _ (by decide) (by dsimp [dvTmpE, row]; omega)).trans
      ((f3 _ (by decide) (by dsimp [dvTmpE, row]; omega)).trans
        ((f2 _ (by decide) (by dsimp [dvTmpE, row]; omega)).trans
          ((f1 _ (by decide) (by decide)).trans hTE)))) (by omega)
  refine ⟨w5, r5, ep_seq hw hwm e1 (ep_seq hw hw1 e2 (ep_seq hw hw2 e3 (ep_seq hw hw3 e4 e5))),
    by omega,
    (f5 _ (by dsimp only [row]; omega) (by omega)).trans
      ((f4 _ (by dsimp only [row]; omega) (by omega)).trans
        ((f3 _ (by dsimp only [row]; omega) (by omega)).trans v2)),
    (f5 _ (by dsimp only [row]; omega) (by omega)).trans
      ((f4 _ (by dsimp only [row]; omega) (by omega)).trans v3),
    (f5 _ (by dsimp only [row]; omega) (by omega)).trans v4, v5,
    fun x hx hne hrg =>
      (f5 x hx (by omega)).trans ((f4 x hx (by omega)).trans
        ((f3 x hx (by omega)).trans ((f2 x hx (by omega)).trans (f1 x hx hne))))⟩

private lemma ep_execFlatStepBody_aux {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (libEqE : HExpr) (libEq : ℕ)
    {sh sh' : FGShape} {D : LocalData sh sh'} {S : CanonSlots sh} {S' : CanonSlots sh'}
    {lib : List TermCircuit} (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    {F : sh.Factors} (C : CanonSymFactors S F lib)
    (St : FlatStep D S S' lib libEq)
    {numV numW : ℕ} (oldCV : Fin numV ≃ sh.Pos) (cW : Fin numW ≃ sh'.Pos)
    (wIdx : Fin numW)
    (srcOpsPtr descPtr dstOpsPtr hpLo srcHpHi hpCur maxArgs : ℕ)
    (hdEq : libEqE.depth ≤ 31) (hvEq : libEqE.VarsIn 32 (2 ^ w))
    (hArgsC : ∀ v, ∀ op ∈ (C.p v).ops, op.argsLen ≤ maxArgs)
    (hArgsK : ∀ w', ∀ op ∈ (St.pK w').ops, op.argsLen ≤ maxArgs)
    (h32_lo : 300 ≤ hpLo) (hLoSrcHp : hpLo ≤ srcHpHi) (hSrcHpCur : srcHpHi ≤ hpCur)
    (h32_src : 300 ≤ srcOpsPtr) (hSrcEnd : srcOpsPtr + 4 * numV ≤ hpCur)
    (h32_desc : 300 ≤ descPtr) (hDescEnd : descPtr + 7 * numW ≤ hpCur)
    (h32_dst : 300 ≤ dstOpsPtr) (hDstEnd : dstOpsPtr + 4 * numW ≤ hpCur)
    {wm om : ℕ → ℕ}
    (hOpsArr : OpsArrMem wm srcOpsPtr numV oldCV C hpLo srcHpHi)
    (hDesc : StepDescMem wm descPtr numW St oldCV cW hpLo srcHpHi)
    (hWires : ((applyFlatStep St heqLib hLibOK C).p (cW wIdx)).numIn +
      ((applyFlatStep St heqLib hLibOK C).p (cW wIdx)).numHid < 2 ^ w)
    (hHpEnd : hpCur + 7 * ((applyFlatStep St heqLib hLibOK C).p (cW wIdx)).ops.length +
      2 * (((applyFlatStep St heqLib hLibOK C).p (cW wIdx)).ops.map (·.argsLen)).sum < 2 ^ w)
    (hwm : ∀ a, wm a < 2 ^ w)
    (hV : wm dvV = wIdx.val) (hP0 : wm dvP0 = srcOpsPtr) (hP1 : wm dvP1 = descPtr)
    (hP3 : wm dvP3 = dstOpsPtr) (hHp : wm dvHeap = hpCur)
    (hLibEq : ∀ wm', (∀ x, 32 ≤ x → x ∉ execFlatStepClobs →
        (x < dstOpsPtr + 4 * wIdx.val ∨ dstOpsPtr + 4 * wIdx.val + 4 ≤ x) →
        (x < hpCur ∨ 2 ^ w ≤ x) → wm' x = wm x) →
      libEqE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' libEqE = some libEq)
    {rem : ℕ} (hrem : execFlatVertexCost maxArgs w libEqE (St.children (cW wIdx)).length
      ((applyFlatStep St heqLib hLibOK C).p (cW wIdx)).ops.length ≤ rem) :
    let vOut := cW wIdx
    let pNext := (applyFlatStep St heqLib hLibOK C).p vOut
    let row := dstOpsPtr + 4 * wIdx.val
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hExecFlatStepBody libEqE) wm om rem = some (wm', om, rem') ∧
      rem - execFlatVertexCost maxArgs w libEqE (St.children vOut).length pNext.ops.length ≤ rem' ∧
      hpCur + 7 * pNext.ops.length ≤ wm' dvHeap ∧
      wm' dvHeap ≤ hpCur + 7 * pNext.ops.length + 2 * (pNext.ops.map (·.argsLen)).sum ∧
      wm' row = pNext.numIn ∧ wm' (row + 1) = pNext.numHid ∧
      wm' (row + 2) = hpCur ∧ wm' (row + 3) = pNext.ops.length ∧
      SymOpsMem wm' hpCur hpCur (wm' dvHeap) pNext.ops ∧
      (∀ x, 32 ≤ x → x ∉ epBodyClobs →
        (x < row ∨ row + 4 ≤ x) → (x < hpCur ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro vOut pNext row
  have h512 := ep_512 hw
  let ch := St.children vOut
  let nCh := ch.length
  let pK := St.pK vOut
  let childTot : Fin nCh → ℕ := fun i =>
    (C.p ((ch[i]'i.isLt).1)).numIn + (C.p ((ch[i]'i.isLt).1)).numHid
  let base0 := S'.nBits vOut + St.τ vOut + pK.numHid
  let subOps : List SymOp := (List.finRange nCh).flatMap fun i =>
    (St.copies vOut i).map
      (fun r => eqBlockOp libEq (base0 + finPrefixOff childTot i + r.1) r.2.1 r.2.2) ++
    (C.p ((ch[i]'i.isLt).1)).ops.map (shiftSymOp (base0 + finPrefixOff childTot i) 0)
  have hpN_ops : pNext.ops = pK.ops ++ subOps := rfl
  have hpN_len : pNext.ops.length = pK.ops.length + subOps.length := by
    rw [hpN_ops, List.length_append]
  have hpN_args : (pNext.ops.map (·.argsLen)).sum =
      (pK.ops.map (·.argsLen)).sum + (subOps.map (·.argsLen)).sum := by
    rw [hpN_ops, List.map_append, List.sum_append]
  have hpN_len_sum : pK.ops.length +
      ∑ i : Fin nCh, ((St.copies vOut i).length + (C.p ((ch[i]'i.isLt).1)).ops.length) =
      pNext.ops.length := (applyFlatStep_ops_length St heqLib hLibOK C vOut).symm
  change pNext.numIn + pNext.numHid < 2 ^ w at hWires
  change hpCur + 7 * pNext.ops.length + 2 * (pNext.ops.map (·.argsLen)).sum < 2 ^ w at hHpEnd
  change execFlatVertexCost maxArgs w libEqE nCh pNext.ops.length ≤ rem at hrem
  have hWires' : base0 + ∑ i : Fin nCh, childTot i < 2 ^ w := by
    have heq : pNext.numIn + pNext.numHid = base0 + ∑ i : Fin nCh, childTot i := by
      dsimp only [pNext, applyFlatStep, base0, pK, ch, nCh, childTot]
      linarith only []
    linarith only [heq, hWires]
  have hvw : wIdx.val < numW := wIdx.isLt
  rcases hDesc wIdx with ⟨hd0, hd1, hd2, hd3, hd4, hd5, hd6⟩
  let d := descPtr + 7 * wIdx.val
  let pkP := wm (d + 3)
  let chP := wm (d + 6)
  change wm (descPtr + 7 * wIdx.val) = S'.nBits vOut at hd0
  change wm (descPtr + 7 * wIdx.val + 1) = St.τ vOut at hd1
  change wm (descPtr + 7 * wIdx.val + 2) = pK.numHid at hd2
  change 0 < pK.ops.length → hpLo ≤ pkP ∧ pkP + 7 * pK.ops.length ≤ srcHpHi ∧
    SymOpsMem wm pkP hpLo srcHpHi pK.ops at hd3
  change wm (descPtr + 7 * wIdx.val + 4) = pK.ops.length at hd4
  change wm (descPtr + 7 * wIdx.val + 5) = nCh at hd5
  have hd6_bd : 0 < nCh → hpLo ≤ chP ∧ chP + 3 * nCh ≤ srcHpHi :=
    fun h0 => ⟨(hd6 h0).1, (hd6 h0).2.1⟩
  have hhpCur_w : hpCur < 2 ^ w := ep_lt_add_l (ep_lt_add_l hHpEnd)
  have hbase0_w : base0 < 2 ^ w := ep_lt_add_l hWires'
  have hCh_w : nCh < 2 ^ w := by
    by_cases h0 : 0 < nCh
    · exact ep_mul_lt_of_le (by decide) (le_trans (hd6_bd h0).2 hSrcHpCur) hhpCur_w
    · exact lt_of_le_of_lt (Nat.le_of_not_lt h0) (lt_of_lt_of_le (by decide) h512)
  -- Cost bound combining Pass1, pK clone, Pass2, and fixed overhead.
  let cCl := cloneOpStepCost maxArgs w
  let cCp := flatCopyStepCost w libEqE
  let pass2Sum := ∑ i : Fin nCh,
    (flatPass2StepCost maxArgs w libEqE (St.copies vOut i).length
      (C.p ((ch[i]'i.isLt).1)).ops.length + 174)
  have hpass2_le : pass2Sum ≤ nCh * (220 * w + 2474) +
      (∑ i : Fin nCh, ((St.copies vOut i).length + (C.p ((ch[i]'i.isLt).1)).ops.length)) *
        (cCl + cCp + 200) := by
    have h1 : ∀ i : Fin nCh,
        flatPass2StepCost maxArgs w libEqE (St.copies vOut i).length
          (C.p ((ch[i]'i.isLt).1)).ops.length + 174 ≤
        (220 * w + 2474) +
          ((St.copies vOut i).length + (C.p ((ch[i]'i.isLt).1)).ops.length) *
            (cCl + cCp + 200) := fun i => by
      dsimp only [flatPass2StepCost, cCl, cCp]
      have ha := Nat.mul_le_mul_left (St.copies vOut i).length
        (show flatCopyStepCost w libEqE + 200 ≤
          cloneOpStepCost maxArgs w + flatCopyStepCost w libEqE + 200 by omega)
      have hb := Nat.mul_le_mul_left (C.p ((ch[i]'i.isLt).1)).ops.length
        (show cloneOpStepCost maxArgs w + 200 ≤
          cloneOpStepCost maxArgs w + flatCopyStepCost w libEqE + 200 by omega)
      rw [Nat.add_mul]; omega
    calc pass2Sum
        ≤ ∑ i : Fin nCh, ((220 * w + 2474) +
            ((St.copies vOut i).length + (C.p ((ch[i]'i.isLt).1)).ops.length) *
              (cCl + cCp + 200)) := Finset.sum_le_sum fun i _ => h1 i
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
            ← Finset.sum_mul]
  have hcost_tot :
      (66 * w + 1320) + (160 + nCh * (flatPass1StepCost w + 174)) + (66 * w + 454) +
        (70 * w + 450 + pK.ops.length * (cCl + 200)) + 50 + (160 + pass2Sum) + (66 * w + 780) ≤
      execFlatVertexCost maxArgs w libEqE nCh pNext.ops.length := by
    have hpk_le : pK.ops.length * (cCl + 200) ≤ pK.ops.length * (cCl + cCp + 200) :=
      Nat.mul_le_mul_left _ (by omega)
    have hch_le : nCh * (flatPass1StepCost w + 174) + nCh * (220 * w + 2474) ≤
        nCh * (360 * w + 3700) := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (by dsimp only [flatPass1StepCost]; linarith only [])
    have hops_eq : pK.ops.length * (cCl + cCp + 200) +
        (∑ i : Fin nCh, ((St.copies vOut i).length + (C.p ((ch[i]'i.isLt).1)).ops.length)) *
          (cCl + cCp + 200) = pNext.ops.length * (cCl + cCp + 200) := by
      rw [← Nat.add_mul, hpN_len_sum]
    dsimp only [execFlatVertexCost]
    change _ ≤ (280 * w + 3600) + nCh * (360 * w + 3700) + pNext.ops.length * (cCl + cCp + 200)
    linarith
  have hR0 := ep_assoc7 (le_trans hcost_tot hrem)
  clear hpass2_le
  have h300_hp : 300 ≤ hpCur := le_trans h32_lo (le_trans hLoSrcHp hSrcHpCur)
  -- Step 1: pre9
  obtain ⟨w1, r1, e1, hr1, hw1, h1_tb, h1_a3, h1_tc, h1_tf, h1_a4, h1_cc, h1_ca, h1_te, f1⟩ :=
    ep_body_pre9
    (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) (rem := rem) hw hwm h32_desc
      (lt_trans (ep_idx_lt hvw (by decide : 6 < 7) hDescEnd) hhpCur_w)
      (by rw [← Nat.add_assoc]; exact hbase0_w)
      hP1 hV hd0 hd1 hd2 rfl hd4 hd5 rfl (ep_le_add_l hR0)
  have hR1 := ep_rem_step hR0 hr1
  have h1_hi : ∀ x, 300 ≤ x → w1 x = wm x := fun x hx =>
    f1 x (by linarith only [hx]) (ep_not_mem_300 (by decide) hx)
  -- Step 2: hFlatPass1
  obtain ⟨w2, r2, e2, hr2, h2_te, f2⟩ := evalMemStmt_hFlatPass1
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r1) hw
    srcOpsPtr chP nCh numV pK.ops.length pNext.ops.length
    (fun i => oldCV.symm ((ch[i]'i.isLt).1))
    (fun i => (St.copies vOut i).length)
    (fun v => (C.p (oldCV v)).ops.length)
    (by
      have h := hpN_len_sum
      convert h using 3 with i
      rw [oldCV.apply_symm_apply])
    hCh_w (ep_mul_lt_of_add (by decide) hHpEnd)
    (fun hp => by
      obtain ⟨ha, hb⟩ := hd6_bd hp
      exact ⟨le_trans h32_lo ha, lt_of_le_of_lt (le_trans hb hSrcHpCur) hhpCur_w⟩)
    h32_src (lt_of_le_of_lt hSrcEnd hhpCur_w)
    (fun i => by
      have hp : 0 < nCh := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
      have ha : 300 ≤ chP := le_trans h32_lo (hd6_bd hp).1
      have hci := (hd6 hp).2.2 i
      exact ⟨(h1_hi _ (le_trans ha (Nat.le_add_right _ _))).trans hci.1,
        (h1_hi _ (by linarith only [ha])).trans hci.2.2⟩)
    (fun v => (h1_hi _ (by linarith only [h32_src])).trans (hOpsArr v).2.2.2.2.2)
    hw1 ((f1 _ (by decide) (by decide)).trans hP0) h1_ca h1_cc h1_te
    (ep_le_add_l hR1)
  have hR2 := ep_rem_step hR1 hr2
  have hw2 := (evalMemStmt_props w R A u Dc (by linarith only [hw]) r1 _ w1 om w2 om r2 e2 hw1).2
  have h2_hi : ∀ x, 300 ≤ x → w2 x = wm x := fun x hx =>
    (f2 x (by linarith only [hx]) (ep_not_mem_300 (by decide) hx)).trans (h1_hi x hx)
  -- Step 3: mid6
  obtain ⟨w3, r3, e3, hr3, hw3, h3_od, h3_op, h3_hp, h3_sp, h3_sc, h3_wo, f3⟩ :=
    ep_body_mid6 (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r2) hw hw2
      (ep_lt_add_l hHpEnd)
      ((f2 _ (by decide) (by decide)).trans ((f1 _ (by decide) (by decide)).trans hHp))
      h2_te ((f2 _ (by decide) (by decide)).trans h1_tf)
      ((f2 _ (by decide) (by decide)).trans h1_a4) (ep_le_add_l hR2)
  have hR3 := ep_rem_step hR2 hr3
  have h3_hi : ∀ x, 300 ≤ x → w3 x = wm x := fun x hx =>
    (f3 x (by linarith only [hx]) (ep_not_mem_300 (by decide) hx)).trans (h2_hi x hx)
  -- Step 4: clone pK.ops (wireOff = 0)
  let hpArgs0 := hpCur + 7 * pNext.ops.length
  obtain ⟨w4, r4, e4, hr4, hw4, h4_op, h4_lo, h4_hi_bd, h4_sym, f4⟩ :=
    ep_if_clone
    (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) (rem := r3) hw pkP srcHpHi hpCur 0 hpLo hpArgs0 maxArgs pK.ops
      (hArgsK vOut) hSrcHpCur (by dsimp only [hpArgs0]; linarith only [hpN_len])
      (fun hp => by
        obtain ⟨a, b, c⟩ := hd3 hp
        exact ⟨a, b, symOpsMem_frame c (fun x hx _ => h3_hi x (le_trans (le_trans h32_lo a) hx))
          (fun x hx _ => h3_hi x (le_trans h32_lo hx))⟩)
      (ep_wire_of_wf (St.pK_wf vOut) (St.pK_trie vOut) (by
        have hni : pK.numIn = S'.nBits vOut + St.τ vOut := St.pK_numIn vOut
        change 0 + (pK.numIn + pK.numHid) < 2 ^ w
        rw [Nat.zero_add, hni]; exact hbase0_w))
      (lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 2
        (by rw [hpN_args]; exact Nat.le_add_right _ _)) _) hHpEnd)
      hw3 h3_sp h3_sc h3_op h3_wo h3_hp h32_lo
      (ep_le_add_l hR3)
  have hR4 := ep_rem_step hR3 hr4
  have h4_sym' : SymOpsMem w4 hpCur hpArgs0 (w4 dvHeap) pK.ops := by
    have hmap : pK.ops.map (shiftSymOp 0 0) = pK.ops := by
      conv_rhs => rw [← List.map_id pK.ops]
      exact List.map_congr_left fun op _ => shiftSymOp_zero op
    rwa [hmap] at h4_sym
  -- Step 5: dvHidSum := 0
  obtain ⟨w5, r5, e5, hr5, hw5, h5_hs, f5⟩ := ep_a_const
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw dvHidSum 0 r4
    hw4 (lt_of_lt_of_le (by decide) h512) (ep_le_add_l hR4)
  have hR5 := ep_rem_step hR4 hr5
  let hp1 := w4 dvHeap
  have h5_hp : w5 dvHeap = hp1 := f5 _ (by decide) (by decide)
  have hk5 : ∀ x, 32 ≤ x → x ∉ (epBodyPreClobs ++ flatPass1Clobs ++ epBodyMidClobs ++
        cloneOpsRangeClobbers ++ [dvHidSum]) →
      (x < hpCur ∨ hp1 ≤ x) → w5 x = wm x := fun x hx hnt hrg =>
    (f5 x hx (ep_ne_of_not_mem (by decide) hnt)).trans
      ((f4 x hx (ep_not_mem_sub (by decide) hnt)
        (by rcases hrg with h | h
            · exact Or.inl h
            · exact Or.inr (by
                have : hpCur + 7 * pNext.ops.length ≤ hp1 := h4_lo
                linarith only [h, this, hpN_len]))
        (by rcases hrg with h | h
            · exact Or.inl (by dsimp only [hpArgs0]; linarith only [h])
            · exact Or.inr h)).trans
        ((f3 x hx (ep_not_mem_sub (by decide) hnt)).trans
          ((f2 x hx (ep_not_mem_sub (by decide) hnt)).trans
            (f1 x hx (ep_not_mem_sub (by decide) hnt)))))
  have h5_low : ∀ x, 300 ≤ x → x < hpCur → w5 x = wm x := fun x hx1 hx2 =>
    hk5 x (by linarith only [hx1]) (ep_not_mem_300 (by decide) hx1) (Or.inl hx2)
  have h5_from1 : ∀ s, 32 ≤ s → s < 260 →
      s ∉ (flatPass1Clobs ++ epBodyMidClobs ++ cloneOpsRangeClobbers ++ [dvHidSum]) →
      w5 s = w1 s := fun s hs1 hs2 hnt =>
    (f5 s hs1 (ep_ne_of_not_mem (by decide) hnt)).trans
      ((f4 s hs1 (ep_not_mem_sub (by decide) hnt)
        (Or.inl (by linarith only [hs2, h300_hp]))
        (Or.inl (by dsimp only [hpArgs0]; linarith only [hs2, h300_hp]))).trans
        ((f3 s hs1 (ep_not_mem_sub (by decide) hnt)).trans
          (f2 s hs1 (ep_not_mem_sub (by decide) hnt))))
  -- Step 6: hFlatPass2
  let baseOp2 := hpCur + 7 * pK.ops.length
  obtain ⟨w6, r6, e6, hr6, _, h6_hs, h6_lo, h6_hi, h6_sym, f6⟩ :=
    ep_flatPass2_fresh
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r5) hw libEqE libEq C St vOut numV
      oldCV srcOpsPtr chP baseOp2 hpLo srcHpHi hp1 maxArgs base0 hdEq hvEq
      (fun i => hArgsC _) h32_lo hLoSrcHp (by dsimp only [baseOp2]; linarith only [hSrcHpCur])
      h32_src (by dsimp only [baseOp2]; linarith only [hSrcEnd])
      (opsArrMem_frame oldCV hOpsArr
        (fun x hx1 hx2 => h5_low x (le_trans h32_src hx1) (lt_of_lt_of_le hx2 hSrcEnd))
        (fun x hx1 hx2 => h5_low x (le_trans h32_lo hx1) (lt_of_lt_of_le hx2 hSrcHpCur)))
      hd6_bd
      (fun i => by
        have hpos : 0 < nCh := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
        obtain ⟨hlo_c, hhi_c⟩ := hd6_bd hpos
        have hi : i.val < nCh := i.isLt
        obtain ⟨c0, c1, c2⟩ := (hd6 hpos).2.2 i
        have hc1_eq : w5 (chP + 3 * i.val + 1) = wm (chP + 3 * i.val + 1) :=
          h5_low _ (by linarith only [h32_lo, hlo_c]) (by linarith only [hhi_c, hi, hSrcHpCur])
        refine ⟨(h5_low _ (by linarith only [h32_lo, hlo_c])
            (by linarith only [hhi_c, hi, hSrcHpCur])).trans c0,
          fun hp => ?_,
          (h5_low _ (by linarith only [h32_lo, hlo_c])
            (by linarith only [hhi_c, hi, hSrcHpCur])).trans c2⟩
        obtain ⟨p0, p1, pj⟩ := c1 hp
        rw [hc1_eq]
        exact ⟨p0, p1, fun j => by
          have hj := j.isLt
          exact ⟨(h5_low _ (by linarith only [h32_lo, p0])
              (by linarith only [p1, hj, hSrcHpCur])).trans (pj j).1,
            (h5_low _ (by linarith only [h32_lo, p0])
              (by linarith only [p1, hj, hSrcHpCur])).trans (pj j).2.1,
            (h5_low _ (by linarith only [h32_lo, p0])
              (by linarith only [p1, hj, hSrcHpCur])).trans (pj j).2.2⟩⟩)
      rfl hWires' hCh_w
      (by
        change hpCur + 7 * pK.ops.length + 7 * subOps.length ≤ w4 dvHeap
        have h4l : hpCur + 7 * pNext.ops.length ≤ w4 dvHeap := h4_lo
        linarith only [hpN_len, h4l])
      (by
        change w4 dvHeap + 2 * (subOps.map (·.argsLen)).sum < 2 ^ w
        have h4h : w4 dvHeap ≤ hpCur + 7 * pNext.ops.length + 2 * (pK.ops.map (·.argsLen)).sum :=
          h4_hi_bd
        linarith only [h4h, hpN_args, hHpEnd])
      hw5 ((hk5 _ (by decide) (by decide) (Or.inl (ep_lt_300 (by decide) h300_hp))).trans hP0)
      ((h5_from1 _ (by decide) (by decide) (by decide)).trans h1_ca)
      ((h5_from1 _ (by decide) (by decide) (by decide)).trans h1_cc)
      (by
        rw [h5_from1 _ (by decide) (by decide) (by decide), h1_tc]
        dsimp only [base0]; linarith only [])
      h5_hs ((f5 _ (by decide) (by decide)).trans h4_op) h5_hp
      (fun w' hk => hLibEq w' fun x hx hnt _ hrH => by
        have h4l : hpCur ≤ hp1 := by
          change hpCur ≤ w4 dvHeap
          have : hpCur + 7 * pNext.ops.length ≤ w4 dvHeap := h4_lo; linarith only [this]
        have h4u : hp1 < 2 ^ w :=
          lt_of_le_of_lt h4_hi_bd (lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 2
            (by rw [hpN_args]; exact Nat.le_add_right _ _)) _) hHpEnd)
        exact (hk x hx (ep_not_mem_sub (by decide) hnt)
          (by rcases hrH with h | h
              · exact Or.inl (by dsimp only [baseOp2]; linarith only [h])
              · exact Or.inr (by linarith only [h, h4u]))
          (by rcases hrH with h | h
              · exact Or.inl (lt_of_lt_of_le h h4l)
              · exact Or.inr h)).trans
          (hk5 x hx (ep_not_mem_sub (by decide) hnt)
            (by rcases hrH with h | h
                · exact Or.inl h
                · exact Or.inr (by linarith only [h, h4u]))))
      (ep_le_add_l hR5)
  have hR6 := ep_rem_step hR5 hr6
  have hw6 := (evalMemStmt_props w R A u Dc (by linarith only [hw]) r5 _ w5 om w6 om r6 e6 hw5).2
  have hhpCur_hp1 : hpCur + 7 * pNext.ops.length ≤ hp1 := h4_lo
  have h6_reg : ∀ s, 32 ≤ s → s < 260 → s ∉ flatPass2Clobs → w6 s = w5 s :=
    fun s hs1 hs2 hnt => f6 s hs1 hnt
      (Or.inl (by dsimp only [baseOp2]; linarith only [hs2, h300_hp]))
      (Or.inl (by linarith only [hs2, h300_hp, hhpCur_hp1]))
  -- Step 7: post5
  have h6_od : w6 dvOpsDst = hpCur := (h6_reg _ (by decide) (by decide) (by decide)).trans
    ((f5 _ (by decide) (by decide)).trans
      ((f4 _ (by decide) (by decide) (Or.inl (ep_lt_300 (by decide) h300_hp))
        (Or.inl (ep_lt_300 (by decide) (by dsimp only [hpArgs0]; linarith only [h300_hp])))).trans
        h3_od))
  have h6_te : w6 dvTmpE = pNext.ops.length := (h6_reg _ (by decide) (by decide) (by decide)).trans
    ((f5 _ (by decide) (by decide)).trans
      ((f4 _ (by decide) (by decide) (Or.inl (ep_lt_300 (by decide) h300_hp))
        (Or.inl (ep_lt_300 (by decide) (by dsimp only [hpArgs0]; linarith only [h300_hp])))).trans
        ((f3 _ (by decide) (by decide)).trans h2_te)))
  obtain ⟨w7, r7, e7, hr7, hr_0, hr_1, hr_2, hr_3, f7⟩ :=
    ep_body_post5 (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r6) hw hw6 h32_dst
      (lt_trans (ep_idx_lt hvw (by decide : 3 < 4) hDstEnd) hhpCur_w)
      (ep_lt_add4 hWires')
      ((h6_reg _ (by decide) (by decide) (by decide)).trans
        ((hk5 _ (by decide) (by decide) (Or.inl (ep_lt_300 (by decide) h300_hp))).trans hP3))
      ((h6_reg _ (by decide) (by decide) (by decide)).trans
        ((hk5 _ (by decide) (by decide) (Or.inl (ep_lt_300 (by decide) h300_hp))).trans hV))
      ((h6_reg _ (by decide) (by decide) (by decide)).trans
        ((h5_from1 _ (by decide) (by decide) (by decide)).trans h1_tb))
      ((h6_reg _ (by decide) (by decide) (by decide)).trans
        ((h5_from1 _ (by decide) (by decide) (by decide)).trans h1_a3))
      h6_hs h6_od h6_te hR6
  -- Stitch evaluation
  have hev_47 := ep_mSeq_cons hw hw3 e4 (ep_mSeq_cons hw hw4 e5 (ep_mSeq_cons hw hw5 e6 e7))
  have hev_37 := ep_mSeq_app hw (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hw2 e3 hev_47
  have hev_27 := ep_mSeq_cons hw hw1 e2 hev_37
  have hev_all : evalMemStmt w R A u Dc (hExecFlatStepBody libEqE) wm om rem =
      some (w7, om, r7) :=
    ep_mSeq_app hw (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hwm e1 hev_27
  have h7_hp : w7 dvHeap = w6 dvHeap :=
    f7 _ (by decide) (by decide) (Or.inl (ep_lt_300 (by decide) (by linarith only [h32_dst])))
  have h76_ge : ∀ x, hpCur ≤ x → w7 x = w6 x := fun x hx =>
    f7 x (by linarith only [h300_hp, hx])
      (ep_ne_300 (by decide) (le_trans h300_hp hx)).symm
      (Or.inr (by linarith only [hDstEnd, hvw, hx]))
  have hpk7 : SymOpsMem w7 hpCur hpCur (w7 dvHeap) pK.ops :=
    symOpsMem_mono (by dsimp only [hpArgs0]; linarith only []) (by rw [h7_hp]; exact h6_lo)
      (symOpsMem_frame h4_sym'
        (fun x hx1 hx2 => (h76_ge x hx1).trans
          ((f6 x (by linarith only [h300_hp, hx1])
            (ep_not_mem_300 (by decide) (le_trans h300_hp hx1))
            (Or.inl hx2) (Or.inl (by linarith only [hx2, hpN_len, hhpCur_hp1]))).trans
            (f5 x (by linarith only [h300_hp, hx1])
              (ep_ne_300 (by decide) (le_trans h300_hp hx1)).symm)))
        (fun x hx1 hx2 => by
          have hx_c : hpCur + 7 * pNext.ops.length ≤ x := hx1
          exact (h76_ge x (by linarith only [hx_c])).trans
            ((f6 x (by linarith only [h300_hp, hx_c])
              (ep_not_mem_300 (by decide) (by linarith only [h300_hp, hx_c]))
              (Or.inr (by
                change hpCur + 7 * pK.ops.length + 7 * subOps.length ≤ x
                linarith only [hx_c, hpN_len])) (Or.inl hx2)).trans
              (f5 x (by linarith only [h300_hp, hx_c])
                (ep_ne_300 (by decide) (by linarith only [h300_hp, hx_c])).symm))))
  have hsub7 : SymOpsMem w7 baseOp2 hpCur (w7 dvHeap) subOps := by
    rw [h7_hp]
    exact symOpsMem_mono (by linarith only [hhpCur_hp1]) le_rfl
      (symOpsMem_frame h6_sym
        (fun x hx1 _ => h76_ge x (by dsimp only [baseOp2] at hx1; linarith only [hx1]))
        (fun x hx1 _ => h76_ge x (by linarith only [hhpCur_hp1, hx1])))
  have hsym7 : SymOpsMem w7 hpCur hpCur (w7 dvHeap) pNext.ops := by
    rw [hpN_ops]; exact symOpsMem_append_eq hpk7 hsub7
  have hrem_out : rem - execFlatVertexCost maxArgs w libEqE nCh pNext.ops.length ≤ r7 :=
    ep_sub7 hcost_tot hr1 hr2 hr3 hr4 hr5 hr6 hr7
  have h4h : hp1 ≤ hpCur + 7 * pNext.ops.length + 2 * (pK.ops.map (·.argsLen)).sum := h4_hi_bd
  have h6h : w6 dvHeap ≤ hp1 + 2 * (subOps.map (·.argsLen)).sum := h6_hi
  refine ⟨w7, r7, hev_all, hrem_out,
    by rw [h7_hp]; linarith only [hhpCur_hp1, h6_lo],
    by rw [h7_hp]; linarith only [h4h, h6h, hpN_args],
    hr_0, hr_1, hr_2, hr_3, hsym7, fun x hx hnt hrR hrH => ?_⟩
  rw [h7_hp] at hrH
  exact (f7 x hx (ep_ne_of_not_mem (by decide) hnt) hrR).trans
    ((f6 x hx (ep_not_mem_sub (by decide) hnt)
      (by rcases hrH with h | h
          · exact Or.inl (by dsimp only [baseOp2]; linarith only [h])
          · exact Or.inr (by
              change hpCur + 7 * pK.ops.length + 7 * subOps.length ≤ x
              linarith only [h, h6_lo, hhpCur_hp1, hpN_len]))
      (by rcases hrH with h | h
          · exact Or.inl (by linarith only [h, hhpCur_hp1])
          · exact Or.inr h)).trans
      (hk5 x hx (ep_not_mem_sub (by decide) hnt)
        (by rcases hrH with h | h
            · exact Or.inl h
            · exact Or.inr (le_trans h6_lo h))))

lemma evalMemStmt_hExecFlatStepBody {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (libEqE : HExpr) (libEq : ℕ)
    {sh sh' : FGShape} {D : LocalData sh sh'} {S : CanonSlots sh} {S' : CanonSlots sh'}
    {lib : List TermCircuit} (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    {F : sh.Factors} (C : CanonSymFactors S F lib)
    (St : FlatStep D S S' lib libEq)
    {numV numW : ℕ} (oldCV : Fin numV ≃ sh.Pos) (cW : Fin numW ≃ sh'.Pos)
    (wIdx : Fin numW)
    (srcOpsPtr descPtr dstOpsPtr hpLo srcHpHi hpCur maxArgs : ℕ)
    (hdEq : libEqE.depth ≤ 31) (hvEq : libEqE.VarsIn 32 (2 ^ w))
    (hArgsC : ∀ v, ∀ op ∈ (C.p v).ops, op.argsLen ≤ maxArgs)
    (hArgsK : ∀ w', ∀ op ∈ (St.pK w').ops, op.argsLen ≤ maxArgs)
    (_hArgs_half : maxArgs < 2 ^ (w - 1))
    (h32_lo : 300 ≤ hpLo) (hLoSrcHp : hpLo ≤ srcHpHi) (hSrcHpCur : srcHpHi ≤ hpCur)
    (h32_src : 300 ≤ srcOpsPtr) (hSrcEnd : srcOpsPtr + 4 * numV ≤ hpCur)
    (h32_desc : 300 ≤ descPtr) (hDescEnd : descPtr + 7 * numW ≤ hpCur)
    (h32_dst : 300 ≤ dstOpsPtr) (hDstEnd : dstOpsPtr + 4 * numW ≤ hpCur)
    (_hDstDisjSrc : srcOpsPtr + 4 * numV ≤ dstOpsPtr ∨ dstOpsPtr + 4 * numW ≤ srcOpsPtr)
    (_hDstDisjDesc : descPtr + 7 * numW ≤ dstOpsPtr ∨ dstOpsPtr + 4 * numW ≤ descPtr)
    (_hDstDisjHp : srcHpHi ≤ dstOpsPtr ∨ dstOpsPtr + 4 * numW ≤ hpLo)
    {wm om : ℕ → ℕ}
    (hOpsArr : OpsArrMem wm srcOpsPtr numV oldCV C hpLo srcHpHi)
    (hDesc : StepDescMem wm descPtr numW St oldCV cW hpLo srcHpHi)
    (hWires : ((applyFlatStep St heqLib hLibOK C).p (cW wIdx)).numIn +
      ((applyFlatStep St heqLib hLibOK C).p (cW wIdx)).numHid < 2 ^ w)
    (hHpEnd : hpCur + 7 * ((applyFlatStep St heqLib hLibOK C).p (cW wIdx)).ops.length +
      2 * (((applyFlatStep St heqLib hLibOK C).p (cW wIdx)).ops.map (·.argsLen)).sum < 2 ^ w)
    (hwm : ∀ a, wm a < 2 ^ w)
    (hV : wm dvV = wIdx.val) (hP0 : wm dvP0 = srcOpsPtr) (hP1 : wm dvP1 = descPtr)
    (hP3 : wm dvP3 = dstOpsPtr) (hHp : wm dvHeap = hpCur)
    (hLibEq : ∀ wm', (∀ x, 32 ≤ x → x ∉ execFlatStepClobs →
        (x < dstOpsPtr + 4 * wIdx.val ∨ dstOpsPtr + 4 * wIdx.val + 4 ≤ x) →
        (x < hpCur ∨ 2 ^ w ≤ x) → wm' x = wm x) →
      libEqE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' libEqE = some libEq)
    {rem : ℕ} (hrem : execFlatVertexCost maxArgs w libEqE (St.children (cW wIdx)).length
      ((applyFlatStep St heqLib hLibOK C).p (cW wIdx)).ops.length ≤ rem) :
    let vOut := cW wIdx
    let pNext := (applyFlatStep St heqLib hLibOK C).p vOut
    let row := dstOpsPtr + 4 * wIdx.val
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hExecFlatStepBody libEqE) wm om rem = some (wm', om, rem') ∧
      rem - execFlatVertexCost maxArgs w libEqE (St.children vOut).length pNext.ops.length ≤ rem' ∧
      hpCur + 7 * pNext.ops.length ≤ wm' dvHeap ∧
      wm' dvHeap ≤ hpCur + 7 * pNext.ops.length + 2 * (pNext.ops.map (·.argsLen)).sum ∧
      wm' row = pNext.numIn ∧ wm' (row + 1) = pNext.numHid ∧
      wm' (row + 2) = hpCur ∧ wm' (row + 3) = pNext.ops.length ∧
      SymOpsMem wm' hpCur hpCur (wm' dvHeap) pNext.ops ∧
      (∀ x, 32 ≤ x → x ∉ execFlatStepClobs →
        (x < row ∨ row + 4 ≤ x) → (x < hpCur ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  obtain ⟨wm', rem', he, hr, hlo, hhi, r0, r1, r2, r3, hs, hk⟩ :=
    ep_execFlatStepBody_aux
    (R := R) (A := A) (u := u) (Dc := Dc)
    (om := om) hw libEqE libEq heqLib hLibOK C St oldCV cW wIdx
      srcOpsPtr descPtr dstOpsPtr hpLo srcHpHi hpCur maxArgs hdEq hvEq hArgsC hArgsK
      h32_lo hLoSrcHp hSrcHpCur h32_src hSrcEnd h32_desc hDescEnd h32_dst hDstEnd
      hOpsArr hDesc hWires hHpEnd hwm hV hP0 hP1 hP3 hHp hLibEq hrem
  exact ⟨wm', rem', he, hr, hlo, hhi, r0, r1, r2, r3, hs,
    fun x hx hnt => hk x hx (ep_not_mem_sub (by decide) hnt)⟩

lemma evalMemStmt_hExecFlatStep {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (libEqE : HExpr) (libEq : ℕ)
    {sh sh' : FGShape} {D : LocalData sh sh'} {S : CanonSlots sh} {S' : CanonSlots sh'}
    {lib : List TermCircuit} (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    {F : sh.Factors} (C : CanonSymFactors S F lib)
    (St : FlatStep D S S' lib libEq)
    {numV numW : ℕ} (oldCV : Fin numV ≃ sh.Pos) (cW : Fin numW ≃ sh'.Pos)
    (srcOpsPtr descPtr dstOpsPtr hpLo srcHpHi hpStart maxArgs : ℕ)
    (hdEq : libEqE.depth ≤ 31) (hvEq : libEqE.VarsIn 32 (2 ^ w))
    (hArgsC : ∀ v, ∀ op ∈ (C.p v).ops, op.argsLen ≤ maxArgs)
    (hArgsK : ∀ w', ∀ op ∈ (St.pK w').ops, op.argsLen ≤ maxArgs)
    (_hArgs_half : maxArgs < 2 ^ (w - 1))
    (h32_lo : 300 ≤ hpLo) (hLoSrcHp : hpLo ≤ srcHpHi) (hSrcDisj : srcHpHi ≤ hpStart)
    (h32_src : 300 ≤ srcOpsPtr) (hSrcEnd : srcOpsPtr + 4 * numV ≤ hpStart)
    (h32_desc : 300 ≤ descPtr) (hDescEnd : descPtr + 7 * numW ≤ hpStart)
    (h32_dst : 300 ≤ dstOpsPtr) (hDstEnd : dstOpsPtr + 4 * numW ≤ hpStart)
    (hDstDisjSrc : srcOpsPtr + 4 * numV ≤ dstOpsPtr ∨ dstOpsPtr + 4 * numW ≤ srcOpsPtr)
    (hDstDisjDesc : descPtr + 7 * numW ≤ dstOpsPtr ∨ dstOpsPtr + 4 * numW ≤ descPtr)
    (hDstDisjHp : srcHpHi ≤ dstOpsPtr ∨ dstOpsPtr + 4 * numW ≤ hpLo)
    {wm om : ℕ → ℕ}
    (hOpsArr : OpsArrMem wm srcOpsPtr numV oldCV C hpLo srcHpHi)
    (hDesc : StepDescMem wm descPtr numW St oldCV cW hpLo srcHpHi)
    (hNumW_w : numW < 2 ^ w)
    (hWires : ∀ w', ((applyFlatStep St heqLib hLibOK C).p w').numIn +
      ((applyFlatStep St heqLib hLibOK C).p w').numHid < 2 ^ w)
    (hHpEnd : hpStart + ∑ wIdx : Fin numW,
      (7 * ((applyFlatStep St heqLib hLibOK C).p (cW wIdx)).ops.length +
        2 * (((applyFlatStep St heqLib hLibOK C).p (cW wIdx)).ops.map (·.argsLen)).sum) < 2 ^ w)
    (hwm : ∀ a, wm a < 2 ^ w)
    (hP0 : wm dvP0 = srcOpsPtr) (hP1 : wm dvP1 = descPtr)
    (hP2 : wm dvP2 = numW) (hP3 : wm dvP3 = dstOpsPtr) (hHp : wm dvHeap = hpStart)
    (hLibEq : ∀ wm', (∀ x, 32 ≤ x → x ∉ execFlatStepClobs →
        (x < dstOpsPtr ∨ dstOpsPtr + 4 * numW ≤ x) → (x < hpStart ∨ 2 ^ w ≤ x) → wm' x = wm x) →
      libEqE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' libEqE = some libEq)
    {rem : ℕ} (hrem : execFlatStepCost numW
      (∑ wIdx : Fin numW, (St.children (cW wIdx)).length)
      (∑ wIdx : Fin numW, ((applyFlatStep St heqLib hLibOK C).p (cW wIdx)).ops.length)
      maxArgs w libEqE ≤ rem) :
    let Cnext := applyFlatStep St heqLib hLibOK C
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hExecFlatStep libEqE) wm om rem = some (wm', om, rem') ∧
      rem - execFlatStepCost numW (∑ wIdx : Fin numW, (St.children (cW wIdx)).length)
        (∑ wIdx : Fin numW, (Cnext.p (cW wIdx)).ops.length) maxArgs w libEqE ≤ rem' ∧
      hpStart ≤ wm' dvHeap ∧
      wm' dvHeap ≤ hpStart + ∑ wIdx : Fin numW,
        (7 * (Cnext.p (cW wIdx)).ops.length + 2 * ((Cnext.p (cW wIdx)).ops.map (·.argsLen)).sum) ∧
      OpsArrMem wm' dstOpsPtr numW cW Cnext hpStart (wm' dvHeap) ∧
      (∀ x, 32 ≤ x → x ∉ execFlatStepClobs →
        (x < dstOpsPtr ∨ dstOpsPtr + 4 * numW ≤ x) →
        (x < hpStart ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro Cnext
  have h512 := ep_512 hw
  let vSz : Fin numW → ℕ := fun k =>
    7 * (Cnext.p (cW k)).ops.length + 2 * ((Cnext.p (cW k)).ops.map (·.argsLen)).sum
  let stepC : ℕ → ℕ := fun q =>
    if hq : q < numW then
      execFlatVertexCost maxArgs w libEqE (St.children (cW ⟨q, hq⟩)).length
        (Cnext.p (cW ⟨q, hq⟩)).ops.length
    else 0
  let RowOK : (ℕ → ℕ) → ℕ → Fin numW → Prop := fun wm' hpHi k =>
    let p := Cnext.p (cW k)
    let row := dstOpsPtr + 4 * k.val
    wm' row = p.numIn ∧ wm' (row + 1) = p.numHid ∧
    hpStart ≤ wm' (row + 2) ∧ wm' (row + 2) + 7 * p.ops.length ≤ hpHi ∧
    SymOpsMem wm' (wm' (row + 2)) hpStart hpHi p.ops ∧ wm' (row + 3) = p.ops.length
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun n wm' =>
    n ≤ numW ∧ wm' dvVBnd = numW ∧ wm' dvV = numW - n ∧
    hpStart ≤ wm' dvHeap ∧ wm' dvHeap ≤ hpStart + finPrefixTake vSz (numW - n) ∧
    (∀ k : Fin numW, k.val < numW - n → RowOK wm' (wm' dvHeap) k) ∧
    (∀ x, 32 ≤ x → x ∉ execFlatStepClobs →
      (x < dstOpsPtr ∨ dstOpsPtr + 4 * (numW - n) ≤ x) →
      (x < hpStart ∨ wm' dvHeap ≤ x) → wm' x = wm x)
  have hfr : ∀ n w1 w2, (∀ x, 32 ≤ x → w1 x = w2 x) → Inv n w1 → Inv n w2 := by
    intro _ w1 w2 heq ⟨hn, hb, hv, hlo, hhi, hrows, hk⟩
    have hhp : w2 dvHeap = w1 dvHeap := (heq _ (by decide)).symm
    refine ⟨hn, (heq _ (by decide)).symm.trans hb, (heq _ (by decide)).symm.trans hv,
      hhp ▸ hlo, hhp ▸ hhi, fun k hklt => ?_,
      fun x hx hnt hrD hrH => (heq x hx).symm.trans (hk x hx hnt hrD (hhp ▸ hrH))⟩
    obtain ⟨r0, r1, r2, r3, r4, r5⟩ := hrows k hklt
    have hr2 : w2 (dstOpsPtr + 4 * k.val + 2) = w1 (dstOpsPtr + 4 * k.val + 2) :=
      (heq _ (by omega)).symm
    refine ⟨(heq _ (by omega)).symm.trans r0, (heq _ (by omega)).symm.trans r1,
      by rw [hr2]; exact r2, by rw [hr2, hhp]; exact r3, ?_, (heq _ (by omega)).symm.trans r5⟩
    rw [hr2, hhp]
    exact symOpsMem_frame r4 (fun x _ _ => (heq x (by omega)).symm)
      (fun x _ _ => (heq x (by omega)).symm)
  have hinit : ∀ w2, (∀ x, 32 ≤ x → w2 x =
      Function.update (Function.update wm dvV 0) dvVBnd numW x) → Inv (numW - 0) w2 := by
    intro w2 h2
    have hhp2 : w2 dvHeap = hpStart := by
      rw [h2 _ (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), hHp]
    refine ⟨Nat.sub_le _ _, ?_, ?_, hhp2 ▸ le_rfl,
      by rw [hhp2, Nat.sub_zero, Nat.sub_self, finPrefixTake_zero, Nat.add_zero],
      fun _ hk => by omega, fun x hx hnt _ _ => ?_⟩
    · rw [h2 _ (by decide), Function.update_self]
    · rw [h2 _ (by decide), Function.update_of_ne (by decide), Function.update_self]; omega
    · rw [h2 x hx, Function.update_of_ne (ep_ne_of_not_mem (by decide) hnt),
        Function.update_of_ne (ep_ne_of_not_mem (by decide) hnt)]
  have hlo : ∀ n wm', Inv n wm' → wm' dvVBnd = numW ∧ wm' dvV = numW - n ∧
      (0 < n → wm' dvV < numW) := fun _ _ ⟨_, hb, hv, _⟩ => ⟨hb, hv, fun _ => by omega⟩
  have hstep : ∀ n wm' om' rem', 0 < n → n ≤ numW - 0 → Inv n wm' → (∀ a, wm' a < 2 ^ w) →
      stepC (numW - n) ≤ rem' →
      ∃ wm1 om1 rem1,
        evalMemStmt w R A u Dc (hExecFlatStepBody libEqE) wm' om' rem' = some (wm1, om1, rem1) ∧
        rem' - stepC (numW - n) ≤ rem1 ∧
        wm1 dvV = wm' dvV ∧ wm1 dvVBnd = wm' dvVBnd ∧
        Inv (n - 1) (Function.update wm1 dvV (wm' dvV + 1)) := by
    intro n wm' om' rem' hn_pos _ ⟨hn_le, hwb, hwv, hhp_lo, hhp_hi, hrows, hkeep⟩ hwm' hrem'
    let q := numW - n
    have hq : q < numW := by omega
    change wm' dvHeap ≤ hpStart + finPrefixTake vSz q at hhp_hi
    have hHpEnd' : hpStart + ∑ k : Fin numW, vSz k < 2 ^ w := hHpEnd
    let qF : Fin numW := ⟨q, hq⟩
    have hqF_val : qF.val = q := rfl
    have hsc : stepC (numW - n) = execFlatVertexCost maxArgs w libEqE
        (St.children (cW qF)).length (Cnext.p (cW qF)).ops.length := dif_pos hq
    rw [hsc] at hrem' ⊢
    have hft_s := finPrefixTake_succ vSz hq
    have hvSz_q : vSz ⟨q, hq⟩ = 7 * (Cnext.p (cW qF)).ops.length +
        2 * ((Cnext.p (cW qF)).ops.map (·.argsLen)).sum := rfl
    rw [hvSz_q] at hft_s
    have hft_le := ep_finPrefixTake_le vSz (q + 1)
    let hpCur := wm' dvHeap
    have hhp_next : hpCur + 7 * (Cnext.p (cW qF)).ops.length +
        2 * ((Cnext.p (cW qF)).ops.map (·.argsLen)).sum < 2 ^ w := by
      dsimp only [hpCur]; linarith only [hhp_hi, hft_s, hft_le, hHpEnd']
    have hkeep_src : ∀ x, srcOpsPtr ≤ x → x < srcOpsPtr + 4 * numV → wm' x = wm x :=
      fun x _ _ => hkeep x (by omega) (ep_not_mem_300 (by decide) (by omega))
        (by rcases hDstDisjSrc with h | h <;> omega) (Or.inl (by omega))
    have hkeep_desc : ∀ x, descPtr ≤ x → x < descPtr + 7 * numW → wm' x = wm x :=
      fun x _ _ => hkeep x (by omega) (ep_not_mem_300 (by decide) (by omega))
        (by rcases hDstDisjDesc with h | h <;> omega) (Or.inl (by omega))
    have hkeep_hp : ∀ x, hpLo ≤ x → x < srcHpHi → wm' x = wm x :=
      fun x _ _ => hkeep x (by omega) (ep_not_mem_300 (by decide) (by omega))
        (by rcases hDstDisjHp with h | h <;> omega) (Or.inl (by omega))
    have hreg : ∀ s, 32 ≤ s → s < 260 → s ∉ execFlatStepClobs → wm' s = wm s :=
      fun s hs1 hs2 hnt => hkeep s hs1 hnt (Or.inl (by omega)) (Or.inl (by omega))
    obtain ⟨w1, r1, e1, hr1, h1_lo, h1_hi, rr0, rr1, rr2, rr3, h1_sym, f1⟩ :=
      ep_execFlatStepBody_aux
      (R := R) (A := A) (u := u) (Dc := Dc)
      (om := om') hw libEqE libEq heqLib hLibOK C St oldCV cW qF
        srcOpsPtr descPtr dstOpsPtr hpLo srcHpHi hpCur maxArgs hdEq hvEq hArgsC hArgsK
        h32_lo hLoSrcHp (by dsimp only [hpCur]; omega) h32_src (by dsimp only [hpCur]; omega)
        h32_desc (by dsimp only [hpCur]; omega) h32_dst (by dsimp only [hpCur]; omega)
        (opsArrMem_frame oldCV hOpsArr hkeep_src hkeep_hp)
        (stepDescMem_frame oldCV cW hDesc hkeep_desc hkeep_hp)
        (hWires (cW qF)) hhp_next hwm' hwv
        ((hreg _ (by decide) (by decide) (by decide)).trans hP0)
        ((hreg _ (by decide) (by decide) (by decide)).trans hP1)
        ((hreg _ (by decide) (by decide) (by decide)).trans hP3) rfl
        (fun w' hk => hLibEq w' fun x hx hnt hrD hrH =>
          (hk x hx hnt (by rcases hrD with h | h <;> omega)
            (by dsimp only [hpCur]; rcases hrH with h | h <;> omega)).trans
            (hkeep x hx hnt (by rcases hrD with h | h <;> omega)
              (by rcases hrH with h | h
                  · exact Or.inl h
                  · exact Or.inr (le_trans
                      (Nat.le_of_lt (ep_lt_add_l (ep_lt_add_l hhp_next))) h))))
        hrem'
    have h1_v : w1 dvV = wm' dvV := f1 _ (by decide) (by decide)
      (Or.inl (by dsimp [dvV]; omega)) (Or.inl (by dsimp [dvV, hpCur]; omega))
    have h1_vb : w1 dvVBnd = wm' dvVBnd := f1 _ (by decide) (by decide)
      (Or.inl (by dsimp [dvVBnd]; omega)) (Or.inl (by dsimp [dvVBnd, hpCur]; omega))
    have hq1 : numW - (n - 1) = q + 1 := by dsimp only [q]; omega
    refine ⟨w1, om', r1, e1, hr1, h1_v, h1_vb, by omega, ?_, ?_, ?_, ?_, fun k hklt => ?_,
      fun x hx hnt hrD hrH => ?_⟩
    · rw [Function.update_of_ne (by decide), h1_vb, hwb]
    · rw [Function.update_self, hwv, hq1]
    · rw [Function.update_of_ne (by decide)]; dsimp only [hpCur] at h1_lo; omega
    · rw [Function.update_of_ne (by decide), hq1, hft_s]
      have h1h : w1 dvHeap ≤ wm' dvHeap + 7 * (Cnext.p (cW qF)).ops.length +
          2 * ((Cnext.p (cW qF)).ops.map (·.argsLen)).sum := h1_hi
      linarith only [h1h, hhp_hi]
    · rw [Function.update_of_ne (by decide)]
      have hupd : ∀ x, 300 ≤ x → Function.update w1 dvV (wm' dvV + 1) x = w1 x :=
        fun x hx => Function.update_of_ne (by dsimp [dvV]; omega) _ _
      by_cases hkq : k.val < q
      · obtain ⟨a0, a1, a2, a3, a4, a5⟩ := hrows k hkq
        have hkr : ∀ d < 4, w1 (dstOpsPtr + 4 * k.val + d) = wm' (dstOpsPtr + 4 * k.val + d) :=
          fun d hd => f1 _ (by omega) (ep_not_mem_300 (by decide) (by omega))
            (Or.inl (by change dstOpsPtr + 4 * k.val + d < dstOpsPtr + 4 * q; omega))
            (Or.inl (by dsimp only [hpCur]; omega))
        have hu2 : Function.update w1 dvV (wm' dvV + 1) (dstOpsPtr + 4 * k.val + 2) =
            wm' (dstOpsPtr + 4 * k.val + 2) :=
          (hupd _ (by omega)).trans (hkr 2 (by decide))
        refine ⟨(hupd _ (by omega)).trans ((hkr 0 (by decide)).trans a0),
          (hupd _ (by omega)).trans ((hkr 1 (by decide)).trans a1),
          by rw [hu2]; exact a2,
          by rw [hu2]; dsimp only [hpCur] at h1_lo; omega, ?_,
          (hupd _ (by omega)).trans ((hkr 3 (by decide)).trans a5)⟩
        rw [hu2]
        exact symOpsMem_mono le_rfl (by dsimp only [hpCur] at h1_lo; omega)
          (symOpsMem_frame a4
            (fun x _ hx2 => (hupd x (by omega)).trans
              (f1 x (by omega) (ep_not_mem_300 (by decide) (by omega))
                (Or.inr (by omega)) (Or.inl (by dsimp only [hpCur]; omega))))
            (fun x _ hx2 => (hupd x (by omega)).trans
              (f1 x (by omega) (ep_not_mem_300 (by decide) (by omega))
                (Or.inr (by omega)) (Or.inl hx2))))
      · have hkeq : k = qF := Fin.ext (by rw [hqF_val]; omega)
        subst hkeq
        have hu2 : Function.update w1 dvV (wm' dvV + 1) (dstOpsPtr + 4 * q + 2) = hpCur :=
          (hupd _ (by omega)).trans rr2
        refine ⟨(hupd _ (by omega)).trans rr0, (hupd _ (by omega)).trans rr1,
          by rw [hu2]; exact hhp_lo, by rw [hu2]; exact h1_lo, ?_,
          (hupd _ (by omega)).trans rr3⟩
        rw [hu2]
        exact symOpsMem_mono hhp_lo le_rfl
          (symOpsMem_frame h1_sym (fun x _ _ => hupd x (by dsimp only [hpCur] at *; omega))
            (fun x _ _ => hupd x (by dsimp only [hpCur] at *; omega)))
    · rw [Function.update_of_ne (by decide)] at hrH
      rw [hq1] at hrD
      rw [Function.update_of_ne (ep_ne_of_not_mem (by decide) hnt)]
      exact (f1 x hx (ep_not_mem_sub (by decide) hnt)
        (by
          change x < dstOpsPtr + 4 * q ∨ dstOpsPtr + 4 * q + 4 ≤ x
          rcases hrD with h | h <;> omega)
        (by dsimp only [hpCur]; rcases hrH with h | h <;> omega)).trans
        (hkeep x hx hnt (by rcases hrD with h | h <;> omega)
          (by dsimp only [hpCur] at h1_lo; rcases hrH with h | h <;> omega))
  have hsum_sc : (∑ k : Fin (numW - 0), (stepC (0 + k.val) + 174)) =
      numW * (280 * w + 3774) +
        (∑ k : Fin numW, (St.children (cW k)).length) * (360 * w + 3700) +
        (∑ k : Fin numW, (Cnext.p (cW k)).ops.length) *
          (cloneOpStepCost maxArgs w + flatCopyStepCost w libEqE + 200) := by
    have h1 : (∑ k : Fin (numW - 0), (stepC (0 + k.val) + 174)) =
        ∑ k : Fin numW, ((280 * w + 3774) +
          (St.children (cW k)).length * (360 * w + 3700) +
          (Cnext.p (cW k)).ops.length *
            (cloneOpStepCost maxArgs w + flatCopyStepCost w libEqE + 200)) := by
      refine Fintype.sum_equiv (finCongr (Nat.sub_zero numW)) _ _ fun k => ?_
      have hk : k.val < numW := by have := k.isLt; omega
      have hfk : finCongr (Nat.sub_zero numW) k = ⟨k.val, hk⟩ := Fin.ext rfl
      rw [hfk]
      simp only [Nat.zero_add, stepC, dif_pos hk, execFlatVertexCost]
      ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
      smul_eq_mul, ← Finset.sum_mul, ← Finset.sum_mul]
  obtain ⟨wm', om', rem', hev, hrem', hI0⟩ := evalMemStmt_hForRange_run_sum (by omega) dvV dvVBnd
    (by dsimp [dvV]; omega) (by dsimp [dvVBnd]; omega) (by decide) (eC 0) (eV dvP2)
    (hExecFlatStepBody libEqE) stepC (by decide) (by decide) trivial
    (ep_vi (by omega) (by decide)) wm om rem 0 numW hwm trivial (evalHExpr_const (by omega))
    (fun w1 h1 => ⟨trivial, ep_ev_var ((h1 _ (by decide) (by decide)).trans hP2)⟩)
    (Nat.zero_le _) hNumW_w Inv hfr hinit hlo hstep
    (by
      have hrem_c : execFlatStepCost numW (∑ k : Fin numW, (St.children (cW k)).length)
        (∑ k : Fin numW, (Cnext.p (cW k)).ops.length) maxArgs w libEqE ≤ rem := hrem
      dsimp only [hExprCost, execFlatStepCost] at hrem_c ⊢; rw [hsum_sc]; linarith only [hrem_c])
  have hom : om' = om := evalMemStmt_hForRange_om_eq (by omega)
    (hExecFlatStepBody_noStoreOut libEqE) hev
  rw [hom] at hev
  dsimp only [hExprCost] at hrem'; rw [hsum_sc] at hrem'
  rcases hI0 with ⟨_, _, _, hlo', hhi', hrows, hk⟩
  rw [Nat.sub_zero] at hhi' hrows hk
  rw [finPrefixTake_full] at hhi'
  exact ⟨wm', rem', hev,
    ep_sub_of_le (by
      have a := ep_sub_le hrem'
      change rem ≤ rem' + execFlatStepCost numW (∑ k : Fin numW, (St.children (cW k)).length)
        (∑ k : Fin numW, (Cnext.p (cW k)).ops.length) maxArgs w libEqE
      dsimp only [execFlatStepCost]; linarith only [a]),
    hlo', hhi', fun k => hrows k k.isLt, hk⟩

end MemStmtDiag

end Superlinear.CompressionBridge
