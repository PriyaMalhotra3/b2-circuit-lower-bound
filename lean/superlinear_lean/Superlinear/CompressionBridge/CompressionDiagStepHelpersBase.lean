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

public import Superlinear.CompressionBridge.CompressionDiagCanonEquiv

/-!
# Compression-to-Diag Shared Step Helpers and `hBuildFGFromLists` (`§4B.3b.1a`)
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

section MemStmtDiag

/-! #### §4B.3b.1: Shared Step Helpers & Generic `FlatStep` Engines -/

private lemma shbVIn {hi s : ℕ} (hhi : 294 ≤ hi) (hs : 32 ≤ s ∧ s < 294) :
    (eV s).VarsIn 32 hi :=
  ⟨hs.1, lt_of_lt_of_le hs.2 hhi⟩

private lemma shbSLt {hi s : ℕ} (hhi : 294 ≤ hi) (hs : s < 294) : s < hi :=
  lt_of_lt_of_le hs hhi

private lemma shbNotMem300 {l : List ℕ} (hl : ∀ x ∈ l, x < 300) {x : ℕ} (hx : 300 ≤ x) :
    x ∉ l := fun h => by
  have := hl x h
  omega

private lemma shbSubMem {l1 l2 : List ℕ} (hsub : ∀ x ∈ l1, x ∈ l2) {x : ℕ}
    (hx : x ∉ l2) : x ∉ l1 :=
  fun h => hx (hsub x h)

private lemma shbNeOfNotMem {l : List ℕ} {x y : ℕ} (hy : y ∈ l) (hx : x ∉ l) : x ≠ y :=
  fun h => hx (h ▸ hy)

private lemma shbEvVar {w R A : ℕ} {Dc wm : ℕ → ℕ} {s v : ℕ} (h : wm s = v) :
    evalHExpr w R A Dc wm (eV s) = some v := by
  rw [evalHExpr_var, h]

private lemma shbEvAddC {w R A : ℕ} {Dc wm : ℕ → ℕ} {s c sv : ℕ}
    (hs : wm s = sv) (hc : c < 2 ^ w) (hsum : sv + c < 2 ^ w) :
    evalHExpr w R A Dc wm (eAdd (eV s) (eC c)) = some (sv + c) :=
  evalHExpr_add (shbEvVar hs) (evalHExpr_const hc) hsum

private lemma shbEvAddV {w R A : ℕ} {Dc wm : ℕ → ℕ} {s1 s2 v1 v2 : ℕ}
    (h1 : wm s1 = v1) (h2 : wm s2 = v2) (hsum : v1 + v2 < 2 ^ w) :
    evalHExpr w R A Dc wm (eAdd (eV s1) (eV s2)) = some (v1 + v2) :=
  evalHExpr_add (shbEvVar h1) (shbEvVar h2) hsum

private lemma shbEvAddMul {w R A : ℕ} {Dc wm : ℕ → ℕ} {b c i bv iv : ℕ}
    (hb : wm b = bv) (hi : wm i = iv) (hc : c < 2 ^ w)
    (hiv : iv < 2 ^ (w - 1)) (hsum : bv + c * iv < 2 ^ w) :
    evalHExpr w R A Dc wm (eAdd (eV b) (eMul (eC c) (eV i))) = some (bv + c * iv) :=
  evalHExpr_add (shbEvVar hb)
    (evalHExpr_mul (evalHExpr_const hc) (shbEvVar hi) (by omega) hiv) hsum

private lemma shbEvAddMulC {w R A : ℕ} {Dc wm : ℕ → ℕ} {b c i d bv iv : ℕ}
    (hb : wm b = bv) (hi : wm i = iv) (hc : c < 2 ^ w) (hd : d < 2 ^ w)
    (hiv : iv < 2 ^ (w - 1)) (hsum : bv + c * iv + d < 2 ^ w) :
    evalHExpr w R A Dc wm (eAdd (eAdd (eV b) (eMul (eC c) (eV i))) (eC d)) =
      some (bv + c * iv + d) :=
  evalHExpr_add (shbEvAddMul hb hi hc hiv (by omega)) (evalHExpr_const hd) hsum

private lemma shbAssign {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w)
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

private lemma shbStore {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w)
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

private lemma shbAssignV {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (h294 : 294 ≤ 2 ^ w)
    (dst s : ℕ) (hs : 32 ≤ s ∧ s < 294) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hv : wm s = val) (hrem : 48 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eV s)) wm om rem = some (wm', om, rem') ∧
      rem - 48 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  shbAssign R A u Dc hw dst (eV s) 48 om rem hwm (by simp [HExpr.depth])
    (shbVIn h294 hs) trivial (shbEvVar hv) (by dsimp only [hExprCost]; omega) hrem

private lemma shbAssignAddC {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (h294 : 294 ≤ 2 ^ w)
    (dst s c : ℕ) (hs : 32 ≤ s ∧ s < 294) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {sv : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hv : wm s = sv) (hc : c < 2 ^ w) (hsum : sv + c < 2 ^ w)
    (hrem : 108 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eAdd (eV s) (eC c))) wm om rem =
        some (wm', om, rem') ∧
      rem - 108 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = sv + c ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  shbAssign R A u Dc hw dst (eAdd (eV s) (eC c)) 108 om rem hwm (by simp [HExpr.depth])
    ⟨shbVIn h294 hs, trivial⟩ ⟨trivial, trivial⟩ (shbEvAddC hv hc hsum)
    (by dsimp only [hExprCost]; omega) hrem

private lemma shbAssignAddV {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (h294 : 294 ≤ 2 ^ w)
    (dst s1 s2 : ℕ) (hs1 : 32 ≤ s1 ∧ s1 < 294) (hs2 : 32 ≤ s2 ∧ s2 < 294)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {v1 v2 : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (h1 : wm s1 = v1) (h2 : wm s2 = v2) (hsum : v1 + v2 < 2 ^ w)
    (hrem : 114 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eAdd (eV s1) (eV s2))) wm om rem =
        some (wm', om, rem') ∧
      rem - 114 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = v1 + v2 ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  shbAssign R A u Dc hw dst (eAdd (eV s1) (eV s2)) 114 om rem hwm (by simp [HExpr.depth])
    ⟨shbVIn h294 hs1, shbVIn h294 hs2⟩ ⟨trivial, trivial⟩ (shbEvAddV h1 h2 hsum)
    (by dsimp only [hExprCost]; omega) hrem

private lemma shbAssignAddMul {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (h294 : 294 ≤ 2 ^ w)
    (dst b c i : ℕ) (hb : 32 ≤ b ∧ b < 294) (hi : 32 ≤ i ∧ i < 294)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {bv iv : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hbv : wm b = bv) (hiv : wm i = iv) (hc : c < 2 ^ w)
    (hih : iv < 2 ^ (w - 1)) (hsum : bv + c * iv < 2 ^ w) (hrem : 66 * w + 204 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eAdd (eV b) (eMul (eC c) (eV i)))) wm om rem =
        some (wm', om, rem') ∧
      rem - (66 * w + 204) ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = bv + c * iv ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  shbAssign R A u Dc hw dst (eAdd (eV b) (eMul (eC c) (eV i))) (66 * w + 204) om rem hwm
    (by simp [HExpr.depth]) ⟨shbVIn h294 hb, ⟨trivial, shbVIn h294 hi⟩⟩
    ⟨trivial, ⟨trivial, trivial⟩⟩ (shbEvAddMul hbv hiv hc hih hsum)
    (by dsimp only [hExprCost]; omega) hrem

private lemma shbAssignLoadV {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (h294 : 294 ≤ 2 ^ w)
    (dst s : ℕ) (hs : 32 ≤ s ∧ s < 294) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {addr val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hv : wm s = addr) (h32 : 32 ≤ addr) (hmem : wm addr = val)
    (hrem : 78 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eLoad (eV s))) wm om rem = some (wm', om, rem') ∧
      rem - 78 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  shbAssign R A u Dc hw dst (eLoad (eV s)) 78 om rem hwm (by simp [HExpr.depth])
    (shbVIn h294 hs) ⟨trivial, addr, shbEvVar hv, h32⟩
    ((evalHExpr_load (shbEvVar hv)).trans (congrArg some hmem))
    (by dsimp only [hExprCost]; omega) hrem

private lemma shbAssignLoadAddC {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (h294 : 294 ≤ 2 ^ w)
    (dst s c : ℕ) (hs : 32 ≤ s ∧ s < 294) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {sv val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hv : wm s = sv) (hc : c < 2 ^ w) (h32 : 32 ≤ sv + c)
    (hsum : sv + c < 2 ^ w) (hmem : wm (sv + c) = val) (hrem : 138 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eLoad (eAdd (eV s) (eC c)))) wm om rem =
        some (wm', om, rem') ∧
      rem - 138 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  have ha := shbEvAddC (R := R) (A := A) (Dc := Dc) hv hc hsum
  shbAssign R A u Dc hw dst (eLoad (eAdd (eV s) (eC c))) 138 om rem hwm (by simp [HExpr.depth])
    ⟨shbVIn h294 hs, trivial⟩ ⟨⟨trivial, trivial⟩, sv + c, ha, h32⟩
    ((evalHExpr_load ha).trans (congrArg some hmem))
    (by dsimp only [hExprCost]; omega) hrem

private lemma shbAssignLoadAddV {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (h294 : 294 ≤ 2 ^ w)
    (dst s1 s2 : ℕ) (hs1 : 32 ≤ s1 ∧ s1 < 294) (hs2 : 32 ≤ s2 ∧ s2 < 294)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {v1 v2 val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (h1 : wm s1 = v1) (h2 : wm s2 = v2) (h32 : 32 ≤ v1 + v2)
    (hsum : v1 + v2 < 2 ^ w) (hmem : wm (v1 + v2) = val) (hrem : 144 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eLoad (eAdd (eV s1) (eV s2)))) wm om rem =
        some (wm', om, rem') ∧
      rem - 144 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  have ha := shbEvAddV (R := R) (A := A) (Dc := Dc) h1 h2 hsum
  shbAssign R A u Dc hw dst (eLoad (eAdd (eV s1) (eV s2))) 144 om rem hwm (by simp [HExpr.depth])
    ⟨shbVIn h294 hs1, shbVIn h294 hs2⟩ ⟨⟨trivial, trivial⟩, v1 + v2, ha, h32⟩
    ((evalHExpr_load ha).trans (congrArg some hmem))
    (by dsimp only [hExprCost]; omega) hrem

private lemma shbAssignLoadAddMul {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w)
    (h294 : 294 ≤ 2 ^ w) (dst b c i : ℕ) (hb : 32 ≤ b ∧ b < 294) (hi : 32 ≤ i ∧ i < 294)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {bv iv val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hbv : wm b = bv) (hiv : wm i = iv) (hc : c < 2 ^ w)
    (hih : iv < 2 ^ (w - 1)) (h32 : 32 ≤ bv + c * iv) (hsum : bv + c * iv < 2 ^ w)
    (hmem : wm (bv + c * iv) = val) (hrem : 66 * w + 234 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eLoad (eAdd (eV b) (eMul (eC c) (eV i)))))
        wm om rem = some (wm', om, rem') ∧
      rem - (66 * w + 234) ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  have ha := shbEvAddMul (R := R) (A := A) (Dc := Dc) hbv hiv hc hih hsum
  shbAssign R A u Dc hw dst (eLoad (eAdd (eV b) (eMul (eC c) (eV i)))) (66 * w + 234) om rem hwm
    (by simp [HExpr.depth]) ⟨shbVIn h294 hb, ⟨trivial, shbVIn h294 hi⟩⟩
    ⟨⟨trivial, ⟨trivial, trivial⟩⟩, bv + c * iv, ha, h32⟩
    ((evalHExpr_load ha).trans (congrArg some hmem))
    (by dsimp only [hExprCost]; omega) hrem

private lemma shbAssignLoadAddMulC {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w)
    (h294 : 294 ≤ 2 ^ w) (dst b c i d : ℕ) (hb : 32 ≤ b ∧ b < 294) (hi : 32 ≤ i ∧ i < 294)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {bv iv val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hbv : wm b = bv) (hiv : wm i = iv) (hc : c < 2 ^ w)
    (hd : d < 2 ^ w) (hih : iv < 2 ^ (w - 1)) (h32 : 32 ≤ bv + c * iv + d)
    (hsum : bv + c * iv + d < 2 ^ w) (hmem : wm (bv + c * iv + d) = val)
    (hrem : 66 * w + 294 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (hAssign dst (eLoad (eAdd (eAdd (eV b) (eMul (eC c) (eV i))) (eC d))))
        wm om rem = some (wm', om, rem') ∧
      rem - (66 * w + 294) ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  have ha := shbEvAddMulC (R := R) (A := A) (Dc := Dc) hbv hiv hc hd hih hsum
  shbAssign R A u Dc hw dst (eLoad (eAdd (eAdd (eV b) (eMul (eC c) (eV i))) (eC d)))
    (66 * w + 294) om rem hwm (by simp [HExpr.depth])
    ⟨⟨shbVIn h294 hb, ⟨trivial, shbVIn h294 hi⟩⟩, trivial⟩
    ⟨⟨⟨trivial, ⟨trivial, trivial⟩⟩, trivial⟩, bv + c * iv + d, ha, h32⟩
    ((evalHExpr_load ha).trans (congrArg some hmem))
    (by dsimp only [hExprCost]; omega) hrem

private lemma shbStoreVV {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (h294 : 294 ≤ 2 ^ w)
    (aS vS : ℕ) (haS : 32 ≤ aS ∧ aS < 294) (hvS : 32 ≤ vS ∧ vS < 294)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {addr val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (ha : wm aS = addr) (hv : wm vS = val) (hrem : 78 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hStore (eV aS) (eV vS)) wm om rem = some (wm', om, rem') ∧
      rem - 78 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' addr = val ∧
      (∀ a, 32 ≤ a → a ≠ addr → wm' a = wm a) :=
  shbStore R A u Dc hw (eV aS) (eV vS) 78 om rem hwm (by simp [HExpr.depth])
    (by simp [HExpr.depth]) (shbVIn h294 haS) (shbVIn h294 hvS) trivial trivial
    (shbEvVar ha) (shbEvVar hv) (by dsimp only [hExprCost]; omega) hrem

private lemma shbStoreAddCV {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (h294 : 294 ≤ 2 ^ w)
    (aS c vS : ℕ) (haS : 32 ≤ aS ∧ aS < 294) (hvS : 32 ≤ vS ∧ vS < 294)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {av val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (ha : wm aS = av) (hc : c < 2 ^ w) (hsum : av + c < 2 ^ w)
    (hv : wm vS = val) (hrem : 138 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hStore (eAdd (eV aS) (eC c)) (eV vS)) wm om rem =
        some (wm', om, rem') ∧
      rem - 138 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' (av + c) = val ∧
      (∀ a, 32 ≤ a → a ≠ av + c → wm' a = wm a) :=
  shbStore R A u Dc hw (eAdd (eV aS) (eC c)) (eV vS) 138 om rem hwm (by simp [HExpr.depth])
    (by simp [HExpr.depth]) ⟨shbVIn h294 haS, trivial⟩ (shbVIn h294 hvS)
    ⟨trivial, trivial⟩ trivial (shbEvAddC ha hc hsum) (shbEvVar hv)
    (by dsimp only [hExprCost]; omega) hrem

private lemma shbStoreAddVV {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (h294 : 294 ≤ 2 ^ w)
    (a1 a2 vS : ℕ) (ha1 : 32 ≤ a1 ∧ a1 < 294) (ha2 : 32 ≤ a2 ∧ a2 < 294)
    (hvS : 32 ≤ vS ∧ vS < 294) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {v1 v2 val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (h1 : wm a1 = v1) (h2 : wm a2 = v2) (hsum : v1 + v2 < 2 ^ w)
    (hv : wm vS = val) (hrem : 144 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hStore (eAdd (eV a1) (eV a2)) (eV vS)) wm om rem =
        some (wm', om, rem') ∧
      rem - 144 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' (v1 + v2) = val ∧
      (∀ a, 32 ≤ a → a ≠ v1 + v2 → wm' a = wm a) :=
  shbStore R A u Dc hw (eAdd (eV a1) (eV a2)) (eV vS) 144 om rem hwm (by simp [HExpr.depth])
    (by simp [HExpr.depth]) ⟨shbVIn h294 ha1, shbVIn h294 ha2⟩ (shbVIn h294 hvS)
    ⟨trivial, trivial⟩ trivial (shbEvAddV h1 h2 hsum) (shbEvVar hv)
    (by dsimp only [hExprCost]; omega) hrem

private lemma shbForRangeZero {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w)
    (idxVar boundVar : ℕ) (hidx32 : 32 ≤ idxVar) (hne : idxVar ≠ boundVar)
    (hiE : HExpr) (sBody : MemStmt)
    (hhi_d : hiE.depth ≤ 32) (hhi_v : hiE.VarsIn 32 (2 ^ w))
    (wm om : ℕ → ℕ) (rem : ℕ) (hwm : ∀ a, wm a < 2 ^ w)
    (hhi_ev : ∀ wm1, (∀ a, 32 ≤ a → a ≠ idxVar → wm1 a = wm a) →
      hiE.LoadsGe 32 w R A Dc wm1 ∧ evalHExpr w R A Dc wm1 hiE = some 0)
    (hrem : hExprCost w hiE + 102 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hForRange idxVar boundVar (eC 0) hiE sBody) wm om rem =
        some (wm', om, rem') ∧
      rem - (hExprCost w hiE + 102) ≤ rem' ∧
      (∀ a, 32 ≤ a → a ≠ idxVar → a ≠ boundVar → wm' a = wm a) := by
  obtain ⟨w1, r1, e1, hr1, hw1, hv1, hf1⟩ :=
    shbAssign R A u Dc hw idxVar (eC 0) 42 om rem hwm (by decide) trivial trivial
      (evalHExpr_const (Nat.two_pow_pos w)) (by dsimp only [hExprCost]; omega) (by omega)
  obtain ⟨hhl, hhe⟩ := hhi_ev w1 hf1
  obtain ⟨w2, r2, e2, hr2, _, hv2, hf2⟩ :=
    shbAssign R A u Dc hw boundVar hiE (hExprCost w hiE + 24) om r1 hw1 hhi_d hhi_v hhl hhe
      le_rfl (by omega)
  have h2i : w2 idxVar = 0 := (hf2 idxVar hidx32 hne).trans hv1
  have e3 : evalMemStmt w R A u Dc
      (.whileLt idxVar boundVar
        (.seq sBody (hAssign idxVar (.bin .add (.var idxVar) (.const 1)))))
      w2 om r2 = some (w2, om, r2 - 36) := by
    rw [evalMemStmt, dif_neg (by omega), if_neg (by rw [h2i, hv2]; omega)]
  exact ⟨w2, r2 - 36, hMemStmt_seq_eq hw hwm e1 (hMemStmt_seq_eq hw hw1 e2 e3),
    by omega, fun a ha h1 h2 => (hf2 a ha h2).trans (hf1 a ha h1)⟩

private lemma shbW9 {w : ℕ} (hw : 9 ≤ w) :
    1 ≤ w ∧ 2 ≤ w ∧ 3 ≤ w ∧ 4 ≤ w ∧ 294 ≤ 2 ^ w := by
  have h512 : 512 ≤ 2 ^ w :=
    le_trans (by decide : 512 ≤ 2 ^ 9) (Nat.pow_le_pow_right (by decide) hw)
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

private lemma shbHalfLt {w x : ℕ} (hw : 1 ≤ w) (hx : x < 2 ^ (w - 1)) : x < 2 ^ w :=
  lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))

private lemma shbGe32 {p : ℕ} (hp : 300 ≤ p) : 32 ≤ p := le_trans (by decide) hp

private lemma shbGeAdd {k a : ℕ} (ha : k ≤ a) (b : ℕ) : k ≤ a + b :=
  le_trans ha (Nat.le_add_right a b)

private lemma shbGeAdd2 {k a : ℕ} (ha : k ≤ a) (b c : ℕ) : k ≤ a + b + c :=
  shbGeAdd (shbGeAdd ha b) c

private lemma shbLt300 {s p : ℕ} (hs : s < 300) (hp : 300 ≤ p) : s < p :=
  lt_of_lt_of_le hs hp

private lemma shbNe300 {s p : ℕ} (hs : s < 300) (hp : 300 ≤ p) : s ≠ p :=
  Nat.ne_of_lt (lt_of_lt_of_le hs hp)

private lemma shbNe300' {s p : ℕ} (hs : s < 300) (hp : 300 ≤ p) : p ≠ s :=
  Nat.ne_of_gt (lt_of_lt_of_le hs hp)

private lemma shbUpdHi {f : ℕ → ℕ} {s v x : ℕ} (hs : s < 300) (hx : 300 ≤ x) :
    Function.update f s v x = f x :=
  Function.update_of_ne (shbNe300' hs hx) _ _

private lemma shbFrReg {w1 w2 : ℕ → ℕ} {p s : ℕ}
    (hf : ∀ a, 32 ≤ a → a ≠ p → w2 a = w1 a) (hp : 300 ≤ p)
    (hs : 32 ≤ s ∧ s < 300) : w2 s = w1 s :=
  hf s hs.1 (shbNe300 hs.2 hp)

private lemma shbFrRegRg {w1 w2 : ℕ → ℕ} {lo hi s : ℕ}
    (hf : ∀ a, 32 ≤ a → (a < lo ∨ hi ≤ a) → w2 a = w1 a) (hlo : 300 ≤ lo)
    (hs : 32 ≤ s ∧ s < 300) : w2 s = w1 s :=
  hf s hs.1 (Or.inl (shbLt300 hs.2 hlo))

private lemma shbFrHeap {w1 w2 : ℕ → ℕ} {dst x : ℕ}
    (hf : ∀ a, 32 ≤ a → a ≠ dst → w2 a = w1 a) (hdst : dst < 300) (hx : 300 ≤ x) :
    w2 x = w1 x :=
  hf x (shbGe32 hx) (shbNe300' hdst hx)

private lemma shbAddNe {p a b : ℕ} (h : a ≠ b) : p + a ≠ p + b := by omega
private lemma shbAddNe0 {p b : ℕ} (h : 0 < b) : p ≠ p + b := by omega
private lemma shbAddLt {p a b hi : ℕ} (h : p + b < hi) (hab : a ≤ b) : p + a < hi := by omega
private lemma shbAddLtOfLe {p a b hi : ℕ} (h : p + b ≤ hi) (hab : a < b) : p + a < hi := by omega
private lemma shbLtOfAddLt {a b hi : ℕ} (h : a + b < hi) : a < hi := by omega
private lemma shbLeOfAddLe {a b hi : ℕ} (h : a + b ≤ hi) : a ≤ hi := by omega
private lemma shbAddLeAdd {p a b hi : ℕ} (h : p + b ≤ hi) (hab : a ≤ b) : p + a ≤ hi := by omega

private lemma shbStrideLe {p s i n hi : ℕ} (hi_lt : i < n) (hend : p + s * n ≤ hi) :
    p + s * i + s ≤ hi := by
  have hm : s * (i + 1) ≤ s * n := Nat.mul_le_mul_left s hi_lt
  rw [Nat.mul_add, Nat.mul_one] at hm
  omega

private lemma shbStrideLt {p s i n d hi : ℕ} (hi_lt : i < n) (hd : d < s)
    (hend : p + s * n ≤ hi) : p + s * i + d < hi :=
  shbAddLtOfLe (shbStrideLe hi_lt hend) hd

private lemma shbStrideLt0 {p s i n hi : ℕ} (hi_lt : i < n) (hs : 0 < s)
    (hend : p + s * n ≤ hi) : p + s * i < hi :=
  shbStrideLt hi_lt hs hend

private lemma shbStridePrev {p s i j d : ℕ} (hij : i < j) (hd : d < s) :
    p + s * i + d < p + s * j :=
  shbStrideLt hij hd le_rfl

private lemma shbStrideDisj {p s i n d lo hi : ℕ} (hi_lt : i < n) (hd : d < s)
    (h : p + s * n ≤ lo ∨ hi ≤ p) : p + s * i + d < lo ∨ hi ≤ p + s * i + d :=
  h.elim (fun h1 => Or.inl (shbStrideLt hi_lt hd h1))
    (fun h2 => Or.inr (shbGeAdd2 h2 _ _))

private lemma shbStrideDisj0 {p s i n lo hi : ℕ} (hi_lt : i < n) (hs : 0 < s)
    (h : p + s * n ≤ lo ∨ hi ≤ p) : p + s * i < lo ∨ hi ≤ p + s * i :=
  shbStrideDisj hi_lt hs h

private lemma shbLinDisj {p i n lo hi : ℕ} (hi_lt : i < n)
    (h : p + n ≤ lo ∨ hi ≤ p) : p + i < lo ∨ hi ≤ p + i :=
  h.elim (fun h1 => Or.inl (shbAddLtOfLe h1 hi_lt)) (fun h2 => Or.inr (shbGeAdd h2 _))

private lemma shbRgWiden {x lo1 hi1 lo2 hi2 : ℕ} (h1 : lo1 ≤ lo2) (h2 : hi2 ≤ hi1)
    (h : x < lo1 ∨ hi1 ≤ x) : x < lo2 ∨ hi2 ≤ x := by omega

private lemma shbRgNe {x lo hi p : ℕ} (h1 : lo ≤ p) (h2 : p < hi)
    (h : x < lo ∨ hi ≤ x) : x ≠ p := by omega

private lemma shbRgStep {x p k : ℕ} (h : x < p ∨ p + (k + 1) ≤ x) :
    x ≠ p + k ∧ (x < p ∨ p + k ≤ x) := by omega

private lemma shbRgStep0 {x p : ℕ} (h : x < p ∨ p + 1 ≤ x) : x ≠ p := by omega

private lemma shbRgStride {x p s k : ℕ} (h : x < p ∨ p + s * (k + 1) ≤ x) :
    (x < p + s * k ∨ p + s * k + s ≤ x) ∧ (x < p ∨ p + s * k ≤ x) := by
  rw [Nat.mul_add, Nat.mul_one] at h; omega

private lemma shbMulStep (p s k : ℕ) : p + s * k + s = p + s * (k + 1) := by
  rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]

private lemma shbMulLe {p s i n : ℕ} (h : i ≤ n) : p + s * i ≤ p + s * n :=
  Nat.add_le_add_left (Nat.mul_le_mul_left s h) p

private lemma shbMulD3 (p a b : ℕ) : p + 3 * a + 3 * b = p + 3 * (a + b) := by omega
private lemma shbMulD2 (p a b : ℕ) : p + 2 * a + 2 * b = p + 2 * (a + b) := by omega
private lemma shbMulSub3 {p j a : ℕ} (h : ¬ j < a) :
    p + 3 * j = p + 3 * a + 3 * (j - a) := by omega
private lemma shbEvenNeOdd (p a b : ℕ) : p + 2 * a ≠ p + 2 * b + 1 := by omega
private lemma shbOddNeEven (p a b : ℕ) : p + 2 * a + 1 ≠ p + 2 * b := by omega
private lemma shbTwoCancel {p a b : ℕ} (h : p + 2 * a = p + 2 * b) : a = b := by omega
private lemma shbTwoCancel1 {p a b : ℕ} (h : p + 2 * a + 1 = p + 2 * b + 1) : a = b := by omega
private lemma shbTwoSideNe {p a b s : ℕ} (h : a ≠ b) :
    p + 2 * a + s ≠ p + 2 * b + s := by omega
private lemma shbSubLt {m n : ℕ} (hn : 0 < n) (hle : n ≤ m) : m - n < m := by omega
private lemma shbSubPred {m n : ℕ} (hn : 0 < n) (hle : n ≤ m) :
    m - (n - 1) = m - n + 1 := by omega
private lemma shbSubPredLe {m n : ℕ} (hle : n ≤ m) : n - 1 ≤ m := by omega
private lemma shbSubZeroSelf (m : ℕ) : 0 = m - (m - 0) := by omega
private lemma shbNotLtSubZero {m x : ℕ} (h : x < m - (m - 0)) : False := by omega
private lemma shbEqOfLtSucc {a b : ℕ} (h1 : a < b + 1) (h2 : ¬ a < b) : a = b := by omega
private lemma shbSubDiffLt {j a b : ℕ} (h1 : j < a + b) (h2 : ¬ j < a) : j - a < b := by omega
private lemma shbLtOf3Mul {a b : ℕ} (h : 3 * a < b) : a < b := by omega
private lemma shbLe294Of300 {p d hi : ℕ} (hp : 300 ≤ p) (h : p + d < hi) : 294 ≤ hi := by omega
private lemma shbSubAdd174 {c : ℕ} (h : 174 ≤ c) : c - 174 + 174 = c := by omega

private lemma shbRemInit {sum tot r0 : ℕ} (hsum : sum ≤ tot) (hrem : tot ≤ r0) :
    sum + (r0 - tot) ≤ r0 := by omega
private lemma shbHeadS {a b s r : ℕ} (h : (a + b) + s ≤ r) : a ≤ r := by omega
private lemma shbTailS {a b s r0 r1 : ℕ} (h : (a + b) + s ≤ r0) (hr : r0 - a ≤ r1) :
    b + s ≤ r1 := by omega
private lemma shbHeadL {a s r : ℕ} (h : a + s ≤ r) : a ≤ r := by omega
private lemma shbTailL {a s r0 r1 : ℕ} (h : a + s ≤ r0) (hr : r0 - a ≤ r1) : s ≤ r1 := by omega
private lemma shbHeadSEq {a a' b s r : ℕ} (heq : a' = a) (h : (a + b) + s ≤ r) : a' ≤ r := by
  rw [heq]; exact shbHeadS h
private lemma shbTailSEq {a a' b s r0 r1 : ℕ} (heq : a' = a) (h : (a + b) + s ≤ r0)
    (hr : r0 - a' ≤ r1) : b + s ≤ r1 := by
  rw [heq] at hr; exact shbTailS h hr
private lemma shbHeadLEq {a a' s r : ℕ} (heq : a' = a) (h : a + s ≤ r) : a' ≤ r := by
  rw [heq]; exact shbHeadL h
private lemma shbTailLEq {a a' s r0 r1 : ℕ} (heq : a' = a) (h : a + s ≤ r0)
    (hr : r0 - a' ≤ r1) : s ≤ r1 := by
  rw [heq] at hr; exact shbTailL h hr

private lemma shbFor0ECost (w : ℕ) (e : HExpr) (n C : ℕ) (hC : 174 ≤ C) :
    (hExprCost w (eC 0) + 24) + (hExprCost w e + 24) + ((n - 0) * (C - 174 + 174) + 36) =
      102 + hExprCost w e + n * C := by
  rw [Nat.sub_zero, shbSubAdd174 hC]; dsimp only [hExprCost]; omega

private lemma shbFor0VCost (w s n C : ℕ) (hC : 174 ≤ C) :
    (hExprCost w (eC 0) + 24) + (hExprCost w (eV s) + 24) + ((n - 0) * (C - 174 + 174) + 36) =
      126 + n * C := by
  rw [Nat.sub_zero, shbSubAdd174 hC]; dsimp only [hExprCost]; omega

private lemma shbFrRowExt {w0 w1 w2 : ℕ → ℕ} {ptr k : ℕ}
    (hfr : ∀ a, 32 ≤ a → a ≠ dvTmp8 → (a < ptr ∨ ptr + k ≤ a) → w1 a = w0 a)
    (hf : ∀ a, 32 ≤ a → a ≠ ptr + k → w2 a = w1 a) :
    ∀ a, 32 ≤ a → a ≠ dvTmp8 → (a < ptr ∨ ptr + (k + 1) ≤ a) → w2 a = w0 a :=
  fun a ha hne hrg =>
    let ⟨h1, h2⟩ := shbRgStep hrg
    (hf a ha h1).trans (hfr a ha hne h2)

private lemma shbGetSingleton {α : Type*} {l : List α} {a : α}
    (hl : l = [a]) (i : Fin l.length) : l[i.val]'i.isLt = a := by
  rcases i with ⟨iv, hiv⟩
  subst hl
  have hi0 : iv = 0 := Nat.lt_one_iff.mp hiv
  subst hi0
  rfl

private lemma shbGetMapFinAppendL {α : Type*} {m n : ℕ} (f : Fin m → α) (g : Fin n → α)
    {l : List α} (hl : l = (List.finRange m).map f ++ (List.finRange n).map g)
    (j : Fin l.length) (hj : j.val < m) : l[j.val]'j.isLt = f ⟨j.val, hj⟩ := by
  rcases j with ⟨jv, hjv⟩
  dsimp only at hj ⊢
  subst hl
  have h1 : jv < ((List.finRange m).map f).length := by
    rw [List.length_map, List.length_finRange]; exact hj
  rw [List.getElem_append_left h1, List.getElem_map, List.getElem_finRange]
  exact congrArg f (Fin.ext rfl)

private lemma shbGetMapFinAppendR {α : Type*} {m n : ℕ} (f : Fin m → α) (g : Fin n → α)
    {l : List α} (hl : l = (List.finRange m).map f ++ (List.finRange n).map g)
    (j : Fin l.length) (hj : ¬ j.val < m) (hj2 : j.val - m < n) :
    l[j.val]'j.isLt = g ⟨j.val - m, hj2⟩ := by
  rcases j with ⟨jv, hjv⟩
  dsimp only at hj hj2 ⊢
  subst hl
  have h1 : ((List.finRange m).map f).length ≤ jv := by
    rw [List.length_map, List.length_finRange]; exact Nat.le_of_not_lt hj
  rw [List.getElem_append_right h1, List.getElem_map, List.getElem_finRange]
  exact congrArg g (Fin.ext (by
    change jv - (List.map f (List.finRange m)).length = jv - m
    rw [List.length_map, List.length_finRange]))

def hStorePair (ptrE v0 v1 : HExpr) : MemStmt :=
  mSeqList [hStore ptrE v0, hStore (eAdd ptrE (eC 1)) v1]

lemma hStorePair_allSlotsLt (w : ℕ) (pE v0 v1 : HExpr) (h32 : 32 ≤ 2 ^ w)
    (hpD : pE.depth ≤ 30) (h0D : v0.depth ≤ 31) (h1D : v1.depth ≤ 31)
    (hpV : pE.VarsIn 32 (2 ^ w)) (h0V : v0.VarsIn 32 (2 ^ w))
    (h1V : v1.VarsIn 32 (2 ^ w)) :
    (hStorePair pE v0 v1).AllSlotsLt (2 ^ w) := by
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact hStore_allSlotsLt w pE v0 h32 (by omega) (by omega) hpV h0V
  · exact hStore_allSlotsLt w _ v1 h32 (by simp [HExpr.depth]; omega) (by omega) ⟨hpV, trivial⟩ h1V

lemma hStorePair_maxConst {Bnd : ℕ} {pE v0 v1 : HExpr} (h1 : 1 < Bnd)
    (hp : pE.maxConst < Bnd) (h0 : v0.maxConst < Bnd) (h1v : v1.maxConst < Bnd) :
    (hStorePair pE v0 v1).maxConst < Bnd := by
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · simp [hStore_maxConst, hp, h0]
  · simp [hStore_maxConst, HExpr.maxConst, hp, h1v, h1]

lemma hStorePair_noStoreOut (pE v0 v1 : HExpr) :
    (hStorePair pE v0 v1).NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> exact hStore_noStoreOut _ _

lemma evalMemStmt_hStorePair {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 2 ≤ w)
    {pE v0 v1 : HExpr} (hpD : pE.depth ≤ 30) (h0D : v0.depth ≤ 31) (h1D : v1.depth ≤ 31)
    (hpV : pE.VarsIn 32 (2 ^ w)) (h0V : v0.VarsIn 32 (2 ^ w)) (h1V : v1.VarsIn 32 (2 ^ w))
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    {ptr x0 x1 : ℕ} (hptr32 : 32 ≤ ptr) (hptr_w : ptr + 1 < 2 ^ w)
    (hpL : pE.LoadsGe 32 w R A Dc wm) (h0L : v0.LoadsGe 32 w R A Dc wm)
    (h1L : ∀ wm', (∀ a, 32 ≤ a → a ≠ ptr → wm' a = wm a) → v1.LoadsGe 32 w R A Dc wm')
    (hpE : evalHExpr w R A Dc wm pE = some ptr)
    (h0E : evalHExpr w R A Dc wm v0 = some x0)
    (h1E : ∀ wm', (∀ a, 32 ≤ a → a ≠ ptr → wm' a = wm a) →
      evalHExpr w R A Dc wm' v1 = some x1)
    (hpE' : ∀ wm', (∀ a, 32 ≤ a → a ≠ ptr → wm' a = wm a) →
      pE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' pE = some ptr)
    {rem : ℕ} (hrem : 2 * hExprCost w pE + hExprCost w v0 + hExprCost w v1 + 120 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hStorePair pE v0 v1) wm om rem = some (wm', om, rem') ∧
      rem - (2 * hExprCost w pE + hExprCost w v0 + hExprCost w v1 + 120) ≤ rem' ∧
      wm' ptr = x0 ∧ wm' (ptr + 1) = x1 ∧
      (∀ x, 32 ≤ x → (x < ptr ∨ ptr + 2 ≤ x) → wm' x = wm x) := by
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  obtain ⟨wm1, rem1, hev1, hrem1, hwm1_lt, hv0, hfr1⟩ :=
    shbStore R A u Dc (by omega) pE v0 (hExprCost w pE + hExprCost w v0 + 30) om rem hwm
      (by omega) (by omega) hpV h0V hpL h0L hpE h0E le_rfl (by omega)
  have hp1 := hpE' wm1 hfr1
  have he_add : evalHExpr w R A Dc wm1 (eAdd pE (eC 1)) = some (ptr + 1) :=
    evalHExpr_add hp1.2 (evalHExpr_const h1_w) hptr_w
  obtain ⟨wm2, rem2, hev2, hrem2, _, hv1, hfr2⟩ :=
    shbStore R A u Dc (by omega) (eAdd pE (eC 1)) v1
      (hExprCost w pE + hExprCost w v1 + 90) om rem1 hwm1_lt
      (by simp [HExpr.depth]; omega) (by omega) ⟨hpV, trivial⟩ h1V
      ⟨hp1.1, trivial⟩ (h1L wm1 hfr1) he_add (h1E wm1 hfr1)
      (by dsimp only [hExprCost]; omega) (by omega)
  exact ⟨wm2, rem2, hMemStmt_seq_eq (by omega) hwm hev1 hev2, by omega,
    (hfr2 ptr hptr32 (by omega)).trans hv0, hv1,
    fun x hx hrg => (hfr2 x hx (by omega)).trans (hfr1 x hx (by omega))⟩

def hStoreTriple (ptrE v0 v1 v2 : HExpr) : MemStmt :=
  mSeqList [hStore ptrE v0, hStore (eAdd ptrE (eC 1)) v1, hStore (eAdd ptrE (eC 2)) v2]

lemma hStoreTriple_allSlotsLt (w : ℕ) (pE v0 v1 v2 : HExpr) (h32 : 32 ≤ 2 ^ w)
    (hpD : pE.depth ≤ 30) (h0D : v0.depth ≤ 31) (h1D : v1.depth ≤ 31)
    (h2D : v2.depth ≤ 31) (hpV : pE.VarsIn 32 (2 ^ w)) (h0V : v0.VarsIn 32 (2 ^ w))
    (h1V : v1.VarsIn 32 (2 ^ w)) (h2V : v2.VarsIn 32 (2 ^ w)) :
    (hStoreTriple pE v0 v1 v2).AllSlotsLt (2 ^ w) := by
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact hStore_allSlotsLt w pE v0 h32 (by omega) (by omega) hpV h0V
  · exact hStore_allSlotsLt w _ v1 h32 (by simp [HExpr.depth]; omega) (by omega) ⟨hpV, trivial⟩ h1V
  · exact hStore_allSlotsLt w _ v2 h32 (by simp [HExpr.depth]; omega) (by omega) ⟨hpV, trivial⟩ h2V

lemma hStoreTriple_maxConst {Bnd : ℕ} {pE v0 v1 v2 : HExpr} (h2 : 2 < Bnd)
    (hp : pE.maxConst < Bnd) (h0 : v0.maxConst < Bnd)
    (h1v : v1.maxConst < Bnd) (h2v : v2.maxConst < Bnd) :
    (hStoreTriple pE v0 v1 v2).maxConst < Bnd := by
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · simp [hStore_maxConst, hp, h0]
  · simp [hStore_maxConst, HExpr.maxConst, hp, h1v]; omega
  · simp [hStore_maxConst, HExpr.maxConst, hp, h2v, h2]

lemma hStoreTriple_noStoreOut (pE v0 v1 v2 : HExpr) :
    (hStoreTriple pE v0 v1 v2).NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> exact hStore_noStoreOut _ _

lemma evalMemStmt_hStoreTriple {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 2 ≤ w)
    {pE v0 v1 v2 : HExpr} (hpD : pE.depth ≤ 30) (h0D : v0.depth ≤ 31)
    (h1D : v1.depth ≤ 31) (h2D : v2.depth ≤ 31)
    (hpV : pE.VarsIn 32 (2 ^ w)) (h0V : v0.VarsIn 32 (2 ^ w))
    (h1V : v1.VarsIn 32 (2 ^ w)) (h2V : v2.VarsIn 32 (2 ^ w))
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    {ptr x0 x1 x2 : ℕ} (hptr32 : 32 ≤ ptr) (hptr_w : ptr + 2 < 2 ^ w)
    (hpL : pE.LoadsGe 32 w R A Dc wm) (h0L : v0.LoadsGe 32 w R A Dc wm)
    (h1L : ∀ wm', (∀ a, 32 ≤ a → a ≠ ptr → wm' a = wm a) → v1.LoadsGe 32 w R A Dc wm')
    (h2L : ∀ wm', (∀ a, 32 ≤ a → (a < ptr ∨ ptr + 2 ≤ a) → wm' a = wm a) →
      v2.LoadsGe 32 w R A Dc wm')
    (hpE : evalHExpr w R A Dc wm pE = some ptr)
    (h0E : evalHExpr w R A Dc wm v0 = some x0)
    (h1E : ∀ wm', (∀ a, 32 ≤ a → a ≠ ptr → wm' a = wm a) →
      evalHExpr w R A Dc wm' v1 = some x1)
    (h2E : ∀ wm', (∀ a, 32 ≤ a → (a < ptr ∨ ptr + 2 ≤ a) → wm' a = wm a) →
      evalHExpr w R A Dc wm' v2 = some x2)
    (hpE' : ∀ wm', (∀ a, 32 ≤ a → (a < ptr ∨ ptr + 2 ≤ a) → wm' a = wm a) →
      pE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' pE = some ptr)
    {rem : ℕ}
    (hrem : 3 * hExprCost w pE + hExprCost w v0 + hExprCost w v1 + hExprCost w v2 + 210 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hStoreTriple pE v0 v1 v2) wm om rem = some (wm', om, rem') ∧
      rem - (3 * hExprCost w pE + hExprCost w v0 + hExprCost w v1 + hExprCost w v2 + 210) ≤
        rem' ∧
      wm' ptr = x0 ∧ wm' (ptr + 1) = x1 ∧ wm' (ptr + 2) = x2 ∧
      (∀ x, 32 ≤ x → (x < ptr ∨ ptr + 3 ≤ x) → wm' x = wm x) := by
  have h2_w : 2 < 2 ^ w := by
    calc 2 < 2 ^ 2 := by decide
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  obtain ⟨wm1, rem1, hev1, hrem1, hwm1_lt, hv0, hfr1⟩ :=
    shbStore R A u Dc (by omega) pE v0 (hExprCost w pE + hExprCost w v0 + 30) om rem hwm
      (by omega) (by omega) hpV h0V hpL h0L hpE h0E le_rfl (by omega)
  have hp1 := hpE' wm1 (fun a ha hrg => hfr1 a ha (by omega))
  have he_add1 : evalHExpr w R A Dc wm1 (eAdd pE (eC 1)) = some (ptr + 1) :=
    evalHExpr_add hp1.2 (evalHExpr_const (by omega)) (by omega)
  obtain ⟨wm2, rem2, hev2, hrem2, hwm2_lt, hv1, hfr2⟩ :=
    shbStore R A u Dc (by omega) (eAdd pE (eC 1)) v1
      (hExprCost w pE + hExprCost w v1 + 90) om rem1 hwm1_lt
      (by simp [HExpr.depth]; omega) (by omega) ⟨hpV, trivial⟩ h1V
      ⟨hp1.1, trivial⟩ (h1L wm1 hfr1) he_add1 (h1E wm1 hfr1)
      (by dsimp only [hExprCost]; omega) (by omega)
  have hfr12 : ∀ a, 32 ≤ a → (a < ptr ∨ ptr + 2 ≤ a) → wm2 a = wm a := fun a ha hrg =>
    (hfr2 a ha (by omega)).trans (hfr1 a ha (by omega))
  have hp2 := hpE' wm2 hfr12
  have he_add2 : evalHExpr w R A Dc wm2 (eAdd pE (eC 2)) = some (ptr + 2) :=
    evalHExpr_add hp2.2 (evalHExpr_const h2_w) hptr_w
  obtain ⟨wm3, rem3, hev3, hrem3, _, hv2, hfr3⟩ :=
    shbStore R A u Dc (by omega) (eAdd pE (eC 2)) v2
      (hExprCost w pE + hExprCost w v2 + 90) om rem2 hwm2_lt
      (by simp [HExpr.depth]; omega) (by omega) ⟨hpV, trivial⟩ h2V
      ⟨hp2.1, trivial⟩ (h2L wm2 hfr12) he_add2 (h2E wm2 hfr12)
      (by dsimp only [hExprCost]; omega) (by omega)
  exact ⟨wm3, rem3, hMemStmt_seq_eq (by omega) hwm hev1
      (hMemStmt_seq_eq (by omega) hwm1_lt hev2 hev3),
    by omega,
    (hfr3 ptr hptr32 (by omega)).trans ((hfr2 ptr hptr32 (by omega)).trans hv0),
    (hfr3 (ptr + 1) (by omega) (by omega)).trans hv1, hv2,
    fun x hx hrg => (hfr3 x hx (by omega)).trans (hfr12 x hx (by omega))⟩

def hWrite7Row (ptrE : HExpr) (v0 v1 v2 v3 v4 v5 v6 : HExpr) : MemStmt :=
  mSeqList
    [ hAssign dvTmp8 ptrE,
      hStore (eV dvTmp8) v0,
      hStore (eAdd (eV dvTmp8) (eC 1)) v1,
      hStore (eAdd (eV dvTmp8) (eC 2)) v2,
      hStore (eAdd (eV dvTmp8) (eC 3)) v3,
      hStore (eAdd (eV dvTmp8) (eC 4)) v4,
      hStore (eAdd (eV dvTmp8) (eC 5)) v5,
      hStore (eAdd (eV dvTmp8) (eC 6)) v6 ]

lemma hWrite7Row_allSlotsLt (w : ℕ) (pE v0 v1 v2 v3 v4 v5 v6 : HExpr)
    (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w)
    (hpD : pE.depth ≤ 32) (h0D : v0.depth ≤ 31) (h1D : v1.depth ≤ 31)
    (h2D : v2.depth ≤ 31) (h3D : v3.depth ≤ 31) (h4D : v4.depth ≤ 31)
    (h5D : v5.depth ≤ 31) (h6D : v6.depth ≤ 31)
    (hpV : pE.VarsIn 32 (2 ^ w)) (h0V : v0.VarsIn 32 (2 ^ w))
    (h1V : v1.VarsIn 32 (2 ^ w)) (h2V : v2.VarsIn 32 (2 ^ w))
    (h3V : v3.VarsIn 32 (2 ^ w)) (h4V : v4.VarsIn 32 (2 ^ w))
    (h5V : v5.VarsIn 32 (2 ^ w)) (h6V : v6.VarsIn 32 (2 ^ w)) :
    (hWrite7Row pE v0 v1 v2 v3 v4 v5 v6).AllSlotsLt (2 ^ w) := by
  have ht8 : (eV dvTmp8).VarsIn 32 (2 ^ w) := shbVIn h294 (by decide)
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hAssign_allSlotsLt w dvTmp8 _ ht8.2 h32 hpD hpV
  · exact hStore_allSlotsLt w _ v0 h32 (by decide) (by omega) ht8 h0V
  all_goals
    refine hStore_allSlotsLt w _ _ h32 (by decide) (by omega) ⟨ht8, trivial⟩ ?_
    assumption

lemma hWrite7Row_maxConst {Bnd : ℕ} {pE v0 v1 v2 v3 v4 v5 v6 : HExpr} (h7 : 7 ≤ Bnd)
    (hp : pE.maxConst < Bnd) (h0 : v0.maxConst < Bnd) (h1 : v1.maxConst < Bnd)
    (h2 : v2.maxConst < Bnd) (h3 : v3.maxConst < Bnd) (h4 : v4.maxConst < Bnd)
    (h5 : v5.maxConst < Bnd) (h6 : v6.maxConst < Bnd) :
    (hWrite7Row pE v0 v1 v2 v3 v4 v5 v6).maxConst < Bnd := by
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [hAssign_maxConst, hp]
  · simp [hStore_maxConst, HExpr.maxConst, h0]
  · simp [hStore_maxConst, HExpr.maxConst, h1]; omega
  · simp [hStore_maxConst, HExpr.maxConst, h2]; omega
  · simp [hStore_maxConst, HExpr.maxConst, h3]; omega
  · simp [hStore_maxConst, HExpr.maxConst, h4]; omega
  · simp [hStore_maxConst, HExpr.maxConst, h5]; omega
  · simp [hStore_maxConst, HExpr.maxConst, h6]; omega

lemma hWrite7Row_noStoreOut (pE v0 v1 v2 v3 v4 v5 v6 : HExpr) :
    (hWrite7Row pE v0 v1 v2 v3 v4 v5 v6).NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hAssign_noStoreOut _ _
  all_goals exact hStore_noStoreOut _ _

private lemma shbW7Step {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (h294 : 294 ≤ 2 ^ w)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem k : ℕ) (hk : k ≤ 6)
    {vE : HExpr} (hvD : vE.depth ≤ 31) (hvV : vE.VarsIn 32 (2 ^ w))
    {ptr x : ℕ} (hptr_w : ptr + 6 < 2 ^ w)
    (hwm : ∀ a, wm a < 2 ^ w) (ht8 : wm dvTmp8 = ptr)
    (hvE : vE.LoadsGe 32 w R A Dc wm ∧ evalHExpr w R A Dc wm vE = some x)
    (hrem : hExprCost w vE + 114 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hStore (eAdd (eV dvTmp8) (eC k)) vE) wm om rem =
        some (wm', om, rem') ∧
      rem - (hExprCost w vE + 114) ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧
      wm' (ptr + k) = x ∧ (∀ a, 32 ≤ a → a ≠ ptr + k → wm' a = wm a) :=
  shbStore R A u Dc hw (eAdd (eV dvTmp8) (eC k)) vE (hExprCost w vE + 114) om rem hwm
    (by simp [HExpr.depth]) (Nat.add_le_add_left hvD 1)
    ⟨shbVIn h294 (by decide), trivial⟩ hvV ⟨trivial, trivial⟩ hvE.1
    (shbEvAddC ht8 (by omega) (by omega)) hvE.2 (by dsimp only [hExprCost]; omega) hrem

private lemma shbW7Sum (cp c0 c1 c2 c3 c4 c5 c6 : ℕ) :
    (cp + 24) + ((c0 + 54) + ((c1 + 114) + ((c2 + 114) + ((c3 + 114) +
      ((c4 + 114) + ((c5 + 114) + (c6 + 114))))))) ≤
      cp + c0 + c1 + c2 + c3 + c4 + c5 + c6 + 762 := by omega

private lemma shbW7C0 (w : ℕ) (v0 : HExpr) :
    hExprCost w (eV dvTmp8) + hExprCost w v0 + 30 ≤ hExprCost w v0 + 54 := by
  dsimp only [hExprCost]; omega

lemma evalMemStmt_hWrite7Row {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 3 ≤ w)
    {pE v0 v1 v2 v3 v4 v5 v6 : HExpr} (hpD : pE.depth ≤ 32)
    (h0D : v0.depth ≤ 31) (h1D : v1.depth ≤ 31) (h2D : v2.depth ≤ 31)
    (h3D : v3.depth ≤ 31) (h4D : v4.depth ≤ 31) (h5D : v5.depth ≤ 31) (h6D : v6.depth ≤ 31)
    (hpV : pE.VarsIn 32 (2 ^ w)) (h0V : v0.VarsIn 32 (2 ^ w)) (h1V : v1.VarsIn 32 (2 ^ w))
    (h2V : v2.VarsIn 32 (2 ^ w)) (h3V : v3.VarsIn 32 (2 ^ w)) (h4V : v4.VarsIn 32 (2 ^ w))
    (h5V : v5.VarsIn 32 (2 ^ w)) (h6V : v6.VarsIn 32 (2 ^ w))
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    {ptr x0 x1 x2 x3 x4 x5 x6 : ℕ} (hptr300 : 300 ≤ ptr) (hptr_w : ptr + 6 < 2 ^ w)
    (hpL : pE.LoadsGe 32 w R A Dc wm) (hpE : evalHExpr w R A Dc wm pE = some ptr)
    (h0E : ∀ wm', (∀ a, 32 ≤ a → a = dvTmp8 → wm' a = ptr) →
      (∀ a, 32 ≤ a → a ≠ dvTmp8 → wm' a = wm a) →
      v0.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' v0 = some x0)
    (h1E : ∀ wm', (∀ a, 32 ≤ a → a ≠ dvTmp8 → (a < ptr ∨ ptr + 1 ≤ a) → wm' a = wm a) →
      v1.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' v1 = some x1)
    (h2E : ∀ wm', (∀ a, 32 ≤ a → a ≠ dvTmp8 → (a < ptr ∨ ptr + 2 ≤ a) → wm' a = wm a) →
      v2.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' v2 = some x2)
    (h3E : ∀ wm', (∀ a, 32 ≤ a → a ≠ dvTmp8 → (a < ptr ∨ ptr + 3 ≤ a) → wm' a = wm a) →
      v3.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' v3 = some x3)
    (h4E : ∀ wm', (∀ a, 32 ≤ a → a ≠ dvTmp8 → (a < ptr ∨ ptr + 4 ≤ a) → wm' a = wm a) →
      v4.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' v4 = some x4)
    (h5E : ∀ wm', (∀ a, 32 ≤ a → a ≠ dvTmp8 → (a < ptr ∨ ptr + 5 ≤ a) → wm' a = wm a) →
      v5.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' v5 = some x5)
    (h6E : ∀ wm', (∀ a, 32 ≤ a → a ≠ dvTmp8 → (a < ptr ∨ ptr + 6 ≤ a) → wm' a = wm a) →
      v6.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' v6 = some x6)
    {rem : ℕ} (hrem : hExprCost w pE + hExprCost w v0 + hExprCost w v1 + hExprCost w v2 +
      hExprCost w v3 + hExprCost w v4 + hExprCost w v5 + hExprCost w v6 + 762 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hWrite7Row pE v0 v1 v2 v3 v4 v5 v6) wm om rem =
        some (wm', om, rem') ∧
      rem - (hExprCost w pE + hExprCost w v0 + hExprCost w v1 + hExprCost w v2 +
        hExprCost w v3 + hExprCost w v4 + hExprCost w v5 + hExprCost w v6 + 762) ≤ rem' ∧
      wm' dvTmp8 = ptr ∧
      wm' ptr = x0 ∧ wm' (ptr + 1) = x1 ∧ wm' (ptr + 2) = x2 ∧ wm' (ptr + 3) = x3 ∧
      wm' (ptr + 4) = x4 ∧ wm' (ptr + 5) = x5 ∧ wm' (ptr + 6) = x6 ∧
      (∀ x, 32 ≤ x → x ≠ dvTmp8 → (x < ptr ∨ ptr + 7 ≤ x) → wm' x = wm x) := by
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have h294 : 294 ≤ 2 ^ w := shbLe294Of300 hptr300 hptr_w
  have hp32 : 32 ≤ ptr := shbGe32 hptr300
  have ht8r : 32 ≤ dvTmp8 ∧ dvTmp8 < 300 := by decide
  have hb := shbRemInit (shbW7Sum _ _ _ _ _ _ _ _) hrem
  obtain ⟨w0, r0, he0, hr0, hw0_lt, hv0, hf0⟩ :=
    shbAssign R A u Dc hw1 dvTmp8 pE (hExprCost w pE + 24) om rem hwm hpD hpV hpL hpE
      le_rfl (shbHeadS hb)
  have hb := shbTailS hb hr0
  have hx0 := h0E w0 (fun _ _ h => h ▸ hv0) hf0
  obtain ⟨w1, r1, he1, hr1, hw1_lt, hv1, hf1⟩ :=
    shbStore R A u Dc hw1 (eV dvTmp8) v0 (hExprCost w v0 + 54) om r0 hw0_lt
      (by decide) (Nat.add_le_add_left h0D 1) (shbVIn h294 (by decide)) h0V trivial hx0.1
      (shbEvVar hv0) hx0.2 (shbW7C0 w v0) (shbHeadS hb)
  have hb := shbTailS hb hr1
  have hfr01 : ∀ a, 32 ≤ a → a ≠ dvTmp8 → (a < ptr ∨ ptr + 1 ≤ a) → w1 a = wm a :=
    fun a ha hne hrg => (hf1 a ha (shbRgStep0 hrg)).trans (hf0 a ha hne)
  have h1_t8 : w1 dvTmp8 = ptr := (shbFrReg hf1 hptr300 ht8r).trans hv0
  obtain ⟨w2, r2, he2, hr2, hw2_lt, hv2, hf2⟩ :=
    shbW7Step R A u Dc hw1 h294 om r1 1 (by decide) h1D h1V hptr_w hw1_lt h1_t8
      (h1E w1 hfr01) (shbHeadS hb)
  have hb := shbTailS hb hr2
  have hfr02 := shbFrRowExt hfr01 hf2
  have h2_t8 : w2 dvTmp8 = ptr := (shbFrReg hf2 (shbGeAdd hptr300 1) ht8r).trans h1_t8
  obtain ⟨w3, r3, he3, hr3, hw3_lt, hv3, hf3⟩ :=
    shbW7Step R A u Dc hw1 h294 om r2 2 (by decide) h2D h2V hptr_w hw2_lt h2_t8
      (h2E w2 hfr02) (shbHeadS hb)
  have hb := shbTailS hb hr3
  have hfr03 := shbFrRowExt hfr02 hf3
  have h3_t8 : w3 dvTmp8 = ptr := (shbFrReg hf3 (shbGeAdd hptr300 2) ht8r).trans h2_t8
  obtain ⟨w4, r4, he4, hr4, hw4_lt, hv4, hf4⟩ :=
    shbW7Step R A u Dc hw1 h294 om r3 3 (by decide) h3D h3V hptr_w hw3_lt h3_t8
      (h3E w3 hfr03) (shbHeadS hb)
  have hb := shbTailS hb hr4
  have hfr04 := shbFrRowExt hfr03 hf4
  have h4_t8 : w4 dvTmp8 = ptr := (shbFrReg hf4 (shbGeAdd hptr300 3) ht8r).trans h3_t8
  obtain ⟨w5, r5, he5, hr5, hw5_lt, hv5, hf5⟩ :=
    shbW7Step R A u Dc hw1 h294 om r4 4 (by decide) h4D h4V hptr_w hw4_lt h4_t8
      (h4E w4 hfr04) (shbHeadS hb)
  have hb := shbTailS hb hr5
  have hfr05 := shbFrRowExt hfr04 hf5
  have h5_t8 : w5 dvTmp8 = ptr := (shbFrReg hf5 (shbGeAdd hptr300 4) ht8r).trans h4_t8
  obtain ⟨w6, r6, he6, hr6, hw6_lt, hv6, hf6⟩ :=
    shbW7Step R A u Dc hw1 h294 om r5 5 (by decide) h5D h5V hptr_w hw5_lt h5_t8
      (h5E w5 hfr05) (shbHeadS hb)
  have hb := shbTailS hb hr6
  have hfr06 := shbFrRowExt hfr05 hf6
  have h6_t8 : w6 dvTmp8 = ptr := (shbFrReg hf6 (shbGeAdd hptr300 5) ht8r).trans h5_t8
  obtain ⟨w7, r7, he7, hr7, _, hv7, hf7⟩ :=
    shbW7Step R A u Dc hw1 h294 om r6 6 (by decide) h6D h6V hptr_w hw6_lt h6_t8
      (h6E w6 hfr06) (shbHeadL hb)
  have hdone := shbTailL hb hr7
  have hev : evalMemStmt w R A u Dc (hWrite7Row pE v0 v1 v2 v3 v4 v5 v6) wm om rem =
      some (w7, om, r7) := by
    dsimp only [hWrite7Row, mSeqList]
    exact hMemStmt_seq_eq hw1 hwm he0 (hMemStmt_seq_eq hw1 hw0_lt he1
      (hMemStmt_seq_eq hw1 hw1_lt he2 (hMemStmt_seq_eq hw1 hw2_lt he3
        (hMemStmt_seq_eq hw1 hw3_lt he4 (hMemStmt_seq_eq hw1 hw4_lt he5
          (hMemStmt_seq_eq hw1 hw5_lt he6 he7))))))
  have hpk : ∀ i, 32 ≤ ptr + i := shbGeAdd hp32
  exact ⟨w7, r7, hev, hdone,
    (shbFrReg hf7 (shbGeAdd hptr300 6) ht8r).trans h6_t8,
    (hf7 ptr hp32 (shbAddNe0 (by decide))).trans
      ((hf6 ptr hp32 (shbAddNe0 (by decide))).trans
        ((hf5 ptr hp32 (shbAddNe0 (by decide))).trans
          ((hf4 ptr hp32 (shbAddNe0 (by decide))).trans
            ((hf3 ptr hp32 (shbAddNe0 (by decide))).trans
              ((hf2 ptr hp32 (shbAddNe0 (by decide))).trans hv1))))),
    (hf7 _ (hpk 1) (shbAddNe (by decide))).trans
      ((hf6 _ (hpk 1) (shbAddNe (by decide))).trans
        ((hf5 _ (hpk 1) (shbAddNe (by decide))).trans
          ((hf4 _ (hpk 1) (shbAddNe (by decide))).trans
            ((hf3 _ (hpk 1) (shbAddNe (by decide))).trans hv2)))),
    (hf7 _ (hpk 2) (shbAddNe (by decide))).trans
      ((hf6 _ (hpk 2) (shbAddNe (by decide))).trans
        ((hf5 _ (hpk 2) (shbAddNe (by decide))).trans
          ((hf4 _ (hpk 2) (shbAddNe (by decide))).trans hv3))),
    (hf7 _ (hpk 3) (shbAddNe (by decide))).trans
      ((hf6 _ (hpk 3) (shbAddNe (by decide))).trans
        ((hf5 _ (hpk 3) (shbAddNe (by decide))).trans hv4)),
    (hf7 _ (hpk 4) (shbAddNe (by decide))).trans
      ((hf6 _ (hpk 4) (shbAddNe (by decide))).trans hv5),
    (hf7 _ (hpk 5) (shbAddNe (by decide))).trans hv6,
    hv7, shbFrRowExt hfr06 hf7⟩

def hCopySideSlots (slotListPtrE degE : HExpr) (sideOff : ℕ) : MemStmt :=
  mSeqList
    [ hAssign dvTmpC slotListPtrE,
      hForRange dvI dvIBnd (eC 0) degE (mSeqList
        [ hAssign dvTmp1 (eLoad (eAdd (eV dvTmpC) (eMul (eC 2) (eV dvI)))),
          hAssign dvTmp2 (eLoad (eAdd (eAdd (eV dvTmpC) (eMul (eC 2) (eV dvI))) (eC 1))),
          hAssign dvTmp3 (eLoad (eAdd (eAdd (eV dvWorkE) (eMul (eC 2) (eV dvTmp1)))
            (eC sideOff))),
          hAssign dvTmp4 (eLoad (eAdd (eAdd (eV dvWorkF) (eMul (eC 3) (eV dvTmp1))) (eC 2))),
          hStoreTriple (eV dvHeap) (eV dvTmp2) (eV dvTmp3) (eV dvTmp4),
          hAssign dvHeap (eAdd (eV dvHeap) (eC 3)) ]) ]

lemma hCopySideSlots_allSlotsLt (w : ℕ) (sE dE : HExpr) (sideOff : ℕ)
    (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w) (hsD : sE.depth ≤ 32) (hdD : dE.depth ≤ 32)
    (hsV : sE.VarsIn 32 (2 ^ w)) (hdV : dE.VarsIn 32 (2 ^ w)) :
    (hCopySideSlots sE dE sideOff).AllSlotsLt (2 ^ w) := by
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact hAssign_allSlotsLt w dvTmpC _ (shbSLt h294 (by decide)) h32 hsD hsV
  · refine hForRange_allSlotsLt w dvI dvIBnd _ _ _ h32
      (shbVIn h294 (by decide)) (shbSLt h294 (by decide))
      (by decide) hdD trivial hdV ?_
    refine hAllSlotsLt_mSeqList _ fun s' hs' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hAssign_allSlotsLt w dvTmp1 _ (shbSLt h294 (by decide)) h32 (by decide)
        ⟨shbVIn h294 (by decide), ⟨trivial, shbVIn h294 (by decide)⟩⟩
    · exact hAssign_allSlotsLt w dvTmp2 _ (shbSLt h294 (by decide)) h32 (by decide)
        ⟨⟨shbVIn h294 (by decide), ⟨trivial, shbVIn h294 (by decide)⟩⟩, trivial⟩
    · exact hAssign_allSlotsLt w dvTmp3 _ (shbSLt h294 (by decide)) h32 (by simp [HExpr.depth])
        ⟨⟨shbVIn h294 (by decide), ⟨trivial, shbVIn h294 (by decide)⟩⟩, trivial⟩
    · exact hAssign_allSlotsLt w dvTmp4 _ (shbSLt h294 (by decide)) h32 (by decide)
        ⟨⟨shbVIn h294 (by decide), ⟨trivial, shbVIn h294 (by decide)⟩⟩, trivial⟩
    · exact hStoreTriple_allSlotsLt w _ _ _ _ h32 (by decide) (by decide) (by decide) (by decide)
        (shbVIn h294 (by decide)) (shbVIn h294 (by decide))
        (shbVIn h294 (by decide)) (shbVIn h294 (by decide))
    · exact hAssign_allSlotsLt w dvHeap _ (shbSLt h294 (by decide)) h32 (by decide)
        ⟨shbVIn h294 (by decide), trivial⟩

lemma hCopySideSlots_maxConst {Bnd : ℕ} {sE dE : HExpr} {sideOff : ℕ}
    (hs_off : sideOff < Bnd) (h3 : 3 < Bnd) (hs : sE.maxConst < Bnd) (hd : dE.maxConst < Bnd) :
    (hCopySideSlots sE dE sideOff).maxConst < Bnd := by
  refine mSeqList_maxConst_lt _ (by omega) fun s hs' => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
  rcases hs' with rfl | rfl
  · simp [hAssign_maxConst, hs]
  · rw [hForRange_maxConst]
    refine max_lt (by simp [HExpr.maxConst]; omega) (max_lt hd (max_lt (by omega) ?_))
    refine mSeqList_maxConst_lt _ (by omega) fun t ht => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [hAssign_maxConst, HExpr.maxConst]; omega
    · simp [hAssign_maxConst, HExpr.maxConst]; omega
    · simp [hAssign_maxConst, HExpr.maxConst]; omega
    · simp [hAssign_maxConst, HExpr.maxConst]; omega
    · exact hStoreTriple_maxConst (by omega) (by simp [HExpr.maxConst]; omega)
        (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
        (by simp [HExpr.maxConst]; omega)
    · simp [hAssign_maxConst, HExpr.maxConst]; omega

lemma hCopySideSlots_noStoreOut (sE dE : HExpr) (sideOff : ℕ) :
    (hCopySideSlots sE dE sideOff).NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact hAssign_noStoreOut _ _
  · refine hForRange_noStoreOut _ _ _ _ (MemStmt.noStoreOut_mSeqList _ fun t ht => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hAssign_noStoreOut _ _
    · exact hAssign_noStoreOut _ _
    · exact hAssign_noStoreOut _ _
    · exact hAssign_noStoreOut _ _
    · exact hStoreTriple_noStoreOut _ _ _ _
    · exact hAssign_noStoreOut _ _

def copySideSlotsStepCost (w : ℕ) : ℕ := 700 * w + 2000

def copySideSlotsLoopClobs : List ℕ :=
  [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvHeap]

def copySideSlotsClobs : List ℕ :=
  dvTmpC :: copySideSlotsLoopClobs

private lemma shbCSSBody_lt300 :
    ∀ x ∈ [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvHeap], x < 300 := by decide
private lemma shbCSSLoop_lt300 : ∀ x ∈ copySideSlotsLoopClobs, x < 300 := by decide
private lemma shbCSS_lt300 : ∀ x ∈ copySideSlotsClobs, x < 300 := by decide
private lemma shbCSSBody_sub_loop :
    ∀ x ∈ [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvHeap], x ∈ copySideSlotsLoopClobs := by decide
private lemma shbCSSLoop_sub :
    ∀ x ∈ copySideSlotsLoopClobs, x ∈ copySideSlotsClobs := by decide

private lemma shbCSSStepSum (w : ℕ) :
    (66 * w + 234) + ((66 * w + 294) + ((66 * w + 294) + ((66 * w + 294) + (354 + 108)))) ≤
      copySideSlotsStepCost w - 174 := by
  dsimp only [copySideSlotsStepCost]; omega

private lemma shbCSSOuterSum (cs cd dc : ℕ) :
    (cs + 24) + (102 + cd + dc) ≤ 300 + cs + cd + dc := by omega

private lemma shbCSS174 (w : ℕ) : 174 ≤ copySideSlotsStepCost w := by
  dsimp only [copySideSlotsStepCost]; omega

private lemma shbCSSTripCost (w : ℕ) :
    3 * hExprCost w (eV dvHeap) + hExprCost w (eV dvTmp2) +
      hExprCost w (eV dvTmp3) + hExprCost w (eV dvTmp4) + 210 = 354 := by
  dsimp only [hExprCost]

lemma evalMemStmt_hCopySideSlots {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (sE dE : HExpr) (sideOff : ℕ) (hsD : sE.depth ≤ 32) (hdD : dE.depth ≤ 32)
    (hsV : sE.VarsIn 32 (2 ^ w)) (hdV : dE.VarsIn 32 (2 ^ w))
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (slotPtr deg tgtPtr aTblPtr hpStart : ℕ)
    (eIdxFn oldOffFn tgtOffFn widthFn : Fin deg → ℕ)
    (hSlot : ∀ k : Fin deg,
      wm (slotPtr + 2 * k.val) = eIdxFn k ∧ wm (slotPtr + 2 * k.val + 1) = oldOffFn k)
    (hTgt : ∀ k : Fin deg, wm (tgtPtr + 2 * eIdxFn k + sideOff) = tgtOffFn k)
    (hWid : ∀ k : Fin deg, wm (aTblPtr + 3 * eIdxFn k + 2) = widthFn k)
    (h32_slot : 0 < deg → 300 ≤ slotPtr) (hSlot_w : 0 < deg → slotPtr + 2 * deg < 2 ^ w)
    (h32_tgt : 0 < deg → 300 ≤ tgtPtr)
    (hTgt_w : ∀ k : Fin deg, tgtPtr + 2 * eIdxFn k + sideOff < 2 ^ w)
    (h32_atbl : 0 < deg → 300 ≤ aTblPtr)
    (hWid_w : ∀ k : Fin deg, aTblPtr + 3 * eIdxFn k + 2 < 2 ^ w)
    (hSlotDisj : 0 < deg → slotPtr + 2 * deg ≤ hpStart ∨ hpStart + 3 * deg ≤ slotPtr)
    (hTgtDisj : ∀ k : Fin deg, tgtPtr + 2 * eIdxFn k + sideOff < hpStart ∨
      hpStart + 3 * deg ≤ tgtPtr + 2 * eIdxFn k + sideOff)
    (hWidDisj : ∀ k : Fin deg, aTblPtr + 3 * eIdxFn k + 2 < hpStart ∨
      hpStart + 3 * deg ≤ aTblPtr + 3 * eIdxFn k + 2)
    (h32_hp : 300 ≤ hpStart) (hHpEnd : hpStart + 3 * deg < 2 ^ w)
    (hsOff_w : sideOff < 2 ^ w) (hDeg_w : deg < 2 ^ (w - 1))
    (hEIdx_half : ∀ k : Fin deg, eIdxFn k < 2 ^ (w - 1))
    (hWE : wm dvWorkE = tgtPtr) (hWF : wm dvWorkF = aTblPtr) (hHp : wm dvHeap = hpStart)
    (hsL : sE.LoadsGe 32 w R A Dc wm ∧ evalHExpr w R A Dc wm sE = some slotPtr)
    (hdL : ∀ wm', (∀ a, 32 ≤ a → a ≠ dvTmpC → a ≠ dvI → wm' a = wm a) →
      dE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' dE = some deg)
    {rem : ℕ} (hrem : 300 + hExprCost w sE + hExprCost w dE +
      deg * copySideSlotsStepCost w ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hCopySideSlots sE dE sideOff) wm om rem =
        some (wm', om, rem') ∧
      rem - (300 + hExprCost w sE + hExprCost w dE +
        deg * copySideSlotsStepCost w) ≤ rem' ∧
      wm' dvHeap = hpStart + 3 * deg ∧
      (∀ k : Fin deg,
        wm' (hpStart + 3 * k.val) = oldOffFn k ∧
        wm' (hpStart + 3 * k.val + 1) = tgtOffFn k ∧
        wm' (hpStart + 3 * k.val + 2) = widthFn k) ∧
      (∀ x, 32 ≤ x → x ∉ copySideSlotsClobs →
        (x < hpStart ∨ hpStart + 3 * deg ≤ x) → wm' x = wm x) := by
  obtain ⟨hw1, hw2, _, _, h294⟩ := shbW9 hw
  have h1_w : 1 < 2 ^ w := shbSLt h294 (by decide)
  have h2_w : 2 < 2 ^ w := shbSLt h294 (by decide)
  have h3_w : 3 < 2 ^ w := shbSLt h294 (by decide)
  have hbo := shbRemInit (shbCSSOuterSum _ _ _) hrem
  obtain ⟨wm1, rem1, hev1, hrem1, hwm1_lt, hv1, hfr1⟩ :=
    shbAssign R A u Dc hw1 dvTmpC sE (hExprCost w sE + 24) om rem hwm hsD hsV
      hsL.1 hsL.2 le_rfl (shbHeadS hbo)
  have hbo := shbTailS hbo hrem1
  have h1_hp : wm1 dvHeap = hpStart := (hfr1 dvHeap (by decide) (by decide)).trans hHp
  have h1_we : wm1 dvWorkE = tgtPtr := (hfr1 dvWorkE (by decide) (by decide)).trans hWE
  have h1_wf : wm1 dvWorkF = aTblPtr := (hfr1 dvWorkF (by decide) (by decide)).trans hWF
  have hdL' : ∀ wm', (∀ a, 32 ≤ a → a ≠ dvI → wm' a = wm1 a) →
      dE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' dE = some deg :=
    fun wm' hw' => hdL wm' fun a ha hc hi => (hw' a ha hi).trans (hfr1 a ha hc)
  let body := mSeqList
    [ hAssign dvTmp1 (eLoad (eAdd (eV dvTmpC) (eMul (eC 2) (eV dvI)))),
      hAssign dvTmp2 (eLoad (eAdd (eAdd (eV dvTmpC) (eMul (eC 2) (eV dvI))) (eC 1))),
      hAssign dvTmp3 (eLoad (eAdd (eAdd (eV dvWorkE) (eMul (eC 2) (eV dvTmp1)))
        (eC sideOff))),
      hAssign dvTmp4 (eLoad (eAdd (eAdd (eV dvWorkF) (eMul (eC 3) (eV dvTmp1))) (eC 2))),
      hStoreTriple (eV dvHeap) (eV dvTmp2) (eV dvTmp3) (eV dvTmp4),
      hAssign dvHeap (eAdd (eV dvHeap) (eC 3)) ]
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun n w0 =>
    n ≤ deg ∧ w0 dvIBnd = deg ∧ w0 dvI = deg - n ∧
    w0 dvHeap = hpStart + 3 * (deg - n) ∧
    (∀ k : Fin deg, k.val < deg - n →
      w0 (hpStart + 3 * k.val) = oldOffFn k ∧
      w0 (hpStart + 3 * k.val + 1) = tgtOffFn k ∧
      w0 (hpStart + 3 * k.val + 2) = widthFn k) ∧
    (∀ x, 32 ≤ x → x ∉ copySideSlotsLoopClobs →
      (x < hpStart ∨ hpStart + 3 * (deg - n) ≤ x) → w0 x = wm1 x)
  have hhp32 : 32 ≤ hpStart := shbGe32 h32_hp
  have hfr_inv : ∀ n w1 w2, (∀ x, 32 ≤ x → w1 x = w2 x) → Inv n w1 → Inv n w2 := by
    intro n w1 w2 heq ⟨hn, hb, hi, hh, hrow, hkeep⟩
    refine ⟨hn, (heq dvIBnd (by decide)).symm.trans hb, (heq dvI (by decide)).symm.trans hi,
      (heq dvHeap (by decide)).symm.trans hh, fun k hk => ?_,
      fun x hx hn1 hrg => (heq x hx).symm.trans (hkeep x hx hn1 hrg)⟩
    obtain ⟨r0, r1, r2⟩ := hrow k hk
    exact ⟨(heq _ (shbGeAdd hhp32 _)).symm.trans r0,
      (heq _ (shbGeAdd2 hhp32 _ 1)).symm.trans r1,
      (heq _ (shbGeAdd2 hhp32 _ 2)).symm.trans r2⟩
  have hinit : ∀ w2, (∀ x, 32 ≤ x → w2 x =
      Function.update (Function.update wm1 dvI 0) dvIBnd deg x) → Inv (deg - 0) w2 := by
    intro w2 h2
    refine ⟨Nat.sub_le _ _, ?_, ?_, ?_, fun _ hk => (shbNotLtSubZero hk).elim,
      fun x hx hn1 _ => ?_⟩
    · rw [h2 dvIBnd (by decide), Function.update_self]
    · rw [h2 dvI (by decide), Function.update_of_ne (by decide), Function.update_self]
      exact shbSubZeroSelf deg
    · rw [h2 dvHeap (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), h1_hp, ← shbSubZeroSelf deg, Nat.mul_zero, Nat.add_zero]
    · rw [h2 x hx, Function.update_of_ne (shbNeOfNotMem (by decide) hn1),
        Function.update_of_ne (shbNeOfNotMem (by decide) hn1)]
  have hlo : ∀ n w0, Inv n w0 → w0 dvIBnd = deg ∧ w0 dvI = deg - n ∧
      (0 < n → w0 dvI < deg) :=
    fun _ _ ⟨hn, hb, hi, _⟩ => ⟨hb, hi, fun hp => hi ▸ shbSubLt hp hn⟩
  have hstep : ∀ n w0 o0 r0, 0 < n → Inv n w0 → (∀ a, w0 a < 2 ^ w) →
      copySideSlotsStepCost w - 174 ≤ r0 →
      ∃ w1 o1 r1,
        evalMemStmt w R A u Dc body w0 o0 r0 = some (w1, o1, r1) ∧
        r0 - (copySideSlotsStepCost w - 174) ≤ r1 ∧
        w1 dvI = w0 dvI ∧ w1 dvIBnd = w0 dvIBnd ∧
        Inv (n - 1) (Function.update w1 dvI (w0 dvI + 1)) := by
    intro n w0 o0 r0 hn_pos ⟨hn_le, hb, hi, hh, hrow, hkeep⟩ hw0 hr0
    let k : Fin deg := ⟨deg - n, shbSubLt hn_pos hn_le⟩
    have hdeg_pos : 0 < deg := Nat.zero_lt_of_lt k.isLt
    have hs300 := h32_slot hdeg_pos; have hsw := hSlot_w hdeg_pos
    have ht300 := h32_tgt hdeg_pos; have ha300 := h32_atbl hdeg_pos
    have hsd := hSlotDisj hdeg_pos
    have hk_half : k.val < 2 ^ (w - 1) := lt_trans k.isLt hDeg_w
    have hpk_le : hpStart + 3 * k.val ≤ hpStart + 3 * deg := shbMulLe (Nat.le_of_lt k.isLt)
    have hpk300 : 300 ≤ hpStart + 3 * k.val := shbGeAdd h32_hp _
    have hpk3_w : hpStart + 3 * k.val + 3 < 2 ^ w :=
      lt_of_le_of_lt (shbStrideLe k.isLt le_rfl) hHpEnd
    have h0_c : w0 dvTmpC = slotPtr :=
      (hkeep dvTmpC (by decide) (by decide) (Or.inl (shbLt300 (by decide) h32_hp))).trans hv1
    have h0_e : w0 dvWorkE = tgtPtr :=
      (hkeep dvWorkE (by decide) (by decide) (Or.inl (shbLt300 (by decide) h32_hp))).trans h1_we
    have h0_f : w0 dvWorkF = aTblPtr :=
      (hkeep dvWorkF (by decide) (by decide) (Or.inl (shbLt300 (by decide) h32_hp))).trans h1_wf
    have h_pres : ∀ x, 300 ≤ x → (x < hpStart ∨ hpStart + 3 * deg ≤ x) → w0 x = wm x :=
      fun x hx hrg =>
        (hkeep x (shbGe32 hx) (shbNotMem300 shbCSSLoop_lt300 hx)
          (shbRgWiden le_rfl hpk_le hrg)).trans (shbFrHeap hfr1 (by decide) hx)
    have hs0_300 : 300 ≤ slotPtr + 2 * k.val := shbGeAdd hs300 _
    have hs1_300 : 300 ≤ slotPtr + 2 * k.val + 1 := shbGeAdd hs0_300 1
    have ht_300 : 300 ≤ tgtPtr + 2 * eIdxFn k + sideOff := shbGeAdd2 ht300 _ _
    have hw_300 : 300 ≤ aTblPtr + 3 * eIdxFn k + 2 := shbGeAdd2 ha300 _ _
    have hk_s0 : w0 (slotPtr + 2 * k.val) = eIdxFn k :=
      (h_pres _ hs0_300 (shbStrideDisj0 k.isLt (by decide) hsd)).trans (hSlot k).1
    have hk_s1 : w0 (slotPtr + 2 * k.val + 1) = oldOffFn k :=
      (h_pres _ hs1_300 (shbStrideDisj k.isLt (by decide) hsd)).trans (hSlot k).2
    have hk_tgt : w0 (tgtPtr + 2 * eIdxFn k + sideOff) = tgtOffFn k :=
      (h_pres _ ht_300 (hTgtDisj k)).trans (hTgt k)
    have hk_wid : w0 (aTblPtr + 3 * eIdxFn k + 2) = widthFn k :=
      (h_pres _ hw_300 (hWidDisj k)).trans (hWid k)
    have h0_i : w0 dvI = k.val := hi
    have hbd := shbRemInit (shbCSSStepSum w) hr0
    obtain ⟨w1, r1, hev_1, hr1, hw1_lt, hv_1, hf1⟩ :=
      shbAssignLoadAddMul R A u Dc hw1 h294 dvTmp1 dvTmpC 2 dvI (by decide) (by decide)
        o0 r0 hw0 h0_c h0_i h2_w hk_half (shbGe32 hs0_300)
        (lt_trans (shbStrideLt0 k.isLt (by decide) le_rfl) hsw) hk_s0 (shbHeadS hbd)
    have hbd := shbTailS hbd hr1
    have h1_c : w1 dvTmpC = slotPtr := (hf1 dvTmpC (by decide) (by decide)).trans h0_c
    have h1_i : w1 dvI = k.val := (hf1 dvI (by decide) (by decide)).trans h0_i
    have h1_s1 : w1 (slotPtr + 2 * k.val + 1) = oldOffFn k :=
      (shbFrHeap hf1 (by decide) hs1_300).trans hk_s1
    obtain ⟨w2, r2, hev_2, hr2, hw2_lt, hv_2, hf2⟩ :=
      shbAssignLoadAddMulC R A u Dc hw1 h294 dvTmp2 dvTmpC 2 dvI 1 (by decide) (by decide)
        o0 r1 hw1_lt h1_c h1_i h2_w h1_w hk_half (shbGe32 hs1_300)
        (lt_trans (shbStrideLt k.isLt (by decide) le_rfl) hsw) h1_s1 (shbHeadS hbd)
    have hbd := shbTailS hbd hr2
    have h2_t1 : w2 dvTmp1 = eIdxFn k := (hf2 dvTmp1 (by decide) (by decide)).trans hv_1
    have h2_we : w2 dvWorkE = tgtPtr :=
      (hf2 dvWorkE (by decide) (by decide)).trans ((hf1 dvWorkE (by decide) (by decide)).trans h0_e)
    have h2_tgt : w2 (tgtPtr + 2 * eIdxFn k + sideOff) = tgtOffFn k :=
      (shbFrHeap hf2 (by decide) ht_300).trans ((shbFrHeap hf1 (by decide) ht_300).trans hk_tgt)
    obtain ⟨w3, r3, hev_3, hr3, hw3_lt, hv_3, hf3⟩ :=
      shbAssignLoadAddMulC R A u Dc hw1 h294 dvTmp3 dvWorkE 2 dvTmp1 sideOff
        (by decide) (by decide) o0 r2 hw2_lt h2_we h2_t1 h2_w hsOff_w (hEIdx_half k)
        (shbGe32 ht_300) (hTgt_w k) h2_tgt (shbHeadS hbd)
    have hbd := shbTailS hbd hr3
    have h3_t1 : w3 dvTmp1 = eIdxFn k := (hf3 dvTmp1 (by decide) (by decide)).trans h2_t1
    have h3_wf : w3 dvWorkF = aTblPtr :=
      (hf3 dvWorkF (by decide) (by decide)).trans ((hf2 dvWorkF (by decide) (by decide)).trans
        ((hf1 dvWorkF (by decide) (by decide)).trans h0_f))
    have h3_wid : w3 (aTblPtr + 3 * eIdxFn k + 2) = widthFn k :=
      (shbFrHeap hf3 (by decide) hw_300).trans ((shbFrHeap hf2 (by decide) hw_300).trans
        ((shbFrHeap hf1 (by decide) hw_300).trans hk_wid))
    obtain ⟨w4, r4, hev_4, hr4, hw4_lt, hv_4, hf4⟩ :=
      shbAssignLoadAddMulC R A u Dc hw1 h294 dvTmp4 dvWorkF 3 dvTmp1 2 (by decide) (by decide)
        o0 r3 hw3_lt h3_wf h3_t1 h3_w h2_w (hEIdx_half k)
        (shbGe32 hw_300) (hWid_w k) h3_wid (shbHeadS hbd)
    have hbd := shbTailS hbd hr4
    have h4_hp : w4 dvHeap = hpStart + 3 * k.val :=
      (hf4 dvHeap (by decide) (by decide)).trans ((hf3 dvHeap (by decide) (by decide)).trans
        ((hf2 dvHeap (by decide) (by decide)).trans
          ((hf1 dvHeap (by decide) (by decide)).trans hh)))
    have h4_t2 : w4 dvTmp2 = oldOffFn k :=
      (hf4 dvTmp2 (by decide) (by decide)).trans ((hf3 dvTmp2 (by decide) (by decide)).trans hv_2)
    have h4_t3 : w4 dvTmp3 = tgtOffFn k := (hf4 dvTmp3 (by decide) (by decide)).trans hv_3
    obtain ⟨w5, r5, hev_5, hr5, hw5_0, hw5_1, hw5_2, hf5⟩ :=
      evalMemStmt_hStoreTriple (R := R) (A := A) (u := u) (Dc := Dc)
        (pE := eV dvHeap) (v0 := eV dvTmp2) (v1 := eV dvTmp3) (v2 := eV dvTmp4)
        (om := o0) (rem := r4) (ptr := hpStart + 3 * k.val)
        (x0 := oldOffFn k) (x1 := tgtOffFn k) (x2 := widthFn k)
        hw2 (by decide) (by decide) (by decide) (by decide)
        (shbVIn h294 (by decide)) (shbVIn h294 (by decide))
        (shbVIn h294 (by decide)) (shbVIn h294 (by decide)) hw4_lt
        (shbGe32 hpk300) (shbAddLt hpk3_w (by decide))
        trivial trivial (fun _ _ => trivial) (fun _ _ => trivial)
        (shbEvVar h4_hp) (shbEvVar h4_t2)
        (fun _ hfr => shbEvVar ((shbFrReg hfr hpk300 (by decide)).trans h4_t3))
        (fun _ hfr => shbEvVar ((shbFrRegRg hfr hpk300 (by decide)).trans hv_4))
        (fun _ hfr => ⟨trivial, shbEvVar ((shbFrRegRg hfr hpk300 (by decide)).trans h4_hp)⟩)
        (shbHeadSEq (shbCSSTripCost w) hbd)
    have hbd := shbTailSEq (shbCSSTripCost w) hbd hr5
    have hw5_lt := (evalMemStmt_props w R A u Dc hw1 r4 _ w4 o0 w5 o0 r5 hev_5 hw4_lt).2
    have h5_hp : w5 dvHeap = hpStart + 3 * k.val :=
      (shbFrRegRg hf5 hpk300 (by decide)).trans h4_hp
    obtain ⟨w6, r6, hev_6, hr6, _, hv_6, hf6⟩ :=
      shbAssignAddC R A u Dc hw1 h294 dvHeap dvHeap 3 (by decide) o0 r5 hw5_lt h5_hp
        h3_w hpk3_w (shbHeadL hbd)
    have hdone := shbTailL hbd hr6
    have hev_b : evalMemStmt w R A u Dc body w0 o0 r0 = some (w6, o0, r6) := by
      dsimp only [body, mSeqList]
      exact hMemStmt_seq_eq hw1 hw0 hev_1 (hMemStmt_seq_eq hw1 hw1_lt hev_2
        (hMemStmt_seq_eq hw1 hw2_lt hev_3 (hMemStmt_seq_eq hw1 hw3_lt hev_4
          (hMemStmt_seq_eq hw1 hw4_lt hev_5 hev_6))))
    have hfr06 : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvHeap] →
        (x < hpStart + 3 * k.val ∨ hpStart + 3 * k.val + 3 ≤ x) → w6 x = w0 x :=
      fun x hx hn hrg =>
        (hf6 x hx (shbNeOfNotMem (by decide) hn)).trans
          ((hf5 x hx hrg).trans
            ((hf4 x hx (shbNeOfNotMem (by decide) hn)).trans
              ((hf3 x hx (shbNeOfNotMem (by decide) hn)).trans
                ((hf2 x hx (shbNeOfNotMem (by decide) hn)).trans
                  (hf1 x hx (shbNeOfNotMem (by decide) hn))))))
    have h6_i : w6 dvI = w0 dvI :=
      hfr06 dvI (by decide) (by decide) (Or.inl (shbLt300 (by decide) hpk300))
    have h6_b : w6 dvIBnd = w0 dvIBnd :=
      hfr06 dvIBnd (by decide) (by decide) (Or.inl (shbLt300 (by decide) hpk300))
    have hsub1 : deg - (n - 1) = k.val + 1 := shbSubPred hn_pos hn_le
    refine ⟨w6, o0, r6, hev_b, hdone, h6_i, h6_b, shbSubPredLe hn_le, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by decide), h6_b, hb]
    · rw [Function.update_self, h0_i, hsub1]
    · rw [Function.update_of_ne (by decide), hv_6, hsub1, shbMulStep]
    · intro k' hk'
      rw [hsub1] at hk'
      by_cases hlt : k'.val < k.val
      · obtain ⟨q0, q1, q2⟩ := hrow k' hlt
        have hu : ∀ d < 3, Function.update w6 dvI (w0 dvI + 1)
            (hpStart + 3 * k'.val + d) = w0 (hpStart + 3 * k'.val + d) := fun d hd =>
          have hx : 300 ≤ hpStart + 3 * k'.val + d := shbGeAdd2 h32_hp _ d
          (shbUpdHi (by decide) hx).trans
            (hfr06 _ (shbGe32 hx) (shbNotMem300 shbCSSBody_lt300 hx)
              (Or.inl (shbStridePrev hlt hd)))
        exact ⟨(hu 0 (by decide)).trans q0, (hu 1 (by decide)).trans q1,
          (hu 2 (by decide)).trans q2⟩
      · have hk_eq : k' = k := Fin.ext (shbEqOfLtSucc hk' hlt)
        subst hk_eq
        have hup : ∀ d, Function.update w6 dvI (w0 dvI + 1)
            (hpStart + 3 * k.val + d) = w5 (hpStart + 3 * k.val + d) := fun d =>
          have hx : 300 ≤ hpStart + 3 * k.val + d := shbGeAdd hpk300 d
          (shbUpdHi (by decide) hx).trans (shbFrHeap hf6 (by decide) hx)
        exact ⟨(hup 0).trans hw5_0, (hup 1).trans hw5_1, (hup 2).trans hw5_2⟩
    · intro x hx hn hrg
      rw [hsub1] at hrg
      obtain ⟨hrg1, hrg2⟩ := shbRgStride hrg
      rw [Function.update_of_ne (shbNeOfNotMem (by decide) hn)]
      exact (hfr06 x hx (shbSubMem shbCSSBody_sub_loop hn) hrg1).trans (hkeep x hx hn hrg2)
  have hfc := shbFor0ECost w dE deg (copySideSlotsStepCost w) (shbCSS174 w)
  obtain ⟨wmF, omF, remF, hevF, hremF, hInvF⟩ :=
    evalMemStmt_hForRange_run (u := u) hw1 dvI dvIBnd
      (shbVIn h294 (by decide)) (shbVIn h294 (by decide)) (by decide)
      (eC 0) dE body (copySideSlotsStepCost w - 174)
      (by decide) hdD trivial hdV wm1 om rem1 0 deg hwm1_lt trivial
      (evalHExpr_const (Nat.two_pow_pos w)) hdL' (Nat.zero_le _) (shbHalfLt hw1 hDeg_w)
      Inv hfr_inv hinit hlo hstep (shbHeadLEq hfc hbo)
  have homF : omF = om := evalMemStmt_hForRange_om_eq hw1
    (MemStmt.noStoreOut_mSeqList _ fun s hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hAssign_noStoreOut _ _
      · exact hAssign_noStoreOut _ _
      · exact hAssign_noStoreOut _ _
      · exact hAssign_noStoreOut _ _
      · exact hStoreTriple_noStoreOut _ _ _ _
      · exact hAssign_noStoreOut _ _) hevF
  subst homF
  rcases hInvF with ⟨_, _, _, hF_hp, hF_row, hF_keep⟩
  rw [Nat.sub_zero] at hF_hp hF_row hF_keep
  exact ⟨wmF, remF, hMemStmt_seq_eq hw1 hwm hev1 hevF, shbTailLEq hfc hbo hremF, hF_hp,
    fun k => hF_row k k.isLt,
    fun x hx hnot hrg => (hF_keep x hx (shbSubMem shbCSSLoop_sub hnot) hrg).trans
      (hfr1 x hx (shbNeOfNotMem (by decide) hnot))⟩

def buildUnitArcStepDescBody : MemStmt :=
  mSeqList
    [ hAssign dvTmp5 (eLoad (eAdd (eV dvWorkB) (eV dvV))),
      hAssign dvTmp6 (eAdd (eV dvWorkG) (eMul (eC 5) (eV dvTmp5))),
      hAssign dvWorkH (eLoad (eV dvTmp6)),
      hAssign dvAux0 (eLoad (eAdd (eV dvTmp6) (eC 1))),
      hAssign dvTmp7 (eV dvHeap),
      hCopySideSlots (eLoad (eAdd (eV dvTmp6) (eC 3))) (eV dvWorkH) 0,
      hCopySideSlots (eLoad (eAdd (eV dvTmp6) (eC 4))) (eV dvAux0) 1,
      hAssign dvAux1 (eV dvHeap),
      hStoreTriple (eV dvHeap) (eV dvTmp5) (eV dvTmp7) (eAdd (eV dvWorkH) (eV dvAux0)),
      hAssign dvHeap (eAdd (eV dvHeap) (eC 3)),
      hWrite7Row (eAdd (eV dvDescPtr) (eMul (eC 7) (eV dvV)))
        (eLoad (eAdd (eV dvWorkA) (eV dvV))) (eC 0) (eC 0) (eV dvWorkD)
        (eC 0) (eC 1) (eV dvAux1) ]

def buildUnitArcStepDesc : MemStmt :=
  mSeqList
    [ hAssign dvDescPtr (eV dvHeap),
      hAssign dvHeap (eAdd (eV dvHeap) (eMul (eC 7) (eV dvP2))),
      hAssign dvWorkE (eV dvWorkC),
      hAssign dvWorkG (eLoad (eAdd (eV dvCurFg) (eC 2))),
      hAssign dvWorkF (eLoad (eAdd (eV dvCurFg) (eC 3))),
      hForRange dvV dvVBnd (eC 0) (eV dvP2) buildUnitArcStepDescBody ]

lemma buildUnitArcStepDesc_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w)
    (h294 : 294 ≤ 2 ^ w) : buildUnitArcStepDesc.AllSlotsLt (2 ^ w) := by
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hAssign_allSlotsLt w dvDescPtr _ (shbSLt h294 (by decide)) h32 (by decide)
      (shbVIn h294 (by decide))
  · exact hAssign_allSlotsLt w dvHeap _ (shbSLt h294 (by decide)) h32 (by decide)
      ⟨shbVIn h294 (by decide), ⟨trivial, shbVIn h294 (by decide)⟩⟩
  · exact hAssign_allSlotsLt w dvWorkE _ (shbSLt h294 (by decide)) h32 (by decide)
      (shbVIn h294 (by decide))
  · exact hAssign_allSlotsLt w dvWorkG _ (shbSLt h294 (by decide)) h32 (by decide)
      ⟨shbVIn h294 (by decide), trivial⟩
  · exact hAssign_allSlotsLt w dvWorkF _ (shbSLt h294 (by decide)) h32 (by decide)
      ⟨shbVIn h294 (by decide), trivial⟩
  · refine hForRange_allSlotsLt w dvV dvVBnd _ _ _ h32
      (shbVIn h294 (by decide)) (shbSLt h294 (by decide))
      (by decide) (by decide) trivial (shbVIn h294 (by decide)) ?_
    refine hAllSlotsLt_mSeqList _ fun t ht => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hAssign_allSlotsLt w dvTmp5 _ (shbSLt h294 (by decide)) h32 (by decide)
        ⟨shbVIn h294 (by decide), shbVIn h294 (by decide)⟩
    · exact hAssign_allSlotsLt w dvTmp6 _ (shbSLt h294 (by decide)) h32 (by decide)
        ⟨shbVIn h294 (by decide), ⟨trivial, shbVIn h294 (by decide)⟩⟩
    · exact hAssign_allSlotsLt w dvWorkH _ (shbSLt h294 (by decide)) h32 (by decide)
        (shbVIn h294 (by decide))
    · exact hAssign_allSlotsLt w dvAux0 _ (shbSLt h294 (by decide)) h32 (by decide)
        ⟨shbVIn h294 (by decide), trivial⟩
    · exact hAssign_allSlotsLt w dvTmp7 _ (shbSLt h294 (by decide)) h32 (by decide)
        (shbVIn h294 (by decide))
    · exact hCopySideSlots_allSlotsLt w _ _ 0 h32 h294 (by decide) (by decide)
        ⟨shbVIn h294 (by decide), trivial⟩ (shbVIn h294 (by decide))
    · exact hCopySideSlots_allSlotsLt w _ _ 1 h32 h294 (by decide) (by decide)
        ⟨shbVIn h294 (by decide), trivial⟩ (shbVIn h294 (by decide))
    · exact hAssign_allSlotsLt w dvAux1 _ (shbSLt h294 (by decide)) h32 (by decide)
        (shbVIn h294 (by decide))
    · exact hStoreTriple_allSlotsLt w _ _ _ _ h32 (by decide) (by decide) (by decide) (by decide)
        (shbVIn h294 (by decide)) (shbVIn h294 (by decide)) (shbVIn h294 (by decide))
        ⟨shbVIn h294 (by decide), shbVIn h294 (by decide)⟩
    · exact hAssign_allSlotsLt w dvHeap _ (shbSLt h294 (by decide)) h32 (by decide)
        ⟨shbVIn h294 (by decide), trivial⟩
    · exact hWrite7Row_allSlotsLt w _ _ _ _ _ _ _ _ h32 h294 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        ⟨shbVIn h294 (by decide), ⟨trivial, shbVIn h294 (by decide)⟩⟩
        ⟨shbVIn h294 (by decide), shbVIn h294 (by decide)⟩
        trivial trivial (shbVIn h294 (by decide)) trivial trivial (shbVIn h294 (by decide))

lemma buildUnitArcStepDesc_maxConst {Bnd : ℕ} (h8 : 8 ≤ Bnd) :
    buildUnitArcStepDesc.maxConst < Bnd := by
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [hAssign_maxConst, HExpr.maxConst]; omega
  · simp [hAssign_maxConst, HExpr.maxConst]; omega
  · simp [hAssign_maxConst, HExpr.maxConst]; omega
  · simp [hAssign_maxConst, HExpr.maxConst]; omega
  · simp [hAssign_maxConst, HExpr.maxConst]; omega
  · rw [hForRange_maxConst]
    refine max_lt (by simp [HExpr.maxConst]; omega)
      (max_lt (by simp [HExpr.maxConst]; omega) (max_lt (by omega) ?_))
    refine mSeqList_maxConst_lt _ (by omega) fun t ht => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [hAssign_maxConst, HExpr.maxConst]; omega
    · simp [hAssign_maxConst, HExpr.maxConst]; omega
    · simp [hAssign_maxConst, HExpr.maxConst]; omega
    · simp [hAssign_maxConst, HExpr.maxConst]; omega
    · simp [hAssign_maxConst, HExpr.maxConst]; omega
    · exact hCopySideSlots_maxConst (by omega) (by omega)
        (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
    · exact hCopySideSlots_maxConst (by omega) (by omega)
        (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
    · simp [hAssign_maxConst, HExpr.maxConst]; omega
    · exact hStoreTriple_maxConst (by omega) (by simp [HExpr.maxConst]; omega)
        (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
        (by simp [HExpr.maxConst]; omega)
    · simp [hAssign_maxConst, HExpr.maxConst]; omega
    · exact hWrite7Row_maxConst (by omega) (by simp [HExpr.maxConst]; omega)
        (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
        (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
        (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
        (by simp [HExpr.maxConst]; omega)

private lemma shbBuildUnitArcBody_noStoreOut :
    buildUnitArcStepDescBody.NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun t ht => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hCopySideSlots_noStoreOut _ _ _
  · exact hCopySideSlots_noStoreOut _ _ _
  · exact hAssign_noStoreOut _ _
  · exact hStoreTriple_noStoreOut _ _ _ _
  · exact hAssign_noStoreOut _ _
  · exact hWrite7Row_noStoreOut _ _ _ _ _ _ _ _

lemma buildUnitArcStepDesc_noStoreOut : buildUnitArcStepDesc.NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hForRange_noStoreOut _ _ _ _ shbBuildUnitArcBody_noStoreOut

def buildUnitArcVertCost (maxDeg w : ℕ) : ℕ :=
  2500 + 800 * w + 2 * maxDeg * copySideSlotsStepCost w

def buildUnitArcStepDescCost (numW maxDeg w : ℕ) : ℕ :=
  1000 + 100 * w + numW * buildUnitArcVertCost maxDeg w

def buildUnitArcStepDescClobs : List ℕ :=
  [dvDescPtr, dvHeap, dvWorkE, dvWorkG, dvWorkF, dvV, dvVBnd, dvTmp5, dvTmp6, dvWorkH,
    dvAux0, dvTmp7, dvAux1, dvTmp8] ++ copySideSlotsClobs

private def shbBUABodyClobs : List ℕ :=
  [dvHeap, dvTmp5, dvTmp6, dvWorkH, dvAux0, dvTmp7, dvAux1, dvTmp8] ++ copySideSlotsClobs

private def shbBUALoopClobs : List ℕ :=
  dvV :: dvVBnd :: shbBUABodyClobs

lemma finPrefixTake_le {m : ℕ} (w : Fin m → ℕ) (q : ℕ) :
    finPrefixTake w q ≤ ∑ j : Fin m, w j := by
  dsimp only [finPrefixTake]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

private lemma shbPrefStepLt {m base hi cur n : ℕ} {f : Fin m → ℕ}
    (hn : 0 < n) (hle : n ≤ m) (hcur : cur = base + finPrefixTake f (m - n))
    (hend : base + ∑ j : Fin m, f j < hi) :
    cur + f ⟨m - n, shbSubLt hn hle⟩ < hi := by
  have hs := finPrefixTake_succ f (shbSubLt hn hle)
  have hl := finPrefixTake_le f (m - n + 1)
  omega

private lemma shbPrefStepEq {m base cur n : ℕ} {f : Fin m → ℕ}
    (hn : 0 < n) (hle : n ≤ m) (hcur : cur = base + finPrefixTake f (m - n)) :
    cur + f ⟨m - n, shbSubLt hn hle⟩ = base + finPrefixTake f (m - (n - 1)) := by
  rw [shbSubPred hn hle, finPrefixTake_succ f (shbSubLt hn hle), hcur, Nat.add_assoc]

private lemma shbBUA05_lt300 :
    ∀ x ∈ [dvTmp5, dvTmp6, dvWorkH, dvAux0, dvTmp7], x < 300 := by decide
private lemma shbBUAPro3_lt300 : ∀ x ∈ [dvDescPtr, dvHeap, dvWorkE], x < 300 := by decide
private lemma shbBUAPro5_lt300 :
    ∀ x ∈ [dvDescPtr, dvHeap, dvWorkE, dvWorkG, dvWorkF], x < 300 := by decide
private lemma shbBUABody_lt300 : ∀ x ∈ shbBUABodyClobs, x < 300 := by decide
private lemma shbBUALoop_lt300 : ∀ x ∈ shbBUALoopClobs, x < 300 := by decide
private lemma shbBUA05_sub_body :
    ∀ x ∈ [dvTmp5, dvTmp6, dvWorkH, dvAux0, dvTmp7], x ∈ shbBUABodyClobs := by decide
private lemma shbCSS_sub_buaBody :
    ∀ x ∈ copySideSlotsClobs, x ∈ shbBUABodyClobs := by decide
private lemma shbBUABody_sub_loop :
    ∀ x ∈ shbBUABodyClobs, x ∈ shbBUALoopClobs := by decide
private lemma shbBUALoop_sub_all :
    ∀ x ∈ shbBUALoopClobs, x ∈ buildUnitArcStepDescClobs := by decide
private lemma shbBUAPro3_sub_5 :
    ∀ x ∈ [dvDescPtr, dvHeap, dvWorkE],
      x ∈ [dvDescPtr, dvHeap, dvWorkE, dvWorkG, dvWorkF] := by decide
private lemma shbBUAPro5_sub_all :
    ∀ x ∈ [dvDescPtr, dvHeap, dvWorkE, dvWorkG, dvWorkF],
      x ∈ buildUnitArcStepDescClobs := by decide

private lemma shbBUACssCost (w c s d : ℕ) :
    300 + hExprCost w (eLoad (eAdd (eV dvTmp6) (eC c))) + hExprCost w (eV s) + d = 438 + d := by
  dsimp only [hExprCost]

private lemma shbBUATripCost (w : ℕ) :
    3 * hExprCost w (eV dvHeap) + hExprCost w (eV dvTmp5) + hExprCost w (eV dvTmp7) +
      hExprCost w (eAdd (eV dvWorkH) (eV dvAux0)) + 210 = 420 := by
  dsimp only [hExprCost]

private lemma shbBUAW7Cost (w : ℕ) :
    hExprCost w (eAdd (eV dvDescPtr) (eMul (eC 7) (eV dvV))) +
      hExprCost w (eLoad (eAdd (eV dvWorkA) (eV dvV))) + hExprCost w (eC 0) +
      hExprCost w (eC 0) + hExprCost w (eV dvWorkD) + hExprCost w (eC 0) +
      hExprCost w (eC 1) + hExprCost w (eV dvAux1) + 762 = 66 * w + 1182 := by
  dsimp only [hExprCost]; omega

private lemma shbBUABodySum {w od id maxDeg : ℕ} (hw : 9 ≤ w)
    (ho : od ≤ maxDeg) (hi : id ≤ maxDeg) :
    144 + ((66 * w + 204) + (78 + (138 + (48 +
      ((438 + od * copySideSlotsStepCost w) +
        ((438 + id * copySideSlotsStepCost w) +
          (48 + (420 + (108 + (66 * w + 1182)))))))))) ≤
      buildUnitArcVertCost maxDeg w - 174 := by
  have h1 := Nat.mul_le_mul_right (copySideSlotsStepCost w) ho
  have h2 := Nat.mul_le_mul_right (copySideSlotsStepCost w) hi
  dsimp only [buildUnitArcVertCost]
  rw [two_mul, add_mul]
  omega

private lemma shbBUAOuterSum (w numW maxDeg : ℕ) :
    48 + ((66 * w + 204) + (48 + (138 + (138 +
      (126 + numW * buildUnitArcVertCost maxDeg w))))) ≤
      buildUnitArcStepDescCost numW maxDeg w := by
  dsimp only [buildUnitArcStepDescCost]; omega

private lemma shbBUA174 (maxDeg w : ℕ) : 174 ≤ buildUnitArcVertCost maxDeg w := by
  dsimp only [buildUnitArcVertCost]; omega

private lemma shbBUAHeapBnds {hpCur od id hi : ℕ} (h : hpCur + (3 * (od + id) + 3) < hi) :
    hpCur + 3 * od < hi ∧ hpCur + 3 * od + 3 * id < hi ∧
    hpCur + 3 * (od + id) + 3 < hi ∧ od + id < hi ∧
    hpCur + 3 * od ≤ hpCur + 3 * (od + id) ∧
    hpCur + 3 * od + 3 * id ≤ hpCur + 3 * (od + id) + 3 := by omega

private lemma shbBuildUnitArcBody {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {sh : FGShape} (S : CanonSlots sh) {numV numA numW : ℕ}
    (cV : Fin numV ≃ sh.Pos) (cA : Fin numA ≃ sh.Arc)
    (v : sh.Pos) (kVal nBitsVal : ℕ) (hk_lt : kVal < numW)
    (tgtOut tgtIn : Fin numA → ℕ)
    (wm w0 o0 : ℕ → ℕ) (r0 : ℕ) (hw0 : ∀ a, w0 a < 2 ^ w)
    (vTblPtr aTblPtr nBitsPtr oldVPtr tgtPtr hpLo mid1 hpInit hpCur maxDeg : ℕ)
    (h32_lo : 300 ≤ hpLo) (hMidInit : mid1 ≤ hpInit)
    (hvTbl_lo : hpLo ≤ vTblPtr) (hvTbl_hi : vTblPtr + 5 * numV ≤ aTblPtr)
    (haTbl_hi : aTblPtr + 3 * numA ≤ mid1)
    (h32_nB : 300 ≤ nBitsPtr) (hnBEnd : nBitsPtr + numW ≤ hpInit)
    (h32_ov : 300 ≤ oldVPtr) (hovEnd : oldVPtr + numW ≤ hpInit)
    (h32_tgt : 300 ≤ tgtPtr) (htgtEnd : tgtPtr + 2 * numA ≤ hpInit)
    (hcur_lo : hpInit + 7 * numW ≤ hpCur)
    (hcur_hi : hpCur + (3 * (S.outDeg v + S.inDeg v) + 3) < 2 ^ w)
    (hfg_v :
      let row := vTblPtr + 5 * (cV.symm v).val
      let outP := wm (row + 3)
      let inP := wm (row + 4)
      wm row = S.outDeg v ∧ wm (row + 1) = S.inDeg v ∧
      (0 < S.outDeg v → hpLo ≤ outP ∧ outP + 2 * S.outDeg v ≤ mid1 ∧
        ∀ j : Fin (S.outDeg v),
          wm (outP + 2 * j.val) = (cA.symm (S.outSlots v j).1).val ∧
          wm (outP + 2 * j.val + 1) = S.outOff v j) ∧
      (0 < S.inDeg v → hpLo ≤ inP ∧ inP + 2 * S.inDeg v ≤ mid1 ∧
        ∀ j : Fin (S.inDeg v),
          wm (inP + 2 * j.val) = (cA.symm (S.inSlots v j).1).val ∧
          wm (inP + 2 * j.val + 1) = S.inOff v j))
    (hfg_a : ∀ a : Fin numA, wm (aTblPtr + 3 * a.val + 2) = sh.b (cA a))
    (hTgt : ∀ e : Fin numA, wm (tgtPtr + 2 * e.val) = tgtOut e ∧
      wm (tgtPtr + 2 * e.val + 1) = tgtIn e)
    (hnb_wm : wm (nBitsPtr + kVal) = nBitsVal)
    (hov_wm : wm (oldVPtr + kVal) = (cV.symm v).val)
    (hMaxDeg : S.outDeg v ≤ maxDeg ∧ S.inDeg v ≤ maxDeg)
    (hMaxDeg_half : maxDeg < 2 ^ (w - 1))
    (hNumV_half : numV < 2 ^ (w - 1)) (hNumA_half : numA < 2 ^ (w - 1))
    (hNumW_half : numW < 2 ^ (w - 1))
    (h0_low : ∀ x, 300 ≤ x → x < hpInit → w0 x = wm x)
    (h0_v : w0 dvV = kVal) (h0_hp : w0 dvHeap = hpCur)
    (h0_dp : w0 dvDescPtr = hpInit) (h0_wg : w0 dvWorkG = vTblPtr)
    (h0_wf : w0 dvWorkF = aTblPtr) (h0_we : w0 dvWorkE = tgtPtr)
    (h0_wa : w0 dvWorkA = nBitsPtr) (h0_wb : w0 dvWorkB = oldVPtr)
    (h0_wd : w0 dvWorkD = hpLo)
    (hr0 : buildUnitArcVertCost maxDeg w - 174 ≤ r0) :
    let chPtr := hpCur + 3 * (S.outDeg v + S.inDeg v)
    let d := hpInit + 7 * kVal
    ∃ w11 r11,
      evalMemStmt w R A u Dc buildUnitArcStepDescBody w0 o0 r0 = some (w11, o0, r11) ∧
      r0 - (buildUnitArcVertCost maxDeg w - 174) ≤ r11 ∧
      w11 dvHeap = chPtr + 3 ∧
      w11 d = nBitsVal ∧ w11 (d + 1) = 0 ∧ w11 (d + 2) = 0 ∧
      w11 (d + 4) = 0 ∧ w11 (d + 5) = 1 ∧ w11 (d + 6) = chPtr ∧
      w11 chPtr = (cV.symm v).val ∧ w11 (chPtr + 1) = hpCur ∧
      w11 (chPtr + 2) = S.outDeg v + S.inDeg v ∧
      (∀ j : Fin (S.outDeg v),
        w11 (hpCur + 3 * j.val) = S.outOff v j ∧
        w11 (hpCur + 3 * j.val + 1) = tgtOut (cA.symm (S.outSlots v j).1) ∧
        w11 (hpCur + 3 * j.val + 2) = sh.b (S.outSlots v j).1) ∧
      (∀ j : Fin (S.inDeg v),
        w11 (hpCur + 3 * S.outDeg v + 3 * j.val) = S.inOff v j ∧
        w11 (hpCur + 3 * S.outDeg v + 3 * j.val + 1) = tgtIn (cA.symm (S.inSlots v j).1) ∧
        w11 (hpCur + 3 * S.outDeg v + 3 * j.val + 2) = sh.b (S.inSlots v j).1) ∧
      (∀ a, 32 ≤ a → a ∉ shbBUABodyClobs →
        (a < d ∨ d + 7 ≤ a) → (a < hpCur ∨ chPtr + 3 ≤ a) → w11 a = w0 a) := by
  intro chPtr d
  obtain ⟨hw1, hw2, hw3, _, h294⟩ := shbW9 hw
  have h1_w : 1 < 2 ^ w := shbSLt h294 (by decide)
  have h3_w : 3 < 2 ^ w := shbSLt h294 (by decide)
  have h4_w : 4 < 2 ^ w := shbSLt h294 (by decide)
  have h5_w : 5 < 2 ^ w := shbSLt h294 (by decide)
  have h7_w : 7 < 2 ^ w := shbSLt h294 (by decide)
  obtain ⟨hcp0_w, hcp1_w, hch3_w, hsum_w, hcp0_le_ch, hcp1_le_ch3⟩ := shbBUAHeapBnds hcur_hi
  have hvTbl300 : 300 ≤ vTblPtr := le_trans h32_lo hvTbl_lo
  have haTbl300 : 300 ≤ aTblPtr := le_trans hvTbl300 (shbLeOfAddLe hvTbl_hi)
  have haTbl_init : aTblPtr + 3 * numA ≤ hpInit := le_trans haTbl_hi hMidInit
  have hvTbl_init : vTblPtr + 5 * numV ≤ hpInit := le_trans hvTbl_hi (shbLeOfAddLe haTbl_init)
  have hinit300 : 300 ≤ hpInit := le_trans haTbl300 (shbLeOfAddLe haTbl_init)
  have hinit_le_cur : hpInit ≤ hpCur := shbLeOfAddLe hcur_lo
  have hcur300 : 300 ≤ hpCur := le_trans hinit300 hinit_le_cur
  have hcur_w : hpCur < 2 ^ w := shbLtOfAddLt hcur_hi
  have hinit_w : hpInit < 2 ^ w := lt_of_le_of_lt hinit_le_cur hcur_w
  have hch300 : 300 ≤ chPtr := shbGeAdd hcur300 _
  have hd300 : 300 ≤ d := shbGeAdd hinit300 _
  have hd7_le_cur : d + 7 ≤ hpCur := shbStrideLe hk_lt hcur_lo
  have hd7_w : d + 7 < 2 ^ w := lt_of_le_of_lt hd7_le_cur hcur_w
  have hcp0_300 : 300 ≤ hpCur + 3 * S.outDeg v := shbGeAdd hcur300 _
  let vIdx := cV.symm v
  let row := vTblPtr + 5 * vIdx.val
  let outP := wm (row + 3)
  let inP := wm (row + 4)
  have hrow300 : 300 ≤ row := shbGeAdd hvTbl300 _
  have hrow5_init : row + 5 ≤ hpInit := shbStrideLe vIdx.isLt hvTbl_init
  have hrow_lt : ∀ m < 5, row + m < hpInit := fun _ hm => shbAddLtOfLe hrow5_init hm
  have hov_lt : oldVPtr + kVal < hpInit := shbAddLtOfLe hovEnd hk_lt
  have hnb_lt : nBitsPtr + kVal < hpInit := shbAddLtOfLe hnBEnd hk_lt
  have hov300 : 300 ≤ oldVPtr + kVal := shbGeAdd h32_ov kVal
  have hnb300 : 300 ≤ nBitsPtr + kVal := shbGeAdd h32_nB kVal
  have hk_half : kVal < 2 ^ (w - 1) := lt_trans hk_lt hNumW_half
  have hv_half : vIdx.val < 2 ^ (w - 1) := lt_trans vIdx.isLt hNumV_half
  obtain ⟨hr_od, hr_id, hr_op, hr_ip⟩ := hfg_v
  have hbd := shbRemInit (shbBUABodySum hw hMaxDeg.1 hMaxDeg.2) hr0
  have h0_ov : w0 (oldVPtr + kVal) = vIdx.val := (h0_low _ hov300 hov_lt).trans hov_wm
  obtain ⟨w1, r1, hev1, hr1, hw1_lt, hv1, hf1⟩ :=
    shbAssignLoadAddV R A u Dc hw1 h294 dvTmp5 dvWorkB dvV (by decide) (by decide)
      o0 r0 hw0 h0_wb h0_v (shbGe32 hov300) (lt_trans hov_lt hinit_w) h0_ov (shbHeadS hbd)
  have hbd := shbTailS hbd hr1
  have h1_wg : w1 dvWorkG = vTblPtr := (hf1 dvWorkG (by decide) (by decide)).trans h0_wg
  obtain ⟨w2, r2, hev2, hr2, hw2_lt, hv2, hf2⟩ :=
    shbAssignAddMul R A u Dc hw1 h294 dvTmp6 dvWorkG 5 dvTmp5 (by decide) (by decide)
      o0 r1 hw1_lt h1_wg hv1 h5_w hv_half (lt_trans (hrow_lt 0 (by decide)) hinit_w)
      (shbHeadS hbd)
  have hbd := shbTailS hbd hr2
  have h2_od : w2 row = S.outDeg v :=
    (shbFrHeap hf2 (by decide) hrow300).trans ((shbFrHeap hf1 (by decide) hrow300).trans
      ((h0_low row hrow300 (hrow_lt 0 (by decide))).trans hr_od))
  obtain ⟨w3, r3, hev3, hr3, hw3_lt, hv3, hf3⟩ :=
    shbAssignLoadV R A u Dc hw1 h294 dvWorkH dvTmp6 (by decide)
      o0 r2 hw2_lt hv2 (shbGe32 hrow300) h2_od (shbHeadS hbd)
  have hbd := shbTailS hbd hr3
  have h3_t6 : w3 dvTmp6 = row := (hf3 dvTmp6 (by decide) (by decide)).trans hv2
  have hr1_300 : 300 ≤ row + 1 := shbGeAdd hrow300 1
  have h3_id : w3 (row + 1) = S.inDeg v :=
    (shbFrHeap hf3 (by decide) hr1_300).trans ((shbFrHeap hf2 (by decide) hr1_300).trans
      ((shbFrHeap hf1 (by decide) hr1_300).trans
        ((h0_low _ hr1_300 (hrow_lt 1 (by decide))).trans hr_id)))
  obtain ⟨w4, r4, hev4, hr4, hw4_lt, hv4, hf4⟩ :=
    shbAssignLoadAddC R A u Dc hw1 h294 dvAux0 dvTmp6 1 (by decide)
      o0 r3 hw3_lt h3_t6 h1_w (shbGe32 hr1_300) (lt_trans (hrow_lt 1 (by decide)) hinit_w)
      h3_id (shbHeadS hbd)
  have hbd := shbTailS hbd hr4
  have h4_hp : w4 dvHeap = hpCur :=
    (hf4 dvHeap (by decide) (by decide)).trans ((hf3 dvHeap (by decide) (by decide)).trans
      ((hf2 dvHeap (by decide) (by decide)).trans
        ((hf1 dvHeap (by decide) (by decide)).trans h0_hp)))
  obtain ⟨w5, r5, hev5, hr5, hw5_lt, hv5, hf5⟩ :=
    shbAssignV R A u Dc hw1 h294 dvTmp7 dvHeap (by decide) o0 r4 hw4_lt h4_hp (shbHeadS hbd)
  have hbd := shbTailS hbd hr5
  have hfr05 : ∀ a, 32 ≤ a → a ∉ [dvTmp5, dvTmp6, dvWorkH, dvAux0, dvTmp7] → w5 a = w0 a :=
    fun a ha hn =>
      (hf5 a ha (shbNeOfNotMem (by decide) hn)).trans
        ((hf4 a ha (shbNeOfNotMem (by decide) hn)).trans
          ((hf3 a ha (shbNeOfNotMem (by decide) hn)).trans
            ((hf2 a ha (shbNeOfNotMem (by decide) hn)).trans
              (hf1 a ha (shbNeOfNotMem (by decide) hn)))))
  have h5_low : ∀ a, 300 ≤ a → a < hpInit → w5 a = wm a := fun a ha hlt =>
    (hfr05 a (shbGe32 ha) (shbNotMem300 shbBUA05_lt300 ha)).trans (h0_low a ha hlt)
  have h5_t6 : w5 dvTmp6 = row :=
    (hf5 dvTmp6 (by decide) (by decide)).trans ((hf4 dvTmp6 (by decide) (by decide)).trans h3_t6)
  have h5_wh : w5 dvWorkH = S.outDeg v :=
    (hf5 dvWorkH (by decide) (by decide)).trans ((hf4 dvWorkH (by decide) (by decide)).trans hv3)
  have h5_a0 : w5 dvAux0 = S.inDeg v := (hf5 dvAux0 (by decide) (by decide)).trans hv4
  have h5_we : w5 dvWorkE = tgtPtr := (hfr05 dvWorkE (by decide) (by decide)).trans h0_we
  have h5_wf : w5 dvWorkF = aTblPtr := (hfr05 dvWorkF (by decide) (by decide)).trans h0_wf
  have h5_hp : w5 dvHeap = hpCur := (hf5 dvHeap (by decide) (by decide)).trans h4_hp
  have h5_t5 : w5 dvTmp5 = vIdx.val :=
    (hf5 dvTmp5 (by decide) (by decide)).trans ((hf4 dvTmp5 (by decide) (by decide)).trans
      ((hf3 dvTmp5 (by decide) (by decide)).trans
        ((hf2 dvTmp5 (by decide) (by decide)).trans hv1)))
  have hr3_300 : 300 ≤ row + 3 := shbGeAdd hrow300 3
  have ha_op : evalHExpr w R A Dc w5 (eAdd (eV dvTmp6) (eC 3)) = some (row + 3) :=
    shbEvAddC h5_t6 h3_w (lt_trans (hrow_lt 3 (by decide)) hinit_w)
  have h5_op : evalHExpr w R A Dc w5 (eLoad (eAdd (eV dvTmp6) (eC 3))) = some outP :=
    (evalHExpr_load ha_op).trans (congrArg some (h5_low _ hr3_300 (hrow_lt 3 (by decide))))
  have hc6 := shbBUACssCost w 3 dvWorkH (S.outDeg v * copySideSlotsStepCost w)
  obtain ⟨w6, r6, hev6, hr6, h6_hp, h6_out, hf6⟩ :=
    evalMemStmt_hCopySideSlots (R := R) (A := A) (u := u) (Dc := Dc) (om := o0) (rem := r5)
      hw (eLoad (eAdd (eV dvTmp6) (eC 3))) (eV dvWorkH) 0
      (by decide) (by decide) ⟨shbVIn h294 (by decide), trivial⟩ (shbVIn h294 (by decide))
      hw5_lt outP (S.outDeg v) tgtPtr aTblPtr hpCur
      (fun j => (cA.symm (S.outSlots v j).1).val) (fun j => S.outOff v j)
      (fun j => tgtOut (cA.symm (S.outSlots v j).1)) (fun j => sh.b (S.outSlots v j).1)
      (fun j =>
        let ⟨hlo, hhi, hfn⟩ := hr_op (Nat.zero_lt_of_lt j.isLt)
        have ho3 : 300 ≤ outP := le_trans h32_lo hlo
        have hoi : outP + 2 * S.outDeg v ≤ hpInit := le_trans hhi hMidInit
        ⟨(h5_low _ (shbGeAdd ho3 _) (shbStrideLt0 j.isLt (by decide) hoi)).trans (hfn j).1,
         (h5_low _ (shbGeAdd2 ho3 _ 1) (shbStrideLt j.isLt (by decide) hoi)).trans (hfn j).2⟩)
      (fun j =>
        (h5_low _ (shbGeAdd2 h32_tgt _ 0)
          (shbStrideLt (cA.symm (S.outSlots v j).1).isLt (by decide) htgtEnd)).trans (hTgt _).1)
      (fun j => by
        have ha := hfg_a (cA.symm (S.outSlots v j).1)
        rw [Equiv.apply_symm_apply] at ha
        exact (h5_low _ (shbGeAdd2 haTbl300 _ 2)
          (shbStrideLt (cA.symm (S.outSlots v j).1).isLt (by decide) haTbl_init)).trans ha)
      (fun hp => le_trans h32_lo (hr_op hp).1)
      (fun hp => lt_of_le_of_lt (le_trans (hr_op hp).2.1 hMidInit) hinit_w)
      (fun _ => h32_tgt)
      (fun j => lt_trans (shbStrideLt (cA.symm (S.outSlots v j).1).isLt (by decide) htgtEnd)
        hinit_w)
      (fun _ => haTbl300)
      (fun j => lt_trans (shbStrideLt (cA.symm (S.outSlots v j).1).isLt (by decide) haTbl_init)
        hinit_w)
      (fun hp => Or.inl (le_trans (le_trans (hr_op hp).2.1 hMidInit) hinit_le_cur))
      (fun j => Or.inl (lt_of_lt_of_le
        (shbStrideLt (cA.symm (S.outSlots v j).1).isLt (by decide) htgtEnd) hinit_le_cur))
      (fun j => Or.inl (lt_of_lt_of_le
        (shbStrideLt (cA.symm (S.outSlots v j).1).isLt (by decide) haTbl_init) hinit_le_cur))
      hcur300 hcp0_w (Nat.two_pow_pos w)
      (lt_of_le_of_lt hMaxDeg.1 hMaxDeg_half)
      (fun j => lt_trans (cA.symm (S.outSlots v j).1).isLt hNumA_half)
      h5_we h5_wf h5_hp
      ⟨⟨⟨trivial, trivial⟩, row + 3, ha_op, shbGe32 hr3_300⟩, h5_op⟩
      (fun _ hfr => ⟨trivial, shbEvVar
        ((hfr dvWorkH (by decide) (by decide) (by decide)).trans h5_wh)⟩)
      (shbHeadSEq hc6 hbd)
  have hbd := shbTailSEq hc6 hbd hr6
  have hw6_lt := (evalMemStmt_props w R A u Dc hw1 r5 _ w5 o0 w6 o0 r6 hev6 hw5_lt).2
  have h6_reg : ∀ s, 32 ≤ s → s < 300 → s ∉ copySideSlotsClobs → w6 s = w5 s :=
    fun s h1 h2 hn => hf6 s h1 hn (Or.inl (shbLt300 h2 hcur300))
  have h6_low : ∀ a, 300 ≤ a → a < hpInit → w6 a = wm a := fun a ha hlt =>
    (hf6 a (shbGe32 ha) (shbNotMem300 shbCSS_lt300 ha)
      (Or.inl (lt_of_lt_of_le hlt hinit_le_cur))).trans (h5_low a ha hlt)
  have h6_t6 : w6 dvTmp6 = row := (h6_reg dvTmp6 (by decide) (by decide) (by decide)).trans h5_t6
  have h6_a0 : w6 dvAux0 = S.inDeg v :=
    (h6_reg dvAux0 (by decide) (by decide) (by decide)).trans h5_a0
  have h6_we : w6 dvWorkE = tgtPtr :=
    (h6_reg dvWorkE (by decide) (by decide) (by decide)).trans h5_we
  have h6_wf : w6 dvWorkF = aTblPtr :=
    (h6_reg dvWorkF (by decide) (by decide) (by decide)).trans h5_wf
  have hr4_300 : 300 ≤ row + 4 := shbGeAdd hrow300 4
  have ha_ip : evalHExpr w R A Dc w6 (eAdd (eV dvTmp6) (eC 4)) = some (row + 4) :=
    shbEvAddC h6_t6 h4_w (lt_trans (hrow_lt 4 (by decide)) hinit_w)
  have h6_ip : evalHExpr w R A Dc w6 (eLoad (eAdd (eV dvTmp6) (eC 4))) = some inP :=
    (evalHExpr_load ha_ip).trans (congrArg some (h6_low _ hr4_300 (hrow_lt 4 (by decide))))
  have hinit_le_cp0 : hpInit ≤ hpCur + 3 * S.outDeg v := shbGeAdd hinit_le_cur _
  have hc7 := shbBUACssCost w 4 dvAux0 (S.inDeg v * copySideSlotsStepCost w)
  obtain ⟨w7, r7, hev7, hr7, h7_hp, h7_in, hf7⟩ :=
    evalMemStmt_hCopySideSlots (R := R) (A := A) (u := u) (Dc := Dc) (om := o0) (rem := r6)
      hw (eLoad (eAdd (eV dvTmp6) (eC 4))) (eV dvAux0) 1
      (by decide) (by decide) ⟨shbVIn h294 (by decide), trivial⟩ (shbVIn h294 (by decide))
      hw6_lt inP (S.inDeg v) tgtPtr aTblPtr (hpCur + 3 * S.outDeg v)
      (fun j => (cA.symm (S.inSlots v j).1).val) (fun j => S.inOff v j)
      (fun j => tgtIn (cA.symm (S.inSlots v j).1)) (fun j => sh.b (S.inSlots v j).1)
      (fun j =>
        let ⟨hlo, hhi, hfn⟩ := hr_ip (Nat.zero_lt_of_lt j.isLt)
        have hi3 : 300 ≤ inP := le_trans h32_lo hlo
        have hii : inP + 2 * S.inDeg v ≤ hpInit := le_trans hhi hMidInit
        ⟨(h6_low _ (shbGeAdd hi3 _) (shbStrideLt0 j.isLt (by decide) hii)).trans (hfn j).1,
         (h6_low _ (shbGeAdd2 hi3 _ 1) (shbStrideLt j.isLt (by decide) hii)).trans (hfn j).2⟩)
      (fun j =>
        (h6_low _ (shbGeAdd2 h32_tgt _ 1)
          (shbStrideLt (cA.symm (S.inSlots v j).1).isLt (by decide) htgtEnd)).trans (hTgt _).2)
      (fun j => by
        have ha := hfg_a (cA.symm (S.inSlots v j).1)
        rw [Equiv.apply_symm_apply] at ha
        exact (h6_low _ (shbGeAdd2 haTbl300 _ 2)
          (shbStrideLt (cA.symm (S.inSlots v j).1).isLt (by decide) haTbl_init)).trans ha)
      (fun hp => le_trans h32_lo (hr_ip hp).1)
      (fun hp => lt_of_le_of_lt (le_trans (hr_ip hp).2.1 hMidInit) hinit_w)
      (fun _ => h32_tgt)
      (fun j => lt_trans (shbStrideLt (cA.symm (S.inSlots v j).1).isLt (by decide) htgtEnd)
        hinit_w)
      (fun _ => haTbl300)
      (fun j => lt_trans (shbStrideLt (cA.symm (S.inSlots v j).1).isLt (by decide) haTbl_init)
        hinit_w)
      (fun hp => Or.inl (le_trans (le_trans (hr_ip hp).2.1 hMidInit) hinit_le_cp0))
      (fun j => Or.inl (lt_of_lt_of_le
        (shbStrideLt (cA.symm (S.inSlots v j).1).isLt (by decide) htgtEnd) hinit_le_cp0))
      (fun j => Or.inl (lt_of_lt_of_le
        (shbStrideLt (cA.symm (S.inSlots v j).1).isLt (by decide) haTbl_init) hinit_le_cp0))
      hcp0_300 hcp1_w h1_w
      (lt_of_le_of_lt hMaxDeg.2 hMaxDeg_half)
      (fun j => lt_trans (cA.symm (S.inSlots v j).1).isLt hNumA_half)
      h6_we h6_wf h6_hp
      ⟨⟨⟨trivial, trivial⟩, row + 4, ha_ip, shbGe32 hr4_300⟩, h6_ip⟩
      (fun _ hfr => ⟨trivial, shbEvVar
        ((hfr dvAux0 (by decide) (by decide) (by decide)).trans h6_a0)⟩)
      (shbHeadSEq hc7 hbd)
  have hbd := shbTailSEq hc7 hbd hr7
  have hw7_lt := (evalMemStmt_props w R A u Dc hw1 r6 _ w6 o0 w7 o0 r7 hev7 hw6_lt).2
  have h7_reg : ∀ s, 32 ≤ s → s < 300 → s ∉ copySideSlotsClobs → w7 s = w6 s :=
    fun s h1 h2 hn => hf7 s h1 hn (Or.inl (shbLt300 h2 hcp0_300))
  have h7_hp' : w7 dvHeap = chPtr := h7_hp.trans (shbMulD3 _ _ _)
  have h7_wh : w7 dvWorkH = S.outDeg v :=
    (h7_reg dvWorkH (by decide) (by decide) (by decide)).trans
      ((h6_reg dvWorkH (by decide) (by decide) (by decide)).trans h5_wh)
  have h7_a0 : w7 dvAux0 = S.inDeg v :=
    (h7_reg dvAux0 (by decide) (by decide) (by decide)).trans h6_a0
  have h7_t5 : w7 dvTmp5 = vIdx.val :=
    (h7_reg dvTmp5 (by decide) (by decide) (by decide)).trans
      ((h6_reg dvTmp5 (by decide) (by decide) (by decide)).trans h5_t5)
  have h7_t7 : w7 dvTmp7 = hpCur :=
    (h7_reg dvTmp7 (by decide) (by decide) (by decide)).trans
      ((h6_reg dvTmp7 (by decide) (by decide) (by decide)).trans hv5)
  obtain ⟨w8, r8, hev8, hr8, hw8_lt, hv8, hf8⟩ :=
    shbAssignV R A u Dc hw1 h294 dvAux1 dvHeap (by decide) o0 r7 hw7_lt h7_hp' (shbHeadS hbd)
  have hbd := shbTailS hbd hr8
  have h8_hp : w8 dvHeap = chPtr := (hf8 dvHeap (by decide) (by decide)).trans h7_hp'
  have h8_t5 : w8 dvTmp5 = vIdx.val := (hf8 dvTmp5 (by decide) (by decide)).trans h7_t5
  have h8_t7 : w8 dvTmp7 = hpCur := (hf8 dvTmp7 (by decide) (by decide)).trans h7_t7
  have h8_wh : w8 dvWorkH = S.outDeg v := (hf8 dvWorkH (by decide) (by decide)).trans h7_wh
  have h8_a0 : w8 dvAux0 = S.inDeg v := (hf8 dvAux0 (by decide) (by decide)).trans h7_a0
  obtain ⟨w9, r9, hev9, hr9, hw9_0, hw9_1, hw9_2, hf9⟩ :=
    evalMemStmt_hStoreTriple (R := R) (A := A) (u := u) (Dc := Dc)
      (pE := eV dvHeap) (v0 := eV dvTmp5) (v1 := eV dvTmp7)
      (v2 := eAdd (eV dvWorkH) (eV dvAux0)) (om := o0) (rem := r8)
      (ptr := chPtr) (x0 := vIdx.val) (x1 := hpCur) (x2 := S.outDeg v + S.inDeg v)
      hw2 (by decide) (by decide) (by decide) (by decide)
      (shbVIn h294 (by decide)) (shbVIn h294 (by decide)) (shbVIn h294 (by decide))
      ⟨shbVIn h294 (by decide), shbVIn h294 (by decide)⟩ hw8_lt
      (shbGe32 hch300) (shbAddLt hch3_w (by decide))
      trivial trivial (fun _ _ => trivial) (fun _ _ => ⟨trivial, trivial⟩)
      (shbEvVar h8_hp) (shbEvVar h8_t5)
      (fun _ hfr => shbEvVar ((shbFrReg hfr hch300 (by decide)).trans h8_t7))
      (fun _ hfr => shbEvAddV ((shbFrRegRg hfr hch300 (by decide)).trans h8_wh)
        ((shbFrRegRg hfr hch300 (by decide)).trans h8_a0) hsum_w)
      (fun _ hfr => ⟨trivial, shbEvVar ((shbFrRegRg hfr hch300 (by decide)).trans h8_hp)⟩)
      (shbHeadSEq (shbBUATripCost w) hbd)
  have hbd := shbTailSEq (shbBUATripCost w) hbd hr9
  have hw9_lt := (evalMemStmt_props w R A u Dc hw1 r8 _ w8 o0 w9 o0 r9 hev9 hw8_lt).2
  have h9_hp : w9 dvHeap = chPtr := (shbFrRegRg hf9 hch300 (by decide)).trans h8_hp
  obtain ⟨w10, r10, hev10, hr10, hw10_lt, hv10, hf10⟩ :=
    shbAssignAddC R A u Dc hw1 h294 dvHeap dvHeap 3 (by decide) o0 r9 hw9_lt h9_hp
      h3_w hch3_w (shbHeadS hbd)
  have hbd := shbTailS hbd hr10
  have hfr010 : ∀ a, 32 ≤ a → a ∉ shbBUABodyClobs →
      (a < hpCur ∨ chPtr + 3 ≤ a) → w10 a = w0 a := fun a ha hn hrg =>
    (hf10 a ha (shbNeOfNotMem (by decide) hn)).trans
      ((hf9 a ha (shbRgWiden (Nat.le_add_right _ _) le_rfl hrg)).trans
        ((hf8 a ha (shbNeOfNotMem (by decide) hn)).trans
          ((hf7 a ha (shbSubMem shbCSS_sub_buaBody hn)
            (shbRgWiden (Nat.le_add_right _ _) hcp1_le_ch3 hrg)).trans
            ((hf6 a ha (shbSubMem shbCSS_sub_buaBody hn)
              (shbRgWiden le_rfl (shbGeAdd hcp0_le_ch 3) hrg)).trans
              (hfr05 a ha (shbSubMem shbBUA05_sub_body hn))))))
  have h10_reg : ∀ s, 32 ≤ s → s < 300 → s ∉ shbBUABodyClobs → w10 s = w0 s :=
    fun s h1 h2 hn => hfr010 s h1 hn (Or.inl (shbLt300 h2 hcur300))
  have h10_dp : w10 dvDescPtr = hpInit :=
    (h10_reg dvDescPtr (by decide) (by decide) (by decide)).trans h0_dp
  have h10_v : w10 dvV = kVal := (h10_reg dvV (by decide) (by decide) (by decide)).trans h0_v
  have h10_wa : w10 dvWorkA = nBitsPtr :=
    (h10_reg dvWorkA (by decide) (by decide) (by decide)).trans h0_wa
  have h10_wd : w10 dvWorkD = hpLo :=
    (h10_reg dvWorkD (by decide) (by decide) (by decide)).trans h0_wd
  have h10_a1 : w10 dvAux1 = chPtr :=
    (hf10 dvAux1 (by decide) (by decide)).trans ((shbFrRegRg hf9 hch300 (by decide)).trans hv8)
  have h10_nb : w10 (nBitsPtr + kVal) = nBitsVal :=
    (hfr010 _ (shbGe32 hnb300) (shbNotMem300 shbBUABody_lt300 hnb300)
      (Or.inl (lt_of_lt_of_le hnb_lt hinit_le_cur))).trans
      ((h0_low _ hnb300 hnb_lt).trans hnb_wm)
  obtain ⟨w11, r11, hev11, hr11, _, hw11_0, hw11_1, hw11_2, _, hw11_4, hw11_5, hw11_6, hf11⟩ :=
    evalMemStmt_hWrite7Row (R := R) (A := A) (u := u) (Dc := Dc)
      (pE := eAdd (eV dvDescPtr) (eMul (eC 7) (eV dvV)))
      (v0 := eLoad (eAdd (eV dvWorkA) (eV dvV))) (v1 := eC 0) (v2 := eC 0)
      (v3 := eV dvWorkD) (v4 := eC 0) (v5 := eC 1) (v6 := eV dvAux1)
      (om := o0) (rem := r10) (ptr := d) (x0 := nBitsVal) (x1 := 0) (x2 := 0)
      (x3 := hpLo) (x4 := 0) (x5 := 1) (x6 := chPtr)
      hw3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      ⟨shbVIn h294 (by decide), ⟨trivial, shbVIn h294 (by decide)⟩⟩
      ⟨shbVIn h294 (by decide), shbVIn h294 (by decide)⟩
      trivial trivial (shbVIn h294 (by decide)) trivial trivial (shbVIn h294 (by decide))
      hw10_lt hd300 (shbAddLt hd7_w (by decide)) ⟨trivial, ⟨trivial, trivial⟩⟩
      (shbEvAddMul h10_dp h10_v h7_w hk_half (shbLtOfAddLt hd7_w))
      (fun wm' _ hfr =>
        have ha' : evalHExpr w R A Dc wm' (eAdd (eV dvWorkA) (eV dvV)) =
            some (nBitsPtr + kVal) :=
          shbEvAddV ((hfr dvWorkA (by decide) (by decide)).trans h10_wa)
            ((hfr dvV (by decide) (by decide)).trans h10_v) (lt_trans hnb_lt hinit_w)
        have hnb' : wm' (nBitsPtr + kVal) = nBitsVal :=
          (shbFrHeap hfr (by decide) hnb300).trans h10_nb
        ⟨⟨⟨trivial, trivial⟩, nBitsPtr + kVal, ha', shbGe32 hnb300⟩,
          (evalHExpr_load ha').trans (congrArg some hnb')⟩)
      (fun _ _ => ⟨trivial, evalHExpr_const (Nat.two_pow_pos w)⟩)
      (fun _ _ => ⟨trivial, evalHExpr_const (Nat.two_pow_pos w)⟩)
      (fun _ hfr => ⟨trivial, shbEvVar
        ((hfr dvWorkD (by decide) (by decide) (Or.inl (shbLt300 (by decide) hd300))).trans h10_wd)⟩)
      (fun _ _ => ⟨trivial, evalHExpr_const (Nat.two_pow_pos w)⟩)
      (fun _ _ => ⟨trivial, evalHExpr_const h1_w⟩)
      (fun _ hfr => ⟨trivial, shbEvVar
        ((hfr dvAux1 (by decide) (by decide) (Or.inl (shbLt300 (by decide) hd300))).trans h10_a1)⟩)
      (shbHeadLEq (shbBUAW7Cost w) hbd)
  have hdone := shbTailLEq (shbBUAW7Cost w) hbd hr11
  have hev_b : evalMemStmt w R A u Dc buildUnitArcStepDescBody w0 o0 r0 = some (w11, o0, r11) := by
    dsimp only [buildUnitArcStepDescBody, mSeqList]
    exact hMemStmt_seq_eq hw1 hw0 hev1 (hMemStmt_seq_eq hw1 hw1_lt hev2
      (hMemStmt_seq_eq hw1 hw2_lt hev3 (hMemStmt_seq_eq hw1 hw3_lt hev4
        (hMemStmt_seq_eq hw1 hw4_lt hev5 (hMemStmt_seq_eq hw1 hw5_lt hev6
          (hMemStmt_seq_eq hw1 hw6_lt hev7 (hMemStmt_seq_eq hw1 hw7_lt hev8
            (hMemStmt_seq_eq hw1 hw8_lt hev9 (hMemStmt_seq_eq hw1 hw9_lt hev10 hev11)))))))))
  have h11_w9 : ∀ x, hpCur ≤ x → w11 x = w9 x := fun x hx =>
    have hx3 : 300 ≤ x := le_trans hcur300 hx
    (hf11 x (shbGe32 hx3) (shbNe300' (by decide) hx3) (Or.inr (le_trans hd7_le_cur hx))).trans
      (shbFrHeap hf10 (by decide) hx3)
  have h11_w7 : ∀ x, hpCur ≤ x → x < chPtr → w11 x = w7 x := fun x hx1 hx2 =>
    have hx3 : 300 ≤ x := le_trans hcur300 hx1
    (h11_w9 x hx1).trans ((hf9 x (shbGe32 hx3) (Or.inl hx2)).trans
      (shbFrHeap hf8 (by decide) hx3))
  have h11_w6 : ∀ x, hpCur ≤ x → x < hpCur + 3 * S.outDeg v → w11 x = w6 x := fun x hx1 hx2 =>
    have hx3 : 300 ≤ x := le_trans hcur300 hx1
    (h11_w7 x hx1 (lt_of_lt_of_le hx2 hcp0_le_ch)).trans
      (hf7 x (shbGe32 hx3) (shbNotMem300 shbCSS_lt300 hx3) (Or.inl hx2))
  have hcp1_eq_ch : hpCur + 3 * S.outDeg v + 3 * S.inDeg v ≤ chPtr :=
    le_of_eq (shbMulD3 _ _ _)
  have hcur_le_ch : hpCur ≤ chPtr := Nat.le_add_right _ _
  have hcur_le_cp0 : hpCur ≤ hpCur + 3 * S.outDeg v := Nat.le_add_right _ _
  exact ⟨w11, r11, hev_b, hdone,
    (hf11 dvHeap (by decide) (by decide) (Or.inl (shbLt300 (by decide) hd300))).trans hv10,
    hw11_0, hw11_1, hw11_2, hw11_4, hw11_5, hw11_6,
    (h11_w9 chPtr hcur_le_ch).trans hw9_0,
    (h11_w9 (chPtr + 1) (shbGeAdd hcur_le_ch 1)).trans hw9_1,
    (h11_w9 (chPtr + 2) (shbGeAdd hcur_le_ch 2)).trans hw9_2,
    fun j =>
      ⟨(h11_w6 _ (Nat.le_add_right _ _) (shbStrideLt0 j.isLt (by decide) le_rfl)).trans
          (h6_out j).1,
       (h11_w6 _ (shbGeAdd (Nat.le_add_right _ _) 1)
          (shbStrideLt j.isLt (by decide) le_rfl)).trans (h6_out j).2.1,
       (h11_w6 _ (shbGeAdd (Nat.le_add_right _ _) 2)
          (shbStrideLt j.isLt (by decide) le_rfl)).trans (h6_out j).2.2⟩,
    fun j =>
      ⟨(h11_w7 _ (shbGeAdd hcur_le_cp0 _) (shbStrideLt0 j.isLt (by decide) hcp1_eq_ch)).trans
          (h7_in j).1,
       (h11_w7 _ (shbGeAdd2 hcur_le_cp0 _ 1) (shbStrideLt j.isLt (by decide) hcp1_eq_ch)).trans
          (h7_in j).2.1,
       (h11_w7 _ (shbGeAdd2 hcur_le_cp0 _ 2) (shbStrideLt j.isLt (by decide) hcp1_eq_ch)).trans
          (h7_in j).2.2⟩,
    fun a ha hn h1 h2 =>
      (hf11 a ha (shbNeOfNotMem (by decide) hn) h1).trans (hfr010 a ha hn h2)⟩

lemma evalMemStmt_buildUnitArcStepDesc {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {sh sh' : FGShape} {D : LocalData sh sh'} {S : CanonSlots sh} {S' : CanonSlots sh'}
    {lib : List TermCircuit} {St : FlatStep D S S' lib 2}
    {numV numA numW : ℕ} (cV : Fin numV ≃ sh.Pos) (cA : Fin numA ≃ sh.Arc)
    (cW : Fin numW ≃ sh'.Pos)
    (child : sh'.Pos → sh.Pos) (hπ : ∀ w', D.π (child w') = w')
    (tgtOut tgtIn : Fin numA → ℕ)
    (hCh : ∀ w', St.children w' = [⟨child w', hπ w'⟩])
    (hTau : ∀ w', St.τ w' = 0)
    (hPK : ∀ w', (St.pK w').numHid = 0 ∧ (St.pK w').ops = [])
    (hCp : ∀ w', St.copies w' ⟨0, by rw [hCh w']; simp⟩ =
      ((List.finRange (S.outDeg (child w'))).map fun i =>
        (S.outOff (child w') i, tgtOut (cA.symm (S.outSlots (child w') i).1),
          sh.b (S.outSlots (child w') i).1)) ++
      ((List.finRange (S.inDeg (child w'))).map fun i =>
        (S.inOff (child w') i, tgtIn (cA.symm (S.inSlots (child w') i).1),
          sh.b (S.inSlots (child w') i).1)))
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (oldFg nBitsPtr oldVPtr tgtPtr hpLo mid1 hpInit maxDeg : ℕ)
    (h32_lo : 300 ≤ hpLo) (hLoMid : hpLo ≤ mid1) (hMidInit : mid1 ≤ hpInit)
    (h32_nB : 300 ≤ nBitsPtr) (hnBEnd : nBitsPtr + numW ≤ hpInit)
    (h32_ov : 300 ≤ oldVPtr) (hovEnd : oldVPtr + numW ≤ hpInit)
    (h32_tgt : 300 ≤ tgtPtr) (htgtEnd : tgtPtr + 2 * numA ≤ hpInit)
    (hFG : FGMem wm oldFg S cV cA hpLo mid1)
    (hnBits : ∀ k : Fin numW, wm (nBitsPtr + k.val) = S'.nBits (cW k))
    (hOldV : ∀ k : Fin numW, wm (oldVPtr + k.val) = (cV.symm (child (cW k))).val)
    (hTgt : ∀ e : Fin numA, wm (tgtPtr + 2 * e.val) = tgtOut e ∧
      wm (tgtPtr + 2 * e.val + 1) = tgtIn e)
    (hMaxDeg : ∀ v, S.outDeg v ≤ maxDeg ∧ S.inDeg v ≤ maxDeg)
    (hMaxDeg_half : maxDeg < 2 ^ (w - 1))
    (hNumV_half : numV < 2 ^ (w - 1)) (hNumA_half : numA < 2 ^ (w - 1))
    (hNumW_half : numW < 2 ^ (w - 1))
    (hHpEnd : hpInit + 7 * numW +
      ∑ k : Fin numW, (3 * (S.outDeg (child (cW k)) + S.inDeg (child (cW k))) + 3) < 2 ^ w)
    (hFg : wm dvCurFg = oldFg) (hP2 : wm dvP2 = numW)
    (hWA : wm dvWorkA = nBitsPtr) (hWB : wm dvWorkB = oldVPtr)
    (hWC : wm dvWorkC = tgtPtr) (hWD : wm dvWorkD = hpLo) (hHp : wm dvHeap = hpInit)
    {rem : ℕ} (hrem : buildUnitArcStepDescCost numW maxDeg w ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc buildUnitArcStepDesc wm om rem = some (wm', om, rem') ∧
      rem - buildUnitArcStepDescCost numW maxDeg w ≤ rem' ∧
      wm' dvDescPtr = hpInit ∧
      hpInit + 7 * numW ≤ wm' dvHeap ∧
      wm' dvHeap ≤ hpInit + 7 * numW +
        ∑ k : Fin numW, (3 * (S.outDeg (child (cW k)) + S.inDeg (child (cW k))) + 3) ∧
      StepDescMem wm' hpInit numW St cV cW hpLo (wm' dvHeap) ∧
      (∀ x, 32 ≤ x → x ∉ buildUnitArcStepDescClobs →
        (x < hpInit ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  obtain ⟨hw1, _, _, _, h294⟩ := shbW9 hw
  rcases hFG with ⟨_, _, hf_r0, hf_r1, hf_r2, hf_r3, hfg_v, hfg_a⟩
  set vTblPtr := wm (oldFg + 2)
  set aTblPtr := wm (oldFg + 3)
  have hlo_init : hpLo ≤ hpInit := le_trans hLoMid hMidInit
  have hinit300 : 300 ≤ hpInit := le_trans h32_lo hlo_init
  have hinit32 : 32 ≤ hpInit := shbGe32 hinit300
  have hdesc_w : hpInit + 7 * numW < 2 ^ w := shbLtOfAddLt hHpEnd
  have hfg300 : 300 ≤ oldFg := le_trans h32_lo hf_r0
  have hfg4_init : oldFg + 4 ≤ hpInit :=
    le_trans hf_r1 (le_trans (shbLeOfAddLe hf_r2) (le_trans (shbLeOfAddLe hf_r3) hMidInit))
  have hfg4_w : oldFg + 4 < 2 ^ w := lt_of_le_of_lt hfg4_init (shbLtOfAddLt hdesc_w)
  have hbo := shbRemInit (shbBUAOuterSum w numW maxDeg) hrem
  obtain ⟨wm1, rem1, hev1, hrem1, hwm1_lt, hv1, hfr1⟩ :=
    shbAssignV R A u Dc hw1 h294 dvDescPtr dvHeap (by decide) om rem hwm hHp (shbHeadS hbo)
  have hbo := shbTailS hbo hrem1
  have h1_hp : wm1 dvHeap = hpInit := (hfr1 dvHeap (by decide) (by decide)).trans hHp
  have h1_p2 : wm1 dvP2 = numW := (hfr1 dvP2 (by decide) (by decide)).trans hP2
  obtain ⟨wm2, rem2, hev2, hrem2, hwm2_lt, hv2, hfr2⟩ :=
    shbAssignAddMul R A u Dc hw1 h294 dvHeap dvHeap 7 dvP2 (by decide) (by decide)
      om rem1 hwm1_lt h1_hp h1_p2 (shbSLt h294 (by decide)) hNumW_half hdesc_w (shbHeadS hbo)
  have hbo := shbTailS hbo hrem2
  have h2_wc : wm2 dvWorkC = tgtPtr :=
    (hfr2 dvWorkC (by decide) (by decide)).trans ((hfr1 dvWorkC (by decide) (by decide)).trans hWC)
  obtain ⟨wm3, rem3, hev3, hrem3, hwm3_lt, hv3, hfr3⟩ :=
    shbAssignV R A u Dc hw1 h294 dvWorkE dvWorkC (by decide) om rem2 hwm2_lt h2_wc (shbHeadS hbo)
  have hbo := shbTailS hbo hrem3
  have hfr03 : ∀ a, 32 ≤ a → a ∉ [dvDescPtr, dvHeap, dvWorkE] → wm3 a = wm a := fun a ha hn =>
    (hfr3 a ha (shbNeOfNotMem (by decide) hn)).trans
      ((hfr2 a ha (shbNeOfNotMem (by decide) hn)).trans
        (hfr1 a ha (shbNeOfNotMem (by decide) hn)))
  have h3_fg : wm3 dvCurFg = oldFg := (hfr03 dvCurFg (by decide) (by decide)).trans hFg
  have hfg2_300 : 300 ≤ oldFg + 2 := shbGeAdd hfg300 2
  have hfg3_300 : 300 ≤ oldFg + 3 := shbGeAdd hfg300 3
  have h3_fg2 : wm3 (oldFg + 2) = vTblPtr :=
    hfr03 _ (shbGe32 hfg2_300) (shbNotMem300 shbBUAPro3_lt300 hfg2_300)
  obtain ⟨wm4, rem4, hev4, hrem4, hwm4_lt, hv4, hfr4⟩ :=
    shbAssignLoadAddC R A u Dc hw1 h294 dvWorkG dvCurFg 2 (by decide)
      om rem3 hwm3_lt h3_fg (shbSLt h294 (by decide)) (shbGe32 hfg2_300)
      (shbAddLt hfg4_w (by decide)) h3_fg2 (shbHeadS hbo)
  have hbo := shbTailS hbo hrem4
  have h4_fg : wm4 dvCurFg = oldFg := (hfr4 dvCurFg (by decide) (by decide)).trans h3_fg
  have h4_fg3 : wm4 (oldFg + 3) = aTblPtr :=
    (shbFrHeap hfr4 (by decide) hfg3_300).trans
      (hfr03 _ (shbGe32 hfg3_300) (shbNotMem300 shbBUAPro3_lt300 hfg3_300))
  obtain ⟨wm5, rem5, hev5, hrem5, hwm5_lt, hv5, hfr5⟩ :=
    shbAssignLoadAddC R A u Dc hw1 h294 dvWorkF dvCurFg 3 (by decide)
      om rem4 hwm4_lt h4_fg (shbSLt h294 (by decide)) (shbGe32 hfg3_300)
      (shbAddLt hfg4_w (by decide)) h4_fg3 (shbHeadS hbo)
  have hbo := shbTailS hbo hrem5
  have hfr05 : ∀ a, 32 ≤ a → a ∉ [dvDescPtr, dvHeap, dvWorkE, dvWorkG, dvWorkF] → wm5 a = wm a :=
    fun a ha hn =>
      (hfr5 a ha (shbNeOfNotMem (by decide) hn)).trans
        ((hfr4 a ha (shbNeOfNotMem (by decide) hn)).trans
          (hfr03 a ha (shbSubMem shbBUAPro3_sub_5 hn)))
  have h5_dp : wm5 dvDescPtr = hpInit :=
    (hfr5 dvDescPtr (by decide) (by decide)).trans ((hfr4 dvDescPtr (by decide) (by decide)).trans
      ((hfr3 dvDescPtr (by decide) (by decide)).trans
        ((hfr2 dvDescPtr (by decide) (by decide)).trans hv1)))
  have h5_hp : wm5 dvHeap = hpInit + 7 * numW :=
    (hfr5 dvHeap (by decide) (by decide)).trans ((hfr4 dvHeap (by decide) (by decide)).trans
      ((hfr3 dvHeap (by decide) (by decide)).trans hv2))
  have h5_we : wm5 dvWorkE = tgtPtr :=
    (hfr5 dvWorkE (by decide) (by decide)).trans ((hfr4 dvWorkE (by decide) (by decide)).trans hv3)
  have h5_wg : wm5 dvWorkG = vTblPtr := (hfr5 dvWorkG (by decide) (by decide)).trans hv4
  have h5_p2 : wm5 dvP2 = numW := (hfr05 dvP2 (by decide) (by decide)).trans hP2
  have hbase300 : 300 ≤ hpInit + 7 * numW := shbGeAdd hinit300 _
  let vHeapSz : Fin numW → ℕ := fun k =>
    3 * (S.outDeg (child (cW k)) + S.inDeg (child (cW k))) + 3
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun n w0 =>
    n ≤ numW ∧ w0 dvVBnd = numW ∧ w0 dvV = numW - n ∧
    w0 dvHeap = hpInit + 7 * numW + finPrefixTake vHeapSz (numW - n) ∧
    (∀ k : Fin numW, k.val < numW - n →
      let w' := cW k
      let d := hpInit + 7 * k.val
      let ch := St.children w'
      w0 d = S'.nBits w' ∧ w0 (d + 1) = 0 ∧ w0 (d + 2) = 0 ∧ w0 (d + 4) = 0 ∧
      w0 (d + 5) = ch.length ∧
      hpInit + 7 * numW ≤ w0 (d + 6) ∧ w0 (d + 6) + 3 * ch.length ≤ w0 dvHeap ∧
      ∀ i : Fin ch.length,
        let c := w0 (d + 6) + 3 * i.val
        let cp := St.copies w' i
        w0 c = (cV.symm (ch[i.val]'i.isLt).1).val ∧
        (0 < cp.length → hpInit + 7 * numW ≤ w0 (c + 1) ∧
          w0 (c + 1) + 3 * cp.length ≤ w0 dvHeap ∧
          ∀ j : Fin cp.length,
            let r := cp[j.val]'j.isLt
            let p := w0 (c + 1) + 3 * j.val
            w0 p = r.1 ∧ w0 (p + 1) = r.2.1 ∧ w0 (p + 2) = r.2.2) ∧
        w0 (c + 2) = cp.length) ∧
    (∀ x, 32 ≤ x → x ∉ shbBUALoopClobs →
      (x < hpInit ∨ w0 dvHeap ≤ x) → w0 x = wm5 x)
  have hfr_inv : ∀ n w1 w2, (∀ x, 32 ≤ x → w1 x = w2 x) → Inv n w1 → Inv n w2 := by
    intro n w1 w2 heq ⟨hn, hb, hv, hh, hrows, hkeep⟩
    have hhp : w2 dvHeap = w1 dvHeap := (heq dvHeap (by decide)).symm
    refine ⟨hn, (heq dvVBnd (by decide)).symm.trans hb, (heq dvV (by decide)).symm.trans hv,
      hhp.trans hh, fun k hk => ?_,
      fun x hx hn1 hrg => (heq x hx).symm.trans (hkeep x hx hn1 (by rwa [← hhp]))⟩
    obtain ⟨d0, d1, d2, d4, d5, d6lo, d6hi, hchi⟩ := hrows k hk
    have hd : ∀ m, w2 (hpInit + 7 * k.val + m) = w1 (hpInit + 7 * k.val + m) :=
      fun m => (heq _ (shbGeAdd2 hinit32 _ m)).symm
    dsimp only
    rw [hd 6, hhp]
    refine ⟨(hd 0).trans d0, (hd 1).trans d1, (hd 2).trans d2, (hd 4).trans d4,
      (hd 5).trans d5, d6lo, d6hi, fun i => ?_⟩
    obtain ⟨c0, c1, c2⟩ := hchi i
    have hc32 : 32 ≤ w1 (hpInit + 7 * k.val + 6) := shbGe32 (le_trans hbase300 d6lo)
    have hc : ∀ m, w2 (w1 (hpInit + 7 * k.val + 6) + 3 * i.val + m) =
        w1 (w1 (hpInit + 7 * k.val + 6) + 3 * i.val + m) :=
      fun m => (heq _ (shbGeAdd2 hc32 _ m)).symm
    refine ⟨(hc 0).trans c0, fun hcp => ?_, (hc 2).trans c2⟩
    obtain ⟨p1, p2, hpj⟩ := c1 hcp
    have hp32 : 32 ≤ w1 (w1 (hpInit + 7 * k.val + 6) + 3 * i.val + 1) :=
      shbGe32 (le_trans hbase300 p1)
    rw [hc 1]
    exact ⟨p1, p2, fun j => ⟨(heq _ (shbGeAdd hp32 _)).symm.trans (hpj j).1,
      (heq _ (shbGeAdd2 hp32 _ 1)).symm.trans (hpj j).2.1,
      (heq _ (shbGeAdd2 hp32 _ 2)).symm.trans (hpj j).2.2⟩⟩
  have hinit : ∀ w2, (∀ x, 32 ≤ x → w2 x =
      Function.update (Function.update wm5 dvV 0) dvVBnd numW x) → Inv (numW - 0) w2 := by
    intro w2 h2
    refine ⟨Nat.sub_le _ _, ?_, ?_, ?_, fun _ hk => (shbNotLtSubZero hk).elim,
      fun x hx hn1 _ => ?_⟩
    · rw [h2 dvVBnd (by decide), Function.update_self]
    · rw [h2 dvV (by decide), Function.update_of_ne (by decide), Function.update_self]
      exact shbSubZeroSelf numW
    · rw [h2 dvHeap (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), h5_hp, ← shbSubZeroSelf numW,
        finPrefixTake_zero, Nat.add_zero]
    · rw [h2 x hx, Function.update_of_ne (shbNeOfNotMem (by decide) hn1),
        Function.update_of_ne (shbNeOfNotMem (by decide) hn1)]
  have hlo : ∀ n w0, Inv n w0 → w0 dvVBnd = numW ∧ w0 dvV = numW - n ∧
      (0 < n → w0 dvV < numW) :=
    fun _ _ ⟨hn, hb, hv, _⟩ => ⟨hb, hv, fun hp => hv ▸ shbSubLt hp hn⟩
  have hstep : ∀ n w0 o0 r0, 0 < n → Inv n w0 → (∀ a, w0 a < 2 ^ w) →
      buildUnitArcVertCost maxDeg w - 174 ≤ r0 →
      ∃ w1 o1 r1,
        evalMemStmt w R A u Dc buildUnitArcStepDescBody w0 o0 r0 = some (w1, o1, r1) ∧
        r0 - (buildUnitArcVertCost maxDeg w - 174) ≤ r1 ∧
        w1 dvV = w0 dvV ∧ w1 dvVBnd = w0 dvVBnd ∧
        Inv (n - 1) (Function.update w1 dvV (w0 dvV + 1)) := by
    intro n w0 o0 r0 hn_pos ⟨hn_le, hb, hv, hh, hrows, hkeep⟩ hw0 hr0
    let k : Fin numW := ⟨numW - n, shbSubLt hn_pos hn_le⟩
    let w' := cW k
    let v := child w'
    have hcur_lo : hpInit + 7 * numW ≤ w0 dvHeap := hh ▸ Nat.le_add_right _ _
    have hcur_hi : w0 dvHeap + vHeapSz k < 2 ^ w := shbPrefStepLt hn_pos hn_le hh hHpEnd
    have hfv := hfg_v (cV.symm v)
    dsimp only at hfv
    rw [cV.apply_symm_apply] at hfv
    have h0_reg : ∀ s, 32 ≤ s → s < 300 → s ∉ shbBUALoopClobs → w0 s = wm5 s :=
      fun s h1 h2 hn => hkeep s h1 hn (Or.inl (shbLt300 h2 hinit300))
    have h0_low : ∀ x, 300 ≤ x → x < hpInit → w0 x = wm x := fun x hx hlt =>
      (hkeep x (shbGe32 hx) (shbNotMem300 shbBUALoop_lt300 hx) (Or.inl hlt)).trans
        (hfr05 x (shbGe32 hx) (shbNotMem300 shbBUAPro5_lt300 hx))
    obtain ⟨w11, r11, hev_b, hr_b, h11_hp, hd0, hd1, hd2, hd4, hd5, hd6,
        hc0, hc1, hc2, hout, hin, hfr_b⟩ :=
      shbBuildUnitArcBody (R := R) (A := A) (u := u) (Dc := Dc) hw S cV cA v k.val
        (S'.nBits w') k.isLt tgtOut tgtIn wm w0 o0 r0 hw0 vTblPtr aTblPtr nBitsPtr oldVPtr
        tgtPtr hpLo mid1 hpInit (w0 dvHeap) maxDeg h32_lo hMidInit
        (le_trans hf_r0 (shbLeOfAddLe hf_r1)) hf_r2 hf_r3
        h32_nB hnBEnd h32_ov hovEnd h32_tgt htgtEnd hcur_lo hcur_hi
        ⟨hfv.1, hfv.2.1, hfv.2.2.2.1, hfv.2.2.2.2⟩
        (fun a => (hfg_a a).2.2) hTgt (hnBits k) (hOldV k) (hMaxDeg v)
        hMaxDeg_half hNumV_half hNumA_half hNumW_half h0_low hv rfl
        ((h0_reg dvDescPtr (by decide) (by decide) (by decide)).trans h5_dp)
        ((h0_reg dvWorkG (by decide) (by decide) (by decide)).trans h5_wg)
        ((h0_reg dvWorkF (by decide) (by decide) (by decide)).trans hv5)
        ((h0_reg dvWorkE (by decide) (by decide) (by decide)).trans h5_we)
        ((h0_reg dvWorkA (by decide) (by decide) (by decide)).trans
          ((hfr05 dvWorkA (by decide) (by decide)).trans hWA))
        ((h0_reg dvWorkB (by decide) (by decide) (by decide)).trans
          ((hfr05 dvWorkB (by decide) (by decide)).trans hWB))
        ((h0_reg dvWorkD (by decide) (by decide) (by decide)).trans
          ((hfr05 dvWorkD (by decide) (by decide)).trans hWD)) hr0
    let chPtr := w0 dvHeap + 3 * (S.outDeg v + S.inDeg v)
    have hcur300 : 300 ≤ w0 dvHeap := le_trans hbase300 hcur_lo
    have hch300 : 300 ≤ chPtr := shbGeAdd hcur300 _
    have hdk300 : 300 ≤ hpInit + 7 * k.val := shbGeAdd hinit300 _
    have hdk7_le : hpInit + 7 * k.val + 7 ≤ hpInit + 7 * numW := shbStrideLe k.isLt le_rfl
    have hcur_le_ch3 : w0 dvHeap ≤ chPtr + 3 := shbGeAdd (Nat.le_add_right _ _) 3
    have h11_v : w11 dvV = w0 dvV :=
      hfr_b dvV (by decide) (by decide) (Or.inl (shbLt300 (by decide) hdk300))
        (Or.inl (shbLt300 (by decide) hcur300))
    have h11_b : w11 dvVBnd = w0 dvVBnd :=
      hfr_b dvVBnd (by decide) (by decide) (Or.inl (shbLt300 (by decide) hdk300))
        (Or.inl (shbLt300 (by decide) hcur300))
    have hupd_hp : Function.update w11 dvV (w0 dvV + 1) dvHeap = chPtr + 3 := by
      rw [Function.update_of_ne (by decide)]; exact h11_hp
    have hupd_hi : ∀ x, 300 ≤ x → Function.update w11 dvV (w0 dvV + 1) x = w11 x :=
      fun _ hx => shbUpdHi (by decide) hx
    have hsub1 : numW - (n - 1) = k.val + 1 := shbSubPred hn_pos hn_le
    refine ⟨w11, o0, r11, hev_b, hr_b, h11_v, h11_b, shbSubPredLe hn_le, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by decide), h11_b, hb]
    · rw [Function.update_self, hv]; exact hsub1.symm
    · rw [hupd_hp]
      exact (Nat.add_assoc _ _ 3).trans (shbPrefStepEq (f := vHeapSz) hn_pos hn_le hh)
    · intro k' hk'
      rw [hsub1] at hk'
      dsimp only
      rw [hupd_hp]
      by_cases hlt : k'.val < k.val
      · obtain ⟨q0, q1, q2, q4, q5, q6lo, q6hi, hchi⟩ := hrows k' hlt
        have hd : ∀ m < 7, Function.update w11 dvV (w0 dvV + 1)
            (hpInit + 7 * k'.val + m) = w0 (hpInit + 7 * k'.val + m) := fun m hm =>
          have hx : 300 ≤ hpInit + 7 * k'.val + m := shbGeAdd2 hinit300 _ m
          (hupd_hi _ hx).trans
            (hfr_b _ (shbGe32 hx) (shbNotMem300 shbBUABody_lt300 hx)
              (Or.inl (shbStridePrev hlt hm)) (Or.inl (shbStrideLt k'.isLt hm hcur_lo)))
        have hmid : ∀ x, hpInit + 7 * numW ≤ x → x < w0 dvHeap →
            Function.update w11 dvV (w0 dvV + 1) x = w0 x := fun x hx1 hx2 =>
          have hx : 300 ≤ x := le_trans hbase300 hx1
          (hupd_hi x hx).trans
            (hfr_b x (shbGe32 hx) (shbNotMem300 shbBUABody_lt300 hx)
              (Or.inr (le_trans hdk7_le hx1)) (Or.inl hx2))
        rw [hd 6 (by decide)]
        refine ⟨(hd 0 (by decide)).trans q0, (hd 1 (by decide)).trans q1,
          (hd 2 (by decide)).trans q2, (hd 4 (by decide)).trans q4,
          (hd 5 (by decide)).trans q5, q6lo, le_trans q6hi hcur_le_ch3, fun i => ?_⟩
        obtain ⟨r_c0, r_c1, r_c2⟩ := hchi i
        refine ⟨(hmid _ (shbGeAdd q6lo _) (shbStrideLt0 i.isLt (by decide) q6hi)).trans r_c0,
          fun hcp => ?_,
          (hmid _ (shbGeAdd2 q6lo _ 2) (shbStrideLt i.isLt (by decide) q6hi)).trans r_c2⟩
        obtain ⟨p1, p2, hpj⟩ := r_c1 hcp
        rw [hmid _ (shbGeAdd2 q6lo _ 1) (shbStrideLt i.isLt (by decide) q6hi)]
        exact ⟨p1, le_trans p2 hcur_le_ch3, fun j =>
          ⟨(hmid _ (shbGeAdd p1 _) (shbStrideLt0 j.isLt (by decide) p2)).trans (hpj j).1,
           (hmid _ (shbGeAdd2 p1 _ 1) (shbStrideLt j.isLt (by decide) p2)).trans (hpj j).2.1,
           (hmid _ (shbGeAdd2 p1 _ 2) (shbStrideLt j.isLt (by decide) p2)).trans (hpj j).2.2⟩⟩
      · have hk_eq : k' = k := Fin.ext (shbEqOfLtSucc hk' hlt)
        subst hk_eq
        have hch_len : (St.children w').length = 1 := by rw [hCh w']; rfl
        rw [hupd_hi (hpInit + 7 * k.val + 6) (shbGeAdd hdk300 6), hd6]
        refine ⟨(hupd_hi _ hdk300).trans hd0, (hupd_hi _ (shbGeAdd hdk300 1)).trans hd1,
          (hupd_hi _ (shbGeAdd hdk300 2)).trans hd2, (hupd_hi _ (shbGeAdd hdk300 4)).trans hd4,
          (hupd_hi _ (shbGeAdd hdk300 5)).trans (hd5.trans hch_len.symm),
          shbGeAdd hcur_lo _,
          by change chPtr + 3 * (St.children w').length ≤ chPtr + 3; rw [hch_len, Nat.mul_one],
          fun i => ?_⟩
        have hi0 : i.val = 0 := Nat.lt_one_iff.mp (i.isLt.trans_eq hch_len)
        have hi_fin : i = ⟨0, by rw [hCh w']; simp⟩ := Fin.ext hi0
        have hcp_eq : St.copies w' i =
            ((List.finRange (S.outDeg v)).map fun j =>
              (S.outOff v j, tgtOut (cA.symm (S.outSlots v j).1),
                sh.b (S.outSlots v j).1)) ++
            ((List.finRange (S.inDeg v)).map fun j =>
              (S.inOff v j, tgtIn (cA.symm (S.inSlots v j).1),
                sh.b (S.inSlots v j).1)) := by
          rw [hi_fin]; exact hCp w'
        have hcp_len : (St.copies w' i).length = S.outDeg v + S.inDeg v := by
          rw [hcp_eq]; simp
        have hch_get : ((St.children w')[i.val]'i.isLt).1 = v :=
          congrArg Subtype.val (shbGetSingleton (hCh w') i)
        have hbase : chPtr + 3 * i.val = chPtr := by rw [hi0, Nat.mul_zero, Nat.add_zero]
        rw [hbase]
        refine ⟨(hupd_hi _ hch300).trans (hc0.trans (by rw [hch_get])),
          fun _ => ?_,
          (hupd_hi _ (shbGeAdd hch300 2)).trans (hc2.trans hcp_len.symm)⟩
        rw [hupd_hi (chPtr + 1) (shbGeAdd hch300 1), hc1]
        refine ⟨hcur_lo, by
            change w0 dvHeap + 3 * (St.copies w' i).length ≤ chPtr + 3
            rw [hcp_len]; exact Nat.le_add_right chPtr 3, fun j => ?_⟩
        have hj_lt : j.val < S.outDeg v + S.inDeg v := j.isLt.trans_eq hcp_len
        by_cases hj : j.val < S.outDeg v
        · have hget : (St.copies w' i)[j.val]'j.isLt =
              (S.outOff v ⟨j.val, hj⟩, tgtOut (cA.symm (S.outSlots v ⟨j.val, hj⟩).1),
                sh.b (S.outSlots v ⟨j.val, hj⟩).1) :=
            shbGetMapFinAppendL _ _ hcp_eq j hj
          change Function.update w11 dvV (w0 dvV + 1) (w0 dvHeap + 3 * j.val) =
              ((St.copies w' i)[j.val]'j.isLt).1 ∧
            Function.update w11 dvV (w0 dvV + 1) (w0 dvHeap + 3 * j.val + 1) =
              ((St.copies w' i)[j.val]'j.isLt).2.1 ∧
            Function.update w11 dvV (w0 dvV + 1) (w0 dvHeap + 3 * j.val + 2) =
              ((St.copies w' i)[j.val]'j.isLt).2.2
          rw [hget]
          obtain ⟨o0', o1', o2'⟩ := hout ⟨j.val, hj⟩
          exact ⟨(hupd_hi _ (shbGeAdd hcur300 _)).trans o0',
            (hupd_hi _ (shbGeAdd2 hcur300 _ 1)).trans o1',
            (hupd_hi _ (shbGeAdd2 hcur300 _ 2)).trans o2'⟩
        · have hj2 : j.val - S.outDeg v < S.inDeg v := shbSubDiffLt hj_lt hj
          have hget : (St.copies w' i)[j.val]'j.isLt =
              (S.inOff v ⟨j.val - S.outDeg v, hj2⟩,
                tgtIn (cA.symm (S.inSlots v ⟨j.val - S.outDeg v, hj2⟩).1),
                sh.b (S.inSlots v ⟨j.val - S.outDeg v, hj2⟩).1) :=
            shbGetMapFinAppendR _ _ hcp_eq j hj hj2
          change Function.update w11 dvV (w0 dvV + 1) (w0 dvHeap + 3 * j.val) =
              ((St.copies w' i)[j.val]'j.isLt).1 ∧
            Function.update w11 dvV (w0 dvV + 1) (w0 dvHeap + 3 * j.val + 1) =
              ((St.copies w' i)[j.val]'j.isLt).2.1 ∧
            Function.update w11 dvV (w0 dvV + 1) (w0 dvHeap + 3 * j.val + 2) =
              ((St.copies w' i)[j.val]'j.isLt).2.2
          rw [hget, shbMulSub3 hj]
          obtain ⟨i0', i1', i2'⟩ := hin ⟨j.val - S.outDeg v, hj2⟩
          have hcp3 : 300 ≤ w0 dvHeap + 3 * S.outDeg v := shbGeAdd hcur300 _
          exact ⟨(hupd_hi _ (shbGeAdd hcp3 _)).trans i0',
            (hupd_hi _ (shbGeAdd2 hcp3 _ 1)).trans i1',
            (hupd_hi _ (shbGeAdd2 hcp3 _ 2)).trans i2'⟩
    · intro x hx hn hrg
      rw [hupd_hp] at hrg
      rw [Function.update_of_ne (shbNeOfNotMem (by decide) hn)]
      exact (hfr_b x hx (shbSubMem shbBUABody_sub_loop hn)
        (shbRgWiden (Nat.le_add_right _ _) (le_trans (le_trans hdk7_le hcur_lo) hcur_le_ch3) hrg)
        (shbRgWiden (shbLeOfAddLe hcur_lo) le_rfl hrg)).trans
        (hkeep x hx hn (shbRgWiden le_rfl hcur_le_ch3 hrg))
  have hfc := shbFor0VCost w dvP2 numW (buildUnitArcVertCost maxDeg w) (shbBUA174 maxDeg w)
  obtain ⟨wmF, omF, remF, hevF, hremF, hInvF⟩ :=
    evalMemStmt_hForRange_run (u := u) hw1 dvV dvVBnd
      (shbVIn h294 (by decide)) (shbVIn h294 (by decide)) (by decide)
      (eC 0) (eV dvP2) buildUnitArcStepDescBody (buildUnitArcVertCost maxDeg w - 174)
      (by decide) (by decide) trivial (shbVIn h294 (by decide))
      wm5 om rem5 0 numW hwm5_lt trivial (evalHExpr_const (Nat.two_pow_pos w))
      (fun _ hw' => ⟨trivial, shbEvVar ((hw' dvP2 (by decide) (by decide)).trans h5_p2)⟩)
      (Nat.zero_le _) (shbHalfLt hw1 hNumW_half) Inv hfr_inv hinit hlo hstep
      (shbHeadLEq hfc hbo)
  have homF : omF = om :=
    evalMemStmt_hForRange_om_eq hw1 shbBuildUnitArcBody_noStoreOut hevF
  subst omF
  rcases hInvF with ⟨_, _, _, hF_hp, hF_rows, hF_keep⟩
  rw [Nat.sub_zero] at hF_hp hF_rows
  have hF_dp : wmF dvDescPtr = hpInit :=
    (hF_keep dvDescPtr (by decide) (by decide) (Or.inl (shbLt300 (by decide) hinit300))).trans h5_dp
  have hF_hp_lo : hpInit + 7 * numW ≤ wmF dvHeap := hF_hp ▸ Nat.le_add_right _ _
  have hF_hp_hi : wmF dvHeap ≤ hpInit + 7 * numW +
      ∑ k : Fin numW, (3 * (S.outDeg (child (cW k)) + S.inDeg (child (cW k))) + 3) := by
    rw [hF_hp, finPrefixTake_full]
  have hev_all : evalMemStmt w R A u Dc buildUnitArcStepDesc wm om rem = some (wmF, om, remF) := by
    dsimp only [buildUnitArcStepDesc, mSeqList]
    exact hMemStmt_seq_eq hw1 hwm hev1 (hMemStmt_seq_eq hw1 hwm1_lt hev2
      (hMemStmt_seq_eq hw1 hwm2_lt hev3 (hMemStmt_seq_eq hw1 hwm3_lt hev4
        (hMemStmt_seq_eq hw1 hwm4_lt hev5 hevF))))
  have hlo_base : hpLo ≤ hpInit + 7 * numW := shbGeAdd hlo_init _
  refine ⟨wmF, remF, hev_all, shbTailLEq hfc hbo hremF, hF_dp, hF_hp_lo, hF_hp_hi, ?_,
    fun x hx hnot hrg => (hF_keep x hx (shbSubMem shbBUALoop_sub_all hnot) hrg).trans
      (hfr05 x hx (shbSubMem shbBUAPro5_sub_all hnot))⟩
  intro k
  obtain ⟨d0, d1, d2, d4, d5, d6lo, d6hi, hchi⟩ := hF_rows k k.isLt
  have hpK0 := hPK (cW k)
  refine ⟨d0, by rw [hTau, d1], by rw [hpK0.1, d2],
    fun h => by rw [hpK0.2] at h; exact absurd h (Nat.lt_irrefl 0),
    by rw [hpK0.2, d4]; rfl, d5,
    fun _ => ⟨le_trans hlo_base d6lo, d6hi, fun i => ?_⟩⟩
  obtain ⟨c0, c1, c2⟩ := hchi i
  exact ⟨c0, fun hcp => let ⟨p1, p2, hpj⟩ := c1 hcp; ⟨le_trans hlo_base p1, p2, hpj⟩, c2⟩

def hCopyWordRange (srcE dstE cntE : HExpr) : MemStmt :=
  mSeqList
    [ hAssign dvTmpA srcE,
      hAssign dvTmpB dstE,
      hForRange dvI dvIBnd (eC 0) cntE
        (hStore (eAdd (eV dvTmpB) (eV dvI)) (eLoad (eAdd (eV dvTmpA) (eV dvI)))) ]

lemma hCopyWordRange_allSlotsLt (w : ℕ) (sE dE cE : HExpr) (h32 : 32 ≤ 2 ^ w)
    (h294 : 294 ≤ 2 ^ w) (hsD : sE.depth ≤ 32) (hdD : dE.depth ≤ 32) (hcD : cE.depth ≤ 32)
    (hsV : sE.VarsIn 32 (2 ^ w)) (hdV : dE.VarsIn 32 (2 ^ w)) (hcV : cE.VarsIn 32 (2 ^ w)) :
    (hCopyWordRange sE dE cE).AllSlotsLt (2 ^ w) := by
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact hAssign_allSlotsLt w dvTmpA _ (shbSLt h294 (by decide)) h32 hsD hsV
  · exact hAssign_allSlotsLt w dvTmpB _ (shbSLt h294 (by decide)) h32 hdD hdV
  · refine hForRange_allSlotsLt w dvI dvIBnd _ _ _ h32
      (shbVIn h294 (by decide)) (shbSLt h294 (by decide))
      (by decide) hcD trivial hcV ?_
    exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide)
      ⟨shbVIn h294 (by decide), shbVIn h294 (by decide)⟩
      ⟨shbVIn h294 (by decide), shbVIn h294 (by decide)⟩

lemma hCopyWordRange_maxConst {Bnd : ℕ} {sE dE cE : HExpr} (h1 : 1 < Bnd)
    (hs : sE.maxConst < Bnd) (hd : dE.maxConst < Bnd) (hc : cE.maxConst < Bnd) :
    (hCopyWordRange sE dE cE).maxConst < Bnd := by
  refine mSeqList_maxConst_lt _ (by omega) fun s hs' => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
  rcases hs' with rfl | rfl | rfl
  · simp [hAssign_maxConst, hs]
  · simp [hAssign_maxConst, hd]
  · rw [hForRange_maxConst]
    refine max_lt (by simp [HExpr.maxConst]; omega) (max_lt hc (max_lt h1 ?_))
    simp [hStore_maxConst, HExpr.maxConst]; omega

lemma hCopyWordRange_noStoreOut (sE dE cE : HExpr) :
    (hCopyWordRange sE dE cE).NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hForRange_noStoreOut _ _ _ _ (hStore_noStoreOut _ _)

def copyWordStepCost : ℕ := 414

def copyWordRangeClobs : List ℕ := [dvTmpA, dvTmpB, dvI, dvIBnd]

lemma evalMemStmt_hCopyWordRange {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    (sE dE cE : HExpr) (hsD : sE.depth ≤ 32) (hdD : dE.depth ≤ 32) (hcD : cE.depth ≤ 32)
    (hsV : sE.VarsIn 32 (2 ^ w)) (hdV : dE.VarsIn 32 (2 ^ w)) (hcV : cE.VarsIn 32 (2 ^ w))
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (srcPtr dstPtr cnt : ℕ) (vals : Fin cnt → ℕ)
    (hVals : ∀ k : Fin cnt, wm (srcPtr + k.val) = vals k)
    (h32_src : 0 < cnt → 300 ≤ srcPtr) (hSrc_w : 0 < cnt → srcPtr + cnt < 2 ^ w)
    (h32_dst : 0 < cnt → 300 ≤ dstPtr) (hDst_w : 0 < cnt → dstPtr + cnt < 2 ^ w)
    (hDisj : 0 < cnt → srcPtr + cnt ≤ dstPtr ∨ dstPtr + cnt ≤ srcPtr)
    (hsL : sE.LoadsGe 32 w R A Dc wm ∧ evalHExpr w R A Dc wm sE = some srcPtr)
    (hdL : ∀ wm', (∀ a, 32 ≤ a → a ≠ dvTmpA → wm' a = wm a) →
      dE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' dE = some dstPtr)
    (hcL : ∀ wm', (∀ a, 32 ≤ a → a ≠ dvTmpA → a ≠ dvTmpB → a ≠ dvI → wm' a = wm a) →
      cE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' cE = some cnt)
    (hCnt_w : cnt < 2 ^ w)
    {rem : ℕ} (hrem : 250 + hExprCost w sE + hExprCost w dE + hExprCost w cE +
      cnt * copyWordStepCost ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hCopyWordRange sE dE cE) wm om rem = some (wm', om, rem') ∧
      rem - (250 + hExprCost w sE + hExprCost w dE + hExprCost w cE +
        cnt * copyWordStepCost) ≤ rem' ∧
      (∀ k : Fin cnt, wm' (dstPtr + k.val) = vals k) ∧
      (∀ x, 32 ≤ x → x ∉ copyWordRangeClobs →
        (x < dstPtr ∨ dstPtr + cnt ≤ x) → wm' x = wm x) := by
  have hw1 : 1 ≤ w := by omega
  obtain ⟨wm1, rem1, hev1, hrem1, hwm1_lt, hv1, hfr1⟩ :=
    shbAssign R A u Dc hw1 dvTmpA sE (hExprCost w sE + 24) om rem hwm hsD hsV
      hsL.1 hsL.2 le_rfl (by omega)
  have hdL1 := hdL wm1 hfr1
  obtain ⟨wm2, rem2, hev2, hrem2, hwm2_lt, hv2, hfr2⟩ :=
    shbAssign R A u Dc hw1 dvTmpB dE (hExprCost w dE + 24) om rem1 hwm1_lt hdD hdV
      hdL1.1 hdL1.2 le_rfl (by omega)
  have h2_ta : wm2 dvTmpA = srcPtr := (hfr2 dvTmpA (by decide) (by decide)).trans hv1
  have hfr02 : ∀ a, 32 ≤ a → a ∉ [dvTmpA, dvTmpB] → wm2 a = wm a := fun a ha hn =>
    (hfr2 a ha (shbNeOfNotMem (by decide) hn)).trans
      (hfr1 a ha (shbNeOfNotMem (by decide) hn))
  have hcL2 : ∀ wm', (∀ a, 32 ≤ a → a ≠ dvI → wm' a = wm2 a) →
      cE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' cE = some cnt :=
    fun wm' hw' => hcL wm' fun a ha ha' hb' hi' =>
      (hw' a ha hi').trans (hfr02 a ha (by simp [ha', hb']))
  let body := hStore (eAdd (eV dvTmpB) (eV dvI)) (eLoad (eAdd (eV dvTmpA) (eV dvI)))
  by_cases hcnt0 : cnt = 0
  · subst hcnt0
    obtain ⟨wmF, remF, hevF, hremF, hfrF⟩ :=
      shbForRangeZero R A u Dc hw1 dvI dvIBnd (by decide) (by decide) cE body hcD hcV
        wm2 om rem2 hwm2_lt hcL2 (by omega)
    exact ⟨wmF, remF, hMemStmt_seq_eq hw1 hwm hev1 (hMemStmt_seq_eq hw1 hwm1_lt hev2 hevF),
      by omega, fun k => Fin.elim0 k,
      fun x hx hnot _ =>
        (hfrF x hx (shbNeOfNotMem (by decide) hnot) (shbNeOfNotMem (by decide) hnot)).trans
          (hfr02 x hx (shbSubMem (by decide) hnot))⟩
  have hc_pos : 0 < cnt := Nat.pos_of_ne_zero hcnt0
  have hs32 := h32_src hc_pos; have hsw := hSrc_w hc_pos
  have hd32 := h32_dst hc_pos; have hdw := hDst_w hc_pos
  have hdj := hDisj hc_pos
  have h294 : 294 ≤ 2 ^ w := by omega
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun n w0 =>
    n ≤ cnt ∧ w0 dvIBnd = cnt ∧ w0 dvI = cnt - n ∧
    (∀ k : Fin cnt, k.val < cnt - n → w0 (dstPtr + k.val) = vals k) ∧
    (∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd] → (x < dstPtr ∨ dstPtr + (cnt - n) ≤ x) → w0 x = wm2 x)
  have hfr_inv : ∀ n w1 w2, (∀ x, 32 ≤ x → w1 x = w2 x) → Inv n w1 → Inv n w2 := by
    intro n w1 w2 heq ⟨hn, hb, hi, hvals, hkeep⟩
    exact ⟨hn, (heq dvIBnd (by decide)).symm.trans hb, (heq dvI (by decide)).symm.trans hi,
      fun k hk => (heq _ (by omega)).symm.trans (hvals k hk),
      fun x hx hn1 hrg => (heq x hx).symm.trans (hkeep x hx hn1 hrg)⟩
  have hinit : ∀ w2, (∀ x, 32 ≤ x → w2 x =
      Function.update (Function.update wm2 dvI 0) dvIBnd cnt x) → Inv (cnt - 0) w2 := by
    intro w2 h2
    refine ⟨Nat.sub_le _ _, ?_, ?_, fun k hk => by omega, fun x hx hn1 _ => ?_⟩
    · rw [h2 dvIBnd (by decide), Function.update_self]
    · rw [h2 dvI (by decide), Function.update_of_ne (by decide), Function.update_self]; omega
    · rw [h2 x hx, Function.update_of_ne (shbNeOfNotMem (by decide) hn1),
        Function.update_of_ne (shbNeOfNotMem (by decide) hn1)]
  have hlo : ∀ n w0, Inv n w0 → w0 dvIBnd = cnt ∧ w0 dvI = cnt - n ∧
      (0 < n → w0 dvI < cnt) := fun _ _ ⟨hn, hb, hi, _⟩ => ⟨hb, hi, fun _ => by omega⟩
  have hstep : ∀ n w0 o0 r0, 0 < n → Inv n w0 → (∀ a, w0 a < 2 ^ w) → 240 ≤ r0 →
      ∃ w1 o1 r1,
        evalMemStmt w R A u Dc body w0 o0 r0 = some (w1, o1, r1) ∧
        r0 - 240 ≤ r1 ∧ w1 dvI = w0 dvI ∧ w1 dvIBnd = w0 dvIBnd ∧
        Inv (n - 1) (Function.update w1 dvI (w0 dvI + 1)) := by
    intro n w0 o0 r0 hn_pos ⟨hn_le, hb, hi, hrow, hkeep⟩ hw0 hr0
    let k : Fin cnt := ⟨cnt - n, by omega⟩
    have h0_ta : w0 dvTmpA = srcPtr :=
      (hkeep dvTmpA (by decide) (by decide) (Or.inl (by dsimp [dvTmpA]; omega))).trans h2_ta
    have h0_tb : w0 dvTmpB = dstPtr :=
      (hkeep dvTmpB (by decide) (by decide) (Or.inl (by dsimp [dvTmpB]; omega))).trans hv2
    have h0_i : w0 dvI = k.val := hi
    have h0_src : w0 (srcPtr + k.val) = vals k :=
      (hkeep _ (by omega) (shbNotMem300 (by decide) (by omega)) (by omega)).trans
        ((hfr02 _ (by omega) (shbNotMem300 (by decide) (by omega))).trans (hVals k))
    have ha_s : evalHExpr w R A Dc w0 (eAdd (eV dvTmpA) (eV dvI)) = some (srcPtr + k.val) :=
      shbEvAddV h0_ta h0_i (by omega)
    obtain ⟨w1, r1, hev_s, hr_s, _, hv_s, hf_s⟩ :=
      shbStore R A u Dc hw1 (eAdd (eV dvTmpB) (eV dvI)) (eLoad (eAdd (eV dvTmpA) (eV dvI)))
        240 o0 r0 hw0 (by decide) (by decide)
        ⟨shbVIn h294 (by decide), shbVIn h294 (by decide)⟩
        ⟨shbVIn h294 (by decide), shbVIn h294 (by decide)⟩
        ⟨trivial, trivial⟩ ⟨⟨trivial, trivial⟩, srcPtr + k.val, ha_s, by omega⟩
        (shbEvAddV h0_tb h0_i (by omega))
        ((evalHExpr_load ha_s).trans (congrArg some h0_src))
        (by dsimp only [hExprCost]; omega) hr0
    have h1_i : w1 dvI = w0 dvI := hf_s dvI (by decide) (by dsimp [dvI]; omega)
    have h1_b : w1 dvIBnd = w0 dvIBnd := hf_s dvIBnd (by decide) (by dsimp [dvIBnd]; omega)
    refine ⟨w1, o0, r1, hev_s, hr_s, h1_i, h1_b, by omega, ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by decide), h1_b, hb]
    · rw [Function.update_self, hi]; omega
    · intro k' hk'
      rw [Function.update_of_ne (by dsimp [dvI]; omega)]
      by_cases hlt : k'.val < k.val
      · exact (hf_s _ (by omega) (by omega)).trans (hrow k' hlt)
      · have heq : k' = k := Fin.ext (by omega)
        subst heq; exact hv_s
    · intro x hx hn hrg
      rw [Function.update_of_ne (shbNeOfNotMem (by decide) hn)]
      exact (hf_s x hx (by omega)).trans (hkeep x hx hn (by omega))
  obtain ⟨wmF, omF, remF, hevF, hremF, hInvF⟩ :=
    evalMemStmt_hForRange_run (u := u) hw1 dvI dvIBnd
      (shbVIn h294 (by decide)) (shbVIn h294 (by decide)) (by decide)
      (eC 0) cE body 240 (by decide) hcD trivial hcV wm2 om rem2 0 cnt hwm2_lt trivial
      (evalHExpr_const (Nat.two_pow_pos w)) hcL2 (Nat.zero_le _) hCnt_w
      Inv hfr_inv hinit hlo hstep
      (by dsimp only [copyWordStepCost, hExprCost] at hrem ⊢; omega)
  have homF : omF = om := evalMemStmt_hForRange_om_eq hw1 (hStore_noStoreOut _ _) hevF
  subst homF
  rcases hInvF with ⟨_, _, _, hF_vals, hF_keep⟩
  rw [Nat.sub_zero] at hF_vals hF_keep
  dsimp only [copyWordStepCost, hExprCost] at hrem hremF ⊢
  exact ⟨wmF, remF, hMemStmt_seq_eq hw1 hwm hev1 (hMemStmt_seq_eq hw1 hwm1_lt hev2 hevF),
    by omega, fun k => hF_vals k k.isLt,
    fun x hx hnot hrg => (hF_keep x hx (shbSubMem (by decide) hnot) hrg).trans
      (hfr02 x hx (shbSubMem (by decide) hnot))⟩

def hBuildFGVertSlotsSide (listPtrE degE initOffE : HExpr) (sideOff : ℕ) : MemStmt :=
  mSeqList
    [ hAssign dvTmpC listPtrE,
      hAssign dvAcc1 initOffE,
      hForRange dvI dvIBnd (eC 0) degE (mSeqList
        [ hAssign dvTmp1 (eLoad (eAdd (eV dvTmpC) (eV dvI))),
          hAssign dvTmp2 (eLoad (eAdd (eAdd (eV dvWorkF) (eMul (eC 3) (eV dvTmp1))) (eC 2))),
          hStorePair (eV dvHeap) (eV dvTmp1) (eV dvAcc1),
          hAssign dvHeap (eAdd (eV dvHeap) (eC 2)),
          hStore (eAdd (eAdd (eV dvWorkE) (eMul (eC 2) (eV dvTmp1))) (eC sideOff)) (eV dvAcc1),
          hAssign dvAcc1 (eAdd (eV dvAcc1) (eV dvTmp2)) ]) ]

lemma hBuildFGVertSlotsSide_allSlotsLt (w : ℕ) (lE dE oE : HExpr) (sideOff : ℕ)
    (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w) (hlD : lE.depth ≤ 32) (hdD : dE.depth ≤ 32)
    (hoD : oE.depth ≤ 32) (hlV : lE.VarsIn 32 (2 ^ w)) (hdV : dE.VarsIn 32 (2 ^ w))
    (hoV : oE.VarsIn 32 (2 ^ w)) :
    (hBuildFGVertSlotsSide lE dE oE sideOff).AllSlotsLt (2 ^ w) := by
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact hAssign_allSlotsLt w dvTmpC _ (shbSLt h294 (by decide)) h32 hlD hlV
  · exact hAssign_allSlotsLt w dvAcc1 _ (shbSLt h294 (by decide)) h32 hoD hoV
  · refine hForRange_allSlotsLt w dvI dvIBnd _ _ _ h32
      (shbVIn h294 (by decide)) (shbSLt h294 (by decide))
      (by decide) hdD trivial hdV ?_
    refine hAllSlotsLt_mSeqList _ fun t ht => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hAssign_allSlotsLt w dvTmp1 _ (shbSLt h294 (by decide)) h32 (by decide)
        ⟨shbVIn h294 (by decide), shbVIn h294 (by decide)⟩
    · exact hAssign_allSlotsLt w dvTmp2 _ (shbSLt h294 (by decide)) h32 (by decide)
        ⟨⟨shbVIn h294 (by decide), ⟨trivial, shbVIn h294 (by decide)⟩⟩, trivial⟩
    · exact hStorePair_allSlotsLt w _ _ _ h32 (by decide) (by decide) (by decide)
        (shbVIn h294 (by decide)) (shbVIn h294 (by decide)) (shbVIn h294 (by decide))
    · exact hAssign_allSlotsLt w dvHeap _ (shbSLt h294 (by decide)) h32 (by decide)
        ⟨shbVIn h294 (by decide), trivial⟩
    · exact hStore_allSlotsLt w _ _ h32 (by simp [HExpr.depth]) (by decide)
        ⟨⟨shbVIn h294 (by decide), ⟨trivial, shbVIn h294 (by decide)⟩⟩, trivial⟩
        (shbVIn h294 (by decide))
    · exact hAssign_allSlotsLt w dvAcc1 _ (shbSLt h294 (by decide)) h32 (by decide)
        ⟨shbVIn h294 (by decide), shbVIn h294 (by decide)⟩

lemma hBuildFGVertSlotsSide_maxConst {Bnd : ℕ} {lE dE oE : HExpr} {sideOff : ℕ}
    (hs_off : sideOff < Bnd) (h3 : 3 < Bnd) (hl : lE.maxConst < Bnd)
    (hd : dE.maxConst < Bnd) (ho : oE.maxConst < Bnd) :
    (hBuildFGVertSlotsSide lE dE oE sideOff).maxConst < Bnd := by
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · simp [hAssign_maxConst, hl]
  · simp [hAssign_maxConst, ho]
  · rw [hForRange_maxConst]
    refine max_lt (by simp [HExpr.maxConst]; omega) (max_lt hd (max_lt (by omega) ?_))
    refine mSeqList_maxConst_lt _ (by omega) fun t ht => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [hAssign_maxConst, HExpr.maxConst]; omega
    · simp [hAssign_maxConst, HExpr.maxConst]; omega
    · exact hStorePair_maxConst (by omega) (by simp [HExpr.maxConst]; omega)
        (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
    · simp [hAssign_maxConst, HExpr.maxConst]; omega
    · simp [hStore_maxConst, HExpr.maxConst]; omega
    · simp [hAssign_maxConst, HExpr.maxConst]; omega

lemma hBuildFGVertSlotsSide_noStoreOut (lE dE oE : HExpr) (sideOff : ℕ) :
    (hBuildFGVertSlotsSide lE dE oE sideOff).NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · refine hForRange_noStoreOut _ _ _ _ (MemStmt.noStoreOut_mSeqList _ fun t ht => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hAssign_noStoreOut _ _
    · exact hAssign_noStoreOut _ _
    · exact hStorePair_noStoreOut _ _ _
    · exact hAssign_noStoreOut _ _
    · exact hStore_noStoreOut _ _
    · exact hAssign_noStoreOut _ _

def buildFGVertSlotsStepCost (w : ℕ) : ℕ := 500 * w + 1600

def buildFGVertSlotsLoopClobs : List ℕ :=
  [dvI, dvIBnd, dvTmp1, dvTmp2, dvHeap, dvAcc1]

def buildFGVertSlotsClobs : List ℕ :=
  dvTmpC :: buildFGVertSlotsLoopClobs

private lemma shbBFVS02_lt300 : ∀ x ∈ [dvTmpC, dvAcc1], x < 300 := by decide
private lemma shbBFVSBody_lt300 : ∀ x ∈ [dvTmp1, dvTmp2, dvHeap, dvAcc1], x < 300 := by decide
private lemma shbBFVSLoop_lt300 : ∀ x ∈ buildFGVertSlotsLoopClobs, x < 300 := by decide
private lemma shbBFVS_lt300 : ∀ x ∈ buildFGVertSlotsClobs, x < 300 := by decide
private lemma shbBFVSBody_sub_loop :
    ∀ x ∈ [dvTmp1, dvTmp2, dvHeap, dvAcc1], x ∈ buildFGVertSlotsLoopClobs := by decide
private lemma shbBFVSLoop_sub :
    ∀ x ∈ buildFGVertSlotsLoopClobs, x ∈ buildFGVertSlotsClobs := by decide
private lemma shbBFVS02_sub :
    ∀ x ∈ [dvTmpC, dvAcc1], x ∈ buildFGVertSlotsClobs := by decide

private lemma shbBFVSStepSum (w : ℕ) :
    144 + ((66 * w + 294) + (216 + (108 + ((66 * w + 294) + 114)))) ≤
      buildFGVertSlotsStepCost w - 174 := by
  dsimp only [buildFGVertSlotsStepCost]; omega

private lemma shbBFVSOuterSum (cl co cd dc : ℕ) :
    (cl + 24) + ((co + 24) + (102 + cd + dc)) ≤ 400 + cl + co + cd + dc := by omega

private lemma shbBFVS174 (w : ℕ) : 174 ≤ buildFGVertSlotsStepCost w := by
  dsimp only [buildFGVertSlotsStepCost]; omega

private lemma shbBFVSPairCost (w : ℕ) :
    2 * hExprCost w (eV dvHeap) + hExprCost w (eV dvTmp1) + hExprCost w (eV dvAcc1) + 120 = 216 :=
  by dsimp only [hExprCost]

private lemma shbBFVSStoreCost (w sideOff : ℕ) :
    hExprCost w (eAdd (eAdd (eV dvWorkE) (eMul (eC 2) (eV dvTmp1))) (eC sideOff)) +
      hExprCost w (eV dvAcc1) + 30 ≤ 66 * w + 294 := by
  dsimp only [hExprCost]; omega

lemma evalMemStmt_hBuildFGVertSlotsSide {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (lE dE oE : HExpr) (sideOff : ℕ)
    (hlD : lE.depth ≤ 32) (hdD : dE.depth ≤ 32) (hoD : oE.depth ≤ 32)
    (hlV : lE.VarsIn 32 (2 ^ w)) (hdV : dE.VarsIn 32 (2 ^ w)) (hoV : oE.VarsIn 32 (2 ^ w))
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (listPtr deg initOff aTblPtr newArcOffs hpStart numA' : ℕ)
    (eIdxFn widthFn : Fin deg → ℕ)
    (hList : ∀ k : Fin deg, wm (listPtr + k.val) = eIdxFn k)
    (hEBd : ∀ k : Fin deg, eIdxFn k < numA')
    (hInj : Function.Injective eIdxFn)
    (hWid : ∀ k : Fin deg, wm (aTblPtr + 3 * eIdxFn k + 2) = widthFn k)
    (h32_list : 0 < deg → 300 ≤ listPtr) (hList_disj : 0 < deg → listPtr + deg ≤ hpStart)
    (h32_atbl : 300 ≤ aTblPtr) (hAtbl_disj : aTblPtr + 3 * numA' ≤ hpStart)
    (h32_nao : 300 ≤ newArcOffs) (hNao_disj : newArcOffs + 2 * numA' ≤ hpStart)
    (hDisjLA : 0 < deg → listPtr + deg ≤ newArcOffs ∨ newArcOffs + 2 * numA' ≤ listPtr)
    (hDisjAA : aTblPtr + 3 * numA' ≤ newArcOffs ∨ newArcOffs + 2 * numA' ≤ aTblPtr)
    (h32_hp : 300 ≤ hpStart) (hHpEnd : hpStart + 2 * deg < 2 ^ w)
    (hsOff_lt : sideOff < 2) (hDeg_half : deg < 2 ^ (w - 1))
    (hNumA_half : numA' < 2 ^ (w - 1))
    (hSum_w : initOff + ∑ k : Fin deg, widthFn k < 2 ^ w)
    (hWF : wm dvWorkF = aTblPtr) (hWE : wm dvWorkE = newArcOffs) (hHp : wm dvHeap = hpStart)
    (hlL : lE.LoadsGe 32 w R A Dc wm ∧ evalHExpr w R A Dc wm lE = some listPtr)
    (hoL : ∀ wm', (∀ a, 32 ≤ a → a ≠ dvTmpC → wm' a = wm a) →
      oE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' oE = some initOff)
    (hdL : ∀ wm', (∀ a, 32 ≤ a → a ≠ dvTmpC → a ≠ dvAcc1 → a ≠ dvI → wm' a = wm a) →
      dE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' dE = some deg)
    {rem : ℕ} (hrem : 400 + hExprCost w lE + hExprCost w oE + hExprCost w dE +
      deg * buildFGVertSlotsStepCost w ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hBuildFGVertSlotsSide lE dE oE sideOff) wm om rem =
        some (wm', om, rem') ∧
      rem - (400 + hExprCost w lE + hExprCost w oE + hExprCost w dE +
        deg * buildFGVertSlotsStepCost w) ≤ rem' ∧
      wm' dvHeap = hpStart + 2 * deg ∧
      wm' dvAcc1 = initOff + ∑ k : Fin deg, widthFn k ∧
      (∀ k : Fin deg,
        wm' (hpStart + 2 * k.val) = eIdxFn k ∧
        wm' (hpStart + 2 * k.val + 1) = initOff + finPrefixTake widthFn k.val) ∧
      (∀ k : Fin deg,
        wm' (newArcOffs + 2 * eIdxFn k + sideOff) = initOff + finPrefixTake widthFn k.val) ∧
      (∀ x, 32 ≤ x → x ∉ buildFGVertSlotsClobs →
        (x < newArcOffs ∨ newArcOffs + 2 * numA' ≤ x) →
        (x < hpStart ∨ hpStart + 2 * deg ≤ x) → wm' x = wm x) ∧
      (∀ x, newArcOffs ≤ x → x < newArcOffs + 2 * numA' →
        (∀ k : Fin deg, x ≠ newArcOffs + 2 * eIdxFn k + sideOff) → wm' x = wm x) := by
  obtain ⟨hw1, hw2, _, _, h294⟩ := shbW9 hw
  have h2_w : 2 < 2 ^ w := shbSLt h294 (by decide)
  have h3_w : 3 < 2 ^ w := shbSLt h294 (by decide)
  have hsOff_w : sideOff < 2 ^ w := lt_trans hsOff_lt h2_w
  have hhp_w : hpStart < 2 ^ w := shbLtOfAddLt hHpEnd
  have hbo := shbRemInit (shbBFVSOuterSum _ _ _ _) hrem
  obtain ⟨wm1, rem1, hev1, hrem1, hwm1_lt, hv1, hfr1⟩ :=
    shbAssign R A u Dc hw1 dvTmpC lE (hExprCost w lE + 24) om rem hwm hlD hlV
      hlL.1 hlL.2 le_rfl (shbHeadS hbo)
  have hbo := shbTailS hbo hrem1
  have hoL1 := hoL wm1 hfr1
  obtain ⟨wm2, rem2, hev2, hrem2, hwm2_lt, hv2, hfr2⟩ :=
    shbAssign R A u Dc hw1 dvAcc1 oE (hExprCost w oE + 24) om rem1 hwm1_lt hoD hoV
      hoL1.1 hoL1.2 le_rfl (shbHeadS hbo)
  have hbo := shbTailS hbo hrem2
  have hfr02 : ∀ a, 32 ≤ a → a ∉ [dvTmpC, dvAcc1] → wm2 a = wm a := fun a ha hn =>
    (hfr2 a ha (shbNeOfNotMem (by decide) hn)).trans
      (hfr1 a ha (shbNeOfNotMem (by decide) hn))
  have h2_tc : wm2 dvTmpC = listPtr := (hfr2 dvTmpC (by decide) (by decide)).trans hv1
  have h2_wf : wm2 dvWorkF = aTblPtr := (hfr02 dvWorkF (by decide) (by decide)).trans hWF
  have h2_we : wm2 dvWorkE = newArcOffs := (hfr02 dvWorkE (by decide) (by decide)).trans hWE
  have h2_hp : wm2 dvHeap = hpStart := (hfr02 dvHeap (by decide) (by decide)).trans hHp
  have hdL2 : ∀ wm', (∀ a, 32 ≤ a → a ≠ dvI → wm' a = wm2 a) →
      dE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' dE = some deg :=
    fun wm' hw' => hdL wm' fun a ha hc ha1 hi =>
      (hw' a ha hi).trans (hfr02 a ha (by simp [hc, ha1]))
  let body := mSeqList
    [ hAssign dvTmp1 (eLoad (eAdd (eV dvTmpC) (eV dvI))),
      hAssign dvTmp2 (eLoad (eAdd (eAdd (eV dvWorkF) (eMul (eC 3) (eV dvTmp1))) (eC 2))),
      hStorePair (eV dvHeap) (eV dvTmp1) (eV dvAcc1),
      hAssign dvHeap (eAdd (eV dvHeap) (eC 2)),
      hStore (eAdd (eAdd (eV dvWorkE) (eMul (eC 2) (eV dvTmp1))) (eC sideOff)) (eV dvAcc1),
      hAssign dvAcc1 (eAdd (eV dvAcc1) (eV dvTmp2)) ]
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun n w0 =>
    n ≤ deg ∧ w0 dvIBnd = deg ∧ w0 dvI = deg - n ∧
    w0 dvHeap = hpStart + 2 * (deg - n) ∧
    w0 dvAcc1 = initOff + finPrefixTake widthFn (deg - n) ∧
    (∀ k : Fin deg, k.val < deg - n →
      w0 (hpStart + 2 * k.val) = eIdxFn k ∧
      w0 (hpStart + 2 * k.val + 1) = initOff + finPrefixTake widthFn k.val) ∧
    (∀ k : Fin deg, k.val < deg - n →
      w0 (newArcOffs + 2 * eIdxFn k + sideOff) = initOff + finPrefixTake widthFn k.val) ∧
    (∀ x, 32 ≤ x → x ∉ buildFGVertSlotsLoopClobs →
      (x < newArcOffs ∨ newArcOffs + 2 * numA' ≤ x) →
      (x < hpStart ∨ hpStart + 2 * (deg - n) ≤ x) → w0 x = wm2 x) ∧
    (∀ x, newArcOffs ≤ x → x < newArcOffs + 2 * numA' →
      (∀ k : Fin deg, k.val < deg - n → x ≠ newArcOffs + 2 * eIdxFn k + sideOff) →
      w0 x = wm2 x)
  have hhp32 : 32 ≤ hpStart := shbGe32 h32_hp
  have hnao32 : 32 ≤ newArcOffs := shbGe32 h32_nao
  have hfr_inv : ∀ n w1 w2, (∀ x, 32 ≤ x → w1 x = w2 x) → Inv n w1 → Inv n w2 := by
    intro n w1 w2 heq ⟨hn, hb, hi, hh, ha1, hrow, hnao, hk1, hk2⟩
    exact ⟨hn, (heq dvIBnd (by decide)).symm.trans hb, (heq dvI (by decide)).symm.trans hi,
      (heq dvHeap (by decide)).symm.trans hh, (heq dvAcc1 (by decide)).symm.trans ha1,
      fun k hk => ⟨(heq _ (shbGeAdd hhp32 _)).symm.trans (hrow k hk).1,
        (heq _ (shbGeAdd2 hhp32 _ 1)).symm.trans (hrow k hk).2⟩,
      fun k hk => (heq _ (shbGeAdd2 hnao32 _ _)).symm.trans (hnao k hk),
      fun x hx hn1 r1 r2 => (heq x hx).symm.trans (hk1 x hx hn1 r1 r2),
      fun x hx1 hx2 hne => (heq x (le_trans hnao32 hx1)).symm.trans (hk2 x hx1 hx2 hne)⟩
  have hinit : ∀ w2, (∀ x, 32 ≤ x → w2 x =
      Function.update (Function.update wm2 dvI 0) dvIBnd deg x) → Inv (deg - 0) w2 := by
    intro w2 h2
    refine ⟨Nat.sub_le _ _, ?_, ?_, ?_, ?_,
      fun _ hk => (shbNotLtSubZero hk).elim, fun _ hk => (shbNotLtSubZero hk).elim,
      fun x hx hn1 _ _ => ?_, fun x hx1 _ _ => ?_⟩
    · rw [h2 dvIBnd (by decide), Function.update_self]
    · rw [h2 dvI (by decide), Function.update_of_ne (by decide), Function.update_self]
      exact shbSubZeroSelf deg
    · rw [h2 dvHeap (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), h2_hp, ← shbSubZeroSelf deg, Nat.mul_zero, Nat.add_zero]
    · rw [h2 dvAcc1 (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), hv2, ← shbSubZeroSelf deg,
        finPrefixTake_zero, Nat.add_zero]
    · rw [h2 x hx, Function.update_of_ne (shbNeOfNotMem (by decide) hn1),
        Function.update_of_ne (shbNeOfNotMem (by decide) hn1)]
    · have hx3 : 300 ≤ x := le_trans h32_nao hx1
      rw [h2 x (shbGe32 hx3), shbUpdHi (by decide) hx3, shbUpdHi (by decide) hx3]
  have hlo : ∀ n w0, Inv n w0 → w0 dvIBnd = deg ∧ w0 dvI = deg - n ∧
      (0 < n → w0 dvI < deg) :=
    fun _ _ ⟨hn, hb, hi, _⟩ => ⟨hb, hi, fun hp => hi ▸ shbSubLt hp hn⟩
  have hstep : ∀ n w0 o0 r0, 0 < n → Inv n w0 → (∀ a, w0 a < 2 ^ w) →
      buildFGVertSlotsStepCost w - 174 ≤ r0 →
      ∃ w1 o1 r1,
        evalMemStmt w R A u Dc body w0 o0 r0 = some (w1, o1, r1) ∧
        r0 - (buildFGVertSlotsStepCost w - 174) ≤ r1 ∧
        w1 dvI = w0 dvI ∧ w1 dvIBnd = w0 dvIBnd ∧
        Inv (n - 1) (Function.update w1 dvI (w0 dvI + 1)) := by
    intro n w0 o0 r0 hn_pos ⟨hn_le, hb, hi, hh, ha1, hrow, hnao, hk1, hk2⟩ hw0 hr0
    let k : Fin deg := ⟨deg - n, shbSubLt hn_pos hn_le⟩
    have hd_pos : 0 < deg := Nat.zero_lt_of_lt k.isLt
    have hl300 := h32_list hd_pos; have hld := hList_disj hd_pos; have hla := hDisjLA hd_pos
    have h0_reg : ∀ s, 32 ≤ s → s < 300 → s ∉ buildFGVertSlotsLoopClobs → w0 s = wm2 s :=
      fun s h1 h2 hn => hk1 s h1 hn (Or.inl (shbLt300 h2 h32_nao)) (Or.inl (shbLt300 h2 h32_hp))
    have h0_tc : w0 dvTmpC = listPtr := (h0_reg dvTmpC (by decide) (by decide) (by decide)).trans
      h2_tc
    have h0_wf : w0 dvWorkF = aTblPtr := (h0_reg dvWorkF (by decide) (by decide) (by decide)).trans
      h2_wf
    have h0_we : w0 dvWorkE = newArcOffs :=
      (h0_reg dvWorkE (by decide) (by decide) (by decide)).trans h2_we
    have h0_i : w0 dvI = k.val := hi
    have h_pres : ∀ x, 300 ≤ x → (x < newArcOffs ∨ newArcOffs + 2 * numA' ≤ x) →
        x < hpStart → w0 x = wm x := fun x hx r1 r2 =>
      (hk1 x (shbGe32 hx) (shbNotMem300 shbBFVSLoop_lt300 hx) r1 (Or.inl r2)).trans
        (hfr02 x (shbGe32 hx) (shbNotMem300 shbBFVS02_lt300 hx))
    have hk_eb : eIdxFn k < numA' := hEBd k
    have hk_eh : eIdxFn k < 2 ^ (w - 1) := lt_trans hk_eb hNumA_half
    have hlk300 : 300 ≤ listPtr + k.val := shbGeAdd hl300 _
    have hlk_hp : listPtr + k.val < hpStart := shbAddLtOfLe hld k.isLt
    have hwk300 : 300 ≤ aTblPtr + 3 * eIdxFn k + 2 := shbGeAdd2 h32_atbl _ 2
    have hwk_hp : aTblPtr + 3 * eIdxFn k + 2 < hpStart :=
      shbStrideLt hk_eb (by decide) hAtbl_disj
    have hpk300 : 300 ≤ hpStart + 2 * k.val := shbGeAdd h32_hp _
    have hpk2_w : hpStart + 2 * k.val + 2 < 2 ^ w :=
      lt_of_le_of_lt (shbStrideLe k.isLt le_rfl) hHpEnd
    have hnk300 : 300 ≤ newArcOffs + 2 * eIdxFn k + sideOff := shbGeAdd2 h32_nao _ _
    have hnk_hi : newArcOffs + 2 * eIdxFn k + sideOff < newArcOffs + 2 * numA' :=
      shbStrideLt hk_eb hsOff_lt le_rfl
    have hnk_hp : newArcOffs + 2 * eIdxFn k + sideOff < hpStart :=
      lt_of_lt_of_le hnk_hi hNao_disj
    have hk_e : w0 (listPtr + k.val) = eIdxFn k :=
      (h_pres _ hlk300 (shbLinDisj k.isLt hla) hlk_hp).trans (hList k)
    have hk_wid : w0 (aTblPtr + 3 * eIdxFn k + 2) = widthFn k :=
      (h_pres _ hwk300 (shbStrideDisj hk_eb (by decide) hDisjAA) hwk_hp).trans (hWid k)
    have hbd := shbRemInit (shbBFVSStepSum w) hr0
    obtain ⟨w1, r1, hev_1, hr1, hw1_lt, hv_1, hf1⟩ :=
      shbAssignLoadAddV R A u Dc hw1 h294 dvTmp1 dvTmpC dvI (by decide) (by decide)
        o0 r0 hw0 h0_tc h0_i (shbGe32 hlk300) (lt_trans hlk_hp hhp_w) hk_e (shbHeadS hbd)
    have hbd := shbTailS hbd hr1
    have h1_wf : w1 dvWorkF = aTblPtr := (hf1 dvWorkF (by decide) (by decide)).trans h0_wf
    have h1_wid : w1 (aTblPtr + 3 * eIdxFn k + 2) = widthFn k :=
      (shbFrHeap hf1 (by decide) hwk300).trans hk_wid
    obtain ⟨w2, r2, hev_2, hr2, hw2_lt, hv_2, hf2⟩ :=
      shbAssignLoadAddMulC R A u Dc hw1 h294 dvTmp2 dvWorkF 3 dvTmp1 2 (by decide) (by decide)
        o0 r1 hw1_lt h1_wf hv_1 h3_w h2_w hk_eh (shbGe32 hwk300)
        (lt_trans hwk_hp hhp_w) h1_wid (shbHeadS hbd)
    have hbd := shbTailS hbd hr2
    have h2_hp : w2 dvHeap = hpStart + 2 * k.val :=
      (hf2 dvHeap (by decide) (by decide)).trans ((hf1 dvHeap (by decide) (by decide)).trans hh)
    have h2_t1 : w2 dvTmp1 = eIdxFn k := (hf2 dvTmp1 (by decide) (by decide)).trans hv_1
    have h2_a1 : w2 dvAcc1 = initOff + finPrefixTake widthFn k.val :=
      (hf2 dvAcc1 (by decide) (by decide)).trans ((hf1 dvAcc1 (by decide) (by decide)).trans ha1)
    obtain ⟨w3, r3, hev_3, hr3, hw3_0, hw3_1, hf3⟩ :=
      evalMemStmt_hStorePair (R := R) (A := A) (u := u) (Dc := Dc)
        (pE := eV dvHeap) (v0 := eV dvTmp1) (v1 := eV dvAcc1) (om := o0) (rem := r2)
        (ptr := hpStart + 2 * k.val) (x0 := eIdxFn k)
        (x1 := initOff + finPrefixTake widthFn k.val)
        hw2 (by decide) (by decide) (by decide)
        (shbVIn h294 (by decide)) (shbVIn h294 (by decide)) (shbVIn h294 (by decide))
        hw2_lt (shbGe32 hpk300) (shbAddLt hpk2_w (by decide))
        trivial trivial (fun _ _ => trivial) (shbEvVar h2_hp) (shbEvVar h2_t1)
        (fun _ hfr => shbEvVar ((shbFrReg hfr hpk300 (by decide)).trans h2_a1))
        (fun _ hfr => ⟨trivial, shbEvVar ((shbFrReg hfr hpk300 (by decide)).trans h2_hp)⟩)
        (shbHeadSEq (shbBFVSPairCost w) hbd)
    have hbd := shbTailSEq (shbBFVSPairCost w) hbd hr3
    have hw3_lt := (evalMemStmt_props w R A u Dc hw1 r2 _ w2 o0 w3 o0 r3 hev_3 hw2_lt).2
    have h3_hp : w3 dvHeap = hpStart + 2 * k.val :=
      (shbFrRegRg hf3 hpk300 (by decide)).trans h2_hp
    obtain ⟨w4, r4, hev_4, hr4, hw4_lt, hv_4, hf4⟩ :=
      shbAssignAddC R A u Dc hw1 h294 dvHeap dvHeap 2 (by decide) o0 r3 hw3_lt h3_hp
        h2_w hpk2_w (shbHeadS hbd)
    have hbd := shbTailS hbd hr4
    have h4_we : w4 dvWorkE = newArcOffs :=
      (hf4 dvWorkE (by decide) (by decide)).trans ((shbFrRegRg hf3 hpk300 (by decide)).trans
        ((hf2 dvWorkE (by decide) (by decide)).trans
          ((hf1 dvWorkE (by decide) (by decide)).trans h0_we)))
    have h4_t1 : w4 dvTmp1 = eIdxFn k :=
      (hf4 dvTmp1 (by decide) (by decide)).trans
        ((shbFrRegRg hf3 hpk300 (by decide)).trans h2_t1)
    have h4_a1 : w4 dvAcc1 = initOff + finPrefixTake widthFn k.val :=
      (hf4 dvAcc1 (by decide) (by decide)).trans
        ((shbFrRegRg hf3 hpk300 (by decide)).trans h2_a1)
    obtain ⟨w5, r5, hev_5, hr5, hw5_lt, hv_5, hf5⟩ :=
      shbStore R A u Dc hw1 (eAdd (eAdd (eV dvWorkE) (eMul (eC 2) (eV dvTmp1))) (eC sideOff))
        (eV dvAcc1) (66 * w + 294) o0 r4 hw4_lt (by simp [HExpr.depth]) (by decide)
        ⟨⟨shbVIn h294 (by decide), ⟨trivial, shbVIn h294 (by decide)⟩⟩, trivial⟩
        (shbVIn h294 (by decide)) ⟨⟨trivial, ⟨trivial, trivial⟩⟩, trivial⟩ trivial
        (shbEvAddMulC h4_we h4_t1 h2_w hsOff_w hk_eh (lt_trans hnk_hp hhp_w))
        (shbEvVar h4_a1) (shbBFVSStoreCost w sideOff) (shbHeadS hbd)
    have hbd := shbTailS hbd hr5
    have h5_a1 : w5 dvAcc1 = initOff + finPrefixTake widthFn k.val :=
      (shbFrReg hf5 hnk300 (by decide)).trans h4_a1
    have h5_t2 : w5 dvTmp2 = widthFn k :=
      (shbFrReg hf5 hnk300 (by decide)).trans ((hf4 dvTmp2 (by decide) (by decide)).trans
        ((shbFrRegRg hf3 hpk300 (by decide)).trans hv_2))
    obtain ⟨w6, r6, hev_6, hr6, _, hv_6, hf6⟩ :=
      shbAssignAddV R A u Dc hw1 h294 dvAcc1 dvAcc1 dvTmp2 (by decide) (by decide)
        o0 r5 hw5_lt h5_a1 h5_t2 (shbPrefStepLt hn_pos hn_le rfl hSum_w) (shbHeadL hbd)
    have hdone := shbTailL hbd hr6
    have hev_b : evalMemStmt w R A u Dc body w0 o0 r0 = some (w6, o0, r6) := by
      dsimp only [body, mSeqList]
      exact hMemStmt_seq_eq hw1 hw0 hev_1 (hMemStmt_seq_eq hw1 hw1_lt hev_2
        (hMemStmt_seq_eq hw1 hw2_lt hev_3 (hMemStmt_seq_eq hw1 hw3_lt hev_4
          (hMemStmt_seq_eq hw1 hw4_lt hev_5 hev_6))))
    have hfr06 : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvHeap, dvAcc1] →
        x ≠ newArcOffs + 2 * eIdxFn k + sideOff →
        (x < hpStart + 2 * k.val ∨ hpStart + 2 * k.val + 2 ≤ x) → w6 x = w0 x :=
      fun x hx hn hne hrg =>
        (hf6 x hx (shbNeOfNotMem (by decide) hn)).trans
          ((hf5 x hx hne).trans
            ((hf4 x hx (shbNeOfNotMem (by decide) hn)).trans
              ((hf3 x hx hrg).trans
                ((hf2 x hx (shbNeOfNotMem (by decide) hn)).trans
                  (hf1 x hx (shbNeOfNotMem (by decide) hn))))))
    have h6_i : w6 dvI = w0 dvI :=
      hfr06 dvI (by decide) (by decide) (shbNe300 (by decide) hnk300)
        (Or.inl (shbLt300 (by decide) hpk300))
    have h6_b : w6 dvIBnd = w0 dvIBnd :=
      hfr06 dvIBnd (by decide) (by decide) (shbNe300 (by decide) hnk300)
        (Or.inl (shbLt300 (by decide) hpk300))
    have h6_hp : w6 dvHeap = hpStart + 2 * (k.val + 1) :=
      (hf6 dvHeap (by decide) (by decide)).trans
        ((shbFrReg hf5 hnk300 (by decide)).trans (hv_4.trans (shbMulStep _ _ _)))
    have hsub1 : deg - (n - 1) = k.val + 1 := shbSubPred hn_pos hn_le
    refine ⟨w6, o0, r6, hev_b, hdone, h6_i, h6_b, shbSubPredLe hn_le,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by decide), h6_b, hb]
    · rw [Function.update_self, h0_i, hsub1]
    · rw [Function.update_of_ne (by decide), h6_hp, hsub1]
    · rw [Function.update_of_ne (by decide), hv_6]
      exact shbPrefStepEq hn_pos hn_le rfl
    · intro k' hk'
      rw [hsub1] at hk'
      by_cases hlt : k'.val < k.val
      · have hu : ∀ m < 2, Function.update w6 dvI (w0 dvI + 1)
            (hpStart + 2 * k'.val + m) = w0 (hpStart + 2 * k'.val + m) := fun m hm =>
          have hx : 300 ≤ hpStart + 2 * k'.val + m := shbGeAdd2 h32_hp _ m
          have hgt : newArcOffs + 2 * eIdxFn k + sideOff < hpStart + 2 * k'.val + m :=
            lt_of_lt_of_le hnk_hp (shbGeAdd2 le_rfl _ m)
          (shbUpdHi (by decide) hx).trans
            (hfr06 _ (shbGe32 hx) (shbNotMem300 shbBFVSBody_lt300 hx)
              (Nat.ne_of_gt hgt) (Or.inl (shbStridePrev hlt hm)))
        exact ⟨(hu 0 (by decide)).trans (hrow k' hlt).1, (hu 1 (by decide)).trans (hrow k' hlt).2⟩
      · have heq : k' = k := Fin.ext (shbEqOfLtSucc hk' hlt)
        subst heq
        have hu : ∀ m, Function.update w6 dvI (w0 dvI + 1)
            (hpStart + 2 * k.val + m) = w3 (hpStart + 2 * k.val + m) := fun m =>
          have hx : 300 ≤ hpStart + 2 * k.val + m := shbGeAdd hpk300 m
          have hgt : newArcOffs + 2 * eIdxFn k + sideOff < hpStart + 2 * k.val + m :=
            lt_of_lt_of_le hnk_hp (shbGeAdd2 le_rfl _ m)
          (shbUpdHi (by decide) hx).trans
            ((shbFrHeap hf6 (by decide) hx).trans
              ((hf5 _ (shbGe32 hx) (Nat.ne_of_gt hgt)).trans (shbFrHeap hf4 (by decide) hx)))
        exact ⟨(hu 0).trans hw3_0, (hu 1).trans hw3_1⟩
    · intro k' hk'
      rw [hsub1] at hk'
      have hx : 300 ≤ newArcOffs + 2 * eIdxFn k' + sideOff := shbGeAdd2 h32_nao _ _
      rw [shbUpdHi (by decide) hx]
      by_cases hlt : k'.val < k.val
      · have he_ne : eIdxFn k' ≠ eIdxFn k := fun h => by
          rw [hInj h] at hlt; exact lt_irrefl _ hlt
        have hlt_pk : newArcOffs + 2 * eIdxFn k' + sideOff < hpStart + 2 * k.val :=
          lt_of_lt_of_le (shbStrideLt (hEBd k') hsOff_lt hNao_disj) (Nat.le_add_right _ _)
        exact (hfr06 _ (shbGe32 hx) (shbNotMem300 shbBFVSBody_lt300 hx)
          (shbTwoSideNe he_ne) (Or.inl hlt_pk)).trans (hnao k' hlt)
      · have heq : k' = k := Fin.ext (shbEqOfLtSucc hk' hlt)
        subst heq
        exact (shbFrHeap hf6 (by decide) hx).trans hv_5
    · intro x hx hn r1 r2
      rw [hsub1] at r2
      obtain ⟨hrg1, hrg2⟩ := shbRgStride r2
      rw [Function.update_of_ne (shbNeOfNotMem (by decide) hn)]
      exact (hfr06 x hx (shbSubMem shbBFVSBody_sub_loop hn)
        (shbRgNe (shbGeAdd2 le_rfl _ _) hnk_hi r1) hrg1).trans (hk1 x hx hn r1 hrg2)
    · intro x hx1 hx2 hne
      rw [hsub1] at hne
      have hx : 300 ≤ x := le_trans h32_nao hx1
      rw [shbUpdHi (by decide) hx]
      exact (hfr06 x (shbGe32 hx) (shbNotMem300 shbBFVSBody_lt300 hx)
        (hne k (Nat.lt_succ_self _))
        (Or.inl (lt_of_lt_of_le hx2 (shbGeAdd hNao_disj _)))).trans
        (hk2 x hx1 hx2 fun k' hk' => hne k' (Nat.lt_succ_of_lt hk'))
  have hfc := shbFor0ECost w dE deg (buildFGVertSlotsStepCost w) (shbBFVS174 w)
  obtain ⟨wmF, omF, remF, hevF, hremF, hInvF⟩ :=
    evalMemStmt_hForRange_run (u := u) hw1 dvI dvIBnd
      (shbVIn h294 (by decide)) (shbVIn h294 (by decide)) (by decide)
      (eC 0) dE body (buildFGVertSlotsStepCost w - 174)
      (by decide) hdD trivial hdV wm2 om rem2 0 deg hwm2_lt trivial
      (evalHExpr_const (Nat.two_pow_pos w)) hdL2 (Nat.zero_le _) (shbHalfLt hw1 hDeg_half)
      Inv hfr_inv hinit hlo hstep (shbHeadLEq hfc hbo)
  have homF : omF = om := evalMemStmt_hForRange_om_eq hw1
    (MemStmt.noStoreOut_mSeqList _ fun s hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hAssign_noStoreOut _ _
      · exact hAssign_noStoreOut _ _
      · exact hStorePair_noStoreOut _ _ _
      · exact hAssign_noStoreOut _ _
      · exact hStore_noStoreOut _ _
      · exact hAssign_noStoreOut _ _) hevF
  subst homF
  rcases hInvF with ⟨_, _, _, hF_hp, hF_a1, hF_row, hF_nao, hF_k1, hF_k2⟩
  rw [Nat.sub_zero] at hF_hp hF_a1 hF_row hF_nao hF_k1 hF_k2
  rw [finPrefixTake_full] at hF_a1
  exact ⟨wmF, remF, hMemStmt_seq_eq hw1 hwm hev1 (hMemStmt_seq_eq hw1 hwm1_lt hev2 hevF),
    shbTailLEq hfc hbo hremF, hF_hp, hF_a1, fun k => hF_row k k.isLt, fun k => hF_nao k k.isLt,
    fun x hx hn r1 r2 => (hF_k1 x hx (shbSubMem shbBFVSLoop_sub hn) r1 r2).trans
      (hfr02 x hx (shbSubMem shbBFVS02_sub hn)),
    fun x hx1 hx2 hne =>
      have hx : 300 ≤ x := le_trans h32_nao hx1
      (hF_k2 x hx1 hx2 fun k _ => hne k).trans
        (hfr02 x (shbGe32 hx) (shbNotMem300 shbBFVS02_lt300 hx))⟩

def hBuildFGFromListsBody : MemStmt :=
  mSeqList
    [ hAssign dvTmp5 (eAdd (eV dvWorkG) (eMul (eC 5) (eV dvV))),
      hAssign dvTmp6 (eLoad (eAdd (eAdd (eV dvWorkA) (eMul (eC 2) (eV dvV))) (eC 1))),
      hAssign dvTmp7 (eLoad (eAdd (eAdd (eV dvWorkB) (eMul (eC 2) (eV dvV))) (eC 1))),
      hAssign dvWorkH (eV dvHeap),
      hBuildFGVertSlotsSide
        (eLoad (eAdd (eV dvWorkA) (eMul (eC 2) (eV dvV)))) (eV dvTmp6) (eC 0) 0,
      hAssign dvAux0 (eV dvHeap),
      hBuildFGVertSlotsSide
        (eLoad (eAdd (eV dvWorkB) (eMul (eC 2) (eV dvV)))) (eV dvTmp7) (eV dvAcc1) 1,
      hStore (eV dvTmp5) (eV dvTmp6),
      hStore (eAdd (eV dvTmp5) (eC 1)) (eV dvTmp7),
      hStore (eAdd (eV dvTmp5) (eC 2)) (eV dvAcc1),
      hStore (eAdd (eV dvTmp5) (eC 3)) (eV dvWorkH),
      hStore (eAdd (eV dvTmp5) (eC 4)) (eV dvAux0),
      hStore (eAdd (eV dvWorkD) (eV dvV)) (eV dvAcc1) ]

def hBuildFGFromLists : MemStmt :=
  mSeqList
    [ hAssign dvTmpFg (eV dvHeap),
      hAssign dvWorkG (eAdd (eV dvHeap) (eC 4)),
      hAssign dvWorkF (eAdd (eV dvWorkG) (eMul (eC 5) (eV dvP2))),
      hAssign dvWorkD (eAdd (eV dvWorkF) (eMul (eC 3) (eV dvTmpD))),
      hAssign dvWorkE (eAdd (eV dvWorkD) (eV dvP2)),
      hAssign dvHeap (eAdd (eV dvWorkE) (eMul (eC 2) (eV dvTmpD))),
      hStore (eV dvTmpFg) (eV dvP2),
      hStore (eAdd (eV dvTmpFg) (eC 1)) (eV dvTmpD),
      hStore (eAdd (eV dvTmpFg) (eC 2)) (eV dvWorkG),
      hStore (eAdd (eV dvTmpFg) (eC 3)) (eV dvWorkF),
      hCopyWordRange (eV dvWorkC) (eV dvWorkF) (eMul (eC 3) (eV dvTmpD)),
      hForRange dvV dvVBnd (eC 0) (eV dvP2) hBuildFGFromListsBody ]

lemma hBuildFGFromLists_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w) :
    hBuildFGFromLists.AllSlotsLt (2 ^ w) := by
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hAssign_allSlotsLt w dvTmpFg _ (shbSLt h294 (by decide)) h32 (by decide)
      (shbVIn h294 (by decide))
  · exact hAssign_allSlotsLt w dvWorkG _ (shbSLt h294 (by decide)) h32 (by decide)
      ⟨shbVIn h294 (by decide), trivial⟩
  · exact hAssign_allSlotsLt w dvWorkF _ (shbSLt h294 (by decide)) h32 (by decide)
      ⟨shbVIn h294 (by decide), ⟨trivial, shbVIn h294 (by decide)⟩⟩
  · exact hAssign_allSlotsLt w dvWorkD _ (shbSLt h294 (by decide)) h32 (by decide)
      ⟨shbVIn h294 (by decide), ⟨trivial, shbVIn h294 (by decide)⟩⟩
  · exact hAssign_allSlotsLt w dvWorkE _ (shbSLt h294 (by decide)) h32 (by decide)
      ⟨shbVIn h294 (by decide), shbVIn h294 (by decide)⟩
  · exact hAssign_allSlotsLt w dvHeap _ (shbSLt h294 (by decide)) h32 (by decide)
      ⟨shbVIn h294 (by decide), ⟨trivial, shbVIn h294 (by decide)⟩⟩
  · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide)
      (shbVIn h294 (by decide)) (shbVIn h294 (by decide))
  · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide)
      ⟨shbVIn h294 (by decide), trivial⟩ (shbVIn h294 (by decide))
  · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide)
      ⟨shbVIn h294 (by decide), trivial⟩ (shbVIn h294 (by decide))
  · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide)
      ⟨shbVIn h294 (by decide), trivial⟩ (shbVIn h294 (by decide))
  · exact hCopyWordRange_allSlotsLt w _ _ _ h32 h294 (by decide) (by decide) (by decide)
      (shbVIn h294 (by decide)) (shbVIn h294 (by decide)) ⟨trivial, shbVIn h294 (by decide)⟩
  · refine hForRange_allSlotsLt w dvV dvVBnd _ _ _ h32
      (shbVIn h294 (by decide)) (shbSLt h294 (by decide))
      (by decide) (by decide) trivial (shbVIn h294 (by decide)) ?_
    refine hAllSlotsLt_mSeqList _ fun t ht => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hAssign_allSlotsLt w dvTmp5 _ (shbSLt h294 (by decide)) h32 (by decide)
        ⟨shbVIn h294 (by decide), ⟨trivial, shbVIn h294 (by decide)⟩⟩
    · exact hAssign_allSlotsLt w dvTmp6 _ (shbSLt h294 (by decide)) h32 (by decide)
        ⟨⟨shbVIn h294 (by decide), ⟨trivial, shbVIn h294 (by decide)⟩⟩, trivial⟩
    · exact hAssign_allSlotsLt w dvTmp7 _ (shbSLt h294 (by decide)) h32 (by decide)
        ⟨⟨shbVIn h294 (by decide), ⟨trivial, shbVIn h294 (by decide)⟩⟩, trivial⟩
    · exact hAssign_allSlotsLt w dvWorkH _ (shbSLt h294 (by decide)) h32 (by decide)
        (shbVIn h294 (by decide))
    · exact hBuildFGVertSlotsSide_allSlotsLt w _ _ _ 0 h32 h294 (by decide) (by decide)
        (by decide) ⟨shbVIn h294 (by decide), ⟨trivial, shbVIn h294 (by decide)⟩⟩
        (shbVIn h294 (by decide)) trivial
    · exact hAssign_allSlotsLt w dvAux0 _ (shbSLt h294 (by decide)) h32 (by decide)
        (shbVIn h294 (by decide))
    · exact hBuildFGVertSlotsSide_allSlotsLt w _ _ _ 1 h32 h294 (by decide) (by decide)
        (by decide) ⟨shbVIn h294 (by decide), ⟨trivial, shbVIn h294 (by decide)⟩⟩
        (shbVIn h294 (by decide)) (shbVIn h294 (by decide))
    · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide)
        (shbVIn h294 (by decide)) (shbVIn h294 (by decide))
    · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide)
        ⟨shbVIn h294 (by decide), trivial⟩ (shbVIn h294 (by decide))
    · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide)
        ⟨shbVIn h294 (by decide), trivial⟩ (shbVIn h294 (by decide))
    · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide)
        ⟨shbVIn h294 (by decide), trivial⟩ (shbVIn h294 (by decide))
    · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide)
        ⟨shbVIn h294 (by decide), trivial⟩ (shbVIn h294 (by decide))
    · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide)
        ⟨shbVIn h294 (by decide), shbVIn h294 (by decide)⟩ (shbVIn h294 (by decide))

lemma hBuildFGFromLists_maxConst {Bnd : ℕ} (h6 : 6 ≤ Bnd) :
    hBuildFGFromLists.maxConst < Bnd := by
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [hAssign_maxConst, HExpr.maxConst]; omega
  · simp [hAssign_maxConst, HExpr.maxConst]; omega
  · simp [hAssign_maxConst, HExpr.maxConst]; omega
  · simp [hAssign_maxConst, HExpr.maxConst]; omega
  · simp [hAssign_maxConst, HExpr.maxConst]; omega
  · simp [hAssign_maxConst, HExpr.maxConst]; omega
  · simp [hStore_maxConst, HExpr.maxConst]; omega
  · simp [hStore_maxConst, HExpr.maxConst]; omega
  · simp [hStore_maxConst, HExpr.maxConst]; omega
  · simp [hStore_maxConst, HExpr.maxConst]; omega
  · exact hCopyWordRange_maxConst (by omega) (by simp [HExpr.maxConst]; omega)
      (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
  · rw [hForRange_maxConst]
    refine max_lt (by simp [HExpr.maxConst]; omega)
      (max_lt (by simp [HExpr.maxConst]; omega) (max_lt (by omega) ?_))
    refine mSeqList_maxConst_lt _ (by omega) fun t ht => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [hAssign_maxConst, HExpr.maxConst]; omega
    · simp [hAssign_maxConst, HExpr.maxConst]; omega
    · simp [hAssign_maxConst, HExpr.maxConst]; omega
    · simp [hAssign_maxConst, HExpr.maxConst]; omega
    · exact hBuildFGVertSlotsSide_maxConst (by omega) (by omega)
        (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
        (by simp [HExpr.maxConst]; omega)
    · simp [hAssign_maxConst, HExpr.maxConst]; omega
    · exact hBuildFGVertSlotsSide_maxConst (by omega) (by omega)
        (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
        (by simp [HExpr.maxConst]; omega)
    · simp [hStore_maxConst, HExpr.maxConst]; omega
    · simp [hStore_maxConst, HExpr.maxConst]; omega
    · simp [hStore_maxConst, HExpr.maxConst]; omega
    · simp [hStore_maxConst, HExpr.maxConst]; omega
    · simp [hStore_maxConst, HExpr.maxConst]; omega
    · simp [hStore_maxConst, HExpr.maxConst]; omega

private lemma shbBuildFGBody_noStoreOut : hBuildFGFromListsBody.NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun t ht => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hBuildFGVertSlotsSide_noStoreOut _ _ _ _
  · exact hAssign_noStoreOut _ _
  · exact hBuildFGVertSlotsSide_noStoreOut _ _ _ _
  · exact hStore_noStoreOut _ _
  · exact hStore_noStoreOut _ _
  · exact hStore_noStoreOut _ _
  · exact hStore_noStoreOut _ _
  · exact hStore_noStoreOut _ _
  · exact hStore_noStoreOut _ _

lemma hBuildFGFromLists_noStoreOut : hBuildFGFromLists.NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hStore_noStoreOut _ _
  · exact hStore_noStoreOut _ _
  · exact hStore_noStoreOut _ _
  · exact hStore_noStoreOut _ _
  · exact hCopyWordRange_noStoreOut _ _ _
  · exact hForRange_noStoreOut _ _ _ _ shbBuildFGBody_noStoreOut

def buildFGFromListsVertCost (maxDeg w : ℕ) : ℕ :=
  2200 + 800 * w + 2 * maxDeg * buildFGVertSlotsStepCost w

def buildFGFromListsCost (numW numA' maxDeg w : ℕ) : ℕ :=
  2000 + 300 * w + 3 * numA' * copyWordStepCost +
    numW * buildFGFromListsVertCost maxDeg w

def buildFGFromListsClobs : List ℕ :=
  [dvTmpFg, dvWorkG, dvWorkF, dvWorkD, dvWorkE, dvHeap, dvV, dvVBnd, dvTmp5, dvTmp6, dvTmp7,
    dvWorkH, dvAux0] ++ copyWordRangeClobs ++ buildFGVertSlotsClobs

private def shbBFGProClobs : List ℕ :=
  [dvTmpFg, dvWorkG, dvWorkF, dvWorkD, dvWorkE, dvHeap] ++ copyWordRangeClobs

private def shbBFGBodyClobs : List ℕ :=
  [dvTmp5, dvTmp6, dvTmp7, dvWorkH, dvAux0] ++ buildFGVertSlotsClobs

private def shbBFGLoopClobs : List ℕ :=
  dvV :: dvVBnd :: shbBFGBodyClobs

private lemma shbBFG06_lt300 :
    ∀ x ∈ [dvTmpFg, dvWorkG, dvWorkF, dvWorkD, dvWorkE, dvHeap], x < 300 := by decide
private lemma shbCWR_lt300 : ∀ x ∈ copyWordRangeClobs, x < 300 := by decide
private lemma shbBFGPro_lt300 : ∀ x ∈ shbBFGProClobs, x < 300 := by decide
private lemma shbBFG04_lt300 : ∀ x ∈ [dvTmp5, dvTmp6, dvTmp7, dvWorkH], x < 300 := by decide
private lemma shbBFGBody_lt300 : ∀ x ∈ shbBFGBodyClobs, x < 300 := by decide
private lemma shbBFGLoop_lt300 : ∀ x ∈ shbBFGLoopClobs, x < 300 := by decide
private lemma shbBFG06_sub_pro :
    ∀ x ∈ [dvTmpFg, dvWorkG, dvWorkF, dvWorkD, dvWorkE, dvHeap], x ∈ shbBFGProClobs := by decide
private lemma shbCWR_sub_pro : ∀ x ∈ copyWordRangeClobs, x ∈ shbBFGProClobs := by decide
private lemma shbBFG04_sub_body :
    ∀ x ∈ [dvTmp5, dvTmp6, dvTmp7, dvWorkH], x ∈ shbBFGBodyClobs := by decide
private lemma shbBFVS_sub_bfgBody :
    ∀ x ∈ buildFGVertSlotsClobs, x ∈ shbBFGBodyClobs := by decide
private lemma shbBFGBody_sub_loop : ∀ x ∈ shbBFGBodyClobs, x ∈ shbBFGLoopClobs := by decide
private lemma shbBFGLoop_sub_all : ∀ x ∈ shbBFGLoopClobs, x ∈ buildFGFromListsClobs := by decide
private lemma shbBFGPro_sub_all : ∀ x ∈ shbBFGProClobs, x ∈ buildFGFromListsClobs := by decide

private lemma shbBFGCopyCost (w E : ℕ) :
    250 + hExprCost w (eV dvWorkC) + hExprCost w (eV dvWorkF) +
      hExprCost w (eMul (eC 3) (eV dvTmpD)) + E = 66 * w + 412 + E := by
  dsimp only [hExprCost]; omega

private lemma shbBFGProSum (w E : ℕ) :
    48 + (108 + ((66 * w + 204) + ((66 * w + 204) + (114 + ((66 * w + 204) +
      (78 + (138 + (138 + (138 + (66 * w + 412 + E)))))))))) ≤
      264 * w + 1786 + E := by omega

private lemma shbBFGSide0Cost (w E : ℕ) :
    400 + hExprCost w (eLoad (eAdd (eV dvWorkA) (eMul (eC 2) (eV dvV)))) +
      hExprCost w (eC 0) + hExprCost w (eV dvTmp6) + E = 66 * w + 652 + E := by
  dsimp only [hExprCost]; omega

private lemma shbBFGSide1Cost (w E : ℕ) :
    400 + hExprCost w (eLoad (eAdd (eV dvWorkB) (eMul (eC 2) (eV dvV)))) +
      hExprCost w (eV dvAcc1) + hExprCost w (eV dvTmp7) + E = 66 * w + 658 + E := by
  dsimp only [hExprCost]; omega

private lemma shbBFGRowSum : 78 + (138 + (138 + (138 + (138 + 144)))) ≤ 774 := by decide

private lemma shbBFGBodySum {w od id maxDeg : ℕ} (hw : 9 ≤ w)
    (ho : od ≤ maxDeg) (hi : id ≤ maxDeg) :
    (66 * w + 204) + ((66 * w + 294) + ((66 * w + 294) + (48 +
      ((66 * w + 652 + od * buildFGVertSlotsStepCost w) + (48 +
        ((66 * w + 658 + id * buildFGVertSlotsStepCost w) + 774)))))) ≤
      buildFGFromListsVertCost maxDeg w - 174 := by
  have h1 := Nat.mul_le_mul_right (buildFGVertSlotsStepCost w) ho
  have h2 := Nat.mul_le_mul_right (buildFGVertSlotsStepCost w) hi
  dsimp only [buildFGFromListsVertCost]
  rw [two_mul, add_mul]
  omega

private lemma shbBFGOuterSum (w numW numA' maxDeg : ℕ) :
    (264 * w + 1786 + 3 * numA' * copyWordStepCost) +
      (126 + numW * buildFGFromListsVertCost maxDeg w) ≤
      buildFGFromListsCost numW numA' maxDeg w := by
  dsimp only [buildFGFromListsCost]; omega

private lemma shbBFG174 (maxDeg w : ℕ) : 174 ≤ buildFGFromListsVertCost maxDeg w := by
  dsimp only [buildFGFromListsVertCost]; omega

private lemma shbBFGHeapBnds {hpCur od id hi : ℕ} (h : hpCur + 2 * (od + id) < hi) :
    hpCur + 2 * od < hi ∧ hpCur + 2 * od + 2 * id < hi ∧
    hpCur + 2 * od ≤ hpCur + 2 * (od + id) ∧
    hpCur + 2 * od + 2 * id ≤ hpCur + 2 * (od + id) := by omega

private lemma shbBFGLayout {hpInit numW numA' hi : ℕ}
    (h : hpInit + 4 + 5 * numW + 3 * numA' + numW + 2 * numA' < hi) :
    hpInit + 4 < hi ∧ hpInit + 4 + 5 * numW < hi ∧
    hpInit + 4 + 5 * numW + 3 * numA' < hi ∧
    hpInit + 4 + 5 * numW + 3 * numA' + numW < hi ∧
    3 * numA' < hi := by omega

private lemma shbBFGWriteRow {w R A u : ℕ} {Dc : ℕ → ℕ} (hw1 : 1 ≤ w) (h294 : 294 ≤ 2 ^ w)
    (m7 o0 : ℕ → ℕ) (rm7 : ℕ) (hm7_lt : ∀ a, m7 a < 2 ^ w)
    (row nBitsP kVal od id nb outP inP : ℕ)
    (hrow300 : 300 ≤ row) (hrow_nb : row + 5 ≤ nBitsP) (hnb_w : nBitsP + kVal < 2 ^ w)
    (ht5 : m7 dvTmp5 = row) (ht6 : m7 dvTmp6 = od) (ht7 : m7 dvTmp7 = id)
    (ha1 : m7 dvAcc1 = nb) (hwh : m7 dvWorkH = outP) (ha0 : m7 dvAux0 = inP)
    (hwd : m7 dvWorkD = nBitsP) (hv : m7 dvV = kVal) (hrem : 774 ≤ rm7) :
    ∃ m13 rm13,
      evalMemStmt w R A u Dc (mSeqList
        [ hStore (eV dvTmp5) (eV dvTmp6),
          hStore (eAdd (eV dvTmp5) (eC 1)) (eV dvTmp7),
          hStore (eAdd (eV dvTmp5) (eC 2)) (eV dvAcc1),
          hStore (eAdd (eV dvTmp5) (eC 3)) (eV dvWorkH),
          hStore (eAdd (eV dvTmp5) (eC 4)) (eV dvAux0),
          hStore (eAdd (eV dvWorkD) (eV dvV)) (eV dvAcc1) ]) m7 o0 rm7 = some (m13, o0, rm13) ∧
      rm7 - 774 ≤ rm13 ∧
      m13 row = od ∧ m13 (row + 1) = id ∧ m13 (row + 2) = nb ∧
      m13 (row + 3) = outP ∧ m13 (row + 4) = inP ∧ m13 (nBitsP + kVal) = nb ∧
      (∀ a, 32 ≤ a → (a < row ∨ row + 5 ≤ a) → a ≠ nBitsP + kVal → m13 a = m7 a) := by
  have hrow5_w : row + 5 < 2 ^ w := lt_of_le_of_lt hrow_nb (shbLtOfAddLt hnb_w)
  have hrow32 : 32 ≤ row := shbGe32 hrow300
  have hrk : ∀ d, 32 ≤ row + d := shbGeAdd hrow32
  have hbd := shbRemInit shbBFGRowSum hrem
  obtain ⟨m8, rm8, ev8, hr8, hm8_lt, hm8_0, hf8⟩ :=
    shbStoreVV R A u Dc hw1 h294 dvTmp5 dvTmp6 (by decide) (by decide)
      o0 rm7 hm7_lt ht5 ht6 (shbHeadS hbd)
  have hbd := shbTailS hbd hr8
  have h8_r : ∀ {s}, 32 ≤ s ∧ s < 300 → m8 s = m7 s := fun hs => shbFrReg hf8 hrow300 hs
  obtain ⟨m9, rm9, ev9, hr9, hm9_lt, hm9_1, hf9⟩ :=
    shbStoreAddCV R A u Dc hw1 h294 dvTmp5 1 dvTmp7 (by decide) (by decide)
      o0 rm8 hm8_lt ((h8_r (by decide)).trans ht5) (shbSLt h294 (by decide))
      (shbAddLt hrow5_w (by decide)) ((h8_r (by decide)).trans ht7) (shbHeadS hbd)
  have hbd := shbTailS hbd hr9
  have h9_r : ∀ {s}, 32 ≤ s ∧ s < 300 → m9 s = m7 s :=
    fun hs => (shbFrReg hf9 (shbGeAdd hrow300 1) hs).trans (h8_r hs)
  obtain ⟨m10, rm10, ev10, hr10, hm10_lt, hm10_2, hf10⟩ :=
    shbStoreAddCV R A u Dc hw1 h294 dvTmp5 2 dvAcc1 (by decide) (by decide)
      o0 rm9 hm9_lt ((h9_r (by decide)).trans ht5) (shbSLt h294 (by decide))
      (shbAddLt hrow5_w (by decide)) ((h9_r (by decide)).trans ha1) (shbHeadS hbd)
  have hbd := shbTailS hbd hr10
  have h10_r : ∀ {s}, 32 ≤ s ∧ s < 300 → m10 s = m7 s :=
    fun hs => (shbFrReg hf10 (shbGeAdd hrow300 2) hs).trans (h9_r hs)
  obtain ⟨m11, rm11, ev11, hr11, hm11_lt, hm11_3, hf11⟩ :=
    shbStoreAddCV R A u Dc hw1 h294 dvTmp5 3 dvWorkH (by decide) (by decide)
      o0 rm10 hm10_lt ((h10_r (by decide)).trans ht5) (shbSLt h294 (by decide))
      (shbAddLt hrow5_w (by decide)) ((h10_r (by decide)).trans hwh) (shbHeadS hbd)
  have hbd := shbTailS hbd hr11
  have h11_r : ∀ {s}, 32 ≤ s ∧ s < 300 → m11 s = m7 s :=
    fun hs => (shbFrReg hf11 (shbGeAdd hrow300 3) hs).trans (h10_r hs)
  obtain ⟨m12, rm12, ev12, hr12, hm12_lt, hm12_4, hf12⟩ :=
    shbStoreAddCV R A u Dc hw1 h294 dvTmp5 4 dvAux0 (by decide) (by decide)
      o0 rm11 hm11_lt ((h11_r (by decide)).trans ht5) (shbSLt h294 (by decide))
      (shbAddLt hrow5_w (by decide)) ((h11_r (by decide)).trans ha0) (shbHeadS hbd)
  have hbd := shbTailS hbd hr12
  have h12_r : ∀ {s}, 32 ≤ s ∧ s < 300 → m12 s = m7 s :=
    fun hs => (shbFrReg hf12 (shbGeAdd hrow300 4) hs).trans (h11_r hs)
  obtain ⟨m13, rm13, ev13, hr13, _, hm13_nb, hf13⟩ :=
    shbStoreAddVV R A u Dc hw1 h294 dvWorkD dvV dvAcc1 (by decide) (by decide) (by decide)
      o0 rm12 hm12_lt ((h12_r (by decide)).trans hwd) ((h12_r (by decide)).trans hv)
      hnb_w ((h12_r (by decide)).trans ha1) (shbHeadL hbd)
  have hne_nb : ∀ d < 5, row + d ≠ nBitsP + kVal := fun _ hd =>
    Nat.ne_of_lt (shbAddLtOfLe (shbGeAdd hrow_nb kVal) hd)
  refine ⟨m13, rm13, ?_, shbTailL hbd hr13,
    (hf13 row hrow32 (hne_nb 0 (by decide))).trans
      ((hf12 row hrow32 (shbAddNe0 (by decide))).trans
        ((hf11 row hrow32 (shbAddNe0 (by decide))).trans
          ((hf10 row hrow32 (shbAddNe0 (by decide))).trans
            ((hf9 row hrow32 (shbAddNe0 (by decide))).trans hm8_0)))),
    (hf13 _ (hrk 1) (hne_nb 1 (by decide))).trans
      ((hf12 _ (hrk 1) (shbAddNe (by decide))).trans
        ((hf11 _ (hrk 1) (shbAddNe (by decide))).trans
          ((hf10 _ (hrk 1) (shbAddNe (by decide))).trans hm9_1))),
    (hf13 _ (hrk 2) (hne_nb 2 (by decide))).trans
      ((hf12 _ (hrk 2) (shbAddNe (by decide))).trans
        ((hf11 _ (hrk 2) (shbAddNe (by decide))).trans hm10_2)),
    (hf13 _ (hrk 3) (hne_nb 3 (by decide))).trans
      ((hf12 _ (hrk 3) (shbAddNe (by decide))).trans hm11_3),
    (hf13 _ (hrk 4) (hne_nb 4 (by decide))).trans hm12_4,
    hm13_nb,
    fun a ha hrg hne =>
      let ⟨n4, g4⟩ := shbRgStep hrg
      let ⟨n3, g3⟩ := shbRgStep g4
      let ⟨n2, g2⟩ := shbRgStep g3
      let ⟨n1, g1⟩ := shbRgStep g2
      (hf13 a ha hne).trans ((hf12 a ha n4).trans ((hf11 a ha n3).trans
        ((hf10 a ha n2).trans ((hf9 a ha n1).trans (hf8 a ha (shbRgStep0 g1))))))⟩
  dsimp only [mSeqList]
  exact hMemStmt_seq_eq hw1 hm7_lt ev8 (hMemStmt_seq_eq hw1 hm8_lt ev9
    (hMemStmt_seq_eq hw1 hm9_lt ev10 (hMemStmt_seq_eq hw1 hm10_lt ev11
      (hMemStmt_seq_eq hw1 hm11_lt ev12 ev13))))

private lemma shbBuildFGPrologue {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (wm om : ℕ → ℕ) (rem : ℕ) (hwm : ∀ a, wm a < 2 ^ w)
    (numW numA' arcInPtr hpInit : ℕ)
    (h300_init : 300 ≤ hpInit) (h32_ai : 300 ≤ arcInPtr) (haiEnd : arcInPtr + 3 * numA' ≤ hpInit)
    (hNumW_half : numW < 2 ^ (w - 1)) (hNumA_half : 3 * numA' < 2 ^ (w - 1))
    (hhpL0_w : hpInit + 4 + 5 * numW + 3 * numA' + numW + 2 * numA' < 2 ^ w)
    (hP2 : wm dvP2 = numW) (hTD : wm dvTmpD = numA')
    (hWC : wm dvWorkC = arcInPtr) (hHp : wm dvHeap = hpInit)
    (hrem : 264 * w + 1786 + 3 * numA' * copyWordStepCost ≤ rem) :
    let vTblP := hpInit + 4
    let aTblP := vTblP + 5 * numW
    let nBitsP := aTblP + 3 * numA'
    let naoP := nBitsP + numW
    let hpLoop0 := naoP + 2 * numA'
    ∃ w11 r11,
      (∀ wmF omF remF,
        evalMemStmt w R A u Dc
          (hForRange dvV dvVBnd (eC 0) (eV dvP2) hBuildFGFromListsBody) w11 om r11 =
            some (wmF, omF, remF) →
        evalMemStmt w R A u Dc hBuildFGFromLists wm om rem = some (wmF, omF, remF)) ∧
      rem - (264 * w + 1786 + 3 * numA' * copyWordStepCost) ≤ r11 ∧
      (∀ a, w11 a < 2 ^ w) ∧
      w11 dvTmpFg = hpInit ∧ w11 dvWorkG = vTblP ∧ w11 dvWorkF = aTblP ∧
      w11 dvWorkD = nBitsP ∧ w11 dvWorkE = naoP ∧ w11 dvHeap = hpLoop0 ∧
      w11 hpInit = numW ∧ w11 (hpInit + 1) = numA' ∧
      w11 (hpInit + 2) = vTblP ∧ w11 (hpInit + 3) = aTblP ∧
      (∀ i : Fin (3 * numA'), w11 (aTblP + i.val) = wm (arcInPtr + i.val)) ∧
      (∀ a, 32 ≤ a → a ∉ shbBFGProClobs → (a < hpInit ∨ nBitsP ≤ a) → w11 a = wm a) := by
  intro vTblP aTblP nBitsP naoP hpLoop0
  obtain ⟨hw1, _, _, hw4, h294⟩ := shbW9 hw
  obtain ⟨hvt_w, hat_w, hnb_w, hnao_w, h3a_w⟩ := shbBFGLayout hhpL0_w
  have hA_half : numA' < 2 ^ (w - 1) := shbLtOf3Mul hNumA_half
  have h1_w : 1 < 2 ^ w := shbSLt h294 (by decide)
  have h2_w : 2 < 2 ^ w := shbSLt h294 (by decide)
  have h3_w : 3 < 2 ^ w := shbSLt h294 (by decide)
  have h4_w : 4 < 2 ^ w := shbSLt h294 (by decide)
  have h5_w : 5 < 2 ^ w := shbSLt h294 (by decide)
  have hbd := shbRemInit (shbBFGProSum w (3 * numA' * copyWordStepCost)) hrem
  obtain ⟨w1, r1, hev1, hr1, hw1_lt, hv1, hf1⟩ :=
    shbAssignV R A u Dc hw1 h294 dvTmpFg dvHeap (by decide) om rem hwm hHp (shbHeadS hbd)
  have hbd := shbTailS hbd hr1
  have h1_hp : w1 dvHeap = hpInit := (hf1 dvHeap (by decide) (by decide)).trans hHp
  obtain ⟨w2, r2, hev2, hr2, hw2_lt, hv2, hf2⟩ :=
    shbAssignAddC R A u Dc hw1 h294 dvWorkG dvHeap 4 (by decide) om r1 hw1_lt h1_hp
      h4_w hvt_w (shbHeadS hbd)
  have hbd := shbTailS hbd hr2
  have h2_p2 : w2 dvP2 = numW :=
    (hf2 dvP2 (by decide) (by decide)).trans ((hf1 dvP2 (by decide) (by decide)).trans hP2)
  obtain ⟨w3, r3, hev3, hr3, hw3_lt, hv3, hf3⟩ :=
    shbAssignAddMul R A u Dc hw1 h294 dvWorkF dvWorkG 5 dvP2 (by decide) (by decide)
      om r2 hw2_lt hv2 h2_p2 h5_w hNumW_half hat_w (shbHeadS hbd)
  have hbd := shbTailS hbd hr3
  have h3_td : w3 dvTmpD = numA' :=
    (hf3 dvTmpD (by decide) (by decide)).trans ((hf2 dvTmpD (by decide) (by decide)).trans
      ((hf1 dvTmpD (by decide) (by decide)).trans hTD))
  obtain ⟨w4, r4, hev4, hr4, hw4_lt, hv4, hf4⟩ :=
    shbAssignAddMul R A u Dc hw1 h294 dvWorkD dvWorkF 3 dvTmpD (by decide) (by decide)
      om r3 hw3_lt hv3 h3_td h3_w hA_half hnb_w (shbHeadS hbd)
  have hbd := shbTailS hbd hr4
  have h4_p2 : w4 dvP2 = numW :=
    (hf4 dvP2 (by decide) (by decide)).trans ((hf3 dvP2 (by decide) (by decide)).trans h2_p2)
  obtain ⟨w5, r5, hev5, hr5, hw5_lt, hv5, hf5⟩ :=
    shbAssignAddV R A u Dc hw1 h294 dvWorkE dvWorkD dvP2 (by decide) (by decide)
      om r4 hw4_lt hv4 h4_p2 hnao_w (shbHeadS hbd)
  have hbd := shbTailS hbd hr5
  have h5_td : w5 dvTmpD = numA' :=
    (hf5 dvTmpD (by decide) (by decide)).trans ((hf4 dvTmpD (by decide) (by decide)).trans h3_td)
  obtain ⟨w6, r6, hev6, hr6, hw6_lt, hv6, hf6⟩ :=
    shbAssignAddMul R A u Dc hw1 h294 dvHeap dvWorkE 2 dvTmpD (by decide) (by decide)
      om r5 hw5_lt hv5 h5_td h2_w hA_half hhpL0_w (shbHeadS hbd)
  have hbd := shbTailS hbd hr6
  have hfr06 : ∀ a, 32 ≤ a → a ∉ [dvTmpFg, dvWorkG, dvWorkF, dvWorkD, dvWorkE, dvHeap] →
      w6 a = wm a := fun a ha hn =>
    (hf6 a ha (shbNeOfNotMem (by decide) hn)).trans
      ((hf5 a ha (shbNeOfNotMem (by decide) hn)).trans
        ((hf4 a ha (shbNeOfNotMem (by decide) hn)).trans
          ((hf3 a ha (shbNeOfNotMem (by decide) hn)).trans
            ((hf2 a ha (shbNeOfNotMem (by decide) hn)).trans
              (hf1 a ha (shbNeOfNotMem (by decide) hn))))))
  have h6_fg : w6 dvTmpFg = hpInit :=
    (hf6 dvTmpFg (by decide) (by decide)).trans ((hf5 dvTmpFg (by decide) (by decide)).trans
      ((hf4 dvTmpFg (by decide) (by decide)).trans ((hf3 dvTmpFg (by decide) (by decide)).trans
        ((hf2 dvTmpFg (by decide) (by decide)).trans hv1))))
  have h6_wg : w6 dvWorkG = vTblP :=
    (hf6 dvWorkG (by decide) (by decide)).trans ((hf5 dvWorkG (by decide) (by decide)).trans
      ((hf4 dvWorkG (by decide) (by decide)).trans
        ((hf3 dvWorkG (by decide) (by decide)).trans hv2)))
  have h6_wf : w6 dvWorkF = aTblP :=
    (hf6 dvWorkF (by decide) (by decide)).trans ((hf5 dvWorkF (by decide) (by decide)).trans
      ((hf4 dvWorkF (by decide) (by decide)).trans hv3))
  have h6_wd : w6 dvWorkD = nBitsP :=
    (hf6 dvWorkD (by decide) (by decide)).trans ((hf5 dvWorkD (by decide) (by decide)).trans hv4)
  have h6_we : w6 dvWorkE = naoP := (hf6 dvWorkE (by decide) (by decide)).trans hv5
  have h6_p2 : w6 dvP2 = numW := (hfr06 dvP2 (by decide) (by decide)).trans hP2
  have h6_td : w6 dvTmpD = numA' := (hfr06 dvTmpD (by decide) (by decide)).trans hTD
  have h6_wc : w6 dvWorkC = arcInPtr := (hfr06 dvWorkC (by decide) (by decide)).trans hWC
  obtain ⟨w7, r7, hev7, hr7, hw7_lt, hw7_0, hf7⟩ :=
    shbStoreVV R A u Dc hw1 h294 dvTmpFg dvP2 (by decide) (by decide)
      om r6 hw6_lt h6_fg h6_p2 (shbHeadS hbd)
  have hbd := shbTailS hbd hr7
  have h7_r : ∀ {s}, 32 ≤ s ∧ s < 300 → w7 s = w6 s := fun hs => shbFrReg hf7 h300_init hs
  obtain ⟨w8, r8, hev8, hr8, hw8_lt, hw8_1, hf8⟩ :=
    shbStoreAddCV R A u Dc hw1 h294 dvTmpFg 1 dvTmpD (by decide) (by decide)
      om r7 hw7_lt ((h7_r (by decide)).trans h6_fg) h1_w (shbAddLt hvt_w (by decide))
      ((h7_r (by decide)).trans h6_td) (shbHeadS hbd)
  have hbd := shbTailS hbd hr8
  have h8_r : ∀ {s}, 32 ≤ s ∧ s < 300 → w8 s = w6 s :=
    fun hs => (shbFrReg hf8 (shbGeAdd h300_init 1) hs).trans (h7_r hs)
  obtain ⟨w9, r9, hev9, hr9, hw9_lt, hw9_2, hf9⟩ :=
    shbStoreAddCV R A u Dc hw1 h294 dvTmpFg 2 dvWorkG (by decide) (by decide)
      om r8 hw8_lt ((h8_r (by decide)).trans h6_fg) h2_w (shbAddLt hvt_w (by decide))
      ((h8_r (by decide)).trans h6_wg) (shbHeadS hbd)
  have hbd := shbTailS hbd hr9
  have h9_r : ∀ {s}, 32 ≤ s ∧ s < 300 → w9 s = w6 s :=
    fun hs => (shbFrReg hf9 (shbGeAdd h300_init 2) hs).trans (h8_r hs)
  obtain ⟨w10, r10, hev10, hr10, hw10_lt, hw10_3, hf10⟩ :=
    shbStoreAddCV R A u Dc hw1 h294 dvTmpFg 3 dvWorkF (by decide) (by decide)
      om r9 hw9_lt ((h9_r (by decide)).trans h6_fg) h3_w (shbAddLt hvt_w (by decide))
      ((h9_r (by decide)).trans h6_wf) (shbHeadS hbd)
  have hbd := shbTailS hbd hr10
  have hfr610 : ∀ a, 32 ≤ a → (a < hpInit ∨ hpInit + 4 ≤ a) → w10 a = w6 a := fun a ha hrg =>
    let ⟨n3, g3⟩ := shbRgStep hrg
    let ⟨n2, g2⟩ := shbRgStep g3
    let ⟨n1, g1⟩ := shbRgStep g2
    (hf10 a ha n3).trans ((hf9 a ha n2).trans ((hf8 a ha n1).trans (hf7 a ha (shbRgStep0 g1))))
  have h10_wc : w10 dvWorkC = arcInPtr := (shbFrRegRg hfr610 h300_init (by decide)).trans h6_wc
  have h10_wf : w10 dvWorkF = aTblP := (shbFrRegRg hfr610 h300_init (by decide)).trans h6_wf
  have h10_td : w10 dvTmpD = numA' := (shbFrRegRg hfr610 h300_init (by decide)).trans h6_td
  have hinit_le_at : hpInit ≤ aTblP := shbGeAdd2 le_rfl 4 _
  have hvt_le_at : vTblP ≤ aTblP := Nat.le_add_right _ _
  have hvt_le_nb : hpInit + 4 ≤ nBitsP := shbGeAdd hvt_le_at _
  have hc11 := shbBFGCopyCost w (3 * numA' * copyWordStepCost)
  obtain ⟨w11, r11, hev11, hr11, hw11_a, hf11⟩ :=
    evalMemStmt_hCopyWordRange (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r10)
      hw4 (eV dvWorkC) (eV dvWorkF) (eMul (eC 3) (eV dvTmpD))
      (by decide) (by decide) (by decide)
      (shbVIn h294 (by decide)) (shbVIn h294 (by decide)) ⟨trivial, shbVIn h294 (by decide)⟩
      hw10_lt arcInPtr aTblP (3 * numA') (fun i => wm (arcInPtr + i.val))
      (fun i =>
        have hx : 300 ≤ arcInPtr + i.val := shbGeAdd h32_ai _
        (hfr610 _ (shbGe32 hx) (Or.inl (shbAddLtOfLe haiEnd i.isLt))).trans
          (hfr06 _ (shbGe32 hx) (shbNotMem300 shbBFG06_lt300 hx)))
      (fun _ => h32_ai) (fun _ => lt_of_le_of_lt haiEnd (shbLtOfAddLt hvt_w))
      (fun _ => le_trans h300_init hinit_le_at) (fun _ => hnb_w)
      (fun _ => Or.inl (le_trans haiEnd hinit_le_at))
      ⟨trivial, shbEvVar h10_wc⟩
      (fun _ hw' => ⟨trivial, shbEvVar ((hw' dvWorkF (by decide) (by decide)).trans h10_wf)⟩)
      (fun _ hw' => ⟨⟨trivial, trivial⟩,
        evalHExpr_mul (evalHExpr_const h3_w)
          (shbEvVar ((hw' dvTmpD (by decide) (by decide) (by decide) (by decide)).trans h10_td))
          h3a_w hA_half⟩)
      h3a_w (shbHeadLEq hc11 hbd)
  have hw11_lt := (evalMemStmt_props w R A u Dc hw1 r10 _ w10 om w11 om r11 hev11 hw10_lt).2
  have hfr611 : ∀ a, 32 ≤ a → a ∉ copyWordRangeClobs → (a < hpInit ∨ nBitsP ≤ a) →
      w11 a = w6 a := fun a ha hn hrg =>
    (hf11 a ha hn (shbRgWiden hinit_le_at le_rfl hrg)).trans
      (hfr610 a ha (shbRgWiden le_rfl hvt_le_nb hrg))
  have hreg : ∀ s, 32 ≤ s → s < 300 → s ∉ copyWordRangeClobs → w11 s = w6 s :=
    fun s h1 h2 hn => hfr611 s h1 hn (Or.inl (shbLt300 h2 h300_init))
  have hp04 : ∀ d < 4, w11 (hpInit + d) = w10 (hpInit + d) := fun d hd =>
    have hx : 300 ≤ hpInit + d := shbGeAdd h300_init d
    hf11 _ (shbGe32 hx) (shbNotMem300 shbCWR_lt300 hx) (Or.inl (shbAddLtOfLe hvt_le_at hd))
  have hi32 : 32 ≤ hpInit := shbGe32 h300_init
  refine ⟨w11, r11, fun _ _ _ hevF => ?_, shbTailLEq hc11 hbd hr11, hw11_lt,
    (hreg dvTmpFg (by decide) (by decide) (by decide)).trans h6_fg,
    (hreg dvWorkG (by decide) (by decide) (by decide)).trans h6_wg,
    (hreg dvWorkF (by decide) (by decide) (by decide)).trans h6_wf,
    (hreg dvWorkD (by decide) (by decide) (by decide)).trans h6_wd,
    (hreg dvWorkE (by decide) (by decide) (by decide)).trans h6_we,
    (hreg dvHeap (by decide) (by decide) (by decide)).trans hv6,
    (hp04 0 (by decide)).trans ((hf10 _ hi32 (shbAddNe0 (by decide))).trans
      ((hf9 _ hi32 (shbAddNe0 (by decide))).trans
        ((hf8 _ hi32 (shbAddNe0 (by decide))).trans hw7_0))),
    (hp04 1 (by decide)).trans ((hf10 _ (shbGeAdd hi32 1) (shbAddNe (by decide))).trans
      ((hf9 _ (shbGeAdd hi32 1) (shbAddNe (by decide))).trans hw8_1)),
    (hp04 2 (by decide)).trans ((hf10 _ (shbGeAdd hi32 2) (shbAddNe (by decide))).trans hw9_2),
    (hp04 3 (by decide)).trans hw10_3,
    hw11_a,
    fun a ha hn hrg => (hfr611 a ha (shbSubMem shbCWR_sub_pro hn) hrg).trans
      (hfr06 a ha (shbSubMem shbBFG06_sub_pro hn))⟩
  dsimp only [hBuildFGFromLists, mSeqList]
  exact hMemStmt_seq_eq hw1 hwm hev1 (hMemStmt_seq_eq hw1 hw1_lt hev2
    (hMemStmt_seq_eq hw1 hw2_lt hev3 (hMemStmt_seq_eq hw1 hw3_lt hev4
      (hMemStmt_seq_eq hw1 hw4_lt hev5 (hMemStmt_seq_eq hw1 hw5_lt hev6
        (hMemStmt_seq_eq hw1 hw6_lt hev7 (hMemStmt_seq_eq hw1 hw7_lt hev8
          (hMemStmt_seq_eq hw1 hw8_lt hev9 (hMemStmt_seq_eq hw1 hw9_lt hev10
            (hMemStmt_seq_eq hw1 hw10_lt hev11 hevF))))))))))

private lemma shbBuildFGBody {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {sh' : FGShape} (S' : CanonSlots sh') {numW numA' : ℕ} (cA' : Fin numA' ≃ sh'.Arc)
    (w' : sh'.Pos) (kVal outLP inLP : ℕ) (hk_lt : kVal < numW)
    (wm w0 o0 : ℕ → ℕ) (r0 : ℕ) (hw0 : ∀ a, w0 a < 2 ^ w)
    (outHdrPtr inHdrPtr hpInit hpCur maxDeg : ℕ)
    (h300_init : 300 ≤ hpInit)
    (h32_oh : 300 ≤ outHdrPtr) (hohEnd : outHdrPtr + 2 * numW ≤ hpInit)
    (h32_ih : 300 ≤ inHdrPtr) (hihEnd : inHdrPtr + 2 * numW ≤ hpInit)
    (hcur_lo : hpInit + 4 + 5 * numW + 3 * numA' + numW + 2 * numA' ≤ hpCur)
    (hcur_hi : hpCur + 2 * (S'.outDeg w' + S'.inDeg w') < 2 ^ w)
    (hOutHdr : wm (outHdrPtr + 2 * kVal) = outLP ∧ wm (outHdrPtr + 2 * kVal + 1) = S'.outDeg w')
    (hOutList : 0 < S'.outDeg w' → 300 ≤ outLP ∧ outLP + S'.outDeg w' ≤ hpInit ∧
      ∀ j : Fin (S'.outDeg w'), wm (outLP + j.val) = (cA'.symm (S'.outSlots w' j).1).val)
    (hInHdr : wm (inHdrPtr + 2 * kVal) = inLP ∧ wm (inHdrPtr + 2 * kVal + 1) = S'.inDeg w')
    (hInList : 0 < S'.inDeg w' → 300 ≤ inLP ∧ inLP + S'.inDeg w' ≤ hpInit ∧
      ∀ j : Fin (S'.inDeg w'), wm (inLP + j.val) = (cA'.symm (S'.inSlots w' j).1).val)
    (h0_atbl : ∀ e : Fin numA', w0 (hpInit + 4 + 5 * numW + 3 * e.val + 2) = sh'.b (cA' e))
    (hMaxDeg : S'.outDeg w' ≤ maxDeg ∧ S'.inDeg w' ≤ maxDeg)
    (hMaxDeg_half : maxDeg < 2 ^ (w - 1)) (hNumW_half : numW < 2 ^ (w - 1))
    (hA_half : numA' < 2 ^ (w - 1)) (hBits_w : S'.nBits w' < 2 ^ w)
    (h0_low : ∀ x, 300 ≤ x → x < hpInit → w0 x = wm x)
    (h0_v : w0 dvV = kVal) (h0_hp : w0 dvHeap = hpCur)
    (h0_wg : w0 dvWorkG = hpInit + 4)
    (h0_wf : w0 dvWorkF = hpInit + 4 + 5 * numW)
    (h0_wd : w0 dvWorkD = hpInit + 4 + 5 * numW + 3 * numA')
    (h0_we : w0 dvWorkE = hpInit + 4 + 5 * numW + 3 * numA' + numW)
    (h0_wa : w0 dvWorkA = outHdrPtr) (h0_wb : w0 dvWorkB = inHdrPtr)
    (hr0 : buildFGFromListsVertCost maxDeg w - 174 ≤ r0) :
    let vTblP := hpInit + 4
    let aTblP := vTblP + 5 * numW
    let nBitsP := aTblP + 3 * numA'
    let naoP := nBitsP + numW
    let row := vTblP + 5 * kVal
    let hpNext := hpCur + 2 * (S'.outDeg w' + S'.inDeg w')
    ∃ m13 rm13,
      evalMemStmt w R A u Dc hBuildFGFromListsBody w0 o0 r0 = some (m13, o0, rm13) ∧
      r0 - (buildFGFromListsVertCost maxDeg w - 174) ≤ rm13 ∧
      m13 dvHeap = hpNext ∧
      m13 row = S'.outDeg w' ∧ m13 (row + 1) = S'.inDeg w' ∧
      m13 (row + 2) = S'.nBits w' ∧ m13 (row + 3) = hpCur ∧
      m13 (row + 4) = hpCur + 2 * S'.outDeg w' ∧
      m13 (nBitsP + kVal) = S'.nBits w' ∧
      (∀ j : Fin (S'.outDeg w'),
        m13 (hpCur + 2 * j.val) = (cA'.symm (S'.outSlots w' j).1).val ∧
        m13 (hpCur + 2 * j.val + 1) = S'.outOff w' j) ∧
      (∀ j : Fin (S'.inDeg w'),
        m13 (hpCur + 2 * S'.outDeg w' + 2 * j.val) = (cA'.symm (S'.inSlots w' j).1).val ∧
        m13 (hpCur + 2 * S'.outDeg w' + 2 * j.val + 1) = S'.inOff w' j) ∧
      (∀ j : Fin (S'.outDeg w'),
        m13 (naoP + 2 * (cA'.symm (S'.outSlots w' j).1).val) = S'.outOff w' j) ∧
      (∀ j : Fin (S'.inDeg w'),
        m13 (naoP + 2 * (cA'.symm (S'.inSlots w' j).1).val + 1) = S'.inOff w' j) ∧
      (∀ x, naoP ≤ x → x < naoP + 2 * numA' →
        (∀ j : Fin (S'.outDeg w'), x ≠ naoP + 2 * (cA'.symm (S'.outSlots w' j).1).val) →
        (∀ j : Fin (S'.inDeg w'), x ≠ naoP + 2 * (cA'.symm (S'.inSlots w' j).1).val + 1) →
        m13 x = w0 x) ∧
      (∀ a, 32 ≤ a → a ∉ shbBFGBodyClobs →
        (a < row ∨ row + 5 ≤ a) → a ≠ nBitsP + kVal →
        (a < naoP ∨ naoP + 2 * numA' ≤ a) → (a < hpCur ∨ hpNext ≤ a) →
        m13 a = w0 a) := by
  intro vTblP aTblP nBitsP naoP row hpNext
  obtain ⟨hw1, _, _, _, h294⟩ := shbW9 hw
  have h1_w : 1 < 2 ^ w := shbSLt h294 (by decide)
  have h2_w : 2 < 2 ^ w := shbSLt h294 (by decide)
  have h5_w : 5 < 2 ^ w := shbSLt h294 (by decide)
  obtain ⟨hp_out_w, hp_in_w, hp_out_le, hp_in_le⟩ := shbBFGHeapBnds hcur_hi
  have hvt300 : 300 ≤ vTblP := shbGeAdd h300_init 4
  have hat300 : 300 ≤ aTblP := shbGeAdd hvt300 _
  have hnb300 : 300 ≤ nBitsP := shbGeAdd hat300 _
  have hnao300 : 300 ≤ naoP := shbGeAdd hnb300 _
  have hnao_cur : naoP + 2 * numA' ≤ hpCur := hcur_lo
  have hnao_le_cur : naoP ≤ hpCur := shbLeOfAddLe hnao_cur
  have hnb_le_nao : nBitsP ≤ naoP := Nat.le_add_right _ _
  have hat_end_cur : aTblP + 3 * numA' ≤ hpCur := le_trans hnb_le_nao hnao_le_cur
  have hinit_le_nao : hpInit ≤ naoP := shbGeAdd2 (shbGeAdd2 le_rfl 4 _) _ _
  have hinit_le_cur : hpInit ≤ hpCur := le_trans hinit_le_nao hnao_le_cur
  have hcur300 : 300 ≤ hpCur := le_trans hnao300 hnao_le_cur
  have hcur_w : hpCur < 2 ^ w := shbLtOfAddLt hcur_hi
  have hinit_w : hpInit < 2 ^ w := lt_of_le_of_lt hinit_le_cur hcur_w
  have hrow300 : 300 ≤ row := shbGeAdd hvt300 _
  have hrow5_nb : row + 5 ≤ nBitsP := shbGeAdd (shbStrideLe hk_lt le_rfl) _
  have hnbk_lt_nao : nBitsP + kVal < naoP := shbAddLtOfLe le_rfl hk_lt
  have hnbk_w : nBitsP + kVal < 2 ^ w := lt_of_lt_of_le hnbk_lt_nao hnao_le_cur |>.trans hcur_w
  have hrow_w : row < 2 ^ w :=
    lt_of_le_of_lt (shbLeOfAddLe hrow5_nb) (shbLtOfAddLt hnbk_w)
  have hoh0_300 : 300 ≤ outHdrPtr + 2 * kVal := shbGeAdd h32_oh _
  have hoh1_300 : 300 ≤ outHdrPtr + 2 * kVal + 1 := shbGeAdd hoh0_300 1
  have hoh0_lt : outHdrPtr + 2 * kVal < hpInit := shbStrideLt0 hk_lt (by decide) hohEnd
  have hoh1_lt : outHdrPtr + 2 * kVal + 1 < hpInit := shbStrideLt hk_lt (by decide) hohEnd
  have hih0_300 : 300 ≤ inHdrPtr + 2 * kVal := shbGeAdd h32_ih _
  have hih1_300 : 300 ≤ inHdrPtr + 2 * kVal + 1 := shbGeAdd hih0_300 1
  have hih0_lt : inHdrPtr + 2 * kVal < hpInit := shbStrideLt0 hk_lt (by decide) hihEnd
  have hih1_lt : inHdrPtr + 2 * kVal + 1 < hpInit := shbStrideLt hk_lt (by decide) hihEnd
  have hk_half : kVal < 2 ^ (w - 1) := lt_trans hk_lt hNumW_half
  have hbd := shbRemInit (shbBFGBodySum hw hMaxDeg.1 hMaxDeg.2) hr0
  obtain ⟨m1, rm1, ev1, hr1, hm1_lt, hv1, hf1⟩ :=
    shbAssignAddMul R A u Dc hw1 h294 dvTmp5 dvWorkG 5 dvV (by decide) (by decide)
      o0 r0 hw0 h0_wg h0_v h5_w hk_half hrow_w (shbHeadS hbd)
  have hbd := shbTailS hbd hr1
  have h1_wa : m1 dvWorkA = outHdrPtr := (hf1 dvWorkA (by decide) (by decide)).trans h0_wa
  have h1_v : m1 dvV = kVal := (hf1 dvV (by decide) (by decide)).trans h0_v
  have h1_od : m1 (outHdrPtr + 2 * kVal + 1) = S'.outDeg w' :=
    (shbFrHeap hf1 (by decide) hoh1_300).trans ((h0_low _ hoh1_300 hoh1_lt).trans hOutHdr.2)
  obtain ⟨m2, rm2, ev2, hr2, hm2_lt, hv2, hf2⟩ :=
    shbAssignLoadAddMulC R A u Dc hw1 h294 dvTmp6 dvWorkA 2 dvV 1 (by decide) (by decide)
      o0 rm1 hm1_lt h1_wa h1_v h2_w h1_w hk_half (shbGe32 hoh1_300)
      (lt_trans hoh1_lt hinit_w) h1_od (shbHeadS hbd)
  have hbd := shbTailS hbd hr2
  have h2_wb : m2 dvWorkB = inHdrPtr :=
    (hf2 dvWorkB (by decide) (by decide)).trans ((hf1 dvWorkB (by decide) (by decide)).trans h0_wb)
  have h2_v : m2 dvV = kVal := (hf2 dvV (by decide) (by decide)).trans h1_v
  have h2_id : m2 (inHdrPtr + 2 * kVal + 1) = S'.inDeg w' :=
    (shbFrHeap hf2 (by decide) hih1_300).trans ((shbFrHeap hf1 (by decide) hih1_300).trans
      ((h0_low _ hih1_300 hih1_lt).trans hInHdr.2))
  obtain ⟨m3, rm3, ev3, hr3, hm3_lt, hv3, hf3⟩ :=
    shbAssignLoadAddMulC R A u Dc hw1 h294 dvTmp7 dvWorkB 2 dvV 1 (by decide) (by decide)
      o0 rm2 hm2_lt h2_wb h2_v h2_w h1_w hk_half (shbGe32 hih1_300)
      (lt_trans hih1_lt hinit_w) h2_id (shbHeadS hbd)
  have hbd := shbTailS hbd hr3
  have h3_hp : m3 dvHeap = hpCur :=
    (hf3 dvHeap (by decide) (by decide)).trans ((hf2 dvHeap (by decide) (by decide)).trans
      ((hf1 dvHeap (by decide) (by decide)).trans h0_hp))
  obtain ⟨m4, rm4, ev4, hr4, hm4_lt, hv4, hf4⟩ :=
    shbAssignV R A u Dc hw1 h294 dvWorkH dvHeap (by decide) o0 rm3 hm3_lt h3_hp (shbHeadS hbd)
  have hbd := shbTailS hbd hr4
  have hfr04 : ∀ a, 32 ≤ a → a ∉ [dvTmp5, dvTmp6, dvTmp7, dvWorkH] → m4 a = w0 a :=
    fun a ha hn =>
      (hf4 a ha (shbNeOfNotMem (by decide) hn)).trans
        ((hf3 a ha (shbNeOfNotMem (by decide) hn)).trans
          ((hf2 a ha (shbNeOfNotMem (by decide) hn)).trans
            (hf1 a ha (shbNeOfNotMem (by decide) hn))))
  have h4_low : ∀ a, 300 ≤ a → a < hpInit → m4 a = wm a := fun a ha hlt =>
    (hfr04 a (shbGe32 ha) (shbNotMem300 shbBFG04_lt300 ha)).trans (h0_low a ha hlt)
  have h4_wa : m4 dvWorkA = outHdrPtr := (hfr04 dvWorkA (by decide) (by decide)).trans h0_wa
  have h4_v : m4 dvV = kVal := (hfr04 dvV (by decide) (by decide)).trans h0_v
  have h4_wf : m4 dvWorkF = aTblP := (hfr04 dvWorkF (by decide) (by decide)).trans h0_wf
  have h4_we : m4 dvWorkE = naoP := (hfr04 dvWorkE (by decide) (by decide)).trans h0_we
  have h4_hp : m4 dvHeap = hpCur := (hf4 dvHeap (by decide) (by decide)).trans h3_hp
  have h4_t6 : m4 dvTmp6 = S'.outDeg w' :=
    (hf4 dvTmp6 (by decide) (by decide)).trans ((hf3 dvTmp6 (by decide) (by decide)).trans hv2)
  have ha_ol : evalHExpr w R A Dc m4 (eAdd (eV dvWorkA) (eMul (eC 2) (eV dvV))) =
      some (outHdrPtr + 2 * kVal) :=
    shbEvAddMul h4_wa h4_v h2_w hk_half (lt_trans hoh0_lt hinit_w)
  have h4_ol : evalHExpr w R A Dc m4 (eLoad (eAdd (eV dvWorkA) (eMul (eC 2) (eV dvV)))) =
      some outLP :=
    (evalHExpr_load ha_ol).trans (congrArg some ((h4_low _ hoh0_300 hoh0_lt).trans hOutHdr.1))
  have hOutSum_w : 0 + ∑ j : Fin (S'.outDeg w'), sh'.b (S'.outSlots w' j).1 < 2 ^ w := by
    rw [Nat.zero_add]
    exact lt_of_le_of_lt (Nat.le_add_right (S'.outTotal w') (S'.inTotal w')) hBits_w
  have hc5 := shbBFGSide0Cost w (S'.outDeg w' * buildFGVertSlotsStepCost w)
  obtain ⟨m5, rm5, ev5, hr5, m5_hp, m5_a1, m5_out, m5_nao, m5_k1, m5_k2⟩ :=
    evalMemStmt_hBuildFGVertSlotsSide (R := R) (A := A) (u := u) (Dc := Dc) (om := o0) (rem := rm4)
      hw (eLoad (eAdd (eV dvWorkA) (eMul (eC 2) (eV dvV)))) (eV dvTmp6) (eC 0) 0
      (by decide) (by decide) (by decide)
      ⟨shbVIn h294 (by decide), ⟨trivial, shbVIn h294 (by decide)⟩⟩
      (shbVIn h294 (by decide)) trivial hm4_lt
      outLP (S'.outDeg w') 0 aTblP naoP hpCur numA'
      (fun j => (cA'.symm (S'.outSlots w' j).1).val) (fun j => sh'.b (S'.outSlots w' j).1)
      (fun j =>
        let ⟨hlo, hhi, hfn⟩ := hOutList (Nat.zero_lt_of_lt j.isLt)
        (h4_low _ (shbGeAdd hlo _) (shbAddLtOfLe hhi j.isLt)).trans (hfn j))
      (fun j => (cA'.symm (S'.outSlots w' j).1).isLt)
      (fun _ _ heq => (S'.outSlots w').injective (Subtype.ext (cA'.symm.injective (Fin.ext heq))))
      (fun j => by
        have ha := h0_atbl (cA'.symm (S'.outSlots w' j).1)
        rw [Equiv.apply_symm_apply] at ha
        have hx : 300 ≤ aTblP + 3 * (cA'.symm (S'.outSlots w' j).1).val + 2 :=
          shbGeAdd2 hat300 _ 2
        exact (hfr04 _ (shbGe32 hx) (shbNotMem300 shbBFG04_lt300 hx)).trans ha)
      (fun hp => (hOutList hp).1) (fun hp => le_trans (hOutList hp).2.1 hinit_le_cur)
      hat300 hat_end_cur hnao300 hnao_cur
      (fun hp => Or.inl (le_trans (hOutList hp).2.1 hinit_le_nao))
      (Or.inl hnb_le_nao) hcur300 hp_out_w (by decide)
      (lt_of_le_of_lt hMaxDeg.1 hMaxDeg_half) hA_half hOutSum_w h4_wf h4_we h4_hp
      ⟨⟨⟨trivial, ⟨trivial, trivial⟩⟩, outHdrPtr + 2 * kVal, ha_ol, shbGe32 hoh0_300⟩, h4_ol⟩
      (fun _ _ => ⟨trivial, evalHExpr_const (Nat.two_pow_pos w)⟩)
      (fun _ hw' => ⟨trivial, shbEvVar
        ((hw' dvTmp6 (by decide) (by decide) (by decide) (by decide)).trans h4_t6)⟩)
      (shbHeadSEq hc5 hbd)
  have hbd := shbTailSEq hc5 hbd hr5
  have hm5_lt := (evalMemStmt_props w R A u Dc hw1 rm4 _ m4 o0 m5 o0 rm5 ev5 hm4_lt).2
  have h5_reg : ∀ s, 32 ≤ s → s < 300 → s ∉ buildFGVertSlotsClobs → m5 s = m4 s :=
    fun s h1 h2 hn => m5_k1 s h1 hn (Or.inl (shbLt300 h2 hnao300)) (Or.inl (shbLt300 h2 hcur300))
  obtain ⟨m6, rm6, ev6, hr6, hm6_lt, hv6, hf6⟩ :=
    shbAssignV R A u Dc hw1 h294 dvAux0 dvHeap (by decide) o0 rm5 hm5_lt m5_hp (shbHeadS hbd)
  have hbd := shbTailS hbd hr6
  have h6_low : ∀ a, 300 ≤ a → a < hpInit → m6 a = wm a := fun a ha hlt =>
    (shbFrHeap hf6 (by decide) ha).trans
      ((m5_k1 a (shbGe32 ha) (shbNotMem300 shbBFVS_lt300 ha)
        (Or.inl (lt_of_lt_of_le hlt hinit_le_nao))
        (Or.inl (lt_of_lt_of_le hlt hinit_le_cur))).trans (h4_low a ha hlt))
  have h6_wb : m6 dvWorkB = inHdrPtr :=
    (hf6 dvWorkB (by decide) (by decide)).trans
      ((h5_reg dvWorkB (by decide) (by decide) (by decide)).trans
        ((hfr04 dvWorkB (by decide) (by decide)).trans h0_wb))
  have h6_v : m6 dvV = kVal :=
    (hf6 dvV (by decide) (by decide)).trans
      ((h5_reg dvV (by decide) (by decide) (by decide)).trans h4_v)
  have h6_wf : m6 dvWorkF = aTblP :=
    (hf6 dvWorkF (by decide) (by decide)).trans
      ((h5_reg dvWorkF (by decide) (by decide) (by decide)).trans h4_wf)
  have h6_we : m6 dvWorkE = naoP :=
    (hf6 dvWorkE (by decide) (by decide)).trans
      ((h5_reg dvWorkE (by decide) (by decide) (by decide)).trans h4_we)
  have h6_t7 : m6 dvTmp7 = S'.inDeg w' :=
    (hf6 dvTmp7 (by decide) (by decide)).trans
      ((h5_reg dvTmp7 (by decide) (by decide) (by decide)).trans
        ((hf4 dvTmp7 (by decide) (by decide)).trans hv3))
  have h6_hp : m6 dvHeap = hpCur + 2 * S'.outDeg w' :=
    (hf6 dvHeap (by decide) (by decide)).trans m5_hp
  have h6_a1 : m6 dvAcc1 = S'.outTotal w' :=
    (hf6 dvAcc1 (by decide) (by decide)).trans (m5_a1.trans (Nat.zero_add _))
  have ha_il : evalHExpr w R A Dc m6 (eAdd (eV dvWorkB) (eMul (eC 2) (eV dvV))) =
      some (inHdrPtr + 2 * kVal) :=
    shbEvAddMul h6_wb h6_v h2_w hk_half (lt_trans hih0_lt hinit_w)
  have h6_il : evalHExpr w R A Dc m6 (eLoad (eAdd (eV dvWorkB) (eMul (eC 2) (eV dvV)))) =
      some inLP :=
    (evalHExpr_load ha_il).trans (congrArg some ((h6_low _ hih0_300 hih0_lt).trans hInHdr.1))
  have hpo300 : 300 ≤ hpCur + 2 * S'.outDeg w' := shbGeAdd hcur300 _
  have hc7 := shbBFGSide1Cost w (S'.inDeg w' * buildFGVertSlotsStepCost w)
  obtain ⟨m7, rm7, ev7, hr7, m7_hp, m7_a1, m7_in, m7_nao, m7_k1, m7_k2⟩ :=
    evalMemStmt_hBuildFGVertSlotsSide (R := R) (A := A) (u := u) (Dc := Dc) (om := o0) (rem := rm6)
      hw (eLoad (eAdd (eV dvWorkB) (eMul (eC 2) (eV dvV)))) (eV dvTmp7) (eV dvAcc1) 1
      (by decide) (by decide) (by decide)
      ⟨shbVIn h294 (by decide), ⟨trivial, shbVIn h294 (by decide)⟩⟩
      (shbVIn h294 (by decide)) (shbVIn h294 (by decide)) hm6_lt
      inLP (S'.inDeg w') (S'.outTotal w') aTblP naoP (hpCur + 2 * S'.outDeg w') numA'
      (fun j => (cA'.symm (S'.inSlots w' j).1).val) (fun j => sh'.b (S'.inSlots w' j).1)
      (fun j =>
        let ⟨hlo, hhi, hfn⟩ := hInList (Nat.zero_lt_of_lt j.isLt)
        (h6_low _ (shbGeAdd hlo _) (shbAddLtOfLe hhi j.isLt)).trans (hfn j))
      (fun j => (cA'.symm (S'.inSlots w' j).1).isLt)
      (fun _ _ heq => (S'.inSlots w').injective (Subtype.ext (cA'.symm.injective (Fin.ext heq))))
      (fun j => by
        let ej := cA'.symm (S'.inSlots w' j).1
        have ha := h0_atbl ej
        dsimp only [ej] at ha
        rw [Equiv.apply_symm_apply] at ha
        have hx : 300 ≤ aTblP + 3 * ej.val + 2 := shbGeAdd2 hat300 _ 2
        have hx_nao : aTblP + 3 * ej.val + 2 < naoP := shbStrideLt ej.isLt (by decide) hnb_le_nao
        exact (shbFrHeap hf6 (by decide) hx).trans
          ((m5_k1 _ (shbGe32 hx) (shbNotMem300 shbBFVS_lt300 hx)
            (Or.inl hx_nao) (Or.inl (lt_of_lt_of_le hx_nao hnao_le_cur))).trans
            ((hfr04 _ (shbGe32 hx) (shbNotMem300 shbBFG04_lt300 hx)).trans ha)))
      (fun hp => (hInList hp).1)
      (fun hp => shbGeAdd (le_trans (hInList hp).2.1 hinit_le_cur) _)
      hat300 (shbGeAdd hat_end_cur _) hnao300 (shbGeAdd hnao_cur _)
      (fun hp => Or.inl (le_trans (hInList hp).2.1 hinit_le_nao))
      (Or.inl hnb_le_nao) hpo300 hp_in_w (by decide)
      (lt_of_le_of_lt hMaxDeg.2 hMaxDeg_half) hA_half hBits_w h6_wf h6_we h6_hp
      ⟨⟨⟨trivial, ⟨trivial, trivial⟩⟩, inHdrPtr + 2 * kVal, ha_il, shbGe32 hih0_300⟩, h6_il⟩
      (fun _ hfr => ⟨trivial, shbEvVar ((hfr dvAcc1 (by decide) (by decide)).trans h6_a1)⟩)
      (fun _ hw' => ⟨trivial, shbEvVar
        ((hw' dvTmp7 (by decide) (by decide) (by decide) (by decide)).trans h6_t7)⟩)
      (shbHeadSEq hc7 hbd)
  have hbd := shbTailSEq hc7 hbd hr7
  have hm7_lt := (evalMemStmt_props w R A u Dc hw1 rm6 _ m6 o0 m7 o0 rm7 ev7 hm6_lt).2
  have h7_reg : ∀ s, 32 ≤ s → s < 300 → s ∉ buildFGVertSlotsClobs → m7 s = m6 s :=
    fun s h1 h2 hn => m7_k1 s h1 hn (Or.inl (shbLt300 h2 hnao300)) (Or.inl (shbLt300 h2 hpo300))
  have hfr07 : ∀ a, 32 ≤ a → a ∉ shbBFGBodyClobs →
      (a < naoP ∨ naoP + 2 * numA' ≤ a) → (a < hpCur ∨ hpNext ≤ a) → m7 a = w0 a :=
    fun a ha hn r1 r2 =>
      (m7_k1 a ha (shbSubMem shbBFVS_sub_bfgBody hn) r1
        (shbRgWiden (Nat.le_add_right _ _) hp_in_le r2)).trans
        ((hf6 a ha (shbNeOfNotMem (by decide) hn)).trans
          ((m5_k1 a ha (shbSubMem shbBFVS_sub_bfgBody hn) r1
            (shbRgWiden le_rfl hp_out_le r2)).trans
            (hfr04 a ha (shbSubMem shbBFG04_sub_body hn))))
  have h7_t5 : m7 dvTmp5 = row :=
    (h7_reg dvTmp5 (by decide) (by decide) (by decide)).trans
      ((hf6 dvTmp5 (by decide) (by decide)).trans
        ((h5_reg dvTmp5 (by decide) (by decide) (by decide)).trans
          ((hf4 dvTmp5 (by decide) (by decide)).trans
            ((hf3 dvTmp5 (by decide) (by decide)).trans
              ((hf2 dvTmp5 (by decide) (by decide)).trans hv1)))))
  have h7_t6 : m7 dvTmp6 = S'.outDeg w' :=
    (h7_reg dvTmp6 (by decide) (by decide) (by decide)).trans
      ((hf6 dvTmp6 (by decide) (by decide)).trans
        ((h5_reg dvTmp6 (by decide) (by decide) (by decide)).trans h4_t6))
  have h7_t7 : m7 dvTmp7 = S'.inDeg w' :=
    (h7_reg dvTmp7 (by decide) (by decide) (by decide)).trans h6_t7
  have h7_wh : m7 dvWorkH = hpCur :=
    (h7_reg dvWorkH (by decide) (by decide) (by decide)).trans
      ((hf6 dvWorkH (by decide) (by decide)).trans
        ((h5_reg dvWorkH (by decide) (by decide) (by decide)).trans hv4))
  have h7_a0 : m7 dvAux0 = hpCur + 2 * S'.outDeg w' :=
    (h7_reg dvAux0 (by decide) (by decide) (by decide)).trans hv6
  have h7_wd : m7 dvWorkD = nBitsP :=
    (hfr07 dvWorkD (by decide) (by decide) (Or.inl (shbLt300 (by decide) hnao300))
      (Or.inl (shbLt300 (by decide) hcur300))).trans h0_wd
  have h7_v : m7 dvV = kVal := (h7_reg dvV (by decide) (by decide) (by decide)).trans h6_v
  obtain ⟨m13, rm13, ev_row, hr_row, r_0, r_1, r_2, r_3, r_4, r_nb, hfr713⟩ :=
    shbBFGWriteRow (R := R) (A := A) (u := u) (Dc := Dc) hw1 h294 m7 o0 rm7 hm7_lt
      row nBitsP kVal (S'.outDeg w') (S'.inDeg w') (S'.nBits w') hpCur
      (hpCur + 2 * S'.outDeg w') hrow300 hrow5_nb hnbk_w
      h7_t5 h7_t6 h7_t7 m7_a1 h7_wh h7_a0 h7_wd h7_v (shbHeadL hbd)
  have hev_b : evalMemStmt w R A u Dc hBuildFGFromListsBody w0 o0 r0 = some (m13, o0, rm13) := by
    dsimp only [hBuildFGFromListsBody, mSeqList] at ev_row ⊢
    exact hMemStmt_seq_eq hw1 hw0 ev1 (hMemStmt_seq_eq hw1 hm1_lt ev2
      (hMemStmt_seq_eq hw1 hm2_lt ev3 (hMemStmt_seq_eq hw1 hm3_lt ev4
        (hMemStmt_seq_eq hw1 hm4_lt ev5 (hMemStmt_seq_eq hw1 hm5_lt ev6
          (hMemStmt_seq_eq hw1 hm6_lt ev7 ev_row))))))
  have hrow5_nao : row + 5 ≤ naoP := le_trans hrow5_nb hnb_le_nao
  have h13_ge_nao : ∀ x, naoP ≤ x → m13 x = m7 x := fun x hx =>
    hfr713 x (shbGe32 (le_trans hnao300 hx)) (Or.inr (le_trans hrow5_nao hx))
      (Nat.ne_of_gt (lt_of_lt_of_le hnbk_lt_nao hx))
  have h13_m5 : ∀ x, hpCur ≤ x → x < hpCur + 2 * S'.outDeg w' → m13 x = m5 x :=
    fun x hx1 hx2 =>
      have hx3 : 300 ≤ x := le_trans hcur300 hx1
      (h13_ge_nao x (le_trans hnao_le_cur hx1)).trans
        ((m7_k1 x (shbGe32 hx3) (shbNotMem300 shbBFVS_lt300 hx3)
          (Or.inr (le_trans hnao_cur hx1)) (Or.inl hx2)).trans
          (shbFrHeap hf6 (by decide) hx3))
  have houtOff : ∀ j : Fin (S'.outDeg w'),
      0 + finPrefixTake (fun i => sh'.b (S'.outSlots w' i).1) j.val = S'.outOff w' j := by
    intro j; rw [Nat.zero_add, ← finPrefixOff_eq_finPrefixTake]; rfl
  have hinOff : ∀ j : Fin (S'.inDeg w'),
      S'.outTotal w' + finPrefixTake (fun i => sh'.b (S'.inSlots w' i).1) j.val =
        S'.inOff w' j := by
    intro j; rw [← finPrefixOff_eq_finPrefixTake]; rfl
  have hnao_le_po : naoP ≤ hpCur + 2 * S'.outDeg w' := shbGeAdd hnao_le_cur _
  exact ⟨m13, rm13, hev_b, shbTailL hbd hr_row,
    (hfr713 dvHeap (by decide) (Or.inl (shbLt300 (by decide) hrow300))
      (shbNe300 (by decide) (shbGeAdd hnb300 kVal))).trans (m7_hp.trans (shbMulD2 _ _ _)),
    r_0, r_1, r_2, r_3, r_4, r_nb,
    fun j =>
      ⟨(h13_m5 _ (Nat.le_add_right _ _) (shbStrideLt0 j.isLt (by decide) le_rfl)).trans
          (m5_out j).1,
       (h13_m5 _ (shbGeAdd (Nat.le_add_right _ _) 1)
          (shbStrideLt j.isLt (by decide) le_rfl)).trans ((m5_out j).2.trans (houtOff j))⟩,
    fun j =>
      ⟨(h13_ge_nao _ (shbGeAdd hnao_le_po _)).trans (m7_in j).1,
       (h13_ge_nao _ (shbGeAdd2 hnao_le_po _ 1)).trans ((m7_in j).2.trans (hinOff j))⟩,
    fun j =>
      let ej := cA'.symm (S'.outSlots w' j).1
      have hge : naoP ≤ naoP + 2 * ej.val := Nat.le_add_right _ _
      (h13_ge_nao _ hge).trans
        ((m7_k2 _ hge (shbStrideLt0 ej.isLt (by decide) le_rfl)
          (fun _ => shbEvenNeOdd _ _ _)).trans
          ((shbFrHeap hf6 (by decide) (le_trans hnao300 hge)).trans
            ((m5_nao j).trans (houtOff j)))),
    fun j => (h13_ge_nao _ (shbGeAdd2 le_rfl _ 1)).trans ((m7_nao j).trans (hinOff j)),
    fun x hx1 hx2 hno hni =>
      have hx3 : 300 ≤ x := le_trans hnao300 hx1
      (h13_ge_nao x hx1).trans
        ((m7_k2 x hx1 hx2 hni).trans
          ((shbFrHeap hf6 (by decide) hx3).trans
            ((m5_k2 x hx1 hx2 hno).trans
              (hfr04 x (shbGe32 hx3) (shbNotMem300 shbBFG04_lt300 hx3))))),
    fun a ha hn hr hnb hna hhp =>
      (hfr713 a ha hr hnb).trans (hfr07 a ha hn hna hhp)⟩

private lemma shbArcIdxLt {e n d : ℕ} (he : e < n) (hd : d < 3) : 3 * e + d < 3 * n := by omega

lemma evalMemStmt_hBuildFGFromLists {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {sh' : FGShape} (S' : CanonSlots sh')
    {numW numA' : ℕ} (cW : Fin numW ≃ sh'.Pos) (cA' : Fin numA' ≃ sh'.Arc)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (outHdrPtr inHdrPtr arcInPtr hpLo hpInit maxDeg : ℕ)
    (outListPtrs inListPtrs : Fin numW → ℕ)
    (h32_lo : 300 ≤ hpLo) (hLoInit : hpLo ≤ hpInit)
    (h32_oh : 300 ≤ outHdrPtr) (hohEnd : outHdrPtr + 2 * numW ≤ hpInit)
    (h32_ih : 300 ≤ inHdrPtr) (hihEnd : inHdrPtr + 2 * numW ≤ hpInit)
    (h32_ai : 300 ≤ arcInPtr) (haiEnd : arcInPtr + 3 * numA' ≤ hpInit)
    (hOutHdr : ∀ k : Fin numW, wm (outHdrPtr + 2 * k.val) = outListPtrs k ∧
      wm (outHdrPtr + 2 * k.val + 1) = S'.outDeg (cW k))
    (hOutList : ∀ k : Fin numW, 0 < S'.outDeg (cW k) →
      300 ≤ outListPtrs k ∧ outListPtrs k + S'.outDeg (cW k) ≤ hpInit ∧
      ∀ j : Fin (S'.outDeg (cW k)),
        wm (outListPtrs k + j.val) = (cA'.symm (S'.outSlots (cW k) j).1).val)
    (hInHdr : ∀ k : Fin numW, wm (inHdrPtr + 2 * k.val) = inListPtrs k ∧
      wm (inHdrPtr + 2 * k.val + 1) = S'.inDeg (cW k))
    (hInList : ∀ k : Fin numW, 0 < S'.inDeg (cW k) →
      300 ≤ inListPtrs k ∧ inListPtrs k + S'.inDeg (cW k) ≤ hpInit ∧
      ∀ j : Fin (S'.inDeg (cW k)),
        wm (inListPtrs k + j.val) = (cA'.symm (S'.inSlots (cW k) j).1).val)
    (hArcIn : ∀ e : Fin numA',
      wm (arcInPtr + 3 * e.val) = (cW.symm (sh'.src (cA' e))).val ∧
      wm (arcInPtr + 3 * e.val + 1) = (cW.symm (sh'.dst (cA' e))).val ∧
      wm (arcInPtr + 3 * e.val + 2) = sh'.b (cA' e))
    (hMaxDeg : ∀ w', S'.outDeg w' ≤ maxDeg ∧ S'.inDeg w' ≤ maxDeg)
    (hMaxDeg_half : maxDeg < 2 ^ (w - 1))
    (hNumW_half : numW < 2 ^ (w - 1))
    (hNumA_half : 3 * numA' < 2 ^ (w - 1))
    (hHpEnd : hpInit + 4 + 5 * numW + 3 * numA' + numW + 2 * numA' +
      ∑ k : Fin numW, 2 * (S'.outDeg (cW k) + S'.inDeg (cW k)) < 2 ^ w)
    (hBits_w : ∀ k : Fin numW, S'.nBits (cW k) < 2 ^ w)
    (hP2 : wm dvP2 = numW) (hTD : wm dvTmpD = numA')
    (hWA : wm dvWorkA = outHdrPtr) (hWB : wm dvWorkB = inHdrPtr)
    (hWC : wm dvWorkC = arcInPtr) (hHp : wm dvHeap = hpInit)
    {rem : ℕ} (hrem : buildFGFromListsCost numW numA' maxDeg w ≤ rem) :
    let vTblP := hpInit + 4
    let aTblP := vTblP + 5 * numW
    let nBitsP := aTblP + 3 * numA'
    let naoP := nBitsP + numW
    ∃ wm' rem',
      evalMemStmt w R A u Dc hBuildFGFromLists wm om rem = some (wm', om, rem') ∧
      rem - buildFGFromListsCost numW numA' maxDeg w ≤ rem' ∧
      wm' dvTmpFg = hpInit ∧ wm' dvWorkD = nBitsP ∧ wm' dvWorkE = naoP ∧
      naoP + 2 * numA' ≤ wm' dvHeap ∧
      wm' dvHeap ≤ naoP + 2 * numA' +
        ∑ k : Fin numW, 2 * (S'.outDeg (cW k) + S'.inDeg (cW k)) ∧
      FGMem wm' hpInit S' cW cA' hpLo (wm' dvHeap) ∧
      (∀ k : Fin numW, wm' (nBitsP + k.val) = S'.nBits (cW k)) ∧
      (∀ e : Fin numA',
        (∃ (k0 : Fin numW) (j0 : Fin (S'.outDeg (cW k0))),
          (S'.outSlots (cW k0) j0).1 = cA' e ∧ wm' (naoP + 2 * e.val) = S'.outOff (cW k0) j0) ∧
        (∃ (k1 : Fin numW) (j1 : Fin (S'.inDeg (cW k1))),
          (S'.inSlots (cW k1) j1).1 = cA' e ∧
            wm' (naoP + 2 * e.val + 1) = S'.inOff (cW k1) j1)) ∧
      (∀ x, 32 ≤ x → x ∉ buildFGFromListsClobs →
        (x < hpInit ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro vTblP aTblP nBitsP naoP
  let hpLoop0 := naoP + 2 * numA'
  obtain ⟨hw1, _, _, _, h294⟩ := shbW9 hw
  have hinit300 : 300 ≤ hpInit := le_trans h32_lo hLoInit
  have hvt300 : 300 ≤ vTblP := shbGeAdd hinit300 4
  have hat300 : 300 ≤ aTblP := shbGeAdd hvt300 _
  have hnb300 : 300 ≤ nBitsP := shbGeAdd hat300 _
  have hnao300 : 300 ≤ naoP := shbGeAdd hnb300 _
  have hl0_300 : 300 ≤ hpLoop0 := shbGeAdd hnao300 _
  have hinit_le_vt : hpInit ≤ vTblP := Nat.le_add_right _ _
  have hvt_le_at : vTblP ≤ aTblP := Nat.le_add_right _ _
  have hat_le_nb : aTblP ≤ nBitsP := Nat.le_add_right _ _
  have hnb_le_nao : nBitsP ≤ naoP := Nat.le_add_right _ _
  have hnao_le_l0 : naoP ≤ hpLoop0 := Nat.le_add_right _ _
  have hvt_le_nb : vTblP ≤ nBitsP := le_trans hvt_le_at hat_le_nb
  have hinit_le_nb : hpInit ≤ nBitsP := le_trans hinit_le_vt hvt_le_nb
  have hnb_le_l0 : nBitsP ≤ hpLoop0 := le_trans hnb_le_nao hnao_le_l0
  have hat_le_l0 : aTblP ≤ hpLoop0 := le_trans hat_le_nb hnb_le_l0
  have hbo := shbRemInit (shbBFGOuterSum w numW numA' maxDeg) hrem
  obtain ⟨w11, r11, hcont, hr11, hw11_lt, h11_fg, h11_wg, h11_wf, h11_wd, h11_we, h11_hp,
      h11_h0, h11_h1, h11_h2, h11_h3, hw11_a, hfr011⟩ :=
    shbBuildFGPrologue (R := R) (A := A) (u := u) (Dc := Dc) hw wm om rem hwm
      numW numA' arcInPtr hpInit hinit300 h32_ai haiEnd hNumW_half hNumA_half
      (shbLtOfAddLt hHpEnd) hP2 hTD hWC hHp (shbHeadS hbo)
  have hbo := shbTailS hbo hr11
  have h11_p2 : w11 dvP2 = numW :=
    (hfr011 dvP2 (by decide) (by decide) (Or.inl (shbLt300 (by decide) hinit300))).trans hP2
  have h11_wa : w11 dvWorkA = outHdrPtr :=
    (hfr011 dvWorkA (by decide) (by decide) (Or.inl (shbLt300 (by decide) hinit300))).trans hWA
  have h11_wb : w11 dvWorkB = inHdrPtr :=
    (hfr011 dvWorkB (by decide) (by decide) (Or.inl (shbLt300 (by decide) hinit300))).trans hWB
  have h11_atbl : ∀ e : Fin numA',
      w11 (aTblP + 3 * e.val) = (cW.symm (sh'.src (cA' e))).val ∧
      w11 (aTblP + 3 * e.val + 1) = (cW.symm (sh'.dst (cA' e))).val ∧
      w11 (aTblP + 3 * e.val + 2) = sh'.b (cA' e) := fun e => by
    have h0 := hw11_a ⟨3 * e.val, shbArcIdxLt (d := 0) e.isLt (by decide)⟩
    have h1 := hw11_a ⟨3 * e.val + 1, shbArcIdxLt e.isLt (by decide)⟩
    have h2 := hw11_a ⟨3 * e.val + 2, shbArcIdxLt e.isLt (by decide)⟩
    dsimp only at h0 h1 h2
    simp only [← Nat.add_assoc] at h1 h2
    exact ⟨h0.trans (hArcIn e).1, h1.trans (hArcIn e).2.1, h2.trans (hArcIn e).2.2⟩
  let vHeapSz : Fin numW → ℕ := fun k => 2 * (S'.outDeg (cW k) + S'.inDeg (cW k))
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun n w0 =>
    n ≤ numW ∧ w0 dvVBnd = numW ∧ w0 dvV = numW - n ∧
    w0 dvHeap = hpLoop0 + finPrefixTake vHeapSz (numW - n) ∧
    (∀ k : Fin numW, k.val < numW - n →
      let w' := cW k
      let row := vTblP + 5 * k.val
      let outP := w0 (row + 3)
      let inP := w0 (row + 4)
      w0 row = S'.outDeg w' ∧ w0 (row + 1) = S'.inDeg w' ∧ w0 (row + 2) = S'.nBits w' ∧
      w0 (nBitsP + k.val) = S'.nBits w' ∧
      (0 < S'.outDeg w' → hpLoop0 ≤ outP ∧ outP + 2 * S'.outDeg w' ≤ w0 dvHeap ∧
        ∀ j : Fin (S'.outDeg w'),
          w0 (outP + 2 * j.val) = (cA'.symm (S'.outSlots w' j).1).val ∧
          w0 (outP + 2 * j.val + 1) = S'.outOff w' j) ∧
      (0 < S'.inDeg w' → hpLoop0 ≤ inP ∧ inP + 2 * S'.inDeg w' ≤ w0 dvHeap ∧
        ∀ j : Fin (S'.inDeg w'),
          w0 (inP + 2 * j.val) = (cA'.symm (S'.inSlots w' j).1).val ∧
          w0 (inP + 2 * j.val + 1) = S'.inOff w' j)) ∧
    (∀ k : Fin numW, k.val < numW - n →
      (∀ j : Fin (S'.outDeg (cW k)),
        w0 (naoP + 2 * (cA'.symm (S'.outSlots (cW k) j).1).val) = S'.outOff (cW k) j) ∧
      (∀ j : Fin (S'.inDeg (cW k)),
        w0 (naoP + 2 * (cA'.symm (S'.inSlots (cW k) j).1).val + 1) = S'.inOff (cW k) j)) ∧
    (∀ x, 32 ≤ x → x ∉ shbBFGLoopClobs →
      (x < vTblP ∨ aTblP ≤ x) → (x < nBitsP ∨ w0 dvHeap ≤ x) → w0 x = w11 x)
  have hfr_inv : ∀ n wA wB, (∀ x, 32 ≤ x → wA x = wB x) → Inv n wA → Inv n wB := by
    intro n wA wB heq ⟨hn, hb, hv, hh, hrows, hnaos, hk⟩
    have hhp : wB dvHeap = wA dvHeap := (heq dvHeap (by decide)).symm
    refine ⟨hn, (heq dvVBnd (by decide)).symm.trans hb, (heq dvV (by decide)).symm.trans hv,
      hhp.trans hh, fun k hk' => ?_, fun k hk' => ?_,
      fun x hx hn1 r1 r2 => (heq x hx).symm.trans (hk x hx hn1 r1 (by rwa [← hhp]))⟩
    · obtain ⟨q0, q1, q2, qnb, qo, qi⟩ := hrows k hk'
      have hrow : ∀ d, wB (vTblP + 5 * k.val + d) = wA (vTblP + 5 * k.val + d) :=
        fun d => (heq _ (shbGeAdd2 (shbGe32 hvt300) _ d)).symm
      dsimp only
      rw [hrow 3, hrow 4, hhp]
      refine ⟨(hrow 0).trans q0, (hrow 1).trans q1, (hrow 2).trans q2,
        (heq _ (shbGeAdd (shbGe32 hnb300) _)).symm.trans qnb, fun ho => ?_, fun hi => ?_⟩
      · obtain ⟨o1, o2, hoj⟩ := qo ho
        have ho32 : 32 ≤ wA (vTblP + 5 * k.val + 3) := shbGe32 (le_trans hl0_300 o1)
        exact ⟨o1, o2, fun j => ⟨(heq _ (shbGeAdd ho32 _)).symm.trans (hoj j).1,
          (heq _ (shbGeAdd2 ho32 _ 1)).symm.trans (hoj j).2⟩⟩
      · obtain ⟨i1, i2, hij⟩ := qi hi
        have hi32 : 32 ≤ wA (vTblP + 5 * k.val + 4) := shbGe32 (le_trans hl0_300 i1)
        exact ⟨i1, i2, fun j => ⟨(heq _ (shbGeAdd hi32 _)).symm.trans (hij j).1,
          (heq _ (shbGeAdd2 hi32 _ 1)).symm.trans (hij j).2⟩⟩
    · obtain ⟨ha0, ha1⟩ := hnaos k hk'
      exact ⟨fun j => (heq _ (shbGeAdd (shbGe32 hnao300) _)).symm.trans (ha0 j),
        fun j => (heq _ (shbGeAdd2 (shbGe32 hnao300) _ 1)).symm.trans (ha1 j)⟩
  have hinit : ∀ wA, (∀ x, 32 ≤ x → wA x =
      Function.update (Function.update w11 dvV 0) dvVBnd numW x) → Inv (numW - 0) wA := by
    intro wA hA
    refine ⟨Nat.sub_le _ _, ?_, ?_, ?_,
      fun _ hk => (shbNotLtSubZero hk).elim, fun _ hk => (shbNotLtSubZero hk).elim,
      fun x hx hn1 _ _ => ?_⟩
    · rw [hA dvVBnd (by decide), Function.update_self]
    · rw [hA dvV (by decide), Function.update_of_ne (by decide), Function.update_self]
      exact shbSubZeroSelf numW
    · rw [hA dvHeap (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), h11_hp, ← shbSubZeroSelf numW,
        finPrefixTake_zero]
      rfl
    · rw [hA x hx, Function.update_of_ne (shbNeOfNotMem (by decide) hn1),
        Function.update_of_ne (shbNeOfNotMem (by decide) hn1)]
  have hlo : ∀ n w0, Inv n w0 → w0 dvVBnd = numW ∧ w0 dvV = numW - n ∧
      (0 < n → w0 dvV < numW) :=
    fun _ _ ⟨hn, hb, hv, _⟩ => ⟨hb, hv, fun hp => hv ▸ shbSubLt hp hn⟩
  have hstep : ∀ n w0 o0 r0, 0 < n → Inv n w0 → (∀ a, w0 a < 2 ^ w) →
      buildFGFromListsVertCost maxDeg w - 174 ≤ r0 →
      ∃ w1 o1 r1,
        evalMemStmt w R A u Dc hBuildFGFromListsBody w0 o0 r0 = some (w1, o1, r1) ∧
        r0 - (buildFGFromListsVertCost maxDeg w - 174) ≤ r1 ∧
        w1 dvV = w0 dvV ∧ w1 dvVBnd = w0 dvVBnd ∧
        Inv (n - 1) (Function.update w1 dvV (w0 dvV + 1)) := by
    intro n w0 o0 r0 hn_pos ⟨hn_le, hb, hv, hh, hrows, hnaos, hkeep⟩ hw0 hr0
    let k : Fin numW := ⟨numW - n, shbSubLt hn_pos hn_le⟩
    let w' := cW k
    have hcur_lo : hpLoop0 ≤ w0 dvHeap := hh ▸ Nat.le_add_right _ _
    have hcur_hi : w0 dvHeap + vHeapSz k < 2 ^ w := shbPrefStepLt hn_pos hn_le hh hHpEnd
    have h0_reg : ∀ s, 32 ≤ s → s < 300 → s ∉ shbBFGLoopClobs → w0 s = w11 s :=
      fun s h1 h2 hn => hkeep s h1 hn (Or.inl (shbLt300 h2 hvt300)) (Or.inl (shbLt300 h2 hnb300))
    have h0_low : ∀ x, 300 ≤ x → x < hpInit → w0 x = wm x := fun x hx hlt =>
      (hkeep x (shbGe32 hx) (shbNotMem300 shbBFGLoop_lt300 hx)
        (Or.inl (lt_of_lt_of_le hlt hinit_le_vt))
        (Or.inl (lt_of_lt_of_le hlt hinit_le_nb))).trans
        (hfr011 x (shbGe32 hx) (shbNotMem300 shbBFGPro_lt300 hx) (Or.inl hlt))
    have h0_atbl : ∀ e : Fin numA', w0 (aTblP + 3 * e.val + 2) = sh'.b (cA' e) := fun e =>
      have hx : 300 ≤ aTblP + 3 * e.val + 2 := shbGeAdd2 hat300 _ 2
      (hkeep _ (shbGe32 hx) (shbNotMem300 shbBFGLoop_lt300 hx)
        (Or.inr (shbGeAdd2 le_rfl _ 2))
        (Or.inl (shbStrideLt e.isLt (by decide) le_rfl))).trans (h11_atbl e).2.2
    obtain ⟨m13, rm13, hev_b, hr_b, h13_hp, hr_0, hr_1, hr_2, hr_3, hr_4, hr_nb,
        hout, hin, hno, hni, hnao_fr, hfr_b⟩ :=
      shbBuildFGBody (R := R) (A := A) (u := u) (Dc := Dc) hw S' cA' w' k.val
        (outListPtrs k) (inListPtrs k) k.isLt wm w0 o0 r0 hw0 outHdrPtr inHdrPtr hpInit
        (w0 dvHeap) maxDeg hinit300 h32_oh hohEnd h32_ih hihEnd hcur_lo hcur_hi
        (hOutHdr k) (hOutList k) (hInHdr k) (hInList k) h0_atbl (hMaxDeg w')
        hMaxDeg_half hNumW_half (shbLtOf3Mul hNumA_half) (hBits_w k) h0_low hv rfl
        ((h0_reg dvWorkG (by decide) (by decide) (by decide)).trans h11_wg)
        ((h0_reg dvWorkF (by decide) (by decide) (by decide)).trans h11_wf)
        ((h0_reg dvWorkD (by decide) (by decide) (by decide)).trans h11_wd)
        ((h0_reg dvWorkE (by decide) (by decide) (by decide)).trans h11_we)
        ((h0_reg dvWorkA (by decide) (by decide) (by decide)).trans h11_wa)
        ((h0_reg dvWorkB (by decide) (by decide) (by decide)).trans h11_wb) hr0
    let hpNext := w0 dvHeap + 2 * (S'.outDeg w' + S'.inDeg w')
    have hcur300 : 300 ≤ w0 dvHeap := le_trans hl0_300 hcur_lo
    have hrk300 : 300 ≤ vTblP + 5 * k.val := shbGeAdd hvt300 _
    have hnbk300 : 300 ≤ nBitsP + k.val := shbGeAdd hnb300 _
    have hrk5_at : vTblP + 5 * k.val + 5 ≤ aTblP := shbStrideLe k.isLt le_rfl
    have hrk5_nb : vTblP + 5 * k.val + 5 ≤ nBitsP := le_trans hrk5_at hat_le_nb
    have hnbk_nao : nBitsP + k.val < naoP := shbAddLtOfLe le_rfl k.isLt
    have hnao_cur : naoP ≤ w0 dvHeap := le_trans hnao_le_l0 hcur_lo
    have hcur_next : w0 dvHeap ≤ hpNext := Nat.le_add_right _ _
    have hnb_cur : nBitsP ≤ w0 dvHeap := le_trans hnb_le_l0 hcur_lo
    have h13_v : m13 dvV = w0 dvV :=
      hfr_b dvV (by decide) (by decide) (Or.inl (shbLt300 (by decide) hrk300))
        (shbNe300 (by decide) hnbk300) (Or.inl (shbLt300 (by decide) hnao300))
        (Or.inl (shbLt300 (by decide) hcur300))
    have h13_b : m13 dvVBnd = w0 dvVBnd :=
      hfr_b dvVBnd (by decide) (by decide) (Or.inl (shbLt300 (by decide) hrk300))
        (shbNe300 (by decide) hnbk300) (Or.inl (shbLt300 (by decide) hnao300))
        (Or.inl (shbLt300 (by decide) hcur300))
    have hupd_hp : Function.update m13 dvV (w0 dvV + 1) dvHeap = hpNext := by
      rw [Function.update_of_ne (by decide)]; exact h13_hp
    have hupd_hi : ∀ x, 300 ≤ x → Function.update m13 dvV (w0 dvV + 1) x = m13 x :=
      fun _ hx => shbUpdHi (by decide) hx
    have hsub1 : numW - (n - 1) = k.val + 1 := shbSubPred hn_pos hn_le
    refine ⟨m13, o0, rm13, hev_b, hr_b, h13_v, h13_b, shbSubPredLe hn_le,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by decide), h13_b, hb]
    · rw [Function.update_self, hv]; exact hsub1.symm
    · rw [hupd_hp]; exact shbPrefStepEq (f := vHeapSz) hn_pos hn_le hh
    · intro k' hk'
      rw [hsub1] at hk'
      dsimp only
      rw [hupd_hp]
      by_cases hlt : k'.val < k.val
      · obtain ⟨q0, q1, q2, qnb, qo, qi⟩ := hrows k' hlt
        have hre : ∀ d < 5, Function.update m13 dvV (w0 dvV + 1)
            (vTblP + 5 * k'.val + d) = w0 (vTblP + 5 * k'.val + d) := fun d hd =>
          have hx : 300 ≤ vTblP + 5 * k'.val + d := shbGeAdd2 hvt300 _ d
          have hx_nb : vTblP + 5 * k'.val + d < nBitsP := shbStrideLt k'.isLt hd hat_le_nb
          (hupd_hi _ hx).trans
            (hfr_b _ (shbGe32 hx) (shbNotMem300 shbBFGBody_lt300 hx)
              (Or.inl (shbStridePrev hlt hd))
              (Nat.ne_of_lt (lt_of_lt_of_le hx_nb (Nat.le_add_right _ _)))
              (Or.inl (lt_of_lt_of_le hx_nb hnb_le_nao))
              (Or.inl (lt_of_lt_of_le hx_nb hnb_cur)))
        have hnbe : Function.update m13 dvV (w0 dvV + 1) (nBitsP + k'.val) =
            w0 (nBitsP + k'.val) :=
          have hx : 300 ≤ nBitsP + k'.val := shbGeAdd hnb300 _
          have hx_nao : nBitsP + k'.val < naoP := shbAddLtOfLe le_rfl k'.isLt
          (hupd_hi _ hx).trans
            (hfr_b _ (shbGe32 hx) (shbNotMem300 shbBFGBody_lt300 hx)
              (Or.inr (shbGeAdd hrk5_nb _))
              (shbAddNe (Nat.ne_of_lt hlt))
              (Or.inl hx_nao) (Or.inl (lt_of_lt_of_le hx_nao hnao_cur)))
        have hmid : ∀ x, hpLoop0 ≤ x → x < w0 dvHeap →
            Function.update m13 dvV (w0 dvV + 1) x = w0 x := fun x hx1 hx2 =>
          have hx : 300 ≤ x := le_trans hl0_300 hx1
          (hupd_hi x hx).trans
            (hfr_b x (shbGe32 hx) (shbNotMem300 shbBFGBody_lt300 hx)
              (Or.inr (le_trans (le_trans hrk5_nb hnb_le_l0) hx1))
              (Nat.ne_of_gt (lt_of_lt_of_le hnbk_nao (le_trans hnao_le_l0 hx1)))
              (Or.inr hx1) (Or.inl hx2))
        rw [hre 3 (by decide), hre 4 (by decide)]
        refine ⟨(hre 0 (by decide)).trans q0, (hre 1 (by decide)).trans q1,
          (hre 2 (by decide)).trans q2, hnbe.trans qnb, fun ho => ?_, fun hi => ?_⟩
        · obtain ⟨o1, o2, hoj⟩ := qo ho
          exact ⟨o1, le_trans o2 hcur_next, fun j =>
            ⟨(hmid _ (shbGeAdd o1 _) (shbStrideLt0 j.isLt (by decide) o2)).trans (hoj j).1,
             (hmid _ (shbGeAdd2 o1 _ 1) (shbStrideLt j.isLt (by decide) o2)).trans (hoj j).2⟩⟩
        · obtain ⟨i1, i2, hij⟩ := qi hi
          exact ⟨i1, le_trans i2 hcur_next, fun j =>
            ⟨(hmid _ (shbGeAdd i1 _) (shbStrideLt0 j.isLt (by decide) i2)).trans (hij j).1,
             (hmid _ (shbGeAdd2 i1 _ 1) (shbStrideLt j.isLt (by decide) i2)).trans (hij j).2⟩⟩
      · have heq : k' = k := Fin.ext (shbEqOfLtSucc hk' hlt)
        subst heq
        have hpo300 : 300 ≤ w0 dvHeap + 2 * S'.outDeg w' := shbGeAdd hcur300 _
        obtain ⟨_, _, hpo_le, hpi_le⟩ := shbBFGHeapBnds hcur_hi
        rw [hupd_hi (vTblP + 5 * k.val + 3) (shbGeAdd hrk300 3), hr_3,
          hupd_hi (vTblP + 5 * k.val + 4) (shbGeAdd hrk300 4), hr_4]
        exact ⟨(hupd_hi _ hrk300).trans hr_0, (hupd_hi _ (shbGeAdd hrk300 1)).trans hr_1,
          (hupd_hi _ (shbGeAdd hrk300 2)).trans hr_2, (hupd_hi _ hnbk300).trans hr_nb,
          fun _ => ⟨hcur_lo, hpo_le, fun j =>
            ⟨(hupd_hi _ (shbGeAdd hcur300 _)).trans (hout j).1,
             (hupd_hi _ (shbGeAdd2 hcur300 _ 1)).trans (hout j).2⟩⟩,
          fun _ => ⟨shbGeAdd hcur_lo _, hpi_le, fun j =>
            ⟨(hupd_hi _ (shbGeAdd hpo300 _)).trans (hin j).1,
             (hupd_hi _ (shbGeAdd2 hpo300 _ 1)).trans (hin j).2⟩⟩⟩
    · intro k' hk'
      rw [hsub1] at hk'
      by_cases hlt : k'.val < k.val
      · obtain ⟨hnk0, hnk1⟩ := hnaos k' hlt
        have hk_ne : k' ≠ k := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
        refine ⟨fun j => ?_, fun j => ?_⟩
        · let ej := cA'.symm (S'.outSlots (cW k') j).1
          refine (hupd_hi _ (shbGeAdd hnao300 _)).trans
            ((hnao_fr _ (Nat.le_add_right _ _) (shbStrideLt0 ej.isLt (by decide) le_rfl)
              (fun j' h => ?_) (fun _ => shbEvenNeOdd _ _ _)).trans (hnk0 j))
          have harc : (S'.outSlots (cW k') j).1 = (S'.outSlots w' j').1 :=
            cA'.symm.injective (Fin.ext (shbTwoCancel h))
          have hsrc := congrArg sh'.src harc
          rw [(S'.outSlots (cW k') j).2, (S'.outSlots w' j').2] at hsrc
          exact hk_ne (cW.injective hsrc)
        · let ej := cA'.symm (S'.inSlots (cW k') j).1
          refine (hupd_hi _ (shbGeAdd2 hnao300 _ 1)).trans
            ((hnao_fr _ (shbGeAdd2 le_rfl _ 1) (shbStrideLt ej.isLt (by decide) le_rfl)
              (fun _ => shbOddNeEven _ _ _) (fun j' h => ?_)).trans (hnk1 j))
          have harc : (S'.inSlots (cW k') j).1 = (S'.inSlots w' j').1 :=
            cA'.symm.injective (Fin.ext (shbTwoCancel1 h))
          have hdst := congrArg sh'.dst harc
          rw [(S'.inSlots (cW k') j).2, (S'.inSlots w' j').2] at hdst
          exact hk_ne (cW.injective hdst)
      · have heq : k' = k := Fin.ext (shbEqOfLtSucc hk' hlt)
        subst heq
        exact ⟨fun j => (hupd_hi _ (shbGeAdd hnao300 _)).trans (hno j),
          fun j => (hupd_hi _ (shbGeAdd2 hnao300 _ 1)).trans (hni j)⟩
    · intro x hx hn r1 r2
      rw [hupd_hp] at r2
      rw [Function.update_of_ne (shbNeOfNotMem (by decide) hn)]
      exact (hfr_b x hx (shbSubMem shbBFGBody_sub_loop hn)
        (shbRgWiden (Nat.le_add_right _ _) hrk5_at r1)
        (shbRgNe (Nat.le_add_right _ _)
          (lt_of_lt_of_le hnbk_nao (le_trans hnao_cur hcur_next)) r2)
        (shbRgWiden hnb_le_nao (le_trans hcur_lo hcur_next) r2)
        (shbRgWiden hnb_cur le_rfl r2)).trans
        (hkeep x hx hn r1 (shbRgWiden le_rfl hcur_next r2))
  have hfc := shbFor0VCost w dvP2 numW (buildFGFromListsVertCost maxDeg w) (shbBFG174 maxDeg w)
  obtain ⟨wmF, omF, remF, hevF, hremF, hInvF⟩ :=
    evalMemStmt_hForRange_run (u := u) hw1 dvV dvVBnd
      (shbVIn h294 (by decide)) (shbVIn h294 (by decide)) (by decide)
      (eC 0) (eV dvP2) hBuildFGFromListsBody (buildFGFromListsVertCost maxDeg w - 174)
      (by decide) (by decide) trivial (shbVIn h294 (by decide))
      w11 om r11 0 numW hw11_lt trivial (evalHExpr_const (Nat.two_pow_pos w))
      (fun _ hw' => ⟨trivial, shbEvVar ((hw' dvP2 (by decide) (by decide)).trans h11_p2)⟩)
      (Nat.zero_le _) (shbHalfLt hw1 hNumW_half) Inv hfr_inv hinit hlo hstep
      (shbHeadLEq hfc hbo)
  have homF : omF = om := evalMemStmt_hForRange_om_eq hw1 shbBuildFGBody_noStoreOut hevF
  subst omF
  rcases hInvF with ⟨_, _, _, hF_hp, hF_rows, hF_naos, hF_keep⟩
  rw [Nat.sub_zero] at hF_hp hF_rows hF_naos
  have hF_reg : ∀ s, 32 ≤ s → s < 300 → s ∉ shbBFGLoopClobs → wmF s = w11 s :=
    fun s h1 h2 hn => hF_keep s h1 hn (Or.inl (shbLt300 h2 hvt300)) (Or.inl (shbLt300 h2 hnb300))
  have hp04 : ∀ d < 4, wmF (hpInit + d) = w11 (hpInit + d) := fun d hd =>
    have hx : 300 ≤ hpInit + d := shbGeAdd hinit300 d
    have hlt : hpInit + d < vTblP := shbAddLtOfLe le_rfl hd
    hF_keep _ (shbGe32 hx) (shbNotMem300 shbBFGLoop_lt300 hx)
      (Or.inl hlt) (Or.inl (lt_of_lt_of_le hlt hvt_le_nb))
  have hF_h2 : wmF (hpInit + 2) = vTblP := (hp04 2 (by decide)).trans h11_h2
  have hF_h3 : wmF (hpInit + 3) = aTblP := (hp04 3 (by decide)).trans h11_h3
  have hF_hp_lo : naoP + 2 * numA' ≤ wmF dvHeap := hF_hp ▸ Nat.le_add_right _ _
  have hF_hp_hi : wmF dvHeap ≤ naoP + 2 * numA' +
      ∑ k : Fin numW, 2 * (S'.outDeg (cW k) + S'.inDeg (cW k)) := by
    rw [hF_hp, finPrefixTake_full]
  have hlo_l0 : hpLo ≤ hpLoop0 := le_trans hLoInit (le_trans hinit_le_nb hnb_le_l0)
  refine ⟨wmF, remF, hcont wmF om remF hevF, shbTailLEq hfc hbo hremF,
    (hF_reg dvTmpFg (by decide) (by decide) (by decide)).trans h11_fg,
    (hF_reg dvWorkD (by decide) (by decide) (by decide)).trans h11_wd,
    (hF_reg dvWorkE (by decide) (by decide) (by decide)).trans h11_we,
    hF_hp_lo, hF_hp_hi, ?_, fun k => (hF_rows k k.isLt).2.2.2.1, ?_,
    fun x hx hn hrg =>
      (hF_keep x hx (shbSubMem shbBFGLoop_sub_all hn)
        (shbRgWiden hinit_le_vt (le_trans hat_le_l0 hF_hp_lo) hrg)
        (shbRgWiden hinit_le_nb le_rfl hrg)).trans
        (hfr011 x hx (shbSubMem shbBFGPro_sub_all hn)
          (shbRgWiden le_rfl (le_trans hnb_le_l0 hF_hp_lo) hrg))⟩
  · dsimp only [FGMem]
    rw [hF_h2, hF_h3]
    refine ⟨(hp04 0 (by decide)).trans h11_h0, (hp04 1 (by decide)).trans h11_h1,
      hLoInit, le_rfl, le_rfl, le_trans hnb_le_l0 hF_hp_lo, fun k => ?_, fun e => ?_⟩
    · obtain ⟨q0, q1, q2, _, qo, qi⟩ := hF_rows k k.isLt
      exact ⟨q0, q1, q2,
        fun ho => let ⟨o1, o2, hoj⟩ := qo ho; ⟨le_trans hlo_l0 o1, o2, hoj⟩,
        fun hi => let ⟨i1, i2, hij⟩ := qi hi; ⟨le_trans hlo_l0 i1, i2, hij⟩⟩
    · have ha : ∀ d < 3, wmF (aTblP + 3 * e.val + d) = w11 (aTblP + 3 * e.val + d) :=
        fun d hd =>
          have hx : 300 ≤ aTblP + 3 * e.val + d := shbGeAdd2 hat300 _ d
          hF_keep _ (shbGe32 hx) (shbNotMem300 shbBFGLoop_lt300 hx)
            (Or.inr (shbGeAdd2 le_rfl _ d)) (Or.inl (shbStrideLt e.isLt hd le_rfl))
      exact ⟨(ha 0 (by decide)).trans (h11_atbl e).1,
        (ha 1 (by decide)).trans (h11_atbl e).2.1,
        (ha 2 (by decide)).trans (h11_atbl e).2.2⟩
  · intro e
    refine ⟨?_, ?_⟩
    · let k0 := cW.symm (sh'.src (cA' e))
      let j0 := (S'.outSlots (cW k0)).symm ⟨cA' e, (cW.apply_symm_apply _).symm⟩
      have hs0 : (S'.outSlots (cW k0) j0).1 = cA' e :=
        congrArg Subtype.val ((S'.outSlots (cW k0)).apply_symm_apply _)
      have hna := (hF_naos k0 k0.isLt).1 j0
      rw [hs0, Equiv.symm_apply_apply] at hna
      exact ⟨k0, j0, hs0, hna⟩
    · let k1 := cW.symm (sh'.dst (cA' e))
      let j1 := (S'.inSlots (cW k1)).symm ⟨cA' e, (cW.apply_symm_apply _).symm⟩
      have hs1 : (S'.inSlots (cW k1) j1).1 = cA' e :=
        congrArg Subtype.val ((S'.inSlots (cW k1)).apply_symm_apply _)
      have hna := (hF_naos k1 k1.isLt).2 j1
      rw [hs1, Equiv.symm_apply_apply] at hna
      exact ⟨k1, j1, hs1, hna⟩

lemma fg_sum_outDeg_eq {sh : FGShape} (S : CanonSlots sh) {numV numA : ℕ}
    (cV : Fin numV ≃ sh.Pos) (cA : Fin numA ≃ sh.Arc) :
    ∑ i : Fin numV, S.outDeg (cV i) = numA := by
  have h1 : (∑ v : sh.Pos, S.outDeg v) = numA := by
    have hcard : Fintype.card (Σ v : sh.Pos, Fin (S.outDeg v)) = Fintype.card sh.Arc :=
      Fintype.card_congr <| (Equiv.sigmaCongrRight fun v => S.outSlots v).trans
        { toFun := fun ⟨_, e⟩ => e.1
          invFun := fun a => ⟨sh.src a, ⟨a, rfl⟩⟩
          left_inv := fun ⟨_, ⟨_, ha⟩⟩ => by subst ha; rfl
          right_inv := fun _ => rfl }
    simp only [Fintype.card_sigma, Fintype.card_fin, Fintype.card_congr cA.symm] at hcard
    exact hcard
  rw [← h1]
  exact Fintype.sum_equiv cV (fun i => S.outDeg (cV i)) S.outDeg fun _ => rfl

lemma fg_sum_inDeg_eq {sh : FGShape} (S : CanonSlots sh) {numV numA : ℕ}
    (cV : Fin numV ≃ sh.Pos) (cA : Fin numA ≃ sh.Arc) :
    ∑ i : Fin numV, S.inDeg (cV i) = numA := by
  have h1 : (∑ v : sh.Pos, S.inDeg v) = numA := by
    have hcard : Fintype.card (Σ v : sh.Pos, Fin (S.inDeg v)) = Fintype.card sh.Arc :=
      Fintype.card_congr <| (Equiv.sigmaCongrRight fun v => S.inSlots v).trans
        { toFun := fun ⟨_, e⟩ => e.1
          invFun := fun a => ⟨sh.dst a, ⟨a, rfl⟩⟩
          left_inv := fun ⟨_, ⟨_, ha⟩⟩ => by subst ha; rfl
          right_inv := fun _ => rfl }
    simp only [Fintype.card_sigma, Fintype.card_fin, Fintype.card_congr cA.symm] at hcard
    exact hcard
  rw [← h1]
  exact Fintype.sum_equiv cV (fun i => S.inDeg (cV i)) S.inDeg fun _ => rfl

def hFillIdArr (dstPtrE cntE : HExpr) : MemStmt :=
  mSeqList
    [ hAssign dvTmpA dstPtrE,
      hForRange dvI dvIBnd (eC 0) cntE (hStore (eAdd (eV dvTmpA) (eV dvI)) (eV dvI)) ]

lemma hFillIdArr_allSlotsLt (w : ℕ) (dE cE : HExpr)
    (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w) (hdD : dE.depth ≤ 32) (hcD : cE.depth ≤ 32)
    (hdV : dE.VarsIn 32 (2 ^ w)) (hcV : cE.VarsIn 32 (2 ^ w)) :
    (hFillIdArr dE cE).AllSlotsLt (2 ^ w) := by
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact hAssign_allSlotsLt w dvTmpA _ (shbSLt h294 (by decide)) h32 hdD hdV
  · refine hForRange_allSlotsLt w dvI dvIBnd _ _ _ h32
      (shbVIn h294 (by decide)) (shbSLt h294 (by decide))
      (by decide) hcD trivial hcV ?_
    exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide)
      ⟨shbVIn h294 (by decide), shbVIn h294 (by decide)⟩ (shbVIn h294 (by decide))

lemma hFillIdArr_maxConst {Bnd : ℕ} {dE cE : HExpr} (h1 : 1 < Bnd)
    (hd : dE.maxConst < Bnd) (hc : cE.maxConst < Bnd) :
    (hFillIdArr dE cE).maxConst < Bnd := by
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · simp [hAssign_maxConst, hd]
  · rw [hForRange_maxConst]
    refine max_lt (by simp [HExpr.maxConst]; omega) (max_lt hc (max_lt h1 ?_))
    simp [hStore_maxConst, HExpr.maxConst]; omega

lemma hFillIdArr_noStoreOut (dE cE : HExpr) : (hFillIdArr dE cE).NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact hAssign_noStoreOut _ _
  · exact hForRange_noStoreOut _ _ _ _ (hStore_noStoreOut _ _)

def fillIdStepCost : ℕ := 318

def fillIdArrClobs : List ℕ := [dvTmpA, dvI, dvIBnd]

lemma evalMemStmt_hFillIdArr {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w)
    (dE cE : HExpr) (hdD : dE.depth ≤ 32) (hcD : cE.depth ≤ 32)
    (hdV : dE.VarsIn 32 (2 ^ w)) (hcV : cE.VarsIn 32 (2 ^ w))
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (dstPtr cnt : ℕ) (h32_dst : 0 < cnt → 300 ≤ dstPtr)
    (hDst_w : 0 < cnt → dstPtr + cnt < 2 ^ w) (hCnt_w : cnt < 2 ^ w)
    (hdL : dE.LoadsGe 32 w R A Dc wm ∧ evalHExpr w R A Dc wm dE = some dstPtr)
    (hcL : ∀ wm', (∀ a, 32 ≤ a → a ≠ dvTmpA → a ≠ dvI → wm' a = wm a) →
      cE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' cE = some cnt)
    {rem : ℕ} (hrem : 200 + hExprCost w dE + hExprCost w cE + cnt * fillIdStepCost ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hFillIdArr dE cE) wm om rem = some (wm', om, rem') ∧
      rem - (200 + hExprCost w dE + hExprCost w cE + cnt * fillIdStepCost) ≤ rem' ∧
      (∀ k : Fin cnt, wm' (dstPtr + k.val) = k.val) ∧
      (∀ x, 32 ≤ x → x ∉ fillIdArrClobs → (x < dstPtr ∨ dstPtr + cnt ≤ x) → wm' x = wm x) := by
  have hw1 : 1 ≤ w := by omega
  obtain ⟨wm1, rem1, hev1, hrem1, hwm1_lt, hv1, hfr1⟩ :=
    shbAssign R A u Dc hw1 dvTmpA dE (hExprCost w dE + 24) om rem hwm hdD hdV
      hdL.1 hdL.2 le_rfl (by omega)
  have hcL1 : ∀ wm', (∀ a, 32 ≤ a → a ≠ dvI → wm' a = wm1 a) →
      cE.LoadsGe 32 w R A Dc wm' ∧ evalHExpr w R A Dc wm' cE = some cnt :=
    fun wm' hw' => hcL wm' fun a ha hta hi => (hw' a ha hi).trans (hfr1 a ha hta)
  let body := hStore (eAdd (eV dvTmpA) (eV dvI)) (eV dvI)
  by_cases hcnt0 : cnt = 0
  · subst hcnt0
    obtain ⟨wm2, rem2, hev2, hrem2, hfr2⟩ :=
      shbForRangeZero R A u Dc hw1 dvI dvIBnd (by decide) (by decide) cE body hcD hcV
        wm1 om rem1 hwm1_lt hcL1 (by omega)
    exact ⟨wm2, rem2, hMemStmt_seq_eq hw1 hwm hev1 hev2, by omega, fun k => Fin.elim0 k,
      fun x hx hnot _ =>
        (hfr2 x hx (shbNeOfNotMem (by decide) hnot) (shbNeOfNotMem (by decide) hnot)).trans
          (hfr1 x hx (shbNeOfNotMem (by decide) hnot))⟩
  have hc_pos : 0 < cnt := Nat.pos_of_ne_zero hcnt0
  have hd32 := h32_dst hc_pos; have hdw := hDst_w hc_pos
  have h294 : 294 ≤ 2 ^ w := by omega
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun n w0 =>
    n ≤ cnt ∧ w0 dvIBnd = cnt ∧ w0 dvI = cnt - n ∧ w0 dvTmpA = dstPtr ∧
    (∀ k : Fin cnt, k.val < cnt - n → w0 (dstPtr + k.val) = k.val) ∧
    (∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd] → (x < dstPtr ∨ dstPtr + (cnt - n) ≤ x) → w0 x = wm1 x)
  have hfr_inv : ∀ n w1 w2, (∀ x, 32 ≤ x → w1 x = w2 x) → Inv n w1 → Inv n w2 := by
    intro n w1 w2 heq ⟨hn, hb, hi, hta, hk, hf⟩
    exact ⟨hn, (heq dvIBnd (by decide)).symm.trans hb, (heq dvI (by decide)).symm.trans hi,
      (heq dvTmpA (by decide)).symm.trans hta,
      fun k hkl => (heq _ (by omega)).symm.trans (hk k hkl),
      fun x hx hnot hrg => (heq x hx).symm.trans (hf x hx hnot hrg)⟩
  obtain ⟨wm2, om2, rem2, hev2, hrem2, hInv2⟩ :=
    evalMemStmt_hForRange_run (u := u) hw1 dvI dvIBnd
      (shbVIn h294 (by decide)) (shbVIn h294 (by decide)) (by decide)
      (eC 0) cE body 144 (by decide) hcD trivial hcV wm1 om rem1 0 cnt
      hwm1_lt trivial (evalHExpr_const (Nat.two_pow_pos w)) hcL1 (Nat.zero_le _) hCnt_w
      Inv hfr_inv
      (fun w0 hw0 => by
        refine ⟨Nat.sub_le _ _, ?_, ?_, ?_, fun k hk => by omega, fun x hx hnot _ => ?_⟩
        · rw [hw0 dvIBnd (by decide), Function.update_self]
        · rw [hw0 dvI (by decide), Function.update_of_ne (by decide), Function.update_self]; omega
        · rw [hw0 dvTmpA (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), hv1]
        · rw [hw0 x hx, Function.update_of_ne (shbNeOfNotMem (by decide) hnot),
            Function.update_of_ne (shbNeOfNotMem (by decide) hnot)])
      (fun _ _ ⟨hn, hb, hi, _⟩ => ⟨hb, hi, fun _ => by omega⟩)
      (fun n w0 om0 rem0 hn ⟨hn_le, hb, hi, hta, hk, hf⟩ hw0 hrem0 => by
        let m := cnt - n
        have h0_i : w0 dvI = m := hi
        obtain ⟨w1, r1, hevA, hremA, _, hvA, hfrA⟩ :=
          shbStoreAddVV R A u Dc hw1 h294 dvTmpA dvI dvI (by decide) (by decide) (by decide)
            om0 rem0 hw0 hta h0_i (by omega) h0_i hrem0
        have h1_i : w1 dvI = w0 dvI := hfrA dvI (by decide) (by dsimp [dvI]; omega)
        have h1_b : w1 dvIBnd = w0 dvIBnd := hfrA dvIBnd (by decide) (by dsimp [dvIBnd]; omega)
        refine ⟨w1, om0, r1, hevA, hremA, h1_i, h1_b, by omega, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Function.update_of_ne (by decide), h1_b, hb]
        · rw [Function.update_self, hi]; omega
        · rw [Function.update_of_ne (by decide)]
          exact (hfrA dvTmpA (by decide) (by dsimp [dvTmpA]; omega)).trans hta
        · intro k hkl
          rw [Function.update_of_ne (by dsimp [dvI]; omega)]
          by_cases hlt : k.val < m
          · exact (hfrA _ (by omega) (by omega)).trans (hk k hlt)
          · have keq : k.val = m := by omega
            rw [keq]; exact hvA
        · intro x hx hnot hrg
          rw [Function.update_of_ne (shbNeOfNotMem (by decide) hnot)]
          exact (hfrA x hx (by omega)).trans (hf x hx hnot (by omega)))
      (by dsimp only [fillIdStepCost, hExprCost] at hrem ⊢; omega)
  have hom2 : om2 = om := evalMemStmt_hForRange_om_eq hw1 (hStore_noStoreOut _ _) hev2
  subst hom2
  obtain ⟨_, _, _, _, hk2, hf2⟩ := hInv2
  rw [Nat.sub_zero] at hk2 hf2
  dsimp only [fillIdStepCost, hExprCost] at hrem hrem2 ⊢
  exact ⟨wm2, rem2, hMemStmt_seq_eq hw1 hwm hev1 hev2, by omega,
    fun k => hk2 k k.isLt,
    fun x hx hnot hrg => (hf2 x hx (shbSubMem (by decide) hnot) hrg).trans
      (hfr1 x hx (shbNeOfNotMem (by decide) hnot))⟩

lemma finPrefixTake_mono {m : ℕ} (w : Fin m → ℕ) {a b : ℕ} (hab : a ≤ b) :
    finPrefixTake w a ≤ finPrefixTake w b := by
  dsimp only [finPrefixTake]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs <;> omega

lemma finPrefixTake_add_le {m : ℕ} (w : Fin m → ℕ) (i : Fin m) :
    finPrefixTake w i.val + w i ≤ ∑ j : Fin m, w j := by
  have h : finPrefixTake w (i.val + 1) = finPrefixTake w i.val + w i :=
    finPrefixTake_succ w i.isLt
  exact h ▸ finPrefixTake_le w (i.val + 1)

lemma fin_finPrefixTake_decomp {m : ℕ} (w : Fin m → ℕ)
    (q : Fin (finPrefixTake w m)) :
    ∃ i : Fin m, ∃ j, j < w i ∧ q.val = finPrefixTake w i.val + j := by
  have haux : ∀ k, k ≤ m → ∀ {idx : ℕ}, idx < finPrefixTake w k →
      ∃ i : Fin m, i.val < k ∧ ∃ j, j < w i ∧ idx = finPrefixTake w i.val + j := by
    intro k
    induction k with
    | zero => intro _ _ h0; rw [finPrefixTake_zero] at h0; omega
    | succ k ih =>
      intro hk idx hidx
      rw [finPrefixTake_succ w (by omega)] at hidx
      by_cases hlt : idx < finPrefixTake w k
      · obtain ⟨i, hi, j, hj, heq⟩ := ih (by omega) hlt
        exact ⟨i, by omega, j, hj, heq⟩
      · exact ⟨⟨k, by omega⟩, Nat.lt_succ_self k, idx - finPrefixTake w k,
          by omega, by dsimp only; omega⟩
  obtain ⟨i, _, j, hj, heq⟩ := haux m le_rfl q.isLt
  exact ⟨i, j, hj, heq⟩

lemma finPrefixTake_eq_finPrefixOff {m : ℕ} (w : Fin m → ℕ) (i : Fin m) :
    finPrefixTake w i.val = finPrefixOff w i :=
  (finPrefixOff_eq_finPrefixTake w i).symm

lemma evalMemStmt_hStore_simp {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 2 ≤ w)
    {wm om : ℕ → ℕ} {rem : ℕ} {addrE valE : HExpr} {addr val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (h1 : addrE.depth ≤ 32) (h2 : 1 + valE.depth ≤ 32)
    (hv1 : addrE.VarsIn 32 (2 ^ w)) (hv2 : valE.VarsIn 32 (2 ^ w))
    (hl1 : addrE.LoadsGe 32 w R A Dc wm) (hl2 : valE.LoadsGe 32 w R A Dc wm)
    (he1 : evalHExpr w R A Dc wm addrE = some addr)
    (he2 : evalHExpr w R A Dc wm valE = some val)
    (hrem : hExprCost w addrE + hExprCost w valE + 30 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hStore addrE valE) wm om rem = some (wm', om, rem') ∧
      rem - (hExprCost w addrE + hExprCost w valE + 30) ≤ rem' ∧
      wm' addr = val ∧ (∀ x, 32 ≤ x → x ≠ addr → wm' x = wm x) :=
  evalMemStmt_hStore (by omega) h1 h2 hv1 hv2 hwm hl1 hl2 he1 he2 hrem

lemma list_flatMap_finRange_take {α : Type*} {n : ℕ} (f : Fin n → List α)
    {m : ℕ} (hm : m < n) :
    ((List.finRange (m + 1)).map fun i => f ⟨i.val, by omega⟩).flatten =
      ((List.finRange m).map fun i => f ⟨i.val, by omega⟩).flatten ++ f ⟨m, hm⟩ := by
  rw [List.finRange_succ_last, List.map_append, List.flatten_append]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.map_map, Function.comp_def, Fin.val_castSucc, Fin.val_last]

lemma list_flatten_finRange_len {α : Type*} {n : ℕ} (segs : Fin n → List α) :
    ∀ m (hm : m ≤ n),
      ((List.finRange m).map fun i => segs ⟨i.val, by omega⟩).flatten.length =
        finPrefixTake (fun i => (segs i).length) m
  | 0, _ => by rw [finPrefixTake_zero]; simp
  | m + 1, hm => by
    rw [list_flatMap_finRange_take segs (by omega), List.length_append,
      list_flatten_finRange_len segs m (by omega),
      finPrefixTake_succ (fun i => (segs i).length) (by omega)]

lemma list_flatten_finRange_getElem {α : Type*} {n : ℕ} (segs : Fin n → List α) :
    ∀ m (hm : m ≤ n) (idx : ℕ)
      (hidx : idx < finPrefixTake (fun i => (segs i).length) m)
      (i1 : ℕ) (hi1 : i1 < m) (j1 : ℕ) (hj1 : j1 < (segs ⟨i1, by omega⟩).length),
      idx = finPrefixTake (fun i => (segs i).length) i1 + j1 →
      (((List.finRange m).map fun i => segs ⟨i.val, by omega⟩).flatten)[idx]'(by
        rw [list_flatten_finRange_len segs m hm]; exact hidx) =
        (segs ⟨i1, by omega⟩)[j1]'hj1
  | 0, _, _, _, _, hi1, _, _, _ => by omega
  | m + 1, hm, idx, hidx, i1, hi1, j1, hj1, heq => by
    have hfl := list_flatMap_finRange_take segs (show m < n by omega)
    have hpre_l := list_flatten_finRange_len segs m (by omega)
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem, hfl]
    by_cases hlt_m : i1 < m
    · have hidx_lt : idx <
          ((List.finRange m).map fun i => segs ⟨i.val, by omega⟩).flatten.length := by
        rw [hpre_l]
        have h2 := finPrefixTake_mono (fun i => (segs i).length) (show i1 + 1 ≤ m by omega)
        rw [finPrefixTake_succ (fun i => (segs i).length) (by omega)] at h2
        omega
      rw [List.getElem?_append_left hidx_lt, List.getElem?_eq_getElem hidx_lt]
      exact congrArg some (list_flatten_finRange_getElem segs m (by omega) idx
        (hidx_lt.trans_eq hpre_l) i1 hlt_m j1 hj1 heq)
    · have heq_m : i1 = m := by omega
      subst i1
      have hge : ((List.finRange m).map fun i =>
          segs ⟨i.val, by omega⟩).flatten.length ≤ idx := by rw [hpre_l, heq]; omega
      rw [List.getElem?_append_right hge]
      have hidx_sub : idx - ((List.finRange m).map fun i =>
          segs ⟨i.val, by omega⟩).flatten.length = j1 := by rw [hpre_l, heq]; omega
      rw [hidx_sub, List.getElem?_eq_getElem hj1]

end MemStmtDiag

end Superlinear.CompressionBridge
