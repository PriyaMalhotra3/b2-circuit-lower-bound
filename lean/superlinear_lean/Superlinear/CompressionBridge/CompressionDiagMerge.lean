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

public import Superlinear.CompressionBridge.CompressionDiagMergePart1

/-!
# Compression-to-Diag `flatStep_merge` Compiler (`hBuildMerge`, `§4B.3b.2b`, Part 2)
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

section MemStmtDiag

/-! ##### Private micro-lemmas for `hBuildMerge` execution and arithmetic -/

private lemma mg2VIn {hi s : ℕ} (hhi : 300 ≤ hi) (hs : 32 ≤ s ∧ s < 300) :
    (eV s).VarsIn 32 hi :=
  ⟨hs.1, lt_of_lt_of_le hs.2 hhi⟩

private lemma mg2AllCons {P : MemStmt → Prop} {s : MemStmt} {ss : List MemStmt}
    (h1 : P s) (h2 : ∀ x ∈ ss, P x) : ∀ x ∈ s :: ss, P x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | h
  · exact h1
  · exact h2 x h

private lemma mg2AllNil {P : MemStmt → Prop} : ∀ x ∈ ([] : List MemStmt), P x :=
  fun _ h => nomatch h

private lemma mg2NotMem300 {l : List ℕ} (hl : ∀ x ∈ l, x < 300) {x : ℕ} (hx : 300 ≤ x) :
    x ∉ l := fun h => by have := hl x h; omega

private lemma mg2SubMem {l1 l2 : List ℕ} (hsub : ∀ x ∈ l1, x ∈ l2) {x : ℕ}
    (hx : x ∉ l2) : x ∉ l1 := fun h => hx (hsub x h)

private lemma mg2NeOfNotMem {l : List ℕ} {x y : ℕ} (hy : y ∈ l) (hx : x ∉ l) : x ≠ y :=
  fun h => hx (h ▸ hy)

private lemma mg2W9 {w : ℕ} (hw : 9 ≤ w) : 1 ≤ w ∧ 2 ≤ w ∧ 3 ≤ w ∧ 300 ≤ 2 ^ w := by
  have h512 : 512 ≤ 2 ^ w :=
    le_trans (by decide : 512 ≤ 2 ^ 9) (Nat.pow_le_pow_right (by decide) hw)
  exact ⟨by omega, by omega, by omega, by omega⟩

private lemma mg2HalfLt {w x : ℕ} (hw : 1 ≤ w) (hx : x < 2 ^ (w - 1)) : x < 2 ^ w :=
  lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))

private lemma mg2LtOf3Mul {a b : ℕ} (h : 3 * a < b) : a < b := by omega
private lemma mg2Ge32 {p : ℕ} (hp : 300 ≤ p) : 32 ≤ p := le_trans (by decide) hp
private lemma mg2GeAdd {k a : ℕ} (ha : k ≤ a) (b : ℕ) : k ≤ a + b :=
  le_trans ha (Nat.le_add_right a b)
private lemma mg2GeAdd2 {k a : ℕ} (ha : k ≤ a) (b c : ℕ) : k ≤ a + b + c :=
  mg2GeAdd (mg2GeAdd ha b) c
private lemma mg2Lt300 {s p : ℕ} (hs : s < 300) (hp : 300 ≤ p) : s < p :=
  lt_of_lt_of_le hs hp
private lemma mg2Ne300 {s p : ℕ} (hs : s < 300) (hp : 300 ≤ p) : s ≠ p :=
  Nat.ne_of_lt (lt_of_lt_of_le hs hp)
private lemma mg2Ne300' {s p : ℕ} (hs : s < 300) (hp : 300 ≤ p) : p ≠ s :=
  Nat.ne_of_gt (lt_of_lt_of_le hs hp)

private lemma mg2UpdHi {f : ℕ → ℕ} {s v x : ℕ} (hs : s < 300) (hx : 300 ≤ x) :
    Function.update f s v x = f x :=
  Function.update_of_ne (mg2Ne300' hs hx) _ _

private lemma mg2FrReg {w1 w2 : ℕ → ℕ} {p s : ℕ}
    (hf : ∀ a, 32 ≤ a → a ≠ p → w2 a = w1 a) (hp : 300 ≤ p)
    (hs : 32 ≤ s ∧ s < 300) : w2 s = w1 s :=
  hf s hs.1 (mg2Ne300 hs.2 hp)

private lemma mg2FrRegRg {w1 w2 : ℕ → ℕ} {lo hi s : ℕ}
    (hf : ∀ a, 32 ≤ a → (a < lo ∨ hi ≤ a) → w2 a = w1 a) (hlo : 300 ≤ lo)
    (hs : 32 ≤ s ∧ s < 300) : w2 s = w1 s :=
  hf s hs.1 (Or.inl (mg2Lt300 hs.2 hlo))

private lemma mg2FrHeap {w1 w2 : ℕ → ℕ} {dst x : ℕ}
    (hf : ∀ a, 32 ≤ a → a ≠ dst → w2 a = w1 a) (hdst : dst < 300) (hx : 300 ≤ x) :
    w2 x = w1 x :=
  hf x (mg2Ge32 hx) (mg2Ne300' hdst hx)

private lemma mg2AddLtOfLe {p a b hi : ℕ} (h : p + b ≤ hi) (hab : a < b) : p + a < hi := by omega
private lemma mg2LtOfAddLt {a b hi : ℕ} (h : a + b < hi) : a < hi := by omega
private lemma mg2LeOfAddLe {a b hi : ℕ} (h : a + b ≤ hi) : a ≤ hi := by omega
private lemma mg2AddNe {p a b : ℕ} (h : a ≠ b) : p + a ≠ p + b := by omega

private lemma mg2StrideLe {p s i n hi : ℕ} (hi_lt : i < n) (hend : p + s * n ≤ hi) :
    p + s * i + s ≤ hi := by
  have hm : s * (i + 1) ≤ s * n := Nat.mul_le_mul_left s hi_lt
  rw [Nat.mul_add, Nat.mul_one] at hm
  omega

private lemma mg2StrideLt {p s i n d hi : ℕ} (hi_lt : i < n) (hd : d < s)
    (hend : p + s * n ≤ hi) : p + s * i + d < hi :=
  mg2AddLtOfLe (mg2StrideLe hi_lt hend) hd

private lemma mg2StrideLt0 {p s i n hi : ℕ} (hi_lt : i < n) (hs : 0 < s)
    (hend : p + s * n ≤ hi) : p + s * i < hi :=
  mg2StrideLt hi_lt hs hend

private lemma mg2StridePrev {p s i j d : ℕ} (hij : i < j) (hd : d < s) :
    p + s * i + d < p + s * j :=
  mg2StrideLt hij hd le_rfl

private lemma mg2RgWiden {x lo1 hi1 lo2 hi2 : ℕ} (h1 : lo1 ≤ lo2) (h2 : hi2 ≤ hi1)
    (h : x < lo1 ∨ hi1 ≤ x) : x < lo2 ∨ hi2 ≤ x := by omega

private lemma mg2RgNe {x lo hi p : ℕ} (h1 : lo ≤ p) (h2 : p < hi)
    (h : x < lo ∨ hi ≤ x) : x ≠ p := by omega

private lemma mg2SubLt {m n : ℕ} (hn : 0 < n) (hle : n ≤ m) : m - n < m := by omega
private lemma mg2SubPred {m n : ℕ} (hn : 0 < n) (hle : n ≤ m) :
    m - (n - 1) = m - n + 1 := by omega
private lemma mg2SubPredLe {m n : ℕ} (hle : n ≤ m) : n - 1 ≤ m := by omega
private lemma mg2EqOfLtSucc {a b : ℕ} (h1 : a < b + 1) (h2 : ¬ a < b) : a = b := by omega
private lemma mg2SubDiffLt {j a b : ℕ} (h1 : j < a + b) (h2 : ¬ j < a) : j - a < b := by omega
private lemma mg2MulD3 (p a b : ℕ) : p + 3 * a + 3 * b = p + 3 * (a + b) := by omega
private lemma mg2MulSub3 {p j a : ℕ} (h : ¬ j < a) :
    p + 3 * j = p + 3 * a + 3 * (j - a) := by omega
private lemma mg2LtOfAdd3 {p a b hi : ℕ} (h : p + 3 * (a + b) < hi) : a + b < hi := by omega
private lemma mg2SubAdd174 {c : ℕ} (h : 174 ≤ c) : c - 174 + 174 = c := by omega

private lemma mg2HpF0Eq (h0 nA nA' nW : ℕ) :
    h0 + nA + 3 * nA' + 2 * nW + 2 * nW + nW = h0 + nA + 3 * nA' + 5 * nW := by omega

private lemma mg2HpFGEq (h0 nA nA' nW s1 : ℕ) :
    h0 + nA + 3 * nA' + 2 * nW + 2 * nW + nW + s1 =
      h0 + (nA + 3 * nA' + 5 * nW + s1) := by omega

private lemma mg2HpP1Eq (h0 nA nA' nW s1 : ℕ) :
    h0 + nA + 3 * nA' + 5 * nW + s1 = h0 + (nA + 3 * nA' + 5 * nW + s1) := by omega

private lemma mg2HpFGSzEq (p nW nA' s2 : ℕ) :
    p + 4 + 5 * nW + 3 * nA' + nW + 2 * nA' + s2 =
      p + (4 + 5 * nW + 3 * nA' + nW + 2 * nA' + s2) := by omega

private lemma mg2HpAddAssoc3 (p a b : ℕ) : p + a + b = p + (a + b) := Nat.add_assoc p a b

private lemma mg2RemInit {sum tot r0 : ℕ} (hsum : sum ≤ tot) (hrem : tot ≤ r0) :
    sum + (r0 - tot) ≤ r0 := by omega
private lemma mg2HeadS {a b s r : ℕ} (h : (a + b) + s ≤ r) : a ≤ r := by omega
private lemma mg2TailS {a b s r0 r1 : ℕ} (h : (a + b) + s ≤ r0) (hr : r0 - a ≤ r1) :
    b + s ≤ r1 := by omega
private lemma mg2HeadL {a s r : ℕ} (h : a + s ≤ r) : a ≤ r := by omega
private lemma mg2TailL {a s r0 r1 : ℕ} (h : a + s ≤ r0) (hr : r0 - a ≤ r1) : s ≤ r1 := by omega

private lemma mg2GetEq {α : Type*} {l1 l2 : List α} (hl : l1 = l2) {i : ℕ}
    (h1 : i < l1.length) (h2 : i < l2.length) : l1[i]'h1 = l2[i]'h2 := by
  subst hl; rfl

private lemma mg2GetMapFinAppendL {α : Type*} {m n : ℕ} (f : Fin m → α) (g : Fin n → α)
    {l : List α} (hl : l = (List.finRange m).map f ++ (List.finRange n).map g)
    (j : Fin l.length) (hj : j.val < m) : l[j.val]'j.isLt = f ⟨j.val, hj⟩ := by
  rcases j with ⟨jv, hjv⟩
  dsimp only at hj ⊢
  subst hl
  have h1 : jv < ((List.finRange m).map f).length := by
    rw [List.length_map, List.length_finRange]; exact hj
  rw [List.getElem_append_left h1, List.getElem_map, List.getElem_finRange]
  exact congrArg f (Fin.ext rfl)

private lemma mg2GetMapFinAppendR {α : Type*} {m n : ℕ} (f : Fin m → α) (g : Fin n → α)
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

private lemma mg2EvVar {w R A : ℕ} {Dc wm : ℕ → ℕ} {s v : ℕ} (h : wm s = v) :
    evalHExpr w R A Dc wm (eV s) = some v := by
  rw [evalHExpr_var, h]

private lemma mg2EvAddC {w R A : ℕ} {Dc wm : ℕ → ℕ} {s c sv : ℕ}
    (hs : wm s = sv) (hc : c < 2 ^ w) (hsum : sv + c < 2 ^ w) :
    evalHExpr w R A Dc wm (eAdd (eV s) (eC c)) = some (sv + c) :=
  evalHExpr_add (mg2EvVar hs) (evalHExpr_const hc) hsum

private lemma mg2EvAddV {w R A : ℕ} {Dc wm : ℕ → ℕ} {s1 s2 v1 v2 : ℕ}
    (h1 : wm s1 = v1) (h2 : wm s2 = v2) (hsum : v1 + v2 < 2 ^ w) :
    evalHExpr w R A Dc wm (eAdd (eV s1) (eV s2)) = some (v1 + v2) :=
  evalHExpr_add (mg2EvVar h1) (mg2EvVar h2) hsum

private lemma mg2EvAddMul {w R A : ℕ} {Dc wm : ℕ → ℕ} {b c i bv iv : ℕ}
    (hb : wm b = bv) (hi : wm i = iv) (hc : c < 2 ^ w)
    (hiv : iv < 2 ^ (w - 1)) (hsum : bv + c * iv < 2 ^ w) :
    evalHExpr w R A Dc wm (eAdd (eV b) (eMul (eC c) (eV i))) = some (bv + c * iv) :=
  evalHExpr_add (mg2EvVar hb)
    (evalHExpr_mul (evalHExpr_const hc) (mg2EvVar hi) (by omega) hiv) hsum

private lemma mg2EvAddMulC {w R A : ℕ} {Dc wm : ℕ → ℕ} {b c i d bv iv : ℕ}
    (hb : wm b = bv) (hi : wm i = iv) (hc : c < 2 ^ w) (hd : d < 2 ^ w)
    (hiv : iv < 2 ^ (w - 1)) (hsum : bv + c * iv + d < 2 ^ w) :
    evalHExpr w R A Dc wm (eAdd (eAdd (eV b) (eMul (eC c) (eV i))) (eC d)) =
      some (bv + c * iv + d) :=
  evalHExpr_add (mg2EvAddMul hb hi hc hiv (by omega)) (evalHExpr_const hd) hsum

private lemma mg2Assign {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w)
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

private lemma mg2AssignC {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w)
    (dst c : ℕ) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ)
    (hwm : ∀ a, wm a < 2 ^ w) (hc : c < 2 ^ w) (hrem : 42 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eC c)) wm om rem = some (wm', om, rem') ∧
      rem - 42 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = c ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  mg2Assign R A u Dc hw dst (eC c) 42 om rem hwm (by simp [HExpr.depth])
    trivial trivial (evalHExpr_const hc) (by dsimp only [hExprCost]; omega) hrem

private lemma mg2AssignV {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (h300 : 300 ≤ 2 ^ w)
    (dst s : ℕ) (hs : 32 ≤ s ∧ s < 300) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hv : wm s = val) (hrem : 48 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eV s)) wm om rem = some (wm', om, rem') ∧
      rem - 48 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  mg2Assign R A u Dc hw dst (eV s) 48 om rem hwm (by simp [HExpr.depth])
    (mg2VIn h300 hs) trivial (mg2EvVar hv) (by dsimp only [hExprCost]; omega) hrem

private lemma mg2AssignAddV {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (h300 : 300 ≤ 2 ^ w)
    (dst s1 s2 : ℕ) (hs1 : 32 ≤ s1 ∧ s1 < 300) (hs2 : 32 ≤ s2 ∧ s2 < 300)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {v1 v2 : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (h1 : wm s1 = v1) (h2 : wm s2 = v2) (hsum : v1 + v2 < 2 ^ w)
    (hrem : 114 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eAdd (eV s1) (eV s2))) wm om rem =
        some (wm', om, rem') ∧
      rem - 114 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = v1 + v2 ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  mg2Assign R A u Dc hw dst (eAdd (eV s1) (eV s2)) 114 om rem hwm (by simp [HExpr.depth])
    ⟨mg2VIn h300 hs1, mg2VIn h300 hs2⟩ ⟨trivial, trivial⟩ (mg2EvAddV h1 h2 hsum)
    (by dsimp only [hExprCost]; omega) hrem

private lemma mg2AssignAddMul {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (h300 : 300 ≤ 2 ^ w)
    (dst b c i : ℕ) (hb : 32 ≤ b ∧ b < 300) (hi : 32 ≤ i ∧ i < 300)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {bv iv : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hbv : wm b = bv) (hiv : wm i = iv) (hc : c < 2 ^ w)
    (hih : iv < 2 ^ (w - 1)) (hsum : bv + c * iv < 2 ^ w) (hrem : 66 * w + 204 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eAdd (eV b) (eMul (eC c) (eV i)))) wm om rem =
        some (wm', om, rem') ∧
      rem - (66 * w + 204) ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = bv + c * iv ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  mg2Assign R A u Dc hw dst (eAdd (eV b) (eMul (eC c) (eV i))) (66 * w + 204) om rem hwm
    (by simp [HExpr.depth]) ⟨mg2VIn h300 hb, ⟨trivial, mg2VIn h300 hi⟩⟩
    ⟨trivial, ⟨trivial, trivial⟩⟩ (mg2EvAddMul hbv hiv hc hih hsum)
    (by dsimp only [hExprCost]; omega) hrem

private lemma mg2AssignLoadAddC {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w)
    (h300 : 300 ≤ 2 ^ w) (dst s c : ℕ) (hs : 32 ≤ s ∧ s < 300)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {sv val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hv : wm s = sv) (hc : c < 2 ^ w) (h32 : 32 ≤ sv + c)
    (hsum : sv + c < 2 ^ w) (hmem : wm (sv + c) = val) (hrem : 138 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eLoad (eAdd (eV s) (eC c)))) wm om rem =
        some (wm', om, rem') ∧
      rem - 138 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  have ha := mg2EvAddC (R := R) (A := A) (Dc := Dc) hv hc hsum
  mg2Assign R A u Dc hw dst (eLoad (eAdd (eV s) (eC c))) 138 om rem hwm (by simp [HExpr.depth])
    ⟨mg2VIn h300 hs, trivial⟩ ⟨⟨trivial, trivial⟩, sv + c, ha, h32⟩
    ((evalHExpr_load ha).trans (congrArg some hmem))
    (by dsimp only [hExprCost]; omega) hrem

private lemma mg2AssignLoadAddV {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w)
    (h300 : 300 ≤ 2 ^ w) (dst s1 s2 : ℕ) (hs1 : 32 ≤ s1 ∧ s1 < 300) (hs2 : 32 ≤ s2 ∧ s2 < 300)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {v1 v2 val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (h1 : wm s1 = v1) (h2 : wm s2 = v2) (h32 : 32 ≤ v1 + v2)
    (hsum : v1 + v2 < 2 ^ w) (hmem : wm (v1 + v2) = val) (hrem : 144 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eLoad (eAdd (eV s1) (eV s2)))) wm om rem =
        some (wm', om, rem') ∧
      rem - 144 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  have ha := mg2EvAddV (R := R) (A := A) (Dc := Dc) h1 h2 hsum
  mg2Assign R A u Dc hw dst (eLoad (eAdd (eV s1) (eV s2))) 144 om rem hwm (by simp [HExpr.depth])
    ⟨mg2VIn h300 hs1, mg2VIn h300 hs2⟩ ⟨⟨trivial, trivial⟩, v1 + v2, ha, h32⟩
    ((evalHExpr_load ha).trans (congrArg some hmem))
    (by dsimp only [hExprCost]; omega) hrem

private lemma mg2AssignLoadAddMul {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w)
    (h300 : 300 ≤ 2 ^ w) (dst b c i : ℕ) (hb : 32 ≤ b ∧ b < 300) (hi : 32 ≤ i ∧ i < 300)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {bv iv val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hbv : wm b = bv) (hiv : wm i = iv) (hc : c < 2 ^ w)
    (hih : iv < 2 ^ (w - 1)) (h32 : 32 ≤ bv + c * iv) (hsum : bv + c * iv < 2 ^ w)
    (hmem : wm (bv + c * iv) = val) (hrem : 66 * w + 234 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eLoad (eAdd (eV b) (eMul (eC c) (eV i)))))
        wm om rem = some (wm', om, rem') ∧
      rem - (66 * w + 234) ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  have ha := mg2EvAddMul (R := R) (A := A) (Dc := Dc) hbv hiv hc hih hsum
  mg2Assign R A u Dc hw dst (eLoad (eAdd (eV b) (eMul (eC c) (eV i)))) (66 * w + 234) om rem hwm
    (by simp [HExpr.depth]) ⟨mg2VIn h300 hb, ⟨trivial, mg2VIn h300 hi⟩⟩
    ⟨⟨trivial, ⟨trivial, trivial⟩⟩, bv + c * iv, ha, h32⟩
    ((evalHExpr_load ha).trans (congrArg some hmem))
    (by dsimp only [hExprCost]; omega) hrem

private lemma mg2AssignLoadAddMulC {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w)
    (h300 : 300 ≤ 2 ^ w) (dst b c i d : ℕ) (hb : 32 ≤ b ∧ b < 300) (hi : 32 ≤ i ∧ i < 300)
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
  have ha := mg2EvAddMulC (R := R) (A := A) (Dc := Dc) hbv hiv hc hd hih hsum
  mg2Assign R A u Dc hw dst (eLoad (eAdd (eAdd (eV b) (eMul (eC c) (eV i))) (eC d)))
    (66 * w + 294) om rem hwm (by simp [HExpr.depth])
    ⟨⟨mg2VIn h300 hb, ⟨trivial, mg2VIn h300 hi⟩⟩, trivial⟩
    ⟨⟨⟨trivial, ⟨trivial, trivial⟩⟩, trivial⟩, bv + c * iv + d, ha, h32⟩
    ((evalHExpr_load ha).trans (congrArg some hmem))
    (by dsimp only [hExprCost]; omega) hrem

private lemma mg2SubLeMono {r a b r' : ℕ} (hab : a ≤ b) (hr : r - a ≤ r') :
    r - b ≤ r' := by omega

private lemma mg2StoreTripleAddMulCost (w b c i s0 s1 s2 : ℕ) :
    3 * hExprCost w (eAdd (eV b) (eMul (eC c) (eV i))) +
      hExprCost w (eV s0) + hExprCost w (eV s1) + hExprCost w (eV s2) + 210 ≤
      198 * w + 822 := by
  dsimp only [hExprCost]; omega

private lemma mg2Write7DescCost (w : ℕ) :
    hExprCost w (eAdd (eV dvP1) (eMul (eC 7) (eV dvV))) +
      hExprCost w (eV dvAux2) + hExprCost w (eLoad (eAdd (eV dvS4Ptr) (eV dvV))) +
      hExprCost w (eC 0) + hExprCost w (eC 0) + hExprCost w (eC 0) +
      hExprCost w (eV dvWorkH) + hExprCost w (eV dvChArrPtr) + 762 ≤
      66 * w + 1188 := by
  dsimp only [hExprCost]; omega

private lemma mg2StoreTripleAddMulVVV {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 2 ≤ w)
    (h300 : 300 ≤ 2 ^ w) (b c i s0 s1 s2 : ℕ)
    (hb : 32 ≤ b ∧ b < 300) (hi : 32 ≤ i ∧ i < 300)
    (hs0 : 32 ≤ s0 ∧ s0 < 300) (hs1 : 32 ≤ s1 ∧ s1 < 300) (hs2 : 32 ≤ s2 ∧ s2 < 300)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {bv iv x0 x1 x2 : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hbv300 : 300 ≤ bv) (hc : c < 2 ^ w)
    (hih : iv < 2 ^ (w - 1)) (hptr_w : bv + c * iv + 2 < 2 ^ w)
    (hbv : wm b = bv) (hiv : wm i = iv) (h0 : wm s0 = x0) (h1 : wm s1 = x1) (h2 : wm s2 = x2)
    (hrem : 198 * w + 822 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (hStoreTriple (eAdd (eV b) (eMul (eC c) (eV i))) (eV s0) (eV s1) (eV s2)) wm om rem =
        some (wm', om, rem') ∧
      rem - (198 * w + 822) ≤ rem' ∧
      wm' (bv + c * iv) = x0 ∧ wm' (bv + c * iv + 1) = x1 ∧ wm' (bv + c * iv + 2) = x2 ∧
      (∀ x, 32 ≤ x → (x < bv + c * iv ∨ bv + c * iv + 3 ≤ x) → wm' x = wm x) := by
  have hptr300 : 300 ≤ bv + c * iv := mg2GeAdd hbv300 _
  have hsum : bv + c * iv < 2 ^ w := mg2LtOfAddLt hptr_w
  obtain ⟨wm', rem', hev, hr, v0, v1, v2, hf⟩ :=
    evalMemStmt_hStoreTriple (R := R) (A := A) (u := u) (Dc := Dc)
      (pE := eAdd (eV b) (eMul (eC c) (eV i))) (v0 := eV s0) (v1 := eV s1) (v2 := eV s2)
      (om := om) (rem := rem)
      hw (by simp [HExpr.depth]) (by simp [HExpr.depth]) (by simp [HExpr.depth])
      (by simp [HExpr.depth]) ⟨mg2VIn h300 hb, ⟨trivial, mg2VIn h300 hi⟩⟩
      (mg2VIn h300 hs0) (mg2VIn h300 hs1) (mg2VIn h300 hs2)
      hwm (mg2Ge32 hptr300) hptr_w ⟨trivial, ⟨trivial, trivial⟩⟩ trivial
      (fun _ _ => trivial) (fun _ _ => trivial)
      (mg2EvAddMul hbv hiv hc hih hsum) (mg2EvVar h0)
      (fun _ hfr => mg2EvVar ((mg2FrReg hfr hptr300 hs1).trans h1))
      (fun _ hfr => mg2EvVar ((mg2FrRegRg hfr hptr300 hs2).trans h2))
      (fun _ hfr => ⟨⟨trivial, ⟨trivial, trivial⟩⟩,
        mg2EvAddMul ((mg2FrRegRg hfr hptr300 hb).trans hbv)
          ((mg2FrRegRg hfr hptr300 hi).trans hiv) hc hih hsum⟩)
      (le_trans (mg2StoreTripleAddMulCost w b c i s0 s1 s2) hrem)
  exact ⟨wm', rem', hev, mg2SubLeMono (mg2StoreTripleAddMulCost w b c i s0 s1 s2) hr,
    v0, v1, v2, hf⟩

private lemma mg2Write7Desc {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 3 ≤ w)
    (h300 : 300 ≤ 2 ^ w) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ)
    {descPtr kv tauPtr nBitsW tauW chLen hpD : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hdesc300 : 300 ≤ descPtr) (htau300 : 300 ≤ tauPtr)
    (hkh : kv < 2 ^ (w - 1)) (htau_lt : tauPtr + kv < descPtr)
    (hptr_w : descPtr + 7 * kv + 6 < 2 ^ w)
    (hp1 : wm dvP1 = descPtr) (hv : wm dvV = kv) (ha2 : wm dvAux2 = nBitsW)
    (hs4 : wm dvS4Ptr = tauPtr) (htau : wm (tauPtr + kv) = tauW)
    (hwh : wm dvWorkH = chLen) (hca : wm dvChArrPtr = hpD)
    (hrem : 66 * w + 1188 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (hWrite7Row (eAdd (eV dvP1) (eMul (eC 7) (eV dvV)))
          (eV dvAux2) (eLoad (eAdd (eV dvS4Ptr) (eV dvV))) (eC 0) (eC 0) (eC 0)
          (eV dvWorkH) (eV dvChArrPtr)) wm om rem = some (wm', om, rem') ∧
      rem - (66 * w + 1188) ≤ rem' ∧
      wm' (descPtr + 7 * kv) = nBitsW ∧ wm' (descPtr + 7 * kv + 1) = tauW ∧
      wm' (descPtr + 7 * kv + 2) = 0 ∧ wm' (descPtr + 7 * kv + 4) = 0 ∧
      wm' (descPtr + 7 * kv + 5) = chLen ∧ wm' (descPtr + 7 * kv + 6) = hpD ∧
      (∀ x, 32 ≤ x → x ≠ dvTmp8 → (x < descPtr + 7 * kv ∨ descPtr + 7 * kv + 7 ≤ x) →
        wm' x = wm x) := by
  have h7_w : 7 < 2 ^ w := lt_of_lt_of_le (by decide) h300
  have hptr300 : 300 ≤ descPtr + 7 * kv := mg2GeAdd hdesc300 _
  have hsum : descPtr + 7 * kv < 2 ^ w := mg2LtOfAddLt hptr_w
  have htk300 : 300 ≤ tauPtr + kv := mg2GeAdd htau300 _
  have htk_lt_p : tauPtr + kv < descPtr + 7 * kv :=
    lt_of_lt_of_le htau_lt (Nat.le_add_right _ _)
  have htk_w : tauPtr + kv < 2 ^ w := lt_trans htk_lt_p hsum
  obtain ⟨wm', rem', hev, hr, _, v0, v1, v2, _, v4, v5, v6, hf⟩ :=
    evalMemStmt_hWrite7Row (R := R) (A := A) (u := u) (Dc := Dc)
      (pE := eAdd (eV dvP1) (eMul (eC 7) (eV dvV)))
      (v0 := eV dvAux2) (v1 := eLoad (eAdd (eV dvS4Ptr) (eV dvV)))
      (v2 := eC 0) (v3 := eC 0) (v4 := eC 0) (v5 := eV dvWorkH) (v6 := eV dvChArrPtr)
      (om := om) (rem := rem)
      hw (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
      ⟨mg2VIn h300 (by decide), ⟨trivial, mg2VIn h300 (by decide)⟩⟩
      (mg2VIn h300 (by decide))
      ⟨mg2VIn h300 (by decide), mg2VIn h300 (by decide)⟩
      trivial trivial trivial (mg2VIn h300 (by decide)) (mg2VIn h300 (by decide))
      hwm hptr300 hptr_w ⟨trivial, ⟨trivial, trivial⟩⟩
      (mg2EvAddMul hp1 hv h7_w hkh hsum)
      (fun _ _ hfr => ⟨trivial, mg2EvVar ((hfr _ (by decide) (by decide)).trans ha2)⟩)
      (fun _ hfr => by
        have hs4' := (hfr dvS4Ptr (by decide) (by decide)
          (Or.inl (mg2Lt300 (by decide) hptr300))).trans hs4
        have hv' := (hfr dvV (by decide) (by decide)
          (Or.inl (mg2Lt300 (by decide) hptr300))).trans hv
        have ht' := (hfr _ (mg2Ge32 htk300) (mg2Ne300' (by decide) htk300)
          (Or.inl htk_lt_p)).trans htau
        have ha' := mg2EvAddV (R := R) (A := A) (Dc := Dc) hs4' hv' htk_w
        exact ⟨⟨⟨trivial, trivial⟩, tauPtr + kv, ha', mg2Ge32 htk300⟩,
          (evalHExpr_load ha').trans (congrArg some ht')⟩)
      (fun _ _ => ⟨trivial, evalHExpr_const (Nat.two_pow_pos w)⟩)
      (fun _ _ => ⟨trivial, evalHExpr_const (Nat.two_pow_pos w)⟩)
      (fun _ _ => ⟨trivial, evalHExpr_const (Nat.two_pow_pos w)⟩)
      (fun _ hfr => ⟨trivial, mg2EvVar ((hfr dvWorkH (by decide) (by decide)
        (Or.inl (mg2Lt300 (by decide) hptr300))).trans hwh)⟩)
      (fun _ hfr => ⟨trivial, mg2EvVar ((hfr dvChArrPtr (by decide) (by decide)
        (Or.inl (mg2Lt300 (by decide) hptr300))).trans hca)⟩)
      (le_trans (mg2Write7DescCost w) hrem)
  exact ⟨wm', rem', hev, mg2SubLeMono (mg2Write7DescCost w) hr, v0, v1, v2, v4, v5, v6, hf⟩

private lemma mg2For0V {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (h300 : 300 ≤ 2 ^ w)
    (idx bnd hiS : ℕ) (hidx : 32 ≤ idx ∧ idx < 300) (hbnd : 32 ≤ bnd ∧ bnd < 300)
    (hhiS : 32 ≤ hiS ∧ hiS < 300) (hne : idx ≠ bnd) (hne_hi : hiS ≠ idx)
    (sBody : MemStmt) (hnso : sBody.NoStoreOut = true) (C : ℕ) (hC : 174 ≤ C)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem hi : ℕ)
    (hwm : ∀ a, wm a < 2 ^ w) (hhi_eq : wm hiS = hi) (hhi_w : hi < 2 ^ w)
    (Inv : ℕ → (ℕ → ℕ) → Prop)
    (hInv_frame : ∀ n wA wB, (∀ a, 32 ≤ a → wA a = wB a) → Inv n wA → Inv n wB)
    (hInv_init : ∀ wA, (∀ a, 32 ≤ a → wA a =
      Function.update (Function.update wm idx 0) bnd hi a) → Inv hi wA)
    (hInv_lo : ∀ n w0, Inv n w0 → w0 bnd = hi ∧ w0 idx = hi - n ∧ (0 < n → w0 idx < hi))
    (hStep : ∀ n w0 o0 r0, 0 < n → Inv n w0 → (∀ a, w0 a < 2 ^ w) → C - 174 ≤ r0 →
      ∃ w1 o1 r1,
        evalMemStmt w R A u Dc sBody w0 o0 r0 = some (w1, o1, r1) ∧
        r0 - (C - 174) ≤ r1 ∧ w1 idx = w0 idx ∧ w1 bnd = w0 bnd ∧
        Inv (n - 1) (Function.update w1 idx (w0 idx + 1)))
    (hrem : 126 + hi * C ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hForRange idx bnd (eC 0) (eV hiS) sBody) wm om rem =
        some (wm', om, rem') ∧
      rem - (126 + hi * C) ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ Inv 0 wm' := by
  have hcost : (hExprCost w (eC 0) + 24) + (hExprCost w (eV hiS) + 24) +
      ((hi - 0) * (C - 174 + 174) + 36) = 126 + hi * C := by
    rw [Nat.sub_zero, mg2SubAdd174 hC]; dsimp only [hExprCost]; omega
  obtain ⟨wm', om', rem', hev, hr, hI0⟩ :=
    evalMemStmt_hForRange_run (R := R) (A := A) (u := u) (Dc := Dc) hw idx bnd
      (mg2VIn h300 hidx) (mg2VIn h300 hbnd) hne (eC 0) (eV hiS) sBody (C - 174)
      (by simp [HExpr.depth]) (by simp [HExpr.depth]) trivial (mg2VIn h300 hhiS)
      wm om rem 0 hi hwm trivial (evalHExpr_const (Nat.two_pow_pos w))
      (fun _ h1 => ⟨trivial, mg2EvVar ((h1 hiS hhiS.1 hne_hi).trans hhi_eq)⟩)
      (Nat.zero_le _) hhi_w Inv hInv_frame
      (fun wA hA => by rw [Nat.sub_zero]; exact hInv_init wA hA)
      hInv_lo hStep (hcost.symm ▸ hrem)
  have hom : om' = om := evalMemStmt_hForRange_om_eq hw hnso hev
  rw [hom] at hev
  have hlt := (evalMemStmt_props w R A u Dc hw rem _ wm om wm' om rem' hev hwm).2
  exact ⟨wm', rem', hev, hcost ▸ hr, hlt, hI0⟩

/-! ##### Private pure helpers for `flatStep_merge` offsets and slot transport -/

private noncomputable def mg2IntOff {sh : FGShape} (S : CanonSlots sh)
    {P' : Type} [Fintype P'] [DecidableEq P'] (π : sh.Pos → P')
    (children : ∀ w', List {v : sh.Pos // π v = w'})
    (hnd : ∀ w', (children w').Nodup) (hcomp : ∀ w' v, v ∈ children w')
    (w' : P') (a : sh.Arc) (h : π (sh.src a) = π (sh.dst a))
    (hs : π (sh.src a) = w') : ℕ :=
  let intL := mergeIntList S π children w'
  let k := (listMemEquiv intL (mergeIntList_nodup S π children hnd w')
    (mergeIntList_mem S π children hcomp w')).symm ⟨⟨a, h⟩, hs⟩
  finPrefixOff (fun k' : Fin intL.length => sh.b (intL[k'.val]'k'.isLt).1.1) k

private lemma mg2IntOff_congr {sh : FGShape} (S : CanonSlots sh)
    {P' : Type} [Fintype P'] [DecidableEq P'] (π : sh.Pos → P')
    (children : ∀ w', List {v : sh.Pos // π v = w'})
    (hnd : ∀ w', (children w').Nodup) (hcomp : ∀ w' v, v ∈ children w')
    {w1 w2 : P'} (hw : w1 = w2) {a1 a2 : sh.Arc} (ha : a1 = a2)
    (h1 : π (sh.src a1) = π (sh.dst a1)) (h2 : π (sh.src a2) = π (sh.dst a2))
    (hs1 : π (sh.src a1) = w1) (hs2 : π (sh.src a2) = w2) :
    mg2IntOff S π children hnd hcomp w1 a1 h1 hs1 =
      mg2IntOff S π children hnd hcomp w2 a2 h2 hs2 := by
  subst hw; subst ha; rfl

private lemma mg2IntOff_le_tau {sh : FGShape} (S : CanonSlots sh)
    {P' : Type} [Fintype P'] [DecidableEq P'] (π : sh.Pos → P')
    (children : ∀ w', List {v : sh.Pos // π v = w'})
    (hnd : ∀ w', (children w').Nodup) (hcomp : ∀ w' v, v ∈ children w')
    (w' : P') (a : sh.Arc) (h : π (sh.src a) = π (sh.dst a))
    (hs : π (sh.src a) = w') :
    mg2IntOff S π children hnd hcomp w' a h hs ≤
      ∑ k : Fin (mergeIntList S π children w').length,
        sh.b ((mergeIntList S π children w')[k.val]'k.isLt).1.1 := by
  dsimp only [mg2IntOff]
  rw [← finPrefixTake_eq_finPrefixOff]
  exact finPrefixTake_le _ _

private lemma mg2OutOff_eq {sh' : FGShape} (S' : CanonSlots sh')
    {p1 p2 : sh'.Pos} (hp : p1 = p2) {j1 : Fin (S'.outDeg p1)} {j2 : Fin (S'.outDeg p2)}
    (ha : (S'.outSlots p1 j1).1 = (S'.outSlots p2 j2).1) :
    S'.outOff p1 j1 = S'.outOff p2 j2 := by
  subst hp
  exact congrArg (S'.outOff p1) ((S'.outSlots p1).injective (Subtype.ext ha))

private lemma mg2InOff_eq {sh' : FGShape} (S' : CanonSlots sh')
    {p1 p2 : sh'.Pos} (hp : p1 = p2) {j1 : Fin (S'.inDeg p1)} {j2 : Fin (S'.inDeg p2)}
    (ha : (S'.inSlots p1 j1).1 = (S'.inSlots p2 j2).1) :
    S'.inOff p1 j1 = S'.inOff p2 j2 := by
  subst hp
  exact congrArg (S'.inOff p1) ((S'.inSlots p1).injective (Subtype.ext ha))

private lemma mg2PsEqIff {sh : FGShape} {P' : Type} {numA numW : ℕ}
    (cA : Fin numA ≃ sh.Arc) (cW : Fin numW ≃ P') (π : sh.Pos → P') (e : Fin numA) :
    (cW.symm (π (sh.src (cA e)))).val = (cW.symm (π (sh.dst (cA e)))).val ↔
      π (sh.src (cA e)) = π (sh.dst (cA e)) :=
  ⟨fun h => cW.symm.injective (Fin.ext h), fun h => by rw [h]⟩

private lemma mg2OutFiltSeg_congr {sh : FGShape} (S : CanonSlots sh)
    {numA : ℕ} (cA : Fin numA ≃ sh.Arc) (psFn pdFn extIdxFn : Fin numA → ℕ)
    {v1 v2 : sh.Pos} (hv : v1 = v2) :
    ((List.finRange (S.outDeg v1)).filterMap fun j =>
      let e := cA.symm (S.outSlots v1 j).1
      if psFn e ≠ pdFn e then some (extIdxFn e) else none) =
    ((List.finRange (S.outDeg v2)).filterMap fun j =>
      let e := cA.symm (S.outSlots v2 j).1
      if psFn e ≠ pdFn e then some (extIdxFn e) else none) := by
  subst hv; rfl

private lemma mg2InFiltSeg_congr {sh : FGShape} (S : CanonSlots sh)
    {numA : ℕ} (cA : Fin numA ≃ sh.Arc) (psFn pdFn extIdxFn : Fin numA → ℕ)
    {v1 v2 : sh.Pos} (hv : v1 = v2) :
    ((List.finRange (S.inDeg v1)).filterMap fun j =>
      let e := cA.symm (S.inSlots v1 j).1
      if psFn e ≠ pdFn e then some (extIdxFn e) else none) =
    ((List.finRange (S.inDeg v2)).filterMap fun j =>
      let e := cA.symm (S.inSlots v2 j).1
      if psFn e ≠ pdFn e then some (extIdxFn e) else none) := by
  subst hv; rfl

private lemma mg2IntCell_eq {sh : FGShape} {P' : Type} [DecidableEq P']
    {numA numW : ℕ} (cA : Fin numA ≃ sh.Arc) (cW : Fin numW ≃ P') (π : sh.Pos → P')
    (a : sh.Arc) :
    (if (cW.symm (π (sh.src (cA (cA.symm a))))).val =
        (cW.symm (π (sh.dst (cA (cA.symm a))))).val
      then sh.b (cA (cA.symm a)) else 0) =
    (if π (sh.src a) = π (sh.dst a) then sh.b a else 0) := by
  by_cases h : π (sh.src a) = π (sh.dst a)
  · rw [if_pos ((mg2PsEqIff cA cW π _).mpr (by rw [cA.apply_symm_apply]; exact h)),
      if_pos h, cA.apply_symm_apply]
  · rw [if_neg (fun h' => h (by
        have := (mg2PsEqIff cA cW π _).mp h'; rwa [cA.apply_symm_apply] at this)),
      if_neg h]

private lemma mg2IntVertSum_congr {sh : FGShape} (S : CanonSlots sh)
    {P' : Type} [DecidableEq P'] {numA numW : ℕ}
    (cA : Fin numA ≃ sh.Arc) (cW : Fin numW ≃ P') (π : sh.Pos → P')
    {v1 v2 : sh.Pos} (hv : v1 = v2) :
    (∑ j : Fin (S.outDeg v1),
      if (cW.symm (π (sh.src (cA (cA.symm (S.outSlots v1 j).1))))).val =
          (cW.symm (π (sh.dst (cA (cA.symm (S.outSlots v1 j).1))))).val
      then sh.b (cA (cA.symm (S.outSlots v1 j).1)) else 0) =
    (∑ j : Fin (S.outDeg v2),
      if π (sh.src (S.outSlots v2 j).1) = π (sh.dst (S.outSlots v2 j).1)
      then sh.b (S.outSlots v2 j).1 else 0) := by
  subst hv
  exact Finset.sum_congr rfl fun j _ => mg2IntCell_eq cA cW π (S.outSlots v1 j).1

private lemma mg2IntSlot_transport {sh : FGShape} (S : CanonSlots sh)
    {P' : Type} [DecidableEq P'] {numA numW : ℕ}
    (cA : Fin numA ≃ sh.Arc) (cW : Fin numW ≃ P') (π : sh.Pos → P')
    {v1 v2 : sh.Pos} (hv : v1 = v2) (j2 : Fin (S.outDeg v2)) :
    ∃ j1 : Fin (S.outDeg v1),
      (S.outSlots v1 j1).1 = (S.outSlots v2 j2).1 ∧
      finPrefixTake (fun j : Fin (S.outDeg v1) =>
        if (cW.symm (π (sh.src (cA (cA.symm (S.outSlots v1 j).1))))).val =
            (cW.symm (π (sh.dst (cA (cA.symm (S.outSlots v1 j).1))))).val
        then sh.b (cA (cA.symm (S.outSlots v1 j).1)) else 0) j1.val =
      finPrefixTake (fun j : Fin (S.outDeg v2) =>
        if π (sh.src (S.outSlots v2 j).1) = π (sh.dst (S.outSlots v2 j).1)
        then sh.b (S.outSlots v2 j).1 else 0) j2.val := by
  subst hv
  refine ⟨j2, rfl, ?_⟩
  congr 1; funext j
  exact mg2IntCell_eq cA cW π (S.outSlots v1 j).1

private lemma mg2MergeTau_eq {sh : FGShape} (S : CanonSlots sh)
    {P' : Type} [Fintype P'] [DecidableEq P'] (π : sh.Pos → P')
    (children : ∀ w', List {v : sh.Pos // π v = w'}) (w' : P') :
    (∑ k : Fin (mergeIntList S π children w').length,
      sh.b ((mergeIntList S π children w')[k.val]'k.isLt).1.1) =
    ∑ i : Fin (children w').length,
      ∑ j : Fin (S.outDeg ((children w')[i.val]'i.isLt).1),
        if π (sh.src (S.outSlots ((children w')[i.val]'i.isLt).1 j).1) =
            π (sh.dst (S.outSlots ((children w')[i.val]'i.isLt).1 j).1)
        then sh.b (S.outSlots ((children w')[i.val]'i.isLt).1 j).1 else 0 := by
  let ch := children w'
  let segs : Fin ch.length → List ℕ := fun i =>
    let v := ch[i.val]'i.isLt
    listFilterMapPrefix
      (fun j : Fin (S.outDeg v.1) =>
        π (sh.src (S.outSlots v.1 j).1) = π (sh.dst (S.outSlots v.1 j).1))
      (fun j => sh.b (S.outSlots v.1 j).1) (S.outDeg v.1)
  have hmap : (mergeIntList S π children w').map (fun z => sh.b z.1.1) =
      ((List.finRange ch.length).map fun i => segs i).flatten := by
    dsimp only [mergeIntList, segs, ch]
    rw [list_flatMap_eq_flatten_map, List.map_flatten, List.map_map]
    congr 1; refine List.map_congr_left fun i _ => ?_
    dsimp only [Function.comp_def]
    rw [listFilterMapPrefix_full, List.map_filterMap]
    congr 1; funext j; split_ifs <;> rfl
  have hsum_pref : ∀ r (hr : r ≤ ch.length),
      ((List.finRange r).map fun a => segs ⟨a.val, by omega⟩).flatten.sum =
        finPrefixTake (fun i => (segs i).sum) r := by
    intro r
    induction r with
    | zero => intro _; rw [finPrefixTake_zero]; simp
    | succ r ih =>
      intro hr
      rw [list_flatMap_finRange_take segs (by omega), List.sum_append,
        ih (by omega), finPrefixTake_succ _ (by omega)]
  rw [← finPrefixTake_full,
    finPrefixTake_eq_list_take_sum (L := mergeIntList S π children w')
      (fun z => sh.b z.1.1) _ le_rfl,
    List.take_length, hmap, hsum_pref ch.length le_rfl, finPrefixTake_full]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [segs]
  rw [← List.map_id (listFilterMapPrefix _ _ _),
    listFilterMapPrefix_map_sum _ _ id _ le_rfl, finPrefixTake_full]
  rfl

private lemma mg2FGRow_of_eq {sh : FGShape} (S : CanonSlots sh)
    {numA : ℕ} (cA : Fin numA ≃ sh.Arc) {wm : ℕ → ℕ} {row hpLo hpHi : ℕ}
    {v1 v2 : sh.Pos} (hv : v1 = v2)
    (h : wm row = S.outDeg v1 ∧ wm (row + 1) = S.inDeg v1 ∧ wm (row + 2) = S.nBits v1 ∧
      (0 < S.outDeg v1 → hpLo ≤ wm (row + 3) ∧ wm (row + 3) + 2 * S.outDeg v1 ≤ hpHi ∧
        ∀ j : Fin (S.outDeg v1),
          wm (wm (row + 3) + 2 * j.val) = (cA.symm (S.outSlots v1 j).1).val ∧
          wm (wm (row + 3) + 2 * j.val + 1) = S.outOff v1 j) ∧
      (0 < S.inDeg v1 → hpLo ≤ wm (row + 4) ∧ wm (row + 4) + 2 * S.inDeg v1 ≤ hpHi ∧
        ∀ j : Fin (S.inDeg v1),
          wm (wm (row + 4) + 2 * j.val) = (cA.symm (S.inSlots v1 j).1).val ∧
          wm (wm (row + 4) + 2 * j.val + 1) = S.inOff v1 j)) :
    wm row = S.outDeg v2 ∧ wm (row + 1) = S.inDeg v2 ∧
      (0 < S.outDeg v2 → hpLo ≤ wm (row + 3) ∧ wm (row + 3) + 2 * S.outDeg v2 ≤ hpHi ∧
        ∀ j : Fin (S.outDeg v2),
          wm (wm (row + 3) + 2 * j.val) = (cA.symm (S.outSlots v2 j).1).val ∧
          wm (wm (row + 3) + 2 * j.val + 1) = S.outOff v2 j) ∧
      (0 < S.inDeg v2 → hpLo ≤ wm (row + 4) ∧ wm (row + 4) + 2 * S.inDeg v2 ≤ hpHi ∧
        ∀ j : Fin (S.inDeg v2),
          wm (wm (row + 4) + 2 * j.val) = (cA.symm (S.inSlots v2 j).1).val ∧
          wm (wm (row + 4) + 2 * j.val + 1) = S.inOff v2 j) := by
  subst hv; exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-! ##### Public pass definitions -/

def hBuildMergePass1List : List MemStmt :=
  [ hAssign dvStageM (eV dvCurFg),
    hAssign dvStageN (eV dvCurOpsPtr),
    hAssign dvRoundK (eV dvWorkA),
    hAssign dvCurOps2 (eV dvWorkB),
    hAssign dvDescPtr (eV dvWorkD),
    hAssign dvTermRet (eLoad (eAdd (eV dvCurFg) (eC 1))),
    hAssign dvWorkG (eLoad (eAdd (eV dvCurFg) (eC 2))),
    hAssign dvWorkF (eLoad (eAdd (eV dvCurFg) (eC 3))),
    hAssign dvS0Ptr (eV dvHeap),
    hAssign dvS1Ptr (eAdd (eV dvHeap) (eV dvTermRet)),
    hAssign dvHeap (eV dvS1Ptr),
    hAssign dvTmpD (eC 0),
    hBuildMergeArcs,
    hAssign dvS2Ptr (eV dvHeap),
    hAssign dvS3Ptr (eAdd (eV dvS2Ptr) (eMul (eC 2) (eV dvP2))),
    hAssign dvS4Ptr (eAdd (eV dvS3Ptr) (eMul (eC 2) (eV dvP2))),
    hAssign dvHeap (eAdd (eV dvS4Ptr) (eV dvP2)),
    hForRange dvV dvVBnd (eC 0) (eV dvP2) (mSeqList
      [ hAssign dvTmp8 (eLoad (eAdd (eV dvCurOps2) (eMul (eC 2) (eV dvV)))),
        hAssign dvWorkH (eLoad (eAdd (eAdd (eV dvCurOps2) (eMul (eC 2) (eV dvV))) (eC 1))),
        hBuildMergeFilterSide dvS2Ptr 0,
        hBuildMergeFilterSide dvS3Ptr 1,
        hBuildMergeInt ]) ]

def hBuildMergePass2List : List MemStmt :=
  [ hAssign dvWorkA (eV dvS2Ptr),
    hAssign dvWorkB (eV dvS3Ptr),
    hAssign dvWorkC (eV dvS1Ptr),
    hBuildFGFromLists,
    hAssign dvWorkG (eLoad (eAdd (eV dvStageM) (eC 2))),
    hAssign dvWorkF (eLoad (eAdd (eV dvStageM) (eC 3))),
    hAssign dvP1 (eV dvHeap),
    hAssign dvHeap (eAdd (eV dvHeap) (eMul (eC 7) (eV dvP2))),
    hForRange dvV dvVBnd (eC 0) (eV dvP2) (mSeqList
      [ hAssign dvTmp8 (eLoad (eAdd (eV dvCurOps2) (eMul (eC 2) (eV dvV)))),
        hAssign dvWorkH (eLoad (eAdd (eAdd (eV dvCurOps2) (eMul (eC 2) (eV dvV))) (eC 1))),
        hAssign dvChArrPtr (eV dvHeap),
        hAssign dvHeap (eAdd (eV dvHeap) (eMul (eC 3) (eV dvWorkH))),
        hAssign dvAux2 (eLoad (eAdd (eV dvWorkD) (eV dvV))),
        hForRange dvI dvIBnd (eC 0) (eV dvWorkH) (mSeqList
          [ hAssign dvTmp5 (eLoad (eAdd (eV dvTmp8) (eV dvI))),
            hAssign dvTmp6 (eAdd (eV dvWorkG) (eMul (eC 5) (eV dvTmp5))),
            hAssign dvAux1 (eV dvHeap),
            hAssign dvAcc2 (eC 0),
            hBuildMergeCopySide 0,
            hBuildMergeCopySide 1,
            hStoreTriple (eAdd (eV dvChArrPtr) (eMul (eC 3) (eV dvI)))
              (eV dvTmp5) (eV dvAux1) (eV dvAcc2) ]),
        hWrite7Row (eAdd (eV dvP1) (eMul (eC 7) (eV dvV)))
          (eV dvAux2) (eLoad (eAdd (eV dvS4Ptr) (eV dvV))) (eC 0) (eC 0) (eC 0)
          (eV dvWorkH) (eV dvChArrPtr) ]),
    hAssign dvP0 (eV dvStageN),
    hAssign dvWorkD (eV dvDescPtr),
    hAllocAndRunExecFlatStep (eC 2),
    hAssign dvCurFg (eV dvTmpFg) ]

lemma hBuildMerge_eq_append :
    hBuildMerge = mSeqList (hBuildMergePass1List ++ hBuildMergePass2List) := rfl

def buildMergePass1Cost (numA numW maxChLen maxOldDeg w : ℕ) : ℕ :=
  2500 + 300 * w + buildMergeArcsCost numA w +
    numW * (1000 + 300 * w + 2 * buildMergeFilterSideCost maxChLen maxOldDeg w +
      buildMergeIntCost maxChLen maxOldDeg w)

def buildMergePass1Clobs : List ℕ :=
  [dvStageM, dvStageN, dvRoundK, dvCurOps2, dvDescPtr, dvTermRet, dvWorkG, dvWorkF, dvS0Ptr,
    dvS1Ptr, dvHeap, dvTmpD, dvS2Ptr, dvS3Ptr, dvS4Ptr, dvV, dvVBnd, dvTmp8, dvWorkH] ++
    buildMergeArcsClobs ++ buildMergeFilterClobs ++ buildMergeIntClobs

/-! ##### Pass 1 private sub-lemmas -/

private def mg2P1Pro12List : List MemStmt :=
  [ hAssign dvStageM (eV dvCurFg),
    hAssign dvStageN (eV dvCurOpsPtr),
    hAssign dvRoundK (eV dvWorkA),
    hAssign dvCurOps2 (eV dvWorkB),
    hAssign dvDescPtr (eV dvWorkD),
    hAssign dvTermRet (eLoad (eAdd (eV dvCurFg) (eC 1))),
    hAssign dvWorkG (eLoad (eAdd (eV dvCurFg) (eC 2))),
    hAssign dvWorkF (eLoad (eAdd (eV dvCurFg) (eC 3))),
    hAssign dvS0Ptr (eV dvHeap),
    hAssign dvS1Ptr (eAdd (eV dvHeap) (eV dvTermRet)),
    hAssign dvHeap (eV dvS1Ptr),
    hAssign dvTmpD (eC 0) ]

private def mg2P1Pro12Clobs : List ℕ :=
  [dvStageM, dvStageN, dvRoundK, dvCurOps2, dvDescPtr, dvTermRet, dvWorkG, dvWorkF,
    dvS0Ptr, dvS1Ptr, dvHeap, dvTmpD]
private lemma mg2P1Pro12_lt300 : ∀ x ∈ mg2P1Pro12Clobs, x < 300 := by decide

private lemma mg2P1Pro12 {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw1 : 1 ≤ w) (h300 : 300 ≤ 2 ^ w)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) (hwm : ∀ a, wm a < 2 ^ w)
    {oldFg opsPtr piPtr chHdrPtr hpLo hpInit numA oldVTbl oldATbl : ℕ}
    (hfg300 : 300 ≤ oldFg) (hfg3_w : oldFg + 3 < 2 ^ w) (hai_w : hpInit + numA < 2 ^ w)
    (hfg1 : wm (oldFg + 1) = numA) (hfg2 : wm (oldFg + 2) = oldVTbl)
    (hfg3 : wm (oldFg + 3) = oldATbl)
    (hFg : wm dvCurFg = oldFg) (hOps : wm dvCurOpsPtr = opsPtr)
    (hWA : wm dvWorkA = piPtr) (hWB : wm dvWorkB = chHdrPtr)
    (hWD : wm dvWorkD = hpLo) (hHp : wm dvHeap = hpInit)
    (hrem : 906 ≤ rem) :
    ∃ w12 r12,
      evalMemStmt w R A u Dc (mSeqList mg2P1Pro12List) wm om rem = some (w12, om, r12) ∧
      rem - 906 ≤ r12 ∧ (∀ a, w12 a < 2 ^ w) ∧
      w12 dvStageM = oldFg ∧ w12 dvStageN = opsPtr ∧ w12 dvRoundK = piPtr ∧
      w12 dvCurOps2 = chHdrPtr ∧ w12 dvDescPtr = hpLo ∧ w12 dvTermRet = numA ∧
      w12 dvWorkG = oldVTbl ∧ w12 dvWorkF = oldATbl ∧ w12 dvS0Ptr = hpInit ∧
      w12 dvS1Ptr = hpInit + numA ∧ w12 dvHeap = hpInit + numA ∧ w12 dvTmpD = 0 ∧
      (∀ a, 32 ≤ a → a ∉ mg2P1Pro12Clobs → w12 a = wm a) := by
  have h1_w : 1 < 2 ^ w := lt_of_lt_of_le (by decide) h300
  have h2_w : 2 < 2 ^ w := lt_of_lt_of_le (by decide) h300
  have h3_w : 3 < 2 ^ w := lt_of_lt_of_le (by decide) h300
  have hsum : 48 + (48 + (48 + (48 + (48 + (138 + (138 + (138 + (48 + (114 + (48 + 42)))))))))) ≤
      906 := by decide
  have hb := mg2RemInit hsum hrem
  obtain ⟨w1, r1, e1, hr1, l1, v1, f1⟩ :=
    mg2AssignV R A u Dc hw1 h300 dvStageM dvCurFg (by decide) om rem hwm hFg (mg2HeadS hb)
  have hb := mg2TailS hb hr1
  obtain ⟨w2, r2, e2, hr2, l2, v2, f2⟩ :=
    mg2AssignV R A u Dc hw1 h300 dvStageN dvCurOpsPtr (by decide) om r1 l1
      ((f1 _ (by decide) (by decide)).trans hOps) (mg2HeadS hb)
  have hb := mg2TailS hb hr2
  obtain ⟨w3, r3, e3, hr3, l3, v3, f3⟩ :=
    mg2AssignV R A u Dc hw1 h300 dvRoundK dvWorkA (by decide) om r2 l2
      ((f2 _ (by decide) (by decide)).trans ((f1 _ (by decide) (by decide)).trans hWA))
      (mg2HeadS hb)
  have hb := mg2TailS hb hr3
  obtain ⟨w4, r4, e4, hr4, l4, v4, f4⟩ :=
    mg2AssignV R A u Dc hw1 h300 dvCurOps2 dvWorkB (by decide) om r3 l3
      ((f3 _ (by decide) (by decide)).trans ((f2 _ (by decide) (by decide)).trans
        ((f1 _ (by decide) (by decide)).trans hWB))) (mg2HeadS hb)
  have hb := mg2TailS hb hr4
  obtain ⟨w5, r5, e5, hr5, l5, v5, f5⟩ :=
    mg2AssignV R A u Dc hw1 h300 dvDescPtr dvWorkD (by decide) om r4 l4
      ((f4 _ (by decide) (by decide)).trans ((f3 _ (by decide) (by decide)).trans
        ((f2 _ (by decide) (by decide)).trans ((f1 _ (by decide) (by decide)).trans hWD))))
      (mg2HeadS hb)
  have hb := mg2TailS hb hr5
  have f05 : ∀ a, 32 ≤ a → a ∉ [dvStageM, dvStageN, dvRoundK, dvCurOps2, dvDescPtr] →
      w5 a = wm a := fun a ha hn =>
    (f5 a ha (mg2NeOfNotMem (by decide) hn)).trans
      ((f4 a ha (mg2NeOfNotMem (by decide) hn)).trans
        ((f3 a ha (mg2NeOfNotMem (by decide) hn)).trans
          ((f2 a ha (mg2NeOfNotMem (by decide) hn)).trans
            (f1 a ha (mg2NeOfNotMem (by decide) hn)))))
  have h5H : ∀ a, 300 ≤ a → w5 a = wm a := fun a ha =>
    f05 a (mg2Ge32 ha) (mg2NotMem300 (by decide) ha)
  have h5_fg : w5 dvCurFg = oldFg := (f05 _ (by decide) (by decide)).trans hFg
  obtain ⟨w6, r6, e6, hr6, l6, v6, f6⟩ :=
    mg2AssignLoadAddC R A u Dc hw1 h300 dvTermRet dvCurFg 1 (by decide) om r5 l5 h5_fg h1_w
      (mg2Ge32 (mg2GeAdd hfg300 1)) (lt_trans (Nat.add_lt_add_left (by decide) _) hfg3_w)
      ((h5H _ (mg2GeAdd hfg300 1)).trans hfg1) (mg2HeadS hb)
  have hb := mg2TailS hb hr6
  obtain ⟨w7, r7, e7, hr7, l7, v7, f7⟩ :=
    mg2AssignLoadAddC R A u Dc hw1 h300 dvWorkG dvCurFg 2 (by decide) om r6 l6
      ((f6 _ (by decide) (by decide)).trans h5_fg) h2_w (mg2Ge32 (mg2GeAdd hfg300 2))
      (lt_trans (Nat.add_lt_add_left (by decide) _) hfg3_w)
      ((mg2FrHeap f6 (by decide) (mg2GeAdd hfg300 2)).trans
        ((h5H _ (mg2GeAdd hfg300 2)).trans hfg2)) (mg2HeadS hb)
  have hb := mg2TailS hb hr7
  obtain ⟨w8, r8, e8, hr8, l8, v8, f8⟩ :=
    mg2AssignLoadAddC R A u Dc hw1 h300 dvWorkF dvCurFg 3 (by decide) om r7 l7
      ((f7 _ (by decide) (by decide)).trans ((f6 _ (by decide) (by decide)).trans h5_fg))
      h3_w (mg2Ge32 (mg2GeAdd hfg300 3)) hfg3_w
      ((mg2FrHeap f7 (by decide) (mg2GeAdd hfg300 3)).trans
        ((mg2FrHeap f6 (by decide) (mg2GeAdd hfg300 3)).trans
          ((h5H _ (mg2GeAdd hfg300 3)).trans hfg3))) (mg2HeadS hb)
  have hb := mg2TailS hb hr8
  have f58 : ∀ a, 32 ≤ a → a ∉ [dvTermRet, dvWorkG, dvWorkF] → w8 a = w5 a := fun a ha hn =>
    (f8 a ha (mg2NeOfNotMem (by decide) hn)).trans
      ((f7 a ha (mg2NeOfNotMem (by decide) hn)).trans (f6 a ha (mg2NeOfNotMem (by decide) hn)))
  have h8_hp : w8 dvHeap = hpInit :=
    (f58 _ (by decide) (by decide)).trans ((f05 _ (by decide) (by decide)).trans hHp)
  have h8_tr : w8 dvTermRet = numA :=
    (f8 _ (by decide) (by decide)).trans ((f7 _ (by decide) (by decide)).trans v6)
  obtain ⟨w9, r9, e9, hr9, l9, v9, f9⟩ :=
    mg2AssignV R A u Dc hw1 h300 dvS0Ptr dvHeap (by decide) om r8 l8 h8_hp (mg2HeadS hb)
  have hb := mg2TailS hb hr9
  obtain ⟨w10, r10, e10, hr10, l10, v10, f10⟩ :=
    mg2AssignAddV R A u Dc hw1 h300 dvS1Ptr dvHeap dvTermRet (by decide) (by decide) om r9 l9
      ((f9 _ (by decide) (by decide)).trans h8_hp)
      ((f9 _ (by decide) (by decide)).trans h8_tr) hai_w (mg2HeadS hb)
  have hb := mg2TailS hb hr10
  obtain ⟨w11, r11, e11, hr11, l11, v11, f11⟩ :=
    mg2AssignV R A u Dc hw1 h300 dvHeap dvS1Ptr (by decide) om r10 l10 v10 (mg2HeadS hb)
  have hb := mg2TailS hb hr11
  obtain ⟨w12, r12, e12, hr12, l12, v12, f12⟩ :=
    mg2AssignC R A u Dc hw1 dvTmpD 0 om r11 l11 (Nat.two_pow_pos w) (mg2HeadL hb)
  have f812 : ∀ a, 32 ≤ a → a ∉ [dvS0Ptr, dvS1Ptr, dvHeap, dvTmpD] → w12 a = w8 a :=
    fun a ha hn => (f12 a ha (mg2NeOfNotMem (by decide) hn)).trans
      ((f11 a ha (mg2NeOfNotMem (by decide) hn)).trans
        ((f10 a ha (mg2NeOfNotMem (by decide) hn)).trans
          (f9 a ha (mg2NeOfNotMem (by decide) hn))))
  have f512 : ∀ a, 32 ≤ a →
      a ∉ [dvTermRet, dvWorkG, dvWorkF, dvS0Ptr, dvS1Ptr, dvHeap, dvTmpD] → w12 a = w5 a :=
    fun a ha hn => (f812 a ha (mg2SubMem (by decide) hn)).trans
      (f58 a ha (mg2SubMem (by decide) hn))
  refine ⟨w12, r12,
    hMemStmt_seq_eq hw1 hwm e1 (hMemStmt_seq_eq hw1 l1 e2 (hMemStmt_seq_eq hw1 l2 e3
      (hMemStmt_seq_eq hw1 l3 e4 (hMemStmt_seq_eq hw1 l4 e5 (hMemStmt_seq_eq hw1 l5 e6
        (hMemStmt_seq_eq hw1 l6 e7 (hMemStmt_seq_eq hw1 l7 e8 (hMemStmt_seq_eq hw1 l8 e9
          (hMemStmt_seq_eq hw1 l9 e10 (hMemStmt_seq_eq hw1 l10 e11 e12)))))))))),
    mg2TailL hb hr12, l12,
    (f512 _ (by decide) (by decide)).trans ((f5 _ (by decide) (by decide)).trans
      ((f4 _ (by decide) (by decide)).trans ((f3 _ (by decide) (by decide)).trans
        ((f2 _ (by decide) (by decide)).trans v1)))),
    (f512 _ (by decide) (by decide)).trans ((f5 _ (by decide) (by decide)).trans
      ((f4 _ (by decide) (by decide)).trans ((f3 _ (by decide) (by decide)).trans v2))),
    (f512 _ (by decide) (by decide)).trans ((f5 _ (by decide) (by decide)).trans
      ((f4 _ (by decide) (by decide)).trans v3)),
    (f512 _ (by decide) (by decide)).trans ((f5 _ (by decide) (by decide)).trans v4),
    (f512 _ (by decide) (by decide)).trans v5,
    (f812 _ (by decide) (by decide)).trans h8_tr,
    (f812 _ (by decide) (by decide)).trans ((f8 _ (by decide) (by decide)).trans v7),
    (f812 _ (by decide) (by decide)).trans v8,
    (f12 _ (by decide) (by decide)).trans ((f11 _ (by decide) (by decide)).trans
      ((f10 _ (by decide) (by decide)).trans v9)),
    (f12 _ (by decide) (by decide)).trans ((f11 _ (by decide) (by decide)).trans v10),
    (f12 _ (by decide) (by decide)).trans v11, v12,
    fun a ha hn => (f512 a ha (mg2SubMem (by decide) hn)).trans
      (f05 a ha (mg2SubMem (by decide) hn))⟩

private def mg2P1Mid4List : List MemStmt :=
  [ hAssign dvS2Ptr (eV dvHeap),
    hAssign dvS3Ptr (eAdd (eV dvS2Ptr) (eMul (eC 2) (eV dvP2))),
    hAssign dvS4Ptr (eAdd (eV dvS3Ptr) (eMul (eC 2) (eV dvP2))),
    hAssign dvHeap (eAdd (eV dvS4Ptr) (eV dvP2)) ]

private def mg2P1Mid4Clobs : List ℕ := [dvS2Ptr, dvS3Ptr, dvS4Ptr, dvHeap]

private lemma mg2P1Mid4Sum (w : ℕ) :
    48 + ((66 * w + 204) + ((66 * w + 204) + 114)) ≤ 132 * w + 570 := by omega

private lemma mg2P1Mid4 {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw1 : 1 ≤ w) (h300 : 300 ≤ 2 ^ w)
    {w0 : ℕ → ℕ} (om : ℕ → ℕ) (r0 : ℕ) (hw0 : ∀ a, w0 a < 2 ^ w)
    {outHdrPtr numW : ℕ} (hnw_h : numW < 2 ^ (w - 1))
    (hend_w : outHdrPtr + 2 * numW + 2 * numW + numW < 2 ^ w)
    (hHp : w0 dvHeap = outHdrPtr) (hP2 : w0 dvP2 = numW)
    (hrem : 132 * w + 570 ≤ r0) :
    ∃ w4 r4,
      evalMemStmt w R A u Dc (mSeqList mg2P1Mid4List) w0 om r0 = some (w4, om, r4) ∧
      r0 - (132 * w + 570) ≤ r4 ∧ (∀ a, w4 a < 2 ^ w) ∧
      w4 dvS2Ptr = outHdrPtr ∧
      w4 dvS3Ptr = outHdrPtr + 2 * numW ∧
      w4 dvS4Ptr = outHdrPtr + 2 * numW + 2 * numW ∧
      w4 dvHeap = outHdrPtr + 2 * numW + 2 * numW + numW ∧
      (∀ a, 32 ≤ a → a ∉ mg2P1Mid4Clobs → w4 a = w0 a) := by
  have h2_w : 2 < 2 ^ w := lt_of_lt_of_le (by decide) h300
  have hb := mg2RemInit (mg2P1Mid4Sum w) hrem
  obtain ⟨w1, r1, e1, hr1, l1, v1, f1⟩ :=
    mg2AssignV R A u Dc hw1 h300 dvS2Ptr dvHeap (by decide) om r0 hw0 hHp (mg2HeadS hb)
  have hb := mg2TailS hb hr1
  have h1_p2 := (f1 dvP2 (by decide) (by decide)).trans hP2
  obtain ⟨w2, r2, e2, hr2, l2, v2, f2⟩ :=
    mg2AssignAddMul R A u Dc hw1 h300 dvS3Ptr dvS2Ptr 2 dvP2 (by decide) (by decide) om r1 l1
      v1 h1_p2 h2_w hnw_h (mg2LtOfAddLt (mg2LtOfAddLt hend_w)) (mg2HeadS hb)
  have hb := mg2TailS hb hr2
  have h2_p2 := (f2 dvP2 (by decide) (by decide)).trans h1_p2
  obtain ⟨w3, r3, e3, hr3, l3, v3, f3⟩ :=
    mg2AssignAddMul R A u Dc hw1 h300 dvS4Ptr dvS3Ptr 2 dvP2 (by decide) (by decide) om r2 l2
      v2 h2_p2 h2_w hnw_h (mg2LtOfAddLt hend_w) (mg2HeadS hb)
  have hb := mg2TailS hb hr3
  obtain ⟨w4, r4, e4, hr4, l4, v4, f4⟩ :=
    mg2AssignAddV R A u Dc hw1 h300 dvHeap dvS4Ptr dvP2 (by decide) (by decide) om r3 l3
      v3 ((f3 dvP2 (by decide) (by decide)).trans h2_p2) hend_w (mg2HeadL hb)
  exact ⟨w4, r4, hMemStmt_seq_eq hw1 hw0 e1 (hMemStmt_seq_eq hw1 l1 e2
      (hMemStmt_seq_eq hw1 l2 e3 e4)),
    mg2TailL hb hr4, l4,
    (f4 _ (by decide) (by decide)).trans ((f3 _ (by decide) (by decide)).trans
      ((f2 _ (by decide) (by decide)).trans v1)),
    (f4 _ (by decide) (by decide)).trans ((f3 _ (by decide) (by decide)).trans v2),
    (f4 _ (by decide) (by decide)).trans v3, v4,
    fun a ha hn => (f4 a ha (mg2NeOfNotMem (by decide) hn)).trans
      ((f3 a ha (mg2NeOfNotMem (by decide) hn)).trans
        ((f2 a ha (mg2NeOfNotMem (by decide) hn)).trans
          (f1 a ha (mg2NeOfNotMem (by decide) hn))))⟩

private def mg2P1VBody : MemStmt :=
  mSeqList
    [ hAssign dvTmp8 (eLoad (eAdd (eV dvCurOps2) (eMul (eC 2) (eV dvV)))),
      hAssign dvWorkH (eLoad (eAdd (eAdd (eV dvCurOps2) (eMul (eC 2) (eV dvV))) (eC 1))),
      hBuildMergeFilterSide dvS2Ptr 0,
      hBuildMergeFilterSide dvS3Ptr 1,
      hBuildMergeInt ]

private lemma mg2P1VBody_nso : mg2P1VBody.NoStoreOut = true := by
  dsimp only [mg2P1VBody, mSeqList]
  simp only [MemStmt.NoStoreOut, Bool.and_eq_true, hAssign_noStoreOut,
    hBuildMergeFilterSide_noStoreOut, hBuildMergeInt_noStoreOut, and_self]

private def mg2P1VBodyClobs : List ℕ :=
  [dvTmp8, dvWorkH] ++ buildMergeFilterClobs ++ buildMergeIntClobs
private def mg2P1VClobs : List ℕ := dvV :: dvVBnd :: mg2P1VBodyClobs
private lemma mg2P1VBody_lt300 : ∀ x ∈ mg2P1VBodyClobs, x < 300 := by decide
private lemma mg2P1V_lt300 : ∀ x ∈ mg2P1VClobs, x < 300 := by decide
private lemma mg2Filter_lt300 : ∀ x ∈ buildMergeFilterClobs, x < 300 := by decide
private lemma mg2Int_lt300 : ∀ x ∈ buildMergeIntClobs, x < 300 := by decide
private lemma mg2P1Clobs_lt300 : ∀ x ∈ buildMergePass1Clobs, x < 300 := by decide

private def mg2P1VCost (maxChLen maxOldDeg w : ℕ) : ℕ :=
  1000 + 300 * w + 2 * buildMergeFilterSideCost maxChLen maxOldDeg w +
    buildMergeIntCost maxChLen maxOldDeg w

private lemma mg2P1VGe174 (c d w : ℕ) : 174 ≤ mg2P1VCost c d w := by
  dsimp only [mg2P1VCost]; omega

private lemma mg2P1VSum (c d w : ℕ) :
    (66 * w + 234) + ((66 * w + 294) +
      (buildMergeFilterSideCost c d w +
        (buildMergeFilterSideCost c d w + buildMergeIntCost c d w))) ≤
      mg2P1VCost c d w - 174 := by
  dsimp only [mg2P1VCost]; omega

private lemma mg2P1Sum (numA numW c d w : ℕ) :
    906 + (buildMergeArcsCost numA w + ((132 * w + 570) +
      (126 + numW * mg2P1VCost c d w))) ≤ buildMergePass1Cost numA numW c d w := by
  dsimp only [buildMergePass1Cost, mg2P1VCost]; omega

private lemma mg2P1VLoop {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    {sh : FGShape} {P' : Type} [Fintype P'] [DecidableEq P']
    (S : CanonSlots sh) (π : sh.Pos → P')
    (children : ∀ w', List {v : sh.Pos // π v = w'})
    (hnd : ∀ w', (children w').Nodup) (hcomp : ∀ w' v, v ∈ children w')
    {numV numA numW : ℕ} (cV : Fin numV ≃ sh.Pos) (cA : Fin numA ≃ sh.Arc)
    (cW : Fin numW ≃ P')
    {wm w17 : ℕ → ℕ} (om : ℕ → ℕ) (r17 : ℕ) (hw17 : ∀ a, w17 a < 2 ^ w)
    (oldFg piPtr chHdrPtr hpLo mid1 hpInit maxChLen maxOldDeg : ℕ)
    (h32_lo : 300 ≤ hpLo) (hLoMid : hpLo ≤ mid1) (hMidInit : mid1 ≤ hpInit)
    (h32_pi : 0 < numV → 300 ≤ piPtr) (hPiEnd : piPtr + numV ≤ hpInit)
    (h32_ch : 0 < numW → 300 ≤ chHdrPtr) (hChHdrEnd : chHdrPtr + 2 * numW ≤ hpInit)
    (hFG : FGMem wm oldFg S cV cA hpLo mid1)
    (hPi : ∀ vIdx : Fin numV, wm (piPtr + vIdx.val) = (cW.symm (π (cV vIdx))).val)
    (hChHdr : ∀ wIdx : Fin numW, let ch := children (cW wIdx)
      let chP := wm (chHdrPtr + 2 * wIdx.val)
      wm (chHdrPtr + 2 * wIdx.val + 1) = ch.length ∧
      (0 < ch.length → 300 ≤ chP ∧ chP + ch.length ≤ hpInit) ∧
      ∀ i : Fin ch.length, wm (chP + i.val) = (cV.symm (ch[i.val]'i.isLt).1).val)
    (hMaxCh : ∀ w', (children w').length ≤ maxChLen)
    (hMaxOld : ∀ v, S.outDeg v ≤ maxOldDeg ∧ S.inDeg v ≤ maxOldDeg)
    (hMaxCh_half : maxChLen < 2 ^ (w - 1)) (hMaxOld_half : maxOldDeg < 2 ^ (w - 1))
    (hNumV_half : numV < 2 ^ (w - 1)) (hNumA_half : numA < 2 ^ (w - 1))
    (hNumW_half : numW < 2 ^ (w - 1))
    (hNumA'_w : (mergeExtArcList
      (fun e : Fin numA => (cW.symm (π (sh.src (cA e)))).val)
      (fun e : Fin numA => (cW.symm (π (sh.dst (cA e)))).val) numA).length < 2 ^ w)
    (hTau_w : ∀ w', (∑ k : Fin (mergeIntList S π children w').length,
      sh.b ((mergeIntList S π children w')[k.val]'k.isLt).1.1) < 2 ^ w)
    (h17_mem : ∀ a, 300 ≤ a → a < hpInit → w17 a = wm a)
    (h17_ext : ∀ (e : Fin numA) (hne : π (sh.src (cA e)) ≠ π (sh.dst (cA e))),
      w17 (hpInit + e.val) = ((mergeExtArcEquiv cA cW π).symm ⟨cA e, hne⟩).val)
    (outHdrPtr : ℕ)
    (hout_eq : outHdrPtr = hpInit + numA + 3 * (mergeExtArcList
      (fun e : Fin numA => (cW.symm (π (sh.src (cA e)))).val)
      (fun e : Fin numA => (cW.symm (π (sh.dst (cA e)))).val) numA).length)
    (hHpFG_w : outHdrPtr + 2 * numW + 2 * numW + numW +
      ∑ wIdx : Fin numW, ((S.merge π children hnd hcomp).outDeg (cW wIdx) +
        (S.merge π children hnd hcomp).inDeg (cW wIdx)) < 2 ^ w)
    (h17_p2 : w17 dvP2 = numW) (h17_co2 : w17 dvCurOps2 = chHdrPtr)
    (h17_wg : w17 dvWorkG = wm (oldFg + 2)) (h17_wf : w17 dvWorkF = wm (oldFg + 3))
    (h17_rk : w17 dvRoundK = piPtr) (h17_s0 : w17 dvS0Ptr = hpInit)
    (h17_s2 : w17 dvS2Ptr = outHdrPtr) (h17_s3 : w17 dvS3Ptr = outHdrPtr + 2 * numW)
    (h17_s4 : w17 dvS4Ptr = outHdrPtr + 2 * numW + 2 * numW)
    (h17_hp : w17 dvHeap = outHdrPtr + 2 * numW + 2 * numW + numW)
    (hrem : 126 + numW * mg2P1VCost maxChLen maxOldDeg w ≤ r17) :
    let S' := S.merge π children hnd hcomp
    let cA' := mergeExtArcEquiv cA cW π
    let inHdrPtr := outHdrPtr + 2 * numW
    let tauPtr := inHdrPtr + 2 * numW
    let hpF0 := tauPtr + numW
    let hpFG := hpF0 + ∑ wIdx : Fin numW, (S'.outDeg (cW wIdx) + S'.inDeg (cW wIdx))
    ∃ w18 r18,
      evalMemStmt w R A u Dc (hForRange dvV dvVBnd (eC 0) (eV dvP2) mg2P1VBody)
        w17 om r17 = some (w18, om, r18) ∧
      r17 - (126 + numW * mg2P1VCost maxChLen maxOldDeg w) ≤ r18 ∧
      w18 dvHeap = hpFG ∧
      (∀ wIdx : Fin numW,
        let outP := w18 (outHdrPtr + 2 * wIdx.val)
        let inP := w18 (inHdrPtr + 2 * wIdx.val)
        w18 (outHdrPtr + 2 * wIdx.val + 1) = S'.outDeg (cW wIdx) ∧
        (0 < S'.outDeg (cW wIdx) → hpF0 ≤ outP ∧ outP + S'.outDeg (cW wIdx) ≤ hpFG ∧
          ∀ q : Fin (S'.outDeg (cW wIdx)),
            w18 (outP + q.val) = (cA'.symm (S'.outSlots (cW wIdx) q).1).val) ∧
        w18 (inHdrPtr + 2 * wIdx.val + 1) = S'.inDeg (cW wIdx) ∧
        (0 < S'.inDeg (cW wIdx) → hpF0 ≤ inP ∧ inP + S'.inDeg (cW wIdx) ≤ hpFG ∧
          ∀ q : Fin (S'.inDeg (cW wIdx)),
            w18 (inP + q.val) = (cA'.symm (S'.inSlots (cW wIdx) q).1).val) ∧
        w18 (tauPtr + wIdx.val) = ∑ k : Fin (mergeIntList S π children (cW wIdx)).length,
          sh.b ((mergeIntList S π children (cW wIdx))[k.val]'k.isLt).1.1) ∧
      (∀ e : Fin numA,
        (∀ h : π (sh.src (cA e)) ≠ π (sh.dst (cA e)),
          w18 (hpInit + e.val) = (cA'.symm ⟨cA e, h⟩).val) ∧
        (∀ h : π (sh.src (cA e)) = π (sh.dst (cA e)),
          w18 (hpInit + e.val) =
            mg2IntOff S π children hnd hcomp (π (sh.src (cA e))) (cA e) h rfl)) ∧
      (∀ x, 32 ≤ x → x ∉ mg2P1VClobs →
        (x < hpInit ∨ hpInit + numA ≤ x) →
        (x < outHdrPtr ∨ hpFG ≤ x) → w18 x = w17 x) := by
  intro S' cA' inHdrPtr tauPtr hpF0 hpFG
  obtain ⟨hw1, _, _, h300⟩ := mg2W9 hw
  have h1_w : 1 < 2 ^ w := lt_of_lt_of_le (by decide) h300
  have h2_w : 2 < 2 ^ w := lt_of_lt_of_le (by decide) h300
  let oldVTbl := wm (oldFg + 2)
  let oldATbl := wm (oldFg + 3)
  rcases hFG with ⟨_, _, hfg_lo, hfg_vt, hfg_at, hfg_hi, hfg_v, hfg_a⟩
  have hinit300 : 300 ≤ hpInit := le_trans h32_lo (le_trans hLoMid hMidInit)
  have hvt300 : 300 ≤ oldVTbl := le_trans (le_trans h32_lo hfg_lo) (mg2LeOfAddLe hfg_vt)
  have hat300 : 300 ≤ oldATbl := le_trans hvt300 (mg2LeOfAddLe hfg_at)
  have hat_end : oldATbl + 3 * numA ≤ hpInit := le_trans hfg_hi hMidInit
  have hvt_end : oldVTbl + 5 * numV ≤ hpInit := le_trans hfg_at (mg2LeOfAddLe hat_end)
  have hai_le_oh : hpInit + numA ≤ outHdrPtr := hout_eq ▸ Nat.le_add_right _ _
  have hinit_le_oh : hpInit ≤ outHdrPtr := mg2LeOfAddLe hai_le_oh
  have hoh_le_ih : outHdrPtr ≤ inHdrPtr := Nat.le_add_right _ _
  have hih_le_tau : inHdrPtr ≤ tauPtr := Nat.le_add_right _ _
  have htau_le_f0 : tauPtr ≤ hpF0 := Nat.le_add_right _ _
  have hoh_le_f0 : outHdrPtr ≤ hpF0 := le_trans hoh_le_ih (le_trans hih_le_tau htau_le_f0)
  have hinit_le_f0 : hpInit ≤ hpF0 := le_trans hinit_le_oh hoh_le_f0
  have hai_le_f0 : hpInit + numA ≤ hpF0 := le_trans hai_le_oh hoh_le_f0
  have hoh300 : 300 ≤ outHdrPtr := le_trans hinit300 hinit_le_oh
  have hih300 : 300 ≤ inHdrPtr := le_trans hoh300 hoh_le_ih
  have htau300 : 300 ≤ tauPtr := le_trans hih300 hih_le_tau
  have hf0_300 : 300 ≤ hpF0 := le_trans htau300 htau_le_f0
  have hf0_w : hpF0 < 2 ^ w := mg2LtOfAddLt hHpFG_w
  have hinit_w : hpInit < 2 ^ w := lt_of_le_of_lt hinit_le_f0 hf0_w
  let srcFn : Fin numA → ℕ := fun e => (cV.symm (sh.src (cA e))).val
  let dstFn : Fin numA → ℕ := fun e => (cV.symm (sh.dst (cA e))).val
  let widFn : Fin numA → ℕ := fun e => sh.b (cA e)
  let psFn : Fin numA → ℕ := fun e => (cW.symm (π (sh.src (cA e)))).val
  let pdFn : Fin numA → ℕ := fun e => (cW.symm (π (sh.dst (cA e)))).val
  let numA' := (mergeExtArcList psFn pdFn numA).length
  let extIdxFn : Fin numA → ℕ := fun e =>
    if h : π (sh.src (cA e)) ≠ π (sh.dst (cA e)) then (cA'.symm ⟨cA e, h⟩).val else 0
  have hps_eq : ∀ e : Fin numA, psFn e = pdFn e ↔ π (sh.src (cA e)) = π (sh.dst (cA e)) :=
    mg2PsEqIff cA cW π
  have hpi_of_a : 0 < numA → 300 ≤ piPtr := fun h0 =>
    h32_pi (Nat.zero_lt_of_lt (cV.symm (sh.src (cA ⟨0, h0⟩))).isLt)
  have hpi_lt : ∀ e : Fin numA, piPtr + srcFn e < hpInit ∧ piPtr + dstFn e < hpInit := fun e =>
    ⟨mg2AddLtOfLe hPiEnd (cV.symm _).isLt, mg2AddLtOfLe hPiEnd (cV.symm _).isLt⟩
  have hpi_val : ∀ e : Fin numA, wm (piPtr + srcFn e) = psFn e ∧
      wm (piPtr + dstFn e) = pdFn e := fun e => by
    refine ⟨(hPi (cV.symm (sh.src (cA e)))).trans ?_,
      (hPi (cV.symm (sh.dst (cA e)))).trans ?_⟩
    · dsimp only [psFn]; rw [cV.apply_symm_apply]
    · dsimp only [pdFn]; rw [cV.apply_symm_apply]
  let tauOf : P' → ℕ := fun w' =>
    ∑ k : Fin (mergeIntList S π children w').length,
      sh.b ((mergeIntList S π children w')[k.val]'k.isLt).1.1
  let sideDegSum : Fin numW → ℕ := fun k => S'.outDeg (cW k) + S'.inDeg (cW k)
  let InvV : ℕ → (ℕ → ℕ) → Prop := fun m wV =>
    m ≤ numW ∧ wV dvVBnd = numW ∧ wV dvV = numW - m ∧
    wV dvHeap = hpF0 + finPrefixTake sideDegSum (numW - m) ∧
    (∀ e : Fin numA, psFn e ≠ pdFn e → wV (hpInit + e.val) = extIdxFn e) ∧
    (∀ k : Fin numW, k.val < numW - m →
      let outP := wV (outHdrPtr + 2 * k.val)
      let inP := wV (inHdrPtr + 2 * k.val)
      wV (outHdrPtr + 2 * k.val + 1) = S'.outDeg (cW k) ∧
      (0 < S'.outDeg (cW k) → hpF0 ≤ outP ∧ outP + S'.outDeg (cW k) ≤ wV dvHeap ∧
        ∀ q : Fin (S'.outDeg (cW k)),
          wV (outP + q.val) = (cA'.symm (S'.outSlots (cW k) q).1).val) ∧
      wV (inHdrPtr + 2 * k.val + 1) = S'.inDeg (cW k) ∧
      (0 < S'.inDeg (cW k) → hpF0 ≤ inP ∧ inP + S'.inDeg (cW k) ≤ wV dvHeap ∧
        ∀ q : Fin (S'.inDeg (cW k)),
          wV (inP + q.val) = (cA'.symm (S'.inSlots (cW k) q).1).val) ∧
      wV (tauPtr + k.val) = tauOf (cW k) ∧
      (∀ (e : Fin numA) (h : π (sh.src (cA e)) = π (sh.dst (cA e))),
        π (sh.src (cA e)) = cW k →
        wV (hpInit + e.val) =
          mg2IntOff S π children hnd hcomp (π (sh.src (cA e))) (cA e) h rfl)) ∧
    (∀ x, 32 ≤ x → x ∉ mg2P1VClobs →
      (x < hpInit ∨ hpInit + numA ≤ x) →
      (x < outHdrPtr ∨ wV dvHeap ≤ x) → wV x = w17 x)
  have hfrV : ∀ m wA wB, (∀ x, 32 ≤ x → wA x = wB x) → InvV m wA → InvV m wB := by
    intro m wA wB heq ⟨hm, hbv, hvv, hhp, hext, hrows, hki⟩
    have hhp_eq : wB dvHeap = wA dvHeap := (heq dvHeap (by decide)).symm
    refine ⟨hm, (heq _ (by decide)).symm.trans hbv, (heq _ (by decide)).symm.trans hvv,
      hhp_eq.trans hhp,
      fun e hne => (heq _ (mg2Ge32 (mg2GeAdd hinit300 _))).symm.trans (hext e hne),
      fun k hk => ?_,
      fun x hx hn r1 r2 => (heq x hx).symm.trans (hki x hx hn r1 (hhp_eq ▸ r2))⟩
    obtain ⟨o1, o2, i1, i2, ht, hint⟩ := hrows k hk
    dsimp only
    rw [← heq _ (mg2Ge32 (mg2GeAdd hoh300 _)), ← heq _ (mg2Ge32 (mg2GeAdd hih300 _)), hhp_eq]
    refine ⟨(heq _ (mg2Ge32 (mg2GeAdd2 hoh300 _ 1))).symm.trans o1,
      fun ho => let ⟨a1, a2, a3⟩ := o2 ho
        ⟨a1, a2, fun q => (heq _ (mg2Ge32 (mg2GeAdd (le_trans hf0_300 a1) _))).symm.trans (a3 q)⟩,
      (heq _ (mg2Ge32 (mg2GeAdd2 hih300 _ 1))).symm.trans i1,
      fun hi => let ⟨a1, a2, a3⟩ := i2 hi
        ⟨a1, a2, fun q => (heq _ (mg2Ge32 (mg2GeAdd (le_trans hf0_300 a1) _))).symm.trans (a3 q)⟩,
      (heq _ (mg2Ge32 (mg2GeAdd htau300 _))).symm.trans ht,
      fun e h hs => (heq _ (mg2Ge32 (mg2GeAdd hinit300 _))).symm.trans (hint e h hs)⟩
  have hinitV : ∀ wA, (∀ x, 32 ≤ x → wA x =
      Function.update (Function.update w17 dvV 0) dvVBnd numW x) → InvV numW wA := by
    intro wA hA
    refine ⟨le_rfl, ?_, ?_, ?_, fun e hne => ?_,
      fun _ hk => absurd hk (by rw [Nat.sub_self]; exact Nat.not_lt_zero _),
      fun x hx hn _ _ => ?_⟩
    · rw [hA _ (by decide), Function.update_self]
    · rw [hA _ (by decide), Function.update_of_ne (by decide), Function.update_self, Nat.sub_self]
    · rw [hA _ (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        h17_hp, Nat.sub_self, finPrefixTake_zero, Nat.add_zero]
    · have hne' : π (sh.src (cA e)) ≠ π (sh.dst (cA e)) := fun h => hne ((hps_eq e).mpr h)
      rw [hA _ (mg2Ge32 (mg2GeAdd hinit300 _)),
        mg2UpdHi (by decide) (mg2GeAdd hinit300 _),
        mg2UpdHi (by decide) (mg2GeAdd hinit300 _), h17_ext e hne']
      dsimp only [extIdxFn]; rw [dif_pos hne']
    · rw [hA x hx, Function.update_of_ne (mg2NeOfNotMem (by decide) hn),
        Function.update_of_ne (mg2NeOfNotMem (by decide) hn)]
  have hloV : ∀ m wV, InvV m wV → wV dvVBnd = numW ∧ wV dvV = numW - m ∧
      (0 < m → wV dvV < numW) := fun _ _ ⟨hm, hbv, hvv, _⟩ =>
    ⟨hbv, hvv, fun h0 => hvv.symm ▸ mg2SubLt h0 hm⟩
  have hstepV : ∀ m wV oV rV, 0 < m → InvV m wV → (∀ a, wV a < 2 ^ w) →
      mg2P1VCost maxChLen maxOldDeg w - 174 ≤ rV → ∃ wV' oV' rV',
        evalMemStmt w R A u Dc mg2P1VBody wV oV rV = some (wV', oV', rV') ∧
        rV - (mg2P1VCost maxChLen maxOldDeg w - 174) ≤ rV' ∧
        wV' dvV = wV dvV ∧ wV' dvVBnd = wV dvVBnd ∧
        InvV (m - 1) (Function.update wV' dvV (wV dvV + 1)) := by
    intro m wV oV rV hm_pos ⟨hm_le, hbv, hvv, hhp, hext, hrows, hki⟩ hwV hrV
    let wIdx : Fin numW := ⟨numW - m, mg2SubLt hm_pos hm_le⟩
    let w' := cW wIdx
    let ch := children w'
    let chLen := ch.length
    let chP := wm (chHdrPtr + 2 * wIdx.val)
    let hpOut := hpF0 + finPrefixTake sideDegSum wIdx.val
    let hpIn := hpOut + S'.outDeg w'
    let hpEndV := hpOut + sideDegSum wIdx
    have hsub1 : numW - (m - 1) = wIdx.val + 1 := mg2SubPred hm_pos hm_le
    have hsuccV : finPrefixTake sideDegSum (wIdx.val + 1) =
        finPrefixTake sideDegSum wIdx.val + sideDegSum wIdx :=
      finPrefixTake_succ sideDegSum wIdx.isLt
    have hEndV_le : hpEndV ≤ hpFG := by
      dsimp only [hpEndV, hpOut, hpFG]; rw [Nat.add_assoc]
      exact Nat.add_le_add_left (finPrefixTake_add_le sideDegSum wIdx) hpF0
    have hEndV_w : hpEndV < 2 ^ w := lt_of_le_of_lt hEndV_le hHpFG_w
    have hIn_end : hpIn + S'.inDeg w' = hpEndV := Nat.add_assoc _ _ _
    have hf0_le_out : hpF0 ≤ hpOut := Nat.le_add_right _ _
    have hout_le_in : hpOut ≤ hpIn := Nat.le_add_right _ _
    have hinit_le_out : hpInit ≤ hpOut := le_trans hinit_le_f0 hf0_le_out
    have hinit_le_in : hpInit ≤ hpIn := le_trans hinit_le_out hout_le_in
    have hout300 : 300 ≤ hpOut := le_trans hf0_300 hf0_le_out
    have hin300 : 300 ≤ hpIn := le_trans hout300 hout_le_in
    have hoh_w_le : outHdrPtr + 2 * wIdx.val + 2 ≤ inHdrPtr :=
      mg2StrideLe wIdx.isLt le_rfl
    have hih_w_le : inHdrPtr + 2 * wIdx.val + 2 ≤ tauPtr :=
      mg2StrideLe wIdx.isLt le_rfl
    have htau_w_lt : tauPtr + wIdx.val < hpF0 := mg2AddLtOfLe le_rfl wIdx.isLt
    have hw_half : wIdx.val < 2 ^ (w - 1) := lt_trans wIdx.isLt hNumW_half
    have hV_mem : ∀ a, 300 ≤ a → a < hpInit → wV a = wm a := fun a ha hlt =>
      (hki a (mg2Ge32 ha) (mg2NotMem300 mg2P1V_lt300 ha) (Or.inl hlt)
        (Or.inl (lt_of_lt_of_le hlt hinit_le_oh))).trans (h17_mem a ha hlt)
    have hV_reg : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ mg2P1VClobs → wV s = w17 s := fun s hs hn =>
      hki s hs.1 hn (Or.inl (mg2Lt300 hs.2 hinit300)) (Or.inl (mg2Lt300 hs.2 hoh300))
    have hch300 : 300 ≤ chHdrPtr := h32_ch (Nat.zero_lt_of_lt wIdx.isLt)
    have hch0_300 : 300 ≤ chHdrPtr + 2 * wIdx.val := mg2GeAdd hch300 _
    have hch1_300 : 300 ≤ chHdrPtr + 2 * wIdx.val + 1 := mg2GeAdd hch0_300 1
    have hch0_lt : chHdrPtr + 2 * wIdx.val < hpInit :=
      mg2StrideLt0 wIdx.isLt (by decide) hChHdrEnd
    have hch1_lt : chHdrPtr + 2 * wIdx.val + 1 < hpInit :=
      mg2StrideLt wIdx.isLt (by decide) hChHdrEnd
    obtain ⟨hch_len, hch_pos, hch_elem⟩ := hChHdr wIdx
    have hV_co2 := (hV_reg dvCurOps2 (by decide) (by decide)).trans h17_co2
    have hbud := mg2RemInit (mg2P1VSum maxChLen maxOldDeg w) hrV
    obtain ⟨u1, ru1, eu1, hru1, hu1_lt, huv1, hf1u⟩ :=
      mg2AssignLoadAddMul R A u Dc hw1 h300 dvTmp8 dvCurOps2 2 dvV (by decide) (by decide)
        oV rV hwV hV_co2 hvv h2_w hw_half (mg2Ge32 hch0_300) (lt_trans hch0_lt hinit_w)
        (hV_mem _ hch0_300 hch0_lt) (mg2HeadS hbud)
    have hbud := mg2TailS hbud hru1
    obtain ⟨u2, ru2, eu2, hru2, hu2_lt, huv2, hf2u⟩ :=
      mg2AssignLoadAddMulC R A u Dc hw1 h300 dvWorkH dvCurOps2 2 dvV 1 (by decide) (by decide)
        oV ru1 hu1_lt ((hf1u _ (by decide) (by decide)).trans hV_co2)
        ((hf1u _ (by decide) (by decide)).trans hvv) h2_w h1_w hw_half
        (mg2Ge32 hch1_300) (lt_trans hch1_lt hinit_w)
        ((mg2FrHeap hf1u (by decide) hch1_300).trans
          ((hV_mem _ hch1_300 hch1_lt).trans hch_len)) (mg2HeadS hbud)
    have hbud := mg2TailS hbud hru2
    have hfr02 : ∀ a, 32 ≤ a → a ∉ [dvTmp8, dvWorkH] → u2 a = wV a := fun a ha hn =>
      (hf2u a ha (mg2NeOfNotMem (by decide) hn)).trans
        (hf1u a ha (mg2NeOfNotMem (by decide) hn))
    have h2_mem : ∀ a, 300 ≤ a → a < hpInit → u2 a = wm a := fun a ha hlt =>
      (hfr02 a (mg2Ge32 ha) (mg2NotMem300 (by decide) ha)).trans (hV_mem a ha hlt)
    have h2_reg : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ mg2P1VClobs → u2 s = w17 s := fun s hs hn =>
      (hfr02 s hs.1 (mg2SubMem (by decide) hn)).trans (hV_reg s hs hn)
    have h2_v : u2 dvV = wIdx.val := (hfr02 _ (by decide) (by decide)).trans hvv
    have h2_t8 : u2 dvTmp8 = chP := (hf2u _ (by decide) (by decide)).trans huv1
    have h2_ext : ∀ e : Fin numA, psFn e ≠ pdFn e →
        u2 (hpInit + e.val) = extIdxFn e ∧ extIdxFn e < numA' := fun e hne =>
      ⟨(hfr02 _ (mg2Ge32 (mg2GeAdd hinit300 _))
          (mg2NotMem300 (by decide) (mg2GeAdd hinit300 _))).trans (hext e hne),
        by dsimp only [extIdxFn]
           rw [dif_pos (fun h => hne ((hps_eq e).mpr h))]; exact Fin.isLt _⟩
    have hmap_eq := mergeFilterFlat_eq_map S π children hnd hcomp cA cW w'
    let chFn : Fin chLen → Fin numV := fun i => cV.symm (ch[i.val]'i.isLt).1
    let outFlat := ((List.finRange chLen).map fun i =>
      (List.finRange (S.outDeg (cV (chFn i)))).filterMap fun j =>
        let e := cA.symm (S.outSlots (cV (chFn i)) j).1
        if psFn e ≠ pdFn e then some (extIdxFn e) else none).flatten
    let inFlat := ((List.finRange chLen).map fun i =>
      (List.finRange (S.inDeg (cV (chFn i)))).filterMap fun j =>
        let e := cA.symm (S.inSlots (cV (chFn i)) j).1
        if psFn e ≠ pdFn e then some (extIdxFn e) else none).flatten
    have houtFlat_eq : outFlat =
        (mergeExtOutList S π children w').map (fun a => (cA'.symm a.1).val) := by
      refine Eq.trans ?_ hmap_eq.1
      dsimp only [outFlat, chFn]
      congr 1; exact List.map_congr_left fun i _ =>
        mg2OutFiltSeg_congr S cA psFn pdFn extIdxFn (cV.apply_symm_apply _)
    have hinFlat_eq : inFlat =
        (mergeExtInList S π children w').map (fun a => (cA'.symm a.1).val) := by
      refine Eq.trans ?_ hmap_eq.2
      dsimp only [inFlat, chFn]
      congr 1; exact List.map_congr_left fun i _ =>
        mg2InFiltSeg_congr S cA psFn pdFn extIdxFn (cV.apply_symm_apply _)
    have houtFlat_len : outFlat.length = S'.outDeg w' := by
      rw [houtFlat_eq, List.length_map]; rfl
    have hinFlat_len : inFlat.length = S'.inDeg w' := by
      rw [hinFlat_eq, List.length_map]; rfl
    have hmk_ch : ∀ {wx : ℕ → ℕ}, (∀ a, 300 ≤ a → a < hpInit → wx a = wm a) →
        ∀ i : Fin chLen, wx (chP + i.val) = (chFn i).val := fun hm i =>
      let ⟨a, b⟩ := hch_pos (Nat.zero_lt_of_lt i.isLt)
      (hm _ (mg2GeAdd a _) (mg2AddLtOfLe b i.isLt)).trans (hch_elem i)
    have hmk_at : ∀ {wx : ℕ → ℕ}, (∀ a, 300 ≤ a → a < hpInit → wx a = wm a) →
        ∀ e : Fin numA, wx (oldATbl + 3 * e.val) = srcFn e ∧
          wx (oldATbl + 3 * e.val + 1) = dstFn e ∧
          wx (oldATbl + 3 * e.val + 2) = widFn e := fun hm e =>
      ⟨(hm _ (mg2GeAdd hat300 _) (mg2StrideLt0 e.isLt (by decide) hat_end)).trans (hfg_a e).1,
        (hm _ (mg2GeAdd2 hat300 _ 1) (mg2StrideLt e.isLt (by decide) hat_end)).trans (hfg_a e).2.1,
        (hm _ (mg2GeAdd2 hat300 _ 2) (mg2StrideLt e.isLt (by decide) hat_end)).trans (hfg_a e).2.2⟩
    have hmk_pi : ∀ {wx : ℕ → ℕ}, (∀ a, 300 ≤ a → a < hpInit → wx a = wm a) →
        ∀ e : Fin numA, wx (piPtr + srcFn e) = psFn e ∧
          wx (piPtr + dstFn e) = pdFn e := fun hm e =>
      let hp := hpi_of_a (Nat.zero_lt_of_lt e.isLt)
      ⟨(hm _ (mg2GeAdd hp _) (hpi_lt e).1).trans (hpi_val e).1,
        (hm _ (mg2GeAdd hp _) (hpi_lt e).2).trans (hpi_val e).2⟩
    have hmk_ov0 : ∀ {wx : ℕ → ℕ} {hi : ℕ}, hpInit ≤ hi →
        (∀ a, 300 ≤ a → a < hpInit → wx a = wm a) →
        ∀ vIdx : Fin numV,
          wx (oldVTbl + 5 * vIdx.val) = S.outDeg (cV vIdx) ∧
          wx (oldVTbl + 5 * vIdx.val + 3) = wm (oldVTbl + 5 * vIdx.val + 3) ∧
          (0 < S.outDeg (cV vIdx) → 300 ≤ wm (oldVTbl + 5 * vIdx.val + 3) ∧
            wm (oldVTbl + 5 * vIdx.val + 3) + 2 * S.outDeg (cV vIdx) ≤ hi) ∧
          ∀ j : Fin (S.outDeg (cV vIdx)),
            wx (wm (oldVTbl + 5 * vIdx.val + 3) + 2 * j.val) =
              (cA.symm (S.outSlots (cV vIdx) j).1).val := fun hhi hm vIdx => by
      obtain ⟨d0, _, _, ho, _⟩ := hfg_v vIdx
      refine ⟨(hm _ (mg2GeAdd hvt300 _) (mg2StrideLt0 vIdx.isLt (by decide) hvt_end)).trans d0,
        hm _ (mg2GeAdd2 hvt300 _ 3) (mg2StrideLt vIdx.isLt (by decide) hvt_end),
        fun h0 => let ⟨a, b, _⟩ := ho h0
          ⟨le_trans h32_lo a, le_trans b (le_trans hMidInit hhi)⟩,
        fun j => let ⟨a, b, c⟩ := ho (Nat.zero_lt_of_lt j.isLt)
          (hm _ (mg2GeAdd (le_trans h32_lo a) _)
            (lt_of_lt_of_le (mg2StrideLt0 j.isLt (by decide) b) hMidInit)).trans (c j).1⟩
    have hoh_w_le_out : outHdrPtr + 2 * wIdx.val + 2 ≤ hpOut :=
      le_trans hoh_w_le (le_trans hih_le_tau (le_trans htau_le_f0 hf0_le_out))
    have hout_hp_w : hpOut + outFlat.length < 2 ^ w := by
      rw [houtFlat_len]; exact mg2LtOfAddLt (hIn_end.symm ▸ hEndV_w)
    obtain ⟨u3, ru3, eu3, hru3, u3_hp, u3_p, u3_l, u3_rows, hf3u⟩ :=
      evalMemStmt_hBuildMergeFilterSide (R := R) (A := A) (u := u) (Dc := Dc)
        (om := oV) (rem := ru2) hw dvS2Ptr 0 (Or.inl rfl) (by decide) (by decide) hu2_lt
        outHdrPtr chP oldVTbl oldATbl piPtr hpInit wIdx.val chLen numV numA numA'
        maxChLen maxOldDeg hpOut chFn (fun vIdx => S.outDeg (cV vIdx))
        (fun vIdx => wm (oldVTbl + 5 * vIdx.val + 3))
        (fun vIdx j => cA.symm (S.outSlots (cV vIdx) j).1) srcFn dstFn psFn pdFn extIdxFn
        (hmk_ch h2_mem) (hmk_ov0 hinit_le_out h2_mem)
        (fun e => ⟨(hmk_at h2_mem e).1, (hmk_at h2_mem e).2.1⟩) (hmk_pi h2_mem) h2_ext
        (fun h0 => (hch_pos h0).1) (fun h0 => le_trans (hch_pos h0).2 hinit_le_out)
        hvt300 (le_trans hvt_end hinit_le_out) (fun _ => hat300) (le_trans hat_end hinit_le_out)
        hpi_of_a (fun e => ⟨lt_of_lt_of_le (hpi_lt e).1 hinit_le_out,
          lt_of_lt_of_le (hpi_lt e).2 hinit_le_out⟩)
        (fun _ => hinit300) (le_trans hai_le_f0 hf0_le_out)
        hoh300 hoh_w_le_out hout300 (hMaxCh w') (fun vIdx => (hMaxOld (cV vIdx)).1)
        hMaxCh_half hMaxOld_half hNumV_half hNumA_half hNumA'_w hw_half hout_hp_w
        h2_v huv2 h2_t8
        ((h2_reg _ (by decide) (by decide)).trans h17_wg)
        ((h2_reg _ (by decide) (by decide)).trans h17_wf)
        ((h2_reg _ (by decide) (by decide)).trans h17_rk)
        ((h2_reg _ (by decide) (by decide)).trans h17_s0)
        ((h2_reg _ (by decide) (by decide)).trans h17_s2)
        ((hfr02 _ (by decide) (by decide)).trans hhp) (mg2HeadS hbud)
    have hbud := mg2TailS hbud hru3
    have hu3_lt := (evalMemStmt_props w R A u Dc hw1 ru2 _ u2 oV u3 oV ru3 eu3 hu2_lt).2
    have h3_hp : u3 dvHeap = hpIn := u3_hp.trans (congrArg (hpOut + ·) houtFlat_len)
    have h3_l : u3 (outHdrPtr + 2 * wIdx.val + 1) = S'.outDeg w' := u3_l.trans houtFlat_len
    have hfr23 : ∀ a, 32 ≤ a → a ∉ buildMergeFilterClobs →
        (a < outHdrPtr + 2 * wIdx.val ∨ outHdrPtr + 2 * wIdx.val + 2 ≤ a) →
        (a < hpOut ∨ hpIn ≤ a) → u3 a = u2 a := fun a ha hn r1 r2 =>
      hf3u a ha hn r1 (h3_hp.symm ▸ r2)
    have h3_reg : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ buildMergeFilterClobs → u3 s = u2 s :=
      fun s hs hn => hfr23 s hs.1 hn (Or.inl (mg2Lt300 hs.2 (mg2GeAdd hoh300 _)))
        (Or.inl (mg2Lt300 hs.2 hout300))
    have h3_mem : ∀ a, 300 ≤ a → a < hpInit → u3 a = wm a := fun a ha hlt =>
      (hfr23 a (mg2Ge32 ha) (mg2NotMem300 mg2Filter_lt300 ha)
        (Or.inl (lt_of_lt_of_le hlt (mg2GeAdd hinit_le_oh _)))
        (Or.inl (lt_of_lt_of_le hlt hinit_le_out))).trans (h2_mem a ha hlt)
    have h3_ext : ∀ e : Fin numA, psFn e ≠ pdFn e →
        u3 (hpInit + e.val) = extIdxFn e ∧ extIdxFn e < numA' := fun e hne =>
      have he_lt : hpInit + e.val < outHdrPtr := mg2AddLtOfLe hai_le_oh e.isLt
      ⟨(hfr23 _ (mg2Ge32 (mg2GeAdd hinit300 _))
          (mg2NotMem300 mg2Filter_lt300 (mg2GeAdd hinit300 _))
          (Or.inl (lt_of_lt_of_le he_lt (Nat.le_add_right _ _)))
          (Or.inl (lt_of_lt_of_le he_lt (le_trans hoh_le_f0 hf0_le_out)))).trans (h2_ext e hne).1,
        (h2_ext e hne).2⟩
    have hih_w_le_in : inHdrPtr + 2 * wIdx.val + 2 ≤ hpIn :=
      le_trans hih_w_le (le_trans htau_le_f0 (le_trans hf0_le_out hout_le_in))
    have hin_hp_w : hpIn + inFlat.length < 2 ^ w := by
      rw [hinFlat_len, hIn_end]; exact hEndV_w
    obtain ⟨u4, ru4, eu4, hru4, u4_hp, u4_p, u4_l, u4_rows, hf4u⟩ :=
      evalMemStmt_hBuildMergeFilterSide (R := R) (A := A) (u := u) (Dc := Dc)
        (om := oV) (rem := ru3) hw dvS3Ptr 1 (Or.inr rfl) (by decide) (by decide) hu3_lt
        inHdrPtr chP oldVTbl oldATbl piPtr hpInit wIdx.val chLen numV numA numA'
        maxChLen maxOldDeg hpIn chFn (fun vIdx => S.inDeg (cV vIdx))
        (fun vIdx => wm (oldVTbl + 5 * vIdx.val + 4))
        (fun vIdx j => cA.symm (S.inSlots (cV vIdx) j).1) srcFn dstFn psFn pdFn extIdxFn
        (hmk_ch h3_mem)
        (fun vIdx => by
          obtain ⟨_, d1, _, _, hi⟩ := hfg_v vIdx
          exact ⟨(h3_mem _ (mg2GeAdd2 hvt300 _ 1)
              (mg2StrideLt vIdx.isLt (by decide) hvt_end)).trans d1,
            h3_mem _ (mg2GeAdd2 hvt300 _ 4) (mg2StrideLt vIdx.isLt (by decide) hvt_end),
            fun h0 => let ⟨a, b, _⟩ := hi h0
              ⟨le_trans h32_lo a, le_trans b (le_trans hMidInit hinit_le_in)⟩,
            fun j => let ⟨a, b, c⟩ := hi (Nat.zero_lt_of_lt j.isLt)
              (h3_mem _ (mg2GeAdd (le_trans h32_lo a) _)
                (lt_of_lt_of_le (mg2StrideLt0 j.isLt (by decide) b) hMidInit)).trans (c j).1⟩)
        (fun e => ⟨(hmk_at h3_mem e).1, (hmk_at h3_mem e).2.1⟩) (hmk_pi h3_mem) h3_ext
        (fun h0 => (hch_pos h0).1) (fun h0 => le_trans (hch_pos h0).2 hinit_le_in)
        hvt300 (le_trans hvt_end hinit_le_in) (fun _ => hat300) (le_trans hat_end hinit_le_in)
        hpi_of_a (fun e => ⟨lt_of_lt_of_le (hpi_lt e).1 hinit_le_in,
          lt_of_lt_of_le (hpi_lt e).2 hinit_le_in⟩)
        (fun _ => hinit300) (le_trans hai_le_f0 (le_trans hf0_le_out hout_le_in))
        hih300 hih_w_le_in hin300 (hMaxCh w') (fun vIdx => (hMaxOld (cV vIdx)).2)
        hMaxCh_half hMaxOld_half hNumV_half hNumA_half hNumA'_w hw_half hin_hp_w
        ((h3_reg _ (by decide) (by decide)).trans h2_v)
        ((h3_reg _ (by decide) (by decide)).trans huv2)
        ((h3_reg _ (by decide) (by decide)).trans h2_t8)
        ((h3_reg _ (by decide) (by decide)).trans ((h2_reg _ (by decide) (by decide)).trans h17_wg))
        ((h3_reg _ (by decide) (by decide)).trans ((h2_reg _ (by decide) (by decide)).trans h17_wf))
        ((h3_reg _ (by decide) (by decide)).trans ((h2_reg _ (by decide) (by decide)).trans h17_rk))
        ((h3_reg _ (by decide) (by decide)).trans ((h2_reg _ (by decide) (by decide)).trans h17_s0))
        ((h3_reg _ (by decide) (by decide)).trans ((h2_reg _ (by decide) (by decide)).trans h17_s3))
        h3_hp (mg2HeadS hbud)
    have hbud := mg2TailS hbud hru4
    have hu4_lt := (evalMemStmt_props w R A u Dc hw1 ru3 _ u3 oV u4 oV ru4 eu4 hu3_lt).2
    have h4_hp : u4 dvHeap = hpEndV :=
      u4_hp.trans ((congrArg (hpIn + ·) hinFlat_len).trans hIn_end)
    have h4_l : u4 (inHdrPtr + 2 * wIdx.val + 1) = S'.inDeg w' := u4_l.trans hinFlat_len
    have hfr34 : ∀ a, 32 ≤ a → a ∉ buildMergeFilterClobs →
        (a < inHdrPtr + 2 * wIdx.val ∨ inHdrPtr + 2 * wIdx.val + 2 ≤ a) →
        (a < hpIn ∨ hpEndV ≤ a) → u4 a = u3 a := fun a ha hn r1 r2 =>
      hf4u a ha hn r1 (h4_hp.symm ▸ r2)
    have h4_reg2 : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ buildMergeFilterClobs → u4 s = u2 s :=
      fun s hs hn => (hfr34 s hs.1 hn (Or.inl (mg2Lt300 hs.2 (mg2GeAdd hih300 _)))
        (Or.inl (mg2Lt300 hs.2 hin300))).trans (h3_reg s hs hn)
    have h4_mem : ∀ a, 300 ≤ a → a < hpInit → u4 a = wm a := fun a ha hlt =>
      (hfr34 a (mg2Ge32 ha) (mg2NotMem300 mg2Filter_lt300 ha)
        (Or.inl (lt_of_lt_of_le hlt (mg2GeAdd (le_trans hinit_le_oh hoh_le_ih) _)))
        (Or.inl (lt_of_lt_of_le hlt hinit_le_in))).trans (h3_mem a ha hlt)
    have hArcDisj : ∀ (i1 i2 : Fin chLen) (j1 : Fin (S.outDeg (cV (chFn i1))))
        (j2 : Fin (S.outDeg (cV (chFn i2)))),
        psFn (cA.symm (S.outSlots (cV (chFn i1)) j1).1) =
          pdFn (cA.symm (S.outSlots (cV (chFn i1)) j1).1) →
        cA.symm (S.outSlots (cV (chFn i1)) j1).1 =
          cA.symm (S.outSlots (cV (chFn i2)) j2).1 → i1.val = i2.val ∧ j1.val = j2.val := by
      intro i1 i2 j1 j2 _ heq
      have ha : (S.outSlots (cV (chFn i1)) j1).1 = (S.outSlots (cV (chFn i2)) j2).1 :=
        cA.symm.injective heq
      have hsrc : cV (chFn i1) = cV (chFn i2) := by
        rw [← (S.outSlots _ j1).2, ha, (S.outSlots _ j2).2]
      have hv : (ch[i1.val]'i1.isLt).1 = (ch[i2.val]'i2.isLt).1 := by
        dsimp only [chFn] at hsrc
        rwa [cV.apply_symm_apply, cV.apply_symm_apply] at hsrc
      have hi : i1 = i2 := List.nodup_iff_injective_getElem.mp (hnd w') (Subtype.ext hv)
      subst hi
      exact ⟨rfl, congrArg Fin.val ((S.outSlots (cV (chFn i1))).injective (Subtype.ext ha))⟩
    have hvsum_eq : (fun i : Fin chLen => ∑ j : Fin (S.outDeg (cV (chFn i))),
        if psFn (cA.symm (S.outSlots (cV (chFn i)) j).1) =
            pdFn (cA.symm (S.outSlots (cV (chFn i)) j).1)
        then widFn (cA.symm (S.outSlots (cV (chFn i)) j).1) else 0) =
        (fun i : Fin chLen => ∑ j : Fin (S.outDeg (ch[i.val]'i.isLt).1),
          if π (sh.src (S.outSlots (ch[i.val]'i.isLt).1 j).1) =
              π (sh.dst (S.outSlots (ch[i.val]'i.isLt).1 j).1)
          then sh.b (S.outSlots (ch[i.val]'i.isLt).1 j).1 else 0) :=
      funext fun i => mg2IntVertSum_congr S cA cW π (cV.apply_symm_apply _)
    have hTau_sum_eq : (∑ i : Fin chLen, ∑ j : Fin (S.outDeg (cV (chFn i))),
        if psFn (cA.symm (S.outSlots (cV (chFn i)) j).1) =
            pdFn (cA.symm (S.outSlots (cV (chFn i)) j).1)
        then widFn (cA.symm (S.outSlots (cV (chFn i)) j).1) else 0) = tauOf w' := by
      rw [congrArg (Finset.sum Finset.univ) hvsum_eq]
      exact (mg2MergeTau_eq S π children w').symm
    obtain ⟨u5, ru5, eu5, hru5, u5_tau, u5_am, hf5u⟩ :=
      evalMemStmt_hBuildMergeInt (R := R) (A := A) (u := u) (Dc := Dc)
        (om := oV) (rem := ru4) hw hu4_lt tauPtr chP oldVTbl oldATbl piPtr hpInit wIdx.val
        chLen numV numA maxChLen maxOldDeg chFn (fun vIdx => S.outDeg (cV vIdx))
        (fun vIdx => wm (oldVTbl + 5 * vIdx.val + 3))
        (fun vIdx j => cA.symm (S.outSlots (cV vIdx) j).1) srcFn dstFn widFn psFn pdFn
        (hmk_ch h4_mem) (hmk_ov0 le_rfl h4_mem) (hmk_at h4_mem) (hmk_pi h4_mem) hArcDisj
        (fun h0 => (hch_pos h0).1) (fun h0 => (hch_pos h0).2) hvt300 hvt_end
        (fun _ => hat300) hat_end hpi_of_a hpi_lt hinit300
        (le_trans hai_le_oh (le_trans hoh_le_ih hih_le_tau)) (lt_trans htau_w_lt hf0_w)
        (hMaxCh w') (fun vIdx => (hMaxOld (cV vIdx)).1) hMaxCh_half hMaxOld_half
        hNumV_half hNumA_half (mg2HalfLt hw1 hw_half) (hTau_sum_eq.symm ▸ hTau_w w')
        ((h4_reg2 _ (by decide) (by decide)).trans h2_v)
        ((h4_reg2 _ (by decide) (by decide)).trans huv2)
        ((h4_reg2 _ (by decide) (by decide)).trans h2_t8)
        ((h4_reg2 _ (by decide) (by decide)).trans
          ((h2_reg _ (by decide) (by decide)).trans h17_wg))
        ((h4_reg2 _ (by decide) (by decide)).trans
          ((h2_reg _ (by decide) (by decide)).trans h17_wf))
        ((h4_reg2 _ (by decide) (by decide)).trans
          ((h2_reg _ (by decide) (by decide)).trans h17_rk))
        ((h4_reg2 _ (by decide) (by decide)).trans
          ((h2_reg _ (by decide) (by decide)).trans h17_s0))
        ((h4_reg2 _ (by decide) (by decide)).trans
          ((h2_reg _ (by decide) (by decide)).trans h17_s4)) (mg2HeadL hbud)
    have hfr45_hi : ∀ a, hpInit + numA ≤ a → a ≠ tauPtr + wIdx.val → u5 a = u4 a :=
      fun a ha hnt => hf5u a (mg2Ge32 (le_trans hinit300 (mg2LeOfAddLe ha)))
        (mg2NotMem300 mg2Int_lt300 (le_trans hinit300 (mg2LeOfAddLe ha))) hnt
        (fun _ _ _ => Nat.ne_of_gt (mg2AddLtOfLe ha (Fin.isLt _)))
    have hfr05 : ∀ a, 32 ≤ a → a ∉ mg2P1VBodyClobs →
        (a < outHdrPtr + 2 * wIdx.val ∨ outHdrPtr + 2 * wIdx.val + 2 ≤ a) →
        (a < inHdrPtr + 2 * wIdx.val ∨ inHdrPtr + 2 * wIdx.val + 2 ≤ a) →
        a ≠ tauPtr + wIdx.val → (a < hpOut ∨ hpEndV ≤ a) →
        (∀ e : Fin numA, psFn e = pdFn e → π (sh.src (cA e)) = w' → a ≠ hpInit + e.val) →
        u5 a = wV a := by
      intro a ha hn ro ri rt rhp ham
      have h5 : u5 a = u4 a := hf5u a ha (mg2SubMem (by decide) hn) rt fun i j hp => by
        refine ham _ hp ?_
        rw [cA.apply_symm_apply, (S.outSlots _ j).2]
        dsimp only [chFn]; rw [cV.apply_symm_apply]; exact (ch[i.val]'i.isLt).2
      have hin_le_end : hpIn ≤ hpEndV := hIn_end ▸ Nat.le_add_right _ _
      exact h5.trans ((hfr34 a ha (mg2SubMem (by decide) hn) ri
        (mg2RgWiden hout_le_in le_rfl rhp)).trans
        ((hfr23 a ha (mg2SubMem (by decide) hn) ro
          (mg2RgWiden le_rfl hin_le_end rhp)).trans
          (hfr02 a ha (mg2SubMem (by decide) hn))))
    have h5_v : u5 dvV = wV dvV :=
      hfr05 _ (by decide) (by decide)
        (Or.inl (mg2Lt300 (by decide) (mg2GeAdd hoh300 _)))
        (Or.inl (mg2Lt300 (by decide) (mg2GeAdd hih300 _)))
        (mg2Ne300 (by decide) (mg2GeAdd htau300 _))
        (Or.inl (mg2Lt300 (by decide) hout300))
        (fun _ _ _ => mg2Ne300 (by decide) (mg2GeAdd hinit300 _))
    have h5_vb : u5 dvVBnd = wV dvVBnd :=
      hfr05 _ (by decide) (by decide)
        (Or.inl (mg2Lt300 (by decide) (mg2GeAdd hoh300 _)))
        (Or.inl (mg2Lt300 (by decide) (mg2GeAdd hih300 _)))
        (mg2Ne300 (by decide) (mg2GeAdd htau300 _))
        (Or.inl (mg2Lt300 (by decide) hout300))
        (fun _ _ _ => mg2Ne300 (by decide) (mg2GeAdd hinit300 _))
    have h5_hp : u5 dvHeap = hpEndV :=
      (hf5u dvHeap (by decide) (by decide) (mg2Ne300 (by decide) (mg2GeAdd htau300 _))
        (fun _ _ _ => mg2Ne300 (by decide) (mg2GeAdd hinit300 _))).trans h4_hp
    have h5_am_keep : ∀ e : Fin numA,
        (psFn e = pdFn e → π (sh.src (cA e)) ≠ w') →
        u5 (hpInit + e.val) = wV (hpInit + e.val) := fun e hcond =>
      have he_oh : hpInit + e.val < outHdrPtr := mg2AddLtOfLe hai_le_oh e.isLt
      hfr05 _ (mg2Ge32 (mg2GeAdd hinit300 _))
        (mg2NotMem300 mg2P1VBody_lt300 (mg2GeAdd hinit300 _))
        (Or.inl (lt_of_lt_of_le he_oh (Nat.le_add_right _ _)))
        (Or.inl (lt_of_lt_of_le he_oh (mg2GeAdd hoh_le_ih _)))
        (Nat.ne_of_lt (lt_of_lt_of_le he_oh (mg2GeAdd (le_trans hoh_le_ih hih_le_tau) _)))
        (Or.inl (lt_of_lt_of_le he_oh (le_trans hoh_le_f0 hf0_le_out)))
        (fun e' hp' hs' heq => by
          have hee : e = e' := Fin.ext (Nat.add_left_cancel heq)
          subst hee; exact hcond hp' hs')
    have h5_old_hp : ∀ a, hpF0 ≤ a → a < hpOut → u5 a = wV a := fun a ha hlt =>
      hfr05 a (mg2Ge32 (le_trans hf0_300 ha))
        (mg2NotMem300 mg2P1VBody_lt300 (le_trans hf0_300 ha))
        (Or.inr (le_trans hoh_w_le (le_trans hih_le_tau (le_trans htau_le_f0 ha))))
        (Or.inr (le_trans hih_w_le (le_trans htau_le_f0 ha)))
        (Nat.ne_of_gt (lt_of_lt_of_le htau_w_lt ha))
        (Or.inl hlt)
        (fun e _ _ => Nat.ne_of_gt (lt_of_lt_of_le (mg2AddLtOfLe hai_le_f0 e.isLt) ha))
    refine ⟨u5, oV, ru5, hMemStmt_seq_eq hw1 hwV eu1 (hMemStmt_seq_eq hw1 hu1_lt eu2
        (hMemStmt_seq_eq hw1 hu2_lt eu3 (hMemStmt_seq_eq hw1 hu3_lt eu4 eu5))),
      mg2TailL hbud hru5, h5_v, h5_vb, mg2SubPredLe hm_le, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by decide), h5_vb, hbv]
    · rw [Function.update_self, hvv, hsub1]
    · rw [Function.update_of_ne (by decide), hsub1, hsuccV, h5_hp]; exact Nat.add_assoc _ _ _
    · intro e hne
      rw [mg2UpdHi (by decide) (mg2GeAdd hinit300 _)]
      exact (h5_am_keep e (fun h => absurd h hne)).trans (hext e hne)
    · intro k hk
      dsimp only
      rw [mg2UpdHi (by decide) (mg2GeAdd hoh300 _),
        mg2UpdHi (by decide) (mg2GeAdd2 hoh300 _ 1),
        mg2UpdHi (by decide) (mg2GeAdd hih300 _),
        mg2UpdHi (by decide) (mg2GeAdd2 hih300 _ 1),
        mg2UpdHi (by decide) (mg2GeAdd htau300 _),
        Function.update_of_ne (by decide), h5_hp]
      have hk_lt : k.val < wIdx.val + 1 := hsub1 ▸ hk
      by_cases hlt : k.val < wIdx.val
      · obtain ⟨o1, o2, i1, i2, ht, hint⟩ := hrows k hlt
        have hp_oh : ∀ d, d < 2 → u5 (outHdrPtr + 2 * k.val + d) =
            wV (outHdrPtr + 2 * k.val + d) := fun d hd =>
          have h1 : outHdrPtr + 2 * k.val + d < outHdrPtr + 2 * wIdx.val := mg2StridePrev hlt hd
          have h2 : outHdrPtr + 2 * k.val + d < inHdrPtr :=
            lt_of_lt_of_le h1 (mg2LeOfAddLe hoh_w_le)
          hfr05 _ (mg2Ge32 (mg2GeAdd2 hoh300 _ d))
            (mg2NotMem300 mg2P1VBody_lt300 (mg2GeAdd2 hoh300 _ d))
            (Or.inl h1) (Or.inl (lt_of_lt_of_le h2 (Nat.le_add_right _ _)))
            (Nat.ne_of_lt (lt_of_lt_of_le h2 (mg2GeAdd hih_le_tau _)))
            (Or.inl (lt_of_lt_of_le h2 (le_trans hih_le_tau (le_trans htau_le_f0 hf0_le_out))))
            (fun e _ _ => Nat.ne_of_gt (lt_of_lt_of_le (mg2AddLtOfLe hai_le_oh e.isLt)
              (mg2GeAdd2 le_rfl _ d)))
        have hp_ih : ∀ d, d < 2 → u5 (inHdrPtr + 2 * k.val + d) =
            wV (inHdrPtr + 2 * k.val + d) := fun d hd =>
          have h1 : inHdrPtr + 2 * k.val + d < inHdrPtr + 2 * wIdx.val := mg2StridePrev hlt hd
          have h2 : inHdrPtr + 2 * k.val + d < tauPtr :=
            lt_of_lt_of_le h1 (mg2LeOfAddLe hih_w_le)
          hfr05 _ (mg2Ge32 (mg2GeAdd2 hih300 _ d))
            (mg2NotMem300 mg2P1VBody_lt300 (mg2GeAdd2 hih300 _ d))
            (Or.inr (mg2GeAdd2 hoh_w_le _ d)) (Or.inl h1)
            (Nat.ne_of_lt (lt_of_lt_of_le h2 (Nat.le_add_right _ _)))
            (Or.inl (lt_of_lt_of_le h2 (le_trans htau_le_f0 hf0_le_out)))
            (fun e _ _ => Nat.ne_of_gt (lt_of_lt_of_le (mg2AddLtOfLe hai_le_oh e.isLt)
              (mg2GeAdd2 hoh_le_ih _ d)))
        have hp_t : u5 (tauPtr + k.val) = wV (tauPtr + k.val) :=
          hfr05 _ (mg2Ge32 (mg2GeAdd htau300 _))
            (mg2NotMem300 mg2P1VBody_lt300 (mg2GeAdd htau300 _))
            (Or.inr (mg2GeAdd (le_trans hoh_w_le hih_le_tau) _))
            (Or.inr (mg2GeAdd hih_w_le _))
            (mg2AddNe (Nat.ne_of_lt hlt))
            (Or.inl (lt_of_lt_of_le (mg2AddLtOfLe le_rfl k.isLt) hf0_le_out))
            (fun e _ _ => Nat.ne_of_gt (lt_of_lt_of_le (mg2AddLtOfLe hai_le_oh e.isLt)
              (mg2GeAdd (le_trans hoh_le_ih hih_le_tau) _)))
        have hp_oh0 : u5 (outHdrPtr + 2 * k.val) = wV (outHdrPtr + 2 * k.val) :=
          hp_oh 0 (by decide)
        have hp_ih0 : u5 (inHdrPtr + 2 * k.val) = wV (inHdrPtr + 2 * k.val) :=
          hp_ih 0 (by decide)
        rw [hp_oh0, hp_ih0]
        refine ⟨(hp_oh 1 (by decide)).trans o1, fun ho => ?_,
          (hp_ih 1 (by decide)).trans i1, fun hi => ?_, hp_t.trans ht, fun e h hs => ?_⟩
        · obtain ⟨a1, a2, a3⟩ := o2 ho
          have a2' : wV (outHdrPtr + 2 * k.val) + S'.outDeg (cW k) ≤ hpOut := a2.trans_eq hhp
          refine ⟨a1, le_trans a2' (Nat.le_add_right _ _), fun q => ?_⟩
          rw [mg2UpdHi (by decide) (mg2GeAdd (le_trans hf0_300 a1) _)]
          exact (h5_old_hp _ (mg2GeAdd a1 _) (mg2AddLtOfLe a2' q.isLt)).trans (a3 q)
        · obtain ⟨a1, a2, a3⟩ := i2 hi
          have a2' : wV (inHdrPtr + 2 * k.val) + S'.inDeg (cW k) ≤ hpOut := a2.trans_eq hhp
          refine ⟨a1, le_trans a2' (Nat.le_add_right _ _), fun q => ?_⟩
          rw [mg2UpdHi (by decide) (mg2GeAdd (le_trans hf0_300 a1) _)]
          exact (h5_old_hp _ (mg2GeAdd a1 _) (mg2AddLtOfLe a2' q.isLt)).trans (a3 q)
        · rw [mg2UpdHi (by decide) (mg2GeAdd hinit300 _)]
          exact (h5_am_keep e (fun _ hs' =>
            Nat.ne_of_lt hlt (congrArg Fin.val (cW.injective (hs.symm.trans hs'))))).trans
            (hint e h hs)
      · have heqk : k = wIdx := Fin.ext (mg2EqOfLtSucc hk_lt hlt)
        subst heqk
        have hp_oh : ∀ d, d < 2 → u5 (outHdrPtr + 2 * wIdx.val + d) =
            u3 (outHdrPtr + 2 * wIdx.val + d) := fun d hd =>
          have h1 : outHdrPtr + 2 * wIdx.val + d < inHdrPtr := mg2AddLtOfLe hoh_w_le hd
          (hfr45_hi _ (mg2GeAdd2 hai_le_oh _ d)
            (Nat.ne_of_lt (lt_of_lt_of_le h1 (mg2GeAdd hih_le_tau _)))).trans
            (hfr34 _ (mg2Ge32 (mg2GeAdd2 hoh300 _ d))
              (mg2NotMem300 mg2Filter_lt300 (mg2GeAdd2 hoh300 _ d))
              (Or.inl (lt_of_lt_of_le h1 (Nat.le_add_right _ _)))
              (Or.inl (lt_of_lt_of_le h1
                (le_trans hih_le_tau (le_trans htau_le_f0 (le_trans hf0_le_out hout_le_in))))))
        have hp_ih : ∀ d, d < 2 → u5 (inHdrPtr + 2 * wIdx.val + d) =
            u4 (inHdrPtr + 2 * wIdx.val + d) := fun d hd =>
          hfr45_hi _ (mg2GeAdd2 (le_trans hai_le_oh hoh_le_ih) _ d)
            (Nat.ne_of_lt (lt_of_lt_of_le (mg2AddLtOfLe hih_w_le hd) (Nat.le_add_right _ _)))
        have hp_oh0 : u5 (outHdrPtr + 2 * wIdx.val) = hpOut := (hp_oh 0 (by decide)).trans u3_p
        have hp_ih0 : u5 (inHdrPtr + 2 * wIdx.val) = hpIn := (hp_ih 0 (by decide)).trans u4_p
        rw [hp_oh0, hp_ih0]
        refine ⟨(hp_oh 1 (by decide)).trans h3_l, fun _ => ?_,
          (hp_ih 1 (by decide)).trans h4_l, fun _ => ?_,
          u5_tau.trans hTau_sum_eq, fun e h hs => ?_⟩
        · refine ⟨hf0_le_out, hIn_end ▸ Nat.le_add_right _ _, fun q => ?_⟩
          have hq300 : 300 ≤ hpOut + q.val := mg2GeAdd hout300 _
          have hq_f0 : hpF0 ≤ hpOut + q.val := mg2GeAdd hf0_le_out _
          rw [mg2UpdHi (by decide) hq300]
          have hf_q : u5 (hpOut + q.val) = u3 (hpOut + q.val) :=
            (hfr45_hi _ (le_trans hai_le_f0 hq_f0)
              (Nat.ne_of_gt (lt_of_lt_of_le htau_w_lt hq_f0))).trans
              (hfr34 _ (mg2Ge32 hq300) (mg2NotMem300 mg2Filter_lt300 hq300)
                (Or.inr (le_trans hih_w_le (le_trans htau_le_f0 hq_f0)))
                (Or.inl (Nat.add_lt_add_left q.isLt _)))
          have hq' : q.val < outFlat.length := houtFlat_len.symm ▸ q.isLt
          have hqm : q.val < ((mergeExtOutList S π children w').map
              fun a => (cA'.symm a.1).val).length := houtFlat_eq ▸ hq'
          rw [hf_q, u3_rows ⟨q.val, hq'⟩]
          exact (mg2GetEq houtFlat_eq hq' hqm).trans (List.getElem_map _)
        · refine ⟨le_trans hf0_le_out hout_le_in, hIn_end.le, fun q => ?_⟩
          have hq300 : 300 ≤ hpIn + q.val := mg2GeAdd hin300 _
          have hq_f0 : hpF0 ≤ hpIn + q.val := mg2GeAdd (le_trans hf0_le_out hout_le_in) _
          rw [mg2UpdHi (by decide) hq300,
            hfr45_hi _ (le_trans hai_le_f0 hq_f0)
              (Nat.ne_of_gt (lt_of_lt_of_le htau_w_lt hq_f0))]
          have hq' : q.val < inFlat.length := hinFlat_len.symm ▸ q.isLt
          have hqm : q.val < ((mergeExtInList S π children w').map
              fun a => (cA'.symm a.1).val).length := hinFlat_eq ▸ hq'
          rw [u4_rows ⟨q.val, hq'⟩]
          exact (mg2GetEq hinFlat_eq hq' hqm).trans (List.getElem_map _)
        · rw [mg2UpdHi (by decide) (mg2GeAdd hinit300 _)]
          obtain ⟨iv, hiv, hget_v⟩ :=
            List.mem_iff_getElem.mp (hcomp w' ⟨sh.src (cA e), hs⟩)
          let i : Fin chLen := ⟨iv, hiv⟩
          have hv_src : sh.src (cA e) = (ch[i.val]'i.isLt).1 := (congrArg Subtype.val hget_v).symm
          let j2 : Fin (S.outDeg (ch[i.val]'i.isLt).1) :=
            (S.outSlots (ch[i.val]'i.isLt).1).symm ⟨cA e, hv_src⟩
          have hj2_eq : (S.outSlots (ch[i.val]'i.isLt).1 j2).1 = cA e :=
            congrArg Subtype.val ((S.outSlots _).apply_symm_apply _)
          obtain ⟨j1, hj1_eq, hpref_eq⟩ :=
            mg2IntSlot_transport S cA cW π (cV.apply_symm_apply (ch[i.val]'i.isLt).1) j2
          have he_eq : cA.symm (S.outSlots (cV (chFn i)) j1).1 = e := by
            dsimp only [chFn]; rw [hj1_eq, hj2_eq, cA.symm_apply_apply]
          have hpeq : psFn (cA.symm (S.outSlots (cV (chFn i)) j1).1) =
              pdFn (cA.symm (S.outSlots (cV (chFn i)) j1).1) := by
            rw [he_eq]; exact (hps_eq e).mpr h
          have hrow := u5_am i j1 hpeq
          rw [he_eq] at hrow
          have hpi2 : π (sh.src (S.outSlots (ch[i.val]'i.isLt).1 j2).1) =
              π (sh.dst (S.outSlots (ch[i.val]'i.isLt).1 j2).1) := by
            rw [hj2_eq]; exact h
          have hmio := mergeIntList_finPrefixOff_eq S π children hnd hcomp w' i j2 hpi2
          rw [hrow, congrArg (fun f => finPrefixTake f i.val) hvsum_eq]
          refine (congrArg (_ + ·) hpref_eq).trans (hmio.symm.trans ?_)
          exact mg2IntOff_congr S π children hnd hcomp hs.symm hj2_eq hpi2 h _ rfl
    · intro x hx hn r1 r2
      rw [Function.update_of_ne (mg2NeOfNotMem (by decide) hn)]
      rw [Function.update_of_ne (by decide), h5_hp] at r2
      have hoh_le_out : outHdrPtr ≤ hpOut := le_trans hoh_le_f0 hf0_le_out
      have hoh_le_end : outHdrPtr + 2 * wIdx.val + 2 ≤ hpEndV :=
        le_trans hoh_w_le_out (Nat.le_add_right _ _)
      have hih_le_end : inHdrPtr + 2 * wIdx.val + 2 ≤ hpEndV :=
        le_trans hih_w_le_in (hIn_end ▸ Nat.le_add_right _ _)
      exact (hfr05 x hx (mg2SubMem (by decide) hn)
        (mg2RgWiden (Nat.le_add_right _ _) hoh_le_end r2)
        (mg2RgWiden (mg2GeAdd hoh_le_ih _) hih_le_end r2)
        (mg2RgNe (mg2GeAdd (le_trans hoh_le_ih hih_le_tau) _)
          (lt_of_lt_of_le htau_w_lt (le_trans hf0_le_out (Nat.le_add_right _ _))) r2)
        (mg2RgWiden hoh_le_out le_rfl r2)
        (fun e _ _ => mg2RgNe (Nat.le_add_right _ _) (Nat.add_lt_add_left e.isLt _) r1)).trans
        (hki x hx hn r1 (hhp.symm ▸ mg2RgWiden le_rfl (Nat.le_add_right _ _) r2))
  obtain ⟨w18, r18, ev18, hr18, _, hI0⟩ :=
    mg2For0V R A u Dc hw1 h300 dvV dvVBnd dvP2 (by decide) (by decide) (by decide)
      (by decide) (by decide) mg2P1VBody mg2P1VBody_nso (mg2P1VCost maxChLen maxOldDeg w)
      (mg2P1VGe174 maxChLen maxOldDeg w) om r17 numW hw17 h17_p2
      (mg2HalfLt hw1 hNumW_half) InvV hfrV hinitV hloV hstepV hrem
  rcases hI0 with ⟨_, _, _, w18_hp, w18_ext, w18_rows, w18_fr⟩
  rw [Nat.sub_zero, finPrefixTake_full] at w18_hp
  refine ⟨w18, r18, ev18, hr18, w18_hp, fun k => ?_, fun e => ?_,
    fun x hx hn r1 r2 => w18_fr x hx hn r1 (w18_hp.symm ▸ r2)⟩
  · obtain ⟨o1, o2, i1, i2, ht, _⟩ := w18_rows k (by rw [Nat.sub_zero]; exact k.isLt)
    exact ⟨o1, fun ho => let ⟨a1, a2, a3⟩ := o2 ho; ⟨a1, a2.trans_eq w18_hp, a3⟩,
      i1, fun hi => let ⟨a1, a2, a3⟩ := i2 hi; ⟨a1, a2.trans_eq w18_hp, a3⟩, ht⟩
  · refine ⟨fun hne => ?_, fun h => ?_⟩
    · rw [w18_ext e (fun he => hne ((hps_eq e).mp he))]
      dsimp only [extIdxFn]; rw [dif_pos hne]
    · let k := cW.symm (π (sh.src (cA e)))
      exact (w18_rows k (by rw [Nat.sub_zero]; exact k.isLt)).2.2.2.2.2 e h
        (cW.apply_symm_apply _).symm

lemma evalMemStmt_hBuildMergePass1 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {sh : FGShape} {P' : Type} [Fintype P'] [DecidableEq P']
    (S : CanonSlots sh) (π : sh.Pos → P')
    (children : ∀ w', List {v : sh.Pos // π v = w'})
    (hnd : ∀ w', (children w').Nodup) (hcomp : ∀ w' v, v ∈ children w')
    (lib : List TermCircuit) (hLibOK : LibTrieOK lib [])
    {numV numA numW : ℕ} (cV : Fin numV ≃ sh.Pos) (cA : Fin numA ≃ sh.Arc)
    (cW : Fin numW ≃ P')
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (oldFg opsPtr piPtr chHdrPtr hpLo mid1 hpInit maxChLen maxOldDeg : ℕ)
    (h32_lo : 300 ≤ hpLo) (hLoMid : hpLo ≤ mid1) (hMidInit : mid1 ≤ hpInit)
    (h32_pi : 0 < numV → 300 ≤ piPtr) (hPiEnd : piPtr + numV ≤ hpInit)
    (h32_ch : 0 < numW → 300 ≤ chHdrPtr) (hChHdrEnd : chHdrPtr + 2 * numW ≤ hpInit)
    (hFG : FGMem wm oldFg S cV cA hpLo mid1)
    (hPi : ∀ vIdx : Fin numV, wm (piPtr + vIdx.val) = (cW.symm (π (cV vIdx))).val)
    (hChHdr : ∀ wIdx : Fin numW, let ch := children (cW wIdx)
      let chP := wm (chHdrPtr + 2 * wIdx.val)
      wm (chHdrPtr + 2 * wIdx.val + 1) = ch.length ∧
      (0 < ch.length → 300 ≤ chP ∧ chP + ch.length ≤ hpInit) ∧
      ∀ i : Fin ch.length, wm (chP + i.val) = (cV.symm (ch[i.val]'i.isLt).1).val)
    (hMaxCh : ∀ w', (children w').length ≤ maxChLen)
    (hMaxOld : ∀ v, S.outDeg v ≤ maxOldDeg ∧ S.inDeg v ≤ maxOldDeg)
    (hMaxCh_half : maxChLen < 2 ^ (w - 1)) (hMaxOld_half : maxOldDeg < 2 ^ (w - 1))
    (hNumV_half : numV < 2 ^ (w - 1)) (hNumA_half : numA < 2 ^ (w - 1))
    (hNumW_half : numW < 2 ^ (w - 1))
    (hNumA'_half : (mergeExtArcList
      (fun e : Fin numA => (cW.symm (π (sh.src (cA e)))).val)
      (fun e : Fin numA => (cW.symm (π (sh.dst (cA e)))).val) numA).length < 2 ^ (w - 1))
    (hNTau_w : ∀ w', (S.merge π children hnd hcomp).nBits w' +
      (flatStep_merge S π children hnd hcomp lib 2 hLibOK).τ w' < 2 ^ w)
    (hHpEnd :
      let S' := S.merge π children hnd hcomp
      let numA' := (mergeExtArcList
        (fun e : Fin numA => (cW.symm (π (sh.src (cA e)))).val)
        (fun e : Fin numA => (cW.symm (π (sh.dst (cA e)))).val) numA).length
      hpInit + numA + 3 * numA' + 5 * numW +
        ∑ wIdx : Fin numW, (S'.outDeg (cW wIdx) + S'.inDeg (cW wIdx)) < 2 ^ w)
    (hFg : wm dvCurFg = oldFg) (hOps : wm dvCurOpsPtr = opsPtr) (hP2 : wm dvP2 = numW)
    (hWA : wm dvWorkA = piPtr) (hWB : wm dvWorkB = chHdrPtr)
    (hWD : wm dvWorkD = hpLo) (hHp : wm dvHeap = hpInit)
    {rem : ℕ} (hrem : buildMergePass1Cost numA numW maxChLen maxOldDeg w ≤ rem) :
    let S' := S.merge π children hnd hcomp
    let St := flatStep_merge S π children hnd hcomp lib 2 hLibOK
    let cA' := mergeExtArcEquiv cA cW π
    let numA' := (mergeExtArcList
      (fun e : Fin numA => (cW.symm (π (sh.src (cA e)))).val)
      (fun e : Fin numA => (cW.symm (π (sh.dst (cA e)))).val) numA).length
    let arcMapPtr := hpInit
    let arcInPtr := hpInit + numA
    let outHdrPtr := arcInPtr + 3 * numA'
    let inHdrPtr := outHdrPtr + 2 * numW
    let tauPtr := inHdrPtr + 2 * numW
    let hpF0 := tauPtr + numW
    let hpFG := hpF0 + ∑ wIdx : Fin numW, (S'.outDeg (cW wIdx) + S'.inDeg (cW wIdx))
    ∃ wm' rem',
      evalMemStmt w R A u Dc (mSeqList hBuildMergePass1List) wm om rem = some (wm', om, rem') ∧
      rem - buildMergePass1Cost numA numW maxChLen maxOldDeg w ≤ rem' ∧
      wm' dvS0Ptr = arcMapPtr ∧ wm' dvS1Ptr = arcInPtr ∧ wm' dvS2Ptr = outHdrPtr ∧
      wm' dvS3Ptr = inHdrPtr ∧ wm' dvS4Ptr = tauPtr ∧ wm' dvHeap = hpFG ∧
      wm' dvTmpD = numA' ∧ wm' dvP2 = numW ∧ wm' dvStageM = oldFg ∧
      wm' dvStageN = opsPtr ∧ wm' dvRoundK = piPtr ∧ wm' dvCurOps2 = chHdrPtr ∧
      wm' dvDescPtr = hpLo ∧
      (∀ idx : Fin numA',
        wm' (arcInPtr + 3 * idx.val) = (cW.symm ((sh.mergeShape π).src (cA' idx))).val ∧
        wm' (arcInPtr + 3 * idx.val + 1) = (cW.symm ((sh.mergeShape π).dst (cA' idx))).val ∧
        wm' (arcInPtr + 3 * idx.val + 2) = (sh.mergeShape π).b (cA' idx)) ∧
      (∀ wIdx : Fin numW,
        let outP := wm' (outHdrPtr + 2 * wIdx.val)
        let inP := wm' (inHdrPtr + 2 * wIdx.val)
        wm' (outHdrPtr + 2 * wIdx.val + 1) = S'.outDeg (cW wIdx) ∧
        (0 < S'.outDeg (cW wIdx) → hpF0 ≤ outP ∧ outP + S'.outDeg (cW wIdx) ≤ hpFG ∧
          ∀ q : Fin (S'.outDeg (cW wIdx)),
            wm' (outP + q.val) = (cA'.symm (S'.outSlots (cW wIdx) q).1).val) ∧
        wm' (inHdrPtr + 2 * wIdx.val + 1) = S'.inDeg (cW wIdx) ∧
        (0 < S'.inDeg (cW wIdx) → hpF0 ≤ inP ∧ inP + S'.inDeg (cW wIdx) ≤ hpFG ∧
          ∀ q : Fin (S'.inDeg (cW wIdx)),
            wm' (inP + q.val) = (cA'.symm (S'.inSlots (cW wIdx) q).1).val) ∧
        wm' (tauPtr + wIdx.val) = St.τ (cW wIdx)) ∧
      (∀ e : Fin numA,
        (∀ h : π (sh.src (cA e)) ≠ π (sh.dst (cA e)),
          wm' (arcMapPtr + e.val) = (cA'.symm ⟨cA e, h⟩).val) ∧
        (∀ h : π (sh.src (cA e)) = π (sh.dst (cA e)),
          let w' := π (sh.src (cA e))
          let intL := mergeIntList S π children w'
          let k := (listMemEquiv intL (mergeIntList_nodup S π children hnd w')
            (mergeIntList_mem S π children hcomp w')).symm ⟨⟨cA e, h⟩, rfl⟩
          wm' (arcMapPtr + e.val) =
            finPrefixOff (fun k' : Fin intL.length => sh.b (intL[k'.val]'k'.isLt).1.1) k)) ∧
      (∀ x, 32 ≤ x → x ∉ buildMergePass1Clobs → (x < hpInit ∨ hpFG ≤ x) → wm' x = wm x) := by
  intro S' St cA' numA' arcMapPtr arcInPtr outHdrPtr inHdrPtr tauPtr hpF0 hpFG
  obtain ⟨hw1, _, _, h300⟩ := mg2W9 hw
  have hFG' := hFG
  rcases hFG' with ⟨_, hfg1, hfg_lo, hfg_vt, hfg_at, hfg_hi, _, hfg_a⟩
  let oldVTbl := wm (oldFg + 2)
  let oldATbl := wm (oldFg + 3)
  have hinit300 : 300 ≤ hpInit := le_trans h32_lo (le_trans hLoMid hMidInit)
  have hfg300 : 300 ≤ oldFg := le_trans h32_lo hfg_lo
  have hat_end : oldATbl + 3 * numA ≤ hpInit := le_trans hfg_hi hMidInit
  have hat300 : 300 ≤ oldATbl :=
    le_trans hfg300 (le_trans (mg2LeOfAddLe hfg_vt) (mg2LeOfAddLe hfg_at))
  have hfg3_lt : oldFg + 3 < hpInit :=
    mg2AddLtOfLe (le_trans hfg_vt (le_trans (mg2LeOfAddLe hfg_at) (mg2LeOfAddLe hat_end)))
      (by decide)
  have hHpFG_w : hpFG < 2 ^ w := by
    dsimp only [hpFG, hpF0, tauPtr, inHdrPtr, outHdrPtr, arcInPtr]
    rw [mg2HpF0Eq]; exact hHpEnd
  have hf0_w : hpF0 < 2 ^ w := mg2LtOfAddLt hHpFG_w
  have hoh_w : outHdrPtr < 2 ^ w := mg2LtOfAddLt (mg2LtOfAddLt (mg2LtOfAddLt hf0_w))
  have hai_w : arcInPtr < 2 ^ w := mg2LtOfAddLt hoh_w
  have hinit_w : hpInit < 2 ^ w := mg2LtOfAddLt hai_w
  have hinit_le_ai : hpInit ≤ arcInPtr := Nat.le_add_right _ _
  have hai_le_oh : arcInPtr ≤ outHdrPtr := Nat.le_add_right _ _
  have hoh_le_fg : outHdrPtr ≤ hpFG :=
    le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _)
      (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
  have hai300 : 300 ≤ arcInPtr := le_trans hinit300 hinit_le_ai
  have hoh300 : 300 ≤ outHdrPtr := le_trans hai300 hai_le_oh
  let srcFn : Fin numA → ℕ := fun e => (cV.symm (sh.src (cA e))).val
  let dstFn : Fin numA → ℕ := fun e => (cV.symm (sh.dst (cA e))).val
  let widFn : Fin numA → ℕ := fun e => sh.b (cA e)
  let psFn : Fin numA → ℕ := fun e => (cW.symm (π (sh.src (cA e)))).val
  let pdFn : Fin numA → ℕ := fun e => (cW.symm (π (sh.dst (cA e)))).val
  have hbud := mg2RemInit (mg2P1Sum numA numW maxChLen maxOldDeg w) hrem
  obtain ⟨w12, r12, ev_pro, hr12, l12, h12_sm, h12_sn, h12_rk, h12_co2, h12_dp, h12_tr,
      h12_wg, h12_wf, h12_s0, h12_s1, h12_hp, h12_td, f012⟩ :=
    mg2P1Pro12 R A u Dc hw1 h300 om rem hwm hfg300 (lt_trans hfg3_lt hinit_w) hai_w
      hfg1 rfl rfl hFg hOps hWA hWB hWD hHp (mg2HeadS hbud)
  have hbud := mg2TailS hbud hr12
  have h12H : ∀ a, 300 ≤ a → w12 a = wm a := fun a ha =>
    f012 a (mg2Ge32 ha) (mg2NotMem300 mg2P1Pro12_lt300 ha)
  have hpi_of_a : 0 < numA → 300 ≤ piPtr := fun h0 =>
    h32_pi (Nat.zero_lt_of_lt (cV.symm (sh.src (cA ⟨0, h0⟩))).isLt)
  obtain ⟨w13, r13, ev13, hr13, h13_td, h13_hp, h13_arcs, f13⟩ :=
    evalMemStmt_hBuildMergeArcs (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r12)
      hw l12 numA oldATbl piPtr arcMapPtr arcInPtr srcFn dstFn widFn psFn pdFn
      (fun e => ⟨(h12H _ (mg2GeAdd hat300 _)).trans (hfg_a e).1,
        (h12H _ (mg2GeAdd2 hat300 _ 1)).trans (hfg_a e).2.1,
        (h12H _ (mg2GeAdd2 hat300 _ 2)).trans (hfg_a e).2.2⟩)
      (fun e => by
        have hp := hpi_of_a (Nat.zero_lt_of_lt e.isLt)
        refine ⟨(h12H _ (mg2GeAdd hp _)).trans ((hPi (cV.symm _)).trans ?_),
          (h12H _ (mg2GeAdd hp _)).trans ((hPi (cV.symm _)).trans ?_)⟩
        · dsimp only [psFn]; rw [cV.apply_symm_apply]
        · dsimp only [pdFn]; rw [cV.apply_symm_apply])
      (fun e => ⟨lt_trans (cV.symm _).isLt (mg2HalfLt hw1 hNumV_half),
        lt_trans (cV.symm _).isLt (mg2HalfLt hw1 hNumV_half)⟩)
      (fun _ => hat300) hat_end hpi_of_a
      (fun e => ⟨mg2AddLtOfLe hPiEnd (cV.symm _).isLt, mg2AddLtOfLe hPiEnd (cV.symm _).isLt⟩)
      hinit300 le_rfl hNumA_half hoh_w h12_tr h12_wf h12_rk h12_s0 h12_hp h12_td (mg2HeadS hbud)
  have hbud := mg2TailS hbud hr13
  have l13 := (evalMemStmt_props w R A u Dc hw1 r12 _ w12 om w13 om r13 ev13 l12).2
  have h13_reg : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ buildMergeArcsClobs → w13 s = w12 s :=
    fun s hs hn => f13 s hs.1 hn (Or.inl (mg2Lt300 hs.2 hinit300))
      (Or.inl (mg2Lt300 hs.2 hai300))
  have h13_p2 : w13 dvP2 = numW :=
    (h13_reg _ (by decide) (by decide)).trans ((f012 _ (by decide) (by decide)).trans hP2)
  obtain ⟨w17, r17, ev_mid, hr17, l17, h17_s2, h17_s3, h17_s4, h17_hp, f1317⟩ :=
    mg2P1Mid4 R A u Dc hw1 h300 om r13 l13 hNumW_half hf0_w h13_hp h13_p2 (mg2HeadS hbud)
  have hbud := mg2TailS hbud hr17
  have h17_13H : ∀ a, 300 ≤ a → w17 a = w13 a := fun a ha =>
    f1317 a (mg2Ge32 ha) (mg2NotMem300 (by decide) ha)
  have h17_12R : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ mg2P1Mid4Clobs ++ buildMergeArcsClobs →
      w17 s = w12 s := fun s hs hn =>
    (f1317 s hs.1 (fun h => hn (List.mem_append_left _ h))).trans
      (h13_reg s hs (fun h => hn (List.mem_append_right _ h)))
  have h17_mem : ∀ a, 300 ≤ a → a < hpInit → w17 a = wm a := fun a ha hlt =>
    (h17_13H a ha).trans ((f13 a (mg2Ge32 ha) (mg2NotMem300 (by decide) ha) (Or.inl hlt)
      (Or.inl (lt_of_lt_of_le hlt hinit_le_ai))).trans (h12H a ha))
  have h17_ext : ∀ (e : Fin numA) (hne : π (sh.src (cA e)) ≠ π (sh.dst (cA e))),
      w17 (hpInit + e.val) = (cA'.symm ⟨cA e, hne⟩).val := fun e hne => by
    let idx := cA'.symm ⟨cA e, hne⟩
    have hrow := (h13_arcs idx).1
    have hget : (mergeExtArcList psFn pdFn numA)[idx.val]'idx.isLt = e :=
      mergeExtArcEquiv_symm_eq cA cW π e hne
    rw [hget] at hrow
    exact (h17_13H _ (mg2GeAdd hinit300 _)).trans hrow
  have h17_p2 : w17 dvP2 = numW := (f1317 _ (by decide) (by decide)).trans h13_p2
  obtain ⟨w18, r18, ev18, hr18, h18_hp, h18_hdrs, h18_am, f18⟩ :=
    mg2P1VLoop R A u Dc hw S π children hnd hcomp cV cA cW om r17 l17
      oldFg piPtr chHdrPtr hpLo mid1 hpInit maxChLen maxOldDeg
      h32_lo hLoMid hMidInit h32_pi hPiEnd h32_ch hChHdrEnd hFG hPi hChHdr
      hMaxCh hMaxOld hMaxCh_half hMaxOld_half hNumV_half hNumA_half hNumW_half
      (mg2HalfLt hw1 hNumA'_half)
      (fun w' => lt_of_le_of_lt (Nat.le_add_left _ _) (hNTau_w w'))
      h17_mem h17_ext outHdrPtr rfl hHpFG_w h17_p2
      ((h17_12R _ (by decide) (by decide)).trans h12_co2)
      ((h17_12R _ (by decide) (by decide)).trans h12_wg)
      ((h17_12R _ (by decide) (by decide)).trans h12_wf)
      ((h17_12R _ (by decide) (by decide)).trans h12_rk)
      ((h17_12R _ (by decide) (by decide)).trans h12_s0)
      h17_s2 h17_s3 h17_s4 h17_hp (mg2HeadL hbud)
  have hev_tail : evalMemStmt w R A u Dc
      (mSeqList (mg2P1Mid4List ++ [hForRange dvV dvVBnd (eC 0) (eV dvP2) mg2P1VBody]))
      w13 om r13 = some (w18, om, r18) :=
    hMemStmt_mSeqList_append hw1 mg2P1Mid4List _ l13 ev_mid ev18
  have hev_13 : evalMemStmt w R A u Dc
      (mSeqList (hBuildMergeArcs ::
        (mg2P1Mid4List ++ [hForRange dvV dvVBnd (eC 0) (eV dvP2) mg2P1VBody])))
      w12 om r12 = some (w18, om, r18) :=
    hMemStmt_mSeqList_cons hw1 _ _ _ _ _ _ _ _ _ _ _ l12 ev13 hev_tail
  have hev_p1 : evalMemStmt w R A u Dc (mSeqList hBuildMergePass1List) wm om rem =
      some (w18, om, r18) :=
    hMemStmt_mSeqList_append hw1 mg2P1Pro12List _ hwm ev_pro hev_13
  have h18_reg : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ mg2P1VClobs → w18 s = w17 s := fun s hs hn =>
    f18 s hs.1 hn (Or.inl (mg2Lt300 hs.2 hinit300)) (Or.inl (mg2Lt300 hs.2 hoh300))
  have h18_arcIn : ∀ idx : Fin numA',
      w18 (arcInPtr + 3 * idx.val) = (cW.symm ((sh.mergeShape π).src (cA' idx))).val ∧
      w18 (arcInPtr + 3 * idx.val + 1) = (cW.symm ((sh.mergeShape π).dst (cA' idx))).val ∧
      w18 (arcInPtr + 3 * idx.val + 2) = (sh.mergeShape π).b (cA' idx) := fun idx => by
    have hfr_a : ∀ d, d < 3 → w18 (arcInPtr + 3 * idx.val + d) =
        w13 (arcInPtr + 3 * idx.val + d) := fun d hd =>
      (f18 _ (mg2Ge32 (mg2GeAdd2 hai300 _ d))
        (mg2NotMem300 mg2P1V_lt300 (mg2GeAdd2 hai300 _ d))
        (Or.inr (mg2GeAdd2 le_rfl _ d))
        (Or.inl (mg2StrideLt idx.isLt hd le_rfl))).trans
        (h17_13H _ (mg2GeAdd2 hai300 _ d))
    obtain ⟨_, a0, a1, a2⟩ := h13_arcs idx
    exact ⟨(hfr_a 0 (by decide)).trans a0, (hfr_a 1 (by decide)).trans a1,
      (hfr_a 2 (by decide)).trans a2⟩
  refine ⟨w18, r18, hev_p1, mg2TailL hbud hr18,
    (h18_reg _ (by decide) (by decide)).trans ((h17_12R _ (by decide) (by decide)).trans h12_s0),
    (h18_reg _ (by decide) (by decide)).trans ((h17_12R _ (by decide) (by decide)).trans h12_s1),
    (h18_reg _ (by decide) (by decide)).trans h17_s2,
    (h18_reg _ (by decide) (by decide)).trans h17_s3,
    (h18_reg _ (by decide) (by decide)).trans h17_s4,
    h18_hp,
    (h18_reg _ (by decide) (by decide)).trans ((f1317 _ (by decide) (by decide)).trans h13_td),
    (h18_reg _ (by decide) (by decide)).trans h17_p2,
    (h18_reg _ (by decide) (by decide)).trans ((h17_12R _ (by decide) (by decide)).trans h12_sm),
    (h18_reg _ (by decide) (by decide)).trans ((h17_12R _ (by decide) (by decide)).trans h12_sn),
    (h18_reg _ (by decide) (by decide)).trans ((h17_12R _ (by decide) (by decide)).trans h12_rk),
    (h18_reg _ (by decide) (by decide)).trans ((h17_12R _ (by decide) (by decide)).trans h12_co2),
    (h18_reg _ (by decide) (by decide)).trans ((h17_12R _ (by decide) (by decide)).trans h12_dp),
    h18_arcIn, h18_hdrs, h18_am, fun x hx hn hrg => ?_⟩
  have h1 := f18 x hx (mg2SubMem (by decide) hn)
    (mg2RgWiden le_rfl (le_trans hai_le_oh hoh_le_fg) hrg)
    (mg2RgWiden (le_trans hinit_le_ai hai_le_oh) le_rfl hrg)
  have h2 := f1317 x hx (mg2SubMem (by decide) hn)
  have h3 := f13 x hx (mg2SubMem (by decide) hn)
    (mg2RgWiden le_rfl (le_trans hai_le_oh hoh_le_fg) hrg)
    (h13_hp.symm ▸ mg2RgWiden hinit_le_ai hoh_le_fg hrg)
  exact h1.trans (h2.trans (h3.trans (f012 x hx (mg2SubMem (by decide) hn))))

/-! ##### Pass 2 private sub-lemmas -/

private lemma mg2Lt300OfAll {l : List ℕ} (h : l.all (fun x => decide (x < 300)) = true) :
    ∀ x ∈ l, x < 300 := fun x hx => of_decide_eq_true (List.all_eq_true.mp h x hx)

private lemma mg2SubOfAll {l1 l2 : List ℕ} (h : l1.all (fun x => decide (x ∈ l2)) = true) :
    ∀ x ∈ l1, x ∈ l2 := fun x hx => of_decide_eq_true (List.all_eq_true.mp h x hx)

private def mg2P2Pre3List : List MemStmt :=
  [ hAssign dvWorkA (eV dvS2Ptr),
    hAssign dvWorkB (eV dvS3Ptr),
    hAssign dvWorkC (eV dvS1Ptr) ]

private def mg2P2Pre3Clobs : List ℕ := [dvWorkA, dvWorkB, dvWorkC]

private lemma mg2P2Pre3 {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw1 : 1 ≤ w) (h300 : 300 ≤ 2 ^ w)
    {w0 : ℕ → ℕ} (om : ℕ → ℕ) (r0 : ℕ) (hw0 : ∀ a, w0 a < 2 ^ w)
    {outHdrPtr inHdrPtr arcInPtr : ℕ}
    (hS2 : w0 dvS2Ptr = outHdrPtr) (hS3 : w0 dvS3Ptr = inHdrPtr) (hS1 : w0 dvS1Ptr = arcInPtr)
    (hrem : 144 ≤ r0) :
    ∃ w3 r3,
      evalMemStmt w R A u Dc (mSeqList mg2P2Pre3List) w0 om r0 = some (w3, om, r3) ∧
      r0 - 144 ≤ r3 ∧ (∀ a, w3 a < 2 ^ w) ∧
      w3 dvWorkA = outHdrPtr ∧ w3 dvWorkB = inHdrPtr ∧ w3 dvWorkC = arcInPtr ∧
      (∀ a, 32 ≤ a → a ∉ mg2P2Pre3Clobs → w3 a = w0 a) := by
  have hb := mg2RemInit (by decide : 48 + (48 + 48) ≤ 144) hrem
  obtain ⟨w1, r1, e1, hr1, l1, v1, f1⟩ :=
    mg2AssignV R A u Dc hw1 h300 dvWorkA dvS2Ptr (by decide) om r0 hw0 hS2 (mg2HeadS hb)
  have hb := mg2TailS hb hr1
  obtain ⟨w2, r2, e2, hr2, l2, v2, f2⟩ :=
    mg2AssignV R A u Dc hw1 h300 dvWorkB dvS3Ptr (by decide) om r1 l1
      ((f1 _ (by decide) (by decide)).trans hS3) (mg2HeadS hb)
  have hb := mg2TailS hb hr2
  obtain ⟨w3, r3, e3, hr3, l3, v3, f3⟩ :=
    mg2AssignV R A u Dc hw1 h300 dvWorkC dvS1Ptr (by decide) om r2 l2
      ((f2 _ (by decide) (by decide)).trans ((f1 _ (by decide) (by decide)).trans hS1))
      (mg2HeadL hb)
  exact ⟨w3, r3, hMemStmt_seq_eq hw1 hw0 e1 (hMemStmt_seq_eq hw1 l1 e2 e3),
    mg2TailL hb hr3, l3,
    (f3 _ (by decide) (by decide)).trans ((f2 _ (by decide) (by decide)).trans v1),
    (f3 _ (by decide) (by decide)).trans v2, v3,
    fun a ha hn => (f3 a ha (mg2NeOfNotMem (by decide) hn)).trans
      ((f2 a ha (mg2NeOfNotMem (by decide) hn)).trans
        (f1 a ha (mg2NeOfNotMem (by decide) hn)))⟩

private def mg2P2Mid4List : List MemStmt :=
  [ hAssign dvWorkG (eLoad (eAdd (eV dvStageM) (eC 2))),
    hAssign dvWorkF (eLoad (eAdd (eV dvStageM) (eC 3))),
    hAssign dvP1 (eV dvHeap),
    hAssign dvHeap (eAdd (eV dvHeap) (eMul (eC 7) (eV dvP2))) ]

private def mg2P2Mid4Clobs : List ℕ := [dvWorkG, dvWorkF, dvP1, dvHeap]

private lemma mg2P2Mid4Sum (w : ℕ) :
    138 + (138 + (48 + (66 * w + 204))) ≤ 66 * w + 528 := by omega

private lemma mg2P2Mid4 {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw1 : 1 ≤ w) (h300 : 300 ≤ 2 ^ w)
    {w0 : ℕ → ℕ} (om : ℕ → ℕ) (r0 : ℕ) (hw0 : ∀ a, w0 a < 2 ^ w)
    {oldFg oldVTbl oldATbl descPtr numW : ℕ}
    (hfg300 : 300 ≤ oldFg) (hfg3_w : oldFg + 3 < 2 ^ w)
    (hnw_h : numW < 2 ^ (w - 1)) (hd0_w : descPtr + 7 * numW < 2 ^ w)
    (hfg2 : w0 (oldFg + 2) = oldVTbl) (hfg3 : w0 (oldFg + 3) = oldATbl)
    (hSM : w0 dvStageM = oldFg) (hHp : w0 dvHeap = descPtr) (hP2 : w0 dvP2 = numW)
    (hrem : 66 * w + 528 ≤ r0) :
    ∃ w4 r4,
      evalMemStmt w R A u Dc (mSeqList mg2P2Mid4List) w0 om r0 = some (w4, om, r4) ∧
      r0 - (66 * w + 528) ≤ r4 ∧ (∀ a, w4 a < 2 ^ w) ∧
      w4 dvWorkG = oldVTbl ∧ w4 dvWorkF = oldATbl ∧
      w4 dvP1 = descPtr ∧ w4 dvHeap = descPtr + 7 * numW ∧
      (∀ a, 32 ≤ a → a ∉ mg2P2Mid4Clobs → w4 a = w0 a) := by
  have h2_w : 2 < 2 ^ w := lt_of_lt_of_le (by decide) h300
  have h3_w : 3 < 2 ^ w := lt_of_lt_of_le (by decide) h300
  have h7_w : 7 < 2 ^ w := lt_of_lt_of_le (by decide) h300
  have hb := mg2RemInit (mg2P2Mid4Sum w) hrem
  obtain ⟨w1, r1, e1, hr1, l1, v1, f1⟩ :=
    mg2AssignLoadAddC R A u Dc hw1 h300 dvWorkG dvStageM 2 (by decide) om r0 hw0 hSM h2_w
      (mg2Ge32 (mg2GeAdd hfg300 2)) (lt_trans (Nat.add_lt_add_left (by decide) _) hfg3_w)
      hfg2 (mg2HeadS hb)
  have hb := mg2TailS hb hr1
  obtain ⟨w2, r2, e2, hr2, l2, v2, f2⟩ :=
    mg2AssignLoadAddC R A u Dc hw1 h300 dvWorkF dvStageM 3 (by decide) om r1 l1
      ((f1 _ (by decide) (by decide)).trans hSM) h3_w (mg2Ge32 (mg2GeAdd hfg300 3)) hfg3_w
      ((mg2FrHeap f1 (by decide) (mg2GeAdd hfg300 3)).trans hfg3) (mg2HeadS hb)
  have hb := mg2TailS hb hr2
  have h2_hp : w2 dvHeap = descPtr :=
    (f2 _ (by decide) (by decide)).trans ((f1 _ (by decide) (by decide)).trans hHp)
  obtain ⟨w3, r3, e3, hr3, l3, v3, f3⟩ :=
    mg2AssignV R A u Dc hw1 h300 dvP1 dvHeap (by decide) om r2 l2 h2_hp (mg2HeadS hb)
  have hb := mg2TailS hb hr3
  obtain ⟨w4, r4, e4, hr4, l4, v4, f4⟩ :=
    mg2AssignAddMul R A u Dc hw1 h300 dvHeap dvHeap 7 dvP2 (by decide) (by decide) om r3 l3
      ((f3 _ (by decide) (by decide)).trans h2_hp)
      ((f3 _ (by decide) (by decide)).trans ((f2 _ (by decide) (by decide)).trans
        ((f1 _ (by decide) (by decide)).trans hP2)))
      h7_w hnw_h hd0_w (mg2HeadL hb)
  exact ⟨w4, r4, hMemStmt_seq_eq hw1 hw0 e1 (hMemStmt_seq_eq hw1 l1 e2
      (hMemStmt_seq_eq hw1 l2 e3 e4)),
    mg2TailL hb hr4, l4,
    (f4 _ (by decide) (by decide)).trans ((f3 _ (by decide) (by decide)).trans
      ((f2 _ (by decide) (by decide)).trans v1)),
    (f4 _ (by decide) (by decide)).trans ((f3 _ (by decide) (by decide)).trans v2),
    (f4 _ (by decide) (by decide)).trans v3, v4,
    fun a ha hn => (f4 a ha (mg2NeOfNotMem (by decide) hn)).trans
      ((f3 a ha (mg2NeOfNotMem (by decide) hn)).trans
        ((f2 a ha (mg2NeOfNotMem (by decide) hn)).trans
          (f1 a ha (mg2NeOfNotMem (by decide) hn))))⟩

private def mg2P2IBody : MemStmt :=
  mSeqList
    [ hAssign dvTmp5 (eLoad (eAdd (eV dvTmp8) (eV dvI))),
      hAssign dvTmp6 (eAdd (eV dvWorkG) (eMul (eC 5) (eV dvTmp5))),
      hAssign dvAux1 (eV dvHeap),
      hAssign dvAcc2 (eC 0),
      hBuildMergeCopySide 0,
      hBuildMergeCopySide 1,
      hStoreTriple (eAdd (eV dvChArrPtr) (eMul (eC 3) (eV dvI)))
        (eV dvTmp5) (eV dvAux1) (eV dvAcc2) ]

private lemma mg2P2IBody_nso : mg2P2IBody.NoStoreOut = true := by
  dsimp only [mg2P2IBody, mSeqList]
  simp only [MemStmt.NoStoreOut, Bool.and_eq_true, hAssign_noStoreOut,
    hBuildMergeCopySide_noStoreOut, hStoreTriple_noStoreOut, and_self]

private def mg2P2VBody : MemStmt :=
  mSeqList
    [ hAssign dvTmp8 (eLoad (eAdd (eV dvCurOps2) (eMul (eC 2) (eV dvV)))),
      hAssign dvWorkH (eLoad (eAdd (eAdd (eV dvCurOps2) (eMul (eC 2) (eV dvV))) (eC 1))),
      hAssign dvChArrPtr (eV dvHeap),
      hAssign dvHeap (eAdd (eV dvHeap) (eMul (eC 3) (eV dvWorkH))),
      hAssign dvAux2 (eLoad (eAdd (eV dvWorkD) (eV dvV))),
      hForRange dvI dvIBnd (eC 0) (eV dvWorkH) mg2P2IBody,
      hWrite7Row (eAdd (eV dvP1) (eMul (eC 7) (eV dvV)))
        (eV dvAux2) (eLoad (eAdd (eV dvS4Ptr) (eV dvV))) (eC 0) (eC 0) (eC 0)
        (eV dvWorkH) (eV dvChArrPtr) ]

private lemma mg2P2VBody_nso : mg2P2VBody.NoStoreOut = true := by
  dsimp only [mg2P2VBody, mSeqList]
  simp only [MemStmt.NoStoreOut, Bool.and_eq_true, hAssign_noStoreOut,
    hWrite7Row_noStoreOut, true_and, and_true]
  exact hForRange_noStoreOut _ _ _ _ mg2P2IBody_nso

private def mg2P2IBodyClobs : List ℕ :=
  [dvTmp5, dvTmp6, dvAux1, dvAcc2] ++ buildMergeCopyClobs
private def mg2P2IClobs : List ℕ := dvI :: dvIBnd :: mg2P2IBodyClobs
private def mg2P2VBodyClobs : List ℕ :=
  [dvTmp8, dvWorkH, dvChArrPtr, dvHeap, dvAux2] ++ mg2P2IClobs
private def mg2P2VClobs : List ℕ := dvV :: dvVBnd :: mg2P2VBodyClobs

private lemma mg2Copy_lt300 : ∀ x ∈ buildMergeCopyClobs, x < 300 := mg2Lt300OfAll (by decide)
private lemma mg2P2IBody_lt300 : ∀ x ∈ mg2P2IBodyClobs, x < 300 := mg2Lt300OfAll (by decide)
private lemma mg2P2I_lt300 : ∀ x ∈ mg2P2IClobs, x < 300 := mg2Lt300OfAll (by decide)
private lemma mg2P2VBody_lt300 : ∀ x ∈ mg2P2VBodyClobs, x < 300 := mg2Lt300OfAll (by decide)
private lemma mg2P2V_lt300 : ∀ x ∈ mg2P2VClobs, x < 300 := mg2Lt300OfAll (by decide)
private lemma mg2FG_lt300 : ∀ x ∈ buildFGFromListsClobs, x < 300 := mg2Lt300OfAll (by decide)
private lemma mg2Exec_lt300 : ∀ x ∈ allocAndExecFlatStepClobs, x < 300 :=
  mg2Lt300OfAll (by decide)

private def mg2McHead : List ℕ :=
  [dvStageM, dvStageN, dvRoundK, dvCurOps2, dvDescPtr, dvTermRet, dvWorkG, dvWorkF, dvS0Ptr,
    dvS1Ptr, dvHeap, dvTmpD, dvS2Ptr, dvS3Ptr, dvS4Ptr, dvV, dvVBnd, dvTmp8, dvWorkH, dvWorkA,
    dvWorkB, dvWorkC, dvP1, dvChArrPtr, dvAux2, dvAux1, dvP0, dvWorkD, dvCurFg]

private lemma mg2Head_sub_mc : ∀ x ∈ mg2McHead, x ∈ buildMergeClobs :=
  fun _ h => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)))))

private lemma mg2Arcs_sub_mc : ∀ x ∈ buildMergeArcsClobs, x ∈ buildMergeClobs :=
  fun _ h => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))))

private lemma mg2Filter_sub_mc : ∀ x ∈ buildMergeFilterClobs, x ∈ buildMergeClobs :=
  fun _ h => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ h))))

private lemma mg2Int_sub_mc : ∀ x ∈ buildMergeIntClobs, x ∈ buildMergeClobs :=
  fun _ h => List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ h)))

private lemma mg2FG_sub_mc : ∀ x ∈ buildFGFromListsClobs, x ∈ buildMergeClobs :=
  fun _ h => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))

private lemma mg2Copy_sub_mc : ∀ x ∈ buildMergeCopyClobs, x ∈ buildMergeClobs :=
  fun _ h => List.mem_append_left _ (List.mem_append_right _ h)

private lemma mg2Exec_sub_mc : ∀ x ∈ allocAndExecFlatStepClobs, x ∈ buildMergeClobs :=
  fun _ h => List.mem_append_right _ h

private lemma mg2P1_sub_mc : ∀ x ∈ buildMergePass1Clobs, x ∈ buildMergeClobs := by
  intro x hx
  simp only [buildMergePass1Clobs, List.mem_append] at hx
  rcases hx with ((h | h) | h) | h
  · exact mg2Head_sub_mc x (mg2SubOfAll (by decide) x h)
  · exact mg2Arcs_sub_mc x h
  · exact mg2Filter_sub_mc x h
  · exact mg2Int_sub_mc x h

private lemma mg2Pre3_sub_mc : ∀ x ∈ mg2P2Pre3Clobs, x ∈ buildMergeClobs :=
  fun x h => mg2Head_sub_mc x (mg2SubOfAll (by decide) x h)

private lemma mg2Mid4_sub_mc : ∀ x ∈ mg2P2Mid4Clobs, x ∈ buildMergeClobs :=
  fun x h => mg2Head_sub_mc x (mg2SubOfAll (by decide) x h)

private lemma mg2P2V_sub_mc : ∀ x ∈ mg2P2VClobs, x ∈ buildMergeClobs := by
  intro x hx
  have h' : x ∈ mg2McHead ++ buildMergeArcsClobs ++ buildMergeCopyClobs :=
    mg2SubOfAll (by decide) x hx
  simp only [List.mem_append] at h'
  rcases h' with (h | h) | h
  · exact mg2Head_sub_mc x h
  · exact mg2Arcs_sub_mc x h
  · exact mg2Copy_sub_mc x h

private def mg2P2ICost (maxOldDeg w : ℕ) : ℕ :=
  1200 + 300 * w + 2 * buildMergeCopySideCost maxOldDeg w

private def mg2P2VCost (maxChLen maxOldDeg w : ℕ) : ℕ :=
  2500 + 400 * w + maxChLen * mg2P2ICost maxOldDeg w

private lemma mg2P2IGe174 (d w : ℕ) : 174 ≤ mg2P2ICost d w := by
  dsimp only [mg2P2ICost]; omega

private lemma mg2P2VGe174 (c d w : ℕ) : 174 ≤ mg2P2VCost c d w := by
  dsimp only [mg2P2VCost]; omega

private lemma mg2P2ISum (d w : ℕ) (hw : 9 ≤ w) :
    144 + ((66 * w + 204) + (48 + (42 +
      (buildMergeCopySideCost d w +
        (buildMergeCopySideCost d w + (198 * w + 822)))))) ≤
      mg2P2ICost d w - 174 := by
  dsimp only [mg2P2ICost]; omega

private lemma mg2P2VSum (chLen c d w : ℕ) (hch : chLen ≤ c) :
    (66 * w + 234) + ((66 * w + 294) + (48 + ((66 * w + 204) + (144 +
      ((126 + chLen * mg2P2ICost d w) + (66 * w + 1188)))))) ≤
      mg2P2VCost c d w - 174 := by
  have hm : chLen * mg2P2ICost d w ≤ c * mg2P2ICost d w := Nat.mul_le_mul_right _ hch
  dsimp only [mg2P2VCost]; omega

private lemma mg2P2TotalSum (numA numA' numW c d nd sumCh sumNextOps maxArgs w : ℕ) :
    buildMergePass1Cost numA numW c d w +
      (144 + (buildFGFromListsCost numW numA' nd w + ((66 * w + 528) +
        ((126 + numW * mg2P2VCost c d w) + (48 + (48 +
          (allocAndExecFlatStepCost numW sumCh sumNextOps maxArgs w (eC 2) + 48))))))) ≤
      buildMergeCost numA numA' numW c d nd sumCh sumNextOps maxArgs w := by
  dsimp only [buildMergePass1Cost, buildMergeCost, mg2P2VCost, mg2P2ICost]; omega

private lemma mg2MergeCopies_eq {sh : FGShape} (S : CanonSlots sh)
    {P' : Type} [Fintype P'] [DecidableEq P'] (π : sh.Pos → P')
    (children : ∀ w', List {v : sh.Pos // π v = w'})
    (hnd : ∀ w', (children w').Nodup) (hcomp : ∀ w' v, v ∈ children w')
    (lib : List TermCircuit) (hLibOK : LibTrieOK lib [])
    (w' : P') (i : Fin (children w').length) :
    let S' := S.merge π children hnd hcomp
    let v := (children w')[i.val]'i.isLt
    (flatStep_merge S π children hnd hcomp lib 2 hLibOK).copies w' i =
      ((List.finRange (S.outDeg v.1)).map fun j =>
        let e := S.outSlots v.1 j
        if h : π (sh.src e.1) = π (sh.dst e.1) then
          (S.outOff v.1 j,
            S'.nBits w' + mg2IntOff S π children hnd hcomp w' e.1 h
              ((congrArg π e.2).trans v.2),
            sh.b e.1)
        else
          (S.outOff v.1 j,
            S'.outOff w' ((S'.outSlots w').symm ⟨⟨e.1, h⟩, (congrArg π e.2).trans v.2⟩),
            sh.b e.1)) ++
      ((List.finRange (S.inDeg v.1)).map fun j =>
        let e := S.inSlots v.1 j
        if h : π (sh.src e.1) = π (sh.dst e.1) then
          (S.inOff v.1 j,
            S'.nBits w' + mg2IntOff S π children hnd hcomp w' e.1 h
              (h.trans ((congrArg π e.2).trans v.2)),
            sh.b e.1)
        else
          (S.inOff v.1 j,
            S'.inOff w' ((S'.inSlots w').symm ⟨⟨e.1, h⟩, (congrArg π e.2).trans v.2⟩),
            sh.b e.1)) := rfl

private def mg2CpSum {sh : FGShape} (S : CanonSlots sh) {P' : Type}
    (π : sh.Pos → P') (children : ∀ p, List {v : sh.Pos // π v = p}) (w' : P') : ℕ :=
  ∑ i : Fin (children w').length,
    3 * (S.outDeg ((children w')[i.val]'i.isLt).1 +
      S.inDeg ((children w')[i.val]'i.isLt).1)

private def mg2ChRowMem {sh : FGShape} {numV : ℕ} (cV : Fin numV ≃ sh.Pos)
    (wm : ℕ → ℕ) (c lo hi : ℕ) (v : sh.Pos) (cp : List (ℕ × ℕ × ℕ)) : Prop :=
  wm c = (cV.symm v).val ∧
  (0 < cp.length → lo ≤ wm (c + 1) ∧ wm (c + 1) + 3 * cp.length ≤ hi ∧
    ∀ j : Fin cp.length,
      wm (wm (c + 1) + 3 * j.val) = (cp[j.val]'j.isLt).1 ∧
      wm (wm (c + 1) + 3 * j.val + 1) = (cp[j.val]'j.isLt).2.1 ∧
      wm (wm (c + 1) + 3 * j.val + 2) = (cp[j.val]'j.isLt).2.2) ∧
  wm (c + 2) = cp.length

private def mg2ChArrMem {sh : FGShape} (S : CanonSlots sh)
    {P' : Type} [Fintype P'] [DecidableEq P'] (π : sh.Pos → P')
    (children : ∀ p, List {v : sh.Pos // π v = p})
    (hnd : ∀ p, (children p).Nodup) (hcomp : ∀ p v, v ∈ children p)
    (lib : List TermCircuit) (hLibOK : LibTrieOK lib [])
    {numV : ℕ} (cV : Fin numV ≃ sh.Pos) (w' : P')
    (wm : ℕ → ℕ) (hpD lo hi : ℕ) : Prop :=
  ∀ i : Fin (children w').length,
    mg2ChRowMem cV wm (hpD + 3 * i.val) lo hi
      ((children w')[i.val]'i.isLt).1
      ((flatStep_merge S π children hnd hcomp lib 2 hLibOK).copies w' i)

private def mg2NaoMem {sh : FGShape} (S : CanonSlots sh)
    {P' : Type} [Fintype P'] [DecidableEq P'] (π : sh.Pos → P')
    (children : ∀ p, List {v : sh.Pos // π v = p})
    (hnd : ∀ p, (children p).Nodup) (hcomp : ∀ p v, v ∈ children p)
    {numA numW : ℕ} (cA : Fin numA ≃ sh.Arc) (cW : Fin numW ≃ P')
    (wm : ℕ → ℕ) (naoP : ℕ) : Prop :=
  ∀ e' : Fin (mergeExtArcList
      (fun e : Fin numA => (cW.symm (π (sh.src (cA e)))).val)
      (fun e : Fin numA => (cW.symm (π (sh.dst (cA e)))).val) numA).length,
    (∃ (k0 : Fin numW) (j0 : Fin ((S.merge π children hnd hcomp).outDeg (cW k0))),
      ((S.merge π children hnd hcomp).outSlots (cW k0) j0).1 = mergeExtArcEquiv cA cW π e' ∧
        wm (naoP + 2 * e'.val) = (S.merge π children hnd hcomp).outOff (cW k0) j0) ∧
    (∃ (k1 : Fin numW) (j1 : Fin ((S.merge π children hnd hcomp).inDeg (cW k1))),
      ((S.merge π children hnd hcomp).inSlots (cW k1) j1).1 = mergeExtArcEquiv cA cW π e' ∧
        wm (naoP + 2 * e'.val + 1) = (S.merge π children hnd hcomp).inOff (cW k1) j1)

private lemma mg2P2ILoop {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    {sh : FGShape} {P' : Type} [Fintype P'] [DecidableEq P']
    (S : CanonSlots sh) (π : sh.Pos → P')
    (children : ∀ p, List {v : sh.Pos // π v = p})
    (hnd : ∀ p, (children p).Nodup) (hcomp : ∀ p v, v ∈ children p)
    (lib : List TermCircuit) (hLibOK : LibTrieOK lib [])
    {numV numA numW : ℕ} (cV : Fin numV ≃ sh.Pos) (cA : Fin numA ≃ sh.Arc)
    (cW : Fin numW ≃ P') (w' : P')
    {wm u5 : ℕ → ℕ} (om : ℕ → ℕ) (ru5 : ℕ) (hu5_lt : ∀ a, u5 a < 2 ^ w)
    (oldFg piPtr chP hpLo mid1 hpInit naoP hpD maxOldDeg : ℕ)
    (h32_lo : 300 ≤ hpLo) (hLoMid : hpLo ≤ mid1) (hMidInit : mid1 ≤ hpInit)
    (h32_pi : 0 < numV → 300 ≤ piPtr) (hPiEnd : piPtr + numV ≤ hpInit)
    (hFG : FGMem wm oldFg S cV cA hpLo mid1)
    (hPi : ∀ vIdx : Fin numV, wm (piPtr + vIdx.val) = (cW.symm (π (cV vIdx))).val)
    (hch_pos : 0 < (children w').length → 300 ≤ chP ∧ chP + (children w').length ≤ hpInit)
    (hch_elem : ∀ i : Fin (children w').length,
      wm (chP + i.val) = (cV.symm ((children w')[i.val]'i.isLt).1).val)
    (hMaxOld : ∀ v, S.outDeg v ≤ maxOldDeg ∧ S.inDeg v ≤ maxOldDeg)
    (hChLen_half : (children w').length < 2 ^ (w - 1))
    (hMaxOld_half : maxOldDeg < 2 ^ (w - 1))
    (hNumV_half : numV < 2 ^ (w - 1)) (hNumA_half : numA < 2 ^ (w - 1))
    (hNumA'_half : (mergeExtArcList
      (fun e : Fin numA => (cW.symm (π (sh.src (cA e)))).val)
      (fun e : Fin numA => (cW.symm (π (sh.dst (cA e)))).val) numA).length < 2 ^ (w - 1))
    (hNTau_w : (S.merge π children hnd hcomp).nBits w' +
      (flatStep_merge S π children hnd hcomp lib 2 hLibOK).τ w' < 2 ^ w)
    (hAm_le_D : hpInit + numA ≤ hpD) (hnao300 : 300 ≤ naoP)
    (hNao_le_D : naoP + 2 * (mergeExtArcList
      (fun e : Fin numA => (cW.symm (π (sh.src (cA e)))).val)
      (fun e : Fin numA => (cW.symm (π (sh.dst (cA e)))).val) numA).length ≤ hpD)
    (hEndD_w : hpD + 3 * (children w').length + mg2CpSum S π children w' < 2 ^ w)
    (h5_mem : ∀ a, 300 ≤ a → a < hpInit → u5 a = wm a)
    (h5_am : ∀ e : Fin numA,
      (∀ h : π (sh.src (cA e)) ≠ π (sh.dst (cA e)),
        u5 (hpInit + e.val) = ((mergeExtArcEquiv cA cW π).symm ⟨cA e, h⟩).val) ∧
      (∀ h : π (sh.src (cA e)) = π (sh.dst (cA e)),
        u5 (hpInit + e.val) =
          mg2IntOff S π children hnd hcomp (π (sh.src (cA e))) (cA e) h rfl))
    (h5_nao : mg2NaoMem S π children hnd hcomp cA cW u5 naoP)
    (h5_t8 : u5 dvTmp8 = chP) (h5_wh : u5 dvWorkH = (children w').length)
    (h5_ca : u5 dvChArrPtr = hpD) (h5_hp : u5 dvHeap = hpD + 3 * (children w').length)
    (h5_a2 : u5 dvAux2 = (S.merge π children hnd hcomp).nBits w')
    (h5_wg : u5 dvWorkG = wm (oldFg + 2)) (h5_wf : u5 dvWorkF = wm (oldFg + 3))
    (h5_rk : u5 dvRoundK = piPtr) (h5_s0 : u5 dvS0Ptr = hpInit) (h5_we : u5 dvWorkE = naoP)
    (hrem : 126 + (children w').length * mg2P2ICost maxOldDeg w ≤ ru5) :
    ∃ u6 ru6,
      evalMemStmt w R A u Dc (hForRange dvI dvIBnd (eC 0) (eV dvWorkH) mg2P2IBody)
        u5 om ru5 = some (u6, om, ru6) ∧
      ru5 - (126 + (children w').length * mg2P2ICost maxOldDeg w) ≤ ru6 ∧
      (∀ a, u6 a < 2 ^ w) ∧
      u6 dvHeap = hpD + 3 * (children w').length + mg2CpSum S π children w' ∧
      mg2ChArrMem S π children hnd hcomp lib hLibOK cV w' u6 hpD
        (hpD + 3 * (children w').length)
        (hpD + 3 * (children w').length + mg2CpSum S π children w') ∧
      (∀ x, 32 ≤ x → x ∉ mg2P2IClobs →
        (x < hpD ∨ hpD + 3 * (children w').length + mg2CpSum S π children w' ≤ x) →
        u6 x = u5 x) := by
  let St := flatStep_merge S π children hnd hcomp lib 2 hLibOK
  let ch := children w'
  let cpPtr := hpD + 3 * ch.length
  let hpEndD := cpPtr + mg2CpSum S π children w'
  obtain ⟨hw1, hw2, _, h300⟩ := mg2W9 hw
  have h3_w : 3 < 2 ^ w := lt_of_lt_of_le (by decide) h300
  have h5_w : 5 < 2 ^ w := lt_of_lt_of_le (by decide) h300
  let S' := S.merge π children hnd hcomp
  let cA' := mergeExtArcEquiv cA cW π
  let chLen := ch.length
  let oldVTbl := wm (oldFg + 2)
  let oldATbl := wm (oldFg + 3)
  rcases hFG with ⟨_, _, hfg_lo, hfg_vt, hfg_at, hfg_hi, hfg_v, hfg_a⟩
  have hinit300 : 300 ≤ hpInit := le_trans h32_lo (le_trans hLoMid hMidInit)
  have hinit_le_D : hpInit ≤ hpD := mg2LeOfAddLe hAm_le_D
  have hD300 : 300 ≤ hpD := le_trans hinit300 hinit_le_D
  have hD_le_cp : hpD ≤ cpPtr := Nat.le_add_right _ _
  have hcp300 : 300 ≤ cpPtr := le_trans hD300 hD_le_cp
  have hcp_w : cpPtr < 2 ^ w := mg2LtOfAddLt hEndD_w
  have hinit_w : hpInit < 2 ^ w := lt_of_le_of_lt (le_trans hinit_le_D hD_le_cp) hcp_w
  have hvt300 : 300 ≤ oldVTbl := le_trans (le_trans h32_lo hfg_lo) (mg2LeOfAddLe hfg_vt)
  have hat300 : 300 ≤ oldATbl := le_trans hvt300 (mg2LeOfAddLe hfg_at)
  have hat_end : oldATbl + 3 * numA ≤ hpInit := le_trans hfg_hi hMidInit
  have hvt_end : oldVTbl + 5 * numV ≤ hpInit := le_trans hfg_at (mg2LeOfAddLe hat_end)
  let srcFn : Fin numA → ℕ := fun e => (cV.symm (sh.src (cA e))).val
  let dstFn : Fin numA → ℕ := fun e => (cV.symm (sh.dst (cA e))).val
  let widFn : Fin numA → ℕ := fun e => sh.b (cA e)
  let psFn : Fin numA → ℕ := fun e => (cW.symm (π (sh.src (cA e)))).val
  let pdFn : Fin numA → ℕ := fun e => (cW.symm (π (sh.dst (cA e)))).val
  let numA' := (mergeExtArcList psFn pdFn numA).length
  let amFn : Fin numA → ℕ := fun e => u5 (hpInit + e.val)
  let ext0 : Fin numA' → ℕ := fun e' => u5 (naoP + 2 * e'.val)
  let ext1 : Fin numA' → ℕ := fun e' => u5 (naoP + 2 * e'.val + 1)
  have hps_eq : ∀ e : Fin numA, psFn e = pdFn e ↔ π (sh.src (cA e)) = π (sh.dst (cA e)) :=
    mg2PsEqIff cA cW π
  have ham_bd : ∀ e : Fin numA, psFn e ≠ pdFn e → amFn e < numA' := fun e hne => by
    have hne' : π (sh.src (cA e)) ≠ π (sh.dst (cA e)) := fun h => hne ((hps_eq e).mpr h)
    dsimp only [amFn]; rw [(h5_am e).1 hne']; exact Fin.isLt _
  have hpi_of_a : 0 < numA → 300 ≤ piPtr := fun h0 =>
    h32_pi (Nat.zero_lt_of_lt (cV.symm (sh.src (cA ⟨0, h0⟩))).isLt)
  have hpi_lt : ∀ e : Fin numA, piPtr + srcFn e < hpInit ∧ piPtr + dstFn e < hpInit := fun e =>
    ⟨mg2AddLtOfLe hPiEnd (cV.symm _).isLt, mg2AddLtOfLe hPiEnd (cV.symm _).isLt⟩
  have hpi_val : ∀ e : Fin numA, wm (piPtr + srcFn e) = psFn e ∧
      wm (piPtr + dstFn e) = pdFn e := fun e => by
    refine ⟨(hPi (cV.symm (sh.src (cA e)))).trans ?_,
      (hPi (cV.symm (sh.dst (cA e)))).trans ?_⟩
    · dsimp only [psFn]; rw [cV.apply_symm_apply]
    · dsimp only [pdFn]; rw [cV.apply_symm_apply]
  let cpSz : Fin chLen → ℕ := fun i =>
    3 * (S.outDeg (ch[i.val]'i.isLt).1 + S.inDeg (ch[i.val]'i.isLt).1)
  let InvI : ℕ → (ℕ → ℕ) → Prop := fun n wI =>
    n ≤ chLen ∧ wI dvIBnd = chLen ∧ wI dvI = chLen - n ∧
    wI dvHeap = cpPtr + finPrefixTake cpSz (chLen - n) ∧
    (∀ i : Fin chLen, i.val < chLen - n →
      let c := hpD + 3 * i.val
      let cp := St.copies w' i
      wI c = (cV.symm (ch[i.val]'i.isLt).1).val ∧
      (0 < cp.length → cpPtr ≤ wI (c + 1) ∧ wI (c + 1) + 3 * cp.length ≤ wI dvHeap ∧
        ∀ j : Fin cp.length,
          let r := cp[j.val]'j.isLt
          let p := wI (c + 1) + 3 * j.val
          wI p = r.1 ∧ wI (p + 1) = r.2.1 ∧ wI (p + 2) = r.2.2) ∧
      wI (c + 2) = cp.length) ∧
    (∀ x, 32 ≤ x → x ∉ mg2P2IClobs → (x < hpD ∨ wI dvHeap ≤ x) → wI x = u5 x)
  have hfrI : ∀ n wA wB, (∀ x, 32 ≤ x → wA x = wB x) → InvI n wA → InvI n wB := by
    intro n wA wB heq ⟨hn, hbi, hii, hhp, hrows, hki⟩
    have hhp_eq : wB dvHeap = wA dvHeap := (heq dvHeap (by decide)).symm
    refine ⟨hn, (heq _ (by decide)).symm.trans hbi, (heq _ (by decide)).symm.trans hii,
      hhp_eq.trans hhp, fun i hi => ?_,
      fun x hx hnm r1 => (heq x hx).symm.trans (hki x hx hnm (hhp_eq ▸ r1))⟩
    obtain ⟨c0, c1, c2⟩ := hrows i hi
    dsimp only
    rw [← heq _ (mg2Ge32 (mg2GeAdd2 hD300 _ 1)), hhp_eq]
    refine ⟨(heq _ (mg2Ge32 (mg2GeAdd hD300 _))).symm.trans c0, fun hpos => ?_,
      (heq _ (mg2Ge32 (mg2GeAdd2 hD300 _ 2))).symm.trans c2⟩
    obtain ⟨p0, p1, p2⟩ := c1 hpos
    have hp300 : 300 ≤ wA (hpD + 3 * i.val + 1) := le_trans hcp300 p0
    exact ⟨p0, p1, fun j =>
      ⟨(heq _ (mg2Ge32 (mg2GeAdd hp300 _))).symm.trans (p2 j).1,
        (heq _ (mg2Ge32 (mg2GeAdd2 hp300 _ 1))).symm.trans (p2 j).2.1,
        (heq _ (mg2Ge32 (mg2GeAdd2 hp300 _ 2))).symm.trans (p2 j).2.2⟩⟩
  have hinitI : ∀ wA, (∀ x, 32 ≤ x → wA x =
      Function.update (Function.update u5 dvI 0) dvIBnd chLen x) → InvI chLen wA := by
    intro wA hA
    refine ⟨le_rfl, ?_, ?_, ?_,
      fun _ hi => absurd hi (by rw [Nat.sub_self]; exact Nat.not_lt_zero _),
      fun x hx hn _ => ?_⟩
    · rw [hA _ (by decide), Function.update_self]
    · rw [hA _ (by decide), Function.update_of_ne (by decide), Function.update_self, Nat.sub_self]
    · rw [hA _ (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        h5_hp, Nat.sub_self, finPrefixTake_zero, Nat.add_zero]
    · rw [hA x hx, Function.update_of_ne (mg2NeOfNotMem (by decide) hn),
        Function.update_of_ne (mg2NeOfNotMem (by decide) hn)]
  have hloI : ∀ n wI, InvI n wI → wI dvIBnd = chLen ∧ wI dvI = chLen - n ∧
      (0 < n → wI dvI < chLen) := fun _ _ ⟨hn, hbi, hii, _⟩ =>
    ⟨hbi, hii, fun h0 => hii.symm ▸ mg2SubLt h0 hn⟩
  have hstepI : ∀ n wI oI rI, 0 < n → InvI n wI → (∀ a, wI a < 2 ^ w) →
      mg2P2ICost maxOldDeg w - 174 ≤ rI → ∃ wI' oI' rI',
        evalMemStmt w R A u Dc mg2P2IBody wI oI rI = some (wI', oI', rI') ∧
        rI - (mg2P2ICost maxOldDeg w - 174) ≤ rI' ∧
        wI' dvI = wI dvI ∧ wI' dvIBnd = wI dvIBnd ∧
        InvI (n - 1) (Function.update wI' dvI (wI dvI + 1)) := by
    intro n wI oI rI hn_pos ⟨hn_le, hbi, hii, hhp, hrows, hki⟩ hwI hrI
    let i : Fin chLen := ⟨chLen - n, mg2SubLt hn_pos hn_le⟩
    let v := ch[i.val]'i.isLt
    let vIdx : Fin numV := cV.symm v.1
    let vRow := oldVTbl + 5 * vIdx.val
    let dO := S.outDeg v.1
    let dI := S.inDeg v.1
    let hpC0 := cpPtr + finPrefixTake cpSz i.val
    let hpC1 := hpC0 + 3 * dO
    let hpEndI := hpC0 + cpSz i
    have hsub1 : chLen - (n - 1) = i.val + 1 := mg2SubPred hn_pos hn_le
    have hsuccI : finPrefixTake cpSz (i.val + 1) = finPrefixTake cpSz i.val + cpSz i :=
      finPrefixTake_succ cpSz i.isLt
    have hC1_end : hpC1 + 3 * dI = hpEndI := mg2MulD3 hpC0 dO dI
    have hEndI_le : hpEndI ≤ hpEndD := by
      dsimp only [hpEndI, hpC0, hpEndD]; rw [Nat.add_assoc]
      exact Nat.add_le_add_left (finPrefixTake_add_le cpSz i) cpPtr
    have hEndI_w : hpEndI < 2 ^ w := lt_of_le_of_lt hEndI_le hEndD_w
    have hcp_le_c0 : cpPtr ≤ hpC0 := Nat.le_add_right _ _
    have hc0_le_c1 : hpC0 ≤ hpC1 := Nat.le_add_right _ _
    have hc1_le_end : hpC1 ≤ hpEndI := (Nat.le_add_right _ _).trans_eq hC1_end
    have hD_le_c0 : hpD ≤ hpC0 := le_trans hD_le_cp hcp_le_c0
    have hD_le_c1 : hpD ≤ hpC1 := le_trans hD_le_c0 hc0_le_c1
    have hinit_le_c0 : hpInit ≤ hpC0 := le_trans hinit_le_D hD_le_c0
    have hinit_le_c1 : hpInit ≤ hpC1 := le_trans hinit_le_c0 hc0_le_c1
    have hc0_300 : 300 ≤ hpC0 := le_trans hcp300 hcp_le_c0
    have hc1_300 : 300 ≤ hpC1 := le_trans hc0_300 hc0_le_c1
    have hci_le_cp : hpD + 3 * i.val + 3 ≤ cpPtr := mg2StrideLe i.isLt le_rfl
    have hi_half : i.val < 2 ^ (w - 1) := lt_trans i.isLt hChLen_half
    have hv_half : vIdx.val < 2 ^ (w - 1) := lt_trans vIdx.isLt hNumV_half
    have hvr300 : 300 ≤ vRow := mg2GeAdd hvt300 _
    have hvr_end : vRow + 5 ≤ hpInit := mg2StrideLe vIdx.isLt hvt_end
    have hvr_lt : vRow < hpInit := mg2StrideLt0 vIdx.isLt (by decide) hvt_end
    have hI_reg : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ mg2P2IClobs → wI s = u5 s := fun s hs hn =>
      hki s hs.1 hn (Or.inl (mg2Lt300 hs.2 hD300))
    have hI_lo : ∀ a, 300 ≤ a → a < hpD → wI a = u5 a := fun a ha hlt =>
      hki a (mg2Ge32 ha) (mg2NotMem300 mg2P2I_lt300 ha) (Or.inl hlt)
    obtain ⟨hchP300, hchP_end⟩ := hch_pos (Nat.zero_lt_of_lt i.isLt)
    have hchi_300 : 300 ≤ chP + i.val := mg2GeAdd hchP300 _
    have hchi_lt : chP + i.val < hpInit := mg2AddLtOfLe hchP_end i.isLt
    have hbud := mg2RemInit (mg2P2ISum maxOldDeg w hw) hrI
    obtain ⟨y1, ry1, ey1, hry1, ly1, vy1, fy1⟩ :=
      mg2AssignLoadAddV R A u Dc hw1 h300 dvTmp5 dvTmp8 dvI (by decide) (by decide) oI rI hwI
        ((hI_reg _ (by decide) (by decide)).trans h5_t8) hii (mg2Ge32 hchi_300)
        (lt_trans hchi_lt hinit_w)
        ((hI_lo _ hchi_300 (lt_of_lt_of_le hchi_lt hinit_le_D)).trans
          ((h5_mem _ hchi_300 hchi_lt).trans (hch_elem i))) (mg2HeadS hbud)
    have hbud := mg2TailS hbud hry1
    obtain ⟨y2, ry2, ey2, hry2, ly2, vy2, fy2⟩ :=
      mg2AssignAddMul R A u Dc hw1 h300 dvTmp6 dvWorkG 5 dvTmp5 (by decide) (by decide)
        oI ry1 ly1 ((fy1 _ (by decide) (by decide)).trans
          ((hI_reg _ (by decide) (by decide)).trans h5_wg))
        vy1 h5_w hv_half (lt_trans hvr_lt hinit_w)
        (mg2HeadS hbud)
    have hbud := mg2TailS hbud hry2
    obtain ⟨y3, ry3, ey3, hry3, ly3, vy3, fy3⟩ :=
      mg2AssignV R A u Dc hw1 h300 dvAux1 dvHeap (by decide) oI ry2 ly2
        ((fy2 _ (by decide) (by decide)).trans ((fy1 _ (by decide) (by decide)).trans hhp))
        (mg2HeadS hbud)
    have hbud := mg2TailS hbud hry3
    obtain ⟨y4, ry4, ey4, hry4, ly4, vy4, fy4⟩ :=
      mg2AssignC R A u Dc hw1 dvAcc2 0 oI ry3 ly3 (Nat.two_pow_pos w) (mg2HeadS hbud)
    have hbud := mg2TailS hbud hry4
    have f04 : ∀ a, 32 ≤ a → a ∉ [dvTmp5, dvTmp6, dvAux1, dvAcc2] → y4 a = wI a :=
      fun a ha hn => (fy4 a ha (mg2NeOfNotMem (by decide) hn)).trans
        ((fy3 a ha (mg2NeOfNotMem (by decide) hn)).trans
          ((fy2 a ha (mg2NeOfNotMem (by decide) hn)).trans
            (fy1 a ha (mg2NeOfNotMem (by decide) hn))))
    have h4_lo : ∀ a, 300 ≤ a → a < hpD → y4 a = u5 a := fun a ha hlt =>
      (f04 a (mg2Ge32 ha) (mg2NotMem300 (by decide) ha)).trans (hI_lo a ha hlt)
    have h4_reg : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ mg2P2IClobs → y4 s = u5 s := fun s hs hn =>
      (f04 s hs.1 (mg2SubMem (by decide) hn)).trans (hI_reg s hs hn)
    have h4_t5 : y4 dvTmp5 = vIdx.val :=
      (fy4 _ (by decide) (by decide)).trans ((fy3 _ (by decide) (by decide)).trans
        ((fy2 _ (by decide) (by decide)).trans vy1))
    have h4_t6 : y4 dvTmp6 = vRow :=
      (fy4 _ (by decide) (by decide)).trans ((fy3 _ (by decide) (by decide)).trans vy2)
    have h4_a1 : y4 dvAux1 = hpC0 := (fy4 _ (by decide) (by decide)).trans vy3
    have h4_hp : y4 dvHeap = hpC0 := (f04 _ (by decide) (by decide)).trans hhp
    obtain ⟨hvr_o, hvr_i, hvr_os, hvr_is⟩ :=
      mg2FGRow_of_eq S cA (cV.apply_symm_apply v.1) (hfg_v vIdx)
    have hmk_at : ∀ {wx : ℕ → ℕ}, (∀ a, 300 ≤ a → a < hpD → wx a = u5 a) →
        ∀ e : Fin numA, wx (oldATbl + 3 * e.val) = srcFn e ∧
          wx (oldATbl + 3 * e.val + 1) = dstFn e ∧
          wx (oldATbl + 3 * e.val + 2) = widFn e := fun {wx} hm e =>
      have hm' : ∀ a, 300 ≤ a → a < hpInit → wx a = wm a := fun a ha hl =>
        (hm a ha (lt_of_lt_of_le hl hinit_le_D)).trans (h5_mem a ha hl)
      ⟨(hm' _ (mg2GeAdd hat300 _) (mg2StrideLt0 e.isLt (by decide) hat_end)).trans (hfg_a e).1,
        (hm' _ (mg2GeAdd2 hat300 _ 1) (mg2StrideLt e.isLt (by decide) hat_end)).trans (hfg_a e).2.1,
        (hm' _ (mg2GeAdd2 hat300 _ 2) (mg2StrideLt e.isLt (by decide) hat_end)).trans (hfg_a e).2.2⟩
    have hmk_pi : ∀ {wx : ℕ → ℕ}, (∀ a, 300 ≤ a → a < hpD → wx a = u5 a) →
        ∀ e : Fin numA, wx (piPtr + srcFn e) = psFn e ∧
          wx (piPtr + dstFn e) = pdFn e := fun hm e =>
      let hp := hpi_of_a (Nat.zero_lt_of_lt e.isLt)
      ⟨(hm _ (mg2GeAdd hp _) (lt_of_lt_of_le (hpi_lt e).1 hinit_le_D)).trans
          ((h5_mem _ (mg2GeAdd hp _) (hpi_lt e).1).trans (hpi_val e).1),
        (hm _ (mg2GeAdd hp _) (lt_of_lt_of_le (hpi_lt e).2 hinit_le_D)).trans
          ((h5_mem _ (mg2GeAdd hp _) (hpi_lt e).2).trans (hpi_val e).2)⟩
    have hmk_am : ∀ {wx : ℕ → ℕ}, (∀ a, 300 ≤ a → a < hpD → wx a = u5 a) →
        ∀ e : Fin numA, wx (hpInit + e.val) = amFn e ∧
          (psFn e ≠ pdFn e → amFn e < numA') := fun hm e =>
      ⟨hm _ (mg2GeAdd hinit300 _) (mg2AddLtOfLe hAm_le_D e.isLt), ham_bd e⟩
    have h4_wm : ∀ a, 300 ≤ a → a < hpInit → y4 a = wm a := fun a ha hl =>
      (h4_lo a ha (lt_of_lt_of_le hl hinit_le_D)).trans (h5_mem a ha hl)
    have h4_row0 : y4 (vRow + 0) = dO ∧ y4 (vRow + 3 + 0) = wm (vRow + 3) ∧
        (0 < dO → 300 ≤ wm (vRow + 3) ∧ wm (vRow + 3) + 2 * dO ≤ hpC0) ∧
        ∀ j : Fin dO,
          y4 (wm (vRow + 3) + 2 * j.val) = (cA.symm (S.outSlots v.1 j).1).val ∧
          y4 (wm (vRow + 3) + 2 * j.val + 1) = S.outOff v.1 j :=
      ⟨(h4_wm vRow hvr300 hvr_lt).trans hvr_o,
        h4_wm (vRow + 3) (mg2GeAdd hvr300 3) (mg2AddLtOfLe hvr_end (by decide)),
        fun h0 => let ⟨a, b, _⟩ := hvr_os h0
          ⟨le_trans h32_lo a, le_trans b (le_trans hMidInit hinit_le_c0)⟩,
        fun j => let ⟨a, b, c⟩ := hvr_os (Nat.zero_lt_of_lt j.isLt)
          ⟨(h4_wm _ (mg2GeAdd (le_trans h32_lo a) _)
              (lt_of_lt_of_le (mg2StrideLt0 j.isLt (by decide) b) hMidInit)).trans (c j).1,
            (h4_wm _ (mg2GeAdd2 (le_trans h32_lo a) _ 1)
              (lt_of_lt_of_le (mg2StrideLt j.isLt (by decide) b) hMidInit)).trans (c j).2⟩⟩
    have htgt0 : ∀ j : Fin dO, let e := cA.symm (S.outSlots v.1 j).1
        (if h : psFn e = pdFn e then S'.nBits w' + amFn e
         else ext0 ⟨amFn e, ham_bd e h⟩) < 2 ^ w := fun j => by
      dsimp only
      split_ifs with h
      · have heq := (hps_eq _).mp h
        have hs : π (sh.src (cA (cA.symm (S.outSlots v.1 j).1))) = w' := by
          rw [cA.apply_symm_apply, (S.outSlots v.1 j).2]; exact v.2
        have ham : amFn (cA.symm (S.outSlots v.1 j).1) =
            mg2IntOff S π children hnd hcomp w' _ heq hs :=
          ((h5_am _).2 heq).trans (mg2IntOff_congr S π children hnd hcomp hs rfl heq heq rfl hs)
        rw [ham]
        exact lt_of_le_of_lt
          (Nat.add_le_add_left (mg2IntOff_le_tau S π children hnd hcomp w' _ heq hs) _) hNTau_w
      · exact hu5_lt _
    obtain ⟨y5, ry5, ey5, hry5, y5_hp, y5_a2, y5_rows, fy5⟩ :=
      evalMemStmt_hBuildMergeCopySide (R := R) (A := A) (u := u) (Dc := Dc)
        (om := oI) (rem := ry4) hw 0 (Or.inl rfl) ly4
        vRow oldATbl piPtr hpInit naoP hpC0 (S'.nBits w') 0 dO numA numA' maxOldDeg
        (wm (vRow + 3)) (fun j => cA.symm (S.outSlots v.1 j).1) (fun j => S.outOff v.1 j)
        srcFn dstFn widFn psFn pdFn amFn ext0 h4_row0 (hmk_at h4_lo) (hmk_pi h4_lo) (hmk_am h4_lo)
        (fun e' => h4_lo (naoP + 2 * e'.val) (mg2GeAdd hnao300 _)
          (mg2StrideLt0 e'.isLt (by decide) hNao_le_D))
        htgt0 hvr300 (le_trans hvr_end hinit_le_c0) (fun _ => hat300)
        (le_trans hat_end hinit_le_c0) hpi_of_a
        (fun e => ⟨lt_of_lt_of_le (hpi_lt e).1 hinit_le_c0,
          lt_of_lt_of_le (hpi_lt e).2 hinit_le_c0⟩)
        (fun _ => hinit300) (le_trans hAm_le_D hD_le_c0) (fun _ => hnao300)
        (le_trans hNao_le_D hD_le_c0) hc0_300 (hMaxOld v.1).1 hMaxOld_half hNumA_half hNumA'_half
        (lt_of_le_of_lt hc1_le_end hEndI_w)
        (by rw [Nat.zero_add]; exact lt_of_le_of_lt (hMaxOld v.1).1 (mg2HalfLt hw1 hMaxOld_half))
        h4_t6 ((h4_reg _ (by decide) (by decide)).trans h5_wf)
        ((h4_reg _ (by decide) (by decide)).trans h5_rk)
        ((h4_reg _ (by decide) (by decide)).trans h5_s0)
        ((h4_reg _ (by decide) (by decide)).trans h5_we)
        ((h4_reg _ (by decide) (by decide)).trans h5_a2) h4_hp vy4 (mg2HeadS hbud)
    have hbud := mg2TailS hbud hry5
    have ly5 := (evalMemStmt_props w R A u Dc hw1 ry4 _ y4 oI y5 oI ry5 ey5 ly4).2
    have h5_a2' : y5 dvAcc2 = dO := y5_a2.trans (Nat.zero_add dO)
    have f45 : ∀ a, 32 ≤ a → a ∉ buildMergeCopyClobs → (a < hpC0 ∨ hpC1 ≤ a) → y5 a = y4 a :=
      fun a ha hn r1 => fy5 a ha hn (mg2RgWiden le_rfl y5_hp.le r1)
    have h5_reg : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ buildMergeCopyClobs → y5 s = y4 s :=
      fun s hs hn => f45 s hs.1 hn (Or.inl (mg2Lt300 hs.2 hc0_300))
    have h5_lo : ∀ a, 300 ≤ a → a < hpD → y5 a = u5 a := fun a ha hlt =>
      (f45 a (mg2Ge32 ha) (mg2NotMem300 mg2Copy_lt300 ha)
        (Or.inl (lt_of_lt_of_le hlt hD_le_c0))).trans (h4_lo a ha hlt)
    have h5_wm : ∀ a, 300 ≤ a → a < hpInit → y5 a = wm a := fun a ha hl =>
      (h5_lo a ha (lt_of_lt_of_le hl hinit_le_D)).trans (h5_mem a ha hl)
    have h5_row1 : y5 (vRow + 1) = dI ∧ y5 (vRow + 3 + 1) = wm (vRow + 4) ∧
        (0 < dI → 300 ≤ wm (vRow + 4) ∧ wm (vRow + 4) + 2 * dI ≤ hpC1) ∧
        ∀ j : Fin dI,
          y5 (wm (vRow + 4) + 2 * j.val) = (cA.symm (S.inSlots v.1 j).1).val ∧
          y5 (wm (vRow + 4) + 2 * j.val + 1) = S.inOff v.1 j :=
      ⟨(h5_wm (vRow + 1) (mg2GeAdd hvr300 1) (mg2AddLtOfLe hvr_end (by decide))).trans hvr_i,
        h5_wm (vRow + 4) (mg2GeAdd hvr300 4) (mg2AddLtOfLe hvr_end (by decide)),
        fun h0 => let ⟨a, b, _⟩ := hvr_is h0
          ⟨le_trans h32_lo a, le_trans b (le_trans hMidInit hinit_le_c1)⟩,
        fun j => let ⟨a, b, c⟩ := hvr_is (Nat.zero_lt_of_lt j.isLt)
          ⟨(h5_wm _ (mg2GeAdd (le_trans h32_lo a) _)
              (lt_of_lt_of_le (mg2StrideLt0 j.isLt (by decide) b) hMidInit)).trans (c j).1,
            (h5_wm _ (mg2GeAdd2 (le_trans h32_lo a) _ 1)
              (lt_of_lt_of_le (mg2StrideLt j.isLt (by decide) b) hMidInit)).trans (c j).2⟩⟩
    have htgt1 : ∀ j : Fin dI, let e := cA.symm (S.inSlots v.1 j).1
        (if h : psFn e = pdFn e then S'.nBits w' + amFn e
         else ext1 ⟨amFn e, ham_bd e h⟩) < 2 ^ w := fun j => by
      dsimp only
      split_ifs with h
      · have heq := (hps_eq _).mp h
        have hs : π (sh.src (cA (cA.symm (S.inSlots v.1 j).1))) = w' :=
          heq.trans (by rw [cA.apply_symm_apply, (S.inSlots v.1 j).2]; exact v.2)
        have ham : amFn (cA.symm (S.inSlots v.1 j).1) =
            mg2IntOff S π children hnd hcomp w' _ heq hs :=
          ((h5_am _).2 heq).trans (mg2IntOff_congr S π children hnd hcomp hs rfl heq heq rfl hs)
        rw [ham]
        exact lt_of_le_of_lt
          (Nat.add_le_add_left (mg2IntOff_le_tau S π children hnd hcomp w' _ heq hs) _) hNTau_w
      · exact hu5_lt _
    obtain ⟨y6, ry6, ey6, hry6, y6_hp, y6_a2, y6_rows, fy6⟩ :=
      evalMemStmt_hBuildMergeCopySide (R := R) (A := A) (u := u) (Dc := Dc)
        (om := oI) (rem := ry5) hw 1 (Or.inr rfl) ly5
        vRow oldATbl piPtr hpInit naoP hpC1 (S'.nBits w') dO dI numA numA' maxOldDeg
        (wm (vRow + 4)) (fun j => cA.symm (S.inSlots v.1 j).1) (fun j => S.inOff v.1 j)
        srcFn dstFn widFn psFn pdFn amFn ext1 h5_row1 (hmk_at h5_lo) (hmk_pi h5_lo) (hmk_am h5_lo)
        (fun e' => h5_lo (naoP + 2 * e'.val + 1) (mg2GeAdd2 hnao300 _ 1)
          (mg2StrideLt e'.isLt (by decide) hNao_le_D))
        htgt1 hvr300 (le_trans hvr_end hinit_le_c1) (fun _ => hat300)
        (le_trans hat_end hinit_le_c1) hpi_of_a
        (fun e => ⟨lt_of_lt_of_le (hpi_lt e).1 hinit_le_c1,
          lt_of_lt_of_le (hpi_lt e).2 hinit_le_c1⟩)
        (fun _ => hinit300) (le_trans hAm_le_D hD_le_c1) (fun _ => hnao300)
        (le_trans hNao_le_D hD_le_c1) hc1_300 (hMaxOld v.1).2 hMaxOld_half hNumA_half hNumA'_half
        (lt_of_eq_of_lt hC1_end hEndI_w) (mg2LtOfAdd3 hEndI_w)
        ((h5_reg _ (by decide) (by decide)).trans h4_t6)
        ((h5_reg _ (by decide) (by decide)).trans ((h4_reg _ (by decide) (by decide)).trans h5_wf))
        ((h5_reg _ (by decide) (by decide)).trans ((h4_reg _ (by decide) (by decide)).trans h5_rk))
        ((h5_reg _ (by decide) (by decide)).trans ((h4_reg _ (by decide) (by decide)).trans h5_s0))
        ((h5_reg _ (by decide) (by decide)).trans ((h4_reg _ (by decide) (by decide)).trans h5_we))
        ((h5_reg _ (by decide) (by decide)).trans ((h4_reg _ (by decide) (by decide)).trans h5_a2))
        y5_hp h5_a2' (mg2HeadS hbud)
    have hbud := mg2TailS hbud hry6
    have ly6 := (evalMemStmt_props w R A u Dc hw1 ry5 _ y5 oI y6 oI ry6 ey6 ly5).2
    have h6_hp : y6 dvHeap = hpEndI := y6_hp.trans hC1_end
    have f56 : ∀ a, 32 ≤ a → a ∉ buildMergeCopyClobs → (a < hpC1 ∨ hpEndI ≤ a) → y6 a = y5 a :=
      fun a ha hn r1 => fy6 a ha hn (mg2RgWiden le_rfl h6_hp.le r1)
    have h6_reg4 : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ buildMergeCopyClobs → y6 s = y4 s :=
      fun s hs hn => (f56 s hs.1 hn (Or.inl (mg2Lt300 hs.2 hc1_300))).trans (h5_reg s hs hn)
    obtain ⟨y7, ry7, ey7, hry7, y7_0, y7_1, y7_2, fy7⟩ :=
      mg2StoreTripleAddMulVVV R A u Dc hw2 h300 dvChArrPtr 3 dvI dvTmp5 dvAux1 dvAcc2
        (by decide) (by decide) (by decide) (by decide) (by decide) oI ry6 ly6 hD300 h3_w hi_half
        (lt_trans (mg2AddLtOfLe hci_le_cp (by decide)) hcp_w)
        ((h6_reg4 _ (by decide) (by decide)).trans ((h4_reg _ (by decide) (by decide)).trans h5_ca))
        ((h6_reg4 _ (by decide) (by decide)).trans ((f04 _ (by decide) (by decide)).trans hii))
        ((h6_reg4 _ (by decide) (by decide)).trans h4_t5)
        ((h6_reg4 _ (by decide) (by decide)).trans h4_a1) y6_a2 (mg2HeadL hbud)
    have f07 : ∀ a, 32 ≤ a → a ∉ mg2P2IBodyClobs →
        (a < hpD + 3 * i.val ∨ hpD + 3 * i.val + 3 ≤ a) →
        (a < hpC0 ∨ hpEndI ≤ a) → y7 a = wI a := fun a ha hn rc rhp =>
      (fy7 a ha rc).trans
        ((f56 a ha (mg2SubMem (by decide) hn) (mg2RgWiden hc0_le_c1 le_rfl rhp)).trans
          ((f45 a ha (mg2SubMem (by decide) hn) (mg2RgWiden le_rfl hc1_le_end rhp)).trans
            (f04 a ha (mg2SubMem (by decide) hn))))
    have h7_i : y7 dvI = wI dvI :=
      f07 _ (by decide) (by decide) (Or.inl (mg2Lt300 (by decide) (mg2GeAdd hD300 _)))
        (Or.inl (mg2Lt300 (by decide) hc0_300))
    have h7_ib : y7 dvIBnd = wI dvIBnd :=
      f07 _ (by decide) (by decide) (Or.inl (mg2Lt300 (by decide) (mg2GeAdd hD300 _)))
        (Or.inl (mg2Lt300 (by decide) hc0_300))
    have h7_hp : y7 dvHeap = hpEndI :=
      (mg2FrRegRg fy7 (mg2GeAdd hD300 _) (by decide)).trans h6_hp
    have hev_body : evalMemStmt w R A u Dc mg2P2IBody wI oI rI = some (y7, oI, ry7) :=
      hMemStmt_seq_eq hw1 hwI ey1 (hMemStmt_seq_eq hw1 ly1 ey2 (hMemStmt_seq_eq hw1 ly2 ey3
        (hMemStmt_seq_eq hw1 ly3 ey4 (hMemStmt_seq_eq hw1 ly4 ey5
          (hMemStmt_seq_eq hw1 ly5 ey6 ey7)))))
    refine ⟨y7, oI, ry7, hev_body, mg2TailL hbud hry7, h7_i, h7_ib,
      mg2SubPredLe hn_le, ?_, ?_, ?_, fun i' hi' => ?_, fun x hx hn r1 => ?_⟩
    · rw [Function.update_of_ne (by decide), h7_ib, hbi]
    · rw [Function.update_self, hii, hsub1]
    · rw [Function.update_of_ne (by decide), h7_hp, hsub1, hsuccI]
      exact Nat.add_assoc _ _ _
    · rw [hsub1] at hi'
      dsimp only
      rw [mg2UpdHi (by decide) (mg2GeAdd hD300 _),
        mg2UpdHi (by decide) (mg2GeAdd2 hD300 _ 1),
        mg2UpdHi (by decide) (mg2GeAdd2 hD300 _ 2),
        Function.update_of_ne (by decide), h7_hp]
      by_cases hlt : i'.val < i.val
      · obtain ⟨c0, c1, c2⟩ := hrows i' hlt
        have hkc : ∀ d, d < 3 → y7 (hpD + 3 * i'.val + d) = wI (hpD + 3 * i'.val + d) :=
          fun d hd =>
            have hp : hpD + 3 * i'.val + d < hpD + 3 * i.val := mg2StridePrev hlt hd
            f07 _ (mg2Ge32 (mg2GeAdd2 hD300 _ d))
              (mg2NotMem300 mg2P2IBody_lt300 (mg2GeAdd2 hD300 _ d)) (Or.inl hp)
              (Or.inl (lt_of_lt_of_le hp (le_trans (mg2LeOfAddLe hci_le_cp) hcp_le_c0)))
        rw [hkc 1 (by decide)]
        refine ⟨(hkc 0 (by decide)).trans c0, fun hpos => ?_, (hkc 2 (by decide)).trans c2⟩
        obtain ⟨p0, p1, p2⟩ := c1 hpos
        have p1' : wI (hpD + 3 * i'.val + 1) + 3 * (St.copies w' i').length ≤ hpC0 :=
          p1.trans_eq hhp
        have hp300 : 300 ≤ wI (hpD + 3 * i'.val + 1) := le_trans hcp300 p0
        refine ⟨p0, le_trans p1' (Nat.le_add_right _ _), fun j => ?_⟩
        have hkp : ∀ d, d < 3 →
            Function.update y7 dvI (wI dvI + 1) (wI (hpD + 3 * i'.val + 1) + 3 * j.val + d) =
              wI (wI (hpD + 3 * i'.val + 1) + 3 * j.val + d) := fun d hd => by
          have ha300 : 300 ≤ wI (hpD + 3 * i'.val + 1) + 3 * j.val + d := mg2GeAdd2 hp300 _ d
          rw [mg2UpdHi (by decide) ha300]
          exact f07 _ (mg2Ge32 ha300) (mg2NotMem300 mg2P2IBody_lt300 ha300)
            (Or.inr (le_trans hci_le_cp (mg2GeAdd2 p0 _ d)))
            (Or.inl (mg2StrideLt j.isLt hd p1'))
        exact ⟨(hkp 0 (by decide)).trans (p2 j).1, (hkp 1 (by decide)).trans (p2 j).2.1,
          (hkp 2 (by decide)).trans (p2 j).2.2⟩
      · have heqi : i' = i := Fin.ext (mg2EqOfLtSucc hi' hlt)
        subst heqi
        have hcp_eq := mg2MergeCopies_eq S π children hnd hcomp lib hLibOK w' i
        dsimp only at hcp_eq
        have hcp_len : (St.copies w' i).length = dO + dI := by
          dsimp only [St]; rw [hcp_eq, List.length_append, List.length_map, List.length_map,
            List.length_finRange, List.length_finRange]
        rw [y7_1]
        refine ⟨y7_0, fun _ => ⟨hcp_le_c0,
            le_of_eq (congrArg (fun t => hpC0 + 3 * t) hcp_len), fun j => ?_⟩,
          y7_2.trans hcp_len.symm⟩
        by_cases hj : j.val < dO
        · let j0 : Fin dO := ⟨j.val, hj⟩
          let e0 : Fin numA := cA.symm (S.outSlots v.1 j0).1
          have hget : (St.copies w' i)[j.val]'j.isLt =
              if h : π (sh.src (S.outSlots v.1 j0).1) = π (sh.dst (S.outSlots v.1 j0).1) then
                (S.outOff v.1 j0,
                  S'.nBits w' + mg2IntOff S π children hnd hcomp w' (S.outSlots v.1 j0).1 h
                    ((congrArg π (S.outSlots v.1 j0).2).trans v.2),
                  sh.b (S.outSlots v.1 j0).1)
              else
                (S.outOff v.1 j0,
                  S'.outOff w' ((S'.outSlots w').symm
                    ⟨⟨(S.outSlots v.1 j0).1, h⟩, (congrArg π (S.outSlots v.1 j0).2).trans v.2⟩),
                  sh.b (S.outSlots v.1 j0).1) :=
            mg2GetMapFinAppendL _ _ hcp_eq j hj
          have hk0 : ∀ d, d < 3 →
              Function.update y7 dvI (wI dvI + 1) (hpC0 + 3 * j.val + d) =
                y5 (hpC0 + 3 * j.val + d) := fun d hd => by
            have ha300 : 300 ≤ hpC0 + 3 * j.val + d := mg2GeAdd2 hc0_300 _ d
            rw [mg2UpdHi (by decide) ha300]
            exact (fy7 _ (mg2Ge32 ha300)
              (Or.inr (le_trans hci_le_cp (mg2GeAdd2 hcp_le_c0 _ d)))).trans
              (f56 _ (mg2Ge32 ha300) (mg2NotMem300 mg2Copy_lt300 ha300)
                (Or.inl (mg2StrideLt hj hd le_rfl)))
          obtain ⟨r0, r1, r2⟩ := y5_rows j0
          have r1' : y5 (hpC0 + 3 * j.val + 1) =
              if h : psFn e0 = pdFn e0 then S'.nBits w' + amFn e0
              else ext0 ⟨amFn e0, ham_bd e0 h⟩ := r1
          have hca : cA e0 = (S.outSlots v.1 j0).1 := cA.apply_symm_apply _
          have hr1 : y5 (hpC0 + 3 * j.val + 1) = ((St.copies w' i)[j.val]'j.isLt).2.1 := by
            rw [r1', hget]
            by_cases hpi : π (sh.src (S.outSlots v.1 j0).1) =
                π (sh.dst (S.outSlots v.1 j0).1)
            · have heq_e : π (sh.src (cA e0)) = π (sh.dst (cA e0)) := by rwa [hca]
              have hpe : psFn e0 = pdFn e0 := (hps_eq e0).mpr heq_e
              rw [dif_pos hpe, dif_pos hpi]
              refine congrArg (S'.nBits w' + ·) (((h5_am e0).2 heq_e).trans ?_)
              have hs : π (sh.src (cA e0)) = w' := by
                rw [hca, (S.outSlots v.1 j0).2]; exact v.2
              exact mg2IntOff_congr S π children hnd hcomp hs hca heq_e hpi rfl
                ((congrArg π (S.outSlots v.1 j0).2).trans v.2)
            · have hne_e : π (sh.src (cA e0)) ≠ π (sh.dst (cA e0)) := by rwa [hca]
              have hpne : ¬ psFn e0 = pdFn e0 := fun h => hne_e ((hps_eq e0).mp h)
              rw [dif_neg hpne, dif_neg hpi]
              let idx : Fin numA' := cA'.symm ⟨cA e0, hne_e⟩
              have hidx : (⟨amFn e0, ham_bd e0 hpne⟩ : Fin numA') = idx :=
                Fin.ext ((h5_am e0).1 hne_e)
              refine (congrArg ext0 hidx).trans ?_
              obtain ⟨k0, q0, hslot0, hnao0⟩ := (h5_nao idx).1
              let j' := (S'.outSlots w').symm
                ⟨⟨(S.outSlots v.1 j0).1, hpi⟩, (congrArg π (S.outSlots v.1 j0).2).trans v.2⟩
              have hslot' : (S'.outSlots w' j').1 = ⟨(S.outSlots v.1 j0).1, hpi⟩ :=
                congrArg Subtype.val ((S'.outSlots w').apply_symm_apply _)
              have hsub : (⟨cA e0, hne_e⟩ : (sh.mergeShape π).Arc) =
                  ⟨(S.outSlots v.1 j0).1, hpi⟩ := Subtype.ext hca
              have ha_eq : (S'.outSlots (cW k0) q0).1 = (S'.outSlots w' j').1 :=
                hslot0.trans ((cA'.apply_symm_apply _).trans (hsub.trans hslot'.symm))
              have hp_eq : cW k0 = w' :=
                (S'.outSlots (cW k0) q0).2.symm.trans
                  ((congrArg (sh.mergeShape π).src ha_eq).trans (S'.outSlots w' j').2)
              exact hnao0.trans (mg2OutOff_eq S' hp_eq ha_eq)
          have hr02 : ((St.copies w' i)[j.val]'j.isLt).1 = S.outOff v.1 j0 ∧
              ((St.copies w' i)[j.val]'j.isLt).2.2 = sh.b (S.outSlots v.1 j0).1 := by
            rw [hget]
            by_cases hpi : π (sh.src (S.outSlots v.1 j0).1) = π (sh.dst (S.outSlots v.1 j0).1)
            · rw [dif_pos hpi]; exact ⟨rfl, rfl⟩
            · rw [dif_neg hpi]; exact ⟨rfl, rfl⟩
          exact ⟨(hk0 0 (by decide)).trans (r0.trans hr02.1.symm),
            (hk0 1 (by decide)).trans hr1,
            (hk0 2 (by decide)).trans (r2.trans ((congrArg sh.b hca).trans hr02.2.symm))⟩
        · have hj2 : j.val - dO < dI := mg2SubDiffLt (lt_of_lt_of_eq j.isLt hcp_len) hj
          let j1 : Fin dI := ⟨j.val - dO, hj2⟩
          let e1 : Fin numA := cA.symm (S.inSlots v.1 j1).1
          have hget : (St.copies w' i)[j.val]'j.isLt =
              if h : π (sh.src (S.inSlots v.1 j1).1) = π (sh.dst (S.inSlots v.1 j1).1) then
                (S.inOff v.1 j1,
                  S'.nBits w' + mg2IntOff S π children hnd hcomp w' (S.inSlots v.1 j1).1 h
                    (h.trans ((congrArg π (S.inSlots v.1 j1).2).trans v.2)),
                  sh.b (S.inSlots v.1 j1).1)
              else
                (S.inOff v.1 j1,
                  S'.inOff w' ((S'.inSlots w').symm
                    ⟨⟨(S.inSlots v.1 j1).1, h⟩, (congrArg π (S.inSlots v.1 j1).2).trans v.2⟩),
                  sh.b (S.inSlots v.1 j1).1) :=
            mg2GetMapFinAppendR _ _ hcp_eq j hj hj2
          have haddr : hpC0 + 3 * j.val = hpC1 + 3 * j1.val := mg2MulSub3 hj
          have hk1 : ∀ d, d < 3 →
              Function.update y7 dvI (wI dvI + 1) (hpC0 + 3 * j.val + d) =
                y6 (hpC1 + 3 * j1.val + d) := fun d _ => by
            have ha300 : 300 ≤ hpC0 + 3 * j.val + d := mg2GeAdd2 hc0_300 _ d
            rw [mg2UpdHi (by decide) ha300,
              fy7 _ (mg2Ge32 ha300) (Or.inr (le_trans hci_le_cp (mg2GeAdd2 hcp_le_c0 _ d))),
              haddr]
          obtain ⟨r0, r1, r2⟩ := y6_rows j1
          have r1' : y6 (hpC1 + 3 * j1.val + 1) =
              if h : psFn e1 = pdFn e1 then S'.nBits w' + amFn e1
              else ext1 ⟨amFn e1, ham_bd e1 h⟩ := r1
          have hca : cA e1 = (S.inSlots v.1 j1).1 := cA.apply_symm_apply _
          have hr1 : y6 (hpC1 + 3 * j1.val + 1) = ((St.copies w' i)[j.val]'j.isLt).2.1 := by
            rw [r1', hget]
            by_cases hpi : π (sh.src (S.inSlots v.1 j1).1) =
                π (sh.dst (S.inSlots v.1 j1).1)
            · have heq_e : π (sh.src (cA e1)) = π (sh.dst (cA e1)) := by rwa [hca]
              have hpe : psFn e1 = pdFn e1 := (hps_eq e1).mpr heq_e
              rw [dif_pos hpe, dif_pos hpi]
              refine congrArg (S'.nBits w' + ·) (((h5_am e1).2 heq_e).trans ?_)
              have hs : π (sh.src (cA e1)) = w' :=
                heq_e.trans (by rw [hca, (S.inSlots v.1 j1).2]; exact v.2)
              exact mg2IntOff_congr S π children hnd hcomp hs hca heq_e hpi rfl
                (hpi.trans ((congrArg π (S.inSlots v.1 j1).2).trans v.2))
            · have hne_e : π (sh.src (cA e1)) ≠ π (sh.dst (cA e1)) := by rwa [hca]
              have hpne : ¬ psFn e1 = pdFn e1 := fun h => hne_e ((hps_eq e1).mp h)
              rw [dif_neg hpne, dif_neg hpi]
              let idx : Fin numA' := cA'.symm ⟨cA e1, hne_e⟩
              have hidx : (⟨amFn e1, ham_bd e1 hpne⟩ : Fin numA') = idx :=
                Fin.ext ((h5_am e1).1 hne_e)
              refine (congrArg ext1 hidx).trans ?_
              obtain ⟨k1, q1, hslot1, hnao1⟩ := (h5_nao idx).2
              let j' := (S'.inSlots w').symm
                ⟨⟨(S.inSlots v.1 j1).1, hpi⟩, (congrArg π (S.inSlots v.1 j1).2).trans v.2⟩
              have hslot' : (S'.inSlots w' j').1 = ⟨(S.inSlots v.1 j1).1, hpi⟩ :=
                congrArg Subtype.val ((S'.inSlots w').apply_symm_apply _)
              have hsub : (⟨cA e1, hne_e⟩ : (sh.mergeShape π).Arc) =
                  ⟨(S.inSlots v.1 j1).1, hpi⟩ := Subtype.ext hca
              have ha_eq : (S'.inSlots (cW k1) q1).1 = (S'.inSlots w' j').1 :=
                hslot1.trans ((cA'.apply_symm_apply _).trans (hsub.trans hslot'.symm))
              have hp_eq : cW k1 = w' :=
                (S'.inSlots (cW k1) q1).2.symm.trans
                  ((congrArg (sh.mergeShape π).dst ha_eq).trans (S'.inSlots w' j').2)
              exact hnao1.trans (mg2InOff_eq S' hp_eq ha_eq)
          have hr02 : ((St.copies w' i)[j.val]'j.isLt).1 = S.inOff v.1 j1 ∧
              ((St.copies w' i)[j.val]'j.isLt).2.2 = sh.b (S.inSlots v.1 j1).1 := by
            rw [hget]
            by_cases hpi : π (sh.src (S.inSlots v.1 j1).1) = π (sh.dst (S.inSlots v.1 j1).1)
            · rw [dif_pos hpi]; exact ⟨rfl, rfl⟩
            · rw [dif_neg hpi]; exact ⟨rfl, rfl⟩
          exact ⟨(hk1 0 (by decide)).trans (r0.trans hr02.1.symm),
            (hk1 1 (by decide)).trans hr1,
            (hk1 2 (by decide)).trans (r2.trans ((congrArg sh.b hca).trans hr02.2.symm))⟩
    · rw [Function.update_of_ne (mg2NeOfNotMem (by decide) hn)]
      rw [Function.update_of_ne (by decide), h7_hp] at r1
      exact (f07 x hx (mg2SubMem (by decide) hn)
        (mg2RgWiden (Nat.le_add_right _ _)
          (le_trans hci_le_cp (le_trans hcp_le_c0 (Nat.le_add_right _ _))) r1)
        (mg2RgWiden hD_le_c0 le_rfl r1)).trans
        (hki x hx hn (mg2RgWiden le_rfl (hhp.le.trans (Nat.le_add_right _ _)) r1))
  obtain ⟨u6, ru6, eu6, hru6, lu6, hI0⟩ :=
    mg2For0V R A u Dc hw1 h300 dvI dvIBnd dvWorkH (by decide) (by decide) (by decide)
      (by decide) (by decide) mg2P2IBody mg2P2IBody_nso (mg2P2ICost maxOldDeg w)
      (mg2P2IGe174 maxOldDeg w) om ru5 chLen hu5_lt h5_wh
      (mg2HalfLt hw1 hChLen_half) InvI hfrI hinitI hloI hstepI hrem
  rcases hI0 with ⟨_, _, _, u6_hp, u6_rows, u6_fr⟩
  rw [Nat.sub_zero, finPrefixTake_full] at u6_hp
  refine ⟨u6, ru6, eu6, hru6, lu6, u6_hp, fun i => ?_,
    fun x hx hn r1 => u6_fr x hx hn (mg2RgWiden le_rfl u6_hp.le r1)⟩
  obtain ⟨c0, c1, c2⟩ := u6_rows i (by rw [Nat.sub_zero]; exact i.isLt)
  exact ⟨c0, fun hpos => let ⟨p0, p1, p2⟩ := c1 hpos; ⟨p0, p1.trans_eq u6_hp, p2⟩, c2⟩

private lemma mg2P2VLoop {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    {sh : FGShape} {P' : Type} [Fintype P'] [DecidableEq P']
    (S : CanonSlots sh) (π : sh.Pos → P')
    (children : ∀ w', List {v : sh.Pos // π v = w'})
    (hnd : ∀ w', (children w').Nodup) (hcomp : ∀ w' v, v ∈ children w')
    (lib : List TermCircuit) (hLibOK : LibTrieOK lib [])
    {numV numA numW : ℕ} (cV : Fin numV ≃ sh.Pos) (cA : Fin numA ≃ sh.Arc)
    (cW : Fin numW ≃ P')
    {wm w8 : ℕ → ℕ} (om : ℕ → ℕ) (r8 : ℕ) (hw8 : ∀ a, w8 a < 2 ^ w)
    (oldFg piPtr chHdrPtr hpLo mid1 hpInit tauPtr nBitsP naoP descPtr maxChLen maxOldDeg : ℕ)
    (h32_lo : 300 ≤ hpLo) (hLoMid : hpLo ≤ mid1) (hMidInit : mid1 ≤ hpInit)
    (h32_pi : 0 < numV → 300 ≤ piPtr) (hPiEnd : piPtr + numV ≤ hpInit)
    (h32_ch : 0 < numW → 300 ≤ chHdrPtr) (hChHdrEnd : chHdrPtr + 2 * numW ≤ hpInit)
    (hFG : FGMem wm oldFg S cV cA hpLo mid1)
    (hPi : ∀ vIdx : Fin numV, wm (piPtr + vIdx.val) = (cW.symm (π (cV vIdx))).val)
    (hChHdr : ∀ wIdx : Fin numW, let ch := children (cW wIdx)
      let chP := wm (chHdrPtr + 2 * wIdx.val)
      wm (chHdrPtr + 2 * wIdx.val + 1) = ch.length ∧
      (0 < ch.length → 300 ≤ chP ∧ chP + ch.length ≤ hpInit) ∧
      ∀ i : Fin ch.length, wm (chP + i.val) = (cV.symm (ch[i.val]'i.isLt).1).val)
    (hMaxCh : ∀ w', (children w').length ≤ maxChLen)
    (hMaxOld : ∀ v, S.outDeg v ≤ maxOldDeg ∧ S.inDeg v ≤ maxOldDeg)
    (hMaxCh_half : maxChLen < 2 ^ (w - 1)) (hMaxOld_half : maxOldDeg < 2 ^ (w - 1))
    (hNumV_half : numV < 2 ^ (w - 1)) (hNumA_half : numA < 2 ^ (w - 1))
    (hNumW_half : numW < 2 ^ (w - 1))
    (hNumA'_half : (mergeExtArcList
      (fun e : Fin numA => (cW.symm (π (sh.src (cA e)))).val)
      (fun e : Fin numA => (cW.symm (π (sh.dst (cA e)))).val) numA).length < 2 ^ (w - 1))
    (hNTau_w : ∀ w', (S.merge π children hnd hcomp).nBits w' +
      (flatStep_merge S π children hnd hcomp lib 2 hLibOK).τ w' < 2 ^ w)
    (hAm_le_desc : hpInit + numA ≤ descPtr)
    (htau300 : 300 ≤ tauPtr) (hTau_le_desc : tauPtr + numW ≤ descPtr)
    (hnb300 : 300 ≤ nBitsP) (hNb_le_desc : nBitsP + numW ≤ descPtr)
    (hnao300 : 300 ≤ naoP)
    (hNao_le_desc : naoP + 2 * (mergeExtArcList
      (fun e : Fin numA => (cW.symm (π (sh.src (cA e)))).val)
      (fun e : Fin numA => (cW.symm (π (sh.dst (cA e)))).val) numA).length ≤ descPtr)
    (hAfter_w : descPtr + 7 * numW + ∑ wIdx : Fin numW,
      (3 * (children (cW wIdx)).length + ∑ i : Fin (children (cW wIdx)).length,
        3 * (S.outDeg ((children (cW wIdx))[i.val]'i.isLt).1 +
          S.inDeg ((children (cW wIdx))[i.val]'i.isLt).1)) < 2 ^ w)
    (h8_mem : ∀ a, 300 ≤ a → a < hpInit → w8 a = wm a)
    (h8_tau : ∀ k : Fin numW,
      w8 (tauPtr + k.val) = (flatStep_merge S π children hnd hcomp lib 2 hLibOK).τ (cW k))
    (h8_nb : ∀ k : Fin numW,
      w8 (nBitsP + k.val) = (S.merge π children hnd hcomp).nBits (cW k))
    (h8_am : ∀ e : Fin numA,
      (∀ h : π (sh.src (cA e)) ≠ π (sh.dst (cA e)),
        w8 (hpInit + e.val) = ((mergeExtArcEquiv cA cW π).symm ⟨cA e, h⟩).val) ∧
      (∀ h : π (sh.src (cA e)) = π (sh.dst (cA e)),
        w8 (hpInit + e.val) =
          mg2IntOff S π children hnd hcomp (π (sh.src (cA e))) (cA e) h rfl))
    (h8_nao : ∀ e' : Fin (mergeExtArcList
        (fun e : Fin numA => (cW.symm (π (sh.src (cA e)))).val)
        (fun e : Fin numA => (cW.symm (π (sh.dst (cA e)))).val) numA).length,
      let S' := S.merge π children hnd hcomp
      let cA' := mergeExtArcEquiv cA cW π
      (∃ (k0 : Fin numW) (j0 : Fin (S'.outDeg (cW k0))),
        (S'.outSlots (cW k0) j0).1 = cA' e' ∧ w8 (naoP + 2 * e'.val) = S'.outOff (cW k0) j0) ∧
      (∃ (k1 : Fin numW) (j1 : Fin (S'.inDeg (cW k1))),
        (S'.inSlots (cW k1) j1).1 = cA' e' ∧
          w8 (naoP + 2 * e'.val + 1) = S'.inOff (cW k1) j1))
    (h8_p2 : w8 dvP2 = numW) (h8_p1 : w8 dvP1 = descPtr)
    (h8_hp : w8 dvHeap = descPtr + 7 * numW) (h8_co2 : w8 dvCurOps2 = chHdrPtr)
    (h8_wd : w8 dvWorkD = nBitsP) (h8_we : w8 dvWorkE = naoP)
    (h8_wg : w8 dvWorkG = wm (oldFg + 2)) (h8_wf : w8 dvWorkF = wm (oldFg + 3))
    (h8_rk : w8 dvRoundK = piPtr) (h8_s0 : w8 dvS0Ptr = hpInit) (h8_s4 : w8 dvS4Ptr = tauPtr)
    (hrem : 126 + numW * mg2P2VCost maxChLen maxOldDeg w ≤ r8) :
    let St := flatStep_merge S π children hnd hcomp lib 2 hLibOK
    let hpAfterDesc := descPtr + 7 * numW + ∑ wIdx : Fin numW,
      (3 * (children (cW wIdx)).length + ∑ i : Fin (children (cW wIdx)).length,
        3 * (S.outDeg ((children (cW wIdx))[i.val]'i.isLt).1 +
          S.inDeg ((children (cW wIdx))[i.val]'i.isLt).1))
    ∃ w9 r9,
      evalMemStmt w R A u Dc (hForRange dvV dvVBnd (eC 0) (eV dvP2) mg2P2VBody)
        w8 om r8 = some (w9, om, r9) ∧
      r8 - (126 + numW * mg2P2VCost maxChLen maxOldDeg w) ≤ r9 ∧
      (∀ a, w9 a < 2 ^ w) ∧ w9 dvHeap = hpAfterDesc ∧
      StepDescMem w9 descPtr numW St cV cW hpLo hpAfterDesc ∧
      (∀ x, 32 ≤ x → x ∉ mg2P2VClobs → (x < descPtr ∨ hpAfterDesc ≤ x) → w9 x = w8 x) := by
  intro St hpAfterDesc
  obtain ⟨hw1, _, hw3, h300⟩ := mg2W9 hw
  have h1_w : 1 < 2 ^ w := lt_of_lt_of_le (by decide) h300
  have h2_w : 2 < 2 ^ w := lt_of_lt_of_le (by decide) h300
  have h3_w : 3 < 2 ^ w := lt_of_lt_of_le (by decide) h300
  let S' := S.merge π children hnd hcomp
  let hpDesc0 := descPtr + 7 * numW
  have hlo_le_init : hpLo ≤ hpInit := le_trans hLoMid hMidInit
  have hinit300 : 300 ≤ hpInit := le_trans h32_lo hlo_le_init
  have hinit_le_desc : hpInit ≤ descPtr := mg2LeOfAddLe hAm_le_desc
  have hdesc300 : 300 ≤ descPtr := le_trans hinit300 hinit_le_desc
  have hdesc_le_d0 : descPtr ≤ hpDesc0 := Nat.le_add_right _ _
  have hd0_300 : 300 ≤ hpDesc0 := le_trans hdesc300 hdesc_le_d0
  have hd0_w : hpDesc0 < 2 ^ w := mg2LtOfAddLt hAfter_w
  have hdesc_w : descPtr < 2 ^ w := lt_of_le_of_lt hdesc_le_d0 hd0_w
  have hinit_w : hpInit < 2 ^ w := lt_of_le_of_lt hinit_le_desc hdesc_w
  let descSz : Fin numW → ℕ := fun k =>
    3 * (children (cW k)).length + ∑ i : Fin (children (cW k)).length,
      3 * (S.outDeg ((children (cW k))[i.val]'i.isLt).1 +
        S.inDeg ((children (cW k))[i.val]'i.isLt).1)
  let InvD : ℕ → (ℕ → ℕ) → Prop := fun m wD =>
    m ≤ numW ∧ wD dvVBnd = numW ∧ wD dvV = numW - m ∧
    wD dvHeap = hpDesc0 + finPrefixTake descSz (numW - m) ∧
    (∀ k : Fin numW, k.val < numW - m →
      let wk := cW k
      let d := descPtr + 7 * k.val
      let ch := children wk
      wD d = S'.nBits wk ∧ wD (d + 1) = St.τ wk ∧ wD (d + 2) = 0 ∧
      wD (d + 4) = 0 ∧ wD (d + 5) = ch.length ∧
      (0 < ch.length → hpDesc0 ≤ wD (d + 6) ∧ wD (d + 6) + 3 * ch.length ≤ wD dvHeap ∧
        ∀ i : Fin ch.length,
          let c := wD (d + 6) + 3 * i.val
          let cp := St.copies wk i
          wD c = (cV.symm (ch[i.val]'i.isLt).1).val ∧
          (0 < cp.length → hpDesc0 ≤ wD (c + 1) ∧ wD (c + 1) + 3 * cp.length ≤ wD dvHeap ∧
            ∀ j : Fin cp.length,
              let r := cp[j.val]'j.isLt
              let p := wD (c + 1) + 3 * j.val
              wD p = r.1 ∧ wD (p + 1) = r.2.1 ∧ wD (p + 2) = r.2.2) ∧
          wD (c + 2) = cp.length)) ∧
    (∀ x, 32 ≤ x → x ∉ mg2P2VClobs → (x < descPtr ∨ wD dvHeap ≤ x) → wD x = w8 x)
  have hfrD : ∀ m wA wB, (∀ x, 32 ≤ x → wA x = wB x) → InvD m wA → InvD m wB := by
    intro m wA wB heq ⟨hm, hbv, hvv, hhp, hrows, hkd⟩
    have hhp_eq : wB dvHeap = wA dvHeap := (heq dvHeap (by decide)).symm
    refine ⟨hm, (heq _ (by decide)).symm.trans hbv, (heq _ (by decide)).symm.trans hvv,
      hhp_eq.trans hhp, fun k hk => ?_,
      fun x hx hn r1 => (heq x hx).symm.trans (hkd x hx hn (hhp_eq ▸ r1))⟩
    obtain ⟨d0, d1, d2, d4, d5, d6⟩ := hrows k hk
    have hd : ∀ t, wB (descPtr + 7 * k.val + t) = wA (descPtr + 7 * k.val + t) := fun t =>
      (heq _ (mg2Ge32 (mg2GeAdd2 hdesc300 _ t))).symm
    dsimp only
    rw [hd 6, hhp_eq]
    refine ⟨(hd 0).trans d0, (hd 1).trans d1, (hd 2).trans d2, (hd 4).trans d4, (hd 5).trans d5,
      fun hch => ?_⟩
    obtain ⟨a0, a1, ai⟩ := d6 hch
    have ha300 : 300 ≤ wA (descPtr + 7 * k.val + 6) := le_trans hd0_300 a0
    refine ⟨a0, a1, fun i => ?_⟩
    obtain ⟨c0, c1, c2⟩ := ai i
    have hc : ∀ t, wB (wA (descPtr + 7 * k.val + 6) + 3 * i.val + t) =
        wA (wA (descPtr + 7 * k.val + 6) + 3 * i.val + t) := fun t =>
      (heq _ (mg2Ge32 (mg2GeAdd2 ha300 _ t))).symm
    rw [hc 1]
    refine ⟨(hc 0).trans c0, fun hcp => ?_, (hc 2).trans c2⟩
    obtain ⟨p0, p1, p2⟩ := c1 hcp
    have hp300 : 300 ≤ wA (wA (descPtr + 7 * k.val + 6) + 3 * i.val + 1) := le_trans hd0_300 p0
    exact ⟨p0, p1, fun j =>
      ⟨(heq _ (mg2Ge32 (mg2GeAdd hp300 _))).symm.trans (p2 j).1,
        (heq _ (mg2Ge32 (mg2GeAdd2 hp300 _ 1))).symm.trans (p2 j).2.1,
        (heq _ (mg2Ge32 (mg2GeAdd2 hp300 _ 2))).symm.trans (p2 j).2.2⟩⟩
  have hinitD : ∀ wA, (∀ x, 32 ≤ x → wA x =
      Function.update (Function.update w8 dvV 0) dvVBnd numW x) → InvD numW wA := by
    intro wA hA
    refine ⟨le_rfl, ?_, ?_, ?_,
      fun _ hk => absurd hk (by rw [Nat.sub_self]; exact Nat.not_lt_zero _),
      fun x hx hn _ => ?_⟩
    · rw [hA _ (by decide), Function.update_self]
    · rw [hA _ (by decide), Function.update_of_ne (by decide), Function.update_self, Nat.sub_self]
    · rw [hA _ (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        h8_hp, Nat.sub_self, finPrefixTake_zero, Nat.add_zero]
    · rw [hA x hx, Function.update_of_ne (mg2NeOfNotMem (by decide) hn),
        Function.update_of_ne (mg2NeOfNotMem (by decide) hn)]
  have hloD : ∀ m wD, InvD m wD → wD dvVBnd = numW ∧ wD dvV = numW - m ∧
      (0 < m → wD dvV < numW) := fun _ _ ⟨hm, hbv, hvv, _⟩ =>
    ⟨hbv, hvv, fun h0 => hvv.symm ▸ mg2SubLt h0 hm⟩
  have hstepD : ∀ m wD oD rD, 0 < m → InvD m wD → (∀ a, wD a < 2 ^ w) →
      mg2P2VCost maxChLen maxOldDeg w - 174 ≤ rD → ∃ wD' oD' rD',
        evalMemStmt w R A u Dc mg2P2VBody wD oD rD = some (wD', oD', rD') ∧
        rD - (mg2P2VCost maxChLen maxOldDeg w - 174) ≤ rD' ∧
        wD' dvV = wD dvV ∧ wD' dvVBnd = wD dvVBnd ∧
        InvD (m - 1) (Function.update wD' dvV (wD dvV + 1)) := by
    intro m wD oD rD hm_pos ⟨hm_le, hbv, hvv, hhp, hrows, hkd⟩ hwD hrD
    let wIdx : Fin numW := ⟨numW - m, mg2SubLt hm_pos hm_le⟩
    let w' := cW wIdx
    let ch := children w'
    let chLen := ch.length
    let chP := wm (chHdrPtr + 2 * wIdx.val)
    let hpD := hpDesc0 + finPrefixTake descSz wIdx.val
    let cpPtr := hpD + 3 * chLen
    let hpEndD := hpD + descSz wIdx
    have hsub1 : numW - (m - 1) = wIdx.val + 1 := mg2SubPred hm_pos hm_le
    have hsuccD : finPrefixTake descSz (wIdx.val + 1) =
        finPrefixTake descSz wIdx.val + descSz wIdx := finPrefixTake_succ descSz wIdx.isLt
    have hcp_end : cpPtr + ∑ i : Fin chLen,
        3 * (S.outDeg (ch[i.val]'i.isLt).1 + S.inDeg (ch[i.val]'i.isLt).1) = hpEndD :=
      Nat.add_assoc _ _ _
    have hEndD_le : hpEndD ≤ hpAfterDesc := by
      dsimp only [hpEndD, hpD, hpAfterDesc]; rw [Nat.add_assoc]
      exact Nat.add_le_add_left (finPrefixTake_add_le descSz wIdx) hpDesc0
    have hEndD_w : hpEndD < 2 ^ w := lt_of_le_of_lt hEndD_le hAfter_w
    have hcp_le_end : cpPtr ≤ hpEndD := hcp_end ▸ Nat.le_add_right _ _
    have hd0_le_D : hpDesc0 ≤ hpD := Nat.le_add_right _ _
    have hdesc_le_D : descPtr ≤ hpD := le_trans hdesc_le_d0 hd0_le_D
    have hD300 : 300 ≤ hpD := le_trans hd0_300 hd0_le_D
    have hdw_le_d0 : descPtr + 7 * wIdx.val + 7 ≤ hpDesc0 := mg2StrideLe wIdx.isLt le_rfl
    have hw_half : wIdx.val < 2 ^ (w - 1) := lt_trans wIdx.isLt hNumW_half
    have hch_half : chLen < 2 ^ (w - 1) := lt_of_le_of_lt (hMaxCh w') hMaxCh_half
    have hD_reg : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ mg2P2VClobs → wD s = w8 s := fun s hs hn =>
      hkd s hs.1 hn (Or.inl (mg2Lt300 hs.2 hdesc300))
    have hD_lo : ∀ a, 300 ≤ a → a < descPtr → wD a = w8 a := fun a ha hlt =>
      hkd a (mg2Ge32 ha) (mg2NotMem300 mg2P2V_lt300 ha) (Or.inl hlt)
    have hch300 : 300 ≤ chHdrPtr := h32_ch (Nat.zero_lt_of_lt wIdx.isLt)
    have hch0_300 : 300 ≤ chHdrPtr + 2 * wIdx.val := mg2GeAdd hch300 _
    have hch1_300 : 300 ≤ chHdrPtr + 2 * wIdx.val + 1 := mg2GeAdd hch0_300 1
    have hch0_lt : chHdrPtr + 2 * wIdx.val < hpInit :=
      mg2StrideLt0 wIdx.isLt (by decide) hChHdrEnd
    have hch1_lt : chHdrPtr + 2 * wIdx.val + 1 < hpInit :=
      mg2StrideLt wIdx.isLt (by decide) hChHdrEnd
    obtain ⟨hch_len, hch_pos, hch_elem⟩ := hChHdr wIdx
    have hD_co2 := (hD_reg dvCurOps2 (by decide) (by decide)).trans h8_co2
    have hbud := mg2RemInit (mg2P2VSum chLen maxChLen maxOldDeg w (hMaxCh w')) hrD
    obtain ⟨u1, ru1, eu1, hru1, lu1, vu1, fu1⟩ :=
      mg2AssignLoadAddMul R A u Dc hw1 h300 dvTmp8 dvCurOps2 2 dvV (by decide) (by decide)
        oD rD hwD hD_co2 hvv h2_w hw_half (mg2Ge32 hch0_300) (lt_trans hch0_lt hinit_w)
        ((hD_lo _ hch0_300 (lt_of_lt_of_le hch0_lt hinit_le_desc)).trans
          (h8_mem _ hch0_300 hch0_lt)) (mg2HeadS hbud)
    have hbud := mg2TailS hbud hru1
    obtain ⟨u2, ru2, eu2, hru2, lu2, vu2, fu2⟩ :=
      mg2AssignLoadAddMulC R A u Dc hw1 h300 dvWorkH dvCurOps2 2 dvV 1 (by decide) (by decide)
        oD ru1 lu1 ((fu1 _ (by decide) (by decide)).trans hD_co2)
        ((fu1 _ (by decide) (by decide)).trans hvv) h2_w h1_w hw_half
        (mg2Ge32 hch1_300) (lt_trans hch1_lt hinit_w)
        ((mg2FrHeap fu1 (by decide) hch1_300).trans
          ((hD_lo _ hch1_300 (lt_of_lt_of_le hch1_lt hinit_le_desc)).trans
            ((h8_mem _ hch1_300 hch1_lt).trans hch_len))) (mg2HeadS hbud)
    have hbud := mg2TailS hbud hru2
    have h2_hp : u2 dvHeap = hpD :=
      (fu2 _ (by decide) (by decide)).trans ((fu1 _ (by decide) (by decide)).trans hhp)
    obtain ⟨u3, ru3, eu3, hru3, lu3, vu3, fu3⟩ :=
      mg2AssignV R A u Dc hw1 h300 dvChArrPtr dvHeap (by decide) oD ru2 lu2 h2_hp (mg2HeadS hbud)
    have hbud := mg2TailS hbud hru3
    obtain ⟨u4, ru4, eu4, hru4, lu4, vu4, fu4⟩ :=
      mg2AssignAddMul R A u Dc hw1 h300 dvHeap dvHeap 3 dvWorkH (by decide) (by decide)
        oD ru3 lu3 ((fu3 _ (by decide) (by decide)).trans h2_hp)
        ((fu3 _ (by decide) (by decide)).trans vu2) h3_w hch_half
        (lt_of_le_of_lt hcp_le_end hEndD_w) (mg2HeadS hbud)
    have hbud := mg2TailS hbud hru4
    have f04 : ∀ a, 32 ≤ a → a ∉ [dvTmp8, dvWorkH, dvChArrPtr, dvHeap] → u4 a = wD a :=
      fun a ha hn => (fu4 a ha (mg2NeOfNotMem (by decide) hn)).trans
        ((fu3 a ha (mg2NeOfNotMem (by decide) hn)).trans
          ((fu2 a ha (mg2NeOfNotMem (by decide) hn)).trans
            (fu1 a ha (mg2NeOfNotMem (by decide) hn))))
    have hnb_300 : 300 ≤ nBitsP + wIdx.val := mg2GeAdd hnb300 _
    have hnb_lt : nBitsP + wIdx.val < descPtr := mg2AddLtOfLe hNb_le_desc wIdx.isLt
    obtain ⟨u5, ru5, eu5, hru5, lu5, vu5, fu5⟩ :=
      mg2AssignLoadAddV R A u Dc hw1 h300 dvAux2 dvWorkD dvV (by decide) (by decide)
        oD ru4 lu4 ((f04 _ (by decide) (by decide)).trans
          ((hD_reg _ (by decide) (by decide)).trans h8_wd))
        ((f04 _ (by decide) (by decide)).trans hvv) (mg2Ge32 hnb_300) (lt_trans hnb_lt hdesc_w)
        ((f04 _ (mg2Ge32 hnb_300) (mg2NotMem300 (by decide) hnb_300)).trans
          ((hD_lo _ hnb_300 hnb_lt).trans (h8_nb wIdx))) (mg2HeadS hbud)
    have hbud := mg2TailS hbud hru5
    have f05 : ∀ a, 32 ≤ a → a ∉ [dvTmp8, dvWorkH, dvChArrPtr, dvHeap, dvAux2] → u5 a = wD a :=
      fun a ha hn => (fu5 a ha (mg2NeOfNotMem (by decide) hn)).trans
        (f04 a ha (mg2SubMem (by decide) hn))
    have h5_lo : ∀ a, 300 ≤ a → a < descPtr → u5 a = w8 a := fun a ha hlt =>
      (f05 a (mg2Ge32 ha) (mg2NotMem300 (by decide) ha)).trans (hD_lo a ha hlt)
    have h5_reg : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ mg2P2VClobs → u5 s = w8 s := fun s hs hn =>
      (f05 s hs.1 (mg2SubMem (by decide) hn)).trans (hD_reg s hs hn)
    have h5_t8 : u5 dvTmp8 = chP :=
      (fu5 _ (by decide) (by decide)).trans ((fu4 _ (by decide) (by decide)).trans
        ((fu3 _ (by decide) (by decide)).trans ((fu2 _ (by decide) (by decide)).trans vu1)))
    have h5_wh : u5 dvWorkH = chLen :=
      (fu5 _ (by decide) (by decide)).trans ((fu4 _ (by decide) (by decide)).trans
        ((fu3 _ (by decide) (by decide)).trans vu2))
    have h5_ca : u5 dvChArrPtr = hpD :=
      (fu5 _ (by decide) (by decide)).trans ((fu4 _ (by decide) (by decide)).trans vu3)
    have h5_hp : u5 dvHeap = cpPtr := (fu5 _ (by decide) (by decide)).trans vu4
    obtain ⟨u6, ru6, eu6, hru6, lu6, u6_hp, u6_rows, fu6⟩ :=
      mg2P2ILoop R A u Dc hw S π children hnd hcomp lib hLibOK cV cA cW w' oD ru5 lu5
        oldFg piPtr chP hpLo mid1 hpInit naoP hpD maxOldDeg
        h32_lo hLoMid hMidInit h32_pi hPiEnd hFG hPi hch_pos hch_elem hMaxOld
        hch_half hMaxOld_half hNumV_half hNumA_half hNumA'_half (hNTau_w w')
        (le_trans hAm_le_desc hdesc_le_D) hnao300 (le_trans hNao_le_desc hdesc_le_D)
        (lt_of_eq_of_lt hcp_end hEndD_w)
        (fun a ha hl => (h5_lo a ha (lt_of_lt_of_le hl hinit_le_desc)).trans (h8_mem a ha hl))
        (fun e => by
          rw [h5_lo _ (mg2GeAdd hinit300 _) (mg2AddLtOfLe hAm_le_desc e.isLt)]
          exact h8_am e)
        (fun e' => by
          rw [h5_lo _ (mg2GeAdd hnao300 _) (mg2StrideLt0 e'.isLt (by decide) hNao_le_desc),
            h5_lo _ (mg2GeAdd2 hnao300 _ 1) (mg2StrideLt e'.isLt (by decide) hNao_le_desc)]
          exact h8_nao e')
        h5_t8 h5_wh h5_ca h5_hp vu5
        ((h5_reg _ (by decide) (by decide)).trans h8_wg)
        ((h5_reg _ (by decide) (by decide)).trans h8_wf)
        ((h5_reg _ (by decide) (by decide)).trans h8_rk)
        ((h5_reg _ (by decide) (by decide)).trans h8_s0)
        ((h5_reg _ (by decide) (by decide)).trans h8_we) (mg2HeadS hbud)
    have hbud := mg2TailS hbud hru6
    have h6_hp : u6 dvHeap = hpEndD := u6_hp.trans hcp_end
    have f56 : ∀ a, 32 ≤ a → a ∉ mg2P2IClobs → (a < hpD ∨ hpEndD ≤ a) → u6 a = u5 a :=
      fun a ha hn r1 => fu6 a ha hn (mg2RgWiden le_rfl hcp_end.le r1)
    have h6_reg : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ mg2P2IClobs → u6 s = u5 s :=
      fun s hs hn => f56 s hs.1 hn (Or.inl (mg2Lt300 hs.2 hD300))
    have htau_lt : tauPtr + wIdx.val < descPtr := mg2AddLtOfLe hTau_le_desc wIdx.isLt
    have h6_tau : u6 (tauPtr + wIdx.val) = St.τ w' :=
      (f56 _ (mg2Ge32 (mg2GeAdd htau300 _)) (mg2NotMem300 mg2P2I_lt300 (mg2GeAdd htau300 _))
        (Or.inl (lt_of_lt_of_le htau_lt hdesc_le_D))).trans
        ((h5_lo _ (mg2GeAdd htau300 _) htau_lt).trans (h8_tau wIdx))
    obtain ⟨u7, ru7, eu7, hru7, u7_0, u7_1, u7_2, u7_4, u7_5, u7_6, fu7⟩ :=
      mg2Write7Desc R A u Dc hw3 h300 oD ru6 lu6 hdesc300 htau300 hw_half htau_lt
        (lt_trans (mg2AddLtOfLe hdw_le_d0 (by decide)) hd0_w)
        ((h6_reg _ (by decide) (by decide)).trans ((h5_reg _ (by decide) (by decide)).trans h8_p1))
        ((h6_reg _ (by decide) (by decide)).trans ((f05 _ (by decide) (by decide)).trans hvv))
        ((h6_reg _ (by decide) (by decide)).trans vu5)
        ((h6_reg _ (by decide) (by decide)).trans ((h5_reg _ (by decide) (by decide)).trans h8_s4))
        h6_tau ((h6_reg _ (by decide) (by decide)).trans h5_wh)
        ((h6_reg _ (by decide) (by decide)).trans h5_ca) (mg2HeadL hbud)
    have f07 : ∀ a, 32 ≤ a → a ∉ mg2P2VBodyClobs →
        (a < descPtr + 7 * wIdx.val ∨ descPtr + 7 * wIdx.val + 7 ≤ a) →
        (a < hpD ∨ hpEndD ≤ a) → u7 a = wD a := fun a ha hn rd rhp =>
      (fu7 a ha (mg2NeOfNotMem (by decide) hn) rd).trans
        ((f56 a ha (mg2SubMem (by decide) hn) rhp).trans
          (f05 a ha (mg2SubMem (by decide) hn)))
    have h7_v : u7 dvV = wD dvV :=
      f07 _ (by decide) (by decide) (Or.inl (mg2Lt300 (by decide) (mg2GeAdd hdesc300 _)))
        (Or.inl (mg2Lt300 (by decide) hD300))
    have h7_vb : u7 dvVBnd = wD dvVBnd :=
      f07 _ (by decide) (by decide) (Or.inl (mg2Lt300 (by decide) (mg2GeAdd hdesc300 _)))
        (Or.inl (mg2Lt300 (by decide) hD300))
    have h7_hp : u7 dvHeap = hpEndD :=
      (fu7 dvHeap (by decide) (by decide)
        (Or.inl (mg2Lt300 (by decide) (mg2GeAdd hdesc300 _)))).trans h6_hp
    have hev_body : evalMemStmt w R A u Dc mg2P2VBody wD oD rD = some (u7, oD, ru7) :=
      hMemStmt_seq_eq hw1 hwD eu1 (hMemStmt_seq_eq hw1 lu1 eu2 (hMemStmt_seq_eq hw1 lu2 eu3
        (hMemStmt_seq_eq hw1 lu3 eu4 (hMemStmt_seq_eq hw1 lu4 eu5
          (hMemStmt_seq_eq hw1 lu5 eu6 eu7)))))
    refine ⟨u7, oD, ru7, hev_body, mg2TailL hbud hru7, h7_v, h7_vb,
      mg2SubPredLe hm_le, ?_, ?_, ?_, fun k hk => ?_, fun x hx hn r1 => ?_⟩
    · rw [Function.update_of_ne (by decide), h7_vb, hbv]
    · rw [Function.update_self, hvv, hsub1]
    · rw [Function.update_of_ne (by decide), h7_hp, hsub1, hsuccD]
      exact Nat.add_assoc _ _ _
    · rw [hsub1] at hk
      dsimp only
      rw [mg2UpdHi (by decide) (mg2GeAdd hdesc300 _),
        mg2UpdHi (by decide) (mg2GeAdd2 hdesc300 _ 1),
        mg2UpdHi (by decide) (mg2GeAdd2 hdesc300 _ 2),
        mg2UpdHi (by decide) (mg2GeAdd2 hdesc300 _ 4),
        mg2UpdHi (by decide) (mg2GeAdd2 hdesc300 _ 5),
        mg2UpdHi (by decide) (mg2GeAdd2 hdesc300 _ 6),
        Function.update_of_ne (by decide), h7_hp]
      by_cases hlt : k.val < wIdx.val
      · obtain ⟨d0, d1, d2, d4, d5, d6⟩ := hrows k hlt
        have hkd' : ∀ t, t < 7 → u7 (descPtr + 7 * k.val + t) = wD (descPtr + 7 * k.val + t) :=
          fun t ht =>
            have hp : descPtr + 7 * k.val + t < descPtr + 7 * wIdx.val := mg2StridePrev hlt ht
            f07 _ (mg2Ge32 (mg2GeAdd2 hdesc300 _ t))
              (mg2NotMem300 mg2P2VBody_lt300 (mg2GeAdd2 hdesc300 _ t)) (Or.inl hp)
              (Or.inl (lt_of_lt_of_le hp (le_trans (mg2LeOfAddLe hdw_le_d0) hd0_le_D)))
        have h7_old : ∀ a, hpDesc0 ≤ a → a < hpD →
            Function.update u7 dvV (wD dvV + 1) a = wD a := fun a ha hl => by
          have ha300 : 300 ≤ a := le_trans hd0_300 ha
          rw [mg2UpdHi (by decide) ha300]
          exact f07 a (mg2Ge32 ha300) (mg2NotMem300 mg2P2VBody_lt300 ha300)
            (Or.inr (le_trans hdw_le_d0 ha)) (Or.inl hl)
        rw [hkd' 6 (by decide)]
        refine ⟨(hkd' 0 (by decide)).trans d0, (hkd' 1 (by decide)).trans d1,
          (hkd' 2 (by decide)).trans d2, (hkd' 4 (by decide)).trans d4,
          (hkd' 5 (by decide)).trans d5, fun hch => ?_⟩
        obtain ⟨a0, a1, ai⟩ := d6 hch
        have a1' : wD (descPtr + 7 * k.val + 6) + 3 * (children (cW k)).length ≤ hpD :=
          a1.trans_eq hhp
        refine ⟨a0, le_trans a1' (Nat.le_add_right _ _), fun i => ?_⟩
        obtain ⟨c0, c1, c2⟩ := ai i
        have hkc : ∀ t, t < 3 →
            Function.update u7 dvV (wD dvV + 1) (wD (descPtr + 7 * k.val + 6) + 3 * i.val + t) =
              wD (wD (descPtr + 7 * k.val + 6) + 3 * i.val + t) := fun t ht =>
          h7_old _ (mg2GeAdd2 a0 _ t) (mg2StrideLt i.isLt ht a1')
        rw [hkc 1 (by decide)]
        refine ⟨(hkc 0 (by decide)).trans c0, fun hcp => ?_, (hkc 2 (by decide)).trans c2⟩
        obtain ⟨p0, p1, p2⟩ := c1 hcp
        have p1' : wD (wD (descPtr + 7 * k.val + 6) + 3 * i.val + 1) +
            3 * (St.copies (cW k) i).length ≤ hpD := p1.trans_eq hhp
        refine ⟨p0, le_trans p1' (Nat.le_add_right _ _), fun j => ?_⟩
        have hkp : ∀ t, t < 3 →
            Function.update u7 dvV (wD dvV + 1)
              (wD (wD (descPtr + 7 * k.val + 6) + 3 * i.val + 1) + 3 * j.val + t) =
              wD (wD (wD (descPtr + 7 * k.val + 6) + 3 * i.val + 1) + 3 * j.val + t) := fun t ht =>
          h7_old _ (mg2GeAdd2 p0 _ t) (mg2StrideLt j.isLt ht p1')
        exact ⟨(hkp 0 (by decide)).trans (p2 j).1, (hkp 1 (by decide)).trans (p2 j).2.1,
          (hkp 2 (by decide)).trans (p2 j).2.2⟩
      · have heqk : k = wIdx := Fin.ext (mg2EqOfLtSucc hk hlt)
        subst heqk
        have h7_6 : ∀ a, hpD ≤ a → Function.update u7 dvV (wD dvV + 1) a = u6 a := fun a ha => by
          have ha300 : 300 ≤ a := le_trans hD300 ha
          rw [mg2UpdHi (by decide) ha300]
          exact fu7 a (mg2Ge32 ha300) (mg2Ne300' (by decide) ha300)
            (Or.inr (le_trans hdw_le_d0 (le_trans hd0_le_D ha)))
        rw [u7_6]
        refine ⟨u7_0, u7_1, u7_2, u7_4, u7_5, fun _ => ⟨hd0_le_D, hcp_le_end, fun i => ?_⟩⟩
        obtain ⟨c0, c1, c2⟩ := u6_rows i
        rw [h7_6 _ (mg2GeAdd2 le_rfl _ 1)]
        refine ⟨(h7_6 _ (mg2GeAdd le_rfl _)).trans c0, fun hcp => ?_,
          (h7_6 _ (mg2GeAdd2 le_rfl _ 2)).trans c2⟩
        obtain ⟨p0, p1, p2⟩ := c1 hcp
        have hp_D : hpD ≤ u6 (hpD + 3 * i.val + 1) := le_trans (Nat.le_add_right _ _) p0
        exact ⟨le_trans hd0_le_D hp_D, p1.trans_eq hcp_end, fun j =>
          ⟨(h7_6 _ (mg2GeAdd hp_D _)).trans (p2 j).1,
            (h7_6 _ (mg2GeAdd2 hp_D _ 1)).trans (p2 j).2.1,
            (h7_6 _ (mg2GeAdd2 hp_D _ 2)).trans (p2 j).2.2⟩⟩
    · rw [Function.update_of_ne (mg2NeOfNotMem (by decide) hn)]
      rw [Function.update_of_ne (by decide), h7_hp] at r1
      exact (f07 x hx (mg2SubMem (by decide) hn)
        (mg2RgWiden (Nat.le_add_right _ _)
          (le_trans hdw_le_d0 (le_trans hd0_le_D (Nat.le_add_right _ _))) r1)
        (mg2RgWiden hdesc_le_D le_rfl r1)).trans
        (hkd x hx hn (mg2RgWiden le_rfl (hhp.le.trans (Nat.le_add_right _ _)) r1))
  obtain ⟨w9, r9, ev9, hr9, l9, hI0⟩ :=
    mg2For0V R A u Dc hw1 h300 dvV dvVBnd dvP2 (by decide) (by decide) (by decide)
      (by decide) (by decide) mg2P2VBody mg2P2VBody_nso (mg2P2VCost maxChLen maxOldDeg w)
      (mg2P2VGe174 maxChLen maxOldDeg w) om r8 numW hw8 h8_p2
      (mg2HalfLt hw1 hNumW_half) InvD hfrD hinitD hloD hstepD hrem
  rcases hI0 with ⟨_, _, _, w9_hp, w9_rows, w9_fr⟩
  rw [Nat.sub_zero, finPrefixTake_full] at w9_hp
  have hlo_le_d0 : hpLo ≤ hpDesc0 := le_trans hlo_le_init (le_trans hinit_le_desc hdesc_le_d0)
  refine ⟨w9, r9, ev9, hr9, l9, w9_hp, fun k => ?_,
    fun x hx hn r1 => w9_fr x hx hn (w9_hp.symm ▸ r1)⟩
  obtain ⟨d0, d1, d2, d4, d5, d6⟩ := w9_rows k (by rw [Nat.sub_zero]; exact k.isLt)
  refine ⟨d0, d1, d2, fun h0 => absurd h0 (Nat.not_lt_zero 0), d4, d5, fun hch => ?_⟩
  obtain ⟨a0, a1, ai⟩ := d6 hch
  exact ⟨le_trans hlo_le_d0 a0, a1.trans_eq w9_hp, fun i =>
    let ⟨c0, c1, c2⟩ := ai i
    ⟨c0, fun hcp => let ⟨p0, p1, p2⟩ := c1 hcp; ⟨le_trans hlo_le_d0 p0, p1.trans_eq w9_hp, p2⟩, c2⟩⟩

/-! ##### Main `hBuildMerge` correctness theorem -/

lemma evalMemStmt_hBuildMerge {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {sh : FGShape} {P' : Type} [Fintype P'] [DecidableEq P']
    (S : CanonSlots sh) (π : sh.Pos → P')
    (children : ∀ w', List {v : sh.Pos // π v = w'})
    (hnd : ∀ w', (children w').Nodup) (hcomp : ∀ w' v, v ∈ children w')
    {lib : List TermCircuit} (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    {F : sh.Factors} (Cf : CanonSymFactors S F lib)
    {numV numA numW : ℕ} (cV : Fin numV ≃ sh.Pos) (cA : Fin numA ≃ sh.Arc)
    (cW : Fin numW ≃ P')
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (oldFg opsPtr piPtr chHdrPtr hpLo mid1 hpInit maxChLen maxOldDeg maxNewDeg maxArgs : ℕ)
    (hArgsC : ∀ v, ∀ op ∈ (Cf.p v).ops, op.argsLen ≤ maxArgs)
    (hArgs_half : maxArgs < 2 ^ (w - 1))
    (h32_lo : 300 ≤ hpLo) (hLoMid : hpLo ≤ mid1) (hMidInit : mid1 ≤ hpInit)
    (h32_ops : 300 ≤ opsPtr) (hOpsEnd : opsPtr + 4 * numV ≤ mid1)
    (h32_pi : 0 < numV → 300 ≤ piPtr) (hPiEnd : piPtr + numV ≤ hpInit)
    (h32_ch : 0 < numW → 300 ≤ chHdrPtr) (hChHdrEnd : chHdrPtr + 2 * numW ≤ hpInit)
    (hFG : FGMem wm oldFg S cV cA hpLo mid1)
    (hOpsArr : OpsArrMem wm opsPtr numV cV Cf hpLo mid1)
    (hPi : ∀ vIdx : Fin numV, wm (piPtr + vIdx.val) = (cW.symm (π (cV vIdx))).val)
    (hChHdr : ∀ wIdx : Fin numW, let ch := children (cW wIdx)
      let chP := wm (chHdrPtr + 2 * wIdx.val)
      wm (chHdrPtr + 2 * wIdx.val + 1) = ch.length ∧
      (0 < ch.length → 300 ≤ chP ∧ chP + ch.length ≤ hpInit) ∧
      ∀ i : Fin ch.length, wm (chP + i.val) = (cV.symm (ch[i.val]'i.isLt).1).val)
    (hMaxCh : ∀ w', (children w').length ≤ maxChLen)
    (hMaxOld : ∀ v, S.outDeg v ≤ maxOldDeg ∧ S.inDeg v ≤ maxOldDeg)
    (hMaxNew : ∀ w', (S.merge π children hnd hcomp).outDeg w' ≤ maxNewDeg ∧
      (S.merge π children hnd hcomp).inDeg w' ≤ maxNewDeg)
    (hMaxCh_half : maxChLen < 2 ^ (w - 1)) (hMaxOld_half : maxOldDeg < 2 ^ (w - 1))
    (hMaxNew_half : maxNewDeg < 2 ^ (w - 1))
    (hNumV_half : numV < 2 ^ (w - 1)) (hNumA_half : numA < 2 ^ (w - 1))
    (hNumW_half : numW < 2 ^ (w - 1))
    (h3NumA'_half : 3 * (mergeExtArcList
      (fun e : Fin numA => (cW.symm (π (sh.src (cA e)))).val)
      (fun e : Fin numA => (cW.symm (π (sh.dst (cA e)))).val) numA).length < 2 ^ (w - 1))
    (hNTau_w : ∀ w', (S.merge π children hnd hcomp).nBits w' +
      (flatStep_merge S π children hnd hcomp lib 2 hLibOK).τ w' < 2 ^ w)
    (hWires : ∀ w',
      ((applyFlatStep (flatStep_merge S π children hnd hcomp lib 2 hLibOK)
        heqLib hLibOK Cf).p w').numIn +
      ((applyFlatStep (flatStep_merge S π children hnd hcomp lib 2 hLibOK)
        heqLib hLibOK Cf).p w').numHid < 2 ^ w)
    (hHpEnd :
      let S' := S.merge π children hnd hcomp
      let St := flatStep_merge S π children hnd hcomp lib 2 hLibOK
      let Cnext := applyFlatStep St heqLib hLibOK Cf
      let numA' := (mergeExtArcList
        (fun e : Fin numA => (cW.symm (π (sh.src (cA e)))).val)
        (fun e : Fin numA => (cW.symm (π (sh.dst (cA e)))).val) numA).length
      hpInit + (numA + 3 * numA' + 5 * numW +
        ∑ wIdx : Fin numW, (S'.outDeg (cW wIdx) + S'.inDeg (cW wIdx))) +
        (4 + 5 * numW + 3 * numA' + numW + 2 * numA' +
          ∑ k : Fin numW, 2 * (S'.outDeg (cW k) + S'.inDeg (cW k))) +
        (7 * numW + ∑ wIdx : Fin numW,
          (3 * (children (cW wIdx)).length + ∑ i : Fin (children (cW wIdx)).length,
            3 * (S.outDeg ((children (cW wIdx))[i.val]'i.isLt).1 +
              S.inDeg ((children (cW wIdx))[i.val]'i.isLt).1))) +
        (4 * numW + ∑ wIdx : Fin numW,
          (7 * (Cnext.p (cW wIdx)).ops.length +
            2 * ((Cnext.p (cW wIdx)).ops.map (·.argsLen)).sum)) < 2 ^ w)
    (hFg : wm dvCurFg = oldFg) (hOps : wm dvCurOpsPtr = opsPtr) (hP2 : wm dvP2 = numW)
    (hWA : wm dvWorkA = piPtr) (hWB : wm dvWorkB = chHdrPtr)
    (hWD : wm dvWorkD = hpLo) (hHp : wm dvHeap = hpInit)
    {rem : ℕ}
    (hrem :
      let St := flatStep_merge S π children hnd hcomp lib 2 hLibOK
      let Cnext := applyFlatStep St heqLib hLibOK Cf
      let numA' := (mergeExtArcList
        (fun e : Fin numA => (cW.symm (π (sh.src (cA e)))).val)
        (fun e : Fin numA => (cW.symm (π (sh.dst (cA e)))).val) numA).length
      buildMergeCost numA numA' numW maxChLen maxOldDeg maxNewDeg
        (∑ wIdx : Fin numW, (children (cW wIdx)).length)
        (∑ wIdx : Fin numW, (Cnext.p (cW wIdx)).ops.length) maxArgs w ≤ rem) :
    let S' := S.merge π children hnd hcomp
    let St := flatStep_merge S π children hnd hcomp lib 2 hLibOK
    let Cnext := applyFlatStep St heqLib hLibOK Cf
    let cA' := mergeExtArcEquiv cA cW π
    let numA' := (mergeExtArcList
      (fun e : Fin numA => (cW.symm (π (sh.src (cA e)))).val)
      (fun e : Fin numA => (cW.symm (π (sh.dst (cA e)))).val) numA).length
    ∃ wm' rem',
      evalMemStmt w R A u Dc hBuildMerge wm om rem = some (wm', om, rem') ∧
      rem - buildMergeCost numA numA' numW maxChLen maxOldDeg maxNewDeg
        (∑ wIdx : Fin numW, (children (cW wIdx)).length)
        (∑ wIdx : Fin numW, (Cnext.p (cW wIdx)).ops.length) maxArgs w ≤ rem' ∧
      FGMem wm' (wm' dvCurFg) S' cW cA' hpLo (wm' dvHeap) ∧
      300 ≤ wm' dvCurOpsPtr ∧ wm' dvCurOpsPtr + 4 * numW ≤ wm' dvHeap ∧
      OpsArrMem wm' (wm' dvCurOpsPtr) numW cW Cnext (wm' dvCurOpsPtr + 4 * numW) (wm' dvHeap) ∧
      hpInit ≤ wm' dvHeap ∧
      wm' dvHeap ≤
        hpInit + (numA + 3 * numA' + 5 * numW +
          ∑ wIdx : Fin numW, (S'.outDeg (cW wIdx) + S'.inDeg (cW wIdx))) +
          (4 + 5 * numW + 3 * numA' + numW + 2 * numA' +
            ∑ k : Fin numW, 2 * (S'.outDeg (cW k) + S'.inDeg (cW k))) +
          (7 * numW + ∑ wIdx : Fin numW,
            (3 * (children (cW wIdx)).length + ∑ i : Fin (children (cW wIdx)).length,
              3 * (S.outDeg ((children (cW wIdx))[i.val]'i.isLt).1 +
                S.inDeg ((children (cW wIdx))[i.val]'i.isLt).1))) +
          (4 * numW + ∑ wIdx : Fin numW,
            (7 * (Cnext.p (cW wIdx)).ops.length +
              2 * ((Cnext.p (cW wIdx)).ops.map (·.argsLen)).sum)) ∧
      wm' dvWorkD = hpLo ∧
      (∀ x, 32 ≤ x → x ∉ buildMergeClobs →
        (x < hpInit ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro S' St Cnext cA' numA'
  obtain ⟨hw1, _, _, h300⟩ := mg2W9 hw
  have h2_w : 2 < 2 ^ w := lt_of_lt_of_le (by decide) h300
  have hNumA'_half : numA' < 2 ^ (w - 1) := mg2LtOf3Mul h3NumA'_half
  let s1 := ∑ wIdx : Fin numW, (S'.outDeg (cW wIdx) + S'.inDeg (cW wIdx))
  let s2 := ∑ k : Fin numW, 2 * (S'.outDeg (cW k) + S'.inDeg (cW k))
  let s3 := ∑ wIdx : Fin numW,
    (3 * (children (cW wIdx)).length + ∑ i : Fin (children (cW wIdx)).length,
      3 * (S.outDeg ((children (cW wIdx))[i.val]'i.isLt).1 +
        S.inDeg ((children (cW wIdx))[i.val]'i.isLt).1))
  let s4 := ∑ wIdx : Fin numW,
    (7 * (Cnext.p (cW wIdx)).ops.length +
      2 * ((Cnext.p (cW wIdx)).ops.map (·.argsLen)).sum)
  let b1 := hpInit + (numA + 3 * numA' + 5 * numW + s1)
  let b2 := b1 + (4 + 5 * numW + 3 * numA' + numW + 2 * numA' + s2)
  let b3 := b2 + (7 * numW + s3)
  let b4 := b3 + (4 * numW + s4)
  have hb4_w : b4 < 2 ^ w := hHpEnd
  have hb3_w : b3 < 2 ^ w := mg2LtOfAddLt hb4_w
  have hb2_w : b2 < 2 ^ w := mg2LtOfAddLt hb3_w
  have hb1_w : b1 < 2 ^ w := mg2LtOfAddLt hb2_w
  let arcInPtr := hpInit + numA
  let outHdrPtr := arcInPtr + 3 * numA'
  let inHdrPtr := outHdrPtr + 2 * numW
  let tauPtr := inHdrPtr + 2 * numW
  let hpF0 := tauPtr + numW
  let hpFG := hpF0 + s1
  have hhpFG_eq : hpFG = b1 := mg2HpFGEq hpInit numA numA' numW s1
  have hHpP1_w : hpInit + numA + 3 * numA' + 5 * numW + s1 < 2 ^ w := by
    rw [mg2HpP1Eq]; exact hb1_w
  have hlo_le_init : hpLo ≤ hpInit := le_trans hLoMid hMidInit
  have hinit300 : 300 ≤ hpInit := le_trans h32_lo hlo_le_init
  have hinit_le_ai : hpInit ≤ arcInPtr := Nat.le_add_right _ _
  have hai_le_oh : arcInPtr ≤ outHdrPtr := Nat.le_add_right _ _
  have hoh_le_ih : outHdrPtr ≤ inHdrPtr := Nat.le_add_right _ _
  have hih_le_tau : inHdrPtr ≤ tauPtr := Nat.le_add_right _ _
  have htau_le_f0 : tauPtr ≤ hpF0 := Nat.le_add_right _ _
  have hf0_le_fg : hpF0 ≤ hpFG := Nat.le_add_right _ _
  have htau_le_fg : tauPtr ≤ hpFG := le_trans htau_le_f0 hf0_le_fg
  have hih_le_fg : inHdrPtr ≤ hpFG := le_trans hih_le_tau htau_le_fg
  have hoh_le_fg : outHdrPtr ≤ hpFG := le_trans hoh_le_ih hih_le_fg
  have hai_le_fg : arcInPtr ≤ hpFG := le_trans hai_le_oh hoh_le_fg
  have hinit_le_fg : hpInit ≤ hpFG := le_trans hinit_le_ai hai_le_fg
  have hai300 : 300 ≤ arcInPtr := le_trans hinit300 hinit_le_ai
  have hoh300 : 300 ≤ outHdrPtr := le_trans hai300 hai_le_oh
  have hih300 : 300 ≤ inHdrPtr := le_trans hoh300 hoh_le_ih
  have htau300 : 300 ≤ tauPtr := le_trans hih300 hih_le_tau
  have hf0_300 : 300 ≤ hpF0 := le_trans htau300 htau_le_f0
  have hfg_300 : 300 ≤ hpFG := le_trans hf0_300 hf0_le_fg
  have hFG' := hFG
  rcases hFG' with ⟨_, _, hfg_lo, hfg_vt, hfg_at, hfg_hi, _, _⟩
  have holdFg300 : 300 ≤ oldFg := le_trans h32_lo hfg_lo
  have holdFg4_le : oldFg + 4 ≤ hpInit :=
    le_trans hfg_vt (le_trans (mg2LeOfAddLe hfg_at) (le_trans (mg2LeOfAddLe hfg_hi) hMidInit))
  have holdFg3_lt : oldFg + 3 < hpInit := mg2AddLtOfLe holdFg4_le (by decide)
  have holdFg2_lt : oldFg + 2 < hpInit := mg2AddLtOfLe holdFg4_le (by decide)
  have hinit_w : hpInit < 2 ^ w := mg2LtOfAddLt hb1_w
  let sumCh := ∑ wIdx : Fin numW, (children (cW wIdx)).length
  let sumNextOps := ∑ wIdx : Fin numW, (Cnext.p (cW wIdx)).ops.length
  have hbud := mg2RemInit
    (mg2P2TotalSum numA numA' numW maxChLen maxOldDeg maxNewDeg sumCh sumNextOps maxArgs w) hrem
  obtain ⟨wP1, rP1, evP1, hrP1, p1_s0, p1_s1, p1_s2, p1_s3, p1_s4, p1_hp, p1_td, p1_p2,
      p1_sm, p1_sn, p1_rk, p1_co2, p1_dp, p1_ai, p1_hdrs, p1_am, fP1⟩ :=
    evalMemStmt_hBuildMergePass1 (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem)
      hw S π children hnd hcomp lib hLibOK cV cA cW hwm
      oldFg opsPtr piPtr chHdrPtr hpLo mid1 hpInit maxChLen maxOldDeg
      h32_lo hLoMid hMidInit h32_pi hPiEnd h32_ch hChHdrEnd hFG hPi hChHdr
      hMaxCh hMaxOld hMaxCh_half hMaxOld_half hNumV_half hNumA_half hNumW_half hNumA'_half
      hNTau_w hHpP1_w hFg hOps hP2 hWA hWB hWD hHp (mg2HeadS hbud)
  have hbud := mg2TailS hbud hrP1
  have lP1 := (evalMemStmt_props w R A u Dc hw1 rem _ wm om wP1 om rP1 evP1 hwm).2
  obtain ⟨w3, r3, ev3, hr3, l3, w3_wa, w3_wb, w3_wc, f3⟩ :=
    mg2P2Pre3 R A u Dc hw1 h300 om rP1 lP1 p1_s2 p1_s3 p1_s1 (mg2HeadS hbud)
  have hbud := mg2TailS hbud hr3
  have h3H : ∀ a, 300 ≤ a → w3 a = wP1 a := fun a ha =>
    f3 a (mg2Ge32 ha) (mg2NotMem300 (by decide) ha)
  have hfg_sz_eq : hpFG + 4 + 5 * numW + 3 * numA' + numW + 2 * numA' + s2 = b2 := by
    rw [mg2HpFGSzEq, hhpFG_eq]
  obtain ⟨w4, r4, ev4, hr4, w4_tfg, w4_wd, w4_we, w4_hp_lo, w4_hp_hi, w4_fg, w4_nb, w4_nao, f4⟩ :=
    evalMemStmt_hBuildFGFromLists (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r3)
      hw S' cW cA' l3 outHdrPtr inHdrPtr arcInPtr hpLo hpFG maxNewDeg
      (fun k => wP1 (outHdrPtr + 2 * k.val)) (fun k => wP1 (inHdrPtr + 2 * k.val))
      h32_lo (le_trans hlo_le_init hinit_le_fg)
      hoh300 hih_le_fg hih300 htau_le_fg hai300 hoh_le_fg
      (fun k => ⟨h3H _ (mg2GeAdd hoh300 _),
        (h3H _ (mg2GeAdd2 hoh300 _ 1)).trans (p1_hdrs k).1⟩)
      (fun k ho => let ⟨a, b, c⟩ := (p1_hdrs k).2.1 ho
        ⟨le_trans hf0_300 a, b, fun j =>
          (h3H _ (mg2GeAdd (le_trans hf0_300 a) _)).trans (c j)⟩)
      (fun k => ⟨h3H _ (mg2GeAdd hih300 _),
        (h3H _ (mg2GeAdd2 hih300 _ 1)).trans (p1_hdrs k).2.2.1⟩)
      (fun k hi => let ⟨a, b, c⟩ := (p1_hdrs k).2.2.2.1 hi
        ⟨le_trans hf0_300 a, b, fun j =>
          (h3H _ (mg2GeAdd (le_trans hf0_300 a) _)).trans (c j)⟩)
      (fun e => ⟨(h3H _ (mg2GeAdd hai300 _)).trans (p1_ai e).1,
        (h3H _ (mg2GeAdd2 hai300 _ 1)).trans (p1_ai e).2.1,
        (h3H _ (mg2GeAdd2 hai300 _ 2)).trans (p1_ai e).2.2⟩)
      hMaxNew hMaxNew_half hNumW_half h3NumA'_half (hfg_sz_eq.symm ▸ hb2_w)
      (fun k => mg2LtOfAddLt (hNTau_w (cW k)))
      ((f3 _ (by decide) (by decide)).trans p1_p2)
      ((f3 _ (by decide) (by decide)).trans p1_td)
      w3_wa w3_wb w3_wc ((f3 _ (by decide) (by decide)).trans p1_hp) (mg2HeadS hbud)
  have hbud := mg2TailS hbud hr4
  have l4 := (evalMemStmt_props w R A u Dc hw1 r3 _ w3 om w4 om r4 ev4 l3).2
  let nBitsP := hpFG + 4 + 5 * numW + 3 * numA'
  let naoP := nBitsP + numW
  let descPtr := w4 dvHeap
  let hpDesc0 := descPtr + 7 * numW
  let hpAfterDesc := hpDesc0 + s3
  have hfg_le_nb : hpFG ≤ nBitsP :=
    le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have hnb_le_nao : nBitsP ≤ naoP := Nat.le_add_right _ _
  have hnao_le_desc : naoP + 2 * numA' ≤ descPtr := w4_hp_lo
  have hfg_le_desc : hpFG ≤ descPtr :=
    le_trans hfg_le_nb (le_trans hnb_le_nao (mg2LeOfAddLe hnao_le_desc))
  have hnb300 : 300 ≤ nBitsP := le_trans hfg_300 hfg_le_nb
  have hnao300 : 300 ≤ naoP := le_trans hnb300 hnb_le_nao
  have hdesc300 : 300 ≤ descPtr := le_trans hfg_300 hfg_le_desc
  have hdesc_le_b2 : descPtr ≤ b2 := hfg_sz_eq ▸ w4_hp_hi
  have had_le_b3 : hpAfterDesc ≤ b3 := by
    dsimp only [hpAfterDesc, hpDesc0, b3]
    rw [mg2HpAddAssoc3]; exact Nat.add_le_add_right hdesc_le_b2 _
  have had_w : hpAfterDesc < 2 ^ w := lt_of_le_of_lt had_le_b3 hb3_w
  have hd0_w : hpDesc0 < 2 ^ w := mg2LtOfAddLt had_w
  have hdesc_le_ad : descPtr ≤ hpAfterDesc :=
    le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have had300 : 300 ≤ hpAfterDesc := le_trans hdesc300 hdesc_le_ad
  have h4_p1H : ∀ a, 300 ≤ a → a < hpFG → w4 a = wP1 a := fun a ha hlt =>
    (f4 a (mg2Ge32 ha) (mg2NotMem300 mg2FG_lt300 ha) (Or.inl hlt)).trans (h3H a ha)
  have h4_wm : ∀ a, 300 ≤ a → a < hpInit → w4 a = wm a := fun a ha hlt =>
    (h4_p1H a ha (lt_of_lt_of_le hlt hinit_le_fg)).trans
      (fP1 a (mg2Ge32 ha) (mg2NotMem300 mg2P1Clobs_lt300 ha) (Or.inl hlt))
  have h4_p1R : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ buildFGFromListsClobs →
      s ∉ mg2P2Pre3Clobs → w4 s = wP1 s := fun s hs h1 h2 =>
    (f4 s hs.1 h1 (Or.inl (mg2Lt300 hs.2 hfg_300))).trans (f3 s hs.1 h2)
  have h4_p2 : w4 dvP2 = numW :=
    (h4_p1R _ (by decide) (by decide) (by decide)).trans p1_p2
  obtain ⟨w8, r8, ev8, hr8, l8, w8_wg, w8_wf, w8_p1, w8_hp, f8⟩ :=
    mg2P2Mid4 R A u Dc hw1 h300 om r4 l4 holdFg300 (lt_trans holdFg3_lt hinit_w)
      hNumW_half hd0_w (h4_wm _ (mg2GeAdd holdFg300 2) holdFg2_lt)
      (h4_wm _ (mg2GeAdd holdFg300 3) holdFg3_lt)
      ((h4_p1R _ (by decide) (by decide) (by decide)).trans p1_sm) rfl h4_p2 (mg2HeadS hbud)
  have hbud := mg2TailS hbud hr8
  have h8_4H : ∀ a, 300 ≤ a → w8 a = w4 a := fun a ha =>
    f8 a (mg2Ge32 ha) (mg2NotMem300 (by decide) ha)
  have h8_p1R : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ mg2P2Mid4Clobs →
      s ∉ buildFGFromListsClobs → s ∉ mg2P2Pre3Clobs → w8 s = wP1 s := fun s hs h0 h1 h2 =>
    (f8 s hs.1 h0).trans (h4_p1R s hs h1 h2)
  have h8_p2 : w8 dvP2 = numW := (f8 _ (by decide) (by decide)).trans h4_p2
  obtain ⟨w9, r9, ev9, hr9, l9, w9_hp, w9_desc, f9⟩ :=
    mg2P2VLoop R A u Dc hw S π children hnd hcomp lib hLibOK cV cA cW om r8 l8
      oldFg piPtr chHdrPtr hpLo mid1 hpInit tauPtr nBitsP naoP descPtr maxChLen maxOldDeg
      h32_lo hLoMid hMidInit h32_pi hPiEnd h32_ch hChHdrEnd hFG hPi hChHdr
      hMaxCh hMaxOld hMaxCh_half hMaxOld_half hNumV_half hNumA_half hNumW_half hNumA'_half
      hNTau_w (le_trans hai_le_fg hfg_le_desc) htau300 (le_trans hf0_le_fg hfg_le_desc)
      hnb300 (mg2LeOfAddLe hnao_le_desc) hnao300 hnao_le_desc had_w
      (fun a ha hl => (h8_4H a ha).trans (h4_wm a ha hl))
      (fun k => (h8_4H _ (mg2GeAdd htau300 _)).trans
        ((h4_p1H _ (mg2GeAdd htau300 _) (mg2AddLtOfLe hf0_le_fg k.isLt)).trans
          (p1_hdrs k).2.2.2.2))
      (fun k => (h8_4H _ (mg2GeAdd hnb300 _)).trans (w4_nb k))
      (fun e => by
        rw [h8_4H _ (mg2GeAdd hinit300 _),
          h4_p1H _ (mg2GeAdd hinit300 _) (mg2AddLtOfLe hai_le_fg e.isLt)]
        exact p1_am e)
      (fun e' => by
        dsimp only
        rw [h8_4H _ (mg2GeAdd hnao300 _), h8_4H _ (mg2GeAdd2 hnao300 _ 1)]
        exact w4_nao e')
      h8_p2 w8_p1 w8_hp
      ((h8_p1R _ (by decide) (by decide) (by decide) (by decide)).trans p1_co2)
      ((f8 _ (by decide) (by decide)).trans w4_wd)
      ((f8 _ (by decide) (by decide)).trans w4_we) w8_wg w8_wf
      ((h8_p1R _ (by decide) (by decide) (by decide) (by decide)).trans p1_rk)
      ((h8_p1R _ (by decide) (by decide) (by decide) (by decide)).trans p1_s0)
      ((h8_p1R _ (by decide) (by decide) (by decide) (by decide)).trans p1_s4)
      (mg2HeadS hbud)
  have hbud := mg2TailS hbud hr9
  have h9_reg : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ mg2P2VClobs → w9 s = w8 s := fun s hs hn =>
    f9 s hs.1 hn (Or.inl (mg2Lt300 hs.2 hdesc300))
  obtain ⟨w10, r10, ev10, hr10, l10, w10_p0, f10⟩ :=
    mg2AssignV R A u Dc hw1 h300 dvP0 dvStageN (by decide) om r9 l9
      ((h9_reg _ (by decide) (by decide)).trans
        ((h8_p1R _ (by decide) (by decide) (by decide) (by decide)).trans p1_sn))
      (mg2HeadS hbud)
  have hbud := mg2TailS hbud hr10
  obtain ⟨w11, r11, ev11, hr11, l11, w11_wd, f11⟩ :=
    mg2AssignV R A u Dc hw1 h300 dvWorkD dvDescPtr (by decide) om r10 l10
      ((f10 _ (by decide) (by decide)).trans ((h9_reg _ (by decide) (by decide)).trans
        ((h8_p1R _ (by decide) (by decide) (by decide) (by decide)).trans p1_dp)))
      (mg2HeadS hbud)
  have hbud := mg2TailS hbud hr11
  have h11_9H : ∀ a, 300 ≤ a → w11 a = w9 a := fun a ha =>
    (mg2FrHeap f11 (by decide) ha).trans (mg2FrHeap f10 (by decide) ha)
  have h11_4H : ∀ a, 300 ≤ a → a < descPtr → w11 a = w4 a := fun a ha hlt =>
    (h11_9H a ha).trans ((f9 a (mg2Ge32 ha) (mg2NotMem300 mg2P2V_lt300 ha) (Or.inl hlt)).trans
      (h8_4H a ha))
  have hinit_le_desc : hpInit ≤ descPtr := le_trans hinit_le_fg hfg_le_desc
  have hinit_le_ad : hpInit ≤ hpAfterDesc := le_trans hinit_le_desc hdesc_le_ad
  have hmid_le_ad : mid1 ≤ hpAfterDesc := le_trans hMidInit hinit_le_ad
  have h11_wm : ∀ a, 300 ≤ a → a < hpInit → w11 a = wm a := fun a ha hlt =>
    (h11_4H a ha (lt_of_lt_of_le hlt hinit_le_desc)).trans (h4_wm a ha hlt)
  have h11_ops : OpsArrMem w11 opsPtr numV cV Cf hpLo hpAfterDesc :=
    opsArrMem_mono cV le_rfl hmid_le_ad (opsArrMem_frame cV hOpsArr
      (fun x h1 h2 => h11_wm x (le_trans h32_ops h1)
        (lt_of_lt_of_le h2 (le_trans hOpsEnd hMidInit)))
      (fun x h1 h2 => h11_wm x (le_trans h32_lo h1) (lt_of_lt_of_le h2 hMidInit)))
  have h11_desc : StepDescMem w11 descPtr numW St cV cW hpLo hpAfterDesc :=
    stepDescMem_frame (sh' := sh.mergeShape π) (St := St) cV cW w9_desc
      (fun x h1 _ => h11_9H x (le_trans hdesc300 h1))
      (fun x h1 _ => h11_9H x (le_trans h32_lo h1))
  have hexec_le_b4 : hpAfterDesc + 4 * numW + s4 ≤ b4 := by
    rw [mg2HpAddAssoc3]; exact Nat.add_le_add_right had_le_b3 _
  obtain ⟨w12, r12, ev12, hr12, w12_ops, w12_hp_lo, w12_hp_hi, w12_oa, f12⟩ :=
    evalMemStmt_hAllocAndRunExecFlatStep (R := R) (A := A) (u := u) (Dc := Dc)
      (om := om) (rem := r11) hw (eC 2) 2 heqLib hLibOK Cf St cV cW
      opsPtr descPtr hpLo hpAfterDesc hpAfterDesc maxArgs (by decide) trivial
      hArgsC (fun _ _ h => nomatch h) hArgs_half h32_lo (le_trans hlo_le_init hinit_le_ad) le_rfl
      h32_ops (le_trans hOpsEnd hmid_le_ad) hdesc300 (Nat.le_add_right _ _) had300
      h11_ops h11_desc hNumW_half hWires (lt_of_le_of_lt hexec_le_b4 hb4_w) l11
      ((f11 _ (by decide) (by decide)).trans w10_p0)
      ((f11 _ (by decide) (by decide)).trans ((f10 _ (by decide) (by decide)).trans
        ((h9_reg _ (by decide) (by decide)).trans w8_p1)))
      ((f11 _ (by decide) (by decide)).trans ((f10 _ (by decide) (by decide)).trans
        ((h9_reg _ (by decide) (by decide)).trans h8_p2)))
      ((f11 _ (by decide) (by decide)).trans ((f10 _ (by decide) (by decide)).trans w9_hp))
      (fun _ _ => ⟨trivial, evalHExpr_const h2_w⟩) (mg2HeadS hbud)
  have hbud := mg2TailS hbud hr12
  have l12 := (evalMemStmt_props w R A u Dc hw1 r11 _ w11 om w12 om r12 ev12 l11).2
  have h12_tfg : w12 dvTmpFg = hpFG :=
    (f12 _ (by decide) (by decide) (Or.inl (mg2Lt300 (by decide) had300))).trans
      ((f11 _ (by decide) (by decide)).trans ((f10 _ (by decide) (by decide)).trans
        ((h9_reg _ (by decide) (by decide)).trans ((f8 _ (by decide) (by decide)).trans w4_tfg))))
  obtain ⟨w13, r13, ev13, hr13, _, w13_fg, f13⟩ :=
    mg2AssignV R A u Dc hw1 h300 dvCurFg dvTmpFg (by decide) om r12 l12 h12_tfg (mg2HeadL hbud)
  have h13_hp : w13 dvHeap = w12 dvHeap := f13 _ (by decide) (by decide)
  have h13_ops : w13 dvCurOpsPtr = hpAfterDesc :=
    (f13 _ (by decide) (by decide)).trans w12_ops
  have h13_wd : w13 dvWorkD = hpLo :=
    (f13 _ (by decide) (by decide)).trans
      ((f12 _ (by decide) (by decide) (Or.inl (mg2Lt300 (by decide) had300))).trans w11_wd)
  have had_le_12 : hpAfterDesc ≤ w12 dvHeap := mg2LeOfAddLe w12_hp_lo
  have hdesc_le_12 : descPtr ≤ w12 dvHeap := le_trans hdesc_le_ad had_le_12
  have hfg_le_12 : hpFG ≤ w12 dvHeap := le_trans hfg_le_desc hdesc_le_12
  have h13_fgMem : FGMem w13 (w13 dvCurFg) S' cW cA' hpLo (w13 dvHeap) := by
    rw [w13_fg, h13_hp]
    exact fgMem_mono le_rfl hdesc_le_12 (fgMem_frame w4_fg fun x h1 h2 =>
      have hx300 : 300 ≤ x := le_trans h32_lo h1
      (mg2FrHeap f13 (by decide) hx300).trans
        ((f12 x (mg2Ge32 hx300) (mg2NotMem300 mg2Exec_lt300 hx300)
          (Or.inl (lt_of_lt_of_le h2 hdesc_le_ad))).trans (h11_4H x hx300 h2)))
  have h13_oa : OpsArrMem w13 (w13 dvCurOpsPtr) numW cW Cnext
      (w13 dvCurOpsPtr + 4 * numW) (w13 dvHeap) := by
    rw [h13_ops, h13_hp]
    rw [w12_ops] at w12_oa
    exact opsArrMem_frame (sh := sh.mergeShape π) (S := S') (C := Cnext)
      (hpLo := hpAfterDesc + 4 * numW) (hpHi := w12 dvHeap) cW w12_oa
      (fun x h1 _ => mg2FrHeap f13 (by decide) (le_trans had300 h1))
      (fun x h1 _ => mg2FrHeap f13 (by decide) (le_trans (mg2GeAdd had300 _) h1))
  have hev_tail : evalMemStmt w R A u Dc
      (mSeqList [hForRange dvV dvVBnd (eC 0) (eV dvP2) mg2P2VBody,
        hAssign dvP0 (eV dvStageN), hAssign dvWorkD (eV dvDescPtr),
        hAllocAndRunExecFlatStep (eC 2), hAssign dvCurFg (eV dvTmpFg)])
      w8 om r8 = some (w13, om, r13) :=
    hMemStmt_seq_eq hw1 l8 ev9 (hMemStmt_seq_eq hw1 l9 ev10
      (hMemStmt_seq_eq hw1 l10 ev11 (hMemStmt_seq_eq hw1 l11 ev12 ev13)))
  have hev_mid : evalMemStmt w R A u Dc
      (mSeqList (mg2P2Mid4List ++ [hForRange dvV dvVBnd (eC 0) (eV dvP2) mg2P2VBody,
        hAssign dvP0 (eV dvStageN), hAssign dvWorkD (eV dvDescPtr),
        hAllocAndRunExecFlatStep (eC 2), hAssign dvCurFg (eV dvTmpFg)]))
      w4 om r4 = some (w13, om, r13) :=
    hMemStmt_mSeqList_append hw1 mg2P2Mid4List _ l4 ev8 hev_tail
  have hev_fg : evalMemStmt w R A u Dc
      (mSeqList (hBuildFGFromLists :: (mg2P2Mid4List ++
        [hForRange dvV dvVBnd (eC 0) (eV dvP2) mg2P2VBody,
          hAssign dvP0 (eV dvStageN), hAssign dvWorkD (eV dvDescPtr),
          hAllocAndRunExecFlatStep (eC 2), hAssign dvCurFg (eV dvTmpFg)])))
      w3 om r3 = some (w13, om, r13) :=
    hMemStmt_mSeqList_cons hw1 _ _ _ _ _ _ _ _ _ _ _ l3 ev4 hev_mid
  have hev_p2 : evalMemStmt w R A u Dc (mSeqList hBuildMergePass2List) wP1 om rP1 =
      some (w13, om, r13) :=
    hMemStmt_mSeqList_append hw1 mg2P2Pre3List _ lP1 ev3 hev_fg
  have hev_all : evalMemStmt w R A u Dc hBuildMerge wm om rem = some (w13, om, r13) := by
    rw [hBuildMerge_eq_append]
    exact hMemStmt_mSeqList_append hw1 hBuildMergePass1List hBuildMergePass2List hwm evP1 hev_p2
  refine ⟨w13, r13, hev_all, mg2TailL hbud hr13, h13_fgMem,
    h13_ops.symm ▸ had300, by rw [h13_ops, h13_hp]; exact w12_hp_lo, h13_oa,
    h13_hp.symm ▸ le_trans hinit_le_ad had_le_12,
    h13_hp.symm ▸ le_trans w12_hp_hi hexec_le_b4, h13_wd, fun x hx hn hrg => ?_⟩
  rw [h13_hp] at hrg
  have q13 := f13 x hx (mg2NeOfNotMem (mg2Head_sub_mc _ (by decide)) hn)
  have q12 := f12 x hx (mg2SubMem mg2Exec_sub_mc hn) (mg2RgWiden hinit_le_ad le_rfl hrg)
  have q11 := f11 x hx (mg2NeOfNotMem (mg2Head_sub_mc _ (by decide)) hn)
  have q10 := f10 x hx (mg2NeOfNotMem (mg2Head_sub_mc _ (by decide)) hn)
  have q9 := f9 x hx (mg2SubMem mg2P2V_sub_mc hn) (mg2RgWiden hinit_le_desc had_le_12 hrg)
  have q8 := f8 x hx (mg2SubMem mg2Mid4_sub_mc hn)
  have q4 := f4 x hx (mg2SubMem mg2FG_sub_mc hn) (mg2RgWiden hinit_le_fg hdesc_le_12 hrg)
  have q3 := f3 x hx (mg2SubMem mg2Pre3_sub_mc hn)
  have q1 := fP1 x hx (mg2SubMem mg2P1_sub_mc hn) (mg2RgWiden le_rfl hfg_le_12 hrg)
  exact q13.trans (q12.trans (q11.trans (q10.trans (q9.trans (q8.trans
    (q4.trans (q3.trans q1)))))))

end MemStmtDiag

end Superlinear.CompressionBridge
